import RoommatesGraph.Defs
import RoommatesGraph.Upper
import RoommatesGraph.CompleteLower
import RoommatesGraph.VertexCover
import RoommatesGraph.TwoHighDeg
import RoommatesGraph.TwoCoreThreshold
import RoommatesGraph.Transport
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact Power-Law Scaling of the Stability Threshold by Edge Count and Feedback Edge Number (Theorem 51)

Proves a sharp power-law exponent separation between two classical sparsity parameters of a finite
simple graph `G`:

1. **Edge count `|E(G)| ≤ m` (`Θ(m^{1/2})`):**
   * Master Degree-Exceedance Bound (`graphBound_of_card_deg_gt`,
     `graphThreshold_le_of_card_deg_gt`): if `k ≥ 1` and the set `S = {v : k < G.degree v}`
     satisfies `3 * S.card ≤ 2 * k + 2`, then `GraphBound G k` (hence `K(G) ≤ k`).
   * Exact square-root law (`graphBound_of_card_edgeFinset_sq`,
     `two_mul_graphThreshold_sq_add_le_six_mul_edges`, `graphThreshold_sq_lt_three_mul_edges`,
     `exists_connected_card_edgeFinset_le_graphThreshold_ge`):
     for every `G` with `2 ≤ K(G)`, `2 * (K(G)) ^ 2 + K(G) ≤ 6 * |E(G)|` and
     `(K(G)) ^ 2 < 3 * |E(G)|`; conversely, for every `m ≥ 3` there exists a connected graph
     (`K_{2r+1}`) with `|E(G)| ≤ m` and `m < 4 * (K(G)) ^ 2`.
   * Exact low-edge jump points (`graphThreshold_eq_one_of_card_edgeFinset_le_two`,
     `graphBound_two_of_card_edgeFinset_le_nine`,
     `graphThreshold_le_two_of_card_edgeFinset_le_nine`):
     `|E(G)| ≤ 2 → K(G) = 1` (sharp at `K_3`, `3` edges) and
     `|E(G)| ≤ 9 → K(G) ≤ 2` (sharp at `K_5`, `10` edges).

2. **Feedback edge number `FeedbackEdgeLe G e` (`Θ(e^{2/3})`):**
   * Polynomial upper bound (`graphBound_of_feedbackEdgeLe_poly`,
     `graphThreshold_le_of_feedbackEdgeLe_poly`,
     `graphThreshold_cube_le_eight_mul_feedbackEdge_sq`):
     for every `k ≥ 3` and `G` with `FeedbackEdgeLe G e`,
     `(4 * e + k - 3) ^ 2 ≤ (4 * k + 1) * (k - 1) ^ 2 → GraphBound G k`, yielding
     `(graphThreshold G) ^ 3 ≤ 8 * e ^ 2` for all `e ≥ 1` (exact equality `8 = 8` at `K_3`).
   * Matching `Ω(e^{2/3})` lower bound and strict exponent separation from `|E(G)|`
     (`exists_connected_feedbackEdgeLe_twoParam_graphThreshold_ge`,
     `exists_connected_feedbackEdgeLe_twoParam_graphThreshold_eq`,
     `exists_connected_feedbackEdgeLe_cubic_graphThreshold_eq`,
     `exists_connected_feedbackEdgeLe_graphThreshold_cube_ge`,
     `exists_connected_feedbackEdgeLe_super_sqrt`):
     an explicit two-parameter connected family (balanced at `e = 36 * s ^ 3 + 9 * s ^ 2 + 1`,
     `graphThreshold G = 3 * s ^ 2 + 2`) proves `e ^ 2 ≤ 845 * (graphThreshold G) ^ 3` for
     every `e ≥ 1` and refutes every `O(e^{1/2})` bound (`∀ C, ∃ e ≥ 1, G connected,
     FeedbackEdgeLe G e ∧ C * e < (graphThreshold G) ^ 2`), because pendant leaves cost `0` in
     `fen(G)` while absorbing `k` rank positions on the shared cliques.
-/

namespace Roommates

/-! ### Section 1: Master Degree-Exceedance Theorem (`3 * |{v : deg v > k}| ≤ 2k + 2 → K(G) ≤ k`) -/

section DegreeExceedance

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Every vertex `u` with `G.degree u ≥ k + 1` has exactly `k` neighbors of rank `≤ k`. -/
private lemma card_topK_neighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (u : V) (hdeg : k ≤ G.degree u) :
    (Finset.univ.filter fun v ↦ G.Adj u v ∧ p.rank u v ≤ k).card = k := by
  have hmaps : Set.MapsTo (p.rank u)
      ((Finset.univ.filter fun v ↦ G.Adj u v ∧ p.rank u v ≤ k) : Set V)
      (Finset.Icc 1 k : Set ℕ) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨_, huv, hrk⟩
    exact Finset.mem_Icc.mpr ⟨p.rank_pos u v huv, hrk⟩
  have hinj : Set.InjOn (p.rank u)
      ((Finset.univ.filter fun v ↦ G.Adj u v ∧ p.rank u v ≤ k) : Set V) := by
    intro v₁ hv₁ v₂ hv₂ heq
    exact p.rank_inj u v₁ v₂ (Finset.mem_filter.mp hv₁).2.1 (Finset.mem_filter.mp hv₂).2.1 heq
  -- Also `p.rank u` maps `G.neighborFinset u` bijectively onto `Finset.Icc 1 (G.degree u)`.
  have hmaps_all : Set.MapsTo (p.rank u) (G.neighborFinset u : Set V)
      (Finset.Icc 1 (G.degree u) : Set ℕ) := by
    intro v hv
    have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
    exact Finset.mem_Icc.mpr ⟨p.rank_pos u v huv, p.rank_le u v huv⟩
  have hinj_all : Set.InjOn (p.rank u) (G.neighborFinset u : Set V) := by
    intro v₁ hv₁ v₂ hv₂ heq
    exact p.rank_inj u v₁ v₂ ((SimpleGraph.mem_neighborFinset G u v₁).mp hv₁)
      ((SimpleGraph.mem_neighborFinset G u v₂).mp hv₂) heq
  have hcard_eq : (G.neighborFinset u).card = (Finset.Icc 1 (G.degree u)).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]; omega
  have hsurj_all : Set.SurjOn (p.rank u) (G.neighborFinset u : Set V)
      (Finset.Icc 1 (G.degree u) : Set ℕ) := by
    have himg : (G.neighborFinset u).image (p.rank u) = Finset.Icc 1 (G.degree u) := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun v hv ↦ hmaps_all hv) ?_
      rw [Finset.card_image_of_injOn hinj_all, hcard_eq]
    intro r hr
    have hr' : r ∈ (G.neighborFinset u).image (p.rank u) := himg ▸ hr
    rcases Finset.mem_image.mp hr' with ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  have hsurj : Set.SurjOn (p.rank u)
      ((Finset.univ.filter fun v ↦ G.Adj u v ∧ p.rank u v ≤ k) : Set V)
      (Finset.Icc 1 k : Set ℕ) := by
    intro r hr
    have hr' : r ∈ Finset.Icc 1 (G.degree u) := by
      rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 hdeg⟩
    obtain ⟨v, hv, rfl⟩ := hsurj_all hr'
    have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv, (Finset.mem_Icc.mp hr).2⟩, rfl⟩
  have hbij := Finset.card_bij (fun v _ ↦ p.rank u v)
    (fun v hv ↦ hmaps hv)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ hinj hv₁ hv₂ heq)
    (fun r hr ↦ by obtain ⟨v, hv, hrv⟩ := hsurj hr; exact ⟨v, hv, hrv⟩)
  rw [hbij, Nat.card_Icc]; omega

/-- Maximal mutual-top-`k` matching supported inside a subset `S : Finset V`. -/
private lemma exists_max_mutual_topK_in {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (S : Finset V) :
    ∃ μ₀ : Matching V, IsAcceptable G μ₀ ∧
      (∀ x, μ₀.val x ≠ x → x ∈ S) ∧
      (∀ x, μ₀.val x ≠ x → p.rank x (μ₀.val x) ≤ k) ∧
      (∀ u ∈ S, ∀ v ∈ S, μ₀.val u = u → μ₀.val v = v → G.Adj u v →
        ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k)) := by
  classical
  let Good : Matching V → Prop := fun μ ↦
    IsAcceptable G μ ∧
    (∀ x, μ.val x ≠ x → x ∈ S) ∧
    (∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k)
  let f : Matching V → ℕ := fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching V)).filter Good).Nonempty :=
    ⟨emptyMatching V, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := Finset.exists_max_image _ f hne
  have hgood := (Finset.mem_filter.mp hμ₀_mem).2
  refine ⟨μ₀, hgood.1, hgood.2.1, hgood.2.2, ?_⟩
  intro u huS v hvS hfu hfv huv ⟨hruv, hrvu⟩
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hother : ∀ x, x ≠ u → x ≠ v → μ₀.val x ≠ u ∧ μ₀.val x ≠ v := by
    intro x hxu hxv
    refine ⟨fun h ↦ hxu ?_, fun h ↦ hxv ?_⟩
    · have := μ₀.2 x; rw [h, hfu] at this; exact this.symm
    · have := μ₀.2 x; rw [h, hfv] at this; exact this.symm
  let ν : Equiv.Perm V := Equiv.swap u v * μ₀.val
  have hνu : ν u = v := by show Equiv.swap u v (μ₀.val u) = v; rw [hfu, Equiv.swap_apply_left]
  have hνv : ν v = u := by show Equiv.swap u v (μ₀.val v) = u; rw [hfv, Equiv.swap_apply_right]
  have hνx : ∀ x, x ≠ u → x ≠ v → ν x = μ₀.val x := fun x hxu hxv ↦ by
    show Equiv.swap u v (μ₀.val x) = μ₀.val x
    exact Equiv.swap_apply_of_ne_of_ne (hother x hxu hxv).1 (hother x hxu hxv).2
  have hνinv : Function.Involutive ν := by
    intro x
    by_cases hxu : x = u
    · rw [hxu, hνu, hνv]
    by_cases hxv : x = v
    · rw [hxv, hνv, hνu]
    rw [hνx x hxu hxv, hνx _ (hother x hxu hxv).1 (hother x hxu hxv).2, μ₀.2]
  let μ' : Matching V := ⟨ν, hνinv⟩
  have hgood' : Good μ' := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · show ν x = x ∨ G.Adj x (ν x)
      by_cases hxu : x = u
      · right; rw [hxu, hνu]; exact huv
      by_cases hxv : x = v
      · right; rw [hxv, hνv]; exact huv.symm
      rw [hνx x hxu hxv]; exact hgood.1 x
    · by_cases hxu : x = u
      · exact hxu ▸ huS
      by_cases hxv : x = v
      · exact hxv ▸ hvS
      change ν x ≠ x at hx
      rw [hνx x hxu hxv] at hx
      exact hgood.2.1 x hx
    · show p.rank x (ν x) ≤ k
      by_cases hxu : x = u
      · rw [hxu, hνu]; exact hruv
      by_cases hxv : x = v
      · rw [hxv, hνv]; exact hrvu
      change ν x ≠ x at hx
      rw [hνx x hxu hxv] at hx ⊢
      exact hgood.2.2 x hx
  have hsub : (Finset.univ.filter fun x ↦ μ₀.val x ≠ x) ⊂
      (Finset.univ.filter fun x ↦ μ'.val x ≠ x) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show ν u ≠ u; rw [hνu]; exact hne_uv.symm⟩,
        fun h ↦ (Finset.mem_filter.mp h).2 hfu⟩
    · intro x hx
      have hxm := (Finset.mem_filter.mp hx).2
      have hxu : x ≠ u := fun h ↦ hxm (h ▸ hfu)
      have hxv : x ≠ v := fun h ↦ hxm (h ▸ hfv)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show ν x ≠ x
      rw [hνx x hxu hxv]; exact hxm
  have hlt := Finset.card_lt_card hsub
  have hle : (Finset.univ.filter fun x ↦ μ'.val x ≠ x).card ≤ (Finset.univ.filter fun x ↦ μ₀.val x ≠ x).card :=
    hμ₀_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)
  omega

omit [Fintype V] in
/-- Oriented-graph double counting: in an asymmetric relation on `A : Finset V`, there exists a
vertex `u ∈ A` whose out-degree inside `A` is at most `(A.card - 1) / 2` (in fact
`2 * outDeg ≤ A.card - 1`). -/
private lemma exists_small_outdeg_of_asym (A : Finset V) (hA : A.Nonempty)
    (R : V → V → Prop) [DecidableRel R]
    (hirr : ∀ u ∈ A, ¬ R u u)
    (hasym : ∀ u ∈ A, ∀ v ∈ A, R u v → ¬ R v u) :
    ∃ u ∈ A, 2 * (A.filter fun v ↦ R u v).card + 1 ≤ A.card := by
  classical
  -- Count ordered pairs `(u, v) ∈ A × A` with `R u v` vs unordered distinct pairs.
  let P : Finset (V × V) := (A ×ˢ A).filter fun q ↦ R q.1 q.2
  let Q : Finset (V × V) := (A ×ˢ A).filter fun q ↦ q.1 ≠ q.2
  have hdisj : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_filter.mp hq1 with ⟨hqA, hR1⟩
    rcases Finset.mem_image.mp hq2 with ⟨q', hq', hswap⟩
    rcases Finset.mem_filter.mp hq' with ⟨hq'A, hR2⟩
    rcases Finset.mem_product.mp hqA with ⟨hu, hv⟩
    rw [← hswap] at hR1
    exact hasym q'.1 (Finset.mem_product.mp hq'A).1 q'.2 (Finset.mem_product.mp hq'A).2 hR2 hR1
  have hsub : P ∪ P.image Prod.swap ⊆ Q := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_filter.mp h1 with ⟨hqA, hR⟩
      rcases Finset.mem_product.mp hqA with ⟨hu, hv⟩
      exact Finset.mem_filter.mpr ⟨hqA, fun heq ↦ hirr q.1 hu (heq ▸ hR)⟩
    · rcases Finset.mem_image.mp h2 with ⟨q', hq', rfl⟩
      rcases Finset.mem_filter.mp hq' with ⟨hq'A, hR⟩
      rcases Finset.mem_product.mp hq'A with ⟨hu, hv⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩,
        fun heq ↦ hirr q'.1 hu (by have h1 : q'.2 = q'.1 := heq; rwa [h1] at hR)⟩
  have hQcard : Q.card = A.card * (A.card - 1) := by
    have hdiag : ((A ×ˢ A).filter fun q ↦ q.1 = q.2).card = A.card := by
      refine Finset.card_bij (fun q _ ↦ q.1)
        (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hq₁).2
          have h2 := (Finset.mem_filter.mp hq₂).2
          ext; exact heq; exact h1.symm.trans (heq.trans h2))
        (fun a ha ↦ ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩)
    have hsplit : ((A ×ˢ A).filter fun q ↦ q.1 = q.2).card + Q.card = (A ×ˢ A).card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := A ×ˢ A) (p := fun q : V × V ↦ q.1 = q.2)
    have hcard_prod : (A ×ˢ A).card = A.card * A.card := Finset.card_product A A
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hmul : A.card * (A.card - 1) + A.card = A.card * A.card := by
      cases hc : A.card with
      | zero => omega
      | succ n => simp [Nat.mul_succ]
    omega
  have h2P : 2 * P.card ≤ A.card * (A.card - 1) := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective,
        hQcard] at h1
    omega
  have hPsum : P.card = ∑ u ∈ A, (A.filter fun v ↦ R u v).card := by
    rw [Finset.card_eq_sum_ones]
    have hbi : P = A.biUnion (fun u ↦ (A.filter fun v ↦ R u v).image (fun v ↦ (u, v))) := by
      ext ⟨u, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hu, hv⟩, hR⟩; exact ⟨u, hu, v, ⟨hv, hR⟩, rfl⟩
      · rintro ⟨u', hu', v', ⟨hv', hR⟩, heq⟩
        have h1 : u' = u := congrArg Prod.fst heq
        have h2 : v' = v := congrArg Prod.snd heq
        subst h1; subst h2; exact ⟨⟨hu', hv'⟩, hR⟩
    rw [← Finset.card_eq_sum_ones, hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_image.mp hq1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  -- Pick `u ∈ A` minimizing `(A.filter (R u)).card`.
  obtain ⟨u, huA, humin⟩ := Finset.exists_min_image A (fun x ↦ (A.filter fun v ↦ R x v).card) hA
  refine ⟨u, huA, ?_⟩
  have hsum_ge : A.card * (A.filter fun v ↦ R u v).card ≤ P.card := by
    rw [hPsum]
    calc A.card * (A.filter fun v ↦ R u v).card
        = ∑ _x ∈ A, (A.filter fun v ↦ R u v).card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ A, (A.filter fun v ↦ R x v).card := Finset.sum_le_sum fun x hx ↦ humin x hx
  have hmul_le : A.card * (2 * (A.filter fun v ↦ R u v).card) ≤ A.card * (A.card - 1) := by
    have : A.card * (2 * (A.filter fun v ↦ R u v).card) = 2 * (A.card * (A.filter fun v ↦ R u v).card) := by
      ring
    omega
  have hpos : 0 < A.card := Finset.card_pos.mpr hA
  have hle := Nat.le_of_mul_le_mul_left hmul_le hpos
  omega

/-- Greedy injective assignment from an asymmetric-oriented subset `S₁` into `V \ S`:
every vertex in `S` has degree `> k`, `S = S₀ ⊔ S₁` with `2 * S₀.card + 3 * S₁.card ≤ 2 * k + 2`,
and `S₁` has no mutual-top-`k` edge. Peeling a minimum-out-degree vertex `u₀ ∈ S₁` moves `u₀`
into `S₀' = insert u₀ S₀` (preserving `S₀' ∪ S₁' = S` and strictly decreasing `2 * m₀ + 3 * n`),
and assigns `u₀` last. -/
private lemma exists_inj_match_outside {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (S : Finset V)
    (hS_deg : ∀ u ∈ S, k < G.degree u) :
    ∀ n : ℕ, ∀ S₀ S₁ : Finset V, S₁.card = n → S₀ ∪ S₁ = S → Disjoint S₀ S₁ →
      (∀ u ∈ S₁, ∀ v ∈ S₁, G.Adj u v → ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k)) →
      2 * S₀.card + 3 * n ≤ 2 * k + 2 →
      ∃ f : {u // u ∈ S₁} → V,
        (∀ u, f u ∉ S) ∧
        (∀ u, G.Adj u.1 (f u)) ∧
        (∀ u, p.rank u.1 (f u) ≤ k) ∧
        Function.Injective f := by
  classical
  intro n
  induction n with
  | zero =>
    intro S₀ S₁ hcard _ _ _ _
    have hE : S₁ = ∅ := Finset.card_eq_zero.mp hcard
    have hbot : ∀ u : {u // u ∈ S₁}, False := fun ⟨x, hx⟩ ↦ by
      rw [hE] at hx; exact Finset.notMem_empty x hx
    exact ⟨fun u ↦ (hbot u).elim, fun u ↦ (hbot u).elim, fun u ↦ (hbot u).elim,
      fun u ↦ (hbot u).elim, fun u ↦ (hbot u).elim⟩
  | succ n ih =>
    intro S₀ S₁ hcard hunion hdisj hasym hbound
    have hne : S₁.Nonempty := Finset.card_pos.mp (by omega)
    let R : V → V → Prop := fun a b ↦ G.Adj a b ∧ p.rank a b ≤ k
    obtain ⟨u₀, hu₀S₁, hu₀_out⟩ := exists_small_outdeg_of_asym S₁ hne R
      (fun u _ h ↦ G.loopless u h.1)
      (fun u hu v hv h1 h2 ↦ hasym u hu v hv h1.1 ⟨h1.2, h2.2⟩)
    let S₁' : Finset V := S₁.erase u₀
    let S₀' : Finset V := insert u₀ S₀
    have hu₀_not_S₀ : u₀ ∉ S₀ := Finset.disjoint_right.mp hdisj hu₀S₁
    have hS₁'_card : S₁'.card = n := by rw [Finset.card_erase_of_mem hu₀S₁, hcard]; omega
    have hS₀'_card : S₀'.card = S₀.card + 1 := Finset.card_insert_of_notMem hu₀_not_S₀
    have hunion' : S₀' ∪ S₁' = S := by
      ext x
      simp only [S₀', S₁', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      rw [← hunion, Finset.mem_union]
      by_cases hx : x = u₀
      · subst hx; simp [hu₀S₁]
      · simp [hx]
    have hdisj' : Disjoint S₀' S₁' := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rcases Finset.mem_insert.mp hx0 with rfl | hx0'
      · exact (Finset.mem_erase.mp hx1).1 rfl
      · exact Finset.disjoint_left.mp hdisj hx0' (Finset.mem_of_mem_erase hx1)
    have hasym' : ∀ u ∈ S₁', ∀ v ∈ S₁', G.Adj u v → ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k) :=
      fun u hu v hv ↦ hasym u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    have hbound' : 2 * S₀'.card + 3 * n ≤ 2 * k + 2 := by omega
    obtain ⟨f', hf'_out, hf'_adj, hf'_rk, hf'_inj⟩ :=
      ih S₀' S₁' hS₁'_card hunion' hdisj' hasym' hbound'
    -- Count top-`k` neighbors of `u₀` outside `S` and compare with `|im(f')| = n`.
    have hu₀S : u₀ ∈ S := hunion ▸ Finset.mem_union_right S₀ hu₀S₁
    let topK : Finset V := Finset.univ.filter fun v ↦ G.Adj u₀ v ∧ p.rank u₀ v ≤ k
    have htopK_card : topK.card = k := card_topK_neighbors p u₀ (le_of_lt (hS_deg u₀ hu₀S))
    let inS₁ : Finset V := S₁.filter fun v ↦ G.Adj u₀ v ∧ p.rank u₀ v ≤ k
    let inS₀ : Finset V := S₀.filter fun v ↦ G.Adj u₀ v ∧ p.rank u₀ v ≤ k
    let outside : Finset V := topK.filter fun v ↦ v ∉ S
    have htopK_sub : topK ⊆ inS₀ ∪ (inS₁ ∪ outside) := by
      intro v hv
      have hR := (Finset.mem_filter.mp hv).2
      by_cases hvS : v ∈ S
      · rw [← hunion, Finset.mem_union] at hvS
        rcases hvS with hv0 | hv1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv0, hR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv1, hR⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvS⟩))
    have hcard_le : k ≤ S₀.card + inS₁.card + outside.card := by
      calc k = topK.card := htopK_card.symm
        _ ≤ (inS₀ ∪ (inS₁ ∪ outside)).card := Finset.card_le_card htopK_sub
        _ ≤ inS₀.card + (inS₁ ∪ outside).card := Finset.card_union_le _ _
        _ ≤ inS₀.card + (inS₁.card + outside.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ S₀.card + (inS₁.card + outside.card) := Nat.add_le_add_right (Finset.card_filter_le _ _) _
        _ = S₀.card + inS₁.card + outside.card := by omega
    -- Parity magic: `2 * inS₁.card + 1 ≤ n + 1` and `2 * S₀.card + 3 * (n + 1) ≤ 2 * k + 2`
    -- together imply `n < outside.card`!
    have hinS₁_eq : inS₁.card = (S₁.filter fun v ↦ R u₀ v).card := rfl
    have hout_gt : n < outside.card := by omega
    let used : Finset V := S₁'.attach.image f'
    have hused_card : used.card ≤ n := by
      calc used.card ≤ S₁'.attach.card := Finset.card_image_le
        _ = S₁'.card := Finset.card_attach
        _ = n := hS₁'_card
    have havail : (outside \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : outside ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w₀, hw₀_mem⟩ := havail
    rcases Finset.mem_sdiff.mp hw₀_mem with ⟨hw₀_out, hw₀_unused⟩
    rcases Finset.mem_filter.mp hw₀_out with ⟨hw₀_topK, hw₀_notS⟩
    rcases Finset.mem_filter.mp hw₀_topK with ⟨_, hw₀_adj, hw₀_rk⟩
    refine ⟨fun u ↦ if h : u.1 = u₀ then w₀ else f' ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩,
      ?_, ?_, ?_, ?_⟩
    · intro u; dsimp only; split_ifs with h
      · exact hw₀_notS
      · exact hf'_out _
    · intro u; dsimp only; split_ifs with h
      · exact h ▸ hw₀_adj
      · exact hf'_adj ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
    · intro u; dsimp only; split_ifs with h
      · exact h ▸ hw₀_rk
      · exact hf'_rk ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
    · intro u₁ u₂ heq
      dsimp only at heq
      by_cases h1 : u₁.1 = u₀ <;> by_cases h2 : u₂.1 = u₀
      · exact Subtype.ext (h1.trans h2.symm)
      · rw [dif_pos h1, dif_neg h2] at heq
        exfalso
        exact hw₀_unused (Finset.mem_image.mpr ⟨⟨u₂.1, Finset.mem_erase.mpr ⟨h2, u₂.2⟩⟩,
          Finset.mem_attach _ _, heq.symm⟩)
      · rw [dif_neg h1, dif_pos h2] at heq
        exfalso
        exact hw₀_unused (Finset.mem_image.mpr ⟨⟨u₁.1, Finset.mem_erase.mpr ⟨h1, u₁.2⟩⟩,
          Finset.mem_attach _ _, heq⟩)
      · rw [dif_neg h1, dif_neg h2] at heq
        have hsubeq : (⟨u₁.1, Finset.mem_erase.mpr ⟨h1, u₁.2⟩⟩ : {u // u ∈ S₁'}) =
            ⟨u₂.1, Finset.mem_erase.mpr ⟨h2, u₂.2⟩⟩ := hf'_inj heq
        exact Subtype.ext (congrArg (Subtype.val : {u // u ∈ S₁'} → V) hsubeq)

/-- Maximal matching supported inside a vertex subset `R : Finset V`: no two distinct unmatched
vertices in `R` are adjacent in `G`. -/
private lemma exists_max_matching_in {G : SimpleGraph V} [DecidableRel G.Adj] (R : Finset V) :
    ∃ μ : Matching V, IsAcceptable G μ ∧
      (∀ x, μ.val x ≠ x → x ∈ R) ∧
      (∀ u ∈ R, ∀ v ∈ R, μ.val u = u → μ.val v = v → ¬ G.Adj u v) := by
  classical
  let Good : Matching V → Prop := fun μ ↦ IsAcceptable G μ ∧ (∀ x, μ.val x ≠ x → x ∈ R)
  let f : Matching V → ℕ := fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching V)).filter Good).Nonempty :=
    ⟨emptyMatching V, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ, hμ_mem, hμ_max⟩ := Finset.exists_max_image _ f hne
  have hgood := (Finset.mem_filter.mp hμ_mem).2
  refine ⟨μ, hgood.1, hgood.2, ?_⟩
  intro u huR v hvR hfu hfv huv
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hother : ∀ x, x ≠ u → x ≠ v → μ.val x ≠ u ∧ μ.val x ≠ v := by
    intro x hxu hxv
    refine ⟨fun h ↦ hxu ?_, fun h ↦ hxv ?_⟩
    · have := μ.2 x; rw [h, hfu] at this; exact this.symm
    · have := μ.2 x; rw [h, hfv] at this; exact this.symm
  let ν : Equiv.Perm V := Equiv.swap u v * μ.val
  have hνu : ν u = v := by show Equiv.swap u v (μ.val u) = v; rw [hfu, Equiv.swap_apply_left]
  have hνv : ν v = u := by show Equiv.swap u v (μ.val v) = u; rw [hfv, Equiv.swap_apply_right]
  have hνx : ∀ x, x ≠ u → x ≠ v → ν x = μ.val x := fun x hxu hxv ↦ by
    show Equiv.swap u v (μ.val x) = μ.val x
    exact Equiv.swap_apply_of_ne_of_ne (hother x hxu hxv).1 (hother x hxu hxv).2
  have hνinv : Function.Involutive ν := by
    intro x
    by_cases hxu : x = u
    · rw [hxu, hνu, hνv]
    by_cases hxv : x = v
    · rw [hxv, hνv, hνu]
    rw [hνx x hxu hxv, hνx _ (hother x hxu hxv).1 (hother x hxu hxv).2, μ.2]
  let μ' : Matching V := ⟨ν, hνinv⟩
  have hgood' : Good μ' := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · show ν x = x ∨ G.Adj x (ν x)
      by_cases hxu : x = u
      · right; rw [hxu, hνu]; exact huv
      by_cases hxv : x = v
      · right; rw [hxv, hνv]; exact huv.symm
      rw [hνx x hxu hxv]; exact hgood.1 x
    · by_cases hxu : x = u
      · exact hxu ▸ huR
      by_cases hxv : x = v
      · exact hxv ▸ hvR
      change ν x ≠ x at hx; rw [hνx x hxu hxv] at hx
      exact hgood.2 x hx
  have hsub : (Finset.univ.filter fun x ↦ μ.val x ≠ x) ⊂
      (Finset.univ.filter fun x ↦ μ'.val x ≠ x) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show ν u ≠ u; rw [hνu]; exact hne_uv.symm⟩,
        fun h ↦ (Finset.mem_filter.mp h).2 hfu⟩
    · intro x hx
      have hxm := (Finset.mem_filter.mp hx).2
      have hxu : x ≠ u := fun h ↦ hxm (h ▸ hfu)
      have hxv : x ≠ v := fun h ↦ hxm (h ▸ hfv)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show ν x ≠ x; rw [hνx x hxu hxv]; exact hxm
  have hlt := Finset.card_lt_card hsub
  have hle : (Finset.univ.filter fun x ↦ μ'.val x ≠ x).card ≤ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card :=
    hμ_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)
  omega

omit [Fintype V] in
/-- Combine a matching `μ₀` supported on `S₀`, an injective matching `f : S₁ → V \ S`, and a
matching `μ₂` supported on `V \ (S ∪ im f)` into a single acceptable matching on `V`. -/
private lemma combine_three_matchings {G : SimpleGraph V} [DecidableRel G.Adj]
    {S S₀ S₁ : Finset V} (hunion : S₀ ∪ S₁ = S) (hdisj : Disjoint S₀ S₁)
    (μ₀ : Matching V) (hμ₀_acc : IsAcceptable G μ₀) (hμ₀_supp : ∀ x, μ₀.val x ≠ x → x ∈ S₀)
    (hμ₀_onS₀ : ∀ x ∈ S₀, μ₀.val x ≠ x)
    (f : {u // u ∈ S₁} → V) (hf_out : ∀ u, f u ∉ S) (hf_adj : ∀ u, G.Adj u.1 (f u))
    (hf_inj : Function.Injective f)
    (μ₂ : Matching V) (hμ₂_acc : IsAcceptable G μ₂)
    (hμ₂_supp : ∀ x, μ₂.val x ≠ x → x ∉ S ∧ x ∉ S₁.attach.image f) :
    ∃ μ : Matching V, IsAcceptable G μ ∧
      (∀ x ∈ S₀, μ.val x = μ₀.val x) ∧
      (∀ u : {u // u ∈ S₁}, μ.val u.1 = f u) ∧
      (∀ u : {u // u ∈ S₁}, μ.val (f u) = u.1) ∧
      (∀ x, x ∉ S → x ∉ S₁.attach.image f → μ.val x = μ₂.val x) := by
  classical
  let imF : Finset V := S₁.attach.image f
  have hμ₀_pres : ∀ x ∈ S₀, μ₀.val x ∈ S₀ := fun x hx ↦
    hμ₀_supp (μ₀.val x) (fun h ↦ hμ₀_onS₀ x hx (by rw [μ₀.2 x] at h; exact h.symm))
  have hμ₂_pres : ∀ x, x ∉ S → x ∉ imF → μ₂.val x ∉ S ∧ μ₂.val x ∉ imF := by
    intro x hxS hxF
    by_cases hfix : μ₂.val x = x
    · rw [hfix]; exact ⟨hxS, hxF⟩
    · exact hμ₂_supp (μ₂.val x) (fun h ↦ hfix (by rw [μ₂.2 x] at h; exact h.symm))
  -- Define raw function `g : V → V`.
  let g : V → V := fun x ↦
    if hx0 : x ∈ S₀ then μ₀.val x
    else if hx1 : x ∈ S₁ then f ⟨x, hx1⟩
    else if hxF : x ∈ imF then (Finset.mem_image.mp hxF).choose.1
    else μ₂.val x
  have hg_S₀ : ∀ x ∈ S₀, g x = μ₀.val x := fun x hx ↦ by simp only [g, dif_pos hx]
  have hg_S₁ : ∀ u : {u // u ∈ S₁}, g u.1 = f u := fun u ↦ by
    have hnot0 : u.1 ∉ S₀ := Finset.disjoint_right.mp hdisj u.2
    simp only [g, dif_neg hnot0, dif_pos u.2]
  have hg_imF : ∀ u : {u // u ∈ S₁}, g (f u) = u.1 := fun u ↦ by
    have hnotS : f u ∉ S := hf_out u
    have hnot0 : f u ∉ S₀ := fun h ↦ hnotS (hunion ▸ Finset.mem_union_left S₁ h)
    have hnot1 : f u ∉ S₁ := fun h ↦ hnotS (hunion ▸ Finset.mem_union_right S₀ h)
    have hmemF : f u ∈ imF := Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩
    simp only [g, dif_neg hnot0, dif_neg hnot1, dif_pos hmemF]
    have hspec := (Finset.mem_image.mp hmemF).choose_spec.2
    exact congrArg Subtype.val (hf_inj hspec)
  have hg_R : ∀ x, x ∉ S → x ∉ imF → g x = μ₂.val x := fun x hxS hxF ↦ by
    have hnot0 : x ∉ S₀ := fun h ↦ hxS (hunion ▸ Finset.mem_union_left S₁ h)
    have hnot1 : x ∉ S₁ := fun h ↦ hxS (hunion ▸ Finset.mem_union_right S₀ h)
    simp only [g, dif_neg hnot0, dif_neg hnot1, dif_neg hxF]
  have hg_inv : Function.Involutive g := by
    intro x
    by_cases hx0 : x ∈ S₀
    · rw [hg_S₀ x hx0, hg_S₀ _ (hμ₀_pres x hx0), μ₀.2 x]
    · by_cases hx1 : x ∈ S₁
      · rw [hg_S₁ ⟨x, hx1⟩, hg_imF ⟨x, hx1⟩]
      · by_cases hxF : x ∈ imF
        · rcases Finset.mem_image.mp hxF with ⟨u, _, rfl⟩
          rw [hg_imF u, hg_S₁ u]
        · have hxS : x ∉ S := by rw [← hunion, Finset.mem_union]; tauto
          have hpres := hμ₂_pres x hxS hxF
          rw [hg_R x hxS hxF, hg_R _ hpres.1 hpres.2, μ₂.2 x]
  let μ : Matching V := ⟨hg_inv.toPerm g, hg_inv⟩
  refine ⟨μ, ?_, hg_S₀, hg_S₁, hg_imF, hg_R⟩
  intro x
  show g x = x ∨ G.Adj x (g x)
  by_cases hx0 : x ∈ S₀
  · rw [hg_S₀ x hx0]; exact hμ₀_acc x
  · by_cases hx1 : x ∈ S₁
    · right; rw [hg_S₁ ⟨x, hx1⟩]; exact hf_adj ⟨x, hx1⟩
    · by_cases hxF : x ∈ imF
      · rcases Finset.mem_image.mp hxF with ⟨u, _, rfl⟩
        right; rw [hg_imF u]; exact (hf_adj u).symm
      · have hxS : x ∉ S := by rw [← hunion, Finset.mem_union]; tauto
        rw [hg_R x hxS hxF]; exact hμ₂_acc x

/-- **Master Degree-Exceedance Bound (Theorem 51a):**
if `k ≥ 1` and the set `S = {v : k < G.degree v}` satisfies `3 * S.card ≤ 2 * k + 2`,
then `GraphBound G k` (every preference profile on `G` has a `k`-stable matching). -/
theorem graphBound_of_card_deg_gt {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ}
    (hcard : 3 * (Finset.univ.filter fun v : V ↦ k < G.degree v).card ≤ 2 * k + 2) :
    GraphBound G k := by
  classical
  intro p
  let S : Finset V := Finset.univ.filter fun v ↦ k < G.degree v
  have hS_deg : ∀ u ∈ S, k < G.degree u := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hnotS_deg : ∀ u, u ∉ S → G.degree u ≤ k := fun u hu ↦ by
    have : ¬ k < G.degree u := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    omega
  obtain ⟨μ₀, hμ₀_acc, hμ₀_supp, hμ₀_rk, hμ₀_max⟩ := exists_max_mutual_topK_in p k S
  let S₀ : Finset V := S.filter fun x ↦ μ₀.val x ≠ x
  let S₁ : Finset V := S.filter fun x ↦ μ₀.val x = x
  have hunion : S₀ ∪ S₁ = S := by
    ext x; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro x h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hS_card_eq : S₀.card + S₁.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hScard : 3 * S.card ≤ 2 * k + 2 := hcard
  have hbound : 2 * S₀.card + 3 * S₁.card ≤ 2 * k + 2 := by omega
  obtain ⟨f, hf_out, hf_adj, hf_rk, hf_inj⟩ :=
    exists_inj_match_outside p S hS_deg S₁.card S₀ S₁ rfl hunion hdisj
      (fun u hu v hv huv ↦ hμ₀_max u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv) hbound
  let imF : Finset V := S₁.attach.image f
  let R : Finset V := Finset.univ.filter fun x ↦ x ∉ S ∧ x ∉ imF
  obtain ⟨μ₂, hμ₂_acc, hμ₂_supp, hμ₂_max⟩ := exists_max_matching_in (G := G) R
  obtain ⟨μ, hμ_acc, hμ_S₀, hμ_S₁, hμ_imF, hμ_R⟩ := combine_three_matchings
    hunion hdisj μ₀ hμ₀_acc
    (fun x hx ↦ Finset.mem_filter.mpr ⟨hμ₀_supp x hx, hx⟩)
    (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    f hf_out hf_adj hf_inj μ₂ hμ₂_acc
    (fun x hx ↦ (Finset.mem_filter.mp (hμ₂_supp x hx)).2)
  refine ⟨μ, hμ_acc, ?_⟩
  intro x y ⟨hxy, hne, hrx, hry⟩
  -- Every vertex in `S` has rank `≤ k`, and every matched vertex outside `S` has rank `≤ deg ≤ k`.
  have hrank_le_k_of_S : ∀ v ∈ S, p.rank v (μ.val v) ≤ k := by
    intro v hv
    rw [← hunion, Finset.mem_union] at hv
    rcases hv with hv0 | hv1
    · rw [hμ_S₀ v hv0]; exact hμ₀_rk v (Finset.mem_filter.mp hv0).2
    · rw [hμ_S₁ ⟨v, hv1⟩]; exact hf_rk ⟨v, hv1⟩
  have hrank_le_k_of_matched_notS : ∀ v, v ∉ S → μ.val v ≠ v → p.rank v (μ.val v) ≤ k := by
    intro v hvS hmv
    have hadj : G.Adj v (μ.val v) := (hμ_acc v).resolve_left hmv
    exact le_trans (p.rank_le v (μ.val v) hadj) (hnotS_deg v hvS)
  have hno_block_S : ∀ u v, G.Adj u v → u ∈ S → ¬ (p.rank u v + k ≤ p.rank u (μ.val u)) := by
    intro u v huv huS hle
    have := hrank_le_k_of_S u huS
    have := p.rank_pos u v huv
    omega
  by_cases hxS : x ∈ S
  · exact hno_block_S x y hxy hxS hrx
  by_cases hyS : y ∈ S
  · exact hno_block_S y x hxy.symm hyS hry
  by_cases hmx : μ.val x ≠ x
  · have := hrank_le_k_of_matched_notS x hxS hmx
    have := p.rank_pos x y hxy
    omega
  by_cases hmy : μ.val y ≠ y
  · have := hrank_le_k_of_matched_notS y hyS hmy
    have := p.rank_pos y x hxy.symm
    omega
  push_neg at hmx hmy
  -- Both `x, y ∉ S` are fixed by `μ`, hence neither is in `imF`, so both are in `R` and fixed by `μ₂`.
  have hxF : x ∉ imF := by
    intro hxF
    rcases Finset.mem_image.mp hxF with ⟨u, _, rfl⟩
    have := hμ_imF u
    have hneq : u.1 ≠ f u := fun h ↦ hf_out u (h ▸ hunion ▸ Finset.mem_union_right S₀ u.2)
    exact hneq (this.symm.trans hmx)
  have hyF : y ∉ imF := by
    intro hyF
    rcases Finset.mem_image.mp hyF with ⟨u, _, rfl⟩
    have := hμ_imF u
    have hneq : u.1 ≠ f u := fun h ↦ hf_out u (h ▸ hunion ▸ Finset.mem_union_right S₀ u.2)
    exact hneq (this.symm.trans hmy)
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxS, hxF⟩
  have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS, hyF⟩
  have hfx₂ : μ₂.val x = x := (hμ_R x hxS hxF).symm.trans hmx
  have hfy₂ : μ₂.val y = y := (hμ_R y hyS hyF).symm.trans hmy
  exact hμ₂_max x hxR y hyR hfx₂ hfy₂ hxy

/-- Threshold form of `graphBound_of_card_deg_gt`. -/
theorem graphThreshold_le_of_card_deg_gt {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hcard : 3 * (Finset.univ.filter fun v : V ↦ k < G.degree v).card ≤ 2 * k + 2) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_card_deg_gt hcard)

/-- **Edge-count quadratic threshold bound (Theorem 51b):**
for any `k : ℕ`, if `6 * |E(G)| < (2 * k + 3) * (k + 1)`, then `GraphBound G k`. -/
theorem graphBound_of_card_edgeFinset_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ}
    (hedge : 6 * G.edgeFinset.card < (2 * k + 3) * (k + 1)) :
    GraphBound G k := by
  classical
  apply graphBound_of_card_deg_gt
  by_contra hlt
  push_neg at hlt
  let S : Finset V := Finset.univ.filter fun v ↦ k < G.degree v
  have hsum_S : S.card * (k + 1) ≤ ∑ v ∈ S, G.degree v := by
    calc S.card * (k + 1) = ∑ _v ∈ S, (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hsum_all : ∑ v ∈ S, G.degree v ≤ 2 * G.edgeFinset.card := by
    calc ∑ v ∈ S, G.degree v ≤ ∑ v : V, G.degree v :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have h3 : (2 * k + 3) * (k + 1) ≤ 3 * (S.card * (k + 1)) := by
    have hge : 2 * k + 3 ≤ 3 * S.card := by change 2 * k + 2 < 3 * S.card at hlt; omega
    calc (2 * k + 3) * (k + 1) ≤ (3 * S.card) * (k + 1) := Nat.mul_le_mul_right (k + 1) hge
      _ = 3 * (S.card * (k + 1)) := by ring
  omega

/-- **Exact `O(m^{1/2})` polynomial law for edge count (Theorem 51b):**
every finite simple graph `G` with `2 ≤ graphThreshold G` satisfies
`2 * (graphThreshold G)^2 + graphThreshold G ≤ 6 * |E(G)|`. -/
theorem two_mul_graphThreshold_sq_add_le_six_mul_edges {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK : 2 ≤ graphThreshold G) :
    2 * (graphThreshold G) ^ 2 + graphThreshold G ≤ 6 * G.edgeFinset.card := by
  by_contra hlt
  push_neg at hlt
  let k := graphThreshold G - 1
  have hk1 : 1 ≤ k := by omega
  have hK_eq : graphThreshold G = k + 1 := by omega
  have hedge : 6 * G.edgeFinset.card < (2 * k + 3) * (k + 1) := by
    rw [hK_eq] at hlt
    nlinarith
  have hgb : GraphBound G k := graphBound_of_card_edgeFinset_sq hedge
  have hle : graphThreshold G ≤ k := graphThreshold_le hk1 hgb
  omega

/-- Clean `O(m^{1/2})` square-root form: `2 ≤ graphThreshold G → (graphThreshold G)^2 < 3 * |E(G)|`. -/
theorem graphThreshold_sq_lt_three_mul_edges {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK : 2 ≤ graphThreshold G) :
    (graphThreshold G) ^ 2 < 3 * G.edgeFinset.card := by
  have h := two_mul_graphThreshold_sq_add_le_six_mul_edges hK
  omega

/-- **Exact low-edge jump 1:** every graph with at most `2` edges has `graphThreshold G = 1`
(sharp at `K_3`, `3` edges, `K(K_3) = 2`). -/
theorem graphThreshold_eq_one_of_card_edgeFinset_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.edgeFinset.card ≤ 2) : graphThreshold G = 1 := by
  classical
  have hempty : twoCore G = ∅ := by
    by_contra hne
    have hpos : (twoCore G).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v₀, hv₀⟩ := hpos
    have hdeg₀ : 2 ≤ ((twoCore G).filter (G.Adj v₀)).card := two_le_twoCoreDeg_of_mem hv₀
    have hcard_ge : 3 ≤ (twoCore G).card := by
      have hsub : insert v₀ ((twoCore G).filter (G.Adj v₀)) ⊆ twoCore G :=
        Finset.insert_subset hv₀ (Finset.filter_subset _ _)
      have hnot : v₀ ∉ (twoCore G).filter (G.Adj v₀) := fun hm ↦
        G.loopless v₀ (Finset.mem_filter.mp hm).2
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at this
      omega
    have hsum : 2 * (twoCore G).card ≤ ∑ v ∈ twoCore G, G.degree v := by
      calc 2 * (twoCore G).card = ∑ _v ∈ twoCore G, 2 := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v ∈ twoCore G, G.degree v := Finset.sum_le_sum fun v hv ↦ by
            have h1 : 2 ≤ ((twoCore G).filter (G.Adj v)).card := two_le_twoCoreDeg_of_mem hv
            have h2 : ((twoCore G).filter (G.Adj v)).card ≤ G.degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card fun w hw ↦
                (SimpleGraph.mem_neighborFinset G v w).mpr (Finset.mem_filter.mp hw).2
            omega
    have hsum_all : ∑ v ∈ twoCore G, G.degree v ≤ 2 * G.edgeFinset.card := by
      calc ∑ v ∈ twoCore G, G.degree v ≤ ∑ v : V, G.degree v :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    omega
  have hle1 : graphThreshold G ≤ 1 :=
    graphThreshold_le (le_refl 1) (graphBound_one_of_twoCore_eq_empty hempty)
  exact le_antisymm hle1 (Nat.succ_le_of_lt (graphThreshold_spec G).1)

/-- **Exact low-edge jump 2:** every graph with at most `9` edges satisfies `GraphBound G 2`
(sharp at `K_5`, which has `10` edges and `K(K_5) = 3`). -/
theorem graphBound_two_of_card_edgeFinset_le_nine {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.edgeFinset.card ≤ 9) : GraphBound G 2 := by
  classical
  let C : Finset V := twoCore G
  let H : Finset V := C.filter fun v ↦ 4 ≤ twoCoreDeg G v
  -- Sum of `twoCoreDeg` over `C` equals `2 * |E(G[C])| ≤ 2 * |E(G)| ≤ 18`.
  have hdeg_le : ∀ v ∈ C, twoCoreDeg G v ≤ G.degree v := fun v _ ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun w hw ↦
      (SimpleGraph.mem_neighborFinset G v w).mpr (Finset.mem_filter.mp hw).2
  have hsum_deg_C : ∑ v ∈ C, twoCoreDeg G v ≤ 2 * G.edgeFinset.card := by
    calc ∑ v ∈ C, twoCoreDeg G v ≤ ∑ v ∈ C, G.degree v := Finset.sum_le_sum hdeg_le
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  -- Every vertex in `C` has `twoCoreDeg ≥ 2`.
  have hC_ge2 : ∀ v ∈ C, 2 ≤ twoCoreDeg G v := fun v hv ↦ two_le_twoCoreDeg_of_mem hv
  -- Helper: if `∑ v ∈ C, twoCoreDeg G v = 2 * G.edgeFinset.card`, then every edge of `G` has both
  -- endpoints in `C`.
  have hedge_in_C_of_eq : ∑ v ∈ C, twoCoreDeg G v = 2 * G.edgeFinset.card →
      ∀ u v, G.Adj u v → u ∈ C ∧ v ∈ C := by
    intro heq u v huv
    have hsum_eq : ∑ x ∈ C, G.degree x = ∑ x : V, G.degree x := by
      have h1 : ∑ x ∈ C, twoCoreDeg G x ≤ ∑ x ∈ C, G.degree x := Finset.sum_le_sum hdeg_le
      have h2 : ∑ x ∈ C, G.degree x ≤ ∑ x : V, G.degree x :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      have h3 := G.sum_degrees_eq_twice_card_edges
      omega
    have hout_zero : ∀ x, x ∉ C → G.degree x = 0 := by
      intro x hx
      have hsub : ∑ y ∈ Finset.univ \ C, G.degree y = 0 := by
        have hsplit : ∑ y ∈ C, G.degree y + ∑ y ∈ Finset.univ \ C, G.degree y =
            ∑ y : V, G.degree y := Finset.sum_add_sum_compl C _
        omega
      have hx_mem : x ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx_mem).trans hsub.le)
    have hdu : 0 < G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv⟩
    have hdv : 0 < G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm⟩
    exact ⟨by_contra fun hnu ↦ by have := hout_zero u hnu; omega,
           by_contra fun hnv ↦ by have := hout_zero v hnv; omega⟩
  -- Helper: double-counting `∑_{v ∈ H} twoCoreDeg G v` vs `∑_{v ∈ C \ H} twoCoreDeg G v` shows
  -- when `C \ H` is independent (given all edges lie in `C`), `H` is a vertex cover of `G`.
  have hsplit_C : ∑ v ∈ C, twoCoreDeg G v =
      ∑ v ∈ H, twoCoreDeg G v + ∑ v ∈ C \ H, twoCoreDeg G v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hH_sub_C : H ⊆ C := Finset.filter_subset _ _
  -- Case split on `H.card`.
  by_cases hH1 : H.card ≤ 1
  · -- At most 1 vertex in `H`: color all of `H` `true` (`false` empty) and apply Theorem 50.
    refine graphBound_of_twoCore_highDeg_bipartite_asym (k := 2) (le_refl 2) (fun _ ↦ true) ?_ ?_
    · intro u hu v hv huv hdu hdv
      have huH : u ∈ H := Finset.mem_filter.mpr ⟨hu, hdu⟩
      have hvH : v ∈ H := Finset.mem_filter.mpr ⟨hv, hdv⟩
      have hne : u ≠ v := G.ne_of_adj huv
      have h2 : 2 ≤ H.card := by
        have hsub : ({u, v} : Finset V) ⊆ H := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact huH
          · rw [Finset.mem_singleton.mp hx']; exact hvH
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at this; exact this
      omega
    · intro _ _ _ hf; exact Bool.noConfusion hf
  by_cases hH2 : H.card = 2
  · obtain ⟨a, b, hab, hHab⟩ := Finset.card_eq_two.mp hH2
    have haH : a ∈ H := hHab ▸ Finset.mem_insert_self a {b}
    have hbH : b ∈ H := hHab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have haC : a ∈ C := hH_sub_C haH
    have hbC : b ∈ C := hH_sub_C hbH
    have hda4 : 4 ≤ twoCoreDeg G a := (Finset.mem_filter.mp haH).2
    have hdb4 : 4 ≤ twoCoreDeg G b := (Finset.mem_filter.mp hbH).2
    by_cases hadj : ¬ G.Adj a b
    · -- Non-adjacent: color both `true`.
      refine graphBound_of_twoCore_highDeg_bipartite_asym (k := 2) (le_refl 2) (fun _ ↦ true) ?_ ?_
      · intro u hu v hv huv hdu hdv
        have huH : u ∈ ({a, b} : Finset V) := hHab ▸ Finset.mem_filter.mpr ⟨hu, hdu⟩
        have hvH : v ∈ ({a, b} : Finset V) := hHab ▸ Finset.mem_filter.mpr ⟨hv, hdv⟩
        rcases Finset.mem_insert.mp huH with rfl | hu' <;>
        rcases Finset.mem_insert.mp hvH with rfl | hv'
        · exact absurd huv (G.loopless _)
        · rw [Finset.mem_singleton.mp hv'] at huv; exact absurd huv hadj
        · rw [Finset.mem_singleton.mp hu'] at huv; exact absurd huv.symm hadj
        · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at huv
          exact absurd huv (G.loopless _)
      · intro _ _ _ hf; exact Bool.noConfusion hf
    push_neg at hadj
    by_cases hda5 : twoCoreDeg G a ≤ 4
    · -- Color `a ↦ false`, `b ↦ true`.
      refine graphBound_of_twoCore_highDeg_bipartite_asym (k := 2) (le_refl 2)
        (fun x ↦ if x = a then false else true) ?_ ?_
      · intro u hu v hv huv hdu hdv
        have huH : u ∈ ({a, b} : Finset V) := hHab ▸ Finset.mem_filter.mpr ⟨hu, hdu⟩
        have hvH : v ∈ ({a, b} : Finset V) := hHab ▸ Finset.mem_filter.mpr ⟨hv, hdv⟩
        rcases Finset.mem_insert.mp huH with rfl | hu' <;>
        rcases Finset.mem_insert.mp hvH with rfl | hv'
        · exact absurd huv (G.loopless _)
        · rw [Finset.mem_singleton.mp hv']; simp [hab.symm]
        · rw [Finset.mem_singleton.mp hu']; simp [hab.symm]
        · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at huv
          exact absurd huv (G.loopless _)
      · intro v _ _ hf
        dsimp only at hf
        by_cases hv : v = a
        · exact hv ▸ hda5
        · simp [hv] at hf
    by_cases hdb5 : twoCoreDeg G b ≤ 4
    · -- Color `b ↦ false`, `a ↦ true`.
      refine graphBound_of_twoCore_highDeg_bipartite_asym (k := 2) (le_refl 2)
        (fun x ↦ if x = b then false else true) ?_ ?_
      · intro u hu v hv huv hdu hdv
        have huH : u ∈ ({a, b} : Finset V) := hHab ▸ Finset.mem_filter.mpr ⟨hu, hdu⟩
        have hvH : v ∈ ({a, b} : Finset V) := hHab ▸ Finset.mem_filter.mpr ⟨hv, hdv⟩
        rcases Finset.mem_insert.mp huH with rfl | hu' <;>
        rcases Finset.mem_insert.mp hvH with rfl | hv'
        · exact absurd huv (G.loopless _)
        · rw [Finset.mem_singleton.mp hv']; simp [hab]
        · rw [Finset.mem_singleton.mp hu']; simp [hab]
        · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at huv
          exact absurd huv (G.loopless _)
      · intro v _ _ hf
        dsimp only at hf
        by_cases hv : v = b
        · exact hv ▸ hdb5
        · simp [hv] at hf
    -- Both `a, b` have `twoCoreDeg ≥ 5`: forces `|C| = 6`, all edges inside `C`, and `H = {a, b}`
    -- is a vertex cover of size `2 ≤ 3`!
    have hC_ge6 : 6 ≤ C.card := by
      have hsub : insert a (C.filter (G.Adj a)) ⊆ C :=
        Finset.insert_subset haC (Finset.filter_subset _ _)
      have hnot : a ∉ C.filter (G.Adj a) := fun hm ↦ G.loopless a (Finset.mem_filter.mp hm).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hle
      have : 5 ≤ (C.filter (G.Adj a)).card := by change 5 ≤ twoCoreDeg G a; omega
      omega
    have hsum_H : 10 ≤ ∑ v ∈ H, twoCoreDeg G v := by
      rw [hHab, Finset.sum_pair hab]; omega
    have hsum_rest : 2 * (C \ H).card ≤ ∑ v ∈ C \ H, twoCoreDeg G v := by
      calc 2 * (C \ H).card = ∑ _v ∈ C \ H, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v ∈ C \ H, twoCoreDeg G v :=
            Finset.sum_le_sum fun v hv ↦ hC_ge2 v (Finset.mem_sdiff.mp hv).1
    have hCH_card : (C \ H).card = C.card - 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub_C, hH2]
    have hsum_eq18 : ∑ v ∈ C, twoCoreDeg G v = 2 * G.edgeFinset.card := by omega
    have hC6 : C.card = 6 := by omega
    have hsum_H_pair : ∑ v ∈ H, twoCoreDeg G v = twoCoreDeg G a + twoCoreDeg G b := by
      rw [hHab, Finset.sum_pair hab]
    have hda_eq5 : twoCoreDeg G a = 5 := by omega
    have hdb_eq5 : twoCoreDeg G b = 5 := by omega
    have hrest_deg2 : ∀ v ∈ C \ H, twoCoreDeg G v = 2 := by
      intro v hv
      by_contra hne
      have hge3 : 3 ≤ twoCoreDeg G v := by have := hC_ge2 v (Finset.mem_sdiff.mp hv).1; omega
      have hstrict : 2 * (C \ H).card < ∑ x ∈ C \ H, twoCoreDeg G x := by
        have hconst : 2 * (C \ H).card = ∑ _x ∈ C \ H, 2 := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        rw [hconst]
        exact Finset.sum_lt_sum (fun x hx ↦ hC_ge2 x (Finset.mem_sdiff.mp hx).1) ⟨v, hv, by omega⟩
      omega
    -- Every `v ∈ C \ H` is adjacent to both `a` and `b` (since `a, b` each have degree `5` in `6`-vertex `C`).
    have ha_all : ∀ x ∈ C, x ≠ a → G.Adj a x := by
      intro x hx hxa
      have hsub : C.filter (G.Adj a) ⊆ C.erase a := fun y hy ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm, (Finset.mem_filter.mp hy).1⟩
      have hcard_eq : (C.filter (G.Adj a)).card = (C.erase a).card := by
        rw [Finset.card_erase_of_mem haC, hC6]; exact hda_eq5
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      exact (Finset.mem_filter.mp (heq ▸ Finset.mem_erase.mpr ⟨hxa, hx⟩)).2
    have hb_all : ∀ x ∈ C, x ≠ b → G.Adj b x := by
      intro x hx hxb
      have hsub : C.filter (G.Adj b) ⊆ C.erase b := fun y hy ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm, (Finset.mem_filter.mp hy).1⟩
      have hcard_eq : (C.filter (G.Adj b)).card = (C.erase b).card := by
        rw [Finset.card_erase_of_mem hbC, hC6]; exact hdb_eq5
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      exact (Finset.mem_filter.mp (heq ▸ Finset.mem_erase.mpr ⟨hxb, hx⟩)).2
    refine graphBound_two_of_vertexCover_le_three G H ?_ (by omega)
    intro u v huv
    obtain ⟨huC, hvC⟩ := hedge_in_C_of_eq hsum_eq18 u v huv
    by_contra hneither
    push_neg at hneither
    have huCH : u ∈ C \ H := Finset.mem_sdiff.mpr ⟨huC, hneither.1⟩
    have hua : u ≠ a := fun h ↦ hneither.1 (h ▸ haH)
    have hub : u ≠ b := fun h ↦ hneither.1 (h ▸ hbH)
    have hv_notH : v ≠ a ∧ v ≠ b := ⟨fun h ↦ hneither.2 (h ▸ haH), fun h ↦ hneither.2 (h ▸ hbH)⟩
    -- Then `u` has 3 distinct neighbors in `C`: `a, b, v`, contradicting `twoCoreDeg G u = 2`!
    have hsub3 : ({a, b, v} : Finset V) ⊆ C.filter (G.Adj u) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨haC, (ha_all u huC hua).symm⟩
      · exact Finset.mem_filter.mpr ⟨hbC, (hb_all u huC hub).symm⟩
      · exact Finset.mem_filter.mpr ⟨hvC, huv⟩
    have hcard3 : ({a, b, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hv_notH.2.symm]
      simp [hab, hv_notH.1.symm]
    have hle := Finset.card_le_card hsub3
    have hdu2 := hrest_deg2 u huCH
    change (C.filter (G.Adj u)).card = 2 at hdu2
    omega
  -- Now `H.card ≥ 3`.
  have hH3 : 3 ≤ H.card := by omega
  have hH_nonempty : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨h₀, hh₀H⟩ := hH_nonempty
  have hh₀C : h₀ ∈ C := hH_sub_C hh₀H
  have hh₀_deg : 4 ≤ (C.filter (G.Adj h₀)).card := (Finset.mem_filter.mp hh₀H).2
  have hC_ge5 : 5 ≤ C.card := by
    have hsub : insert h₀ (C.filter (G.Adj h₀)) ⊆ C :=
      Finset.insert_subset hh₀C (Finset.filter_subset _ _)
    have hnot : h₀ ∉ C.filter (G.Adj h₀) := fun hm ↦ G.loopless h₀ (Finset.mem_filter.mp hm).2
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  have hsum_H_ge : 4 * H.card ≤ ∑ v ∈ H, twoCoreDeg G v := by
    calc 4 * H.card = ∑ _v ∈ H, 4 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v ∈ H, twoCoreDeg G v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hsum_rest_ge : 2 * (C \ H).card ≤ ∑ v ∈ C \ H, twoCoreDeg G v := by
    calc 2 * (C \ H).card = ∑ _v ∈ C \ H, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v ∈ C \ H, twoCoreDeg G v := Finset.sum_le_sum fun v hv ↦ hC_ge2 v (Finset.mem_sdiff.mp hv).1
  have hCH_card : (C \ H).card = C.card - H.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub_C]
  have hH_le_C : H.card ≤ C.card := Finset.card_le_card hH_sub_C
  -- `2 * C.card + 2 * H.card ≤ ∑ v ∈ C, twoCoreDeg G v ≤ 18`, so `C.card + H.card ≤ 9`,
  -- leaving only `C.card = 5` or `C.card = 6`!
  have hC_le6 : C.card ≤ 6 := by omega
  by_cases hC5 : C.card = 5
  · -- `|C| = 5`: every `v ∈ H` has `twoCoreDeg = 4`, so is adjacent to ALL other vertices of `C`!
    -- Therefore every `x ∈ C \ H` has `twoCoreDeg ≥ H.card ≥ 3`!
    have hH_all : ∀ v ∈ H, ∀ x ∈ C, x ≠ v → G.Adj v x := by
      intro v hv x hx hxv
      have hvC : v ∈ C := hH_sub_C hv
      have hdv : 4 ≤ (C.filter (G.Adj v)).card := (Finset.mem_filter.mp hv).2
      have hsub : C.filter (G.Adj v) ⊆ C.erase v := fun y hy ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm, (Finset.mem_filter.mp hy).1⟩
      have hcard_er : (C.erase v).card = 4 := by rw [Finset.card_erase_of_mem hvC, hC5]
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact (Finset.mem_filter.mp (heq ▸ Finset.mem_erase.mpr ⟨hxv, hx⟩)).2
    have hrest_ge3 : ∀ x ∈ C \ H, 3 ≤ twoCoreDeg G x := by
      intro x hx
      have hxC : x ∈ C := (Finset.mem_sdiff.mp hx).1
      have hxnotH : x ∉ H := (Finset.mem_sdiff.mp hx).2
      have hsub : H ⊆ C.filter (G.Adj x) := fun v hv ↦
        Finset.mem_filter.mpr ⟨hH_sub_C hv, (hH_all v hv x hxC (fun h ↦ hxnotH (h ▸ hv))).symm⟩
      exact le_trans hH3 (Finset.card_le_card hsub)
    have hsum_rest_3 : 3 * (C \ H).card ≤ ∑ v ∈ C \ H, twoCoreDeg G v := by
      calc 3 * (C \ H).card = ∑ _v ∈ C \ H, 3 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v ∈ C \ H, twoCoreDeg G v := Finset.sum_le_sum hrest_ge3
    -- `4 * H.card + 3 * (5 - H.card) = 15 + H.card ≤ 18`, so `H.card = 3`, sum = 18 = `2 * |E(G)|`!
    have hH_eq3 : H.card = 3 := by omega
    have hsum_eq18 : ∑ v ∈ C, twoCoreDeg G v = 2 * G.edgeFinset.card := by omega
    -- Also `C \ H` has `2` distinct vertices `{x, y}` of `twoCoreDeg = 3`, so they CANNOT be adjacent
    -- (else each would have degree `3 + 1 = 4`!). Hence `H` is a vertex cover of size `3`!
    have hrest_eq3 : ∀ x ∈ C \ H, twoCoreDeg G x = 3 := by
      intro x hx
      by_contra hne
      have hge4 : 4 ≤ twoCoreDeg G x := by have := hrest_ge3 x hx; omega
      have hstrict : 3 * (C \ H).card < ∑ y ∈ C \ H, twoCoreDeg G y := by
        have hconst : 3 * (C \ H).card = ∑ _y ∈ C \ H, 3 := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        rw [hconst]
        exact Finset.sum_lt_sum hrest_ge3 ⟨x, hx, by omega⟩
      omega
    refine graphBound_two_of_vertexCover_le_three G H ?_ (by omega)
    intro u v huv
    obtain ⟨huC, hvC⟩ := hedge_in_C_of_eq hsum_eq18 u v huv
    by_contra hneither
    push_neg at hneither
    have huCH : u ∈ C \ H := Finset.mem_sdiff.mpr ⟨huC, hneither.1⟩
    have hsub : insert v H ⊆ C.filter (G.Adj u) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxH
      · exact Finset.mem_filter.mpr ⟨hvC, huv⟩
      · exact Finset.mem_filter.mpr ⟨hH_sub_C hxH,
          (hH_all x hxH u huC (fun h ↦ hneither.1 (h ▸ hxH))).symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hneither.2, hH_eq3] at hle
    have hdu3 := hrest_eq3 u huCH
    change (C.filter (G.Adj u)).card = 3 at hdu3
    omega
  · -- `|C| = 6`: `|H| = 3`, all equalities hold (`|E(G)| = 9`, all edges in `C`, every `v ∈ H` has
    -- `twoCoreDeg = 4`, every `x ∈ C \ H` has `twoCoreDeg = 2`). Count edges between `H` and `C \ H`:
    -- each `v ∈ H` has at most `2` neighbors in `H` (`|H| = 3`), hence at least `2` neighbors in `C \ H`,
    -- giving `≥ 6` cross-edges = `∑_{x ∈ C \ H} twoCoreDeg G x`, so `C \ H` is independent!
    have hC6 : C.card = 6 := by omega
    have hH_eq3 : H.card = 3 := by omega
    have hsum_eq18 : ∑ v ∈ C, twoCoreDeg G v = 2 * G.edgeFinset.card := by omega
    have hsum_rest_eq6 : ∑ x ∈ C \ H, twoCoreDeg G x = 6 := by omega
    have hcross_ge : ∀ v ∈ H, 2 ≤ ((C \ H).filter (G.Adj v)).card := by
      intro v hv
      have hdv : 4 ≤ (C.filter (G.Adj v)).card := (Finset.mem_filter.mp hv).2
      have hsub : C.filter (G.Adj v) ⊆ (H.erase v) ∪ ((C \ H).filter (G.Adj v)) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwC, hvw⟩
        by_cases hwH : w ∈ H
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hvw).symm, hwH⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwC, hwH⟩, hvw⟩)
      have hle := Finset.card_le_card hsub
      have hun := Finset.card_union_le (H.erase v) ((C \ H).filter (G.Adj v))
      have her : (H.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hH_eq3]
      omega
    -- Double count cross-edges `(v, x) ∈ H × (C \ H)` with `G.Adj v x`.
    have hdouble : ∑ v ∈ H, ((C \ H).filter (G.Adj v)).card =
        ∑ x ∈ C \ H, (H.filter (G.Adj x)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp [G.adj_comm]
    have hsum_cross_ge6 : 6 ≤ ∑ x ∈ C \ H, (H.filter (G.Adj x)).card := by
      rw [← hdouble]
      calc 6 = ∑ _v ∈ H, 2 := by rw [Finset.sum_const, smul_eq_mul, hH_eq3]
        _ ≤ ∑ v ∈ H, ((C \ H).filter (G.Adj v)).card := Finset.sum_le_sum hcross_ge
    have hH_le_C_nbr : ∀ x ∈ C \ H, (H.filter (G.Adj x)).card ≤ twoCoreDeg G x := fun x _ ↦
      Finset.card_le_card (Finset.filter_subset_filter _ hH_sub_C)
    -- Therefore EVERY `x ∈ C \ H` has `(H.filter (G.Adj x)).card = twoCoreDeg G x`, i.e., ALL core
    -- neighbors of `x` lie in `H`!
    refine graphBound_two_of_vertexCover_le_three G H ?_ (by omega)
    intro u v huv
    obtain ⟨huC, hvC⟩ := hedge_in_C_of_eq hsum_eq18 u v huv
    by_contra hneither
    push_neg at hneither
    have huCH : u ∈ C \ H := Finset.mem_sdiff.mpr ⟨huC, hneither.1⟩
    have hlt : (H.filter (G.Adj u)).card < twoCoreDeg G u := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ hH_sub_C)]
      exact ⟨v, Finset.mem_filter.mpr ⟨hvC, huv⟩, fun hm ↦ hneither.2 (Finset.mem_filter.mp hm).1⟩
    have hsum_lt : ∑ x ∈ C \ H, (H.filter (G.Adj x)).card < ∑ x ∈ C \ H, twoCoreDeg G x :=
      Finset.sum_lt_sum hH_le_C_nbr ⟨u, huCH, hlt⟩
    omega

/-- Threshold form of `graphBound_two_of_card_edgeFinset_le_nine`. -/
theorem graphThreshold_le_two_of_card_edgeFinset_le_nine {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.edgeFinset.card ≤ 9) : graphThreshold G ≤ 2 :=
  graphThreshold_le (by omega) (graphBound_two_of_card_edgeFinset_le_nine h)

/-- Helper: edge count of the complete graph `K_N` is `N * (N - 1) / 2`. -/
private lemma card_edgeFinset_top_fin (N : ℕ) :
    (⊤ : SimpleGraph (Fin N)).edgeFinset.card = N * (N - 1) / 2 := by
  have h2 := (⊤ : SimpleGraph (Fin N)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin N, (⊤ : SimpleGraph (Fin N)).degree v = N - 1 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : (⊤ : SimpleGraph (Fin N)).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [SimpleGraph.mem_neighborFinset, ne_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- Helper: `K_N` is connected for `1 ≤ N`. -/
private lemma connected_top_fin {N : ℕ} (hN : 1 ≤ N) :
    (⊤ : SimpleGraph (Fin N)).Connected := by
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable huv

/-- **Matching `Ω(m^{1/2})` lower bound for edge count (Theorem 51c):**
for every `m ≥ 3`, there exists a connected graph `G` (`K_{2r+1}`) with `|E(G)| ≤ m` and
`m < 4 * (graphThreshold G)^2`. Combined with `graphThreshold_sq_lt_three_mul_edges`, this proves
`max { K(G) : |E(G)| ≤ m } = Θ(m^{1/2})`. -/
theorem exists_connected_card_edgeFinset_le_graphThreshold_ge {m : ℕ} (hm : 3 ≤ m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card ≤ m ∧ m < 4 * (graphThreshold G) ^ 2 := by
  by_cases hm10 : m < 10
  · refine ⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance,
      connected_top_fin (by omega), ?_, ?_⟩
    · rw [card_edgeFinset_top_fin]; omega
    · rw [graphThreshold_top_eq (by omega)]; norm_num; omega
  by_cases hm36 : m < 36
  · refine ⟨Fin 5, inferInstance, inferInstance, ⊤, inferInstance,
      connected_top_fin (by omega), ?_, ?_⟩
    · rw [card_edgeFinset_top_fin]; omega
    · rw [graphThreshold_top_eq (by omega)]; norm_num; omega
  -- `m ≥ 36`: choose largest `r ≥ 4` such that `r * (2 * r + 1) ≤ m`.
  have hex : ∃ r : ℕ, 4 ≤ r ∧ r * (2 * r + 1) ≤ m ∧ m < (r + 1) * (2 * (r + 1) + 1) := by
    let S : Finset ℕ := (Finset.range (m + 1)).filter fun r ↦ r * (2 * r + 1) ≤ m
    have h4 : 4 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    let r := S.max' ⟨4, h4⟩
    have hrS : r ∈ S := Finset.max'_mem S ⟨4, h4⟩
    have hr4 : 4 ≤ r := Finset.le_max' S 4 h4
    have hrm : r * (2 * r + 1) ≤ m := (Finset.mem_filter.mp hrS).2
    have hrm1 : m < (r + 1) * (2 * (r + 1) + 1) := by
      by_contra hle
      push_neg at hle
      have hlt : r + 1 < m + 1 := by nlinarith
      have hmem : r + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩
      have := Finset.le_max' S (r + 1) hmem
      omega
    exact ⟨r, hr4, hrm, hrm1⟩
  obtain ⟨r, hr4, hrm, hrm1⟩ := hex
  refine ⟨Fin (2 * r + 1), inferInstance, inferInstance, ⊤, inferInstance,
    connected_top_fin (by omega), ?_, ?_⟩
  · rw [card_edgeFinset_top_fin]
    have hcalc : (2 * r + 1) * (2 * r + 1 - 1) / 2 = r * (2 * r + 1) := by
      have hsub : 2 * r + 1 - 1 = 2 * r := by omega
      rw [hsub]
      have hmul : (2 * r + 1) * (2 * r) = 2 * (r * (2 * r + 1)) := by ring
      omega
    omega
  · rw [graphThreshold_top_eq (by omega)]
    have hnot6 : ¬ 2 * r + 1 ≤ 6 := by omega
    rw [if_neg hnot6]
    have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
    rw [hdiv]
    nlinarith

end DegreeExceedance

/-! ### Section 2: Master `2`-Core Independent-Transversal Bound & `O(e^{2/3})` Feedback-Edge Upper Bound -/

section FeedbackEdgeUpper

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `u ∈ twoCore G` has `k + 1 ≤ bestOutRank G p u`, then every neighbor `w` of `u` with
`p.rank u w ≤ k` belongs to `twoCore G`. -/
private lemma mem_twoCore_of_rank_le_of_bestOutRank_gt {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} {u w : V}
    (hbor : k + 1 ≤ bestOutRank G p u) (huw : G.Adj u w) (hrk : p.rank u w ≤ k) :
    w ∈ twoCore G := by
  classical
  by_contra hw
  unfold bestOutRank at hbor
  set out : Finset V := (Finset.univ \ twoCore G).filter (G.Adj u)
  have hw_out : w ∈ out := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩, huw⟩
  have hne : out.Nonempty := ⟨w, hw_out⟩
  dsimp only at hbor
  rw [dif_pos hne] at hbor
  have hmin := (out.exists_min_image (p.rank u) hne).choose_spec.2 w hw_out
  omega

/-- Greedy min-`twoCoreDeg` independent transversal from `B ⊆ twoCore G` into `twoCore G \ B`:
given `E' = ∑ w ∈ twoCore G \ B, (twoCoreDeg G w - 2)` and `s ≥ 1` with
`s + (B.card - 1) * (3 + E' / s) ≤ k`, every `A ⊆ B` has an injective top-`k` assignment
`f : A → twoCore G \ B` whose image is an independent set in `G` and has `twoCoreDeg ≤ 2 + E' / s`. -/
private lemma exists_indep_transversal_twoCore {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {k s : ℕ} (hs : 1 ≤ s)
    (B : Finset V) (hB_sub : B ⊆ twoCore G)
    (hB_bor : ∀ u ∈ B, k + 1 ≤ bestOutRank G p u)
    (hcond : s + (B.card - 1) * (3 + (∑ w ∈ twoCore G \ B, (twoCoreDeg G w - 2)) / s) ≤ k) :
    ∀ A : Finset V, A ⊆ B →
      ∃ f : {u // u ∈ A} → V,
        (∀ u, f u ∈ twoCore G \ B) ∧
        (∀ u, G.Adj u.1 (f u)) ∧
        (∀ u, p.rank u.1 (f u) ≤ k) ∧
        (∀ u, twoCoreDeg G (f u) ≤ 2 + (∑ w ∈ twoCore G \ B, (twoCoreDeg G w - 2)) / s) ∧
        Function.Injective f ∧
        (∀ u v, ¬ G.Adj (f u) (f v)) := by
  classical
  set C : Finset V := twoCore G
  set E' : ℕ := ∑ w ∈ C \ B, (twoCoreDeg G w - 2)
  set D : ℕ := 2 + E' / s
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    have hbot : ∀ u : {u // u ∈ (∅ : Finset V)}, False := fun ⟨x, hx⟩ ↦ Finset.notMem_empty x hx
    exact ⟨fun u ↦ (hbot u).elim, fun u ↦ (hbot u).elim, fun u ↦ (hbot u).elim,
      fun u ↦ (hbot u).elim, fun u ↦ (hbot u).elim, fun u ↦ (hbot u).elim, fun u ↦ (hbot u).elim⟩
  | @insert u₀ A hu₀_notA ih =>
    intro hsub
    have hu₀B : u₀ ∈ B := hsub (Finset.mem_insert_self u₀ A)
    have hA_sub : A ⊆ B := Finset.Subset.trans (Finset.subset_insert u₀ A) hsub
    obtain ⟨f', hf'_mem, hf'_adj, hf'_rk, hf'_deg, hf'_inj, hf'_indep⟩ := ih hA_sub
    have hA_card_le : A.card ≤ B.card - 1 := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu₀_notA] at hle
      omega
    -- All `k` top-`k` neighbors of `u₀` lie in `C = twoCore G`.
    have hu₀_cdeg : k ≤ twoCoreDeg G u₀ := by
      have h1 := hB_bor u₀ hu₀B
      have h2 := bestOutRank_le_twoCoreDeg_add_one G p u₀
      omega
    have hu₀_deg : k ≤ G.degree u₀ := by
      have hle : twoCoreDeg G u₀ ≤ G.degree u₀ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun w hw ↦
          (SimpleGraph.mem_neighborFinset G u₀ w).mpr (Finset.mem_filter.mp hw).2
      omega
    let topK : Finset V := Finset.univ.filter fun w ↦ G.Adj u₀ w ∧ p.rank u₀ w ≤ k
    have htopK_card : topK.card = k := card_topK_neighbors p u₀ hu₀_deg
    let Nout : Finset V := (C \ B).filter fun w ↦ G.Adj u₀ w ∧ p.rank u₀ w ≤ k
    have htopK_sub : topK ⊆ (B.erase u₀) ∪ Nout := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hadj, hrk⟩
      have hwC : w ∈ C := mem_twoCore_of_rank_le_of_bestOutRank_gt p (hB_bor u₀ hu₀B) hadj hrk
      by_cases hwB : w ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hwB⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwC, hwB⟩, hadj, hrk⟩)
    have hNout_ge : k ≤ (B.card - 1) + Nout.card := by
      calc k = topK.card := htopK_card.symm
        _ ≤ ((B.erase u₀) ∪ Nout).card := Finset.card_le_card htopK_sub
        _ ≤ (B.erase u₀).card + Nout.card := Finset.card_union_le _ _
        _ = (B.card - 1) + Nout.card := by rw [Finset.card_erase_of_mem hu₀B]
    -- Forbidden set in `C \ B` caused by all previously chosen `f' u` (`u ∈ A`).
    let forb : {u // u ∈ A} → Finset V := fun u ↦
      insert (f' u) ((C \ B).filter (G.Adj (f' u)))
    have hforb_card : ∀ u : {u // u ∈ A}, (forb u).card ≤ D := by
      intro u
      have hw_not_mem : f' u ∉ (C \ B).filter (G.Adj (f' u)) := fun hm ↦
        G.loopless _ (Finset.mem_filter.mp hm).2
      have hsub_nbr : insert u.1 ((C \ B).filter (G.Adj (f' u))) ⊆ C.filter (G.Adj (f' u)) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨hB_sub (hA_sub u.2), (hf'_adj u).symm⟩
        · rcases Finset.mem_filter.mp hx' with ⟨hxCB, hadj⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxCB).1, hadj⟩
      have hu_not_CB : u.1 ∉ (C \ B).filter (G.Adj (f' u)) := fun hm ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 (hA_sub u.2)
      have h1 := Finset.card_le_card hsub_nbr
      rw [Finset.card_insert_of_notMem hu_not_CB] at h1
      have h2 : (forb u).card = ((C \ B).filter (G.Adj (f' u))).card + 1 :=
        Finset.card_insert_of_notMem hw_not_mem
      have h3 : (C.filter (G.Adj (f' u))).card ≤ D := hf'_deg u
      omega
    let Fset : Finset V := A.attach.biUnion forb
    have hFset_card : Fset.card ≤ A.card * D := by
      calc Fset.card ≤ ∑ u ∈ A.attach, (forb u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ A.attach, D := Finset.sum_le_sum fun u _ ↦ hforb_card u
        _ = A.card * D := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
    let avail : Finset V := Nout \ Fset
    have havail_ge : s ≤ avail.card := by
      have hsub_union : Nout ⊆ avail ∪ Fset := fun x hx ↦ by
        by_cases hF : x ∈ Fset
        · exact Finset.mem_union_right _ hF
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hF⟩)
      have h1 : Nout.card ≤ avail.card + Fset.card :=
        le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
      have h2 : A.card * D ≤ (B.card - 1) * D := Nat.mul_le_mul_right D hA_card_le
      have h3 : (B.card - 1) + (B.card - 1) * D = (B.card - 1) * (3 + E' / s) := by
        dsimp only [D]; ring
      omega
    have havail_ne : avail.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀_avail, hw₀_min⟩ := Finset.exists_min_image avail (fun w ↦ twoCoreDeg G w) havail_ne
    have hw₀_Nout : w₀ ∈ Nout := (Finset.mem_sdiff.mp hw₀_avail).1
    have hw₀_notF : w₀ ∉ Fset := (Finset.mem_sdiff.mp hw₀_avail).2
    have hw₀_CB : w₀ ∈ C \ B := (Finset.mem_filter.mp hw₀_Nout).1
    have hw₀_adj : G.Adj u₀ w₀ := (Finset.mem_filter.mp hw₀_Nout).2.1
    have hw₀_rk : p.rank u₀ w₀ ≤ k := (Finset.mem_filter.mp hw₀_Nout).2.2
    -- Show `twoCoreDeg G w₀ ≤ D = 2 + E' / s`.
    have hw₀_deg : twoCoreDeg G w₀ ≤ D := by
      have havail_sub_CB : avail ⊆ C \ B :=
        Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)
      have hsum_le : avail.card * (twoCoreDeg G w₀ - 2) ≤ E' := by
        calc avail.card * (twoCoreDeg G w₀ - 2)
            = ∑ _w ∈ avail, (twoCoreDeg G w₀ - 2) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ w ∈ avail, (twoCoreDeg G w - 2) :=
              Finset.sum_le_sum fun w hw ↦ Nat.sub_le_sub_right (hw₀_min w hw) 2
          _ ≤ ∑ w ∈ C \ B, (twoCoreDeg G w - 2) :=
              Finset.sum_le_sum_of_subset havail_sub_CB
      have hs_mul : s * (twoCoreDeg G w₀ - 2) ≤ E' :=
        le_trans (Nat.mul_le_mul_right _ havail_ge) hsum_le
      have hdiv : twoCoreDeg G w₀ - 2 ≤ E' / s := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        rwa [Nat.mul_comm]
      dsimp only [D]
      omega
    -- `w₀` is distinct from and non-adjacent to every `f' u` (`u ∈ A`).
    have hw₀_ne_f' : ∀ u : {u // u ∈ A}, f' u ≠ w₀ := fun u heq ↦
      hw₀_notF (Finset.mem_biUnion.mpr ⟨u, Finset.mem_attach _ _,
        heq ▸ Finset.mem_insert_self _ _⟩)
    have hw₀_nadj_f' : ∀ u : {u // u ∈ A}, ¬ G.Adj (f' u) w₀ := fun u hadj ↦
      hw₀_notF (Finset.mem_biUnion.mpr ⟨u, Finset.mem_attach _ _,
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw₀_CB, hadj⟩)⟩)
    -- Extend `f'` to `insert u₀ A`.
    refine ⟨fun u ↦ if h : u.1 = u₀ then w₀ else f' ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u; dsimp only; split_ifs with h
      · exact hw₀_CB
      · exact hf'_mem _
    · intro u; dsimp only; split_ifs with h
      · rw [h]; exact hw₀_adj
      · exact hf'_adj ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
    · intro u; dsimp only; split_ifs with h
      · rw [h]; exact hw₀_rk
      · exact hf'_rk ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
    · intro u; dsimp only; split_ifs with h
      · exact hw₀_deg
      · exact hf'_deg _
    · intro u₁ u₂ heq
      dsimp only at heq
      by_cases h1 : u₁.1 = u₀ <;> by_cases h2 : u₂.1 = u₀
      · exact Subtype.ext (h1.trans h2.symm)
      · rw [dif_pos h1, dif_neg h2] at heq
        exact absurd heq.symm (hw₀_ne_f' _)
      · rw [dif_neg h1, dif_pos h2] at heq
        exact absurd heq (hw₀_ne_f' _)
      · rw [dif_neg h1, dif_neg h2] at heq
        have hsubeq : (⟨u₁.1, (Finset.mem_insert.mp u₁.2).resolve_left h1⟩ : {u // u ∈ A}) =
            ⟨u₂.1, (Finset.mem_insert.mp u₂.2).resolve_left h2⟩ := hf'_inj heq
        exact Subtype.ext (congrArg (Subtype.val : {u // u ∈ A} → V) hsubeq)
    · intro u₁ u₂
      dsimp only
      by_cases h1 : u₁.1 = u₀ <;> by_cases h2 : u₂.1 = u₀
      · rw [dif_pos h1, dif_pos h2]; exact G.loopless w₀
      · rw [dif_pos h1, dif_neg h2]; intro hadj; exact hw₀_nadj_f' _ hadj.symm
      · rw [dif_neg h1, dif_pos h2]; exact hw₀_nadj_f' _
      · rw [dif_neg h1, dif_neg h2]; exact hf'_indep _ _

/-- Build a matching `μS` supported on `B ∪ im(f)` from an injective map `f : B → twoCore G \ B`. -/
private lemma matching_of_inj_to_compl {G : SimpleGraph V} [DecidableRel G.Adj]
    (B : Finset V) (hB_sub : B ⊆ twoCore G)
    (f : {u // u ∈ B} → V) (hf_mem : ∀ u, f u ∈ twoCore G \ B)
    (hf_adj : ∀ u, G.Adj u.1 (f u)) (hf_inj : Function.Injective f) :
    ∃ μS : Matching V, IsAcceptable G μS ∧
      (∀ x, μS.val x ≠ x → x ∈ twoCore G) ∧
      (∀ u : {u // u ∈ B}, μS.val u.1 = f u) ∧
      (∀ u : {u // u ∈ B}, μS.val (f u) = u.1) ∧
      (∀ x, x ∉ B → x ∉ B.attach.image f → μS.val x = x) := by
  classical
  let imF : Finset V := B.attach.image f
  let g : V → V := fun x ↦
    if hxB : x ∈ B then f ⟨x, hxB⟩
    else if hxF : x ∈ imF then (Finset.mem_image.mp hxF).choose.1
    else x
  have hg_B : ∀ u : {u // u ∈ B}, g u.1 = f u := fun u ↦ by simp only [g, dif_pos u.2]
  have hg_imF : ∀ u : {u // u ∈ B}, g (f u) = u.1 := fun u ↦ by
    have hnotB : f u ∉ B := (Finset.mem_sdiff.mp (hf_mem u)).2
    have hmemF : f u ∈ imF := Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩
    simp only [g, dif_neg hnotB, dif_pos hmemF]
    have hspec := (Finset.mem_image.mp hmemF).choose_spec.2
    exact congrArg (Subtype.val : {u // u ∈ B} → V) (hf_inj hspec)
  have hg_other : ∀ x, x ∉ B → x ∉ imF → g x = x := fun x hxB hxF ↦ by
    simp only [g, dif_neg hxB, dif_neg hxF]
  have hg_inv : Function.Involutive g := by
    intro x
    by_cases hxB : x ∈ B
    · rw [hg_B ⟨x, hxB⟩, hg_imF ⟨x, hxB⟩]
    · by_cases hxF : x ∈ imF
      · rcases Finset.mem_image.mp hxF with ⟨u, _, rfl⟩
        rw [hg_imF u, hg_B u]
      · rw [hg_other x hxB hxF, hg_other x hxB hxF]
  let μS : Matching V := ⟨hg_inv.toPerm g, hg_inv⟩
  refine ⟨μS, ?_, ?_, hg_B, hg_imF, hg_other⟩
  · intro x
    show g x = x ∨ G.Adj x (g x)
    by_cases hxB : x ∈ B
    · right; rw [hg_B ⟨x, hxB⟩]; exact hf_adj ⟨x, hxB⟩
    · by_cases hxF : x ∈ imF
      · rcases Finset.mem_image.mp hxF with ⟨u, _, rfl⟩
        right; rw [hg_imF u]; exact (hf_adj u).symm
      · left; exact hg_other x hxB hxF
  · intro x hmx
    by_cases hxB : x ∈ B
    · exact hB_sub hxB
    · by_cases hxF : x ∈ imF
      · rcases Finset.mem_image.mp hxF with ⟨u, _, rfl⟩
        exact (Finset.mem_sdiff.mp (hf_mem u)).1
      · exact absurd (hg_other x hxB hxF) hmx
/-- Pure arithmetic helper for `graphBound_of_feedbackEdgeLe_poly`:
given `k ≥ 3`, `x ≥ 1`, `(x + 1) * (k - 2) + y + 2 ≤ 2 * e`, and
`(4 * e + k - 3) ^ 2 ≤ (4 * k + 1) * (k - 1) ^ 2`, we have `3 * x + 1 ≤ k` and
`4 * x * y ≤ (k - 1 - 3 * x) ^ 2`. -/
private lemma poly_arith_bounds {k e x y : ℕ} (hk : 3 ≤ k) (hx : 1 ≤ x)
    (hxy : (x + 1) * (k - 2) + y + 2 ≤ 2 * e)
    (hpoly : (4 * e + k - 3) ^ 2 ≤ (4 * k + 1) * (k - 1) ^ 2) :
    3 * x + 1 ≤ k ∧ 4 * x * y ≤ (k - 1 - 3 * x) ^ 2 := by
  have hk_z : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hx_z : (1 : ℤ) ≤ x := by exact_mod_cast hx
  have hy_z : (0 : ℤ) ≤ y := Nat.cast_nonneg y
  have he_z : (0 : ℤ) ≤ e := Nat.cast_nonneg e
  have hxy_z : ((x : ℤ) + 1) * (k - 2) + y + 2 ≤ 2 * e := by
    have hsub : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := Nat.cast_sub (by omega)
    have hz : (((x + 1) * (k - 2) + y + 2 : ℕ) : ℤ) ≤ ((2 * e : ℕ) : ℤ) := by exact_mod_cast hxy
    push_cast [hsub] at hz; linarith
  have hpoly_z : (4 * (e : ℤ) + k - 3) ^ 2 ≤ (4 * k + 1) * (k - 1) ^ 2 := by
    have hsub1 : ((4 * e + k - 3 : ℕ) : ℤ) = 4 * (e : ℤ) + k - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub (by omega)
    have hz : (((4 * e + k - 3) ^ 2 : ℕ) : ℤ) ≤ (((4 * k + 1) * (k - 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hpoly
    push_cast [hsub1, hsub2] at hz; linarith
  have h3x_z : 3 * (x : ℤ) + 1 ≤ k := by
    by_contra hlt
    push_neg at hlt
    have hge : (k : ℤ) ≤ 3 * x := by linarith
    have h1 : 2 * (x : ℤ) * (k - 2) + 3 * k - 3 ≤ 4 * e + k - 3 := by linarith
    have h2a : 2 * (k : ℤ) * (k - 2) ≤ 2 * (3 * x) * (k - 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : 2 * (k : ℤ) * (k - 2) + 9 * (k - 1) ≤ 3 * (4 * e + k - 3) := by linarith
    have h2_nonneg : 0 ≤ 2 * (k : ℤ) * (k - 2) + 9 * (k - 1) := by
      have : 0 ≤ 2 * (k : ℤ) * (k - 2) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hsq : (2 * (k : ℤ) * (k - 2) + 9 * (k - 1)) ^ 2 ≤ (3 * (4 * e + k - 3)) ^ 2 :=
      pow_le_pow_left₀ h2_nonneg h2 2
    have hsq_rhs : (3 * (4 * (e : ℤ) + k - 3)) ^ 2 ≤ 9 * ((4 * k + 1) * (k - 1) ^ 2) := by
      have hring : (3 * (4 * (e : ℤ) + k - 3)) ^ 2 = 9 * (4 * e + k - 3) ^ 2 := by ring
      linarith
    set t : ℤ := (k : ℤ) - 3
    have ht : 0 ≤ t := by linarith
    have hid : (2 * (k : ℤ) * (k - 2) + 9 * (k - 1)) ^ 2 - 9 * ((4 * k + 1) * (k - 1) ^ 2) =
        4 * t ^ 4 + 32 * t ^ 3 + 124 * t ^ 2 + 204 * t + 108 := by
      simp only [t]; ring
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
    have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht 4
    linarith
  have h3x : 3 * x + 1 ≤ k := by exact_mod_cast h3x_z
  have h4xy_z : 4 * (x : ℤ) * y ≤ (k - 1 - 3 * x) ^ 2 := by
    have hA : (y : ℤ) ≤ 2 * e - k - x * (k - 2) := by linarith
    have hmul_y : 4 * (x : ℤ) * y ≤ 4 * x * (2 * e - k - x * (k - 2)) :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    have hsos : 0 ≤ ((4 * (k : ℤ) + 1) * x - (4 * e + k - 3)) ^ 2 := sq_nonneg _
    have hid : (4 * (k : ℤ) + 1) * ((k - 1 - 3 * x) ^ 2 - 4 * x * (2 * e - k - x * (k - 2))) =
        ((4 * k + 1) * x - (4 * e + k - 3)) ^ 2 +
          ((4 * k + 1) * (k - 1) ^ 2 - (4 * e + k - 3) ^ 2) := by ring
    have hpos_prod : 0 ≤ (4 * (k : ℤ) + 1) * ((k - 1 - 3 * x) ^ 2 - 4 * x * (2 * e - k - x * (k - 2))) := by
      linarith
    have hdiff_nonneg : 0 ≤ ((k : ℤ) - 1 - 3 * x) ^ 2 - 4 * x * (2 * e - k - x * (k - 2)) :=
      nonneg_of_mul_nonneg_right hpos_prod (by linarith)
    linarith
  have h4xy : 4 * x * y ≤ (k - 1 - 3 * x) ^ 2 := by
    have hsub : ((k - 1 - 3 * x : ℕ) : ℤ) = (k : ℤ) - 1 - 3 * x := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hz : ((4 * x * y : ℕ) : ℤ) ≤ (((k - 1 - 3 * x) ^ 2 : ℕ) : ℤ) := by
      push_cast [hsub]; linarith
    exact_mod_cast hz
  exact ⟨h3x, h4xy⟩

/-- Pure arithmetic helper for `graphThreshold_cube_le_eight_mul_feedbackEdge_sq`:
for `k ≥ 13`, `(4 * k + 1) * (k - 1) ^ 2 < (4 * e + k - 3) ^ 2` implies `(k + 1) ^ 3 ≤ 8 * e ^ 2`. -/
private lemma cube_le_eight_sq_of_poly_gt {k e : ℕ} (hk : 13 ≤ k)
    (hpoly : (4 * k + 1) * (k - 1) ^ 2 < (4 * e + k - 3) ^ 2) :
    (k + 1) ^ 3 ≤ 8 * e ^ 2 := by
  by_contra hlt
  push_neg at hlt
  have hk_z : (13 : ℤ) ≤ k := by exact_mod_cast hk
  have hpoly_z : (4 * (k : ℤ) + 1) * (k - 1) ^ 2 < (4 * e + k - 3) ^ 2 := by
    have hsub1 : ((4 * e + k - 3 : ℕ) : ℤ) = 4 * (e : ℤ) + k - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub (by omega)
    have hz : (((4 * k + 1) * (k - 1) ^ 2 : ℕ) : ℤ) < (((4 * e + k - 3) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hpoly
    push_cast [hsub1, hsub2] at hz; linarith
  have hlt_z : 8 * (e : ℤ) ^ 2 < ((k : ℤ) + 1) ^ 3 := by
    have hz : ((8 * e ^ 2 : ℕ) : ℤ) < (((k + 1) ^ 3 : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at hz; linarith
  have hcs : 8 * (e : ℤ) * (k - 3) ≤ 4 * e ^ 2 + 4 * (k - 3) ^ 2 := by
    nlinarith [sq_nonneg (2 * (e : ℤ) - 2 * (k - 3))]
  have h20 : (4 * (e : ℤ) + k - 3) ^ 2 ≤ 20 * e ^ 2 + 5 * (k - 3) ^ 2 := by nlinarith
  set t : ℤ := (k : ℤ) - 13
  have ht : 0 ≤ t := by linarith
  have hid : 2 * ((4 * (k : ℤ) + 1) * (k - 1) ^ 2) - (5 * (k + 1) ^ 3 + 10 * (k - 3) ^ 2) =
      3 * t ^ 3 + 78 * t ^ 2 + 556 * t + 544 := by
    simp only [t]; ring
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht3 : 0 ≤ t ^ 3 := by nlinarith
  nlinarith

/-- **Master `2`-Core Excess / Feedback-Edge Polynomial Bound (Theorem 51d):**
for any `k ≥ 3` and `e : ℕ`, if `FeedbackEdgeLe G e` and
`(4 * e + k - 3) ^ 2 ≤ (4 * k + 1) * (k - 1) ^ 2`, then `GraphBound G k`.
Asymptotically this gives `K(G) ≤ (4 + o(1))^{1/3} e^{2/3}`. -/
theorem graphBound_of_feedbackEdgeLe_poly {G : SimpleGraph V} [DecidableRel G.Adj]
    {k e : ℕ} (hk : 3 ≤ k) (hfe : FeedbackEdgeLe G e)
    (hpoly : (4 * e + k - 3) ^ 2 ≤ (4 * k + 1) * (k - 1) ^ 2) :
    GraphBound G k := by
  classical
  by_cases hC_empty : twoCore G = ∅
  · intro p
    obtain ⟨μ, hacc, hstab⟩ := graphBound_one_of_twoCore_eq_empty hC_empty p
    exact ⟨μ, hacc, fun i j ⟨h1, h2, h3, h4⟩ ↦ hstab i j ⟨h1, h2, by omega, by omega⟩⟩
  have hC_ne : (twoCore G).Nonempty := Finset.nonempty_iff_ne_empty.mpr hC_empty
  have hsum_all : (∑ v ∈ twoCore G, (twoCoreDeg G v - 2)) + 2 ≤ 2 * e :=
    sum_twoCoreDeg_sub_two_le hfe hC_ne
  intro p
  let C : Finset V := twoCore G
  let B : Finset V := C.filter fun u ↦ k + 1 ≤ bestOutRank G p u
  have hB_sub : B ⊆ C := Finset.filter_subset _ _
  have hB_bor : ∀ u ∈ B, k + 1 ≤ bestOutRank G p u := fun u hu ↦ (Finset.mem_filter.mp hu).2
  let E' : ℕ := ∑ w ∈ C \ B, (twoCoreDeg G w - 2)
  -- Check there exists `s ≥ 1` with `s + (B.card - 1) * (3 + E' / s) ≤ k`.
  have hex_s : ∃ s : ℕ, 1 ≤ s ∧ s + (B.card - 1) * (3 + E' / s) ≤ k := by
    by_cases hB1 : B.card ≤ 1
    · refine ⟨1, le_refl 1, ?_⟩
      have : B.card - 1 = 0 := by omega
      rw [this]; omega
    -- `B.card ≥ 2`: set `x = B.card - 1 ≥ 1`, `s = Nat.sqrt (x * E') + 1`.
    set x : ℕ := B.card - 1
    have hx1 : 1 ≤ x := by omega
    have hsum_B : B.card * (k - 2) ≤ ∑ u ∈ B, (twoCoreDeg G u - 2) := by
      calc B.card * (k - 2) = ∑ _u ∈ B, (k - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ B, (twoCoreDeg G u - 2) := Finset.sum_le_sum fun u hu ↦ by
            have h1 := hB_bor u hu
            have h2 := bestOutRank_le_twoCoreDeg_add_one G p u
            omega
    have hsplit : ∑ v ∈ C, (twoCoreDeg G v - 2) =
        (∑ u ∈ B, (twoCoreDeg G u - 2)) + E' := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB_sub]
    have hsum_all' : ∑ v ∈ C, (twoCoreDeg G v - 2) + 2 ≤ 2 * e := hsum_all
    have hxy_bound : (x + 1) * (k - 2) + E' + 2 ≤ 2 * e := by
      have hBx : x + 1 = B.card := by omega
      rw [hBx]; omega
    obtain ⟨h3x, h4xE⟩ := poly_arith_bounds hk hx1 hxy_bound hpoly
    -- Step 3: choose `s = Nat.sqrt (x * E') + 1`.
    let s : ℕ := Nat.sqrt (x * E') + 1
    refine ⟨s, by omega, ?_⟩
    have hsqrt_le : 2 * Nat.sqrt (x * E') ≤ k - 1 - 3 * x := by
      have hsq : (2 * Nat.sqrt (x * E')) ^ 2 ≤ (k - 1 - 3 * x) ^ 2 := by
        have h1 : Nat.sqrt (x * E') * Nat.sqrt (x * E') ≤ x * E' := Nat.sqrt_le (x * E')
        nlinarith
      nlinarith
    have hlt_sq : x * E' < s * s := Nat.lt_succ_sqrt (x * E')
    have hdiv_le : x * (E' / s) ≤ s - 1 := by
      have h1 : s * (x * (E' / s)) ≤ x * E' := by
        have hmul := Nat.mul_div_le E' s
        calc s * (x * (E' / s)) = x * (s * (E' / s)) := by ring
          _ ≤ x * E' := Nat.mul_le_mul_left x hmul
      have h2 : s * (x * (E' / s)) < s * s := lt_of_le_of_lt h1 hlt_sq
      have h3 : x * (E' / s) < s := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hexpand : s + x * (3 + E' / s) = s + 3 * x + x * (E' / s) := by ring
    omega
  obtain ⟨s, hs, hcond⟩ := hex_s
  obtain ⟨f, hf_mem, hf_adj, hf_rk, _, hf_inj, hf_indep⟩ :=
    exists_indep_transversal_twoCore p hs B hB_sub hB_bor hcond B (Finset.Subset.refl B)
  obtain ⟨μS, hμS_acc, hμS_supp, hμS_B, hμS_imF, hμS_other⟩ :=
    matching_of_inj_to_compl B hB_sub f hf_mem hf_adj hf_inj
  obtain ⟨μ, hμ_acc, hμ_moved, hμ_fixed, hμ_out⟩ :=
    exists_twoCore_extension G p μS hμS_acc hμS_supp
  refine ⟨μ, hμ_acc, ?_⟩
  intro x y ⟨hxy, hne, hrx, hry⟩
  by_cases hbothC : x ∈ C ∧ y ∈ C
  · rcases hbothC with ⟨hxC, hyC⟩
    -- Any `u ∈ B` has `μ u = f u` with `rank u (f u) ≤ k`, so cannot `k`-block.
    have hnoB : ∀ u v, G.Adj u v → u ∈ B → ¬ (p.rank u v + k ≤ p.rank u (μ.val u)) := by
      intro u v huv huB hle
      have hmove : μS.val u ≠ u := by
        rw [hμS_B ⟨u, huB⟩]
        intro heq
        have hnotB := (Finset.mem_sdiff.mp (hf_mem ⟨u, huB⟩)).2
        rw [heq] at hnotB
        exact hnotB huB
      have hμu : μ.val u = f ⟨u, huB⟩ := (hμ_moved u (hB_sub huB) hmove).trans (hμS_B ⟨u, huB⟩)
      rw [hμu] at hle
      have hrk_u : p.rank u (f ⟨u, huB⟩) ≤ k := hf_rk ⟨u, huB⟩
      have hpos_u := p.rank_pos u v huv
      omega
    by_cases hxB : x ∈ B
    · exact hnoB x y hxy hxB hrx
    by_cases hyB : y ∈ B
    · exact hnoB y x hxy.symm hyB hry
    -- Neither `x` nor `y` is in `B`; any vertex outside `B ∪ im(f)` is fixed by `μS` and gets
    -- `rank = bestOutRank ≤ k`, so cannot `k`-block!
    let imF : Finset V := B.attach.image f
    have hnoFix : ∀ u v, G.Adj u v → u ∈ C → u ∉ B → u ∉ imF →
        ¬ (p.rank u v + k ≤ p.rank u (μ.val u)) := by
      intro u v huv huC huB huF hle
      have hfix : μS.val u = u := hμS_other u huB huF
      have hrk_eq : p.rank u (μ.val u) = bestOutRank G p u := hμ_fixed u huC hfix
      have hbor_le : bestOutRank G p u ≤ k := by
        by_contra hgt
        push_neg at hgt
        exact huB (Finset.mem_filter.mpr ⟨huC, hgt⟩)
      have := p.rank_pos u v huv
      omega
    by_cases hxF : x ∈ imF
    · by_cases hyF : y ∈ imF
      · -- Both `x, y ∈ im(f)`: impossible since `im(f)` is independent!
        rcases Finset.mem_image.mp hxF with ⟨ux, _, rfl⟩
        rcases Finset.mem_image.mp hyF with ⟨uy, _, rfl⟩
        exact hf_indep ux uy hxy
      · exact hnoFix y x hxy.symm hyC hyB hyF hry
    · exact hnoFix x y hxy hxC hxB hxF hrx
  · -- At least one endpoint is outside `twoCore G`: `exists_twoCore_extension` gives rank `≤ 2`.
    have hor : x ∉ twoCore G ∨ y ∉ twoCore G := by tauto
    rcases hμ_out x y hxy hor hne with h2 | h2
    · have := p.rank_pos x y hxy; omega
    · have := p.rank_pos y x hxy.symm; omega

/-- Threshold form of `graphBound_of_feedbackEdgeLe_poly`. -/
theorem graphThreshold_le_of_feedbackEdgeLe_poly {G : SimpleGraph V} [DecidableRel G.Adj]
    {k e : ℕ} (hk : 3 ≤ k) (hfe : FeedbackEdgeLe G e)
    (hpoly : (4 * e + k - 3) ^ 2 ≤ (4 * k + 1) * (k - 1) ^ 2) :
    graphThreshold G ≤ k :=
  graphThreshold_le (by omega) (graphBound_of_feedbackEdgeLe_poly hk hfe hpoly)

/-- **Universal `O(e^{2/3})` polynomial law for feedback edge number (Theorem 51e):**
for every `e ≥ 1` and every finite simple graph `G` with `FeedbackEdgeLe G e`,
`(graphThreshold G) ^ 3 ≤ 8 * e ^ 2` (attained with exact equality at `K_3`, `e = 1, K = 2`). -/
theorem graphThreshold_cube_le_eight_mul_feedbackEdge_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : ℕ} (he : 1 ≤ e) (hfe : FeedbackEdgeLe G e) :
    (graphThreshold G) ^ 3 ≤ 8 * e ^ 2 := by
  by_cases hK2 : graphThreshold G ≤ 2
  · have hK8 : (graphThreshold G) ^ 3 ≤ 8 := by interval_cases (graphThreshold G) <;> norm_num
    nlinarith
  by_cases hK3 : graphThreshold G = 3
  · rw [hK3]
    have he4 : 4 ≤ e := by
      by_contra hlt
      have hle2 := graphThreshold_le_two_of_feedbackEdgeLe_three (G := G)
        (by rcases hfe with ⟨F, hFc, hA⟩; exact ⟨F, by omega, hA⟩)
      omega
    nlinarith
  -- `K = graphThreshold G ≥ 4`: set `k = K - 1 ≥ 3`, so `¬ GraphBound G k`.
  let k := graphThreshold G - 1
  have hk3 : 3 ≤ k := by omega
  have hK_eq : graphThreshold G = k + 1 := by omega
  have hnot_gb : ¬ GraphBound G k := fun hgb ↦ by
    have := graphThreshold_le (by omega) hgb
    omega
  -- By Theorem 50 (`graphBound_of_feedbackEdgeLe_odd`), `2 * k ≤ e`.
  have he_ge_2k : 2 * k ≤ e := by
    by_contra hlt
    exact hnot_gb (graphBound_of_feedbackEdgeLe_odd (by omega)
      (by rcases hfe with ⟨F, hFc, hA⟩; exact ⟨F, by omega, hA⟩))
  -- For `k ≤ 12`, `e ≥ 2 * k` already gives `(k + 1)^3 ≤ 32 * k^2 ≤ 8 * e^2`.
  by_cases hk12 : k ≤ 12
  · rw [hK_eq]
    have h1 : (k + 1) ^ 3 ≤ 32 * k ^ 2 := by
      interval_cases k <;> norm_num
    nlinarith
  -- For `k ≥ 13`, `¬ GraphBound G k` forces `(4 * k + 1) * (k - 1)^2 < (4 * e + k - 3)^2`.
  have hpoly_gt : (4 * k + 1) * (k - 1) ^ 2 < (4 * e + k - 3) ^ 2 := by
    by_contra hle
    push_neg at hle
    exact hnot_gb (graphBound_of_feedbackEdgeLe_poly hk3 hfe hle)
  rw [hK_eq]
  exact cube_le_eight_sq_of_poly_gt (by omega) hpoly_gt

end FeedbackEdgeUpper

/-! ### Section 3: Explicit Connected `Ω(e^{2/3})` Family `FenSuper.G t m` & Exponent Separation -/

section RootedTreeHelper

/-- Any graph whose edges all connect a vertex to its unique strictly-shallower parent is acyclic. -/
private lemma isAcyclic_of_parent_depth {W : Type*} {T : SimpleGraph W}
    (parent : W → W) (depth : W → ℕ)
    (hedge : ∀ u v, T.Adj u v →
      (u = parent v ∧ depth u < depth v) ∨ (v = parent u ∧ depth v < depth u)) :
    T.IsAcyclic := by
  classical
  intro v₀ p hp
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have htail_len : p.support.tail.length = p.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  have hget_tail : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hile : i ≤ p.length),
      p.support.tail[i - 1]'(by omega) = p.getVert i := by
    intro i hi1 hile
    rw [List.getElem_tail]
    have hidx : i - 1 + 1 = i := by omega
    simp [hidx, SimpleGraph.Walk.getVert_eq_support_getElem p hile]
  have htail_inj : ∀ i j, 1 ≤ i → i ≤ p.length → 1 ≤ j → j ≤ p.length →
      p.getVert i = p.getVert j → i = j := by
    intro i j hi1 hile hj1 hjle heq
    have h1 := hget_tail i hi1 hile
    have h2 := hget_tail j hj1 hjle
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (heq.trans h2.symm))
    omega
  -- Pick `i ∈ Icc 1 p.length` maximizing `depth (p.getVert i)`.
  have hne_Icc : (Finset.Icc 1 p.length).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  obtain ⟨i, hi_mem, hi_max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 p.length) (fun j ↦ depth (p.getVert j)) hne_Icc
  rcases Finset.mem_Icc.mp hi_mem with ⟨hi1, hile⟩
  have h0_eq : p.getVert 0 = p.getVert p.length := by
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
  -- Previous neighbor on cycle: index `i_prev ∈ Icc 1 p.length`.
  let i_prev : ℕ := if i = 1 then p.length else i - 1
  have hiprev_mem : i_prev ∈ Finset.Icc 1 p.length := by
    dsimp only [i_prev]; split_ifs <;> exact Finset.mem_Icc.mpr (by omega)
  have hadj_prev : T.Adj (p.getVert i_prev) (p.getVert i) := by
    dsimp only [i_prev]
    split_ifs with h1
    · rw [← h0_eq, h1]; exact p.adj_getVert_succ (by omega)
    · have hsub : i - 1 + 1 = i := by omega
      have := p.adj_getVert_succ (i := i - 1) (by omega)
      rwa [hsub] at this
  -- Next neighbor on cycle: index `i_next ∈ Icc 1 p.length`.
  let i_next : ℕ := if i = p.length then 1 else i + 1
  have hinext_mem : i_next ∈ Finset.Icc 1 p.length := by
    dsimp only [i_next]; split_ifs <;> exact Finset.mem_Icc.mpr (by omega)
  have hadj_next : T.Adj (p.getVert i) (p.getVert i_next) := by
    dsimp only [i_next]
    split_ifs with hL
    · rw [hL, ← h0_eq]; exact p.adj_getVert_succ (by omega)
    · exact p.adj_getVert_succ (by omega)
  -- Since `i` maximizes depth on `Icc 1 p.length`, both neighbors must equal `parent (p.getVert i)`.
  have hprev_eq : p.getVert i_prev = parent (p.getVert i) := by
    rcases hedge _ _ hadj_prev with ⟨h1, _⟩ | ⟨_, hlt⟩
    · exact h1
    · have := hi_max i_prev hiprev_mem; omega
  have hnext_eq : p.getVert i_next = parent (p.getVert i) := by
    rcases hedge _ _ hadj_next with ⟨_, hlt⟩ | ⟨h2, _⟩
    · have := hi_max i_next hinext_mem; omega
    · exact h2
  have heq_idx : i_prev = i_next :=
    htail_inj i_prev i_next (Finset.mem_Icc.mp hiprev_mem).1 (Finset.mem_Icc.mp hiprev_mem).2
      (Finset.mem_Icc.mp hinext_mem).1 (Finset.mem_Icc.mp hinext_mem).2
      (hprev_eq.trans hnext_eq.symm)
  dsimp only [i_prev, i_next] at heq_idx
  split_ifs at heq_idx <;> omega

end RootedTreeHelper

namespace FenSuper

/-- Vertex type of the connected `Ω(e^{2/3})` feedback-edge family `FenSuper.G t m`
(`t ≥ 2, m ≥ 1`, parameter `k = (t - 1) * m + 1`):
* `tri i c`: `t` vertex-disjoint triangles (`3 * t` vertices);
* `clq q r`: `t - 1` vertex-disjoint cliques of size `2 * m` (`2 * (t - 1) * m = 2 * k - 2` vertices);
* `leaf q r j`: `k` pendant leaves attached to each `clq q r`. -/
inductive V (t m : ℕ) where
  | tri (i : Fin t) (c : Fin 3)
  | clq (q : Fin (t - 1)) (r : Fin (2 * m))
  | leaf (q : Fin (t - 1)) (r : Fin (2 * m)) (j : Fin ((t - 1) * m + 1))
  deriving DecidableEq

/-- Equivalence to a standard sum of products for `Fintype`. -/
def vEquiv (t m : ℕ) :
    V t m ≃ (Fin t × Fin 3) ⊕
      ((Fin (t - 1) × Fin (2 * m)) ⊕
        (Fin (t - 1) × Fin (2 * m) × Fin ((t - 1) * m + 1))) where
  toFun
    | .tri i c => Sum.inl (i, c)
    | .clq q r => Sum.inr (Sum.inl (q, r))
    | .leaf q r j => Sum.inr (Sum.inr (q, r, j))
  invFun
    | Sum.inl (i, c) => .tri i c
    | Sum.inr (Sum.inl (q, r)) => .clq q r
    | Sum.inr (Sum.inr (q, r, j)) => .leaf q r j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, c⟩ | (⟨q, r⟩ | ⟨q, r, j⟩) <;> rfl

instance instFintypeV (t m : ℕ) : Fintype (V t m) := Fintype.ofEquiv _ (vEquiv t m).symm

/-- Adjacency predicate of `FenSuper.G t m`. -/
def adj (t m : ℕ) : V t m → V t m → Prop
  | .tri i₁ c₁, .tri i₂ c₂ => i₁ = i₂ ∧ c₁ ≠ c₂
  | .tri _ _, .clq _ _ => True
  | .clq _ _, .tri _ _ => True
  | .clq q₁ r₁, .clq q₂ r₂ => q₁ = q₂ ∧ r₁ ≠ r₂
  | .clq q₁ r₁, .leaf q₂ r₂ _ => q₁ = q₂ ∧ r₁ = r₂
  | .leaf q₁ r₁ _, .clq q₂ r₂ => q₁ = q₂ ∧ r₁ = r₂
  | _, _ => False

instance instDecidableAdj (t m : ℕ) : DecidableRel (adj t m) := fun u v ↦ by
  cases u <;> cases v <;> simp only [adj] <;> infer_instance

/-- The graph `FenSuper.G t m`. -/
def G (t m : ℕ) : SimpleGraph (V t m) where
  Adj := adj t m
  symm u v h := by
    cases u <;> cases v <;> simp only [adj] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless u h := by
    cases u <;> simp only [adj] at h
    · exact h.2 rfl
    · exact h.2 rfl

instance instDecidableRelG (t m : ℕ) : DecidableRel (G t m).Adj := instDecidableAdj t m

/-- `FenSuper.G t m` is connected for all `t ≥ 2, m ≥ 1`. -/
lemma connected_G {t m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) : (G t m).Connected := by
  let u₀ : V t m := .tri ⟨0, by omega⟩ 0
  let w₀ : V t m := .clq ⟨0, by omega⟩ ⟨0, by omega⟩
  haveI : Nonempty (V t m) := ⟨u₀⟩
  have hreach_u₀ : ∀ x : V t m, (G t m).Reachable x u₀ := by
    intro x
    cases x with
    | tri i c =>
      exact (SimpleGraph.Adj.reachable (by simp [G, adj, w₀] : (G t m).Adj (.tri i c) w₀)).trans
        (SimpleGraph.Adj.reachable (by simp [G, adj, w₀, u₀] : (G t m).Adj w₀ u₀))
    | clq q r =>
      exact SimpleGraph.Adj.reachable (by simp [G, adj, u₀] : (G t m).Adj (.clq q r) u₀)
    | leaf q r j =>
      exact (SimpleGraph.Adj.reachable
          (by simp [G, adj] : (G t m).Adj (.leaf q r j) (.clq q r))).trans
        (SimpleGraph.Adj.reachable (by simp [G, adj, u₀] : (G t m).Adj (.clq q r) u₀))
  exact SimpleGraph.Connected.mk fun x y ↦ (hreach_u₀ x).trans (hreach_u₀ y).symm

/-- Exact feedback-edge-number formula for `FenSuper.G t m`:
`fen ≤ (3 * t - 1) * (2 * (t - 1) * m) + (t - 1) * m * (2 * m - 1) + 1`. -/
lemma feedbackEdgeLe_G {t m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) :
    FeedbackEdgeLe (G t m)
      ((3 * t - 1) * (2 * (t - 1) * m) + (t - 1) * m * (2 * m - 1) + 1) := by
  classical
  let i₀ : Fin t := ⟨0, by omega⟩
  let q₀ : Fin (t - 1) := ⟨0, by omega⟩
  let r₀ : Fin (2 * m) := ⟨0, by omega⟩
  let u₀ : V t m := .tri i₀ 0
  let w₀ : V t m := .clq q₀ r₀
  -- Explicit feedback edge set `F = F_tri ∪ F_clq ∪ F_bip`:
  -- 1. All `3 * t` triangle edges:
  let F_tri : Finset (Sym2 (V t m)) :=
    (Finset.univ : Finset (Fin t × Fin 3)).image fun p ↦ s(V.tri p.1 p.2, V.tri p.1 (p.2 + 1))
  -- 2. All `(t - 1) * m * (2 * m - 1)` clique edges:
  let clqPairs : Finset (Fin (t - 1) × Fin (2 * m) × Fin (2 * m)) :=
    Finset.univ.filter fun x ↦ x.2.1 < x.2.2
  let F_clq : Finset (Sym2 (V t m)) :=
    clqPairs.image fun x ↦ s(V.clq x.1 x.2.1, V.clq x.1 x.2.2)
  -- 3. All non-tree bipartite edges: `(tri i c, clq q r)` with `(i, c) ≠ (i₀, 0)` and `(q, r) ≠ (q₀, r₀)`:
  let bipPairs : Finset ((Fin t × Fin 3) × (Fin (t - 1) × Fin (2 * m))) :=
    Finset.univ.filter fun x ↦ x.1 ≠ (i₀, 0) ∧ x.2 ≠ (q₀, r₀)
  let F_bip : Finset (Sym2 (V t m)) :=
    bipPairs.image fun x ↦ s(V.tri x.1.1 x.1.2, V.clq x.2.1 x.2.2)
  let F : Finset (Sym2 (V t m)) := F_tri ∪ (F_clq ∪ F_bip)
  -- Card bounds on each piece:
  have hcard_tri : F_tri.card ≤ 3 * t := by
    calc F_tri.card ≤ (Finset.univ : Finset (Fin t × Fin 3)).card := Finset.card_image_le
      _ = 3 * t := by simp [Fintype.card_prod, Nat.mul_comm]
  have hcard_clq : F_clq.card ≤ (t - 1) * m * (2 * m - 1) := by
    have hlt_pairs : ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
        fun p ↦ p.1 < p.2).card = m * (2 * m - 1) := by
      have h2 : 2 * ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
          fun p ↦ p.1 < p.2).card = (2 * m) * (2 * m - 1) := by
        let A := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter fun p ↦ p.1 < p.2
        let B := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter fun p ↦ p.2 < p.1
        let D := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter fun p ↦ p.1 = p.2
        have hAB : B = A.image Prod.swap := by
          ext ⟨a, b⟩; simp [A, B, Finset.mem_image]
        have hBcard : B.card = A.card := by
          rw [hAB, Finset.card_image_of_injective _ Prod.swap_injective]
        have hDcard : D.card = 2 * m := by
          refine (Finset.card_bij (fun p _ ↦ p.1)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ heq ↦ by
              have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
              have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
              exact Prod.ext heq (h1.symm.trans (heq.trans h2)))
            (fun a _ ↦ ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans ?_
          simp
        have hdisj1 : Disjoint A B := by
          rw [Finset.disjoint_left]; intro p hpA hpB
          exact lt_asymm (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
        have hdisj2 : Disjoint (A ∪ B) D := by
          rw [Finset.disjoint_left]; intro p hpAB hpD
          have heq := (Finset.mem_filter.mp hpD).2
          rcases Finset.mem_union.mp hpAB with hpA | hpB
          · exact ne_of_lt (Finset.mem_filter.mp hpA).2 heq
          · exact ne_of_gt (Finset.mem_filter.mp hpB).2 heq
        have hunion : (A ∪ B) ∪ D = Finset.univ := by
          ext ⟨a, b⟩; simp only [A, B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          rcases lt_trichotomy a b with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        have htot : A.card + B.card + D.card = (2 * m) * (2 * m) := by
          have := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
              Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
          exact this
        have hmul : (2 * m) * (2 * m - 1) + 2 * m = (2 * m) * (2 * m) := by
          cases hc : 2 * m with
          | zero => omega
          | succ n => simp [Nat.mul_succ]
        change 2 * A.card = (2 * m) * (2 * m - 1)
        omega
      have hmul2 : (2 * m) * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
      omega
    have hclq_card : clqPairs.card = (t - 1) * (m * (2 * m - 1)) := by
      have heq : clqPairs = (Finset.univ : Finset (Fin (t - 1))) ×ˢ
          ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter fun p ↦ p.1 < p.2) := by
        ext ⟨q, r₁, r₂⟩; simp [clqPairs]
      rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin, hlt_pairs]
    calc F_clq.card ≤ clqPairs.card := Finset.card_image_le
      _ = (t - 1) * m * (2 * m - 1) := by rw [hclq_card]; ring
  have hcard_bip : F_bip.card ≤ (3 * t - 1) * (2 * (t - 1) * m - 1) := by
    have h1 : ((Finset.univ : Finset (Fin t × Fin 3)).filter fun p ↦ p ≠ (i₀, 0)).card = 3 * t - 1 := by
      have heq : (Finset.univ : Finset (Fin t × Fin 3)).filter (fun p ↦ p ≠ (i₀, 0)) =
          Finset.univ.erase (i₀, 0) := by ext p; simp [Finset.mem_erase]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
      ring_nf
    have h2 : ((Finset.univ : Finset (Fin (t - 1) × Fin (2 * m))).filter
        fun p ↦ p ≠ (q₀, r₀)).card = 2 * (t - 1) * m - 1 := by
      have heq : (Finset.univ : Finset (Fin (t - 1) × Fin (2 * m))).filter (fun p ↦ p ≠ (q₀, r₀)) =
          Finset.univ.erase (q₀, r₀) := by ext p; simp [Finset.mem_erase]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
      have : (t - 1) * (2 * m) = 2 * (t - 1) * m := by ring
      rw [this]
    have hbip_eq : bipPairs =
        ((Finset.univ : Finset (Fin t × Fin 3)).filter fun p ↦ p ≠ (i₀, 0)) ×ˢ
        ((Finset.univ : Finset (Fin (t - 1) × Fin (2 * m))).filter fun p ↦ p ≠ (q₀, r₀)) := by
      ext ⟨a, b⟩; simp [bipPairs]
    calc F_bip.card ≤ bipPairs.card := Finset.card_image_le
      _ = (3 * t - 1) * (2 * (t - 1) * m - 1) := by
          rw [hbip_eq, Finset.card_product, h1, h2]
  have hcard_F : F.card ≤ (3 * t - 1) * (2 * (t - 1) * m) + (t - 1) * m * (2 * m - 1) + 1 := by
    have hun1 : F.card ≤ F_tri.card + (F_clq.card + F_bip.card) :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have hposL : 1 ≤ 2 * (t - 1) * m := by
      have : 1 ≤ t - 1 := by omega
      nlinarith
    have hid : 3 * t + (3 * t - 1) * (2 * (t - 1) * m - 1) =
        (3 * t - 1) * (2 * (t - 1) * m) + 1 := by
      cases hL : 2 * (t - 1) * m with
      | zero => omega
      | succ L' =>
        simp only [Nat.add_sub_cancel, Nat.mul_succ]
        omega
    omega
  refine ⟨F, hcard_F, ?_⟩
  -- Remaining graph `T = G \ fromEdgeSet F` is a rooted tree at `w₀` of depth `≤ 3`.
  let parent : V t m → V t m
    | .tri _ _ => w₀
    | .clq q r => if (q, r) = (q₀, r₀) then w₀ else u₀
    | .leaf q r _ => .clq q r
  let depth : V t m → ℕ
    | .tri _ _ => 1
    | .clq q r => if (q, r) = (q₀, r₀) then 0 else 2
    | .leaf q r _ => if (q, r) = (q₀, r₀) then 1 else 3
  refine isAcyclic_of_parent_depth parent depth ?_
  intro x y ⟨hxy, hnotF⟩
  have hmemF_absurd : s(x, y) ∈ F → False := fun hmem ↦ hnotF ⟨hmem, (G t m).ne_of_adj hxy⟩
  cases x with
  | tri i₁ c₁ =>
    cases y with
    | tri i₂ c₂ =>
      simp only [G, adj] at hxy
      rcases hxy with ⟨rfl, hne⟩
      exfalso; apply hmemF_absurd
      apply Finset.mem_union_left
      -- On `Fin 3`, any two distinct elements satisfy `c₂ = c₁ + 1` or `c₁ = c₂ + 1`.
      have hfin3 : c₂ = c₁ + 1 ∨ c₁ = c₂ + 1 := by fin_cases c₁ <;> fin_cases c₂ <;> simp_all
      rcases hfin3 with rfl | rfl
      · exact Finset.mem_image.mpr ⟨(i₁, c₁), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨(i₁, c₂), Finset.mem_univ _, Sym2.eq_swap⟩
    | clq q r =>
      by_cases hqr : (q, r) = (q₀, r₀)
      · rcases Prod.mk.inj hqr with ⟨rfl, rfl⟩
        right; refine ⟨rfl, ?_⟩; simp [depth]
      · by_cases hic : (i₁, c₁) = (i₀, 0)
        · rcases Prod.mk.inj hic with ⟨rfl, rfl⟩
          left; refine ⟨?_, ?_⟩
          · dsimp only [parent]; rw [if_neg hqr]
          · dsimp only [depth]; rw [if_neg hqr]; omega
        · exfalso; apply hmemF_absurd
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨((i₁, c₁), (q, r)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic, hqr⟩, rfl⟩))
    | leaf _ _ _ => simp [G, adj] at hxy
  | clq q₁ r₁ =>
    cases y with
    | tri i₂ c₂ =>
      by_cases hqr : (q₁, r₁) = (q₀, r₀)
      · rcases Prod.mk.inj hqr with ⟨rfl, rfl⟩
        left; refine ⟨rfl, ?_⟩; simp [depth]
      · by_cases hic : (i₂, c₂) = (i₀, 0)
        · rcases Prod.mk.inj hic with ⟨rfl, rfl⟩
          right; refine ⟨?_, ?_⟩
          · dsimp only [parent]; rw [if_neg hqr]
          · dsimp only [depth]; rw [if_neg hqr]; omega
        · exfalso; apply hmemF_absurd
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨((i₂, c₂), (q₁, r₁)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic, hqr⟩, Sym2.eq_swap⟩))
    | clq q₂ r₂ =>
      simp only [G, adj] at hxy
      rcases hxy with ⟨rfl, hne⟩
      exfalso; apply hmemF_absurd
      apply Finset.mem_union_right; apply Finset.mem_union_left
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_image.mpr ⟨(q₁, r₁, r₂),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(q₁, r₂, r₁),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Sym2.eq_swap⟩
    | leaf q₂ r₂ j =>
      simp only [G, adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      left; refine ⟨rfl, ?_⟩
      dsimp only [depth]; split_ifs <;> omega
  | leaf q₁ r₁ j =>
    cases y with
    | tri _ _ => simp [G, adj] at hxy
    | clq q₂ r₂ =>
      simp only [G, adj] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      right; refine ⟨rfl, ?_⟩
      dsimp only [depth]; split_ifs <;> omega
    | leaf _ _ _ => simp [G, adj] at hxy

/-- Every leaf has degree `1` in `FenSuper.G t m`, so is outside `twoCore (G t m)`. -/
lemma leaf_not_mem_twoCore (t m : ℕ) (q : Fin (t - 1)) (r : Fin (2 * m))
    (j : Fin ((t - 1) * m + 1)) :
    V.leaf q r j ∉ twoCore (G t m) := by
  intro hmem
  have hge2 : 2 ≤ ((twoCore (G t m)).filter ((G t m).Adj (.leaf q r j))).card :=
    two_le_twoCoreDeg_of_mem hmem
  have hsub : (twoCore (G t m)).filter ((G t m).Adj (.leaf q r j)) ⊆ {V.clq q r} := by
    intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    cases y with
    | tri _ _ => simp [G, adj] at hadj
    | leaf _ _ _ => simp [G, adj] at hadj
    | clq q' r' =>
      simp only [G, adj] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      exact Finset.mem_singleton_self _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hle
  omega

/-- Upper bound on `twoCoreDeg` in `FenSuper.G t m`:
every `tri` vertex has `twoCoreDeg ≤ 2 + 2 * (t - 1) * m` and every `clq` vertex has
`twoCoreDeg ≤ (2 * m - 1) + 3 * t`. -/
lemma twoCoreDeg_le (t m : ℕ) (v : V t m) (hv : v ∈ twoCore (G t m)) :
    twoCoreDeg (G t m) v ≤ max (2 + 2 * (t - 1) * m) (2 * m - 1 + 3 * t) := by
  classical
  cases v with
  | leaf q r j => exact absurd hv (leaf_not_mem_twoCore t m q r j)
  | tri i c =>
    have hsub : (twoCore (G t m)).filter ((G t m).Adj (.tri i c)) ⊆
        ({V.tri i (c + 1), V.tri i (c + 2)} : Finset (V t m)) ∪
        (Finset.univ : Finset (Fin (t - 1) × Fin (2 * m))).image (fun p ↦ V.clq p.1 p.2) := by
      intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      cases y with
      | leaf _ _ _ => simp [G, adj] at hadj
      | tri i' c' =>
        simp only [G, adj] at hadj
        rcases hadj with ⟨rfl, hne⟩
        apply Finset.mem_union_left
        have hc : c' = c + 1 ∨ c' = c + 2 := by fin_cases c <;> fin_cases c' <;> simp_all
        rcases hc with rfl | rfl <;> simp
      | clq q r =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q, r), Finset.mem_univ _, rfl⟩)
    have hcard : ((twoCore (G t m)).filter ((G t m).Adj (.tri i c))).card ≤
        2 + 2 * (t - 1) * m := by
      calc ((twoCore (G t m)).filter ((G t m).Adj (.tri i c))).card
          ≤ (({V.tri i (c + 1), V.tri i (c + 2)} : Finset (V t m)) ∪
              (Finset.univ : Finset (Fin (t - 1) × Fin (2 * m))).image
                (fun p ↦ V.clq p.1 p.2)).card := Finset.card_le_card hsub
        _ ≤ ({V.tri i (c + 1), V.tri i (c + 2)} : Finset (V t m)).card +
            ((Finset.univ : Finset (Fin (t - 1) × Fin (2 * m))).image
              (fun p ↦ V.clq p.1 p.2)).card := Finset.card_union_le _ _
        _ ≤ 2 + (Finset.univ : Finset (Fin (t - 1) × Fin (2 * m))).card :=
            Nat.add_le_add Finset.card_le_two Finset.card_image_le
        _ = 2 + 2 * (t - 1) * m := by
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    exact le_trans hcard (le_max_left _ _)
  | clq q r =>
    have hsub : (twoCore (G t m)).filter ((G t m).Adj (.clq q r)) ⊆
        ((Finset.univ : Finset (Fin (2 * m))).erase r).image (fun r' ↦ V.clq q r') ∪
        (Finset.univ : Finset (Fin t × Fin 3)).image (fun p ↦ V.tri p.1 p.2) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyC, hadj⟩
      cases y with
      | leaf q' r' j => exact absurd hyC (leaf_not_mem_twoCore t m q' r' j)
      | clq q' r' =>
        simp only [G, adj] at hadj
        rcases hadj with ⟨rfl, hne⟩
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨r', Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, rfl⟩)
      | tri i c =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, c), Finset.mem_univ _, rfl⟩)
    have hcard : ((twoCore (G t m)).filter ((G t m).Adj (.clq q r))).card ≤
        (2 * m - 1) + 3 * t := by
      calc ((twoCore (G t m)).filter ((G t m).Adj (.clq q r))).card
          ≤ (((Finset.univ : Finset (Fin (2 * m))).erase r).image (fun r' ↦ V.clq q r') ∪
              (Finset.univ : Finset (Fin t × Fin 3)).image (fun p ↦ V.tri p.1 p.2)).card :=
            Finset.card_le_card hsub
        _ ≤ (((Finset.univ : Finset (Fin (2 * m))).erase r).image (fun r' ↦ V.clq q r')).card +
            ((Finset.univ : Finset (Fin t × Fin 3)).image (fun p ↦ V.tri p.1 p.2)).card :=
            Finset.card_union_le _ _
        _ ≤ ((Finset.univ : Finset (Fin (2 * m))).erase r).card +
            (Finset.univ : Finset (Fin t × Fin 3)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = (2 * m - 1) + 3 * t := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r)]
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    exact le_trans hcard (le_max_right _ _)

/-- Parameter `k` of `FenSuper.G t m`: `k = (t - 1) * m + 1`. -/
abbrev kParam (t m : ℕ) : ℕ := (t - 1) * m + 1

/-- Linear index of `(q, r) ∈ Fin (t - 1) × Fin (2 * m)` in `0 .. 2 * (t - 1) * m - 1`. -/
def clqIdx {t m : ℕ} (q : Fin (t - 1)) (r : Fin (2 * m)) : ℕ :=
  q.val * (2 * m) + r.val

lemma clqIdx_lt {t m : ℕ} (q : Fin (t - 1)) (r : Fin (2 * m)) :
    clqIdx q r < 2 * (t - 1) * m := by
  unfold clqIdx
  have h1 : (q.val + 1) * (2 * m) ≤ (t - 1) * (2 * m) := Nat.mul_le_mul_right (2 * m) q.isLt
  have h2 : (t - 1) * (2 * m) = 2 * (t - 1) * m := by ring
  have h3 : (q.val + 1) * (2 * m) = q.val * (2 * m) + 2 * m := by ring
  have hr : r.val < 2 * m := r.isLt
  omega

lemma clqIdx_inj {t m : ℕ} {q₁ q₂ : Fin (t - 1)} {r₁ r₂ : Fin (2 * m)}
    (h : clqIdx q₁ r₁ = clqIdx q₂ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  unfold clqIdx at h
  have hpos : 0 < 2 * m := Nat.lt_of_le_of_lt (Nat.zero_le _) r₁.isLt
  have hq : q₁.val = q₂.val := by
    have hdiv : (2 * m * q₁.val + r₁.val) / (2 * m) = (2 * m * q₂.val + r₂.val) / (2 * m) := by
      simpa [mul_comm] using congrArg (· / (2 * m)) h
    rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt, Nat.add_zero, Nat.add_zero] at hdiv
    exact hdiv
  have hr : r₁.val = r₂.val := by rw [hq] at h; omega
  exact ⟨Fin.ext hq, Fin.ext hr⟩

/-- Exact degree of `tri i c` in `FenSuper.G t m`: `2 * kParam t m`. -/
lemma degree_tri (t m : ℕ) (i : Fin t) (c : Fin 3) :
    (G t m).degree (.tri i c) = 2 * kParam t m := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset (V t m) := {V.tri i (c + 1), V.tri i (c + 2)}
  let B : Finset (V t m) :=
    (Finset.univ : Finset (Fin (t - 1) × Fin (2 * m))).image fun p ↦ V.clq p.1 p.2
  have heq : (G t m).neighborFinset (.tri i c) = A ∪ B := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, A, B, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    cases y with
    | tri i' c' =>
      simp only [G, adj, V.tri.injEq, reduceCtorEq, exists_false, or_false]
      constructor
      · rintro ⟨rfl, hne⟩
        have hc : c' = c + 1 ∨ c' = c + 2 := by fin_cases c <;> fin_cases c' <;> simp_all
        rcases hc with rfl | rfl <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨rfl, ?_⟩ <;> fin_cases c <;> decide
    | clq q r =>
      simp only [G, adj, reduceCtorEq, false_or, true_iff, V.clq.injEq]
      exact ⟨(q, r), rfl, rfl⟩
    | leaf _ _ _ => simp [G, adj]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    rcases Finset.mem_image.mp hyB with ⟨⟨q, r⟩, _, rfl⟩
    simp [A] at hyA
  have hAcard : A.card = 2 := by
    refine Finset.card_pair ?_
    intro heq'
    have := ((V.tri.injEq i (c + 1) i (c + 2)).mp heq').2
    revert this; fin_cases c <;> decide
  have hBcard : B.card = 2 * (t - 1) * m := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
      rcases p₁ with ⟨q₁, r₁⟩; rcases p₂ with ⟨q₂, r₂⟩
      have := (V.clq.injEq q₁ r₁ q₂ r₂).mp h
      exact Prod.ext this.1 this.2)]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [heq, Finset.card_union_of_disjoint hdisj, hAcard, hBcard, kParam]
  ring

/-- Exact degree of `clq q r` in `FenSuper.G t m`: `(2 * m - 1) + kParam t m + 3 * t`. -/
lemma degree_clq (t m : ℕ) (q : Fin (t - 1)) (r : Fin (2 * m)) :
    (G t m).degree (.clq q r) = (2 * m - 1) + kParam t m + 3 * t := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset (V t m) := ((Finset.univ : Finset (Fin (2 * m))).erase r).image fun r' ↦ V.clq q r'
  let B : Finset (V t m) := (Finset.univ : Finset (Fin (kParam t m))).image fun j ↦ V.leaf q r j
  let C : Finset (V t m) := (Finset.univ : Finset (Fin t × Fin 3)).image fun p ↦ V.tri p.1 p.2
  have heq : (G t m).neighborFinset (.clq q r) = A ∪ (B ∪ C) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, A, B, C, Finset.mem_union, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    cases y with
    | clq q' r' =>
      simp only [G, adj, V.clq.injEq, reduceCtorEq, exists_false, or_false]
      constructor
      · rintro ⟨rfl, hne⟩; exact ⟨r', hne.symm, rfl, rfl⟩
      · rintro ⟨r'', hne, rfl, rfl⟩; exact ⟨rfl, hne.symm⟩
    | leaf q' r' j =>
      simp only [G, adj, reduceCtorEq, V.leaf.injEq, and_false, exists_false, or_false, false_or]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨j, rfl, rfl, rfl⟩
      · rintro ⟨j', rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | tri i c =>
      simp only [G, adj, reduceCtorEq, V.tri.injEq, and_false, exists_false, false_or, true_iff]
      exact ⟨(i, c), rfl, rfl⟩
  have hdisjBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro y hyB hyC
    rcases Finset.mem_image.mp hyB with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hyC with ⟨_, _, h⟩
    exact V.noConfusion h
  have hdisjA : Disjoint A (B ∪ C) := by
    rw [Finset.disjoint_left]; intro y hyA hyBC
    rcases Finset.mem_image.mp hyA with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hyBC with hyB | hyC
    · rcases Finset.mem_image.mp hyB with ⟨_, _, h⟩; exact V.noConfusion h
    · rcases Finset.mem_image.mp hyC with ⟨_, _, h⟩; exact V.noConfusion h
  have hAcard : A.card = 2 * m - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ ((V.clq.injEq _ _ _ _).mp h).2),
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = kParam t m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ ((V.leaf.injEq _ _ _ _ _ _).mp h).2.2),
        Finset.card_univ, Fintype.card_fin]
  have hCcard : C.card = 3 * t := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
      rcases p₁ with ⟨i₁, c₁⟩; rcases p₂ with ⟨i₂, c₂⟩
      have := (V.tri.injEq i₁ c₁ i₂ c₂).mp h
      exact Prod.ext this.1 this.2), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  rw [heq, Finset.card_union_of_disjoint hdisjA, Finset.card_union_of_disjoint hdisjBC,
      hAcard, hBcard, hCcard]
  ring

/-- Exact degree of `leaf q r j` in `FenSuper.G t m`: `1`. -/
lemma degree_leaf (t m : ℕ) (q : Fin (t - 1)) (r : Fin (2 * m)) (j : Fin (kParam t m)) :
    (G t m).degree (.leaf q r j) = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (G t m).neighborFinset (.leaf q r j) = {V.clq q r} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases y with
    | tri _ _ => simp [G, adj]
    | leaf _ _ _ => simp [G, adj]
    | clq q' r' =>
      simp only [G, adj, V.clq.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  rw [heq, Finset.card_singleton]

/-- Explicit rank function for the counterexample profile on `FenSuper.G t m`:
* `tri i c` ranks: `tri i (c + 1)` at `1`, first `k - 1` vertices of `L` at `2 .. k`,
  `tri i (c + 2)` at `k + 1`, last `k - 1` vertices of `L` at `k + 2 .. 2 * k`, self at `2 * k + 1`;
* `clq q r` ranks: other `2 * m - 1` vertices of clique `q` at `1 .. 2 * m - 1`,
  its `k` pendant leaves at `2 * m .. 2 * m + k - 1`, all `3 * t` triangle vertices at
  `2 * m + k .. 2 * m + k + 3 * t - 1`, self at `2 * m + k + 3 * t`;
* `leaf q r j` ranks: `clq q r` at `1`, self at `2`. -/
def rankFn (t m : ℕ) : V t m → V t m → ℕ
  | .tri _ c₁, .tri _ c₂ =>
      if c₂ = c₁ then 2 * kParam t m + 1
      else if c₂ = c₁ + 1 then 1
      else kParam t m + 1
  | .tri _ _, .clq q r =>
      let idx := clqIdx q r
      if idx < kParam t m - 1 then idx + 2 else idx + 3
  | .clq _ r₁, .clq _ r₂ =>
      if r₂ = r₁ then (2 * m - 1) + kParam t m + 3 * t + 1
      else if r₂.val < r₁.val then r₂.val + 1
      else r₂.val
  | .clq _ _, .leaf _ _ j => 2 * m + j.val
  | .clq _ _, .tri i c => 2 * m + kParam t m + (3 * i.val + c.val)
  | .leaf _ _ _, .clq _ _ => 1
  | .leaf _ _ _, .leaf _ _ _ => 2
  | _, _ => 0

/-- Construct the strict `GraphProfile (G t m)` from `rankFn t m`. -/
def profile {t m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) : GraphProfile (G t m) where
  rank := rankFn t m
  rank_pos u v huv := by
    cases u with
    | tri i c =>
      cases v with
      | tri i' c' =>
        simp only [G, adj] at huv
        simp only [rankFn, if_neg huv.2.symm]
        split_ifs <;> omega
      | clq q r =>
        simp only [rankFn]; split_ifs <;> omega
      | leaf _ _ _ => simp [G, adj] at huv
    | clq q r =>
      cases v with
      | clq q' r' =>
        simp only [G, adj] at huv
        simp only [rankFn, if_neg huv.2.symm]
        split_ifs with hlt
        · omega
        · have hne : r'.val ≠ r.val := fun h ↦ huv.2 (Fin.ext h.symm)
          omega
      | leaf q' r' j => simp only [rankFn]; omega
      | tri i c => simp only [rankFn]; omega
    | leaf q r j =>
      cases v with
      | clq q' r' => simp only [rankFn]; omega
      | tri _ _ => simp [G, adj] at huv
      | leaf _ _ _ => simp [G, adj] at huv
  rank_le u v huv := by
    cases u with
    | tri i c =>
      rw [degree_tri]
      cases v with
      | tri i' c' =>
        simp only [G, adj] at huv
        simp only [rankFn, if_neg huv.2.symm]
        split_ifs
        · unfold kParam; omega
        · unfold kParam; omega
      | clq q r =>
        simp only [rankFn]
        have hlt := clqIdx_lt q r
        have hmul : 2 * (t - 1) * m = 2 * ((t - 1) * m) := by ring
        have hk : kParam t m = (t - 1) * m + 1 := rfl
        split_ifs <;> omega
      | leaf _ _ _ => simp [G, adj] at huv
    | clq q r =>
      rw [degree_clq]
      cases v with
      | clq q' r' =>
        simp only [G, adj] at huv
        simp only [rankFn, if_neg huv.2.symm]
        have hr' : r'.val < 2 * m := r'.isLt
        have hr : r.val < 2 * m := r.isLt
        split_ifs <;> omega
      | leaf q' r' j =>
        simp only [rankFn]
        have hj : j.val < kParam t m := j.isLt
        omega
      | tri i c =>
        simp only [rankFn]
        have hi : i.val < t := i.isLt
        have hc : c.val < 3 := c.isLt
        omega
    | leaf q r j =>
      rw [degree_leaf]
      cases v with
      | clq q' r' => simp only [rankFn]; omega
      | tri _ _ => simp [G, adj] at huv
      | leaf _ _ _ => simp [G, adj] at huv
  rank_inj u v₁ v₂ h1 h2 heq := by
    cases u with
    | tri i c =>
      cases v₁ with
      | leaf _ _ _ => simp [G, adj] at h1
      | tri i₁ c₁ =>
        simp only [G, adj] at h1
        rcases h1 with ⟨rfl, hc1ne⟩
        cases v₂ with
        | leaf _ _ _ => simp [G, adj] at h2
        | tri i₂ c₂ =>
          simp only [G, adj] at h2
          rcases h2 with ⟨rfl, hc2ne⟩
          simp only [rankFn, if_neg hc1ne.symm, if_neg hc2ne.symm] at heq
          have hk1 : 1 < kParam t m + 1 := by unfold kParam; omega
          have hfin1 : c₁ = c + 1 ∨ c₁ = c + 2 := by fin_cases c <;> fin_cases c₁ <;> simp_all
          have hfin2 : c₂ = c + 1 ∨ c₂ = c + 2 := by fin_cases c <;> fin_cases c₂ <;> simp_all
          split_ifs at heq with h1a h2a h2b
          · rw [h1a, h2a]
          · omega
          · omega
          · rcases hfin1 with h | h; · exact absurd h h1a
            rcases hfin2 with h' | h'; · exact absurd h' h2b
            rw [h, h']
        | clq q₂ r₂ =>
          simp only [rankFn, if_neg hc1ne.symm] at heq
          have hlt := clqIdx_lt q₂ r₂
          have hk : 1 ≤ kParam t m := by unfold kParam; omega
          split_ifs at heq <;> omega
      | clq q₁ r₁ =>
        cases v₂ with
        | leaf _ _ _ => simp [G, adj] at h2
        | tri i₂ c₂ =>
          simp only [G, adj] at h2
          rcases h2 with ⟨rfl, hc2ne⟩
          simp only [rankFn, if_neg hc2ne.symm] at heq
          have hlt := clqIdx_lt q₁ r₁
          have hk : 1 ≤ kParam t m := by unfold kParam; omega
          split_ifs at heq <;> omega
        | clq q₂ r₂ =>
          simp only [rankFn] at heq
          have hidx : clqIdx q₁ r₁ = clqIdx q₂ r₂ := by split_ifs at heq <;> omega
          obtain ⟨rfl, rfl⟩ := clqIdx_inj hidx
          rfl
    | clq q r =>
      cases v₁ with
      | clq q₁ r₁ =>
        simp only [G, adj] at h1
        rcases h1 with ⟨rfl, hr1ne⟩
        cases v₂ with
        | clq q₂ r₂ =>
          simp only [G, adj] at h2
          rcases h2 with ⟨rfl, hr2ne⟩
          simp only [rankFn, if_neg hr1ne.symm, if_neg hr2ne.symm] at heq
          have hr1val : r₁.val ≠ r.val := fun h ↦ hr1ne (Fin.ext h.symm)
          have hr2val : r₂.val ≠ r.val := fun h ↦ hr2ne (Fin.ext h.symm)
          have heqval : r₁.val = r₂.val := by split_ifs at heq <;> omega
          exact congrArg (V.clq q) (Fin.ext heqval)
        | leaf q₂ r₂ j₂ =>
          simp only [rankFn, if_neg hr1ne.symm] at heq
          have hr1 : r₁.val < 2 * m := r₁.isLt
          have hr : r.val < 2 * m := r.isLt
          split_ifs at heq <;> omega
        | tri i₂ c₂ =>
          simp only [rankFn, if_neg hr1ne.symm] at heq
          have hr1 : r₁.val < 2 * m := r₁.isLt
          have hr : r.val < 2 * m := r.isLt
          split_ifs at heq <;> omega
      | leaf q₁ r₁ j₁ =>
        simp only [G, adj] at h1
        rcases h1 with ⟨rfl, rfl⟩
        cases v₂ with
        | clq q₂ r₂ =>
          simp only [G, adj] at h2
          rcases h2 with ⟨rfl, hr2ne⟩
          simp only [rankFn, if_neg hr2ne.symm] at heq
          have hr2 : r₂.val < 2 * m := r₂.isLt
          have hr : r.val < 2 * m := r.isLt
          split_ifs at heq <;> omega
        | leaf q₂ r₂ j₂ =>
          simp only [G, adj] at h2
          rcases h2 with ⟨rfl, rfl⟩
          simp only [rankFn] at heq
          exact congrArg (V.leaf q r) (Fin.ext (by omega))
        | tri i₂ c₂ =>
          simp only [rankFn] at heq
          have hj1 : j₁.val < kParam t m := j₁.isLt
          omega
      | tri i₁ c₁ =>
        cases v₂ with
        | clq q₂ r₂ =>
          simp only [G, adj] at h2
          rcases h2 with ⟨rfl, hr2ne⟩
          simp only [rankFn, if_neg hr2ne.symm] at heq
          have hr2 : r₂.val < 2 * m := r₂.isLt
          have hr : r.val < 2 * m := r.isLt
          split_ifs at heq <;> omega
        | leaf q₂ r₂ j₂ =>
          simp only [rankFn] at heq
          have hj2 : j₂.val < kParam t m := j₂.isLt
          omega
        | tri i₂ c₂ =>
          simp only [rankFn] at heq
          have hc1 : c₁.val < 3 := c₁.isLt
          have hc2 : c₂.val < 3 := c₂.isLt
          have hi : i₁.val = i₂.val := by omega
          have hc : c₁.val = c₂.val := by omega
          rw [Fin.ext hi, Fin.ext hc]
    | leaf q r j =>
      cases v₁ with
      | tri _ _ => simp [G, adj] at h1
      | leaf _ _ _ => simp [G, adj] at h1
      | clq q₁ r₁ =>
        simp only [G, adj] at h1
        rcases h1 with ⟨rfl, rfl⟩
        cases v₂ with
        | tri _ _ => simp [G, adj] at h2
        | leaf _ _ _ => simp [G, adj] at h2
        | clq q₂ r₂ =>
          simp only [G, adj] at h2
          rcases h2 with ⟨rfl, rfl⟩
          rfl
  rank_self u := by
    cases u with
    | tri i c => rw [degree_tri]; simp [rankFn]
    | clq q r => rw [degree_clq]; simp [rankFn]
    | leaf q r j => rw [degree_leaf]; simp [rankFn]

/-- **Core non-existence theorem for `FenSuper.G t m`:**
for all `t ≥ 2, m ≥ 1`, `FenSuper.G t m` has NO `((t - 1) * m + 1)`-stable matching on `profile ht hm`. -/
lemma not_graphBound_G {t m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) :
    ¬ GraphBound (G t m) (kParam t m) := by
  classical
  intro hgb
  obtain ⟨μ, hacc, hstab⟩ := hgb (profile ht hm)
  let k := kParam t m
  -- Step 1: in each clique `q : Fin (t - 1)`, at most one `r : Fin (2 * m)` is matched to a `tri` vertex.
  have hclq_at_most_one : ∀ q : Fin (t - 1), ∀ r₁ r₂ : Fin (2 * m),
      (∃ i₁ c₁, μ.val (.clq q r₁) = .tri i₁ c₁) →
      (∃ i₂ c₂, μ.val (.clq q r₂) = .tri i₂ c₂) → r₁ = r₂ := by
    intro q r₁ r₂ ⟨i₁, c₁, h1⟩ ⟨i₂, c₂, h2⟩
    by_contra hne
    -- `{clq q r₁, clq q r₂}` `k`-blocks `μ`!
    apply hstab (.clq q r₁) (.clq q r₂)
    refine ⟨by simp [G, adj, hne], fun h ↦ by rw [h] at h1; exact V.noConfusion h1, ?_, ?_⟩
    · change rankFn t m (.clq q r₁) (.clq q r₂) + k ≤ rankFn t m (.clq q r₁) (μ.val (.clq q r₁))
      rw [h1]
      simp only [rankFn, if_neg (Ne.symm hne)]
      have hr2 : r₂.val < 2 * m := r₂.isLt
      have hr1 : r₁.val < 2 * m := r₁.isLt
      split_ifs <;> omega
    · change rankFn t m (.clq q r₂) (.clq q r₁) + k ≤ rankFn t m (.clq q r₂) (μ.val (.clq q r₂))
      rw [h2]
      simp only [rankFn, if_neg hne]
      have hr2 : r₂.val < 2 * m := r₂.isLt
      have hr1 : r₁.val < 2 * m := r₁.isLt
      split_ifs <;> omega
  -- Step 2: the set `hit : Finset (Fin t)` of triangles having a vertex matched to some `clq` has
  -- cardinality `≤ t - 1 < t`.
  let hit : Finset (Fin t) := Finset.univ.filter fun i ↦
    ∃ (c : Fin 3) (q : Fin (t - 1)) (r : Fin (2 * m)), μ.val (.tri i c) = .clq q r
  have hhit_le : hit.card ≤ t - 1 := by
    -- Every `i ∈ hit` maps to a witness `q : Fin (t - 1)`, injectively!
    let f : {i // i ∈ hit} → Fin (t - 1) := fun i ↦
      ((Finset.mem_filter.mp i.2).2).choose_spec.choose
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have hspec1 := ((Finset.mem_filter.mp i₁.2).2).choose_spec.choose_spec
      have hspec2 := ((Finset.mem_filter.mp i₂.2).2).choose_spec.choose_spec
      set c₁ := ((Finset.mem_filter.mp i₁.2).2).choose
      set q₁ := f i₁
      set r₁ := hspec1.choose
      have hμ1 : μ.val (.tri i₁.1 c₁) = .clq q₁ r₁ := hspec1.choose_spec
      set c₂ := ((Finset.mem_filter.mp i₂.2).2).choose
      set q₂ := f i₂
      set r₂ := hspec2.choose
      have hμ2 : μ.val (.tri i₂.1 c₂) = .clq q₂ r₂ := hspec2.choose_spec
      have hqeq : q₁ = q₂ := heq
      rw [← hqeq] at hμ2
      have hinv1 : μ.val (.clq q₁ r₁) = .tri i₁.1 c₁ := by rw [← hμ1, μ.2]
      have hinv2 : μ.val (.clq q₁ r₂) = .tri i₂.1 c₂ := by rw [← hμ2, μ.2]
      have hreq : r₁ = r₂ := hclq_at_most_one q₁ r₁ r₂ ⟨i₁.1, c₁, hinv1⟩ ⟨i₂.1, c₂, hinv2⟩
      rw [← hreq] at hinv2
      have htri_eq : V.tri i₁.1 c₁ = V.tri i₂.1 c₂ := hinv1.symm.trans hinv2
      exact Subtype.ext ((V.tri.injEq _ _ _ _).mp htri_eq).1
    have hcard_le := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_coe, Fintype.card_fin] at hcard_le
    exact hcard_le
  -- Step 3: pick a triangle `i₀ : Fin t` NOT in `hit`.
  have hex_i₀ : ∃ i₀ : Fin t, i₀ ∉ hit := by
    by_contra hall
    push_neg at hall
    have hsub : (Finset.univ : Finset (Fin t)) ⊆ hit := fun i _ ↦ hall i
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨i₀, hi₀_not⟩ := hex_i₀
  have hno_clq : ∀ (c : Fin 3) (q : Fin (t - 1)) (r : Fin (2 * m)), μ.val (.tri i₀ c) ≠ .clq q r := by
    intro c q r heq
    exact hi₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, c, q, r, heq⟩)
  -- Every vertex `tri i₀ c` is mapped by `μ` into `{tri i₀ 0, tri i₀ 1, tri i₀ 2}`.
  have hpres : ∀ c : Fin 3, ∃ c' : Fin 3, μ.val (.tri i₀ c) = .tri i₀ c' := by
    intro c
    rcases hacc (.tri i₀ c) with hfix | hadj
    · exact ⟨c, hfix⟩
    · cases hm : μ.val (.tri i₀ c) with
      | tri i' c' =>
        rw [hm] at hadj; simp only [G, adj] at hadj
        exact ⟨c', by rw [hadj.1]⟩
      | clq q r => exact absurd hm (hno_clq c q r)
      | leaf _ _ _ => rw [hm] at hadj; simp [G, adj] at hadj
  -- Any involution on `Fin 3` has a fixed point `c₀ : Fin 3`!
  have hex_fix : ∃ c₀ : Fin 3, μ.val (.tri i₀ c₀) = .tri i₀ c₀ := by
    obtain ⟨c0, h0⟩ := hpres 0
    obtain ⟨c1, h1⟩ := hpres 1
    obtain ⟨c2, h2⟩ := hpres 2
    by_cases hf0 : c0 = 0
    · exact ⟨0, hf0 ▸ h0⟩
    by_cases hf1 : c1 = 1
    · exact ⟨1, hf1 ▸ h1⟩
    by_cases hf2 : c2 = 2
    · exact ⟨2, hf2 ▸ h2⟩
    -- Otherwise `c0 ∈ {1, 2}` and `μ² = id` forces the remaining element to be fixed!
    have hinv0 := μ.2 (.tri i₀ 0)
    rw [h0] at hinv0
    have hc0_cases : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by fin_cases c0 <;> simp
    have hc1_cases : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by fin_cases c1 <;> simp
    have hc2_cases : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 := by fin_cases c2 <;> simp
    rcases hc0_cases with rfl | rfl | rfl
    · exact absurd rfl hf0
    · rw [h1] at hinv0
      have hc1_0 : c1 = 0 := ((V.tri.injEq _ _ _ _).mp hinv0).2
      have hinv2 := μ.2 (.tri i₀ 2)
      rw [h2] at hinv2
      rcases hc2_cases with rfl | rfl | rfl
      · rw [h0] at hinv2; exact absurd (((V.tri.injEq _ _ _ _).mp hinv2).2) (by decide)
      · rw [h1, hc1_0] at hinv2; exact absurd (((V.tri.injEq _ _ _ _).mp hinv2).2) (by decide)
      · exact absurd rfl hf2
    · rw [h2] at hinv0
      have hc2_0 : c2 = 0 := ((V.tri.injEq _ _ _ _).mp hinv0).2
      have hinv1 := μ.2 (.tri i₀ 1)
      rw [h1] at hinv1
      rcases hc1_cases with rfl | rfl | rfl
      · rw [h0] at hinv1; exact absurd (((V.tri.injEq _ _ _ _).mp hinv1).2) (by decide)
      · exact absurd rfl hf1
      · rw [h2, hc2_0] at hinv1; exact absurd (((V.tri.injEq _ _ _ _).mp hinv1).2) (by decide)
  obtain ⟨c₀, hfix₀⟩ := hex_fix
  -- Step 4: `{tri i₀ c₀, tri i₀ (c₀ + 2)}` `k`-blocks `μ`!
  let u : V t m := .tri i₀ c₀
  let v : V t m := .tri i₀ (c₀ + 2)
  have hne_c : c₀ ≠ c₀ + 2 := by fin_cases c₀ <;> decide
  have hne_c1 : c₀ + 2 ≠ c₀ + 1 := by fin_cases c₀ <;> decide
  have hc_succ : (c₀ + 2) + 1 = c₀ := by fin_cases c₀ <;> decide
  have hμv_ne_u : μ.val v ≠ u := fun h ↦ by
    have := μ.2 v; rw [h, hfix₀] at this
    exact hne_c (((V.tri.injEq _ _ _ _).mp this).2)
  apply hstab u v
  refine ⟨by simp [G, adj, u, v, hne_c], fun h ↦ by rw [hfix₀] at h; exact hne_c (((V.tri.injEq _ _ _ _).mp h).2), ?_, ?_⟩
  · change rankFn t m u v + k ≤ rankFn t m u (μ.val u)
    rw [hfix₀]
    simp only [u, v, rankFn, ↓reduceIte, if_neg hne_c.symm, if_neg hne_c1]
    omega
  · change rankFn t m v u + k ≤ rankFn t m v (μ.val v)
    obtain ⟨cv, hμv⟩ := hpres (c₀ + 2)
    rw [hμv]
    have hcv_ne : cv ≠ c₀ := fun h ↦ hμv_ne_u (hμv.trans (congrArg (V.tri i₀) h))
    have hcv_ne_succ : cv ≠ (c₀ + 2) + 1 := hc_succ.symm ▸ hcv_ne
    simp only [u, v, rankFn, if_neg hne_c, if_pos hc_succ.symm, if_neg hcv_ne_succ]
    split_ifs <;> omega

lemma graphThreshold_G_ge {t m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) :
    (t - 1) * m + 2 ≤ graphThreshold (G t m) := by
  by_contra hlt
  push_neg at hlt
  have hle : graphThreshold (G t m) ≤ kParam t m := by unfold kParam; omega
  obtain ⟨_, hgb⟩ := graphThreshold_spec (G t m)
  exact not_graphBound_G ht hm (fun p ↦ by
    obtain ⟨μ, hacc, hstab⟩ := hgb p
    exact ⟨μ, hacc, fun i j ⟨h1, h2, h3, h4⟩ ↦ hstab i j ⟨h1, h2, by omega, by omega⟩⟩)

/-- Exact threshold equality for `FenSuper.G t m` whenever `2 * m + 3 * t ≤ 2 * (t - 1) * m + 3`. -/
lemma graphThreshold_G_eq {t m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m)
    (hbal : 2 * m + 3 * t ≤ 2 * (t - 1) * m + 3) :
    graphThreshold (G t m) = (t - 1) * m + 2 := by
  apply le_antisymm
  · have hcore : ∀ v ∈ twoCore (G t m), twoCoreDeg (G t m) v ≤ 2 * kParam t m := by
      intro v hv
      have h1 := twoCoreDeg_le t m v hv
      have hmul : 2 * (t - 1) * m = 2 * ((t - 1) * m) := by ring
      unfold kParam
      omega
    have hle := graphThreshold_le_of_twoCoreDeg_le hcore
    have hdiv : (2 * kParam t m) / 2 + 1 = (t - 1) * m + 2 := by unfold kParam; omega
    omega
  · exact graphThreshold_G_ge ht hm

end FenSuper

private lemma feedbackEdgeLe_mono {α : Type*} {G : SimpleGraph α} {e₁ e₂ : ℕ}
    (h : FeedbackEdgeLe G e₁) (hle : e₁ ≤ e₂) : FeedbackEdgeLe G e₂ :=
  let ⟨F, hcard, hacyc⟩ := h
  ⟨F, hcard.trans hle, hacyc⟩

private lemma feedbackEdgeLe_of_iso {α β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (iso : G ≃g H) {e : ℕ}
    (hG : FeedbackEdgeLe G e) : FeedbackEdgeLe H e := by
  classical
  obtain ⟨F, hFcard, hFacyc⟩ := hG
  refine ⟨F.image (Sym2.map iso.toEquiv), (Finset.card_image_le).trans hFcard, ?_⟩
  intro u p hp
  let φ : (H.deleteEdges (F.image (Sym2.map iso.toEquiv) : Set (Sym2 β))) →g
      (G.deleteEdges (F : Set (Sym2 α))) :=
    { toFun := iso.symm
      map_rel' := fun {x y} hxy ↦ by
        rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
        refine ⟨(iso.symm.map_rel_iff).mpr hxy.1, fun hmem ↦ hxy.2 ?_⟩
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨s(iso.symm x, iso.symm y), hmem, ?_⟩
        simp [Sym2.map_pair_eq] }
  have hφ_inj : Function.Injective φ := iso.symm.injective
  have hpc : (p.map φ).IsCycle := hp.map hφ_inj
  exact hFacyc (p.map φ) hpc

private lemma graphThreshold_of_iso {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (iso : G ≃g H) : graphThreshold H = graphThreshold G := by
  apply le_antisymm
  · exact graphThreshold_le (graphThreshold_spec G).1
      (GraphBound.of_equiv iso.symm (fun _ _ ↦ iso.symm.map_rel_iff.symm) (graphThreshold_spec G).2)
  · exact graphThreshold_le (graphThreshold_spec H).1
      (GraphBound.of_equiv iso.toEquiv (fun _ _ ↦ iso.map_rel_iff.symm) (graphThreshold_spec H).2)

/-- **Two-parameter connected family witnessing `Θ(e^{2/3})` feedback-edge threshold:**
for every `t ≥ 2` and `m ≥ 1`, there is a connected finite graph `G` with
`FeedbackEdgeLe G ((3 * t - 1) * (2 * (t - 1) * m) + (t - 1) * m * (2 * m - 1) + 1)`
and `graphThreshold G ≥ (t - 1) * m + 2`. -/
theorem exists_connected_feedbackEdgeLe_twoParam_graphThreshold_ge (t m : ℕ) (ht : 2 ≤ t)
    (hm : 1 ≤ m) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      FeedbackEdgeLe G ((3 * t - 1) * (2 * (t - 1) * m) + (t - 1) * m * (2 * m - 1) + 1) ∧
      (t - 1) * m + 2 ≤ graphThreshold G := by
  classical
  let e := Fintype.equivFin (FenSuper.V t m)
  let G : SimpleGraph (Fin (Fintype.card (FenSuper.V t m))) :=
    SimpleGraph.comap e.symm (FenSuper.G t m)
  let iso : FenSuper.G t m ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [G] }
  refine ⟨Fintype.card (FenSuper.V t m), G, inferInstance,
    iso.connected_iff.mp (FenSuper.connected_G ht hm),
    feedbackEdgeLe_of_iso iso (FenSuper.feedbackEdgeLe_G ht hm), ?_⟩
  rw [graphThreshold_of_iso iso]
  exact FenSuper.graphThreshold_G_ge ht hm

/-- **Exact threshold for the two-parameter connected family:**
under the balance condition `2 * m + 3 * t ≤ 2 * (t - 1) * m + 3` (which holds whenever `t ≥ 5, m ≥ 2`
or `t ≥ 3, m ≥ 3`), the graph `G` from `exists_connected_feedbackEdgeLe_twoParam_graphThreshold_ge`
satisfies exact equality `graphThreshold G = (t - 1) * m + 2`. -/
theorem exists_connected_feedbackEdgeLe_twoParam_graphThreshold_eq (t m : ℕ) (ht : 2 ≤ t)
    (hm : 1 ≤ m) (hbal : 2 * m + 3 * t ≤ 2 * (t - 1) * m + 3) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      FeedbackEdgeLe G ((3 * t - 1) * (2 * (t - 1) * m) + (t - 1) * m * (2 * m - 1) + 1) ∧
      graphThreshold G = (t - 1) * m + 2 := by
  classical
  let e := Fintype.equivFin (FenSuper.V t m)
  let G : SimpleGraph (Fin (Fintype.card (FenSuper.V t m))) :=
    SimpleGraph.comap e.symm (FenSuper.G t m)
  let iso : FenSuper.G t m ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [G] }
  refine ⟨Fintype.card (FenSuper.V t m), G, inferInstance,
    iso.connected_iff.mp (FenSuper.connected_G ht hm),
    feedbackEdgeLe_of_iso iso (FenSuper.feedbackEdgeLe_G ht hm), ?_⟩
  rw [graphThreshold_of_iso iso]
  exact FenSuper.graphThreshold_G_eq ht hm hbal

private lemma fen_cubic_formula (s : ℕ) (hs : 1 ≤ s) :
    (3 * (s + 1) - 1) * (2 * ((s + 1) - 1) * (3 * s)) +
      ((s + 1) - 1) * (3 * s) * (2 * (3 * s) - 1) + 1 =
      36 * s ^ 3 + 9 * s ^ 2 + 1 := by
  have h1 : (s + 1) - 1 = s := by omega
  have h2 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
  have h3 : 2 * (3 * s) = 6 * s := by omega
  rw [h1, h2, h3]
  have hsub : s * (3 * s) * (6 * s - 1) + 3 * s ^ 2 = 18 * s ^ 3 := by
    have h6s : 1 ≤ 6 * s := by omega
    have hdist := Nat.mul_sub_left_distrib (s * (3 * s)) (6 * s) 1
    have hle : s * (3 * s) ≤ s * (3 * s) * (6 * s) := Nat.le_mul_of_pos_right _ (by omega)
    have hm1 : s * (3 * s) = 3 * s ^ 2 := by ring
    have hm2 : s * (3 * s) * (6 * s) = 18 * s ^ 3 := by ring
    omega
  have hm3 : (3 * s + 2) * (2 * s * (3 * s)) = 18 * s ^ 3 + 12 * s ^ 2 := by ring
  omega

/-- **Balanced one-parameter cubic family `(t, m) = (s + 1, 3 * s)`:**
for every `s ≥ 2`, there is a connected finite graph `G` with
`FeedbackEdgeLe G (36 * s ^ 3 + 9 * s ^ 2 + 1)` and exact threshold
`graphThreshold G = 3 * s ^ 2 + 2` (matching the `Θ(e^{2/3})` upper bound up to an explicit
constant factor: `e^2 / K(G)^3 → 48`). -/
theorem exists_connected_feedbackEdgeLe_cubic_graphThreshold_eq (s : ℕ) (hs : 2 ≤ s) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      FeedbackEdgeLe G (36 * s ^ 3 + 9 * s ^ 2 + 1) ∧
      graphThreshold G = 3 * s ^ 2 + 2 := by
  have hbal : 2 * (3 * s) + 3 * (s + 1) ≤ 2 * ((s + 1) - 1) * (3 * s) + 3 := by
    have hsub : (s + 1) - 1 = s := by omega
    rw [hsub]
    nlinarith
  obtain ⟨n, G, inst, hconn, hfen, hthr⟩ :=
    exists_connected_feedbackEdgeLe_twoParam_graphThreshold_eq (s + 1) (3 * s) (by omega) (by omega) hbal
  refine ⟨n, G, inst, hconn, fen_cubic_formula s (by omega) ▸ hfen, ?_⟩
  rw [hthr]
  have hsub : (s + 1) - 1 = s := by omega
  rw [hsub]; ring

private lemma fen_K3_one : FeedbackEdgeLe (⊤ : SimpleGraph (Fin 3)) 1 := by
  refine ⟨{s((0 : Fin 3), (1 : Fin 3))}, by simp, ?_⟩
  let parent : Fin 3 → Fin 3 := fun _ ↦ 2
  let depth : Fin 3 → ℕ := fun v ↦ if v = 2 then 0 else 1
  refine isAcyclic_of_parent_depth parent depth ?_
  intro x y hxy
  rw [SimpleGraph.sdiff_adj] at hxy
  rcases hxy with ⟨hne, hnot⟩
  simp only [SimpleGraph.fromEdgeSet_adj, Finset.coe_singleton, Set.mem_singleton_iff, not_and,
    not_not] at hnot
  fin_cases x <;> fin_cases y
  · exact absurd rfl hne
  · exact absurd (hnot (by simp)) hne
  · right; refine ⟨rfl, ?_⟩; simp [depth]
  · exact absurd (hnot (by simp)) hne
  · exact absurd rfl hne
  · right; refine ⟨rfl, ?_⟩; simp [depth]
  · left; refine ⟨rfl, ?_⟩; simp [depth]
  · left; refine ⟨rfl, ?_⟩; simp [depth]
  · exact absurd rfl hne

private lemma cubic_step_ineq (s : ℕ) (hs : 1 ≤ s) :
    (36 * (s + 1) ^ 3 + 9 * (s + 1) ^ 2 + 1) ^ 2 ≤ 845 * (3 * s ^ 2 + 2) ^ 3 := by
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, s = u + 1 := ⟨s - 1, by omega⟩
  have hdiff :
      845 * (3 * (u + 1) ^ 2 + 2) ^ 3 =
        (36 * (u + 1 + 1) ^ 3 + 9 * (u + 1 + 1) ^ 2 + 1) ^ 2 +
          (76050 * u + 281151 * u ^ 2 + 404820 * u ^ 3 + 303534 * u ^ 4 +
            120690 * u ^ 5 + 21519 * u ^ 6) := by
    ring
  omega

/-- **Matching `Ω(e^{2/3})` lower bound for every feedback edge budget `e ≥ 1`:**
for every `e ≥ 1`, there is a connected finite graph `G` with `FeedbackEdgeLe G e` and
`e ^ 2 ≤ 845 * (graphThreshold G) ^ 3`. Combined with
`graphThreshold_cube_le_eight_mul_feedbackEdge_sq` (`(graphThreshold G) ^ 3 ≤ 8 * e ^ 2`),
this pins down the extremal maximum `max_{fen(G) ≤ e} graphThreshold G = Θ(e^{2/3})` across all `e ≥ 1`. -/
theorem exists_connected_feedbackEdgeLe_graphThreshold_cube_ge (e : ℕ) (he : 1 ≤ e) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      FeedbackEdgeLe G e ∧
      e ^ 2 ≤ 845 * (graphThreshold G) ^ 3 := by
  by_cases hsmall : e < 46
  · refine ⟨3, (⊤ : SimpleGraph (Fin 3)), inferInstance, ?_, feedbackEdgeLe_mono fen_K3_one he, ?_⟩
    · exact SimpleGraph.Connected.mk fun u v ↦ by
        by_cases huv : u = v
        · subst huv; exact SimpleGraph.Reachable.refl u
        · exact SimpleGraph.Adj.reachable huv
    · have hk3 : 2 ≤ graphThreshold (⊤ : SimpleGraph (Fin 3)) := by
        by_contra hlt
        push_neg at hlt
        have hle1 : graphThreshold (⊤ : SimpleGraph (Fin 3)) ≤ 1 := by omega
        exact not_graphBound_top_three
          ((graphThreshold_spec (⊤ : SimpleGraph (Fin 3))).2.of_le hle1)
      have hcube : 8 ≤ (graphThreshold (⊤ : SimpleGraph (Fin 3))) ^ 3 := by
        simpa using Nat.pow_le_pow_left hk3 3
      nlinarith
  · push_neg at hsmall
    -- Pick the largest `s ≥ 1` such that `36 * s^3 + 9 * s^2 + 1 ≤ e`.
    let S : Finset ℕ :=
      (Finset.range (e + 1)).filter fun s ↦ 1 ≤ s ∧ 36 * s ^ 3 + 9 * s ^ 2 + 1 ≤ e
    have h1mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, by omega⟩
    let s : ℕ := S.max' ⟨1, h1mem⟩
    have hs_mem : s ∈ S := Finset.max'_mem S ⟨1, h1mem⟩
    have hs_ge1 : 1 ≤ s := (Finset.mem_filter.mp hs_mem).2.1
    have hs_le_e : 36 * s ^ 3 + 9 * s ^ 2 + 1 ≤ e := (Finset.mem_filter.mp hs_mem).2.2
    have hnext : e < 36 * (s + 1) ^ 3 + 9 * (s + 1) ^ 2 + 1 := by
      by_contra hle
      push_neg at hle
      have hs1_lt : s + 1 < e + 1 := by nlinarith
      have hs1_mem : s + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs1_lt, by omega, hle⟩
      have hmax := Finset.le_max' S (s + 1) hs1_mem
      omega
    obtain ⟨n, G, inst, hconn, hfen, hthr⟩ :=
      exists_connected_feedbackEdgeLe_twoParam_graphThreshold_ge (s + 1) (3 * s) (by omega) (by omega)
    have hfen_e : FeedbackEdgeLe G e :=
      feedbackEdgeLe_mono (fen_cubic_formula s hs_ge1 ▸ hfen) hs_le_e
    have hthr_s : 3 * s ^ 2 + 2 ≤ graphThreshold G := by
      have hsub : (s + 1) - 1 = s := by omega
      rw [hsub] at hthr
      nlinarith
    refine ⟨n, G, inst, hconn, hfen_e, ?_⟩
    have hstep := cubic_step_ineq s hs_ge1
    have hpow_le : (3 * s ^ 2 + 2) ^ 3 ≤ (graphThreshold G) ^ 3 := Nat.pow_le_pow_left hthr_s 3
    have he_sq : e ^ 2 ≤ (36 * (s + 1) ^ 3 + 9 * (s + 1) ^ 2 + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.le_of_lt hnext) 2
    nlinarith

/-- **Strict exponent separation between `|E(G)|` and `fen(G)` (refutation of the naive `O(e^{1/2})` bound):**
for every constant `C : ℕ`, there exist `e ≥ 1` and a connected finite graph `G` with
`FeedbackEdgeLe G e` and `C * e < (graphThreshold G) ^ 2`. In contrast, by
`graphThreshold_sq_lt_three_mul_edges`, every graph with `m ≥ 1` edges (and every graph with
`2 ≤ graphThreshold G`) satisfies `(graphThreshold G) ^ 2 < 3 * m`. -/
theorem exists_connected_feedbackEdgeLe_super_sqrt (C : ℕ) :
    ∃ (e : ℕ), 1 ≤ e ∧
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧
        FeedbackEdgeLe G e ∧
        C * e < (graphThreshold G) ^ 2 := by
  let s : ℕ := 6 * C + 2
  have hs : 2 ≤ s := by omega
  obtain ⟨n, G, inst, hconn, hfen, hthr⟩ :=
    exists_connected_feedbackEdgeLe_cubic_graphThreshold_eq s hs
  refine ⟨36 * s ^ 3 + 9 * s ^ 2 + 1, by nlinarith, n, G, inst, hconn, hfen, ?_⟩
  rw [hthr]
  have h1 : 36 * s ^ 3 + 9 * s ^ 2 + 1 ≤ 46 * s ^ 3 := by nlinarith
  have h2 : C * (36 * s ^ 3 + 9 * s ^ 2 + 1) ≤ C * (46 * s ^ 3) := Nat.mul_le_mul_left C h1
  have h3 : C * (46 * s ^ 3) < 9 * s ^ 4 := by
    have : 46 * C < 9 * s := by omega
    have hs3 : 0 < s ^ 3 := by positivity
    nlinarith [mul_lt_mul_of_pos_right this hs3]
  have h4 : 9 * s ^ 4 < (3 * s ^ 2 + 2) ^ 2 := by nlinarith
  omega

end Roommates
