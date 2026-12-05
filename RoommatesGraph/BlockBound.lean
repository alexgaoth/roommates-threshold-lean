import RoommatesGraph.Defs
import RoommatesGraph.Upper
import RoommatesGraph.Bipartite
import RoommatesGraph.MatchingNumber
import RoommatesGraph.TwoDegenerateUnbounded
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card

/-!
# Exact Block-Degree, Cactus, Block-Order, and Circumference Stability Thresholds (Theorem 47)

This module establishes a complete, zero-gap extremal theory for the graph stability threshold
`K(G)` under biconnected-component (block) and cycle-length parameters, with **no** upper bound
on the global maximum degree `Δ(G)` or vertex order `|V(G)|`:

1. **Master Block-Parent Bound** (`graphBound_of_blockParent`): any finite graph admitting a
   well-founded adhesion-`1` parent map `par : V → Option V` whose non-child degree at every
   vertex is at most `k - 1` (`k ≥ 1`) satisfies `GraphBound G k` (hence `K(G) ≤ k`), via a
   direct top-down matching that leaves at most one non-`k`-immune vertex per block.
2. **Exact Block-Degree Extremal Theorem**: if every `2`-connected induced subgraph of `G` has
   maximum degree at most `d` (`BlockMaxDegLe G d`), then
   `graphThreshold G ≤ if d ≤ 1 then 1 else d + 1`, and equality is attained for every `d : ℕ`
   (`K_1` for `d ≤ 1`, `TwoDeg.G d false` for `d ≥ 2`).
3. **Exact Cactus Graph Theorem**: `IsCactus G ↔ BlockMaxDegLe G 2` (every edge belongs to at
   most one simple cycle), `graphThreshold G ≤ 3` for every finite cactus graph, and `3` is
   attained by a connected `33`-vertex triangle cactus (`TwoDeg.G 2 false`).
4. **Exact Block-Order Extremal Theorem**: if every `2`-connected induced subgraph of `G` has
   order at most `b` (`BlockMaxOrderLe G b`), then
   `graphThreshold G ≤ if b ≤ 2 then 1 else b`, and equality is attained for every `b : ℕ`.
5. **Sharp Circumference Phase Transition**: `c(G) ≤ 2 → K(G) = 1`; `c(G) ≤ 3 → K(G) ≤ 3`
   with exact maximum `3`; whereas `c(G) ≤ 4` has unbounded `K(G)` and attains `degreeThreshold Δ`
   for every `Δ : ℕ`.
-/

namespace Roommates

/-! ### Section 1: Standard definitions of 2-connectivity, block parameters, cacti, circumference -/

/-- A finite simple graph is `2`-connected (non-separable on at least `3` vertices) if it has at
least `3` vertices, is connected, and remains connected after deleting any single vertex. -/
def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected

/-- Every `2`-connected induced subgraph of `G` has maximum degree at most `d`, and if `d = 0`
then `G` is edgeless (`Δ_block(G) ≤ d`). -/
def BlockMaxDegLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  (d = 0 → ∀ u v, ¬ G.Adj u v) ∧
  ∀ S : Finset V, IsTwoConnected (G.induce (S : Set V)) →
    ∀ v ∈ S, (S.filter fun u ↦ G.Adj v u).card ≤ d

/-- Every `2`-connected induced subgraph of `G` has at most `b` vertices, and if `b ≤ 1` then `G`
is edgeless (`order_block(G) ≤ b`). -/
def BlockMaxOrderLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (b : ℕ) : Prop :=
  (b ≤ 1 → ∀ u v, ¬ G.Adj u v) ∧
  ∀ S : Finset V, IsTwoConnected (G.induce (S : Set V)) → S.card ≤ b

/-- A simple graph `G` is a **cactus** if every edge belongs to at most one simple cycle
(equivalently, any two simple cycles sharing an edge have identical edge sets). -/
def IsCactus {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u u) (q : G.Walk v v),
    p.IsCycle → q.IsCycle → (∃ e, e ∈ p.edges ∧ e ∈ q.edges) →
      ∀ e, e ∈ p.edges ↔ e ∈ q.edges

/-- Every simple cycle of `G` has length at most `ℓ` (`circumference(G) ≤ ℓ`). -/
def CircumferenceLe {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → p.length ≤ ℓ

/-! ### Section 2: Master Block-Parent Bound -/

section BlockParent

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma card_lt_rank_eq (G : SimpleGraph V) [DecidableRel G.Adj] (p : GraphProfile G)
    (v w : V) (hvw : G.Adj v w) :
    (Finset.univ.filter fun u ↦ G.Adj v u ∧ p.rank v u < p.rank v w).card = p.rank v w - 1 := by
  have h1 : 1 ≤ p.rank v w := p.rank_pos v w hvw
  have hle : p.rank v w ≤ G.degree v := p.rank_le v w hvw
  have hmaps : Set.MapsTo (p.rank v) (G.neighborFinset v : Set V)
      (Finset.Icc 1 (G.degree v) : Set ℕ) := by
    intro u hu
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨p.rank_pos v u hu, p.rank_le v u hu⟩
  have hinj : Set.InjOn (p.rank v) (G.neighborFinset v : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    exact p.rank_inj v u₁ u₂ hu₁ hu₂ heq
  have hsurj : Set.SurjOn (p.rank v) (G.neighborFinset v : Set V)
      (Finset.Icc 1 (G.degree v) : Set ℕ) := by
    have hcard_eq : (G.neighborFinset v).card = (Finset.Icc 1 (G.degree v)).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]; omega
    have hImg : (G.neighborFinset v).image (p.rank v) = Finset.Icc 1 (G.degree v) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
        exact hmaps hu
      · rw [Finset.card_image_of_injOn hinj, hcard_eq]
    intro r hr
    rw [Finset.mem_coe, ← hImg, Finset.mem_image] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact ⟨u, hu, rfl⟩
  have hbij : (Finset.univ.filter fun u ↦ G.Adj v u ∧ p.rank v u < p.rank v w).card =
      (Finset.Ico 1 (p.rank v w)).card := by
    refine Finset.card_bij (fun u _ ↦ p.rank v u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_Ico.mpr ⟨p.rank_pos v u hu.1, hu.2⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      exact p.rank_inj v u₁ u₂ hu₁.1 hu₂.1 heq
    · intro r hr
      rw [Finset.mem_Ico] at hr
      have hrIcc : r ∈ (Finset.Icc 1 (G.degree v) : Set ℕ) := by
        rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨hr.1, by omega⟩
      obtain ⟨u, hu, hru⟩ := hsurj hrIcc
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, by omega⟩, hru⟩
  rw [hbij, Nat.card_Ico]

/-- Well-founded top-down `used` indicator for the Master Block-Parent matching. -/
private def blockParentUsed [DecidableEq V] (par : V → Option V) (h : V → ℕ)
    (hdepth : ∀ v u, par v = some u → h u < h v) (bestChild : V → Option V) (v : V) : Bool :=
  match hpar : par v with
  | none => false
  | some u =>
    have _ : h u < h v := hdepth v u hpar
    !(blockParentUsed par h hdepth bestChild u) && (bestChild u == some v)
termination_by h v

/-- **Master Block-Parent Bound.** If `k ≥ 1` and `G` admits a well-founded adhesion-`1` parent map
`par : V → Option V` with depth `h : V → ℕ` such that every vertex has at most `k - 1` non-child
neighbors, then `GraphBound G k` holds (with no cap on `Δ(G)` or `|V(G)|`). -/
theorem graphBound_of_blockParent (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (par : V → Option V) (h : V → ℕ)
    (hdepth : ∀ v u, par v = some u → h u < h v)
    (hedge : ∀ x y, G.Adj x y → par x = par y ∨ par y = some x ∨ par x = some y)
    (hdeg : ∀ v, (Finset.univ.filter fun u ↦ G.Adj v u ∧ par u ≠ some v).card ≤ k - 1) :
    GraphBound G k := by
  intro p
  classical
  let children : V → Finset V := fun v ↦ Finset.univ.filter fun u ↦ G.Adj v u ∧ par u = some v
  let bestChild : V → Option V := fun v ↦
    if hne : (children v).Nonempty then
      some (Finset.exists_min_image (children v) (p.rank v) hne).choose
    else
      none
  have hbest_mem : ∀ {v w : V}, bestChild v = some w → w ∈ children v := by
    intro v w hw
    dsimp only [bestChild] at hw
    split_ifs at hw with hne
    · injection hw with hw'
      rw [← hw']
      exact (Finset.exists_min_image (children v) (p.rank v) hne).choose_spec.1
  have hbest_min : ∀ {v w u : V}, bestChild v = some w → u ∈ children v →
      p.rank v w ≤ p.rank v u := by
    intro v w u hw hu
    dsimp only [bestChild] at hw
    split_ifs at hw with hne
    · injection hw with hw'
      rw [← hw']
      exact (Finset.exists_min_image (children v) (p.rank v) hne).choose_spec.2 u hu
  have hbest_rank : ∀ {v w : V}, bestChild v = some w → p.rank v w ≤ k := by
    intro v w hw
    have hw_mem := hbest_mem hw
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
    have hsub : (Finset.univ.filter fun u ↦ G.Adj v u ∧ p.rank v u < p.rank v w) ⊆
        (Finset.univ.filter fun u ↦ G.Adj v u ∧ par u ≠ some v) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine ⟨hu.1, fun hpu ↦ ?_⟩
      have hmin := hbest_min hw (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.1, hpu⟩)
      omega
    have hcard := Finset.card_le_card hsub
    rw [card_lt_rank_eq G p v w hw_mem.1] at hcard
    have := hdeg v
    omega
  have hnone_rank : ∀ {v : V}, bestChild v = none → p.rank v v ≤ k := by
    intro v hv
    have hempty : ¬ (children v).Nonempty := by
      intro hne
      dsimp only [bestChild] at hv
      rw [dif_pos hne] at hv
      cases hv
    have hsub : G.neighborFinset v ⊆ Finset.univ.filter (fun u ↦ G.Adj v u ∧ par u ≠ some v) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, fun hpu ↦ ?_⟩
      exact hempty ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, hpu⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hself := p.rank_self v
    have := hdeg v
    omega
  let used : V → Bool := blockParentUsed par h hdepth bestChild
  have hused_none : ∀ {v : V}, par v = none → used v = false := by
    intro v hv
    show blockParentUsed par h hdepth bestChild v = false
    rw [blockParentUsed]
    split <;> simp_all
  have hused_some : ∀ {v u : V}, par v = some u →
      used v = (!(used u) && (bestChild u == some v)) := by
    intro v u hv
    show blockParentUsed par h hdepth bestChild v =
      (!(blockParentUsed par h hdepth bestChild u) && (bestChild u == some v))
    rw [blockParentUsed]
    split <;> simp_all
  have hused_true : ∀ {v : V}, used v = true →
      ∃ u, par v = some u ∧ used u = false ∧ bestChild u = some v := by
    intro v hv
    cases hpar : par v with
    | none => rw [hused_none hpar] at hv; cases hv
    | some u =>
      rw [hused_some hpar] at hv
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv
      exact ⟨u, rfl, hv.1, hv.2⟩
  -- Construct the matching `μ`.
  let μfun : V → V := fun v ↦
    if used v then (par v).getD v
    else (bestChild v).getD v
  have hμ_inv : ∀ v : V, μfun (μfun v) = v := by
    intro v
    by_cases hv : used v = true
    · obtain ⟨u, hpar, hu_false, hbest_u⟩ := hused_true hv
      have hμv : μfun v = u := by simp [μfun, hv, hpar]
      rw [hμv]
      simp [μfun, hu_false, hbest_u]
    · have hv_false : used v = false := Bool.eq_false_iff.mpr hv
      cases hbc : bestChild v with
      | none =>
        have hμv : μfun v = v := by simp [μfun, hv_false, hbc]
        rw [hμv, hμv]
      | some w =>
        have hw_mem := hbest_mem hbc
        simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
        have hμv : μfun v = w := by simp [μfun, hv_false, hbc]
        have hw_used : used w = true := by
          rw [hused_some hw_mem.2, hv_false, hbc]
          simp
        rw [hμv]
        simp [μfun, hw_used, hw_mem.2]
  let μ : Matching V := ⟨⟨μfun, μfun, hμ_inv, hμ_inv⟩, hμ_inv⟩
  have hμ_apply : ∀ v : V, μ.val v = μfun v := fun _ ↦ rfl
  refine ⟨μ, ?_, ?_⟩
  · -- Acceptability of `μ`
    intro v
    rw [hμ_apply]
    by_cases hv : used v = true
    · obtain ⟨u, hpar, _, hbest_u⟩ := hused_true hv
      have hv_mem := hbest_mem hbest_u
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      have hμv : μfun v = u := by simp [μfun, hv, hpar]
      rw [hμv]
      exact Or.inr hv_mem.1.symm
    · have hv_false : used v = false := Bool.eq_false_iff.mpr hv
      cases hbc : bestChild v with
      | none =>
        left; simp [μfun, hv_false, hbc]
      | some w =>
        have hw_mem := hbest_mem hbc
        simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
        right
        have hμv : μfun v = w := by simp [μfun, hv_false, hbc]
        rw [hμv]
        exact hw_mem.1
  · -- `k`-stability
    have himmune : ∀ v : V, used v = false → p.rank v (μ.val v) ≤ k := by
      intro v hv
      rw [hμ_apply]
      cases hbc : bestChild v with
      | none =>
        have hμv : μfun v = v := by simp [μfun, hv, hbc]
        rw [hμv]
        exact hnone_rank hbc
      | some w =>
        have hμv : μfun v = w := by simp [μfun, hv, hbc]
        rw [hμv]
        exact hbest_rank hbc
    intro x y ⟨hxy, _, hrx, hry⟩
    have hnotboth : used x = false ∨ used y = false := by
      by_contra hboth
      push_neg at hboth
      have hx : used x = true := Bool.eq_true_of_not_eq_false hboth.1
      have hy : used y = true := Bool.eq_true_of_not_eq_false hboth.2
      obtain ⟨ux, hparx, hux_false, hbestx⟩ := hused_true hx
      obtain ⟨uy, hpary, huy_false, hbesty⟩ := hused_true hy
      rcases hedge x y hxy with heq | hpx | hpy
      · rw [hparx, hpary] at heq
        injection heq with hu
        subst hu
        rw [hbestx] at hbesty
        injection hbesty with hxy_eq
        exact G.ne_of_adj hxy hxy_eq
      · rw [hpary] at hpx
        injection hpx with hux_eq
        subst hux_eq
        rw [hx] at huy_false
        cases huy_false
      · rw [hparx] at hpy
        injection hpy with huy_eq
        subst huy_eq
        rw [hy] at hux_false
        cases hux_false
    rcases hnotboth with hx | hy
    · have h1 := himmune x hx
      have h2 := p.rank_pos x y hxy
      omega
    · have h1 := himmune y hy
      have h2 := p.rank_pos y x hxy.symm
      omega
theorem graphThreshold_le_of_blockParent (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (par : V → Option V) (h : V → ℕ)
    (hdepth : ∀ v u, par v = some u → h u < h v)
    (hedge : ∀ x y, G.Adj x y → par x = par y ∨ par y = some x ∨ par x = some y)
    (hdeg : ∀ v, (Finset.univ.filter fun u ↦ G.Adj v u ∧ par u ≠ some v).card ≤ k - 1) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_blockParent G hk par h hdepth hedge hdeg)

end BlockParent

/-! ### Section 3: Inductive Block-Parent Decomposition and Exact Block-Degree Upper Bound -/

section BlockMaxDeg

/-- `IsTwoConnected` transfers along a graph isomorphism. -/
private lemma isTwoConnected_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsTwoConnected G) :
    IsTwoConnected H := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Fintype.card_congr e.toEquiv]; exact hG.1
  · haveI : Nonempty W := ⟨e (hG.2.1.nonempty.some)⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨w⟩ := hG.2.1 (e.symm a) (e.symm b)
    exact ⟨(w.map e.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩
  · intro v
    have hsub := hG.2.2 (e.symm v)
    haveI : Nonempty {u : W | u ≠ v} := by
      obtain ⟨⟨x, hx⟩⟩ := hsub.nonempty
      refine ⟨⟨e x, fun heq ↦ hx ?_⟩⟩
      simpa using congr_arg e.symm heq
    refine ⟨fun a b ↦ ?_⟩
    have ha : e.symm a.1 ≠ e.symm v := fun h ↦ a.2 (e.symm.injective h)
    have hb : e.symm b.1 ≠ e.symm v := fun h ↦ b.2 (e.symm.injective h)
    obtain ⟨w⟩ := hsub ⟨e.symm a.1, ha⟩ ⟨e.symm b.1, hb⟩
    let f : (G.induce {u : V | u ≠ e.symm v}) →g (H.induce {u : W | u ≠ v}) :=
      { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (by simpa using congr_arg e.symm h)⟩
        map_rel' := fun hadj ↦ e.map_rel_iff.mpr hadj }
    exact ⟨(w.map f).copy (Subtype.ext (e.apply_symm_apply a.1))
      (Subtype.ext (e.apply_symm_apply b.1))⟩

/-- `BlockMaxDegLe` is hereditary to every induced subgraph. -/
private lemma blockMaxDegLe_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : BlockMaxDegLe G d)
    (T : Set V) [Fintype T] [DecidableEq T] :
    BlockMaxDegLe (G.induce T) d := by
  refine ⟨fun hd u v ↦ hG.1 hd u.1 v.1, ?_⟩
  intro S hS v hv
  let S' : Finset V := S.image Subtype.val
  have heq_set : ∀ x : S, x.1.1 ∈ (S' : Set V) := fun x ↦ Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩
  let iso : ((G.induce T).induce (S : Set T)) ≃g (G.induce (S' : Set V)) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ by
        have hy : y.1 ∈ S' := y.2
        have hchoose := Finset.mem_image.mp hy
        exact ⟨hchoose.choose, hchoose.choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hchoose := Finset.mem_image.mp (Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩ : x.1.1 ∈ S')
        exact hchoose.choose_spec.2
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hchoose := Finset.mem_image.mp (y.2 : y.1 ∈ S')
        exact hchoose.choose_spec.2
      map_rel_iff' := by
        intro a b; rfl }
  have hS' : IsTwoConnected (G.induce (S' : Set V)) := isTwoConnected_of_iso iso hS
  have hv' : v.1 ∈ S' := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hcard_le : (S.filter fun u ↦ (G.induce T).Adj v u).card ≤
      (S'.filter fun u ↦ G.Adj v.1 u).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_image.mpr ⟨u, hu.1, rfl⟩, hu.2⟩
    · intro a _ b _ h; exact Subtype.ext h
  exact le_trans hcard_le (hG.2 S' hS' v.1 hv')

/-- Helper: given a walk `p : G.Walk a c` with `a ≠ c`, the prefix up to the first visit to `c`
avoids `c` strictly before its endpoint, hence gives a vertex `x ≠ c` reachable from `a` in `G - c`
with `G.Adj x c`. -/
private lemma walk_first_hit_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a c : V} (hac : a ≠ c) (p : G.Walk a c) :
    ∃ x : {u : V | u ≠ c}, (G.induce {u : V | u ≠ c}).Reachable ⟨a, hac⟩ x ∧ G.Adj x.1 c := by
  induction p with
  | nil => exact absurd rfl hac
  | @cons u v w huv q ih =>
    by_cases hvw : v = w
    · subst hvw
      exact ⟨⟨u, hac⟩, SimpleGraph.Reachable.refl _, huv⟩
    · obtain ⟨x, hrx, hxw⟩ := ih hvw
      have hadj : (G.induce {z : V | z ≠ w}).Adj ⟨u, hac⟩ ⟨v, hvw⟩ := huv
      exact ⟨x, hadj.reachable.trans hrx, hxw⟩

/-- Helper: if `S` is a union of connected components of `G - c` and `G` is connected, then
`G.induce (S ∪ {c})` is connected. -/
private lemma connected_union_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (c : V) (S : Set V)
    (hS_ne_c : ∀ x ∈ S, x ≠ c)
    (hS_closed : ∀ x ∈ S, ∀ y, y ≠ c → G.Adj x y → y ∈ S) :
    (G.induce (S ∪ {c})).Connected := by
  haveI : Nonempty (↥(S ∪ {c})) := ⟨⟨c, Or.inr rfl⟩⟩
  have hwalk_S : ∀ {u v : {y : V | y ≠ c}} (q : (G.induce {y : V | y ≠ c}).Walk u v)
      (hu : u.1 ∈ S), ∃ hv : v.1 ∈ S,
        (G.induce (S ∪ {c})).Reachable ⟨u.1, Or.inl hu⟩ ⟨v.1, Or.inl hv⟩ := by
    intro u v q
    induction q with
    | nil => intro hu; exact ⟨hu, SimpleGraph.Reachable.refl _⟩
    | @cons a b w hab q' ih =>
      intro ha
      have hb : b.1 ∈ S := hS_closed a.1 ha b.1 b.2 hab
      obtain ⟨hw, hr⟩ := ih hb
      have hstep : (G.induce (S ∪ {c})).Adj ⟨a.1, Or.inl ha⟩ ⟨b.1, Or.inl hb⟩ := hab
      exact ⟨hw, hstep.reachable.trans hr⟩
  have hto_c : ∀ z : ↥(S ∪ {c}), (G.induce (S ∪ {c})).Reachable z ⟨c, Or.inr rfl⟩ := by
    rintro ⟨z, hz⟩
    rcases hz with hzS | rfl
    · have hzc : z ≠ c := hS_ne_c z hzS
      obtain ⟨p⟩ := hG z c
      obtain ⟨x, ⟨q⟩, hxc⟩ := walk_first_hit_adj hzc p
      obtain ⟨hxS, hrzx⟩ := hwalk_S q hzS
      have hstep : (G.induce (S ∪ {c})).Adj ⟨x.1, Or.inl hxS⟩ ⟨c, Or.inr rfl⟩ := hxc
      exact hrzx.trans hstep.reachable
    · exact SimpleGraph.Reachable.refl _
  exact ⟨fun a b ↦ (hto_c a).trans (hto_c b).symm⟩

/-- Every finite connected graph with `BlockMaxDegLe G d` (`d ≥ 1`) and root `r` admits an
adhesion-`1` block-parent structure `(par, h)` rooted at `r`. -/
private lemma exists_blockParent_of_blockMaxDegLe.{u} {d : ℕ} (hd : 1 ≤ d) :
    ∀ (n : ℕ), ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      G.Connected →
      BlockMaxDegLe G d →
      ∀ r : V,
        ∃ (par : V → Option V) (h : V → ℕ),
          par r = none ∧
          h r = 0 ∧
          (∀ v, v ≠ r → 0 < h v) ∧
          (∀ u, G.Adj r u → par u = some r) ∧
          (∀ v u, par v = some u → h u < h v) ∧
          (∀ x y, G.Adj x y → par x = par y ∨ par y = some x ∨ par x = some y) ∧
          (∀ v, (Finset.univ.filter fun u ↦ G.Adj v u ∧ par u ≠ some v).card ≤ d) := by
  intro n
  refine Nat.strongRecOn (motive := fun n ↦
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → BlockMaxDegLe G d → ∀ r : V,
        ∃ (par : V → Option V) (h : V → ℕ),
          par r = none ∧ h r = 0 ∧ (∀ v, v ≠ r → 0 < h v) ∧
          (∀ u, G.Adj r u → par u = some r) ∧ (∀ v u, par v = some u → h u < h v) ∧
          (∀ x y, G.Adj x y → par x = par y ∨ par y = some x ∨ par x = some y) ∧
          (∀ v, (Finset.univ.filter fun u ↦ G.Adj v u ∧ par u ≠ some v).card ≤ d)) n fun n ih ↦ ?_
  intro V _ _ G _ hcard hconn hBMD r
  classical
  -- Helper: if every vertex of `G` has degree ≤ `d`, the flat star parent map rooted at `r` works.
  have hflat : (∀ v : V, G.degree v ≤ d) →
      ∃ (par : V → Option V) (h : V → ℕ),
        par r = none ∧ h r = 0 ∧ (∀ v, v ≠ r → 0 < h v) ∧
        (∀ u, G.Adj r u → par u = some r) ∧
        (∀ v u, par v = some u → h u < h v) ∧
        (∀ x y, G.Adj x y → par x = par y ∨ par y = some x ∨ par x = some y) ∧
        (∀ v, (Finset.univ.filter fun u ↦ G.Adj v u ∧ par u ≠ some v).card ≤ d) := by
    intro hdeg
    refine ⟨fun v ↦ if v = r then none else some r, fun v ↦ if v = r then 0 else 1,
      by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv; simp [hv]
    · intro u hru; have hne : u ≠ r := (G.ne_of_adj hru).symm; simp [hne]
    · intro v u hvu
      by_cases hvr : v = r
      · simp [hvr] at hvu
      · simp only [hvr, ↓reduceIte, Option.some.injEq] at hvu
        subst hvu; simp [hvr]
    · intro x y hxy
      by_cases hx : x = r
      · subst hx; right; left; simp [(G.ne_of_adj hxy).symm]
      · by_cases hy : y = r
        · subst hy; right; right; simp [hx]
        · left; simp [hx, hy]
    · intro v
      by_cases hv : v = r
      · subst hv
        have hempty : (Finset.univ.filter fun u ↦ G.Adj v u ∧
            (if u = v then none else some v) ≠ some v) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, not_not]
          intro hvu; have hne : u ≠ v := (G.ne_of_adj hvu).symm; simp [hne]
        rw [hempty]; simp
      · have hsub : (Finset.univ.filter fun u ↦ G.Adj v u ∧
            (if u = r then none else some r) ≠ some v) ⊆ G.neighborFinset v := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact (SimpleGraph.mem_neighborFinset G v u).mpr hu.1
        exact le_trans (Finset.card_le_card hsub) (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v)
  -- Base case `|V| ≤ 2`: every vertex has degree ≤ 1 ≤ d.
  by_cases hsmall : Fintype.card V ≤ 2
  · apply hflat
    intro v
    have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    omega
  -- Now `3 ≤ |V|`. Check whether `G` has a cut vertex.
  push_neg at hsmall
  by_cases h2c : ∀ c : V, (G.induce {u : V | u ≠ c}).Connected
  · -- `G` itself is 2-connected, so `BlockMaxDegLe G d` gives `∀ v, G.degree v ≤ d`.
    apply hflat
    intro v
    let iso : G ≃g (G.induce ((Finset.univ : Finset V) : Set V)) :=
      { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have htwo : IsTwoConnected (G.induce ((Finset.univ : Finset V) : Set V)) :=
      isTwoConnected_of_iso iso ⟨by omega, hconn, h2c⟩
    have hbd := hBMD.2 Finset.univ htwo v (Finset.mem_univ v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset v = Finset.univ.filter (fun u ↦ G.Adj v u) := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [heq]; exact hbd
  · -- `G` has a cut vertex `c`.
    push_neg at h2c
    obtain ⟨c, hc_not_conn⟩ := h2c
    let H := G.induce {u : V | u ≠ c}
    have hH_ne : Nonempty {u : V | u ≠ c} := by
      have hcard_ne : 0 < (Finset.univ.erase c).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]; omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_ne
      exact ⟨⟨a, (Finset.mem_erase.mp ha).1⟩⟩
    have hH_not_pre : ¬ H.Preconnected := fun hp ↦ hc_not_conn ⟨hp⟩
    unfold SimpleGraph.Preconnected at hH_not_pre
    push_neg at hH_not_pre
    obtain ⟨a₀, b₀, hnotreach⟩ := hH_not_pre
    -- Pick a seed vertex `seed : {u : V | u ≠ c}`: use `r` when `c ≠ r`, else `a₀`.
    let seed : {u : V | u ≠ c} := if hcr : c ≠ r then ⟨r, hcr.symm⟩ else a₀
    let A : Set V := {u : V | ∃ (hu : u ≠ c), H.Reachable seed ⟨u, hu⟩}
    let B : Set V := {u : V | u ≠ c ∧ u ∉ A}
    have hseed_A : seed.1 ∈ A := ⟨seed.2, SimpleGraph.Reachable.refl _⟩
    have hB_nonempty : ∃ b : V, b ∈ B := by
      by_cases ha : H.Reachable seed a₀
      · refine ⟨b₀.1, b₀.2, fun ⟨_, hrb⟩ ↦ hnotreach (ha.symm.trans hrb)⟩
      · refine ⟨a₀.1, a₀.2, fun ⟨_, hra⟩ ↦ ha hra⟩
    have hA_ne_c : ∀ x ∈ A, x ≠ c := fun _ ⟨h, _⟩ ↦ h
    have hB_ne_c : ∀ x ∈ B, x ≠ c := fun _ h ↦ h.1
    have hA_closed : ∀ x ∈ A, ∀ y, y ≠ c → G.Adj x y → y ∈ A := by
      intro x ⟨hxc, hrx⟩ y hyc hxy
      exact ⟨hyc, hrx.trans (show H.Adj ⟨x, hxc⟩ ⟨y, hyc⟩ from hxy).reachable⟩
    have hB_closed : ∀ x ∈ B, ∀ y, y ≠ c → G.Adj x y → y ∈ B := by
      intro x ⟨hxc, hxnotA⟩ y hyc hxy
      refine ⟨hyc, fun hyA ↦ hxnotA (hA_closed y hyA x hxc hxy.symm)⟩
    have hno_AB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hxy ↦ hy.2 (hA_closed x hx y hy.1 hxy)
    have hAB_cover : ∀ v : V, v ∈ A ∪ {c} ∨ v ∈ B := by
      intro v
      by_cases hvc : v = c
      · left; exact Or.inr hvc
      · by_cases hvA : v ∈ A
        · left; exact Or.inl hvA
        · right; exact ⟨hvc, hvA⟩
    let S₁ : Set V := A ∪ {c}
    let S₂ : Set V := B ∪ {c}
    have hG₁_conn : (G.induce S₁).Connected := connected_union_cut hconn c A hA_ne_c hA_closed
    have hG₂_conn : (G.induce S₂).Connected := connected_union_cut hconn c B hB_ne_c hB_closed
    have hcard₁ : Fintype.card S₁ < n := by
      obtain ⟨b, hbB⟩ := hB_nonempty
      have hb_not : b ∉ S₁ := by
        rintro (hbA | rfl)
        · exact hbB.2 hbA
        · exact hbB.1 rfl
      rw [← hcard]
      have hsub : (Finset.univ.filter (· ∈ S₁)) ⊂ (Finset.univ : Finset V) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun h ↦ hb_not ?_⟩
        have : b ∈ Finset.univ.filter (· ∈ S₁) := by rw [h]; exact Finset.mem_univ b
        exact (Finset.mem_filter.mp this).2
      have hlt := Finset.card_lt_card hsub
      simpa [Fintype.card_subtype] using hlt
    have hcard₂ : Fintype.card S₂ < n := by
      have ha_not : seed.1 ∉ S₂ := by
        rintro (hB | hEq)
        · exact hB.2 hseed_A
        · exact seed.2 hEq
      rw [← hcard]
      have hsub : (Finset.univ.filter (· ∈ S₂)) ⊂ (Finset.univ : Finset V) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun h ↦ ha_not ?_⟩
        have : seed.1 ∈ Finset.univ.filter (· ∈ S₂) := by rw [h]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp this).2
      have hlt := Finset.card_lt_card hsub
      simpa [Fintype.card_subtype] using hlt
    have hrS₁ : r ∈ S₁ := by
      by_cases hcr : c = r
      · exact Or.inr hcr.symm
      · left; have : seed.1 = r := by simp [seed, hcr]
        rw [← this]; exact hseed_A
    -- Apply strong IH to `G₁` rooted at `r`, and to `G₂` rooted at `c`!
    obtain ⟨par₁, h₁, hpar₁_r, hh₁_r, hh₁_pos, hpar₁_adj, hh₁_dep, hpar₁_edge, hpar₁_deg⟩ :=
      ih (Fintype.card S₁) hcard₁ (G.induce S₁) rfl hG₁_conn (blockMaxDegLe_induce hBMD S₁) ⟨r, hrS₁⟩
    obtain ⟨par₂, h₂, hpar₂_c, hh₂_c, hh₂_pos, hpar₂_adj, hh₂_dep, hpar₂_edge, hpar₂_deg⟩ :=
      ih (Fintype.card S₂) hcard₂ (G.induce S₂) rfl hG₂_conn (blockMaxDegLe_induce hBMD S₂) ⟨c, Or.inr rfl⟩
    -- Glue `(par₁, h₁)` on `S₁ = A ∪ {c}` and `(par₂, h₂)` on `B`!
    let par : V → Option V := fun v ↦
      if hv : v ∈ S₁ then (par₁ ⟨v, hv⟩).map Subtype.val
      else (par₂ ⟨v, Or.inl (by rcases hAB_cover v with h1 | h2; exact absurd h1 hv; exact h2)⟩).map Subtype.val
    let h : V → ℕ := fun v ↦
      if hv : v ∈ S₁ then h₁ ⟨v, hv⟩
      else h₁ ⟨c, Or.inr rfl⟩ +
        h₂ ⟨v, Or.inl (by rcases hAB_cover v with h1 | h2; exact absurd h1 hv; exact h2)⟩
    have hpar_S₁ : ∀ {v : V} (hv : v ∈ S₁), par v = (par₁ ⟨v, hv⟩).map Subtype.val := by
      intro v hv; simp [par, hv]
    have hpar_B : ∀ {v : V} (hvB : v ∈ B), par v = (par₂ ⟨v, Or.inl hvB⟩).map Subtype.val := by
      intro v hvB
      have hv1 : v ∉ S₁ := by rintro (hvA | rfl); exact hvB.2 hvA; exact hvB.1 rfl
      simp [par, hv1]
    have hh_S₁ : ∀ {v : V} (hv : v ∈ S₁), h v = h₁ ⟨v, hv⟩ := by
      intro v hv; simp [h, hv]
    have hh_B : ∀ {v : V} (hvB : v ∈ B), h v = h₁ ⟨c, Or.inr rfl⟩ + h₂ ⟨v, Or.inl hvB⟩ := by
      intro v hvB
      have hv1 : v ∉ S₁ := by rintro (hvA | rfl); exact hvB.2 hvA; exact hvB.1 rfl
      simp [h, hv1]
    refine ⟨par, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `par r = none`
      rw [hpar_S₁ hrS₁, hpar₁_r]; rfl
    · -- `h r = 0`
      rw [hh_S₁ hrS₁, hh₁_r]
    · -- `∀ v ≠ r, 0 < h v`
      intro v hvr
      rcases hAB_cover v with hv₁ | hvB
      · rw [hh_S₁ hv₁]
        exact hh₁_pos ⟨v, hv₁⟩ (fun heq ↦ hvr (congr_arg Subtype.val heq))
      · rw [hh_B hvB]
        have hpos2 : 0 < h₂ ⟨v, Or.inl hvB⟩ :=
          hh₂_pos ⟨v, Or.inl hvB⟩ (fun heq ↦ hvB.1 (congr_arg Subtype.val heq))
        omega
    · -- `∀ u, G.Adj r u → par u = some r`
      intro u hru
      rcases hAB_cover u with hu₁ | huB
      · rw [hpar_S₁ hu₁]
        have h1 : par₁ ⟨u, hu₁⟩ = some ⟨r, hrS₁⟩ := hpar₁_adj ⟨u, hu₁⟩ hru
        rw [h1]; rfl
      · -- Only possible if `r = c` (since `A` has no edges to `B`!)
        have hrc : r = c := by
          rcases hrS₁ with hrA | hEq
          · exact absurd hru (hno_AB r hrA u huB)
          · exact hEq
        subst hrc
        rw [hpar_B huB]
        have h2 : par₂ ⟨u, Or.inl huB⟩ = some ⟨r, Or.inr rfl⟩ := hpar₂_adj ⟨u, Or.inl huB⟩ hru
        rw [h2]; rfl
    · -- `∀ v u, par v = some u → h u < h v`
      intro v u hvu
      rcases hAB_cover v with hv₁ | hvB
      · rw [hpar_S₁ hv₁] at hvu
        cases hp : par₁ ⟨v, hv₁⟩ with
        | none => rw [hp] at hvu; cases hvu
        | some u' =>
          rw [hp] at hvu
          simp only [Option.map_some, Option.some.injEq] at hvu
          subst hvu
          rw [hh_S₁ u'.2, hh_S₁ hv₁]
          exact hh₁_dep ⟨v, hv₁⟩ u' hp
      · rw [hpar_B hvB] at hvu
        cases hp : par₂ ⟨v, Or.inl hvB⟩ with
        | none => rw [hp] at hvu; cases hvu
        | some u' =>
          rw [hp] at hvu
          simp only [Option.map_some, Option.some.injEq] at hvu
          subst hvu
          rw [hh_B hvB]
          rcases u'.2 with huB | huc
          · rw [hh_B huB]
            have hlt := hh₂_dep ⟨v, Or.inl hvB⟩ u' hp
            have hu_eq : (⟨u'.1, Or.inl huB⟩ : S₂) = u' := Subtype.ext rfl
            rw [hu_eq]; omega
          · have heqc : u'.1 = c := huc
            rw [heqc, hh_S₁ (Or.inr rfl)]
            have hpos := hh₂_pos ⟨v, Or.inl hvB⟩ (fun h ↦ hvB.1 (congr_arg Subtype.val h))
            omega
    · -- `∀ x y, G.Adj x y → par x = par y ∨ par y = some x ∨ par x = some y`
      intro x y hxy
      rcases hAB_cover x with hx₁ | hxB <;> rcases hAB_cover y with hy₁ | hyB
      · rw [hpar_S₁ hx₁, hpar_S₁ hy₁]
        rcases hpar₁_edge ⟨x, hx₁⟩ ⟨y, hy₁⟩ hxy with h1 | h2 | h3
        · left; rw [h1]
        · right; left; rw [h2]; rfl
        · right; right; rw [h3]; rfl
      · -- `x ∈ S₁`, `y ∈ B`, `G.Adj x y` ⇒ `x = c`!
        have hxc : x = c := by
          rcases hx₁ with hxA | hEq
          · exact absurd hxy (hno_AB x hxA y hyB)
          · exact hEq
        subst hxc
        right; left
        rw [hpar_B hyB]
        have h2 := hpar₂_adj ⟨y, Or.inl hyB⟩ hxy
        rw [h2]; rfl
      · -- `x ∈ B`, `y ∈ S₁`, `G.Adj x y` ⇒ `y = c`!
        have hyc : y = c := by
          rcases hy₁ with hyA | hEq
          · exact absurd hxy.symm (hno_AB y hyA x hxB)
          · exact hEq
        subst hyc
        right; right
        rw [hpar_B hxB]
        have h2 := hpar₂_adj ⟨x, Or.inl hxB⟩ hxy.symm
        rw [h2]; rfl
      · rw [hpar_B hxB, hpar_B hyB]
        rcases hpar₂_edge ⟨x, Or.inl hxB⟩ ⟨y, Or.inl hyB⟩ hxy with h1 | h2 | h3
        · left; rw [h1]
        · right; left; rw [h2]; rfl
        · right; right; rw [h3]; rfl
    · -- Non-child degree bound `≤ d`
      intro v
      rcases hAB_cover v with hv₁ | hvB
      · -- `v ∈ S₁`: map `{u : G.Adj v u ∧ par u ≠ some v}` injectively into `S₁`'s filter!
        have hmem₁ : ∀ u, G.Adj v u → par u ≠ some v → u ∈ S₁ := by
          intro u huv hpu
          rcases hAB_cover u with hu₁ | huB
          · exact hu₁
          · have hvc : v = c := by
              rcases hv₁ with hvA | hEq
              · exact absurd huv (hno_AB v hvA u huB)
              · exact hEq
            subst hvc
            exfalso; apply hpu
            rw [hpar_B huB, hpar₂_adj ⟨u, Or.inl huB⟩ huv]; rfl
        let f₁ : V → S₁ := fun u ↦ if hu : u ∈ S₁ then ⟨u, hu⟩ else ⟨v, hv₁⟩
        have hcard_le : (Finset.univ.filter fun u ↦ G.Adj v u ∧ par u ≠ some v).card ≤
            (Finset.univ.filter fun u : S₁ ↦ (G.induce S₁).Adj ⟨v, hv₁⟩ u ∧ par₁ u ≠ some ⟨v, hv₁⟩).card := by
          refine Finset.card_le_card_of_injOn f₁ ?_ ?_
          · intro u hu
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have hu₁ : u ∈ S₁ := hmem₁ u hu.1 hu.2
            simp only [f₁, dif_pos hu₁]
            refine ⟨hu.1, fun hp ↦ hu.2 ?_⟩
            rw [hpar_S₁ hu₁, hp]; rfl
          · intro a ha b hb heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have ha₁ : a ∈ S₁ := hmem₁ a ha.1 ha.2
            have hb₁ : b ∈ S₁ := hmem₁ b hb.1 hb.2
            simp only [f₁, dif_pos ha₁, dif_pos hb₁] at heq
            exact congr_arg Subtype.val heq
        exact le_trans hcard_le (hpar₁_deg ⟨v, hv₁⟩)
      · -- `v ∈ B`: every neighbor of `v` lies in `S₂ = B ∪ {c}`, and maps injectively into `S₂`'s filter!
        have hmem₂ : ∀ u, G.Adj v u → u ∈ S₂ := by
          intro u huv
          rcases hAB_cover u with (huA | rfl) | huB
          · exact absurd huv.symm (hno_AB u huA v hvB)
          · exact Or.inr rfl
          · exact Or.inl huB
        let f₂ : V → S₂ := fun u ↦ if hu : u ∈ S₂ then ⟨u, hu⟩ else ⟨v, Or.inl hvB⟩
        have hcard_le : (Finset.univ.filter fun u ↦ G.Adj v u ∧ par u ≠ some v).card ≤
            (Finset.univ.filter fun u : S₂ ↦ (G.induce S₂).Adj ⟨v, Or.inl hvB⟩ u ∧ par₂ u ≠ some ⟨v, Or.inl hvB⟩).card := by
          refine Finset.card_le_card_of_injOn f₂ ?_ ?_
          · intro u hu
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have hu₂ : u ∈ S₂ := hmem₂ u hu.1
            simp only [f₂, dif_pos hu₂]
            refine ⟨hu.1, fun hp ↦ ?_⟩
            rcases hu₂ with huB | rfl
            · apply hu.2
              rw [hpar_B huB, hp]; rfl
            · rw [hpar₂_c] at hp; cases hp
          · intro a ha b hb heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have ha₂ : a ∈ S₂ := hmem₂ a ha.1
            have hb₂ : b ∈ S₂ := hmem₂ b hb.1
            simp only [f₂, dif_pos ha₂, dif_pos hb₂] at heq
            exact congr_arg Subtype.val heq
        exact le_trans hcard_le (hpar₂_deg ⟨v, Or.inl hvB⟩)

/-- **Block-Degree Upper Bound:** Every finite simple graph whose `2`-connected induced subgraphs
all have maximum degree at most `d` (`d ≥ 1`) satisfies `GraphBound G (d + 1)`. -/
theorem graphBound_of_blockMaxDegLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hBMD : BlockMaxDegLe G d) :
    GraphBound G (d + 1) := by
  classical
  refine graphBound_of_connectedComponents G fun C ↦ ?_
  have hconn : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨par, h, _, _, _, _, hdepth, hedge, hdeg⟩ :=
    exists_blockParent_of_blockMaxDegLe hd (Fintype.card C.supp) (G.induce C.supp) rfl
      hconn (blockMaxDegLe_induce hBMD C.supp) r
  have hgb := graphBound_of_blockParent (G.induce C.supp) (k := d + 1) (by omega) par h hdepth hedge (by simpa [Nat.add_sub_cancel] using hdeg)
  convert hgb

end BlockMaxDeg

/-! ### Section 4: Cycles, Acyclicity, Cactus Equivalence, Block Order, and Circumference ≤ 3 -/

section CyclesAndCacti

/-- Helper: closing an edge `H.Adj x y` with a simple path `R : H.Walk y x` of length `≥ 2`
yields a simple cycle `cons hxy R`. -/
private lemma isCycle_cons_of_isPath {V : Type*} {H : SimpleGraph V} {x y : V}
    (hxy : H.Adj x y) (R : H.Walk y x) (hRpath : R.IsPath) (hRlen : 2 ≤ R.length) :
    (SimpleGraph.Walk.cons hxy R).IsCycle := by
  refine { edges_nodup := ?_, ne_nil := (by intro h; cases h), support_nodup := ?_ }
  · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, hRpath.isTrail.edges_nodup⟩
    intro hmem
    cases hReq : R with
    | nil => rw [hReq] at hRlen; simp at hRlen
    | @cons _ b _ hyb R' =>
      rw [hReq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · rw [Sym2.eq_iff] at heq
        have hbx : b = x := by
          rcases heq with ⟨hxy', _⟩ | ⟨hxb, _⟩
          · exact absurd (hxy' ▸ hxy) (H.loopless _)
          · exact hxb.symm
        subst hbx
        have hR'nil : R'.length = 0 := by
          cases hR'eq : R' with
          | nil => rfl
          | cons _ _ =>
            have hnd := hRpath.support_nodup
            rw [hReq, hR'eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hnd
            simp only [List.nodup_cons] at hnd
            exact absurd (by simp [SimpleGraph.Walk.end_mem_support]) hnd.2.1
        rw [hReq, SimpleGraph.Walk.length_cons] at hRlen; omega
      · have hy_mem : y ∈ R'.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges R'
          (by rwa [Sym2.eq_swap] at hmem')
        have hnd := hRpath.support_nodup
        rw [hReq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hy_mem
  · simpa [SimpleGraph.Walk.support_cons] using hRpath.support_nodup

/-- Every simple cycle induces a `2`-connected subgraph in which every vertex has induced degree
at least `2`. -/
private lemma isTwoConnected_of_isCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (p : G.Walk u u) (hp : p.IsCycle) :
    IsTwoConnected (G.induce (p.support.toFinset : Set V)) ∧
      ∀ v ∈ p.support.toFinset, 2 ≤ (p.support.toFinset.filter fun w ↦ G.Adj v w).card := by
  classical
  let S : Finset V := p.support.toFinset
  have hS_card : 3 ≤ S.card := by
    have hnodup : p.support.tail.Nodup := hp.support_nodup
    have hlen : 3 ≤ p.length := hp.three_le_length
    have htaillen : p.support.tail.length = p.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have hsub : p.support.tail.toFinset ⊆ S := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact List.mem_of_mem_tail hx
    have hcard_tail : p.support.tail.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup hnodup, htaillen]
    have := Finset.card_le_card hsub
    omega
  have hlift : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
      (∀ x ∈ q.support, x ∈ S) → (G.induce (S : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro ha hb _; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy q' ih =>
      intro hx hz hsub
      have hy : y ∈ S := hsub y (by simp)
      have hstep : (G.induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact hstep.reachable.trans (ih hy hz fun w hw ↦ hsub w (by simp [hw]))
  have hconn : (G.induce (S : Set V)).Connected := by
    haveI : Nonempty (↥(S : Set V)) := ⟨⟨u, List.mem_toFinset.mpr p.start_mem_support⟩⟩
    have hreach_u : ∀ x : ↥(S : Set V),
        (G.induce (S : Set V)).Reachable ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩ x := by
      rintro ⟨x, hx⟩
      have hxp : x ∈ p.support := List.mem_toFinset.mp hx
      refine hlift (p.takeUntil x hxp) _ hx fun w hw ↦ ?_
      exact List.mem_toFinset.mpr (SimpleGraph.Walk.support_takeUntil_subset p hxp hw)
    exact ⟨fun a b ↦ (hreach_u a).symm.trans (hreach_u b)⟩
  have hdel_and_deg : ∀ v : V, ∀ hv : v ∈ S,
      ((G.induce (S : Set V)).induce {x : ↥(S : Set V) | x ≠ ⟨v, hv⟩}).Connected ∧
      2 ≤ (S.filter fun w ↦ G.Adj v w).card := by
    intro v hv
    have hvp : v ∈ p.support := List.mem_toFinset.mp hv
    let p' : G.Walk v v := p.rotate hvp
    have hp' : p'.IsCycle := hp.rotate hvp
    have hu_tail : u ∈ p.support.tail := by
      cases hp_eq : p with
      | nil => exact absurd hp_eq hp.ne_nil
      | cons _ rest =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact rest.end_mem_support
    have hsupp_eq : ∀ x : V, x ∈ p'.support ↔ x ∈ p.support := by
      intro x
      have hperm := (SimpleGraph.Walk.support_rotate p hvp).perm
      have hiff : x ∈ p'.support.tail ↔ x ∈ p.support.tail := hperm.mem_iff
      have hp'mem : x ∈ p'.support ↔ x = v ∨ x ∈ p'.support.tail := by
        conv_lhs => rw [p'.support_eq_cons]
        exact List.mem_cons
      have hpmem : x ∈ p.support ↔ x = u ∨ x ∈ p.support.tail := by
        conv_lhs => rw [p.support_eq_cons]
        exact List.mem_cons
      rw [hp'mem, hpmem]
      constructor
      · rintro (rfl | hx)
        · exact hpmem.mp hvp
        · exact Or.inr (hiff.mp hx)
      · rintro (rfl | hx)
        · exact Or.inr (hiff.mpr hu_tail)
        · exact Or.inr (hiff.mpr hx)
    cases hp'eq : p' with
    | nil => exact absurd hp'eq hp'.ne_nil
    | @cons _ w₁ _ hvw₁ q =>
      have hnodup_q : q.support.Nodup := by
        have h1 := hp'.support_nodup
        rw [hp'eq, SimpleGraph.Walk.support_cons, List.tail_cons] at h1
        exact h1
      have hqlen : 2 ≤ q.length := by
        have h3 := hp'.three_le_length
        rw [hp'eq, SimpleGraph.Walk.length_cons] at h3
        omega
      cases hqrev : q.reverse with
      | nil =>
        have : q.length = 0 := by
          have := congr_arg SimpleGraph.Walk.length hqrev
          simpa using this
        omega
      | @cons _ w₂ _ hvw₂ r =>
        have hnodup_qr : (v :: r.support).Nodup := by
          have h1 : q.reverse.support.Nodup := by
            rw [SimpleGraph.Walk.support_reverse]
            exact List.nodup_reverse.mpr hnodup_q
          rwa [hqrev, SimpleGraph.Walk.support_cons] at h1
        rw [List.nodup_cons] at hnodup_qr
        have hv_not_r : v ∉ r.support := hnodup_qr.1
        have hr_nodup : r.support.Nodup := hnodup_qr.2
        have hr_sub_S : ∀ x ∈ r.support, x ∈ S := by
          intro x hx
          have h1 : x ∈ q.reverse.support := by rw [hqrev]; simp [hx]
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          have h2 : x ∈ p'.support := by rw [hp'eq]; simp [h1]
          exact List.mem_toFinset.mpr ((hsupp_eq x).mp h2)
        have hS_ne_in_r : ∀ x ∈ S, x ≠ v → x ∈ r.support := by
          intro x hxS hxv
          have h1 : x ∈ p'.support := (hsupp_eq x).mpr (List.mem_toFinset.mp hxS)
          rw [hp'eq, SimpleGraph.Walk.support_cons, List.mem_cons] at h1
          rcases h1 with rfl | hxq
          · exact absurd rfl hxv
          · have h2 : x ∈ q.reverse.support := by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hxq
            rw [hqrev, SimpleGraph.Walk.support_cons, List.mem_cons] at h2
            rcases h2 with rfl | hxr
            · exact absurd rfl hxv
            · exact hxr
        have hw₁_r : w₁ ∈ r.support := r.end_mem_support
        have hw₂_r : w₂ ∈ r.support := r.start_mem_support
        have hw₁_ne_w₂ : w₁ ≠ w₂ := by
          intro heq
          have hrlen : 1 ≤ r.length := by
            have := congr_arg SimpleGraph.Walk.length hqrev
            simp at this; omega
          cases hr_eq : r with
          | nil => rw [hr_eq] at hrlen; simp at hrlen
          | @cons _ z _ _ r' =>
            have h1 : w₁ ∈ r'.support := r'.end_mem_support
            rw [hr_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hr_nodup
            exact hr_nodup.1 (heq ▸ h1)
        refine ⟨?_, ?_⟩
        · let T := {x : ↥(S : Set V) | x ≠ ⟨v, hv⟩}
          have hw₂_S : w₂ ∈ S := hr_sub_S w₂ hw₂_r
          have hw₂_ne : (⟨w₂, hw₂_S⟩ : ↥(S : Set V)) ≠ ⟨v, hv⟩ := by
            intro h
            have h' : w₂ = v := congr_arg Subtype.val h
            exact hv_not_r (h' ▸ hw₂_r)
          haveI : Nonempty T := ⟨⟨⟨w₂, hw₂_S⟩, hw₂_ne⟩⟩
          have hliftT : ∀ {a b : V} (q₀ : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S)
              (han : a ≠ v) (hbn : b ≠ v),
              (∀ z ∈ q₀.support, z ∈ S ∧ z ≠ v) →
              ((G.induce (S : Set V)).induce T).Reachable
                ⟨⟨a, ha⟩, fun h ↦ han (congr_arg Subtype.val h)⟩
                ⟨⟨b, hb⟩, fun h ↦ hbn (congr_arg Subtype.val h)⟩ := by
            intro a b q₀
            induction q₀ with
            | nil => intro _ _ _ _ _; exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy q' ih =>
              intro hx hz hxn hzn hsub
              have hy := hsub y (by simp)
              have hstep : ((G.induce (S : Set V)).induce T).Adj
                  ⟨⟨x, hx⟩, fun h ↦ hxn (congr_arg Subtype.val h)⟩
                  ⟨⟨y, hy.1⟩, fun h ↦ hy.2 (congr_arg Subtype.val h)⟩ := hxy
              exact hstep.reachable.trans (ih hy.1 hz hy.2 hzn fun w hw ↦ hsub w (by simp [hw]))
          have hreach : ∀ t : T,
              ((G.induce (S : Set V)).induce T).Reachable ⟨⟨w₂, hw₂_S⟩, hw₂_ne⟩ t := by
            rintro ⟨⟨x, hxS⟩, hxt⟩
            have hxv : x ≠ v := fun h ↦ hxt (Subtype.ext h)
            have hxr : x ∈ r.support := hS_ne_in_r x hxS hxv
            refine hliftT (r.takeUntil x hxr) hw₂_S hxS
              (fun h ↦ hv_not_r (h ▸ hw₂_r)) hxv fun z hz ↦ ?_
            have hzr : z ∈ r.support := SimpleGraph.Walk.support_takeUntil_subset r hxr hz
            exact ⟨hr_sub_S z hzr, fun h ↦ hv_not_r (h ▸ hzr)⟩
          exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
        · have hsub2 : ({w₁, w₂} : Finset V) ⊆ S.filter fun w ↦ G.Adj v w := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw
            · rw [hw]; exact Finset.mem_filter.mpr ⟨hr_sub_S w₁ hw₁_r, hvw₁⟩
            · rw [hw]; exact Finset.mem_filter.mpr ⟨hr_sub_S w₂ hw₂_r, hvw₂⟩
          have h2 : ({w₁, w₂} : Finset V).card = 2 := Finset.card_pair hw₁_ne_w₂
          exact h2 ▸ Finset.card_le_card hsub2
  refine ⟨⟨?_, hconn, fun ⟨v, hv⟩ ↦ (hdel_and_deg v hv).1⟩, fun v hv ↦ (hdel_and_deg v hv).2⟩
  have hcard_eq : Fintype.card ↥(S : Set V) = S.card := by
    simp
  change 3 ≤ Fintype.card ↥(S : Set V)
  omega

/-- `BlockMaxDegLe G 1` forces `G` to be acyclic (`G.IsAcyclic`). -/
theorem isAcyclic_of_blockMaxDegLe_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : BlockMaxDegLe G 1) :
    G.IsAcyclic := by
  intro u p hp
  obtain ⟨h2c, hdeg2⟩ := isTwoConnected_of_isCycle p hp
  have hu : u ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have h1 := h.2 p.support.toFinset h2c u hu
  have h2 := hdeg2 u hu
  omega

/-- Every nonempty finite graph with minimum degree at least `2` contains a simple cycle. -/
private lemma exists_isCycle_of_minDeg_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : Nonempty V)
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle := by
  classical
  let v₀ : V := hne.some
  have hex_max : ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ L' : List V, L' ≠ [] → L'.Nodup → L'.IsChain G.Adj → L'.length ≤ L.length := by
    have hle : ∀ n, (∃ L : List V, L.length = n ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj) →
        n ≤ Fintype.card V := by
      rintro n ⟨L, rfl, _, hnd, _⟩
      have hcard := List.toFinset_card_of_nodup hnd
      have hle' := Finset.card_le_univ L.toFinset
      omega
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun n ↦
      ∃ L : List V, L.length = n ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj
    have hSne : S.Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        [v₀], rfl, List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩⟩
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
      omega
    let m := S.max' hSne
    have hm : m ∈ S := Finset.max'_mem S hSne
    obtain ⟨L, hLlen, hLne, hLnd, hLch⟩ := (Finset.mem_filter.mp hm).2
    refine ⟨L, hLne, hLnd, hLch, fun L' h1 h2 h3 ↦ ?_⟩
    have hmem : L'.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle L'.length ⟨L', rfl, h1, h2, h3⟩)),
        L', rfl, h1, h2, h3⟩
    rw [hLlen]
    exact Finset.le_max' S L'.length hmem
  obtain ⟨L, hLne, hLnd, hLch, hLmax⟩ := hex_max
  cases hLeq : L with
  | nil => exact absurd hLeq hLne
  | cons a rest =>
    have hdeg_a : 2 ≤ (G.neighborFinset a).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin a
    have hfirst_not_all : ∃ w ∈ G.neighborFinset a, ∀ b, rest.head? = some b → w ≠ b := by
      cases hreq : rest with
      | nil =>
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card)
        exact ⟨w, hw, fun _ h ↦ by simp at h⟩
      | cons b rest' =>
        have hpos : 0 < ((G.neighborFinset a).erase b).card := by
          by_cases hbm : b ∈ G.neighborFinset a
          · rw [Finset.card_erase_of_mem hbm]; omega
          · rw [Finset.erase_eq_of_notMem hbm]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨hwb, hwa⟩ := Finset.mem_erase.mp hw
        exact ⟨w, hwa, fun b' hb' ↦ by simp at hb'; subst hb'; exact hwb⟩
    obtain ⟨w, hwa_mem, hw_ne_head⟩ := hfirst_not_all
    have haw : G.Adj a w := (SimpleGraph.mem_neighborFinset G a w).mp hwa_mem
    have hw_in_L : w ∈ a :: rest := by
      by_contra hnot
      have hnd' : (w :: a :: rest).Nodup := List.nodup_cons.mpr ⟨hnot, hLeq ▸ hLnd⟩
      have hch' : (w :: a :: rest).IsChain G.Adj :=
        List.isChain_cons_cons.mpr ⟨haw.symm, hLeq ▸ hLch⟩
      have hle := hLmax (w :: a :: rest) (by simp) hnd' hch'
      rw [hLeq] at hle
      simp at hle
    have hw_in_rest : w ∈ rest := by
      rcases List.mem_cons.mp hw_in_L with rfl | h
      · exact absurd haw (G.loopless _)
      · exact h
    have hlist_walk : ∀ (xs : List V) (x : V), (x :: xs).Nodup → (x :: xs).IsChain G.Adj →
        ∀ y ∈ xs, ∃ q : G.Walk x y, q.IsPath ∧
          (∀ z ∈ q.support, z ∈ x :: xs) ∧ (1 ≤ q.length) ∧
          (∀ b, xs.head? = some b → y ≠ b → 2 ≤ q.length) := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ hy; simp at hy
      | cons b tl ih =>
        intro x hnd hch y hy
        rw [List.isChain_cons_cons] at hch
        rw [List.nodup_cons] at hnd
        rcases List.mem_cons.mp hy with rfl | hytl
        · refine ⟨SimpleGraph.Walk.cons hch.1 SimpleGraph.Walk.nil, ?_, ?_, by simp, ?_⟩
          · refine SimpleGraph.Walk.IsPath.mk' ?_
            simp [SimpleGraph.Walk.support_cons, (G.ne_of_adj hch.1)]
          · intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp
          · intro b' hb' hne; simp at hb'; exact absurd hb' hne
        · obtain ⟨q, hqpath, hqsub, _, _⟩ := ih b hnd.2 hch.2 y hytl
          have hx_not_q : x ∉ q.support := fun hx ↦ hnd.1 (hqsub x hx)
          refine ⟨SimpleGraph.Walk.cons hch.1 q, ?_, ?_, by simp, fun _ _ _ ↦ by simp; omega⟩
          · refine SimpleGraph.Walk.IsPath.mk' ?_
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
            exact ⟨hx_not_q, hqpath.support_nodup⟩
          · intro z hz
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hzq
            · simp
            · exact List.mem_cons_of_mem x (hqsub z hzq)
    obtain ⟨q, hqpath, _, _, hqlen2⟩ :=
      hlist_walk rest a (hLeq ▸ hLnd) (hLeq ▸ hLch) w hw_in_rest
    have hq2 : 2 ≤ q.length := by
      cases hreq : rest with
      | nil => rw [hreq] at hw_in_rest; simp at hw_in_rest
      | cons b tl => exact hqlen2 b (by simp [hreq]) (hw_ne_head b (by simp [hreq]))
    exact ⟨w, SimpleGraph.Walk.cons haw.symm q, isCycle_cons_of_isPath haw.symm q hqpath hq2⟩

/-- Every finite acyclic graph has `graphThreshold G = 1`. -/
private theorem graphThreshold_eq_one_of_acyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hacyc : G.IsAcyclic) :
    graphThreshold G = 1 := by
  classical
  have hex_deg1 : ∀ U : Finset V, U.Nonempty → ∃ v ∈ U, (U.filter fun u ↦ G.Adj v u).card ≤ 1 := by
    intro U hne
    by_contra hall
    push_neg at hall
    let H : SimpleGraph U := G.induce (U : Set V)
    have hH_acyc : H.IsAcyclic := hacyc.induce (U : Set V)
    have hmin : ∀ v : U, 2 ≤ H.degree v := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hbij : (H.neighborFinset v).card = (U.filter fun u ↦ G.Adj v.1 u).card := by
        refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
        · intro w hw
          exact Finset.mem_filter.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset H v w).mp hw⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro u hu
          obtain ⟨huU, huv⟩ := Finset.mem_filter.mp hu
          exact ⟨⟨u, huU⟩, (SimpleGraph.mem_neighborFinset H v ⟨u, huU⟩).mpr huv, rfl⟩
      rw [hbij]; exact hall v.1 v.2
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨u, c, hc⟩ := exists_isCycle_of_minDeg_two H ⟨⟨v₀, hv₀⟩⟩ hmin
    exact hH_acyc c hc
  have hsub : ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      ∃ col : V → Bool, ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → col u ≠ col v := by
    intro n
    induction n with
    | zero =>
      intro U hU
      exact ⟨fun _ ↦ false, fun u hu ↦ absurd (Finset.card_eq_zero.mp hU ▸ hu) (by simp)⟩
    | succ n ih =>
      intro U hU
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvU, hvdeg⟩ := hex_deg1 U hne
      obtain ⟨col', hcol'⟩ := ih (U.erase v) (by rw [Finset.card_erase_of_mem hvU, hU]; omega)
      let col : V → Bool := fun x ↦
        if x = v then !(if h : ∃ u ∈ U, G.Adj v u then col' h.choose else false) else col' x
      refine ⟨col, fun x hx y hy hxy ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := (G.ne_of_adj hxy).symm
        have hex : ∃ u ∈ U, G.Adj x u := ⟨y, hy, hxy⟩
        have huniq : hex.choose = y := Finset.card_le_one.mp hvdeg
          hex.choose (Finset.mem_filter.mpr hex.choose_spec) y (Finset.mem_filter.mpr ⟨hy, hxy⟩)
        simp [col, hyv, hex, huniq]
      · by_cases hyv : y = v
        · subst hyv
          have hex : ∃ u ∈ U, G.Adj y u := ⟨x, hx, hxy.symm⟩
          have huniq : hex.choose = x := Finset.card_le_one.mp hvdeg
            hex.choose (Finset.mem_filter.mpr hex.choose_spec) x (Finset.mem_filter.mpr ⟨hx, hxy.symm⟩)
          simp [col, hxv, hex, huniq]
        · simp only [col, if_neg hxv, if_neg hyv]
          exact hcol' x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
  obtain ⟨col, hcol⟩ := hsub (Fintype.card V) Finset.univ Finset.card_univ
  have hgb : GraphBound G 1 :=
    graphBound_one_of_bipartite col (fun u v h ↦ hcol u (Finset.mem_univ u) v (Finset.mem_univ v) h)
  have hle : graphThreshold G ≤ 1 := graphThreshold_le (by omega) hgb
  have hge : 1 ≤ graphThreshold G := (graphThreshold_spec G).1
  omega

/-- Every finite graph with `BlockMaxDegLe G 1` (no cycles) has `graphThreshold G = 1`. -/
theorem graphThreshold_eq_one_of_blockMaxDegLe_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hBMD : BlockMaxDegLe G 1) :
    graphThreshold G = 1 :=
  graphThreshold_eq_one_of_acyclic G (isAcyclic_of_blockMaxDegLe_one hBMD)

/-- **Complete Block-Degree Upper Bound (all `d : ℕ`).** -/
theorem graphThreshold_le_of_blockMaxDegLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hBMD : BlockMaxDegLe G d) :
    graphThreshold G ≤ if d ≤ 1 then 1 else d + 1 := by
  split_ifs with hd
  · have h1 : BlockMaxDegLe G 1 := by
      refine ⟨fun h ↦ by omega, fun S hS v hv ↦ le_trans (hBMD.2 S hS v hv) hd⟩
    rw [graphThreshold_eq_one_of_blockMaxDegLe_one G h1]
  · exact graphThreshold_le (by omega) (graphBound_of_blockMaxDegLe G (by omega) hBMD)

/-- Every vertex of a `2`-connected graph has degree at least `2`. -/
private lemma minDeg_two_of_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h2c : IsTwoConnected H) (v : V) :
    2 ≤ H.degree v := by
  by_contra hlt
  push_neg at hlt
  by_cases h0 : H.degree v = 0
  · have hpos : 0 < (Finset.univ.erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; have := h2c.1; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hne : w ≠ v := (Finset.mem_erase.mp hw).1
    obtain ⟨p⟩ := h2c.2.1 v w
    cases p with
    | nil => exact hne rfl
    | @cons _ u _ hvu _ =>
      have hu : u ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v u).mpr hvu
      have hpos' : 0 < (H.neighborFinset v).card := Finset.card_pos.mpr ⟨u, hu⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos'
      omega
  · have h1 : (H.neighborFinset v).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    have hvu : H.Adj v u := (SimpleGraph.mem_neighborFinset H v u).mp (by rw [hu_eq]; simp)
    have huv : v ≠ u := H.ne_of_adj hvu
    have hpos : 0 < ((Finset.univ.erase v).erase u).card := by
      have hc1 : (Finset.univ.erase v).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hu_mem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ u⟩
      rw [Finset.card_erase_of_mem hu_mem, hc1]
      have := h2c.1; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    obtain ⟨p⟩ := h2c.2.2 u ⟨v, huv⟩ ⟨w, hwu⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ x _ hvx _ =>
      have hx_mem : x.1 ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v x.1).mpr hvx
      rw [hu_eq, Finset.mem_singleton] at hx_mem
      exact x.2 hx_mem

/-- Helper: given a `2`-connected graph `H`, a cycle `p : H.Walk x x`, and an edge `H.Adj x y`
with `y ∉ p.support`, there is a vertex `z ∈ p.support` (`z ≠ x`) and a simple path `Q : H.Walk y z`
meeting `p.support` solely at `z`. -/
private lemma exists_detour_path {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (h2c : IsTwoConnected H) {x y : V}
    (p : H.Walk x x) (hp : p.IsCycle) (hxy : H.Adj x y) (hy : y ∉ p.support) :
    ∃ z ∈ p.support, z ≠ x ∧
      ∃ Q : H.Walk y z, Q.IsPath ∧ 1 ≤ Q.length ∧
        ∀ w ∈ Q.support, w ∈ p.support → w = z := by
  classical
  have hex_z0 : ∃ z₀ ∈ p.support, z₀ ≠ x := by
    cases hpeq : p with
    | nil => exact absurd hpeq hp.ne_nil
    | @cons _ w _ hxw _ =>
      exact ⟨w, by simp, (H.ne_of_adj hxw).symm⟩
  obtain ⟨z₀, hz₀p, hz₀x⟩ := hex_z0
  have hyx : y ≠ x := (H.ne_of_adj hxy).symm
  obtain ⟨W₀⟩ := h2c.2.2 x ⟨y, hyx⟩ ⟨z₀, hz₀x⟩
  let W := W₀.toPath.1
  have hWpath : W.IsPath := W₀.toPath.2
  have hfirst : ∀ {a b : {u : V | u ≠ x}} (q : (H.induce {u : V | u ≠ x}).Walk a b),
      q.IsPath → a.1 ∉ p.support → b.1 ∈ p.support →
      ∃ z ∈ p.support, z ≠ x ∧
        ∃ Q : H.Walk a.1 z, Q.IsPath ∧ 1 ≤ Q.length ∧
          (∀ w ∈ Q.support, w ∈ q.support.map Subtype.val) ∧
          (∀ w ∈ Q.support, w ∈ p.support → w = z) := by
    intro a b q
    induction q with
    | nil => intro _ ha hb; exact absurd hb ha
    | @cons u v w huv q' ih =>
      intro hpath hu hw
      by_cases hv : v.1 ∈ p.support
      · refine ⟨v.1, hv, v.2, SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil, ?_, by simp, ?_, ?_⟩
        · refine SimpleGraph.Walk.IsPath.mk' ?_
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
            List.mem_singleton, List.nodup_nil, and_true]
          exact ⟨H.ne_of_adj huv, List.not_mem_nil⟩
        · intro t ht
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact List.mem_map.mpr ⟨u, by simp, rfl⟩
          · exact List.mem_map.mpr ⟨v, by simp, rfl⟩
        · intro t ht htp
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact absurd htp hu
          · rfl
      · have hq'path : q'.IsPath := hpath.of_cons
        obtain ⟨z, hz, hzx, Q, hQpath, hQlen, hQsub, hQhit⟩ := ih hq'path hv hw
        have hu_not_Q : u.1 ∉ Q.support := by
          intro huQ
          have hu_map := hQsub u.1 huQ
          obtain ⟨t, htq', htu⟩ := List.mem_map.mp hu_map
          have htu' : t = u := Subtype.ext htu
          subst htu'
          have hnd := hpath.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 htq'
        refine ⟨z, hz, hzx, SimpleGraph.Walk.cons huv Q, ?_, by simp, ?_, ?_⟩
        · refine SimpleGraph.Walk.IsPath.mk' ?_
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
          exact ⟨hu_not_Q, hQpath.support_nodup⟩
        · intro t ht
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | htQ
          · exact List.mem_map.mpr ⟨u, by simp, rfl⟩
          · obtain ⟨s, hsq', rfl⟩ := List.mem_map.mp (hQsub t htQ)
            exact List.mem_map.mpr ⟨s, by simp [hsq'], rfl⟩
        · intro t ht htp
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | htQ
          · exact absurd htp hu
          · exact hQhit t htQ htp
  obtain ⟨z, hz, hzx, Q, hQpath, hQlen, _, hQhit⟩ := hfirst W hWpath hy hz₀p
  exact ⟨z, hz, hzx, Q, hQpath, hQlen, hQhit⟩

/-- For a simple cycle `p : H.Walk x x` and `z ∈ p.support` with `z ≠ x`, both `p.takeUntil z hz`
and `p.dropUntil z hz` are simple paths of length `≥ 1` whose lengths sum to `p.length`. -/
private lemma isCycle_split_arcs {V : Type*} [DecidableEq V] {H : SimpleGraph V} {x z : V}
    (p : H.Walk x x) (hp : p.IsCycle) (hz : z ∈ p.support) (hzx : z ≠ x) :
    (p.takeUntil z hz).IsPath ∧
    (p.dropUntil z hz).IsPath ∧
    1 ≤ (p.takeUntil z hz).length ∧
    1 ≤ (p.dropUntil z hz).length ∧
    (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length ∧
    (∀ e ∈ (p.takeUntil z hz).edges, e ∈ p.edges) ∧
    (∀ e ∈ (p.dropUntil z hz).edges, e ∈ p.edges) := by
  have happ : (p.takeUntil z hz).append (p.dropUntil z hz) = p :=
    SimpleGraph.Walk.take_spec p hz
  have hlen_sum : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, happ]
  have hlen1 : 1 ≤ (p.takeUntil z hz).length := by
    cases h : p.takeUntil z hz with
    | nil => exact absurd rfl hzx.symm
    | cons _ _ => simp
  have hlen2 : 1 ≤ (p.dropUntil z hz).length := by
    cases h : p.dropUntil z hz with
    | nil => exact absurd rfl hzx
    | cons _ _ => simp
  have hedges1 : ∀ e ∈ (p.takeUntil z hz).edges, e ∈ p.edges := by
    intro e he
    rw [← happ, SimpleGraph.Walk.edges_append]
    exact List.mem_append_left _ he
  have hedges2 : ∀ e ∈ (p.dropUntil z hz).edges, e ∈ p.edges := by
    intro e he
    rw [← happ, SimpleGraph.Walk.edges_append]
    exact List.mem_append_right _ he
  -- Support decomposition: `p.support = (takeUntil).support ++ (dropUntil).support.tail`
  -- and `p.support.tail = (takeUntil).support.tail ++ (dropUntil).support.tail` is `Nodup`!
  have hsupp_app : p.support = (p.takeUntil z hz).support ++ (p.dropUntil z hz).support.tail := by
    conv_lhs => rw [← happ]
    exact SimpleGraph.Walk.support_append _ _
  have htail_nodup : p.support.tail.Nodup := hp.support_nodup
  -- Show `(p.dropUntil z hz).support.Nodup` (it is a suffix of `p.support.tail`!)
  have hdrop_nodup : (p.dropUntil z hz).support.Nodup := by
    have hsub : (p.takeUntil z hz).support.tail ++ (p.dropUntil z hz).support.tail = p.support.tail := by
      have h1 := congr_arg List.tail hsupp_app
      rw [SimpleGraph.Walk.support_eq_cons (p.takeUntil z hz), List.cons_append, List.tail_cons] at h1
      exact h1.symm
    -- Also `z = (p.takeUntil z hz).support.getLast`, which is in `(p.takeUntil z hz).support.tail`!
    have hz_in_take_tail : z ∈ (p.takeUntil z hz).support.tail := by
      cases hteq : p.takeUntil z hz with
      | nil => exact absurd rfl hzx.symm
      | cons _ rest =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact rest.end_mem_support
    have hnd_app : ((p.takeUntil z hz).support.tail ++ (p.dropUntil z hz).support.tail).Nodup :=
      hsub ▸ htail_nodup
    rw [List.nodup_append] at hnd_app
    rw [SimpleGraph.Walk.support_eq_cons (p.dropUntil z hz), List.nodup_cons]
    refine ⟨fun hz_in_dtail ↦ hnd_app.2.2 z hz_in_take_tail z hz_in_dtail rfl, hnd_app.2.1⟩
  -- Show `(p.takeUntil z hz).support.Nodup` (`x` is NOT in `(takeUntil).support.tail` because `x` is in `(dropUntil).support.tail`!)
  have htake_nodup : (p.takeUntil z hz).support.Nodup := by
    have hsub : (p.takeUntil z hz).support.tail ++ (p.dropUntil z hz).support.tail = p.support.tail := by
      have h1 := congr_arg List.tail hsupp_app
      rw [SimpleGraph.Walk.support_eq_cons (p.takeUntil z hz), List.cons_append, List.tail_cons] at h1
      exact h1.symm
    have hx_in_drop_tail : x ∈ (p.dropUntil z hz).support.tail := by
      cases hdeq : p.dropUntil z hz with
      | nil => exact absurd rfl hzx
      | cons _ rest =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact rest.end_mem_support
    have hnd_app : ((p.takeUntil z hz).support.tail ++ (p.dropUntil z hz).support.tail).Nodup :=
      hsub ▸ htail_nodup
    rw [List.nodup_append] at hnd_app
    rw [SimpleGraph.Walk.support_eq_cons (p.takeUntil z hz), List.nodup_cons]
    refine ⟨fun hx_in_ttail ↦ hnd_app.2.2 x hx_in_ttail x hx_in_drop_tail rfl, hnd_app.1⟩
  exact ⟨SimpleGraph.Walk.IsPath.mk' htake_nodup, SimpleGraph.Walk.IsPath.mk' hdrop_nodup,
    hlen1, hlen2, hlen_sum, hedges1, hedges2⟩

/-- Combining a detour path `Q : H.Walk y z` (meeting `p.support` only at `z ≠ x`) with either
`p`-arc from `z` to `x` yields two simple cycles through `s(x, y)` that each share an edge with `p`
and whose lengths sum to `2 + 2 * Q.length + p.length`. -/
private lemma cycles_of_detour {V : Type*} [DecidableEq V] {H : SimpleGraph V} {x y z : V}
    (p : H.Walk x x) (hp : p.IsCycle) (hxy : H.Adj x y)
    (hz : z ∈ p.support) (hzx : z ≠ x)
    (Q : H.Walk y z) (hQpath : Q.IsPath) (hQlen : 1 ≤ Q.length)
    (hQhit : ∀ w ∈ Q.support, w ∈ p.support → w = z) :
    let q₁ : H.Walk x x := SimpleGraph.Walk.cons hxy (Q.append (p.dropUntil z hz))
    let q₂ : H.Walk x x := SimpleGraph.Walk.cons hxy (Q.append (p.takeUntil z hz).reverse)
    q₁.IsCycle ∧ q₂.IsCycle ∧
    s(x, y) ∈ q₁.edges ∧
    (∃ e, e ∈ p.edges ∧ e ∈ q₁.edges) ∧
    q₁.length = 1 + Q.length + (p.dropUntil z hz).length ∧
    q₂.length = 1 + Q.length + (p.takeUntil z hz).length := by
  obtain ⟨htake_path, hdrop_path, hlen1, hlen2, _, hedges1, hedges2⟩ :=
    isCycle_split_arcs p hp hz hzx
  have happ_path : ∀ (A : H.Walk z x), A.IsPath → (∀ w ∈ A.support, w ∈ p.support) →
      (Q.append A).IsPath := by
    intro A hApath hAsub
    refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨hQpath.support_nodup, hApath.support_nodup.sublist (List.tail_sublist _), ?_⟩
    intro a ha b hb heq
    subst heq
    have hap : a ∈ p.support := hAsub a (List.mem_of_mem_tail hb)
    have haz : a = z := hQhit a ha hap
    subst haz
    have hndA := hApath.support_nodup
    rw [SimpleGraph.Walk.support_eq_cons A, List.nodup_cons] at hndA
    exact hndA.1 hb
  have hQdrop_path : (Q.append (p.dropUntil z hz)).IsPath :=
    happ_path (p.dropUntil z hz) hdrop_path (fun w hw ↦ SimpleGraph.Walk.support_dropUntil_subset p hz hw)
  have hQtake_path : (Q.append (p.takeUntil z hz).reverse).IsPath :=
    happ_path (p.takeUntil z hz).reverse htake_path.reverse
      (fun w hw ↦ by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
        exact SimpleGraph.Walk.support_takeUntil_subset p hz hw)
  have hq₁ : (SimpleGraph.Walk.cons hxy (Q.append (p.dropUntil z hz))).IsCycle :=
    isCycle_cons_of_isPath hxy _ hQdrop_path (by rw [SimpleGraph.Walk.length_append]; omega)
  have hq₂ : (SimpleGraph.Walk.cons hxy (Q.append (p.takeUntil z hz).reverse)).IsCycle :=
    isCycle_cons_of_isPath hxy _ hQtake_path
      (by rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega)
  have hshare : ∃ e, e ∈ p.edges ∧ e ∈ (SimpleGraph.Walk.cons hxy (Q.append (p.dropUntil z hz))).edges := by
    cases hdeq : p.dropUntil z hz with
    | nil => rw [hdeq] at hlen2; simp at hlen2
    | @cons _ w _ hzw rest =>
      refine ⟨s(z, w), hedges2 _ (by rw [hdeq]; simp), ?_⟩
      rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp))
  refine ⟨hq₁, hq₂, by simp, hshare, ?_, ?_⟩
  · simp [SimpleGraph.Walk.length_append]; omega
  · simp [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
/-- Rotating a closed walk preserves its edge membership. -/
private lemma mem_edges_rotate {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u x : V} (p : G.Walk u u) (hx : x ∈ p.support) (e : Sym2 V) :
    e ∈ (p.rotate hx).edges ↔ e ∈ p.edges := by
  have h1 : (p.takeUntil x hx).append (p.dropUntil x hx) = p := SimpleGraph.Walk.take_spec p hx
  have h2 : p.rotate hx = (p.dropUntil x hx).append (p.takeUntil x hx) := rfl
  rw [h2]
  conv_rhs => rw [← h1]
  rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
    List.mem_append, List.mem_append, or_comm]
/-- For a simple cycle `p : G.Walk u u` and any vertex `x ∈ p.support`, there exist two distinct
vertices `w₁, w₂ ∈ p.support` adjacent to `x` with `s(x, w₁) ∈ p.edges` and `s(x, w₂) ∈ p.edges`,
and conversely every edge `s(x, w) ∈ p.edges` has `w = w₁` or `w = w₂`. -/
private lemma isCycle_incident_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u x : V} (p : G.Walk u u) (hp : p.IsCycle) (hx : x ∈ p.support) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧
      G.Adj x w₁ ∧ G.Adj x w₂ ∧
      w₁ ∈ p.support ∧ w₂ ∈ p.support ∧
      s(x, w₁) ∈ p.edges ∧ s(x, w₂) ∈ p.edges ∧
      ∀ w : V, s(x, w) ∈ p.edges → w = w₁ ∨ w = w₂ := by
  let p' : G.Walk x x := p.rotate hx
  have hp' : p'.IsCycle := hp.rotate hx
  have hedges_iff : ∀ e, e ∈ p'.edges ↔ e ∈ p.edges := mem_edges_rotate p hx
  have hsupp_sub : ∀ y ∈ p'.support, y ∈ p.support := by
    intro y hy
    have hperm := (SimpleGraph.Walk.support_rotate p hx).perm
    rw [p'.support_eq_cons, List.mem_cons] at hy
    rcases hy with rfl | hyt
    · exact hx
    · exact List.mem_of_mem_tail (hperm.mem_iff.mp hyt)
  cases hp'eq : p' with
  | nil => exact absurd hp'eq hp'.ne_nil
  | @cons _ w₁ _ hxw₁ q =>
    have hnodup_q : q.support.Nodup := by
      have h1 := hp'.support_nodup
      rw [hp'eq, SimpleGraph.Walk.support_cons, List.tail_cons] at h1
      exact h1
    have hqlen : 2 ≤ q.length := by
      have h3 := hp'.three_le_length
      rw [hp'eq, SimpleGraph.Walk.length_cons] at h3
      omega
    cases hqrev : q.reverse with
    | nil =>
      have : q.length = 0 := by
        have := congr_arg SimpleGraph.Walk.length hqrev
        simpa using this
      omega
    | @cons _ w₂ _ hxw₂ r =>
      have hnodup_qr : (x :: r.support).Nodup := by
        have h1 : q.reverse.support.Nodup := by
          rw [SimpleGraph.Walk.support_reverse]; exact List.nodup_reverse.mpr hnodup_q
        rwa [hqrev, SimpleGraph.Walk.support_cons] at h1
      rw [List.nodup_cons] at hnodup_qr
      have hx_not_r : x ∉ r.support := hnodup_qr.1
      have hr_nodup : r.support.Nodup := hnodup_qr.2
      have hw₁_ne_w₂ : w₁ ≠ w₂ := by
        intro heq
        have hrlen : 1 ≤ r.length := by
          have := congr_arg SimpleGraph.Walk.length hqrev
          simp at this; omega
        cases hr_eq : r with
        | nil => rw [hr_eq] at hrlen; simp at hrlen
        | @cons _ z _ _ r' =>
          have h1 : w₁ ∈ r'.support := r'.end_mem_support
          rw [hr_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hr_nodup
          exact hr_nodup.1 (heq ▸ h1)
      have hw₁_supp : w₁ ∈ p.support := hsupp_sub w₁ (by rw [hp'eq]; simp)
      have hw₂_supp : w₂ ∈ p.support := by
        have h1 : w₂ ∈ q.reverse.support := by rw [hqrev]; simp
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        exact hsupp_sub w₂ (by rw [hp'eq]; simp [h1])
      have he1 : s(x, w₁) ∈ p.edges := (hedges_iff _).mp (by rw [hp'eq]; simp)
      have he2 : s(x, w₂) ∈ p.edges := by
        have h1 : s(x, w₂) ∈ q.reverse.edges := by rw [hqrev]; simp
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
        exact (hedges_iff _).mp (by rw [hp'eq]; simp [h1])
      refine ⟨w₁, w₂, hw₁_ne_w₂, hxw₁, hxw₂, hw₁_supp, hw₂_supp, he1, he2, ?_⟩
      intro w hxw_mem
      have hxw_p' : s(x, w) ∈ p'.edges := (hedges_iff _).mpr hxw_mem
      rw [hp'eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hxw_p'
      rcases hxw_p' with heq | hq_mem
      · left
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · exact absurd (h1 ▸ hxw₁) (G.loopless _)
      · have hqr_mem : s(x, w) ∈ q.reverse.edges := by
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact hq_mem
        rw [hqrev, SimpleGraph.Walk.edges_cons, List.mem_cons] at hqr_mem
        rcases hqr_mem with heq | hr_mem
        · right
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
          · rfl
          · exact absurd (h1 ▸ hxw₂) (G.loopless _)
        · exfalso
          exact hx_not_r (SimpleGraph.Walk.fst_mem_support_of_mem_edges r hr_mem)

/-- **Structural Cactus Characterization:** A finite simple graph is a cactus (every edge belongs
to at most one simple cycle) if and only if every `2`-connected induced subgraph has maximum degree
at most `2` (`BlockMaxDegLe G 2`). -/
theorem isCactus_iff_blockMaxDegLe_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCactus G ↔ BlockMaxDegLe G 2 := by
  classical
  constructor
  · -- `(→)` `IsCactus G → BlockMaxDegLe G 2`
    intro hCac
    refine ⟨fun h ↦ by omega, ?_⟩
    intro S hS
    let H := G.induce (S : Set V)
    have hmin : ∀ v : S, 2 ≤ H.degree v := minDeg_two_of_isTwoConnected hS
    obtain ⟨u₀, p, hp⟩ := exists_isCycle_of_minDeg_two H hS.2.1.nonempty hmin
    -- Claim: every edge of `H` lies in `p.edges`!
    have hall_edges : ∀ (a b : S), H.Adj a b → s(a, b) ∈ p.edges := by
      by_contra hnot
      push_neg at hnot
      -- Find an edge `H.Adj x y` with `x ∈ p.support` and `s(x, y) ∉ p.edges`!
      have hex_bdry : ∃ x y : S, x ∈ p.support ∧ H.Adj x y ∧ s(x, y) ∉ p.edges := by
        by_contra hnone
        push_neg at hnone
        obtain ⟨a₀, b₀, hab₀, hnot_in⟩ := hnot
        -- If every edge out of `p.support` lies in `p.edges`, then `p.support` is closed under
        -- adjacency in `H`, so by connectedness `a₀ ∈ p.support` — contradiction!
        have hclosed : ∀ x ∈ p.support, ∀ y : S, H.Adj x y → y ∈ p.support := by
          intro x hx y hxy
          have he := hnone x y hx hxy
          exact SimpleGraph.Walk.snd_mem_support_of_mem_edges p he
        obtain ⟨w⟩ := hS.2.1 u₀ a₀
        have ha₀_in : a₀ ∈ p.support := by
          have hwalk : ∀ {s t : S} (q : H.Walk s t), s ∈ p.support → t ∈ p.support := by
            intro s t q
            induction q with
            | nil => exact id
            | cons h1 _ ih => intro hs; exact ih (hclosed _ hs _ h1)
          exact hwalk w p.start_mem_support
        exact hnot_in (hnone a₀ b₀ ha₀_in hab₀)
      obtain ⟨x, y, hxp, hxy, hxy_not⟩ := hex_bdry
      let p' : H.Walk x x := p.rotate hxp
      have hp' : p'.IsCycle := hp.rotate hxp
      have hedges_p' : ∀ e, e ∈ p'.edges ↔ e ∈ p.edges := mem_edges_rotate p hxp
      have hxy_not' : s(x, y) ∉ p'.edges := fun h ↦ hxy_not ((hedges_p' _).mp h)
      -- Helper to derive contradiction from a cycle `q : H.Walk x x` containing `s(x, y)` and
      -- sharing an edge with `p'`.
      have hcontra_cycle : ∀ (q : H.Walk x x), q.IsCycle → s(x, y) ∈ q.edges →
          (∃ e, e ∈ p'.edges ∧ e ∈ q.edges) → False := by
        intro q hq hxy_q ⟨e, hep', heq⟩
        let f : H →g G := SimpleGraph.Embedding.induce (S : Set V) |>.toHom
        have hf_inj : Function.Injective f := Subtype.val_injective
        let pG : G.Walk x.1 x.1 := p'.map f
        let qG : G.Walk x.1 x.1 := q.map f
        have hpG : pG.IsCycle := hp'.map hf_inj
        have hqG : qG.IsCycle := hq.map hf_inj
        have hshareG : ∃ e', e' ∈ pG.edges ∧ e' ∈ qG.edges := by
          refine ⟨Sym2.map f e, ?_, ?_⟩
          · rw [SimpleGraph.Walk.edges_map]; exact List.mem_map.mpr ⟨e, hep', rfl⟩
          · rw [SimpleGraph.Walk.edges_map]; exact List.mem_map.mpr ⟨e, heq, rfl⟩
        have hsame := hCac pG qG hpG hqG hshareG (Sym2.map f s(x, y))
        have hinqG : Sym2.map f s(x, y) ∈ qG.edges := by
          rw [SimpleGraph.Walk.edges_map]; exact List.mem_map.mpr ⟨s(x, y), hxy_q, rfl⟩
        have hinpG : Sym2.map f s(x, y) ∈ pG.edges := hsame.mpr hinqG
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at hinpG
        obtain ⟨e', he'p', he'eq⟩ := hinpG
        have he'_eq : e' = s(x, y) := Sym2.map.injective hf_inj he'eq
        exact hxy_not' (he'_eq ▸ he'p')
      by_cases hyp' : y ∈ p'.support
      · -- Chord case: `y ∈ p'.support`, `y ≠ x`, and `dropUntil` has length ≥ 2!
        have hyx : y ≠ x := (H.ne_of_adj hxy).symm
        obtain ⟨_, hdrop_path, _, hdrop_len1, _, _, hdrop_edges⟩ :=
          isCycle_split_arcs p' hp' hyp' hyx
        have hdrop_len2 : 2 ≤ (p'.dropUntil y hyp').length := by
          by_contra hlt
          have h1 : (p'.dropUntil y hyp').length = 1 := by omega
          cases hdeq : p'.dropUntil y hyp' with
          | nil => rw [hdeq] at h1; simp at h1
          | @cons _ w _ hyw rest =>
            cases hreq : rest with
            | nil =>
              have he : s(y, x) ∈ (p'.dropUntil y hyp').edges := by rw [hdeq, hreq]; simp
              have he' : s(x, y) ∈ p'.edges := by
                have := hdrop_edges _ he
                rwa [Sym2.eq_swap] at this
              exact hxy_not' he'
            | cons _ _ => rw [hdeq, hreq] at h1; simp at h1
        let q : H.Walk x x := SimpleGraph.Walk.cons hxy (p'.dropUntil y hyp')
        have hq : q.IsCycle := isCycle_cons_of_isPath hxy _ hdrop_path hdrop_len2
        have hshare : ∃ e, e ∈ p'.edges ∧ e ∈ q.edges := by
          cases hdeq : p'.dropUntil y hyp' with
          | nil => rw [hdeq] at hdrop_len1; simp at hdrop_len1
          | @cons _ w _ hyw rest =>
            refine ⟨s(y, w), hdrop_edges _ (by rw [hdeq]; simp), ?_⟩
            simp [q, hdeq]
        exact hcontra_cycle q hq (by simp [q]) hshare
      · -- External edge case: `y ∉ p'.support`, apply `exists_detour_path` + `cycles_of_detour`!
        obtain ⟨z, hz, hzx, Q, hQpath, hQlen, hQhit⟩ := exists_detour_path hS p' hp' hxy hyp'
        obtain ⟨hq₁, _, hxy_q₁, hshare, _, _⟩ := cycles_of_detour p' hp' hxy hz hzx Q hQpath hQlen hQhit
        exact hcontra_cycle _ hq₁ hxy_q₁ hshare
    -- Since every edge of `H` lies in `p.edges`, every `v ∈ S` has ≤ 2 neighbors in `S`!
    intro v hv
    by_cases hvp : (⟨v, hv⟩ : S) ∈ p.support
    · obtain ⟨w₁, w₂, _, _, _, _, _, _, _, hinc⟩ := isCycle_incident_edges p hp hvp
      have hsub : (S.filter fun u ↦ G.Adj v u) ⊆ {w₁.1, w₂.1} := by
        intro u hu
        obtain ⟨huS, hvu⟩ := Finset.mem_filter.mp hu
        have he : s((⟨v, hv⟩ : S), ⟨u, huS⟩) ∈ p.edges := hall_edges ⟨v, hv⟩ ⟨u, huS⟩ hvu
        rcases hinc ⟨u, huS⟩ he with h1 | h2
        · simp [← congr_arg Subtype.val h1]
        · simp [← congr_arg Subtype.val h2]
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    · -- Actually impossible since `minDeg ≥ 2`, but directly: no edges incident to `v`, so card = 0 ≤ 2!
      have hempty : (S.filter fun u ↦ G.Adj v u) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro huS hvu
        have he := hall_edges ⟨v, hv⟩ ⟨u, huS⟩ hvu
        exact hvp (SimpleGraph.Walk.fst_mem_support_of_mem_edges p he)
      rw [hempty]; simp
  · -- `(←)` `BlockMaxDegLe G 2 → IsCactus G`
    intro hBMD u v p q hp hq ⟨e, hep, heq⟩
    -- Unpack `e = s(a, b)` with `G.Adj a b` (`a ≠ b`, `a, b ∈ V(p) ∩ V(q)`).
    have hdir : ∀ {u₁ v₁ : V} (p₁ : G.Walk u₁ u₁) (q₁ : G.Walk v₁ v₁),
        p₁.IsCycle → q₁.IsCycle → (∃ e₀, e₀ ∈ p₁.edges ∧ e₀ ∈ q₁.edges) →
        ∀ e', e' ∈ q₁.edges → e' ∈ p₁.edges := by
      intro u₁ v₁ p₁ q₁ hp₁ hq₁ ⟨e₀, he₀p, he₀q⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        have ha_p : a ∈ p₁.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p₁ he₀p
        have hb_p : b ∈ p₁.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p₁ he₀p
        have ha_q : a ∈ q₁.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q₁ he₀q
        have hb_q : b ∈ q₁.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges q₁ he₀q
        have hab : G.Adj a b := SimpleGraph.Walk.adj_of_mem_edges p₁ he₀p
        have hab_ne : a ≠ b := G.ne_of_adj hab
        let Sp : Finset V := p₁.support.toFinset
        let Sq : Finset V := q₁.support.toFinset
        let S : Finset V := Sp ∪ Sq
        obtain ⟨hSp2c, _⟩ := isTwoConnected_of_isCycle p₁ hp₁
        obtain ⟨hSq2c, _⟩ := isTwoConnected_of_isCycle q₁ hq₁
        have hS2c : IsTwoConnected (G.induce (S : Set V)) := by
          have hcardS : 3 ≤ Fintype.card ↥(S : Set V) := by
            have h1 : 3 ≤ Sp.card := by
              have h' : 3 ≤ Fintype.card ↥(Sp : Set V) := hSp2c.1
              have heq' : Fintype.card ↥(Sp : Set V) = Sp.card := by simp
              omega
            have h2 : Sp.card ≤ S.card := Finset.card_le_card Finset.subset_union_left
            have h3 : Fintype.card ↥(S : Set V) = S.card := by simp
            omega
          have hliftS : ∀ {T : Finset V} (hsub : T ⊆ S) {x y : T},
              (G.induce (T : Set V)).Reachable x y →
              (G.induce (S : Set V)).Reachable ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ := by
            intro T hsub x y ⟨w⟩
            let f : (G.induce (T : Set V)) →g (G.induce (S : Set V)) :=
              { toFun := fun z ↦ ⟨z.1, hsub z.2⟩, map_rel' := id }
            exact ⟨w.map f⟩
          have haSp : a ∈ Sp := List.mem_toFinset.mpr ha_p
          have haSq : a ∈ Sq := List.mem_toFinset.mpr ha_q
          have haS : a ∈ S := Finset.mem_union_left _ haSp
          have hconnS : (G.induce (S : Set V)).Connected := by
            haveI : Nonempty ↥(S : Set V) := ⟨⟨a, haS⟩⟩
            have hreach : ∀ x : ↥(S : Set V), (G.induce (S : Set V)).Reachable ⟨a, haS⟩ x := by
              rintro ⟨x, hx⟩
              rcases Finset.mem_union.mp hx with hxp | hxq
              · exact hliftS Finset.subset_union_left (hSp2c.2.1 ⟨a, haSp⟩ ⟨x, hxp⟩)
              · exact hliftS Finset.subset_union_right (hSq2c.2.1 ⟨a, haSq⟩ ⟨x, hxq⟩)
            exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
          refine ⟨hcardS, hconnS, fun ⟨w, hwS⟩ ↦ ?_⟩
          -- Pick `c ∈ {a, b}` with `c ≠ w`!
          have hex_c : ∃ c : V, c ≠ w ∧ c ∈ Sp ∧ c ∈ Sq := by
            by_cases haw : a = w
            · refine ⟨b, fun h ↦ hab_ne (haw.trans h.symm),
                List.mem_toFinset.mpr hb_p, List.mem_toFinset.mpr hb_q⟩
            · exact ⟨a, haw, haSp, haSq⟩
          obtain ⟨c, hcw, hcSp, hcSq⟩ := hex_c
          have hcS : c ∈ S := Finset.mem_union_left _ hcSp
          let W := {z : ↥(S : Set V) | z ≠ ⟨w, hwS⟩}
          have hcW : (⟨c, hcS⟩ : ↥(S : Set V)) ∈ W := fun h ↦ hcw (congr_arg Subtype.val h)
          haveI : Nonempty W := ⟨⟨⟨c, hcS⟩, hcW⟩⟩
          -- Helper: lift connectedness of `G[T]` (or `G[T] - w`) into `G[S] - w`!
          have hreach_T : ∀ {T : Finset V} (hsub : T ⊆ S) (hT2c : IsTwoConnected (G.induce (T : Set V)))
              (hcT : c ∈ T) (x : V) (hxT : x ∈ T) (hxw : x ≠ w),
              ((G.induce (S : Set V)).induce W).Reachable
                ⟨⟨c, hcS⟩, hcW⟩ ⟨⟨x, hsub hxT⟩, fun h ↦ hxw (congr_arg Subtype.val h)⟩ := by
            intro T hsub hT2c hcT x hxT hxw
            by_cases hwT : w ∈ T
            · obtain ⟨q₀⟩ := hT2c.2.2 ⟨w, hwT⟩
                ⟨⟨c, hcT⟩, fun h ↦ hcw (congr_arg Subtype.val h)⟩
                ⟨⟨x, hxT⟩, fun h ↦ hxw (congr_arg Subtype.val h)⟩
              let f : ((G.induce (T : Set V)).induce {z : ↥(T : Set V) | z ≠ ⟨w, hwT⟩}) →g
                  ((G.induce (S : Set V)).induce W) :=
                { toFun := fun z ↦ ⟨⟨z.1.1, hsub z.1.2⟩, fun h ↦ by
                    have hval : z.1.1 = w := congr_arg Subtype.val h
                    exact z.2 (Subtype.ext hval)⟩
                  map_rel' := id }
              exact ⟨q₀.map f⟩
            · obtain ⟨q₀⟩ := hT2c.2.1 ⟨c, hcT⟩ ⟨x, hxT⟩
              let f : (G.induce (T : Set V)) →g ((G.induce (S : Set V)).induce W) :=
                { toFun := fun z ↦ ⟨⟨z.1, hsub z.2⟩, fun h ↦ by
                    have hval : z.1 = w := congr_arg Subtype.val h
                    exact hwT (hval ▸ z.2)⟩
                  map_rel' := id }
              exact ⟨q₀.map f⟩
          have hreachW : ∀ z : W, ((G.induce (S : Set V)).induce W).Reachable ⟨⟨c, hcS⟩, hcW⟩ z := by
            rintro ⟨⟨x, hxS⟩, hxw⟩
            have hxw' : x ≠ w := fun h ↦ hxw (Subtype.ext h)
            rcases Finset.mem_union.mp hxS with hxSp | hxSq
            · exact hreach_T Finset.subset_union_left hSp2c hcSp x hxSp hxw'
            · exact hreach_T Finset.subset_union_right hSq2c hcSq x hxSq hxw'
          exact ⟨fun x y ↦ (hreachW x).symm.trans (hreachW y)⟩
        -- Every `x ∈ p₁.support` has `≤ 2` neighbors in `S`, and ALREADY has 2 neighbors along `p₁`!
        have hstep_in_p : ∀ x ∈ p₁.support, ∀ y ∈ S, G.Adj x y → s(x, y) ∈ p₁.edges ∧ y ∈ p₁.support := by
          intro x hxp y hyS hxy
          obtain ⟨w₁, w₂, hwne, hxw₁, hxw₂, hw₁p, hw₂p, he1, he2, _⟩ := isCycle_incident_edges p₁ hp₁ hxp
          have hdeg_le : (S.filter fun z ↦ G.Adj x z).card ≤ 2 :=
            hBMD.2 S hS2c x (Finset.mem_union_left _ (List.mem_toFinset.mpr hxp))
          have hsub2 : ({w₁, w₂} : Finset V) ⊆ S.filter fun z ↦ G.Adj x z := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz
            · rw [hz]; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr hw₁p), hxw₁⟩
            · rw [hz]; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr hw₂p), hxw₂⟩
          have heq_set : ({w₁, w₂} : Finset V) = S.filter fun z ↦ G.Adj x z :=
            Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hwne]; exact hdeg_le)
          have hy_mem : y ∈ ({w₁, w₂} : Finset V) := by
            rw [heq_set]; exact Finset.mem_filter.mpr ⟨hyS, hxy⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
          rcases hy_mem with rfl | rfl
          · exact ⟨he1, hw₁p⟩
          · exact ⟨he2, hw₂p⟩
        -- Walk around `q₁.rotate ha_q` starting from `a ∈ p₁.support`!
        let q' : G.Walk a a := q₁.rotate ha_q
        have hq'_edges_iff : ∀ e', e' ∈ q'.edges ↔ e' ∈ q₁.edges := mem_edges_rotate q₁ ha_q
        have hq'_supp_S : ∀ z ∈ q'.support, z ∈ S := by
          intro z hz
          have hperm := (SimpleGraph.Walk.support_rotate q₁ ha_q).perm
          rw [q'.support_eq_cons, List.mem_cons] at hz
          rcases hz with rfl | hzt
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr ha_q)
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_mem_tail (hperm.mem_iff.mp hzt)))
        have hwalk_edges : ∀ {s t : V} (w : G.Walk s t),
            s ∈ p₁.support → (∀ z ∈ w.support, z ∈ S) → ∀ e' ∈ w.edges, e' ∈ p₁.edges := by
          intro s t w
          induction w with
          | nil => intro _ _ _ he; simp at he
          | @cons x y z hxy rest ih =>
            intro hxp hsub e' he'
            have hyS : y ∈ S := hsub y (by simp)
            have ⟨hexy, hyp⟩ := hstep_in_p x hxp y hyS hxy
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
            rcases he' with rfl | hrest
            · exact hexy
            · exact ih hyp (fun w hw ↦ hsub w (by simp [hw])) e' hrest
        intro e' he'q
        exact hwalk_edges q' ha_p hq'_supp_S e' ((hq'_edges_iff e').mpr he'q)
    intro e'
    exact ⟨hdir q p hq hp ⟨e, heq, hep⟩ e', hdir p q hp hq ⟨e, hep, heq⟩ e'⟩

/-- **Cactus Upper Bound:** Every finite cactus graph has `GraphBound G 3` and
`graphThreshold G ≤ 3` (with no cap on `Δ(G)`, `|V(G)|`, `fvs(G)`, `τ(G)`, or `ν(G)`). -/
theorem graphBound_three_of_isCactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hCac : IsCactus G) :
    GraphBound G 3 :=
  graphBound_of_blockMaxDegLe G (d := 2) (by omega) ((isCactus_iff_blockMaxDegLe_two G).mp hCac)

theorem graphThreshold_le_three_of_isCactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hCac : IsCactus G) :
    graphThreshold G ≤ 3 :=
  graphThreshold_le (by omega) (graphBound_three_of_isCactus G hCac)
/-- **Block-Order Upper Bound:** If every `2`-connected induced subgraph of `G` has order at most
`b`, then `graphThreshold G ≤ if b ≤ 2 then 1 else b`. -/
theorem blockMaxDegLe_of_blockMaxOrderLe {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ} (h : BlockMaxOrderLe G b) :
    BlockMaxDegLe G (b - 1) := by
  refine ⟨fun hb ↦ h.1 (by omega), fun S hS v hv ↦ ?_⟩
  have hcard : S.card ≤ b := h.2 S hS
  have hsub : (S.filter fun u ↦ G.Adj v u) ⊆ S.erase v := by
    intro u hu
    obtain ⟨huS, hvu⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hvu).symm, huS⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv] at hle
  omega

theorem graphThreshold_le_of_blockMaxOrderLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ} (h : BlockMaxOrderLe G b) :
    graphThreshold G ≤ if b ≤ 2 then 1 else b := by
  have hdeg : BlockMaxDegLe G (b - 1) := blockMaxDegLe_of_blockMaxOrderLe h
  have hth := graphThreshold_le_of_blockMaxDegLe G hdeg
  by_cases hb : b ≤ 2
  · have hb1 : b - 1 ≤ 1 := by omega
    simp only [hb, ↓reduceIte, hb1] at hth ⊢
    exact hth
  · have hb1 : ¬ b - 1 ≤ 1 := by omega
    simp only [hb, ↓reduceIte, hb1] at hth ⊢
    omega

/-- `CircumferenceLe G 2` means `G` is acyclic, hence `graphThreshold G = 1`. -/
theorem graphThreshold_eq_one_of_circumferenceLe_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : CircumferenceLe G 2) :
    graphThreshold G = 1 := by
  refine graphThreshold_eq_one_of_acyclic G fun u p hp ↦ ?_
  have h3 := hp.three_le_length
  have h2 := hc p hp
  omega

/-- Every graph with circumference at most `3` has maximum block order at most `3`. -/
theorem blockMaxOrderLe_three_of_circumferenceLe_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hc : CircumferenceLe G 3) :
    BlockMaxOrderLe G 3 := by
  classical
  refine ⟨fun h ↦ by omega, fun S hS ↦ ?_⟩
  by_contra hgt
  push_neg at hgt
  let H := G.induce (S : Set V)
  have hmin : ∀ v : S, 2 ≤ H.degree v := minDeg_two_of_isTwoConnected hS
  obtain ⟨u₀, p, hp⟩ := exists_isCycle_of_minDeg_two H hS.2.1.nonempty hmin
  let f : H →g G := SimpleGraph.Embedding.induce (S : Set V) |>.toHom
  have hf_inj : Function.Injective f := Subtype.val_injective
  have hplen3 : p.length = 3 := by
    have hge := hp.three_le_length
    have hle : (p.map f).length ≤ 3 := hc (p.map f) (hp.map hf_inj)
    rw [SimpleGraph.Walk.length_map] at hle
    omega
  -- `p.support.toFinset` has card `3 < S.card`, so `∃ w : S, w ∉ p.support`!
  have hex_out : ∃ w : S, w ∉ p.support := by
    by_contra hall
    push_neg at hall
    have hcard_p : p.support.toFinset.card ≤ 3 := by
      have hnd : p.support.tail.Nodup := hp.support_nodup
      have hlen_t : p.support.tail.length = 3 := by
        rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
      have hsub : p.support.toFinset ⊆ p.support.tail.toFinset := by
        intro z hz
        rw [List.mem_toFinset] at hz ⊢
        cases hpeq : p with
        | nil => exact absurd hpeq hp.ne_nil
        | @cons _ b _ _ rest =>
          rw [hpeq, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rw [SimpleGraph.Walk.support_cons, List.tail_cons]
          rcases hz with rfl | hrest
          · exact rest.end_mem_support
          · exact hrest
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, hlen_t] at hle
      exact hle
    have huniv : (Finset.univ : Finset S) ⊆ p.support.toFinset := fun z _ ↦ List.mem_toFinset.mpr (hall z)
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ] at hle
    have hcardS : Fintype.card S = S.card := by simp
    omega
  -- By connectedness of `H`, find an edge `H.Adj x y` with `x ∈ p.support` and `y ∉ p.support`!
  obtain ⟨w₀, hw₀⟩ := hex_out
  obtain ⟨W⟩ := hS.2.1 u₀ w₀
  have hex_edge : ∀ {a b : S} (q : H.Walk a b), a ∈ p.support → b ∉ p.support →
      ∃ x y : S, x ∈ p.support ∧ y ∉ p.support ∧ H.Adj x y := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons s t _ hst rest ih =>
      intro hs hb
      by_cases ht : t ∈ p.support
      · exact ih ht hb
      · exact ⟨s, t, hs, ht, hst⟩
  obtain ⟨x, y, hxp, hyp, hxy⟩ := hex_edge W p.start_mem_support hw₀
  let p' : H.Walk x x := p.rotate hxp
  have hp' : p'.IsCycle := hp.rotate hxp
  have hp'len3 : p'.length = 3 := by
    have hge := hp'.three_le_length
    have hle : (p'.map f).length ≤ 3 := hc (p'.map f) (hp'.map hf_inj)
    rw [SimpleGraph.Walk.length_map] at hle
    omega
  have hyp' : y ∉ p'.support := by
    intro hy'
    have hperm := (SimpleGraph.Walk.support_rotate p hxp).perm
    rw [p'.support_eq_cons, List.mem_cons] at hy'
    rcases hy' with rfl | hyt
    · exact hyp hxp
    · exact hyp (List.mem_of_mem_tail (hperm.mem_iff.mp hyt))
  obtain ⟨z, hz, hzx, Q, hQpath, hQlen, hQhit⟩ := exists_detour_path hS p' hp' hxy hyp'
  obtain ⟨_, _, _, _, hlen_sum, _, _⟩ := isCycle_split_arcs p' hp' hz hzx
  obtain ⟨hq₁, hq₂, _, _, hq₁len, hq₂len⟩ :=
    cycles_of_detour p' hp' hxy hz hzx Q hQpath hQlen hQhit
  -- Either `q₁` or `q₂` has length `≥ 4`, contradicting `CircumferenceLe G 3`!
  have h1 : (SimpleGraph.Walk.cons hxy (Q.append (p'.dropUntil z hz)) |>.map f).length ≤ 3 :=
    hc _ (hq₁.map hf_inj)
  have h2 : (SimpleGraph.Walk.cons hxy (Q.append (p'.takeUntil z hz).reverse) |>.map f).length ≤ 3 :=
    hc _ (hq₂.map hf_inj)
  rw [SimpleGraph.Walk.length_map] at h1 h2
  omega

/-- **Circumference-`≤ 3` Upper Bound:** Every finite simple graph with circumference at most `3`
satisfies `GraphBound G 3` and `graphThreshold G ≤ 3` (with no cap on `Δ(G)` or `|V(G)|`). -/
theorem graphThreshold_le_three_of_circumferenceLe_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : CircumferenceLe G 3) :
    graphThreshold G ≤ 3 := by
  have h := graphThreshold_le_of_blockMaxOrderLe G (blockMaxOrderLe_three_of_circumferenceLe_three hc)
  simpa using h
end CyclesAndCacti
/-! ### Section 5: Exact Sharpness and Circumference Phase Transition via `TwoDeg.G` -/

section Sharpness

/-- Every `2`-connected induced subgraph of `TwoDeg.G k withExtra` (`k ≥ 2`) lies either inside
the `3`-cycle `{core 0, core 1, core 2}` or inside the core `{root, center, spine _}` of a single
blocker gadget `(c, g)`. -/
private lemma twoDeg_block_structure {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool)
    (S : Finset (TwoDeg.V k withExtra))
    (hS : IsTwoConnected ((TwoDeg.G k withExtra).induce (S : Set _))) :
    (∀ v ∈ S, ∃ c : Fin 3, v = Sum.inl (.core c)) ∨
    ∃ (c : Fin 3) (g : Fin (2 * (k - 1))),
      ∀ v ∈ S, v = Sum.inl (.gad c g .root) ∨ v = Sum.inl (.gad c g .center) ∨
        ∃ i : Fin (k - 1), v = Sum.inl (.gad c g (.spine i)) := by
  classical
  let G := TwoDeg.G k withExtra
  have hdeg2 : ∀ v ∈ S, 2 ≤ (S.filter fun u ↦ G.Adj v u).card := by
    intro v hv
    have h1 := minDeg_two_of_isTwoConnected hS ⟨v, hv⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    have hbij : ((G.induce (S : Set _)).neighborFinset ⟨v, hv⟩).card =
        (S.filter fun u ↦ G.Adj v u).card := by
      refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
      · intro w hw
        have hadj : (G.induce (S : Set _)).Adj ⟨v, hv⟩ w :=
          (SimpleGraph.mem_neighborFinset (G.induce (S : Set _)) ⟨v, hv⟩ w).mp hw
        exact Finset.mem_filter.mpr ⟨w.2, hadj⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro u hu
        obtain ⟨huS, hvu⟩ := Finset.mem_filter.mp hu
        exact ⟨⟨u, huS⟩, (SimpleGraph.mem_neighborFinset (G.induce (S : Set _)) ⟨v, hv⟩ ⟨u, huS⟩).mpr hvu, rfl⟩
    exact hbij ▸ h1
  -- Helper: a vertex with at most 1 neighbor in `S` cannot belong to `S`.
  have hnot_deg1 : ∀ (v : TwoDeg.V k withExtra) (w : TwoDeg.V k withExtra),
      (∀ u ∈ S, G.Adj v u → u = w) → v ∉ S := by
    intro v w huniq hvS
    have hsub : (S.filter fun u ↦ G.Adj v u) ⊆ {w} := by
      intro u hu
      obtain ⟨huS, hvu⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_singleton.mpr (huniq u huS hvu)
    have h1 := hdeg2 v hvS
    have h2 := Finset.card_le_card hsub
    simp at h2; omega
  -- Exclude `extra`, `sleaf`, and `rleaf` from `S`.
  have hno_extra : ∀ e, (Sum.inr e : TwoDeg.V k withExtra) ∉ S := by
    intro e
    refine hnot_deg1 (Sum.inr e) (Sum.inl (.gad 0 ⟨0, by omega⟩ (.rleaf ⟨0, by omega⟩))) ?_
    intro u _ hadj
    cases u with
    | inr _ => exact False.elim hadj
    | inl x =>
      cases x with
      | core _ => exact False.elim hadj
      | gad c g w =>
        cases w with
        | rleaf j =>
          rcases hadj with ⟨hc, hg, hj⟩
          congr 1; congr 1
          · exact Fin.ext hc
          · exact Fin.ext hg
          · congr 1; exact Fin.ext hj
        | _ => exact False.elim hadj
  have hno_sleaf : ∀ c g i j, (Sum.inl (.gad c g (.sleaf i j)) : TwoDeg.V k withExtra) ∉ S := by
    intro c g i j
    refine hnot_deg1 _ (Sum.inl (.gad c g (.spine i))) ?_
    intro u _ hadj
    cases u with
    | inr _ => exact False.elim hadj
    | inl x =>
      cases x with
      | core _ => cases hadj.2
      | gad c' g' w =>
        rcases hadj with ⟨rfl, rfl, hgad⟩
        cases w <;> simp [TwoDeg.gadAdj] at hgad
        subst hgad; rfl
  have hno_rleaf : ∀ c g j, (Sum.inl (.gad c g (.rleaf j)) : TwoDeg.V k withExtra) ∉ S := by
    intro c g j
    refine hnot_deg1 _ (Sum.inl (.gad c g .root)) ?_
    intro u huS hadj
    cases u with
    | inr e => exact absurd huS (hno_extra e)
    | inl x =>
      cases x with
      | core _ => cases hadj.2
      | gad c' g' w =>
        rcases hadj with ⟨rfl, rfl, hgad⟩
        cases w <;> simp [TwoDeg.gadAdj] at hgad
        rfl
  -- Define predicate `inBody c g v` for `{center, spine i}` of gadget `(c, g)`,
  -- and `inGad c g v` for `{root, center, spine i}` of gadget `(c, g)`.
  let inBody (c : Fin 3) (g : Fin (2 * (k - 1))) : TwoDeg.V k withExtra → Prop
    | Sum.inl (.gad c' g' .center) => c' = c ∧ g' = g
    | Sum.inl (.gad c' g' (.spine _)) => c' = c ∧ g' = g
    | _ => False
  let inGad (c : Fin 3) (g : Fin (2 * (k - 1))) (v : TwoDeg.V k withExtra) : Prop :=
    v = Sum.inl (.gad c g .root) ∨ inBody c g v
  -- No edge connects `inBody c g` to any vertex outside `inGad c g` (inside `S`, where `sleaf` is absent).
  have hbody_sep : ∀ c g (x y : TwoDeg.V k withExtra),
      x ∈ S → y ∈ S → G.Adj x y → inBody c g x → inGad c g y := by
    intro c g x y _ hyS hxy hxB
    cases x with
    | inr _ => exact False.elim hxB
    | inl x' =>
      cases x' with
      | core _ => exact False.elim hxB
      | gad cx gx wx =>
        cases wx with
        | root => exact False.elim hxB
        | rleaf _ => exact False.elim hxB
        | sleaf _ _ => exact False.elim hxB
        | center =>
          rcases hxB with ⟨rfl, rfl⟩
          cases y with
          | inr _ => exact False.elim hxy
          | inl y' =>
            cases y' with
            | core _ => cases hxy.2
            | gad cy gy wy =>
              rcases hxy with ⟨rfl, rfl, hgad⟩
              cases wy <;> simp [TwoDeg.gadAdj] at hgad
              · left; rfl
              · right; exact ⟨rfl, rfl⟩
        | spine i =>
          rcases hxB with ⟨rfl, rfl⟩
          cases y with
          | inr _ => exact False.elim hxy
          | inl y' =>
            cases y' with
            | core _ => cases hxy.2
            | gad cy gy wy =>
              rcases hxy with ⟨rfl, rfl, hgad⟩
              cases wy <;> simp [TwoDeg.gadAdj] at hgad
              · left; rfl
              · right; exact ⟨rfl, rfl⟩
              · exact absurd hyS (hno_sleaf _ _ _ _)
  -- Therefore, if `S` meets `inGad c g`, then `S ⊆ inGad c g`!
  have hgad_all : ∀ c g, (∃ v ∈ S, inGad c g v) → ∀ v ∈ S, inGad c g v := by
    intro c g ⟨v₀, hv₀S, hv₀G⟩
    by_contra hnot
    push_neg at hnot
    obtain ⟨w, hwS, hw_out⟩ := hnot
    -- First show `S` cannot contain any `u ∈ S` with `inBody c g u`!
    have hno_body : ∀ u ∈ S, ¬ inBody c g u := by
      intro u huS huB
      -- Any walk in `G[S]` from `u` to `w` must visit `root`!
      have hmust_root : ∀ {a b : S} (q : (G.induce (S : Set _)).Walk a b),
          inBody c g a.1 → ¬ inGad c g b.1 →
          (∃ z ∈ q.support, z.1 = Sum.inl (.gad c g .root)) := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact absurd (Or.inr ha) hb
        | @cons x y z hxy rest ih =>
          intro hxB hz_out
          have hyG : inGad c g y.1 := hbody_sep c g x.1 y.1 x.2 y.2 hxy hxB
          rcases hyG with hyR | hyB
          · exact ⟨y, by simp, hyR⟩
          · obtain ⟨t, ht, htR⟩ := ih hyB hz_out
            exact ⟨t, by simp [ht], htR⟩
      by_cases hrootS : (Sum.inl (.gad c g .root) : TwoDeg.V k withExtra) ∈ S
      · have hu_ne : (⟨u, huS⟩ : S) ≠ ⟨Sum.inl (.gad c g .root), hrootS⟩ := by
          intro h; have h1 : u = Sum.inl (.gad c g .root) := congr_arg Subtype.val h
          rw [h1] at huB; exact huB
        have hw_ne : (⟨w, hwS⟩ : S) ≠ ⟨Sum.inl (.gad c g .root), hrootS⟩ := by
          intro h; have h1 : w = Sum.inl (.gad c g .root) := congr_arg Subtype.val h
          exact hw_out (Or.inl h1)
        obtain ⟨q⟩ := hS.2.2 ⟨Sum.inl (.gad c g .root), hrootS⟩
          ⟨⟨u, huS⟩, hu_ne⟩ ⟨⟨w, hwS⟩, hw_ne⟩
        let f : ((G.induce (S : Set _)).induce {x : S | x ≠ ⟨Sum.inl (.gad c g .root), hrootS⟩}) →g
            (G.induce (S : Set _)) :=
          { toFun := Subtype.val, map_rel' := id }
        obtain ⟨z, hz, hzR⟩ := hmust_root (q.map f) huB hw_out
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨t, _, rfl⟩ := hz
        exact t.2 (Subtype.ext hzR)
      · obtain ⟨q⟩ := hS.2.1 ⟨u, huS⟩ ⟨w, hwS⟩
        obtain ⟨z, _, hzR⟩ := hmust_root q huB hw_out
        exact hrootS (hzR ▸ z.2)
    -- Thus `v₀` MUST be `root`, and `root` has at most 1 neighbor (`core c`) in `S` — contradiction!
    have hv₀_root : v₀ = Sum.inl (.gad c g .root) := by
      rcases hv₀G with h | h
      · exact h
      · exact absurd h (hno_body v₀ hv₀S)
    subst hv₀_root
    refine hnot_deg1 (Sum.inl (.gad c g .root)) (Sum.inl (.core c)) ?_ hv₀S
    intro u huS hadj
    cases u with
    | inr e => exact absurd huS (hno_extra e)
    | inl u' =>
      cases u' with
      | core c' =>
        rcases hadj with ⟨rfl, _⟩; rfl
      | gad c' g' wu =>
        rcases hadj with ⟨rfl, rfl, hgad⟩
        cases wu with
        | root => simp [TwoDeg.gadAdj] at hgad
        | center => exact absurd ⟨rfl, rfl⟩ (hno_body _ huS)
        | spine i => exact absurd ⟨rfl, rfl⟩ (hno_body _ huS)
        | rleaf j => exact absurd huS (hno_rleaf _ _ _)
        | sleaf i j => exact absurd huS (hno_sleaf _ _ _ _)
  -- Finish: either some `v ∈ S` lies in some `inGad c g`, or every `v ∈ S` is a `core` vertex!
  by_cases hex : ∃ (c : Fin 3) (g : Fin (2 * (k - 1))), ∃ v ∈ S, inGad c g v
  · obtain ⟨c, g, hv⟩ := hex
    right
    refine ⟨c, g, fun v hvS ↦ ?_⟩
    rcases hgad_all c g hv v hvS with hR | hB
    · left; exact hR
    · cases v with
      | inr _ => exact False.elim hB
      | inl x =>
        cases x with
        | core _ => exact False.elim hB
        | gad c' g' w =>
          cases w with
          | center => rcases hB with ⟨rfl, rfl⟩; right; left; rfl
          | spine i => rcases hB with ⟨rfl, rfl⟩; right; right; exact ⟨i, rfl⟩
          | root => exact False.elim hB
          | rleaf _ => exact False.elim hB
          | sleaf _ _ => exact False.elim hB
  · left
    intro v hvS
    cases v with
    | inr e => exact absurd hvS (hno_extra e)
    | inl x =>
      cases x with
      | core c => exact ⟨c, rfl⟩
      | gad c g w =>
        cases w with
        | root => exact absurd ⟨c, g, _, hvS, Or.inl rfl⟩ hex
        | center => exact absurd ⟨c, g, _, hvS, Or.inr ⟨rfl, rfl⟩⟩ hex
        | spine i => exact absurd ⟨c, g, _, hvS, Or.inr ⟨rfl, rfl⟩⟩ hex
        | rleaf j => exact absurd hvS (hno_rleaf c g j)
        | sleaf i j => exact absurd hvS (hno_sleaf c g i j)

/-- `TwoDeg.G k withExtra` (`k ≥ 2`) has maximum block order at most `k + 1`. -/
theorem twoDeg_blockMaxOrderLe {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) :
    BlockMaxOrderLe (TwoDeg.G k withExtra) (k + 1) := by
  classical
  refine ⟨fun h ↦ by omega, fun S hS ↦ ?_⟩
  rcases twoDeg_block_structure hk withExtra S hS with hcore | ⟨c, g, hgad⟩
  · have hsub : S ⊆ Finset.univ.image (fun c : Fin 3 ↦ (Sum.inl (.core c) : TwoDeg.V k withExtra)) := by
      intro v hv
      obtain ⟨c, rfl⟩ := hcore v hv
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
    have hle := Finset.card_le_card hsub
    have himg := Finset.card_image_le (f := fun c : Fin 3 ↦ (Sum.inl (.core c) : TwoDeg.V k withExtra))
      (s := Finset.univ)
    simp at himg; omega
  · let T : Finset (TwoDeg.V k withExtra) :=
      {Sum.inl (.gad c g .root), Sum.inl (.gad c g .center)} ∪
        Finset.univ.image (fun i : Fin (k - 1) ↦ (Sum.inl (.gad c g (.spine i)) : TwoDeg.V k withExtra))
    have hsub : S ⊆ T := by
      intro v hv
      rcases hgad v hv with rfl | rfl | ⟨i, rfl⟩
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hle := Finset.card_le_card hsub
    have hu := Finset.card_union_le
      ({Sum.inl (.gad c g .root), Sum.inl (.gad c g .center)} : Finset (TwoDeg.V k withExtra))
      (Finset.univ.image (fun i : Fin (k - 1) ↦ (Sum.inl (.gad c g (.spine i)) : TwoDeg.V k withExtra)))
    have hpair : ({Sum.inl (.gad c g .root), Sum.inl (.gad c g .center)} : Finset (TwoDeg.V k withExtra)).card ≤ 2 :=
      Finset.card_le_two
    have himg : (Finset.univ.image (fun i : Fin (k - 1) ↦
        (Sum.inl (.gad c g (.spine i)) : TwoDeg.V k withExtra))).card ≤ k - 1 := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin (k - 1))))
        (f := fun i ↦ (Sum.inl (.gad c g (.spine i)) : TwoDeg.V k withExtra))
    dsimp only [T] at hle
    omega

/-- `TwoDeg.G k withExtra` (`k ≥ 2`) has maximum block degree at most `k`. -/
theorem twoDeg_blockMaxDegLe {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) :
    BlockMaxDegLe (TwoDeg.G k withExtra) k := by
  simpa using blockMaxDegLe_of_blockMaxOrderLe (twoDeg_blockMaxOrderLe hk withExtra)

/-- `TwoDeg.G 2 withExtra` is a cactus graph. -/
theorem twoDeg_isCactus_two (withExtra : Bool) :
    IsCactus (TwoDeg.G 2 withExtra) :=
  (isCactus_iff_blockMaxDegLe_two (TwoDeg.G 2 withExtra)).mpr (twoDeg_blockMaxDegLe (by omega) withExtra)

/-- `TwoDeg.G k withExtra` has circumference `≤ 3` when `k = 2` and circumference `≤ 4` for all `k ≥ 2`. -/
theorem twoDeg_circumferenceLe {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) :
    CircumferenceLe (TwoDeg.G k withExtra) (if k = 2 then 3 else 4) := by
  classical
  intro u p hp
  let S : Finset (TwoDeg.V k withExtra) := p.support.toFinset
  have hcard_eq_len : p.length ≤ S.card := by
    have hnd : p.support.tail.Nodup := hp.support_nodup
    have hlen_t : p.support.tail.length = p.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have hsub : p.support.tail.toFinset ⊆ S := by
      intro x hx; rw [List.mem_toFinset] at hx ⊢; exact List.mem_of_mem_tail hx
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, hlen_t] at hle
    exact hle
  obtain ⟨hS2c, _⟩ := isTwoConnected_of_isCycle p hp
  rcases twoDeg_block_structure hk withExtra S hS2c with hcore | ⟨c, g, hgad⟩
  · -- Cycle inside `{core 0, 1, 2}` has `S.card ≤ 3`.
    have hsub : S ⊆ Finset.univ.image (fun c : Fin 3 ↦ (Sum.inl (.core c) : TwoDeg.V k withExtra)) := by
      intro v hv
      obtain ⟨c, rfl⟩ := hcore v hv
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
    have hle := Finset.card_le_card hsub
    have himg : (Finset.univ.image (fun c : Fin 3 ↦ (Sum.inl (.core c) : TwoDeg.V k withExtra))).card ≤ 3 := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
        (f := fun c ↦ (Sum.inl (.core c) : TwoDeg.V k withExtra))
    split_ifs <;> omega
  · -- Cycle inside `{root, center, spine i}` of gadget `(c, g)`.
    by_cases hk2 : k = 2
    · subst hk2
      simp only [↓reduceIte]
      have hord := (twoDeg_blockMaxOrderLe (by omega) withExtra).2 S hS2c
      omega
    · simp only [hk2, ↓reduceIte]
      -- No two adjacent vertices of `p` are both `spine`, so in the cyclic sequence `p.support.tail`
      -- every `spine` vertex is followed by a `{root, center}` vertex!
      -- Even simpler: map each `spine` edge/step: in `p.edges`, EVERY edge has at least one endpoint
      -- in `{root, center}`! Count incidences with `{root, center}`: each of `root` and `center`
      -- lies in at most 2 edges of `p` (`isCycle_incident_edges`), so `p.edges.length ≤ 2 + 2 = 4`!!
      have hrc_hit : ∀ e ∈ p.edges,
          (Sum.inl (.gad c g .root) : TwoDeg.V k withExtra) ∈ e ∨
          (Sum.inl (.gad c g .center) : TwoDeg.V k withExtra) ∈ e := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have haS : a ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.fst_mem_support_of_mem_edges p he)
          have hbS : b ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.snd_mem_support_of_mem_edges p he)
          have hab : (TwoDeg.G k withExtra).Adj a b := SimpleGraph.Walk.adj_of_mem_edges p he
          rcases hgad a haS with rfl | rfl | ⟨ia, rfl⟩
          · left; exact Sym2.mem_mk_left _ _
          · right; exact Sym2.mem_mk_left _ _
          · rcases hgad b hbS with rfl | rfl | ⟨ib, rfl⟩
            · left; exact Sym2.mem_mk_right _ _
            · right; exact Sym2.mem_mk_right _ _
            · simp [TwoDeg.G, TwoDeg.adj, TwoDeg.coreAdj, TwoDeg.gadAdj] at hab
      -- Count edges of `p` incident to any fixed vertex `v`: at most `2`!
      have hinc_le_two : ∀ v : TwoDeg.V k withExtra,
          (p.edges.toFinset.filter fun e ↦ v ∈ e).card ≤ 2 := by
        intro v
        by_cases hvp : v ∈ p.support
        · obtain ⟨w₁, w₂, _, _, _, _, _, _, _, hinc⟩ := isCycle_incident_edges p hp hvp
          have hsub : (p.edges.toFinset.filter fun e ↦ v ∈ e) ⊆ {s(v, w₁), s(v, w₂)} := by
            intro e he
            obtain ⟨hep, hve⟩ := Finset.mem_filter.mp he
            rw [List.mem_toFinset] at hep
            obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
            rcases hinc w hep with rfl | rfl <;> simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        · have hempty : (p.edges.toFinset.filter fun e ↦ v ∈ e) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hep hve
            rw [List.mem_toFinset] at hep
            obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
            exact hvp (SimpleGraph.Walk.fst_mem_support_of_mem_edges p hep)
          rw [hempty]; simp
      have hcover : p.edges.toFinset ⊆
          (p.edges.toFinset.filter fun e ↦ (Sum.inl (.gad c g .root) : TwoDeg.V k withExtra) ∈ e) ∪
          (p.edges.toFinset.filter fun e ↦ (Sum.inl (.gad c g .center) : TwoDeg.V k withExtra) ∈ e) := by
        intro e he
        have hep : e ∈ p.edges := List.mem_toFinset.mp he
        rcases hrc_hit e hep with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h2⟩)
      have hcard_e : p.edges.toFinset.card = p.length := by
        rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges]
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le
        (p.edges.toFinset.filter fun e ↦ (Sum.inl (.gad c g .root) : TwoDeg.V k withExtra) ∈ e)
        (p.edges.toFinset.filter fun e ↦ (Sum.inl (.gad c g .center) : TwoDeg.V k withExtra) ∈ e)
      have h3 := hinc_le_two (Sum.inl (.gad c g .root))
      have h4 := hinc_le_two (Sum.inl (.gad c g .center))
      omega

end Sharpness
/-! ### Section 6: Complete Exact Extremal & Phase-Transition Top-Level Theorems (Theorem 47) -/

/-- **Theorem 47a (exact block-degree sharpness, all `d : ℕ`).**
For every `d : ℕ`, there exists a finite connected graph `G` with `BlockMaxDegLe G d` attaining
the exact upper bound `graphThreshold G = if d ≤ 1 then 1 else d + 1`. -/
theorem exists_blockMaxDegLe_graphThreshold_eq (d : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧ BlockMaxDegLe G d ∧
      graphThreshold G = if d ≤ 1 then 1 else d + 1 := by
  by_cases hd : d ≤ 1
  · refine ⟨Fin 1, inferInstance, inferInstance, (⊥ : SimpleGraph (Fin 1)), inferInstance,
      ⟨fun a b ↦ by fin_cases a; fin_cases b; exact SimpleGraph.Reachable.refl _⟩,
      ⟨fun _ _ _ h ↦ h, fun S hS ↦ by
        have h1 : 3 ≤ Fintype.card ↥(S : Set (Fin 1)) := hS.1
        have h2 : Fintype.card ↥(S : Set (Fin 1)) = S.card := by simp
        have h3 : S.card ≤ 1 := by simpa using Finset.card_le_univ S
        omega⟩, ?_⟩
    simp only [hd, ↓reduceIte]
    exact graphThreshold_eq_one_of_acyclic (⊥ : SimpleGraph (Fin 1)) SimpleGraph.isAcyclic_bot
  · have hd2 : 2 ≤ d := by omega
    refine ⟨TwoDeg.V d false, inferInstance, inferInstance, TwoDeg.G d false, inferInstance,
      TwoDeg.connected d hd2 false, twoDeg_blockMaxDegLe hd2 false, ?_⟩
    simp only [hd, ↓reduceIte]
    exact TwoDeg.graphThreshold_G hd2 false

/-- **Theorem 47b (exact cactus threshold maximum `= 3`).**
There exists a finite connected cactus graph (`TwoDeg.G 2 false`, on `33` vertices) whose exact
stability threshold is `graphThreshold G = 3`, matching `graphThreshold_le_three_of_isCactus`. -/
theorem exists_cactus_graphThreshold_eq_three :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Fintype.card α = 33 ∧ G.Connected ∧ IsCactus G ∧ graphThreshold G = 3 :=
  ⟨TwoDeg.V 2 false, inferInstance, inferInstance, TwoDeg.G 2 false, inferInstance,
    by rw [TwoDeg.card_V 2 (by omega) false]; norm_num,
    TwoDeg.connected 2 (by omega) false,
    twoDeg_isCactus_two false,
    TwoDeg.graphThreshold_G (by omega) false⟩

/-- **Theorem 47c (exact block-order sharpness, all `b : ℕ`).**
For every `b : ℕ`, there exists a finite connected graph `G` with `BlockMaxOrderLe G b` attaining
the exact upper bound `graphThreshold G = if b ≤ 2 then 1 else b`. -/
theorem exists_blockMaxOrderLe_graphThreshold_eq (b : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧ BlockMaxOrderLe G b ∧
      graphThreshold G = if b ≤ 2 then 1 else b := by
  by_cases hb : b ≤ 2
  · refine ⟨Fin 1, inferInstance, inferInstance, (⊥ : SimpleGraph (Fin 1)), inferInstance,
      ⟨fun a b ↦ by fin_cases a; fin_cases b; exact SimpleGraph.Reachable.refl _⟩,
      ⟨fun _ _ _ h ↦ h, fun S hS ↦ by
        have h1 : 3 ≤ Fintype.card ↥(S : Set (Fin 1)) := hS.1
        have h2 : Fintype.card ↥(S : Set (Fin 1)) = S.card := by simp
        have h3 : S.card ≤ 1 := by simpa using Finset.card_le_univ S
        omega⟩, ?_⟩
    simp only [hb, ↓reduceIte]
    exact graphThreshold_eq_one_of_acyclic (⊥ : SimpleGraph (Fin 1)) SimpleGraph.isAcyclic_bot
  · have hb3 : 2 ≤ b - 1 := by omega
    have hsub : b - 1 + 1 = b := by omega
    refine ⟨TwoDeg.V (b - 1) false, inferInstance, inferInstance, TwoDeg.G (b - 1) false,
      inferInstance, TwoDeg.connected (b - 1) hb3 false, ?_, ?_⟩
    · rw [← hsub]; exact twoDeg_blockMaxOrderLe hb3 false
    · simp only [hb, ↓reduceIte]
      rw [TwoDeg.graphThreshold_G hb3 false, hsub]

/-- **Theorem 47d (exact circumference-`≤ 3` maximum `= 3`).**
There exists a finite connected graph with `CircumferenceLe G 3` (`33` vertices) whose exact
stability threshold is `graphThreshold G = 3`, matching
`graphThreshold_le_three_of_circumferenceLe_three`. -/
theorem exists_circumferenceLe_three_graphThreshold_eq_three :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Fintype.card α = 33 ∧ G.Connected ∧ CircumferenceLe G 3 ∧ graphThreshold G = 3 :=
  ⟨TwoDeg.V 2 false, inferInstance, inferInstance, TwoDeg.G 2 false, inferInstance,
    by rw [TwoDeg.card_V 2 (by omega) false]; norm_num,
    TwoDeg.connected 2 (by omega) false,
    by simpa using twoDeg_circumferenceLe (k := 2) (by omega) false,
    TwoDeg.graphThreshold_G (by omega) false⟩

/-- **Theorem 47e (unbounded threshold at circumference `≤ 4`).**
For every `k ≥ 1`, there exists a finite connected graph `G` with `CircumferenceLe G 4`,
maximum degree `≤ 2 * k`, and exact stability threshold `graphThreshold G = k + 1`. -/
theorem exists_circumferenceLe_four_graphThreshold_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧ (∀ v, G.degree v ≤ 2 * k) ∧ CircumferenceLe G 4 ∧
      graphThreshold G = k + 1 := by
  by_cases hk2 : 2 ≤ k
  · refine ⟨TwoDeg.V k false, inferInstance, inferInstance, TwoDeg.G k false, inferInstance,
      TwoDeg.connected k hk2 false, TwoDeg.degree_le_two_mul hk2 false, ?_,
      TwoDeg.graphThreshold_G hk2 false⟩
    intro u p hp
    have h := twoDeg_circumferenceLe hk2 false p hp
    split_ifs at h <;> omega
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨Fin 3, inferInstance, inferInstance, (⊤ : SimpleGraph (Fin 3)), inferInstance,
      ⟨fun a b ↦ by
        by_cases hab : a = b
        · subst hab; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable hab⟩,
      fun v ↦ by simp,
      fun u p hp ↦ ?_, ?_⟩
    · have hnd : p.support.tail.Nodup := hp.support_nodup
      have hlen : p.support.tail.length = p.length := by
        rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
      have hcard := List.toFinset_card_of_nodup hnd
      have hle : p.support.tail.toFinset.card ≤ 3 := by
        simpa using Finset.card_le_univ p.support.tail.toFinset
      omega
    · have hle : graphThreshold (⊤ : SimpleGraph (Fin 3)) ≤ 2 := by
        refine graphThreshold_le (by omega) fun p ↦
          exists_isKStable_of_rank_self_le _ p.rank 2 (fun _ _ h ↦ p.rank_pos _ _ h) (fun v ↦ ?_)
        have hself := p.rank_self v
        simp at hself; omega
      have hgt : 1 < graphThreshold (⊤ : SimpleGraph (Fin 3)) := by
        by_contra h
        push_neg at h
        exact not_graphBound_top_three ((graphThreshold_spec (⊤ : SimpleGraph (Fin 3))).2.of_le h)
      omega

/-- **Theorem 47f (circumference `≤ 4` attains the full degree threshold for every `Δ : ℕ`).** -/
theorem exists_circumferenceLe_four_attains_degreeThreshold (Δ : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧ (∀ v, G.degree v ≤ Δ) ∧ CircumferenceLe G 4 ∧
      graphThreshold G = degreeThreshold Δ := by
  have hdt_le : degreeThreshold Δ ≤ (Δ + 2) / 2 := by
    refine degreeThreshold_le (by omega) fun α _ G _ p hΔ ↦
      exists_isKStable_of_rank_self_le G p.rank ((Δ + 2) / 2)
        (fun _ _ h ↦ p.rank_pos _ _ h) (fun v ↦ ?_)
    have h1 := p.rank_self v
    have h2 := hΔ v
    omega
  by_cases hΔ2 : 2 ≤ Δ
  · obtain ⟨α, hfin, hdec, G, hdecAdj, hconn, hdeg, hcirc, hK⟩ :=
      exists_circumferenceLe_four_graphThreshold_eq (k := Δ / 2) (by omega)
    refine ⟨α, hfin, hdec, G, hdecAdj, hconn, fun v ↦ le_trans (hdeg v) (by omega), hcirc, ?_⟩
    have hspec := degreeThreshold_spec Δ
    have hle : graphThreshold G ≤ degreeThreshold Δ :=
      graphThreshold_le hspec.1 (fun p ↦ hspec.2 α G p (fun v ↦ le_trans (hdeg v) (by omega)))
    omega
  · refine ⟨Fin 1, inferInstance, inferInstance, (⊥ : SimpleGraph (Fin 1)), inferInstance,
      ⟨fun a b ↦ by fin_cases a; fin_cases b; exact SimpleGraph.Reachable.refl _⟩,
      fun v ↦ by simp,
      fun u p hp ↦ absurd hp (SimpleGraph.isAcyclic_bot p), ?_⟩
    have h1 : graphThreshold (⊥ : SimpleGraph (Fin 1)) = 1 :=
      graphThreshold_eq_one_of_acyclic (⊥ : SimpleGraph (Fin 1)) SimpleGraph.isAcyclic_bot
    have hge : 1 ≤ degreeThreshold Δ := (degreeThreshold_spec Δ).1
    omega
end Roommates
