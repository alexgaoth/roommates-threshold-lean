import RoommatesGraph.Defs
import RoommatesGraph.FeedbackVertexSet
import RoommatesGraph.TreedepthThreshold
import RoommatesGraph.TwoDegenerateUnbounded
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort

/-!
# Pathwidth thresholds and separation from treewidth (Theorem 58)

Establishes uniform constant bounds and the first pathwidth-vs-treewidth separation for the
approximate stability threshold `K(G)` parameterized by **pathwidth** `pw(G)` (Robertson &
Seymour 1983):

* `pw(G) ≤ 0`: `K(G) = 1` (edgeless graphs).
* `pw(G) ≤ 1`: `K(G) = 1` (acyclic / caterpillar forests).
* `pw(G) ≤ 2`: `K(G) ≤ 7` (uniformly bounded, with no maximum-degree cap!), whereas
  treewidth `tw(G) = 2` is already unbounded (Theorem 37). Sharp lower bound `K ≥ 2` at `K_3`.
* `pw(G) ≤ 3`: `K(G) ≤ 16` (uniformly bounded, with no maximum-degree cap!). Lower bound
  `K ≥ 3` witnessed by `fvs1Graph` (`n = 21`, `pw ≤ 3`, `K = 3`).
* `pw(G) = 5`: **unbounded!** For every `k ≥ 1`, there exists a connected graph `G` with
  `pw(G) ≤ 5`, `Δ(G) ≤ 2 * k`, and `K(G) = k + 1` (and for `k ≥ 2`, also an even-order
  witness), via `TwoDeg.G k`. Moreover, `pw(G) ≤ 5` already attains `degreeThreshold Δ` for
  every `Δ ≥ 0`.

Thus the finite-to-infinite pathwidth phase transition lies strictly above `pw = 3` and at most
`pw = 5` (`p* ∈ {3, 4}`), cleanly separating pathwidth from both treewidth (`tw = 2` unbounded)
and treedepth (`td ≤ 6` bounded vs `td = 7` unbounded, Theorem 57).
-/

namespace Roommates

section PathwidthDefs

/-- A path decomposition of a simple graph `G` of width at most `p`: a finite sequence of bags
`bag 0, ..., bag (numBags - 1) ⊆ V(G)` of cardinality at most `p + 1`, covering every vertex and
every edge, such that every vertex appears in a contiguous interval of bags. -/
structure PathDecomp {α : Type*} (G : SimpleGraph α) (p : ℕ) where
  numBags : ℕ
  bag : Fin numBags → Finset α
  bag_card : ∀ t, (bag t).card ≤ p + 1
  cover_vertex : ∀ v : α, ∃ t, v ∈ bag t
  cover_edge : ∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  contiguous : ∀ v t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ → v ∈ bag t₁ → v ∈ bag t₃ → v ∈ bag t₂

/-- A simple graph `G` has pathwidth at most `p` (`pw(G) ≤ p`) if it admits a path decomposition
of width at most `p`. -/
def PathwidthLe {α : Type*} (G : SimpleGraph α) (p : ℕ) : Prop :=
  Nonempty (PathDecomp G p)

theorem PathwidthLe.mono {α : Type*} {G : SimpleGraph α} {p p' : ℕ}
    (h : PathwidthLe G p) (hpp' : p ≤ p') : PathwidthLe G p' := by
  obtain ⟨D⟩ := h
  exact ⟨{
    numBags := D.numBags
    bag := D.bag
    bag_card := fun t ↦ le_trans (D.bag_card t) (Nat.add_le_add_right hpp' 1)
    cover_vertex := D.cover_vertex
    cover_edge := D.cover_edge
    contiguous := D.contiguous
  }⟩

theorem PathwidthLe.of_le {α : Type*} {G H : SimpleGraph α} {p : ℕ}
    (hGH : G ≤ H) (hH : PathwidthLe H p) : PathwidthLe G p := by
  obtain ⟨D⟩ := hH
  exact ⟨{
    numBags := D.numBags
    bag := D.bag
    bag_card := D.bag_card
    cover_vertex := D.cover_vertex
    cover_edge := fun u v huv ↦ D.cover_edge u v (hGH huv)
    contiguous := D.contiguous
  }⟩

/-- Construct a `PathDecomp G p` from an explicit interval assignment `v ↦ [L v, R v] ⊆ [0, N)`. -/
def PathDecomp.ofIntervals {α : Type*} [Fintype α] {G : SimpleGraph α} {p : ℕ}
    (N : ℕ) (L R : α → ℕ)
    (hLR : ∀ v, L v ≤ R v ∧ R v < N)
    (hadj : ∀ u v, G.Adj u v → max (L u) (L v) ≤ min (R u) (R v))
    (hcard : ∀ t : Fin N, (Finset.univ.filter (fun v : α ↦ L v ≤ t.val ∧ t.val ≤ R v)).card ≤ p + 1) :
    PathDecomp G p where
  numBags := N
  bag := fun t ↦ Finset.univ.filter (fun v : α ↦ L v ≤ t.val ∧ t.val ≤ R v)
  bag_card := hcard
  cover_vertex := fun v ↦ by
    refine ⟨⟨L v, lt_of_le_of_lt (hLR v).1 (hLR v).2⟩, ?_⟩
    simp [(hLR v).1]
  cover_edge := fun u v huv ↦ by
    have hov := hadj u v huv
    have hlt : max (L u) (L v) < N := lt_of_le_of_lt hov (lt_of_le_of_lt (min_le_left _ _) (hLR u).2)
    refine ⟨⟨max (L u) (L v), hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_max_left _ _, le_trans hov (min_le_left _ _)⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_max_right _ _, le_trans hov (min_le_right _ _)⟩
  contiguous := fun v t₁ t₂ t₃ h12 h23 h1 h3 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h3 ⊢
    exact ⟨le_trans h1.1 h12, le_trans h23 h3.2⟩

theorem pathwidthLe_zero_iff {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    PathwidthLe G 0 ↔ G = ⊥ := by
  constructor
  · rintro ⟨D⟩
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    obtain ⟨t, hu, hv⟩ := D.cover_edge u v huv
    have h1 : (D.bag t).card ≤ 1 := D.bag_card t
    exact G.ne_of_adj huv (Finset.card_le_one.mp h1 u hu v hv)
  · rintro rfl
    let e := Fintype.equivFin α
    exact ⟨PathDecomp.ofIntervals (Fintype.card α) (fun v ↦ (e v).val) (fun v ↦ (e v).val)
      (fun v ↦ ⟨le_rfl, (e v).isLt⟩)
      (fun _ _ h ↦ False.elim h)
      (fun t ↦ by
        have hsub : Finset.univ.filter (fun v : α ↦ (e v).val ≤ t.val ∧ t.val ≤ (e v).val) ⊆
            {e.symm t} := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hv ⊢
          have heq : e v = t := Fin.ext (by omega)
          simpa [heq] using (e.symm_apply_apply v).symm
        exact le_trans (Finset.card_le_card hsub) (by simp))⟩

theorem pathwidthLe_completeGraph (n : ℕ) (hn : 1 ≤ n) :
    PathwidthLe (⊤ : SimpleGraph (Fin n)) (n - 1) := by
  refine ⟨{
    numBags := 1
    bag := fun _ ↦ Finset.univ
    bag_card := fun _ ↦ by simp; omega
    cover_vertex := fun _ ↦ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    cover_edge := fun _ _ _ ↦ ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.mem_univ _⟩
    contiguous := fun _ _ _ _ _ _ _ _ ↦ Finset.mem_univ _
  }⟩

namespace PathDecomp

variable {α : Type*} {G : SimpleGraph α} {p : ℕ}

/-- The nonempty finset of bag indices containing vertex `v`. -/
def occ [DecidableEq α] (D : PathDecomp G p) (v : α) : Finset (Fin D.numBags) :=
  Finset.univ.filter (fun t ↦ v ∈ D.bag t)

lemma occ_nonempty [DecidableEq α] (D : PathDecomp G p) (v : α) : (D.occ v).Nonempty := by
  obtain ⟨t, ht⟩ := D.cover_vertex v
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩

/-- Leftmost bag index containing `v`. -/
def leftEnd [DecidableEq α] (D : PathDecomp G p) (v : α) : Fin D.numBags :=
  (D.occ v).min' (D.occ_nonempty v)

/-- Rightmost bag index containing `v`. -/
def rightEnd [DecidableEq α] (D : PathDecomp G p) (v : α) : Fin D.numBags :=
  (D.occ v).max' (D.occ_nonempty v)

lemma mem_bag_leftEnd [DecidableEq α] (D : PathDecomp G p) (v : α) :
    v ∈ D.bag (D.leftEnd v) :=
  (Finset.mem_filter.mp (Finset.min'_mem (D.occ v) (D.occ_nonempty v))).2

lemma mem_bag_rightEnd [DecidableEq α] (D : PathDecomp G p) (v : α) :
    v ∈ D.bag (D.rightEnd v) :=
  (Finset.mem_filter.mp (Finset.max'_mem (D.occ v) (D.occ_nonempty v))).2

lemma leftEnd_le_of_mem_bag [DecidableEq α] (D : PathDecomp G p) {v : α} {t : Fin D.numBags}
    (ht : v ∈ D.bag t) : D.leftEnd v ≤ t :=
  Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)

lemma le_rightEnd_of_mem_bag [DecidableEq α] (D : PathDecomp G p) {v : α} {t : Fin D.numBags}
    (ht : v ∈ D.bag t) : t ≤ D.rightEnd v :=
  Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)

lemma leftEnd_le_rightEnd [DecidableEq α] (D : PathDecomp G p) (v : α) :
    D.leftEnd v ≤ D.rightEnd v :=
  D.leftEnd_le_of_mem_bag (D.mem_bag_rightEnd v)

lemma mem_bag_iff [DecidableEq α] (D : PathDecomp G p) {v : α} {t : Fin D.numBags} :
    v ∈ D.bag t ↔ D.leftEnd v ≤ t ∧ t ≤ D.rightEnd v :=
  ⟨fun ht ↦ ⟨D.leftEnd_le_of_mem_bag ht, D.le_rightEnd_of_mem_bag ht⟩,
   fun ⟨h1, h2⟩ ↦ D.contiguous v (D.leftEnd v) t (D.rightEnd v) h1 h2
     (D.mem_bag_leftEnd v) (D.mem_bag_rightEnd v)⟩

lemma adj_leftEnd_le_rightEnd [DecidableEq α] (D : PathDecomp G p) {u v : α}
    (huv : G.Adj u v) : D.leftEnd u ≤ D.rightEnd v := by
  obtain ⟨t, hu, hv⟩ := D.cover_edge u v huv
  exact le_trans (D.leftEnd_le_of_mem_bag hu) (D.le_rightEnd_of_mem_bag hv)

lemma mem_bag_leftEnd_of_adj [DecidableEq α] (D : PathDecomp G p) {u v : α}
    (huv : G.Adj u v) (hle : D.leftEnd u ≤ D.leftEnd v) :
    u ∈ D.bag (D.leftEnd v) :=
  D.mem_bag_iff.mpr ⟨hle, D.adj_leftEnd_le_rightEnd huv.symm⟩

lemma mem_bag_rightEnd_of_adj [DecidableEq α] (D : PathDecomp G p) {u v : α}
    (huv : G.Adj u v) (hle : D.rightEnd v ≤ D.rightEnd u) :
    u ∈ D.bag (D.rightEnd v) :=
  D.mem_bag_iff.mpr ⟨D.adj_leftEnd_le_rightEnd huv, hle⟩

/-- Boundary neighborhood of `v`: all vertices other than `v` appearing in either endpoint bag
`bag (leftEnd v)` or `bag (rightEnd v)`. -/
def bnd [DecidableEq α] (D : PathDecomp G p) (v : α) : Finset α :=
  (D.bag (D.leftEnd v) ∪ D.bag (D.rightEnd v)).erase v

lemma mem_bnd_iff [DecidableEq α] (D : PathDecomp G p) {v y : α} :
    y ∈ D.bnd v ↔ y ≠ v ∧ (y ∈ D.bag (D.leftEnd v) ∨ y ∈ D.bag (D.rightEnd v)) := by
  simp [bnd]

/-- Any neighbor of `v` outside `D.bnd v` has its interval strictly inside `[leftEnd v, rightEnd v]`. -/
lemma strict_inside_of_adj_not_mem_bnd [DecidableEq α] (D : PathDecomp G p) {v y : α}
    (hvy : G.Adj v y) (hy : y ∉ D.bnd v) :
    D.leftEnd v < D.leftEnd y ∧ D.rightEnd y < D.rightEnd v := by
  have hne : y ≠ v := (G.ne_of_adj hvy).symm
  have hnotL : y ∉ D.bag (D.leftEnd v) := fun h ↦ hy (D.mem_bnd_iff.mpr ⟨hne, Or.inl h⟩)
  have hnotR : y ∉ D.bag (D.rightEnd v) := fun h ↦ hy (D.mem_bnd_iff.mpr ⟨hne, Or.inr h⟩)
  constructor
  · by_contra hle
    exact hnotL (D.mem_bag_leftEnd_of_adj hvy.symm (le_of_not_gt hle))
  · by_contra hle
    exact hnotR (D.mem_bag_rightEnd_of_adj hvy.symm (le_of_not_gt hle))

/-- Strict containment partial order on vertices induced by `D` and an arbitrary tie-breaking
enumeration `id : α ≃ Fin n`. -/
def prec [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n) (u v : α) : Prop :=
  D.leftEnd v ≤ D.leftEnd u ∧ D.rightEnd u ≤ D.rightEnd v ∧
    ((D.leftEnd u ≠ D.leftEnd v ∨ D.rightEnd u ≠ D.rightEnd v) ∨ (id u).val < (id v).val)

instance [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n) :
    DecidableRel (D.prec id) := fun u v ↦ by
  unfold prec; infer_instance

lemma prec_irrefl [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n) (u : α) :
    ¬ D.prec id u u := by
  intro ⟨_, _, h⟩
  rcases h with (h1 | h2) | h3
  · exact h1 rfl
  · exact h2 rfl
  · exact lt_irrefl _ h3

lemma prec_trans [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n) {u v w : α}
    (huv : D.prec id u v) (hvw : D.prec id v w) : D.prec id u w := by
  refine ⟨le_trans hvw.1 huv.1, le_trans huv.2.1 hvw.2.1, ?_⟩
  by_cases hL : D.leftEnd u ≠ D.leftEnd w
  · exact Or.inl (Or.inl hL)
  · by_cases hR : D.rightEnd u ≠ D.rightEnd w
    · exact Or.inl (Or.inr hR)
    · push_neg at hL hR
      have hLuv : D.leftEnd u = D.leftEnd v := le_antisymm (by rw [hL]; exact hvw.1) huv.1
      have hRuv : D.rightEnd u = D.rightEnd v := le_antisymm huv.2.1 (by rw [hR]; exact hvw.2.1)
      have hLvw : D.leftEnd v = D.leftEnd w := by rw [← hLuv, hL]
      have hRvw : D.rightEnd v = D.rightEnd w := by rw [← hRuv, hR]
      have hid1 : (id u).val < (id v).val := by
        rcases huv.2.2 with (h | h) | h
        · exact absurd hLuv h
        · exact absurd hRuv h
        · exact h
      have hid2 : (id v).val < (id w).val := by
        rcases hvw.2.2 with (h | h) | h
        · exact absurd hLvw h
        · exact absurd hRvw h
        · exact h
      exact Or.inr (lt_trans hid1 hid2)

lemma prec_asymm [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n) {u v : α}
    (huv : D.prec id u v) : ¬ D.prec id v u :=
  fun hvu ↦ D.prec_irrefl id u (D.prec_trans id huv hvu)

lemma prec_of_strict_inside [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n)
    {u v : α} (hL : D.leftEnd v < D.leftEnd u) (hR : D.rightEnd u < D.rightEnd v) :
    D.prec id u v :=
  ⟨le_of_lt hL, le_of_lt hR, Or.inl (Or.inl (ne_of_gt hL))⟩

/-- Ancestor set of `u` under `D.prec id`. -/
def anc [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n) (u : α) :
    Finset α :=
  Finset.univ.filter (fun v ↦ D.prec id u v)

lemma mem_anc_iff [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n)
    {u v : α} : v ∈ D.anc id u ↔ D.prec id u v := by
  simp [anc]

lemma not_mem_anc_self [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n)
    (u : α) : u ∉ D.anc id u := by
  simp [anc, D.prec_irrefl]

lemma anc_subset_bag_of_mem [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p)
    (id : α ≃ Fin n) {u : α} {t : Fin D.numBags} (hu : u ∈ D.bag t) :
    insert u (D.anc id u) ⊆ D.bag t := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv_anc
  · exact hu
  · have hprec := (D.mem_anc_iff id).mp hv_anc
    have ⟨h1, h2⟩ := D.mem_bag_iff.mp hu
    exact D.mem_bag_iff.mpr ⟨le_trans hprec.1 h1, le_trans h2 hprec.2.1⟩

lemma anc_card_le [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n)
    (u : α) : (D.anc id u).card ≤ p := by
  have hsub := D.anc_subset_bag_of_mem id (D.mem_bag_leftEnd u)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (D.not_mem_anc_self id u)] at hcard
  have hbag := D.bag_card (D.leftEnd u)
  omega

lemma insert_anc_subset_anc_of_prec [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p)
    (id : α ≃ Fin n) {u v : α} (huv : D.prec id u v) :
    insert v (D.anc id v) ⊆ D.anc id u := by
  intro w hw
  rw [D.mem_anc_iff id]
  rcases Finset.mem_insert.mp hw with rfl | hw_anc
  · exact huv
  · exact D.prec_trans id huv ((D.mem_anc_iff id).mp hw_anc)

lemma anc_card_lt_of_prec [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p)
    (id : α ≃ Fin n) {u v : α} (huv : D.prec id u v) :
    (D.anc id v).card < (D.anc id u).card := by
  have hsub := D.insert_anc_subset_anc_of_prec id huv
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (D.not_mem_anc_self id v)] at hcard
  omega

/-- If a set `S` of cardinality `p` not containing `y` is present in every bag containing `y`,
then every neighbor of `y` lies in `S`, so `G.degree y ≤ p`. -/
lemma neighborFinset_subset_of_full_bag [Fintype α] [DecidableEq α] [DecidableRel G.Adj]
    (D : PathDecomp G p) {y : α} {S : Finset α}
    (hyS : y ∉ S) (hScard : S.card = p)
    (hSbag : ∀ t, y ∈ D.bag t → S ⊆ D.bag t) :
    G.neighborFinset y ⊆ S := by
  intro z hz
  have hyz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).mp hz
  obtain ⟨t, hy_t, hz_t⟩ := D.cover_edge y z hyz
  have hsub : insert y S ⊆ D.bag t := Finset.insert_subset_iff.mpr ⟨hy_t, hSbag t hy_t⟩
  have heq : insert y S = D.bag t := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem hyS, hScard]
    exact D.bag_card t
  have hz_ins : z ∈ insert y S := heq.symm ▸ hz_t
  rcases Finset.mem_insert.mp hz_ins with rfl | hzS
  · exact absurd hyz (G.loopless _)
  · exact hzS

lemma degree_le_of_full_bag [Fintype α] [DecidableEq α] [DecidableRel G.Adj]
    (D : PathDecomp G p) {y : α} {S : Finset α}
    (hyS : y ∉ S) (hScard : S.card = p)
    (hSbag : ∀ t, y ∈ D.bag t → S ⊆ D.bag t) :
    G.degree y ≤ p := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact le_trans (Finset.card_le_card (D.neighborFinset_subset_of_full_bag hyS hScard hSbag))
    (le_of_eq hScard)

/-- Any vertex with `p` ancestors has all neighbors in `D.anc id y`, hence `G.degree y ≤ p`. -/
lemma degree_le_of_anc_card_eq [Fintype α] [DecidableEq α] [DecidableRel G.Adj] {n : ℕ}
    (D : PathDecomp G p) (id : α ≃ Fin n) {y : α} (h : (D.anc id y).card = p) :
    G.degree y ≤ p :=
  D.degree_le_of_full_bag (D.not_mem_anc_self id y) h fun _ hy ↦
    Finset.Subset.trans (Finset.subset_insert y _) (D.anc_subset_bag_of_mem id hy)

/-- If `w` sits at depth `p - 1`, every neighbor `z ∉ D.bnd w` has `G.degree z ≤ p` and
`G.neighborFinset z ⊆ insert w (D.anc id w)`. -/
lemma strict_inside_top_level [Fintype α] [DecidableEq α] [DecidableRel G.Adj] {n : ℕ}
    (D : PathDecomp G p) (id : α ≃ Fin n) (hp : 1 ≤ p)
    {w z : α} (hw : (D.anc id w).card = p - 1) (hwz : G.Adj w z) (hz : z ∉ D.bnd w) :
    G.neighborFinset z ⊆ insert w (D.anc id w) ∧ G.degree z ≤ p := by
  have ⟨hL, hR⟩ := D.strict_inside_of_adj_not_mem_bnd hwz hz
  have hprec : D.prec id z w := D.prec_of_strict_inside id hL hR
  have hsub_anc : insert w (D.anc id w) ⊆ D.anc id z := D.insert_anc_subset_anc_of_prec id hprec
  have hcard : (insert w (D.anc id w)).card = p := by
    rw [Finset.card_insert_of_notMem (D.not_mem_anc_self id w), hw]; omega
  have hz_not : z ∉ insert w (D.anc id w) :=
    fun hm ↦ D.not_mem_anc_self id z (hsub_anc hm)
  have hbag : ∀ s, z ∈ D.bag s → insert w (D.anc id w) ⊆ D.bag s := fun _ hz_t ↦
    Finset.Subset.trans hsub_anc
      (Finset.Subset.trans (Finset.subset_insert z _) (D.anc_subset_bag_of_mem id hz_t))
  exact ⟨D.neighborFinset_subset_of_full_bag hz_not hcard hbag,
         D.degree_le_of_full_bag hz_not hcard hbag⟩

/-- Cardinality bound on `D.bnd v`: every ancestor of `v` appears in both endpoint bags,
saving `|D.anc id v|` from `2 * p`. -/
lemma bnd_card_le [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n)
    (v : α) : (D.bnd v).card ≤ 2 * p - (D.anc id v).card := by
  let A := (D.bag (D.leftEnd v)).erase v
  let B := (D.bag (D.rightEnd v)).erase v
  have hEq : D.bnd v = A ∪ B := by
    ext x; simp [bnd, A, B, and_or_left]
  have hA : A.card ≤ p := by
    have h1 : A.card + 1 = (D.bag (D.leftEnd v)).card :=
      Finset.card_erase_add_one (D.mem_bag_leftEnd v)
    have h2 := D.bag_card (D.leftEnd v)
    omega
  have hB : B.card ≤ p := by
    have h1 : B.card + 1 = (D.bag (D.rightEnd v)).card :=
      Finset.card_erase_add_one (D.mem_bag_rightEnd v)
    have h2 := D.bag_card (D.rightEnd v)
    omega
  have hAncInter : D.anc id v ⊆ A ∩ B := by
    intro x hx
    have hne : x ≠ v := fun h ↦ D.not_mem_anc_self id v (h ▸ hx)
    have hxL : x ∈ D.bag (D.leftEnd v) :=
      D.anc_subset_bag_of_mem id (D.mem_bag_leftEnd v) (Finset.mem_insert_of_mem hx)
    have hxR : x ∈ D.bag (D.rightEnd v) :=
      D.anc_subset_bag_of_mem id (D.mem_bag_rightEnd v) (Finset.mem_insert_of_mem hx)
    exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxL⟩, Finset.mem_erase.mpr ⟨hne, hxR⟩⟩
  have hAB := Finset.card_union_add_card_inter A B
  have hI := Finset.card_le_card hAncInter
  rw [hEq]
  omega

/-- Vertices at the same ancestor depth are strictly ordered by both `leftEnd` and `rightEnd`,
and the two orders agree. -/
lemma same_level_lt_iff [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p) (id : α ≃ Fin n)
    {u v : α} (hcard : (D.anc id u).card = (D.anc id v).card) (hne : u ≠ v) :
    (D.leftEnd u < D.leftEnd v ∧ D.rightEnd u < D.rightEnd v) ∨
    (D.leftEnd v < D.leftEnd u ∧ D.rightEnd v < D.rightEnd u) := by
  have hnot_uv : ¬ D.prec id u v := fun h ↦ by
    have := D.anc_card_lt_of_prec id h; omega
  have hnot_vu : ¬ D.prec id v u := fun h ↦ by
    have := D.anc_card_lt_of_prec id h; omega
  by_cases hL : D.leftEnd u < D.leftEnd v
  · left
    refine ⟨hL, ?_⟩
    by_contra hR
    exact hnot_vu ⟨le_of_lt hL, le_of_not_gt hR, Or.inl (Or.inl (ne_of_gt hL))⟩
  · by_cases hL' : D.leftEnd v < D.leftEnd u
    · right
      refine ⟨hL', ?_⟩
      by_contra hR
      exact hnot_uv ⟨le_of_lt hL', le_of_not_gt hR, Or.inl (Or.inl (ne_of_gt hL'))⟩
    · have hLeq : D.leftEnd u = D.leftEnd v := le_antisymm (le_of_not_gt hL') (le_of_not_gt hL)
      by_cases hR : D.rightEnd u < D.rightEnd v
      · exact absurd ⟨le_of_eq hLeq.symm, le_of_lt hR, Or.inl (Or.inr (ne_of_lt hR))⟩ hnot_uv
      · by_cases hR' : D.rightEnd v < D.rightEnd u
        · exact absurd ⟨le_of_eq hLeq, le_of_lt hR', Or.inl (Or.inr (ne_of_lt hR'))⟩ hnot_vu
        · have hReq : D.rightEnd u = D.rightEnd v :=
            le_antisymm (le_of_not_gt hR') (le_of_not_gt hR)
          have hid_ne : (id u).val ≠ (id v).val := fun h ↦ hne (id.injective (Fin.ext h))
          rcases lt_or_gt_of_ne hid_ne with hlt | hgt
          · exact absurd ⟨le_of_eq hLeq.symm, le_of_eq hReq, Or.inr hlt⟩ hnot_uv
          · exact absurd ⟨le_of_eq hLeq, le_of_eq hReq.symm, Or.inr hgt⟩ hnot_vu

lemma same_level_leftEnd_inj [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p)
    (id : α ≃ Fin n) {u v : α} (hcard : (D.anc id u).card = (D.anc id v).card)
    (hL : D.leftEnd u = D.leftEnd v) : u = v := by
  by_contra hne
  rcases D.same_level_lt_iff id hcard hne with ⟨h, _⟩ | ⟨h, _⟩ <;> exact ne_of_lt h (by simp [hL])

lemma same_level_rightEnd_lt_of_leftEnd_lt [Fintype α] [DecidableEq α] {n : ℕ} (D : PathDecomp G p)
    (id : α ≃ Fin n) {u v : α} (hcard : (D.anc id u).card = (D.anc id v).card)
    (hL : D.leftEnd u < D.leftEnd v) : D.rightEnd u < D.rightEnd v := by
  have hne : u ≠ v := fun h ↦ lt_irrefl _ (h ▸ hL)
  rcases D.same_level_lt_iff id hcard hne with ⟨_, hR⟩ | ⟨hL', _⟩
  · exact hR
  · exact absurd (lt_trans hL hL') (lt_irrefl _)

/-- **Universal conflict lemma:** Suppose `A` is a `(p - 1)`-element set of vertices that stays
alive throughout `y`'s interval, and `u ∉ A` is adjacent to `y` (`y ∉ insert u A`) with
`p < G.degree y`. Then `y`'s interval cannot be contained in `u`'s interval, so `y` must appear
in either `bag (leftEnd u) \ insert u A` (with `leftEnd u ∈ [leftEnd y, rightEnd y]`) or
`bag (rightEnd u) \ insert u A` (with `rightEnd u ∈ [leftEnd y, rightEnd y]`). -/
lemma conflict_endpoint_of_high_degree [Fintype α] [DecidableEq α] [DecidableRel G.Adj]
    (D : PathDecomp G p) {A : Finset α} {u y : α}
    (hAcard : A.card = p - 1) (hp : 1 ≤ p)
    (huA : u ∉ A) (hyA : y ∉ A) (hyu : y ≠ u)
    (hAbag : ∀ t, y ∈ D.bag t → A ⊆ D.bag t)
    (hyu_adj : G.Adj y u) (hdeg : p < G.degree y) :
    (D.leftEnd y ≤ D.leftEnd u ∧ D.leftEnd u ≤ D.rightEnd y ∧
      y ∈ (D.bag (D.leftEnd u)) \ insert u A) ∨
    (D.leftEnd y ≤ D.rightEnd u ∧ D.rightEnd u ≤ D.rightEnd y ∧
      y ∈ (D.bag (D.rightEnd u)) \ insert u A) := by
  have hnot_sub : ¬ (D.leftEnd u ≤ D.leftEnd y ∧ D.rightEnd y ≤ D.rightEnd u) := by
    intro ⟨hL, hR⟩
    have hcard : (insert u A).card = p := by
      rw [Finset.card_insert_of_notMem huA, hAcard]; omega
    have hy_not : y ∉ insert u A := by
      simp [Finset.mem_insert, hyu, hyA]
    have hbag : ∀ t, y ∈ D.bag t → insert u A ⊆ D.bag t := by
      intro t hy_t
      have ⟨h1, h2⟩ := D.mem_bag_iff.mp hy_t
      exact Finset.insert_subset_iff.mpr
        ⟨D.mem_bag_iff.mpr ⟨le_trans hL h1, le_trans h2 hR⟩, hAbag t hy_t⟩
    have := D.degree_le_of_full_bag hy_not hcard hbag
    omega
  have hy_not : y ∉ insert u A := by simp [Finset.mem_insert, hyu, hyA]
  by_cases hL : D.leftEnd y ≤ D.leftEnd u
  · left
    have hR : D.leftEnd u ≤ D.rightEnd y := D.adj_leftEnd_le_rightEnd hyu_adj.symm
    exact ⟨hL, hR, Finset.mem_sdiff.mpr ⟨D.mem_bag_iff.mpr ⟨hL, hR⟩, hy_not⟩⟩
  · right
    have hLu_le : D.leftEnd u ≤ D.leftEnd y := le_of_not_ge hL
    have hRu_lt : D.rightEnd u < D.rightEnd y := by
      by_contra hge
      exact hnot_sub ⟨hLu_le, le_of_not_gt hge⟩
    have hLy_le : D.leftEnd y ≤ D.rightEnd u := D.adj_leftEnd_le_rightEnd hyu_adj
    exact ⟨hLy_le, le_of_lt hRu_lt,
      Finset.mem_sdiff.mpr ⟨D.mem_bag_iff.mpr ⟨hLy_le, le_of_lt hRu_lt⟩, hy_not⟩⟩

/-- Cardinality of `(D.bag t) \ S` is at most `1` whenever `S ⊆ D.bag t` has size `p`. -/
lemma bag_sdiff_card_le_one [DecidableEq α] (D : PathDecomp G p) {t : Fin D.numBags}
    {S : Finset α} (hS : S ⊆ D.bag t) (hcard : S.card = p) :
    ((D.bag t) \ S).card ≤ 1 := by
  have hsdiff := Finset.card_sdiff_add_card_eq_card hS
  have hbag := D.bag_card t
  omega

end PathDecomp

end PathwidthDefs

/-! ### Exact threshold for `pw(G) ≤ 1` (`K(G) = 1`) -/

section PathwidthOne

/-- Every finite graph of pathwidth at most `1` is acyclic (a caterpillar forest). -/
theorem isAcyclic_of_pathwidthLe_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hpw : PathwidthLe G 1) :
    G.IsAcyclic := by
  obtain ⟨D⟩ := hpw
  let e := Fintype.equivFin α
  let ord : α → ℕ := fun v ↦ (D.leftEnd v).val * (Fintype.card α + 1) + (e v).val
  refine isAcyclic_of_oneDegenerate (H := G) ord ?_ ?_
  · intro u v heq
    have h1 : (e u).val < Fintype.card α + 1 := Nat.lt_succ_of_lt (e u).isLt
    have h2 : (e v).val < Fintype.card α + 1 := Nat.lt_succ_of_lt (e v).isLt
    have hmod : (e u).val = (e v).val := by
      have hq : ord u % (Fintype.card α + 1) = ord v % (Fintype.card α + 1) := by rw [heq]
      simp only [ord, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hq
      exact hq
    exact e.injective (Fin.ext hmod)
  · intro v
    have hsub : Finset.univ.filter (fun u : α ↦ ord u < ord v ∧ G.Adj v u) ⊆
        (D.bag (D.leftEnd v)).erase v := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hne : u ≠ v := (G.ne_of_adj hu.2).symm
      have h1 : (e u).val < Fintype.card α + 1 := Nat.lt_succ_of_lt (e u).isLt
      have h2 : (e v).val < Fintype.card α + 1 := Nat.lt_succ_of_lt (e v).isLt
      have hL : D.leftEnd u ≤ D.leftEnd v := by
        show (D.leftEnd u).val ≤ (D.leftEnd v).val
        by_contra hgt
        have hge : (D.leftEnd v).val + 1 ≤ (D.leftEnd u).val := by omega
        have hmul : ((D.leftEnd v).val + 1) * (Fintype.card α + 1) ≤
            (D.leftEnd u).val * (Fintype.card α + 1) :=
          Nat.mul_le_mul_right _ hge
        have hlt := hu.1
        dsimp only [ord] at hlt
        nlinarith
      exact Finset.mem_erase.mpr ⟨hne, D.mem_bag_leftEnd_of_adj hu.2.symm hL⟩
    have hcard := Finset.card_le_card hsub
    have herase := Finset.card_erase_of_mem (D.mem_bag_leftEnd v)
    have hbag := D.bag_card (D.leftEnd v)
    omega

/-- **Theorem 58a (`pw(G) ≤ 1 ⇒ K(G) = 1`).** Every finite graph of pathwidth at most `1` has
stability threshold `1`. -/
theorem graphThreshold_eq_one_of_pathwidthLe_one {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hpw : PathwidthLe G 1) :
    graphThreshold G = 1 :=
  graphThreshold_eq_one_of_isAcyclic (isAcyclic_of_pathwidthLe_one G hpw)

theorem graphThreshold_eq_one_of_pathwidthLe_zero {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hpw : PathwidthLe G 0) :
    graphThreshold G = 1 :=
  graphThreshold_eq_one_of_pathwidthLe_one G (hpw.mono (by omega))

end PathwidthOne

/-! ### Reusable matching construction and `pw(G) ≤ 2 ⇒ K(G) ≤ 7` -/

section MatchingOfPick

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Build a `Matching α` from a partial map `pick : α → Option α` whose domain and codomain are
disjoint and whose `some` values are injective. -/
noncomputable def matchingOfPick (pick : α → Option α)
    (hdisj : ∀ x y, pick x = some y → pick y = none)
    (hinj : ∀ x₁ x₂ y, pick x₁ = some y → pick x₂ = some y → x₁ = x₂) : Matching α := by
  classical
  refine matchingOfInvol (fun v ↦
    match pick v with
    | some y => y
    | none => if h : ∃ x, pick x = some v then Classical.choose h else v) ?_
  intro v
  cases hv : pick v with
  | some y =>
    have hy : pick y = none := hdisj v y hv
    have hex : ∃ x, pick x = some y := ⟨v, hv⟩
    simp only [hv, hy, dif_pos hex]
    exact hinj (Classical.choose hex) v y (Classical.choose_spec hex) hv
  | none =>
    by_cases hex : ∃ x, pick x = some v
    · simp only [hv, dif_pos hex]
      rw [Classical.choose_spec hex]
    · simp only [hv, dif_neg hex]

lemma matchingOfPick_val_of_some (pick : α → Option α)
    (hdisj : ∀ x y, pick x = some y → pick y = none)
    (hinj : ∀ x₁ x₂ y, pick x₁ = some y → pick x₂ = some y → x₁ = x₂)
    {x y : α} (h : pick x = some y) :
    (matchingOfPick pick hdisj hinj).val x = y ∧
    (matchingOfPick pick hdisj hinj).val y = x := by
  classical
  have hx : (matchingOfPick pick hdisj hinj).val x = y := by
    simp [matchingOfPick, matchingOfInvol, h]
  have hy : (matchingOfPick pick hdisj hinj).val y = x := by
    have h1 := (matchingOfPick pick hdisj hinj).2 x
    rw [hx] at h1
    exact h1
  exact ⟨hx, hy⟩

lemma matchingOfPick_isAcceptable (G : SimpleGraph α) (pick : α → Option α)
    (hdisj : ∀ x y, pick x = some y → pick y = none)
    (hinj : ∀ x₁ x₂ y, pick x₁ = some y → pick x₂ = some y → x₁ = x₂)
    (hadj : ∀ x y, pick x = some y → G.Adj x y) :
    IsAcceptable G (matchingOfPick pick hdisj hinj) := by
  classical
  intro v
  cases hv : pick v with
  | some y =>
    right
    rw [(matchingOfPick_val_of_some pick hdisj hinj hv).1]
    exact hadj v y hv
  | none =>
    by_cases hex : ∃ x, pick x = some v
    · right
      obtain ⟨x, hx⟩ := hex
      rw [(matchingOfPick_val_of_some pick hdisj hinj hx).2]
      exact (hadj x v hx).symm
    · left
      simp [matchingOfPick, matchingOfInvol, hv, dif_neg hex]

/-- If `minRank p v ((G.neighborFinset v) \ B) = some y` and `B.card + 1 ≤ k`, then
`p.rank v y ≤ k`. -/
lemma rank_minRank_sdiff_le {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (v : α) (B : Finset α) {y : α}
    (hy : minRank p v ((G.neighborFinset v) \ B) = some y) :
    p.rank v y ≤ B.card + 1 := by
  have hmem := minRank_mem p v hy
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hmem
  exact rank_le_card_excluded_add_one p v B hmem.1 fun z hzv hzB ↦
    minRank_le p v hy (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G v z).mpr hzv, hzB⟩)

/-- If `G.degree v ≥ B.card + 1`, then `(G.neighborFinset v) \ B` is nonempty, so `minRank`
returns `some y` with `p.rank v y ≤ B.card + 1`. -/
lemma minRank_sdiff_isSome_of_degree {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (v : α) (B : Finset α) (hdeg : B.card + 1 ≤ G.degree v) :
    ∃ y, minRank p v ((G.neighborFinset v) \ B) = some y := by
  apply minRank_isSome
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hsub : G.neighborFinset v ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hemp
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
  omega

omit [DecidableEq α] in
/-- Any vertex `u` with `p.rank u (μ.val u) ≤ k` cannot participate in a `k`-blocking pair.
In particular, if `G.degree u < k` and `μ` is acceptable, then `p.rank u (μ.val u) ≤ k`. -/
lemma rank_le_of_degree_lt {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ : Matching α} (hμ : IsAcceptable G μ) {u : α} {k : ℕ}
    (hdeg : G.degree u < k) : p.rank u (μ.val u) ≤ k := by
  rcases hμ u with hself | hadj
  · rw [hself, p.rank_self]; omega
  · have := p.rank_le u (μ.val u) hadj; omega

end MatchingOfPick

/-! ### Uniform bound for `pw(G) ≤ 2` (`K(G) ≤ 7`) -/

section PathwidthTwo

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- Conflict set added to `v ∈ D_0`'s forbidden set by a previously processed `v' ∈ bag (leftEnd v) \ {v}`
whose pick is `pick v' = some u` (in `pw(G) ≤ 2`). Always has cardinality at most `1`. -/
private noncomputable def pw2Conflict (D : PathDecomp G 2) (v : α)
    (pick : α → Option α) (v' : α) : Finset α :=
  match pick v' with
  | none => ∅
  | some u =>
    if u ∉ D.bnd v then {u}
    else if 2 < G.degree u ∧ D.leftEnd v ≤ D.rightEnd u ∧ D.rightEnd u ≤ D.rightEnd v then
      (D.bag (D.rightEnd u)) \ {v, u}
    else ∅

private lemma pw2Conflict_card_le_one (D : PathDecomp G 2) (v : α)
    (pick : α → Option α) (v' : α) :
    (pw2Conflict D v pick v').card ≤ 1 := by
  unfold pw2Conflict
  cases h : pick v' with
  | none => simp
  | some u =>
    dsimp only
    by_cases h1 : u ∉ D.bnd v
    · simp [h1]
    · rw [if_neg h1]
      by_cases h2 : 2 < G.degree u ∧ D.leftEnd v ≤ D.rightEnd u ∧ D.rightEnd u ≤ D.rightEnd v
      · rw [if_pos h2]
        have hu_bnd : u ∈ D.bnd v := not_not.mp h1
        have hne : v ≠ u := (D.mem_bnd_iff.mp hu_bnd).1.symm
        have hv_bag : v ∈ D.bag (D.rightEnd u) := D.mem_bag_iff.mpr ⟨h2.2.1, h2.2.2⟩
        have hu_bag : u ∈ D.bag (D.rightEnd u) := D.mem_bag_rightEnd u
        have hsub : ({v, u} : Finset α) ⊆ D.bag (D.rightEnd u) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact D.bag_sdiff_card_le_one hsub (Finset.card_pair hne)
      · simp [h2]

/-- Forbidden candidate set for `v ∈ D_0` at step `t = (D.leftEnd v).val` in `pw(G) ≤ 2`. -/
private noncomputable def pw2Forb (D : PathDecomp G 2) (v : α)
    (pick : α → Option α) : Finset α :=
  D.bnd v ∪ ((D.bag (D.leftEnd v)).erase v).biUnion (pw2Conflict D v pick)

private lemma pw2Forb_card_le_six {n : ℕ} (D : PathDecomp G 2) (id : α ≃ Fin n)
    {v : α} (pick : α → Option α) :
    (pw2Forb D v pick).card ≤ 6 := by
  unfold pw2Forb
  have hbnd : (D.bnd v).card ≤ 4 := by
    have := D.bnd_card_le id v; omega
  have herase : ((D.bag (D.leftEnd v)).erase v).card ≤ 2 := by
    have h1 : ((D.bag (D.leftEnd v)).erase v).card + 1 = (D.bag (D.leftEnd v)).card :=
      Finset.card_erase_add_one (D.mem_bag_leftEnd v)
    have h2 := D.bag_card (D.leftEnd v)
    omega
  have hbi : (((D.bag (D.leftEnd v)).erase v).biUnion (pw2Conflict D v pick)).card ≤ 2 := by
    calc (((D.bag (D.leftEnd v)).erase v).biUnion (pw2Conflict D v pick)).card
        ≤ ∑ v' ∈ (D.bag (D.leftEnd v)).erase v, (pw2Conflict D v pick v').card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v' ∈ (D.bag (D.leftEnd v)).erase v, 1 :=
          Finset.sum_le_sum fun v' _ ↦ pw2Conflict_card_le_one D v pick v'
      _ = ((D.bag (D.leftEnd v)).erase v).card := by simp
      _ ≤ 2 := herase
  have hunion := Finset.card_union_le (D.bnd v)
    (((D.bag (D.leftEnd v)).erase v).biUnion (pw2Conflict D v pick))
  omega

/-- Left-to-right greedy pass on `D_0` for `pw(G) ≤ 2`, indexed by bag timestamp `t : ℕ`. -/
private noncomputable def pw2Step1 {n : ℕ} (D : PathDecomp G 2) (id : α ≃ Fin n)
    (p : GraphProfile G) : ℕ → (α → Option α)
  | 0 => fun _ ↦ none
  | t + 1 =>
    let prev := pw2Step1 D id p t
    if h : ∃ v : α, (D.anc id v).card = 0 ∧ 7 ≤ G.degree v ∧ (D.leftEnd v).val = t then
      let v := Classical.choose h
      Function.update prev v (minRank p v ((G.neighborFinset v) \ pw2Forb D v prev))
    else prev

/-- **Theorem 58b (`pw(G) ≤ 2 ⇒ K(G) ≤ 7`).** Every finite graph of pathwidth at most `2` admits
a `7`-stable matching for every strict preference profile (with no maximum-degree cap). -/
theorem graphBound_seven_of_pathwidthLe_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (hpw : PathwidthLe G 2) : GraphBound G 7 := by
  obtain ⟨D⟩ := hpw
  let id := Fintype.equivFin α
  intro p
  -- Step 1 invariant proved by induction on `t : ℕ`.
  have hstep1 : ∀ t : ℕ,
      let pk := pw2Step1 D id p t
      (∀ v u, pk v = some u →
        (D.anc id v).card = 0 ∧ (D.leftEnd v).val < t ∧
        G.Adj v u ∧ u ∉ D.bnd v ∧ p.rank v u ≤ 7) ∧
      (∀ v, (D.anc id v).card = 0 → 7 ≤ G.degree v → (D.leftEnd v).val < t →
        (pk v).isSome) ∧
      (∀ v₁ v₂ u₁ u₂, pk v₁ = some u₁ → pk v₂ = some u₂ → v₁ ≠ v₂ → u₁ ≠ u₂) ∧
      (∀ v₁ v₂ u₁ u₂, pk v₁ = some u₁ → pk v₂ = some u₂ →
        2 < G.degree u₁ → 2 < G.degree u₂ → ¬ G.Adj u₁ u₂) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v u h; simp [pw2Step1] at h
      · intro v _ _ h; omega
      · intro v₁ _ _ _ h; simp [pw2Step1] at h
      · intro v₁ _ _ _ h; simp [pw2Step1] at h
    | succ t ih =>
      rcases ih with ⟨h_ok, h_cov, h_inj, h_ind⟩
      dsimp only [pw2Step1]
      split_ifs with hex
      · set prev := pw2Step1 D id p t
        set v := Classical.choose hex
        have hv_spec : (D.anc id v).card = 0 ∧ 7 ≤ G.degree v ∧ (D.leftEnd v).val = t :=
          Classical.choose_spec hex
        have hv_prev : prev v = none := by
          cases h : prev v with
          | none => rfl
          | some u =>
            have := (h_ok v u h).2.1
            omega
        set B := pw2Forb D v prev
        have hBcard : B.card ≤ 6 := pw2Forb_card_le_six D id prev
        obtain ⟨y, hy⟩ := minRank_sdiff_isSome_of_degree p v B (by omega)
        have hy_mem := minRank_mem p v hy
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy_mem
        have hy_adj : G.Adj v y := hy_mem.1
        have hy_notB : y ∉ B := hy_mem.2
        have hy_not_bnd : y ∉ D.bnd v := fun h ↦ hy_notB (Finset.mem_union_left _ h)
        have hy_rank : p.rank v y ≤ 7 := le_trans (rank_minRank_sdiff_le p v B hy) (by omega)
        have ⟨hLvy, hRvy⟩ := D.strict_inside_of_adj_not_mem_bnd hy_adj hy_not_bnd
        -- Core conflict-freedom helper: for any previously matched `(v', u)` (`prev v' = some u`),
        -- `y ≠ u` and (when both `y` and `u` have degree `> 2`) `¬ G.Adj y u`.
        have h_no_conf : ∀ v' u, prev v' = some u →
            y ≠ u ∧ (2 < G.degree y → 2 < G.degree u → ¬ G.Adj y u) := by
          intro v' u hpu
          have hok' := h_ok v' u hpu
          have hLv'_lt : D.leftEnd v' < D.leftEnd v := by
            show (D.leftEnd v').val < (D.leftEnd v).val; omega
          have hv'_ne : v' ≠ v := fun h ↦ lt_irrefl _ (h ▸ hLv'_lt)
          have hRv'_lt : D.rightEnd v' < D.rightEnd v :=
            D.same_level_rightEnd_lt_of_leftEnd_lt id (by omega) hLv'_lt
          have ⟨hLv'u, hRv'u⟩ := D.strict_inside_of_adj_not_mem_bnd hok'.2.2.1 hok'.2.2.2.1
          have hRu_lt_Rv : D.rightEnd u < D.rightEnd v := lt_trans hRv'u hRv'_lt
          constructor
          · -- `y ≠ u`
            intro hyu
            subst hyu
            have hv'_in_bag : v' ∈ (D.bag (D.leftEnd v)).erase v :=
              Finset.mem_erase.mpr ⟨hv'_ne,
                D.mem_bag_iff.mpr ⟨le_of_lt hLv'_lt, le_of_lt (lt_trans hLvy (lt_of_le_of_lt (D.leftEnd_le_rightEnd y) hRv'u))⟩⟩
            have hy_in_conf : y ∈ pw2Conflict D v prev v' := by
              unfold pw2Conflict
              rw [hpu]; dsimp only
              rw [if_pos hy_not_bnd]
              exact Finset.mem_singleton_self y
            exact hy_notB (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨v', hv'_in_bag, hy_in_conf⟩))
          · -- `2 < deg y → 2 < deg u → ¬ G.Adj y u`
            intro hdy hdu hyu_adj
            have hy_ne_u : y ≠ u := by exact G.ne_of_adj hyu_adj
            have hLy_le_Ru : D.leftEnd y ≤ D.rightEnd u := D.adj_leftEnd_le_rightEnd hyu_adj
            have hv'_in_bag : v' ∈ (D.bag (D.leftEnd v)).erase v :=
              Finset.mem_erase.mpr ⟨hv'_ne,
                D.mem_bag_iff.mpr ⟨le_of_lt hLv'_lt, le_of_lt (lt_trans hLvy (lt_of_le_of_lt hLy_le_Ru hRv'u))⟩⟩
            -- `u` MUST be in `D.bnd v`: otherwise `I(u) ⊂ I(v') ∩ I(v)` forces `deg u ≤ 2`!
            have hu_in_bnd : u ∈ D.bnd v := by
              by_contra hu_not_bnd
              have hLv_lt_Lu : D.leftEnd v < D.leftEnd u := by
                by_contra hle
                have hu_ne_v : u ≠ v := fun h ↦ lt_irrefl _ (h ▸ hRu_lt_Rv)
                exact hu_not_bnd (D.mem_bnd_iff.mpr ⟨hu_ne_v,
                  Or.inl (D.mem_bag_iff.mpr ⟨le_of_not_gt hle, le_trans (le_of_lt hLvy) hLy_le_Ru⟩)⟩)
              have hu_not_pair : u ∉ ({v', v} : Finset α) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h ↦ lt_irrefl _ (h ▸ hLv'u), fun h ↦ lt_irrefl _ (h ▸ hLv_lt_Lu)⟩
              have hbag_u : ∀ s, u ∈ D.bag s → ({v', v} : Finset α) ⊆ D.bag s := by
                intro s hs
                have ⟨hs1, hs2⟩ := D.mem_bag_iff.mp hs
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact D.mem_bag_iff.mpr ⟨le_trans (le_of_lt hLv'u) hs1, le_trans hs2 (le_of_lt hRv'u)⟩
                · exact D.mem_bag_iff.mpr ⟨le_trans (le_of_lt hLv_lt_Lu) hs1, le_trans hs2 (le_of_lt hRu_lt_Rv)⟩
              have hdeg_u := D.degree_le_of_full_bag hu_not_pair (Finset.card_pair hv'_ne) hbag_u
              omega
            -- Since `u ∈ D.bnd v` and `R(u) < R(v)`, we have `L(u) ≤ L(v) < L(y) ≤ R(u) < R(v)`.
            have hLu_le_Lv : D.leftEnd u ≤ D.leftEnd v := by
              have h1 := (D.mem_bnd_iff.mp hu_in_bnd).2
              rcases h1 with hL | hR
              · exact D.leftEnd_le_of_mem_bag hL
              · exact absurd (D.le_rightEnd_of_mem_bag hR) (not_le_of_gt hRu_lt_Rv)
            have hLv_le_Ru : D.leftEnd v ≤ D.rightEnd u := le_trans (le_of_lt hLvy) hLy_le_Ru
            -- Apply the universal conflict lemma with `A = {v}` (`|A| = 1 = 2 - 1`).
            have hu_ne_v : u ≠ v := (D.mem_bnd_iff.mp hu_in_bnd).1
            have hy_ne_v : y ≠ v := (G.ne_of_adj hy_adj).symm
            have hAbag : ∀ s, y ∈ D.bag s → ({v} : Finset α) ⊆ D.bag s := by
              intro s hs
              have ⟨hs1, hs2⟩ := D.mem_bag_iff.mp hs
              intro z hz; rw [Finset.mem_singleton.mp hz]
              exact D.mem_bag_iff.mpr ⟨le_trans (le_of_lt hLvy) hs1, le_trans hs2 (le_of_lt hRvy)⟩
            have hconf := D.conflict_endpoint_of_high_degree (A := {v}) (u := u) (y := y)
              (by simp) (by omega) (by simp [hu_ne_v]) (by simp [hy_ne_v]) hy_ne_u hAbag hyu_adj hdy
            rcases hconf with ⟨hLy_le_Lu, _, _⟩ | ⟨_, _, hy_sdiff⟩
            · exact absurd (le_trans hLy_le_Lu hLu_le_Lv) (not_le_of_gt hLvy)
            · have hy_in_conf : y ∈ pw2Conflict D v prev v' := by
                unfold pw2Conflict
                rw [hpu]; dsimp only
                rw [if_neg (not_not.mpr hu_in_bnd), if_pos ⟨hdu, hLv_le_Ru, le_of_lt hRu_lt_Rv⟩]
                simpa [Finset.pair_comm] using hy_sdiff
              exact hy_notB (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨v', hv'_in_bag, hy_in_conf⟩))
        -- Now prove all 4 inductive invariants for `Function.update prev v (some y)`.
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro w u hw
          by_cases hweq : w = v
          · subst hweq
            simp only [Function.update_self, hy, Option.some.injEq] at hw
            subst hw
            exact ⟨hv_spec.1, by omega, hy_adj, hy_not_bnd, hy_rank⟩
          · simp only [Function.update_of_ne hweq] at hw
            have := h_ok w u hw
            exact ⟨this.1, by omega, this.2.2⟩
        · intro w hw0 hwdeg hwlt
          by_cases hweq : w = v
          · subst hweq; simp [Function.update_self, hy]
          · simp only [Function.update_of_ne hweq]
            have hlt : (D.leftEnd w).val < t := by
              by_contra hge
              have heq_t : (D.leftEnd w).val = t := by omega
              exact hweq (D.same_level_leftEnd_inj id (by omega) (Fin.ext (by omega)))
            exact h_cov w hw0 hwdeg hlt
        · intro v₁ v₂ u₁ u₂ h1 h2 hne
          by_cases h1v : v₁ = v
          · subst h1v
            simp only [Function.update_self, hy, Option.some.injEq] at h1
            subst h1
            simp only [Function.update_of_ne hne.symm] at h2
            exact (h_no_conf v₂ u₂ h2).1
          · by_cases h2v : v₂ = v
            · subst h2v
              simp only [Function.update_self, hy, Option.some.injEq] at h2
              subst h2
              simp only [Function.update_of_ne h1v] at h1
              exact (h_no_conf v₁ u₁ h1).1.symm
            · simp only [Function.update_of_ne h1v] at h1
              simp only [Function.update_of_ne h2v] at h2
              exact h_inj v₁ v₂ u₁ u₂ h1 h2 hne
        · intro v₁ v₂ u₁ u₂ h1 h2 hd1 hd2
          by_cases h1v : v₁ = v
          · subst h1v
            simp only [Function.update_self, hy, Option.some.injEq] at h1
            subst h1
            by_cases h2v : v₂ = v
            · subst h2v
              simp only [Function.update_self, hy, Option.some.injEq] at h2
              subst h2; exact G.loopless _
            · simp only [Function.update_of_ne h2v] at h2
              exact (h_no_conf v₂ u₂ h2).2 hd1 hd2
          · by_cases h2v : v₂ = v
            · subst h2v
              simp only [Function.update_self, hy, Option.some.injEq] at h2
              subst h2
              simp only [Function.update_of_ne h1v] at h1
              exact fun hadj ↦ (h_no_conf v₁ u₁ h1).2 hd2 hd1 hadj.symm
            · simp only [Function.update_of_ne h1v] at h1
              simp only [Function.update_of_ne h2v] at h2
              exact h_ind v₁ v₂ u₁ u₂ h1 h2 hd1 hd2
      · -- No vertex of `D_0` with degree `≥ 7` starts at timestamp `t`.
        refine ⟨?_, ?_, h_inj, h_ind⟩
        · intro v u h
          have := h_ok v u h
          exact ⟨this.1, by omega, this.2.2⟩
        · intro v hv0 hvdeg hvlt
          have hlt : (D.leftEnd v).val < t := by
            by_contra hge
            exact hex ⟨v, hv0, hvdeg, by omega⟩
          exact h_cov v hv0 hvdeg hlt
  -- Final Step 1 map `pk1 := pw2Step1 D id p D.numBags`.
  set pk1 := pw2Step1 D id p D.numBags
  obtain ⟨h1_ok, h1_cov, h1_inj, h1_ind⟩ := hstep1 D.numBags
  have h1_target_anc : ∀ v u, pk1 v = some u → v ∈ D.anc id u ∧ 1 ≤ (D.anc id u).card := by
    intro v u h
    have hok := h1_ok v u h
    have ⟨hL, hR⟩ := D.strict_inside_of_adj_not_mem_bnd hok.2.2.1 hok.2.2.2.1
    have hprec := D.prec_of_strict_inside id hL hR
    have hv_mem : v ∈ D.anc id u := (D.mem_anc_iff id).mpr hprec
    exact ⟨hv_mem, Finset.card_pos.mpr ⟨v, hv_mem⟩⟩
  -- Step 2: every unmatched `w ∈ D_1` (`|anc w| = 1`, `deg w ≥ 5`) picks a free neighbor outside `D.bnd w`.
  let isPicked1 : α → Prop := fun u ↦ ∃ v, pk1 v = some u
  let pk2 : α → Option α := fun w ↦
    if (D.anc id w).card = 1 ∧ 5 ≤ G.degree w ∧ ¬ isPicked1 w then
      minRank p w ((G.neighborFinset w) \ (D.bnd w ∪ (D.anc id w).biUnion (fun a ↦ (pk1 a).toFinset)))
    else none
  have h2_ok : ∀ w z, pk2 w = some z →
      (D.anc id w).card = 1 ∧ ¬ isPicked1 w ∧ G.Adj w z ∧ z ∉ D.bnd w ∧
      G.neighborFinset z ⊆ insert w (D.anc id w) ∧ G.degree z ≤ 2 ∧
      ¬ isPicked1 z ∧ p.rank w z ≤ 5 := by
    intro w z h
    dsimp only [pk2] at h
    split_ifs at h with hcond
    · set B2 := D.bnd w ∪ (D.anc id w).biUnion (fun a ↦ (pk1 a).toFinset)
      have hmem := minRank_mem p w h
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hmem
      have hz_not_bnd : z ∉ D.bnd w := fun hm ↦ hmem.2 (Finset.mem_union_left _ hm)
      have ⟨hz_nbrs, hz_deg⟩ := D.strict_inside_top_level id (by omega) hcond.1 hmem.1 hz_not_bnd
      have hz_not_pk1 : ¬ isPicked1 z := by
        rintro ⟨v, hv⟩
        have hv_adj : G.Adj z v := (h1_ok v z hv).2.2.1.symm
        have hv_mem : v ∈ insert w (D.anc id w) :=
          hz_nbrs ((SimpleGraph.mem_neighborFinset G z v).mpr hv_adj)
        rcases Finset.mem_insert.mp hv_mem with hv_eq | hv_anc
        · subst hv_eq; have := (h1_ok v z hv).1; omega
        · exact hmem.2 (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨v, hv_anc, by simp [hv]⟩))
      have hB2_card : B2.card ≤ 4 := by
        have hbnd : (D.bnd w).card ≤ 3 := by
          have := D.bnd_card_le id w; omega
        have hbi : ((D.anc id w).biUnion (fun a ↦ (pk1 a).toFinset)).card ≤ 1 := by
          calc ((D.anc id w).biUnion (fun a ↦ (pk1 a).toFinset)).card
              ≤ ∑ a ∈ D.anc id w, (pk1 a).toFinset.card := Finset.card_biUnion_le
            _ ≤ ∑ _a ∈ D.anc id w, 1 := Finset.sum_le_sum fun a _ ↦ by cases pk1 a <;> simp
            _ = (D.anc id w).card := by simp
            _ = 1 := hcond.1
        have hu := Finset.card_union_le (D.bnd w) ((D.anc id w).biUnion (fun a ↦ (pk1 a).toFinset))
        dsimp only [B2]; omega
      have hz_rank : p.rank w z ≤ 5 := le_trans (rank_minRank_sdiff_le p w B2 h) (by omega)
      exact ⟨hcond.1, hcond.2.2, hmem.1, hz_not_bnd, hz_nbrs, hz_deg, hz_not_pk1, hz_rank⟩
  have h2_cov : ∀ w, (D.anc id w).card = 1 → 5 ≤ G.degree w → ¬ isPicked1 w → (pk2 w).isSome := by
    intro w hw1 hwdeg hnot
    dsimp only [pk2]
    rw [if_pos ⟨hw1, hwdeg, hnot⟩]
    set B2 := D.bnd w ∪ (D.anc id w).biUnion (fun a ↦ (pk1 a).toFinset)
    have hB2_card : B2.card ≤ 4 := by
      have hbnd : (D.bnd w).card ≤ 3 := by have := D.bnd_card_le id w; omega
      have hbi : ((D.anc id w).biUnion (fun a ↦ (pk1 a).toFinset)).card ≤ 1 := by
        calc ((D.anc id w).biUnion (fun a ↦ (pk1 a).toFinset)).card
            ≤ ∑ a ∈ D.anc id w, (pk1 a).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ D.anc id w, 1 := Finset.sum_le_sum fun a _ ↦ by cases pk1 a <;> simp
          _ = (D.anc id w).card := by simp
          _ = 1 := hw1
      have hu := Finset.card_union_le (D.bnd w) ((D.anc id w).biUnion (fun a ↦ (pk1 a).toFinset))
      dsimp only [B2]; omega
    obtain ⟨z, hz⟩ := minRank_sdiff_isSome_of_degree p w B2 (by omega)
    rw [hz]; rfl
  -- Combine `pk1` and `pk2`.
  let pk : α → Option α := fun v ↦
    match pk1 v with
    | some u => some u
    | none => pk2 v
  have hpk_cases : ∀ x y, pk x = some y → pk1 x = some y ∨ (pk1 x = none ∧ pk2 x = some y) := by
    intro x y h
    dsimp only [pk] at h
    cases hx : pk1 x with
    | some u =>
      rw [hx] at h; exact Or.inl (by simpa using h)
    | none =>
      rw [hx] at h; exact Or.inr ⟨rfl, h⟩
  have hpk_disj : ∀ x y, pk x = some y → pk y = none := by
    intro x y h
    rcases hpk_cases x y h with h1 | ⟨_, h2⟩
    · have hy_anc := (h1_target_anc x y h1).2
      have hy1 : pk1 y = none := by
        cases h' : pk1 y with
        | none => rfl
        | some u => have := (h1_ok y u h').1; omega
      have hy2 : pk2 y = none := by
        dsimp only [pk2]
        rw [if_neg (fun hc ↦ hc.2.2 ⟨x, h1⟩)]
      simp [pk, hy1, hy2]
    · have hy_deg := (h2_ok x y h2).2.2.2.2.2.1
      have hy1 : pk1 y = none := by
        cases h' : pk1 y with
        | none => rfl
        | some u =>
          have hprec := D.prec_of_strict_inside id
            (D.strict_inside_of_adj_not_mem_bnd (h2_ok x y h2).2.2.1 (h2_ok x y h2).2.2.2.1).1
            (D.strict_inside_of_adj_not_mem_bnd (h2_ok x y h2).2.2.1 (h2_ok x y h2).2.2.2.1).2
          have := D.anc_card_lt_of_prec id hprec
          have := (h1_ok y u h').1; omega
      have hy2 : pk2 y = none := by
        dsimp only [pk2]; rw [if_neg (fun hc ↦ by omega)]
      simp [pk, hy1, hy2]
  have hpk_inj : ∀ x₁ x₂ y, pk x₁ = some y → pk x₂ = some y → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    rcases hpk_cases x₁ y h1 with h1a | ⟨_, h1b⟩
    · rcases hpk_cases x₂ y h2 with h2a | ⟨_, h2b⟩
      · by_contra hne; exact h1_inj x₁ x₂ y y h1a h2a hne rfl
      · exact absurd ⟨x₁, h1a⟩ (h2_ok x₂ y h2b).2.2.2.2.2.2.1
    · rcases hpk_cases x₂ y h2 with h2a | ⟨_, h2b⟩
      · exact absurd ⟨x₂, h2a⟩ (h2_ok x₁ y h1b).2.2.2.2.2.2.1
      · have hok1 := h2_ok x₁ y h1b
        have hok2 := h2_ok x₂ y h2b
        have hx2_mem : x₂ ∈ insert x₁ (D.anc id x₁) :=
          hok1.2.2.2.2.1 ((SimpleGraph.mem_neighborFinset G y x₂).mpr hok2.2.2.1.symm)
        rcases Finset.mem_insert.mp hx2_mem with hEq | hx2_anc
        · exact hEq.symm
        · have hlt := D.anc_card_lt_of_prec id ((D.mem_anc_iff id).mp hx2_anc)
          omega
  have hpk_adj : ∀ x y, pk x = some y → G.Adj x y := by
    intro x y h
    rcases hpk_cases x y h with h1 | ⟨_, h2⟩
    · exact (h1_ok x y h1).2.2.1
    · exact (h2_ok x y h2).2.2.1
  let μ := matchingOfPick pk hpk_disj hpk_inj
  have hμ : IsAcceptable G μ := matchingOfPick_isAcceptable G pk hpk_disj hpk_inj hpk_adj
  -- Verify `p.IsKStable 7 μ`: every vertex outside `{u : 2 < deg u ∧ isPicked1 u}` has rank `≤ 7`,
  -- and `{u : 2 < deg u ∧ isPicked1 u}` is an independent set!
  refine ⟨μ, hμ, fun u v hblk ↦ ?_⟩
  have hrank_gt : ∀ w, 7 < p.rank w (μ.val w) → 2 < G.degree w ∧ isPicked1 w := by
    intro w hgt
    have hdeg_ge : 7 ≤ G.degree w := by
      by_contra hlt
      have := rank_le_of_degree_lt p hμ (u := w) (k := 7) (by omega)
      omega
    have hanc_le := D.anc_card_le id w
    have hanc_lt2 : (D.anc id w).card < 2 := by
      by_contra hge
      have := D.degree_le_of_anc_card_eq id (y := w) (by omega)
      omega
    have hcases : (D.anc id w).card = 0 ∨ (D.anc id w).card = 1 := by omega
    rcases hcases with hw0 | hw1
    · have hsome := h1_cov w hw0 hdeg_ge (D.leftEnd w).isLt
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
      have hpk1_w : pk1 w = some z := hz
      have hpk_w : pk w = some z := by simp [pk, hpk1_w]
      have hmu_w : μ.val w = z := (matchingOfPick_val_of_some pk hpk_disj hpk_inj hpk_w).1
      have hrz := (h1_ok w z hz).2.2.2.2
      rw [hmu_w] at hgt; omega
    · by_cases hpick : isPicked1 w
      · exact ⟨by omega, hpick⟩
      · have hsome := h2_cov w hw1 (by omega) hpick
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
        have hpk1_w : pk1 w = none := by
          cases h' : pk1 w with
          | none => rfl
          | some q => have := (h1_ok w q h').1; omega
        have hpk_w : pk w = some z := by simp [pk, hpk1_w, hz]
        have hmu_w : μ.val w = z := (matchingOfPick_val_of_some pk hpk_disj hpk_inj hpk_w).1
        have hrz := (h2_ok w z hz).2.2.2.2.2.2.2
        rw [hmu_w] at hgt; omega
  have hu_gt : 7 < p.rank u (μ.val u) := by
    by_contra hle; exact not_isKBlockingPair_of_rank_le p (le_of_not_gt hle) hblk
  have hv_gt : 7 < p.rank v (μ.val v) := by
    by_contra hle; exact not_isKBlockingPair_of_rank_le_right p (le_of_not_gt hle) hblk
  obtain ⟨hdu, ⟨a, ha⟩⟩ := hrank_gt u hu_gt
  obtain ⟨hdv, ⟨b, hb⟩⟩ := hrank_gt v hv_gt
  exact h1_ind a b u v ha hb hdu hdv hblk.1

theorem graphThreshold_le_seven_of_pathwidthLe_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (hpw : PathwidthLe G 2) : graphThreshold G ≤ 7 :=
  graphThreshold_le (by omega) (graphBound_seven_of_pathwidthLe_two G hpw)

end PathwidthTwo

/-! ### Uniform constant bound for `pw(G) ≤ 3` (`K(G) ≤ 16`) -/

section PathwidthThree

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

omit [Fintype α] in
/-- Helper: cardinality of a three-element set `{a, b, c}` is `3` when pairwise distinct. -/
private lemma card_triple_of_ne {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
  simp [hab, hac]

/-- Conflict set for `v ∈ D_0` from a previously processed `v' ∈ bag(leftEnd v) \ {v}`
in `pw(G) ≤ 3`. Always has cardinality at most `3`. -/
private noncomputable def pw3Conflict1 (D : PathDecomp G 3) (v : α)
    (pick : α → Option α) (v' : α) : Finset α :=
  match pick v' with
  | none => ∅
  | some u =>
    (if u ∉ D.bnd v then {u} else ∅) ∪
    (if ({v', v, u} : Finset α) ⊆ D.bag (D.leftEnd u) ∧ ({v', v, u} : Finset α).card = 3 then
      (D.bag (D.leftEnd u)) \ {v', v, u} else ∅) ∪
    (if ({v', v, u} : Finset α) ⊆ D.bag (D.rightEnd u) ∧ ({v', v, u} : Finset α).card = 3 then
      (D.bag (D.rightEnd u)) \ {v', v, u} else ∅)

omit [Fintype α] [DecidableRel G.Adj] in
private lemma pw3Conflict1_card_le_three (D : PathDecomp G 3) (v : α)
    (pick : α → Option α) (v' : α) :
    (pw3Conflict1 D v pick v').card ≤ 3 := by
  unfold pw3Conflict1
  cases pick v' with
  | none => simp
  | some u =>
    dsimp only
    have h1 : (if u ∉ D.bnd v then ({u} : Finset α) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if ({v', v, u} : Finset α) ⊆ D.bag (D.leftEnd u) ∧ ({v', v, u} : Finset α).card = 3
        then (D.bag (D.leftEnd u)) \ {v', v, u} else ∅).card ≤ 1 := by
      split_ifs with hc
      · exact D.bag_sdiff_card_le_one hc.1 hc.2
      · simp
    have h3 : (if ({v', v, u} : Finset α) ⊆ D.bag (D.rightEnd u) ∧ ({v', v, u} : Finset α).card = 3
        then (D.bag (D.rightEnd u)) \ {v', v, u} else ∅).card ≤ 1 := by
      split_ifs with hc
      · exact D.bag_sdiff_card_le_one hc.1 hc.2
      · simp
    have hu1 := Finset.card_union_le
      ((if u ∉ D.bnd v then ({u} : Finset α) else ∅) ∪
       (if ({v', v, u} : Finset α) ⊆ D.bag (D.leftEnd u) ∧ ({v', v, u} : Finset α).card = 3
         then (D.bag (D.leftEnd u)) \ {v', v, u} else ∅))
      (if ({v', v, u} : Finset α) ⊆ D.bag (D.rightEnd u) ∧ ({v', v, u} : Finset α).card = 3
        then (D.bag (D.rightEnd u)) \ {v', v, u} else ∅)
    have hu2 := Finset.card_union_le
      (if u ∉ D.bnd v then ({u} : Finset α) else ∅)
      (if ({v', v, u} : Finset α) ⊆ D.bag (D.leftEnd u) ∧ ({v', v, u} : Finset α).card = 3
        then (D.bag (D.leftEnd u)) \ {v', v, u} else ∅)
    omega

/-- Forbidden candidate set for `v ∈ D_0` in `pw(G) ≤ 3`. Always has cardinality at most `15`. -/
private noncomputable def pw3Forb1 (D : PathDecomp G 3) (v : α)
    (pick : α → Option α) : Finset α :=
  D.bnd v ∪ ((D.bag (D.leftEnd v)).erase v).biUnion (pw3Conflict1 D v pick)

omit [DecidableRel G.Adj] in
private lemma pw3Forb1_card_le_fifteen {n : ℕ} (D : PathDecomp G 3) (id : α ≃ Fin n)
    {v : α} (pick : α → Option α) :
    (pw3Forb1 D v pick).card ≤ 15 := by
  unfold pw3Forb1
  have hbnd : (D.bnd v).card ≤ 6 := by
    have := D.bnd_card_le id v; omega
  have herase : ((D.bag (D.leftEnd v)).erase v).card ≤ 3 := by
    have h1 : ((D.bag (D.leftEnd v)).erase v).card + 1 = (D.bag (D.leftEnd v)).card :=
      Finset.card_erase_add_one (D.mem_bag_leftEnd v)
    have h2 := D.bag_card (D.leftEnd v)
    omega
  have hbi : (((D.bag (D.leftEnd v)).erase v).biUnion (pw3Conflict1 D v pick)).card ≤ 9 := by
    calc (((D.bag (D.leftEnd v)).erase v).biUnion (pw3Conflict1 D v pick)).card
        ≤ ∑ v' ∈ (D.bag (D.leftEnd v)).erase v, (pw3Conflict1 D v pick v').card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v' ∈ (D.bag (D.leftEnd v)).erase v, 3 :=
          Finset.sum_le_sum fun v' _ ↦ pw3Conflict1_card_le_three D v pick v'
      _ = ((D.bag (D.leftEnd v)).erase v).card * 3 := by simp
      _ ≤ 9 := by omega
  have hu := Finset.card_union_le (D.bnd v)
    (((D.bag (D.leftEnd v)).erase v).biUnion (pw3Conflict1 D v pick))
  omega

/-- Left-to-right greedy pass on `D_0` for `pw(G) ≤ 3`. -/
private noncomputable def pw3Step1 {n : ℕ} (D : PathDecomp G 3) (id : α ≃ Fin n)
    (p : GraphProfile G) : ℕ → (α → Option α)
  | 0 => fun _ ↦ none
  | t + 1 =>
    let prev := pw3Step1 D id p t
    if h : ∃ v : α, (D.anc id v).card = 0 ∧ 16 ≤ G.degree v ∧ (D.leftEnd v).val = t then
      let v := Classical.choose h
      Function.update prev v (minRank p v ((G.neighborFinset v) \ pw3Forb1 D v prev))
    else prev

/-- Conflict set for `x ∈ D_1` from its unique ancestor `p0 ∈ D.anc id x` in `pw(G) ≤ 3`.
Always has cardinality at most `3`. -/
private noncomputable def pw3Conflict2Anc (D : PathDecomp G 3) (x p0 : α)
    (pk1 : α → Option α) : Finset α :=
  match pk1 p0 with
  | none => ∅
  | some u =>
    (if u ∉ D.bnd x then {u} else ∅) ∪
    (if ({u, p0, x} : Finset α) ⊆ D.bag (D.leftEnd u) ∧ ({u, p0, x} : Finset α).card = 3 then
      (D.bag (D.leftEnd u)) \ {u, p0, x} else ∅) ∪
    (if ({u, p0, x} : Finset α) ⊆ D.bag (D.rightEnd u) ∧ ({u, p0, x} : Finset α).card = 3 then
      (D.bag (D.rightEnd u)) \ {u, p0, x} else ∅)

omit [Fintype α] [DecidableRel G.Adj] in
private lemma pw3Conflict2Anc_card_le_three (D : PathDecomp G 3) (x p0 : α)
    (pk1 : α → Option α) :
    (pw3Conflict2Anc D x p0 pk1).card ≤ 3 := by
  unfold pw3Conflict2Anc
  cases pk1 p0 with
  | none => simp
  | some u =>
    dsimp only
    have h1 : (if u ∉ D.bnd x then ({u} : Finset α) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if ({u, p0, x} : Finset α) ⊆ D.bag (D.leftEnd u) ∧ ({u, p0, x} : Finset α).card = 3
        then (D.bag (D.leftEnd u)) \ {u, p0, x} else ∅).card ≤ 1 := by
      split_ifs with hc
      · exact D.bag_sdiff_card_le_one hc.1 hc.2
      · simp
    have h3 : (if ({u, p0, x} : Finset α) ⊆ D.bag (D.rightEnd u) ∧ ({u, p0, x} : Finset α).card = 3
        then (D.bag (D.rightEnd u)) \ {u, p0, x} else ∅).card ≤ 1 := by
      split_ifs with hc
      · exact D.bag_sdiff_card_le_one hc.1 hc.2
      · simp
    have hu1 := Finset.card_union_le
      ((if u ∉ D.bnd x then ({u} : Finset α) else ∅) ∪
       (if ({u, p0, x} : Finset α) ⊆ D.bag (D.leftEnd u) ∧ ({u, p0, x} : Finset α).card = 3
         then (D.bag (D.leftEnd u)) \ {u, p0, x} else ∅))
      (if ({u, p0, x} : Finset α) ⊆ D.bag (D.rightEnd u) ∧ ({u, p0, x} : Finset α).card = 3
        then (D.bag (D.rightEnd u)) \ {u, p0, x} else ∅)
    have hu2 := Finset.card_union_le
      (if u ∉ D.bnd x then ({u} : Finset α) else ∅)
      (if ({u, p0, x} : Finset α) ⊆ D.bag (D.leftEnd u) ∧ ({u, p0, x} : Finset α).card = 3
        then (D.bag (D.leftEnd u)) \ {u, p0, x} else ∅)
    omega

/-- Conflict set for `x ∈ D_1` from a left-boundary source `src ∈ bag(leftEnd x) \ {p0, x}`
in `pw(G) ≤ 3`. Always has cardinality at most `1`. -/
private noncomputable def pw3Conflict2Left (D : PathDecomp G 3) (x p0 : α)
    (pick : α → Option α) (src : α) : Finset α :=
  match pick src with
  | none => ∅
  | some u =>
    if u ∉ D.bnd x then {u}
    else if ({u, p0, x} : Finset α) ⊆ D.bag (D.rightEnd u) ∧ ({u, p0, x} : Finset α).card = 3 then
      (D.bag (D.rightEnd u)) \ {u, p0, x}
    else ∅

omit [Fintype α] [DecidableRel G.Adj] in
private lemma pw3Conflict2Left_card_le_one (D : PathDecomp G 3) (x p0 : α)
    (pick : α → Option α) (src : α) :
    (pw3Conflict2Left D x p0 pick src).card ≤ 1 := by
  unfold pw3Conflict2Left
  cases pick src with
  | none => simp
  | some u =>
    dsimp only
    by_cases h1 : u ∉ D.bnd x
    · simp [h1]
    · rw [if_neg h1]
      split_ifs with hc
      · exact D.bag_sdiff_card_le_one hc.1 hc.2
      · simp

/-- Conflict set for `x ∈ D_1` from a right-boundary source `src ∈ bag(rightEnd x) \ {p0, x}`
in `pw(G) ≤ 3`. Always has cardinality at most `1`. -/
private noncomputable def pw3Conflict2Right (D : PathDecomp G 3) (x p0 : α)
    (pick : α → Option α) (src : α) : Finset α :=
  match pick src with
  | none => ∅
  | some u =>
    if u ∉ D.bnd x then {u}
    else if ({u, p0, x} : Finset α) ⊆ D.bag (D.leftEnd u) ∧ ({u, p0, x} : Finset α).card = 3 then
      (D.bag (D.leftEnd u)) \ {u, p0, x}
    else ∅

omit [Fintype α] [DecidableRel G.Adj] in
private lemma pw3Conflict2Right_card_le_one (D : PathDecomp G 3) (x p0 : α)
    (pick : α → Option α) (src : α) :
    (pw3Conflict2Right D x p0 pick src).card ≤ 1 := by
  unfold pw3Conflict2Right
  cases pick src with
  | none => simp
  | some u =>
    dsimp only
    by_cases h1 : u ∉ D.bnd x
    · simp [h1]
    · rw [if_neg h1]
      split_ifs with hc
      · exact D.bag_sdiff_card_le_one hc.1 hc.2
      · simp

/-- Forbidden candidate set for `x ∈ D_1` with unique ancestor `p0 ∈ D.anc id x` in `pw(G) ≤ 3`.
Always has cardinality at most `12`. -/
private noncomputable def pw3Forb2 (D : PathDecomp G 3) (x p0 : α)
    (pk1 prev2 : α → Option α) : Finset α :=
  let comb : α → Option α := fun v ↦ match pk1 v with | some u => some u | none => prev2 v
  D.bnd x ∪
  pw3Conflict2Anc D x p0 pk1 ∪
  ((D.bag (D.leftEnd x)) \ {p0, x}).biUnion (pw3Conflict2Left D x p0 comb) ∪
  ((D.bag (D.rightEnd x)) \ {p0, x}).biUnion (pw3Conflict2Right D x p0 pk1)

omit [DecidableRel G.Adj] in
private lemma pw3Forb2_card_le_twelve {n : ℕ} (D : PathDecomp G 3) (id : α ≃ Fin n)
    {x p0 : α} (hx1 : (D.anc id x).card = 1) (hp0 : p0 ∈ D.anc id x)
    (pk1 prev2 : α → Option α) :
    (pw3Forb2 D x p0 pk1 prev2).card ≤ 12 := by
  unfold pw3Forb2
  dsimp only
  have hp0_ne : p0 ≠ x := fun h ↦ D.not_mem_anc_self id x (h ▸ hp0)
  have hpair_card : ({p0, x} : Finset α).card = 2 := Finset.card_pair hp0_ne
  have hbnd : (D.bnd x).card ≤ 5 := by
    have := D.bnd_card_le id x; omega
  have hanc_c : (pw3Conflict2Anc D x p0 pk1).card ≤ 3 :=
    pw3Conflict2Anc_card_le_three D x p0 pk1
  have hsubL : ({p0, x} : Finset α) ⊆ D.bag (D.leftEnd x) := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · rw [ha]; exact D.anc_subset_bag_of_mem id (D.mem_bag_leftEnd x) (Finset.mem_insert_of_mem hp0)
    · rw [ha]; exact D.mem_bag_leftEnd x
  have hsubR : ({p0, x} : Finset α) ⊆ D.bag (D.rightEnd x) := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · rw [ha]; exact D.anc_subset_bag_of_mem id (D.mem_bag_rightEnd x) (Finset.mem_insert_of_mem hp0)
    · rw [ha]; exact D.mem_bag_rightEnd x
  have hsdiffL : ((D.bag (D.leftEnd x)) \ {p0, x}).card ≤ 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsubL
    have h2 := D.bag_card (D.leftEnd x)
    omega
  have hsdiffR : ((D.bag (D.rightEnd x)) \ {p0, x}).card ≤ 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsubR
    have h2 := D.bag_card (D.rightEnd x)
    omega
  set comb : α → Option α := fun v ↦ match pk1 v with | some u => some u | none => prev2 v
  have hbiL : (((D.bag (D.leftEnd x)) \ {p0, x}).biUnion (pw3Conflict2Left D x p0 comb)).card ≤ 2 := by
    calc (((D.bag (D.leftEnd x)) \ {p0, x}).biUnion (pw3Conflict2Left D x p0 comb)).card
        ≤ ∑ s ∈ (D.bag (D.leftEnd x)) \ {p0, x}, (pw3Conflict2Left D x p0 comb s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ (D.bag (D.leftEnd x)) \ {p0, x}, 1 :=
          Finset.sum_le_sum fun s _ ↦ pw3Conflict2Left_card_le_one D x p0 comb s
      _ = ((D.bag (D.leftEnd x)) \ {p0, x}).card := by simp
      _ ≤ 2 := hsdiffL
  have hbiR : (((D.bag (D.rightEnd x)) \ {p0, x}).biUnion (pw3Conflict2Right D x p0 pk1)).card ≤ 2 := by
    calc (((D.bag (D.rightEnd x)) \ {p0, x}).biUnion (pw3Conflict2Right D x p0 pk1)).card
        ≤ ∑ s ∈ (D.bag (D.rightEnd x)) \ {p0, x}, (pw3Conflict2Right D x p0 pk1 s).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ (D.bag (D.rightEnd x)) \ {p0, x}, 1 :=
          Finset.sum_le_sum fun s _ ↦ pw3Conflict2Right_card_le_one D x p0 pk1 s
      _ = ((D.bag (D.rightEnd x)) \ {p0, x}).card := by simp
      _ ≤ 2 := hsdiffR
  have hu1 := Finset.card_union_le
    (D.bnd x ∪ pw3Conflict2Anc D x p0 pk1 ∪
      ((D.bag (D.leftEnd x)) \ {p0, x}).biUnion (pw3Conflict2Left D x p0 comb))
    (((D.bag (D.rightEnd x)) \ {p0, x}).biUnion (pw3Conflict2Right D x p0 pk1))
  have hu2 := Finset.card_union_le
    (D.bnd x ∪ pw3Conflict2Anc D x p0 pk1)
    (((D.bag (D.leftEnd x)) \ {p0, x}).biUnion (pw3Conflict2Left D x p0 comb))
  have hu3 := Finset.card_union_le (D.bnd x) (pw3Conflict2Anc D x p0 pk1)
  omega

/-- Left-to-right greedy pass on `D_1` for `pw(G) ≤ 3`, skipping vertices already picked in Step 1. -/
private noncomputable def pw3Step2 {n : ℕ} (D : PathDecomp G 3) (id : α ≃ Fin n)
    (p : GraphProfile G) (pk1 : α → Option α) : ℕ → (α → Option α)
  | 0 => fun _ ↦ none
  | t + 1 =>
    let prev := pw3Step2 D id p pk1 t
    if h : ∃ x : α, (D.anc id x).card = 1 ∧ 13 ≤ G.degree x ∧
        (¬ ∃ v, pk1 v = some x) ∧ (D.leftEnd x).val = t then
      let x := Classical.choose h
      let p0 := Classical.choose (Finset.card_pos.mp
        (by have hx : (D.anc id x).card = 1 := (Classical.choose_spec h).1; omega : 0 < (D.anc id x).card))
      Function.update prev x (minRank p x ((G.neighborFinset x) \ pw3Forb2 D x p0 pk1 prev))
    else prev

/-- **Theorem 58c (`pw(G) ≤ 3 ⇒ K(G) ≤ 16`).** Every finite graph of pathwidth at most `3` admits
a `16`-stable matching for every strict preference profile (with no maximum-degree cap). -/
theorem graphBound_sixteen_of_pathwidthLe_three (G : SimpleGraph α) [DecidableRel G.Adj]
    (hpw : PathwidthLe G 3) : GraphBound G 16 := by
  obtain ⟨D⟩ := hpw
  let id := Fintype.equivFin α
  intro p
  -- Step 1 (`D_0`) invariant by induction on `t : ℕ`.
  have hstep1 : ∀ t : ℕ,
      let pk := pw3Step1 D id p t
      (∀ v u, pk v = some u →
        (D.anc id v).card = 0 ∧ (D.leftEnd v).val < t ∧
        G.Adj v u ∧ u ∉ D.bnd v ∧ p.rank v u ≤ 16) ∧
      (∀ v, (D.anc id v).card = 0 → 16 ≤ G.degree v → (D.leftEnd v).val < t →
        (pk v).isSome) ∧
      (∀ v₁ v₂ u₁ u₂, pk v₁ = some u₁ → pk v₂ = some u₂ → v₁ ≠ v₂ → u₁ ≠ u₂) ∧
      (∀ v₁ v₂ u₁ u₂, pk v₁ = some u₁ → pk v₂ = some u₂ →
        3 < G.degree u₁ → 3 < G.degree u₂ → ¬ G.Adj u₁ u₂) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun _ _ h ↦ by simp [pw3Step1] at h, fun _ _ _ hlt ↦ by omega,
              fun _ _ _ _ h ↦ by simp [pw3Step1] at h, fun _ _ _ _ h ↦ by simp [pw3Step1] at h⟩
    | succ t ih =>
      rcases ih with ⟨h_ok, h_cov, h_inj, h_ind⟩
      dsimp only [pw3Step1]
      split_ifs with h
      · set prev := pw3Step1 D id p t
        set v := Classical.choose h
        have hv_spec : (D.anc id v).card = 0 ∧ 16 ≤ G.degree v ∧ (D.leftEnd v).val = t :=
          Classical.choose_spec h
        set B := pw3Forb1 D v prev
        have hB_card : B.card ≤ 15 := pw3Forb1_card_le_fifteen D id prev
        obtain ⟨y, hy⟩ := minRank_sdiff_isSome_of_degree p v B (by omega)
        have hy_mem : y ∈ (G.neighborFinset v) \ B := minRank_mem p v hy
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy_mem
        obtain ⟨hvy_adj, hy_notB⟩ := hy_mem
        have hy_not_bnd : y ∉ D.bnd v := fun hm ↦ hy_notB (Finset.mem_union_left _ hm)
        have ⟨hLvy, hRvy⟩ := D.strict_inside_of_adj_not_mem_bnd hvy_adj hy_not_bnd
        have hy_rank : p.rank v y ≤ 16 := le_trans (rank_minRank_sdiff_le p v B hy) (by omega)
        have hv_prev_none : prev v = none := by
          cases h' : prev v with
          | none => rfl
          | some u => have := (h_ok v u h').2.1; omega
        have h_no_conf : ∀ v' u, prev v' = some u →
            y ≠ u ∧ (3 < G.degree y → 3 < G.degree u → ¬ G.Adj y u) := by
          intro v' u hpu
          have hok' := h_ok v' u hpu
          have hLv'_lt : D.leftEnd v' < D.leftEnd v := by
            show (D.leftEnd v').val < (D.leftEnd v).val; omega
          have hv'_ne : v' ≠ v := fun h ↦ lt_irrefl _ (h ▸ hLv'_lt)
          have hRv'_lt : D.rightEnd v' < D.rightEnd v :=
            D.same_level_rightEnd_lt_of_leftEnd_lt id (by omega) hLv'_lt
          have ⟨hLv'u, hRv'u⟩ := D.strict_inside_of_adj_not_mem_bnd hok'.2.2.1 hok'.2.2.2.1
          have hRu_lt_Rv : D.rightEnd u < D.rightEnd v := lt_trans hRv'u hRv'_lt
          have hu_ne_v' : u ≠ v' := (G.ne_of_adj hok'.2.2.1).symm
          have hu_ne_v : u ≠ v := fun h ↦ lt_irrefl _ (h ▸ hRu_lt_Rv)
          have hS_card : ({v', v, u} : Finset α).card = 3 :=
            card_triple_of_ne hv'_ne hu_ne_v'.symm hu_ne_v.symm
          constructor
          · intro hyu
            subst hyu
            have hv'_in_bag : v' ∈ (D.bag (D.leftEnd v)).erase v :=
              Finset.mem_erase.mpr ⟨hv'_ne,
                D.mem_bag_iff.mpr ⟨le_of_lt hLv'_lt,
                  le_of_lt (lt_trans hLvy (lt_of_le_of_lt (D.leftEnd_le_rightEnd y) hRv'u))⟩⟩
            have hy_in_conf : y ∈ pw3Conflict1 D v prev v' := by
              unfold pw3Conflict1; rw [hpu]; dsimp only
              apply Finset.mem_union_left; apply Finset.mem_union_left
              rw [if_pos hy_not_bnd]; exact Finset.mem_singleton_self y
            exact hy_notB (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨v', hv'_in_bag, hy_in_conf⟩))
          · intro hdy _hdu hyu_adj
            have hy_ne_u : y ≠ u := G.ne_of_adj hyu_adj
            have hy_ne_v : y ≠ v := (G.ne_of_adj hvy_adj).symm
            have hy_ne_v' : y ≠ v' := fun h ↦ lt_irrefl _ (h ▸ lt_trans hLv'_lt hLvy)
            have hLy_le_Ru : D.leftEnd y ≤ D.rightEnd u := D.adj_leftEnd_le_rightEnd hyu_adj
            have hLu_le_Ry : D.leftEnd u ≤ D.rightEnd y := D.adj_leftEnd_le_rightEnd hyu_adj.symm
            have hv'_in_bag : v' ∈ (D.bag (D.leftEnd v)).erase v :=
              Finset.mem_erase.mpr ⟨hv'_ne,
                D.mem_bag_iff.mpr ⟨le_of_lt hLv'_lt,
                  le_of_lt (lt_trans hLvy (lt_of_le_of_lt hLy_le_Ru hRv'u))⟩⟩
            have hy_not_S : y ∉ ({v', v, u} : Finset α) := by
              simp [hy_ne_v', hy_ne_v, hy_ne_u]
            -- `I(y)` cannot be contained in `I(u)`: otherwise `{v', v, u}` stays alive throughout `I(y)`,
            -- forcing `G.degree y ≤ 3`.
            have hnot_sub : ¬ (D.leftEnd u ≤ D.leftEnd y ∧ D.rightEnd y ≤ D.rightEnd u) := by
              intro ⟨h1, h2⟩
              have hbag_y : ∀ s, y ∈ D.bag s → ({v', v, u} : Finset α) ⊆ D.bag s := by
                intro s hs
                have ⟨hs1, hs2⟩ := D.mem_bag_iff.mp hs
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_trans hLv'_lt (lt_of_lt_of_le hLvy hs1)),
                    le_of_lt (lt_of_le_of_lt (le_trans hs2 h2) hRv'u)⟩
                · exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLvy hs1),
                    le_of_lt (lt_of_le_of_lt hs2 hRvy)⟩
                · exact D.mem_bag_iff.mpr ⟨le_trans h1 hs1, le_trans hs2 h2⟩
              have := D.degree_le_of_full_bag hy_not_S hS_card hbag_y
              omega
            by_cases hLy_lt_Lu : D.leftEnd y < D.leftEnd u
            · have hS_sub : ({v', v, u} : Finset α) ⊆ D.bag (D.leftEnd u) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with hz | hz | hz
                · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt hLv'u, le_of_lt (lt_of_le_of_lt (D.leftEnd_le_rightEnd u) hRv'u)⟩
                · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_trans hLvy hLy_lt_Lu),
                    le_of_lt (lt_of_le_of_lt (D.leftEnd_le_rightEnd u) hRu_lt_Rv)⟩
                · rw [hz]; exact D.mem_bag_leftEnd u
              have hy_in_conf : y ∈ pw3Conflict1 D v prev v' := by
                unfold pw3Conflict1; rw [hpu]; dsimp only
                apply Finset.mem_union_left; apply Finset.mem_union_right
                rw [if_pos ⟨hS_sub, hS_card⟩]
                exact Finset.mem_sdiff.mpr ⟨D.mem_bag_iff.mpr ⟨le_of_lt hLy_lt_Lu, hLu_le_Ry⟩, hy_not_S⟩
              exact hy_notB (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨v', hv'_in_bag, hy_in_conf⟩))
            · have hLu_le_Ly : D.leftEnd u ≤ D.leftEnd y := le_of_not_gt hLy_lt_Lu
              have hRu_lt_Ry : D.rightEnd u < D.rightEnd y := by
                by_contra hge; exact hnot_sub ⟨hLu_le_Ly, le_of_not_gt hge⟩
              have hS_sub : ({v', v, u} : Finset α) ⊆ D.bag (D.rightEnd u) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with hz | hz | hz
                · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLv'u (D.leftEnd_le_rightEnd u)),
                    le_of_lt hRv'u⟩
                · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLvy hLy_le_Ru),
                    le_of_lt hRu_lt_Rv⟩
                · rw [hz]; exact D.mem_bag_rightEnd u
              have hy_in_conf : y ∈ pw3Conflict1 D v prev v' := by
                unfold pw3Conflict1; rw [hpu]; dsimp only
                apply Finset.mem_union_right
                rw [if_pos ⟨hS_sub, hS_card⟩]
                exact Finset.mem_sdiff.mpr ⟨D.mem_bag_iff.mpr ⟨hLy_le_Ru, le_of_lt hRu_lt_Ry⟩, hy_not_S⟩
              exact hy_notB (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨v', hv'_in_bag, hy_in_conf⟩))
        rw [hy]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro w u hwu
          by_cases hwv : w = v
          · subst hwv
            simp only [Function.update_self, Option.some.injEq] at hwu
            subst hwu
            exact ⟨hv_spec.1, by omega, hvy_adj, hy_not_bnd, hy_rank⟩
          · rw [Function.update_of_ne hwv] at hwu
            have := h_ok w u hwu
            exact ⟨this.1, by omega, this.2.2⟩
        · intro w hw0 hwdeg hwlt
          by_cases hwv : w = v
          · subst hwv; simp
          · rw [Function.update_of_ne hwv]
            have hne_t : (D.leftEnd w).val ≠ t := fun hEq ↦ hwv
              (D.same_level_leftEnd_inj id (by omega) (Fin.ext (by omega)))
            exact h_cov w hw0 hwdeg (by omega)
        · intro v₁ v₂ u₁ u₂ h1 h2 hne
          by_cases hv1 : v₁ = v
          · subst hv1
            simp only [Function.update_self, Option.some.injEq] at h1; subst h1
            rw [Function.update_of_ne (Ne.symm hne)] at h2
            exact (h_no_conf v₂ u₂ h2).1
          · rw [Function.update_of_ne hv1] at h1
            by_cases hv2 : v₂ = v
            · subst hv2
              simp only [Function.update_self, Option.some.injEq] at h2; subst h2
              exact (h_no_conf v₁ u₁ h1).1.symm
            · rw [Function.update_of_ne hv2] at h2
              exact h_inj v₁ v₂ u₁ u₂ h1 h2 hne
        · intro v₁ v₂ u₁ u₂ h1 h2 hd1 hd2
          by_cases hv1 : v₁ = v
          · subst hv1
            simp only [Function.update_self, Option.some.injEq] at h1; subst h1
            by_cases hv2 : v₂ = v
            · subst hv2
              simp only [Function.update_self, Option.some.injEq] at h2; subst h2
              exact G.loopless y
            · rw [Function.update_of_ne hv2] at h2
              exact (h_no_conf v₂ u₂ h2).2 hd1 hd2
          · rw [Function.update_of_ne hv1] at h1
            by_cases hv2 : v₂ = v
            · subst hv2
              simp only [Function.update_self, Option.some.injEq] at h2; subst h2
              exact fun hadj ↦ (h_no_conf v₁ u₁ h1).2 hd2 hd1 hadj.symm
            · rw [Function.update_of_ne hv2] at h2
              exact h_ind v₁ v₂ u₁ u₂ h1 h2 hd1 hd2
      · refine ⟨fun w u hwu ↦ ?_, fun w hw0 hwdeg hwlt ↦ ?_, h_inj, h_ind⟩
        · have := h_ok w u hwu; exact ⟨this.1, by omega, this.2.2⟩
        · have hne_t : (D.leftEnd w).val ≠ t := fun hEq ↦ h ⟨w, hw0, hwdeg, hEq⟩
          exact h_cov w hw0 hwdeg (by omega)
  -- Final Step 1 map
  let pk1 := pw3Step1 D id p D.numBags
  rcases hstep1 D.numBags with ⟨h1_ok, h1_cov, h1_inj, h1_ind⟩
  let isPicked1 : α → Prop := fun u ↦ ∃ v, pk1 v = some u
  have h1_target_anc : ∀ v u, pk1 v = some u → 1 ≤ (D.anc id u).card := by
    intro v u hvu
    have hok := h1_ok v u hvu
    have ⟨hL, hR⟩ := D.strict_inside_of_adj_not_mem_bnd hok.2.2.1 hok.2.2.2.1
    have hprec : D.prec id u v := D.prec_of_strict_inside id hL hR
    exact Finset.card_pos.mpr ⟨v, (D.mem_anc_iff id).mpr hprec⟩
  -- Helper: if `v ∈ D_0` and `x ∈ D_1` have intersecting intervals and `v ∉ D.anc id x`,
  -- then `v` sits in `bag(leftEnd x) \ {p0, x}` (with `rightEnd v < rightEnd x`) or
  -- `bag(rightEnd x) \ {p0, x}` (with `leftEnd x < leftEnd v`).
  have hd0_pos : ∀ {v x p0 : α},
      (D.anc id v).card = 0 → (D.anc id x).card = 1 → p0 ∈ D.anc id x →
      D.leftEnd v ≤ D.rightEnd x → D.leftEnd x ≤ D.rightEnd v →
      v = p0 ∨
      (v ∈ (D.bag (D.leftEnd x)) \ {p0, x} ∧ D.rightEnd v < D.rightEnd x) ∨
      (v ∈ (D.bag (D.rightEnd x)) \ {p0, x} ∧ D.leftEnd x < D.leftEnd v) := by
    intro v x p0 hv0 hx1 hp0 hLv_Rx hLx_Rv
    by_cases hvp0 : v = p0
    · exact Or.inl hvp0
    · have hvx : v ≠ x := fun h ↦ by subst h; omega
      have hv_not_pair : v ∉ ({p0, x} : Finset α) := by simp [hvp0, hvx]
      have hanc_eq : D.anc id x = {p0} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hx1
        rw [ha] at hp0 ⊢
        simp only [Finset.mem_singleton] at hp0
        rw [hp0]
      have hnot_v_anc_x : ¬ D.prec id x v := by
        intro hpr
        have hmem : v ∈ D.anc id x := (D.mem_anc_iff id).mpr hpr
        rw [hanc_eq, Finset.mem_singleton] at hmem
        exact hvp0 hmem
      have hnot_x_anc_v : ¬ D.prec id v x := fun hpr ↦ by
        have := Finset.card_pos.mpr ⟨x, (D.mem_anc_iff id).mpr hpr⟩; omega
      -- So neither `I(x) ⊆ I(v)` nor `I(v) ⊆ I(x)`!
      have hnot_x_sub_v : ¬ (D.leftEnd v ≤ D.leftEnd x ∧ D.rightEnd x ≤ D.rightEnd v) := by
        intro ⟨hL, hR⟩
        by_cases hEq : D.leftEnd v = D.leftEnd x ∧ D.rightEnd v = D.rightEnd x
        · have hid_ne : (id x).val ≠ (id v).val := fun h ↦ hvx (id.injective (Fin.ext h)).symm
          rcases lt_or_gt_of_ne hid_ne with hlt | hgt
          · exact hnot_v_anc_x ⟨hL, hR, Or.inr hlt⟩
          · exact hnot_x_anc_v ⟨le_of_eq hEq.1.symm, le_of_eq hEq.2, Or.inr hgt⟩
        · have hne_or : D.leftEnd x ≠ D.leftEnd v ∨ D.rightEnd x ≠ D.rightEnd v := by
            by_contra h'
            push_neg at h'
            exact hEq ⟨h'.1.symm, h'.2.symm⟩
          exact hnot_v_anc_x ⟨hL, hR, Or.inl hne_or⟩
      by_cases hL : D.leftEnd v ≤ D.leftEnd x
      · right; left
        have hRv_lt : D.rightEnd v < D.rightEnd x := by
          by_contra hge; exact hnot_x_sub_v ⟨hL, le_of_not_gt hge⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨D.mem_bag_iff.mpr ⟨hL, hLx_Rv⟩, hv_not_pair⟩, hRv_lt⟩
      · right; right
        have hLx_lt : D.leftEnd x < D.leftEnd v := lt_of_not_ge hL
        have hRx_le : D.rightEnd x ≤ D.rightEnd v := by
          by_contra hlt
          exact hnot_x_anc_v ⟨le_of_lt hLx_lt, le_of_lt (lt_of_not_ge hlt),
            Or.inl (Or.inl (ne_of_lt hLx_lt).symm)⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨D.mem_bag_iff.mpr ⟨hLv_Rx, hRx_le⟩, hv_not_pair⟩, hLx_lt⟩
  -- Step 2 (`D_1`) invariant by induction on `t : ℕ`.
  have hstep2 : ∀ t : ℕ,
      let pk2 := pw3Step2 D id p pk1 t
      (∀ x y, pk2 x = some y →
        (D.anc id x).card = 1 ∧ ¬ isPicked1 x ∧ (D.leftEnd x).val < t ∧
        G.Adj x y ∧ y ∉ D.bnd x ∧ p.rank x y ≤ 13) ∧
      (∀ x, (D.anc id x).card = 1 → 13 ≤ G.degree x → ¬ isPicked1 x →
        (D.leftEnd x).val < t → (pk2 x).isSome) ∧
      (∀ x y v u, pk2 x = some y → pk1 v = some u →
        y ≠ u ∧ (3 < G.degree y → 3 < G.degree u → ¬ G.Adj y u)) ∧
      (∀ x₁ x₂ y₁ y₂, pk2 x₁ = some y₁ → pk2 x₂ = some y₂ → x₁ ≠ x₂ → y₁ ≠ y₂) ∧
      (∀ x₁ x₂ y₁ y₂, pk2 x₁ = some y₁ → pk2 x₂ = some y₂ →
        3 < G.degree y₁ → 3 < G.degree y₂ → ¬ G.Adj y₁ y₂) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun _ _ h ↦ by simp [pw3Step2] at h, fun _ _ _ _ hlt ↦ by omega,
              fun _ _ _ _ h ↦ by simp [pw3Step2] at h, fun _ _ _ _ h ↦ by simp [pw3Step2] at h,
              fun _ _ _ _ h ↦ by simp [pw3Step2] at h⟩
    | succ t ih =>
      rcases ih with ⟨h2_ok, h2_cov, h2_vs1, h2_inj, h2_ind⟩
      dsimp only [pw3Step2]
      split_ifs with h
      · set prev := pw3Step2 D id p pk1 t
        set x := Classical.choose h
        have hx_spec : (D.anc id x).card = 1 ∧ 13 ≤ G.degree x ∧
            (¬ ∃ v, pk1 v = some x) ∧ (D.leftEnd x).val = t :=
          Classical.choose_spec h
        have hx_not_pk1 : ¬ isPicked1 x := hx_spec.2.2.1
        have hne : (D.anc id x).Nonempty := Finset.card_pos.mp (by omega : 0 < (D.anc id x).card)
        set p0 := Classical.choose hne
        have hp0 : p0 ∈ D.anc id x := Classical.choose_spec hne
        have hp0_ne_x : p0 ≠ x := fun h ↦ D.not_mem_anc_self id x (h ▸ hp0)
        have hp0_prec : D.prec id x p0 := (D.mem_anc_iff id).mp hp0
        have hp0_L : D.leftEnd p0 ≤ D.leftEnd x := hp0_prec.1
        have hp0_R : D.rightEnd x ≤ D.rightEnd p0 := hp0_prec.2.1
        set B := pw3Forb2 D x p0 pk1 prev
        have hB_card : B.card ≤ 12 := pw3Forb2_card_le_twelve D id hx_spec.1 hp0 pk1 prev
        obtain ⟨y, hy⟩ := minRank_sdiff_isSome_of_degree p x B (by omega)
        have hy_mem : y ∈ (G.neighborFinset x) \ B := minRank_mem p x hy
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy_mem
        obtain ⟨hxy_adj, hy_notB⟩ := hy_mem
        have hy_not_bnd : y ∉ D.bnd x := fun hm ↦ hy_notB
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
        have ⟨hLxy, hRxy⟩ := D.strict_inside_of_adj_not_mem_bnd hxy_adj hy_not_bnd
        have hy_rank : p.rank x y ≤ 13 := le_trans (rank_minRank_sdiff_le p x B hy) (by omega)
        have hy_ne_x : y ≠ x := (G.ne_of_adj hxy_adj).symm
        have hy_ne_p0 : y ≠ p0 := fun h ↦ hy_not_bnd (D.mem_bnd_iff.mpr ⟨h ▸ hp0_ne_x,
          Or.inl (h ▸ D.anc_subset_bag_of_mem id (D.mem_bag_leftEnd x) (Finset.mem_insert_of_mem hp0))⟩)
        have hA_card : ({p0, x} : Finset α).card = 2 := Finset.card_pair hp0_ne_x
        have hA_bag : ∀ s, y ∈ D.bag s → ({p0, x} : Finset α) ⊆ D.bag s := by
          intro s hs
          have ⟨hs1, hs2⟩ := D.mem_bag_iff.mp hs
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact D.mem_bag_iff.mpr ⟨le_trans hp0_L (le_of_lt (lt_of_lt_of_le hLxy hs1)),
              le_trans (le_of_lt (lt_of_le_of_lt hs2 hRxy)) hp0_R⟩
          · exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLxy hs1),
              le_of_lt (lt_of_le_of_lt hs2 hRxy)⟩
        set comb : α → Option α := fun v ↦ match pk1 v with | some u => some u | none => prev v
        -- Helper for left-boundary source `src ∈ bag(leftEnd x) \ {p0, x}` with `rightEnd src < rightEnd x`
        -- and `comb src = some u`, `I(u) ⊂ I(src)`:
        have h_left_src : ∀ src u,
            src ∈ (D.bag (D.leftEnd x)) \ {p0, x} → D.rightEnd src < D.rightEnd x →
            comb src = some u → G.Adj src u → u ∉ D.bnd src →
            y ≠ u ∧ (3 < G.degree y → 3 < G.degree u → ¬ G.Adj y u) := by
          intro src u hsrc_mem hRsrc_lt hcomb hsrcu hu_not_bnd
          have ⟨hLsrcu, hRsrcu⟩ := D.strict_inside_of_adj_not_mem_bnd hsrcu hu_not_bnd
          have hRu_lt_Rx : D.rightEnd u < D.rightEnd x := lt_trans hRsrcu hRsrc_lt
          have hsrc_bag : src ∈ D.bag (D.leftEnd x) := (Finset.mem_sdiff.mp hsrc_mem).1
          have hsrc_not_pair : src ∉ ({p0, x} : Finset α) := (Finset.mem_sdiff.mp hsrc_mem).2
          have hsrc_ne_p0 : src ≠ p0 := by simp [Finset.mem_insert, Finset.mem_singleton] at hsrc_not_pair; exact hsrc_not_pair.1
          have hsrc_ne_x : src ≠ x := by simp [Finset.mem_insert, Finset.mem_singleton] at hsrc_not_pair; exact hsrc_not_pair.2
          have hLsrc_le_Lx : D.leftEnd src ≤ D.leftEnd x := (D.mem_bag_iff.mp hsrc_bag).1
          constructor
          · intro hyu; subst hyu
            have hy_in_conf : y ∈ pw3Conflict2Left D x p0 comb src := by
              unfold pw3Conflict2Left; rw [hcomb]; dsimp only
              rw [if_pos hy_not_bnd]; exact Finset.mem_singleton_self y
            exact hy_notB (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨src, hsrc_mem, hy_in_conf⟩)))
          · intro hdy hdu hyu_adj
            -- First show `u ∈ D.bnd x`: otherwise `{p0, x, src}` stays alive throughout `I(u)`,
            -- forcing `G.degree u ≤ 3`, contradicting `3 < G.degree u`!
            have hu_in_bnd : u ∈ D.bnd x := by
              by_contra hu_not_bndx
              have hLx_lt_Lu : D.leftEnd x < D.leftEnd u := by
                by_contra hle
                have hu_ne_x : u ≠ x := fun h ↦ lt_irrefl _ (h ▸ hRu_lt_Rx)
                exact hu_not_bndx (D.mem_bnd_iff.mpr ⟨hu_ne_x,
                  Or.inl (D.mem_bag_iff.mpr ⟨le_of_not_gt hle,
                    le_trans (le_of_lt hLxy) (D.adj_leftEnd_le_rightEnd hyu_adj)⟩)⟩)
              have hu_ne_x : u ≠ x := fun h ↦ lt_irrefl _ (h ▸ hRu_lt_Rx)
              have hu_ne_p0 : u ≠ p0 := fun h ↦ lt_irrefl _ (lt_of_lt_of_le (h ▸ hRu_lt_Rx) hp0_R)
              have hu_ne_src : u ≠ src := (G.ne_of_adj hsrcu).symm
              have hT_card : ({p0, x, src} : Finset α).card = 3 :=
                card_triple_of_ne hp0_ne_x hsrc_ne_p0.symm hsrc_ne_x.symm
              have hu_not_T : u ∉ ({p0, x, src} : Finset α) := by
                simp [hu_ne_p0, hu_ne_x, hu_ne_src]
              have hbag_u : ∀ s, u ∈ D.bag s → ({p0, x, src} : Finset α) ⊆ D.bag s := by
                intro s hs
                have ⟨hs1, hs2⟩ := D.mem_bag_iff.mp hs
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact D.mem_bag_iff.mpr ⟨le_trans hp0_L (le_of_lt (lt_of_lt_of_le hLx_lt_Lu hs1)),
                    le_trans (le_of_lt (lt_of_le_of_lt hs2 hRu_lt_Rx)) hp0_R⟩
                · exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLx_lt_Lu hs1),
                    le_of_lt (lt_of_le_of_lt hs2 hRu_lt_Rx)⟩
                · exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLsrcu hs1),
                    le_of_lt (lt_of_le_of_lt hs2 hRsrcu)⟩
              have := D.degree_le_of_full_bag hu_not_T hT_card hbag_u
              omega
            -- Since `u ∈ D.bnd x` and `rightEnd u < rightEnd x`, `leftEnd u ≤ leftEnd x < leftEnd y`.
            have hLu_le_Lx : D.leftEnd u ≤ D.leftEnd x := by
              rcases (D.mem_bnd_iff.mp hu_in_bnd).2 with hL | hR
              · exact (D.mem_bag_iff.mp hL).1
              · exact absurd (lt_of_lt_of_le hRu_lt_Rx (D.mem_bag_iff.mp hR).2) (lt_irrefl _)
            have hu_ne_x : u ≠ x := fun h ↦ lt_irrefl _ (h ▸ hRu_lt_Rx)
            have hu_ne_p0 : u ≠ p0 := fun h ↦ lt_irrefl _ (lt_of_lt_of_le (h ▸ hRu_lt_Rx) hp0_R)
            have hu_not_A : u ∉ ({p0, x} : Finset α) := by simp [hu_ne_p0, hu_ne_x]
            have hy_not_A : y ∉ ({p0, x} : Finset α) := by simp [hy_ne_p0, hy_ne_x]
            have hconf := D.conflict_endpoint_of_high_degree hA_card (by omega)
              hu_not_A hy_not_A (G.ne_of_adj hyu_adj) hA_bag hyu_adj hdy
            rcases hconf with ⟨hLy_le_Lu, _, _⟩ | ⟨hLy_le_Ru, hRu_le_Ry, hy_sdiff⟩
            · exact absurd (lt_of_le_of_lt hLu_le_Lx hLxy) (not_lt_of_ge hLy_le_Lu)
            · have hS_card : ({u, p0, x} : Finset α).card = 3 :=
                card_triple_of_ne hu_ne_p0 hu_ne_x hp0_ne_x
              have hS_sub : ({u, p0, x} : Finset α) ⊆ D.bag (D.rightEnd u) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with hz | hz | hz
                · rw [hz]; exact D.mem_bag_rightEnd u
                · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_trans hp0_L (le_of_lt (lt_of_lt_of_le hLxy hLy_le_Ru)),
                    le_trans (le_of_lt hRu_lt_Rx) hp0_R⟩
                · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLxy hLy_le_Ru),
                    le_of_lt hRu_lt_Rx⟩
              have hy_in_conf : y ∈ pw3Conflict2Left D x p0 comb src := by
                unfold pw3Conflict2Left; rw [hcomb]; dsimp only
                rw [if_neg (not_not.mpr hu_in_bnd), if_pos ⟨hS_sub, hS_card⟩]
                exact hy_sdiff
              exact hy_notB (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨src, hsrc_mem, hy_in_conf⟩)))
        -- Check no conflict with any `pk1 v = some u`:
        have h_no_conf1 : ∀ v u, pk1 v = some u →
            y ≠ u ∧ (3 < G.degree y → 3 < G.degree u → ¬ G.Adj y u) := by
          intro v u hvu
          have hok1 := h1_ok v u hvu
          have ⟨hLvu, hRvu⟩ := D.strict_inside_of_adj_not_mem_bnd hok1.2.2.1 hok1.2.2.2.1
          -- Only care when `I(v)` intersects `I(x)` (if `y = u` or `G.Adj y u`, `I(v) ∩ I(x) ≠ ∅`).
          have h_if_overlap : D.leftEnd v ≤ D.rightEnd x → D.leftEnd x ≤ D.rightEnd v →
              y ≠ u ∧ (3 < G.degree y → 3 < G.degree u → ¬ G.Adj y u) := by
            intro hLv_Rx hLx_Rv
            rcases hd0_pos hok1.1 hx_spec.1 hp0 hLv_Rx hLx_Rv with rfl | ⟨hLmem, hRv_lt⟩ | ⟨hRmem, hLx_lt⟩
            · -- `v = p0`
              have hu_ne_p0 : u ≠ p0 := (G.ne_of_adj hok1.2.2.1).symm
              have hu_ne_x : u ≠ x := fun h ↦ hx_not_pk1 ⟨p0, h ▸ hvu⟩
              constructor
              · intro hyu; subst hyu
                have hy_in_conf : y ∈ pw3Conflict2Anc D x p0 pk1 := by
                  unfold pw3Conflict2Anc; rw [hvu]; dsimp only
                  apply Finset.mem_union_left; apply Finset.mem_union_left
                  rw [if_pos hy_not_bnd]; exact Finset.mem_singleton_self y
                exact hy_notB (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ hy_in_conf)))
              · intro hdy _hdu hyu_adj
                have hu_not_A : u ∉ ({p0, x} : Finset α) := by simp [hu_ne_p0, hu_ne_x]
                have hy_not_A : y ∉ ({p0, x} : Finset α) := by simp [hy_ne_p0, hy_ne_x]
                have hS_card : ({u, p0, x} : Finset α).card = 3 :=
                  card_triple_of_ne hu_ne_p0 hu_ne_x hp0_ne_x
                have hconf := D.conflict_endpoint_of_high_degree hA_card (by omega)
                  hu_not_A hy_not_A (G.ne_of_adj hyu_adj) hA_bag hyu_adj hdy
                rcases hconf with ⟨hLy_Lu, hLu_Ry, hy_sdiff⟩ | ⟨hLy_Ru, hRu_Ry, hy_sdiff⟩
                · have hS_sub : ({u, p0, x} : Finset α) ⊆ D.bag (D.leftEnd u) := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with hz | hz | hz
                    · rw [hz]; exact D.mem_bag_leftEnd u
                    · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt hLvu, le_of_lt (lt_of_le_of_lt (D.leftEnd_le_rightEnd u) hRvu)⟩
                    · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLxy hLy_Lu),
                        le_of_lt (lt_of_le_of_lt hLu_Ry hRxy)⟩
                  have hy_in_conf : y ∈ pw3Conflict2Anc D x p0 pk1 := by
                    unfold pw3Conflict2Anc; rw [hvu]; dsimp only
                    apply Finset.mem_union_left; apply Finset.mem_union_right
                    rw [if_pos ⟨hS_sub, hS_card⟩]; exact hy_sdiff
                  exact hy_notB (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ hy_in_conf)))
                · have hS_sub : ({u, p0, x} : Finset α) ⊆ D.bag (D.rightEnd u) := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with hz | hz | hz
                    · rw [hz]; exact D.mem_bag_rightEnd u
                    · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLvu (D.leftEnd_le_rightEnd u)),
                        le_of_lt hRvu⟩
                    · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLxy hLy_Ru),
                        le_of_lt (lt_of_le_of_lt hRu_Ry hRxy)⟩
                  have hy_in_conf : y ∈ pw3Conflict2Anc D x p0 pk1 := by
                    unfold pw3Conflict2Anc; rw [hvu]; dsimp only
                    apply Finset.mem_union_right
                    rw [if_pos ⟨hS_sub, hS_card⟩]; exact hy_sdiff
                  exact hy_notB (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ hy_in_conf)))
            · -- `v ∈ bag(leftEnd x) \ {p0, x}`
              have hcomb_v : comb v = some u := by simp [comb, hvu]
              exact h_left_src v u hLmem hRv_lt hcomb_v hok1.2.2.1 hok1.2.2.2.1
            · -- `v ∈ bag(rightEnd x) \ {p0, x}` (symmetric right-boundary case)
              have hLx_lt_Lu : D.leftEnd x < D.leftEnd u := lt_trans hLx_lt hLvu
              have hv_not_pair : v ∉ ({p0, x} : Finset α) := (Finset.mem_sdiff.mp hRmem).2
              have hv_ne_p0 : v ≠ p0 := by simp [Finset.mem_insert, Finset.mem_singleton] at hv_not_pair; exact hv_not_pair.1
              have hv_ne_x : v ≠ x := by simp [Finset.mem_insert, Finset.mem_singleton] at hv_not_pair; exact hv_not_pair.2
              constructor
              · intro hyu; subst hyu
                have hy_in_conf : y ∈ pw3Conflict2Right D x p0 pk1 v := by
                  unfold pw3Conflict2Right; rw [hvu]; dsimp only
                  rw [if_pos hy_not_bnd]; exact Finset.mem_singleton_self y
                exact hy_notB (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨v, hRmem, hy_in_conf⟩))
              · intro hdy hdu hyu_adj
                have hu_in_bnd : u ∈ D.bnd x := by
                  by_contra hu_not_bndx
                  have hRu_lt_Rx : D.rightEnd u < D.rightEnd x := by
                    by_contra hle
                    have hu_ne_x : u ≠ x := fun h ↦ lt_irrefl _ (h ▸ hLx_lt_Lu)
                    exact hu_not_bndx (D.mem_bnd_iff.mpr ⟨hu_ne_x,
                      Or.inr (D.mem_bag_iff.mpr ⟨le_trans (D.adj_leftEnd_le_rightEnd hyu_adj.symm)
                        (le_of_lt hRxy), le_of_not_gt hle⟩)⟩)
                  have hu_ne_x : u ≠ x := fun h ↦ lt_irrefl _ (h ▸ hLx_lt_Lu)
                  have hu_ne_p0 : u ≠ p0 := fun h ↦ lt_irrefl _ (lt_of_le_of_lt hp0_L (h ▸ hLx_lt_Lu))
                  have hu_ne_v : u ≠ v := (G.ne_of_adj hok1.2.2.1).symm
                  have hT_card : ({p0, x, v} : Finset α).card = 3 :=
                    card_triple_of_ne hp0_ne_x hv_ne_p0.symm hv_ne_x.symm
                  have hu_not_T : u ∉ ({p0, x, v} : Finset α) := by
                    simp [hu_ne_p0, hu_ne_x, hu_ne_v]
                  have hbag_u : ∀ s, u ∈ D.bag s → ({p0, x, v} : Finset α) ⊆ D.bag s := by
                    intro s hs
                    have ⟨hs1, hs2⟩ := D.mem_bag_iff.mp hs
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl
                    · exact D.mem_bag_iff.mpr ⟨le_trans hp0_L (le_of_lt (lt_of_lt_of_le hLx_lt_Lu hs1)),
                        le_trans (le_of_lt (lt_of_le_of_lt hs2 hRu_lt_Rx)) hp0_R⟩
                    · exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLx_lt_Lu hs1),
                        le_of_lt (lt_of_le_of_lt hs2 hRu_lt_Rx)⟩
                    · exact D.mem_bag_iff.mpr ⟨le_of_lt (lt_of_lt_of_le hLvu hs1),
                        le_of_lt (lt_of_le_of_lt hs2 hRvu)⟩
                  have := D.degree_le_of_full_bag hu_not_T hT_card hbag_u
                  omega
                have hRx_le_Ru : D.rightEnd x ≤ D.rightEnd u := by
                  rcases (D.mem_bnd_iff.mp hu_in_bnd).2 with hL | hR
                  · exact absurd (lt_of_lt_of_le hLx_lt_Lu (D.mem_bag_iff.mp hL).1 |> fun h ↦
                      lt_irrefl _ h) (fun h ↦ h)
                  · exact (D.mem_bag_iff.mp hR).2
                have hu_ne_x : u ≠ x := fun h ↦ lt_irrefl _ (h ▸ hLx_lt_Lu)
                have hu_ne_p0 : u ≠ p0 := fun h ↦ lt_irrefl _ (lt_of_le_of_lt hp0_L (h ▸ hLx_lt_Lu))
                have hu_not_A : u ∉ ({p0, x} : Finset α) := by simp [hu_ne_p0, hu_ne_x]
                have hy_not_A : y ∉ ({p0, x} : Finset α) := by simp [hy_ne_p0, hy_ne_x]
                have hconf := D.conflict_endpoint_of_high_degree hA_card (by omega)
                  hu_not_A hy_not_A (G.ne_of_adj hyu_adj) hA_bag hyu_adj hdy
                rcases hconf with ⟨hLy_Lu, hLu_Ry, hy_sdiff⟩ | ⟨_, hRu_Ry, _⟩
                · have hS_card : ({u, p0, x} : Finset α).card = 3 :=
                    card_triple_of_ne hu_ne_p0 hu_ne_x hp0_ne_x
                  have hS_sub : ({u, p0, x} : Finset α) ⊆ D.bag (D.leftEnd u) := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with hz | hz | hz
                    · rw [hz]; exact D.mem_bag_leftEnd u
                    · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_trans hp0_L (le_of_lt hLx_lt_Lu),
                        le_trans (le_of_lt (lt_of_le_of_lt hLu_Ry hRxy)) hp0_R⟩
                    · rw [hz]; exact D.mem_bag_iff.mpr ⟨le_of_lt hLx_lt_Lu,
                        le_of_lt (lt_of_le_of_lt hLu_Ry hRxy)⟩
                  have hy_in_conf : y ∈ pw3Conflict2Right D x p0 pk1 v := by
                    unfold pw3Conflict2Right; rw [hvu]; dsimp only
                    rw [if_neg (not_not.mpr hu_in_bnd), if_pos ⟨hS_sub, hS_card⟩]
                    exact hy_sdiff
                  exact hy_notB (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨v, hRmem, hy_in_conf⟩))
                · exact absurd (lt_of_lt_of_le hRxy hRx_le_Ru) (not_lt_of_ge hRu_Ry)
          constructor
          · intro hyu; subst hyu
            exact (h_if_overlap
              (le_of_lt (lt_trans hLvu (lt_of_le_of_lt (D.leftEnd_le_rightEnd y) hRxy)))
              (le_of_lt (lt_trans hLxy (lt_of_le_of_lt (D.leftEnd_le_rightEnd y) hRvu)))).1 rfl
          · intro hdy hdu hyu_adj
            exact (h_if_overlap
              (le_of_lt (lt_trans hLvu (lt_of_le_of_lt (D.adj_leftEnd_le_rightEnd hyu_adj.symm) hRxy)))
              (le_of_lt (lt_trans hLxy (lt_of_le_of_lt (D.adj_leftEnd_le_rightEnd hyu_adj) hRvu)))).2
              hdy hdu hyu_adj
        -- Check no conflict with any earlier `prev x' = some u`:
        have h_no_conf2 : ∀ x' u, prev x' = some u →
            y ≠ u ∧ (3 < G.degree y → 3 < G.degree u → ¬ G.Adj y u) := by
          intro x' u hx'u
          have hok' := h2_ok x' u hx'u
          have hLx'_lt : D.leftEnd x' < D.leftEnd x := by
            show (D.leftEnd x').val < (D.leftEnd x).val; omega
          have hx'_ne : x' ≠ x := fun h ↦ lt_irrefl _ (h ▸ hLx'_lt)
          have hRx'_lt : D.rightEnd x' < D.rightEnd x :=
            D.same_level_rightEnd_lt_of_leftEnd_lt id (by omega) hLx'_lt
          have hx'_ne_p0 : x' ≠ p0 := fun h ↦ lt_irrefl _ (lt_of_lt_of_le (h ▸ hRx'_lt) hp0_R)
          have ⟨hLx'u, hRx'u⟩ := D.strict_inside_of_adj_not_mem_bnd hok'.2.2.2.1 hok'.2.2.2.2.1
          have hx'_pk1_none : pk1 x' = none := by
            cases h' : pk1 x' with
            | none => rfl
            | some q => have := (h1_ok x' q h').1; omega
          have hcomb_x' : comb x' = some u := by simp [comb, hx'_pk1_none, hx'u]
          have h_if_left_bag : x' ∈ (D.bag (D.leftEnd x)) \ {p0, x} →
              y ≠ u ∧ (3 < G.degree y → 3 < G.degree u → ¬ G.Adj y u) := fun hmem ↦
            h_left_src x' u hmem hRx'_lt hcomb_x' hok'.2.2.2.1 hok'.2.2.2.2.1
          constructor
          · intro hyu; subst hyu
            have hmem : x' ∈ (D.bag (D.leftEnd x)) \ {p0, x} :=
              Finset.mem_sdiff.mpr ⟨D.mem_bag_iff.mpr ⟨le_of_lt hLx'_lt,
                le_of_lt (lt_trans hLxy (lt_of_le_of_lt (D.leftEnd_le_rightEnd y) hRx'u))⟩,
                by simp [hx'_ne_p0, hx'_ne]⟩
            exact (h_if_left_bag hmem).1 rfl
          · intro hdy hdu hyu_adj
            have hmem : x' ∈ (D.bag (D.leftEnd x)) \ {p0, x} :=
              Finset.mem_sdiff.mpr ⟨D.mem_bag_iff.mpr ⟨le_of_lt hLx'_lt,
                le_of_lt (lt_trans hLxy (lt_of_le_of_lt (D.adj_leftEnd_le_rightEnd hyu_adj) hRx'u))⟩,
                by simp [hx'_ne_p0, hx'_ne]⟩
            exact (h_if_left_bag hmem).2 hdy hdu hyu_adj
        rw [hy]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro w z hwz
          by_cases hwx : w = x
          · rw [hwx, Function.update_self] at hwz; cases hwz
            rw [hwx]
            exact ⟨hx_spec.1, hx_not_pk1, by omega, hxy_adj, hy_not_bnd, hy_rank⟩
          · rw [Function.update_of_ne hwx] at hwz
            have := h2_ok w z hwz
            exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩
        · intro w hw1 hwdeg hwnot hwlt
          by_cases hwx : w = x
          · rw [hwx, Function.update_self]; rfl
          · rw [Function.update_of_ne hwx]
            have hne_t : (D.leftEnd w).val ≠ t := fun hEq ↦ hwx
              (D.same_level_leftEnd_inj id (by omega) (Fin.ext (by omega)))
            exact h2_cov w hw1 hwdeg hwnot (by omega)
        · intro w z v u hwz hvu
          by_cases hwx : w = x
          · rw [hwx, Function.update_self] at hwz; cases hwz
            exact h_no_conf1 v u hvu
          · rw [Function.update_of_ne hwx] at hwz
            exact h2_vs1 w z v u hwz hvu
        · intro x₁ x₂ y₁ y₂ h1 h2 hne
          by_cases hx1 : x₁ = x
          · rw [hx1, Function.update_self] at h1; cases h1
            have hx2 : x₂ ≠ x := fun h ↦ hne (hx1.trans h.symm)
            rw [Function.update_of_ne hx2] at h2
            exact (h_no_conf2 x₂ y₂ h2).1
          · rw [Function.update_of_ne hx1] at h1
            by_cases hx2 : x₂ = x
            · rw [hx2, Function.update_self] at h2; cases h2
              exact (h_no_conf2 x₁ y₁ h1).1.symm
            · rw [Function.update_of_ne hx2] at h2
              exact h2_inj x₁ x₂ y₁ y₂ h1 h2 hne
        · intro x₁ x₂ y₁ y₂ h1 h2 hd1 hd2
          by_cases hx1 : x₁ = x
          · rw [hx1, Function.update_self] at h1; cases h1
            by_cases hx2 : x₂ = x
            · rw [hx2, Function.update_self] at h2; cases h2
              exact G.loopless y
            · rw [Function.update_of_ne hx2] at h2
              exact (h_no_conf2 x₂ y₂ h2).2 hd1 hd2
          · rw [Function.update_of_ne hx1] at h1
            by_cases hx2 : x₂ = x
            · rw [hx2, Function.update_self] at h2; cases h2
              exact fun hadj ↦ (h_no_conf2 x₁ y₁ h1).2 hd2 hd1 hadj.symm
            · rw [Function.update_of_ne hx2] at h2
              exact h2_ind x₁ x₂ y₁ y₂ h1 h2 hd1 hd2
      · refine ⟨fun w z hwz ↦ ?_, fun w hw1 hwdeg hwnot hwlt ↦ ?_, h2_vs1, h2_inj, h2_ind⟩
        · have := h2_ok w z hwz; exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩
        · have hne_t : (D.leftEnd w).val ≠ t := fun hEq ↦ h ⟨w, hw1, hwdeg, hwnot, hEq⟩
          exact h2_cov w hw1 hwdeg hwnot (by omega)
  -- Final Step 2 map and combined `pk12`
  let pk2 := pw3Step2 D id p pk1 D.numBags
  rcases hstep2 D.numBags with ⟨h2_ok, h2_cov, h2_vs1, h2_inj, h2_ind⟩
  let isPicked2 : α → Prop := fun u ↦ ∃ x, pk2 x = some u
  have h2_target_anc : ∀ x y, pk2 x = some y → 2 ≤ (D.anc id y).card := by
    intro x y hxy
    have hok := h2_ok x y hxy
    have ⟨hL, hR⟩ := D.strict_inside_of_adj_not_mem_bnd hok.2.2.2.1 hok.2.2.2.2.1
    have hprec : D.prec id y x := D.prec_of_strict_inside id hL hR
    have hlt := D.anc_card_lt_of_prec id hprec
    omega
  let pk12 : α → Option α := fun v ↦
    match pk1 v with
    | some u => some u
    | none => pk2 v
  -- Step 3 (`D_2`): no ordering needed! Each free `w ∈ D_2` with `7 ≤ deg w` picks its best neighbor
  -- outside `D.bnd w ∪ (D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset)` (size `≤ 4 + 2 = 6`).
  let pk3 : α → Option α := fun w ↦
    if (D.anc id w).card = 2 ∧ 7 ≤ G.degree w ∧ ¬ isPicked1 w ∧ ¬ isPicked2 w then
      let B3 := D.bnd w ∪ (D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset)
      minRank p w ((G.neighborFinset w) \ B3)
    else none
  have h3_ok : ∀ w z, pk3 w = some z →
      (D.anc id w).card = 2 ∧ ¬ isPicked1 w ∧ ¬ isPicked2 w ∧ G.Adj w z ∧ z ∉ D.bnd w ∧
      G.neighborFinset z ⊆ insert w (D.anc id w) ∧ G.degree z ≤ 3 ∧
      ¬ isPicked1 z ∧ ¬ isPicked2 z ∧ p.rank w z ≤ 7 := by
    intro w z h
    dsimp only [pk3] at h
    split_ifs at h with hcond
    set B3 := D.bnd w ∪ (D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset)
    have hmem := minRank_mem p w h
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hmem
    have hz_not_bnd : z ∉ D.bnd w := fun hm ↦ hmem.2 (Finset.mem_union_left _ hm)
    have ⟨hz_nbrs, hz_deg⟩ := D.strict_inside_top_level id (by omega) hcond.1 hmem.1 hz_not_bnd
    have hz_not_pk1 : ¬ isPicked1 z := by
      rintro ⟨v, hv⟩
      have hv_mem : v ∈ insert w (D.anc id w) :=
        hz_nbrs ((SimpleGraph.mem_neighborFinset G z v).mpr (h1_ok v z hv).2.2.1.symm)
      rcases Finset.mem_insert.mp hv_mem with hv_eq | hv_anc
      · subst hv_eq; have := (h1_ok v z hv).1; omega
      · exact hmem.2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v, hv_anc, by simp [pk12, hv]⟩))
    have hz_not_pk2 : ¬ isPicked2 z := by
      rintro ⟨x, hx⟩
      have hx_mem : x ∈ insert w (D.anc id w) :=
        hz_nbrs ((SimpleGraph.mem_neighborFinset G z x).mpr (h2_ok x z hx).2.2.2.1.symm)
      rcases Finset.mem_insert.mp hx_mem with hx_eq | hx_anc
      · subst hx_eq; have := (h2_ok x z hx).1; omega
      · have hx_pk1_none : pk1 x = none := by
          cases h' : pk1 x with
          | none => rfl
          | some q => have := (h1_ok x q h').1; have := (h2_ok x z hx).1; omega
        exact hmem.2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, hx_anc, by simp [pk12, hx_pk1_none, hx]⟩))
    have hB3_card : B3.card ≤ 6 := by
      have hbnd : (D.bnd w).card ≤ 4 := by have := D.bnd_card_le id w; omega
      have hbi : ((D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset)).card ≤ 2 := by
        calc ((D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset)).card
            ≤ ∑ a ∈ D.anc id w, (pk12 a).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ D.anc id w, 1 := Finset.sum_le_sum fun a _ ↦ by cases pk12 a <;> simp
          _ = (D.anc id w).card := by simp
          _ = 2 := hcond.1
      have hu := Finset.card_union_le (D.bnd w) ((D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset))
      dsimp only [B3]; omega
    have hz_rank : p.rank w z ≤ 7 := le_trans (rank_minRank_sdiff_le p w B3 h) (by omega)
    exact ⟨hcond.1, hcond.2.2.1, hcond.2.2.2, hmem.1, hz_not_bnd, hz_nbrs, hz_deg,
      hz_not_pk1, hz_not_pk2, hz_rank⟩
  have h3_cov : ∀ w, (D.anc id w).card = 2 → 7 ≤ G.degree w →
      ¬ isPicked1 w → ¬ isPicked2 w → (pk3 w).isSome := by
    intro w hw2 hwdeg hn1 hn2
    dsimp only [pk3]
    rw [if_pos ⟨hw2, hwdeg, hn1, hn2⟩]
    set B3 := D.bnd w ∪ (D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset)
    have hB3_card : B3.card ≤ 6 := by
      have hbnd : (D.bnd w).card ≤ 4 := by have := D.bnd_card_le id w; omega
      have hbi : ((D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset)).card ≤ 2 := by
        calc ((D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset)).card
            ≤ ∑ a ∈ D.anc id w, (pk12 a).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ D.anc id w, 1 := Finset.sum_le_sum fun a _ ↦ by cases pk12 a <;> simp
          _ = (D.anc id w).card := by simp
          _ = 2 := hw2
      have hu := Finset.card_union_le (D.bnd w) ((D.anc id w).biUnion (fun a ↦ (pk12 a).toFinset))
      dsimp only [B3]; omega
    obtain ⟨z, hz⟩ := minRank_sdiff_isSome_of_degree p w B3 (by omega)
    rw [hz]; rfl
  -- Combine `pk1`, `pk2`, `pk3`.
  let pk : α → Option α := fun v ↦
    match pk1 v with
    | some u => some u
    | none =>
      match pk2 v with
      | some u => some u
      | none => pk3 v
  have hpk_cases : ∀ x y, pk x = some y →
      pk1 x = some y ∨ pk2 x = some y ∨ pk3 x = some y := by
    intro x y h
    dsimp only [pk] at h
    cases h1 : pk1 x with
    | some u => rw [h1] at h; exact Or.inl (by simpa using h)
    | none =>
      rw [h1] at h
      cases h2 : pk2 x with
      | some u => rw [h2] at h; exact Or.inr (Or.inl (by simpa using h))
      | none => rw [h2] at h; exact Or.inr (Or.inr h)
  have hpk_disj : ∀ x y, pk x = some y → pk y = none := by
    intro x y h
    rcases hpk_cases x y h with h1 | h2 | h3
    · have hy_anc := h1_target_anc x y h1
      have hy1 : pk1 y = none := by
        cases h' : pk1 y with
        | none => rfl
        | some q => have := (h1_ok y q h').1; omega
      have hy2 : pk2 y = none := by
        cases h' : pk2 y with
        | none => rfl
        | some q => exact absurd ⟨x, h1⟩ (h2_ok y q h').2.1
      have hy3 : pk3 y = none := by
        dsimp only [pk3]; rw [if_neg (fun hc ↦ hc.2.2.1 ⟨x, h1⟩)]
      simp [pk, hy1, hy2, hy3]
    · have hy_anc := h2_target_anc x y h2
      have hy1 : pk1 y = none := by
        cases h' : pk1 y with
        | none => rfl
        | some q => have := (h1_ok y q h').1; omega
      have hy2 : pk2 y = none := by
        cases h' : pk2 y with
        | none => rfl
        | some q => have := (h2_ok y q h').1; omega
      have hy3 : pk3 y = none := by
        dsimp only [pk3]; rw [if_neg (fun hc ↦ hc.2.2.2 ⟨x, h2⟩)]
      simp [pk, hy1, hy2, hy3]
    · have hok3 := h3_ok x y h3
      have hy_deg := hok3.2.2.2.2.2.2.1
      have hy1 : pk1 y = none := by
        cases h' : pk1 y with
        | none => rfl
        | some q =>
          have ⟨hL, hR⟩ := D.strict_inside_of_adj_not_mem_bnd hok3.2.2.2.1 hok3.2.2.2.2.1
          have := D.anc_card_lt_of_prec id (D.prec_of_strict_inside id hL hR)
          have := (h1_ok y q h').1; omega
      have hy2 : pk2 y = none := by
        cases h' : pk2 y with
        | none => rfl
        | some q =>
          have ⟨hL, hR⟩ := D.strict_inside_of_adj_not_mem_bnd hok3.2.2.2.1 hok3.2.2.2.2.1
          have := D.anc_card_lt_of_prec id (D.prec_of_strict_inside id hL hR)
          have := (h2_ok y q h').1; omega
      have hy3 : pk3 y = none := by
        dsimp only [pk3]; rw [if_neg (fun hc ↦ by omega)]
      simp [pk, hy1, hy2, hy3]
  have hpk_inj : ∀ x₁ x₂ y, pk x₁ = some y → pk x₂ = some y → x₁ = x₂ := by
    intro x₁ x₂ y h1 h2
    rcases hpk_cases x₁ y h1 with ha1 | ha2 | ha3 <;>
    rcases hpk_cases x₂ y h2 with hb1 | hb2 | hb3
    · by_contra hne; exact h1_inj x₁ x₂ y y ha1 hb1 hne rfl
    · exact absurd rfl (h2_vs1 x₂ y x₁ y hb2 ha1).1.symm
    · exact absurd ⟨x₁, ha1⟩ (h3_ok x₂ y hb3).2.2.2.2.2.2.2.1
    · exact absurd rfl (h2_vs1 x₁ y x₂ y ha2 hb1).1
    · by_contra hne; exact h2_inj x₁ x₂ y y ha2 hb2 hne rfl
    · exact absurd ⟨x₁, ha2⟩ (h3_ok x₂ y hb3).2.2.2.2.2.2.2.2.1
    · exact absurd ⟨x₂, hb1⟩ (h3_ok x₁ y ha3).2.2.2.2.2.2.2.1
    · exact absurd ⟨x₂, hb2⟩ (h3_ok x₁ y ha3).2.2.2.2.2.2.2.2.1
    · have hok1 := h3_ok x₁ y ha3
      have hok2 := h3_ok x₂ y hb3
      have hx2_mem : x₂ ∈ insert x₁ (D.anc id x₁) :=
        hok1.2.2.2.2.2.1 ((SimpleGraph.mem_neighborFinset G y x₂).mpr hok2.2.2.2.1.symm)
      rcases Finset.mem_insert.mp hx2_mem with hEq | hx2_anc
      · exact hEq.symm
      · have hlt := D.anc_card_lt_of_prec id ((D.mem_anc_iff id).mp hx2_anc); omega
  have hpk_adj : ∀ x y, pk x = some y → G.Adj x y := by
    intro x y h
    rcases hpk_cases x y h with h1 | h2 | h3
    · exact (h1_ok x y h1).2.2.1
    · exact (h2_ok x y h2).2.2.2.1
    · exact (h3_ok x y h3).2.2.2.1
  let μ := matchingOfPick pk hpk_disj hpk_inj
  have hμ : IsAcceptable G μ := matchingOfPick_isAcceptable G pk hpk_disj hpk_inj hpk_adj
  -- Verify `p.IsKStable 16 μ`: every vertex outside `{u : 3 < deg u ∧ (isPicked1 u ∨ isPicked2 u)}`
  -- has rank `≤ 16`, and that set is independent!
  refine ⟨μ, hμ, fun u v hblk ↦ ?_⟩
  have hrank_gt : ∀ w, 16 < p.rank w (μ.val w) →
      3 < G.degree w ∧ (isPicked1 w ∨ isPicked2 w) := by
    intro w hgt
    have hdeg_ge : 16 ≤ G.degree w := by
      by_contra hlt
      have := rank_le_of_degree_lt p hμ (u := w) (k := 16) (by omega)
      omega
    have hanc_le := D.anc_card_le id w
    have hanc_lt3 : (D.anc id w).card < 3 := by
      by_contra hge
      have := D.degree_le_of_anc_card_eq id (y := w) (by omega)
      omega
    have hcases : (D.anc id w).card = 0 ∨ (D.anc id w).card = 1 ∨ (D.anc id w).card = 2 := by omega
    rcases hcases with hw0 | hw1 | hw2
    · have hsome := h1_cov w hw0 hdeg_ge (D.leftEnd w).isLt
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
      have hpk1_w : pk1 w = some z := hz
      have hpk_w : pk w = some z := by simp [pk, hpk1_w]
      have hmu_w : μ.val w = z := (matchingOfPick_val_of_some pk hpk_disj hpk_inj hpk_w).1
      have hrz := (h1_ok w z hz).2.2.2.2
      rw [hmu_w] at hgt; omega
    · by_cases hp1 : isPicked1 w
      · exact ⟨by omega, Or.inl hp1⟩
      · have hsome := h2_cov w hw1 (by omega) hp1 (D.leftEnd w).isLt
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
        have hpk1_w : pk1 w = none := by
          cases h' : pk1 w with
          | none => rfl
          | some q => have := (h1_ok w q h').1; omega
        have hpk2_w : pk2 w = some z := hz
        have hpk_w : pk w = some z := by simp [pk, hpk1_w, hpk2_w]
        have hmu_w : μ.val w = z := (matchingOfPick_val_of_some pk hpk_disj hpk_inj hpk_w).1
        have hrz := (h2_ok w z hz).2.2.2.2.2
        rw [hmu_w] at hgt; omega
    · by_cases hp1 : isPicked1 w
      · exact ⟨by omega, Or.inl hp1⟩
      · by_cases hp2 : isPicked2 w
        · exact ⟨by omega, Or.inr hp2⟩
        · have hsome := h3_cov w hw2 (by omega) hp1 hp2
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hsome
          have hpk1_w : pk1 w = none := by
            cases h' : pk1 w with
            | none => rfl
            | some q => have := (h1_ok w q h').1; omega
          have hpk2_w : pk2 w = none := by
            cases h' : pk2 w with
            | none => rfl
            | some q => have := (h2_ok w q h').1; omega
          have hpk_w : pk w = some z := by simp [pk, hpk1_w, hpk2_w, hz]
          have hmu_w : μ.val w = z := (matchingOfPick_val_of_some pk hpk_disj hpk_inj hpk_w).1
          have hrz := (h3_ok w z hz).2.2.2.2.2.2.2.2.2
          rw [hmu_w] at hgt; omega
  have hu_gt : 16 < p.rank u (μ.val u) := by
    by_contra hle; exact not_isKBlockingPair_of_rank_le p (le_of_not_gt hle) hblk
  have hv_gt : 16 < p.rank v (μ.val v) := by
    by_contra hle; exact not_isKBlockingPair_of_rank_le_right p (le_of_not_gt hle) hblk
  obtain ⟨hdu, hpu⟩ := hrank_gt u hu_gt
  obtain ⟨hdv, hpv⟩ := hrank_gt v hv_gt
  rcases hpu with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hpv with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact h1_ind a b u v ha hb hdu hdv hblk.1
  · exact (h2_vs1 b v a u hb ha).2 hdv hdu hblk.1.symm
  · exact (h2_vs1 a u b v ha hb).2 hdu hdv hblk.1
  · exact h2_ind a b u v ha hb hdu hdv hblk.1

theorem graphThreshold_le_sixteen_of_pathwidthLe_three (G : SimpleGraph α) [DecidableRel G.Adj]
    (hpw : PathwidthLe G 3) : graphThreshold G ≤ 16 :=
  graphThreshold_le (by omega) (graphBound_sixteen_of_pathwidthLe_three G hpw)

end PathwidthThree

/-! ### Lower-bound witnesses (`pw = 2`, `pw = 3`) and `pw = 5` unboundedness (Theorem 58d) -/

section PathwidthWitnesses

/-- Sharp lower bound at `pw(G) ≤ 2`: `K_3` is connected, has `PathwidthLe _ 2`, and `K(K_3) = 2`. -/
theorem exists_pathwidthLe_two_graphThreshold_eq_two :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      G.Connected ∧ PathwidthLe G 2 ∧ graphThreshold G = 2 := by
  refine ⟨(⊤ : SimpleGraph (Fin 3)), inferInstance, ?_,
    pathwidthLe_completeGraph 3 (by omega), ?_⟩
  · refine ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable hab
  · have hle : graphThreshold (⊤ : SimpleGraph (Fin 3)) ≤ 2 := by
      refine graphThreshold_le (by omega) fun p ↦
        exists_isKStable_of_rank_self_le _ p.rank 2 (fun _ _ h ↦ p.rank_pos _ _ h) (fun v ↦ ?_)
      have hself := p.rank_self v
      simp at hself
      omega
    have hgt : 1 < graphThreshold (⊤ : SimpleGraph (Fin 3)) := by
      by_contra h
      push_neg at h
      exact not_graphBound_top_three ((graphThreshold_spec (⊤ : SimpleGraph (Fin 3))).2.of_le h)
    omega

/-- Explicit `21`-bag interval left endpoints for `fvs1Graph` (`pw ≤ 3`). -/
private def fvs1Left (v : Fin 21) : ℕ :=
  match v.val with
  | 0  => 0
  | 1  => 1
  | 2  => 11
  | 3  => 2
  | 4  => 3
  | 5  => 4
  | 6  => 5
  | 7  => 6
  | 8  => 7
  | 9  => 8
  | 10 => 9
  | 11 => 10
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 15
  | 16 => 16
  | 17 => 17
  | 18 => 18
  | 19 => 19
  | _  => 20

/-- Explicit `21`-bag interval right endpoints for `fvs1Graph` (`pw ≤ 3`). -/
private def fvs1Right (v : Fin 21) : ℕ :=
  match v.val with
  | 0  => 19
  | 1  => 12
  | 2  => 18
  | 3  => 4
  | 4  => 3
  | 5  => 4
  | 6  => 7
  | 7  => 6
  | 8  => 7
  | 9  => 10
  | 10 => 9
  | 11 => 10
  | 12 => 14
  | 13 => 13
  | 14 => 14
  | 15 => 17
  | 16 => 16
  | 17 => 17
  | 18 => 20
  | 19 => 19
  | _  => 20

/-- The `21`-vertex witness `fvs1Graph` has pathwidth at most `3`. -/
theorem fvs1Graph_pathwidthLe_three : PathwidthLe fvs1Graph 3 :=
  ⟨PathDecomp.ofIntervals (G := fvs1Graph) (p := 3) 21 fvs1Left fvs1Right
    (by decide)
    (by decide)
    (by decide)⟩

/-- Lower bound at `pw(G) ≤ 3`: `fvs1Graph` is connected, has `PathwidthLe _ 3`, and `K = 3`. -/
theorem exists_pathwidthLe_three_graphThreshold_eq_three :
    ∃ (G : SimpleGraph (Fin 21)) (_ : DecidableRel G.Adj),
      G.Connected ∧ PathwidthLe G 3 ∧ graphThreshold G = 3 := by
  refine ⟨fvs1Graph, inferInstance,
    fvs1Graph_connected, fvs1Graph_pathwidthLe_three, ?_⟩
  apply le_antisymm
  · exact graphThreshold_le_three_of_feedbackVertexSet_le_one {0} (by decide)
      fvs1Graph_induce_isAcyclic
  · refine le_graphThreshold fun j _ hj ↦ ?_
    by_contra hlt
    have hj2 : j ≤ 2 := by omega
    obtain ⟨μ, hμ⟩ := hj fvs1Profile
    exact fvs1Profile_no_two_stable μ (hμ.mono hj2)

/-! #### Explicit pathwidth-`≤ 5` decomposition of `TwoDeg.G k withExtra` -/

namespace TwoDegPW

/-- Block-width parameters for the `pw ≤ 5` interval decomposition of `TwoDeg.G k withExtra`. -/
def M (k : ℕ) : ℕ := (k - 1) + 1
def B (k : ℕ) : ℕ := M k * M k + M k
def Gcnt (k : ℕ) : ℕ := 2 * (k - 1) + 1
def C (k : ℕ) : ℕ := Gcnt k * B k
def numBags (k : ℕ) : ℕ := 3 * C k + 1

lemma M_pos (k : ℕ) : 0 < M k := by unfold M; omega
lemma B_ge_two (k : ℕ) : 2 ≤ B k := by
  unfold B M; nlinarith
lemma Gcnt_pos (k : ℕ) : 0 < Gcnt k := by unfold Gcnt; omega
lemma C_ge_two (k : ℕ) : 2 ≤ C k := by
  have h1 := Gcnt_pos k
  have h2 := B_ge_two k
  unfold C; nlinarith

/-- Starting bag index of gadget `(c, g)` inside `TwoDeg.G k withExtra`. -/
def gadBase (k : ℕ) (c : Fin 3) (g : Fin (2 * (k - 1))) : ℕ :=
  if c.val = 0 then g.val * B k
  else if c.val = 1 then (C k + 1) + g.val * B k
  else (2 * C k + 1) + g.val * B k

lemma gadBase_add_B_le (k : ℕ) (c : Fin 3) (g : Fin (2 * (k - 1))) :
    (c.val = 0 → gadBase k c g + B k ≤ C k) ∧
    (c.val = 1 → C k + 1 ≤ gadBase k c g ∧ gadBase k c g + B k ≤ 2 * C k + 1) ∧
    (c.val = 2 → 2 * C k + 1 ≤ gadBase k c g ∧ gadBase k c g + B k ≤ 3 * C k + 1) := by
  have hg : g.val + 1 ≤ Gcnt k := by unfold Gcnt; omega
  have hmul : g.val * B k + B k ≤ C k := by
    have : g.val * B k + B k = (g.val + 1) * B k := by ring
    rw [this]; exact Nat.mul_le_mul_right (B k) hg
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · simp [gadBase, h0]; exact hmul
  · simp [gadBase, h1]; omega
  · simp [gadBase, h2]; omega

/-- Left endpoint (as a `ℕ`) of each vertex in `TwoDeg.V k withExtra`. -/
def Lnat (k : ℕ) (withExtra : Bool) : TwoDeg.V k withExtra → ℕ
  | Sum.inl (.core c) => if c.val = 0 then 0 else C k
  | Sum.inl (.gad c g .root) => gadBase k c g
  | Sum.inl (.gad c g .center) => gadBase k c g
  | Sum.inl (.gad c g (.rleaf j)) => gadBase k c g + j.val
  | Sum.inl (.gad c g (.spine i)) => gadBase k c g + M k + i.val * M k
  | Sum.inl (.gad c g (.sleaf i j)) => gadBase k c g + M k + i.val * M k + j.val
  | Sum.inr _ => 0

/-- Right endpoint (as a `ℕ`) of each vertex in `TwoDeg.V k withExtra`. -/
def Rnat (k : ℕ) (withExtra : Bool) : TwoDeg.V k withExtra → ℕ
  | Sum.inl (.core c) => if c.val = 0 then C k else if c.val = 1 then 2 * C k else 3 * C k
  | Sum.inl (.gad c g .root) => gadBase k c g + B k - 1
  | Sum.inl (.gad c g .center) => gadBase k c g + B k - 1
  | Sum.inl (.gad c g (.rleaf j)) => gadBase k c g + j.val
  | Sum.inl (.gad c g (.spine i)) => gadBase k c g + M k + i.val * M k + (k - 1)
  | Sum.inl (.gad c g (.sleaf i j)) => gadBase k c g + M k + i.val * M k + j.val
  | Sum.inr _ => 0

lemma gad_offset_lt_B {k : ℕ} (u : TwoDeg.GadgetV k) :
    match u with
    | .root => B k - 1 < B k
    | .center => B k - 1 < B k
    | .rleaf j => j.val < B k
    | .spine i => M k + i.val * M k + (k - 1) < B k
    | .sleaf i j => M k + i.val * M k + j.val < B k := by
  have hB := B_ge_two k
  have hM := M_pos k
  cases u with
  | root => omega
  | center => omega
  | rleaf j =>
    have hj : j.val < M k := by unfold M; omega
    unfold B; nlinarith
  | spine i =>
    have hi : i.val + 1 ≤ k - 1 := by omega
    have hmul : (i.val + 1) * M k ≤ (k - 1) * M k := Nat.mul_le_mul_right (M k) hi
    have hlt : (k - 1) * M k < M k * M k := by
      have : k - 1 < M k := by unfold M; omega
      exact Nat.mul_lt_mul_of_pos_right this hM
    have heq : M k + i.val * M k + (k - 1) < M k + (i.val + 1) * M k := by
      have : (i.val + 1) * M k = i.val * M k + M k := by ring
      unfold M at *; omega
    unfold B; omega
  | sleaf i j =>
    have hi : i.val + 1 ≤ k - 1 := by omega
    have hmul : (i.val + 1) * M k ≤ (k - 1) * M k := Nat.mul_le_mul_right (M k) hi
    have hlt : (k - 1) * M k < M k * M k := by
      have : k - 1 < M k := by unfold M; omega
      exact Nat.mul_lt_mul_of_pos_right this hM
    have heq : M k + i.val * M k + j.val < M k + (i.val + 1) * M k := by
      have : (i.val + 1) * M k = i.val * M k + M k := by ring
      unfold M at *; omega
    unfold B; omega

lemma Lnat_le_Rnat (k : ℕ) (withExtra : Bool) (v : TwoDeg.V k withExtra) :
    Lnat k withExtra v ≤ Rnat k withExtra v := by
  have hB := B_ge_two k
  cases v with
  | inr _ => simp [Lnat, Rnat]
  | inl x =>
    cases x with
    | core c => fin_cases c <;> simp [Lnat, Rnat] <;> try omega
    | gad c g u => cases u <;> simp [Lnat, Rnat] <;> try omega

lemma Rnat_lt_numBags (k : ℕ) (withExtra : Bool) (v : TwoDeg.V k withExtra) :
    Rnat k withExtra v < numBags k := by
  have hC := C_ge_two k
  have hB := B_ge_two k
  unfold numBags
  cases v with
  | inr _ => simp [Rnat]
  | inl x =>
    cases x with
    | core c => fin_cases c <;> simp [Rnat] <;> omega
    | gad c g u =>
      have hbase := gadBase_add_B_le k c g
      have htop : gadBase k c g + B k ≤ 3 * C k + 1 := by
        have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
        rcases hc with rfl | rfl | rfl
        · have := hbase.1 rfl; omega
        · have := (hbase.2.1 rfl).2; omega
        · have := (hbase.2.2 rfl).2; omega
      have hoff := gad_offset_lt_B u
      cases u <;> simp only [Rnat] at hoff ⊢ <;> omega

def L (k : ℕ) (withExtra : Bool) (v : TwoDeg.V k withExtra) : Fin (numBags k) :=
  ⟨Lnat k withExtra v, lt_of_le_of_lt (Lnat_le_Rnat k withExtra v) (Rnat_lt_numBags k withExtra v)⟩

def R (k : ℕ) (withExtra : Bool) (v : TwoDeg.V k withExtra) : Fin (numBags k) :=
  ⟨Rnat k withExtra v, Rnat_lt_numBags k withExtra v⟩

lemma gad_sub_block (k : ℕ) (withExtra : Bool) (c : Fin 3) (g : Fin (2 * (k - 1)))
    (u : TwoDeg.GadgetV k) :
    gadBase k c g ≤ Lnat k withExtra (Sum.inl (.gad c g u)) ∧
    Rnat k withExtra (Sum.inl (.gad c g u)) ≤ gadBase k c g + B k - 1 := by
  have hoff := gad_offset_lt_B u
  cases u <;> simp only [Lnat, Rnat] at hoff ⊢ <;> omega

lemma edge_overlap (k : ℕ) (withExtra : Bool) {u v : TwoDeg.V k withExtra}
    (hadj : (TwoDeg.G k withExtra).Adj u v) :
    ∃ t : Fin (numBags k),
      (L k withExtra u ≤ t ∧ t ≤ R k withExtra u) ∧
      (L k withExtra v ≤ t ∧ t ≤ R k withExtra v) := by
  have hC := C_ge_two k
  have hB := B_ge_two k
  suffices h : ∃ t : ℕ, (Lnat k withExtra u ≤ t ∧ t ≤ Rnat k withExtra u) ∧
      (Lnat k withExtra v ≤ t ∧ t ≤ Rnat k withExtra v) by
    obtain ⟨t, h1, h2⟩ := h
    have ht : t < numBags k := lt_of_le_of_lt h1.2 (Rnat_lt_numBags k withExtra u)
    exact ⟨⟨t, ht⟩, h1, h2⟩
  cases u with
  | inr e =>
    cases v with
    | inr _ => exact False.elim hadj
    | inl y =>
      cases y with
      | core _ => exact False.elim hadj
      | gad c g w =>
        cases w with
        | rleaf j =>
          rcases hadj with ⟨hc0, hg0, hj0⟩
          refine ⟨0, ⟨by simp [Lnat], by simp [Rnat]⟩, ?_⟩
          simp [Lnat, Rnat, gadBase, hc0, hg0, hj0]
        | _ => exact False.elim hadj
  | inl x =>
    cases v with
    | inr e =>
      cases x with
      | core _ => exact False.elim hadj
      | gad c g w =>
        cases w with
        | rleaf j =>
          rcases hadj with ⟨hc0, hg0, hj0⟩
          refine ⟨0, ?_, ⟨by simp [Lnat], by simp [Rnat]⟩⟩
          simp [Lnat, Rnat, gadBase, hc0, hg0, hj0]
        | _ => exact False.elim hadj
    | inl y =>
      cases x with
      | core c₁ =>
        cases y with
        | core c₂ =>
          refine ⟨C k, ?_, ?_⟩
          · fin_cases c₁ <;> simp [Lnat, Rnat] <;> try omega
          · fin_cases c₂ <;> simp [Lnat, Rnat] <;> try omega
        | gad c₂ g₂ w₂ =>
          rcases hadj with ⟨rfl, rfl⟩
          refine ⟨gadBase k c₁ g₂, ?_, ⟨by simp [Lnat], by simp [Rnat]; omega⟩⟩
          have hb := gadBase_add_B_le k c₁ g₂
          have hc : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2 := by fin_cases c₁ <;> simp
          rcases hc with rfl | rfl | rfl
          · have := hb.1 rfl; simp [Lnat, Rnat]; omega
          · have := hb.2.1 rfl; simp [Lnat, Rnat]; omega
          · have := hb.2.2 rfl; simp [Lnat, Rnat]; omega
      | gad c₁ g₁ w₁ =>
        cases y with
        | core c₂ =>
          rcases hadj with ⟨rfl, rfl⟩
          refine ⟨gadBase k c₁ g₁, ⟨by simp [Lnat], by simp [Rnat]; omega⟩, ?_⟩
          have hb := gadBase_add_B_le k c₁ g₁
          have hc : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2 := by fin_cases c₁ <;> simp
          rcases hc with rfl | rfl | rfl
          · have := hb.1 rfl; simp [Lnat, Rnat]; omega
          · have := hb.2.1 rfl; simp [Lnat, Rnat]; omega
          · have := hb.2.2 rfl; simp [Lnat, Rnat]; omega
        | gad c₂ g₂ w₂ =>
          rcases hadj with ⟨rfl, rfl, hgad⟩
          have hsub1 := gad_sub_block k withExtra c₁ g₁ w₁
          have hsub2 := gad_sub_block k withExtra c₁ g₁ w₂
          cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at hgad
          · exact ⟨gadBase k c₁ g₁, ⟨by simp [Lnat], by simp [Rnat]; omega⟩,
              ⟨by simp [Lnat], by simp [Rnat]; omega⟩⟩
          · rename_i i
            exact ⟨Lnat k withExtra (Sum.inl (.gad c₁ g₁ (.spine i))),
              ⟨hsub2.1, le_trans (Lnat_le_Rnat _ _ _) hsub2.2⟩,
              ⟨le_rfl, Lnat_le_Rnat _ _ _⟩⟩
          · rename_i j
            exact ⟨Lnat k withExtra (Sum.inl (.gad c₁ g₁ (.rleaf j))),
              ⟨hsub2.1, le_trans (Lnat_le_Rnat _ _ _) hsub2.2⟩,
              ⟨le_rfl, Lnat_le_Rnat _ _ _⟩⟩
          · exact ⟨gadBase k c₁ g₁, ⟨by simp [Lnat], by simp [Rnat]; omega⟩,
              ⟨by simp [Lnat], by simp [Rnat]; omega⟩⟩
          · rename_i i
            exact ⟨Lnat k withExtra (Sum.inl (.gad c₁ g₁ (.spine i))),
              ⟨hsub2.1, le_trans (Lnat_le_Rnat _ _ _) hsub2.2⟩,
              ⟨le_rfl, Lnat_le_Rnat _ _ _⟩⟩
          · rename_i i
            exact ⟨Lnat k withExtra (Sum.inl (.gad c₁ g₁ (.spine i))),
              ⟨le_rfl, Lnat_le_Rnat _ _ _⟩,
              ⟨hsub1.1, le_trans (Lnat_le_Rnat _ _ _) hsub1.2⟩⟩
          · rename_i i
            exact ⟨Lnat k withExtra (Sum.inl (.gad c₁ g₁ (.spine i))),
              ⟨le_rfl, Lnat_le_Rnat _ _ _⟩,
              ⟨hsub1.1, le_trans (Lnat_le_Rnat _ _ _) hsub1.2⟩⟩
          · rename_i i i' j; subst hgad
            exact ⟨Lnat k withExtra (Sum.inl (.gad c₁ g₁ (.sleaf i j))),
              ⟨by simp [Lnat], by simp [Lnat, Rnat]⟩,
              ⟨le_rfl, Lnat_le_Rnat _ _ _⟩⟩
          · rename_i j
            exact ⟨Lnat k withExtra (Sum.inl (.gad c₁ g₁ (.rleaf j))),
              ⟨le_rfl, Lnat_le_Rnat _ _ _⟩,
              ⟨hsub1.1, le_trans (Lnat_le_Rnat _ _ _) hsub1.2⟩⟩
          · rename_i i' j i; subst hgad
            exact ⟨Lnat k withExtra (Sum.inl (.gad c₁ g₁ (.sleaf i' j))),
              ⟨le_rfl, Lnat_le_Rnat _ _ _⟩,
              ⟨by simp [Lnat], by simp [Lnat, Rnat]⟩⟩

/-- Inside a single gadget `(c, g)` at offset `r < B k`, at most `3` vertices are active when
`r < M k` and at most `4` vertices are active when `M k ≤ r`. -/
lemma active_gadget_card_le (k : ℕ) (withExtra : Bool) (c : Fin 3) (g : Fin (2 * (k - 1)))
    (t : ℕ) (ht_lo : gadBase k c g ≤ t) :
    let S := (Finset.univ : Finset (TwoDeg.GadgetV k)).filter fun u ↦
      Lnat k withExtra (Sum.inl (.gad c g u)) ≤ t ∧ t ≤ Rnat k withExtra (Sum.inl (.gad c g u))
    S.card ≤ if t - gadBase k c g < M k then 3 else 4 := by
  intro S
  set r := t - gadBase k c g
  have hr : t = gadBase k c g + r := by omega
  have hM := M_pos k
  split_ifs with hrM
  · let T : Finset (TwoDeg.GadgetV k) :=
      {.root, .center} ∪ if h : r < k - 1 then {.rleaf ⟨r, h⟩} else ∅
    have hsub : S ⊆ T := by
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      cases u with
      | root => simp [T]
      | center => simp [T]
      | rleaf j =>
        simp only [Lnat, Rnat] at hu
        have hj : j.val = r := by omega
        have hrk : r < k - 1 := hj ▸ j.isLt
        have hjeq : j = ⟨r, hrk⟩ := Fin.ext hj
        subst hjeq
        simp [T, hrk]
      | spine i => simp only [Lnat] at hu; omega
      | sleaf i j => simp only [Lnat] at hu; omega
    have hT : T.card ≤ 3 := by
      dsimp only [T]
      have h1 : ({TwoDeg.GadgetV.root, .center} : Finset (TwoDeg.GadgetV k)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      have h2 : (if h : r < k - 1 then ({TwoDeg.GadgetV.rleaf ⟨r, h⟩} : Finset _) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      exact le_trans (Finset.card_union_le _ _) (by omega)
    exact le_trans (Finset.card_le_card hsub) hT
  · set q := (r - M k) / M k
    set rem := (r - M k) % M k
    let T1 : Finset (TwoDeg.GadgetV k) := {.root, .center}
    let T2 : Finset (TwoDeg.GadgetV k) := if hq : q < k - 1 then {.spine ⟨q, hq⟩} else ∅
    let T3 : Finset (TwoDeg.GadgetV k) :=
      if hqj : q < k - 1 ∧ rem < k - 1 then {.sleaf ⟨q, hqj.1⟩ ⟨rem, hqj.2⟩} else ∅
    let T : Finset (TwoDeg.GadgetV k) := T1 ∪ T2 ∪ T3
    have hsub : S ⊆ T := by
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      cases u with
      | root => simp [T, T1]
      | center => simp [T, T1]
      | rleaf j =>
        simp only [Rnat] at hu
        have : j.val < M k := by unfold M; omega
        omega
      | spine i =>
        simp only [Lnat, Rnat] at hu
        have hdiv : i.val = q := by
          have h1 : i.val * M k ≤ r - M k := by omega
          have h2 : r - M k < i.val * M k + M k := by unfold M at *; omega
          have h3 : r - M k = M k * i.val + (r - M k - i.val * M k) := by
            rw [Nat.mul_comm (M k) i.val]; omega
          have h4 : r - M k - i.val * M k < M k := by omega
          have hqeq : q = (M k * i.val + (r - M k - i.val * M k)) / M k := by rw [← h3]
          rw [hqeq, Nat.mul_add_div hM, Nat.div_eq_of_lt h4]; omega
        have hq : q < k - 1 := hdiv ▸ i.isLt
        have hieq : i = ⟨q, hq⟩ := Fin.ext hdiv
        subst hieq
        simp [T, T2, hq]
      | sleaf i j =>
        simp only [Lnat, Rnat] at hu
        have hjM : j.val < M k := by unfold M; omega
        have hr_eq : r - M k = M k * i.val + j.val := by
          rw [Nat.mul_comm (M k) i.val]; omega
        have hdiv : i.val = q := by
          have hqeq : q = (M k * i.val + j.val) / M k := by rw [← hr_eq]
          rw [hqeq, Nat.mul_add_div hM, Nat.div_eq_of_lt hjM]; omega
        have hmod : j.val = rem := by
          have hreq : rem = (M k * i.val + j.val) % M k := by rw [← hr_eq]
          rw [hreq, Nat.mul_add_mod, Nat.mod_eq_of_lt hjM]
        have hq : q < k - 1 := hdiv ▸ i.isLt
        have hrem : rem < k - 1 := hmod ▸ j.isLt
        have hieq : i = ⟨q, hq⟩ := Fin.ext hdiv
        have hjeq : j = ⟨rem, hrem⟩ := Fin.ext hmod
        subst hieq; subst hjeq
        simp [T, T3, hq, hrem]
    have hT : T.card ≤ 4 := by
      have h1 : T1.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
      have h2 : T2.card ≤ 1 := by dsimp only [T2]; split_ifs <;> simp
      have h3 : T3.card ≤ 1 := by dsimp only [T3]; split_ifs <;> simp
      have hu1 := Finset.card_union_le (T1 ∪ T2) T3
      have hu2 := Finset.card_union_le T1 T2
      dsimp only [T]; omega
    exact le_trans (Finset.card_le_card hsub) hT

private def isCore {k : ℕ} {withExtra : Bool} : TwoDeg.V k withExtra → Bool
  | Sum.inl (.core _) => true
  | _ => false

private def isGad {k : ℕ} {withExtra : Bool} : TwoDeg.V k withExtra → Bool
  | Sum.inl (.gad _ _ _) => true
  | _ => false

private def isExtra {k : ℕ} {withExtra : Bool} : TwoDeg.V k withExtra → Bool
  | Sum.inr _ => true
  | _ => false

/-- Every bag of the `TwoDegPW` interval decomposition has cardinality at most `6` (`pw ≤ 5`). -/
lemma bag_card_le_six (k : ℕ) (withExtra : Bool) (t : Fin (numBags k)) :
    (Finset.univ.filter fun v : TwoDeg.V k withExtra ↦
      L k withExtra v ≤ t ∧ t ≤ R k withExtra v).card ≤ 6 := by
  have hC := C_ge_two k
  have hB := B_ge_two k
  have hBpos : 0 < B k := by omega
  set bag := Finset.univ.filter fun v : TwoDeg.V k withExtra ↦
    L k withExtra v ≤ t ∧ t ≤ R k withExtra v
  let bagCore : Finset (TwoDeg.V k withExtra) := bag.filter (fun v ↦ isCore v = true)
  let bagGad : Finset (TwoDeg.V k withExtra) := bag.filter (fun v ↦ isGad v = true)
  let bagExtra : Finset (TwoDeg.V k withExtra) := bag.filter (fun v ↦ isExtra v = true)
  have hsub_part : bag ⊆ bagCore ∪ bagGad ∪ bagExtra := by
    intro v hv
    rcases v with x | e
    · cases x with
      | core _ => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, rfl⟩))
      | gad _ _ _ => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, rfl⟩)
  have hpart_le : bag.card ≤ bagCore.card + bagGad.card + bagExtra.card := by
    have h1 := Finset.card_le_card hsub_part
    have h2 := Finset.card_union_le (bagCore ∪ bagGad) bagExtra
    have h3 := Finset.card_union_le bagCore bagGad
    omega
  have hgad_in_one : ∀ (c0 : Fin 3) (g0 : ℕ) (offset : ℕ),
      (∀ c g u, Lnat k withExtra (Sum.inl (.gad c g u)) ≤ t.val →
        t.val ≤ Rnat k withExtra (Sum.inl (.gad c g u)) → c = c0 ∧ g.val = g0) →
      (∀ (hg : g0 < 2 * (k - 1)), gadBase k c0 ⟨g0, hg⟩ = offset ∧ offset ≤ t.val ∧ t.val < offset + B k) →
      bagGad.card ≤ if t.val - offset < M k then 3 else 4 := by
    intro c0 g0 offset huniq hbase
    by_cases hg : g0 < 2 * (k - 1)
    · obtain ⟨hbeq, hlo, hhi⟩ := hbase hg
      let gFin : Fin (2 * (k - 1)) := ⟨g0, hg⟩
      let S := (Finset.univ : Finset (TwoDeg.GadgetV k)).filter fun u ↦
        Lnat k withExtra (Sum.inl (.gad c0 gFin u)) ≤ t.val ∧
        t.val ≤ Rnat k withExtra (Sum.inl (.gad c0 gFin u))
      have hsub : bagGad ⊆ S.image (fun u ↦ (Sum.inl (.gad c0 gFin u) : TwoDeg.V k withExtra)) := by
        intro v hv
        simp only [bagGad, bag, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with x | e
        · cases x with
          | core _ => simp [isGad] at hv
          | gad c g u =>
            have ⟨hc_eq, hg_eq⟩ := huniq c g u hv.1.1 hv.1.2
            subst hc_eq
            have hge : g = gFin := Fin.ext hg_eq
            subst hge
            exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1.1, hv.1.2⟩, rfl⟩
        · simp [isGad] at hv
      have hcard := active_gadget_card_le k withExtra c0 gFin t.val (hbeq.symm ▸ hlo)
      rw [hbeq] at hcard
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hcard)
    · have hemp : bagGad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        simp only [bagGad, bag, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with x | e
        · cases x with
          | core _ => simp [isGad] at hv
          | gad c g u =>
            have ⟨_, hg_eq⟩ := huniq c g u hv.1.1 hv.1.2
            exact hg (hg_eq ▸ g.isLt)
        · simp [isGad] at hv
      rw [hemp]; simp
  have hextra_zero : t.val ≠ 0 → bagExtra.card = 0 := by
    intro ht0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [bagExtra, bag, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases v with _ | e
    · simp [isExtra] at hv
    · have hR : t.val ≤ 0 := hv.1.2
      omega
  have hextra_le_one : bagExtra.card ≤ 1 := by
    have hsub : bagExtra ⊆ (Finset.univ : Finset (Fin (if withExtra then 1 else 0))).image Sum.inr := by
      intro v hv
      simp only [bagExtra, Finset.mem_filter] at hv
      rcases v with x | e
      · simp [isExtra] at hv
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
    calc bagExtra.card ≤ ((Finset.univ : Finset (Fin (if withExtra then 1 else 0))).image Sum.inr).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (if withExtra then 1 else 0))).card := Finset.card_image_le
      _ = if withExtra then 1 else 0 := Fintype.card_fin _
      _ ≤ 1 := by cases withExtra <;> simp
  by_cases ht1 : t.val < C k
  · have hcore : bagCore.card ≤ 1 := by
      have hsub : bagCore ⊆ {Sum.inl (.core 0)} := by
        intro v hv
        simp only [bagCore, bag, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with x | e
        · cases x with
          | core c =>
            have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
            rcases hc with rfl | rfl | rfl
            · simp
            · have : C k ≤ t.val := hv.1.1; omega
            · have : C k ≤ t.val := hv.1.1; omega
          | gad _ _ _ => simp [isCore] at hv
        · simp [isCore] at hv
      exact le_trans (Finset.card_le_card hsub) (by simp)
    set g0 := t.val / B k
    have hgad := hgad_in_one 0 g0 (g0 * B k)
      (fun c g u hL hR ↦ by
        have hsub := gad_sub_block k withExtra c g u
        have hb := gadBase_add_B_le k c g
        have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
        have hc0 : c = 0 := by
          rcases hc with rfl | rfl | rfl
          · rfl
          · have := (hb.2.1 rfl).1; omega
          · have := (hb.2.2 rfl).1; omega
        subst hc0
        have hlo : g.val * B k ≤ t.val := by simpa [gadBase] using le_trans hsub.1 hL
        have hhi : t.val < g.val * B k + B k := by
          have : t.val ≤ g.val * B k + B k - 1 := by simpa [gadBase] using le_trans hR hsub.2
          omega
        have hdiv : g.val = g0 := by
          have heq : t.val = B k * g.val + (t.val - g.val * B k) := by
            rw [Nat.mul_comm (B k) g.val]; omega
          have hrem : t.val - g.val * B k < B k := by omega
          have hq : g0 = (B k * g.val + (t.val - g.val * B k)) / B k := by rw [← heq]
          rw [hq, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hrem]; omega
        exact ⟨rfl, hdiv⟩)
      (fun hg ↦ by
        refine ⟨by simp [gadBase], ?_, ?_⟩
        · exact Nat.div_mul_le_self t.val (B k)
        · have hlt := Nat.lt_div_mul_add (a := t.val) hBpos
          dsimp only [g0]; omega)
    by_cases hrem : t.val - g0 * B k < M k
    · rw [if_pos hrem] at hgad; omega
    · rw [if_neg hrem] at hgad
      have ht_ne : t.val ≠ 0 := by
        have hM := M_pos k; omega
      have hex0 := hextra_zero ht_ne
      omega
  · by_cases ht2 : t.val = C k
    · have hcore : bagCore.card ≤ 3 := by
        have hsub : bagCore ⊆ (Finset.univ : Finset (Fin 3)).image (fun c ↦ Sum.inl (.core c)) := by
          intro v hv
          simp only [bagCore, Finset.mem_filter] at hv
          rcases v with x | e
          · cases x with
            | core c => exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
            | gad _ _ _ => simp [isCore] at hv
          · simp [isCore] at hv
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
      have hgad0 : bagGad.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        simp only [bagGad, bag, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases v with x | e
        · cases x with
          | core _ => simp [isGad] at hv
          | gad c g u =>
            have hsub := gad_sub_block k withExtra c g u
            have hb := gadBase_add_B_le k c g
            have h1 : Lnat k withExtra (Sum.inl (.gad c g u)) ≤ t.val := hv.1.1
            have h2 : t.val ≤ Rnat k withExtra (Sum.inl (.gad c g u)) := hv.1.2
            have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
            rcases hc with rfl | rfl | rfl
            · have := hb.1 rfl; omega
            · have := (hb.2.1 rfl).1; omega
            · have := (hb.2.2 rfl).1; omega
        · simp [isGad] at hv
      have hex0 := hextra_zero (by omega)
      omega
    · by_cases ht3 : t.val ≤ 2 * C k
      · have hcore : bagCore.card ≤ 2 := by
          have hsub : bagCore ⊆ {Sum.inl (.core 1), Sum.inl (.core 2)} := by
            intro v hv
            simp only [bagCore, bag, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            rcases v with x | e
            · cases x with
              | core c =>
                have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
                rcases hc with rfl | rfl | rfl
                · have : t.val ≤ C k := hv.1.2; omega
                · simp
                · simp
              | gad _ _ _ => simp [isCore] at hv
            · simp [isCore] at hv
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
        set g1 := (t.val - (C k + 1)) / B k
        have hgad := hgad_in_one 1 g1 ((C k + 1) + g1 * B k)
          (fun c g u hL hR ↦ by
            have hsub := gad_sub_block k withExtra c g u
            have hb := gadBase_add_B_le k c g
            have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
            have hc1 : c = 1 := by
              rcases hc with rfl | rfl | rfl
              · have := hb.1 rfl; omega
              · rfl
              · have := (hb.2.2 rfl).1; omega
            subst hc1
            have hlo : (C k + 1) + g.val * B k ≤ t.val := by
              simpa [gadBase] using le_trans hsub.1 hL
            have hhi : t.val < (C k + 1) + g.val * B k + B k := by
              have : t.val ≤ (C k + 1) + g.val * B k + B k - 1 := by
                simpa [gadBase] using le_trans hR hsub.2
              omega
            have hdiv : g.val = g1 := by
              have heq : t.val - (C k + 1) = B k * g.val + (t.val - (C k + 1) - g.val * B k) := by
                rw [Nat.mul_comm (B k) g.val]; omega
              have hrem : t.val - (C k + 1) - g.val * B k < B k := by omega
              have hq : g1 = (B k * g.val + (t.val - (C k + 1) - g.val * B k)) / B k := by rw [← heq]
              rw [hq, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hrem]; omega
            exact ⟨rfl, hdiv⟩)
          (fun hg ↦ by
            refine ⟨by simp [gadBase], ?_, ?_⟩
            · have := Nat.div_mul_le_self (t.val - (C k + 1)) (B k); dsimp only [g1]; omega
            · have := Nat.lt_div_mul_add (a := t.val - (C k + 1)) hBpos; dsimp only [g1]; omega)
        have hgad4 : bagGad.card ≤ 4 := by
          split_ifs at hgad <;> omega
        have hex0 := hextra_zero (by omega)
        omega
      · have hcore : bagCore.card ≤ 1 := by
          have hsub : bagCore ⊆ {Sum.inl (.core 2)} := by
            intro v hv
            simp only [bagCore, bag, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            rcases v with x | e
            · cases x with
              | core c =>
                have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
                rcases hc with rfl | rfl | rfl
                · have : t.val ≤ C k := hv.1.2; omega
                · have : t.val ≤ 2 * C k := hv.1.2; omega
                · simp
              | gad _ _ _ => simp [isCore] at hv
            · simp [isCore] at hv
          exact le_trans (Finset.card_le_card hsub) (by simp)
        set g2 := (t.val - (2 * C k + 1)) / B k
        have hgad := hgad_in_one 2 g2 ((2 * C k + 1) + g2 * B k)
          (fun c g u hL hR ↦ by
            have hsub := gad_sub_block k withExtra c g u
            have hb := gadBase_add_B_le k c g
            have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
            have hc2 : c = 2 := by
              rcases hc with rfl | rfl | rfl
              · have := hb.1 rfl; omega
              · have := (hb.2.1 rfl).2; omega
              · rfl
            subst hc2
            have hlo : (2 * C k + 1) + g.val * B k ≤ t.val := by
              simpa [gadBase] using le_trans hsub.1 hL
            have hhi : t.val < (2 * C k + 1) + g.val * B k + B k := by
              have : t.val ≤ (2 * C k + 1) + g.val * B k + B k - 1 := by
                simpa [gadBase] using le_trans hR hsub.2
              omega
            have hdiv : g.val = g2 := by
              have heq : t.val - (2 * C k + 1) = B k * g.val + (t.val - (2 * C k + 1) - g.val * B k) := by
                rw [Nat.mul_comm (B k) g.val]; omega
              have hrem : t.val - (2 * C k + 1) - g.val * B k < B k := by omega
              have hq : g2 = (B k * g.val + (t.val - (2 * C k + 1) - g.val * B k)) / B k := by rw [← heq]
              rw [hq, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hrem]; omega
            exact ⟨rfl, hdiv⟩)
          (fun hg ↦ by
            refine ⟨by simp [gadBase], ?_, ?_⟩
            · have := Nat.div_mul_le_self (t.val - (2 * C k + 1)) (B k); dsimp only [g2]; omega
            · have := Nat.lt_div_mul_add (a := t.val - (2 * C k + 1)) hBpos; dsimp only [g2]; omega)
        have hgad4 : bagGad.card ≤ 4 := by
          split_ifs at hgad <;> omega
        have hex0 := hextra_zero (by omega)
        omega

end TwoDegPW

/-- Every `TwoDeg.G k withExtra` has pathwidth at most `5` (bag size at most `6`). -/
theorem twoDeg_pathwidthLe_five (k : ℕ) (withExtra : Bool) :
    PathwidthLe (TwoDeg.G k withExtra) 5 :=
  ⟨PathDecomp.ofIntervals (G := TwoDeg.G k withExtra) (p := 5) (TwoDegPW.numBags k)
    (TwoDegPW.Lnat k withExtra) (TwoDegPW.Rnat k withExtra)
    (fun v ↦ ⟨TwoDegPW.Lnat_le_Rnat k withExtra v, TwoDegPW.Rnat_lt_numBags k withExtra v⟩)
    (fun u v h ↦ by
      obtain ⟨t, h1, h2⟩ := TwoDegPW.edge_overlap k withExtra h
      have h1L : TwoDegPW.Lnat k withExtra u ≤ t.val := h1.1
      have h1R : t.val ≤ TwoDegPW.Rnat k withExtra u := h1.2
      have h2L : TwoDegPW.Lnat k withExtra v ≤ t.val := h2.1
      have h2R : t.val ≤ TwoDegPW.Rnat k withExtra v := h2.2
      omega)
    (fun t ↦ TwoDegPW.bag_card_le_six k withExtra t)⟩

/-- **Theorem 58d (unbounded stability threshold at `pw(G) ≤ 5`).** For every `k ≥ 1`, there exists
a finite connected graph `G` with pathwidth at most `5` and maximum degree `≤ 2 * k` whose exact
stability threshold is `graphThreshold G = k + 1`. -/
theorem exists_pathwidthLe_five_graphThreshold_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      PathwidthLe G 5 ∧
      graphThreshold G = k + 1 := by
  by_cases hk2 : 2 ≤ k
  · exact ⟨TwoDeg.V k false, inferInstance, inferInstance, TwoDeg.G k false, inferInstance,
      TwoDeg.connected k hk2 false,
      TwoDeg.degree_le_two_mul hk2 false,
      twoDeg_pathwidthLe_five k false,
      TwoDeg.graphThreshold_G hk2 false⟩
  · have hk1 : k = 1 := by omega
    subst hk1
    obtain ⟨G, hdec, hconn, hpw2, hK⟩ := exists_pathwidthLe_two_graphThreshold_eq_two
    refine ⟨Fin 3, inferInstance, inferInstance, G, hdec, hconn, fun v ↦ ?_,
      hpw2.mono (by omega : 2 ≤ 5), hK⟩
    have hdeg := SimpleGraph.degree_lt_card_verts (G := G) v
    rw [Fintype.card_fin] at hdeg
    omega

/-- **Theorem 58d (even-order unbounded threshold at `pw(G) ≤ 5`).** For every `k ≥ 2`, there
exists an even-order connected graph `G` with `pw(G) ≤ 5` and `Δ(G) ≤ 2 * k` satisfying
`graphThreshold G = k + 1`. -/
theorem exists_even_pathwidthLe_five_graphThreshold_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      2 ∣ Fintype.card α ∧
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      PathwidthLe G 5 ∧
      graphThreshold G = k + 1 :=
  ⟨TwoDeg.V k true, inferInstance, inferInstance, TwoDeg.G k true, inferInstance,
    TwoDeg.even_card_V_true k hk,
    TwoDeg.connected k hk true,
    TwoDeg.degree_le_two_mul hk true,
    twoDeg_pathwidthLe_five k true,
    TwoDeg.graphThreshold_G hk true⟩

/-- **Theorem 58d (`pw(G) ≤ 5` attains the full degree threshold `degreeThreshold Δ`).** For every
`Δ : ℕ`, there exists a finite connected graph `G` of pathwidth at most `5` and maximum degree
`≤ Δ` satisfying `graphThreshold G = degreeThreshold Δ`. -/
theorem exists_pathwidthLe_five_attains_degreeThreshold (Δ : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ Δ) ∧
      PathwidthLe G 5 ∧
      graphThreshold G = degreeThreshold Δ := by
  have hdt_le : degreeThreshold Δ ≤ (Δ + 2) / 2 := by
    refine degreeThreshold_le (by omega) fun α _ G _ p hΔ ↦
      exists_isKStable_of_rank_self_le G p.rank ((Δ + 2) / 2)
        (fun _ _ h ↦ p.rank_pos _ _ h) (fun v ↦ ?_)
    have h1 := p.rank_self v
    have h2 := hΔ v
    omega
  by_cases hΔ2 : 2 ≤ Δ
  · obtain ⟨α, hfin, hdec, G, hdecAdj, hconn, hdeg, hpw, hK⟩ :=
      exists_pathwidthLe_five_graphThreshold_eq (k := Δ / 2) (by omega)
    refine ⟨α, hfin, hdec, G, hdecAdj, hconn, fun v ↦ le_trans (hdeg v) (by omega), hpw, ?_⟩
    have hspec := degreeThreshold_spec Δ
    have hle : graphThreshold G ≤ degreeThreshold Δ :=
      graphThreshold_le hspec.1 (fun p ↦ hspec.2 α G p (fun v ↦ le_trans (hdeg v) (by omega)))
    omega
  · refine ⟨Fin 1, inferInstance, inferInstance, (⊥ : SimpleGraph (Fin 1)), inferInstance,
      ⟨fun a b ↦ by fin_cases a; fin_cases b; exact SimpleGraph.Reachable.refl _⟩,
      fun v ↦ by simp,
      ((pathwidthLe_zero_iff (⊥ : SimpleGraph (Fin 1))).mpr rfl).mono (by omega : 0 ≤ 5), ?_⟩
    have hK1 : graphThreshold (⊥ : SimpleGraph (Fin 1)) = 1 :=
      graphThreshold_eq_one_of_pathwidthLe_zero _
        ((pathwidthLe_zero_iff _).mpr rfl)
    have hspec := degreeThreshold_spec Δ
    have hge : 1 ≤ degreeThreshold Δ := hspec.1
    rw [hK1]
    omega

end PathwidthWitnesses

end Roommates
