import RoommatesGraph.Defs
import RoommatesGraph.Bipartite
import RoommatesGraph.MaxDegBound
import RoommatesGraph.HighDegBipartite
import RoommatesGraph.Tight
import RoommatesGraph.CompleteLower
import RoommatesGraph.TwoDegenerateUnbounded
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# `2`-Core Stability Thresholds, Pseudoforests, and Feedback Edge Number Bounds (Theorem 50)

Proves a universal `2`-core reduction for approximate stability thresholds `K(G)` with **no cap on
`Δ(G)` or `|V(G)|`**:

* **Master `2`-core asymmetric bipartite high-degree bound**
  (`graphBound_of_twoCore_highDeg_bipartite_asym`): for `k ≥ 2`, if the set of `2`-core vertices
  with `2`-core degree `≥ 2k` is `2`-colorable (`A ⊔ B`) with `twoCoreDeg G v ≤ 2k` on `B`
  (unrestricted `twoCoreDeg` on `A` and unrestricted `G.degree` everywhere), then `K(G) ≤ k`.
* **Exact `2`-core maximum-degree threshold** (`graphThreshold_le_of_twoCoreDeg_le`,
  `exists_connected_twoCoreDeg_le_graphThreshold_eq`): for every `d ≥ 2` (and trivially `d ∈ {0, 1}`),
  `max { K(G) : Δ(twoCore G) ≤ d } = d / 2 + 1 = degreeThreshold d`, generalizing the degree bound
  from `Δ(G)` to `Δ(twoCore G)` and attained at arbitrarily large `Δ(G)` via `K_3` + leaves (`d ∈ {2, 3}`) and `TwoDeg.G (d / 2) false` + leaves (`d ≥ 4`).
* **Exact pseudoforest & subcubic-`2`-core thresholds** (`graphThreshold_le_two_of_isPseudoforest`,
  `exists_pseudoforest_graphThreshold_eq_two`, `graphThreshold_le_two_of_twoCoreDeg_le_three`):
  `max { K(G) : G pseudoforest } = 2` and `max { K(G) : Δ(twoCore G) ≤ 3 } = 2`.
* **Feedback edge number (cyclomatic number) bounds** (`graphThreshold_eq_one_of_feedbackEdgeLe_zero`,
  `graphThreshold_le_two_of_feedbackEdgeLe_three`, `graphThreshold_le_of_feedbackEdgeLe`):
  `fen(G) = 0 ⇒ K(G) = 1`; `fen(G) ≤ 3 ⇒ K(G) ≤ 2` (exact maximum `2` for `e ∈ {1, 2, 3}`);
  `fen(G) ≤ e ⇒ K(G) ≤ max 2 (e / 2 + 1)` for all `e ≥ 1`; plus sharpness witnesses at `e = 1`
  (`K_3` + leaves, `exists_pseudoforest_graphThreshold_eq_two`) and `e = 6` (`K_5` + leaves).
-/

namespace Roommates

section TwoCoreDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex subset `S` is a `2`-core subset of `G` if every vertex of `S` has at least `2`
neighbors inside `S`. -/
def IsTwoCoreSubset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ v ∈ S, 2 ≤ (S.filter (G.Adj v)).card

open Classical in
/-- The `2`-core of `G`: the union of all `2`-core subsets of `G` (equivalently, the unique
inclusion-maximum subset of minimum induced degree `≥ 2`). -/
noncomputable def twoCore (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ ∃ S : Finset V, IsTwoCoreSubset G S ∧ v ∈ S

open Classical in
/-- Degree of `v` inside the `2`-core of `G`. -/
noncomputable def twoCoreDeg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((twoCore G).filter (G.Adj v)).card

/-- `G` is a pseudoforest (every connected component has at most one cycle): every vertex of its
`2`-core has `2`-core degree at most `2`. -/
def IsPseudoforest (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v ∈ twoCore G, twoCoreDeg G v ≤ 2

/-- `G` has feedback edge number (cyclomatic number) at most `e`: deleting at most `e` edges from
`G` leaves an acyclic graph. -/
def FeedbackEdgeLe (G : SimpleGraph V) (e : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ e ∧
    (G \ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic

lemma subset_twoCore_of_isTwoCoreSubset {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : IsTwoCoreSubset G S) : S ⊆ twoCore G := by
  classical
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, S, hS, hv⟩

lemma isTwoCoreSubset_twoCore (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTwoCoreSubset G (twoCore G) := by
  classical
  intro v hv
  obtain ⟨S, hS, hvS⟩ := (Finset.mem_filter.mp hv).2
  have hsub : S ⊆ twoCore G := subset_twoCore_of_isTwoCoreSubset hS
  exact le_trans (hS v hvS) (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

lemma two_le_twoCoreDeg_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : v ∈ twoCore G) : 2 ≤ twoCoreDeg G v :=
  isTwoCoreSubset_twoCore G v hv

/-- Every nonempty subset `U` disjoint from `twoCore G` contains a vertex with at most `1`
neighbor in `twoCore G ∪ U`. -/
lemma exists_le_one_nbr_in_compl_twoCore (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU : U.Nonempty) (hdisj : Disjoint U (twoCore G)) :
    ∃ x ∈ U, ((twoCore G ∪ U).filter (G.Adj x)).card ≤ 1 := by
  classical
  by_contra hall
  push_neg at hall
  have hS : IsTwoCoreSubset G (twoCore G ∪ U) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvC | hvU
    · exact le_trans (isTwoCoreSubset_twoCore G v hvC)
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    · exact hall v hvU
  have hsub : twoCore G ∪ U ⊆ twoCore G := subset_twoCore_of_isTwoCoreSubset hS
  obtain ⟨x, hxU⟩ := hU
  have hxC : x ∈ twoCore G := hsub (Finset.mem_union_right _ hxU)
  exact Finset.disjoint_left.mp hdisj hxU hxC

/-- Peeling order on `V \ twoCore G`: a duplicate-free list `L` enumerating `V \ twoCore G` in
which every `L[i]` has at most `1` neighbor in `twoCore G ∪ {L[0], …, L[i-1]}`. -/
lemma exists_twoCore_peeling_list (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ L : List V, L.Nodup ∧ L.toFinset = Finset.univ \ twoCore G ∧
      ∀ (i : ℕ) (hi : i < L.length),
        ((twoCore G ∪ (L.take i).toFinset).filter (G.Adj L[i])).card ≤ 1 := by
  classical
  have haux : ∀ m : ℕ, ∀ U : Finset V, U.card = m → Disjoint U (twoCore G) →
      ∃ L : List V, L.Nodup ∧ L.toFinset = U ∧
        ∀ (i : ℕ) (hi : i < L.length),
          ((twoCore G ∪ (L.take i).toFinset).filter (G.Adj L[i])).card ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro U hcard _
      have hU : U = ∅ := Finset.card_eq_zero.mp hcard
      refine ⟨[], List.nodup_nil, by simp [hU], fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro U hcard hdisj
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxU, hxdeg⟩ := exists_le_one_nbr_in_compl_twoCore G hne hdisj
      let U' := U.erase x
      have hU'card : U'.card = m := by
        rw [Finset.card_erase_of_mem hxU, hcard]; omega
      have hU'disj : Disjoint U' (twoCore G) :=
        Disjoint.mono_left (Finset.erase_subset x U) hdisj
      obtain ⟨L', hnd', hset', hdeg'⟩ := ih U' hU'card hU'disj
      have hxnot : x ∉ L' := by
        intro hmem
        have : x ∈ U' := by rw [← hset']; exact List.mem_toFinset.mpr hmem
        exact (Finset.mem_erase.mp this).1 rfl
      refine ⟨L' ++ [x], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnd', List.nodup_singleton x, fun a ha b hb h ↦ hxnot (by rw [← List.mem_singleton.mp hb, ← h]; exact ha)⟩
      · rw [List.toFinset_append, hset', List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        ext y
        simp only [Finset.mem_union, Finset.mem_singleton, U', Finset.mem_erase]
        constructor
        · rintro (⟨_, hy⟩ | rfl)
          · exact hy
          · exact hxU
        · intro hy
          by_cases hyx : y = x
          · exact Or.inr hyx
          · exact Or.inl ⟨hyx, hy⟩
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < L'.length
        · have hget : (L' ++ [x])[i] = L'[i] := List.getElem_append_left hilt
          have htake : (L' ++ [x]).take i = L'.take i := List.take_append_of_le_length (le_of_lt hilt)
          rw [hget, htake]
          exact hdeg' i hilt
        · have hieq : i = L'.length := by omega
          subst hieq
          have hget : (L' ++ [x])[L'.length] = x := by simp
          have htake : (L' ++ [x]).take L'.length = L' := by simp
          rw [hget, htake, hset']
          have hsub : twoCore G ∪ U' ⊆ twoCore G ∪ U :=
            Finset.union_subset_union_right (Finset.erase_subset x U)
          exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) hxdeg
  exact haux (Finset.univ \ twoCore G).card (Finset.univ \ twoCore G) rfl
    Finset.sdiff_disjoint

/-- Every graph with `twoCore G = ∅` is `2`-colorable (hence `K(G) = 1`). -/
lemma exists_two_coloring_of_twoCore_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hempty : twoCore G = ∅) : ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v := by
  classical
  obtain ⟨L, hnd, hset, hdeg⟩ := exists_twoCore_peeling_list G
  rw [hempty, Finset.sdiff_empty] at hset
  have hcol : ∀ k : ℕ, (hk : k ≤ L.length) →
      ∃ col : V → Bool, ∀ i j, (hi : i < k) → (hj : j < k) →
        G.Adj (L[i]'(by omega)) (L[j]'(by omega)) →
          col (L[i]'(by omega)) ≠ col (L[j]'(by omega)) := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨fun _ ↦ false, fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨col, hcolk⟩ := ih (Nat.le_of_succ_le hk)
      let x := L[k]'(by omega)
      let prev := (L.take k).toFinset.filter (G.Adj x)
      have hcard : prev.card ≤ 1 := by
        have h := hdeg k (by omega)
        rw [hempty, Finset.empty_union] at h
        exact h
      let c_x : Bool :=
        if hne : prev.Nonempty then !(col hne.choose) else false
      refine ⟨Function.update col x c_x, fun i j hi hj hadj ↦ ?_⟩
      have hL_inj : ∀ a b, (ha : a < L.length) → (hb : b < L.length) → L[a] = L[b] → a = b := by
        intro a b ha hb h
        exact (List.Nodup.getElem_inj_iff hnd).mp h
      by_cases hik : i = k
      · have hjk : j < k := by
          have hne : j ≠ k := by
            intro hjeq
            have heq : L[i]'(by omega) = L[j]'(by omega) := by congr 1; omega
            rw [heq] at hadj
            exact G.loopless _ hadj
          omega
        have hLi : L[i]'(by omega) = x := by simp [x, hik]
        have hne_jx : L[j]'(by omega) ≠ x := fun h ↦
          absurd (hL_inj j k (by omega) (by omega) h) (ne_of_lt hjk)
        have hmem_j : L[j]'(by omega) ∈ prev := by
          refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hLi ▸ hadj⟩
          have : L[j]'(by omega) = (L.take k)[j]'(by rw [List.length_take]; omega) := by
            simp [List.getElem_take]
          rw [this]; exact List.getElem_mem _
        have hne_prev : prev.Nonempty := ⟨L[j]'(by omega), hmem_j⟩
        have huniq : hne_prev.choose = L[j]'(by omega) :=
          (Finset.card_le_one.mp hcard) _ hne_prev.choose_spec _ hmem_j
        rw [hLi, Function.update_self, Function.update_of_ne hne_jx]
        simp only [c_x, hne_prev, ↓reduceDIte, huniq]
        cases col (L[j]'(by omega)) <;> decide
      · by_cases hjk : j = k
        · have hik' : i < k := by omega
          have hLj : L[j]'(by omega) = x := by simp [x, hjk]
          have hne_ix : L[i]'(by omega) ≠ x := fun h ↦
            absurd (hL_inj i k (by omega) (by omega) h) (ne_of_lt hik')
          have hmem_i : L[i]'(by omega) ∈ prev := by
            refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, (hLj ▸ hadj).symm⟩
            have : L[i]'(by omega) = (L.take k)[i]'(by rw [List.length_take]; omega) := by
              simp [List.getElem_take]
            rw [this]; exact List.getElem_mem _
          have hne_prev : prev.Nonempty := ⟨L[i]'(by omega), hmem_i⟩
          have huniq : hne_prev.choose = L[i]'(by omega) :=
            (Finset.card_le_one.mp hcard) _ hne_prev.choose_spec _ hmem_i
          rw [hLj, Function.update_self, Function.update_of_ne hne_ix]
          simp only [c_x, hne_prev, ↓reduceDIte, huniq]
          cases col (L[i]'(by omega)) <;> decide
        · have hi' : i < k := by omega
          have hj' : j < k := by omega
          have hne_ix : L[i]'(by omega) ≠ x := fun h ↦
            absurd (hL_inj i k (by omega) (by omega) h) (ne_of_lt hi')
          have hne_jx : L[j]'(by omega) ≠ x := fun h ↦
            absurd (hL_inj j k (by omega) (by omega) h) (ne_of_lt hj')
          rw [Function.update_of_ne hne_ix, Function.update_of_ne hne_jx]
          exact hcolk i j hi' hj' hadj
  obtain ⟨col, hcol⟩ := hcol L.length le_rfl
  refine ⟨col, fun u v hadj ↦ ?_⟩
  have hu : u ∈ L := List.mem_toFinset.mp (by rw [hset]; exact Finset.mem_univ u)
  have hv : v ∈ L := List.mem_toFinset.mp (by rw [hset]; exact Finset.mem_univ v)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact hcol i j hi hj hadj

/-- Every finite acyclic graph has empty `2`-core. -/
lemma twoCore_eq_empty_of_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) : twoCore G = ∅ := by
  classical
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let H := G.induce (twoCore G : Set V)
  have hH : H.IsAcyclic := hacyc.induce _
  let c : H.ConnectedComponent := H.connectedComponentMk ⟨v, hv⟩
  have hT : c.toSimpleGraph.IsTree := hH.isTree_connectedComponent c
  by_cases hnt : Nontrivial c.supp
  · haveI : Nontrivial c.supp := hnt
    obtain ⟨⟨⟨w, hw⟩, hwc⟩, hdeg1⟩ := hT.exists_vert_degree_one_of_nontrivial
    have h2 := isTwoCoreSubset_twoCore G w hw
    have hcard : ((twoCore G).filter (G.Adj w)).card =
        c.toSimpleGraph.degree ⟨⟨w, hw⟩, hwc⟩ := by
      refine Finset.card_bij
        (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).1⟩, by
          have hadj : H.Adj ⟨w, hw⟩ ⟨u, (Finset.mem_filter.mp hu).1⟩ :=
            (Finset.mem_filter.mp hu).2
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hwc⟩)
        (fun u hu ↦ (SimpleGraph.mem_neighborFinset c.toSimpleGraph _ _).mpr
          (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ congrArg (fun z : c.supp ↦ z.1.1) h)
        (fun x hx ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2,
          (SimpleGraph.mem_neighborFinset c.toSimpleGraph _ _).mp hx⟩, by ext; rfl⟩)
    omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h2 := isTwoCoreSubset_twoCore G v hv
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((twoCore G).filter (G.Adj v)).card)
    have huC := (Finset.mem_filter.mp hu).1
    have huv : G.Adj v u := (Finset.mem_filter.mp hu).2
    have huc : (⟨u, huC⟩ : {x // x ∈ twoCore G}) ∈ c.supp :=
      (SimpleGraph.ConnectedComponent.eq.mpr (show H.Adj ⟨v, hv⟩ ⟨u, huC⟩ from huv).reachable).symm
    have heq : (⟨⟨u, huC⟩, huc⟩ : c.supp) = ⟨⟨v, hv⟩, rfl⟩ := hnt.elim _ _
    have heqv : u = v := congrArg (fun z : c.supp ↦ z.1.1) heq
    exact G.loopless v (heqv ▸ huv)

lemma graphBound_one_of_twoCore_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hempty : twoCore G = ∅) : GraphBound G 1 := by
  obtain ⟨col, hcol⟩ := exists_two_coloring_of_twoCore_eq_empty hempty
  exact graphBound_one_of_bipartite col hcol

lemma graphBound_one_of_isAcyclic {G : SimpleGraph V} [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) : GraphBound G 1 :=
  graphBound_one_of_twoCore_eq_empty (twoCore_eq_empty_of_isAcyclic hacyc)
end TwoCoreDefs

section TwoCoreExtension

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma card_lt_rank_eq_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : GraphProfile G) (u w : V) (huw : G.Adj u w) :
    (Finset.univ.filter fun x ↦ G.Adj u x ∧ p.rank u x < p.rank u w).card = p.rank u w - 1 := by
  classical
  have h1 : 1 ≤ p.rank u w := p.rank_pos u w huw
  have hle : p.rank u w ≤ G.degree u := p.rank_le u w huw
  have hbij : ((Finset.univ.filter fun x ↦ G.Adj u x ∧ p.rank u x < p.rank u w).image (p.rank u)) =
      Finset.Ico 1 (p.rank u w) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨x, ⟨hux, hlt⟩, rfl⟩
      exact ⟨p.rank_pos u x hux, hlt⟩
    · rintro ⟨hr1, hrlt⟩
      have hsurj : Finset.Icc 1 (G.degree u) ⊆ (G.neighborFinset u).image (p.rank u) := by
        have hsub : (G.neighborFinset u).image (p.rank u) ⊆ Finset.Icc 1 (G.degree u) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          have haz := (SimpleGraph.mem_neighborFinset G u z).mp hz
          exact Finset.mem_Icc.mpr ⟨p.rank_pos u z haz, p.rank_le u z haz⟩
        have hcard : ((G.neighborFinset u).image (p.rank u)).card = (Finset.Icc 1 (G.degree u)).card := by
          rw [Finset.card_image_of_injOn (fun a ha b hb h ↦
                p.rank_inj u a b ((SimpleGraph.mem_neighborFinset G u a).mp ha)
                  ((SimpleGraph.mem_neighborFinset G u b).mp hb) h),
              SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]
          omega
        exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm ▸ Finset.Subset.rfl
      have hmem : r ∈ (G.neighborFinset u).image (p.rank u) :=
        hsurj (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
      rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨(SimpleGraph.mem_neighborFinset G u x).mp hx, hrlt⟩, rfl⟩
  have hinj : Set.InjOn (p.rank u)
      ((Finset.univ.filter fun x ↦ G.Adj u x ∧ p.rank u x < p.rank u w) : Set V) := by
    intro a ha b hb h
    exact p.rank_inj u a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 h
  rw [← Finset.card_image_of_injOn hinj, hbij, Nat.card_Ico]

/-- If `x` has at most `m` neighbors outside `A` and picks the highest-ranked neighbor in `A`
(or stays unmatched when `A` has no neighbor of `x`), its rank is at most `m + 1`. -/
private lemma rank_best_in_set_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : GraphProfile G) (u : V) (A : Finset V) (m : ℕ)
    (hbad : (Finset.univ.filter fun w ↦ G.Adj u w ∧ w ∉ A).card ≤ m) :
    (∀ w ∈ A, G.Adj u w → (∀ y ∈ A, G.Adj u y → p.rank u w ≤ p.rank u y) →
      p.rank u w ≤ m + 1) ∧
    ((∀ y ∈ A, ¬ G.Adj u y) → p.rank u u ≤ m + 1) := by
  classical
  constructor
  · intro w hwA huw hmin
    have hsub : (Finset.univ.filter fun x ↦ G.Adj u x ∧ p.rank u x < p.rank u w) ⊆
        (Finset.univ.filter fun x ↦ G.Adj u x ∧ x ∉ A) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, fun hxA ↦ ?_⟩
      have := hmin x hxA hx.1
      omega
    have hcard := card_lt_rank_eq_sub_one G p u w huw
    have hle := Finset.card_le_card hsub
    have hpos := p.rank_pos u w huw
    omega
  · intro hnone
    rw [p.rank_self u]
    have hsub : G.neighborFinset u ⊆ Finset.univ.filter fun x ↦ G.Adj u x ∧ x ∉ A := by
      intro x hx
      have hux := (SimpleGraph.mem_neighborFinset G u x).mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hux, fun hxA ↦ hnone x hxA hux⟩
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega

open Classical in
/-- Best rank achievable by `u ∈ twoCore G` using a neighbor outside `twoCore G` (or staying
unmatched if `u` has no neighbor outside `twoCore G`). -/
noncomputable def bestOutRank (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : GraphProfile G) (u : V) : ℕ :=
  let out := (Finset.univ \ twoCore G).filter (G.Adj u)
  if hne : out.Nonempty then
    p.rank u (out.exists_min_image (p.rank u) hne).choose
  else
    p.rank u u

lemma bestOutRank_le_twoCoreDeg_add_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : GraphProfile G) (u : V) :
    bestOutRank G p u ≤ twoCoreDeg G u + 1 := by
  classical
  unfold bestOutRank
  set out := (Finset.univ \ twoCore G).filter (G.Adj u)
  have hbad : (Finset.univ.filter fun w ↦ G.Adj u w ∧ w ∉ Finset.univ \ twoCore G).card ≤
      twoCoreDeg G u := by
    have hsub : (Finset.univ.filter fun w ↦ G.Adj u w ∧ w ∉ Finset.univ \ twoCore G) ⊆
        (twoCore G).filter (G.Adj u) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        not_not] at hw ⊢
      exact ⟨hw.2, hw.1⟩
    exact Finset.card_le_card hsub
  have hpair := rank_best_in_set_le G p u (Finset.univ \ twoCore G) (twoCoreDeg G u) hbad
  dsimp only
  split_ifs with hne
  · set w := (out.exists_min_image (p.rank u) hne).choose
    have hw_spec := (out.exists_min_image (p.rank u) hne).choose_spec
    have hw_mem := Finset.mem_filter.mp hw_spec.1
    exact hpair.1 w hw_mem.1 hw_mem.2 (fun y hy huy ↦ hw_spec.2 y (Finset.mem_filter.mpr ⟨hy, huy⟩))
  · refine hpair.2 (fun y hy huy ↦ hne ⟨y, Finset.mem_filter.mpr ⟨hy, huy⟩⟩)

omit [Fintype V] in
/-- Swap two distinct fixed points `a, b` of a matching `μ` to add edge `{a, b}`. -/
private def addEdgeMatching (μ : Matching V) {a b : V} (_hab : a ≠ b)
    (ha : μ.val a = a) (hb : μ.val b = b) : Matching V :=
  ⟨Equiv.swap a b * μ.val, by
    intro x
    show Equiv.swap a b (μ.val (Equiv.swap a b (μ.val x))) = x
    by_cases hxa : x = a
    · rw [hxa, ha, Equiv.swap_apply_left, hb, Equiv.swap_apply_right]
    by_cases hxb : x = b
    · rw [hxb, hb, Equiv.swap_apply_right, ha, Equiv.swap_apply_left]
    have hμa : μ.val x ≠ a := fun h ↦ hxa (by have := μ.2 x; rw [h, ha] at this; exact this.symm)
    have hμb : μ.val x ≠ b := fun h ↦ hxb (by have := μ.2 x; rw [h, hb] at this; exact this.symm)
    rw [Equiv.swap_apply_of_ne_of_ne hμa hμb, μ.2 x, Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩

omit [Fintype V] in
private lemma addEdgeMatching_left (μ : Matching V) {a b : V} (hab : a ≠ b)
    (ha : μ.val a = a) (hb : μ.val b = b) :
    (addEdgeMatching μ hab ha hb).val a = b := by
  show Equiv.swap a b (μ.val a) = b; rw [ha, Equiv.swap_apply_left]

omit [Fintype V] in
private lemma addEdgeMatching_right (μ : Matching V) {a b : V} (hab : a ≠ b)
    (ha : μ.val a = a) (hb : μ.val b = b) :
    (addEdgeMatching μ hab ha hb).val b = a := by
  show Equiv.swap a b (μ.val b) = a; rw [hb, Equiv.swap_apply_right]

omit [Fintype V] in
private lemma addEdgeMatching_other (μ : Matching V) {a b x : V} (hab : a ≠ b)
    (ha : μ.val a = a) (hb : μ.val b = b) (hxa : x ≠ a) (hxb : x ≠ b) :
    (addEdgeMatching μ hab ha hb).val x = μ.val x := by
  show Equiv.swap a b (μ.val x) = μ.val x
  have hμa : μ.val x ≠ a := fun h ↦ hxa (by have := μ.2 x; rw [h, ha] at this; exact this.symm)
  have hμb : μ.val x ≠ b := fun h ↦ hxb (by have := μ.2 x; rw [h, hb] at this; exact this.symm)
  exact Equiv.swap_apply_of_ne_of_ne hμa hμb

omit [Fintype V] in
private lemma isAcceptable_addEdgeMatching {G : SimpleGraph V} {μ : Matching V} {a b : V}
    (hacc : IsAcceptable G μ) (hadj : G.Adj a b) (ha : μ.val a = a) (hb : μ.val b = b) :
    IsAcceptable G (addEdgeMatching μ (G.ne_of_adj hadj) ha hb) := by
  intro x
  by_cases hxa : x = a
  · right; rw [hxa, addEdgeMatching_left]; exact hadj
  by_cases hxb : x = b
  · right; rw [hxb, addEdgeMatching_right]; exact hadj.symm
  rw [addEdgeMatching_other _ _ _ _ hxa hxb]; exact hacc x

/-- **Universal `2`-Core Pendant-Forest Extension.**
Any acceptable matching `μS` supported inside `twoCore G` extends to an acceptable matching `μ` on
all of `G` such that:
1. every `u ∈ twoCore G` moved by `μS` keeps its partner `μ u = μS u`;
2. every `u ∈ twoCore G` fixed by `μS` achieves `p.rank u (μ u) = bestOutRank G p u ≤ twoCoreDeg G u + 1`;
3. every unmatched edge `{x, y}` with at least one endpoint outside `twoCore G` has an endpoint of
   rank `≤ 2` (so cannot `k`-block for any `k ≥ 2`). -/
theorem exists_twoCore_extension (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : GraphProfile G) (μS : Matching V)
    (haccS : IsAcceptable G μS)
    (hsuppS : ∀ x, μS.val x ≠ x → x ∈ twoCore G) :
    ∃ μ : Matching V, IsAcceptable G μ ∧
      (∀ u ∈ twoCore G, μS.val u ≠ u → μ.val u = μS.val u) ∧
      (∀ u ∈ twoCore G, μS.val u = u → p.rank u (μ.val u) = bestOutRank G p u) ∧
      (∀ x y : V, G.Adj x y → (x ∉ twoCore G ∨ y ∉ twoCore G) → μ.val x ≠ y →
        p.rank x (μ.val x) ≤ 2 ∨ p.rank y (μ.val y) ≤ 2) := by
  classical
  obtain ⟨L, hnd, hset, hdeg⟩ := exists_twoCore_peeling_list G
  have hL_mem : ∀ x, x ∈ L ↔ x ∉ twoCore G := by
    intro x
    rw [← List.mem_toFinset, hset, Finset.mem_sdiff]
    simp
  have hL_inj : ∀ a b, (ha : a < L.length) → (hb : b < L.length) → L[a] = L[b] → a = b :=
    fun a b ha hb h ↦ (List.Nodup.getElem_inj_iff hnd).mp h
  -- Every vertex outside `twoCore G` has at most `1` neighbor in `twoCore G`.
  have hout_one_core : ∀ x, x ∉ twoCore G → ((twoCore G).filter (G.Adj x)).card ≤ 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem x).mpr hx)
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
      (hdeg i hi)
  -- Stage A: each `u ∈ twoCore G` fixed by `μS` grabs its best neighbor outside `twoCore G`.
  have hStageA : ∀ (C : Finset V), C ⊆ twoCore G →
      ∃ μA : Matching V, IsAcceptable G μA ∧
        (∀ u ∈ twoCore G, μS.val u ≠ u → μA.val u = μS.val u) ∧
        (∀ u ∈ C, μS.val u = u → p.rank u (μA.val u) = bestOutRank G p u) ∧
        (∀ u ∈ twoCore G, u ∉ C → μS.val u = u → μA.val u = u) ∧
        (∀ x, x ∉ twoCore G → μA.val x ≠ x → μA.val x ∈ C ∧ G.Adj x (μA.val x)) := by
    intro C
    induction C using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨μS, haccS, fun _ _ _ ↦ rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ _ _ h ↦ h, fun x hx hne ↦ absurd (hsuppS x hne) hx⟩
    | @insert u C huC ih =>
      intro hsub
      have huCore : u ∈ twoCore G := hsub (Finset.mem_insert_self u C)
      obtain ⟨μA, haccA, hmovA, hC_rk, houtC_fix, hcomplA⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert u C) hsub)
      by_cases hμSu : μS.val u = u
      · have hμAu : μA.val u = u := houtC_fix u huCore huC hμSu
        set out := (Finset.univ \ twoCore G).filter (G.Adj u)
        by_cases hne : out.Nonempty
        · set w := (out.exists_min_image (p.rank u) hne).choose
          have hw_spec := (out.exists_min_image (p.rank u) hne).choose_spec
          have hw_out : w ∉ twoCore G := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw_spec.1).1).2
          have huw : G.Adj u w := (Finset.mem_filter.mp hw_spec.1).2
          have hμAw : μA.val w = w := by
            by_contra hwm
            obtain ⟨hu'C, hwu'⟩ := hcomplA w hw_out hwm
            let u' := μA.val w
            have hu'Core : u' ∈ twoCore G := hsub (Finset.mem_insert_of_mem hu'C)
            have hne_uu' : u ≠ u' := fun h ↦ huC (h ▸ hu'C)
            have h2 : ({u, u'} : Finset V) ⊆ (twoCore G).filter (G.Adj w) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_filter.mpr ⟨huCore, huw.symm⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hu'Core, hwu'⟩
            have hle1 := hout_one_core w hw_out
            have hcard2 := Finset.card_le_card h2
            rw [Finset.card_pair hne_uu'] at hcard2
            omega
          let μA' := addEdgeMatching μA (G.ne_of_adj huw) hμAu hμAw
          refine ⟨μA', isAcceptable_addEdgeMatching haccA huw hμAu hμAw, ?_, ?_, ?_, ?_⟩
          · intro v hv hmv
            have hvu : v ≠ u := fun h ↦ hmv (h ▸ hμSu)
            have hvw : v ≠ w := fun h ↦ hw_out (h ▸ hv)
            rw [addEdgeMatching_other _ _ _ _ hvu hvw]
            exact hmovA v hv hmv
          · intro v hv hfv
            rcases Finset.mem_insert.mp hv with rfl | hvC
            · rw [addEdgeMatching_left]
              unfold bestOutRank; simp only [out, hne, ↓reduceDIte, w]
            · have hvu : v ≠ u := fun h ↦ huC (h ▸ hvC)
              have hvw : v ≠ w := fun h ↦ hw_out (h ▸ hsub (Finset.mem_insert_of_mem hvC))
              rw [addEdgeMatching_other _ _ _ _ hvu hvw]
              exact hC_rk v hvC hfv
          · intro v hv hvnot hfv
            have hvu : v ≠ u := fun h ↦ hvnot (h ▸ Finset.mem_insert_self u C)
            have hvC : v ∉ C := fun h ↦ hvnot (Finset.mem_insert_of_mem h)
            have hvw : v ≠ w := fun h ↦ hw_out (h ▸ hv)
            rw [addEdgeMatching_other _ _ _ _ hvu hvw]
            exact houtC_fix v hv hvC hfv
          · intro x hx hxm
            by_cases hxw : x = w
            · rw [hxw, addEdgeMatching_right]
              exact ⟨Finset.mem_insert_self u C, huw.symm⟩
            · have hxu : x ≠ u := fun h ↦ hx (h ▸ huCore)
              rw [addEdgeMatching_other _ _ _ _ hxu hxw] at hxm ⊢
              obtain ⟨hxC, hxadj⟩ := hcomplA x hx hxm
              exact ⟨Finset.mem_insert_of_mem hxC, hxadj⟩
        · refine ⟨μA, haccA, hmovA, ?_, ?_, ?_⟩
          · intro v hv hfv
            rcases Finset.mem_insert.mp hv with rfl | hvC
            · rw [hμAu]; unfold bestOutRank; simp only [out, hne, ↓reduceDIte]
            · exact hC_rk v hvC hfv
          · intro v hv hvnot hfv
            exact houtC_fix v hv (fun h ↦ hvnot (Finset.mem_insert_of_mem h)) hfv
          · intro x hx hxm
            obtain ⟨hxC, hxadj⟩ := hcomplA x hx hxm
            exact ⟨Finset.mem_insert_of_mem hxC, hxadj⟩
      · refine ⟨μA, haccA, hmovA, ?_, ?_, ?_⟩
        · intro v hv hfv
          rcases Finset.mem_insert.mp hv with rfl | hvC
          · exact absurd hfv hμSu
          · exact hC_rk v hvC hfv
        · intro v hv hvnot hfv
          exact houtC_fix v hv (fun h ↦ hvnot (Finset.mem_insert_of_mem h)) hfv
        · intro x hx hxm
          obtain ⟨hxC, hxadj⟩ := hcomplA x hx hxm
          exact ⟨Finset.mem_insert_of_mem hxC, hxadj⟩
  obtain ⟨μA, haccA, hmovA, hfixA, _, hcomplA⟩ := hStageA (twoCore G) Finset.Subset.rfl
  -- Stage B: top-down greedy matching along `L` (`i = 0 .. L.length`).
  -- For `j ≥ k`, `μ` only moves `L[j]` if `L[j]` is matched to a vertex in `twoCore G ∪ L.take k`.
  have hStageB : ∀ k : ℕ, (hk : k ≤ L.length) →
      ∃ μ : Matching V, IsAcceptable G μ ∧
        (∀ u ∈ twoCore G, μ.val u = μA.val u) ∧
        (∀ (j : ℕ) (hj : j < L.length), k ≤ j → μ.val L[j] ≠ L[j] →
          μ.val L[j] ∈ twoCore G ∪ (L.take k).toFinset ∧ G.Adj L[j] (μ.val L[j])) ∧
        (∀ (j : ℕ) (hj : j < k),
          μ.val (L[j]'(by omega)) ∈ twoCore G ∪ (L.take j).toFinset ∨
            p.rank (L[j]'(by omega)) (μ.val (L[j]'(by omega))) ≤ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨μA, haccA, fun _ _ ↦ rfl, ?_, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      intro j hj _ hne
      have hnotC : L[j] ∉ twoCore G := (hL_mem L[j]).mp (List.getElem_mem hj)
      obtain ⟨hC, hadj⟩ := hcomplA L[j] hnotC hne
      exact ⟨Finset.mem_union_left _ hC, hadj⟩
    | succ k ih =>
      intro hk
      obtain ⟨μ, hacc, hcore, htail, hhead⟩ := ih (Nat.le_of_succ_le hk)
      let x := L[k]'(by omega)
      have hx_notC : x ∉ twoCore G := (hL_mem x).mp (List.getElem_mem (by omega))
      by_cases hμx : μ.val x = x
      · let later := (L.drop (k + 1)).toFinset
        let cand := later.filter (G.Adj x)
        have hbad : (Finset.univ.filter fun w ↦ G.Adj x w ∧ w ∉ later).card ≤ 1 := by
          have hsub : (Finset.univ.filter fun w ↦ G.Adj x w ∧ w ∉ later) ⊆
              (twoCore G ∪ (L.take k).toFinset).filter (G.Adj x) := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            refine ⟨?_, hw.1⟩
            by_cases hwC : w ∈ twoCore G
            · exact Finset.mem_union_left _ hwC
            · apply Finset.mem_union_right
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hL_mem w).mpr hwC)
              have hjk : j ≠ k := by
                intro heq; subst heq; exact G.loopless x hw.1
              have hjlt : j < k := by
                by_contra hge
                have hgt : k + 1 ≤ j := by omega
                apply hw.2
                refine List.mem_toFinset.mpr ?_
                have hget : L[j] = (L.drop (k + 1))[j - (k + 1)]'(by rw [List.length_drop]; omega) := by
                  simp [List.getElem_drop, Nat.add_sub_of_le hgt]
                rw [hget]; exact List.getElem_mem _
              refine List.mem_toFinset.mpr ?_
              have hget : L[j] = (L.take k)[j]'(by rw [List.length_take]; omega) := by
                simp [List.getElem_take]
              rw [hget]; exact List.getElem_mem _
          exact le_trans (Finset.card_le_card hsub) (hdeg k (by omega))
        have hpair := rank_best_in_set_le G p x later 1 hbad
        by_cases hcand : cand.Nonempty
        · set y := (cand.exists_min_image (p.rank x) hcand).choose
          have hy_spec := (cand.exists_min_image (p.rank x) hcand).choose_spec
          have hy_later : y ∈ later := (Finset.mem_filter.mp hy_spec.1).1
          have hxy : G.Adj x y := (Finset.mem_filter.mp hy_spec.1).2
          have hy_memL : y ∈ L := List.mem_of_mem_drop (List.mem_toFinset.mp hy_later)
          obtain ⟨jy, hjy, hy_eq⟩ := List.getElem_of_mem hy_memL
          have hjy_gt : k < jy := by
            obtain ⟨t, ht, hdrop⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy_later)
            rw [List.length_drop] at ht
            rw [List.getElem_drop] at hdrop
            have heq_idx : k + 1 + t = jy := hL_inj (k + 1 + t) jy (by omega) hjy (hdrop.trans hy_eq.symm)
            omega
          have hμy : μ.val y = y := by
            by_contra hym
            rw [← hy_eq] at hym
            obtain ⟨hprev, hyadj⟩ := htail jy hjy (by omega) hym
            have hx_in_prev : x ∈ (L.take jy).toFinset := by
              refine List.mem_toFinset.mpr ?_
              have : x = (L.take jy)[k]'(by rw [List.length_take]; omega) := by
                simp [x, List.getElem_take]
              rw [this]; exact List.getElem_mem _
            have hne_xm : x ≠ μ.val L[jy] := by
              intro heq
              have hback := μ.2 L[jy]
              rw [← heq, hμx] at hback
              exact (ne_of_lt hjy_gt) (hL_inj k jy (by omega) hjy hback)
            have h2 : ({x, μ.val L[jy]} : Finset V) ⊆
                (twoCore G ∪ (L.take jy).toFinset).filter (G.Adj L[jy]) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx_in_prev, hy_eq ▸ hxy.symm⟩
              · rw [Finset.mem_singleton.mp hz']
                refine Finset.mem_filter.mpr ⟨?_, hyadj⟩
                rcases Finset.mem_union.mp hprev with hC | htk
                · exact Finset.mem_union_left _ hC
                · apply Finset.mem_union_right
                  have hmL := List.mem_toFinset.mp htk
                  obtain ⟨s, hs, hs_eq⟩ := List.getElem_of_mem hmL
                  rw [List.length_take] at hs
                  rw [List.getElem_take] at hs_eq
                  refine List.mem_toFinset.mpr ?_
                  rw [← hs_eq]
                  have : L[s]'(by omega) = (L.take jy)[s]'(by rw [List.length_take]; omega) := by
                    simp [List.getElem_take]
                  rw [this]; exact List.getElem_mem _
            have hle1 := hdeg jy hjy
            have hcard2 := Finset.card_le_card h2
            rw [Finset.card_pair hne_xm] at hcard2
            omega
          let μ' := addEdgeMatching μ (G.ne_of_adj hxy) hμx hμy
          refine ⟨μ', isAcceptable_addEdgeMatching hacc hxy hμx hμy, ?_, ?_, ?_⟩
          · intro u hu
            have hux : u ≠ x := fun h ↦ hx_notC (h ▸ hu)
            have huy : u ≠ y := fun h ↦ ((hL_mem y).mp hy_memL) (h ▸ hu)
            rw [addEdgeMatching_other _ _ _ _ hux huy]; exact hcore u hu
          · intro j hj hjk hne
            have hjx : L[j] ≠ x := fun h ↦ by
              have := hL_inj j k hj (by omega) h; omega
            by_cases hjy_eq : L[j] = y
            · rw [hjy_eq, addEdgeMatching_right]
              refine ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr ?_), hxy.symm⟩
              have : x = (L.take (k + 1))[k]'(by rw [List.length_take]; omega) := by
                simp [x, List.getElem_take]
              rw [this]; exact List.getElem_mem _
            · rw [addEdgeMatching_other _ _ _ _ hjx hjy_eq] at hne ⊢
              obtain ⟨hp, ha⟩ := htail j hj (by omega) hne
              refine ⟨?_, ha⟩
              rcases Finset.mem_union.mp hp with hC | htk
              · exact Finset.mem_union_left _ hC
              · apply Finset.mem_union_right
                obtain ⟨s, hs, hs_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp htk)
                rw [List.length_take] at hs; rw [List.getElem_take] at hs_eq
                refine List.mem_toFinset.mpr ?_
                rw [← hs_eq]
                have : L[s]'(by omega) = (L.take (k + 1))[s]'(by rw [List.length_take]; omega) := by
                  simp [List.getElem_take]
                rw [this]; exact List.getElem_mem _
          · intro j hj
            by_cases hjk : j = k
            · right
              have hLj : L[j]'(by omega) = x := by simp [x, hjk]
              rw [hLj, addEdgeMatching_left]
              exact hpair.1 y hy_later hxy (fun z hz hxz ↦
                hy_spec.2 z (Finset.mem_filter.mpr ⟨hz, hxz⟩))
            · have hjlt : j < k := by omega
              have hjx : L[j]'(by omega) ≠ x := fun h ↦ absurd (hL_inj j k (by omega) (by omega) h) hjk
              have hjy_ne : L[j]'(by omega) ≠ y := fun h ↦ by
                have := hL_inj j jy (by omega) hjy (h.trans hy_eq.symm); omega
              rw [addEdgeMatching_other _ _ _ _ hjx hjy_ne]
              exact hhead j hjlt
        · refine ⟨μ, hacc, hcore, ?_, ?_⟩
          · intro j hj hjk hne
            obtain ⟨hp, ha⟩ := htail j hj (by omega) hne
            refine ⟨?_, ha⟩
            rcases Finset.mem_union.mp hp with hC | htk
            · exact Finset.mem_union_left _ hC
            · apply Finset.mem_union_right
              obtain ⟨s, hs, hs_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp htk)
              rw [List.length_take] at hs; rw [List.getElem_take] at hs_eq
              refine List.mem_toFinset.mpr ?_
              rw [← hs_eq]
              have : L[s]'(by omega) = (L.take (k + 1))[s]'(by rw [List.length_take]; omega) := by
                simp [List.getElem_take]
              rw [this]; exact List.getElem_mem _
          · intro j hj
            by_cases hjk : j = k
            · right
              have hLj : L[j]'(by omega) = x := by simp [x, hjk]
              rw [hLj, hμx]
              exact hpair.2 (fun z hz hxz ↦ hcand ⟨z, Finset.mem_filter.mpr ⟨hz, hxz⟩⟩)
            · exact hhead j (by omega)
      · refine ⟨μ, hacc, hcore, ?_, ?_⟩
        · intro j hj hjk hne
          obtain ⟨hp, ha⟩ := htail j hj (by omega) hne
          refine ⟨?_, ha⟩
          rcases Finset.mem_union.mp hp with hC | htk
          · exact Finset.mem_union_left _ hC
          · apply Finset.mem_union_right
            obtain ⟨s, hs, hs_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp htk)
            rw [List.length_take] at hs; rw [List.getElem_take] at hs_eq
            refine List.mem_toFinset.mpr ?_
            rw [← hs_eq]
            have : L[s]'(by omega) = (L.take (k + 1))[s]'(by rw [List.length_take]; omega) := by
              simp [List.getElem_take]
            rw [this]; exact List.getElem_mem _
        · intro j hj
          by_cases hjk : j = k
          · left
            have hLj : L[j]'(by omega) = x := by simp [x, hjk]
            rw [hLj]
            have htk := (htail k (by omega) le_rfl hμx).1
            simpa [hjk] using htk
          · exact hhead j (by omega)
  obtain ⟨μ, hacc, hcore, _, hhead⟩ := hStageB L.length le_rfl
  refine ⟨μ, hacc, ?_, ?_, ?_⟩
  · intro u hu hmv
    rw [hcore u hu, hmovA u hu hmv]
  · intro u hu hfv
    rw [hcore u hu, hfixA u hu hfv]
  · -- Check every unmatched edge `{x, y}` touching `V \ twoCore G`.
    intro x y hxy hor hne
    -- Helper: if `z = L[j]` has an adjacent vertex `w ∈ twoCore G ∪ (L.take j).toFinset` with
    -- `μ.val z ≠ w`, then `p.rank z (μ.val z) ≤ 2`!
    have hchild : ∀ (j : ℕ) (hj : j < L.length) (w : V),
        G.Adj L[j] w → w ∈ twoCore G ∪ (L.take j).toFinset → μ.val L[j] ≠ w →
        p.rank L[j] (μ.val L[j]) ≤ 2 := by
      intro j hj w hzw hw_prev hne_zw
      rcases hhead j hj with hμ_prev | hrk
      · exfalso
        have hμ_adj : G.Adj L[j] (μ.val L[j]) := by
          rcases hacc L[j] with hfix | hadj
          · exfalso
            rw [hfix] at hμ_prev
            rcases Finset.mem_union.mp hμ_prev with hC | htk
            · exact ((hL_mem L[j]).mp (List.getElem_mem hj)) hC
            · obtain ⟨s, hs, hs_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp htk)
              rw [List.length_take] at hs; rw [List.getElem_take] at hs_eq
              have := hL_inj s j (by omega) hj hs_eq; omega
          · exact hadj
        have h2 : ({w, μ.val L[j]} : Finset V) ⊆
            (twoCore G ∪ (L.take j).toFinset).filter (G.Adj L[j]) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hw_prev, hzw⟩
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hμ_prev, hμ_adj⟩
        have hcard2 := Finset.card_le_card h2
        rw [Finset.card_pair hne_zw.symm] at hcard2
        have := hdeg j hj
        omega
      · exact hrk
    by_cases hxC : x ∈ twoCore G
    · have hyC : y ∉ twoCore G := hor.resolve_left (not_not.mpr hxC)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hL_mem y).mpr hyC)
      have hne_yx : μ.val L[j] ≠ x := fun h ↦ hne (by rw [← h, μ.2])
      exact Or.inr (hchild j hj x hxy.symm (Finset.mem_union_left _ hxC) hne_yx)
    · by_cases hyC : y ∈ twoCore G
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem x).mpr hxC)
        exact Or.inl (hchild i hi y hxy (Finset.mem_union_left _ hyC) hne)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem x).mpr hxC)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hL_mem y).mpr hyC)
        rcases lt_trichotomy i j with hij | rfl | hji
        · right
          have hmem : L[i] ∈ (L.take j).toFinset := by
            refine List.mem_toFinset.mpr ?_
            have : L[i] = (L.take j)[i]'(by rw [List.length_take]; omega) := by simp [List.getElem_take]
            rw [this]; exact List.getElem_mem _
          have hne_yx : μ.val L[j] ≠ L[i] := fun h ↦ hne (by rw [← h, μ.2])
          exact hchild j hj L[i] hxy.symm (Finset.mem_union_right _ hmem) hne_yx
        · exact absurd hxy (G.loopless _)
        · left
          have hmem : L[j] ∈ (L.take i).toFinset := by
            refine List.mem_toFinset.mpr ?_
            have : L[j] = (L.take i)[j]'(by rw [List.length_take]; omega) := by simp [List.getElem_take]
            rw [this]; exact List.getElem_mem _
          exact hchild i hi L[j] hxy (Finset.mem_union_right _ hmem) hne

end TwoCoreExtension

section TwoCoreUpperBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `B ≤ G` preserving strict order. -/
private def restrictProfileTC {G B : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel B.Adj]
    (hBG : B ≤ G) (p : GraphProfile G) : GraphProfile B where
  rank i j :=
    if B.Adj i j then
      ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i j).card
    else
      B.degree i + 1
  rank_pos i j h := by
    rw [if_pos h]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset B i j).mpr h, le_rfl⟩⟩
  rank_le i j h := by
    rw [if_pos h, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rank_inj i j₁ j₂ h₁ h₂ heq := by
    rw [if_pos h₁, if_pos h₂] at heq
    have hlt : ∀ a b, B.Adj i a → B.Adj i b → p.rank i a < p.rank i b →
        ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i a).card <
        ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i b).card := by
      intro a b ha hb hab
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
        intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, le_trans hw.2 (le_of_lt hab)⟩
    rcases lt_trichotomy (p.rank i j₁) (p.rank i j₂) with hlt12 | hEq | hgt12
    · exact absurd heq (ne_of_lt (hlt j₁ j₂ h₁ h₂ hlt12))
    · exact p.rank_inj i j₁ j₂ (hBG h₁) (hBG h₂) hEq
    · exact absurd heq.symm (ne_of_lt (hlt j₂ j₁ h₂ h₁ hgt12))
  rank_self i := by
    rw [if_neg (B.loopless i)]

omit [DecidableEq V] in
open Classical in
private theorem restrictProfileTC_rank_lt {G B : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : V}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfileTC hBG p).rank i a < (restrictProfileTC hBG p).rank i b := by
  show (if B.Adj i a then _ else _) < (if B.Adj i b then _ else _)
  rw [if_pos ha, if_pos hb]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
    intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, le_trans hw.2 (le_of_lt hlt)⟩

/-- Existence of a maximal mutual-top-`k` matching supported inside a vertex subset `S`. -/
private lemma exists_max_good_matching_in {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (S : Finset V) :
    ∃ μ₀ : Matching V,
      IsAcceptable G μ₀ ∧
      (∀ x, μ₀.val x ≠ x → x ∈ S) ∧
      (∀ x, μ₀.val x ≠ x → p.rank x (μ₀.val x) ≤ k) ∧
      (∀ u ∈ S, ∀ v ∈ S, μ₀.val u = u → μ₀.val v = v → G.Adj u v →
        ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k)) := by
  classical
  let Good (μ : Matching V) : Prop :=
    IsAcceptable G μ ∧ (∀ x, μ.val x ≠ x → x ∈ S) ∧ (∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k)
  let goods : Finset (Matching V) := Finset.univ.filter Good
  have hne : goods.Nonempty := ⟨emptyMatching V, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ :=
    Finset.exists_max_image goods (fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card) hne
  obtain ⟨hacc, hsup, hgood⟩ := (Finset.mem_filter.mp hμ₀_mem).2
  refine ⟨μ₀, hacc, hsup, hgood, fun u hu v hv hfu hfv huv ⟨hruv, hrvu⟩ ↦ ?_⟩
  let μ' := addEdgeMatching μ₀ (G.ne_of_adj huv) hfu hfv
  have hgood' : Good μ' := by
    refine ⟨isAcceptable_addEdgeMatching hacc huv hfu hfv, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hxu : x = u
      · exact hxu ▸ hu
      · by_cases hxv : x = v
        · exact hxv ▸ hv
        · rw [addEdgeMatching_other _ _ _ _ hxu hxv] at hx; exact hsup x hx
    · by_cases hxu : x = u
      · rw [hxu, addEdgeMatching_left]; exact hruv
      · by_cases hxv : x = v
        · rw [hxv, addEdgeMatching_right]; exact hrvu
        · rw [addEdgeMatching_other _ _ _ _ hxu hxv] at hx ⊢; exact hgood x hx
  have hsub : (Finset.univ.filter fun x ↦ μ₀.val x ≠ x) ⊂
      (Finset.univ.filter fun x ↦ μ'.val x ≠ x) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩, ?_⟩
      · rw [addEdgeMatching_left]; exact (G.ne_of_adj huv).symm
      · simp [hfu]
    · intro x hx
      have hxm := (Finset.mem_filter.mp hx).2
      have hxu : x ≠ u := fun h ↦ hxm (h ▸ hfu)
      have hxv : x ≠ v := fun h ↦ hxm (h ▸ hfv)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rw [addEdgeMatching_other _ _ _ _ hxu hxv]; exact hxm
  have hlt := Finset.card_lt_card hsub
  have hle := hμ₀_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)
  omega

/-- **Master `2`-Core Asymmetric Bipartite High-Degree Bound (Theorem 50a).**
For any `k ≥ 2`, if the high-core-degree vertices `H_k = {v ∈ twoCore G : 2 * k ≤ twoCoreDeg G v}`
have a `2`-coloring `col : V → Bool` such that every `v ∈ H_k` with `col v = false` has
`twoCoreDeg G v ≤ 2 * k` (while `col v = true` has unrestricted `twoCoreDeg` and ALL vertices
have unrestricted `G.degree`), then `GraphBound G k` (`K(G) ≤ k`). -/
theorem graphBound_of_twoCore_highDeg_bipartite_asym {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (col : V → Bool)
    (hbip : ∀ u ∈ twoCore G, ∀ v ∈ twoCore G, G.Adj u v →
      2 * k ≤ twoCoreDeg G u → 2 * k ≤ twoCoreDeg G v → col u ≠ col v)
    (hcap : ∀ v ∈ twoCore G, 2 * k ≤ twoCoreDeg G v → col v = false → twoCoreDeg G v ≤ 2 * k) :
    GraphBound G k := by
  classical
  intro p
  let H := twoCore G
  obtain ⟨μ₀, hμ₀_acc, hμ₀_supp, hμ₀_rk, hμ₀_max⟩ := exists_max_good_matching_in p k H
  let isA : V → Prop := fun v ↦ v ∈ H ∧ 2 * k ≤ twoCoreDeg G v ∧ col v = true
  let isB : V → Prop := fun v ↦ v ∈ H ∧ 2 * k ≤ twoCoreDeg G v ∧ col v = false
  let isL : V → Prop := fun v ↦ v ∈ H ∧ twoCoreDeg G v < 2 * k
  -- Stage 1 bipartite graph B₁ inside H \ moved(μ₀), keeping only edges strictly better than
  -- `bestOutRank` for both endpoints.
  let B₁ : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ μ₀.val u = u ∧ μ₀.val v = v ∧
        p.rank u v < bestOutRank G p u ∧ p.rank v u < bestOutRank G p v ∧
        ((isA u ∧ isB v) ∨ (isB u ∧ isA v) ∨
         (isA u ∧ isL v ∧ p.rank v u ≤ k) ∨ (isL u ∧ isA v ∧ p.rank u v ≤ k))
      symm := by
        intro u v ⟨hadj, h0u, h0v, hru, hrv, hcase⟩
        refine ⟨hadj.symm, h0v, h0u, hrv, hru, ?_⟩
        rcases hcase with h | h | h | h
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
        · exact Or.inl ⟨h.2, h.1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
      loopless := fun _ h ↦ G.loopless _ h.1 }
  have hB₁G : B₁ ≤ G := fun _ _ h ↦ h.1
  let c₁ : V → Bool := fun v ↦ decide (isA v)
  have hc₁ : ∀ u v, B₁.Adj u v → c₁ u ≠ c₁ v := by
    intro u v ⟨_, _, _, _, _, hcase⟩
    rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
    · have hnv : ¬ isA v := fun h ↦ Bool.noConfusion (hv.2.2.symm.trans h.2.2)
      simp [c₁, hu, hnv]
    · have hnu : ¬ isA u := fun h ↦ Bool.noConfusion (hu.2.2.symm.trans h.2.2)
      simp [c₁, hnu, hv]
    · have hnv : ¬ isA v := fun h ↦ Nat.not_le_of_gt hv.2 h.2.1
      simp [c₁, hu, hnv]
    · have hnu : ¬ isA u := fun h ↦ Nat.not_le_of_gt hu.2 h.2.1
      simp [c₁, hnu, hv]
  let p₁ := restrictProfileTC hB₁G p
  obtain ⟨ν₁, hν₁_acc, hν₁_stab⟩ := graphBound_one_of_bipartite c₁ hc₁ p₁
  have hdisj₁ : ∀ x, ν₁.val x ≠ x → μ₀.val x = x := fun x hx ↦
    ((hν₁_acc x).resolve_left hx).2.1
  have hν₁_Gacc : IsAcceptable G ν₁ := fun x ↦ (hν₁_acc x).imp id (fun h ↦ hB₁G h)
  have hν₁_supp : ∀ x, ν₁.val x ≠ x → x ∈ H := by
    intro x hx
    rcases ((hν₁_acc x).resolve_left hx).2.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h.1
    · exact h.1
    · exact h.1
    · exact h.1
  -- Stage 2 bipartite graph B₂ inside H \ moved(μ₀ ∪ ν₁).
  let B₂ : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ μ₀.val u = u ∧ μ₀.val v = v ∧
        ν₁.val u = u ∧ ν₁.val v = v ∧
        p.rank u v < bestOutRank G p u ∧ p.rank v u < bestOutRank G p v ∧
        ((isB u ∧ isL v ∧ p.rank v u ≤ k) ∨ (isL u ∧ isB v ∧ p.rank u v ≤ k))
      symm := by
        intro u v ⟨hadj, h0u, h0v, h1u, h1v, hru, hrv, hcase⟩
        refine ⟨hadj.symm, h0v, h0u, h1v, h1u, hrv, hru, ?_⟩
        rcases hcase with h | h
        · exact Or.inr ⟨h.2.1, h.1, h.2.2⟩
        · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
      loopless := fun _ h ↦ G.loopless _ h.1 }
  have hB₂G : B₂ ≤ G := fun _ _ h ↦ h.1
  let c₂ : V → Bool := fun v ↦ decide (isB v)
  have hc₂ : ∀ u v, B₂.Adj u v → c₂ u ≠ c₂ v := by
    intro u v ⟨_, _, _, _, _, _, _, hcase⟩
    rcases hcase with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
    · have hnv : ¬ isB v := fun h ↦ Nat.not_le_of_gt hv.2 h.2.1
      simp [c₂, hu, hnv]
    · have hnu : ¬ isB u := fun h ↦ Nat.not_le_of_gt hu.2 h.2.1
      simp [c₂, hnu, hv]
  let p₂ := restrictProfileTC hB₂G p
  obtain ⟨ν₂, hν₂_acc, hν₂_stab⟩ := graphBound_one_of_bipartite c₂ hc₂ p₂
  let μ₁ := unionDisjoint μ₀ ν₁ hdisj₁
  have hμ₁_acc : IsAcceptable G μ₁ := isAcceptable_unionDisjoint hdisj₁ hμ₀_acc hν₁_Gacc
  have hdisj₂ : ∀ x, ν₂.val x ≠ x → μ₁.val x = x := by
    intro x hx
    have hB₂x := (hν₂_acc x).resolve_left hx
    rw [unionDisjoint_apply_of_fixed hdisj₁ hB₂x.2.1, hB₂x.2.2.2.1]
  have hν₂_Gacc : IsAcceptable G ν₂ := fun x ↦ (hν₂_acc x).imp id (fun h ↦ hB₂G h)
  have hν₂_supp : ∀ x, ν₂.val x ≠ x → x ∈ H := by
    intro x hx
    rcases ((hν₂_acc x).resolve_left hx).2.2.2.2.2.2.2 with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h.1
    · exact h.1
  let μS := unionDisjoint μ₁ ν₂ hdisj₂
  have hμS_acc : IsAcceptable G μS := isAcceptable_unionDisjoint hdisj₂ hμ₁_acc hν₂_Gacc
  have hμS_supp : ∀ x, μS.val x ≠ x → x ∈ H := by
    intro x hx
    by_cases h0 : μ₀.val x = x
    · by_cases h1 : ν₁.val x = x
      · have hμ₁x : μ₁.val x = x := by rw [unionDisjoint_apply_of_fixed hdisj₁ h0, h1]
        rw [unionDisjoint_apply_of_fixed hdisj₂ hμ₁x] at hx
        exact hν₂_supp x hx
      · exact hν₁_supp x h1
    · exact hμ₀_supp x h0
  -- Stage 3: extend `μS` from `twoCore G` to all of `G` via `exists_twoCore_extension`.
  obtain ⟨μ, hμ_acc, hμ_mov, hμ_fix, hμ_out⟩ := exists_twoCore_extension G p μS hμS_acc hμS_supp
  -- Characterize `μS` and `μ` on `H`.
  have hμS_of_μ₀ : ∀ x, μ₀.val x ≠ x → μS.val x = μ₀.val x := by
    intro x hx
    have h1 : μ₁.val x = μ₀.val x := unionDisjoint_apply_of_moved hdisj₁ hx
    rw [unionDisjoint_apply_of_moved hdisj₂ (h1 ▸ hx), h1]
  have hμS_of_ν₁ : ∀ x, μ₀.val x = x → ν₁.val x ≠ x → μS.val x = ν₁.val x := by
    intro x h0 h1
    have hμ₁x : μ₁.val x = ν₁.val x := unionDisjoint_apply_of_fixed hdisj₁ h0
    rw [unionDisjoint_apply_of_moved hdisj₂ (hμ₁x ▸ h1), hμ₁x]
  have hμS_of_ν₂ : ∀ x, μ₀.val x = x → ν₁.val x = x → μS.val x = ν₂.val x := by
    intro x h0 h1
    have hμ₁x : μ₁.val x = x := by rw [unionDisjoint_apply_of_fixed hdisj₁ h0, h1]
    exact unionDisjoint_apply_of_fixed hdisj₂ hμ₁x
  have hν₂_fix_A : ∀ x, isA x → ν₂.val x = x := by
    intro x hxA
    by_contra hxne
    rcases ((hν₂_acc x).resolve_left hxne).2.2.2.2.2.2.2 with ⟨hxB, _, _⟩ | ⟨hxL, _, _⟩
    · exact Bool.noConfusion (hxA.2.2.symm.trans hxB.2.2)
    · exact Nat.not_le_of_gt hxL.2 hxA.2.1
  -- For every `x ∈ H` with `μ₀ x = x`, `p.rank x (μ x) ≤ bestOutRank G p x`.
  have hrk_le_best : ∀ x ∈ H, μ₀.val x = x → p.rank x (μ.val x) ≤ bestOutRank G p x := by
    intro x hxH h0
    by_cases hS : μS.val x = x
    · rw [hμ_fix x hxH hS]
    · rw [hμ_mov x hxH hS]
      by_cases h1 : ν₁.val x = x
      · rw [hμS_of_ν₂ x h0 h1] at hS ⊢
        exact le_of_lt ((hν₂_acc x).resolve_left hS).2.2.2.2.2.1
      · rw [hμS_of_ν₁ x h0 h1]
        exact le_of_lt ((hν₁_acc x).resolve_left h1).2.2.2.1
  -- Every `L`-vertex moved by `μS` (with `μ₀ x = x`) has `p.rank x (μ x) ≤ k`.
  have hL_shield : ∀ x, isL x → μ₀.val x = x → μS.val x ≠ x → p.rank x (μ.val x) ≤ k := by
    intro x hxL h0 hS
    rw [hμ_mov x hxL.1 hS]
    by_cases h1 : ν₁.val x = x
    · rw [hμS_of_ν₂ x h0 h1] at hS ⊢
      rcases ((hν₂_acc x).resolve_left hS).2.2.2.2.2.2.2 with ⟨hxB, _, _⟩ | ⟨_, _, hrk⟩
      · exact False.elim (Nat.not_le_of_gt hxL.2 hxB.2.1)
      · exact hrk
    · rw [hμS_of_ν₁ x h0 h1]
      rcases ((hν₁_acc x).resolve_left h1).2.2.2.2.2 with ⟨hxA, _⟩ | ⟨hxB, _⟩ | ⟨hxA, _, _⟩ | ⟨_, _, hrk⟩
      · exact False.elim (Nat.not_le_of_gt hxL.2 hxA.2.1)
      · exact False.elim (Nat.not_le_of_gt hxL.2 hxB.2.1)
      · exact False.elim (Nat.not_le_of_gt hxL.2 hxA.2.1)
      · exact hrk
  have hL_unmatched_and_top : ∀ x y, isL x → μ₀.val x = x → G.Adj x y →
      p.rank x y + k ≤ p.rank x (μ.val x) →
      μS.val x = x ∧ ν₁.val x = x ∧ ν₂.val x = x ∧ p.rank x y ≤ k := by
    intro x y hxL h0 hadj hgain
    have hSx : μS.val x = x := by
      by_contra hne
      have hrk := hL_shield x hxL h0 hne
      have hpos := p.rank_pos x y hadj
      omega
    have h1x : ν₁.val x = x := by
      by_contra h1
      exact h1 ((hμS_of_ν₁ x h0 h1).symm.trans hSx)
    have h2x : ν₂.val x = x := by
      rw [← hμS_of_ν₂ x h0 h1x]; exact hSx
    have hrk : p.rank x y ≤ k := by
      rw [hμ_fix x hxL.1 hSx] at hgain
      have hbo := bestOutRank_le_twoCoreDeg_add_one G p x
      have hdeg := hxL.2
      omega
    exact ⟨hSx, h1x, h2x, hrk⟩
  -- Lift strict improvements in `p` to 1-blockers of `ν₁` / `ν₂`.
  have hno_blk_B₁ : ∀ a b, B₁.Adj a b → ν₁.val a ≠ b →
      (ν₁.val a = a ∨ p.rank a b < p.rank a (ν₁.val a)) →
      (ν₁.val b = b ∨ p.rank b a < p.rank b (ν₁.val b)) → False := by
    intro a b hBab hne ha_cond hb_cond
    apply hν₁_stab a b
    refine ⟨hBab, hne, ?_, ?_⟩
    · rcases ha_cond with hνa | ha_lt
      · rw [hνa]; have := p₁.rank_lt_self hBab; omega
      · by_cases hνa : ν₁.val a = a
        · rw [hνa]; have := p₁.rank_lt_self hBab; omega
        · have hBa : B₁.Adj a (ν₁.val a) := (hν₁_acc a).resolve_left hνa
          have hlt : p₁.rank a b < p₁.rank a (ν₁.val a) :=
            restrictProfileTC_rank_lt hB₁G p hBab hBa ha_lt
          omega
    · rcases hb_cond with hνb | hb_lt
      · rw [hνb]; have := p₁.rank_lt_self hBab.symm; omega
      · by_cases hνb : ν₁.val b = b
        · rw [hνb]; have := p₁.rank_lt_self hBab.symm; omega
        · have hBb : B₁.Adj b (ν₁.val b) := (hν₁_acc b).resolve_left hνb
          have hlt : p₁.rank b a < p₁.rank b (ν₁.val b) :=
            restrictProfileTC_rank_lt hB₁G p hBab.symm hBb hb_lt
          omega
  have hno_blk_B₂ : ∀ a b, B₂.Adj a b → ν₂.val a ≠ b →
      (ν₂.val a = a ∨ p.rank a b < p.rank a (ν₂.val a)) →
      (ν₂.val b = b ∨ p.rank b a < p.rank b (ν₂.val b)) → False := by
    intro a b hBab hne ha_cond hb_cond
    apply hν₂_stab a b
    refine ⟨hBab, hne, ?_, ?_⟩
    · rcases ha_cond with hνa | ha_lt
      · rw [hνa]; have := p₂.rank_lt_self hBab; omega
      · by_cases hνa : ν₂.val a = a
        · rw [hνa]; have := p₂.rank_lt_self hBab; omega
        · have hBa : B₂.Adj a (ν₂.val a) := (hν₂_acc a).resolve_left hνa
          have hlt : p₂.rank a b < p₂.rank a (ν₂.val a) :=
            restrictProfileTC_rank_lt hB₂G p hBab hBa ha_lt
          omega
    · rcases hb_cond with hνb | hb_lt
      · rw [hνb]; have := p₂.rank_lt_self hBab.symm; omega
      · by_cases hνb : ν₂.val b = b
        · rw [hνb]; have := p₂.rank_lt_self hBab.symm; omega
        · have hBb : B₂.Adj b (ν₂.val b) := (hν₂_acc b).resolve_left hνb
          have hlt : p₂.rank b a < p₂.rank b (ν₂.val b) :=
            restrictProfileTC_rank_lt hB₂G p hBab.symm hBb hb_lt
          omega
  -- Helper: if `ν₁ x ≠ x` and `μ₀ x = x`, then `μ x = ν₁ x`.
  have hμ_eq_ν₁ : ∀ x ∈ H, μ₀.val x = x → ν₁.val x ≠ x → μ.val x = ν₁.val x := by
    intro x hxH h0 h1
    have hS : μS.val x = ν₁.val x := hμS_of_ν₁ x h0 h1
    rw [hμ_mov x hxH (hS ▸ h1), hS]
  -- Case contradictions inside `H`.
  have hno_AB : ∀ a b, isA a → isB b → G.Adj a b → μ₀.val a = a → μ₀.val b = b →
      μ.val a ≠ b → p.rank a b + k ≤ p.rank a (μ.val a) →
      p.rank b a + k ≤ p.rank b (μ.val b) → False := by
    intro a b haA hbB hadj h0a h0b hne ha_gain hb_gain
    have hab_bo : p.rank a b < bestOutRank G p a :=
      lt_of_lt_of_le (by omega) (hrk_le_best a haA.1 h0a)
    have hba_bo : p.rank b a < bestOutRank G p b :=
      lt_of_lt_of_le (by omega) (hrk_le_best b hbB.1 h0b)
    have hBab : B₁.Adj a b := ⟨hadj, h0a, h0b, hab_bo, hba_bo, Or.inl ⟨haA, hbB⟩⟩
    have hν₁_ne : ν₁.val a ≠ b := by
      intro heq
      have h1a : ν₁.val a ≠ a := by rw [heq]; exact (G.ne_of_adj hadj).symm
      exact hne ((hμ_eq_ν₁ a haA.1 h0a h1a).trans heq)
    have ha_cond : ν₁.val a = a ∨ p.rank a b < p.rank a (ν₁.val a) := by
      by_cases h1a : ν₁.val a = a
      · exact Or.inl h1a
      · right; rw [hμ_eq_ν₁ a haA.1 h0a h1a] at ha_gain; omega
    have hb_cond : ν₁.val b = b ∨ p.rank b a < p.rank b (ν₁.val b) := by
      by_cases h1b : ν₁.val b = b
      · exact Or.inl h1b
      · right; rw [hμ_eq_ν₁ b hbB.1 h0b h1b] at hb_gain; omega
    exact hno_blk_B₁ a b hBab hν₁_ne ha_cond hb_cond
  have hno_AL : ∀ a c, isA a → isL c → G.Adj a c → μ₀.val a = a → μ₀.val c = c →
      μ.val a ≠ c → p.rank a c + k ≤ p.rank a (μ.val a) →
      p.rank c a + k ≤ p.rank c (μ.val c) → False := by
    intro a c haA hcL hadj h0a h0c hne ha_gain hc_gain
    obtain ⟨_, h1c, _, hrca⟩ := hL_unmatched_and_top c a hcL h0c hadj.symm hc_gain
    have hac_bo : p.rank a c < bestOutRank G p a :=
      lt_of_lt_of_le (by omega) (hrk_le_best a haA.1 h0a)
    have hca_bo : p.rank c a < bestOutRank G p c :=
      lt_of_lt_of_le (by omega) (hrk_le_best c hcL.1 h0c)
    have hBac : B₁.Adj a c :=
      ⟨hadj, h0a, h0c, hac_bo, hca_bo, Or.inr (Or.inr (Or.inl ⟨haA, hcL, hrca⟩))⟩
    have hν₁_ne : ν₁.val a ≠ c := by
      intro heq
      have h1a : ν₁.val a ≠ a := by rw [heq]; exact (G.ne_of_adj hadj).symm
      exact hne ((hμ_eq_ν₁ a haA.1 h0a h1a).trans heq)
    have ha_cond : ν₁.val a = a ∨ p.rank a c < p.rank a (ν₁.val a) := by
      by_cases h1a : ν₁.val a = a
      · exact Or.inl h1a
      · right; rw [hμ_eq_ν₁ a haA.1 h0a h1a] at ha_gain; omega
    exact hno_blk_B₁ a c hBac hν₁_ne ha_cond (Or.inl h1c)
  have hno_BL : ∀ b c, isB b → isL c → G.Adj b c → μ₀.val b = b → μ₀.val c = c →
      μ.val b ≠ c → p.rank b c + k ≤ p.rank b (μ.val b) →
      p.rank c b + k ≤ p.rank c (μ.val c) → False := by
    intro b c hbB hcL hadj h0b h0c hne hb_gain hc_gain
    obtain ⟨_, h1c, h2c, hrcb⟩ := hL_unmatched_and_top c b hcL h0c hadj.symm hc_gain
    have hbc_bo : p.rank b c < bestOutRank G p b :=
      lt_of_lt_of_le (by omega) (hrk_le_best b hbB.1 h0b)
    have hcb_bo : p.rank c b < bestOutRank G p c :=
      lt_of_lt_of_le (by omega) (hrk_le_best c hcL.1 h0c)
    by_cases h1b : ν₁.val b = b
    · have hBbc : B₂.Adj b c :=
        ⟨hadj, h0b, h0c, h1b, h1c, hbc_bo, hcb_bo, Or.inl ⟨hbB, hcL, hrcb⟩⟩
      have hν₂_ne : ν₂.val b ≠ c := by
        intro heq
        have h2b : ν₂.val b ≠ b := by rw [heq]; exact (G.ne_of_adj hadj).symm
        have hSb : μS.val b = ν₂.val b := hμS_of_ν₂ b h0b h1b
        exact hne ((hμ_mov b hbB.1 (hSb ▸ h2b)).trans (hSb.trans heq))
      have hb_cond : ν₂.val b = b ∨ p.rank b c < p.rank b (ν₂.val b) := by
        by_cases h2b : ν₂.val b = b
        · exact Or.inl h2b
        · right
          have hSb : μS.val b = ν₂.val b := hμS_of_ν₂ b h0b h1b
          rw [hμ_mov b hbB.1 (hSb ▸ h2b), hSb] at hb_gain
          omega
      exact hno_blk_B₂ b c hBbc hν₂_ne hb_cond (Or.inl h2c)
    · -- `b` was matched in `ν₁`: `p.rank b (ν₁ b) < bestOutRank G p b ≤ twoCoreDeg G b + 1 ≤ 2 * k + 1`.
      have hμb : μ.val b = ν₁.val b := hμ_eq_ν₁ b hbB.1 h0b h1b
      have hlt_bo : p.rank b (ν₁.val b) < bestOutRank G p b :=
        ((hν₁_acc b).resolve_left h1b).2.2.2.1
      have hbo_le : bestOutRank G p b ≤ twoCoreDeg G b + 1 :=
        bestOutRank_le_twoCoreDeg_add_one G p b
      have hdeg_b : twoCoreDeg G b ≤ 2 * k := hcap b hbB.1 hbB.2.1 hbB.2.2
      have hnot_good : ¬ (p.rank b c ≤ k ∧ p.rank c b ≤ k) :=
        hμ₀_max b hbB.1 c hcL.1 h0b h0c hadj
      have hrbc_gt : k < p.rank b c := by
        by_contra hle; exact hnot_good ⟨Nat.le_of_not_lt hle, hrcb⟩
      rw [hμb] at hb_gain
      omega
  -- Final assembly: `μ` is `k`-stable on all of `G`.
  refine ⟨μ, hμ_acc, fun i j hb ↦ ?_⟩
  obtain ⟨hadj, hne_m, hi_gain, hj_gain⟩ := hb
  by_cases hiH : i ∈ H
  · by_cases hjH : j ∈ H
    · have h0i : μ₀.val i = i := by
        by_contra h
        have hSi : μS.val i = μ₀.val i := hμS_of_μ₀ i h
        rw [hμ_mov i hiH (hSi ▸ h), hSi] at hi_gain
        have := hμ₀_rk i h; have := p.rank_pos i j hadj; omega
      have h0j : μ₀.val j = j := by
        by_contra h
        have hSj : μS.val j = μ₀.val j := hμS_of_μ₀ j h
        rw [hμ_mov j hjH (hSj ▸ h), hSj] at hj_gain
        have := hμ₀_rk j h; have := p.rank_pos j i hadj.symm; omega
      have hne_ji : μ.val j ≠ i := fun h ↦ hne_m (by rw [← h, μ.prop j])
      by_cases hiD : 2 * k ≤ twoCoreDeg G i
      · by_cases hjD : 2 * k ≤ twoCoreDeg G j
        · have hcol_ne := hbip i hiH j hjH hadj hiD hjD
          cases hci : col i <;> cases hcj : col j
          · exact hcol_ne (by rw [hci, hcj])
          · exact hno_AB j i ⟨hjH, hjD, hcj⟩ ⟨hiH, hiD, hci⟩ hadj.symm h0j h0i hne_ji hj_gain hi_gain
          · exact hno_AB i j ⟨hiH, hiD, hci⟩ ⟨hjH, hjD, hcj⟩ hadj h0i h0j hne_m hi_gain hj_gain
          · exact hcol_ne (by rw [hci, hcj])
        · have hjL : isL j := ⟨hjH, Nat.lt_of_not_ge hjD⟩
          cases hci : col i
          · exact hno_BL i j ⟨hiH, hiD, hci⟩ hjL hadj h0i h0j hne_m hi_gain hj_gain
          · exact hno_AL i j ⟨hiH, hiD, hci⟩ hjL hadj h0i h0j hne_m hi_gain hj_gain
      · have hiL : isL i := ⟨hiH, Nat.lt_of_not_ge hiD⟩
        by_cases hjD : 2 * k ≤ twoCoreDeg G j
        · cases hcj : col j
          · exact hno_BL j i ⟨hjH, hjD, hcj⟩ hiL hadj.symm h0j h0i hne_ji hj_gain hi_gain
          · exact hno_AL j i ⟨hjH, hjD, hcj⟩ hiL hadj.symm h0j h0i hne_ji hj_gain hi_gain
        · have hjL : isL j := ⟨hjH, Nat.lt_of_not_ge hjD⟩
          obtain ⟨_, _, _, hrij⟩ := hL_unmatched_and_top i j hiL h0i hadj hi_gain
          obtain ⟨_, _, _, hrji⟩ := hL_unmatched_and_top j i hjL h0j hadj.symm hj_gain
          exact hμ₀_max i hiH j hjH h0i h0j hadj ⟨hrij, hrji⟩
    · rcases hμ_out i j hadj (Or.inr hjH) hne_m with hi2 | hj2
      · have := p.rank_pos i j hadj; omega
      · have := p.rank_pos j i hadj.symm; omega
  · rcases hμ_out i j hadj (Or.inl hiH) hne_m with hi2 | hj2
    · have := p.rank_pos i j hadj; omega
    · have := p.rank_pos j i hadj.symm; omega

/-- Threshold wrapper for `graphBound_of_twoCore_highDeg_bipartite_asym`. -/
theorem graphThreshold_le_of_twoCore_highDeg_bipartite_asym {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (col : V → Bool)
    (hbip : ∀ u ∈ twoCore G, ∀ v ∈ twoCore G, G.Adj u v →
      2 * k ≤ twoCoreDeg G u → 2 * k ≤ twoCoreDeg G v → col u ≠ col v)
    (hcap : ∀ v ∈ twoCore G, 2 * k ≤ twoCoreDeg G v → col v = false → twoCoreDeg G v ≤ 2 * k) :
    graphThreshold G ≤ k :=
  graphThreshold_le (by omega) (graphBound_of_twoCore_highDeg_bipartite_asym hk col hbip hcap)

/-- **Exact `2`-core maximum-degree bound (Theorem 50b):**
if every vertex of `twoCore G` has `2`-core degree at most `d`, then `GraphBound G (d / 2 + 1)`
(no restriction on `Δ(G)` or `|V(G)|`). -/
theorem graphBound_of_twoCoreDeg_le {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : ∀ v ∈ twoCore G, twoCoreDeg G v ≤ d) :
    GraphBound G (d / 2 + 1) := by
  by_cases hd2 : d < 2
  · have hempty : twoCore G = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h2 := two_le_twoCoreDeg_of_mem hv
      have hle := hd v hv
      omega
    have hdiv : d / 2 + 1 = 1 := by omega
    rw [hdiv]
    exact graphBound_one_of_twoCore_eq_empty hempty
  · have hk : 2 ≤ d / 2 + 1 := by omega
    refine graphBound_of_twoCore_highDeg_bipartite_asym hk (fun _ ↦ true) ?_ ?_
    · intro u hu _ _ _ hdu _
      have := hd u hu; omega
    · intro v hv hdv _
      have := hd v hv; omega

/-- Threshold wrapper: `Δ(twoCore G) ≤ d ⇒ K(G) ≤ d / 2 + 1`. -/
theorem graphThreshold_le_of_twoCoreDeg_le {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : ∀ v ∈ twoCore G, twoCoreDeg G v ≤ d) :
    graphThreshold G ≤ d / 2 + 1 :=
  graphThreshold_le (Nat.succ_pos _) (graphBound_of_twoCoreDeg_le hd)

/-- **`2`-core maximum-degree-subgraph bipartiteness bound:**
for `k ≥ 2`, if `Δ(twoCore G) ≤ 2 * k` and the induced subgraph on `{v ∈ twoCore G : twoCoreDeg G v = 2 * k}`
is bipartite, then `K(G) ≤ k`. -/
theorem graphThreshold_le_of_twoCore_maxDeg_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hmax : ∀ v ∈ twoCore G, twoCoreDeg G v ≤ 2 * k)
    (col : V → Bool)
    (hbip : ∀ u ∈ twoCore G, ∀ v ∈ twoCore G, G.Adj u v →
      twoCoreDeg G u = 2 * k → twoCoreDeg G v = 2 * k → col u ≠ col v) :
    graphThreshold G ≤ k := by
  refine graphThreshold_le_of_twoCore_highDeg_bipartite_asym hk col ?_ ?_
  · intro u hu v hv hadj hdu hdv
    exact hbip u hu v hv hadj (le_antisymm (hmax u hu) hdu) (le_antisymm (hmax v hv) hdv)
  · intro v hv _ _; exact hmax v hv

/-- **Subcubic-`2`-core bound:** every graph whose `2`-core has maximum degree at most `3`
(with unrestricted `Δ(G)`) satisfies `GraphBound G 2` and `K(G) ≤ 2`. -/
theorem graphBound_two_of_twoCoreDeg_le_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : ∀ v ∈ twoCore G, twoCoreDeg G v ≤ 3) :
    GraphBound G 2 := by
  simpa using graphBound_of_twoCoreDeg_le (d := 3) h3

theorem graphThreshold_le_two_of_twoCoreDeg_le_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : ∀ v ∈ twoCore G, twoCoreDeg G v ≤ 3) :
    graphThreshold G ≤ 2 :=
  graphThreshold_le (by omega) (graphBound_two_of_twoCoreDeg_le_three h3)

/-- **Pseudoforest upper bound (Theorem 50c):** every pseudoforest satisfies `GraphBound G 2` and
`K(G) ≤ 2`, with no restriction on `Δ(G)` or `|V(G)|`. -/
theorem graphBound_two_of_isPseudoforest {G : SimpleGraph V} [DecidableRel G.Adj]
    (hp : IsPseudoforest G) : GraphBound G 2 :=
  graphBound_two_of_twoCoreDeg_le_three (fun v hv ↦ le_trans (hp v hv) (by omega))

theorem graphThreshold_le_two_of_isPseudoforest {G : SimpleGraph V} [DecidableRel G.Adj]
    (hp : IsPseudoforest G) : graphThreshold G ≤ 2 :=
  graphThreshold_le (by omega) (graphBound_two_of_isPseudoforest hp)

end TwoCoreUpperBounds

section FeedbackEdgeBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite acyclic graph on a nonempty vertex set has at most `|V| - 1` edges. -/
lemma card_edgeFinset_add_one_le_of_isAcyclic {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    T.edgeFinset.card + 1 ≤ Fintype.card W := by
  classical
  have hempty : twoCore T = ∅ := twoCore_eq_empty_of_isAcyclic hT
  obtain ⟨L, hnd, hset, hdeg⟩ := exists_twoCore_peeling_list T
  rw [hempty, Finset.sdiff_empty] at hset
  have hL_len : L.length = Fintype.card W := by
    rw [← Finset.card_univ, ← hset, List.toFinset_card_of_nodup hnd]
  have hL_pos : 0 < L.length := by rw [hL_len]; exact Fintype.card_pos
  have hL_inj : ∀ a b, (ha : a < L.length) → (hb : b < L.length) → L[a] = L[b] → a = b :=
    fun a b ha hb h ↦ (List.Nodup.getElem_inj_iff hnd).mp h
  have hidx : ∀ w : W, ∃ i : ℕ, ∃ hi : i < L.length, L[i] = w := fun w ↦
    List.getElem_of_mem (List.mem_toFinset.mp (by rw [hset]; exact Finset.mem_univ w))
  let pos (w : W) : ℕ := (hidx w).choose
  have hpos_lt : ∀ w, pos w < L.length := fun w ↦ (hidx w).choose_spec.choose
  have hpos_eq : ∀ w, L[pos w]'(hpos_lt w) = w := fun w ↦ (hidx w).choose_spec.choose_spec
  have hpos_inj : Function.Injective pos := by
    intro a b h
    rw [← hpos_eq a, ← hpos_eq b]
    congr 1
  -- Map each edge `{u, v}` to `max (pos u) (pos v) ∈ Finset.Ico 1 L.length`.
  let f : Sym2 W → ℕ := Sym2.lift ⟨fun u v ↦ max (pos u) (pos v), fun _ _ ↦ max_comm _ _⟩
  have hf_mem : ∀ e ∈ T.edgeFinset, f e ∈ Finset.Ico 1 L.length := by
    intro e he
    rcases Sym2.mk_surjective e with ⟨⟨u, v⟩, rfl⟩
    have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hne : pos u ≠ pos v := fun h ↦ T.ne_of_adj huv (hpos_inj h)
    have hlt_u := hpos_lt u
    have hlt_v := hpos_lt v
    show max (pos u) (pos v) ∈ Finset.Ico 1 L.length
    rw [Finset.mem_Ico]
    omega
  have hf_inj : Set.InjOn f (T.edgeFinset : Set (Sym2 W)) := by
    intro e₁ he₁ e₂ he₂ heq
    rcases Sym2.mk_surjective e₁ with ⟨⟨u₁, v₁⟩, rfl⟩
    rcases Sym2.mk_surjective e₂ with ⟨⟨u₂, v₂⟩, rfl⟩
    have h1 : T.Adj u₁ v₁ := SimpleGraph.mem_edgeFinset.mp he₁
    have h2 : T.Adj u₂ v₂ := SimpleGraph.mem_edgeFinset.mp he₂
    have hne1 : pos u₁ ≠ pos v₁ := fun h ↦ T.ne_of_adj h1 (hpos_inj h)
    have hne2 : pos u₂ ≠ pos v₂ := fun h ↦ T.ne_of_adj h2 (hpos_inj h)
    -- Helper: orient `{a, b}` so `pos a < pos b`; then `a ∈ (L.take (pos b)).toFinset.filter (T.Adj b)`.
    have hprev : ∀ a b, T.Adj a b → pos a < pos b →
        a ∈ (L.take (pos b)).toFinset.filter (T.Adj b) := by
      intro a b hab hlt
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hab.symm⟩
      have ha_eq : a = (L.take (pos b))[pos a]'(by rw [List.length_take]; have := hpos_lt b; omega) := by
        simp [List.getElem_take, hpos_eq a]
      rw [ha_eq]; exact List.getElem_mem _
    have hcard_le : ∀ k (hk : k < L.length),
        ((L.take k).toFinset.filter (T.Adj L[k])).card ≤ 1 := by
      intro k hk
      have h := hdeg k hk
      rw [hempty, Finset.empty_union] at h
      exact h
    have huniq : ∀ x y z, T.Adj x z → T.Adj y z → pos x < pos z → pos y < pos z → x = y := by
      intro x y z hxz hyz hlt1 hlt2
      have hmx := hprev x z hxz hlt1
      have hmy := hprev y z hyz hlt2
      have hc := hcard_le (pos z) (hpos_lt z)
      rw [hpos_eq z] at hc
      exact (Finset.card_le_one.mp hc) x hmx y hmy
    change max (pos u₁) (pos v₁) = max (pos u₂) (pos v₂) at heq
    rcases lt_or_gt_of_ne hne1 with h1lt | h1gt <;> rcases lt_or_gt_of_ne hne2 with h2lt | h2gt
    · have hvb : pos v₁ = pos v₂ := by omega
      have hv : v₁ = v₂ := hpos_inj hvb
      subst hv
      have hu : u₁ = u₂ := huniq u₁ u₂ v₁ h1 h2 h1lt h2lt
      subst hu; rfl
    · have hvb : pos v₁ = pos u₂ := by omega
      have hv : v₁ = u₂ := hpos_inj hvb
      subst hv
      have hu : u₁ = v₂ := huniq u₁ v₂ v₁ h1 h2.symm h1lt h2gt
      subst hu; exact Sym2.eq_swap
    · have hvb : pos u₁ = pos v₂ := by omega
      have hv : u₁ = v₂ := hpos_inj hvb
      subst hv
      have hu : v₁ = u₂ := huniq v₁ u₂ u₁ h1.symm h2 h1gt h2lt
      subst hu; exact Sym2.eq_swap
    · have hvb : pos u₁ = pos u₂ := by omega
      have hv : u₁ = u₂ := hpos_inj hvb
      subst hv
      have hu : v₁ = v₂ := huniq v₁ v₂ u₁ h1.symm h2.symm h1gt h2gt
      subst hu; rfl
  have hcard : T.edgeFinset.card ≤ (Finset.Ico 1 L.length).card := by
    rw [← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
  rw [Nat.card_Ico, hL_len] at hcard
  omega

/-- **Core degree-excess inequality for feedback edge number:**
if `FeedbackEdgeLe G e` and `twoCore G` is nonempty, then
`∑ v ∈ twoCore G, (twoCoreDeg G v - 2) + 2 ≤ 2 * e`. -/
lemma sum_twoCoreDeg_sub_two_le {G : SimpleGraph V} [DecidableRel G.Adj] {e : ℕ}
    (hfe : FeedbackEdgeLe G e) (hne : (twoCore G).Nonempty) :
    (∑ v ∈ twoCore G, (twoCoreDeg G v - 2)) + 2 ≤ 2 * e := by
  classical
  obtain ⟨F, hF_card, hT_acyc⟩ := hfe
  let T : SimpleGraph V := G \ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let W := {v : V // v ∈ twoCore G}
  haveI : Nonempty W := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let H : SimpleGraph W := G.induce (twoCore G : Set V)
  let TH : SimpleGraph W := T.induce (twoCore G : Set V)
  have hTH_acyc : TH.IsAcyclic := hT_acyc.induce _
  have hTH_edges : TH.edgeFinset.card + 1 ≤ Fintype.card W :=
    card_edgeFinset_add_one_le_of_isAcyclic TH hTH_acyc
  -- Every edge of `H` either belongs to `TH` or maps (injectively) into `F`.
  let emb : Sym2 W → Sym2 V := Sym2.map Subtype.val
  have hemb_inj : Function.Injective emb := Sym2.map.injective Subtype.val_injective
  have hH_split : H.edgeFinset ⊆ TH.edgeFinset ∪ H.edgeFinset.filter (fun x ↦ emb x ∈ F) := by
    intro x hx
    rcases Sym2.mk_surjective x with ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hx
    by_cases hmemF : s(u, v) ∈ F
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hmemF⟩)
    · apply Finset.mem_union_left
      refine SimpleGraph.mem_edgeFinset.mpr ⟨huv, fun hadjF ↦ hmemF hadjF.1⟩
  have hF_bound : (H.edgeFinset.filter (fun x ↦ emb x ∈ F)).card ≤ F.card := by
    rw [← Finset.card_image_of_injective _ hemb_inj]
    refine Finset.card_le_card ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  have hH_edges : H.edgeFinset.card + 1 ≤ Fintype.card W + e := by
    have h1 := Finset.card_le_card hH_split
    have h2 := Finset.card_union_le TH.edgeFinset (H.edgeFinset.filter (fun x ↦ emb x ∈ F))
    omega
  -- Relate `2 * H.edgeFinset.card` to `∑ v ∈ twoCore G, twoCoreDeg G v`.
  have hdeg_eq : ∀ w : W, H.degree w = twoCoreDeg G w.1 := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold twoCoreDeg
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (SimpleGraph.mem_neighborFinset H w x).mp hx⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
        (SimpleGraph.mem_neighborFinset H w _).mpr (Finset.mem_filter.mp hu).2, rfl⟩)
  have hsum_eq : ∑ v ∈ twoCore G, twoCoreDeg G v = 2 * H.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    symm
    calc ∑ w : W, H.degree w
        = ∑ w : W, twoCoreDeg G w.1 := Finset.sum_congr rfl (fun w _ ↦ hdeg_eq w)
      _ = ∑ v ∈ twoCore G, twoCoreDeg G v := Finset.sum_coe_sort (twoCore G) (twoCoreDeg G)
  have hsum_sub : (∑ v ∈ twoCore G, (twoCoreDeg G v - 2)) + 2 * (twoCore G).card =
      ∑ v ∈ twoCore G, twoCoreDeg G v := by
    calc (∑ v ∈ twoCore G, (twoCoreDeg G v - 2)) + 2 * (twoCore G).card
        = (∑ v ∈ twoCore G, (twoCoreDeg G v - 2)) + ∑ _v ∈ twoCore G, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ v ∈ twoCore G, ((twoCoreDeg G v - 2) + 2) := (Finset.sum_add_distrib).symm
      _ = ∑ v ∈ twoCore G, twoCoreDeg G v := Finset.sum_congr rfl (fun v hv ↦ by
            have := two_le_twoCoreDeg_of_mem hv; omega)
  have hcardW : Fintype.card W = (twoCore G).card := Fintype.card_coe (twoCore G)
  omega

/-- **Feedback edge number `0` ⇒ acyclic ⇒ `K(G) = 1`.** -/
theorem graphBound_one_of_feedbackEdgeLe_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfe : FeedbackEdgeLe G 0) : GraphBound G 1 := by
  have hempty : twoCore G = ∅ := by
    by_contra hne
    have h := sum_twoCoreDeg_sub_two_le hfe (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  exact graphBound_one_of_twoCore_eq_empty hempty

theorem graphThreshold_eq_one_of_feedbackEdgeLe_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfe : FeedbackEdgeLe G 0) : graphThreshold G = 1 :=
  le_antisymm (graphThreshold_le (by omega) (graphBound_one_of_feedbackEdgeLe_zero hfe))
    (Nat.succ_le_of_lt (graphThreshold_spec G).1)

/-- Every graph with `FeedbackEdgeLe G 1` is a pseudoforest. -/
theorem isPseudoforest_of_feedbackEdgeLe_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfe : FeedbackEdgeLe G 1) : IsPseudoforest G := by
  intro v hv
  have hsum := sum_twoCoreDeg_sub_two_le hfe ⟨v, hv⟩
  have hterm : twoCoreDeg G v - 2 ≤ ∑ w ∈ twoCore G, (twoCoreDeg G w - 2) :=
    Finset.single_le_sum (f := fun w ↦ twoCoreDeg G w - 2) (fun _ _ ↦ Nat.zero_le _) hv
  omega

/-- **General Feedback Edge Number Bound (Theorem 50d):**
for every `k ≥ 2` and every finite graph `G` with `FeedbackEdgeLe G (2 * k - 1)`,
`GraphBound G k` (hence `K(G) ≤ k`), with no restriction on `Δ(G)` or `|V(G)|`. -/
theorem graphBound_of_feedbackEdgeLe_odd {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hfe : FeedbackEdgeLe G (2 * k - 1)) :
    GraphBound G k := by
  classical
  by_cases hempty : twoCore G = ∅
  · intro p
    obtain ⟨μ, hacc, hstab⟩ := graphBound_one_of_twoCore_eq_empty hempty p
    exact ⟨μ, hacc, fun i j ⟨h1, h2, h3, h4⟩ ↦ hstab i j ⟨h1, h2, by omega, by omega⟩⟩
  · have hne : (twoCore G).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsum := sum_twoCoreDeg_sub_two_le hfe hne
    let High := (twoCore G).filter fun v ↦ 2 * k ≤ twoCoreDeg G v
    have hHigh_card : High.card ≤ 2 := by
      have h1 : High.card * (2 * k - 2) ≤ ∑ v ∈ High, (twoCoreDeg G v - 2) := by
        calc High.card * (2 * k - 2)
            = ∑ _v ∈ High, (2 * k - 2) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ High, (twoCoreDeg G v - 2) := Finset.sum_le_sum (fun v hv ↦ by
                have := (Finset.mem_filter.mp hv).2; omega)
      have h2 : ∑ v ∈ High, (twoCoreDeg G v - 2) ≤ ∑ v ∈ twoCore G, (twoCoreDeg G v - 2) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hpos : 0 < 2 * k - 2 := by omega
      have hmul : High.card * (2 * k - 2) ≤ 2 * (2 * k - 2) := by omega
      exact Nat.le_of_mul_le_mul_right hmul hpos
    by_cases hHne : High.Nonempty
    · let u₀ := hHne.choose
      have hu₀ : u₀ ∈ High := hHne.choose_spec
      let col : V → Bool := fun v ↦ decide (v = u₀)
      refine graphBound_of_twoCore_highDeg_bipartite_asym hk col ?_ ?_
      · intro u hu v hv hadj hdu hdv
        have huH : u ∈ High := Finset.mem_filter.mpr ⟨hu, hdu⟩
        have hvH : v ∈ High := Finset.mem_filter.mpr ⟨hv, hdv⟩
        have huv : u ≠ v := G.ne_of_adj hadj
        by_cases hu0 : u = u₀
        · have hv0 : v ≠ u₀ := fun h ↦ huv (hu0.trans h.symm)
          simp [col, hu0, hv0]
        · by_cases hv0 : v = u₀
          · simp [col, hu0, hv0]
          · exfalso
            have h3 : ({u₀, u, v} : Finset V) ⊆ High := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hu₀
              · rcases Finset.mem_insert.mp hz' with rfl | hz''
                · exact huH
                · rw [Finset.mem_singleton.mp hz'']; exact hvH
            have hc3 : ({u₀, u, v} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
              simp [Ne.symm hu0, Ne.symm hv0]
            have := Finset.card_le_card h3
            omega
      · intro v hv hdv hcol
        have hvH : v ∈ High := Finset.mem_filter.mpr ⟨hv, hdv⟩
        have hv0 : v ≠ u₀ := by
          intro h; rw [h] at hcol; simp [col] at hcol
        have hu₀C : u₀ ∈ twoCore G := (Finset.mem_filter.mp hu₀).1
        have hu₀D : 2 * k ≤ twoCoreDeg G u₀ := (Finset.mem_filter.mp hu₀).2
        have hpair : ({u₀, v} : Finset V) ⊆ twoCore G := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu₀C
          · rw [Finset.mem_singleton.mp hz']; exact hv
        have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ twoCoreDeg G w - 2) hpair
        rw [Finset.sum_pair (Ne.symm hv0)] at hle
        dsimp only at hle
        omega
    · refine graphBound_of_twoCore_highDeg_bipartite_asym hk (fun _ ↦ true) ?_ ?_
      · intro u hu _ _ _ hdu _
        exact False.elim (hHne ⟨u, Finset.mem_filter.mpr ⟨hu, hdu⟩⟩)
      · intro v hv hdv _
        exact False.elim (hHne ⟨v, Finset.mem_filter.mpr ⟨hv, hdv⟩⟩)

/-- **Feedback edge number `≤ 3` ⇒ `K(G) ≤ 2`.** -/
theorem graphThreshold_le_two_of_feedbackEdgeLe_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfe : FeedbackEdgeLe G 3) : graphThreshold G ≤ 2 :=
  graphThreshold_le (by omega) (graphBound_of_feedbackEdgeLe_odd (k := 2) (by omega) hfe)

/-- **General Feedback Edge Number Upper Bound:**
for all `e : ℕ`, `FeedbackEdgeLe G e ⇒ K(G) ≤ max 2 (e / 2 + 1)`. -/
theorem graphThreshold_le_of_feedbackEdgeLe {G : SimpleGraph V} [DecidableRel G.Adj] {e : ℕ}
    (hfe : FeedbackEdgeLe G e) :
    graphThreshold G ≤ max 2 (e / 2 + 1) := by
  have hk : 2 ≤ max 2 (e / 2 + 1) := le_max_left _ _
  have hle : e ≤ 2 * max 2 (e / 2 + 1) - 1 := by
    have h1 : e / 2 + 1 ≤ max 2 (e / 2 + 1) := le_max_right _ _
    omega
  obtain ⟨F, hFc, hTac⟩ := hfe
  exact graphThreshold_le (by omega)
    (graphBound_of_feedbackEdgeLe_odd hk ⟨F, le_trans hFc hle, hTac⟩)

end FeedbackEdgeBounds

section TwoCoreSharpness

/-- Attach `M` pendant leaves to a distinguished vertex `w₀` of `H`. -/
def attachLeaves {W : Type*} (H : SimpleGraph W) (w₀ : W) (M : ℕ) : SimpleGraph (W ⊕ Fin M) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => H.Adj a b
    | Sum.inl a, Sum.inr _ => a = w₀
    | Sum.inr _, Sum.inl b => b = w₀
    | Sum.inr _, Sum.inr _ => False
  symm u v h := by
    cases u <;> cases v <;> simp only at h ⊢
    · exact H.symm h
    · exact h
    · exact h
  loopless u h := by
    cases u <;> simp only at h
    · exact H.loopless _ h

instance attachLeaves_decidableRel {W : Type*} [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w₀ : W) (M : ℕ) : DecidableRel (attachLeaves H w₀ M).Adj := by
  intro u v
  cases u <;> cases v <;> simp only [attachLeaves] <;> infer_instance

lemma attachLeaves_connected {W : Type*} (H : SimpleGraph W) (w₀ : W) (M : ℕ)
    (hH : H.Connected) : (attachLeaves H w₀ M).Connected := by
  haveI : Nonempty (W ⊕ Fin M) := ⟨Sum.inl w₀⟩
  have hreach_inl : ∀ a b : W, (attachLeaves H w₀ M).Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b
    obtain ⟨w⟩ := hH a b
    exact ⟨w.map ⟨Sum.inl, fun h ↦ h⟩⟩
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  cases u with
  | inl a =>
    cases v with
    | inl b => exact hreach_inl a b
    | inr j =>
      exact (hreach_inl a w₀).trans
        (SimpleGraph.Adj.reachable (show (attachLeaves H w₀ M).Adj (Sum.inl w₀) (Sum.inr j) from rfl))
  | inr i =>
    have hi : (attachLeaves H w₀ M).Reachable (Sum.inr i) (Sum.inl w₀) :=
      SimpleGraph.Adj.reachable (show (attachLeaves H w₀ M).Adj (Sum.inr i) (Sum.inl w₀) from rfl)
    cases v with
    | inl b => exact hi.trans (hreach_inl w₀ b)
    | inr j =>
      exact hi.trans
        (SimpleGraph.Adj.reachable (show (attachLeaves H w₀ M).Adj (Sum.inl w₀) (Sum.inr j) from rfl))

lemma attachLeaves_degree_root {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w₀ : W) (M : ℕ) :
    M ≤ (attachLeaves H w₀ M).degree (Sum.inl w₀) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (Finset.univ.image (Sum.inr : Fin M → W ⊕ Fin M)) ⊆
      (attachLeaves H w₀ M).neighborFinset (Sum.inl w₀) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr rfl
  calc M = (Finset.univ : Finset (Fin M)).card := (Fintype.card_fin M).symm
    _ = (Finset.univ.image (Sum.inr : Fin M → W ⊕ Fin M)).card :=
        (Finset.card_image_of_injective _ Sum.inr_injective).symm
    _ ≤ ((attachLeaves H w₀ M).neighborFinset (Sum.inl w₀)).card := Finset.card_le_card hsub

lemma attachLeaves_twoCoreDeg_le {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w₀ : W) (M : ℕ) (v : W ⊕ Fin M) (hv : v ∈ twoCore (attachLeaves H w₀ M)) :
    ∃ w : W, v = Sum.inl w ∧ twoCoreDeg (attachLeaves H w₀ M) v ≤ H.degree w := by
  classical
  have hno_leaf : ∀ j : Fin M, Sum.inr j ∉ twoCore (attachLeaves H w₀ M) := by
    intro j hj
    have h2 := two_le_twoCoreDeg_of_mem hj
    have hsub : ((twoCore (attachLeaves H w₀ M)).filter ((attachLeaves H w₀ M).Adj (Sum.inr j))) ⊆
        {Sum.inl w₀} := by
      intro x hx
      have hadj := (Finset.mem_filter.mp hx).2
      cases x with
      | inl a => simp [attachLeaves] at hadj; simp [hadj]
      | inr _ => simp [attachLeaves] at hadj
    have hle := Finset.card_le_card hsub
    simp at hle
    change ((twoCore (attachLeaves H w₀ M)).filter ((attachLeaves H w₀ M).Adj (Sum.inr j))).card ≥ 2 at h2
    omega
  cases v with
  | inr j => exact False.elim (hno_leaf j hv)
  | inl w =>
    refine ⟨w, rfl, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold twoCoreDeg
    have hsub : ((twoCore (attachLeaves H w₀ M)).filter ((attachLeaves H w₀ M).Adj (Sum.inl w))) ⊆
        (H.neighborFinset w).image Sum.inl := by
      intro x hx
      have hxC := (Finset.mem_filter.mp hx).1
      have hadj := (Finset.mem_filter.mp hx).2
      cases x with
      | inr j => exact False.elim (hno_leaf j hxC)
      | inl u => exact Finset.mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset H w u).mpr hadj, rfl⟩
    calc ((twoCore (attachLeaves H w₀ M)).filter ((attachLeaves H w₀ M).Adj (Sum.inl w))).card
        ≤ ((H.neighborFinset w).image Sum.inl).card := Finset.card_le_card hsub
      _ = (H.neighborFinset w).card := Finset.card_image_of_injective _ Sum.inl_injective

/-- Attaching pendant leaves cannot decrease `graphThreshold` (equivalently, preserves `¬ GraphBound _ k`). -/
lemma not_graphBound_attachLeaves {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w₀ : W) (M k : ℕ) (hnot : ¬ GraphBound H k) :
    ¬ GraphBound (attachLeaves H w₀ M) k := by
  classical
  intro hbound
  apply hnot
  intro pH
  have hdeg_inl : ∀ w : W, (attachLeaves H w₀ M).degree (Sum.inl w) =
      if w = w₀ then H.degree w + M else H.degree w := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hw
    · rw [hw]
      have hunion : (attachLeaves H w₀ M).neighborFinset (Sum.inl w₀) =
          (H.neighborFinset w₀).image Sum.inl ∪ (Finset.univ : Finset (Fin M)).image Sum.inr := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        cases x with
        | inl u => simp [attachLeaves]
        | inr j => simp [attachLeaves]
      have hdisj : Disjoint ((H.neighborFinset w₀).image Sum.inl)
          ((Finset.univ : Finset (Fin M)).image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
        exact Sum.noConfusion h
      rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    · have heq : (attachLeaves H w₀ M).neighborFinset (Sum.inl w) =
          (H.neighborFinset w).image Sum.inl := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        cases x with
        | inl u => simp [attachLeaves]
        | inr j => simp [attachLeaves, hw]
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]
  have hdeg_inr : ∀ j : Fin M, (attachLeaves H w₀ M).degree (Sum.inr j) = 1 := by
    intro j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : (attachLeaves H w₀ M).neighborFinset (Sum.inr j) = {Sum.inl w₀} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases x with
      | inl u => simp [attachLeaves]
      | inr i => simp [attachLeaves]
    rw [heq, Finset.card_singleton]
  let p : GraphProfile (attachLeaves H w₀ M) :=
    { rank := fun u v ↦
        match u, v with
        | Sum.inl a, Sum.inl b =>
          if a = b then (attachLeaves H w₀ M).degree (Sum.inl a) + 1 else pH.rank a b
        | Sum.inl a, Sum.inr j =>
          if a = w₀ then H.degree w₀ + 1 + j.val else (attachLeaves H w₀ M).degree (Sum.inl a) + 1
        | Sum.inr _, Sum.inl b => if b = w₀ then 1 else 2
        | Sum.inr _, Sum.inr _ => 2
      rank_pos := by
        intro u v huv
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            have hne : a ≠ b := H.ne_of_adj huv
            simp only [hne, ↓reduceIte]
            exact pH.rank_pos a b huv
          | inr j =>
            simp only [attachLeaves] at huv
            simp only [huv, ↓reduceIte]; omega
        | inr i =>
          cases v with
          | inl b =>
            simp only [attachLeaves] at huv
            simp only [huv, ↓reduceIte]; omega
          | inr j => simp [attachLeaves] at huv
      rank_le := by
        intro u v huv
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            have hne : a ≠ b := H.ne_of_adj huv
            simp only [hne, ↓reduceIte]
            have hle := pH.rank_le a b huv
            rw [hdeg_inl a]; split_ifs <;> omega
          | inr j =>
            simp only [attachLeaves] at huv
            rw [huv]; dsimp only; rw [if_pos rfl, hdeg_inl w₀, if_pos rfl]
            have := j.isLt; omega
        | inr i =>
          cases v with
          | inl b =>
            simp only [attachLeaves] at huv
            simp [huv, hdeg_inr i]
          | inr j => simp [attachLeaves] at huv
      rank_inj := by
        intro u v₁ v₂ h₁ h₂ heq
        cases u with
        | inl a =>
          cases v₁ with
          | inl b₁ =>
            cases v₂ with
            | inl b₂ =>
              have hne1 : a ≠ b₁ := H.ne_of_adj h₁
              have hne2 : a ≠ b₂ := H.ne_of_adj h₂
              simp only [hne1, hne2, ↓reduceIte] at heq
              exact congrArg Sum.inl (pH.rank_inj a b₁ b₂ h₁ h₂ heq)
            | inr j₂ =>
              have hne1 : a ≠ b₁ := H.ne_of_adj h₁
              simp only [attachLeaves] at h₂
              have hle := pH.rank_le a b₁ h₁
              rw [h₂] at hle hne1
              dsimp only at heq
              rw [if_neg (by rw [h₂]; exact hne1), if_pos h₂] at heq
              rw [h₂] at heq
              omega
          | inr j₁ =>
            cases v₂ with
            | inl b₂ =>
              have hne2 : a ≠ b₂ := H.ne_of_adj h₂
              simp only [attachLeaves] at h₁
              have hle := pH.rank_le a b₂ h₂
              rw [h₁] at hle hne2
              dsimp only at heq
              rw [if_pos h₁, if_neg (by rw [h₁]; exact hne2)] at heq
              rw [h₁] at heq
              omega
            | inr j₂ =>
              simp only [attachLeaves] at h₁ h₂
              dsimp only at heq
              rw [if_pos h₁, if_pos h₁] at heq
              exact congrArg Sum.inr (Fin.ext (by omega))
        | inr i =>
          cases v₁ with
          | inl b₁ =>
            cases v₂ with
            | inl b₂ =>
              simp only [attachLeaves] at h₁ h₂
              rw [h₁, h₂]
            | inr j₂ => simp [attachLeaves] at h₂
          | inr j₁ => simp [attachLeaves] at h₁
      rank_self := by
        intro u
        cases u with
        | inl a => simp
        | inr i => simp [hdeg_inr i] }
  obtain ⟨μ, hacc, hstab⟩ := hbound p
  let fW : W → W := fun w ↦
    match μ.val (Sum.inl w) with
    | Sum.inl w' => w'
    | Sum.inr _ => w
  have hfW_inv : Function.Involutive fW := by
    intro w
    dsimp only [fW]
    cases h : μ.val (Sum.inl w) with
    | inr j => simp [h]
    | inl w' =>
      have hback : μ.val (Sum.inl w') = Sum.inl w := by rw [← h, μ.2]
      simp [hback]
  let μH : Matching W := ⟨hfW_inv.toPerm, hfW_inv⟩
  have haccH : IsAcceptable H μH := by
    intro w
    change fW w = w ∨ H.Adj w (fW w)
    dsimp only [fW]
    cases h : μ.val (Sum.inl w) with
    | inr j => exact Or.inl rfl
    | inl w' =>
      rcases hacc (Sum.inl w) with hfix | hadj
      · rw [h] at hfix; exact Or.inl (Sum.inl.inj hfix)
      · rw [h] at hadj; exact Or.inr hadj
  have hrk_le : ∀ w : W, pH.rank w (μH.val w) ≤ p.rank (Sum.inl w) (μ.val (Sum.inl w)) := by
    intro w
    change pH.rank w (fW w) ≤ p.rank (Sum.inl w) (μ.val (Sum.inl w))
    dsimp only [fW]
    cases h : μ.val (Sum.inl w) with
    | inl w' =>
      by_cases hww : w = w'
      · subst hww; rw [pH.rank_self w]; simp only [p, ↓reduceIte, hdeg_inl w]; split_ifs <;> omega
      · simp only [p, hww, ↓reduceIte]; exact le_rfl
    | inr j =>
      have hadj : (attachLeaves H w₀ M).Adj (Sum.inl w) (Sum.inr j) := by
        rcases hacc (Sum.inl w) with hfix | ha
        · rw [h] at hfix; exact Sum.noConfusion hfix
        · rw [h] at ha; exact ha
      simp only [attachLeaves] at hadj
      rw [pH.rank_self w, hadj]
      simp only [p, ↓reduceIte]
      omega
  refine ⟨μH, haccH, fun a b hb ↦ ?_⟩
  obtain ⟨hab, hne, ha, hb'⟩ := hb
  have hne_ab : a ≠ b := H.ne_of_adj hab
  have hμ_ne : μ.val (Sum.inl a) ≠ Sum.inl b := by
    intro heq
    apply hne
    change fW a = b
    simp [fW, heq]
  apply hstab (Sum.inl a) (Sum.inl b)
  refine ⟨hab, hμ_ne, ?_, ?_⟩
  · have h1 : p.rank (Sum.inl a) (Sum.inl b) = pH.rank a b := by simp [p, hne_ab]
    have h2 := hrk_le a
    omega
  · have h1 : p.rank (Sum.inl b) (Sum.inl a) = pH.rank b a := by simp [p, hne_ab.symm]
    have h2 := hrk_le b
    omega

/-- Deleting all non-star edges of `attachLeaves (⊤ : SimpleGraph (Fin (n + 1))) 0 M` leaves a
star tree, giving `FeedbackEdgeLe _ ((pairs).card)`. -/
lemma feedbackEdgeLe_attachLeaves_top (n M : ℕ) :
    FeedbackEdgeLe (attachLeaves (⊤ : SimpleGraph (Fin (n + 1))) 0 M)
      ((Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
        (0 : Fin (n + 1)) < p.1 ∧ p.1 < p.2).card) := by
  classical
  let pairs : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p ↦ (0 : Fin (n + 1)) < p.1 ∧ p.1 < p.2
  let F : Finset (Sym2 (Fin (n + 1) ⊕ Fin M)) :=
    pairs.image fun p ↦ s(Sum.inl p.1, Sum.inl p.2)
  refine ⟨F, Finset.card_image_le, ?_⟩
  let T := attachLeaves (⊤ : SimpleGraph (Fin (n + 1))) 0 M \ SimpleGraph.fromEdgeSet (F : Set _)
  have hstar : ∀ u v, T.Adj u v → u = Sum.inl 0 ∨ v = Sum.inl 0 := by
    intro u v ⟨hadj, hnotF⟩
    cases u with
    | inr i =>
      cases v with
      | inl b => right; simp [attachLeaves] at hadj; exact congrArg Sum.inl hadj
      | inr j => simp [attachLeaves] at hadj
    | inl a =>
      cases v with
      | inr j => left; simp [attachLeaves] at hadj; exact congrArg Sum.inl hadj
      | inl b =>
        by_contra hneither
        push_neg at hneither
        have ha0 : (0 : Fin (n + 1)) < a :=
          Fin.pos_of_ne_zero (fun h ↦ hneither.1 (congrArg Sum.inl h))
        have hb0 : (0 : Fin (n + 1)) < b :=
          Fin.pos_of_ne_zero (fun h ↦ hneither.2 (congrArg Sum.inl h))
        have hab : a ≠ b := (attachLeaves _ _ _).ne_of_adj hadj ∘ congrArg Sum.inl
        have hmemF : s(Sum.inl a, Sum.inl b) ∈ F := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, hlt⟩, rfl⟩
          · exact Finset.mem_image.mpr
              ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0, hgt⟩, Sym2.eq_swap⟩
        exact hnotF ⟨hmemF, fun h ↦ hab (Sum.inl.inj h)⟩
  intro v p hp
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have hstep : ∀ i, i < p.length →
      p.getVert i = Sum.inl 0 ∨ p.getVert (i + 1) = Sum.inl 0 :=
    fun i hi ↦ hstar _ _ (p.adj_getVert_succ hi)
  have h01 := hstep 0 (by omega)
  have h12 := hstep 1 (by omega)
  have h23 := hstep 2 (by omega)
  have hne_adj : ∀ i, i < p.length → p.getVert i ≠ p.getVert (i + 1) :=
    fun i hi ↦ T.ne_of_adj (p.adj_getVert_succ hi)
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
  rcases h01 with h0 | h1
  · have h1ne : p.getVert 1 ≠ Sum.inl 0 := fun h ↦ hne_adj 0 (by omega) (h0.trans h.symm)
    have h2 : p.getVert 2 = Sum.inl 0 := h12.resolve_left h1ne
    have hlast : p.getVert p.length = Sum.inl 0 := by rw [p.getVert_length, ← p.getVert_zero, h0]
    have := htail_inj 2 p.length (by omega) (by omega) (by omega) le_rfl (h2.trans hlast.symm)
    omega
  · have h2ne : p.getVert 2 ≠ Sum.inl 0 := fun h ↦ hne_adj 1 (by omega) (h1.trans h.symm)
    have h3 : p.getVert 3 = Sum.inl 0 := h23.resolve_left h2ne
    have := htail_inj 1 3 (by omega) (by omega) (by omega) (by omega) (h1.trans h3.symm)
    omega

/-- **Exact sharpness for pseudoforests and `FeedbackEdgeLe _ 1` at arbitrarily large `Δ(G)` (Theorem 50e):**
for every `M : ℕ`, there exists a connected pseudoforest `G` with `FeedbackEdgeLe G 1`,
`∃ v, M ≤ G.degree v`, and `graphThreshold G = 2`. -/
theorem exists_pseudoforest_graphThreshold_eq_two (M : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsPseudoforest G ∧ FeedbackEdgeLe G 1 ∧
        (∃ v : W, M ≤ G.degree v) ∧ graphThreshold G = 2 := by
  classical
  refine ⟨Fin 3 ⊕ Fin M, inferInstance, inferInstance,
    attachLeaves (⊤ : SimpleGraph (Fin 3)) 0 M, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact attachLeaves_connected _ 0 M (by
      refine SimpleGraph.Connected.mk (fun a b ↦ ?_)
      by_cases hab : a = b
      · rw [hab]
      · exact SimpleGraph.Adj.reachable hab)
  · intro v hv
    obtain ⟨w, rfl, hle⟩ := attachLeaves_twoCoreDeg_le (⊤ : SimpleGraph (Fin 3)) 0 M v hv
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree w = 2 := by simp
    omega
  · have hfe := feedbackEdgeLe_attachLeaves_top 2 M
    have hcard : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ (0 : Fin 3) < p.1 ∧ p.1 < p.2).card = 1 := by
      decide
    simpa [hcard] using hfe
  · exact ⟨Sum.inl 0, attachLeaves_degree_root _ 0 M⟩
  · apply le_antisymm
    · refine graphThreshold_le_two_of_isPseudoforest (fun v hv ↦ ?_)
      obtain ⟨w, rfl, hle⟩ := attachLeaves_twoCoreDeg_le (⊤ : SimpleGraph (Fin 3)) 0 M v hv
      have hdeg : (⊤ : SimpleGraph (Fin 3)).degree w = 2 := by simp
      omega
    · have hnot1 : ¬ GraphBound (attachLeaves (⊤ : SimpleGraph (Fin 3)) 0 M) 1 :=
        not_graphBound_attachLeaves _ 0 M 1 not_graphBound_top_three
      by_contra hlt
      have hle1 : graphThreshold (attachLeaves (⊤ : SimpleGraph (Fin 3)) 0 M) ≤ 1 := by omega
      have h1 : graphThreshold (attachLeaves (⊤ : SimpleGraph (Fin 3)) 0 M) = 1 :=
        le_antisymm hle1 (Nat.succ_le_of_lt (graphThreshold_spec _).1)
      exact hnot1 (h1 ▸ (graphThreshold_spec _).2)

/-- **Exact sharpness of `Δ(twoCore G) ≤ d ⇒ K(G) ≤ d / 2 + 1` at arbitrarily large `Δ(G)` (Theorem 50f):**
for every `d ≥ 2` and every `M : ℕ`, there exists a connected graph `G` with
`∀ v ∈ twoCore G, twoCoreDeg G v ≤ d`, `∃ v, M ≤ G.degree v`, and `graphThreshold G = d / 2 + 1`. -/
theorem exists_connected_twoCoreDeg_le_graphThreshold_eq {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      G.Connected ∧ (∀ v ∈ twoCore G, twoCoreDeg G v ≤ d) ∧
        (∃ v : W, M ≤ G.degree v) ∧ graphThreshold G = d / 2 + 1 := by
  classical
  by_cases hd4 : d < 4
  · obtain ⟨W, _, _, G, _, hconn, hp, _, hdeg, hK⟩ := exists_pseudoforest_graphThreshold_eq_two M
    have hdiv : d / 2 + 1 = 2 := by omega
    exact ⟨W, inferInstance, inferInstance, G, inferInstance, hconn,
      fun v hv ↦ le_trans (hp v hv) (by omega), hdeg, hK.trans hdiv.symm⟩
  · let k := d / 2
    have hk : 2 ≤ k := by omega
    let w₀ : TwoDeg.V k false := Sum.inl (TwoDeg.CoreV.core 0)
    have hG_core : ∀ v ∈ twoCore (attachLeaves (TwoDeg.G k false) w₀ M),
        twoCoreDeg (attachLeaves (TwoDeg.G k false) w₀ M) v ≤ d := by
      intro v hv
      obtain ⟨w, rfl, hle⟩ := attachLeaves_twoCoreDeg_le (TwoDeg.G k false) w₀ M v hv
      have hdeg := TwoDeg.degree_le_two_mul hk false w
      omega
    have hnot : ¬ GraphBound (attachLeaves (TwoDeg.G k false) w₀ M) k := by
      refine not_graphBound_attachLeaves (TwoDeg.G k false) w₀ M k (fun hb ↦ ?_)
      have hle : graphThreshold (TwoDeg.G k false) ≤ k := graphThreshold_le (by omega) hb
      have heq : graphThreshold (TwoDeg.G k false) = k + 1 := TwoDeg.graphThreshold_G hk false
      omega
    refine ⟨TwoDeg.V k false ⊕ Fin M, inferInstance, inferInstance,
      attachLeaves (TwoDeg.G k false) w₀ M, inferInstance,
      attachLeaves_connected (TwoDeg.G k false) w₀ M (TwoDeg.connected k hk false),
      hG_core, ⟨Sum.inl w₀, attachLeaves_degree_root (TwoDeg.G k false) w₀ M⟩, ?_⟩
    apply le_antisymm
    · exact graphThreshold_le_of_twoCoreDeg_le hG_core
    · by_contra hlt
      have hle : graphThreshold (attachLeaves (TwoDeg.G k false) w₀ M) ≤ k := by omega
      obtain ⟨_, hgb⟩ := graphThreshold_spec (attachLeaves (TwoDeg.G k false) w₀ M)
      exact hnot (fun p ↦ by
        obtain ⟨μ, hacc, hstab⟩ := hgb p
        exact ⟨μ, hacc, fun i j ⟨h1, h2, h3, h4⟩ ↦ hstab i j ⟨h1, h2, by omega, by omega⟩⟩)

/-- **Feedback edge number `6` witness at arbitrarily large `Δ(G)` (`K_5` + `M` pendant leaves):**
connected, `FeedbackEdgeLe G 6`, `∃ v, M ≤ G.degree v`, and `graphThreshold G = 3`. -/
theorem exists_connected_feedbackEdgeLe_six_graphThreshold_eq_three (M : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      G.Connected ∧ FeedbackEdgeLe G 6 ∧ (∃ v : W, M ≤ G.degree v) ∧ graphThreshold G = 3 := by
  classical
  refine ⟨Fin 5 ⊕ Fin M, inferInstance, inferInstance,
    attachLeaves (⊤ : SimpleGraph (Fin 5)) 0 M, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact attachLeaves_connected _ 0 M (by
      refine SimpleGraph.Connected.mk (fun a b ↦ ?_)
      by_cases hab : a = b
      · rw [hab]
      · exact SimpleGraph.Adj.reachable hab)
  · have hfe := feedbackEdgeLe_attachLeaves_top 4 M
    have hcard : (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ (0 : Fin 5) < p.1 ∧ p.1 < p.2).card = 6 := by
      decide
    simpa [hcard] using hfe
  · exact ⟨Sum.inl 0, attachLeaves_degree_root _ 0 M⟩
  · apply le_antisymm
    · refine le_trans (graphThreshold_le_of_twoCoreDeg_le (d := 4) (fun v hv ↦ ?_)) (by decide)
      obtain ⟨w, rfl, hle⟩ := attachLeaves_twoCoreDeg_le (⊤ : SimpleGraph (Fin 5)) 0 M v hv
      have hdeg : (⊤ : SimpleGraph (Fin 5)).degree w = 4 := by simp
      omega
    · have hnot2 : ¬ GraphBound (attachLeaves (⊤ : SimpleGraph (Fin 5)) 0 M) 2 :=
        not_graphBound_attachLeaves _ 0 M 2 not_graphBound_top_five
      by_contra hlt
      have hle2 : graphThreshold (attachLeaves (⊤ : SimpleGraph (Fin 5)) 0 M) ≤ 2 := by omega
      obtain ⟨_, hgb⟩ := graphThreshold_spec (attachLeaves (⊤ : SimpleGraph (Fin 5)) 0 M)
      exact hnot2 (fun p ↦ by
        obtain ⟨μ, hacc, hstab⟩ := hgb p
        exact ⟨μ, hacc, fun i j ⟨h1, h2, h3, h4⟩ ↦ hstab i j ⟨h1, h2, by omega, by omega⟩⟩)

end TwoCoreSharpness

end Roommates
