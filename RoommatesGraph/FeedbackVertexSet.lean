import RoommatesGraph.Defs
import RoommatesGraph.Bipartite
import RoommatesGraph.MaxDegBound
import RoommatesGraph.ApexTripartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card

/-!
# Linear stability-threshold bounds via feedback vertex set and exact `fvs ≤ 1` threshold (Theorem 53)

Proves the sparse-parameter dichotomy contrasting Theorem 37 (treewidth `≤ 2` / `2`-degenerate
unboundedness):

* `graphThreshold_eq_one_of_isAcyclic`: every finite acyclic graph (`fvs = 0`) satisfies `K(G) = 1`.
* `graphBound_of_feedbackVertexSet` / `graphThreshold_le_of_feedbackVertexSet`: for every finite
  simple graph `G` with a nonempty feedback vertex set `S` (`(G.induce {v | v ∉ S}).IsAcyclic`),
  `K(G) ≤ max (2 * S.card + 1) (3 * S.card - 2)` with **no maximum-degree cap on `G`**.
* `graphThreshold_le_three_of_feedbackVertexSet_le_one`: `fvs(G) ≤ 1 ⇒ K(G) ≤ 3` (no degree cap).
* `exists_feedbackVertexSet_one_graphThreshold_eq_three`: an explicit connected `21`-vertex graph
  with `fvs(G) = 1` and `K(G) = 3`, establishing `max { K(G) : fvs(G) ≤ 1 } = 3`.
* `exists_feedbackVertexSet_graphThreshold_ge`: for every `t ≥ 3`, there exists a graph with
  `fvs(G) ≤ t` and `K(G) ≥ (3 * t - 1) / 4`, matching the linear upper bound up to a constant factor.
-/

namespace Roommates

section FeedbackVertexSet

/-! ### Part 1: Acyclic graphs have leaves, are bipartite, and have linear independent transversals -/

/-- Every nonempty finite subset `U` of an acyclic graph contains a vertex with at most `1`
neighbor inside `U`. -/
lemma exists_deg_le_one_of_isAcyclic {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hacyc : G.IsAcyclic)
    (U : Finset α) (hU : U.Nonempty) :
    ∃ v ∈ U, (U.filter (fun u ↦ G.Adj v u)).card ≤ 1 := by
  classical
  let H : SimpleGraph {x : α // x ∈ U} := G.induce (U : Set α)
  have hH : H.IsAcyclic := hacyc.induce (U : Set α)
  obtain ⟨u₀, hu₀⟩ := hU
  let c : H.ConnectedComponent := H.connectedComponentMk ⟨u₀, hu₀⟩
  have hT : c.toSimpleGraph.IsTree := hH.isTree_connectedComponent c
  by_cases hnt : Nontrivial c.supp
  · haveI : Nontrivial c.supp := hnt
    obtain ⟨⟨⟨v, hvU⟩, hvc⟩, hdeg1⟩ := hT.exists_vert_degree_one_of_nontrivial
    refine ⟨v, hvU, ?_⟩
    have hcard : (U.filter (fun u ↦ G.Adj v u)).card =
        c.toSimpleGraph.degree ⟨⟨v, hvU⟩, hvc⟩ := by
      refine Finset.card_bij
        (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).1⟩, by
          have hadj : H.Adj ⟨v, hvU⟩ ⟨u, (Finset.mem_filter.mp hu).1⟩ :=
            (Finset.mem_filter.mp hu).2
          show H.connectedComponentMk ⟨u, (Finset.mem_filter.mp hu).1⟩ = c
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hvc⟩)
        (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun w hw ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hu).2
      · exact congrArg (fun z : c.supp ↦ z.1.1) h
      · rw [SimpleGraph.mem_neighborFinset] at hw
        refine ⟨w.1.1, Finset.mem_filter.mpr ⟨w.1.2, hw⟩, ?_⟩
        ext; rfl
    omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨u₀, hu₀, ?_⟩
    have hempty : U.filter (fun u ↦ G.Adj u₀ u) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [Finset.mem_filter] at hu
      have hadjH : H.Adj ⟨u₀, hu₀⟩ ⟨u, hu.1⟩ := hu.2
      have huc : (⟨u, hu.1⟩ : {x // x ∈ U}) ∈ c.supp := by
        show H.connectedComponentMk ⟨u, hu.1⟩ = H.connectedComponentMk ⟨u₀, hu₀⟩
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable).symm
      have hu0c : (⟨u₀, hu₀⟩ : {x // x ∈ U}) ∈ c.supp := rfl
      have heq : (⟨⟨u, hu.1⟩, huc⟩ : c.supp) = ⟨⟨u₀, hu₀⟩, hu0c⟩ := hnt.elim _ _
      have heq' : u = u₀ := congrArg (fun z : c.supp ↦ z.1.1) heq
      rw [heq'] at hu
      exact G.loopless u₀ hu.2
    simp [hempty]

/-- Every finite acyclic graph is `2`-colorable (bipartite). -/
lemma exists_two_coloring_of_isAcyclic {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hacyc : G.IsAcyclic) :
    ∃ col : α → Bool, ∀ u v, G.Adj u v → col u ≠ col v := by
  classical
  have hsub : ∀ n : ℕ, ∀ U : Finset α, U.card = n →
      ∃ col : α → Bool, ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → col u ≠ col v := by
    intro n
    induction n with
    | zero =>
      intro U hU
      exact ⟨fun _ ↦ false, fun u hu ↦ absurd (Finset.card_eq_zero.mp hU ▸ hu) (by simp)⟩
    | succ n ih =>
      intro U hU
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvU, hvdeg⟩ := exists_deg_le_one_of_isAcyclic hacyc U hne
      have herase : (U.erase v).card = n := by rw [Finset.card_erase_of_mem hvU, hU]; omega
      obtain ⟨col', hcol'⟩ := ih (U.erase v) herase
      let col : α → Bool := fun x ↦
        if x = v then !(if h : ∃ u ∈ U, G.Adj v u then col' h.choose else false) else col' x
      refine ⟨col, fun x hx y hy hxy ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := (G.ne_of_adj hxy).symm
        have hex : ∃ u ∈ U, G.Adj x u := ⟨y, hy, hxy⟩
        have huniq : hex.choose = y := by
          have h1 : hex.choose ∈ U.filter (fun u ↦ G.Adj x u) :=
            Finset.mem_filter.mpr hex.choose_spec
          have h2 : y ∈ U.filter (fun u ↦ G.Adj x u) := Finset.mem_filter.mpr ⟨hy, hxy⟩
          exact Finset.card_le_one.mp hvdeg hex.choose h1 y h2
        simp [col, hyv, hex, huniq]
      · by_cases hyv : y = v
        · subst hyv
          have hex : ∃ u ∈ U, G.Adj y u := ⟨x, hx, hxy.symm⟩
          have huniq : hex.choose = x := by
            have h1 : hex.choose ∈ U.filter (fun u ↦ G.Adj y u) :=
              Finset.mem_filter.mpr hex.choose_spec
            have h2 : x ∈ U.filter (fun u ↦ G.Adj y u) := Finset.mem_filter.mpr ⟨hx, hxy.symm⟩
            exact Finset.card_le_one.mp hvdeg hex.choose h1 x h2
          simp [col, hxv, hex, huniq]
        · simp only [col, if_neg hxv, if_neg hyv]
          exact hcol' x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
  obtain ⟨col, hcol⟩ := hsub (Fintype.card α) Finset.univ rfl
  exact ⟨col, fun u v h ↦ hcol u (Finset.mem_univ u) v (Finset.mem_univ v) h⟩

/-- **Theorem 53a (forests / `fvs = 0`).** Every finite acyclic graph satisfies
`graphThreshold G = 1`. -/
theorem graphThreshold_eq_one_of_isAcyclic {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hacyc : G.IsAcyclic) :
    graphThreshold G = 1 := by
  obtain ⟨col, hcol⟩ := exists_two_coloring_of_isAcyclic hacyc
  exact graphThreshold_eq_one_of_bipartite col hcol

/-- **Forest Independent Transversal Lemma.** In any finite acyclic graph `H`, if a family of
`r = I.card` vertex lists `L i` each have size at least `2 * I.card - 1`, then there is an
injective transversal `f : {i // i ∈ I} → β` whose image is an independent set in `H`. -/
lemma exists_indep_transversal_of_isAcyclic {β γ : Type*} [Fintype β] [DecidableEq β]
    [DecidableEq γ] {H : SimpleGraph β} [DecidableRel H.Adj] (hacyc : H.IsAcyclic) :
    ∀ n : ℕ, ∀ (I : Finset γ) (L : γ → Finset β), I.card = n →
      (∀ i ∈ I, 2 * n - 1 ≤ (L i).card) →
      ∃ f : {i // i ∈ I} → β,
        (∀ i, f i ∈ L i.1) ∧
        Function.Injective f ∧
        (∀ i j, ¬ H.Adj (f i) (f j)) := by
  intro n
  induction n with
  | zero =>
    intro I _ hI _
    have hIe : I = ∅ := Finset.card_eq_zero.mp hI
    have hbot : ∀ i : {i // i ∈ I}, False := fun ⟨x, hx⟩ ↦ by
      rw [hIe] at hx; exact Finset.notMem_empty x hx
    exact ⟨fun i ↦ (hbot i).elim, fun i ↦ (hbot i).elim,
      fun i ↦ (hbot i).elim, fun i ↦ (hbot i).elim⟩
  | succ n ih =>
    intro I L hI hL
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    let U : Finset β := I.biUnion L
    have hUne : U.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hIne
      have hpos : 0 < (L i₀).card := by have := hL i₀ hi₀; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hv⟩⟩
    obtain ⟨v, hvU, hvdeg⟩ := exists_deg_le_one_of_isAcyclic hacyc U hUne
    obtain ⟨i₀, hi₀I, hvLi0⟩ := Finset.mem_biUnion.mp hvU
    let B : Finset β := insert v (U.filter (fun u ↦ H.Adj v u))
    have hBcard : B.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by omega)
    let I' : Finset γ := I.erase i₀
    have hI'card : I'.card = n := by rw [Finset.card_erase_of_mem hi₀I, hI]; omega
    let L' : γ → Finset β := fun j ↦ L j \ B
    have hL' : ∀ j ∈ I', 2 * n - 1 ≤ (L' j).card := by
      intro j hj
      have hjI : j ∈ I := Finset.mem_of_mem_erase hj
      have h1 := hL j hjI
      have h2 : (L j).card ≤ (L' j).card + B.card := by
        have hsub : L j ⊆ L' j ∪ B := by
          intro x hx
          by_cases hxB : x ∈ B
          · exact Finset.mem_union_right _ hxB
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega
    obtain ⟨f', hf'mem, hf'inj, hf'indep⟩ := ih I' L' hI'card hL'
    let f : {i // i ∈ I} → β := fun i ↦
      if h : i.1 = i₀ then v else f' ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
    have hf'_notB : ∀ (j : {i // i ∈ I'}), f' j ∉ B := fun j ↦
      (Finset.mem_sdiff.mp (hf'mem j)).2
    have hf'_inU : ∀ (j : {i // i ∈ I'}), f' j ∈ U := fun j ↦
      Finset.mem_biUnion.mpr ⟨j.1, Finset.mem_of_mem_erase j.2,
        (Finset.mem_sdiff.mp (hf'mem j)).1⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i
      dsimp only [f]
      split_ifs with h
      · rw [h]; exact hvLi0
      · exact (Finset.mem_sdiff.mp (hf'mem ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩)).1
    · intro i j hij
      dsimp only [f] at hij
      split_ifs at hij with hi hj hj
      · exact Subtype.ext (hi.trans hj.symm)
      · exfalso
        have : v ∈ B := Finset.mem_insert_self v _
        rw [hij] at this
        exact hf'_notB ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩ this
      · exfalso
        have : v ∈ B := Finset.mem_insert_self v _
        rw [← hij] at this
        exact hf'_notB ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩ this
      · have hsub := hf'inj hij
        exact Subtype.ext (congrArg (fun z : {i // i ∈ I'} ↦ z.1) hsub)
    · intro i j hadj
      dsimp only [f] at hadj
      split_ifs at hadj with hi hj hj
      · exact H.loopless v hadj
      · have hj' : f' ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩ ∈ B :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hf'_inU _, hadj⟩)
        exact hf'_notB _ hj'
      · have hi' : f' ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩ ∈ B :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hf'_inU _, hadj.symm⟩)
        exact hf'_notB _ hi'
      · exact hf'indep _ _ hadj

/-- **Step 1 of Theorem 53.** Given a feedback vertex set `S` (`t = S.card`), a threshold
`k ≥ 3 * t - 2`, and a strict profile `p`, there exists an independent set `W ⊆ V \ S` of size
`|W| ≤ t` and an acceptable matching `μS` supported on `S ∪ W` such that every `s ∈ S` has
`p.rank s (μS.val s) ≤ k` and every vertex outside `S ∪ W` is fixed by `μS`. -/
lemma exists_fvs_top_matching {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hacyc : (G.induce {v : α | v ∉ S}).IsAcyclic)
    (p : GraphProfile G) {k : ℕ} (hk : 3 * S.card - 2 ≤ k) (hk1 : 1 ≤ k) :
    ∃ (W : Finset α) (μS : Matching α),
      (∀ w ∈ W, w ∉ S) ∧
      W.card ≤ S.card ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, ¬ G.Adj w₁ w₂) ∧
      IsAcceptable G μS ∧
      (∀ x, x ∉ S → x ∉ W → μS.val x = x) ∧
      (∀ s ∈ S, p.rank s (μS.val s) ≤ k) := by
  classical
  let Shigh : Finset α := S.filter (fun s ↦ k ≤ G.degree s)
  let L : α → Finset {v : α // v ∉ S} := fun s ↦
    Finset.univ.filter (fun v : {v : α // v ∉ S} ↦ G.Adj s v.1 ∧ p.rank s v.1 ≤ k)
  have hL : ∀ s ∈ Shigh, 2 * Shigh.card - 1 ≤ (L s).card := by
    intro s hs
    have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
    have hsdeg : k ≤ G.degree s := (Finset.mem_filter.mp hs).2
    let Ts : Finset α := Finset.univ.filter (fun v ↦ G.Adj s v ∧ p.rank s v ≤ k)
    have hTs_card : Ts.card = k := by
      have hbij : Ts.card = (Finset.Icc 1 k).card := by
        refine Finset.card_bij (fun v _ ↦ p.rank s v)
          (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun r hr ↦ ?_)
        · simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_Icc.mpr ⟨p.rank_pos s v hv.1, hv.2⟩
        · simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          exact p.rank_inj s v₁ v₂ hv₁.1 hv₂.1 heq
        · rw [Finset.mem_Icc] at hr
          obtain ⟨v, hvadj, hvr⟩ := p.exists_rank_eq s hr.1 (le_trans hr.2 hsdeg)
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvadj, hvr ▸ hr.2⟩, hvr⟩
      rw [hbij, Nat.card_Icc]; omega
    have hL_eq : (L s).card = (Ts \ S).card := by
      refine Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
      · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, v.2⟩
      · rw [Finset.mem_sdiff] at hv
        simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, hv.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, rfl⟩
    have hTs_inter : (Ts ∩ S).card ≤ S.card - 1 := by
      have hsub : Ts ∩ S ⊆ S.erase s := by
        intro v hv
        rw [Finset.mem_inter] at hv
        simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hv.1.1).symm, hv.2⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem hsS])
    have hsum : (Ts \ S).card + (Ts ∩ S).card = Ts.card := Finset.card_sdiff_add_card_inter Ts S
    have hSh_le : Shigh.card ≤ S.card := Finset.card_filter_le _ _
    omega
  obtain ⟨f, hfmem, hfinj, hfindep⟩ :=
    exists_indep_transversal_of_isAcyclic hacyc Shigh.card Shigh L rfl hL
  let W : Finset α := Finset.univ.image (fun s : {s // s ∈ Shigh} ↦ (f s).1)
  have hW_notS : ∀ w ∈ W, w ∉ S := by
    intro w hw
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hw
    exact (f s).2
  have hW_card : W.card ≤ S.card := by
    calc W.card ≤ (Finset.univ : Finset {s // s ∈ Shigh}).card := Finset.card_image_le
      _ = Shigh.card := by simp
      _ ≤ S.card := Finset.card_filter_le _ _
  have hW_indep : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ¬ G.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hadj
    obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp hw₂
    exact hfindep s₁ s₂ hadj
  let μfun : α → α := fun x ↦
    if hx : x ∈ Shigh then (f ⟨x, hx⟩).1
    else if hw : ∃ s : {s // s ∈ Shigh}, (f s).1 = x then hw.choose.1
    else x
  have hμ_Shigh : ∀ (s : {s // s ∈ Shigh}), μfun s.1 = (f s).1 := fun s ↦ by
    dsimp only [μfun]
    rw [dif_pos s.2]
  have hμ_W : ∀ (s : {s // s ∈ Shigh}), μfun (f s).1 = s.1 := fun s ↦ by
    have hnot : (f s).1 ∉ Shigh := fun h ↦ (f s).2 (Finset.mem_filter.mp h).1
    have hex : ∃ s' : {s // s ∈ Shigh}, (f s').1 = (f s).1 := ⟨s, rfl⟩
    have hch : hex.choose = s := hfinj (Subtype.ext hex.choose_spec)
    dsimp only [μfun]
    rw [dif_neg hnot, dif_pos hex, hch]
  have hμ_out : ∀ x, x ∉ Shigh → x ∉ W → μfun x = x := fun x hx1 hx2 ↦ by
    have hno : ¬ ∃ s : {s // s ∈ Shigh}, (f s).1 = x := by
      rintro ⟨s, hs⟩
      exact hx2 (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩)
    dsimp only [μfun]
    rw [dif_neg hx1, dif_neg hno]
  have hμ_inv : Function.Involutive μfun := by
    intro x
    by_cases hx : x ∈ Shigh
    · rw [hμ_Shigh ⟨x, hx⟩, hμ_W ⟨x, hx⟩]
    · by_cases hw : x ∈ W
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hw
        rw [hμ_W s, hμ_Shigh s]
      · rw [hμ_out x hx hw, hμ_out x hx hw]
  let μS : Matching α := ⟨Equiv.ofBijective μfun hμ_inv.bijective, hμ_inv⟩
  refine ⟨W, μS, hW_notS, hW_card, hW_indep, ?_, ?_, ?_⟩
  · intro x
    show μfun x = x ∨ G.Adj x (μfun x)
    by_cases hx : x ∈ Shigh
    · right
      rw [hμ_Shigh ⟨x, hx⟩]
      exact (Finset.mem_filter.mp (hfmem ⟨x, hx⟩)).2.1
    · by_cases hw : x ∈ W
      · right
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hw
        rw [hμ_W s]
        exact ((Finset.mem_filter.mp (hfmem s)).2.1).symm
      · left; exact hμ_out x hx hw
  · intro x hxS hxW
    show μfun x = x
    exact hμ_out x (fun h ↦ hxS (Finset.mem_filter.mp h).1) hxW
  · intro s hsS
    show p.rank s (μfun s) ≤ k
    by_cases hs : s ∈ Shigh
    · rw [hμ_Shigh ⟨s, hs⟩]
      exact (Finset.mem_filter.mp (hfmem ⟨s, hs⟩)).2.2
    · have hnotW : s ∉ W := fun h ↦ hW_notS s h hsS
      rw [hμ_out s hs hnotW, p.rank_self s]
      have hlt : G.degree s < k := by
        by_contra hge
        push_neg at hge
        exact hs (Finset.mem_filter.mpr ⟨hsS, hge⟩)
      omega

/-! ### Part 2: Disjoint matching families and rooted-tree utilities -/

/-- A matching swapping two distinct adjacent vertices `u` and `v` and fixing all other vertices. -/
def swapMatching {α : Type*} [DecidableEq α] (u v : α) : Matching α :=
  ⟨Equiv.swap u v, Equiv.swap_apply_self u v⟩

lemma swapMatching_apply_left {α : Type*} [DecidableEq α] (u v : α) :
    (swapMatching u v).val u = v := Equiv.swap_apply_left u v

lemma swapMatching_apply_right {α : Type*} [DecidableEq α] (u v : α) :
    (swapMatching u v).val v = u := Equiv.swap_apply_right u v

lemma swapMatching_apply_of_ne {α : Type*} [DecidableEq α] {u v x : α}
    (hu : x ≠ u) (hv : x ≠ v) : (swapMatching u v).val x = x :=
  Equiv.swap_apply_of_ne_of_ne hu hv

lemma isAcceptable_swapMatching {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {u v : α} (hadj : G.Adj u v) : IsAcceptable G (swapMatching u v) := by
  intro x
  by_cases hxu : x = u
  · right; subst hxu; rw [swapMatching_apply_left]; exact hadj
  · by_cases hxv : x = v
    · right; subst hxv; rw [swapMatching_apply_right]; exact hadj.symm
    · left; exact swapMatching_apply_of_ne hxu hxv

/-- Combine a finite family of acceptable matchings supported on pairwise disjoint sets `D i`. -/
lemma exists_unionDisjointFamily {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {G : SimpleGraph α} (s : Finset ι) (D : ι → Finset α) (μ : ι → Matching α)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j))
    (hsupp : ∀ i ∈ s, ∀ x, x ∉ D i → (μ i).val x = x)
    (hacc : ∀ i ∈ s, IsAcceptable G (μ i)) :
    ∃ μtot : Matching α,
      IsAcceptable G μtot ∧
      (∀ x, (∀ i ∈ s, x ∉ D i) → μtot.val x = x) ∧
      (∀ i ∈ s, ∀ x ∈ D i, μtot.val x = (μ i).val x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨emptyMatching α, isAcceptable_emptyMatching G, fun _ _ ↦ rfl,
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j) :=
      fun i hi j hj ↦ hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hsupp' : ∀ i ∈ s, ∀ x, x ∉ D i → (μ i).val x = x :=
      fun i hi ↦ hsupp i (Finset.mem_insert_of_mem hi)
    have hacc' : ∀ i ∈ s, IsAcceptable G (μ i) :=
      fun i hi ↦ hacc i (Finset.mem_insert_of_mem hi)
    obtain ⟨μs, hμs_acc, hμs_out, hμs_in⟩ := ih hdisj' hsupp' hacc'
    have hdj : ∀ x, (μ a).val x ≠ x → μs.val x = x := by
      intro x hxa
      have hxDa : x ∈ D a := by
        by_contra hnot
        exact hxa (hsupp a (Finset.mem_insert_self a s) x hnot)
      apply hμs_out
      intro i hi hxDi
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      exact Finset.disjoint_left.mp
        (hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hne) hxDa hxDi
    refine ⟨unionDisjoint μs (μ a) hdj,
      isAcceptable_unionDisjoint hdj hμs_acc (hacc a (Finset.mem_insert_self a s)), ?_, ?_⟩
    · intro x hx
      have hx1 : μs.val x = x := hμs_out x (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
      rw [unionDisjoint_apply_of_fixed hdj hx1]
      exact hsupp a (Finset.mem_insert_self a s) x (hx a (Finset.mem_insert_self a s))
    · intro i hi x hxDi
      rcases Finset.mem_insert.mp hi with rfl | his
      · have hx1 : μs.val x = x := by
          apply hμs_out
          intro j hj hxDj
          have hne : i ≠ j := fun h ↦ ha (h ▸ hj)
          exact Finset.disjoint_left.mp
            (hdisj i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) hne) hxDi hxDj
        rw [unionDisjoint_apply_of_fixed hdj hx1]
      · have hne : a ≠ i := fun h ↦ ha (h ▸ his)
        have hxnotDa : x ∉ D a :=
          Finset.disjoint_right.mp
            (hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem his) hne) hxDi
        have hμa_fix : (μ a).val x = x := hsupp a (Finset.mem_insert_self a s) x hxnotDa
        by_cases hfx : μs.val x = x
        · rw [unionDisjoint_apply_of_fixed hdj hfx, hμa_fix, ← hμs_in i his x hxDi, hfx]
        · rw [unionDisjoint_apply_of_moved hdj hfx, hμs_in i his x hxDi]

section RootedTree

variable {β : Type*} [DecidableEq β] {T : SimpleGraph β}

/-- The unique path from root `r₀` to `v` in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (r₀ v : β) : T.Path r₀ v :=
  ⟨(hT.existsUnique_path r₀ v).choose, (hT.existsUnique_path r₀ v).choose_spec.1⟩

/-- Depth of `v` relative to root `r₀` in a tree `T`. -/
noncomputable def treeDepth (hT : T.IsTree) (r₀ v : β) : ℕ :=
  (treePath hT r₀ v).val.length

/-- `v` is a child of `u` in the tree `T` rooted at `r₀`. -/
def isTreeChild (hT : T.IsTree) (r₀ u v : β) : Prop :=
  T.Adj u v ∧ treeDepth hT r₀ v = treeDepth hT r₀ u + 1

/-- `x` is in the subtree rooted at `u` (i.e., `u` lies on the unique path from `r₀` to `x`). -/
def isTreeDesc (hT : T.IsTree) (r₀ u x : β) : Prop :=
  u ∈ (treePath hT r₀ x).val.support

omit [DecidableEq β] in
lemma treePath_eq (hT : T.IsTree) (r₀ v : β) (p : T.Path r₀ v) :
    p = treePath hT r₀ v :=
  hT.IsAcyclic.path_unique p (treePath hT r₀ v)

omit [DecidableEq β] in
lemma treePath_root (hT : T.IsTree) (r₀ : β) :
    (treePath hT r₀ r₀).val = SimpleGraph.Walk.nil := by
  have h := treePath_eq hT r₀ r₀ ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩
  exact (congrArg Subtype.val h).symm

omit [DecidableEq β] in
lemma treeDepth_root (hT : T.IsTree) (r₀ : β) : treeDepth hT r₀ r₀ = 0 := by
  simp [treeDepth, treePath_root]

omit [DecidableEq β] in
lemma isTreeDesc_refl (hT : T.IsTree) (r₀ u : β) : isTreeDesc hT r₀ u u :=
  SimpleGraph.Walk.end_mem_support _

lemma treePath_takeUntil (hT : T.IsTree) (r₀ u x : β) (hu : isTreeDesc hT r₀ u x) :
    (treePath hT r₀ x).val.takeUntil u hu = (treePath hT r₀ u).val := by
  exact congrArg Subtype.val
    (treePath_eq hT r₀ u ⟨_, (treePath hT r₀ x).2.takeUntil hu⟩)

lemma treePath_getVert_depth (hT : T.IsTree) (r₀ u x : β) (hu : isTreeDesc hT r₀ u x) :
    (treePath hT r₀ x).val.getVert (treeDepth hT r₀ u) = u := by
  have htu := treePath_takeUntil hT r₀ u x hu
  have hlen : ((treePath hT r₀ x).val.takeUntil u hu).length = treeDepth hT r₀ u := by
    rw [htu]; rfl
  have h1 := SimpleGraph.Walk.getVert_takeUntil hu (le_of_eq hlen.symm)
  have h2 := SimpleGraph.Walk.getVert_of_length_le ((treePath hT r₀ x).val.takeUntil u hu)
    (le_of_eq hlen)
  exact h1.symm.trans h2

lemma treeDepth_le_of_desc (hT : T.IsTree) (r₀ u x : β) (hu : isTreeDesc hT r₀ u x) :
    treeDepth hT r₀ u ≤ treeDepth hT r₀ x := by
  have htu := treePath_takeUntil hT r₀ u x hu
  have hlen : treeDepth hT r₀ u = ((treePath hT r₀ x).val.takeUntil u hu).length := by
    rw [htu]; rfl
  rw [hlen]
  exact SimpleGraph.Walk.length_takeUntil_le _ hu

lemma treeDepth_lt_of_desc_ne (hT : T.IsTree) (r₀ u x : β) (hu : isTreeDesc hT r₀ u x)
    (hne : u ≠ x) : treeDepth hT r₀ u < treeDepth hT r₀ x := by
  have hle := treeDepth_le_of_desc hT r₀ u x hu
  refine lt_of_le_of_ne hle (fun heq ↦ hne ?_)
  have h1 := treePath_getVert_depth hT r₀ u x hu
  rw [heq] at h1
  have h2 := SimpleGraph.Walk.getVert_of_length_le (treePath hT r₀ x).val le_rfl
  exact h1.symm.trans h2

lemma isTreeDesc_trans (hT : T.IsTree) (r₀ u v x : β)
    (huv : isTreeDesc hT r₀ u v) (hvx : isTreeDesc hT r₀ v x) :
    isTreeDesc hT r₀ u x := by
  have htu := treePath_takeUntil hT r₀ v x hvx
  have hmem : u ∈ ((treePath hT r₀ x).val.takeUntil v hvx).support := by
    rw [htu]; exact huv
  exact SimpleGraph.Walk.support_takeUntil_subset _ hvx hmem

omit [DecidableEq β] in
lemma treePath_concat_of_not_desc (hT : T.IsTree) (r₀ u v : β)
    (hadj : T.Adj u v) (hnot : ¬ isTreeDesc hT r₀ v u) :
    (treePath hT r₀ v).val = (treePath hT r₀ u).val.concat hadj := by
  have h := treePath_eq hT r₀ v ⟨_, (treePath hT r₀ u).2.concat hnot hadj⟩
  exact (congrArg Subtype.val h).symm

lemma treeAdj_cases (hT : T.IsTree) (r₀ u v : β) (hadj : T.Adj u v) :
    isTreeChild hT r₀ u v ∨ isTreeChild hT r₀ v u := by
  by_cases hvu : isTreeDesc hT r₀ v u
  · right
    have hnot : ¬ isTreeDesc hT r₀ u v := by
      intro huv
      have h1 := treeDepth_lt_of_desc_ne hT r₀ v u hvu (T.ne_of_adj hadj).symm
      have h2 := treeDepth_le_of_desc hT r₀ u v huv
      omega
    have hcat := treePath_concat_of_not_desc hT r₀ v u hadj.symm hnot
    refine ⟨hadj.symm, ?_⟩
    simp only [treeDepth, hcat, SimpleGraph.Walk.length_concat]
  · left
    have hcat := treePath_concat_of_not_desc hT r₀ u v hadj hvu
    refine ⟨hadj, ?_⟩
    simp only [treeDepth, hcat, SimpleGraph.Walk.length_concat]

lemma isTreeDesc_of_child (hT : T.IsTree) (r₀ u v : β) (hch : isTreeChild hT r₀ u v) :
    isTreeDesc hT r₀ u v := by
  have hnot : ¬ isTreeDesc hT r₀ v u := by
    intro hvu
    have := treeDepth_le_of_desc hT r₀ v u hvu
    have := hch.2
    omega
  have hcat := treePath_concat_of_not_desc hT r₀ u v hch.1 hnot
  show u ∈ (treePath hT r₀ v).val.support
  rw [hcat, SimpleGraph.Walk.support_concat]
  rw [List.concat_eq_append]
  exact List.mem_append_left [v] (SimpleGraph.Walk.end_mem_support _)

lemma treeParent_unique (hT : T.IsTree) (r₀ p₁ p₂ u : β)
    (h1 : isTreeChild hT r₀ p₁ u) (h2 : isTreeChild hT r₀ p₂ u) : p₁ = p₂ := by
  have hd1 := isTreeDesc_of_child hT r₀ p₁ u h1
  have hd2 := isTreeDesc_of_child hT r₀ p₂ u h2
  have hg1 := treePath_getVert_depth hT r₀ p₁ u hd1
  have hg2 := treePath_getVert_depth hT r₀ p₂ u hd2
  have heq : treeDepth hT r₀ p₁ = treeDepth hT r₀ p₂ := by
    have := h1.2; have := h2.2; omega
  rw [← hg1, ← hg2, heq]

lemma treeDesc_disjoint_of_children (hT : T.IsTree) (r₀ u c₁ c₂ x : β)
    (hc₁ : isTreeChild hT r₀ u c₁) (hc₂ : isTreeChild hT r₀ u c₂)
    (hx₁ : isTreeDesc hT r₀ c₁ x) (hx₂ : isTreeDesc hT r₀ c₂ x) : c₁ = c₂ := by
  have hg1 := treePath_getVert_depth hT r₀ c₁ x hx₁
  have hg2 := treePath_getVert_depth hT r₀ c₂ x hx₂
  rw [← hg1, ← hg2, hc₁.2, hc₂.2]

lemma exists_child_desc_of_desc_ne (hT : T.IsTree) (r₀ u x : β)
    (hux : isTreeDesc hT r₀ u x) (hne : x ≠ u) :
    ∃ c : β, isTreeChild hT r₀ u c ∧ isTreeDesc hT r₀ c x := by
  have hlt : treeDepth hT r₀ u < treeDepth hT r₀ x :=
    treeDepth_lt_of_desc_ne hT r₀ u x hux hne.symm
  let w := (treePath hT r₀ x).val
  let d := treeDepth hT r₀ u
  let c := w.getVert (d + 1)
  have hgu : w.getVert d = u := treePath_getVert_depth hT r₀ u x hux
  have hadj : T.Adj u c := by
    rw [← hgu]
    exact SimpleGraph.Walk.adj_getVert_succ w hlt
  have hcx : isTreeDesc hT r₀ c x := SimpleGraph.Walk.getVert_mem_support w (d + 1)
  refine ⟨c, ?_, hcx⟩
  rcases treeAdj_cases hT r₀ u c hadj with huc | hcu
  · exact huc
  · exfalso
    have hcd : treeDepth hT r₀ c < d := by have := hcu.2; omega
    have hgc : w.getVert (treeDepth hT r₀ c) = c := treePath_getVert_depth hT r₀ c x hcx
    have hlen_w : w.length = treeDepth hT r₀ x := rfl
    have h1 : w.getVert (treeDepth hT r₀ c) =
        w.support[treeDepth hT r₀ c]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)
    have h2 : w.getVert (d + 1) =
        w.support[d + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)
    have heq_elem :
        w.support[treeDepth hT r₀ c]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        w.support[d + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
      rw [← h1, ← h2, hgc]
    have hnodup : w.support.Nodup := (treePath hT r₀ x).2.support_nodup
    have hidx : treeDepth hT r₀ c = d + 1 := (List.Nodup.getElem_inj_iff hnodup).mp heq_elem
    omega

end RootedTree
/-! ### Part 3: Tree-component matching recursion and the linear `fvs` upper bound -/

/-- **Step 2 of Theorem 53.** Given a connected component `C` of `V \ (S ∪ W)` (whose induced
subgraph is a tree) such that each `w ∈ W` has at most one neighbor in `C` and `|W| ≤ |S|`
with `1 ≤ |S|` and `2 * |S| + 1 ≤ k`, there exists an acceptable matching `μC` supported on `C`
such that every neighbor of `W` in `C` has rank `≤ k` and every edge inside `C` has at least one
endpoint of rank `≤ k`. -/
lemma exists_tree_kStable_matching {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (S W C : Finset α) {k : ℕ}
    (hSpos : 1 ≤ S.card) (hW_card : W.card ≤ S.card) (hk : 2 * S.card + 1 ≤ k)
    (hC_closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∉ S → y ∉ W → y ∈ C)
    (hT : (G.induce (C : Set α)).IsTree)
    (hW_inj : ∀ w ∈ W, ∀ x₁ ∈ C, ∀ x₂ ∈ C, G.Adj x₁ w → G.Adj x₂ w → x₁ = x₂) :
    ∃ μC : Matching α,
      IsAcceptable G μC ∧
      (∀ x, x ∉ C → μC.val x = x) ∧
      (∀ x ∈ C, (∃ w ∈ W, G.Adj x w) → p.rank x (μC.val x) ≤ k) ∧
      (∀ x ∈ C, ∀ y ∈ C, G.Adj x y →
        p.rank x (μC.val x) ≤ k ∨ p.rank y (μC.val y) ≤ k) := by
  classical
  by_cases hCempty : C = ∅
  · subst hCempty
    exact ⟨emptyMatching α, isAcceptable_emptyMatching G, fun _ _ ↦ rfl,
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCempty
  let R : Finset α := C.filter (fun x ↦ ∃ w ∈ W, G.Adj x w)
  let r₀ : {x : α // x ∈ C} :=
    if hR : R.Nonempty then ⟨hR.choose, (Finset.mem_filter.mp hR.choose_spec).1⟩
    else ⟨hCne.choose, hCne.choose_spec⟩
  have hr₀_R : R.Nonempty → r₀.1 ∈ R := fun hR ↦ by
    simp only [r₀, dif_pos hR]
    exact hR.choose_spec
  let subtree : {x : α // x ∈ C} → Finset {x : α // x ∈ C} :=
    fun u ↦ Finset.univ.filter (fun x ↦ isTreeDesc hT r₀ u x)
  let subtreeA : {x : α // x ∈ C} → Finset α := fun u ↦ (subtree u).image Subtype.val
  let children : {x : α // x ∈ C} → Finset {x : α // x ∈ C} :=
    fun u ↦ Finset.univ.filter (fun c ↦ isTreeChild hT r₀ u c)
  have hsubA_mem : ∀ u x, x ∈ subtreeA u ↔ ∃ hx : x ∈ C, isTreeDesc hT r₀ u ⟨x, hx⟩ := by
    intro u x
    simp only [subtreeA, subtree, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, hy⟩, hdesc, rfl⟩; exact ⟨hy, hdesc⟩
    · rintro ⟨hx, hdesc⟩; exact ⟨⟨x, hx⟩, hdesc, rfl⟩
  -- Forbidden-neighbor bound: every `u : C` has at most `2 * S.card` forbidden neighbors.
  have hforb : ∀ u : {x : α // x ∈ C},
      let parents : Finset {x : α // x ∈ C} := Finset.univ.filter (fun q ↦ isTreeChild hT r₀ q u)
      let Au : Finset α := W.filter (fun w ↦ G.Adj u.1 w)
      let Bu : Finset {x : α // x ∈ C} := (children u).filter (fun c ↦ c.1 ∈ R)
      (S ∪ Au ∪ parents.image Subtype.val ∪ Bu.image Subtype.val).card ≤ 2 * S.card := by
    intro u parents Au Bu
    have hpar_le : (parents.image Subtype.val).card ≤ if u = r₀ then 0 else 1 := by
      split_ifs with hur
      · subst hur
        have hemp : parents = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q hq
          simp only [parents, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have h1 := hq.2
          have h2 := treeDepth_root hT r₀
          omega
        simp [hemp]
      · refine le_trans Finset.card_image_le ?_
        rw [Finset.card_le_one]
        intro p₁ hp₁ p₂ hp₂
        simp only [parents, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact treeParent_unique hT r₀ p₁ p₂ u hp₁ hp₂
    have hAB_bound : ∀ c ∈ Bu, ∃ w ∈ W, G.Adj c.1 w := fun c hc ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2).2
    let wOf : {c // c ∈ Bu} → α := fun c ↦ (hAB_bound c.1 c.2).choose
    have hwOf_W : ∀ c : {c // c ∈ Bu}, wOf c ∈ W := fun c ↦ (hAB_bound c.1 c.2).choose_spec.1
    have hwOf_adj : ∀ c : {c // c ∈ Bu}, G.Adj c.1.1 (wOf c) :=
      fun c ↦ (hAB_bound c.1 c.2).choose_spec.2
    let WBu : Finset α := Finset.univ.image wOf
    have hWBu_card : WBu.card = Bu.card := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro c₁ c₂ heq
        have h1 := hwOf_adj c₁
        have h2 := hwOf_adj c₂
        rw [heq] at h1
        have hval := hW_inj (wOf c₂) (hwOf_W c₂) c₁.1.1 c₁.1.2 c₂.1.1 c₂.1.2 h1 h2
        exact Subtype.ext (Subtype.ext hval)
    have hAu_WBu_disj : Disjoint Au WBu := by
      rw [Finset.disjoint_left]
      intro w hwAu hwWBu
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hwWBu
      have hadju := (Finset.mem_filter.mp hwAu).2
      have hadjc := hwOf_adj c
      have heq := hW_inj (wOf c) (hwOf_W c) u.1 u.2 c.1.1 c.1.2 hadju hadjc
      have hcch : isTreeChild hT r₀ u c.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp c.2).1).2
      exact G.ne_of_adj hcch.1 heq
    have hAuWBu_sub : Au ∪ WBu ⊆ W := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h2; exact hwOf_W c
    have hcard_union : (S ∪ Au ∪ parents.image Subtype.val ∪ Bu.image Subtype.val).card ≤
        S.card + Au.card + (parents.image Subtype.val).card + Bu.card := by
      have h1 := Finset.card_union_le (S ∪ Au ∪ parents.image Subtype.val) (Bu.image Subtype.val)
      have h2 := Finset.card_union_le (S ∪ Au) (parents.image Subtype.val)
      have h3 := Finset.card_union_le S Au
      have h4 : (Bu.image Subtype.val).card ≤ Bu.card := Finset.card_image_le
      omega
    by_cases hur : u = r₀
    · have hsum : Au.card + Bu.card ≤ W.card := by
        rw [← hWBu_card, ← Finset.card_union_of_disjoint hAu_WBu_disj]
        exact Finset.card_le_card hAuWBu_sub
      simp only [hur, ↓reduceIte] at hpar_le
      omega
    · by_cases hRne : R.Nonempty
      · have hr0_in : r₀.1 ∈ R := hr₀_R hRne
        obtain ⟨w₀, hw₀W, hw₀adj⟩ := (Finset.mem_filter.mp hr0_in).2
        have hw₀_not : w₀ ∉ Au ∪ WBu := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · have hadju := (Finset.mem_filter.mp h1).2
            exact hur (Subtype.ext (hW_inj w₀ hw₀W u.1 u.2 r₀.1 r₀.2 hadju hw₀adj))
          · obtain ⟨c, -, heq⟩ := Finset.mem_image.mp h2
            have hadjc := hwOf_adj c
            rw [heq] at hadjc
            have hc_eq : c.1 = r₀ :=
              Subtype.ext (hW_inj w₀ hw₀W c.1.1 c.1.2 r₀.1 r₀.2 hadjc hw₀adj)
            have hcch : isTreeChild hT r₀ u c.1 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp c.2).1).2
            have hd1 := hcch.2
            rw [hc_eq, treeDepth_root hT r₀] at hd1
            omega
        have hsub_er : Au ∪ WBu ⊆ W.erase w₀ := fun w hw ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hw₀_not (h ▸ hw), hAuWBu_sub hw⟩
        have hsum : Au.card + Bu.card ≤ W.card - 1 := by
          rw [← hWBu_card, ← Finset.card_union_of_disjoint hAu_WBu_disj]
          have := Finset.card_le_card hsub_er
          rwa [Finset.card_erase_of_mem hw₀W] at this
        have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨w₀, hw₀W⟩
        simp only [if_neg hur] at hpar_le
        omega
      · have hRemp : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
        have hAu0 : Au = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have huR : u.1 ∈ R := Finset.mem_filter.mpr ⟨u.2, w, (Finset.mem_filter.mp hw).1,
            (Finset.mem_filter.mp hw).2⟩
          rw [hRemp] at huR
          exact Finset.notMem_empty _ huR
        have hBu0 : Bu = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          have hcR : c.1 ∈ R := (Finset.mem_filter.mp hc).2
          rw [hRemp] at hcR
          exact Finset.notMem_empty _ hcR
        simp only [if_neg hur] at hpar_le
        have hAu0c : Au.card = 0 := by rw [hAu0]; rfl
        have hBu0c : Bu.card = 0 := by rw [hBu0]; rfl
        omega
  -- Helper: strong induction on `(subtree u).card`.
  have hchild_lt_card : ∀ (u c : {x : α // x ∈ C}), c ∈ children u →
      (subtree c).card < (subtree u).card := by
    intro u c hc
    have hch : isTreeChild hT r₀ u c := (Finset.mem_filter.mp hc).2
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isTreeDesc_refl hT r₀ u⟩, ?_⟩
      intro hmem
      have hd := treeDepth_le_of_desc hT r₀ c u (Finset.mem_filter.mp hmem).2
      have := hch.2
      omega
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isTreeDesc_trans hT r₀ u c x (isTreeDesc_of_child hT r₀ u c hch)
          (Finset.mem_filter.mp hx).2⟩
  have hchild_disj : ∀ (u c₁ c₂ : {x : α // x ∈ C}), c₁ ∈ children u → c₂ ∈ children u →
      c₁ ≠ c₂ → Disjoint (subtreeA c₁) (subtreeA c₂) := by
    intro u c₁ c₂ hc₁ hc₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hxC, hd₁⟩ := (hsubA_mem c₁ x).mp hx₁
    obtain ⟨_, hd₂⟩ := (hsubA_mem c₂ x).mp hx₂
    exact hne (treeDesc_disjoint_of_children hT r₀ u c₁ c₂ ⟨x, hxC⟩
      (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2 hd₁ hd₂)
  have hu_not_child : ∀ (u c : {x : α // x ∈ C}), c ∈ children u → u.1 ∉ subtreeA c := by
    intro u c hc hmem
    obtain ⟨_, hd⟩ := (hsubA_mem c u.1).mp hmem
    have hle := treeDepth_le_of_desc hT r₀ c u hd
    have := (Finset.mem_filter.mp hc).2.2
    omega
  have hsub_child : ∀ (u c : {x : α // x ∈ C}), c ∈ children u → subtreeA c ⊆ subtreeA u := by
    intro u c hc x hx
    obtain ⟨hxC, hd⟩ := (hsubA_mem c x).mp hx
    exact (hsubA_mem u x).mpr ⟨hxC,
      isTreeDesc_trans hT r₀ u c ⟨x, hxC⟩
        (isTreeDesc_of_child hT r₀ u c (Finset.mem_filter.mp hc).2) hd⟩
  have hedge_in_child : ∀ (u : {x : α // x ∈ C}) {x y : α},
      x ∈ subtreeA u → y ∈ subtreeA u → x ≠ u.1 → y ≠ u.1 → G.Adj x y →
      ∃ c ∈ children u, x ∈ subtreeA c ∧ y ∈ subtreeA c := by
    intro u x y hx hy hxu hyu hxy
    obtain ⟨hxC, hdx⟩ := (hsubA_mem u x).mp hx
    obtain ⟨hyC, hdy⟩ := (hsubA_mem u y).mp hy
    have hadjT : (G.induce (C : Set α)).Adj ⟨x, hxC⟩ ⟨y, hyC⟩ := hxy
    rcases treeAdj_cases hT r₀ ⟨x, hxC⟩ ⟨y, hyC⟩ hadjT with hch | hch
    · obtain ⟨c, huc, hcx⟩ := exists_child_desc_of_desc_ne hT r₀ u ⟨x, hxC⟩ hdx
        (fun h ↦ hxu (congrArg Subtype.val h))
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩,
        (hsubA_mem c x).mpr ⟨hxC, hcx⟩,
        (hsubA_mem c y).mpr ⟨hyC,
          isTreeDesc_trans hT r₀ c ⟨x, hxC⟩ ⟨y, hyC⟩ hcx (isTreeDesc_of_child hT r₀ _ _ hch)⟩⟩
    · obtain ⟨c, huc, hcy⟩ := exists_child_desc_of_desc_ne hT r₀ u ⟨y, hyC⟩ hdy
        (fun h ↦ hyu (congrArg Subtype.val h))
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩,
        (hsubA_mem c x).mpr ⟨hxC,
          isTreeDesc_trans hT r₀ c ⟨y, hyC⟩ ⟨x, hxC⟩ hcy (isTreeDesc_of_child hT r₀ _ _ hch)⟩,
        (hsubA_mem c y).mpr ⟨hyC, hcy⟩⟩
  have hind : ∀ n : ℕ, ∀ u : {x : α // x ∈ C}, (subtree u).card ≤ n →
      ∃ μ : Matching α,
        IsAcceptable G μ ∧
        (∀ x, x ∉ subtreeA u → μ.val x = x) ∧
        p.rank u.1 (μ.val u.1) ≤ k ∧
        (∀ x ∈ subtreeA u, x ∈ R → p.rank x (μ.val x) ≤ k) ∧
        (∀ x ∈ subtreeA u, ∀ y ∈ subtreeA u, G.Adj x y →
          p.rank x (μ.val x) ≤ k ∨ p.rank y (μ.val y) ≤ k) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      exfalso
      have hmem : u ∈ subtree u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, isTreeDesc_refl hT r₀ u⟩
      have hpos : 0 < (subtree u).card := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    | succ n ih =>
      intro u hu
      by_cases hdeg : G.degree u.1 ≤ 2 * S.card
      · -- Case 1: Leave `u` unmatched and recurse on every child of `u`.
        let μc : {x : α // x ∈ C} → Matching α := fun c ↦
          if h : c ∈ children u then (ih c (Nat.le_of_lt_succ (lt_of_lt_of_le (hchild_lt_card u c h) hu))).choose
          else emptyMatching α
        have hμc_spec : ∀ (c : {x : α // x ∈ C}) (h : c ∈ children u),
            IsAcceptable G (μc c) ∧
            (∀ x, x ∉ subtreeA c → (μc c).val x = x) ∧
            p.rank c.1 ((μc c).val c.1) ≤ k ∧
            (∀ x ∈ subtreeA c, x ∈ R → p.rank x ((μc c).val x) ≤ k) ∧
            (∀ x ∈ subtreeA c, ∀ y ∈ subtreeA c, G.Adj x y →
              p.rank x ((μc c).val x) ≤ k ∨ p.rank y ((μc c).val y) ≤ k) := by
          intro c h
          simpa only [μc, dif_pos h] using
            (ih c (Nat.le_of_lt_succ (lt_of_lt_of_le (hchild_lt_card u c h) hu))).choose_spec
        obtain ⟨μtot, hacc, hout, hin⟩ := exists_unionDisjointFamily (children u) subtreeA μc
          (fun c₁ hc₁ c₂ hc₂ hne ↦ hchild_disj u c₁ c₂ hc₁ hc₂ hne)
          (fun c hc ↦ (hμc_spec c hc).2.1)
          (fun c hc ↦ (hμc_spec c hc).1)
        have hu_fix : μtot.val u.1 = u.1 := hout u.1 (fun c hc ↦ hu_not_child u c hc)
        have hu_rank : p.rank u.1 (μtot.val u.1) ≤ k := by
          rw [hu_fix, p.rank_self u.1]; omega
        refine ⟨μtot, hacc, ?_, hu_rank, ?_, ?_⟩
        · intro x hx
          exact hout x (fun c hc hxc ↦ hx (hsub_child u c hc hxc))
        · intro x hxu hxR
          by_cases hxeq : x = u.1
          · rwa [hxeq]
          · obtain ⟨hxC, hdx⟩ := (hsubA_mem u x).mp hxu
            obtain ⟨c, huc, hcx⟩ := exists_child_desc_of_desc_ne hT r₀ u ⟨x, hxC⟩ hdx
              (fun h ↦ hxeq (congrArg Subtype.val h))
            have hc : c ∈ children u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩
            have hxc : x ∈ subtreeA c := (hsubA_mem c x).mpr ⟨hxC, hcx⟩
            rw [hin c hc x hxc]
            exact (hμc_spec c hc).2.2.2.1 x hxc hxR
        · intro x hxu y hyu hxy
          by_cases hxeq : x = u.1
          · left; rwa [hxeq]
          · by_cases hyeq : y = u.1
            · right; rwa [hyeq]
            · obtain ⟨c, hc, hxc, hyc⟩ := hedge_in_child u hxu hyu hxeq hyeq hxy
              rw [hin c hc x hxc, hin c hc y hyc]
              exact (hμc_spec c hc).2.2.2.2 x hxc y hyc hxy
      · -- Case 2: `G.degree u.1 ≥ 2 * S.card + 1`. Pick a non-forbidden top neighbor `c* ∈ children u \ R`.
        have hdeg_ge : 2 * S.card + 1 ≤ G.degree u.1 := by omega
        let parents : Finset {x : α // x ∈ C} := Finset.univ.filter (fun q ↦ isTreeChild hT r₀ q u)
        let Au : Finset α := W.filter (fun w ↦ G.Adj u.1 w)
        let Bu : Finset {x : α // x ∈ C} := (children u).filter (fun c ↦ c.1 ∈ R)
        let Fu : Finset α := S ∪ Au ∪ parents.image Subtype.val ∪ Bu.image Subtype.val
        have hFu_card : Fu.card ≤ 2 * S.card := hforb u
        let Top : Finset α := Finset.univ.filter (fun v ↦ G.Adj u.1 v ∧ p.rank u.1 v ≤ 2 * S.card + 1)
        have hTop_card : Top.card = 2 * S.card + 1 := by
          have hbij : Top.card = (Finset.Icc 1 (2 * S.card + 1)).card := by
            refine Finset.card_bij (fun v _ ↦ p.rank u.1 v)
              (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun r hr ↦ ?_)
            · simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact Finset.mem_Icc.mpr ⟨p.rank_pos u.1 v hv.1, hv.2⟩
            · simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
              exact p.rank_inj u.1 v₁ v₂ hv₁.1 hv₂.1 heq
            · rw [Finset.mem_Icc] at hr
              obtain ⟨v, hvadj, hvr⟩ := p.exists_rank_eq u.1 hr.1 (le_trans hr.2 hdeg_ge)
              exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvadj, hvr ▸ hr.2⟩, hvr⟩
          rw [hbij, Nat.card_Icc]; omega
        have hdiff_ne : (Top \ Fu).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : Top ⊆ Fu := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hsub
          omega
        obtain ⟨v, hv⟩ := hdiff_ne
        rw [Finset.mem_sdiff] at hv
        have hv_adj : G.Adj u.1 v := (Finset.mem_filter.mp hv.1).2.1
        have hv_rank : p.rank u.1 v ≤ 2 * S.card + 1 := (Finset.mem_filter.mp hv.1).2.2
        have hv_notS : v ∉ S := fun h ↦ hv.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        have hv_notW : v ∉ W := fun h ↦ hv.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨h, hv_adj⟩))))
        have hvC : v ∈ C := hC_closed u.1 u.2 v hv_adj hv_notS hv_notW
        let cs : {x : α // x ∈ C} := ⟨v, hvC⟩
        have hcs_child : isTreeChild hT r₀ u cs := by
          have hadjT : (G.induce (C : Set α)).Adj u cs := hv_adj
          rcases treeAdj_cases hT r₀ u cs hadjT with huc | hcu
          · exact huc
          · exfalso
            apply hv.2
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨cs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩, rfl⟩))
        have hcs_mem : cs ∈ children u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs_child⟩
        have hcs_notR : cs.1 ∉ R := fun hR ↦ hv.2 (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨cs, Finset.mem_filter.mpr ⟨hcs_mem, hR⟩, rfl⟩))
        -- Recurse on `Srec = (children u).erase cs ∪ children cs`.
        let Srec : Finset {x : α // x ∈ C} := (children u).erase cs ∪ children cs
        have hSrec_lt : ∀ d ∈ Srec, (subtree d).card ≤ n := by
          intro d hd
          rcases Finset.mem_union.mp hd with h1 | h2
          · exact Nat.le_of_lt_succ (lt_of_lt_of_le (hchild_lt_card u d (Finset.mem_of_mem_erase h1)) hu)
          · have h1 := hchild_lt_card cs d h2
            have h2' := hchild_lt_card u cs hcs_mem
            omega
        have hSrec_disj : ∀ d₁ ∈ Srec, ∀ d₂ ∈ Srec, d₁ ≠ d₂ →
            Disjoint (subtreeA d₁) (subtreeA d₂) := by
          intro d₁ hd₁ d₂ hd₂ hne
          rcases Finset.mem_union.mp hd₁ with h1 | h1 <;> rcases Finset.mem_union.mp hd₂ with h2 | h2
          · exact hchild_disj u d₁ d₂ (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2) hne
          · have hdisj := hchild_disj u d₁ cs (Finset.mem_of_mem_erase h1) hcs_mem (Finset.ne_of_mem_erase h1)
            exact Disjoint.mono_right (hsub_child cs d₂ h2) hdisj
          · have hdisj := hchild_disj u cs d₂ hcs_mem (Finset.mem_of_mem_erase h2) (Finset.ne_of_mem_erase h2).symm
            exact Disjoint.mono_left (hsub_child cs d₁ h1) hdisj
          · exact hchild_disj cs d₁ d₂ h1 h2 hne
        have hSrec_sub : ∀ d ∈ Srec, subtreeA d ⊆ subtreeA u := by
          intro d hd
          rcases Finset.mem_union.mp hd with h1 | h2
          · exact hsub_child u d (Finset.mem_of_mem_erase h1)
          · exact Finset.Subset.trans (hsub_child cs d h2) (hsub_child u cs hcs_mem)
        have hSrec_not_u : ∀ d ∈ Srec, u.1 ∉ subtreeA d := by
          intro d hd
          rcases Finset.mem_union.mp hd with h1 | h2
          · exact hu_not_child u d (Finset.mem_of_mem_erase h1)
          · intro hmem; exact hu_not_child u cs hcs_mem (hsub_child cs d h2 hmem)
        have hSrec_not_cs : ∀ d ∈ Srec, cs.1 ∉ subtreeA d := by
          intro d hd
          rcases Finset.mem_union.mp hd with h1 | h2
          · have hdisj := hchild_disj u cs d hcs_mem (Finset.mem_of_mem_erase h1) (Finset.ne_of_mem_erase h1).symm
            have hcs_in : cs.1 ∈ subtreeA cs := (hsubA_mem cs cs.1).mpr ⟨cs.2, isTreeDesc_refl hT r₀ cs⟩
            exact Finset.disjoint_left.mp hdisj hcs_in
          · exact hu_not_child cs d h2
        let μd : {x : α // x ∈ C} → Matching α := fun d ↦
          if h : d ∈ Srec then (ih d (hSrec_lt d h)).choose else emptyMatching α
        have hμd_spec : ∀ (d : {x : α // x ∈ C}) (h : d ∈ Srec),
            IsAcceptable G (μd d) ∧
            (∀ x, x ∉ subtreeA d → (μd d).val x = x) ∧
            p.rank d.1 ((μd d).val d.1) ≤ k ∧
            (∀ x ∈ subtreeA d, x ∈ R → p.rank x ((μd d).val x) ≤ k) ∧
            (∀ x ∈ subtreeA d, ∀ y ∈ subtreeA d, G.Adj x y →
              p.rank x ((μd d).val x) ≤ k ∨ p.rank y ((μd d).val y) ≤ k) := by
          intro d h
          simpa only [μd, dif_pos h] using (ih d (hSrec_lt d h)).choose_spec
        obtain ⟨μrec, hrec_acc, hrec_out, hrec_in⟩ :=
          exists_unionDisjointFamily Srec subtreeA μd hSrec_disj
            (fun d hd ↦ (hμd_spec d hd).2.1)
            (fun d hd ↦ (hμd_spec d hd).1)
        let μsw : Matching α := swapMatching u.1 cs.1
        have hdj : ∀ x, μrec.val x ≠ x → μsw.val x = x := by
          intro x hxr
          have hxu : x ≠ u.1 := fun h ↦ hxr (h ▸ hrec_out u.1 hSrec_not_u)
          have hxcs : x ≠ cs.1 := fun h ↦ hxr (h ▸ hrec_out cs.1 hSrec_not_cs)
          exact swapMatching_apply_of_ne hxu hxcs
        let μ : Matching α := unionDisjoint μsw μrec hdj
        have hμ_u : μ.val u.1 = cs.1 := by
          have hne : μsw.val u.1 ≠ u.1 := by
            rw [swapMatching_apply_left]; exact (G.ne_of_adj hv_adj).symm
          rw [unionDisjoint_apply_of_moved hdj hne, swapMatching_apply_left]
        have hμ_in_Srec : ∀ d ∈ Srec, ∀ x ∈ subtreeA d, μ.val x = (μd d).val x := by
          intro d hd x hxd
          have hxu : x ≠ u.1 := fun h ↦ hSrec_not_u d hd (h ▸ hxd)
          have hxcs : x ≠ cs.1 := fun h ↦ hSrec_not_cs d hd (h ▸ hxd)
          have hfix : μsw.val x = x := swapMatching_apply_of_ne hxu hxcs
          rw [unionDisjoint_apply_of_fixed hdj hfix, hrec_in d hd x hxd]
        have hu_rank : p.rank u.1 (μ.val u.1) ≤ k := by rw [hμ_u]; exact le_trans hv_rank (by omega)
        refine ⟨μ, isAcceptable_unionDisjoint hdj (isAcceptable_swapMatching hv_adj) hrec_acc,
          ?_, hu_rank, ?_, ?_⟩
        · intro x hx
          have hxu : x ≠ u.1 := fun h ↦ hx (h ▸ (hsubA_mem u u.1).mpr ⟨u.2, isTreeDesc_refl hT r₀ u⟩)
          have hxcs : x ≠ cs.1 := fun h ↦ hx (h ▸ hsub_child u cs hcs_mem ((hsubA_mem cs cs.1).mpr ⟨cs.2, isTreeDesc_refl hT r₀ cs⟩))
          have hfix : μsw.val x = x := swapMatching_apply_of_ne hxu hxcs
          rw [unionDisjoint_apply_of_fixed hdj hfix]
          exact hrec_out x (fun d hd hxd ↦ hx (hSrec_sub d hd hxd))
        · intro x hxu hxR
          by_cases hxeq : x = u.1
          · rwa [hxeq]
          · by_cases hxcs : x = cs.1
            · exact absurd (hxcs ▸ hxR) hcs_notR
            · obtain ⟨hxC, hdx⟩ := (hsubA_mem u x).mp hxu
              obtain ⟨c, huc, hcx⟩ := exists_child_desc_of_desc_ne hT r₀ u ⟨x, hxC⟩ hdx
                (fun h ↦ hxeq (congrArg Subtype.val h))
              have hc : c ∈ children u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩
              by_cases hccs : c = cs
              · subst hccs
                obtain ⟨d, hcsd, hdx'⟩ := exists_child_desc_of_desc_ne hT r₀ cs ⟨x, hxC⟩ hcx
                  (fun h ↦ hxcs (congrArg Subtype.val h))
                have hd : d ∈ Srec := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcsd⟩)
                have hxd : x ∈ subtreeA d := (hsubA_mem d x).mpr ⟨hxC, hdx'⟩
                rw [hμ_in_Srec d hd x hxd]
                exact (hμd_spec d hd).2.2.2.1 x hxd hxR
              · have hc' : c ∈ Srec := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hccs, hc⟩)
                have hxc : x ∈ subtreeA c := (hsubA_mem c x).mpr ⟨hxC, hcx⟩
                rw [hμ_in_Srec c hc' x hxc]
                exact (hμd_spec c hc').2.2.2.1 x hxc hxR
        · intro x hxu y hyu hxy
          by_cases hxeq : x = u.1
          · left; rwa [hxeq]
          · by_cases hyeq : y = u.1
            · right; rwa [hyeq]
            · obtain ⟨c, hc, hxc, hyc⟩ := hedge_in_child u hxu hyu hxeq hyeq hxy
              by_cases hccs : c = cs
              · subst hccs
                by_cases hxcs : x = cs.1
                · -- `x = cs`, `y ∈ subtreeA cs`, `y ≠ cs`, `G.Adj cs y`, so `y` is a child of `cs`!
                  right
                  obtain ⟨hyC, _⟩ := (hsubA_mem cs y).mp hyc
                  have hadjT : (G.induce (C : Set α)).Adj cs ⟨y, hyC⟩ := by show G.Adj cs.1 y; rw [← hxcs]; exact hxy
                  have hy_child : isTreeChild hT r₀ cs ⟨y, hyC⟩ := by
                    rcases treeAdj_cases hT r₀ cs ⟨y, hyC⟩ hadjT with hcy | hyc'
                    · exact hcy
                    · exfalso
                      have heq : (⟨y, hyC⟩ : {z // z ∈ C}) = u :=
                        treeParent_unique hT r₀ ⟨y, hyC⟩ u cs hyc' hcs_child
                      exact hyeq (congrArg Subtype.val heq)
                  have hd : (⟨y, hyC⟩ : {z // z ∈ C}) ∈ Srec :=
                    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_child⟩)
                  have hyd : y ∈ subtreeA ⟨y, hyC⟩ :=
                    (hsubA_mem ⟨y, hyC⟩ y).mpr ⟨hyC, isTreeDesc_refl hT r₀ ⟨y, hyC⟩⟩
                  rw [hμ_in_Srec ⟨y, hyC⟩ hd y hyd]
                  exact (hμd_spec ⟨y, hyC⟩ hd).2.2.1
                · by_cases hycs : y = cs.1
                  · left
                    obtain ⟨hxC, _⟩ := (hsubA_mem cs x).mp hxc
                    have hadjT : (G.induce (C : Set α)).Adj cs ⟨x, hxC⟩ := by show G.Adj cs.1 x; rw [← hycs]; exact hxy.symm
                    have hx_child : isTreeChild hT r₀ cs ⟨x, hxC⟩ := by
                      rcases treeAdj_cases hT r₀ cs ⟨x, hxC⟩ hadjT with hcx | hxc'
                      · exact hcx
                      · exfalso
                        have heq : (⟨x, hxC⟩ : {z // z ∈ C}) = u :=
                          treeParent_unique hT r₀ ⟨x, hxC⟩ u cs hxc' hcs_child
                        exact hxeq (congrArg Subtype.val heq)
                    have hd : (⟨x, hxC⟩ : {z // z ∈ C}) ∈ Srec :=
                      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_child⟩)
                    have hxd : x ∈ subtreeA ⟨x, hxC⟩ :=
                      (hsubA_mem ⟨x, hxC⟩ x).mpr ⟨hxC, isTreeDesc_refl hT r₀ ⟨x, hxC⟩⟩
                    rw [hμ_in_Srec ⟨x, hxC⟩ hd x hxd]
                    exact (hμd_spec ⟨x, hxC⟩ hd).2.2.1
                  · obtain ⟨d, hd', hxd, hyd⟩ := hedge_in_child cs hxc hyc hxcs hycs hxy
                    have hd : d ∈ Srec := Finset.mem_union_right _ hd'
                    rw [hμ_in_Srec d hd x hxd, hμ_in_Srec d hd y hyd]
                    exact (hμd_spec d hd).2.2.2.2 x hxd y hyd hxy
              · have hc' : c ∈ Srec := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hccs, hc⟩)
                rw [hμ_in_Srec c hc' x hxc, hμ_in_Srec c hc' y hyc]
                exact (hμd_spec c hc').2.2.2.2 x hxc y hyc hxy
  -- Apply `hind` to the root `r₀` (`subtreeA r₀ = C`).
  have hr0_all : subtreeA r₀ = C := by
    ext x
    rw [hsubA_mem r₀ x]
    constructor
    · rintro ⟨hx, _⟩; exact hx
    · intro hx; exact ⟨hx, SimpleGraph.Walk.start_mem_support _⟩
  obtain ⟨μC, hacc, hout, _, hR, hedge⟩ := hind (subtree r₀).card r₀ le_rfl
  rw [hr0_all] at hout hR hedge
  exact ⟨μC, hacc, hout, fun x hx hxw ↦ hR x hx (Finset.mem_filter.mpr ⟨hx, hxw⟩), hedge⟩
/-- **Theorem 53b (linear `fvs` upper bound, no degree cap).** If `S` is a nonempty feedback
vertex set of `G` (i.e. `(G.induce {v | v ∉ S}).IsAcyclic`), then `G` admits a `k`-stable
matching for every `k ≥ max (2 * S.card + 1) (3 * S.card - 2)`. -/
theorem graphBound_of_feedbackVertexSet {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hSpos : 1 ≤ S.card)
    (hacyc : (G.induce {v : α | v ∉ S}).IsAcyclic)
    {k : ℕ} (hk1 : 2 * S.card + 1 ≤ k) (hk2 : 3 * S.card - 2 ≤ k) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨W, μS, hW_notS, hW_card, hW_indep, hμS_acc, hμS_out, hμS_rank⟩ :=
    exists_fvs_top_matching S hacyc p hk2 (by omega)
  let U' : Set α := {v : α | v ∉ S ∧ v ∉ W}
  let H' : SimpleGraph U' := G.induce U'
  let H : SimpleGraph {v : α | v ∉ S} := G.induce {v : α | v ∉ S}
  -- `H'` embeds into the acyclic graph `H`, so `H'` is acyclic.
  let emb : H' ↪g H :=
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : {v : α | v ∉ S} ↦ z.1) h)
      map_rel_iff' := Iff.rfl }
  have hH' : H'.IsAcyclic := by
    intro v c hc
    have hmap : (c.map emb.toHom).IsCycle := hc.map emb.injective
    exact hacyc (c.map emb.toHom) hmap
  -- Partition `U'` into connected components of `H'`.
  let D : H'.ConnectedComponent → Finset α := fun c ↦
    Finset.univ.filter (fun x ↦ ∃ hx : x ∈ U', H'.connectedComponentMk ⟨x, hx⟩ = c)
  have hD_mem : ∀ c x, x ∈ D c ↔ ∃ hx : x ∈ U', H'.connectedComponentMk ⟨x, hx⟩ = c := by
    intro c x; simp [D]
  let comps : Finset H'.ConnectedComponent :=
    (Finset.univ : Finset U').image H'.connectedComponentMk
  have hcomp_mem : ∀ (u : U'), H'.connectedComponentMk u ∈ comps := fun u ↦
    Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hD_disj : ∀ c₁ ∈ comps, ∀ c₂ ∈ comps, c₁ ≠ c₂ → Disjoint (D c₁) (D c₂) := by
    intro c₁ _ c₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hxU, hc₁⟩ := (hD_mem c₁ x).mp hx₁
    obtain ⟨_, hc₂⟩ := (hD_mem c₂ x).mp hx₂
    exact hne (hc₁.symm.trans hc₂)
  have hcomp_matching : ∀ c : H'.ConnectedComponent,
      ∃ μC : Matching α,
        IsAcceptable G μC ∧
        (∀ x, x ∉ D c → μC.val x = x) ∧
        (∀ x ∈ D c, (∃ w ∈ W, G.Adj x w) → p.rank x (μC.val x) ≤ k) ∧
        (∀ x ∈ D c, ∀ y ∈ D c, G.Adj x y →
          p.rank x (μC.val x) ≤ k ∨ p.rank y (μC.val y) ≤ k) := by
    intro c
    -- Show `G.induce (D c : Set α)` is isomorphic to `c.toSimpleGraph`, hence a tree.
    let iso : (G.induce (D c : Set α)) ≃g c.toSimpleGraph :=
      { toFun := fun ⟨x, hx⟩ ↦
          let h := (hD_mem c x).mp hx
          ⟨⟨x, h.1⟩, h.2⟩
        invFun := fun ⟨⟨x, hxU⟩, hxc⟩ ↦ ⟨x, (hD_mem c x).mpr ⟨hxU, hxc⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hTc : c.toSimpleGraph.IsTree := hH'.isTree_connectedComponent c
    have hT : (G.induce (D c : Set α)).IsTree := by
      haveI : Nonempty (D c : Set α) := ⟨iso.symm hTc.isConnected.nonempty.some⟩
      refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
      · obtain ⟨w⟩ := hTc.isConnected.preconnected (iso u) (iso v)
        exact ⟨w.map iso.symm.toHom⟩
      · intro v cyc hcyc
        exact hTc.IsAcyclic (cyc.map iso.toHom) (hcyc.map iso.injective)
    -- Closed under `G`-edges staying in `U'`.
    have hclosed : ∀ x ∈ D c, ∀ y, G.Adj x y → y ∉ S → y ∉ W → y ∈ D c := by
      intro x hx y hxy hyS hyW
      obtain ⟨hxU, hxc⟩ := (hD_mem c x).mp hx
      have hyU : y ∈ U' := ⟨hyS, hyW⟩
      have hadjH' : H'.Adj ⟨x, hxU⟩ ⟨y, hyU⟩ := hxy
      refine (hD_mem c y).mpr ⟨hyU, ?_⟩
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadjH'.reachable).symm.trans hxc
    -- Each `w ∈ W` has at most one neighbor in `D c` (else a cycle in `H`).
    have hW_inj : ∀ w ∈ W, ∀ x₁ ∈ D c, ∀ x₂ ∈ D c, G.Adj x₁ w → G.Adj x₂ w → x₁ = x₂ := by
      intro w hwW x₁ hx₁ x₂ hx₂ h₁ h₂
      by_contra hne
      obtain ⟨hx₁U, hc₁⟩ := (hD_mem c x₁).mp hx₁
      obtain ⟨hx₂U, hc₂⟩ := (hD_mem c x₂).mp hx₂
      have hreach : H'.Reachable ⟨x₁, hx₁U⟩ ⟨x₂, hx₂U⟩ :=
        SimpleGraph.ConnectedComponent.eq.mp (hc₁.trans hc₂.symm)
      obtain ⟨p', hp'⟩ := hreach.exists_isPath
      let p1 : H.Path ⟨x₁, hx₁U.1⟩ ⟨x₂, hx₂U.1⟩ :=
        ⟨p'.map emb.toHom, (SimpleGraph.Walk.isPath_def _).mpr
          (by rw [SimpleGraph.Walk.support_map]; exact hp'.support_nodup.map emb.injective)⟩
      have hwS : w ∉ S := hW_notS w hwW
      have h1H : H.Adj ⟨x₁, hx₁U.1⟩ ⟨w, hwS⟩ := h₁
      have h2H : H.Adj ⟨w, hwS⟩ ⟨x₂, hx₂U.1⟩ := h₂.symm
      have hw_ne_x1 : (⟨w, hwS⟩ : {v : α | v ∉ S}) ≠ ⟨x₁, hx₁U.1⟩ :=
        fun h ↦ hx₁U.2 (by have hv : w = x₁ := congrArg Subtype.val h; exact hv ▸ hwW)
      have hw_ne_x2 : (⟨w, hwS⟩ : {v : α | v ∉ S}) ≠ ⟨x₂, hx₂U.1⟩ :=
        fun h ↦ hx₂U.2 (by have hv : w = x₂ := congrArg Subtype.val h; exact hv ▸ hwW)
      have hx1_ne_x2 : (⟨x₁, hx₁U.1⟩ : {v : α | v ∉ S}) ≠ ⟨x₂, hx₂U.1⟩ :=
        fun h ↦ hne (congrArg Subtype.val h)
      let p2_walk : H.Walk ⟨x₁, hx₁U.1⟩ ⟨x₂, hx₂U.1⟩ :=
        SimpleGraph.Walk.cons h1H (SimpleGraph.Walk.cons h2H SimpleGraph.Walk.nil)
      have hp2_path : p2_walk.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [p2_walk, hw_ne_x2, hx1_ne_x2, Ne.symm hw_ne_x1]
      have heq : p1 = ⟨p2_walk, hp2_path⟩ := hacyc.path_unique p1 ⟨p2_walk, hp2_path⟩
      have hw_in_p2 : (⟨w, hwS⟩ : {v : α | v ∉ S}) ∈ p2_walk.support := by simp [p2_walk]
      have hw_in_p1 : (⟨w, hwS⟩ : {v : α | v ∉ S}) ∈ p1.val.support := by
        rw [congrArg Subtype.val heq]; exact hw_in_p2
      dsimp only [p1] at hw_in_p1
      rw [SimpleGraph.Walk.support_map] at hw_in_p1
      obtain ⟨z, _, hz⟩ := List.mem_map.mp hw_in_p1
      have hzw : z.1 = w := congrArg Subtype.val hz
      exact z.2.2 (hzw ▸ hwW)
    exact exists_tree_kStable_matching p S W (D c) hSpos hW_card hk1 hclosed hT hW_inj
  let μc : H'.ConnectedComponent → Matching α := fun c ↦ (hcomp_matching c).choose
  have hμc_spec : ∀ c : H'.ConnectedComponent,
      IsAcceptable G (μc c) ∧
      (∀ x, x ∉ D c → (μc c).val x = x) ∧
      (∀ x ∈ D c, (∃ w ∈ W, G.Adj x w) → p.rank x ((μc c).val x) ≤ k) ∧
      (∀ x ∈ D c, ∀ y ∈ D c, G.Adj x y →
        p.rank x ((μc c).val x) ≤ k ∨ p.rank y ((μc c).val y) ≤ k) :=
    fun c ↦ (hcomp_matching c).choose_spec
  obtain ⟨μF, hμF_acc, hμF_out, hμF_in⟩ :=
    exists_unionDisjointFamily comps D μc hD_disj
      (fun c _ ↦ (hμc_spec c).2.1) (fun c _ ↦ (hμc_spec c).1)
  have hdj : ∀ x, μF.val x ≠ x → μS.val x = x := by
    intro x hxF
    by_contra hxS
    have hnotD : ∀ c ∈ comps, x ∉ D c := by
      intro c _ hxD
      obtain ⟨hxU, _⟩ := (hD_mem c x).mp hxD
      exact hxS (hμS_out x hxU.1 hxU.2)
    exact hxF (hμF_out x hnotD)
  let μ : Matching α := unionDisjoint μS μF hdj
  have hμ_S : ∀ s ∈ S, p.rank s (μ.val s) ≤ k := by
    intro s hs
    have hs_notD : ∀ c ∈ comps, s ∉ D c := by
      intro c _ hsD; exact ((hD_mem c s).mp hsD).1.1 hs
    have hsF : μF.val s = s := hμF_out s hs_notD
    by_cases hfx : μS.val s = s
    · have h1 := hμS_rank s hs
      rw [unionDisjoint_apply_of_fixed hdj hfx, hsF]
      rwa [hfx] at h1
    · rw [unionDisjoint_apply_of_moved hdj hfx]; exact hμS_rank s hs
  have hμ_D : ∀ c ∈ comps, ∀ x ∈ D c, μ.val x = (μc c).val x := by
    intro c hc x hxD
    obtain ⟨hxU, _⟩ := (hD_mem c x).mp hxD
    rw [unionDisjoint_apply_of_fixed hdj (hμS_out x hxU.1 hxU.2), hμF_in c hc x hxD]
  refine ⟨μ, isAcceptable_unionDisjoint hdj hμS_acc hμF_acc, ?_⟩
  intro u v hb
  rcases hb with ⟨hadj, _, hu_blk, hv_blk⟩
  have hru := p.rank_pos u v hadj
  have hrv := p.rank_pos v u hadj.symm
  have hcov : p.rank u (μ.val u) ≤ k ∨ p.rank v (μ.val v) ≤ k := by
    by_cases huS : u ∈ S
    · left; exact hμ_S u huS
    by_cases hvS : v ∈ S
    · right; exact hμ_S v hvS
    by_cases huW : u ∈ W
    · by_cases hvW : v ∈ W
      · exact absurd hadj (hW_indep u huW v hvW)
      · right
        let c := H'.connectedComponentMk ⟨v, hvS, hvW⟩
        have hvD : v ∈ D c := (hD_mem c v).mpr ⟨⟨hvS, hvW⟩, rfl⟩
        rw [hμ_D c (hcomp_mem _) v hvD]
        exact (hμc_spec c).2.2.1 v hvD ⟨u, huW, hadj.symm⟩
    · by_cases hvW : v ∈ W
      · left
        let c := H'.connectedComponentMk ⟨u, huS, huW⟩
        have huD : u ∈ D c := (hD_mem c u).mpr ⟨⟨huS, huW⟩, rfl⟩
        rw [hμ_D c (hcomp_mem _) u huD]
        exact (hμc_spec c).2.2.1 u huD ⟨v, hvW, hadj⟩
      · let c := H'.connectedComponentMk ⟨u, huS, huW⟩
        have huD : u ∈ D c := (hD_mem c u).mpr ⟨⟨huS, huW⟩, rfl⟩
        have hadjH' : H'.Adj ⟨u, huS, huW⟩ ⟨v, hvS, hvW⟩ := hadj
        have hvD : v ∈ D c := (hD_mem c v).mpr ⟨⟨hvS, hvW⟩,
          (SimpleGraph.ConnectedComponent.eq.mpr hadjH'.reachable).symm⟩
        rw [hμ_D c (hcomp_mem _) u huD, hμ_D c (hcomp_mem _) v hvD]
        exact (hμc_spec c).2.2.2 u huD v hvD hadj
  rcases hcov with h | h <;> omega

/-- **Theorem 53b (`graphThreshold` form).** For every finite simple graph `G` with a nonempty
feedback vertex set `S`, `graphThreshold G ≤ max (2 * S.card + 1) (3 * S.card - 2)` with no
degree cap on `G`. -/
theorem graphThreshold_le_of_feedbackVertexSet {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hSpos : 1 ≤ S.card)
    (hacyc : (G.induce {v : α | v ∉ S}).IsAcyclic) :
    graphThreshold G ≤ max (2 * S.card + 1) (3 * S.card - 2) := by
  exact graphThreshold_le (by omega)
    (graphBound_of_feedbackVertexSet S hSpos hacyc (le_max_left _ _) (le_max_right _ _))

/-- **Theorem 53c (sharp `fvs ≤ 1` upper bound, no degree cap).** Every finite simple graph `G`
having a feedback vertex set of size at most `1` satisfies `graphThreshold G ≤ 3`. -/
theorem graphThreshold_le_three_of_feedbackVertexSet_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hScard : S.card ≤ 1)
    (hacyc : (G.induce {v : α | v ∉ S}).IsAcyclic) :
    graphThreshold G ≤ 3 := by
  by_cases hS0 : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    have hGacyc : G.IsAcyclic := by
      intro v c hc
      let emb : G ↪g G.induce {x : α | x ∉ S} :=
        { toFun := fun x ↦ ⟨x, by rw [hSe]; exact Finset.notMem_empty x⟩
          inj' := fun _ _ h ↦ congrArg Subtype.val h
          map_rel_iff' := Iff.rfl }
      exact hacyc (c.map emb.toHom) (hc.map emb.injective)
    rw [graphThreshold_eq_one_of_isAcyclic hGacyc]
    omega
  · have hS1 : S.card = 1 := by omega
    have h := graphThreshold_le_of_feedbackVertexSet S (by omega) hacyc
    omega
/-! ### Part 4: Sharpness at `fvs = 1` — an explicit `21`-vertex witness with `K(G) = 3` -/

/-- Any finite graph admitting an injective vertex ordering in which every vertex has at most one
earlier neighbor is acyclic. -/
lemma isAcyclic_of_oneDegenerate {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} [DecidableRel H.Adj]
    (ord : β → ℕ) (hord_inj : Function.Injective ord)
    (hdeg : ∀ v : β, (Finset.univ.filter (fun u ↦ ord u < ord v ∧ H.Adj v u)).card ≤ 1) :
    H.IsAcyclic := by
  classical
  intro v c hc
  let U : Finset β := c.support.toFinset
  have hUne : U.Nonempty := ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support c)⟩
  obtain ⟨w, hwU, hwmax⟩ := Finset.exists_max_image U ord hUne
  have hw : w ∈ c.support := List.mem_toFinset.mp hwU
  let c' := c.rotate hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hsup_sub : ∀ x ∈ c'.support, x ∈ c.support := by
    intro x hx
    cases hcs : c'.support with
    | nil => simp [hcs] at hx
    | cons a l =>
      rw [hcs] at hx
      rcases List.mem_cons.mp hx with rfl | hxl
      · have ha : x = w := by
          have := SimpleGraph.Walk.support_eq_cons c'
          rw [hcs] at this; exact (List.cons.inj this).1
        rw [ha]; exact hw
      · have htl : x ∈ c'.support.tail := by rw [hcs]; exact hxl
        have htl2 : x ∈ c.support.tail :=
          (SimpleGraph.Walk.support_rotate c hw).mem_iff.mp htl
        exact List.mem_of_mem_tail htl2
  let u₁ : β := c'.getVert 1
  let u₂ : β := c'.getVert (c'.length - 1)
  have hadj1 : H.Adj w u₁ := by
    have h0 : c'.getVert 0 = w := SimpleGraph.Walk.getVert_zero c'
    rw [← h0]
    exact SimpleGraph.Walk.adj_getVert_succ c' (by omega)
  have hadj2 : H.Adj w u₂ := by
    have hlast : c'.getVert c'.length = w := SimpleGraph.Walk.getVert_length c'
    have hstep : H.Adj (c'.getVert (c'.length - 1)) (c'.getVert ((c'.length - 1) + 1)) :=
      SimpleGraph.Walk.adj_getVert_succ c' (by omega)
    have heq : (c'.length - 1) + 1 = c'.length := by omega
    rw [heq, hlast] at hstep
    exact hstep.symm
  have hu1_lt : ord u₁ < ord w := by
    have hle : ord u₁ ≤ ord w :=
      hwmax u₁ (List.mem_toFinset.mpr (hsup_sub u₁ (SimpleGraph.Walk.getVert_mem_support c' 1)))
    have hne : ord u₁ ≠ ord w := fun h ↦ H.ne_of_adj hadj1 (hord_inj h).symm
    omega
  have hu2_lt : ord u₂ < ord w := by
    have hle : ord u₂ ≤ ord w :=
      hwmax u₂ (List.mem_toFinset.mpr (hsup_sub u₂ (SimpleGraph.Walk.getVert_mem_support c' (c'.length - 1))))
    have hne : ord u₂ ≠ ord w := fun h ↦ H.ne_of_adj hadj2 (hord_inj h).symm
    omega
  have hu1_ne_u2 : u₁ ≠ u₂ := by
    intro heq
    have h1 : u₁ = c'.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)
    have h2 : u₂ = c'.support[c'.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
      SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)
    have hnodup : c'.support.tail.Nodup := hc'.support_nodup
    have htail_len : c'.support.tail.length = c'.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have ht1 : c'.support.tail[0]'(by omega) = u₁ := by
      rw [List.getElem_tail]; exact h1.symm
    have ht2 : c'.support.tail[c'.length - 2]'(by omega) = u₂ := by
      rw [List.getElem_tail]
      have hidx : (c'.length - 2) + 1 = c'.length - 1 := by omega
      simpa only [hidx] using h2.symm
    have heq_t : c'.support.tail[0]'(by omega) = c'.support.tail[c'.length - 2]'(by omega) := by
      rw [ht1, ht2, heq]
    have hidx_eq : 0 = c'.length - 2 := (List.Nodup.getElem_inj_iff hnodup).mp heq_t
    omega
  have h1mem : u₁ ∈ Finset.univ.filter (fun u ↦ ord u < ord w ∧ H.Adj w u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1_lt, hadj1⟩
  have h2mem : u₂ ∈ Finset.univ.filter (fun u ↦ ord u < ord w ∧ H.Adj w u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2_lt, hadj2⟩
  exact hu1_ne_u2 (Finset.card_le_one.mp (hdeg w) u₁ h1mem u₂ h2mem)

/-- Preference lists for the `21`-vertex `fvs = 1` witness graph `fvs1Graph` with `K(G) = 3`. -/
def fvs1Lists (u : Fin 21) : List (Fin 21) :=
  match u.val with
  | 0  => [1, 3, 2, 6, 4, 7, 10, 13, 16, 19]
  | 1  => [2, 9, 0, 12]
  | 2  => [0, 15, 1, 18]
  | 3  => [4, 5, 0]
  | 4  => [3, 0]
  | 5  => [3]
  | 6  => [7, 8, 0]
  | 7  => [6, 0]
  | 8  => [6]
  | 9  => [10, 11, 1]
  | 10 => [9, 0]
  | 11 => [9]
  | 12 => [13, 14, 1]
  | 13 => [12, 0]
  | 14 => [12]
  | 15 => [16, 17, 2]
  | 16 => [15, 0]
  | 17 => [15]
  | 18 => [19, 20, 2]
  | 19 => [18, 0]
  | _  => [18]

/-- The `21`-vertex graph `fvs1Graph` with feedback vertex set `{0}` (`fvs = 1`) and `K = 3`. -/
def fvs1Graph : SimpleGraph (Fin 21) where
  Adj u v := v ∈ fvs1Lists u
  symm := by intro u v; revert u v; decide
  loopless := by intro u; revert u; decide

instance : DecidableRel fvs1Graph.Adj := fun u v ↦
  show Decidable (v ∈ fvs1Lists u) from inferInstance

/-- Deleting vertex `0` from `fvs1Graph` leaves a forest (every vertex in `{1..20}` has at most
one earlier neighbor in `{1..20}`). -/
lemma fvs1Graph_induce_isAcyclic :
    (fvs1Graph.induce {v : Fin 21 | v ∉ ({0} : Finset (Fin 21))}).IsAcyclic := by
  let H := fvs1Graph.induce {v : Fin 21 | v ∉ ({0} : Finset (Fin 21))}
  refine isAcyclic_of_oneDegenerate (H := H) (fun v ↦ v.1.val)
    (fun a b h ↦ Subtype.ext (Fin.ext h)) ?_
  intro v
  have hdec : ∀ w : Fin 21, w ≠ 0 →
      (Finset.univ.filter (fun u : Fin 21 ↦ u ≠ 0 ∧ u.val < w.val ∧ fvs1Graph.Adj w u)).card ≤ 1 := by
    decide
  have hv0 : v.1 ≠ 0 := by simpa using v.2
  have hcard_eq :
      (Finset.univ.filter (fun u : {x : Fin 21 | x ∉ ({0} : Finset (Fin 21))} ↦
        u.1.val < v.1.val ∧ H.Adj v u)).card =
      (Finset.univ.filter (fun u : Fin 21 ↦ u ≠ 0 ∧ u.val < v.1.val ∧ fvs1Graph.Adj v.1 u)).card := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨by simpa using u.2, hu.1, hu.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u, by simpa using hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.1, hu.2.2⟩, rfl⟩
  rw [hcard_eq]
  exact hdec v.1 hv0

/-- `fvs1Graph` is connected (every vertex is reachable from `0`). -/
lemma fvs1Graph_connected : fvs1Graph.Connected := by
  have hreach0 : ∀ v : Fin 21, fvs1Graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 1)
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 2)
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 3)
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 4)
    · exact (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 3 5))
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 6)
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 7)
    · exact (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 6)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 6 8))
    · exact (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 1 9))
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 10)
    · exact ((SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 1 9))).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 9 11))
    · exact (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 1 12))
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 13)
    · exact ((SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 1 12))).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 12 14))
    · exact (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 2 15))
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 16)
    · exact ((SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 2 15))).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 15 17))
    · exact (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 2 18))
    · exact SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 19)
    · exact ((SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 2 18))).trans
        (SimpleGraph.Adj.reachable (by decide : fvs1Graph.Adj 18 20))
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- Rank function for `fvs1Profile` (`1`-based index in `fvs1Lists u`, or `length + 1` for self). -/
def fvs1Rank (u v : Fin 21) : ℕ :=
  (fvs1Lists u).idxOf v + 1

/-- Strict preference profile on `fvs1Graph` admitting no `2`-stable matching. -/
def fvs1Profile : GraphProfile fvs1Graph :=
  GraphProfile.ofSurj fvs1Rank
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The `21`-vertex `fvs = 1` witness profile `fvs1Profile` admits no `2`-stable matching. -/
lemma fvs1Profile_no_two_stable (μ : Matching (Fin 21)) :
    ¬ IsKStable fvs1Graph fvs1Profile.rank 2 μ := by
  intro ⟨hacc, hnb⟩
  -- Helper: in any gadget `(a, b)` connected to `x`, matching `μ x = a` forces `μ 0 = b`.
  have hgad : ∀ (x a b : Fin 21),
      fvs1Graph.Adj a b → fvs1Rank a b = 1 → fvs1Rank a x = 3 →
      fvs1Rank b a = 1 → fvs1Rank b b = 3 →
      (∀ z, fvs1Graph.Adj b z → z = a ∨ z = 0) →
      μ.val x = a → μ.val 0 = b := by
    intro x a b hab hrab hrax hrba hrbb hbn hmx
    have hma : μ.val a = x := by rw [← hmx, μ.2 x]
    have hmb_ne_a : μ.val b ≠ a := by
      intro h
      have := congrArg μ.val h
      rw [μ.2 b, hma] at this
      -- Actually `b = x` is impossible because `hrab = 1 ≠ 3 = hrax` (or just check directly)
      rw [← this] at hrax
      omega
    rcases hacc b with hbself | hbadj
    · exfalso
      apply hnb a b
      refine ⟨hab, by rw [hma]; exact fun h ↦ by rw [h] at hrax; omega, ?_, ?_⟩
      · show fvs1Rank a b + 2 ≤ fvs1Rank a (μ.val a); rw [hma, hrab, hrax]
      · show fvs1Rank b a + 2 ≤ fvs1Rank b (μ.val b); rw [hbself, hrba, hrbb]
    · rcases hbn (μ.val b) hbadj with hba | hb0
      · exact absurd hba hmb_ne_a
      · rw [← hb0, μ.2 b]
  have h3  : μ.val 0 = 3  → μ.val 0 = 4  := hgad 0 3 4   (by decide) rfl rfl rfl rfl (by decide)
  have h6  : μ.val 0 = 6  → μ.val 0 = 7  := hgad 0 6 7   (by decide) rfl rfl rfl rfl (by decide)
  have h9  : μ.val 1 = 9  → μ.val 0 = 10 := hgad 1 9 10  (by decide) rfl rfl rfl rfl (by decide)
  have h12 : μ.val 1 = 12 → μ.val 0 = 13 := hgad 1 12 13 (by decide) rfl rfl rfl rfl (by decide)
  have h15 : μ.val 2 = 15 → μ.val 0 = 16 := hgad 2 15 16 (by decide) rfl rfl rfl rfl (by decide)
  have h18 : μ.val 2 = 18 → μ.val 0 = 19 := hgad 2 18 19 (by decide) rfl rfl rfl rfl (by decide)
  -- Helper: neighbors of `1` are `{2, 9, 0, 12}` and neighbors of `2` are `{0, 15, 1, 18}`.
  have h1opts : μ.val 1 = 1 ∨ μ.val 1 = 2 ∨ μ.val 1 = 9 ∨ μ.val 1 = 0 ∨ μ.val 1 = 12 := by
    rcases hacc 1 with h | h
    · left; exact h
    · right
      have h1n : ∀ z : Fin 21, fvs1Graph.Adj 1 z → z = 2 ∨ z = 9 ∨ z = 0 ∨ z = 12 := by decide
      exact h1n _ h
  have h2opts : μ.val 2 = 2 ∨ μ.val 2 = 0 ∨ μ.val 2 = 15 ∨ μ.val 2 = 1 ∨ μ.val 2 = 18 := by
    rcases hacc 2 with h | h
    · left; exact h
    · right
      have h2n : ∀ z : Fin 21, fvs1Graph.Adj 2 z → z = 0 ∨ z = 15 ∨ z = 1 ∨ z = 18 := by decide
      exact h2n _ h
  -- First rule out `μ.val 0 = 1` and `μ.val 0 = 2`.
  have hm0_ne_1 : μ.val 0 ≠ 1 := by
    intro hm0
    have hm1 : μ.val 1 = 0 := by rw [← hm0, μ.2 0]
    rcases h2opts with h2 | h2 | h2 | h2 | h2
    · apply hnb 1 2
      refine ⟨by decide, by rw [hm1]; decide, ?_, ?_⟩
      · show fvs1Rank 1 2 + 2 ≤ fvs1Rank 1 (μ.val 1); rw [hm1]; decide
      · show fvs1Rank 2 1 + 2 ≤ fvs1Rank 2 (μ.val 2); rw [h2]; decide
    · have : μ.val 0 = 2 := by rw [← h2, μ.2 2]
      rw [hm0] at this; exact absurd this (by decide)
    · have := h15 h2; rw [hm0] at this; exact absurd this (by decide)
    · have : μ.val 1 = 2 := by rw [← h2, μ.2 2]
      rw [hm1] at this; exact absurd this (by decide)
    · have := h18 h2; rw [hm0] at this; exact absurd this (by decide)
  have hm0_ne_2 : μ.val 0 ≠ 2 := by
    intro hm0
    have hm2 : μ.val 2 = 0 := by rw [← hm0, μ.2 0]
    rcases h1opts with h1 | h1 | h1 | h1 | h1
    · apply hnb 0 1
      refine ⟨by decide, by rw [hm0]; decide, ?_, ?_⟩
      · show fvs1Rank 0 1 + 2 ≤ fvs1Rank 0 (μ.val 0); rw [hm0]; decide
      · show fvs1Rank 1 0 + 2 ≤ fvs1Rank 1 (μ.val 1); rw [h1]; decide
    · have : μ.val 2 = 1 := by rw [← h1, μ.2 1]
      rw [hm2] at this; exact absurd this (by decide)
    · have := h9 h1; rw [hm0] at this; exact absurd this (by decide)
    · have : μ.val 0 = 1 := by rw [← h1, μ.2 1]
      rw [hm0] at this; exact absurd this (by decide)
    · have := h12 h1; rw [hm0] at this; exact absurd this (by decide)
  -- Rule out `μ.val 0 = 3` and `μ.val 0 = 6`.
  have hm0_ne_3 : μ.val 0 ≠ 3 := fun h ↦ by have := h3 h; rw [h] at this; exact absurd this (by decide)
  have hm0_ne_6 : μ.val 0 ≠ 6 := fun h ↦ by have := h6 h; rw [h] at this; exact absurd this (by decide)
  -- Therefore `fvs1Rank 0 (μ.val 0) ≥ 5`.
  have hm0_ge5 : 5 ≤ fvs1Rank 0 (μ.val 0) := by
    have h0ge : ∀ z : Fin 21, z ≠ 1 → z ≠ 2 → z ≠ 3 → z ≠ 6 → 5 ≤ fvs1Rank 0 z := by decide
    exact h0ge (μ.val 0) hm0_ne_1 hm0_ne_2 hm0_ne_3 hm0_ne_6
  -- Because `fvs1Rank 0 2 = 3`, edge `(0, 2)` forces `μ.val 2 = 15`, hence `μ.val 0 = 16`.
  have hm2_15 : μ.val 2 = 15 := by
    rcases h2opts with h2 | h2 | h2 | h2 | h2
    · exfalso; apply hnb 0 2
      refine ⟨by decide, hm0_ne_2, ?_, ?_⟩
      · show fvs1Rank 0 2 + 2 ≤ fvs1Rank 0 (μ.val 0); change 3 + 2 ≤ _; omega
      · show fvs1Rank 2 0 + 2 ≤ fvs1Rank 2 (μ.val 2); rw [h2]; decide
    · exfalso; exact hm0_ne_2 (by rw [← h2, μ.2 2])
    · exact h2
    · exfalso; apply hnb 0 2
      refine ⟨by decide, hm0_ne_2, ?_, ?_⟩
      · show fvs1Rank 0 2 + 2 ≤ fvs1Rank 0 (μ.val 0); change 3 + 2 ≤ _; omega
      · show fvs1Rank 2 0 + 2 ≤ fvs1Rank 2 (μ.val 2); rw [h2]; decide
    · exfalso; apply hnb 0 2
      refine ⟨by decide, hm0_ne_2, ?_, ?_⟩
      · show fvs1Rank 0 2 + 2 ≤ fvs1Rank 0 (μ.val 0); change 3 + 2 ≤ _; omega
      · show fvs1Rank 2 0 + 2 ≤ fvs1Rank 2 (μ.val 2); rw [h2]; decide
  have hm0_16 : μ.val 0 = 16 := h15 hm2_15
  -- Now every option for `μ.val 1` yields a contradiction.
  rcases h1opts with h1 | h1 | h1 | h1 | h1
  · apply hnb 0 1
    refine ⟨by decide, hm0_ne_1, ?_, ?_⟩
    · show fvs1Rank 0 1 + 2 ≤ fvs1Rank 0 (μ.val 0); rw [hm0_16]; decide
    · show fvs1Rank 1 0 + 2 ≤ fvs1Rank 1 (μ.val 1); rw [h1]; decide
  · have : μ.val 2 = 1 := by rw [← h1, μ.2 1]
    rw [hm2_15] at this; exact absurd this (by decide)
  · have := h9 h1; rw [hm0_16] at this; exact absurd this (by decide)
  · have : μ.val 0 = 1 := by rw [← h1, μ.2 1]
    rw [hm0_16] at this; exact absurd this (by decide)
  · have := h12 h1; rw [hm0_16] at this; exact absurd this (by decide)

/-- **Theorem 53d (exact `fvs = 1` maximum threshold = 3).** There exists a connected `21`-vertex
graph `G` with a singleton feedback vertex set (`fvs(G) = 1`) satisfying `graphThreshold G = 3`.
Combined with Theorem 53c (`fvs(G) ≤ 1 ⇒ K(G) ≤ 3`), this gives `max { K(G) : fvs(G) ≤ 1 } = 3`. -/
theorem exists_feedbackVertexSet_one_graphThreshold_eq_three :
    ∃ (G : SimpleGraph (Fin 21)) (_ : DecidableRel G.Adj) (S : Finset (Fin 21)),
      G.Connected ∧
      S.card = 1 ∧
      (G.induce {v : Fin 21 | v ∉ S}).IsAcyclic ∧
      graphThreshold G = 3 := by
  refine ⟨fvs1Graph, inferInstance, {0}, fvs1Graph_connected, by decide,
    fvs1Graph_induce_isAcyclic, ?_⟩
  apply le_antisymm
  · exact graphThreshold_le_three_of_feedbackVertexSet_le_one {0} (by decide)
      fvs1Graph_induce_isAcyclic
  · refine le_graphThreshold fun j _ hj ↦ ?_
    by_contra hlt
    have hj2 : j ≤ 2 := by omega
    obtain ⟨μ, hμ⟩ := hj fvs1Profile
    exact fvs1Profile_no_two_stable μ (hμ.mono hj2)

/-! ### Part 5: Linear lower bound `(3 * t - 1) / 4 ≤ K(G)` for general feedback vertex set `t ≥ 3` -/

/-- **Theorem 53e (linear `fvs` lower bound).** For every `t ≥ 3`, there exists a finite simple
graph `G` admitting a feedback vertex set `S` of exact size `t` (with no maximum-degree cap on `G`)
such that `(3 * t - 1) / 4 ≤ graphThreshold G`. -/
theorem exists_feedbackVertexSet_graphThreshold_ge {t : ℕ} (ht : 3 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (S : Finset V),
      S.card = t ∧
      (G.induce {v : V | v ∉ S}).IsAcyclic ∧
      (3 * t - 1) / 4 ≤ graphThreshold G := by
  classical
  let G := completeSplit (t + 1) (t - 2)
  let zeroCl : Fin (t + 1) := ⟨0, by omega⟩
  let S : Finset (Fin (t + 1) ⊕ Fin (t - 2)) :=
    (Finset.univ.erase zeroCl).image Sum.inl
  have hScard : S.card = t := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hacyc : (G.induce {v : Fin (t + 1) ⊕ Fin (t - 2) | v ∉ S}).IsAcyclic := by
    let H := G.induce {v : Fin (t + 1) ⊕ Fin (t - 2) | v ∉ S}
    let ord : {v : Fin (t + 1) ⊕ Fin (t - 2) | v ∉ S} → ℕ := fun x ↦
      match x.1 with
      | .inl _ => 0
      | .inr j => j.val + 1
    have hnotS_inl : ∀ (i : Fin (t + 1)), Sum.inl i ∉ S → i = zeroCl := by
      intro i hi
      by_contra hne
      exact hi (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩)
    have hord_inj : Function.Injective ord := by
      intro a b hab
      rcases ha : a.1 with i₁ | j₁ <;> rcases hb : b.1 with i₂ | j₂
      · have h1 : i₁ = zeroCl := hnotS_inl i₁ (ha ▸ a.2)
        have h2 : i₂ = zeroCl := hnotS_inl i₂ (hb ▸ b.2)
        exact Subtype.ext (by rw [ha, hb, h1, h2])
      · simp [ord, ha, hb] at hab
      · simp [ord, ha, hb] at hab
      · simp only [ord, ha, hb] at hab
        exact Subtype.ext (by rw [ha, hb]; exact congrArg Sum.inr (Fin.ext (by omega)))
    refine isAcyclic_of_oneDegenerate (H := H) ord hord_inj ?_
    intro v
    rw [Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    rcases hv : v.1 with iv | jv
    · simp [ord, hv] at hu₁
    · rcases hu1v : u₁.1 with i₁ | j₁
      · rcases hu2v : u₂.1 with i₂ | j₂
        · have h1 : i₁ = zeroCl := hnotS_inl i₁ (hu1v ▸ u₁.2)
          have h2 : i₂ = zeroCl := hnotS_inl i₂ (hu2v ▸ u₂.2)
          exact Subtype.ext (by rw [hu1v, hu2v, h1, h2])
        · exfalso
          have hadj : G.Adj v.1 u₂.1 := hu₂.2
          rw [hv, hu2v] at hadj
          exact hadj.2.elim (fun h ↦ by simp at h) (fun h ↦ by simp at h)
      · exfalso
        have hadj : G.Adj v.1 u₁.1 := hu₁.2
        rw [hv, hu1v] at hadj
        exact hadj.2.elim (fun h ↦ by simp at h) (fun h ↦ by simp at h)
  have hge : (3 * t - 1) / 4 ≤ graphThreshold G := by
    have h1 := graphThreshold_completeSplit_ge_of_clique (t := t + 1) (m := t - 2)
      (by omega) (by omega)
    have h2 : (3 * (t + 1) - 4) / 4 = (3 * t - 1) / 4 := by omega
    rwa [h2] at h1
  exact ⟨Fin (t + 1) ⊕ Fin (t - 2), inferInstance, inferInstance, G, inferInstance, S,
    hScard, hacyc, hge⟩
end FeedbackVertexSet

end Roommates
