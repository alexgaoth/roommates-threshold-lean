import RoommatesGraph.Obstruction
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimality of `Tight.G k` among party-and-pads obstructions

Any graph of maximum degree at most `2 * k` (`k ≥ 1`) admitting a preference profile satisfying
the hypotheses of the obstruction lemma (`not_isKStable_of_party`) has at least `6 * k - 3`
vertices. Thus `Tight.G k` (`6 * k - 3` vertices) has the smallest possible vertex count among
all such obstructions.
-/

namespace Roommates

/-- **Vertex-order lower bound for Lemma O.** If a graph of maximum degree at most `2 * k`
(`k ≥ 1`) admits a preference profile satisfying the hypotheses of `not_isKStable_of_party`,
then it has at least `6 * k - 3` vertices. -/
theorem card_ge_of_party_obstruction {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : ℕ) (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (b : Fin 3 → α) (hb : Function.Injective b) (pad : α → Prop) (mate : α → α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) (b (r + 2)))
    (hb2 : ∀ r, p.rank (b r) (b (r + 2)) + k ≤ p.rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x →
      pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ p.rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < p.rank x x)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → p.rank x y ≤ k → pad y ∧ k < p.rank y x) :
    6 * k - 3 ≤ Fintype.card α := by
  classical
  let P : Finset α := Finset.univ.image b
  let M : Finset α := Finset.univ.filter pad
  have hPcard : P.card = 3 := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
  have hPM_disj : Disjoint P M := by
    rw [Finset.disjoint_left]
    intro x hxP hxM
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hxP
    exact hpb (b r) r (Finset.mem_filter.1 hxM).2 rfl
  -- Step 1: every party agent has at least `2 * k - 2` pad neighbours.
  have hP_pad : ∀ r : Fin 3, 2 * k - 2 ≤ (G.neighborFinset (b r) ∩ M).card := by
    intro r
    have hdeg_ge : 2 * k ≤ G.degree (b r) := by
      have h1 := p.rank_pos (b r) (b (r + 1)) (hbb r)
      have h2 := hb1 r
      have h3 := hb2 r
      have h4 := p.rank_self (b r)
      omega
    have hsub : G.neighborFinset (b r) ⊆
        ({b (r + 1), b (r + 2)} : Finset α) ∪ (G.neighborFinset (b r) ∩ M) := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rcases hbn r y hy with ⟨s, rfl⟩ | hpy
      · apply Finset.mem_union_left
        have hsr : s ≠ r := fun h ↦ G.ne_of_adj hy (by rw [h])
        have hfin : s = r + 1 ∨ s = r + 2 := by
          have hdec : ∀ r s : Fin 3, s ≠ r → s = r + 1 ∨ s = r + 2 := by decide
          exact hdec r s hsr
        rcases hfin with rfl | rfl <;> simp
      · exact Finset.mem_union_right _
          (Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hy,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hpy⟩⟩)
    have hcard : G.degree (b r) ≤ 2 + (G.neighborFinset (b r) ∩ M).card := by
      calc G.degree (b r) = (G.neighborFinset (b r)).card :=
            (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
        _ ≤ ({b (r + 1), b (r + 2)} ∪ (G.neighborFinset (b r) ∩ M)).card :=
            Finset.card_le_card hsub
        _ ≤ ({b (r + 1), b (r + 2)} : Finset α).card + (G.neighborFinset (b r) ∩ M).card :=
            Finset.card_union_le _ _
        _ ≤ 2 + (G.neighborFinset (b r) ∩ M).card :=
            Nat.add_le_add_right Finset.card_le_two _
    omega
  -- Step 2: double-counting edges between `P` and `M`.
  have hPM_sum :
      ∑ x ∈ P, (G.neighborFinset x ∩ M).card = ∑ y ∈ M, (G.neighborFinset y ∩ P).card := by
    have hL : ∑ x ∈ P, (G.neighborFinset x ∩ M).card =
        ((P ×ˢ M).filter fun e ↦ G.Adj e.1 e.2).card := by
      have hbi : ((P ×ˢ M).filter fun e ↦ G.Adj e.1 e.2) =
          P.biUnion fun x ↦ (G.neighborFinset x ∩ M).image fun y ↦ (x, y) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hx, hy⟩, hadj⟩
          exact ⟨x, hx, y, ⟨hadj, hy⟩, rfl⟩
        · rintro ⟨x', hx', y', ⟨hadj, hy'⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨hx', hy'⟩, hadj⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      · intro x1 _ x2 _ hne
        refine Finset.disjoint_left.2 fun e he1 he2 ↦ ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.1 he2
        exact hne (Prod.mk.inj h2).1.symm
    have hR : ∑ y ∈ M, (G.neighborFinset y ∩ P).card =
        ((M ×ˢ P).filter fun e ↦ G.Adj e.1 e.2).card := by
      have hbi : ((M ×ˢ P).filter fun e ↦ G.Adj e.1 e.2) =
          M.biUnion fun y ↦ (G.neighborFinset y ∩ P).image fun x ↦ (y, x) := by
        ext ⟨y, x⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hy, hx⟩, hadj⟩
          exact ⟨y, hy, x, ⟨hadj, hx⟩, rfl⟩
        · rintro ⟨y', hy', x', ⟨hadj, hx'⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨hy', hx'⟩, hadj⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      · intro y1 _ y2 _ hne
        refine Finset.disjoint_left.2 fun e he1 he2 ↦ ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.1 he2
        exact hne (Prod.mk.inj h2).1.symm
    rw [hL, hR]
    refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩
    · intro e1 _ e2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨(e.2, e.1), ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩, rfl⟩
  have hPM_ge : 6 * k - 6 ≤ ∑ y ∈ M, (G.neighborFinset y ∩ P).card := by
    rw [← hPM_sum, Finset.sum_image (fun _ _ _ _ h ↦ hb h)]
    have hsum : ∑ r : Fin 3, (2 * k - 2) ≤ ∑ r : Fin 3, (G.neighborFinset (b r) ∩ M).card :=
      Finset.sum_le_sum fun r _ ↦ hP_pad r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  -- Step 3: for each pad `x ∈ M`, define its non-mate top-`k` out-neighbours and in-neighbours.
  let Sout : α → Finset α := fun x ↦
    (G.neighborFinset x).filter fun y ↦ y ≠ mate x ∧ p.rank x y ≤ k
  let Sin : α → Finset α := fun x ↦
    (G.neighborFinset x ∩ M).filter fun y ↦ x ≠ mate y ∧ p.rank y x ≤ k
  have hSout_card : ∀ x ∈ M, k - 1 ≤ (Sout x).card := by
    intro x hx
    have hpx : pad x := (Finset.mem_filter.1 hx).2
    have hdeg_ge : k ≤ G.degree x := by
      have h1 := hself x hpx
      have h2 := p.rank_self x
      omega
    have hsub : Finset.range (k - 1) ⊆ (Sout x).image (fun y ↦ p.rank x y - 2) := by
      intro r hr
      rw [Finset.mem_range] at hr
      obtain ⟨y, hadj, hyr⟩ := p.exists_rank_eq x (r := r + 2) (by omega) (by omega)
      refine Finset.mem_image.2 ⟨y, ?_, by omega⟩
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨hadj, fun hmate ↦ ?_, by omega⟩
      have h1 := (hm x hpx).2.2.2
      rw [hmate] at hyr
      omega
    calc k - 1 = (Finset.range (k - 1)).card := (Finset.card_range _).symm
      _ ≤ ((Sout x).image (fun y ↦ p.rank x y - 2)).card := Finset.card_le_card hsub
      _ ≤ (Sout x).card := Finset.card_image_le
  -- Double-counting `Sout` and `Sin` on `M`.
  have hSin_eq_Sout : ∑ x ∈ M, (Sin x).card = ∑ x ∈ M, (Sout x).card := by
    have hL : ∑ x ∈ M, (Sin x).card =
        ((M ×ˢ M).filter fun e ↦ G.Adj e.1 e.2 ∧ e.1 ≠ mate e.2 ∧ p.rank e.2 e.1 ≤ k).card := by
      have hbi : ((M ×ˢ M).filter fun e ↦ G.Adj e.1 e.2 ∧ e.1 ≠ mate e.2 ∧ p.rank e.2 e.1 ≤ k) =
          M.biUnion fun x ↦ (Sin x).image fun y ↦ (x, y) := by
        ext ⟨x, y⟩
        simp only [Sin, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hx, hy⟩, hadj, hne, hrk⟩
          exact ⟨x, hx, y, ⟨⟨hadj, hy⟩, hne, hrk⟩, rfl⟩
        · rintro ⟨x', hx', y', ⟨⟨hadj, hy'⟩, hne, hrk⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨hx', hy'⟩, hadj, hne, hrk⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      · intro x1 _ x2 _ hne
        refine Finset.disjoint_left.2 fun e he1 he2 ↦ ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.1 he2
        exact hne (Prod.mk.inj h2).1.symm
    have hR : ∑ x ∈ M, (Sout x).card =
        ((M ×ˢ M).filter fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ mate e.1 ∧ p.rank e.1 e.2 ≤ k).card := by
      have hbi : ((M ×ˢ M).filter fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ mate e.1 ∧ p.rank e.1 e.2 ≤ k) =
          M.biUnion fun x ↦ (Sout x).image fun y ↦ (x, y) := by
        ext ⟨x, y⟩
        simp only [Sout, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hx, _⟩, hadj, hne, hrk⟩
          exact ⟨x, hx, y, ⟨hadj, hne, hrk⟩, rfl⟩
        · rintro ⟨x', hx', y', ⟨hadj, hne, hrk⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hpx' : pad x' := (Finset.mem_filter.1 hx').2
          exact ⟨⟨hx', Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (hlow x' y' hpx' hadj hne hrk).1⟩⟩, hadj, hne, hrk⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      · intro x1 _ x2 _ hne
        refine Finset.disjoint_left.2 fun e he1 he2 ↦ ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.1 he2
        exact hne (Prod.mk.inj h2).1.symm
    rw [hL, hR]
    refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨⟨he.1.2, he.1.1⟩, he.2.1.symm, he.2.2.1, he.2.2.2⟩
    · intro e1 _ e2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨(e.2, e.1), ⟨⟨he.1.2, he.1.1⟩, he.2.1.symm, he.2.2.1, he.2.2.2⟩, rfl⟩
  -- Step 4: for each `x ∈ M`, the four subsets of `G.neighborFinset x` are pairwise disjoint.
  have hpad_bound : ∀ x ∈ M,
      (G.neighborFinset x ∩ P).card + 1 + (Sout x).card + (Sin x).card ≤ 2 * k := by
    intro x hx
    have hpx : pad x := (Finset.mem_filter.1 hx).2
    obtain ⟨hpm, hmm, hadjm, -⟩ := hm x hpx
    let S1 := G.neighborFinset x ∩ P
    let S2 : Finset α := {mate x}
    let S3 := Sout x
    let S4 := Sin x
    have hS1_sub : S1 ⊆ G.neighborFinset x := Finset.inter_subset_left
    have hS2_sub : S2 ⊆ G.neighborFinset x := by
      intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 hadjm
    have hS3_sub : S3 ⊆ G.neighborFinset x := Finset.filter_subset _ _
    have hS4_sub : S4 ⊆ G.neighborFinset x :=
      (Finset.filter_subset _ _).trans Finset.inter_subset_left
    have hS2_M : ∀ y ∈ S2, y ∈ M := fun y hy ↦ by
      rw [Finset.mem_singleton] at hy
      subst hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpm⟩
    have hS3_M : ∀ y ∈ S3, y ∈ M := fun y hy ↦ by
      obtain ⟨hadj, hne, hrk⟩ := Finset.mem_filter.1 hy
      rw [SimpleGraph.mem_neighborFinset] at hadj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hlow x y hpx hadj hne hrk).1⟩
    have hS4_M : ∀ y ∈ S4, y ∈ M := fun y hy ↦
      (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).2
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.2 fun y hy1 hy2 ↦
      Finset.disjoint_left.1 hPM_disj (Finset.mem_inter.1 hy1).2 (hS2_M y hy2)
    have hd13 : Disjoint S1 S3 := Finset.disjoint_left.2 fun y hy1 hy3 ↦
      Finset.disjoint_left.1 hPM_disj (Finset.mem_inter.1 hy1).2 (hS3_M y hy3)
    have hd14 : Disjoint S1 S4 := Finset.disjoint_left.2 fun y hy1 hy4 ↦
      Finset.disjoint_left.1 hPM_disj (Finset.mem_inter.1 hy1).2 (hS4_M y hy4)
    have hd23 : Disjoint S2 S3 := Finset.disjoint_left.2 fun y hy2 hy3 ↦ by
      rw [Finset.mem_singleton] at hy2
      exact (Finset.mem_filter.1 hy3).2.1 hy2
    have hd24 : Disjoint S2 S4 := Finset.disjoint_left.2 fun y hy2 hy4 ↦ by
      rw [Finset.mem_singleton] at hy2
      subst hy2
      exact (Finset.mem_filter.1 hy4).2.1 hmm.symm
    have hd34 : Disjoint S3 S4 := Finset.disjoint_left.2 fun y hy3 hy4 ↦ by
      obtain ⟨hadj, hne, hrk⟩ := Finset.mem_filter.1 hy3
      rw [SimpleGraph.mem_neighborFinset] at hadj
      have hgt := (hlow x y hpx hadj hne hrk).2
      have hle := (Finset.mem_filter.1 hy4).2.2
      omega
    have hU : S1 ∪ S2 ∪ S3 ∪ S4 ⊆ G.neighborFinset x :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub) hS4_sub
    have hcard_U : (S1 ∪ S2 ∪ S3 ∪ S4).card = S1.card + S2.card + S3.card + S4.card := by
      rw [Finset.card_union_of_disjoint
            (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hd14, hd24⟩, hd34⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd13, hd23⟩),
          Finset.card_union_of_disjoint hd12]
    have hle : (S1 ∪ S2 ∪ S3 ∪ S4).card ≤ G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hU
    have hS2c : S2.card = 1 := Finset.card_singleton _
    have hdx := hdeg x
    change S1.card + 1 + S3.card + S4.card ≤ 2 * k
    omega
  -- Step 5: sum over `x ∈ M`.
  have hsum_le :
      ∑ x ∈ M, ((G.neighborFinset x ∩ P).card + 1 + (Sout x).card + (Sin x).card) ≤
        ∑ _x ∈ M, (2 * k) :=
    Finset.sum_le_sum fun x hx ↦ hpad_bound x hx
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
  have hSout_sum : M.card * (k - 1) ≤ ∑ x ∈ M, (Sout x).card := by
    calc M.card * (k - 1) = ∑ _x ∈ M, (k - 1) := by simp [Finset.sum_const]
      _ ≤ ∑ x ∈ M, (Sout x).card := Finset.sum_le_sum fun x hx ↦ hSout_card x hx
  have hM_ge : 6 * k - 6 ≤ M.card := by
    rw [hSin_eq_Sout] at hsum_le
    have h1 : (6 * k - 6) + M.card + 2 * (M.card * (k - 1)) ≤ M.card * (2 * k) := by omega
    have h2 : M.card + 2 * (M.card * (k - 1)) + M.card = M.card * (2 * k) := by
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        calc M.card + 2 * (M.card * k') + M.card
            = M.card * (2 * k') + M.card * 2 := by
              rw [Nat.mul_comm 2 (M.card * k'), Nat.mul_assoc, Nat.mul_comm k' 2]
              omega
          _ = M.card * (2 * k' + 2) := (Nat.mul_add M.card (2 * k') 2).symm
          _ = M.card * (2 * (k' + 1)) := by congr 1
    omega
  calc 6 * k - 3 = 3 + (6 * k - 6) := by omega
    _ ≤ P.card + M.card := by omega
    _ = (P ∪ M).card := (Finset.card_union_of_disjoint hPM_disj).symm
    _ ≤ Fintype.card α := Finset.card_le_univ _

end Roommates
