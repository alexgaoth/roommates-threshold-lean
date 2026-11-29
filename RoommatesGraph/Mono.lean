import RoommatesGraph.Defs

/-!
# Monotonicity

If each profile on `H` has a `k`-stable matching and `G` is a subgraph of `H` on the same agents,
then each profile on `G` has a `k`-stable matching. Proof: extend a profile on `G` to `H` with
the new neighbours of each agent at the bottom of its list; in a `k`-stable matching of the
extension, delete the pairs that are not edges of `G`.
-/

namespace Roommates

section Mono

variable {α : Type*} [Fintype α] {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The neighbours of `i` in `H` that are not neighbours of `i` in `G`. -/
private def newNbrs (G H : SimpleGraph α) [DecidableRel G.Adj] [DecidableRel H.Adj] (i : α) :
    Finset α :=
  (H.neighborFinset i).filter fun j ↦ ¬ G.Adj i j

private theorem mem_newNbrs {i j : α} : j ∈ newNbrs G H i ↔ H.Adj i j ∧ ¬ G.Adj i j := by
  simp [newNbrs]

private theorem degree_add_card_newNbrs (hGH : G ≤ H) (i : α) :
    G.degree i + (newNbrs G H i).card = H.degree i := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := H.neighborFinset i)
    (fun j ↦ G.Adj i j)
  have h2 : (H.neighborFinset i).filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
    ext j
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hGH h, h⟩⟩
  rw [h2, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h
  exact h

/-- The ranks of the extension of `p` to `H`: the neighbours in `G` keep their ranks, the new
neighbours follow in a fixed order, and being single is last. -/
private noncomputable def extRank (H : SimpleGraph α) [DecidableRel H.Adj] (p : GraphProfile G)
    (i j : α) : ℕ :=
  if G.Adj i j then p.rank i j
  else if hj : H.Adj i j ∧ ¬ G.Adj i j then
    G.degree i + ((newNbrs G H i).equivFin ⟨j, mem_newNbrs.2 hj⟩).val + 1
  else H.degree i + 1

private theorem extRank_of_adj (H : SimpleGraph α) [DecidableRel H.Adj] (p : GraphProfile G)
    {i j : α} (h : G.Adj i j) : extRank H p i j = p.rank i j :=
  if_pos h

private theorem le_extRank_of_not_adj (hGH : G ≤ H) (p : GraphProfile G) {i j : α}
    (h : ¬ G.Adj i j) : G.degree i + 1 ≤ extRank H p i j := by
  have hc := degree_add_card_newNbrs hGH i
  unfold extRank
  rw [if_neg h]
  split_ifs with h2
  · omega
  · omega

/-- The extension of a profile on `G` to a profile on `H ≥ G`. -/
private noncomputable def extProfile (H : SimpleGraph α) [DecidableRel H.Adj] (hGH : G ≤ H)
    (p : GraphProfile G) : GraphProfile H where
  rank := extRank H p
  rank_pos i j _ := by
    unfold extRank
    split_ifs with h1 h2
    · exact p.rank_pos i j h1
    · omega
    · omega
  rank_le i j hH := by
    have hc := degree_add_card_newNbrs hGH i
    unfold extRank
    split_ifs with h1 h2
    · have := p.rank_le i j h1
      omega
    · have := ((newNbrs G H i).equivFin ⟨j, mem_newNbrs.2 h2⟩).isLt
      omega
    · exact absurd ⟨hH, h1⟩ h2
  rank_inj i j j' hj hj' heq := by
    unfold extRank at heq
    by_cases h1 : G.Adj i j <;> by_cases h1' : G.Adj i j'
    · rw [if_pos h1, if_pos h1'] at heq
      exact p.rank_inj i j j' h1 h1' heq
    · have h2' : H.Adj i j' ∧ ¬ G.Adj i j' := ⟨hj', h1'⟩
      rw [if_pos h1, if_neg h1', dif_pos h2'] at heq
      have := p.rank_le i j h1
      omega
    · have h2 : H.Adj i j ∧ ¬ G.Adj i j := ⟨hj, h1⟩
      rw [if_neg h1, if_pos h1', dif_pos h2] at heq
      have := p.rank_le i j' h1'
      omega
    · have h2 : H.Adj i j ∧ ¬ G.Adj i j := ⟨hj, h1⟩
      have h2' : H.Adj i j' ∧ ¬ G.Adj i j' := ⟨hj', h1'⟩
      rw [if_neg h1, if_neg h1', dif_pos h2, dif_pos h2'] at heq
      have h3 : (newNbrs G H i).equivFin ⟨j, mem_newNbrs.2 h2⟩ =
          (newNbrs G H i).equivFin ⟨j', mem_newNbrs.2 h2'⟩ :=
        Fin.ext (by omega)
      exact congrArg Subtype.val ((newNbrs G H i).equivFin.injective h3)
  rank_self i := by
    have h1 : ¬ G.Adj i i := G.irrefl
    have h2 : ¬ (H.Adj i i ∧ ¬ G.Adj i i) := fun h ↦ H.irrefl h.1
    unfold extRank
    rw [if_neg h1, dif_neg h2]

end Mono

/-- **Monotonicity under subgraphs.** -/
theorem GraphBound.mono {α : Type*} [Fintype α] {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hGH : G ≤ H) {k : ℕ} (h : GraphBound H k) : GraphBound G k := by
  intro p
  obtain ⟨μ, hacc, hstab⟩ := h (extProfile H hGH p)
  have hinvμ : ∀ i, μ.val (μ.val i) = i := μ.property
  obtain ⟨m', hm'⟩ : ∃ m' : α → α, ∀ i, m' i = if G.Adj i (μ.val i) then μ.val i else i :=
    ⟨_, fun _ ↦ rfl⟩
  have hm'_pos : ∀ i, G.Adj i (μ.val i) → m' i = μ.val i := fun i hi ↦ by rw [hm', if_pos hi]
  have hm'_neg : ∀ i, ¬ G.Adj i (μ.val i) → m' i = i := fun i hi ↦ by rw [hm', if_neg hi]
  have hinv : Function.Involutive m' := by
    intro i
    by_cases hi : G.Adj i (μ.val i)
    · have hi' : G.Adj (μ.val i) (μ.val (μ.val i)) := by
        rw [hinvμ]
        exact hi.symm
      rw [hm'_pos i hi, hm'_pos _ hi', hinvμ]
    · rw [hm'_neg i hi, hm'_neg i hi]
  refine ⟨⟨hinv.toPerm m', hinv⟩, ?_, ?_⟩
  · intro i
    change m' i = i ∨ G.Adj i (m' i)
    by_cases hi : G.Adj i (μ.val i)
    · right
      rw [hm'_pos i hi]
      exact hi
    · left
      exact hm'_neg i hi
  · rintro i j ⟨hadj, hne, hri, hrj⟩
    change m' i ≠ j at hne
    change p.rank i j + k ≤ p.rank i (m' i) at hri
    change p.rank j i + k ≤ p.rank j (m' j) at hrj
    have key : ∀ a, p.rank a (m' a) ≤ extRank H p a (μ.val a) := by
      intro a
      by_cases ha : G.Adj a (μ.val a)
      · rw [hm'_pos a ha, extRank_of_adj H p ha]
      · rw [hm'_neg a ha, p.rank_self]
        exact le_extRank_of_not_adj hGH p ha
    refine hstab i j ⟨hGH hadj, ?_, ?_, ?_⟩
    · intro hmi
      apply hne
      have hi : G.Adj i (μ.val i) := by
        rw [hmi]
        exact hadj
      rw [hm'_pos i hi, hmi]
    · change extRank H p i j + k ≤ extRank H p i (μ.val i)
      rw [extRank_of_adj H p hadj]
      exact hri.trans (key i)
    · change extRank H p j i + k ≤ extRank H p j (μ.val j)
      rw [extRank_of_adj H p hadj.symm]
      exact hrj.trans (key j)

/-- **General subgraph monotonicity (edge and vertex deletion):** if `f : α → β` is an injective
graph homomorphism from `G` into `H`, then `GraphBound H k` implies `GraphBound G k`. -/
theorem GraphBound.of_injective {α β : Type*} [Fintype α] [Fintype β] {G : SimpleGraph α}
    {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : α → β) (hf_inj : Function.Injective f) (hf_adj : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {k : ℕ} (h : GraphBound H k) : GraphBound G k := by
  classical
  -- Image copy of `G` inside `β`, with isolated vertices outside `Set.range f`.
  let G' : SimpleGraph β :=
    { Adj := fun x y ↦ ∃ a b : α, f a = x ∧ f b = y ∧ G.Adj a b
      symm := by
        rintro x y ⟨a, b, rfl, rfl, hab⟩
        exact ⟨b, a, rfl, rfl, hab.symm⟩
      loopless := by
        rintro x ⟨a, b, ha, hb, hab⟩
        have hEq : a = b := hf_inj (ha.trans hb.symm)
        exact G.loopless a (hEq ▸ hab) }
  have hG'H : G' ≤ H := by
    rintro x y ⟨a, b, rfl, rfl, hab⟩
    exact hf_adj a b hab
  have hG' : GraphBound G' k := h.mono hG'H
  have hG'_adj : ∀ a b, G'.Adj (f a) (f b) ↔ G.Adj a b := fun a b ↦
    ⟨fun ⟨a', b', ha', hb', hab⟩ ↦ by
      have ha : a' = a := hf_inj ha'
      have hb : b' = b := hf_inj hb'
      exact ha ▸ hb ▸ hab,
     fun hab ↦ ⟨a, b, rfl, rfl, hab⟩⟩
  have hG'_deg : ∀ a, G'.degree (f a) = G.degree a := fun a ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun b _ ↦ f b) ?_ ?_ ?_
    · intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb ⊢
      exact (hG'_adj a b).2 hb
    · intro b₁ _ b₂ _ hEq
      exact hf_inj hEq
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rcases hy with ⟨a', b', ha', rfl, hab⟩
      have ha : a' = a := hf_inj ha'
      exact ⟨b', (SimpleGraph.mem_neighborFinset _ _ _).2 (ha ▸ hab), rfl⟩
  intro p
  let r : β → β → ℕ := fun x y ↦
    if hx : ∃ a, f a = x then
      if hy : ∃ b, f b = y then
        if G.Adj hx.choose hy.choose then p.rank hx.choose hy.choose
        else G'.degree x + 1
      else G'.degree x + 1
    else G'.degree x + 1
  have hr_adj : ∀ a b, G.Adj a b → r (f a) (f b) = p.rank a b := fun a b hab ↦ by
    have hx : ∃ a', f a' = f a := ⟨a, rfl⟩
    have hy : ∃ b', f b' = f b := ⟨b, rfl⟩
    have hcx : hx.choose = a := hf_inj hx.choose_spec
    have hcy : hy.choose = b := hf_inj hy.choose_spec
    simp only [r, dif_pos hx, dif_pos hy, hcx, hcy, if_pos hab]
  have hr_self : ∀ x, r x x = G'.degree x + 1 := fun x ↦ by
    unfold r
    by_cases hx : ∃ a, f a = x
    · rw [dif_pos hx, dif_pos hx, if_neg (G.irrefl)]
    · rw [dif_neg hx]
  let q : GraphProfile G' :=
    { rank := r
      rank_pos := fun x y hxy ↦ by
        rcases hxy with ⟨a, b, rfl, rfl, hab⟩
        rw [hr_adj a b hab]
        exact p.rank_pos a b hab
      rank_le := fun x y hxy ↦ by
        rcases hxy with ⟨a, b, rfl, rfl, hab⟩
        rw [hr_adj a b hab, hG'_deg a]
        exact p.rank_le a b hab
      rank_inj := fun x y y' hxy hxy' hEq ↦ by
        rcases hxy with ⟨a, b, rfl, rfl, hab⟩
        rcases hxy' with ⟨a', b', ha', rfl, hab'⟩
        have ha : a' = a := hf_inj ha'
        subst ha
        rw [hr_adj a' b hab, hr_adj a' b' hab'] at hEq
        exact congrArg f (p.rank_inj a' b b' hab hab' hEq)
      rank_self := hr_self }
  obtain ⟨μ, hacc, hstab⟩ := hG' q
  have hμ_inv : ∀ x, μ.val (μ.val x) = x := μ.property
  have hex : ∀ a, ∃ b, f b = μ.val (f a) := fun a ↦ by
    rcases hacc (f a) with hfix | hadj
    · exact ⟨a, hfix.symm⟩
    · rcases hadj with ⟨_, b, _, hb, _⟩
      exact ⟨b, hb⟩
  let m : α → α := fun a ↦ (hex a).choose
  have hfm : ∀ a, f (m a) = μ.val (f a) := fun a ↦ (hex a).choose_spec
  have hm_inv : Function.Involutive m := fun a ↦ by
    apply hf_inj
    rw [hfm, hfm, hμ_inv]
  refine ⟨⟨hm_inv.toPerm m, hm_inv⟩, ?_, ?_⟩
  · intro a
    change m a = a ∨ G.Adj a (m a)
    rcases hacc (f a) with hfix | hadj
    · left
      exact hf_inj ((hfm a).trans hfix)
    · right
      rw [← hfm a] at hadj
      exact (hG'_adj a (m a)).1 hadj
  · rintro a b ⟨hab, hne, h1, h2⟩
    change m a ≠ b at hne
    change p.rank a b + k ≤ p.rank a (m a) at h1
    change p.rank b a + k ≤ p.rank b (m b) at h2
    have hrank_m : ∀ c, q.rank (f c) (μ.val (f c)) = p.rank c (m c) := fun c ↦ by
      rw [← hfm c]
      rcases hacc (f c) with hfix | hadj
      · have hmc : m c = c := hf_inj ((hfm c).trans hfix)
        rw [hmc]
        change r (f c) (f c) = p.rank c c
        rw [hr_self, hG'_deg c, p.rank_self c]
      · rw [← hfm c] at hadj
        have hcm : G.Adj c (m c) := (hG'_adj c (m c)).1 hadj
        exact hr_adj c (m c) hcm
    refine hstab (f a) (f b) ⟨(hG'_adj a b).2 hab, ?_, ?_, ?_⟩
    · intro hEq
      exact hne (hf_inj ((hfm a).trans hEq))
    · change r (f a) (f b) + k ≤ q.rank (f a) (μ.val (f a))
      rw [hr_adj a b hab, hrank_m a]
      exact h1
    · change r (f b) (f a) + k ≤ q.rank (f b) (μ.val (f b))
      rw [hr_adj b a hab.symm, hrank_m b]
      exact h2

/-- Disjoint union of two simple graphs on `α ⊕ β`. -/
def disjointUnion {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) where
  Adj
    | .inl a₁, .inl a₂ => G.Adj a₁ a₂
    | .inr b₁, .inr b₂ => H.Adj b₁ b₂
    | _, _ => False
  symm := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact h.symm
    · exact False.elim h
    · exact False.elim h
    · exact h.symm
  loopless := by
    rintro (a | b) h
    · exact G.loopless a h
    · exact H.loopless b h

instance instDecidableRelDisjointUnion {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (disjointUnion G H).Adj := by
  rintro (a₁ | b₁) (a₂ | b₂)
  · exact inferInstanceAs (Decidable (G.Adj a₁ a₂))
  · exact isFalse id
  · exact isFalse id
  · exact inferInstanceAs (Decidable (H.Adj b₁ b₂))

/-- **Disjoint-union upper bound:** `GraphBound G k` and `GraphBound H k` imply
`GraphBound (disjointUnion G H) k`. -/
theorem GraphBound.disjointUnion {α β : Type*} [Fintype α] [Fintype β] {G : SimpleGraph α}
    {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj] {k : ℕ}
    (hG : GraphBound G k) (hH : GraphBound H k) : GraphBound (Roommates.disjointUnion G H) k := by
  have hdegL : ∀ a, (Roommates.disjointUnion G H).degree (Sum.inl a) = G.degree a := fun a ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun a' _ ↦ Sum.inl a') ?_ ?_ ?_
    · intro a' ha'
      rw [SimpleGraph.mem_neighborFinset] at ha' ⊢
      exact ha'
    · intro a₁ _ a₂ _ hEq
      exact Sum.inl.inj hEq
    · rintro (a' | b') hy
      · rw [SimpleGraph.mem_neighborFinset] at hy
        exact ⟨a', (SimpleGraph.mem_neighborFinset _ _ _).2 hy, rfl⟩
      · rw [SimpleGraph.mem_neighborFinset] at hy
        exact False.elim hy
  have hdegR : ∀ b, (Roommates.disjointUnion G H).degree (Sum.inr b) = H.degree b := fun b ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun b' _ ↦ Sum.inr b') ?_ ?_ ?_
    · intro b' hb'
      rw [SimpleGraph.mem_neighborFinset] at hb' ⊢
      exact hb'
    · intro b₁ _ b₂ _ hEq
      exact Sum.inr.inj hEq
    · rintro (a' | b') hy
      · rw [SimpleGraph.mem_neighborFinset] at hy
        exact False.elim hy
      · rw [SimpleGraph.mem_neighborFinset] at hy
        exact ⟨b', (SimpleGraph.mem_neighborFinset _ _ _).2 hy, rfl⟩
  intro p
  let pG : GraphProfile G :=
    { rank := fun a₁ a₂ ↦ p.rank (.inl a₁) (.inl a₂)
      rank_pos := fun a₁ a₂ h ↦ p.rank_pos (.inl a₁) (.inl a₂) h
      rank_le := fun a₁ a₂ h ↦ by
        rw [← hdegL a₁]
        exact p.rank_le (.inl a₁) (.inl a₂) h
      rank_inj := fun a₁ a₂ a₂' h h' hEq ↦
        Sum.inl.inj (p.rank_inj (.inl a₁) (.inl a₂) (.inl a₂') h h' hEq)
      rank_self := fun a ↦ by
        rw [← hdegL a]
        exact p.rank_self (.inl a) }
  let pH : GraphProfile H :=
    { rank := fun b₁ b₂ ↦ p.rank (.inr b₁) (.inr b₂)
      rank_pos := fun b₁ b₂ h ↦ p.rank_pos (.inr b₁) (.inr b₂) h
      rank_le := fun b₁ b₂ h ↦ by
        rw [← hdegR b₁]
        exact p.rank_le (.inr b₁) (.inr b₂) h
      rank_inj := fun b₁ b₂ b₂' h h' hEq ↦
        Sum.inr.inj (p.rank_inj (.inr b₁) (.inr b₂) (.inr b₂') h h' hEq)
      rank_self := fun b ↦ by
        rw [← hdegR b]
        exact p.rank_self (.inr b) }
  obtain ⟨μG, haccG, hstabG⟩ := hG pG
  obtain ⟨μH, haccH, hstabH⟩ := hH pH
  let m : α ⊕ β → α ⊕ β := Sum.map μG.val μH.val
  have hm_inv : Function.Involutive m := by
    rintro (a | b)
    · exact congrArg Sum.inl (μG.property a)
    · exact congrArg Sum.inr (μH.property b)
  refine ⟨⟨hm_inv.toPerm m, hm_inv⟩, ?_, ?_⟩
  · rintro (a | b)
    · rcases haccG a with hfix | hadj
      · exact Or.inl (by simp [m, hfix])
      · exact Or.inr hadj
    · rcases haccH b with hfix | hadj
      · exact Or.inl (by simp [m, hfix])
      · exact Or.inr hadj
  · rintro (a₁ | b₁) (a₂ | b₂) ⟨hadj, hne, h1, h2⟩
    · exact hstabG a₁ a₂ ⟨hadj, fun h ↦ hne (by simp [m, h]), h1, h2⟩
    · exact False.elim hadj
    · exact False.elim hadj
    · exact hstabH b₁ b₂ ⟨hadj, fun h ↦ hne (by simp [m, h]), h1, h2⟩

end Roommates
