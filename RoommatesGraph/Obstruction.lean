import RoommatesGraph.Defs

/-!
# An obstruction to `k`-stability: a cyclic party of three agents and pads in mate pairs

Three party agents `b 0, b 1, b 2` prefer each other cyclically, with a gap of `k` positions. All
their other neighbours are pads. The pads come in pairs of mates that rank each other first. A
pad ranks at most `k` only its mate and pads that rank it lower than `k`. Then no matching is
`k`-stable.

The counting argument is that of Y. Chen (preprint 2026, lower bound for complete graphs); here
it is stated for an arbitrary acceptability graph.
-/

namespace Roommates

/-- An involution of `Fin 3` has a fixed point. -/
private theorem fin3_invol_fixed :
    ∀ σ : Fin 3 → Fin 3, (∀ r, σ (σ r) = r) → ∃ r, σ r = r := by
  decide

/-- **Obstruction lemma.** See the module docstring. -/
theorem not_isKStable_of_party {α : Type*} [Fintype α] (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (b : Fin 3 → α) (hb : Function.Injective b) (pad : α → Prop) (mate : α → α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, rank (b r) (b (r + 1)) + k ≤ rank (b r) (b (r + 2)))
    (hb2 : ∀ r, rank (b r) (b (r + 2)) + k ≤ rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < rank x x)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → rank x y ≤ k → pad y ∧ k < rank y x)
    (μ : Matching α) : ¬ IsKStable G rank k μ := by
  classical
  rintro ⟨hacc, hnb⟩
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.property
  -- Step 1: a party agent is matched to a pad.
  have step1 : ∃ r, pad (μ.val (b r)) := by
    by_contra hno
    have hcl : ∀ r, ∃ s, μ.val (b r) = b s := by
      intro r
      rcases hacc (b r) with h | h
      · exact ⟨r, h⟩
      · rcases hbn r _ h with ⟨s, hs⟩ | hp
        · exact ⟨s, hs⟩
        · exact absurd ⟨r, hp⟩ hno
    choose σ hσ using hcl
    have hσσ : ∀ r, σ (σ r) = r := by
      intro r
      apply hb
      rw [← hσ (σ r), ← hσ r, hinv]
    obtain ⟨r, hr⟩ := fin3_invol_fixed σ hσσ
    have hfix : μ.val (b r) = b r := by rw [hσ r, hr]
    have e1 : ∀ r : Fin 3, r + 2 + 1 = r := by decide
    have e2 : ∀ r : Fin 3, r + 2 + 2 = r + 1 := by decide
    have e3 : ∀ r : Fin 3, r + 2 ≠ r := by decide
    have e4 : ∀ r s : Fin 3, s = r ∨ s = r + 1 ∨ s = r + 2 := by decide
    have hadj : G.Adj (b (r + 2)) (b r) := by
      have := hbb (r + 2)
      rwa [e1] at this
    have hne : μ.val (b (r + 2)) ≠ b r := by
      intro h
      have : b (r + 2) = b r := by
        rw [← hinv (b (r + 2)), h, hfix]
      exact e3 r (hb this)
    have h1 := hb1 (r + 2)
    have h2 := hb2 (r + 2)
    rw [e1, e2] at h1
    rw [e2] at h2
    have hc : rank (b (r + 2)) (b r) + k ≤ rank (b (r + 2)) (μ.val (b (r + 2))) := by
      rcases e4 r (σ (r + 2)) with hs | hs | hs
      · exact absurd (by rw [hσ, hs]) hne
      · rw [hσ, hs]
        exact h1
      · rw [hσ, hs]
        omega
    have hd : rank (b r) (b (r + 2)) + k ≤ rank (b r) (μ.val (b r)) := by
      rw [hfix]
      exact hb2 r
    exact hnb _ _ ⟨hadj, hne, hc, hd⟩
  obtain ⟨r0, hr0⟩ := step1
  -- Step 2: the counting argument on the pads that are not matched to their mates.
  obtain ⟨W, hW⟩ : ∃ W : Finset α, ∀ x, x ∈ W ↔ pad x ∧ μ.val x ≠ mate x :=
    ⟨Finset.univ.filter (fun x => pad x ∧ μ.val x ≠ mate x), by simp⟩
  obtain ⟨H, hH⟩ : ∃ H : Finset α, ∀ x, x ∈ H ↔ x ∈ W ∧ rank x (μ.val x) ≤ k :=
    ⟨W.filter (fun x => rank x (μ.val x) ≤ k), by simp⟩
  have hHW : H ⊆ W := fun x hx => ((hH x).1 hx).1
  -- (a) `W` is closed under `mate`.
  have ha : ∀ x ∈ W, mate x ∈ W := by
    intro x hx
    obtain ⟨hp, hne⟩ := (hW x).1 hx
    obtain ⟨hpm, hmm, -, -⟩ := hm x hp
    refine (hW _).2 ⟨hpm, fun h => hne ?_⟩
    rw [hmm] at h
    have h' : μ.val (μ.val (mate x)) = μ.val x := by rw [h]
    rw [hinv] at h'
    exact h'.symm
  -- (b) of two mates in `W`, one is in `H`.
  have hbk : ∀ x ∈ W, x ∈ H ∨ mate x ∈ H := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    obtain ⟨hxH, hmH⟩ := hcon
    have hmx := ha x hx
    obtain ⟨hp, hne⟩ := (hW x).1 hx
    obtain ⟨hpm, hmm, hadj, hr1⟩ := hm x hp
    obtain ⟨-, -, -, hr2⟩ := hm (mate x) hpm
    rw [hmm] at hr2
    have h1 : k < rank x (μ.val x) := by
      by_contra h
      exact hxH ((hH x).2 ⟨hx, not_lt.1 h⟩)
    have h2 : k < rank (mate x) (μ.val (mate x)) := by
      by_contra h
      exact hmH ((hH _).2 ⟨hmx, not_lt.1 h⟩)
    exact hnb x (mate x) ⟨hadj, hne, by omega, by omega⟩
  have hsub : W ⊆ H ∪ H.image mate := by
    intro x hx
    rcases hbk x hx with h | h
    · exact Finset.mem_union_left _ h
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨mate x, h, ?_⟩)
      exact (hm x ((hW x).1 hx).1).2.1
  have hcard1 : W.card ≤ 2 * H.card := by
    calc W.card ≤ (H ∪ H.image mate).card := Finset.card_le_card hsub
      _ ≤ H.card + (H.image mate).card := Finset.card_union_le _ _
      _ ≤ H.card + H.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * H.card := by omega
  -- (c) the partner of an agent of `H` is in `W \ H`.
  have hc : ∀ x ∈ H, μ.val x ∈ W ∧ μ.val x ∉ H := by
    intro x hx
    obtain ⟨hxW, hrk⟩ := (hH x).1 hx
    obtain ⟨hp, hne⟩ := (hW x).1 hxW
    have hnx : μ.val x ≠ x := by
      intro h
      rw [h] at hrk
      exact absurd (hself x hp) (not_lt.2 hrk)
    have hadj : G.Adj x (μ.val x) := (hacc x).resolve_left hnx
    obtain ⟨hpy, hky⟩ := hlow x (μ.val x) hp hadj hne hrk
    constructor
    · refine (hW _).2 ⟨hpy, fun h => hne ?_⟩
      rw [hinv] at h
      have h' := (hm _ hpy).2.1
      rw [← h] at h'
      exact h'.symm
    · intro h
      have h' := ((hH _).1 h).2
      rw [hinv] at h'
      omega
  -- (d) the pad `y` matched to the party agent `b r0`.
  obtain ⟨y, hy⟩ : ∃ y, y = μ.val (b r0) := ⟨_, rfl⟩
  have hmy : μ.val y = b r0 := by rw [hy, hinv]
  have hpy : pad y := by rw [hy]; exact hr0
  have hyW : y ∈ W := by
    refine (hW y).2 ⟨hpy, fun h => ?_⟩
    have h' := (hm y hpy).1
    rw [← h, hmy] at h'
    exact hpb _ r0 h' rfl
  have hyH : y ∉ H := by
    intro h
    obtain ⟨-, hrk⟩ := (hH y).1 h
    obtain ⟨-, hne⟩ := (hW y).1 hyW
    rw [hmy] at hrk hne
    have hny : b r0 ≠ y := fun h' => hpb y r0 hpy h'.symm
    have hadj : G.Adj y (b r0) := by
      have h' := hacc y
      rw [hmy] at h'
      exact h'.resolve_left hny
    exact hpb _ r0 (hlow y (b r0) hpy hadj hne hrk).1 rfl
  have hyI : y ∉ H.image (fun x => μ.val x) := by
    intro h
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 h
    have hxy' : μ.val x = y := hxy
    have hxb : x = b r0 := by rw [← hmy, ← hxy', hinv]
    exact hpb x r0 ((hW x).1 (hHW hx)).1 hxb
  have hminj : Function.Injective (fun x => μ.val x) := μ.val.injective
  have hdisj : Disjoint H (H.image (fun x => μ.val x)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx'
    exact (hc z hz).2 hx
  have hsub2 : insert y (H ∪ H.image (fun x => μ.val x)) ⊆ W := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hyW
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hHW hx
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
        exact (hc z hz).1
  have hyU : y ∉ H ∪ H.image (fun x => μ.val x) := by
    rw [Finset.mem_union, not_or]
    exact ⟨hyH, hyI⟩
  have hcard2 : 2 * H.card + 1 ≤ W.card := by
    calc 2 * H.card + 1 = (H ∪ H.image (fun x => μ.val x)).card + 1 := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hminj]
          omega
      _ = (insert y (H ∪ H.image (fun x => μ.val x))).card :=
          (Finset.card_insert_of_notMem hyU).symm
      _ ≤ W.card := Finset.card_le_card hsub2
  omega

end Roommates
