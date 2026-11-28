import RoommatesEven.E2

/-!
# Structure F+: basic facts, and the set form of the exchange step
-/

namespace Roommates.Even

variable {m : ℕ}

namespace FPlus

variable {p : CompleteProfile (2 * m + 2)} {v : Fin (2 * m + 2)}
  {W' : Finset (Fin (2 * m + 2))}

theorem x_injOn (h : FPlus p v W') : Set.InjOn (x p) (W' : Set (Fin (2 * m + 2))) := by
  intro u hu u' hu' e
  have h1 := h.first u hu
  have h2 := h.first u' hu'
  rw [e] at h1
  exact rank_inj p (h1.trans h2.symm)

theorem x_surj (h : FPlus p v W') {w : Fin (2 * m + 2)} (hw : w ∈ W') :
    ∃ u ∈ W', x p u = w := by
  have himg : W'.image (x p) = W' := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
      exact h.x_mem u hu
    · rw [Finset.card_image_of_injOn h.x_injOn]
  have hw' : w ∈ W'.image (x p) := by
    rw [himg]
    exact hw
  obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hw'
  exact ⟨u, hu, e⟩

/-- The first choice of an agent `w` of `W'` is in `W'`, and it is the agent `u` with
`x u = w`. -/
theorem f_mem (h : FPlus p v W') {w : Fin (2 * m + 2)} (hw : w ∈ W') :
    f p w ∈ W' ∧ x p (f p w) = w := by
  obtain ⟨u, hu, hxu⟩ := h.x_surj hw
  have e : u = f p w := by
    apply eq_f p
    rw [← hxu]
    exact h.first u hu
  rw [← e]
  exact ⟨hu, hxu⟩

/-- `x` has no cycle of length 2 on `W'`. -/
theorem x_x_ne (hm : 1 ≤ m) (h : FPlus p v W') {u : Fin (2 * m + 2)} (hu : u ∈ W') :
    x p (x p u) ≠ u := by
  intro e
  have h1 := h.first u hu
  have h2 := rank_x p (x p u)
  rw [e] at h2
  omega

theorem three_le_card (hm : 1 ≤ m) (h : FPlus p v W') : 3 ≤ W'.card := by
  obtain ⟨u, hu⟩ := h.nonempty
  have h1 := h.x_mem u hu
  have h2 := h.x_mem _ h1
  have hsub : ({u, x p u, x p (x p u)} : Finset (Fin (2 * m + 2))) ⊆ W' := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hc : ({u, x p u, x p (x p u)} : Finset (Fin (2 * m + 2))).card = 3 :=
    Finset.card_eq_three.2
      ⟨u, x p u, x p (x p u), (x_ne p u).symm, (h.x_x_ne hm hu).symm, (x_ne p (x p u)).symm, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- A set with at least 3 elements has an element that is not `a` and not `b`. -/
private theorem fpb_exists_ne_ne {α : Type*} [DecidableEq α] {T : Finset α} (h : 3 ≤ T.card)
    (a b : α) : ∃ u ∈ T, u ≠ a ∧ u ≠ b := by
  by_contra hne
  push_neg at hne
  have hsub : T ⊆ {a, b} := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hua : u = a
    · exact Or.inl hua
    · exact Or.inr (hne u hu hua)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_two (a := a) (b := b)
  omega

/-- **Exchange step, set form.** Let `W = W' + v` and `W1 = W1' + v1` both have structure F+.
Then `W1` is not obtained from `W` by the removal of one or two agents (one of them `w`) and
the possible addition of one agent `z`. -/
theorem not_exchange (hm : 1 ≤ m) (h : FPlus p v W') {v1 : Fin (2 * m + 2)}
    {W1' : Finset (Fin (2 * m + 2))} (h1 : FPlus p v1 W1') {z w : Fin (2 * m + 2)}
    (hsub : insert v1 W1' ⊆ insert z (insert v W')) (hw : w ∈ insert v W')
    (hw1 : w ∉ insert v1 W1') (hcard : (insert v W' \ insert v1 W1').card ≤ 2) : False := by
  have h3 := h1.three_le_card hm
  -- an agent of `W1' ∩ W'` has last choice `v1` and last choice `v`
  have key : ∀ u, u ∈ W1' → u ∈ W' → v1 = v := by
    intro u hu1 hu
    exact rank_inj p ((h1.last u hu1).trans (h.last u hu).symm)
  have hsub' : ∀ u ∈ W1', u = z ∨ u = v ∨ u ∈ W' := by
    intro u hu
    have hmem := hsub (Finset.mem_insert_of_mem hu)
    rw [Finset.mem_insert, Finset.mem_insert] at hmem
    exact hmem
  by_cases hv : v ∈ insert v1 W1'
  · -- the centre of `W1` is `v`
    have hv1 : v1 = v := by
      obtain ⟨u, hu, huz, huv⟩ := fpb_exists_ne_ne h3 z v
      rcases hsub' u hu with e | e | e
      · exact absurd e huz
      · exact absurd e huv
      · exact key u hu e
    have hwv : w ≠ v := by
      intro e
      apply hw1
      rw [e, hv1]
      exact Finset.mem_insert_self _ _
    have hwW : w ∈ W' := by
      rcases Finset.mem_insert.1 hw with e | e
      · exact absurd e hwv
      · exact e
    have hwW1 : w ∉ W1' := fun e => hw1 (Finset.mem_insert_of_mem e)
    obtain ⟨u0, hu0, hxu0⟩ := h.x_surj hwW
    have hu0W1 : u0 ∉ W1' := by
      intro e
      have hx := h1.x_mem u0 e
      rw [hxu0] at hx
      exact hwW1 hx
    have hu0w : u0 ≠ w := by
      intro e
      have hx := x_ne p u0
      rw [hxu0] at hx
      exact hx e.symm
    have hu0v : u0 ≠ v := by
      intro e
      rw [e] at hu0
      exact h.v_notMem hu0
    obtain ⟨u1, hu1, hxu1⟩ := h.x_surj hu0
    have hu1u0 : u1 ≠ u0 := by
      intro e
      have hx := x_ne p u1
      rw [hxu1] at hx
      exact hx e.symm
    have hu1w : u1 ≠ w := by
      intro e
      have hx := h.x_x_ne hm hu0
      rw [hxu0, ← e, hxu1] at hx
      exact hx rfl
    have hu1v : u1 ≠ v := by
      intro e
      rw [e] at hu1
      exact h.v_notMem hu1
    have hu1W1 : u1 ∈ W1' := by
      by_contra hn
      have hsub3 : ({w, u0, u1} : Finset (Fin (2 * m + 2))) ⊆
          insert v W' \ insert v1 W1' := by
        intro a ha
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, hv1]
        rcases ha with rfl | rfl | rfl
        · exact ⟨Or.inr hwW, fun e => e.elim hwv hwW1⟩
        · exact ⟨Or.inr hu0, fun e => e.elim hu0v hu0W1⟩
        · exact ⟨Or.inr hu1, fun e => e.elim hu1v hn⟩
      have hc : ({w, u0, u1} : Finset (Fin (2 * m + 2))).card = 3 :=
        Finset.card_eq_three.2 ⟨w, u0, u1, hu0w.symm, hu1w.symm, hu1u0.symm, rfl⟩
      have hle := Finset.card_le_card hsub3
      omega
    have hx := h1.x_mem u1 hu1W1
    rw [hxu1] at hx
    exact hu0W1 hx
  · -- `v ∉ W1`: an agent of `W1' ∩ W'` has last choice `v = v1 ∈ W1`
    obtain ⟨u, hu, huz, -⟩ := fpb_exists_ne_ne h3 z z
    rcases hsub' u hu with e | e | e
    · exact absurd e huz
    · apply hv
      rw [← e]
      exact Finset.mem_insert_of_mem hu
    · apply hv
      rw [← key u hu e]
      exact Finset.mem_insert_self _ _

end FPlus

end Roommates.Even
