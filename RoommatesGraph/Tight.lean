import RoommatesGraph.Defs

/-!
# The tight family: maximum degree `2 * k`, no `k`-stable matching

Agents: three party agents `inl r` (`r : Fin 3`) and the pads `inr (c, i, e)` with `c : Fin 3`,
`i : Fin (k - 1)`, `e : Bool`. There are `6 * k - 3` agents and each has `2 * k` neighbours.

* pad `(c, i, e)`: its mate `(c, i, !e)`; then the pads `(c + 1, j, e)`; then the pads
  `(c + 2, j, e)`; then the party agent `c`.
* party agent `r`: the party agent `r + 1`; then the pads `(r, j, false)`; then the party agent
  `r + 2`; then the pads `(r, j, true)`.

For `k = 1` this is the triangle with cyclic preferences.
-/

namespace Roommates.Tight

/-- The agents. -/
abbrev V (k : ℕ) : Type := Fin 3 ⊕ (Fin 3 × Fin (k - 1) × Bool)

/-- The position of `y` in the list of `x`. It is `0` when `y ≠ x` is not a neighbour of `x`, and
`2 * k + 1` (the rank of being single) when `y = x`. -/
def rank (k : ℕ) : V k → V k → ℕ
  | .inl r, .inl s => if s = r then 2 * k + 1 else if s = r + 1 then 1 else k + 1
  | .inl r, .inr (c, j, e) => if c = r then (if e then k + 2 + j.val else j.val + 2) else 0
  | .inr (c, _, _), .inl r => if r = c then 2 * k else 0
  | .inr (c, i, e), .inr (c', j, e') =>
      if c' = c then (if j = i then (if e' = e then 2 * k + 1 else 1) else 0)
      else if e' = e then (if c' = c + 1 then j.val + 2 else k + 1 + j.val) else 0

theorem fin3_add_one_ne (c : Fin 3) : c + 1 ≠ c := by revert c; decide

theorem fin3_add_two_ne (c : Fin 3) : c + 2 ≠ c := by revert c; decide

theorem fin3_add_two_ne_add_one (c : Fin 3) : c + 2 ≠ c + 1 := by revert c; decide

theorem fin3_eq_add_two {c a : Fin 3} (h1 : a ≠ c) (h2 : a ≠ c + 1) : a = c + 2 := by
  revert c a; decide

theorem rank_self (k : ℕ) (x : V k) : rank k x x = 2 * k + 1 := by
  rcases x with r | ⟨c, i, e⟩ <;> simp [rank]

/-- The relation "is in the list of" is symmetric. -/
theorem rank_ne_zero_symm (k : ℕ) {x y : V k} (h : rank k x y ≠ 0) : rank k y x ≠ 0 := by
  rcases x with r | ⟨c, i, e⟩ <;> rcases y with s | ⟨c', j, e'⟩
  · simp only [rank]
    split_ifs <;> omega
  · have := j.isLt
    simp only [rank] at h ⊢
    split_ifs at h ⊢ <;> omega
  · have := i.isLt
    simp only [rank] at h ⊢
    split_ifs at h ⊢ <;> omega
  · have := i.isLt
    have := j.isLt
    simp only [rank] at h ⊢
    by_cases hc : c' = c
    · subst hc
      by_cases hj : j = i
      · subst hj
        simp only [if_true]
        split_ifs <;> omega
      · simp [hj] at h
    · have hc' : ¬c = c' := fun h ↦ hc h.symm
      by_cases he : e' = e
      · subst he
        simp only [if_neg hc', if_true]
        split_ifs <;> omega
      · simp [hc, he] at h

/-- The acceptability graph: `y` is a neighbour of `x` when `y ≠ x` is in the list of `x`. -/
def G (k : ℕ) : SimpleGraph (V k) where
  Adj x y := x ≠ y ∧ rank k x y ≠ 0
  symm := fun _ _ h ↦ ⟨h.1.symm, rank_ne_zero_symm k h.2⟩
  loopless := fun _ h ↦ h.1 rfl

instance (k : ℕ) : DecidableRel (G k).Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ rank k x y ≠ 0))

theorem rank_le_of_adj' {k : ℕ} (hk : 1 ≤ k) {x y : V k} (h : (G k).Adj x y) :
    rank k x y ≤ 2 * k := by
  obtain ⟨hne, hr⟩ : x ≠ y ∧ rank k x y ≠ 0 := h
  rcases x with r | ⟨c, i, e⟩ <;> rcases y with s | ⟨c', j, e'⟩
  · simp only [rank]
    split_ifs with h1 h2
    · exact absurd (by rw [h1]) hne
    · omega
    · omega
  · have := j.isLt
    simp only [rank] at hr ⊢
    split_ifs at hr ⊢ <;> omega
  · simp only [rank] at hr ⊢
    split_ifs at hr ⊢ <;> omega
  · have := j.isLt
    have := i.isLt
    simp only [rank] at hr ⊢
    split_ifs at hr ⊢ with h1 h2 h3 <;> try omega
    subst h1 h2 h3
    exact absurd rfl hne

theorem rank_inj' {k : ℕ} (hk : 1 ≤ k) {x y y' : V k} (h : (G k).Adj x y)
    (h' : (G k).Adj x y') (e : rank k x y = rank k x y') : y = y' := by
  obtain ⟨hne, hr⟩ : x ≠ y ∧ rank k x y ≠ 0 := h
  obtain ⟨hne', hr'⟩ : x ≠ y' ∧ rank k x y' ≠ 0 := h'
  rcases x with r | ⟨c, i, b⟩
  · rcases y with s | ⟨c1, j1, e1⟩ <;> rcases y' with s' | ⟨c2, j2, e2⟩
    · have hs : s ≠ r := fun h ↦ hne (by rw [h])
      have hs' : s' ≠ r := fun h ↦ hne' (by rw [h])
      simp only [rank, if_neg hs, if_neg hs'] at e
      congr 1
      by_cases h1 : s = r + 1 <;> by_cases h2 : s' = r + 1
      · rw [h1, h2]
      · rw [if_pos h1, if_neg h2] at e; omega
      · rw [if_neg h1, if_pos h2] at e; omega
      · rw [fin3_eq_add_two hs h1, fin3_eq_add_two hs' h2]
    · have := j2.isLt
      simp only [rank] at e hr'
      split_ifs at e hr' <;> omega
    · have := j1.isLt
      simp only [rank] at e hr
      split_ifs at e hr <;> omega
    · have := j1.isLt
      have := j2.isLt
      simp only [rank] at e hr hr'
      split_ifs at e hr hr' with h1 h2 h3 h4 <;> first
        | omega
        | (obtain rfl : j1 = j2 := Fin.ext (by omega)
           simp_all)
  · have hi := i.isLt
    rcases y with s | ⟨c1, j1, e1⟩ <;> rcases y' with s' | ⟨c2, j2, e2⟩
    · simp only [rank] at hr hr'
      split_ifs at hr hr' with h1 h2 <;> first | omega | rw [h1, h2]
    · have := j2.isLt
      simp only [rank] at e hr hr'
      split_ifs at e hr hr' <;> omega
    · have := j1.isLt
      simp only [rank] at e hr hr'
      split_ifs at e hr hr' <;> omega
    · have hj1 := j1.isLt
      have hj2 := j2.isLt
      simp only [rank] at e hr hr'
      split_ifs at e hr hr' <;> try omega
      · rename_i a1 a2 a3 a4 a5 a6
        rw [a1, a2, a3, a4, a5, a6]
      · rename_i a1 a2 a3 a4 a5 a6
        have he : e1 = e2 := by
          cases e1 <;> cases e2 <;> cases b <;> simp_all
        rw [a1, a2, a4, a5, he]
      · rename_i a1 a2 a3 a4 a5 a6
        have hj : j1 = j2 := Fin.ext (by omega)
        rw [a3, a6, a2, a5, hj]
      · rename_i a1 a2 a3 a4 a5 a6
        have hj : j1 = j2 := Fin.ext (by omega)
        rw [fin3_eq_add_two a1 a3, fin3_eq_add_two a4 a6, a2, a5, hj]

theorem rank_surj {k : ℕ} (hk : 1 ≤ k) (x : V k) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 2 * k) :
    ∃ y, (G k).Adj x y ∧ rank k x y = r := by
  have key : ∀ y, rank k x y = r → ∃ y, (G k).Adj x y ∧ rank k x y = r := fun y h ↦
    ⟨y, show x ≠ y ∧ rank k x y ≠ 0 from
      ⟨fun hxy ↦ by subst hxy; rw [rank_self] at h; omega, by omega⟩, h⟩
  rcases x with b | ⟨c, i, e⟩
  · by_cases hr1 : r = 1
    · exact key (.inl (b + 1)) (by simp [rank, fin3_add_one_ne, hr1])
    by_cases hr2 : r ≤ k
    · refine key (.inr (b, ⟨r - 2, by omega⟩, false)) ?_
      simp only [rank, if_true, Bool.false_eq_true, if_false]
      omega
    by_cases hr3 : r = k + 1
    · exact key (.inl (b + 2))
        (by simp [rank, fin3_add_two_ne, fin3_add_two_ne_add_one, hr3])
    · refine key (.inr (b, ⟨r - k - 2, by omega⟩, true)) ?_
      simp only [rank, if_true]
      omega
  · have hi := i.isLt
    by_cases hr1 : r = 1
    · exact key (.inr (c, i, !e)) (by simp [rank, hr1])
    by_cases hr2 : r ≤ k
    · refine key (.inr (c + 1, ⟨r - 2, by omega⟩, e)) ?_
      simp only [rank, if_neg (fin3_add_one_ne c), if_true]
      omega
    by_cases hr3 : r = 2 * k
    · exact key (.inl c) (by simp [rank, hr3])
    · refine key (.inr (c + 2, ⟨r - k - 1, by omega⟩, e)) ?_
      simp only [rank, if_neg (fin3_add_two_ne c), if_neg (fin3_add_two_ne_add_one c), if_true]
      omega

/-- The profile on `G k` (for `k ≥ 1`). -/
def profile (k : ℕ) (hk : 1 ≤ k) : GraphProfile (G k) :=
  GraphProfile.ofSurj (rank k) (fun x ↦ by rw [rank_self]; omega)
    (fun _ _ h ↦ Nat.one_le_iff_ne_zero.mpr h.2)
    (fun x _ h ↦ by rw [rank_self]; exact Nat.lt_succ_of_le (rank_le_of_adj' hk h))
    (fun _ _ _ h h' e ↦ rank_inj' hk h h' e)
    (fun x r h1 h2 ↦ rank_surj hk x h1 (by rw [rank_self] at h2; omega))

@[simp] theorem profile_rank (k : ℕ) (hk : 1 ≤ k) : (profile k hk).rank = rank k := rfl

/-- Each agent has `2 * k` neighbours. -/
theorem degree_eq {k : ℕ} (hk : 1 ≤ k) (x : V k) : (G k).degree x = 2 * k := by
  have h := (profile k hk).rank_self x
  rw [profile_rank, rank_self] at h
  omega

/-- There are `6 * k - 3` agents. -/
theorem card_V {k : ℕ} (hk : 1 ≤ k) : Fintype.card (V k) = 6 * k - 3 := by
  simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

end Roommates.Tight
