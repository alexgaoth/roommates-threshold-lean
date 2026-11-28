import RoommatesEven.Matching

/-!
# Lemma E2: the cases with an `m`-stable pairing (no forbidden pair, near star, triangle)
-/

namespace Roommates.Even

variable {m : ℕ}

/-- A pairing in which no agent has its last choice gives an `m`-stable matching. -/
theorem stable_of_free {p : CompleteProfile (2 * m + 2)}
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (hν : Maximal p ν)
    {P : Fin (2 * m + 2) → Fin (2 * m + 2)} (hP : IsPairing (uncov ν) P)
    (hfree : ∀ i ∈ uncov ν, P i ≠ l p i) : ∃ μ, PM μ ∧ MStable p μ := by
  refine stable_of_pairing hν hP (fun i hi hr => ?_)
  exact absurd (eq_l p hr) (hfree i (mem_uncov.2 hi))

/-- Case (S) of Lemma E2 with one edge of the star owned by the centre. -/
theorem stable_of_near_star (hm : 1 ≤ m) {p : CompleteProfile (2 * m + 2)}
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (hν : Maximal p ν) {v u0 : Fin (2 * m + 2)}
    (hv : v ∈ uncov ν) (hu0 : u0 ∈ uncov ν) (hne : u0 ≠ v) (h1 : l p v = u0) (h2 : l p u0 ≠ v)
    (h3 : ∀ u ∈ uncov ν, u ≠ v → u ≠ u0 → l p u = v) : ∃ μ, PM μ ∧ MStable p μ := by
  obtain ⟨P, hP, hPv⟩ := exists_pairing_with (uncov ν) hν.1.even_uncov hv hu0 (Ne.symm hne)
  have hPu0 : P u0 = v := by rw [← hPv, hP.1]
  refine stable_of_pairing hν hP (fun i hi hr => ?_)
  have hil : P i = l p i := eq_l p hr
  have hiW : i ∈ uncov ν := mem_uncov.2 hi
  -- the only agent that `P` matches to its last choice is `v`
  have hiv : i = v := by
    by_contra hiv
    by_cases hiu : i = u0
    · rw [hiu] at hil
      exact h2 (hil.symm.trans hPu0)
    · have h4 : P i = v := hil.trans (h3 i hiW hiv hiu)
      have h5 : i = u0 := by rw [← hPv, ← h4, hP.1]
      exact hiu h5
  rw [hiv]
  by_cases hq : ν (x p v) = x p v
  · right
    have hqW : x p v ∈ uncov ν := mem_uncov.2 hq
    have hqu : x p v ≠ u0 := by
      intro h
      have e1 := rank_x p v
      have e2 := rank_l p v
      rw [h1] at e2
      rw [h] at e1
      omega
    have hlq : l p (x p v) = v := h3 _ hqW (x_ne p v) hqu
    have e3 : p.partnerRank (x p v) v = 2 * m + 1 := by
      have := rank_l p (x p v)
      rwa [hlq] at this
    have e4 : p.partnerRank (x p v) (P (x p v)) ≤ 2 * m + 1 :=
      rank_le_of_ne p ((hP.2 (x p v)).2 hqW)
    omega
  · left
    exact hq

/-! ### Case (T): the three pairings of a set of 4 agents -/

/-- The pairing `{ab, cd}`; it fixes all other elements. -/
private def pair4 {α : Type*} [DecidableEq α] (a b c d : α) : α → α :=
  fun i => if i = a then b else if i = b then a else if i = c then d else if i = d then c else i

private theorem pair4_a {α : Type*} [DecidableEq α] (a b c d : α) : pair4 a b c d a = b := by
  simp [pair4]

private theorem pair4_b {α : Type*} [DecidableEq α] {a b : α} (c d : α) (hab : a ≠ b) :
    pair4 a b c d b = a := by
  simp [pair4, hab.symm]

private theorem pair4_c {α : Type*} [DecidableEq α] {a b c : α} (d : α) (hac : a ≠ c)
    (hbc : b ≠ c) : pair4 a b c d c = d := by
  simp [pair4, hac.symm, hbc.symm]

private theorem pair4_d {α : Type*} [DecidableEq α] {a b c d : α} (had : a ≠ d) (hbd : b ≠ d)
    (hcd : c ≠ d) : pair4 a b c d d = c := by
  simp [pair4, had.symm, hbd.symm, hcd.symm]

private theorem pair4_other {α : Type*} [DecidableEq α] {a b c d i : α} (ha : i ≠ a)
    (hb : i ≠ b) (hc : i ≠ c) (hd : i ≠ d) : pair4 a b c d i = i := by
  simp [pair4, ha, hb, hc, hd]

private theorem pair4_isPairing {α : Type*} [DecidableEq α] {W : Finset α} {a b c d : α}
    (hW : ∀ i, i ∈ W ↔ i = a ∨ i = b ∨ i = c ∨ i = d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsPairing W (pair4 a b c d) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases ha : i = a
    · rw [ha, pair4_a, pair4_b c d hab]
    by_cases hb : i = b
    · rw [hb, pair4_b c d hab, pair4_a]
    by_cases hc : i = c
    · rw [hc, pair4_c d hac hbc, pair4_d had hbd hcd]
    by_cases hd : i = d
    · rw [hd, pair4_d had hbd hcd, pair4_c d hac hbc]
    rw [pair4_other ha hb hc hd, pair4_other ha hb hc hd]
  · rw [hW]
    by_cases ha : i = a
    · rw [ha, pair4_a]
      exact ⟨fun _ => Or.inl rfl, fun _ => hab.symm⟩
    by_cases hb : i = b
    · rw [hb, pair4_b c d hab]
      exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hab⟩
    by_cases hc : i = c
    · rw [hc, pair4_c d hac hbc]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => hcd.symm⟩
    by_cases hd : i = d
    · rw [hd, pair4_d had hbd hcd]
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => hcd⟩
    rw [pair4_other ha hb hc hd]
    refine ⟨fun h => absurd rfl h, fun h => ?_⟩
    rcases h with h | h | h | h
    · exact absurd h ha
    · exact absurd h hb
    · exact absurd h hc
    · exact absurd h hd

/-- The criterion of `stable_of_pairing` for the pairing `{ab, cd}` when `l a = b`, `l b = c`,
`l c = a`: it holds unless the pairing fails through `a` (`x a = d` and `d` is not content for
`a`) or `d` is matched to its last choice (`l d = c`). -/
private theorem tri_good (hm : 1 ≤ m) {p : CompleteProfile (2 * m + 2)}
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} {a b c d : Fin (2 * m + 2)}
    (hW : ∀ i, ν i = i → i = a ∨ i = b ∨ i = c ∨ i = d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : l p a = b) (h2 : l p b = c) (h3 : l p c = a)
    (hfa : ¬ (x p a = d ∧ p.partnerRank d a + m ≤ p.partnerRank d c))
    (hld : l p d ≠ c) :
    ∀ i, ν i = i → p.partnerRank i (pair4 a b c d i) = 2 * m + 1 →
      ν (x p i) ≠ x p i ∨
        p.partnerRank (x p i) (pair4 a b c d (x p i)) < p.partnerRank (x p i) i + m := by
  intro i hi hr
  rcases hW i hi with h | h | h | h
  · -- `i = a`
    rw [h]
    by_cases hq : ν (x p a) = x p a
    · right
      rcases hW _ hq with hx | hx | hx | hx
      · exact absurd hx (x_ne p a)
      · have e1 := rank_x p a
        have e2 := rank_l p a
        rw [h1] at e2
        rw [hx] at e1
        omega
      · rw [hx, pair4_c d hac hbc]
        have e3 := rank_l p c
        rw [h3] at e3
        have e4 : p.partnerRank c d ≤ 2 * m + 1 := rank_le_of_ne p hcd.symm
        omega
      · rw [hx, pair4_d had hbd hcd]
        by_contra hc
        exact hfa ⟨hx, by omega⟩
    · left
      exact hq
  · -- `i = b`: `P b = a`, but `l b = c`
    rw [h, pair4_b c d hab] at hr
    exact absurd ((eq_l p hr).trans h2) hac
  · -- `i = c`: `P c = d`, but `l c = a`
    rw [h, pair4_c d hac hbc] at hr
    exact absurd ((eq_l p hr).trans h3) had.symm
  · -- `i = d`: `P d = c`, but `l d ≠ c`
    rw [h, pair4_d had hbd hcd] at hr
    exact absurd (eq_l p hr).symm hld

/-- Case (T) of Lemma E2. -/
theorem stable_of_triangle (hm : 1 ≤ m) {p : CompleteProfile (2 * m + 2)}
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (hν : Maximal p ν) {a b c d : Fin (2 * m + 2)}
    (hW : uncov ν = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (h1 : l p a = b) (h2 : l p b = c) (h3 : l p c = a) :
    ∃ μ, PM μ ∧ MStable p μ := by
  have hW' : ∀ i, i ∈ uncov ν ↔ i = a ∨ i = b ∨ i = c ∨ i = d := by
    intro i
    rw [hW]
    simp
  have hWν : ∀ i, ν i = i → i = a ∨ i = b ∨ i = c ∨ i = d := fun i hi =>
    (hW' i).1 (mem_uncov.2 hi)
  by_contra hno
  -- `P1 = {ab, cd}` fails through `a`, or `d` has its last choice in `P1`
  have D1 : (x p a = d ∧ p.partnerRank d a + m ≤ p.partnerRank d c) ∨ l p d = c := by
    by_contra h
    rw [not_or] at h
    exact hno (stable_of_pairing hν (pair4_isPairing hW' hab hac had hbc hbd hcd)
      (tri_good hm hWν hab hac had hbc hbd hcd h1 h2 h3 h.1 h.2))
  -- `P2 = {bc, ad}` fails through `b`, or `d` has its last choice in `P2`
  have D2 : (x p b = d ∧ p.partnerRank d b + m ≤ p.partnerRank d a) ∨ l p d = a := by
    by_contra h
    rw [not_or] at h
    have hWb : ∀ i, i ∈ uncov ν ↔ i = b ∨ i = c ∨ i = a ∨ i = d := by
      intro i
      rw [hW']
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
    have hWνb : ∀ i, ν i = i → i = b ∨ i = c ∨ i = a ∨ i = d := fun i hi =>
      (hWb i).1 (mem_uncov.2 hi)
    exact hno (stable_of_pairing hν (pair4_isPairing hWb hbc hab.symm hbd hac.symm hcd had)
      (tri_good hm hWνb hbc hab.symm hbd hac.symm hcd had h2 h3 h1 h.1 h.2))
  -- `P3 = {ca, bd}` fails through `c`, or `d` has its last choice in `P3`
  have D3 : (x p c = d ∧ p.partnerRank d c + m ≤ p.partnerRank d b) ∨ l p d = b := by
    by_contra h
    rw [not_or] at h
    have hWc : ∀ i, i ∈ uncov ν ↔ i = c ∨ i = a ∨ i = b ∨ i = d := by
      intro i
      rw [hW']
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
    have hWνc : ∀ i, ν i = i → i = c ∨ i = a ∨ i = b ∨ i = d := fun i hi =>
      (hWc i).1 (mem_uncov.2 hi)
    exact hno (stable_of_pairing hν (pair4_isPairing hWc hac.symm hbc.symm hcd hab had hbd)
      (tri_good hm hWνc hac.symm hbc.symm hcd hab had hbd h3 h1 h2 h.1 h.2))
  have ea : p.partnerRank d a ≤ 2 * m + 1 := rank_le_of_ne p had
  have eb : p.partnerRank d b ≤ 2 * m + 1 := rank_le_of_ne p hbd
  have ec : p.partnerRank d c ≤ 2 * m + 1 := rank_le_of_ne p hcd
  have el := rank_l p d
  rcases D1 with ⟨-, f1⟩ | g1 <;> rcases D2 with ⟨-, f2⟩ | g2 <;> rcases D3 with ⟨-, f3⟩ | g3
  · omega
  · rw [g3] at el
    omega
  · rw [g2] at el
    omega
  · exact hab (g2.symm.trans g3)
  · rw [g1] at el
    omega
  · exact hbc (g3.symm.trans g1)
  · exact hac (g2.symm.trans g1)
  · exact hac (g2.symm.trans g1)

end Roommates.Even
