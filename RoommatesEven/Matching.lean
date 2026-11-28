import RoommatesEven.Pairing

/-!
# Maximal matchings of `G`, and the core of Lemma E2
-/

namespace Roommates.Even

variable {m : ℕ}

/-- The agents that the matching `ν` does not cover. -/
def uncov (ν : Fin (2 * m + 2) → Fin (2 * m + 2)) : Finset (Fin (2 * m + 2)) :=
  Finset.univ.filter (fun i => ν i = i)

@[simp] theorem mem_uncov {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} {i : Fin (2 * m + 2)} :
    i ∈ uncov ν ↔ ν i = i := by
  simp [uncov]

/-- The identity is a matching of `G` (the empty matching). -/
private theorem matching_id (p : CompleteProfile (2 * m + 2)) :
    GM p (fun k : Fin (2 * m + 2) => k) :=
  ⟨fun _ => rfl, fun _ => Or.inl rfl⟩

/-- An edge between two agents that the matching `ν` does not cover can be added to `ν`. -/
private theorem matching_addEdge {p : CompleteProfile (2 * m + 2)}
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (h : GM p ν) {i j : Fin (2 * m + 2)}
    (hi : ν i = i) (hj : ν j = j) (hadj : adj p i j) :
    GM p (fun k => if k = i then j else if k = j then i else ν k) := by
  have hij : i ≠ j := adj_ne hadj
  refine ⟨fun k => ?_, fun k => ?_⟩
  · by_cases hki : k = i
    · subst hki
      simp [hij.symm]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
      · have h1 : ν k ≠ i := fun e => hki (by rw [← h.1 k, e, hi])
        have h2 : ν k ≠ j := fun e => hkj (by rw [← h.1 k, e, hj])
        simp [hki, hkj, h1, h2, h.1 k]
  · by_cases hki : k = i
    · subst hki
      right
      simpa using hadj
    · by_cases hkj : k = j
      · subst hkj
        right
        simpa [hki] using adj_symm hadj
      · simp only [if_neg hki, if_neg hkj]
        exact h.2 k

/-- A matching of `G` extends to a maximal matching. -/
theorem exists_maximal_extension {p : CompleteProfile (2 * m + 2)}
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (h : GM p ν) :
    ∃ ν', Maximal p ν' ∧ ∀ i, ν i ≠ i → ν' i = ν i := by
  classical
  suffices H : ∀ n, ∀ ν' : Fin (2 * m + 2) → Fin (2 * m + 2), (uncov ν').card = n → GM p ν' →
      (∀ i, ν i ≠ i → ν' i = ν i) → ∃ ν'', Maximal p ν'' ∧ ∀ i, ν i ≠ i → ν'' i = ν i from
    H _ ν rfl h (fun _ _ => rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ν' hcard hGM hext
    by_cases hmax : ∀ i j, ν' i = i → ν' j = j → ¬ adj p i j
    · exact ⟨ν', ⟨hGM, hmax⟩, hext⟩
    · push_neg at hmax
      obtain ⟨i, j, hi, hj, hadj⟩ := hmax
      have hij : i ≠ j := adj_ne hadj
      refine ih _ ?_ (fun k => if k = i then j else if k = j then i else ν' k) rfl
        (matching_addEdge hGM hi hj hadj) ?_
      · rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨i, by simp [hi], by simp [hij.symm]⟩
        · intro k hk
          rw [mem_uncov] at hk ⊢
          by_cases hki : k = i
          · subst hki
            exact hi
          · by_cases hkj : k = j
            · subst hkj
              exact hj
            · simpa [hki, hkj] using hk
      · intro k hk
        have hk' : ν' k = ν k := hext k hk
        have hki : k ≠ i := by
          rintro rfl
          exact hk (hk'.symm.trans hi)
        have hkj : k ≠ j := by
          rintro rfl
          exact hk (hk'.symm.trans hj)
        simp [hki, hkj, hk']

theorem exists_maximal (p : CompleteProfile (2 * m + 2)) : ∃ ν, Maximal p ν := by
  obtain ⟨ν, hν, -⟩ := exists_maximal_extension (matching_id p)
  exact ⟨ν, hν⟩

/-- A maximal matching that contains a given edge. -/
theorem exists_maximal_edge {p : CompleteProfile (2 * m + 2)} {a b : Fin (2 * m + 2)}
    (h : adj p a b) : ∃ ν, Maximal p ν ∧ ν a = b := by
  have hab : a ≠ b := adj_ne h
  obtain ⟨ν, hν, hext⟩ := exists_maximal_extension (matching_addEdge (matching_id p) rfl rfl h)
  refine ⟨ν, hν, ?_⟩
  have := hext a (by simp [hab.symm])
  simpa using this

/-- A maximal matching that contains two given disjoint edges. -/
theorem exists_maximal_two_edges {p : CompleteProfile (2 * m + 2)} {a b c d : Fin (2 * m + 2)}
    (h1 : adj p a b) (h2 : adj p c d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ ν, Maximal p ν ∧ ν a = b ∧ ν c = d := by
  have hab : a ≠ b := adj_ne h1
  have hcd : c ≠ d := adj_ne h2
  have hG1 := matching_addEdge (matching_id p) rfl rfl h1
  have hG2 := matching_addEdge hG1 (i := c) (j := d) (by simp [hac.symm, hbc.symm])
    (by simp [had.symm, hbd.symm]) h2
  obtain ⟨ν, hν, hext⟩ := exists_maximal_extension hG2
  refine ⟨ν, hν, ?_, ?_⟩
  · have := hext a (by simp [hac, had, hab.symm])
    simpa [hac, had] using this
  · have := hext c (by simp [hcd.symm])
    simpa using this

/-- The number of agents that a matching does not cover is even. -/
theorem GM.even_uncov {p : CompleteProfile (2 * m + 2)} {ν : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (h : GM p ν) : Even (uncov ν).card := by
  classical
  -- the covered agents: `ν` is an involution of this set with no fixed point
  have hzero : ∑ _i ∈ (uncov ν)ᶜ, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun a _ => ν a) (fun a _ => ?_) (fun a ha _ => ?_)
      (fun a ha => ?_) (fun a _ => h.1 a)
    · decide
    · simpa using ha
    · rw [Finset.mem_compl, mem_uncov] at ha ⊢
      rw [h.1 a]
      exact fun e => ha e.symm
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even] at hzero
  obtain ⟨k, hk⟩ := hzero
  have hsum := Finset.card_add_card_compl (uncov ν)
  rw [Fintype.card_fin] at hsum
  exact ⟨m + 1 - k, by omega⟩

/-- **Core of Lemma E2.** Let `ν` be a maximal matching of `G` and `P` a perfect pairing of the
agents that `ν` does not cover. If, for each such agent `i` that `P` matches to its last choice,
the agent `x i` is covered by `ν` or is content for `i`, then `ν ∪ P` is `m`-stable. -/
theorem stable_of_pairing {p : CompleteProfile (2 * m + 2)}
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (hν : Maximal p ν)
    {P : Fin (2 * m + 2) → Fin (2 * m + 2)} (hP : IsPairing (uncov ν) P)
    (hgood : ∀ i, ν i = i → p.partnerRank i (P i) = 2 * m + 1 →
      ν (x p i) ≠ x p i ∨
        p.partnerRank (x p i) (P (x p i)) < p.partnerRank (x p i) i + m) :
    ∃ μ, PM μ ∧ MStable p μ := by
  classical
  obtain ⟨⟨hinv, hedge⟩, hmax⟩ := hν
  have hrank : ∀ i, ν i ≠ i → p.partnerRank i (ν i) ≤ m :=
    fun i hi => ((hedge i).resolve_left hi).1
  have hPM : PM (fun i => if i ∈ uncov ν then P i else ν i) := by
    refine PM.glue (uncov ν) (fun i hi => ⟨?_, hP.1 i, (hP.2 i).2 hi⟩) (fun i hi => ?_)
    · refine (hP.2 (P i)).1 ?_
      rw [hP.1 i]
      exact fun e => (hP.2 i).2 hi e.symm
    rw [mem_uncov] at hi
    refine ⟨?_, hinv i, hi⟩
    rw [mem_uncov, hinv i]
    exact fun e => hi e.symm
  have hμW : ∀ i, ν i = i → (if i ∈ uncov ν then P i else ν i) = P i :=
    fun i hi => if_pos (mem_uncov.2 hi)
  have hμN : ∀ i, ν i ≠ i → (if i ∈ uncov ν then P i else ν i) = ν i :=
    fun i hi => if_neg (fun e => hi (mem_uncov.1 e))
  refine ⟨_, hPM, mstable_of hPM (fun i j hadj _ => ?_) (fun i hi => ?_)⟩
  · by_cases hi : ν i = i
    · by_cases hj : ν j = j
      · exact absurd hadj (hmax i j hi hj)
      · right
        rw [hμN j hj]
        have h1 := hrank j hj
        have h2 := rank_pos p j i
        omega
    · left
      rw [hμN i hi]
      have h1 := hrank i hi
      have h2 := rank_pos p i j
      omega
  · by_cases hiW : ν i = i
    · rw [hμW i hiW] at hi
      by_cases hq : ν (x p i) = x p i
      · rw [hμW _ hq]
        exact (hgood i hiW hi).resolve_left (not_not.2 hq)
      · rw [hμN _ hq]
        have h1 := hrank _ hq
        have h2 := rank_pos p (x p i) i
        omega
    · rw [hμN i hiW] at hi
      have h1 := hrank i hiW
      omega

end Roommates.Even
