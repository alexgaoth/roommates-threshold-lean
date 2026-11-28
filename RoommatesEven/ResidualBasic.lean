import RoommatesEven.Reduction

/-!
# The residual case: basic facts and the matching builder
-/

namespace Roommates.Even

variable {m : ℕ}

namespace Residual

variable {p : CompleteProfile (2 * m + 2)} {v : Fin (2 * m + 2)}
  {I' : Finset (Fin (2 * m + 2))}

theorem not_iso_iff (h : Residual p v I') {i : Fin (2 * m + 2)} :
    ¬ Iso p i ↔ (i ≠ v ∧ i ∉ I') := by
  rw [← h.iso i, not_or]

theorem ne_v_of_adj (h : Residual p v I') {i j : Fin (2 * m + 2)} (hadj : adj p i j) :
    i ≠ v := by
  have hni : ¬ Iso p i := fun hi => hi j hadj
  exact (h.not_iso_iff.1 hni).1

theorem notMem_of_adj (h : Residual p v I') {i j : Fin (2 * m + 2)} (hadj : adj p i j) :
    i ∉ I' := by
  have hni : ¬ Iso p i := fun hi => hi j hadj
  exact (h.not_iso_iff.1 hni).2

/-- `|I'|` is odd. -/
theorem odd_card (h : Residual p v I') : Odd I'.card := by
  obtain ⟨ν, hν⟩ := exists_maximal p
  have hu : uncov ν = insert v I' := by
    ext i
    rw [mem_uncov, Finset.mem_insert]
    exact h.rm ν hν i
  have he : Even (uncov ν).card := hν.1.even_uncov
  rw [hu, Finset.card_insert_of_notMem h.fplus.v_notMem] at he
  obtain ⟨k, hk⟩ := he
  exact ⟨k - 1, by omega⟩

theorem three_le_card (hm : 1 ≤ m) (h : Residual p v I') : 3 ≤ I'.card :=
  h.fplus.three_le_card hm

/-- A maximal matching of `G` matches each agent of `J` along an edge of `G`. -/
theorem maximal_adj (h : Residual p v I') {ν : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (hν : Maximal p ν) {i : Fin (2 * m + 2)} (hi : i ≠ v) (hi' : i ∉ I') : adj p i (ν i) := by
  have hne : ν i ≠ i := by
    intro e
    rcases (h.rm ν hν i).1 e with h1 | h1
    · exact hi h1
    · exact hi' h1
  rcases hν.1.2 i with h1 | h1
  · exact absurd h1 hne
  · exact h1

theorem maximal_fix (h : Residual p v I') {ν : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (hν : Maximal p ν) {i : Fin (2 * m + 2)} (hi : i = v ∨ i ∈ I') : ν i = i :=
  (h.rm ν hν i).2 hi

/-- If `u` has the one neighbour `y`, then `y` has the one neighbour `u`. -/
theorem deg_one_symm (h : Residual p v I') {u y : Fin (2 * m + 2)} (huy : adj p u y)
    (hu : ∀ y', adj p u y' → y' = y) : ∀ u', adj p y u' → u' = u := by
  intro u' hyu'
  obtain ⟨ν, hν, hνy⟩ := exists_maximal_edge hyu'
  have hu1 : adj p u (ν u) := h.maximal_adj hν (h.ne_v_of_adj huy) (h.notMem_of_adj huy)
  have h2 : ν u = y := hu _ hu1
  have h3 : ν y = u := by
    rw [← h2]
    exact hν.1.1 u
  exact hνy.symm.trans h3

theorem exists_pairing_erase (h : Residual p v I') {w : Fin (2 * m + 2)} (hw : w ∈ I') :
    ∃ P, IsPairing (I'.erase w) P := by
  apply exists_pairing
  rw [Finset.card_erase_of_mem hw]
  obtain ⟨k, hk⟩ := h.odd_card
  exact ⟨k, by omega⟩

/-- A pairing of `I' - w` with the target `q`: the partner of `q` is its first choice, or it is
`x q` and the first choice of `q` is `w`. -/
theorem exists_pairing_target (hm : 1 ≤ m) (h : Residual p v I') {w q : Fin (2 * m + 2)}
    (hw : w ∈ I') (hq : q ∈ I') (hqw : q ≠ w) :
    ∃ P, IsPairing (I'.erase w) P ∧
      (p.partnerRank q (P q) = 1 ∨
        (p.partnerRank q (P q) = m + 1 ∧ p.partnerRank q w = 1)) := by
  have hev : Even (I'.erase w).card := by
    rw [Finset.card_erase_of_mem hw]
    obtain ⟨k, hk⟩ := h.odd_card
    exact ⟨k, by omega⟩
  have hqm : q ∈ I'.erase w := Finset.mem_erase.2 ⟨hqw, hq⟩
  have hu : f p q ∈ I' := (h.fplus.f_mem hq).1
  by_cases huw : f p q = w
  · have hr : p.partnerRank q w = 1 := by
      rw [← huw]
      exact rank_f p q
    have hz : x p q ∈ I' := h.fplus.x_mem q hq
    have hzw : x p q ≠ w := by
      intro e
      have hx := rank_x p q
      rw [e] at hx
      omega
    obtain ⟨P, hP, hPq⟩ := exists_pairing_with (I'.erase w) hev hqm
      (Finset.mem_erase.2 ⟨hzw, hz⟩) (Ne.symm (x_ne p q))
    refine ⟨P, hP, Or.inr ⟨?_, hr⟩⟩
    rw [hPq]
    exact rank_x p q
  · obtain ⟨P, hP, hPq⟩ := exists_pairing_with (I'.erase w) hev hqm
      (Finset.mem_erase.2 ⟨huw, hu⟩) (Ne.symm (f_ne p q))
    refine ⟨P, hP, Or.inl ?_⟩
    rw [hPq]
    exact rank_f p q

/-- **Matching builder.** `ν` is a maximal matching of `G`, `P` a pairing of `I' - w`, and `σ`
a perfect matching of a set `S` of "special" agents. `S` contains `v` and `w`, no other agent
of `I'`, and its other agents are a union of pairs of `ν`. Then the union is a perfect
matching. -/
theorem build (h : Residual p v I') {ν : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (hν : Maximal p ν) {w : Fin (2 * m + 2)} (hw : w ∈ I')
    {P : Fin (2 * m + 2) → Fin (2 * m + 2)} (hP : IsPairing (I'.erase w) P)
    (S : Finset (Fin (2 * m + 2))) (σ : Fin (2 * m + 2) → Fin (2 * m + 2))
    (hvS : v ∈ S) (hwS : w ∈ S) (hSI : ∀ i ∈ S, i ∈ I' → i = w)
    (hSν : ∀ i ∈ S, i ≠ v → i ≠ w → ν i ∈ S)
    (hσ : ∀ i ∈ S, σ i ∈ S ∧ σ (σ i) = i ∧ σ i ≠ i) :
    ∃ μ, PM μ ∧ (∀ i ∈ S, μ i = σ i) ∧ (∀ i ∈ I', i ≠ w → μ i = P i) ∧
      (∀ i, i ∉ S → i ∉ I' → μ i = ν i ∧ adj p i (ν i)) := by
  have hτ : ∀ i, i ∉ S →
      (fun i => if i ∈ I' then P i else ν i) i ∉ S ∧
      (fun i => if i ∈ I' then P i else ν i) ((fun i => if i ∈ I' then P i else ν i) i) = i ∧
      (fun i => if i ∈ I' then P i else ν i) i ≠ i := by
    intro i hiS
    by_cases hiI : i ∈ I'
    · have hiw : i ≠ w := fun e => hiS (e ▸ hwS)
      have him : i ∈ I'.erase w := Finset.mem_erase.2 ⟨hiw, hiI⟩
      obtain ⟨hPw, hPI⟩ := Finset.mem_erase.1 (hP.mem him)
      have e1 : (if i ∈ I' then P i else ν i) = P i := if_pos hiI
      have e2 : (if P i ∈ I' then P (P i) else ν (P i)) = P (P i) := if_pos hPI
      simp only [e1, e2]
      refine ⟨fun hS => hPw (hSI _ hS hPI), hP.1 i, (hP.2 i).2 him⟩
    · have hiv : i ≠ v := fun e => hiS (e ▸ hvS)
      have hadj : adj p i (ν i) := h.maximal_adj hν hiv hiI
      have hadj' : adj p (ν i) i := adj_symm hadj
      have hνI : ν i ∉ I' := h.notMem_of_adj hadj'
      have hνv : ν i ≠ v := h.ne_v_of_adj hadj'
      have e1 : (if i ∈ I' then P i else ν i) = ν i := if_neg hiI
      have e2 : (if ν i ∈ I' then P (ν i) else ν (ν i)) = ν (ν i) := if_neg hνI
      simp only [e1, e2]
      refine ⟨?_, hν.1.1 i, (adj_ne hadj).symm⟩
      intro hS
      have hνw : ν i ≠ w := fun e => hνI (e ▸ hw)
      have hmem := hSν _ hS hνv hνw
      rw [hν.1.1 i] at hmem
      exact hiS hmem
  refine ⟨fun i => if i ∈ S then σ i else (fun i => if i ∈ I' then P i else ν i) i,
    PM.glue S hσ hτ, ?_, ?_, ?_⟩
  · intro i hi
    exact if_pos hi
  · intro i hiI hiw
    have hiS : i ∉ S := fun hS => hiw (hSI i hS hiI)
    simp only [if_neg hiS, if_pos hiI]
  · intro i hiS hiI
    have hiv : i ≠ v := fun e => hiS (e ▸ hvS)
    refine ⟨?_, h.maximal_adj hν hiv hiI⟩
    simp only [if_neg hiS, if_neg hiI]

/-- **Stability of a built matching.** In the residual case no `m`-stable perfect matching
exists. So the matching of `build` is not `m`-stable: the conditions (a) and (b) of Lemma E1,
which need a check only on the special agents, cannot both hold. -/
theorem stable_build (h : Residual p v I') {ν : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (hν : Maximal p ν) {w : Fin (2 * m + 2)} (hw : w ∈ I')
    {P : Fin (2 * m + 2) → Fin (2 * m + 2)} (hP : IsPairing (I'.erase w) P)
    (S : Finset (Fin (2 * m + 2))) (σ : Fin (2 * m + 2) → Fin (2 * m + 2))
    (hvS : v ∈ S) (hwS : w ∈ S) (hSI : ∀ i ∈ S, i ∈ I' → i = w)
    (hSν : ∀ i ∈ S, i ≠ v → i ≠ w → ν i ∈ S)
    (hσ : ∀ i ∈ S, σ i ∈ S ∧ σ (σ i) = i ∧ σ i ≠ i)
    (ha : ∀ i ∈ S, ∀ j ∈ S, adj p i j → σ i ≠ j →
      p.partnerRank i (σ i) < p.partnerRank i j + m ∨
        p.partnerRank j (σ j) < p.partnerRank j i + m)
    (hb : ∀ i ∈ S, p.partnerRank i (σ i) = 2 * m + 1 →
      (x p i ∈ S → p.partnerRank (x p i) (σ (x p i)) < p.partnerRank (x p i) i + m) ∧
      (x p i ∈ I' → x p i ≠ w →
        p.partnerRank (x p i) (P (x p i)) < p.partnerRank (x p i) i + m)) :
    False := by
  obtain ⟨μ, hμ, hμS, hμI, hμJ⟩ := h.build hν hw hP S σ hvS hwS hSI hSν hσ
  refine h.bad ⟨μ, hμ, mstable_of hμ ?_ ?_⟩
  · -- condition (a)
    intro i j hij hne
    have hiI : i ∉ I' := h.notMem_of_adj hij
    have hjI : j ∉ I' := h.notMem_of_adj (adj_symm hij)
    by_cases hiS : i ∈ S
    · by_cases hjS : j ∈ S
      · rw [hμS i hiS] at hne
        rw [hμS i hiS, hμS j hjS]
        exact ha i hiS j hjS hij hne
      · right
        obtain ⟨e, had⟩ := hμJ j hjS hjI
        rw [e]
        have h1 := had.1
        have h2 := rank_pos p j i
        omega
    · left
      obtain ⟨e, had⟩ := hμJ i hiS hiI
      rw [e]
      have h1 := had.1
      have h2 := rank_pos p i j
      omega
  · -- condition (b)
    intro i hi
    have hiS : i ∈ S := by
      by_contra hiS
      by_cases hiI : i ∈ I'
      · have hiw : i ≠ w := fun e => hiS (e ▸ hwS)
        have e := hμI i hiI hiw
        have hPI : P i ∈ I' :=
          (Finset.mem_erase.1 (hP.mem (Finset.mem_erase.2 ⟨hiw, hiI⟩))).2
        have hlast := h.fplus.last i hiI
        have hv : μ i = v := rank_inj p (hi.trans hlast.symm)
        rw [e] at hv
        exact h.fplus.v_notMem (hv ▸ hPI)
      · obtain ⟨e, had⟩ := hμJ i hiS hiI
        rw [e] at hi
        have h1 := had.1
        omega
    rw [hμS i hiS] at hi
    obtain ⟨hb1, hb2⟩ := hb i hiS hi
    by_cases hqS : x p i ∈ S
    · rw [hμS _ hqS]
      exact hb1 hqS
    · by_cases hqI : x p i ∈ I'
      · have hqw : x p i ≠ w := fun e => hqS (e ▸ hwS)
        rw [hμI _ hqI hqw]
        exact hb2 hqI hqw
      · obtain ⟨e, had⟩ := hμJ _ hqS hqI
        rw [e]
        have h1 := had.1
        have h2 := rank_pos p (x p i) i
        omega

end Residual

end Roommates.Even
