import RoommatesEven.SmallCases

/-!
# Lemma E2: the full star gives structure F+
-/

namespace Roommates.Even

variable {m : ℕ}

/-- A pairing of `W` with two prescribed disjoint pairs `a b` and `c d`. -/
private theorem fullStar_exists_pairing_two {α : Type*} [DecidableEq α] (W : Finset α)
    (h : Even W.card) {a b c d : α} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ P, IsPairing W P ∧ P a = b ∧ P c = d := by
  have hb' : b ∈ W.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h1 : (W.erase a).card = W.card - 1 := Finset.card_erase_of_mem ha
  have h2 : ((W.erase a).erase b).card = (W.erase a).card - 1 := Finset.card_erase_of_mem hb'
  have h3 : 0 < (W.erase a).card := Finset.card_pos.2 ⟨b, hb'⟩
  have heven : Even ((W.erase a).erase b).card := by
    rcases h with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hc' : c ∈ (W.erase a).erase b :=
    Finset.mem_erase.2 ⟨hbc.symm, Finset.mem_erase.2 ⟨hac.symm, hc⟩⟩
  have hd' : d ∈ (W.erase a).erase b :=
    Finset.mem_erase.2 ⟨hbd.symm, Finset.mem_erase.2 ⟨had.symm, hd⟩⟩
  obtain ⟨Q, hQ, hQc⟩ := exists_pairing_with _ heven hc' hd' hcd
  have hQfix : ∀ i, i ∉ (W.erase a).erase b → Q i = i := fun i hi => by
    by_contra hne
    exact hi ((hQ.2 i).1 hne)
  have hQa : Q a = a := hQfix a (fun hmem => (Finset.mem_erase.1 (Finset.mem_erase.1 hmem).2).1 rfl)
  have hQb : Q b = b := hQfix b (fun hmem => (Finset.mem_erase.1 hmem).1 rfl)
  have hQne : ∀ i, i ≠ a → i ≠ b → Q i ≠ a ∧ Q i ≠ b := by
    intro i hia hib
    constructor
    · intro e
      have h4 : Q (Q i) = Q a := by rw [e]
      rw [hQ.1 i, hQa] at h4
      exact hia h4
    · intro e
      have h4 : Q (Q i) = Q b := by rw [e]
      rw [hQ.1 i, hQb] at h4
      exact hib h4
  refine ⟨fun i => if i = a then b else if i = b then a else Q i, ⟨fun i => ?_, fun i => ?_⟩,
    ?_, ?_⟩
  · by_cases hia : i = a
    · simp only [hia, if_true, if_neg hab.symm]
    · by_cases hib : i = b
      · simp only [hib, if_neg hab.symm, if_true]
      · obtain ⟨h5, h6⟩ := hQne i hia hib
        simp only [if_neg hia, if_neg hib, if_neg h5, if_neg h6]
        exact hQ.1 i
  · by_cases hia : i = a
    · simp only [hia, if_true]
      exact ⟨fun _ => ha, fun _ => hab.symm⟩
    · by_cases hib : i = b
      · simp only [hib, if_neg hab.symm, if_true]
        exact ⟨fun _ => hb, fun _ => hab⟩
      · simp only [if_neg hia, if_neg hib]
        rw [hQ.2 i]
        constructor
        · intro hmem
          exact (Finset.mem_erase.1 (Finset.mem_erase.1 hmem).2).2
        · intro hmem
          exact Finset.mem_erase.2 ⟨hib, Finset.mem_erase.2 ⟨hia, hmem⟩⟩
  · simp only [if_true]
  · simp only [if_neg hac.symm, if_neg hbc.symm]
    exact hQc

/-- Because no `m`-stable perfect matching exists, each pairing of the uncovered agents has a
failure: an agent `i` that is matched to its last choice, such that `x i` is not covered and is
not content for `i`. -/
private theorem fullStar_failure {p : CompleteProfile (2 * m + 2)} (hbad : Bad p)
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (hν : Maximal p ν)
    {P : Fin (2 * m + 2) → Fin (2 * m + 2)} (hP : IsPairing (uncov ν) P) :
    ∃ i, ν i = i ∧ p.partnerRank i (P i) = 2 * m + 1 ∧ ν (x p i) = x p i ∧
      p.partnerRank (x p i) i + m ≤ p.partnerRank (x p i) (P (x p i)) := by
  by_contra hno
  apply hbad
  refine stable_of_pairing hν hP (fun i hi hr => ?_)
  by_contra hc
  push_neg at hc
  exact hno ⟨i, hi, hr, hc.1, hc.2⟩

/-- Step 1. In a pairing that matches the centre `v` with `u`, the failure is the agent `u`. -/
private theorem fullStar_step1 (hm : 1 ≤ m) {p : CompleteProfile (2 * m + 2)} (hbad : Bad p)
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (hν : Maximal p ν) {v : Fin (2 * m + 2)}
    (hstar : ∀ u ∈ uncov ν, u ≠ v → l p u = v)
    {u : Fin (2 * m + 2)} (hu : u ∈ uncov ν) (huv : u ≠ v)
    {P : Fin (2 * m + 2) → Fin (2 * m + 2)} (hP : IsPairing (uncov ν) P) (hPv : P v = u) :
    (x p u ∈ uncov ν ∧ x p u ≠ v) ∧
      p.partnerRank (x p u) u + m ≤ p.partnerRank (x p u) (P (x p u)) := by
  obtain ⟨i, hi, hr, hxi, hfail⟩ := fullStar_failure hbad hν hP
  have hrank_last : ∀ w ∈ uncov ν, w ≠ v → p.partnerRank w v = 2 * m + 1 := fun w hw hwv => by
    have h1 := rank_l p w
    rwa [hstar w hw hwv] at h1
  by_cases hiu : i = u
  · rw [hiu] at hxi hfail
    refine ⟨⟨mem_uncov.2 hxi, fun e => ?_⟩, hfail⟩
    have h1 := rank_x p u
    have h2 := hrank_last u hu huv
    rw [e] at h1
    omega
  · exfalso
    by_cases hiv : i = v
    · rw [hiv] at hxi hfail
      have h1 := hrank_last (x p v) (mem_uncov.2 hxi) (x_ne p v)
      have h2 : P (x p v) ≠ x p v := (hP.2 _).2 (mem_uncov.2 hxi)
      have h3 := rank_le_of_ne p h2
      omega
    · have h1 := hrank_last i (mem_uncov.2 hi) hiv
      have h2 : P i = v := rank_inj p (hr.trans h1.symm)
      have h3 : P (P i) = P v := by rw [h2]
      rw [hP.1 i, hPv] at h3
      exact hiu h3

/-- Last part of case (S) of Lemma E2. If all agents not covered by `ν`, except `v`, rank `v`
last, and no `m`-stable perfect matching exists, then the set of these agents has structure
F+ with centre `v`. -/
theorem fplus_of_full_star (hm : 1 ≤ m) {p : CompleteProfile (2 * m + 2)} (hbad : Bad p)
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (hν : Maximal p ν) {v : Fin (2 * m + 2)}
    (hv : v ∈ uncov ν) (hstar : ∀ u ∈ uncov ν, u ≠ v → l p u = v) :
    FPlus p v ((uncov ν).erase v) := by
  have heven : Even (uncov ν).card := GM.even_uncov hν.1
  have hcard : ((uncov ν).erase v).card = (uncov ν).card - 1 := Finset.card_erase_of_mem hv
  have hpos : 0 < (uncov ν).card := Finset.card_pos.2 ⟨v, hv⟩
  have hodd : Odd ((uncov ν).erase v).card := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  -- (F1)
  have hlast : ∀ u ∈ (uncov ν).erase v, p.partnerRank u v = 2 * m + 1 := fun u hu => by
    obtain ⟨huv, huW⟩ := Finset.mem_erase.1 hu
    have h1 := rank_l p u
    rwa [hstar u huW huv] at h1
  -- Step 2 (i): `x` maps `W'` to `W'`.
  have hx : ∀ u ∈ (uncov ν).erase v, x p u ∈ (uncov ν).erase v := fun u hu => by
    obtain ⟨huv, huW⟩ := Finset.mem_erase.1 hu
    obtain ⟨P, hP, hPv⟩ := exists_pairing_with (uncov ν) heven hv huW (Ne.symm huv)
    obtain ⟨⟨h1, h2⟩, -⟩ := fullStar_step1 hm hbad hν hstar huW huv hP hPv
    exact Finset.mem_erase.2 ⟨h2, h1⟩
  -- Step 2 (ii): the inequality (**).
  have hss : ∀ u ∈ (uncov ν).erase v, ∀ z ∈ (uncov ν).erase v, z ≠ u → z ≠ x p u →
      p.partnerRank (x p u) u + m ≤ p.partnerRank (x p u) z := fun u hu z hz hzu hzx => by
    obtain ⟨huv, huW⟩ := Finset.mem_erase.1 hu
    obtain ⟨hzv, hzW⟩ := Finset.mem_erase.1 hz
    obtain ⟨hxv, hxW⟩ := Finset.mem_erase.1 (hx u hu)
    obtain ⟨P, hP, hPv, hPx⟩ := fullStar_exists_pairing_two (uncov ν) heven hv huW hxW hzW
      (Ne.symm huv) (Ne.symm hxv) (Ne.symm hzv) (Ne.symm (x_ne p u)) (Ne.symm hzu) (Ne.symm hzx)
    have h1 := (fullStar_step1 hm hbad hν hstar huW huv hP hPv).2
    rwa [hPx] at h1
  -- Step 3: `x` has no cycle of length 2.
  have hno2 : ∀ u ∈ (uncov ν).erase v, x p (x p u) ≠ u := fun u hu hcyc => by
    obtain ⟨huv, huW⟩ := Finset.mem_erase.1 hu
    have hw := hx u hu
    have hu' : u ∈ ((uncov ν).erase v).erase (x p u) :=
      Finset.mem_erase.2 ⟨Ne.symm (x_ne p u), hu⟩
    have hc1 : (((uncov ν).erase v).erase (x p u)).card = ((uncov ν).erase v).card - 1 :=
      Finset.card_erase_of_mem hw
    have hc2 : ((((uncov ν).erase v).erase (x p u)).erase u).card =
        (((uncov ν).erase v).erase (x p u)).card - 1 := Finset.card_erase_of_mem hu'
    have hc3 : 0 < (((uncov ν).erase v).erase (x p u)).card := Finset.card_pos.2 ⟨u, hu'⟩
    have hc4 : 0 < ((((uncov ν).erase v).erase (x p u)).erase u).card := by
      rcases hodd with ⟨k, hk⟩
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.1 hc4
    obtain ⟨hzu, hz⟩ := Finset.mem_erase.1 hz
    obtain ⟨hzw, hz⟩ := Finset.mem_erase.1 hz
    have h := hss (x p u) hw z hz hzw (by rw [hcyc]; exact hzu)
    rw [hcyc, rank_x] at h
    have h2 := rank_le_of_ne p hzu
    have h3 : z = l p u := eq_l p (by omega)
    rw [hstar u huW huv] at h3
    exact (Finset.mem_erase.1 hz).1 h3
  -- Step 4: (F3).
  have hfirst : ∀ u ∈ (uncov ν).erase v, p.partnerRank (x p u) u = 1 := fun u hu => by
    have hw := hx u hu
    have hy := hx (x p u) hw
    have h := hss u hu (x p (x p u)) hy (hno2 u hu) (x_ne p (x p u))
    rw [rank_x] at h
    have h2 := rank_pos p (x p u) u
    omega
  -- Step 5: `x` is a bijection of `W'`.
  have hinj : Set.InjOn (x p) ((uncov ν).erase v : Set (Fin (2 * m + 2))) := by
    intro a ha b hb hab
    have h1 := eq_f p (hfirst a ha)
    have h2 := eq_f p (hfirst b hb)
    exact h1.trans ((congrArg (f p) hab).trans h2.symm)
  have himg : ((uncov ν).erase v).image (x p) = (uncov ν).erase v := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      exact hx u hu
    · rw [Finset.card_image_of_injOn hinj]
  refine ⟨fun h => (Finset.mem_erase.1 h).1 rfl, ?_, hlast, hx, hfirst, ?_⟩
  · apply Finset.card_pos.1
    rcases hodd with ⟨k, hk⟩
    omega
  · intro w hw z hz hzw hz1
    have hw' : w ∈ ((uncov ν).erase v).image (x p) := by rw [himg]; exact hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw'
    have h1 := hfirst u hu
    have hzu : z ≠ u := fun e => hz1 (by rw [e]; exact h1)
    have h2 := hss u hu z hz hzu hzw
    omega

end Roommates.Even
