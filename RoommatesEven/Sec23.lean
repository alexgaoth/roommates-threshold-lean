import RoommatesEven.ResidualBasic

/-!
# Sections 2 and 3: Corollary V, Lemma RB, property (*)
-/

namespace Roommates.Even

variable {m : ℕ}

namespace Residual

variable {p : CompleteProfile (2 * m + 2)} {v : Fin (2 * m + 2)}
  {I' : Finset (Fin (2 * m + 2))}

/-! ### The matching `{uv, yw}` of the special agents `u, y, v, w` -/

/-- The perfect matching `{uv, yw}` of the set `{u, y, v, w}`. -/
private def sec23Sig (u y v w : Fin (2 * m + 2)) : Fin (2 * m + 2) → Fin (2 * m + 2) :=
  fun i => if i = u then v else if i = v then u else if i = y then w else if i = w then y else i

private theorem sec23Sig_u (u y v w : Fin (2 * m + 2)) : sec23Sig u y v w u = v := by
  simp [sec23Sig]

private theorem sec23Sig_v {u y v w : Fin (2 * m + 2)} (h : v ≠ u) :
    sec23Sig u y v w v = u := by
  simp [sec23Sig, h]

private theorem sec23Sig_y {u y v w : Fin (2 * m + 2)} (h1 : y ≠ u) (h2 : y ≠ v) :
    sec23Sig u y v w y = w := by
  simp [sec23Sig, h1, h2]

private theorem sec23Sig_w {u y v w : Fin (2 * m + 2)} (h1 : w ≠ u) (h2 : w ≠ v) (h3 : w ≠ y) :
    sec23Sig u y v w w = y := by
  simp [sec23Sig, h1, h2, h3]

/-- The matching `{uv, yw} ∪ Q ∪ P` of the hand proof (`uy` an edge of `G`, `w ∈ I'`, `P` a
pairing of `I' - w`). No `m`-stable perfect matching exists, so the conditions (a) and (b) of
Lemma E1 cannot both hold. The conditions are reduced here to the ones that are not automatic:
`ha` (the edge `uy`), `hby` (`y` is not last-matched), `hbu` (if `u` is last-matched) and `hbv`
(if `v` is last-matched and `x v = y`). -/
private theorem sec23_core (h : Residual p v I') (hm : 3 ≤ m) {u y w : Fin (2 * m + 2)}
    (huy : adj p u y) (hw : w ∈ I')
    {P : Fin (2 * m + 2) → Fin (2 * m + 2)} (hP : IsPairing (I'.erase w) P)
    (ha : p.partnerRank u v < p.partnerRank u y + m ∨
      p.partnerRank y w < p.partnerRank y u + m)
    (hby : p.partnerRank y w ≠ 2 * m + 1)
    (hbu : p.partnerRank u v = 2 * m + 1 →
      (x p u = w → p.partnerRank w y < p.partnerRank w u + m) ∧
      (x p u ∈ I' → x p u ≠ w →
        p.partnerRank (x p u) (P (x p u)) < p.partnerRank (x p u) u + m))
    (hbv : p.partnerRank v u = 2 * m + 1 → x p v = y →
      p.partnerRank y w < p.partnerRank y v + m) :
    False := by
  obtain ⟨ν, hν, hνu⟩ := exists_maximal_edge huy
  have hνy : ν y = u := by rw [← hνu]; exact hν.1.1 u
  have huy' : u ≠ y := adj_ne huy
  have huv : u ≠ v := h.ne_v_of_adj huy
  have hyv : y ≠ v := h.ne_v_of_adj (adj_symm huy)
  have huI : u ∉ I' := h.notMem_of_adj huy
  have hyI : y ∉ I' := h.notMem_of_adj (adj_symm huy)
  have hvI : v ∉ I' := h.fplus.v_notMem
  have huw : u ≠ w := fun e => huI (by rw [e]; exact hw)
  have hyw : y ≠ w := fun e => hyI (by rw [e]; exact hw)
  have hvw : v ≠ w := fun e => hvI (by rw [e]; exact hw)
  have hwv : p.partnerRank w v = 2 * m + 1 := h.fplus.last w hw
  have sU : sec23Sig u y v w u = v := sec23Sig_u u y v w
  have sV : sec23Sig u y v w v = u := sec23Sig_v (Ne.symm huv)
  have sY : sec23Sig u y v w y = w := sec23Sig_y (Ne.symm huy') hyv
  have sW : sec23Sig u y v w w = y :=
    sec23Sig_w (Ne.symm huw) (Ne.symm hvw) (Ne.symm hyw)
  refine h.stable_build hν hw hP {u, y, v, w} (sec23Sig u y v w) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · -- the only agent of `I'` in `S` is `w`
    intro i hi hiI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with e | e | e | e
    · rw [e] at hiI; exact absurd hiI huI
    · rw [e] at hiI; exact absurd hiI hyI
    · rw [e] at hiI; exact absurd hiI hvI
    · exact e
  · -- the other agents of `S` are a union of pairs of `ν`
    intro i hi hiv hiw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with e | e | e | e
    · rw [e, hνu]; simp
    · rw [e, hνy]; simp
    · exact absurd e hiv
    · exact absurd e hiw
  · -- `σ` is a perfect matching of `S`
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with e | e | e | e
    · rw [e, sU, sV]; exact ⟨by simp, rfl, Ne.symm huv⟩
    · rw [e, sY, sW]; exact ⟨by simp, rfl, Ne.symm hyw⟩
    · rw [e, sV, sU]; exact ⟨by simp, rfl, huv⟩
    · rw [e, sW, sY]; exact ⟨by simp, rfl, hyw⟩
  · -- (a): the only edge inside `S` is `uy`
    intro i hi j hj hadj _
    have hi1 : i ≠ v := h.ne_v_of_adj hadj
    have hi2 : i ∉ I' := h.notMem_of_adj hadj
    have hj1 : j ≠ v := h.ne_v_of_adj (adj_symm hadj)
    have hj2 : j ∉ I' := h.notMem_of_adj (adj_symm hadj)
    have hij : i ≠ j := adj_ne hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    have hi' : i = u ∨ i = y := by
      rcases hi with e | e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e hi1
      · exact absurd (by rw [e]; exact hw) hi2
    have hj' : j = u ∨ j = y := by
      rcases hj with e | e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e hj1
      · exact absurd (by rw [e]; exact hw) hj2
    rcases hi' with ei | ei <;> rcases hj' with ej | ej
    · exact absurd (ei.trans ej.symm) hij
    · rw [ei, ej, sU, sY]; exact ha
    · rw [ei, ej, sY, sU]; exact ha.symm
    · exact absurd (ei.trans ej.symm) hij
  · -- (b)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with e | e | e | e
    · -- `i = u`
      rw [e, sU]
      intro hl
      obtain ⟨h1, h2⟩ := hbu hl
      refine ⟨fun hxS => ?_, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
      have hx := rank_x p u
      rcases hxS with e' | e' | e' | e'
      · exact absurd e' (x_ne p u)
      · rw [e'] at hx
        have := huy.1
        exfalso; omega
      · rw [e'] at hx
        exfalso; omega
      · rw [e', sW]; exact h1 e'
    · -- `i = y`
      rw [e, sY]
      intro hl
      exact absurd hl hby
    · -- `i = v`
      rw [e, sV]
      intro hl
      refine ⟨fun hxS => ?_, fun hxI _ => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        have hx := rank_x p v
        rcases hxS with e' | e' | e' | e'
        · rw [e'] at hx
          exfalso; omega
        · rw [e', sY]; exact hbv hl e'
        · exact absurd e' (x_ne p v)
        · rw [e', sW]
          have := rank_le p w y
          omega
      · have h1 := h.fplus.last _ hxI
        have h2 := rank_le p (x p v) (P (x p v))
        omega
    · -- `i = w`
      rw [e, sW]
      intro hl
      exact absurd (rank_inj p (hl.trans hwv.symm)) hyv

/-! ### Section 2: Corollary V -/

/-- If `u` ranks `v` less than `m` positions after its neighbour `y`, then `l v = u`, and `y`
ranks `v` less than `m` positions after `u`. -/
private theorem sec23_corV_aux (h : Residual p v I') (hm : 3 ≤ m) {u y : Fin (2 * m + 2)}
    (huy : adj p u y) (hlt : p.partnerRank u v < p.partnerRank u y + m) :
    p.partnerRank v u = 2 * m + 1 ∧ p.partnerRank y v < p.partnerRank y u + m := by
  have hyI : y ∉ I' := h.notMem_of_adj (adj_symm huy)
  have key : ∀ w ∈ I', p.partnerRank y w ≠ 2 * m + 1 →
      p.partnerRank v u = 2 * m + 1 ∧ p.partnerRank y v + m ≤ p.partnerRank y w := by
    intro w hw hyw
    obtain ⟨P, hP⟩ := h.exists_pairing_erase hw
    by_contra hcon
    refine sec23_core h hm huy hw hP (Or.inl hlt) hyw (fun hl => ?_) (fun hl _ => ?_)
    · have := huy.1
      exfalso; omega
    · by_contra h3
      exact hcon ⟨hl, by omega⟩
  have hcard : 3 ≤ I'.card := h.three_le_card (by omega)
  have hcard2 : 1 < (I'.erase (l p y)).card := by
    have := Finset.pred_card_le_card_erase (s := I') (a := l p y)
    omega
  obtain ⟨w1, hw1, w2, hw2, hne⟩ := Finset.one_lt_card.1 hcard2
  rw [Finset.mem_erase] at hw1 hw2
  have hr1 : p.partnerRank y w1 ≠ 2 * m + 1 := fun e => hw1.1 (eq_l p e)
  have hr2 : p.partnerRank y w2 ≠ 2 * m + 1 := fun e => hw2.1 (eq_l p e)
  obtain ⟨hv, hk1⟩ := key w1 hw1.2 hr1
  obtain ⟨_, hk2⟩ := key w2 hw2.2 hr2
  have hy1 : w1 ≠ y := fun e => hyI (by rw [← e]; exact hw1.2)
  have hy2 : w2 ≠ y := fun e => hyI (by rw [← e]; exact hw2.2)
  have hl1 := rank_le_of_ne p hy1
  have hl2 := rank_le_of_ne p hy2
  have hne' := rank_ne p (i := y) hne
  have hpos := rank_pos p y u
  exact ⟨hv, by omega⟩

/-- **Corollary V.** For each edge `uy` of `G`, the agent `u` ranks `v` at least `m` positions
after `y`. -/
theorem corV (h : Residual p v I') (hm : 3 ≤ m) {u y : Fin (2 * m + 2)} (huy : adj p u y) :
    p.partnerRank u y + m ≤ p.partnerRank u v := by
  by_contra hcon
  have hlt : p.partnerRank u v < p.partnerRank u y + m := by omega
  obtain ⟨h1, h2⟩ := sec23_corV_aux h hm huy hlt
  obtain ⟨h3, _⟩ := sec23_corV_aux h hm (adj_symm huy) h2
  exact adj_ne huy (rank_inj p (h1.trans h3.symm))

/-! ### Section 3: Lemma RB and property (*) -/

/-- **Lemma RB.** -/
theorem lemmaRB (h : Residual p v I') (hm : 3 ≤ m) {u y w : Fin (2 * m + 2)}
    (huy : adj p u y) (hw : w ∈ I')
    (hC1 : p.partnerRank y w < p.partnerRank y u + m) :
    p.partnerRank u v = 2 * m + 1 ∧ p.partnerRank u w = m + 1 ∧ p.partnerRank w u ≤ m ∧
      p.partnerRank w u + m ≤ p.partnerRank w y := by
  have huI : u ∉ I' := h.notMem_of_adj huy
  have hyI : y ∉ I' := h.notMem_of_adj (adj_symm huy)
  have hyv : y ≠ v := h.ne_v_of_adj (adj_symm huy)
  have huw : u ≠ w := fun e => huI (by rw [e]; exact hw)
  have hyw : y ≠ w := fun e => hyI (by rw [e]; exact hw)
  have hwv : p.partnerRank w v = 2 * m + 1 := h.fplus.last w hw
  -- the pairing of `I' - w`, with the target `x u` if `x u ∈ I' - w`
  have hPex : ∃ P, IsPairing (I'.erase w) P ∧ (x p u ∈ I' → x p u ≠ w →
      p.partnerRank (x p u) (P (x p u)) < p.partnerRank (x p u) u + m) := by
    by_cases hq : x p u ∈ I' ∧ x p u ≠ w
    · obtain ⟨P, hP, hPt⟩ := h.exists_pairing_target (by omega) hw hq.1 hq.2
      refine ⟨P, hP, fun _ _ => ?_⟩
      have h1 := rank_pos p (x p u) u
      rcases hPt with e | ⟨e1, e2⟩
      · omega
      · have := rank_ne p (i := x p u) huw
        omega
    · obtain ⟨P, hP⟩ := h.exists_pairing_erase hw
      exact ⟨P, hP, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
  obtain ⟨P, hP, hPt⟩ := hPex
  have key : p.partnerRank u v = 2 * m + 1 ∧ x p u = w ∧
      p.partnerRank w u + m ≤ p.partnerRank w y := by
    by_contra hcon
    refine sec23_core h hm huy hw hP (Or.inr hC1) ?_ (fun hl => ⟨fun e => ?_, hPt⟩)
      (fun _ _ => ?_)
    · have := huy.2
      omega
    · by_contra h3
      exact hcon ⟨hl, e, by omega⟩
    · have := h.corV hm (adj_symm huy)
      omega
  obtain ⟨k1, k2, k3⟩ := key
  have hx := rank_x p u
  rw [k2] at hx
  have h1 := rank_le_of_ne p hyw
  have h2 : p.partnerRank w y ≠ p.partnerRank w v := rank_ne p hyv
  exact ⟨k1, hx, by omega, k3⟩

/-- **Property (*).** -/
theorem star (h : Residual p v I') (hm : 3 ≤ m) {u y w : Fin (2 * m + 2)}
    (huy : adj p u y) (hw : w ∈ I')
    (hC1 : p.partnerRank y w < p.partnerRank y u + m) :
    (∀ y', adj p u y' → y' = y) ∧ (∀ u', adj p y u' → u' = u) ∧
      p.partnerRank u y = 1 ∧ p.partnerRank u v = 2 * m + 1 ∧ p.partnerRank u w = m + 1 ∧
      p.partnerRank w u ≤ m ∧ p.partnerRank w u + m ≤ p.partnerRank w y := by
  obtain ⟨h1, h2, h3, h4⟩ := h.lemmaRB hm huy hw hC1
  -- `f u = y`
  have hf : p.partnerRank u y = 1 := by
    have hpos := rank_pos p u y
    by_contra hne
    have hlt : p.partnerRank u w < p.partnerRank u y + m := by omega
    obtain ⟨_, _, h7, _⟩ := h.lemmaRB hm (adj_symm huy) hw hlt
    have := rank_pos p w u
    omega
  -- `y` is the only neighbour of `u`
  have hdeg : ∀ y', adj p u y' → y' = y := by
    intro y' hy'
    by_contra hne
    have hr := rank_ne p (i := u) hne
    have hpos := rank_pos p u y'
    have hlt : p.partnerRank u w < p.partnerRank u y' + m := by omega
    obtain ⟨_, _, _, h8⟩ := h.lemmaRB hm (adj_symm hy') hw hlt
    have := rank_pos p w y'
    omega
  exact ⟨hdeg, h.deg_one_symm huy hdeg, hf, h1, h2, h3, h4⟩

end Residual

end Roommates.Even
