import RoommatesEven.Sec23

/-!
# Section 4: Lemma B
-/

namespace Roommates.Even

variable {m : ℕ}

namespace Residual

variable {p : CompleteProfile (2 * m + 2)} {v : Fin (2 * m + 2)}
  {I' : Finset (Fin (2 * m + 2))}

/-- Two edges `se`, `e't` in different components of `G`: there is no edge between `{s, e}` and
`{e', t}`, and the four agents are distinct. -/
private theorem lemB_sep {s e e' t : Fin (2 * m + 2)}
    (hse : adj p s e) (het : adj p e' t) (hcomp : ¬ (G p).Reachable e e') :
    ¬ adj p s e' ∧ ¬ adj p s t ∧ ¬ adj p e e' ∧ ¬ adj p e t ∧
      s ≠ e' ∧ s ≠ t ∧ e ≠ e' ∧ e ≠ t := by
  have r1 : (G p).Reachable e s := ((G_adj p e s).2 (adj_symm hse)).reachable
  have r2 : (G p).Reachable t e' := ((G_adj p t e').2 (adj_symm het)).reachable
  have n1 : ¬ adj p s e' := fun a => hcomp (r1.trans ((G_adj p s e').2 a).reachable)
  have n2 : ¬ adj p s t := fun a => hcomp ((r1.trans ((G_adj p s t).2 a).reachable).trans r2)
  have n3 : ¬ adj p e e' := fun a => hcomp ((G_adj p e e').2 a).reachable
  have n4 : ¬ adj p e t := fun a => hcomp (((G_adj p e t).2 a).reachable.trans r2)
  refine ⟨n1, n2, n3, n4, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact n3 (adj_symm hse)
  · rintro rfl
    exact n4 (adj_symm hse)
  · rintro rfl
    exact n4 het
  · rintro rfl
    exact n3 (adj_symm het)

/-- The matching `s ↔ v`, `e ↔ e'`, `t ↔ w` of the special agents. -/
private def lemB_sig (s e e' t v w : Fin (2 * m + 2)) (i : Fin (2 * m + 2)) : Fin (2 * m + 2) :=
  if i = s then v else if i = v then s else if i = e then e' else if i = e' then e
  else if i = t then w else if i = w then t else i

/-- **The matching `M1(w)`**: `s ↔ v`, `e ↔ e'`, `t ↔ w`, a maximal matching of `G` on the other
agents of `J`, the pairing `P` on `I' - w`. It is `m`-stable (which is impossible in the residual
case) when: `t` is not last-matched, `t` is content for `v`, and, if `s` is last-matched, the
agent `x s` is content for `s`. The matching `M2(w)` is `M1(w)` for `(t, e', e, s)`. -/
private theorem lemB_m1 (h : Residual p v I') (hm : 3 ≤ m) {s e e' t : Fin (2 * m + 2)}
    (hse : adj p s e) (het : adj p e' t) (hcomp : ¬ (G p).Reachable e e')
    (hi : p.partnerRank e e' < p.partnerRank e s + m)
    (hii : p.partnerRank e' e < p.partnerRank e' t + m)
    {w : Fin (2 * m + 2)} (hw : w ∈ I')
    {P : Fin (2 * m + 2) → Fin (2 * m + 2)} (hP : IsPairing (I'.erase w) P)
    (hs : p.partnerRank s v = 2 * m + 1 →
      (x p s = e' → p.partnerRank e' e < p.partnerRank e' s + m) ∧
      (x p s = t → p.partnerRank t w < p.partnerRank t s + m) ∧
      (x p s = w → p.partnerRank w t < p.partnerRank w s + m) ∧
      (x p s ∈ I' → x p s ≠ w →
        p.partnerRank (x p s) (P (x p s)) < p.partnerRank (x p s) s + m))
    (ht : p.partnerRank t w ≠ 2 * m + 1)
    (hvt : p.partnerRank t w < p.partnerRank t v + m) : False := by
  obtain ⟨n1, n2, n3, n4, d1, d2, d3, d4⟩ := lemB_sep hse het hcomp
  -- the six special agents are distinct
  have hse_ne : s ≠ e := adj_ne hse
  have het_ne : e' ≠ t := adj_ne het
  have hsv : s ≠ v := h.ne_v_of_adj hse
  have hev : e ≠ v := h.ne_v_of_adj (adj_symm hse)
  have he'v : e' ≠ v := h.ne_v_of_adj het
  have htv : t ≠ v := h.ne_v_of_adj (adj_symm het)
  have hsI : s ∉ I' := h.notMem_of_adj hse
  have heI : e ∉ I' := h.notMem_of_adj (adj_symm hse)
  have he'I : e' ∉ I' := h.notMem_of_adj het
  have htI : t ∉ I' := h.notMem_of_adj (adj_symm het)
  have hvI : v ∉ I' := h.fplus.v_notMem
  have hsw : s ≠ w := fun hx => hsI (by rw [hx]; exact hw)
  have hew : e ≠ w := fun hx => heI (by rw [hx]; exact hw)
  have he'w : e' ≠ w := fun hx => he'I (by rw [hx]; exact hw)
  have htw : t ≠ w := fun hx => htI (by rw [hx]; exact hw)
  have hvw : v ≠ w := fun hx => hvI (by rw [hx]; exact hw)
  have hwv_rank : p.partnerRank w v = 2 * m + 1 := h.fplus.last w hw
  -- the maximal matching
  obtain ⟨ν, hν, hνs, hνe'⟩ := exists_maximal_two_edges hse het d1 d2 d3 d4
  have hνe : ν e = s := by rw [← hνs, hν.1.1]
  have hνt : ν t = e' := by rw [← hνe', hν.1.1]
  -- the matching of the special agents
  obtain ⟨σ, σs, σv, σe, σe', σt, σw⟩ : ∃ σ : Fin (2 * m + 2) → Fin (2 * m + 2),
      σ s = v ∧ σ v = s ∧ σ e = e' ∧ σ e' = e ∧ σ t = w ∧ σ w = t := by
    refine ⟨lemB_sig s e e' t v w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [lemB_sig]
    · simp [lemB_sig, hsv.symm]
    · simp [lemB_sig, hse_ne.symm, hev]
    · simp [lemB_sig, d1.symm, he'v, d3.symm]
    · simp [lemB_sig, d2.symm, htv, d4.symm, het_ne.symm]
    · simp [lemB_sig, hsw.symm, hvw.symm, hew.symm, he'w.symm, htw.symm]
  refine h.stable_build hν hw hP ({s, e, e', t, v, w} : Finset (Fin (2 * m + 2))) σ
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · -- hSI
    intro i hiS hiI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
    rcases hiS with hx | hx | hx | hx | hx | hx
    · exact absurd (hx ▸ hiI) hsI
    · exact absurd (hx ▸ hiI) heI
    · exact absurd (hx ▸ hiI) he'I
    · exact absurd (hx ▸ hiI) htI
    · exact absurd (hx ▸ hiI) hvI
    · exact hx
  · -- hSν
    intro i hiS hiv hiw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiS ⊢
    rcases hiS with hx | hx | hx | hx | hx | hx
    · rw [hx, hνs]; simp
    · rw [hx, hνe]; simp
    · rw [hx, hνe']; simp
    · rw [hx, hνt]; simp
    · exact absurd hx hiv
    · exact absurd hx hiw
  · -- hσ
    intro i hiS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiS ⊢
    rcases hiS with hx | hx | hx | hx | hx | hx
    · rw [hx, σs, σv]; exact ⟨by simp, rfl, hsv.symm⟩
    · rw [hx, σe, σe']; exact ⟨by simp, rfl, d3.symm⟩
    · rw [hx, σe', σe]; exact ⟨by simp, rfl, d3⟩
    · rw [hx, σt, σw]; exact ⟨by simp, rfl, htw.symm⟩
    · rw [hx, σv, σs]; exact ⟨by simp, rfl, hsv⟩
    · rw [hx, σw, σt]; exact ⟨by simp, rfl, htw⟩
  · -- (a)
    intro i hiS j hjS hadj hne
    have hiv : i ≠ v := h.ne_v_of_adj hadj
    have hiw : i ≠ w := fun hx => h.notMem_of_adj hadj (by rw [hx]; exact hw)
    have hjv : j ≠ v := h.ne_v_of_adj (adj_symm hadj)
    have hjw : j ≠ w := fun hx => h.notMem_of_adj (adj_symm hadj) (by rw [hx]; exact hw)
    simp only [Finset.mem_insert, Finset.mem_singleton, hiv, hiw, or_false] at hiS
    simp only [Finset.mem_insert, Finset.mem_singleton, hjv, hjw, or_false] at hjS
    rcases hiS with hx | hx | hx | hx <;> rcases hjS with hy | hy | hy | hy <;>
      rw [hx, hy] at hadj <;> rw [hx, hy]
    all_goals first
      | exact absurd rfl (adj_ne hadj)
      | exact absurd hadj n1
      | exact absurd hadj n2
      | exact absurd hadj n3
      | exact absurd hadj n4
      | exact absurd (adj_symm hadj) n1
      | exact absurd (adj_symm hadj) n2
      | exact absurd (adj_symm hadj) n3
      | exact absurd (adj_symm hadj) n4
      | (right; rw [σe]; exact hi)
      | (left; rw [σe]; exact hi)
      | (left; rw [σe']; exact hii)
      | (right; rw [σe']; exact hii)
  · -- (b)
    intro i hiS hlast
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
    rcases hiS with hx | hx | hx | hx | hx | hx <;> rw [hx] at hlast <;> rw [hx]
    · -- `i = s`
      rw [σs] at hlast
      obtain ⟨hA, hB, hC, hD⟩ := hs hlast
      refine ⟨fun hxS => ?_, hD⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with hq | hq | hq | hq | hq | hq
      · exact absurd hq (x_ne p s)
      · have h1 := rank_x p s
        rw [hq] at h1
        have h2 := hse.1
        omega
      · rw [hq, σe']; exact hA hq
      · rw [hq, σt]; exact hB hq
      · have h1 := rank_x p s
        rw [hq] at h1
        omega
      · rw [hq, σw]; exact hC hq
    · -- `i = e`
      rw [σe] at hlast
      have h2 := hse.2
      omega
    · -- `i = e'`
      rw [σe'] at hlast
      have h2 := het.1
      omega
    · -- `i = t`
      rw [σt] at hlast
      exact absurd hlast ht
    · -- `i = v`
      rw [σv] at hlast
      refine ⟨fun hxS => ?_, fun hxI _ => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with hq | hq | hq | hq | hq | hq
        · have h1 := rank_x p v
          rw [hq] at h1
          omega
        · rw [hq, σe]
          have h1 := h.corV hm (adj_symm hse)
          omega
        · rw [hq, σe']
          have h1 := h.corV hm het
          omega
        · rw [hq, σt]; exact hvt
        · exact absurd hq (x_ne p v)
        · rw [hq, σw]
          have h1 := rank_le p w t
          omega
      · have h1 := h.fplus.last _ hxI
        have h2 := rank_le p (x p v) (P (x p v))
        omega
    · -- `i = w`
      rw [σw] at hlast
      exact absurd (rank_inj p (hlast.trans hwv_rank.symm)) htv

/-- **Lemma B.** `e`, `e'` are in different components of `G`; `s` is a neighbour of `e` and
`t` a neighbour of `e'`. -/
theorem lemmaB (h : Residual p v I') (hm : 3 ≤ m) {s e e' t : Fin (2 * m + 2)}
    (hse : adj p s e) (het : adj p e' t) (hcomp : ¬ (G p).Reachable e e')
    (hi : p.partnerRank e e' < p.partnerRank e s + m)
    (hii : p.partnerRank e' e < p.partnerRank e' t + m) :
    p.partnerRank s v = 2 * m + 1 ∧ (∀ w ∈ I', p.partnerRank t w < p.partnerRank t v) ∧
      ((p.partnerRank s e' = m + 1 ∧ p.partnerRank e' s + m ≤ p.partnerRank e' e) ∨
        (p.partnerRank s t = m + 1 ∧ ∀ w ∈ I', p.partnerRank t s + m ≤ p.partnerRank t w)) := by
  have hm1 : 1 ≤ m := by omega
  have hcard := h.three_le_card hm1
  have htv : t ≠ v := h.ne_v_of_adj (adj_symm het)
  have hvI : v ∉ I' := h.fplus.v_notMem
  have hsI : s ∉ I' := h.notMem_of_adj hse
  have htI : t ∉ I' := h.notMem_of_adj (adj_symm het)
  have he'I : e' ∉ I' := h.notMem_of_adj het
  have hne_of_mem : ∀ {a w : Fin (2 * m + 2)}, a ∉ I' → w ∈ I' → w ≠ a :=
    fun ha hw hx => ha (by rw [← hx]; exact hw)
  have htv_le : p.partnerRank t v ≤ 2 * m + 1 := rank_le_of_ne p htv.symm
  -- Step 1: the last choice of `s` is `v`.
  have step1 : p.partnerRank s v = 2 * m + 1 := by
    by_contra hne
    obtain ⟨w, hw, hwt⟩ : ∃ w ∈ I', p.partnerRank t w ≠ 2 * m + 1 := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < I'.card)
      by_cases hra : p.partnerRank t a = 2 * m + 1
      · exact ⟨b, hb, fun hrb => hab (rank_inj p (hra.trans hrb.symm))⟩
      · exact ⟨a, ha, hra⟩
    obtain ⟨P, hP⟩ := h.exists_pairing_erase hw
    refine lemB_m1 h hm hse het hcomp hi hii hw hP (fun hl => absurd hl hne) hwt ?_
    have h1 := h.corV hm (adj_symm het)
    have h2 := rank_pos p t e'
    have h3 : p.partnerRank t w ≤ 2 * m + 1 := rank_le_of_ne p (hne_of_mem htI hw)
    omega
  -- Step 2: each agent of `I'` is before `v` in the list of `t`.
  have step2 : ∀ w ∈ I', p.partnerRank t w < p.partnerRank t v := by
    intro w hw
    by_contra hnot
    have hwv : w ≠ v := hne_of_mem hvI hw
    have h1 : p.partnerRank t w ≠ p.partnerRank t v := rank_ne p hwv
    have h3 : p.partnerRank t w ≤ 2 * m + 1 := rank_le_of_ne p (hne_of_mem htI hw)
    have h4 : p.partnerRank s w ≤ 2 * m + 1 := rank_le_of_ne p (hne_of_mem hsI hw)
    have h5 : p.partnerRank s w ≠ p.partnerRank s v := rank_ne p hwv
    obtain ⟨P, hP⟩ := h.exists_pairing_erase hw
    exact lemB_m1 h hm (adj_symm het) (adj_symm hse) (fun r => hcomp r.symm) hii hi hw hP
      (fun hl => by exfalso; omega) (by omega) (by omega)
  -- Step 3: in `M1(w)` the agents `t` and `v` are no problem.
  have hall : ∀ w ∈ I', p.partnerRank t w ≠ 2 * m + 1 ∧
      p.partnerRank t w < p.partnerRank t v + m := by
    intro w hw
    have := step2 w hw
    omega
  have hxI : x p s ∉ I' := by
    intro hq
    obtain ⟨w, hw, hwq⟩ : ∃ w ∈ I', w ≠ x p s := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < I'.card)
      by_cases hax : a = x p s
      · exact ⟨b, hb, fun hbx => hab (hax.trans hbx.symm)⟩
      · exact ⟨a, ha, hax⟩
    obtain ⟨P, hP, hPq⟩ := h.exists_pairing_target hm1 hw hq (Ne.symm hwq)
    refine lemB_m1 h hm hse het hcomp hi hii hw hP (fun _ => ⟨?_, ?_, ?_, ?_⟩)
      (hall w hw).1 (hall w hw).2
    · intro hx
      exact absurd hx (hne_of_mem he'I hq)
    · intro hx
      exact absurd hx (hne_of_mem htI hq)
    · intro hx
      exact absurd hx.symm hwq
    · intro _ _
      have h1 := rank_pos p (x p s) s
      rcases hPq with h2 | ⟨h2, h3⟩
      · omega
      · have h4 : p.partnerRank (x p s) w ≠ p.partnerRank (x p s) s :=
          rank_ne p (hne_of_mem hsI hw)
        omega
  obtain ⟨w0, hw0⟩ := h.fplus.nonempty
  obtain ⟨P0, hP0⟩ := h.exists_pairing_erase hw0
  refine ⟨step1, step2, ?_⟩
  by_cases hxe : x p s = e'
  · left
    refine ⟨by rw [← hxe]; exact rank_x p s, ?_⟩
    by_contra hnot
    refine lemB_m1 h hm hse het hcomp hi hii hw0 hP0
      (fun _ => ⟨fun _ => by omega, ?_, ?_, ?_⟩) (hall w0 hw0).1 (hall w0 hw0).2
    · intro hx
      exact absurd (hxe.symm.trans hx) (adj_ne het)
    · intro hx
      exact absurd (by rw [hx]; exact hw0) hxI
    · intro hx
      exact absurd hx hxI
  · by_cases hxt : x p s = t
    · right
      refine ⟨by rw [← hxt]; exact rank_x p s, fun w hw => ?_⟩
      by_contra hnot
      obtain ⟨P, hP⟩ := h.exists_pairing_erase hw
      refine lemB_m1 h hm hse het hcomp hi hii hw hP
        (fun _ => ⟨fun hx => absurd hx hxe, fun _ => by omega, ?_, ?_⟩)
        (hall w hw).1 (hall w hw).2
      · intro hx
        exact absurd (by rw [hx]; exact hw) hxI
      · intro hx
        exact absurd hx hxI
    · exfalso
      refine lemB_m1 h hm hse het hcomp hi hii hw0 hP0
        (fun _ => ⟨fun hx => absurd hx hxe, fun hx => absurd hx hxt, ?_, ?_⟩)
        (hall w0 hw0).1 (hall w0 hw0).2
      · intro hx
        exact absurd (by rw [hx]; exact hw0) hxI
      · intro hx
        exact absurd hx hxI

end Residual

end Roommates.Even
