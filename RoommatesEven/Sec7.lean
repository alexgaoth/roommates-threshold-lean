import RoommatesEven.Sec6

/-!
# Section 7: the last case
-/

namespace Roommates.Even

variable {m : ℕ}

namespace Residual

variable {p : CompleteProfile (2 * m + 2)} {v : Fin (2 * m + 2)}
  {I' : Finset (Fin (2 * m + 2))}

/-- An agent with a neighbour is not isolated. -/
private theorem sec7_niso {z z' : Fin (2 * m + 2)} (hzz' : adj p z z') : ¬ Iso p z :=
  fun hiso => hiso z' hzz'

/-- After Section 6, the neighbour of an agent is unique. -/
private theorem sec7_uniq (h : Residual p v I') (hm : 3 ≤ m) {z z' u : Fin (2 * m + 2)}
    (hzz' : adj p z z') (hu : adj p z u) : u = z' := by
  obtain ⟨z'', -, huniq, -⟩ := (h.sec6 hm).2.1 z (sec7_niso hzz')
  exact (huniq u hu).trans (huniq z' hzz').symm

/-- Step 1: the colour `c z := x p z` of an agent `z` of `J` with the neighbour `z'`.
(C1) `c z ∈ I'`; (C2) `z` ranks `v` last; (C3) `z` is in the top `m` of `c z`; (C4) `z'` is not
in the top `m` of `c z`; (C5) `c z` is in the top `m` of `z'`. -/
private theorem sec7_colour (h : Residual p v I') (hm : 3 ≤ m) {z z' : Fin (2 * m + 2)}
    (hzz' : adj p z z') :
    x p z ∈ I' ∧ p.partnerRank z v = 2 * m + 1 ∧ p.partnerRank (x p z) z ≤ m ∧
      m < p.partnerRank (x p z) z' ∧ p.partnerRank z' (x p z) ≤ m := by
  obtain ⟨w, hw, hwr⟩ := (h.sec6 hm).2.2.1 z' (sec7_niso (adj_symm hzz'))
  have h1 := rank_pos p z' z
  obtain ⟨-, -, -, hv, hxw, hwz, hwz'⟩ := h.star hm hzz' hw (by omega)
  have hwx : w = x p z := eq_x p hxw
  subst hwx
  have h2 := rank_pos p (x p z) z
  exact ⟨hw, hv, hwz, by omega, hwr⟩

/-- Partners have different colours. -/
private theorem sec7_colour_ne (h : Residual p v I') (hm : 3 ≤ m) {z z' : Fin (2 * m + 2)}
    (hzz' : adj p z z') : x p z ≠ x p z' := by
  intro heq
  have h1 := (sec7_colour h hm hzz').2.2.2.1
  have h2 := (sec7_colour h hm (adj_symm hzz')).2.2.1
  rw [heq] at h1
  omega

/-- Each agent `q ≠ v` ranks `v` last. -/
private theorem sec7_last (h : Residual p v I') (hm : 3 ≤ m) {q : Fin (2 * m + 2)}
    (hq : q ≠ v) : p.partnerRank q v = 2 * m + 1 := by
  by_cases hI : q ∈ I'
  · exact h.fplus.last q hI
  · have hniso : ¬ Iso p q := h.not_iso_iff.2 ⟨hq, hI⟩
    obtain ⟨q', hqq', -, -⟩ := (h.sec6 hm).2.1 q hniso
    exact (sec7_colour h hm hqq').2.1

/-- A set of 3 elements that contains the distinct elements `a`, `b`, `c` has no other
element. -/
private theorem sec7_three {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3)
    {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {d : α} (hd : d ∈ s) : d = a ∨ d = b ∨ d = c := by
  have hT : ({a, b, c} : Finset α) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    · rw [hs, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
  rw [← hT] at hd
  simpa using hd

/-- `|I'| = 3`. In a pairing `P` of `I' - w`, an agent `q` of `I' - w` is content for each
agent `y` that is not in `I'`: the partner of `q` is the third agent of `I'`, which is the
first choice of `q`, or it is `x q` and the first choice of `q` is `w`. -/
private theorem sec7_content (h : Residual p v I') (hm : 3 ≤ m) {w q : Fin (2 * m + 2)}
    (hw : w ∈ I') (hq : q ∈ I') (hqw : q ≠ w) {P : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (hP : IsPairing (I'.erase w) P) {y : Fin (2 * m + 2)} (hy : y ∉ I') :
    p.partnerRank q (P q) < p.partnerRank q y + m := by
  have hcard := (h.sec6 hm).1
  have hqe : q ∈ I'.erase w := Finset.mem_erase.2 ⟨hqw, hq⟩
  have hPq := Finset.mem_erase.1 (hP.mem hqe)
  have hPne : P q ≠ q := (hP.2 q).2 hqe
  have h3 : ∀ d ∈ I', d = w ∨ d = q ∨ d = P q := fun d hd =>
    sec7_three hcard hw hq hPq.2 (Ne.symm hqw) (Ne.symm hPq.1) (Ne.symm hPne) hd
  have hxI : x p q ∈ I' := h.fplus.x_mem q hq
  have hfI : f p q ∈ I' := (h.fplus.f_mem hq).1
  have hxq : x p q ≠ q := x_ne p q
  have hfq : f p q ≠ q := f_ne p q
  have hrx := rank_x p q
  have hrf := rank_f p q
  have hy1 := rank_pos p q y
  rcases h3 _ hfI with hf | hf | hf
  · -- the first choice of `q` is `w`
    rcases h3 _ hxI with hx | hx | hx
    · have e : x p q = f p q := hx.trans hf.symm
      rw [e, hrf] at hrx
      omega
    · exact absurd hx hxq
    · rw [← hx, hrx]
      have hne1 : p.partnerRank q y ≠ 1 := by
        intro e
        have e2 : y = f p q := eq_f p e
        rw [hf] at e2
        rw [e2] at hy
        exact hy hw
      omega
  · exact absurd hf hfq
  · -- the first choice of `q` is `P q`
    rw [← hf, hrf]
    omega

/-- Step 2. Let `z`, `a` be agents of `J` with the neighbours `z'`, `a'`, `a ∉ {z, z'}`, and
`a` in the top `m` of `z`. Then `c a = c z'`. -/
private theorem sec7_step2 (h : Residual p v I') (hm : 3 ≤ m) {z z' a a' : Fin (2 * m + 2)}
    (hzz' : adj p z z') (haa' : adj p a a') (haz : a ≠ z) (haz' : a ≠ z')
    (hr : p.partnerRank z a ≤ m) : x p a = x p z' := by
  by_contra hne
  -- the agents `z, z', a, a'` are distinct
  have hzz'ne : z ≠ z' := adj_ne hzz'
  have haa'ne : a ≠ a' := adj_ne haa'
  have ha'z : a' ≠ z := by
    intro e
    rw [e] at haa'
    exact haz' (sec7_uniq h hm hzz' (adj_symm haa'))
  have ha'z' : a' ≠ z' := by
    intro e
    rw [e] at haa'
    exact haz (sec7_uniq h hm (adj_symm hzz') (adj_symm haa'))
  have hzv : z ≠ v := h.ne_v_of_adj hzz'
  have hz'v : z' ≠ v := h.ne_v_of_adj (adj_symm hzz')
  have hav : a ≠ v := h.ne_v_of_adj haa'
  have ha'v : a' ≠ v := h.ne_v_of_adj (adj_symm haa')
  have hzI : z ∉ I' := h.notMem_of_adj hzz'
  have hz'I : z' ∉ I' := h.notMem_of_adj (adj_symm hzz')
  have haI : a ∉ I' := h.notMem_of_adj haa'
  have ha'I : a' ∉ I' := h.notMem_of_adj (adj_symm haa')
  -- the colour `w` of `a`
  obtain ⟨hwI, haV, -, -, ha'w⟩ := sec7_colour h hm haa'
  obtain ⟨w, hwx⟩ : ∃ w, w = x p a := ⟨_, rfl⟩
  rw [← hwx] at hwI ha'w hne
  have hvI : v ∉ I' := h.fplus.v_notMem
  have hwv : w ≠ v := fun e => hvI (e ▸ hwI)
  have hwz : w ≠ z := fun e => hzI (e ▸ hwI)
  have hwz' : w ≠ z' := fun e => hz'I (e ▸ hwI)
  have hwa : w ≠ a := fun e => haI (e ▸ hwI)
  have hwa' : w ≠ a' := fun e => ha'I (e ▸ hwI)
  -- the maximal matching `ν`
  obtain ⟨ν, hν, hνz, hνa⟩ := exists_maximal_two_edges hzz' haa' (Ne.symm haz) (Ne.symm ha'z)
    (Ne.symm haz') (Ne.symm ha'z')
  have hνz' : ν z' = z := by
    have := hν.1.1 z
    rwa [hνz] at this
  have hνa' : ν a' = a := by
    have := hν.1.1 a
    rwa [hνa] at this
  -- the pairing `P` of `I' - w`
  obtain ⟨P, hP⟩ := h.exists_pairing_erase hwI
  -- the set `S` of special agents
  obtain ⟨S, hzS, hz'S, haS, ha'S, hvS, hwS, hS⟩ : ∃ S : Finset (Fin (2 * m + 2)),
      z ∈ S ∧ z' ∈ S ∧ a ∈ S ∧ a' ∈ S ∧ v ∈ S ∧ w ∈ S ∧
      ∀ i ∈ S, z = i ∨ z' = i ∨ a = i ∨ a' = i ∨ v = i ∨ w = i := by
    refine ⟨{z, z', a, a', v, w}, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  -- the matching `σ` of `S`: `z ↔ a`, `z' ↔ v`, `a' ↔ w`
  obtain ⟨σ, hσz, hσa, hσz', hσv, hσa', hσw⟩ : ∃ σ : Fin (2 * m + 2) → Fin (2 * m + 2),
      σ z = a ∧ σ a = z ∧ σ z' = v ∧ σ v = z' ∧ σ a' = w ∧ σ w = a' := by
    refine ⟨fun i => if i = z then a else if i = a then z else if i = z' then v
      else if i = v then z' else if i = a' then w else if i = w then a' else i,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [haz]
    · simp [Ne.symm hzz'ne, Ne.symm haz']
    · simp [Ne.symm hzv, Ne.symm hav, Ne.symm hz'v]
    · simp [ha'z, Ne.symm haa'ne, ha'z', ha'v]
    · simp [hwz, hwa, hwz', hwv, hwa']
  have hSI : ∀ i ∈ S, i ∈ I' → i = w := by
    intro i hi hiI
    rcases hS i hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hiI hzI
    · exact absurd hiI hz'I
    · exact absurd hiI haI
    · exact absurd hiI ha'I
    · exact absurd hiI hvI
    · rfl
  have hSν : ∀ i ∈ S, i ≠ v → i ≠ w → ν i ∈ S := by
    intro i hi hiv hiw
    rcases hS i hi with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hνz]; exact hz'S
    · rw [hνz']; exact hzS
    · rw [hνa]; exact ha'S
    · rw [hνa']; exact haS
    · exact absurd rfl hiv
    · exact absurd rfl hiw
  have hσ : ∀ i ∈ S, σ i ∈ S ∧ σ (σ i) = i ∧ σ i ≠ i := by
    intro i hi
    rcases hS i hi with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hσz, hσa]; exact ⟨haS, rfl, haz⟩
    · rw [hσz', hσv]; exact ⟨hvS, rfl, Ne.symm hz'v⟩
    · rw [hσa, hσz]; exact ⟨hzS, rfl, Ne.symm haz⟩
    · rw [hσa', hσw]; exact ⟨hwS, rfl, hwa'⟩
    · rw [hσv, hσz']; exact ⟨hz'S, rfl, hz'v⟩
    · rw [hσw, hσa']; exact ⟨ha'S, rfl, Ne.symm hwa'⟩
  -- condition (a)
  have ha : ∀ i ∈ S, ∀ j ∈ S, adj p i j → σ i ≠ j →
      p.partnerRank i (σ i) < p.partnerRank i j + m ∨
        p.partnerRank j (σ j) < p.partnerRank j i + m := by
    intro i hi j _ hij _
    rcases hS i hi with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : z' = j := (sec7_uniq h hm hzz' hij).symm
      left
      rw [hσz]
      have := rank_pos p z z'
      omega
    · obtain rfl : z = j := (sec7_uniq h hm (adj_symm hzz') hij).symm
      right
      rw [hσz]
      have := rank_pos p z z'
      omega
    · obtain rfl : a' = j := (sec7_uniq h hm haa' hij).symm
      right
      rw [hσa']
      have := rank_pos p a' a
      omega
    · obtain rfl : a = j := (sec7_uniq h hm (adj_symm haa') hij).symm
      left
      rw [hσa']
      have := rank_pos p a' a
      omega
    · exact absurd rfl (h.ne_v_of_adj hij)
    · exact absurd hwI (h.notMem_of_adj hij)
  -- condition (b)
  have hb : ∀ i ∈ S, p.partnerRank i (σ i) = 2 * m + 1 →
      (x p i ∈ S → p.partnerRank (x p i) (σ (x p i)) < p.partnerRank (x p i) i + m) ∧
      (x p i ∈ I' → x p i ≠ w →
        p.partnerRank (x p i) (P (x p i)) < p.partnerRank (x p i) i + m) := by
    intro i hi hlast
    rcases hS i hi with rfl | rfl | rfl | rfl | rfl | rfl
    · -- `z` is matched to `a`, in its top `m`
      rw [hσz] at hlast
      omega
    · -- `z'` is last-matched; `x z' = c z'` is in `I'`, and it is not `w`
      have hqI : x p z' ∈ I' := (sec7_colour h hm (adj_symm hzz')).1
      exact ⟨fun hqS => absurd (hSI _ hqS hqI).symm hne,
        fun hqI' hqw => sec7_content h hm hwI hqI' hqw hP hz'I⟩
    · -- `a` is matched to `z`, and its last choice is `v`
      rw [hσa] at hlast
      exact absurd (rank_inj p (hlast.trans haV.symm)) hzv
    · -- `a'` is matched to `w`, in its top `m`
      rw [hσa'] at hlast
      omega
    · -- `v`: each other agent ranks `v` last
      have hq : p.partnerRank (x p v) v = 2 * m + 1 := sec7_last h hm (x_ne p v)
      have h1 := rank_le p (x p v) (σ (x p v))
      have h2 := rank_le p (x p v) (P (x p v))
      exact ⟨fun _ => by omega, fun _ _ => by omega⟩
    · -- `w` is matched to `a'`, and its last choice is `v`
      rw [hσw] at hlast
      exact absurd (rank_inj p (hlast.trans (h.fplus.last w hwI).symm)) ha'v
  exact h.stable_build hν hwI hP S σ hvS hwS hSI hSν hσ ha hb

end Residual

/-- **Section 7.** The residual case is impossible for `m ≥ 3`. -/
theorem Residual.false {p : CompleteProfile (2 * m + 2)} {v : Fin (2 * m + 2)}
    {I' : Finset (Fin (2 * m + 2))} (h : Residual p v I') (hm : 3 ≤ m) : False := by
  obtain ⟨hcard, hS2, -, hS4⟩ := h.sec6 hm
  -- an agent `z` of `J`
  obtain ⟨z, hz⟩ : ∃ z, z ∉ insert v I' := by
    by_contra hall
    push_neg at hall
    have h1 : (Finset.univ : Finset (Fin (2 * m + 2))).card ≤ (insert v I').card :=
      Finset.card_le_card (fun i _ => hall i)
    have h2 := Finset.card_insert_le v I'
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hzv : z ≠ v := fun e => hz (by rw [e]; exact Finset.mem_insert_self _ _)
  have hzI : z ∉ I' := fun e => hz (Finset.mem_insert_of_mem e)
  obtain ⟨z', hzz', -, hz1⟩ := hS2 z (h.not_iso_iff.2 ⟨hzv, hzI⟩)
  have hzV : p.partnerRank z v = 2 * m + 1 := (Residual.sec7_colour h hm hzz').2.1
  -- an agent `a` of `J` at the rank 2 or 3 of `z`
  obtain ⟨a, haz, haz', har, haniso⟩ :
      ∃ a, a ≠ z ∧ a ≠ z' ∧ p.partnerRank z a ≤ m ∧ ¬ Iso p a := by
    obtain ⟨b2, hb2⟩ := p.exists_partnerRank_eq z (t := 2) (by omega) (by omega)
    obtain ⟨b3, hb3⟩ := p.exists_partnerRank_eq z (t := 3) (by omega) (by omega)
    -- an agent of `I'` in the top `m` of `z` is `x z'`
    have key : ∀ b, p.partnerRank z b ≤ m → b ∈ I' → b = x p z' := by
      intro b hb hbI
      have := rank_pos p z z'
      exact eq_x p (h.star hm (adj_symm hzz') hbI (by omega)).2.2.2.2.1
    have gen : ∀ b t, p.partnerRank z b = t → 2 ≤ t → t ≤ 3 → b ∉ I' →
        b ≠ z ∧ b ≠ z' ∧ p.partnerRank z b ≤ m ∧ ¬ Iso p b := by
      intro b t hbt h2 h3 hbI
      refine ⟨ne_of_rank_le p (by omega), ?_, by omega, h.not_iso_iff.2 ⟨?_, hbI⟩⟩
      · intro e
        rw [e] at hbt
        omega
      · intro e
        rw [e] at hbt
        omega
    by_cases hI2 : b2 ∈ I'
    · have hI3 : b3 ∉ I' := by
        intro hI3
        have e : b2 = b3 := (key b2 (by omega) hI2).trans (key b3 (by omega) hI3).symm
        rw [e] at hb2
        omega
      exact ⟨b3, gen b3 3 hb3 (by omega) (by omega) hI3⟩
    · exact ⟨b2, gen b2 2 hb2 (by omega) (by omega) hI2⟩
  obtain ⟨a', haa', -, -⟩ := hS2 a haniso
  have hca : x p a = x p z' := Residual.sec7_step2 h hm hzz' haa' haz haz' har
  have ha'z : a' ≠ z := by
    intro e
    rw [e] at haa'
    exact haz' (Residual.sec7_uniq h hm hzz' (adj_symm haa'))
  have ha'z' : a' ≠ z' := by
    intro e
    rw [e] at haa'
    exact haz (Residual.sec7_uniq h hm (adj_symm hzz') (adj_symm haa'))
  have hnadj : ¬ adj p z a' := fun hadj => ha'z' (Residual.sec7_uniq h hm hzz' hadj)
  rcases hS4 z a' (Residual.sec7_niso hzz') (Residual.sec7_niso (adj_symm haa'))
    (Ne.symm ha'z) hnadj with hr | hr
  · -- `a'` is in the top `m` of `z`: `c a' = c z' = c a`
    have hca' : x p a' = x p z' :=
      Residual.sec7_step2 h hm hzz' (adj_symm haa') ha'z ha'z' hr
    exact Residual.sec7_colour_ne h hm haa' (hca.trans hca'.symm)
  · -- `z` is in the top `m` of `a'`: `c z = c a = c z'`
    have hcz : x p z = x p a :=
      Residual.sec7_step2 h hm (adj_symm haa') hzz' (Ne.symm ha'z) (Ne.symm haz) hr
    exact Residual.sec7_colour_ne h hm hzz' (hcz.trans hca)

end Roommates.Even
