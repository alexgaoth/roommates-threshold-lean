import RoommatesEven.SecB

/-!
# Sections 4 and 5: good arcs (Lemmas GA, K2J, Corollary S) and mutual pairs (Lemmas MJ, D)
-/

namespace Roommates.Even

variable {m : ℕ}

namespace Residual

variable {p : CompleteProfile (2 * m + 2)} {v : Fin (2 * m + 2)}
  {I' : Finset (Fin (2 * m + 2))}

/-- An edge of `G` joins two agents of one component. -/
private theorem sec4_reach {i j : Fin (2 * m + 2)} (hij : adj p i j) : (G p).Reachable i j :=
  SimpleGraph.Adj.reachable ((G_adj p i j).2 hij)

/-- Lemma GA, the part (G1) for one neighbour `u` of `a`. -/
private theorem sec4_ga1 (h : Residual p v I') (hm : 3 ≤ m) {a q u y : Fin (2 * m + 2)}
    (hcomp : ¬ (G p).Reachable a q) (hT : p.partnerRank a q ≤ m) (hau : adj p a u)
    (hqy : adj p q y) (hY : p.partnerRank q a < p.partnerRank q y + m) :
    p.partnerRank y u = m + 1 ∧ p.partnerRank u y ≤ m ∧
      (∀ w ∈ I', p.partnerRank u y + m ≤ p.partnerRank u w) := by
  have hpu := rank_pos p a u
  obtain ⟨-, hlt, hor⟩ :=
    lemmaB h hm (adj_symm hqy) hau (fun r => hcomp r.symm) hY (by omega)
  rcases hor with ⟨-, h2⟩ | ⟨h1, h2⟩
  · have := rank_pos p a y
    omega
  · refine ⟨h1, ?_, h2⟩
    obtain ⟨w, hw⟩ := h.fplus.nonempty
    have h3 := h2 w hw
    have h4 := hlt w hw
    have h5 : p.partnerRank u v ≤ 2 * m + 1 :=
      rank_le_of_ne p (Ne.symm (ne_v_of_adj h (adj_symm hau)))
    omega

/-- **Lemma GA.** `a → q` is a good arc (`a`, `q` in different components, `q` in the top `m`
of `a`), `u` is a neighbour of `a`, and `y` is a neighbour of `q` with
`rank_q(a) ≤ rank_q(y) + m - 1`. -/
theorem lemmaGA (h : Residual p v I') (hm : 3 ≤ m) {a q u y : Fin (2 * m + 2)}
    (hcomp : ¬ (G p).Reachable a q) (hT : p.partnerRank a q ≤ m) (hau : adj p a u)
    (hqy : adj p q y) (hY : p.partnerRank q a < p.partnerRank q y + m) :
    (∀ u', adj p a u' → u' = u) ∧
      p.partnerRank y u = m + 1 ∧ p.partnerRank u y ≤ m ∧
      (∀ w ∈ I', p.partnerRank u y + m ≤ p.partnerRank u w) ∧
      p.partnerRank u q = m + 1 ∧ p.partnerRank q u + m ≤ p.partnerRank q a := by
  obtain ⟨h1, h2, h3⟩ := sec4_ga1 h hm hcomp hT hau hqy hY
  have hpu := rank_pos p a u
  refine ⟨fun u' hu' => ?_, h1, h2, h3, ?_⟩
  · obtain ⟨h1', -, -⟩ := sec4_ga1 h hm hcomp hT hu' hqy hY
    exact rank_inj p (h1'.trans h1.symm)
  · obtain ⟨-, -, hor⟩ := lemmaB h hm (adj_symm hau) hqy hcomp (by omega) hY
    rcases hor with hh | ⟨h4, -⟩
    · exact hh
    · omega

/-- The chain of Lemma K2J for one neighbour `y` of `q` in `Y_q(a)`, when `q` has a second
neighbour `y2`. -/
private theorem sec4_k2j_aux (h : Residual p v I') (hm : 3 ≤ m) {a q u y y2 : Fin (2 * m + 2)}
    (hcomp : ¬ (G p).Reachable a q) (hT : p.partnerRank a q ≤ m) (hau : adj p a u)
    (hqy : adj p q y) (hY : p.partnerRank q a < p.partnerRank q y + m)
    (hqy2 : adj p q y2) (hne : y2 ≠ y) :
    p.partnerRank a y = m + 1 ∧ p.partnerRank q a = m + 1 ∧ p.partnerRank q u = 1 := by
  obtain ⟨-, hyu, huy, -, -, hqu⟩ := lemmaGA h hm hcomp hT hau hqy hY
  -- `y` has a neighbour different from `q`
  obtain ⟨y', hy', hy'q⟩ : ∃ y', adj p y y' ∧ y' ≠ q := by
    by_contra hcon
    push_neg at hcon
    exact hne (deg_one_symm h (adj_symm hqy) hcon y2 hqy2)
  -- `y` has a neighbour at rank `≥ 2`
  obtain ⟨yw, hyw, hyw2⟩ : ∃ yw, adj p y yw ∧ 2 ≤ p.partnerRank y yw := by
    by_cases hc : 2 ≤ p.partnerRank y q
    · exact ⟨q, adj_symm hqy, hc⟩
    · refine ⟨y', hy', ?_⟩
      have e1 := rank_pos p y q
      have e2 := rank_pos p y y'
      have e3 := rank_ne p (i := y) hy'q
      omega
  -- `u → y` is a good arc
  have hcomp' : ¬ (G p).Reachable u y := fun r =>
    hcomp ((sec4_reach hau).trans (r.trans (sec4_reach (adj_symm hqy))))
  obtain ⟨-, -, -, -, hay, hya⟩ :=
    lemmaGA h hm hcomp' huy (adj_symm hau) hyw (by omega)
  have hya1 : p.partnerRank y a = 1 := by
    have := rank_pos p y a
    omega
  have hqa_ne : q ≠ a := by
    rintro rfl
    exact hcomp (SimpleGraph.Reachable.refl _)
  have hyq2 : 2 ≤ p.partnerRank y q := by
    have e1 := rank_pos p y q
    have e3 := rank_ne p (i := y) hqa_ne
    omega
  obtain ⟨-, hqa, -⟩ :=
    lemmaGA h hm hcomp' huy (adj_symm hau) (adj_symm hqy) (by omega)
  refine ⟨hay, hqa, ?_⟩
  have := rank_pos p q u
  omega

/-- **Lemma K2J.** No good arc `a → q` has a head `q` with two neighbours. -/
theorem lemmaK2J (h : Residual p v I') (hm : 3 ≤ m) {a q u y y2 : Fin (2 * m + 2)}
    (hcomp : ¬ (G p).Reachable a q) (hT : p.partnerRank a q ≤ m) (hau : adj p a u)
    (hqy : adj p q y) (hY : p.partnerRank q a < p.partnerRank q y + m)
    (hqy2 : adj p q y2) (hne : y2 ≠ y) : False := by
  obtain ⟨hay, hqa, hqu⟩ := sec4_k2j_aux h hm hcomp hT hau hqy hY hqy2 hne
  have hy2u : y2 ≠ u := by
    rintro rfl
    exact hcomp ((sec4_reach hau).trans (sec4_reach (adj_symm hqy2)))
  have hY2 : p.partnerRank q a < p.partnerRank q y2 + m := by
    have e1 := rank_pos p q y2
    have e3 := rank_ne p (i := q) hy2u
    omega
  obtain ⟨hay2, -, -⟩ := sec4_k2j_aux h hm hcomp hT hau hqy2 hY2 hqy (Ne.symm hne)
  exact hne (rank_inj p (hay2.trans hay.symm))

/-- **Corollary S.** The hypotheses of Lemma B are false if `s` has two neighbours. -/
theorem corS (h : Residual p v I') (hm : 3 ≤ m) {s e e' t s2 : Fin (2 * m + 2)}
    (hse : adj p s e) (het : adj p e' t) (hcomp : ¬ (G p).Reachable e e')
    (hi : p.partnerRank e e' < p.partnerRank e s + m)
    (hii : p.partnerRank e' e < p.partnerRank e' t + m)
    (hs2 : adj p s s2) (hne : s2 ≠ e) : False := by
  -- two neighbours `yw ≠ y2` of `s`, with `yw` at rank `≥ 2`
  obtain ⟨yw, y2, hyw, hy2, hyw2, hyne⟩ : ∃ yw y2, adj p s yw ∧ adj p s y2 ∧
      2 ≤ p.partnerRank s yw ∧ y2 ≠ yw := by
    by_cases hc : 2 ≤ p.partnerRank s e
    · exact ⟨e, s2, hse, hs2, hc, hne⟩
    · refine ⟨s2, e, hs2, hse, ?_, Ne.symm hne⟩
      have e1 := rank_pos p s e
      have e2 := rank_pos p s s2
      have e3 := rank_ne p (i := s) hne
      omega
  -- a good arc `o → s` gives a contradiction
  have key : ∀ o n, adj p o n → ¬ (G p).Reachable o s → p.partnerRank o s ≤ m →
      p.partnerRank s o = m + 1 → False := fun o n hon hc hT hso =>
    lemmaK2J h hm hc hT hon hyw (by omega) hy2 hyne
  obtain ⟨-, hlt, hor⟩ := lemmaB h hm hse het hcomp hi hii
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine key e' t het (fun r => hcomp ((r.trans (sec4_reach hse)).symm)) ?_ h1
    have := het.1
    omega
  · refine key t e' (adj_symm het)
      (fun r => hcomp (((sec4_reach het).trans (r.trans (sec4_reach hse))).symm)) ?_ h1
    obtain ⟨w, hw⟩ := h.fplus.nonempty
    have h3 := h2 w hw
    have h4 := hlt w hw
    have h5 : p.partnerRank t v ≤ 2 * m + 1 :=
      rank_le_of_ne p (Ne.symm (ne_v_of_adj h (adj_symm het)))
    omega

/-- Lemma MJ for one agent of the mutual pair. -/
private theorem sec4_mj_aux (h : Residual p v I') (hm : 3 ≤ m) {e e' s t : Fin (2 * m + 2)}
    (hes : adj p e s) (het : adj p e' t) (hcomp : ¬ (G p).Reachable e e')
    (hi : p.partnerRank e e' < p.partnerRank e s + m)
    (hii : p.partnerRank e' e < p.partnerRank e' t + m) :
    ∀ s', adj p e s' → s' = s := by
  intro s' hs'
  by_contra hne
  obtain ⟨s2, hs2, hs2e⟩ : ∃ s2, adj p s s2 ∧ s2 ≠ e := by
    by_contra hcon
    push_neg at hcon
    exact hne (deg_one_symm h (adj_symm hes) hcon s' hs')
  exact corS h hm (adj_symm hes) het hcomp hi hii hs2 hs2e

/-- **Lemma MJ.** The two agents of a mutual pair have one neighbour each. -/
theorem mutual_deg_one (h : Residual p v I') (hm : 3 ≤ m) {e e' s t : Fin (2 * m + 2)}
    (hes : adj p e s) (het : adj p e' t) (hcomp : ¬ (G p).Reachable e e')
    (hi : p.partnerRank e e' < p.partnerRank e s + m)
    (hii : p.partnerRank e' e < p.partnerRank e' t + m) :
    (∀ s', adj p e s' → s' = s) ∧ (∀ t', adj p e' t' → t' = t) :=
  ⟨sec4_mj_aux h hm hes het hcomp hi hii,
    sec4_mj_aux h hm het hes (fun r => hcomp r.symm) hii hi⟩

/-- **Lemma D**, first part: for a mutual pair `e, e'`, the agent `x s` (`s` the neighbour of
`e`) is `e'` or the neighbour `t` of `e'`. -/
theorem mutual_x (h : Residual p v I') (hm : 3 ≤ m) {e e' s t : Fin (2 * m + 2)}
    (hes : adj p e s) (het : adj p e' t) (hcomp : ¬ (G p).Reachable e e')
    (hi : p.partnerRank e e' < p.partnerRank e s + m)
    (hii : p.partnerRank e' e < p.partnerRank e' t + m) :
    p.partnerRank s e' = m + 1 ∨ p.partnerRank s t = m + 1 := by
  obtain ⟨-, -, hor⟩ := lemmaB h hm (adj_symm hes) het hcomp hi hii
  rcases hor with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- **Lemma D**, second part: an agent of a mutual pair has no agent of `I'` in its set `A`. -/
theorem mutual_not_K (h : Residual p v I') (hm : 3 ≤ m) {e e' s t w : Fin (2 * m + 2)}
    (hes : adj p e s) (het : adj p e' t) (hcomp : ¬ (G p).Reachable e e')
    (hi : p.partnerRank e e' < p.partnerRank e s + m)
    (hii : p.partnerRank e' e < p.partnerRank e' t + m) (hw : w ∈ I') :
    ¬ p.partnerRank e w < p.partnerRank e s + m := by
  intro hlt
  obtain ⟨-, -, -, -, hsw, -, -⟩ := star h hm (adj_symm hes) hw hlt
  rcases mutual_x h hm hes het hcomp hi hii with h1 | h1
  · have : w = e' := rank_inj p (hsw.trans h1.symm)
    exact notMem_of_adj h het (this ▸ hw)
  · have : w = t := rank_inj p (hsw.trans h1.symm)
    exact notMem_of_adj h (adj_symm het) (this ▸ hw)

end Residual

end Roommates.Even
