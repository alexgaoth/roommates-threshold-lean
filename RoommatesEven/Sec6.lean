import RoommatesEven.Comp

/-!
# Section 6: counting
-/

open Classical

namespace Roommates.Even

variable {m : ℕ}

/-! ### Two general counting lemmas -/

/-- The agents at a rank less than `k` in the list of `y`: there are `k - 1` of them. -/
theorem s6_card_rank_lt (p : CompleteProfile (2 * m + 2)) (y : Fin (2 * m + 2)) {k : ℕ}
    (hk : k ≤ 2 * m + 3) :
    (Finset.univ.filter (fun z => p.partnerRank y z < k)).card = k - 1 := by
  have e : (Finset.Ico 1 k).card = k - 1 := Nat.card_Ico 1 k
  rw [← e]
  refine Finset.card_nbij' (fun z => p.partnerRank y z) (fun t => p.agentAt y t) ?_ ?_ ?_ ?_
  · intro z hz
    have hz' : p.partnerRank y z < k := by simpa using hz
    have := rank_pos p y z
    simp only [Finset.coe_Ico, Set.mem_Ico]
    exact ⟨this, hz'⟩
  · intro t ht
    have ht' : 1 ≤ t ∧ t < k := by simpa using ht
    have : p.partnerRank y (p.agentAt y t) = t := p.partnerRank_agentAt ht'.1 (by omega)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    omega
  · intro z _
    exact (p.eq_agentAt rfl).symm
  · intro t ht
    have ht' : 1 ≤ t ∧ t < k := by simpa using ht
    exact p.partnerRank_agentAt ht'.1 (by omega)

/-- Double counting. `R` is a symmetric relation ("same component") and `M y z` means "`z` is in
the set `A y`". A pair `y, z` with `¬ R y z` gives at most 1 to the sum of the "out" sets, or 2
if it is mutual. If equality holds, each such pair gives at least 1. -/
theorem s6_double_count {α : Type*} (J : Finset α) (R M : α → α → Prop)
    (hR : ∀ a b, R a b → R b a) :
    (∑ y ∈ J, 2 * (J.filter (fun z => ¬ R y z ∧ M y z)).card ≤
      ∑ y ∈ J, ((J.filter (fun z => ¬ R y z)).card +
        (J.filter (fun z => ¬ R y z ∧ M y z ∧ M z y)).card)) ∧
    (∑ y ∈ J, 2 * (J.filter (fun z => ¬ R y z ∧ M y z)).card =
      ∑ y ∈ J, ((J.filter (fun z => ¬ R y z)).card +
        (J.filter (fun z => ¬ R y z ∧ M y z ∧ M z y)).card) →
      ∀ y ∈ J, ∀ z ∈ J, ¬ R y z → M y z ∨ M z y) := by
  set i1 : α → α → ℕ := fun y z => if ¬ R y z ∧ M y z then 1 else 0 with hi1
  set i2 : α → α → ℕ := fun y z => if ¬ R y z then 1 else 0 with hi2
  set i3 : α → α → ℕ := fun y z => if ¬ R y z ∧ M y z ∧ M z y then 1 else 0 with hi3
  have hL : ∑ y ∈ J, 2 * (J.filter (fun z => ¬ R y z ∧ M y z)).card =
      ∑ y ∈ J, ∑ z ∈ J, (i1 y z + i1 z y) := by
    have h1 : ∀ y, (J.filter (fun z => ¬ R y z ∧ M y z)).card = ∑ z ∈ J, i1 y z := by
      intro y
      rw [Finset.card_filter]
    have h2 : ∑ y ∈ J, ∑ z ∈ J, i1 z y = ∑ y ∈ J, ∑ z ∈ J, i1 y z := Finset.sum_comm
    simp only [Finset.sum_add_distrib, h1, h2, two_mul]
  have hRr : ∑ y ∈ J, ((J.filter (fun z => ¬ R y z)).card +
        (J.filter (fun z => ¬ R y z ∧ M y z ∧ M z y)).card) =
      ∑ y ∈ J, ∑ z ∈ J, (i2 y z + i3 y z) := by
    simp only [Finset.sum_add_distrib, Finset.card_filter, hi2, hi3]
  have hpt : ∀ y z, i1 y z + i1 z y ≤ i2 y z + i3 y z := by
    intro y z
    have hsymm : R z y ↔ R y z := ⟨hR z y, hR y z⟩
    simp only [hi1, hi2, hi3, hsymm]
    by_cases h1 : R y z <;> by_cases h2 : M y z <;> by_cases h3 : M z y <;> simp [h1, h2, h3]
  have hle : ∀ y ∈ J, ∑ z ∈ J, (i1 y z + i1 z y) ≤ ∑ z ∈ J, (i2 y z + i3 y z) :=
    fun y _ => Finset.sum_le_sum (fun z _ => hpt y z)
  rw [hL, hRr]
  refine ⟨Finset.sum_le_sum hle, fun heq y hy z hz hyz => ?_⟩
  have h1 := (Finset.sum_eq_sum_iff_of_le hle).1 heq y hy
  have h2 := (Finset.sum_eq_sum_iff_of_le (fun z _ => hpt y z)).1 h1 z hz
  by_contra hcon
  push_neg at hcon
  have hsymm : R z y ↔ R y z := ⟨hR z y, hR y z⟩
  simp [hi1, hi2, hi3, hsymm, hyz, hcon.1, hcon.2] at h2

/-! ### Definitions for the counting -/

/-- The agents that are not isolated in `G`. -/
noncomputable def s6J (p : CompleteProfile (2 * m + 2)) : Finset (Fin (2 * m + 2)) :=
  Finset.univ.filter (fun i => ¬ Iso p i)

/-- The neighbours of `y` in `G`. -/
noncomputable def s6N (p : CompleteProfile (2 * m + 2)) (y : Fin (2 * m + 2)) :
    Finset (Fin (2 * m + 2)) :=
  Finset.univ.filter (fun u => adj p y u)

/-- `d y`: the rank, in the list of `y`, of the worst neighbour of `y`. -/
noncomputable def s6d (p : CompleteProfile (2 * m + 2)) (y : Fin (2 * m + 2)) : ℕ :=
  (s6N p y).sup (fun u => p.partnerRank y u)

/-- `s6M p y z`: the agent `z` is in the set `A y` (its rank is at most `d y + m - 1`). -/
def s6M (p : CompleteProfile (2 * m + 2)) (y z : Fin (2 * m + 2)) : Prop :=
  p.partnerRank y z < s6d p y + m

section Basic

variable {p : CompleteProfile (2 * m + 2)}

theorem s6_mem_J {y : Fin (2 * m + 2)} : y ∈ s6J p ↔ ¬ Iso p y := by
  simp [s6J]

theorem s6_mem_N {y u : Fin (2 * m + 2)} : u ∈ s6N p y ↔ adj p y u := by
  simp [s6N]

theorem s6_exists_adj {y : Fin (2 * m + 2)} (h : ¬ Iso p y) : ∃ u, adj p y u := by
  unfold Iso at h
  push_neg at h
  exact h

theorem s6_not_iso {y u : Fin (2 * m + 2)} (h : adj p y u) : ¬ Iso p y := fun hi => hi u h

theorem s6_rank_le_d {y u : Fin (2 * m + 2)} (h : adj p y u) : p.partnerRank y u ≤ s6d p y :=
  Finset.le_sup (f := fun u => p.partnerRank y u) (s6_mem_N.2 h)

theorem s6_exists_worst {y u : Fin (2 * m + 2)} (h : adj p y u) :
    ∃ s, adj p y s ∧ p.partnerRank y s = s6d p y := by
  obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup (s6N p y) ⟨u, s6_mem_N.2 h⟩
    (fun u => p.partnerRank y u)
  exact ⟨s, s6_mem_N.1 hs, e.symm⟩

theorem s6_d_pos {y u : Fin (2 * m + 2)} (h : adj p y u) : 1 ≤ s6d p y := by
  obtain ⟨s, hs, e⟩ := s6_exists_worst h
  have := rank_pos p y s
  omega

theorem s6_d_le {y u : Fin (2 * m + 2)} (h : adj p y u) : s6d p y ≤ m := by
  obtain ⟨s, hs, e⟩ := s6_exists_worst h
  have := hs.1
  omega

/-- The neighbours of `y` have different ranks in `1 … d y`. -/
theorem s6_card_N_le (y : Fin (2 * m + 2)) : (s6N p y).card ≤ s6d p y := by
  have e : (Finset.Icc 1 (s6d p y)).card = s6d p y := by
    rw [Nat.card_Icc]
    omega
  rw [← e]
  refine Finset.card_le_card_of_injOn (fun u => p.partnerRank y u) ?_ ?_
  · intro u hu
    have hu' : adj p y u := s6_mem_N.1 (Finset.mem_coe.1 hu)
    have h1 := rank_pos p y u
    have h2 := s6_rank_le_d hu'
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨h1, h2⟩
  · intro a _ b _ hab
    exact rank_inj p hab

/-- If `y` has the one neighbour `s`, then `d y` is the rank of `s`. -/
theorem s6_d_eq_of_unique {y s : Fin (2 * m + 2)} (hs : adj p y s)
    (hu : ∀ u, adj p y u → u = s) : s6d p y = p.partnerRank y s := by
  obtain ⟨t, ht, e⟩ := s6_exists_worst hs
  rw [← e, hu t ht]

theorem s6_card_N_of_unique {y s : Fin (2 * m + 2)} (hs : adj p y s)
    (hu : ∀ u, adj p y u → u = s) : (s6N p y).card = 1 := by
  have : s6N p y = {s} := by
    ext u
    rw [s6_mem_N, Finset.mem_singleton]
    exact ⟨hu u, fun e => e ▸ hs⟩
  rw [this, Finset.card_singleton]

theorem s6_self_not_M {y u : Fin (2 * m + 2)} (h : adj p y u) : ¬ s6M p y y := by
  unfold s6M
  have := s6_d_le h
  rw [rank_self]
  omega

/-- `|A y| = d y + m - 1`. -/
theorem s6_card_A {y u : Fin (2 * m + 2)} (h : adj p y u) :
    (Finset.univ.filter (fun z => s6M p y z)).card = s6d p y + m - 1 := by
  have := s6_d_le h
  have h2 := s6_card_rank_lt p y (k := s6d p y + m) (by omega)
  rw [← h2]
  unfold s6M
  congr

end Basic

/-! ### The numbers of the counting, for one agent `y` -/

/-- `|C y|`: the number of agents in the component of `y`. -/
noncomputable def s6c (p : CompleteProfile (2 * m + 2)) (y : Fin (2 * m + 2)) : ℕ :=
  ((s6J p).filter (fun z => (G p).Reachable y z)).card

/-- The number of agents of `J` that are not in the component of `y`. -/
noncomputable def s6nc (p : CompleteProfile (2 * m + 2)) (y : Fin (2 * m + 2)) : ℕ :=
  ((s6J p).filter (fun z => ¬ (G p).Reachable y z)).card

/-- `|out y|`: the number of agents of `A y` in `J`, not in the component of `y`. -/
noncomputable def s6o (p : CompleteProfile (2 * m + 2)) (y : Fin (2 * m + 2)) : ℕ :=
  ((s6J p).filter (fun z => ¬ (G p).Reachable y z ∧ s6M p y z)).card

/-- `mut y`: the number of mutual partners of `y`. -/
noncomputable def s6mu (p : CompleteProfile (2 * m + 2)) (y : Fin (2 * m + 2)) : ℕ :=
  ((s6J p).filter (fun z => ¬ (G p).Reachable y z ∧ s6M p y z ∧ s6M p z y)).card

/-- `ε y = |A y ∩ I'|`. -/
noncomputable def s6e (p : CompleteProfile (2 * m + 2)) (I' : Finset (Fin (2 * m + 2)))
    (y : Fin (2 * m + 2)) : ℕ :=
  (I'.filter (fun w => s6M p y w)).card

section Basic2

variable {p : CompleteProfile (2 * m + 2)} {I' : Finset (Fin (2 * m + 2))}

theorem s6_c_add_nc (y : Fin (2 * m + 2)) : s6c p y + s6nc p y = (s6J p).card :=
  Finset.filter_card_add_filter_neg_card_eq_card _

theorem s6_exists_of_e_ne {y : Fin (2 * m + 2)} (h : s6e p I' y ≠ 0) :
    ∃ w ∈ I', s6M p y w := by
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  rw [Finset.mem_filter] at hw
  exact ⟨w, hw.1, hw.2⟩

theorem s6_exists_of_mu_ne {y : Fin (2 * m + 2)} (h : s6mu p y ≠ 0) :
    ∃ z, ¬ Iso p z ∧ ¬ (G p).Reachable y z ∧ s6M p y z ∧ s6M p z y := by
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  rw [Finset.mem_filter] at hz
  exact ⟨z, s6_mem_J.1 hz.1, hz.2⟩

end Basic2

namespace Residual

variable {p : CompleteProfile (2 * m + 2)} {v : Fin (2 * m + 2)}
  {I' : Finset (Fin (2 * m + 2))}

theorem s6_card_J (h : Residual p v I') : (s6J p).card + I'.card = 2 * m + 1 := by
  have e : s6J p = Finset.univ \ insert v I' := by
    ext i
    rw [s6_mem_J, h.not_iso_iff]
    simp
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v I'))
  rw [← e, Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem h.fplus.v_notMem] at h1
  omega

/-- (F1) `v ∉ A y`. -/
theorem s6_v_not_M (h : Residual p v I') (hm : 3 ≤ m) {y u : Fin (2 * m + 2)}
    (hyu : adj p y u) : ¬ s6M p y v := by
  obtain ⟨s, hs, e⟩ := s6_exists_worst hyu
  have := h.corV hm hs
  unfold s6M
  omega

/-- (F2) `ε y ≤ 1`; if `ε y = 1`, then `y` has one neighbour only. -/
theorem s6_eps (h : Residual p v I') (hm : 3 ≤ m) {y u : Fin (2 * m + 2)} (hyu : adj p y u) :
    s6e p I' y ≤ 1 ∧
      ((∃ w ∈ I', s6M p y w) → ∃ s, adj p y s ∧ ∀ u', adj p y u' → u' = s) := by
  obtain ⟨s, hs, e⟩ := s6_exists_worst hyu
  have key : ∀ w ∈ I', s6M p y w → (∀ u', adj p y u' → u' = s) ∧ w = x p s := by
    intro w hw hM
    have hC1 : p.partnerRank y w < p.partnerRank y s + m := by rw [e]; exact hM
    obtain ⟨-, h2, -, -, h5, -, -⟩ := h.star hm (adj_symm hs) hw hC1
    exact ⟨h2, eq_x p h5⟩
  refine ⟨Finset.card_le_one.2 ?_, ?_⟩
  · intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rw [(key a ha.1 ha.2).2, (key b hb.1 hb.2).2]
  · rintro ⟨w, hw, hM⟩
    exact ⟨s, hs, (key w hw hM).1⟩

/-- (F3) `|C y| ≤ 2 |N y|`. -/
theorem s6_c_le (h : Residual p v I') {y : Fin (2 * m + 2)} (hy : ¬ Iso p y) :
    s6c p y ≤ 2 * (s6N p y).card := by
  obtain ⟨ν, hν⟩ := exists_maximal p
  have hsub : (s6J p).filter (fun z => (G p).Reachable y z) ⊆
      s6N p y ∪ (s6N p y).image ν := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_union, Finset.mem_image]
    rcases h.near hν hz.2 with h1 | h1 | h1
    · right
      have hy' := h.not_iso_iff.1 hy
      refine ⟨ν y, s6_mem_N.2 (h.maximal_adj hν hy'.1 hy'.2), ?_⟩
      rw [h1]
      exact hν.1.1 y
    · left
      exact s6_mem_N.2 h1
    · right
      exact ⟨ν z, s6_mem_N.2 h1, hν.1.1 z⟩
  calc s6c p y ≤ (s6N p y ∪ (s6N p y).image ν).card := Finset.card_le_card hsub
    _ ≤ (s6N p y).card + ((s6N p y).image ν).card := Finset.card_union_le _ _
    _ ≤ (s6N p y).card + (s6N p y).card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (s6N p y).card := (two_mul _).symm

/-- (F4) `|out y| ≥ d y + m - ε y - |C y|`. -/
theorem s6_out (h : Residual p v I') (hm : 3 ≤ m) {y : Fin (2 * m + 2)} (hy : ¬ Iso p y) :
    s6d p y + m ≤ s6o p y + s6e p I' y + s6c p y := by
  obtain ⟨u, hyu⟩ := s6_exists_adj hy
  have hA := s6_card_A hyu
  have hd := s6_d_pos hyu
  have hyC : y ∈ (s6J p).filter (fun z => (G p).Reachable y z) :=
    Finset.mem_filter.2 ⟨s6_mem_J.2 hy, SimpleGraph.Reachable.refl y⟩
  have hsub : Finset.univ.filter (fun z => s6M p y z) ⊆
      ((s6J p).filter (fun z => ¬ (G p).Reachable y z ∧ s6M p y z) ∪
        I'.filter (fun w => s6M p y w)) ∪
      ((s6J p).filter (fun z => (G p).Reachable y z)).erase y := by
    intro z hz
    have hzM : s6M p y z := (Finset.mem_filter.1 hz).2
    have hzv : z ≠ v := fun e => h.s6_v_not_M hm hyu (e ▸ hzM)
    have hzy : z ≠ y := fun e => s6_self_not_M hyu (e ▸ hzM)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    by_cases hzI : z ∈ I'
    · left; right; exact ⟨hzI, hzM⟩
    · have hzJ : z ∈ s6J p := s6_mem_J.2 (h.not_iso_iff.2 ⟨hzv, hzI⟩)
      by_cases hr : (G p).Reachable y z
      · right; exact ⟨hzy, hzJ, hr⟩
      · left; left; exact ⟨hzJ, hr, hzM⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((s6J p).filter (fun z => ¬ (G p).Reachable y z ∧ s6M p y z) ∪
        I'.filter (fun w => s6M p y w))
    (((s6J p).filter (fun z => (G p).Reachable y z)).erase y)
  have h3 := Finset.card_union_le
    ((s6J p).filter (fun z => ¬ (G p).Reachable y z ∧ s6M p y z))
    (I'.filter (fun w => s6M p y w))
  have h4 := Finset.card_erase_add_one hyC
  unfold s6o s6e s6c
  omega

/-- (F5), first part: an agent with a mutual partner has one neighbour only, and `ε = 0`. -/
theorem s6_mut_one (h : Residual p v I') (hm : 3 ≤ m) {y z : Fin (2 * m + 2)}
    (hy : ¬ Iso p y) (hz : ¬ Iso p z) (hr : ¬ (G p).Reachable y z) (h1 : s6M p y z)
    (h2 : s6M p z y) :
    (∃ s, adj p y s ∧ ∀ u', adj p y u' → u' = s) ∧ ∀ w ∈ I', ¬ s6M p y w := by
  obtain ⟨u, hyu⟩ := s6_exists_adj hy
  obtain ⟨u', hzu⟩ := s6_exists_adj hz
  obtain ⟨s, hs, es⟩ := s6_exists_worst hyu
  obtain ⟨t, ht, et⟩ := s6_exists_worst hzu
  have hi : p.partnerRank y z < p.partnerRank y s + m := by rw [es]; exact h1
  have hii : p.partnerRank z y < p.partnerRank z t + m := by rw [et]; exact h2
  refine ⟨⟨s, hs, (h.mutual_deg_one hm hs ht hr hi hii).1⟩, fun w hw hM => ?_⟩
  refine h.mutual_not_K hm hs ht hr hi hii hw ?_
  rw [es]
  exact hM

/-- (F5), second part: `mut y ≤ 2`. -/
theorem s6_mu_le (h : Residual p v I') (hm : 3 ≤ m) {y : Fin (2 * m + 2)} (hy : ¬ Iso p y) :
    s6mu p y ≤ 2 := by
  obtain ⟨u, hyu⟩ := s6_exists_adj hy
  obtain ⟨s, hs, es⟩ := s6_exists_worst hyu
  have key : ∀ z ∈ (s6J p).filter
      (fun z => ¬ (G p).Reachable y z ∧ s6M p y z ∧ s6M p z y),
      z ≠ x p s → adj p (x p s) z ∧ ∀ u', adj p (x p s) u' → u' = z := by
    intro z hz hne
    rw [Finset.mem_filter] at hz
    obtain ⟨hzJ, hr, h1, h2⟩ := hz
    obtain ⟨u', hzu⟩ := s6_exists_adj (s6_mem_J.1 hzJ)
    obtain ⟨t, ht, et⟩ := s6_exists_worst hzu
    have hi : p.partnerRank y z < p.partnerRank y s + m := by rw [es]; exact h1
    have hii : p.partnerRank z y < p.partnerRank z t + m := by rw [et]; exact h2
    rcases h.mutual_x hm hs ht hr hi hii with hx | hx
    · exact absurd (eq_x p hx) hne
    · have htx : t = x p s := eq_x p hx
      have hu := (h.mutual_deg_one hm hs ht hr hi hii).2
      rw [← htx]
      exact ⟨adj_symm ht, h.deg_one_symm ht hu⟩
  have h1 : (((s6J p).filter
      (fun z => ¬ (G p).Reachable y z ∧ s6M p y z ∧ s6M p z y)).erase (x p s)).card ≤ 1 := by
    refine Finset.card_le_one.2 (fun a ha b hb => ?_)
    rw [Finset.mem_erase] at ha hb
    exact (key b hb.2 hb.1).2 a (key a ha.2 ha.1).1
  have h2 := Finset.pred_card_le_card_erase
    (s := (s6J p).filter (fun z => ¬ (G p).Reachable y z ∧ s6M p y z ∧ s6M p z y))
    (a := x p s)
  unfold s6mu
  omega

/-! ### The bound for one agent -/

/-- An agent with two neighbours: the bound is strict. -/
theorem s6_bound_two (h : Residual p v I') (hm : 3 ≤ m) {y a b : Fin (2 * m + 2)}
    (ha : adj p y a) (hb : adj p y b) (hab : a ≠ b) :
    (s6nc p y + s6mu p y) + (2 * s6e p I' y + 2 * s6c p y) + 2 ≤ 2 * s6d p y + 2 * m := by
  have hy : ¬ Iso p y := s6_not_iso ha
  have hnot : ¬ ∃ s, adj p y s ∧ ∀ u', adj p y u' → u' = s := by
    rintro ⟨s, -, hs⟩
    exact hab ((hs a ha).trans (hs b hb).symm)
  have he : s6e p I' y = 0 := by
    by_contra hne
    exact hnot ((h.s6_eps hm ha).2 (s6_exists_of_e_ne hne))
  have hmu : s6mu p y = 0 := by
    by_contra hne
    obtain ⟨z, hz, hr, h1, h2⟩ := s6_exists_of_mu_ne hne
    exact hnot (h.s6_mut_one hm hy hz hr h1 h2).1
  have hc := h.s6_c_le hy
  have hN := s6_card_N_le (p := p) y
  have hcn := s6_c_add_nc (p := p) y
  have hJ := h.s6_card_J
  have hI := h.three_le_card (by omega)
  omega

/-- An agent with one neighbour. -/
theorem s6_bound_one (h : Residual p v I') (hm : 3 ≤ m) {y s : Fin (2 * m + 2)}
    (hs : adj p y s) (hu : ∀ u, adj p y u → u = s) :
    s6c p y ≤ 2 ∧ s6mu p y + 2 * s6e p I' y ≤ 2 := by
  have hy : ¬ Iso p y := s6_not_iso hs
  have hc := h.s6_c_le hy
  rw [s6_card_N_of_unique hs hu] at hc
  have he := (h.s6_eps hm hs).1
  have hmu := h.s6_mu_le hm hy
  refine ⟨by omega, ?_⟩
  by_cases h0 : s6mu p y = 0
  · omega
  · obtain ⟨z, hz, hr, h1, h2⟩ := s6_exists_of_mu_ne h0
    have h3 := (h.s6_mut_one hm hy hz hr h1 h2).2
    have he0 : s6e p I' y = 0 := by
      by_contra hne
      obtain ⟨w, hw, hM⟩ := s6_exists_of_e_ne hne
      exact h3 w hw hM
    omega

/-- The bound for each agent of `J`. -/
theorem s6_bound (h : Residual p v I') (hm : 3 ≤ m) {y : Fin (2 * m + 2)} (hy : ¬ Iso p y) :
    (s6nc p y + s6mu p y) + (2 * s6e p I' y + 2 * s6c p y) ≤ 2 * s6d p y + 2 * m := by
  obtain ⟨s, hs⟩ := s6_exists_adj hy
  by_cases hu : ∀ u, adj p y u → u = s
  · obtain ⟨h1, h2⟩ := h.s6_bound_one hm hs hu
    have hd := s6_d_pos hs
    have hcn := s6_c_add_nc (p := p) y
    have hJ := h.s6_card_J
    have hI := h.three_le_card (by omega)
    omega
  · push_neg at hu
    obtain ⟨b, hb, hne⟩ := hu
    have := h.s6_bound_two hm hs hb (Ne.symm hne)
    omega

/-- If the bound is an equality for `y`, then `y` has one neighbour, which is its first choice;
`|J| = 2m - 2`; and `mut y + 2 ε y = 2`. -/
theorem s6_tight (h : Residual p v I') (hm : 3 ≤ m) {y : Fin (2 * m + 2)} (hy : ¬ Iso p y)
    (heq : (s6nc p y + s6mu p y) + (2 * s6e p I' y + 2 * s6c p y) = 2 * s6d p y + 2 * m) :
    ∃ s, adj p y s ∧ (∀ u, adj p y u → u = s) ∧ p.partnerRank y s = 1 ∧ s6d p y = 1 ∧
      (s6J p).card + 2 = 2 * m ∧ s6mu p y + 2 * s6e p I' y = 2 := by
  obtain ⟨s, hs⟩ := s6_exists_adj hy
  have hu : ∀ u, adj p y u → u = s := by
    by_contra hu
    push_neg at hu
    obtain ⟨b, hb, hne⟩ := hu
    have := h.s6_bound_two hm hs hb (Ne.symm hne)
    omega
  obtain ⟨h1, h2⟩ := h.s6_bound_one hm hs hu
  have hd := s6_d_pos hs
  have hde := s6_d_eq_of_unique hs hu
  have hcn := s6_c_add_nc (p := p) y
  have hJ := h.s6_card_J
  have hI := h.three_le_card (by omega)
  refine ⟨s, hs, hu, by omega, by omega, by omega, by omega⟩

/-! ### The global count -/

/-- The sum of the bounds is an equality. So the bound of each agent is an equality, and each
pair of agents of `J` in different components gives at least 1 to the sum of the sets `out`. -/
theorem s6_sums (h : Residual p v I') (hm : 3 ≤ m) :
    (∀ y, ¬ Iso p y →
      (s6nc p y + s6mu p y) + (2 * s6e p I' y + 2 * s6c p y) = 2 * s6d p y + 2 * m) ∧
    (∀ y z, ¬ Iso p y → ¬ Iso p z → ¬ (G p).Reachable y z → s6M p y z ∨ s6M p z y) := by
  have hdc := s6_double_count (s6J p) (fun y z => (G p).Reachable y z) (s6M p)
    (fun a b hab => hab.symm)
  have hdc1 : ∑ y ∈ s6J p, 2 * s6o p y ≤ ∑ y ∈ s6J p, (s6nc p y + s6mu p y) := by
    unfold s6o s6nc s6mu
    convert hdc.1
  have hdc2 : ∑ y ∈ s6J p, 2 * s6o p y = ∑ y ∈ s6J p, (s6nc p y + s6mu p y) →
      ∀ y ∈ s6J p, ∀ z ∈ s6J p, ¬ (G p).Reachable y z → s6M p y z ∨ s6M p z y := by
    intro heq
    refine hdc.2 ?_
    unfold s6o s6nc s6mu at heq
    convert heq
  have hP1 : ∀ y ∈ s6J p,
      2 * s6d p y + 2 * m ≤ 2 * s6o p y + (2 * s6e p I' y + 2 * s6c p y) := by
    intro y hy
    have := h.s6_out hm (s6_mem_J.1 hy)
    omega
  have hP3 : ∀ y ∈ s6J p,
      (s6nc p y + s6mu p y) + (2 * s6e p I' y + 2 * s6c p y) ≤ 2 * s6d p y + 2 * m :=
    fun y hy => h.s6_bound hm (s6_mem_J.1 hy)
  have hS1 : ∑ y ∈ s6J p, (2 * s6d p y + 2 * m) ≤
      ∑ y ∈ s6J p, (2 * s6o p y + (2 * s6e p I' y + 2 * s6c p y)) := Finset.sum_le_sum hP1
  have hS3 : ∑ y ∈ s6J p, ((s6nc p y + s6mu p y) + (2 * s6e p I' y + 2 * s6c p y)) ≤
      ∑ y ∈ s6J p, (2 * s6d p y + 2 * m) := Finset.sum_le_sum hP3
  have e1 : ∑ y ∈ s6J p, (2 * s6o p y + (2 * s6e p I' y + 2 * s6c p y)) =
      ∑ y ∈ s6J p, 2 * s6o p y + ∑ y ∈ s6J p, (2 * s6e p I' y + 2 * s6c p y) :=
    Finset.sum_add_distrib
  have e3 : ∑ y ∈ s6J p, ((s6nc p y + s6mu p y) + (2 * s6e p I' y + 2 * s6c p y)) =
      ∑ y ∈ s6J p, (s6nc p y + s6mu p y) + ∑ y ∈ s6J p, (2 * s6e p I' y + 2 * s6c p y) :=
    Finset.sum_add_distrib
  have heq3 : ∑ y ∈ s6J p, ((s6nc p y + s6mu p y) + (2 * s6e p I' y + 2 * s6c p y)) =
      ∑ y ∈ s6J p, (2 * s6d p y + 2 * m) := by omega
  have heq1 : ∑ y ∈ s6J p, 2 * s6o p y = ∑ y ∈ s6J p, (s6nc p y + s6mu p y) := by omega
  refine ⟨fun y hy => ?_, fun y z hy hz hr => ?_⟩
  · exact (Finset.sum_eq_sum_iff_of_le hP3).1 heq3 y (s6_mem_J.2 hy)
  · exact hdc2 heq1 y (s6_mem_J.2 hy) z (s6_mem_J.2 hz) hr

/-- **Section 6.** In the residual case: `|I'| = 3`; each agent `z` of `J` has exactly one
neighbour `z'`, which is its first choice; each agent of `J` has an agent of `I'` in its top
`m`; of two agents of `J` that are not neighbours, at least one has the other in its top `m`. -/
theorem sec6 (h : Residual p v I') (hm : 3 ≤ m) :
    I'.card = 3 ∧
    (∀ z, ¬ Iso p z → ∃ z', adj p z z' ∧ (∀ u, adj p z u → u = z') ∧ p.partnerRank z z' = 1) ∧
    (∀ z, ¬ Iso p z → ∃ w ∈ I', p.partnerRank z w ≤ m) ∧
    (∀ z y, ¬ Iso p z → ¬ Iso p y → z ≠ y → ¬ adj p z y →
      p.partnerRank z y ≤ m ∨ p.partnerRank y z ≤ m) := by
  obtain ⟨hpt, hpair⟩ := h.s6_sums hm
  have key : ∀ y, ¬ Iso p y → ∃ s, adj p y s ∧ (∀ u, adj p y u → u = s) ∧
      p.partnerRank y s = 1 ∧ s6d p y = 1 ∧ (s6J p).card + 2 = 2 * m ∧
      s6mu p y + 2 * s6e p I' y = 2 :=
    fun y hy => h.s6_tight hm hy (hpt y hy)
  have hMtop : ∀ y z, ¬ Iso p y → s6M p y z → p.partnerRank y z ≤ m := by
    intro y z hy hM
    obtain ⟨s, -, -, -, hd, -, -⟩ := key y hy
    unfold s6M at hM
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `J` is not empty: the second choice of an agent of `I'` is in `J`
    obtain ⟨w, hw⟩ := h.fplus.nonempty
    have hr : p.partnerRank w (p.agentAt w 2) = 2 :=
      p.partnerRank_agentAt (by omega) (by omega)
    have hz : ¬ Iso p (p.agentAt w 2) := by
      rw [h.not_iso_iff]
      constructor
      · intro e
        have := h.fplus.last w hw
        rw [e] at hr
        omega
      · intro hzI
        by_cases e : p.agentAt w 2 = w
        · rw [e, rank_self] at hr
          omega
        · have := h.fplus.far w hw _ hzI e (by omega)
          omega
    obtain ⟨s, -, -, -, -, hn, -⟩ := key _ hz
    have := h.s6_card_J
    omega
  · intro z hz
    obtain ⟨s, hs, hu, hr, -⟩ := key z hz
    exact ⟨s, hs, hu, hr⟩
  · intro z hz
    obtain ⟨s, hs, hu, hr, hd, hn, hme⟩ := key z hz
    have hmu : s6mu p z = 0 := by
      by_contra hne
      obtain ⟨z2, hz2, hnr, h1, h2⟩ := s6_exists_of_mu_ne hne
      exact hnr (SimpleGraph.Adj.reachable (G := G p) ⟨hMtop z z2 hz h1, hMtop z2 z hz2 h2⟩)
    have he : s6e p I' z ≠ 0 := by omega
    obtain ⟨w, hw, hM⟩ := s6_exists_of_e_ne he
    exact ⟨w, hw, hMtop z w hz hM⟩
  · intro z y hz hy hne hnadj
    have hnr : ¬ (G p).Reachable z y := by
      intro hr
      obtain ⟨ν, hν⟩ := exists_maximal p
      obtain ⟨s, hs, hu, -⟩ := key z hz
      rcases h.near hν hr with h1 | h1 | h1
      · exact hne h1.symm
      · exact hnadj h1
      · have hz' := h.not_iso_iff.1 hz
        have e1 : ν y = s := hu _ h1
        have e2 : ν z = s := hu _ (h.maximal_adj hν hz'.1 hz'.2)
        have e3 : ν (ν y) = ν (ν z) := by rw [e1, e2]
        rw [hν.1.1, hν.1.1] at e3
        exact hne e3.symm
    rcases hpair z y hz hy hnr with h1 | h1
    · left
      exact hMtop z y hz h1
    · right
      exact hMtop y z hy h1

end Residual

end Roommates.Even
