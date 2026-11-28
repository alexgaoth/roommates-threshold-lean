import RoommatesEven.Defs

/-!
# Perfect pairings of a finite set, and the pairing dichotomy

Pure combinatorics (no ranks). Used for Lemma E2.
-/

namespace Roommates.Even

/-- `P` is a perfect pairing of the set `W`: an involution whose non-fixed points are exactly
the elements of `W`. -/
def IsPairing {α : Type*} (W : Finset α) (P : α → α) : Prop :=
  (∀ i, P (P i) = i) ∧ ∀ i, P i ≠ i ↔ i ∈ W

theorem IsPairing.mem {α : Type*} {W : Finset α} {P : α → α} (h : IsPairing W P) {i : α}
    (hi : i ∈ W) : P i ∈ W := by
  refine (h.2 (P i)).1 ?_
  rw [h.1 i]
  exact fun e => (h.2 i).2 hi e.symm

theorem IsPairing.even_card {α : Type*} [DecidableEq α] {W : Finset α} {P : α → α}
    (h : IsPairing W P) : Even W.card := by
  have hs : ∑ _i ∈ W, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun i _ => P i) (fun _ _ => by decide) (fun i hi _ => (h.2 i).2 hi)
      (fun i hi => h.mem hi) (fun i _ => h.1 i)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  exact ZMod.natCast_eq_zero_iff_even.1 hs

/-! ### Construction of pairings -/

private theorem pairing_empty {α : Type*} : IsPairing (∅ : Finset α) id :=
  ⟨fun _ => rfl, fun i => by simp⟩

/-- A new pair `{a, b}` is added to a pairing. -/
private theorem IsPairing.insert_pair {α : Type*} [DecidableEq α] {T : Finset α} {Q : α → α}
    (hQ : IsPairing T Q) {a b : α} (hab : a ≠ b) (ha : a ∉ T) (hb : b ∉ T) :
    IsPairing (insert a (insert b T))
      (fun i => if i = a then b else if i = b then a else Q i) := by
  have hQa : Q a = a := by
    by_contra h
    exact ha ((hQ.2 a).1 h)
  have hQb : Q b = b := by
    by_contra h
    exact hb ((hQ.2 b).1 h)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases h1 : i = a
    · simp [h1, hab.symm]
    by_cases h2 : i = b
    · simp [h2, hab.symm]
    have e1 : Q i ≠ a := fun h => h1 (by rw [← hQ.1 i, h, hQa])
    have e2 : Q i ≠ b := fun h => h2 (by rw [← hQ.1 i, h, hQb])
    simp [h1, h2, e1, e2, hQ.1 i]
  · by_cases h1 : i = a
    · simp [h1, hab.symm]
    by_cases h2 : i = b
    · simp [h2, hab, hab.symm]
    simp [h1, h2, hQ.2 i]

private theorem pairing_add_pair {α : Type*} [DecidableEq α] {W : Finset α} {a b : α}
    (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b) {P' : α → α}
    (hP' : IsPairing ((W.erase a).erase b) P') : ∃ P, IsPairing W P ∧ P a = b := by
  have hb' : b ∈ W.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h := hP'.insert_pair hab (by simp) (by simp)
  rw [Finset.insert_erase hb', Finset.insert_erase ha] at h
  exact ⟨_, h, by simp⟩

private theorem exists_pairing_aux {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (W : Finset α), W.card = 2 * k → ∃ P, IsPairing W P := by
  intro k
  induction k with
  | zero =>
    intro W hW
    have : W = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    exact ⟨id, pairing_empty⟩
  | succ k ih =>
    intro W hW
    obtain ⟨a, ha⟩ : W.Nonempty := Finset.card_pos.1 (by omega)
    have h1 : (W.erase a).card = 2 * k + 1 := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨b, hb⟩ : (W.erase a).Nonempty := Finset.card_pos.1 (by omega)
    have h2 : ((W.erase a).erase b).card = 2 * k := by
      rw [Finset.card_erase_of_mem hb]
      omega
    obtain ⟨P', hP'⟩ := ih _ h2
    obtain ⟨P, hP, -⟩ := pairing_add_pair ha (Finset.mem_of_mem_erase hb)
      (Finset.ne_of_mem_erase hb).symm hP'
    exact ⟨P, hP⟩

theorem exists_pairing {α : Type*} [DecidableEq α] (W : Finset α) (h : Even W.card) :
    ∃ P, IsPairing W P := by
  obtain ⟨k, hk⟩ := h
  exact exists_pairing_aux k W (by omega)

theorem exists_pairing_with {α : Type*} [DecidableEq α] (W : Finset α) (h : Even W.card)
    {a b : α} (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b) : ∃ P, IsPairing W P ∧ P a = b := by
  obtain ⟨k, hk⟩ := h
  have hb' : b ∈ W.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h1 : (W.erase a).card = W.card - 1 := Finset.card_erase_of_mem ha
  have h2 : ((W.erase a).erase b).card = (W.erase a).card - 1 := Finset.card_erase_of_mem hb'
  have h3 : 0 < (W.erase a).card := Finset.card_pos.2 ⟨b, hb'⟩
  obtain ⟨P', hP'⟩ := exists_pairing_aux (k - 1) ((W.erase a).erase b) (by omega)
  exact pairing_add_pair ha hb hab hP'

/-! ### Tools for the dichotomy -/

/-- The 2-switch: the pairs `{a, b}`, `{c, d}` of `P` become `{a, c}`, `{b, d}`. -/
private theorem pd_switch {α : Type*} [DecidableEq α] {W : Finset α} {P : α → α}
    (hP : IsPairing W P) {a b c d : α} (hPa : P a = b) (hPc : P c = d) (ha : a ∈ W)
    (hc : c ∈ W) (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ Q, IsPairing W Q ∧ Q a = c ∧ Q c = a ∧ Q b = d ∧ Q d = b ∧
      ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → Q i = P i := by
  have hPb : P b = a := by rw [← hPa]; exact hP.1 a
  have hPd : P d = c := by rw [← hPc]; exact hP.1 c
  have hb : b ∈ W := by rw [← hPa]; exact hP.mem ha
  have hd : d ∈ W := by rw [← hPc]; exact hP.mem hc
  have hba : b ≠ a := by rw [← hPa]; exact (hP.2 a).2 ha
  have hdc : d ≠ c := by rw [← hPc]; exact (hP.2 c).2 hc
  have hda : d ≠ a := fun h => hcb (by rw [← hPd, h, hPa])
  have hdb : d ≠ b := fun h => hca (by rw [← hPd, h, hPb])
  obtain ⟨Q, hQ⟩ : ∃ Q : α → α, Q = fun i =>
      if i = a then c else if i = c then a else if i = b then d else if i = d then b else P i :=
    ⟨_, rfl⟩
  have qa : Q a = c := by simp [hQ]
  have qc : Q c = a := by simp [hQ, hca]
  have qb : Q b = d := by simp [hQ, hba, Ne.symm hcb]
  have qd : Q d = b := by simp [hQ, hda, hdc, hdb]
  have qo : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → Q i = P i := by
    intro i h1 h2 h3 h4
    simp [hQ, h1, h2, h3, h4]
  refine ⟨Q, ⟨fun i => ?_, fun i => ?_⟩, qa, qc, qb, qd, qo⟩
  · by_cases h1 : i = a
    · rw [h1, qa, qc]
    by_cases h2 : i = b
    · rw [h2, qb, qd]
    by_cases h3 : i = c
    · rw [h3, qc, qa]
    by_cases h4 : i = d
    · rw [h4, qd, qb]
    have e1 : P i ≠ a := fun h => h2 (by rw [← hP.1 i, h, hPa])
    have e2 : P i ≠ b := fun h => h1 (by rw [← hP.1 i, h, hPb])
    have e3 : P i ≠ c := fun h => h4 (by rw [← hP.1 i, h, hPc])
    have e4 : P i ≠ d := fun h => h3 (by rw [← hP.1 i, h, hPd])
    rw [qo i h1 h2 h3 h4, qo (P i) e1 e2 e3 e4, hP.1]
  · by_cases h1 : i = a
    · rw [h1, qa]
      exact ⟨fun _ => ha, fun _ => hca⟩
    by_cases h2 : i = b
    · rw [h2, qb]
      exact ⟨fun _ => hb, fun _ => hdb⟩
    by_cases h3 : i = c
    · rw [h3, qc]
      exact ⟨fun _ => hc, fun _ => Ne.symm hca⟩
    by_cases h4 : i = d
    · rw [h4, qd]
      exact ⟨fun _ => hd, fun _ => Ne.symm hdb⟩
    rw [qo i h1 h2 h3 h4]
    exact hP.2 i

/-- The 3-rotation: the pairs `{a, b}`, `{p, q}`, `{r, s}` of `P` become `{a, r}`, `{b, p}`,
`{q, s}`. If `a` is the only element of `W` that `P` matches to its forbidden partner, and the
new pairs are not forbidden, then the new pairing has no forbidden pair. -/
private theorem pd_rotate {α : Type*} [DecidableEq α] {W : Finset α} {l P : α → α}
    (hP : IsPairing W P) {a b p q r s : α} (hPa : P a = b) (hPp : P p = q) (hPr : P r = s)
    (ha : a ∈ W) (hp : p ∈ W) (hr : r ∈ W)
    (hpa : p ≠ a) (hpb : p ≠ b) (hra : r ≠ a) (hrb : r ≠ b) (hrp : r ≠ p) (hrq : r ≠ q)
    (honly : ∀ i ∈ W, l i = P i → i = a)
    (h1 : l a ≠ r) (h2 : l r ≠ a) (h3 : l b ≠ p) (h4 : l p ≠ b) (h5 : l q ≠ s) (h6 : l s ≠ q) :
    ∃ Q, IsPairing W Q ∧ ∀ i ∈ W, Q i ≠ l i := by
  have hPb : P b = a := by rw [← hPa]; exact hP.1 a
  have hb : b ∈ W := by rw [← hPa]; exact hP.mem ha
  obtain ⟨Q1, hQ1, q1b, q1p, q1a, q1q, q1o⟩ := pd_switch hP hPb hPp hb hp hpb hpa
  have q1r : Q1 r = s := by rw [q1o r hrb hra hrp hrq, hPr]
  obtain ⟨Q2, hQ2, q2a, q2r, q2q, q2s, q2o⟩ := pd_switch hQ1 q1a q1r ha hr hra hrq
  refine ⟨Q2, hQ2, fun i hi => ?_⟩
  by_cases e1 : i = a
  · rw [e1, q2a]; exact Ne.symm h1
  by_cases e2 : i = r
  · rw [e2, q2r]; exact Ne.symm h2
  by_cases e3 : i = q
  · rw [e3, q2q]; exact Ne.symm h5
  by_cases e4 : i = s
  · rw [e4, q2s]; exact Ne.symm h6
  rw [q2o i e1 e3 e2 e4]
  by_cases e5 : i = b
  · rw [e5, q1b]; exact Ne.symm h3
  by_cases e6 : i = p
  · rw [e6, q1p]; exact Ne.symm h4
  rw [q1o i e5 e1 e6 e3]
  exact fun h => e1 (honly i hi h.symm)

/-- The number of elements of `W` that `P` matches to their forbidden partner. -/
private def pdN {α : Type*} [DecidableEq α] (W : Finset α) (l P : α → α) : ℕ :=
  ∑ i ∈ W, if l i = P i then 1 else 0

private theorem pd_exists_min {α : Type*} [DecidableEq α] (W : Finset α) (hW : Even W.card)
    (l : α → α) : ∃ P, IsPairing W P ∧ ∀ Q, IsPairing W Q → pdN W l P ≤ pdN W l Q := by
  classical
  obtain ⟨P0, hP0⟩ := exists_pairing W hW
  have hex : ∃ n, ∃ P, IsPairing W P ∧ pdN W l P = n := ⟨_, P0, hP0, rfl⟩
  obtain ⟨P, hP, hn⟩ := Nat.find_spec hex
  refine ⟨P, hP, fun Q hQ => ?_⟩
  rw [hn]
  exact Nat.find_min' hex ⟨Q, hQ, rfl⟩

private theorem pd_sum_four {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (f : α → ℕ) :
    ∑ i ∈ ({a, b, c, d} : Finset α), f i = f a + f b + f c + f d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  ring

private theorem pdN_split {α : Type*} [DecidableEq α] {W : Finset α} {l P X : α → α}
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hS : ({a, b, c, d} : Finset α) ⊆ W)
    (hX : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → X i = P i) :
    pdN W l X = (∑ i ∈ W \ {a, b, c, d}, if l i = P i then 1 else 0) +
      ((if l a = X a then 1 else 0) + (if l b = X b then 1 else 0) +
        (if l c = X c then 1 else 0) + (if l d = X d then 1 else 0)) := by
  unfold pdN
  rw [← Finset.sum_sdiff hS, pd_sum_four hab hac had hbc hbd hcd]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (Finset.mem_sdiff.1 hi).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
  rw [hX i hi'.1 hi'.2.1 hi'.2.2.1 hi'.2.2.2]

private theorem pd_ind_excl {α : Type*} [DecidableEq α] {u v : α} (w : α) (h : u ≠ v) :
    (if w = u then 1 else 0 : ℕ) + (if w = v then 1 else 0) ≤ 1 := by
  by_cases h1 : w = u
  · have h2 : w ≠ v := fun e => h (h1.symm.trans e)
    rw [if_pos h1, if_neg h2]
  · rw [if_neg h1]
    split_ifs <;> omega

/-- Step 1 of the dichotomy (2-switches at a pairing with the minimal count). -/
private theorem pd_step1 {α : Type*} [DecidableEq α] {W : Finset α} {l P : α → α}
    (hP : IsPairing W P) (hmin : ∀ Q, IsPairing W Q → pdN W l P ≤ pdN W l Q)
    {a b c d : α} (ha : a ∈ W) (hc : c ∈ W) (hPa : P a = b) (hPc : P c = d)
    (hca : c ≠ a) (hcb : c ≠ b) (hla : l a = b) :
    l b ≠ a ∧ l c ≠ d ∧ l d ≠ c ∧ (l c = a ∨ l b = d ∨ l d = b) ∧
      (l d = a ∨ l b = c ∨ l c = b) := by
  have hPb : P b = a := by rw [← hPa]; exact hP.1 a
  have hPd : P d = c := by rw [← hPc]; exact hP.1 c
  have hb : b ∈ W := by rw [← hPa]; exact hP.mem ha
  have hd : d ∈ W := by rw [← hPc]; exact hP.mem hc
  have hab : a ≠ b := by rw [← hPa]; exact fun h => (hP.2 a).2 ha h.symm
  have hcd : c ≠ d := by rw [← hPc]; exact fun h => (hP.2 c).2 hc h.symm
  have hda : d ≠ a := fun h => hcb (by rw [← hPd, h, hPa])
  have hdb : d ≠ b := fun h => hca (by rw [← hPd, h, hPb])
  have hac : a ≠ c := Ne.symm hca
  have had : a ≠ d := Ne.symm hda
  have hbc : b ≠ c := Ne.symm hcb
  have hbd : b ≠ d := Ne.symm hdb
  obtain ⟨Q1, hQ1, q1a, q1c, q1b, q1d, q1o⟩ := pd_switch hP hPa hPc ha hc hca hcb
  obtain ⟨Q2, hQ2, q2a, q2d, q2b, q2c, q2o⟩ := pd_switch hP hPa hPd ha hd hda hdb
  have hS : ({a, b, c, d} : Finset α) ⊆ W := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h | h <;> rw [h] <;> assumption
  have s0 := pdN_split (l := l) (P := P) (X := P) hab hac had hbc hbd hcd hS
    (fun _ _ _ _ _ => rfl)
  have s1 := pdN_split (l := l) (P := P) (X := Q1) hab hac had hbc hbd hcd hS q1o
  have s2 := pdN_split (l := l) (P := P) (X := Q2) hab hac had hbc hbd hcd hS
    (fun i e1 e2 e3 e4 => q2o i e1 e2 e4 e3)
  have m1 := hmin Q1 hQ1
  have m2 := hmin Q2 hQ2
  rw [s0, s1] at m1
  rw [s0, s2] at m2
  rw [hPa, hPb, hPc, hPd, q1a, q1b, q1c, q1d, hla, if_pos rfl, if_neg hbc] at m1
  rw [hPa, hPb, hPc, hPd, q2a, q2b, q2c, q2d, hla, if_pos rfl, if_neg hbd] at m2
  have x1 := pd_ind_excl (l b) had
  have x2 := pd_ind_excl (l b) hac
  have x3 := pd_ind_excl (l b) hcd
  have y1 := pd_ind_excl (l c) hda
  have y2 := pd_ind_excl (l c) hdb
  have y3 := pd_ind_excl (l c) hab
  have z1 := pd_ind_excl (l d) hcb
  have z2 := pd_ind_excl (l d) hca
  have z3 := pd_ind_excl (l d) hab
  have n1 : (if l b = a then 1 else 0 : ℕ) = 0 := by omega
  have n2 : (if l c = d then 1 else 0 : ℕ) = 0 := by omega
  have n3 : (if l d = c then 1 else 0 : ℕ) = 0 := by omega
  have n4 : 0 < (if l b = d then 1 else 0 : ℕ) + (if l c = a then 1 else 0) +
      (if l d = b then 1 else 0) := by omega
  have n5 : 0 < (if l b = c then 1 else 0 : ℕ) + (if l c = b then 1 else 0) +
      (if l d = a then 1 else 0) := by omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · rw [if_pos h] at n1
    omega
  · rw [if_pos h] at n2
    omega
  · rw [if_pos h] at n3
    omega
  · by_contra hcon
    push_neg at hcon
    rw [if_neg hcon.2.1, if_neg hcon.1, if_neg hcon.2.2] at n4
    omega
  · by_contra hcon
    push_neg at hcon
    rw [if_neg hcon.2.1, if_neg hcon.2.2, if_neg hcon.1] at n5
    omega

/-- The case analysis of the dichotomy (Step 2). -/
private theorem pd_core {α : Type*} [DecidableEq α] {W : Finset α} {l P : α → α}
    (hP : IsPairing W P) {a b ds : α} (ha : a ∈ W) (hPa : P a = b) (hla : l a = b)
    (hlb : l b = ds) (hlba : ds ≠ a)
    (hE : ∀ u ∈ W, u ≠ a → u ≠ b → l u = a ∨ ds = P u ∨ l (P u) = b)
    (hR : ∀ p r, (p ∈ W ∧ p ≠ a ∧ p ≠ b) → (r ∈ W ∧ r ≠ a ∧ r ≠ b) → r ≠ p → r ≠ P p →
      l r ≠ a → ds ≠ p → l p ≠ b → l (P p) ≠ P r → l (P r) ≠ P p → False) :
    (∃ v ∈ W, ∀ u ∈ W, u ≠ v → l u = v) ∨
    (∃ v ∈ W, ∃ u0 ∈ W, u0 ≠ v ∧ l v = u0 ∧ l u0 ≠ v ∧ ∀ u ∈ W, u ≠ v → u ≠ u0 → l u = v) ∨
    (∃ a b c d, W = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      l a = b ∧ l b = c ∧ l c = a) := by
  have hPb : P b = a := by rw [← hPa]; exact hP.1 a
  have hab : a ≠ b := by rw [← hPa]; exact fun h => (hP.2 a).2 ha h.symm
  have hb : b ∈ W := by rw [← hPa]; exact hP.mem ha
  -- the set of the other elements is closed under `P`
  have hO : ∀ u, (u ∈ W ∧ u ≠ a ∧ u ≠ b) → (P u ∈ W ∧ P u ≠ a ∧ P u ≠ b) := by
    rintro u ⟨hu, hua, hub⟩
    refine ⟨hP.mem hu, fun h => hub ?_, fun h => hua ?_⟩
    · rw [← hP.1 u, h, hPa]
    · rw [← hP.1 u, h, hPb]
  -- a pair that does not contain `l b` has type A or type B
  have hcls : ∀ u, (u ∈ W ∧ u ≠ a ∧ u ≠ b) → ds ≠ u → ds ≠ P u →
      (l u = a ∧ l (P u) = a) ∨ (l u = b ∧ l (P u) = b) := by
    intro u hu h1 h2
    have e1 := hE u hu.1 hu.2.1 hu.2.2
    have hu' := hO u hu
    have e2 := hE (P u) hu'.1 hu'.2.1 hu'.2.2
    rw [hP.1 u] at e2
    rcases e1 with e1 | e1 | e1
    · rcases e2 with e2 | e2 | e2
      · exact Or.inl ⟨e1, e2⟩
      · exact absurd e2 h1
      · exact absurd (e1.symm.trans e2) hab
    · exact absurd e1 h2
    · rcases e2 with e2 | e2 | e2
      · exact absurd (e2.symm.trans e1) hab
      · exact absurd e2 h1
      · exact Or.inr ⟨e2, e1⟩
  -- a pair of type A and a pair of type B cannot both exist
  have hAB : ∀ c e, (c ∈ W ∧ c ≠ a ∧ c ≠ b) → (e ∈ W ∧ e ≠ a ∧ e ≠ b) → ds ≠ c →
      l c = a → l (P c) = a → l e = b → l (P e) = b → False := by
    intro c e hc he h1 hc1 hc2 he1 he2
    have hc' := hO c hc
    have he' := hO e he
    refine hR c e hc he ?_ ?_ ?_ h1 ?_ ?_ ?_
    · intro h
      rw [h] at he1
      exact hab (hc1.symm.trans he1)
    · intro h
      rw [h] at he1
      exact hab (hc2.symm.trans he1)
    · rw [he1]
      exact hab.symm
    · rw [hc1]
      exact hab
    · rw [hc2]
      exact he'.2.1.symm
    · rw [he2]
      exact hc'.2.2.symm
  by_cases hsp : ds ∈ W ∧ ds ≠ a ∧ ds ≠ b
  · -- Case II: `l b = ds` is in another pair `{ds, cs}`
    obtain ⟨cs, hPds⟩ : ∃ cs, P ds = cs := ⟨_, rfl⟩
    have hcs : cs ∈ W ∧ cs ≠ a ∧ cs ≠ b := by rw [← hPds]; exact hO ds hsp
    have hPcs : P cs = ds := by rw [← hPds]; exact hP.1 ds
    have hdc : ds ≠ cs := by rw [← hPds]; exact fun h => (hP.2 ds).2 hsp.1 h.symm
    have h1 : l ds = a ∨ l cs = b := by
      rcases hE ds hsp.1 hsp.2.1 hsp.2.2 with e | e | e
      · exact Or.inl e
      · exact absurd e.symm ((hP.2 ds).2 hsp.1)
      · rw [hPds] at e
        exact Or.inr e
    have hN : ∀ u, (u ∈ W ∧ u ≠ a ∧ u ≠ b) → u ≠ ds → u ≠ cs →
        (l u = a ∧ l (P u) = a) ∨ (l u = b ∧ l (P u) = b) := by
      intro u hu e1 e2
      refine hcls u hu (Ne.symm e1) (fun h => e2 ?_)
      rw [← hP.1 u, ← h, hPds]
    by_cases hA : ∃ c, (c ∈ W ∧ c ≠ a ∧ c ≠ b) ∧ c ≠ ds ∧ c ≠ cs ∧ l c = a
    · -- II-A
      obtain ⟨c, hc, hcd, hcc, hca⟩ := hA
      have hc2 : l (P c) = a := by
        rcases hN c hc hcd hcc with h | h
        · exact h.2
        · exact absurd (hca.symm.trans h.1) hab
      have hc' := hO c hc
      have hPc_ds : P c ≠ ds := fun h => hcc (by rw [← hP.1 c, h, hPds])
      have hPc_cs : P c ≠ cs := fun h => hcd (by rw [← hP.1 c, h, hPcs])
      by_cases h2 : l ds = a
      · by_cases h3 : l cs = a
        · right; left
          refine ⟨a, ha, b, hb, hab.symm, hla, ?_, fun u hu hua hub => ?_⟩
          · rw [hlb]
            exact hsp.2.1
          · by_cases hud : u = ds
            · rw [hud]; exact h2
            by_cases huc : u = cs
            · rw [huc]; exact h3
            rcases hN u ⟨hu, hua, hub⟩ hud huc with h | h
            · exact h.1
            · exact (hAB c u hc ⟨hu, hua, hub⟩ (Ne.symm hcd) hca hc2 h.1 h.2).elim
        · exfalso
          refine hR c cs hc hcs ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · exact Ne.symm hcc
          · exact Ne.symm hPc_cs
          · exact h3
          · exact Ne.symm hcd
          · rw [hca]; exact hab
          · rw [hc2, hPcs]; exact hsp.2.1.symm
          · rw [hPcs, h2]; exact hc'.2.1.symm
      · have h3 : l cs = b := h1.resolve_left h2
        exfalso
        refine hR c ds hc hsp ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact Ne.symm hcd
        · exact Ne.symm hPc_ds
        · exact h2
        · exact Ne.symm hcd
        · rw [hca]; exact hab
        · rw [hc2, hPds]; exact hcs.2.1.symm
        · rw [hPds, h3]; exact hc'.2.2.symm
    · -- II-B
      have hB : ∀ u, (u ∈ W ∧ u ≠ a ∧ u ≠ b) → u ≠ ds → u ≠ cs → l u = b := by
        intro u hu hud huc
        rcases hN u hu hud huc with h | h
        · exact absurd ⟨u, hu, hud, huc, h.1⟩ hA
        · exact h.1
      by_cases h2 : l cs = b
      · by_cases h3 : l ds = b
        · left
          refine ⟨b, hb, fun u hu hub => ?_⟩
          by_cases hua : u = a
          · rw [hua]; exact hla
          by_cases hud : u = ds
          · rw [hud]; exact h3
          by_cases huc : u = cs
          · rw [huc]; exact h2
          exact hB u ⟨hu, hua, hub⟩ hud huc
        · right; left
          refine ⟨b, hb, ds, hsp.1, hsp.2.2, hlb, h3, fun u hu hub hud => ?_⟩
          by_cases hua : u = a
          · rw [hua]; exact hla
          by_cases huc : u = cs
          · rw [huc]; exact h2
          exact hB u ⟨hu, hua, hub⟩ hud huc
      · have h3 : l ds = a := h1.resolve_right h2
        by_cases hNe : ∃ e, (e ∈ W ∧ e ≠ a ∧ e ≠ b) ∧ e ≠ ds ∧ e ≠ cs
        · obtain ⟨e, he, hed, hec⟩ := hNe
          have he1 := hB e he hed hec
          have he' := hO e he
          exfalso
          refine hR cs e hcs he ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · exact hec
          · rw [hPcs]; exact hed
          · rw [he1]; exact hab.symm
          · exact hdc
          · exact h2
          · rw [hPcs, h3]; exact he'.2.1.symm
          · have hPe_ds : P e ≠ ds := fun h => hec (by rw [← hP.1 e, h, hPds])
            have hPe_cs : P e ≠ cs := fun h => hed (by rw [← hP.1 e, h, hPcs])
            rw [hB (P e) he' hPe_ds hPe_cs, hPcs]
            exact hsp.2.2.symm
        · right; right
          refine ⟨a, b, ds, cs, ?_, hab, hsp.2.1.symm, hcs.2.1.symm, hsp.2.2.symm,
            hcs.2.2.symm, hdc, hla, hlb, h3⟩
          ext u
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hu
            by_contra hcon
            push_neg at hcon
            exact hNe ⟨u, ⟨hu, hcon.1, hcon.2.1⟩, hcon.2.2.1, hcon.2.2.2⟩
          · rintro (h | h | h | h)
            · rw [h]; exact ha
            · rw [h]; exact hb
            · rw [h]; exact hsp.1
            · rw [h]; exact hcs.1
  · -- Case I: `l b` is not in another pair
    have hns : ∀ u, (u ∈ W ∧ u ≠ a ∧ u ≠ b) → ds ≠ u := fun u hu h => hsp (h ▸ hu)
    have hcls' : ∀ u, (u ∈ W ∧ u ≠ a ∧ u ≠ b) →
        (l u = a ∧ l (P u) = a) ∨ (l u = b ∧ l (P u) = b) :=
      fun u hu => hcls u hu (hns u hu) (hns (P u) (hO u hu))
    by_cases hA : ∃ c, (c ∈ W ∧ c ≠ a ∧ c ≠ b) ∧ l c = a
    · obtain ⟨c, hc, hca⟩ := hA
      have hc2 : l (P c) = a := by
        rcases hcls' c hc with h | h
        · exact h.2
        · exact absurd (hca.symm.trans h.1) hab
      right; left
      refine ⟨a, ha, b, hb, hab.symm, hla, ?_, fun u hu hua hub => ?_⟩
      · rw [hlb]
        exact hlba
      · rcases hcls' u ⟨hu, hua, hub⟩ with h | h
        · exact h.1
        · exact (hAB c u hc ⟨hu, hua, hub⟩ (hns c hc) hca hc2 h.1 h.2).elim
    · left
      refine ⟨b, hb, fun u hu hub => ?_⟩
      by_cases hua : u = a
      · rw [hua]; exact hla
      rcases hcls' u ⟨hu, hua, hub⟩ with h | h
      · exact absurd ⟨u, ⟨hu, hua, hub⟩, h.1⟩ hA
      · exact h.1

/-- **Pairing dichotomy.** Each element `i` of `W` forbids one partner, `l i`. Then `W` has a
perfect pairing with no forbidden pair, or `W` is a full star, a near star, or a set of 4
elements with a directed triangle. -/
theorem pairing_dichotomy {α : Type*} [DecidableEq α] [Fintype α] (W : Finset α)
    (hW : Even W.card) (l : α → α) (hl : ∀ i ∈ W, l i ≠ i) :
    (∃ P, IsPairing W P ∧ ∀ i ∈ W, P i ≠ l i) ∨
    (∃ v ∈ W, ∀ u ∈ W, u ≠ v → l u = v) ∨
    (∃ v ∈ W, ∃ u0 ∈ W, u0 ≠ v ∧ l v = u0 ∧ l u0 ≠ v ∧ ∀ u ∈ W, u ≠ v → u ≠ u0 → l u = v) ∨
    (∃ a b c d, W = {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      l a = b ∧ l b = c ∧ l c = a) := by
  have _ := hl
  by_cases hgood : ∃ P, IsPairing W P ∧ ∀ i ∈ W, P i ≠ l i
  · exact Or.inl hgood
  right
  -- a pairing with the minimal number of forbidden pairs
  obtain ⟨P, hP, hmin⟩ := pd_exists_min W hW l
  have hlast : ∃ a ∈ W, l a = P a := by
    by_contra h
    push_neg at h
    exact hgood ⟨P, hP, fun i hi => (h i hi).symm⟩
  obtain ⟨a, ha, hla⟩ := hlast
  obtain ⟨b, hPa⟩ : ∃ b, P a = b := ⟨_, rfl⟩
  rw [hPa] at hla
  have hPb : P b = a := by rw [← hPa]; exact hP.1 a
  have hb : b ∈ W := by rw [← hPa]; exact hP.mem ha
  by_cases hex : ∃ c, c ∈ W ∧ c ≠ a ∧ c ≠ b
  · obtain ⟨c0, hc0, hc0a, hc0b⟩ := hex
    have hS : ∀ c ∈ W, c ≠ a → c ≠ b →
        l b ≠ a ∧ l c ≠ P c ∧ l (P c) ≠ c ∧ (l c = a ∨ l b = P c ∨ l (P c) = b) ∧
          (l (P c) = a ∨ l b = c ∨ l c = b) :=
      fun c hc hca hcb => pd_step1 hP hmin ha hc hPa rfl hca hcb hla
    have hlba : l b ≠ a := (hS c0 hc0 hc0a hc0b).1
    have honly : ∀ i ∈ W, l i = P i → i = a := by
      intro i hi h
      by_contra hia
      by_cases hib : i = b
      · rw [hib, hPb] at h
        exact hlba h
      · exact (hS i hi hia hib).2.1 h
    refine pd_core hP ha hPa hla rfl hlba (fun u hu hua hub => (hS u hu hua hub).2.2.2.1) ?_
    intro p r hp hr hrp hrq h2 h3 h4 h5 h6
    apply hgood
    exact pd_rotate hP hPa rfl rfl ha hp.1 hr.1 hp.2.1 hp.2.2 hr.2.1 hr.2.2 hrp hrq honly
      (by rw [hla]; exact hr.2.2.symm) h2 h3 h4 h5 h6
  · left
    refine ⟨b, hb, fun u hu hub => ?_⟩
    by_cases hua : u = a
    · rw [hua]; exact hla
    · exact absurd ⟨u, hu, hua, hub⟩ hex

end Roommates.Even
