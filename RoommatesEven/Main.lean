import RoommatesEven.Sec7

/-!
# The theorem for an even number of agents, and the bound on the stability threshold
-/

namespace Roommates

/-- **Theorem.** For `m ≥ 3`, each complete strict profile on `2m + 2` agents has an `m`-stable
perfect matching. -/
theorem Even.exists_mstable {m : ℕ} (hm : 3 ≤ m) (p : CompleteProfile (2 * m + 2)) :
    ∃ μ, Even.PM μ ∧ Even.MStable p μ := by
  by_contra hbad
  have hbad' : Even.Bad p := hbad
  obtain ⟨v, I', hres⟩ := Even.exists_residual (hm := by omega) hbad'
  exact hres.false hm

/-- The theorem in the terms of the problem statement, `2m + 2` agents. -/
theorem even_case {m : ℕ} (hm : 3 ≤ m) (p : CompleteProfile (2 * m + 2)) :
    ∃ μ : Matching (Fin (2 * m + 2)), IsKStable ⊤ p.partnerRank m μ := by
  obtain ⟨μ, hμ, hs⟩ := Even.exists_mstable hm p
  exact Even.isKStable_of hμ hs

/-! ### The odd case: one more agent `d` (the last element), that all others rank last

The old agent `i : Fin (n + 1)` is the agent `emb i : Fin (n + 2)` with the same value; the new
agent `d` is the agent with the value `n + 1`. -/

namespace MainAux

variable {n : ℕ}

/-- The old agent `i` as an agent of the extended profile. -/
private def emb (i : Fin (n + 1)) : Fin (n + 2) := ⟨i.val, by omega⟩

private theorem emb_injective : Function.Injective (emb (n := n)) := by
  intro i j h
  have hv : (emb i).val = (emb j).val := congrArg Fin.val h
  exact Fin.ext hv

/-- The zero-based rank function of the extended profile. An old agent `a` gives the other old
agents their old ranks (`0 … n - 1`), the new agent the rank `n`, itself the rank `n + 1`. The
new agent ranks the agents in the order of their values. -/
private def rk (p : CompleteProfile (n + 1)) (a b : Fin (n + 2)) : Fin (n + 2) :=
  if ha : a.val < n + 1 then
    if hb : b.val < n + 1 then
      if b.val = a.val then ⟨n + 1, by omega⟩
      else ⟨(p.rank ⟨a.val, ha⟩ ⟨b.val, hb⟩).val, by omega⟩
    else ⟨n, by omega⟩
  else b

private theorem rank_lt (p : CompleteProfile (n + 1)) {i j : Fin (n + 1)} (h : j ≠ i) :
    (p.rank i j).val < n := by
  have h1 := p.self_last i
  have h2 : (p.rank i j).val < n + 1 := (p.rank i j).isLt
  have h3 : p.rank i j ≠ p.rank i i := fun e => h ((p.rank i).injective e)
  have h4 : (p.rank i j).val ≠ (p.rank i i).val := fun e => h3 (Fin.ext e)
  omega

private theorem rk_old_old (p : CompleteProfile (n + 1)) (i j : Fin (n + 1)) (h : j ≠ i) :
    (rk p (emb i) (emb j)).val = (p.rank i j).val := by
  have hi : (emb i).val < n + 1 := i.isLt
  have hj : (emb j).val < n + 1 := j.isLt
  have hne : ¬ (emb j).val = (emb i).val := fun e => h (Fin.ext e)
  unfold rk
  rw [dif_pos hi, dif_pos hj, if_neg hne]
  rfl

private theorem rk_old_self (p : CompleteProfile (n + 1)) (i : Fin (n + 1)) :
    (rk p (emb i) (emb i)).val = n + 1 := by
  have hi : (emb i).val < n + 1 := i.isLt
  unfold rk
  rw [dif_pos hi, dif_pos hi, if_pos rfl]

private theorem rk_old_last (p : CompleteProfile (n + 1)) (i : Fin (n + 1)) (b : Fin (n + 2))
    (hb : b.val = n + 1) : (rk p (emb i) b).val = n := by
  have hi : (emb i).val < n + 1 := i.isLt
  have hb' : ¬ b.val < n + 1 := by omega
  unfold rk
  rw [dif_pos hi, dif_neg hb']

private theorem rk_last (p : CompleteProfile (n + 1)) (a : Fin (n + 2)) (ha : a.val = n + 1)
    (b : Fin (n + 2)) : rk p a b = b := by
  have ha' : ¬ a.val < n + 1 := by omega
  unfold rk
  rw [dif_neg ha']

private theorem cases_emb (i : Fin (n + 1)) (b : Fin (n + 2)) :
    b = emb i ∨ (∃ j, j ≠ i ∧ b = emb j) ∨ b.val = n + 1 := by
  by_cases hb : b.val < n + 1
  · by_cases hbi : b.val = i.val
    · exact Or.inl (Fin.ext hbi)
    · exact Or.inr (Or.inl ⟨⟨b.val, hb⟩, fun e => hbi (congrArg Fin.val e), Fin.ext rfl⟩)
  · have := b.isLt
    exact Or.inr (Or.inr (by omega))

private theorem rk_injective (p : CompleteProfile (n + 1)) (a : Fin (n + 2)) :
    Function.Injective (rk p a) := by
  intro b c hbc
  by_cases ha : a.val < n + 1
  · obtain ⟨i, rfl⟩ : ∃ i, a = emb i := ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
    have hv := congrArg Fin.val hbc
    rcases cases_emb i b with rfl | ⟨j, hj, rfl⟩ | hb <;>
      rcases cases_emb i c with rfl | ⟨k, hk, rfl⟩ | hc
    · rfl
    · rw [rk_old_self, rk_old_old p i k hk] at hv
      have := rank_lt p hk
      omega
    · rw [rk_old_self, rk_old_last p i c hc] at hv
      omega
    · rw [rk_old_old p i j hj, rk_old_self] at hv
      have := rank_lt p hj
      omega
    · rw [rk_old_old p i j hj, rk_old_old p i k hk] at hv
      have hjk : j = k := (p.rank i).injective (Fin.ext hv)
      rw [hjk]
    · rw [rk_old_old p i j hj, rk_old_last p i c hc] at hv
      have := rank_lt p hj
      omega
    · rw [rk_old_last p i b hb, rk_old_self] at hv
      omega
    · rw [rk_old_last p i b hb, rk_old_old p i k hk] at hv
      have := rank_lt p hk
      omega
    · exact Fin.ext (by omega)
  · have := a.isLt
    rw [rk_last p a (by omega), rk_last p a (by omega)] at hbc
    exact hbc

/-- The extended profile: the profile `p` and one more agent, that all old agents rank last. -/
private noncomputable def ext (p : CompleteProfile (n + 1)) : CompleteProfile (n + 2) where
  rank a := Equiv.ofBijective (rk p a) (Finite.injective_iff_bijective.1 (rk_injective p a))
  self_last a := by
    show (rk p a a).val + 1 = n + 2
    by_cases ha : a.val < n + 1
    · obtain ⟨i, rfl⟩ : ∃ i, a = emb i := ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
      rw [rk_old_self]
    · have := a.isLt
      rw [rk_last p a (by omega)]
      omega

private theorem ext_rank_old (p : CompleteProfile (n + 1)) {i j : Fin (n + 1)} (h : j ≠ i) :
    (ext p).partnerRank (emb i) (emb j) = p.partnerRank i j := by
  show (rk p (emb i) (emb j)).val + 1 = (p.rank i j).val + 1
  rw [rk_old_old p i j h]

private theorem ext_rank_last (p : CompleteProfile (n + 1)) (i : Fin (n + 1)) (b : Fin (n + 2))
    (hb : b.val = n + 1) : (ext p).partnerRank (emb i) b = n + 1 := by
  show (rk p (emb i) b).val + 1 = n + 1
  rw [rk_old_last p i b hb]

/-- The matching of the old agents that a perfect matching `μ'` of the extended profile gives:
the partner of the new agent becomes single. -/
private def pull (μ' : Fin (n + 2) → Fin (n + 2)) (j : Fin (n + 1)) : Fin (n + 1) :=
  if h : (μ' (emb j)).val < n + 1 then ⟨(μ' (emb j)).val, h⟩ else j

private theorem emb_pull {μ' : Fin (n + 2) → Fin (n + 2)} {j : Fin (n + 1)}
    (h : (μ' (emb j)).val < n + 1) : emb (pull μ' j) = μ' (emb j) := by
  unfold pull
  rw [dif_pos h]
  exact Fin.ext rfl

private theorem pull_eq {μ' : Fin (n + 2) → Fin (n + 2)} {j : Fin (n + 1)}
    (h : ¬ (μ' (emb j)).val < n + 1) : pull μ' j = j := by
  unfold pull
  rw [dif_neg h]

private theorem pull_invol {μ' : Fin (n + 2) → Fin (n + 2)} (hinv : ∀ a, μ' (μ' a) = a)
    (j : Fin (n + 1)) : pull μ' (pull μ' j) = j := by
  by_cases h : (μ' (emb j)).val < n + 1
  · have e1 := emb_pull h
    have e2 : μ' (emb (pull μ' j)) = emb j := by rw [e1, hinv]
    have h2 : (μ' (emb (pull μ' j))).val < n + 1 := by
      rw [e2]
      exact j.isLt
    have e3 := emb_pull h2
    exact emb_injective (e3.trans e2)
  · rw [pull_eq h, pull_eq h]

/-- The rank of the partner is the same in the two profiles (`n + 1` for a single agent). -/
private theorem ext_rank_pull (p : CompleteProfile (n + 1)) {μ' : Fin (n + 2) → Fin (n + 2)}
    (hne : ∀ a, μ' a ≠ a) (i : Fin (n + 1)) :
    (ext p).partnerRank (emb i) (μ' (emb i)) = p.partnerRank i (pull μ' i) := by
  by_cases h : (μ' (emb i)).val < n + 1
  · have e1 := emb_pull h
    have hk : pull μ' i ≠ i := by
      intro e
      rw [e] at e1
      exact hne (emb i) e1.symm
    rw [← e1, ext_rank_old p hk]
  · have := (μ' (emb i)).isLt
    rw [pull_eq h, ext_rank_last p i _ (by omega), p.partnerRank_self]

/-- A perfect matching of the extended profile with no pair that blocks with a gain of `k` gives
a `k`-stable matching of the profile `p`. -/
private theorem odd_of_even (k : ℕ) (p : CompleteProfile (n + 1))
    {μ' : Fin (n + 2) → Fin (n + 2)} (hinv : ∀ a, μ' (μ' a) = a) (hne : ∀ a, μ' a ≠ a)
    (hst : ∀ a b, ¬ (μ' a ≠ b ∧
      (ext p).partnerRank a b + k ≤ (ext p).partnerRank a (μ' a) ∧
        (ext p).partnerRank b a + k ≤ (ext p).partnerRank b (μ' b))) :
    ∃ μ : Matching (Fin (n + 1)), IsKStable ⊤ p.partnerRank k μ := by
  have hinv2 : Function.Involutive (pull μ') := pull_invol hinv
  refine ⟨⟨hinv2.toPerm (pull μ'), hinv2⟩, fun i => ?_, fun i j hb => ?_⟩
  · by_cases h : pull μ' i = i
    · exact Or.inl h
    · exact Or.inr ((SimpleGraph.top_adj _ _).2 (Ne.symm h))
  · obtain ⟨hadj, h2, h3, h4⟩ := hb
    have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hadj
    have h2' : pull μ' i ≠ j := h2
    have h3' : p.partnerRank i j + k ≤ p.partnerRank i (pull μ' i) := h3
    have h4' : p.partnerRank j i + k ≤ p.partnerRank j (pull μ' j) := h4
    refine hst (emb i) (emb j) ⟨?_, ?_, ?_⟩
    · intro e
      have h : (μ' (emb i)).val < n + 1 := by
        rw [e]
        exact j.isLt
      exact h2' (emb_injective ((emb_pull h).trans e))
    · rw [ext_rank_pull p hne i, ext_rank_old p (Ne.symm hij)]
      exact h3'
    · rw [ext_rank_pull p hne j, ext_rank_old p hij]
      exact h4'

end MainAux

/-- `2m + 1` agents (add one agent that all others rank last). -/
theorem odd_case {m : ℕ} (hm : 3 ≤ m) (p : CompleteProfile (2 * m + 1)) :
    ∃ μ : Matching (Fin (2 * m + 1)), IsKStable ⊤ p.partnerRank m μ := by
  obtain ⟨μ', hμ', hs'⟩ := Even.exists_mstable hm (MainAux.ext p)
  exact MainAux.odd_of_even m p hμ'.1 hμ'.2 (fun a b h => hs' a b h)

/-- **The bound.** `K(N) ≤ ⌊(N - 1) / 2⌋` for each `N ≥ 7`. -/
theorem stabilityThreshold_le_half {N : ℕ} (hN : 7 ≤ N) :
    stabilityThreshold N ≤ (N - 1) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m, N = 2 * m + 2 ∨ N = 2 * m + 1 := ⟨(N - 1) / 2, by omega⟩
  rcases hm with rfl | rfl
  · have h3 : 3 ≤ m := by omega
    have e : (2 * m + 2 - 1) / 2 = m := by omega
    rw [e]
    exact stabilityThreshold_le (by omega) (fun p => even_case h3 p)
  · have h3 : 3 ≤ m := by omega
    have e : (2 * m + 1 - 1) / 2 = m := by omega
    rw [e]
    exact stabilityThreshold_le (by omega) (fun p => odd_case h3 p)

/-- The conjecture `K(N) = ⌈N / 2⌉` for all large `N` is false. This consequence was known
before this work, from the odd case; the credits are in the README. -/
theorem not_stability_threshold_tight :
    ¬ ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, stabilityThreshold N = (N + 1) / 2 := by
  rintro ⟨N₀, -, h⟩
  obtain ⟨N, hN0, hN7⟩ : ∃ N, N₀ ≤ N ∧ 7 ≤ N := ⟨max N₀ 7, le_max_left _ _, le_max_right _ _⟩
  have h1 := h N hN0
  have h2 := stabilityThreshold_le_half hN7
  omega

/-- The conjectured value `⌈N / 2⌉` is too large at each `N ≥ 7`, for both parities. -/
theorem stabilityThreshold_lt_ceil_half {N : ℕ} (hN : 7 ≤ N) :
    stabilityThreshold N < (N + 1) / 2 := by
  have h := stabilityThreshold_le_half hN
  omega

/-- `K(8) ≤ 3`. -/
theorem stabilityThreshold_eight_le : stabilityThreshold 8 ≤ 3 := by
  have h := stabilityThreshold_le_half (N := 8) (by norm_num)
  omega

/-- `K(10) ≤ 4`. -/
theorem stabilityThreshold_ten_le : stabilityThreshold 10 ≤ 4 := by
  have h := stabilityThreshold_le_half (N := 10) (by norm_num)
  omega

/-- `K(12) ≤ 5`. -/
theorem stabilityThreshold_twelve_le : stabilityThreshold 12 ≤ 5 := by
  have h := stabilityThreshold_le_half (N := 12) (by norm_num)
  omega

/-- A lower bound `⌊(N - 1) / 2⌋ ≤ K(N)` together with `stabilityThreshold_le_half` gives the
exact value. The lower bound for each `N ≥ 7` is a published result of other authors (see the
README). It is a hypothesis here, not a theorem of this repository. -/
theorem stabilityThreshold_eq_of_lower {N : ℕ} (hN : 7 ≤ N)
    (hlow : (N - 1) / 2 ≤ stabilityThreshold N) : stabilityThreshold N = (N - 1) / 2 :=
  le_antisymm (stabilityThreshold_le_half hN) hlow

end Roommates
