import Mathlib
import RoommatesEven.Upstream

/-!
# The even case of the roommates threshold: definitions and the criterion (Lemma E1)

Notation of `PROOF.md`. There are `2m + 2` agents, `Fin (2 * m + 2)`. For a
profile `p`, `p.partnerRank i j` is the one-based rank of `j` in the list of `i`
(`2m + 2` for `j = i`).

* `x p i`, `f p i`, `l p i`: the agents at the ranks `m + 1`, `1`, `2m + 1` of `i`.
* `PM μ`: `μ` is a perfect matching (an involution with no fixed point).
* `MStable p μ`: no pair blocks `μ` with a gain of at least `m` for both agents.
* `Bad p`: the profile has no `m`-stable perfect matching.
* `adj p i j`: `ij` is an edge of the graph `G` (each agent is in the top `m` of the other).
* `GM p ν`, `Maximal p ν`: `ν` is a matching / a maximal matching of `G` (fixed points = agents
  that the matching does not cover).
* `FPlus p v W'`: the set `W' + v` has structure F+ with centre `v`.
* `Residual p v I'`: the residual case of Section 1.
* `mstable_of`: the criterion, Lemma E1 (the direction that the proof uses).
-/

namespace Roommates

namespace CompleteProfile

variable {n : ℕ} (p : CompleteProfile n)

theorem partnerRank_pos (i j : Fin n) : 1 ≤ p.partnerRank i j := Nat.succ_le_succ (Nat.zero_le _)

theorem partnerRank_inj {i j k : Fin n} (h : p.partnerRank i j = p.partnerRank i k) : j = k := by
  unfold partnerRank at h
  exact (p.rank i).injective (Fin.ext (by omega))

theorem partnerRank_eq_card_iff {i j : Fin n} : p.partnerRank i j = n ↔ j = i := by
  constructor
  · intro h
    exact p.partnerRank_inj (h.trans (p.partnerRank_self i).symm)
  · rintro rfl
    exact p.partnerRank_self j

theorem partnerRank_lt_of_ne {i j : Fin n} (h : j ≠ i) : p.partnerRank i j < n :=
  lt_of_le_of_ne (p.partnerRank_le i j) (fun e => h (p.partnerRank_eq_card_iff.1 e))

/-- The agent at the one-based rank `t` in the list of `i` (the junk value `i` if `t` is not in
`1 … n`). -/
def agentAt (i : Fin n) (t : ℕ) : Fin n :=
  if h : 1 ≤ t ∧ t ≤ n then (p.rank i).symm ⟨t - 1, by omega⟩ else i

theorem partnerRank_agentAt {i : Fin n} {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n) :
    p.partnerRank i (p.agentAt i t) = t := by
  unfold partnerRank agentAt
  rw [dif_pos ⟨h1, h2⟩, Equiv.apply_symm_apply]
  simp only
  omega

theorem eq_agentAt {i j : Fin n} {t : ℕ} (h : p.partnerRank i j = t) : j = p.agentAt i t := by
  have h1 : 1 ≤ t := h ▸ p.partnerRank_pos i j
  have h2 : t ≤ n := h ▸ p.partnerRank_le i j
  exact p.partnerRank_inj (h.trans (p.partnerRank_agentAt h1 h2).symm)

theorem exists_partnerRank_eq (i : Fin n) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n) :
    ∃ j, p.partnerRank i j = t := ⟨p.agentAt i t, p.partnerRank_agentAt h1 h2⟩

end CompleteProfile

namespace Even

variable {m : ℕ}

/-! ### Ranks in a profile on `2m + 2` agents -/

section Rank

variable (p : CompleteProfile (2 * m + 2))

theorem rank_pos (i j : Fin (2 * m + 2)) : 1 ≤ p.partnerRank i j := p.partnerRank_pos i j

theorem rank_le (i j : Fin (2 * m + 2)) : p.partnerRank i j ≤ 2 * m + 2 := p.partnerRank_le i j

theorem rank_self (i : Fin (2 * m + 2)) : p.partnerRank i i = 2 * m + 2 := p.partnerRank_self i

theorem rank_le_of_ne {i j : Fin (2 * m + 2)} (h : j ≠ i) : p.partnerRank i j ≤ 2 * m + 1 :=
  Nat.lt_succ_iff.1 (p.partnerRank_lt_of_ne h)

theorem ne_of_rank_le {i j : Fin (2 * m + 2)} (h : p.partnerRank i j ≤ 2 * m + 1) : j ≠ i := by
  rintro rfl
  rw [rank_self] at h
  omega

theorem rank_inj {i j k : Fin (2 * m + 2)} (h : p.partnerRank i j = p.partnerRank i k) : j = k :=
  p.partnerRank_inj h

theorem rank_ne {i j k : Fin (2 * m + 2)} (h : j ≠ k) : p.partnerRank i j ≠ p.partnerRank i k :=
  fun e => h (p.partnerRank_inj e)

/-- `x p i` is the agent at rank `m + 1` in the list of `i`. -/
def x (i : Fin (2 * m + 2)) : Fin (2 * m + 2) := p.agentAt i (m + 1)

/-- `f p i` is the first choice of `i`. -/
def f (i : Fin (2 * m + 2)) : Fin (2 * m + 2) := p.agentAt i 1

/-- `l p i` is the last choice of `i` (rank `2m + 1`). -/
def l (i : Fin (2 * m + 2)) : Fin (2 * m + 2) := p.agentAt i (2 * m + 1)

@[simp] theorem rank_x (i : Fin (2 * m + 2)) : p.partnerRank i (x p i) = m + 1 :=
  p.partnerRank_agentAt (by omega) (by omega)

@[simp] theorem rank_f (i : Fin (2 * m + 2)) : p.partnerRank i (f p i) = 1 :=
  p.partnerRank_agentAt (by omega) (by omega)

@[simp] theorem rank_l (i : Fin (2 * m + 2)) : p.partnerRank i (l p i) = 2 * m + 1 :=
  p.partnerRank_agentAt (by omega) (by omega)

theorem eq_x {i j : Fin (2 * m + 2)} (h : p.partnerRank i j = m + 1) : j = x p i := p.eq_agentAt h

theorem eq_f {i j : Fin (2 * m + 2)} (h : p.partnerRank i j = 1) : j = f p i := p.eq_agentAt h

theorem eq_l {i j : Fin (2 * m + 2)} (h : p.partnerRank i j = 2 * m + 1) : j = l p i := p.eq_agentAt h

theorem x_ne (i : Fin (2 * m + 2)) : x p i ≠ i :=
  ne_of_rank_le p (by rw [rank_x]; omega)

theorem f_ne (i : Fin (2 * m + 2)) : f p i ≠ i :=
  ne_of_rank_le p (by rw [rank_f]; omega)

theorem l_ne (i : Fin (2 * m + 2)) : l p i ≠ i :=
  ne_of_rank_le p (by rw [rank_l])

end Rank

/-! ### Perfect matchings and stability -/

/-- `μ` is a perfect matching: an involution with no fixed point. -/
def PM {α : Type*} (μ : α → α) : Prop := (∀ i, μ (μ i) = i) ∧ ∀ i, μ i ≠ i

/-- The pair `i, j` blocks the perfect matching `μ`: the two agents are not partners, and each
gains at least `m` rank positions. -/
def Blocks (p : CompleteProfile (2 * m + 2)) (μ : Fin (2 * m + 2) → Fin (2 * m + 2))
    (i j : Fin (2 * m + 2)) : Prop :=
  μ i ≠ j ∧ p.partnerRank i j + m ≤ p.partnerRank i (μ i) ∧
    p.partnerRank j i + m ≤ p.partnerRank j (μ j)

/-- `μ` is `m`-stable: no pair blocks it. -/
def MStable (p : CompleteProfile (2 * m + 2)) (μ : Fin (2 * m + 2) → Fin (2 * m + 2)) : Prop :=
  ∀ i j, ¬ Blocks p μ i j

/-- The profile has no `m`-stable perfect matching. -/
def Bad (p : CompleteProfile (2 * m + 2)) : Prop := ¬ ∃ μ, PM μ ∧ MStable p μ

/-- Two perfect matchings on complementary sets give a perfect matching. -/
theorem PM.glue {α : Type*} [DecidableEq α] (S : Finset α) {σ τ : α → α}
    (hσ : ∀ i ∈ S, σ i ∈ S ∧ σ (σ i) = i ∧ σ i ≠ i)
    (hτ : ∀ i, i ∉ S → τ i ∉ S ∧ τ (τ i) = i ∧ τ i ≠ i) :
    PM (fun i => if i ∈ S then σ i else τ i) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : i ∈ S
    · simp only [if_pos hi, if_pos (hσ i hi).1, (hσ i hi).2.1]
    · simp only [if_neg hi, if_neg (hτ i hi).1, (hτ i hi).2.1]
  · by_cases hi : i ∈ S
    · simp only [if_pos hi]
      exact (hσ i hi).2.2
    · simp only [if_neg hi]
      exact (hτ i hi).2.2

/-! ### The graph `G` -/

/-- `ij` is an edge of `G`: each of the two agents is in the top `m` of the other. -/
def adj (p : CompleteProfile (2 * m + 2)) (i j : Fin (2 * m + 2)) : Prop :=
  p.partnerRank i j ≤ m ∧ p.partnerRank j i ≤ m

instance (p : CompleteProfile (2 * m + 2)) : DecidableRel (adj p) := fun _ _ => by
  unfold adj
  infer_instance

theorem adj_symm {p : CompleteProfile (2 * m + 2)} {i j : Fin (2 * m + 2)} (h : adj p i j) :
    adj p j i := ⟨h.2, h.1⟩

theorem adj_comm (p : CompleteProfile (2 * m + 2)) (i j : Fin (2 * m + 2)) :
    adj p i j ↔ adj p j i := ⟨adj_symm, adj_symm⟩

theorem adj_ne {p : CompleteProfile (2 * m + 2)} {i j : Fin (2 * m + 2)} (h : adj p i j) :
    i ≠ j := by
  rintro rfl
  have := h.1
  rw [rank_self] at this
  omega

/-- The graph `G` as a `SimpleGraph`. -/
def G (p : CompleteProfile (2 * m + 2)) : SimpleGraph (Fin (2 * m + 2)) where
  Adj := adj p
  symm := fun _ _ h => adj_symm h
  loopless := fun _ h => adj_ne h rfl

@[simp] theorem G_adj (p : CompleteProfile (2 * m + 2)) (i j : Fin (2 * m + 2)) :
    (G p).Adj i j ↔ adj p i j := Iff.rfl

/-- `i` is an isolated agent of `G`. -/
def Iso (p : CompleteProfile (2 * m + 2)) (i : Fin (2 * m + 2)) : Prop := ∀ j, ¬ adj p i j

/-- `ν` is a matching of `G`: an involution; each agent is a fixed point (not covered) or is
matched along an edge of `G`. -/
def GM (p : CompleteProfile (2 * m + 2)) (ν : Fin (2 * m + 2) → Fin (2 * m + 2)) : Prop :=
  (∀ i, ν (ν i) = i) ∧ ∀ i, ν i = i ∨ adj p i (ν i)

/-- `ν` is a maximal matching of `G`: no edge of `G` joins two agents that `ν` does not cover. -/
def Maximal (p : CompleteProfile (2 * m + 2)) (ν : Fin (2 * m + 2) → Fin (2 * m + 2)) : Prop :=
  GM p ν ∧ ∀ i j, ν i = i → ν j = j → ¬ adj p i j

/-! ### Structure F+ and the residual case -/

/-- The set `W' + v` has structure F+ with centre `v` (Section 1 of `PROOF.md`).
(F2) is the field `x_mem`; with `first` it follows that `x` is a permutation of `W'` with no
cycle of length 1 or 2. -/
structure FPlus (p : CompleteProfile (2 * m + 2)) (v : Fin (2 * m + 2))
    (W' : Finset (Fin (2 * m + 2))) : Prop where
  v_notMem : v ∉ W'
  nonempty : W'.Nonempty
  /-- (F1) each agent of `W'` ranks `v` last. -/
  last : ∀ u ∈ W', p.partnerRank u v = 2 * m + 1
  /-- (F2) `x` maps `W'` to `W'`. -/
  x_mem : ∀ u ∈ W', x p u ∈ W'
  /-- (F3) the first choice of `x u` is `u`. -/
  first : ∀ u ∈ W', p.partnerRank (x p u) u = 1
  /-- (F4) an agent of `W'` ranks the other agents of `W'`, except its first choice, at
  `m + 1` or worse. -/
  far : ∀ w ∈ W', ∀ z ∈ W', z ≠ w → p.partnerRank w z ≠ 1 → m + 1 ≤ p.partnerRank w z

/-- The residual case: no `m`-stable perfect matching; the isolated agents of `G` are `v` and
the agents of `I'`, with structure F+; each maximal matching of `G` covers exactly the other
agents. -/
structure Residual (p : CompleteProfile (2 * m + 2)) (v : Fin (2 * m + 2))
    (I' : Finset (Fin (2 * m + 2))) : Prop where
  bad : Bad p
  fplus : FPlus p v I'
  iso : ∀ i, (i = v ∨ i ∈ I') ↔ Iso p i
  rm : ∀ ν, Maximal p ν → ∀ i, ν i = i ↔ (i = v ∨ i ∈ I')

/-! ### Lemma E1 (the criterion) -/

/-- **Lemma E1**, the direction that the proof uses. A perfect matching is `m`-stable if
(a) each edge of `G` that is not in the matching has an endpoint that is content for the other
endpoint, and (b) for each agent `i` that is matched to its last choice, `x i` is content for
`i`. -/
theorem mstable_of {p : CompleteProfile (2 * m + 2)} {μ : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (hμ : PM μ)
    (ha : ∀ i j, adj p i j → μ i ≠ j →
      p.partnerRank i (μ i) < p.partnerRank i j + m ∨
        p.partnerRank j (μ j) < p.partnerRank j i + m)
    (hb : ∀ i, p.partnerRank i (μ i) = 2 * m + 1 →
      p.partnerRank (x p i) (μ (x p i)) < p.partnerRank (x p i) i + m) :
    MStable p μ := by
  rintro i j ⟨hne, h1, h2⟩
  have hi : p.partnerRank i (μ i) ≤ 2 * m + 1 := rank_le_of_ne p (hμ.2 i)
  have hj : p.partnerRank j (μ j) ≤ 2 * m + 1 := rank_le_of_ne p (hμ.2 j)
  have hpi := rank_pos p i j
  have hpj := rank_pos p j i
  by_cases hij : p.partnerRank i j ≤ m
  · by_cases hji : p.partnerRank j i ≤ m
    · rcases ha i j ⟨hij, hji⟩ hne with h | h <;> omega
    · have e1 : p.partnerRank j i = m + 1 := by omega
      have e2 : p.partnerRank j (μ j) = 2 * m + 1 := by omega
      have hx : i = x p j := eq_x p e1
      have h3 := hb j e2
      rw [← hx] at h3
      omega
  · have e1 : p.partnerRank i j = m + 1 := by omega
    have e2 : p.partnerRank i (μ i) = 2 * m + 1 := by omega
    have hx : j = x p i := eq_x p e1
    have h3 := hb i e2
    rw [← hx] at h3
    omega

/-- **Lemma E1**, the other direction. -/
theorem MStable.cond_a {p : CompleteProfile (2 * m + 2)}
    {μ : Fin (2 * m + 2) → Fin (2 * m + 2)} (hs : MStable p μ) (i j : Fin (2 * m + 2))
    (hne : μ i ≠ j) :
    p.partnerRank i (μ i) < p.partnerRank i j + m ∨
      p.partnerRank j (μ j) < p.partnerRank j i + m := by
  by_contra h
  exact hs i j ⟨hne, by omega, by omega⟩

/-! ### The link with the statement of the problem -/

/-- An `m`-stable perfect matching gives an `m`-stable matching in the sense of the problem
statement (`Roommates.IsKStable` for the complete acceptability graph). -/
theorem isKStable_of {p : CompleteProfile (2 * m + 2)} {μ : Fin (2 * m + 2) → Fin (2 * m + 2)}
    (hμ : PM μ) (hs : MStable p μ) :
    ∃ μ' : Matching (Fin (2 * m + 2)), IsKStable ⊤ p.partnerRank m μ' := by
  have hinv : Function.Involutive μ := hμ.1
  refine ⟨⟨hinv.toPerm μ, hinv⟩, fun i => Or.inr ?_, fun i j hb => ?_⟩
  · exact (SimpleGraph.top_adj _ _).2 (Ne.symm (hμ.2 i))
  · obtain ⟨-, h2, h3, h4⟩ := hb
    exact hs i j ⟨h2, h3, h4⟩

end Even

end Roommates
