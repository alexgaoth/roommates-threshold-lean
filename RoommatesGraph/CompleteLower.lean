import RoommatesGraph.Complete
import RoommatesGraph.Mono
import RoommatesGraph.Obstruction
import RoommatesGraph.Upper

/-!
# Exact complete-graph stability thresholds

Proves the lower bounds on complete graphs `K_N` inside this Lean development, combining with
`RoommatesEven` (the upper bound for `N ≥ 7`) and `RoommatesGraph.Upper` (the degree upper bound
for `N ≤ 6`) to determine `stabilityThreshold N` for every `N ≥ 1`:

- `N ≥ 7`: `stabilityThreshold N = (N - 1) / 2`. The lower bound uses Y. Chen's `2k + 3`
  cyclic-tournament pad construction (2026) via `not_isKStable_of_party` (Lemma O) and
  `GraphBound.of_injective`.
- `1 ≤ N ≤ 6`: `stabilityThreshold N = (N + 1) / 2` (`1, 1, 2, 2, 3, 3`), using a cyclic `K_3`
  profile for `N = 3, 4` and an explicit 5-agent profile with a short case analysis for `N = 5, 6`.
-/

namespace Roommates

namespace CompleteLower

/-- Vertices of the `2k + 3` complete-graph obstruction: 3 party agents and `2k` pads. -/
abbrev V (k : ℕ) := Sum (Fin 3) (Fin (2 * k))

/-- Degree of every vertex in the complete graph on `V k` is `2k + 2`. -/
private theorem degree_top_V (k : ℕ) (v : V k) :
    (⊤ : SimpleGraph (V k)).degree v = 2 * k + 2 := by
  have h := SimpleGraph.complete_graph_degree (V := V k) v
  simp only [V, Fintype.card_sum, Fintype.card_fin] at h
  have : 3 + 2 * k - 1 = 2 * k + 2 := by omega
  rw [this] at h
  exact h

/-- Cyclic distance from `x` to `y` modulo `2k`. -/
private def cdist (k : ℕ) (x y : Fin (2 * k)) : ℕ :=
  (y.val + 2 * k - x.val) % (2 * k)

private theorem cdist_lt {k : ℕ} (hk : 1 ≤ k) (x y : Fin (2 * k)) :
    cdist k x y < 2 * k :=
  Nat.mod_lt _ (by omega)

private theorem cdist_eq_ite {k : ℕ} (x y : Fin (2 * k)) :
    cdist k x y = if x.val ≤ y.val then y.val - x.val else y.val + 2 * k - x.val := by
  unfold cdist
  have hx := x.isLt
  have hy := y.isLt
  split_ifs with hxy
  · have : y.val + 2 * k - x.val = (y.val - x.val) + 2 * k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem cdist_eq_zero {k : ℕ} (x y : Fin (2 * k)) :
    cdist k x y = 0 ↔ y = x := by
  rw [cdist_eq_ite]
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · intro h
    split_ifs at h <;> exact Fin.ext (by omega)
  · rintro rfl
    simp

private theorem cdist_inj {k : ℕ} (x y y' : Fin (2 * k))
    (h : cdist k x y = cdist k x y') : y = y' := by
  rw [cdist_eq_ite, cdist_eq_ite] at h
  have hx := x.isLt
  have hy := y.isLt
  have hy' := y'.isLt
  split_ifs at h <;> exact Fin.ext (by omega)

private theorem cdist_symm {k : ℕ} (x y : Fin (2 * k)) (hne : y ≠ x) :
    cdist k y x = 2 * k - cdist k x y := by
  have hx := x.isLt
  have hy := y.isLt
  have hne' : y.val ≠ x.val := fun e => hne (Fin.ext e)
  unfold cdist
  by_cases hxy : x.val < y.val
  · have h1 : (y.val + 2 * k - x.val) % (2 * k) = y.val - x.val := by
      have : y.val + 2 * k - x.val = (y.val - x.val) + 2 * k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (x.val + 2 * k - y.val) % (2 * k) = x.val + 2 * k - y.val :=
      Nat.mod_eq_of_lt (by omega)
    omega
  · have hyx : y.val < x.val := by omega
    have h1 : (y.val + 2 * k - x.val) % (2 * k) = y.val + 2 * k - x.val :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (x.val + 2 * k - y.val) % (2 * k) = x.val - y.val := by
      have : x.val + 2 * k - y.val = (x.val - y.val) + 2 * k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Rank function for Chen's `2k + 3` complete-graph profile (Y. Chen, 2026). -/
private def rk (k : ℕ) : V k → V k → ℕ
  | Sum.inl r, Sum.inl s =>
      if s = r then 2 * k + 3
      else if s = r + 1 then 1
      else k + 1
  | Sum.inl _, Sum.inr t =>
      if t.val < k - 1 then t.val + 2 else t.val + 3
  | Sum.inr _, Sum.inl r => 2 * k + r.val
  | Sum.inr x, Sum.inr y =>
      let d := cdist k x y
      if d = 0 then 2 * k + 3
      else if d = k then 1
      else if d < k then d + 1
      else d

private def mateFn {k : ℕ} (hk : 1 ≤ k) : V k → V k
  | Sum.inl r => Sum.inl r
  | Sum.inr x => Sum.inr ⟨(x.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩

private theorem cdist_mate {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k)) :
    cdist k x ⟨(x.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ = k := by
  unfold cdist
  dsimp only
  have hx := x.isLt
  by_cases h : x.val < k
  · have hmod : (x.val + k) % (2 * k) = x.val + k := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : x.val + k + 2 * k - x.val = k + 2 * k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hmod : (x.val + k) % (2 * k) = x.val - k := by
      have : x.val + k = (x.val - k) + 2 * k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have : x.val - k + 2 * k - x.val = k := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

private theorem mate_invol {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k)) :
    mateFn hk (mateFn hk (Sum.inr x)) = Sum.inr x := by
  simp only [mateFn, Sum.inr.injEq]
  apply Fin.ext
  dsimp only
  have hx := x.isLt
  by_cases h : x.val < k
  · have h1 : (x.val + k) % (2 * k) = x.val + k := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : x.val + k + k = x.val + 2 * k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have h1 : (x.val + k) % (2 * k) = x.val - k := by
      have : x.val + k = (x.val - k) + 2 * k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : x.val - k + k = x.val := by omega
    rw [this, Nat.mod_eq_of_lt hx]

private theorem mate_ne {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k)) :
    Sum.inr x ≠ mateFn hk (Sum.inr x) := by
  intro h
  simp only [mateFn, Sum.inr.injEq] at h
  have h1 := cdist_mate hk x
  rw [← h] at h1
  have h2 := (cdist_eq_zero x x).2 rfl
  omega

/-- The strict preference profile on `⊤ : SimpleGraph (V k)`. -/
private def profile {k : ℕ} (hk : 1 ≤ k) : GraphProfile (⊤ : SimpleGraph (V k)) where
  rank := rk k
  rank_pos := by
    intro i j hij
    cases i with
    | inl r =>
      cases j with
      | inl s =>
        simp only [rk]
        split_ifs <;> omega
      | inr t =>
        simp only [rk]
        split_ifs <;> omega
    | inr x =>
      cases j with
      | inl r =>
        simp only [rk]
        omega
      | inr y =>
        simp only [rk]
        split_ifs <;> omega
  rank_le := by
    intro i j hij
    rw [degree_top_V]
    have hne : i ≠ j := (SimpleGraph.top_adj i j).1 hij
    cases i with
    | inl r =>
      cases j with
      | inl s =>
        have hrs : s ≠ r := fun e => hne (congrArg Sum.inl e.symm)
        simp only [rk, if_neg hrs]
        split_ifs <;> omega
      | inr t =>
        have ht := t.isLt
        simp only [rk]
        split_ifs <;> omega
    | inr x =>
      cases j with
      | inl r =>
        have hr := r.isLt
        simp only [rk]
        omega
      | inr y =>
        have hxy : y ≠ x := fun e => hne (congrArg Sum.inr e.symm)
        have hd0 : cdist k x y ≠ 0 := fun h => hxy ((cdist_eq_zero x y).1 h)
        have hdl : cdist k x y < 2 * k := cdist_lt hk x y
        simp only [rk, if_neg hd0]
        split_ifs <;> omega
  rank_inj := by
    intro i j j' hij hij' heq
    have hne : i ≠ j := (SimpleGraph.top_adj i j).1 hij
    have hne' : i ≠ j' := (SimpleGraph.top_adj i j').1 hij'
    cases i with
    | inl r =>
      cases j with
      | inl s =>
        have hrs : s ≠ r := fun e => hne (congrArg Sum.inl e.symm)
        cases j' with
        | inl s' =>
          have hrs' : s' ≠ r := fun e => hne' (congrArg Sum.inl e.symm)
          simp only [rk, if_neg hrs, if_neg hrs'] at heq
          have hfin : ∀ a b c : Fin 3, b ≠ a → c ≠ a →
              (b = a + 1 ↔ c = a + 1) → b = c := by decide
          exact congrArg Sum.inl (hfin r s s' hrs hrs' (by
            constructor <;> intro h <;> split_ifs at heq <;> first | assumption | omega))
        | inr t' =>
          simp only [rk, if_neg hrs] at heq
          split_ifs at heq <;> omega
      | inr t =>
        cases j' with
        | inl s' =>
          have hrs' : s' ≠ r := fun e => hne' (congrArg Sum.inl e.symm)
          simp only [rk, if_neg hrs'] at heq
          split_ifs at heq <;> omega
        | inr t' =>
          simp only [rk] at heq
          split_ifs at heq <;> exact congrArg Sum.inr (Fin.ext (by omega))
    | inr x =>
      cases j with
      | inl r =>
        cases j' with
        | inl r' =>
          simp only [rk] at heq
          exact congrArg Sum.inl (Fin.ext (by omega))
        | inr y' =>
          have hxy' : y' ≠ x := fun e => hne' (congrArg Sum.inr e.symm)
          have hd0' : cdist k x y' ≠ 0 := fun h => hxy' ((cdist_eq_zero x y').1 h)
          have hdl' := cdist_lt hk x y'
          simp only [rk, if_neg hd0'] at heq
          split_ifs at heq <;> omega
      | inr y =>
        have hxy : y ≠ x := fun e => hne (congrArg Sum.inr e.symm)
        have hd0 : cdist k x y ≠ 0 := fun h => hxy ((cdist_eq_zero x y).1 h)
        have hdl := cdist_lt hk x y
        cases j' with
        | inl r' =>
          simp only [rk, if_neg hd0] at heq
          split_ifs at heq <;> omega
        | inr y' =>
          have hxy' : y' ≠ x := fun e => hne' (congrArg Sum.inr e.symm)
          have hd0' : cdist k x y' ≠ 0 := fun h => hxy' ((cdist_eq_zero x y').1 h)
          have hdl' := cdist_lt hk x y'
          simp only [rk, if_neg hd0, if_neg hd0'] at heq
          have hdc : cdist k x y = cdist k x y' := by
            split_ifs at heq <;> omega
          exact congrArg Sum.inr (cdist_inj x y y' hdc)
  rank_self := by
    intro i
    rw [degree_top_V]
    cases i with
    | inl r => simp [rk]
    | inr x => simp [rk, (cdist_eq_zero x x).2 rfl]

/-- Chen's profile on `2k + 3` agents has no `k`-stable matching (via Lemma O). -/
private theorem no_stable_V {k : ℕ} (hk : 1 ≤ k) (μ : Matching (V k)) :
    ¬ IsKStable (⊤ : SimpleGraph (V k)) (profile hk).rank k μ := by
  have h1ne : ∀ r : Fin 3, r + 1 ≠ r := by decide
  have h2ne : ∀ r : Fin 3, r + 2 ≠ r := by decide
  have h2ne1 : ∀ r : Fin 3, r + 2 ≠ r + 1 := by decide
  refine not_isKStable_of_party (⊤ : SimpleGraph (V k)) (profile hk).rank k
    Sum.inl Sum.inl_injective (fun v => v.isRight) (mateFn hk)
    (fun r => (SimpleGraph.top_adj _ _).2 fun h => h1ne r (Sum.inl_injective h).symm)
    (fun r => by
      show rk k (Sum.inl r) (Sum.inl (r + 1)) + k ≤ rk k (Sum.inl r) (Sum.inl (r + 2))
      simp [rk, h1ne r, h2ne r, h2ne1 r]
      omega)
    (fun r => by
      show rk k (Sum.inl r) (Sum.inl (r + 2)) + k ≤ rk k (Sum.inl r) (Sum.inl r)
      simp [rk, h2ne r, h2ne1 r]
      omega)
    (fun r y _ => by
      cases y with
      | inl s => exact Or.inl ⟨s, rfl⟩
      | inr x => exact Or.inr rfl)
    (fun x r hx h => by subst h; simp at hx)
    (fun v hv => by
      cases v with
      | inl r => simp at hv
      | inr x =>
        refine ⟨rfl, mate_invol hk x, (SimpleGraph.top_adj _ _).2 (mate_ne hk x), ?_⟩
        show rk k (Sum.inr x) (mateFn hk (Sum.inr x)) = 1
        simp only [mateFn, rk, cdist_mate hk x]
        split_ifs <;> omega)
    (fun v hv => by
      cases v with
      | inl r => simp at hv
      | inr x =>
        show k < rk k (Sum.inr x) (Sum.inr x)
        simp [rk, (cdist_eq_zero x x).2 rfl]
        omega)
    (fun v y hv hadj hnm hrk => by
      cases v with
      | inl r => simp at hv
      | inr x =>
        cases y with
        | inl r =>
          exfalso
          have : rk k (Sum.inr x) (Sum.inl r) ≤ k := hrk
          simp only [rk] at this
          omega
        | inr z =>
          refine ⟨rfl, ?_⟩
          have hzx : z ≠ x := fun e => (SimpleGraph.top_adj _ _).1 hadj (congrArg Sum.inr e.symm)
          have hd0 : cdist k x z ≠ 0 := fun h => hzx ((cdist_eq_zero x z).1 h)
          have hdk : cdist k x z ≠ k := by
            intro h
            apply hnm
            have := cdist_inj x z ⟨(x.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
              (h.trans (cdist_mate hk x).symm)
            exact congrArg Sum.inr this
          have hdl : cdist k x z < 2 * k := cdist_lt hk x z
          have hrk' : rk k (Sum.inr x) (Sum.inr z) ≤ k := hrk
          simp only [rk, if_neg hd0, if_neg hdk] at hrk'
          have hdlt : cdist k x z < k := by
            by_contra hge
            rw [if_neg hge] at hrk'
            omega
          have hsym := cdist_symm x z hzx
          have hxz0 : cdist k z x ≠ 0 := by omega
          have hxzk : cdist k z x ≠ k := by omega
          have hxzge : ¬ cdist k z x < k := by omega
          show k < rk k (Sum.inr z) (Sum.inr x)
          simp only [rk, if_neg hxz0, if_neg hxzk, if_neg hxzge]
          omega)
    μ

/-! ### Small complete graphs: `K_3` (`k = 1`) and `K_5` (`k = 2`) -/

private def k3Rank (i j : Fin 3) : ℕ :=
  if j = i then 3 else if j = i + 1 then 1 else 2

private theorem degree_top_fin {n : ℕ} (i : Fin n) :
    (⊤ : SimpleGraph (Fin n)).degree i = n - 1 := by
  have h := SimpleGraph.complete_graph_degree (V := Fin n) i
  rw [Fintype.card_fin] at h
  exact h

private def k3Profile : GraphProfile (⊤ : SimpleGraph (Fin 3)) where
  rank := k3Rank
  rank_pos := by intro i j _; simp only [k3Rank]; split_ifs <;> omega
  rank_le := by
    intro i j hij
    rw [degree_top_fin]
    have hne : j ≠ i := ((SimpleGraph.top_adj i j).1 hij).symm
    simp only [k3Rank, if_neg hne]
    split_ifs <;> omega
  rank_inj := by
    intro i j j' hij hij' heq
    have h1 : j ≠ i := ((SimpleGraph.top_adj i j).1 hij).symm
    have h2 : j' ≠ i := ((SimpleGraph.top_adj i j').1 hij').symm
    have hfin : ∀ a b c : Fin 3, b ≠ a → c ≠ a → k3Rank a b = k3Rank a c → b = c := by decide
    exact hfin i j j' h1 h2 heq
  rank_self := by intro i; rw [degree_top_fin]; simp [k3Rank]

private theorem k3_no_one_stable (μ : Matching (Fin 3)) :
    ¬ IsKStable (⊤ : SimpleGraph (Fin 3)) k3Profile.rank 1 μ := by
  refine not_isKStable_of_party (⊤ : SimpleGraph (Fin 3)) k3Profile.rank 1
    id Function.injective_id (fun _ => False) id
    (fun r => (SimpleGraph.top_adj _ _).2 (by fin_cases r <;> decide))
    (fun r => by fin_cases r <;> decide)
    (fun r => by fin_cases r <;> decide)
    (fun _ y _ => Or.inl ⟨y, rfl⟩)
    (fun _ _ h => h.elim)
    (fun _ h => h.elim)
    (fun _ h => h.elim)
    (fun _ _ h => h.elim)
    μ

/-- Explicit `k = 2` obstruction profile on `K_5` (party `{0, 2, 3}`, mate pair `{1, 4}`). -/
private def k5Rank : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 5 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 3 | 0, 4 => 4
  | 1, 0 => 3 | 1, 1 => 5 | 1, 2 => 4 | 1, 3 => 2 | 1, 4 => 1
  | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 5 | 2, 3 => 1 | 2, 4 => 2
  | 3, 0 => 1 | 3, 1 => 4 | 3, 2 => 3 | 3, 3 => 5 | 3, 4 => 2
  | 4, 0 => 2 | 4, 1 => 1 | 4, 2 => 4 | 4, 3 => 3 | 4, 4 => 5

private def k5Profile : GraphProfile (⊤ : SimpleGraph (Fin 5)) where
  rank := k5Rank
  rank_pos := by intro i j _; fin_cases i <;> fin_cases j <;> decide
  rank_le := by
    intro i j hij
    rw [degree_top_fin]
    have hne : i ≠ j := (SimpleGraph.top_adj i j).1 hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
  rank_inj := by
    intro i j j' hij hij' heq
    have h1 : i ≠ j := (SimpleGraph.top_adj i j).1 hij
    have h2 : i ≠ j' := (SimpleGraph.top_adj i j').1 hij'
    have hfin : ∀ a b c : Fin 5, a ≠ b → a ≠ c → k5Rank a b = k5Rank a c → b = c := by decide
    exact hfin i j j' h1 h2 heq
  rank_self := by intro i; rw [degree_top_fin]; fin_cases i <;> decide

private theorem fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> decide

private theorem k5_no_two_stable (μ : Matching (Fin 5)) :
    ¬ IsKStable (⊤ : SimpleGraph (Fin 5)) k5Profile.rank 2 μ := by
  rintro ⟨_, hnb⟩
  have hinv : ∀ x : Fin 5, μ.val (μ.val x) = x := μ.property
  have hblk : ∀ i j : Fin 5, i ≠ j → μ.val i ≠ j →
      k5Rank i j + 2 ≤ k5Rank i (μ.val i) →
      k5Rank j i + 2 ≤ k5Rank j (μ.val j) → False := fun i j hne hnm h1 h2 =>
    hnb i j ⟨(SimpleGraph.top_adj i j).2 hne, hnm, h1, h2⟩
  have h40_of_ne : μ.val 1 ≠ 4 → 3 ≤ k5Rank 1 (μ.val 1) → μ.val 4 = 0 := by
    intro h14 h1le
    by_contra h40
    have h41 : μ.val 4 ≠ 1 := fun h => h14 (by rw [← h, hinv])
    have h4le : 3 ≤ k5Rank 4 (μ.val 4) := by
      rcases fin5_cases (μ.val 4) with h | h | h | h | h <;> rw [h] <;>
        first | exact absurd h h40 | exact absurd h h41 | decide
    exact hblk 1 4 (by decide) h14 h1le h4le
  rcases fin5_cases (μ.val 1) with h1 | h1 | h1 | h1 | h1
  · -- `μ 1 = 0`, `μ 0 = 1`; `{1, 4}` blocks since `μ 4 ≠ 0`
    have h40 := h40_of_ne (by rw [h1]; decide) (by rw [h1]; decide)
    have h0 : μ.val 0 = 1 := by rw [← h1, hinv]
    have := hinv 4; rw [h40, h0] at this; exact absurd this (by decide)
  · -- `μ 1 = 1` ⇒ `μ 4 = 0`, `μ 0 = 4` ⇒ `{0, 1}` blocks
    have h40 := h40_of_ne (by rw [h1]; decide) (by rw [h1]; decide)
    have h0 : μ.val 0 = 4 := by rw [← h40, hinv]
    exact hblk 0 1 (by decide) (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h1]; decide)
  · -- `μ 1 = 2`, `μ 2 = 1` ⇒ `μ 4 = 0`, `μ 0 = 4`, so `μ 3 = 3` ⇒ `{2, 3}` blocks
    have h2 : μ.val 2 = 1 := by rw [← h1, hinv]
    have h40 := h40_of_ne (by rw [h1]; decide) (by rw [h1]; decide)
    have h0 : μ.val 0 = 4 := by rw [← h40, hinv]
    have h3 : μ.val 3 = 3 := by
      rcases fin5_cases (μ.val 3) with h | h | h | h | h
      · have := hinv 3; rw [h, h0] at this; exact absurd this (by decide)
      · have := hinv 3; rw [h, h1] at this; exact absurd this (by decide)
      · have := hinv 3; rw [h, h2] at this; exact absurd this (by decide)
      · exact h
      · have := hinv 3; rw [h, h40] at this; exact absurd this (by decide)
    exact hblk 2 3 (by decide) (by rw [h2]; decide) (by rw [h2]; decide) (by rw [h3]; decide)
  · -- `μ 1 = 3`, `μ 3 = 1`; case split on `μ 4`
    have h3 : μ.val 3 = 1 := by rw [← h1, hinv]
    rcases fin5_cases (μ.val 4) with h4 | h4 | h4 | h4 | h4
    · have h0 : μ.val 0 = 4 := by rw [← h4, hinv]
      have h2 : μ.val 2 = 2 := by
        rcases fin5_cases (μ.val 2) with h | h | h | h | h
        · have := hinv 2; rw [h, h0] at this; exact absurd this (by decide)
        · have := hinv 2; rw [h, h1] at this; exact absurd this (by decide)
        · exact h
        · have := hinv 2; rw [h, h3] at this; exact absurd this (by decide)
        · have := hinv 2; rw [h, h4] at this; exact absurd this (by decide)
      exact hblk 0 2 (by decide) (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h2]; decide)
    · have := hinv 4; rw [h4, h1] at this; exact absurd this (by decide)
    · have h2 : μ.val 2 = 4 := by rw [← h4, hinv]
      have h0 : μ.val 0 = 0 := by
        rcases fin5_cases (μ.val 0) with h | h | h | h | h
        · exact h
        · have := hinv 0; rw [h, h1] at this; exact absurd this (by decide)
        · have := hinv 0; rw [h, h2] at this; exact absurd this (by decide)
        · have := hinv 0; rw [h, h3] at this; exact absurd this (by decide)
        · have := hinv 0; rw [h, h4] at this; exact absurd this (by decide)
      exact hblk 3 0 (by decide) (by rw [h3]; decide) (by rw [h3]; decide) (by rw [h0]; decide)
    · have := hinv 4; rw [h4, h3] at this; exact absurd this (by decide)
    · exact hblk 3 4 (by decide) (by rw [h3]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
  · -- `μ 1 = 4`, `μ 4 = 1`; case split on `μ 0`
    have h4 : μ.val 4 = 1 := by rw [← h1, hinv]
    rcases fin5_cases (μ.val 0) with h0 | h0 | h0 | h0 | h0
    · have h3le : 3 ≤ k5Rank 3 (μ.val 3) := by
        rcases fin5_cases (μ.val 3) with h | h | h | h | h
        · have := hinv 3; rw [h, h0] at this; exact absurd this (by decide)
        · have := hinv 3; rw [h, h1] at this; exact absurd this (by decide)
        · rw [h]; decide
        · rw [h]; decide
        · have := hinv 3; rw [h, h4] at this; exact absurd this (by decide)
      have h3ne0 : μ.val 3 ≠ 0 := fun h => by have := hinv 3; rw [h, h0] at this; exact absurd this (by decide)
      exact hblk 3 0 (by decide) h3ne0 h3le (by rw [h0]; decide)
    · have := hinv 0; rw [h0, h1] at this; exact absurd this (by decide)
    · have h2 : μ.val 2 = 0 := by rw [← h0, hinv]
      have h3 : μ.val 3 = 3 := by
        rcases fin5_cases (μ.val 3) with h | h | h | h | h
        · have := hinv 3; rw [h, h0] at this; exact absurd this (by decide)
        · have := hinv 3; rw [h, h1] at this; exact absurd this (by decide)
        · have := hinv 3; rw [h, h2] at this; exact absurd this (by decide)
        · exact h
        · have := hinv 3; rw [h, h4] at this; exact absurd this (by decide)
      exact hblk 2 3 (by decide) (by rw [h2]; decide) (by rw [h2]; decide) (by rw [h3]; decide)
    · have h3 : μ.val 3 = 0 := by rw [← h0, hinv]
      have h2 : μ.val 2 = 2 := by
        rcases fin5_cases (μ.val 2) with h | h | h | h | h
        · have := hinv 2; rw [h, h0] at this; exact absurd this (by decide)
        · have := hinv 2; rw [h, h1] at this; exact absurd this (by decide)
        · exact h
        · have := hinv 2; rw [h, h3] at this; exact absurd this (by decide)
        · have := hinv 2; rw [h, h4] at this; exact absurd this (by decide)
      exact hblk 0 2 (by decide) (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h2]; decide)
    · have := hinv 0; rw [h0, h4] at this; exact absurd this (by decide)

end CompleteLower

/-- For every `k ≥ 1`, the complete graph `K_{2k + 3}` does not guarantee a `k`-stable matching
(Y. Chen's construction, 2026). -/
theorem not_graphBound_top_two_mul_add_three {k : ℕ} (hk : 1 ≤ k) :
    ¬ GraphBound (⊤ : SimpleGraph (Fin (2 * k + 3))) k := by
  intro hb
  have hcard : Fintype.card (CompleteLower.V k) = 2 * k + 3 := by
    simp only [CompleteLower.V, Fintype.card_sum, Fintype.card_fin]
    omega
  let e : CompleteLower.V k ≃ Fin (2 * k + 3) := Fintype.equivFinOfCardEq hcard
  have hbV : GraphBound (⊤ : SimpleGraph (CompleteLower.V k)) k :=
    hb.of_injective e e.injective fun _ _ h =>
      (SimpleGraph.top_adj _ _).2 (e.injective.ne ((SimpleGraph.top_adj _ _).1 h))
  obtain ⟨μ, hμ⟩ := hbV (CompleteLower.profile hk)
  exact CompleteLower.no_stable_V hk μ hμ

/-- Complete-graph threshold is monotone in the number of agents `N`. -/
theorem stabilityThreshold_mono {m n : ℕ} (hmn : m ≤ n) :
    stabilityThreshold m ≤ stabilityThreshold n := by
  rw [← graphThreshold_top m, ← graphThreshold_top n]
  exact graphThreshold_le (graphThreshold_spec _).1
    ((graphThreshold_spec _).2.of_injective (Fin.castLE hmn) (Fin.castLE_injective hmn)
      fun _ _ h => (SimpleGraph.top_adj _ _).2
        ((Fin.castLE_injective hmn).ne ((SimpleGraph.top_adj _ _).1 h)))

/-- **Lower bound for `N ≥ 7`:** `⌊(N - 1) / 2⌋ ≤ stabilityThreshold N` (Y. Chen, 2026). -/
theorem half_le_stabilityThreshold {N : ℕ} (hN : 7 ≤ N) :
    (N - 1) / 2 ≤ stabilityThreshold N := by
  let k := (N - 1) / 2 - 1
  have hk : 1 ≤ k := by omega
  have hle : 2 * k + 3 ≤ N := by omega
  have hstep : k + 1 ≤ stabilityThreshold (2 * k + 3) := by
    by_contra hlt
    have hbound : GraphBound (⊤ : SimpleGraph (Fin (2 * k + 3))) k := by
      have hspec := graphThreshold_spec (⊤ : SimpleGraph (Fin (2 * k + 3)))
      rw [graphThreshold_top] at hspec
      exact hspec.2.of_le (by omega)
    exact not_graphBound_top_two_mul_add_three hk hbound
  have hmono := stabilityThreshold_mono hle
  omega

/-- **Exact complete-graph threshold for `N ≥ 7`:** `stabilityThreshold N = ⌊(N - 1) / 2⌋`. -/
theorem stabilityThreshold_eq_half {N : ℕ} (hN : 7 ≤ N) :
    stabilityThreshold N = (N - 1) / 2 :=
  stabilityThreshold_eq_of_lower hN (half_le_stabilityThreshold hN)

/-- Upper bound `stabilityThreshold N ≤ ⌈N / 2⌉` for every `N ≥ 1` (from Theorem 1). -/
theorem stabilityThreshold_le_ceil_half {N : ℕ} (hN : 1 ≤ N) :
    stabilityThreshold N ≤ (N + 1) / 2 := by
  rw [← graphThreshold_top N]
  have h := graphThreshold_le (by omega) (show GraphBound (⊤ : SimpleGraph (Fin N)) ((N + 1) / 2) from by
    intro p
    refine exists_isKStable_of_rank_self_le _ p.rank _ p.rank_pos fun i => ?_
    have h1 := p.rank_self i
    have h2 := CompleteLower.degree_top_fin i
    omega)
  exact h

/-- `K_3` does not guarantee a `1`-stable matching. -/
theorem not_graphBound_top_three : ¬ GraphBound (⊤ : SimpleGraph (Fin 3)) 1 := by
  intro hb
  obtain ⟨μ, hμ⟩ := hb CompleteLower.k3Profile
  exact CompleteLower.k3_no_one_stable μ hμ

/-- `K_5` does not guarantee a `2`-stable matching. -/
theorem not_graphBound_top_five : ¬ GraphBound (⊤ : SimpleGraph (Fin 5)) 2 := by
  intro hb
  obtain ⟨μ, hμ⟩ := hb CompleteLower.k5Profile
  exact CompleteLower.k5_no_two_stable μ hμ

theorem stabilityThreshold_one : stabilityThreshold 1 = 1 :=
  le_antisymm (stabilityThreshold_le_ceil_half (by omega)) (stabilityThreshold_spec 1).1

theorem stabilityThreshold_two : stabilityThreshold 2 = 1 :=
  le_antisymm (stabilityThreshold_le_ceil_half (by omega)) (stabilityThreshold_spec 2).1

theorem stabilityThreshold_three : stabilityThreshold 3 = 2 := by
  apply le_antisymm (stabilityThreshold_le_ceil_half (by omega))
  by_contra hlt
  have hspec := graphThreshold_spec (⊤ : SimpleGraph (Fin 3))
  rw [graphThreshold_top] at hspec
  exact not_graphBound_top_three (hspec.2.of_le (by omega))

theorem stabilityThreshold_four : stabilityThreshold 4 = 2 :=
  le_antisymm (stabilityThreshold_le_ceil_half (by omega))
    (stabilityThreshold_three ▸ stabilityThreshold_mono (by omega))

theorem stabilityThreshold_five : stabilityThreshold 5 = 3 := by
  apply le_antisymm (stabilityThreshold_le_ceil_half (by omega))
  by_contra hlt
  have hspec := graphThreshold_spec (⊤ : SimpleGraph (Fin 5))
  rw [graphThreshold_top] at hspec
  exact not_graphBound_top_five (hspec.2.of_le (by omega))

theorem stabilityThreshold_six : stabilityThreshold 6 = 3 :=
  le_antisymm (stabilityThreshold_le_ceil_half (by omega))
    (stabilityThreshold_five ▸ stabilityThreshold_mono (by omega))

/-- **Exact complete-graph threshold for `1 ≤ N ≤ 6`:** `stabilityThreshold N = ⌈N / 2⌉`. -/
theorem stabilityThreshold_eq_of_le_six {N : ℕ} (h1 : 1 ≤ N) (h6 : N ≤ 6) :
    stabilityThreshold N = (N + 1) / 2 := by
  interval_cases N
  · exact stabilityThreshold_one
  · exact stabilityThreshold_two
  · exact stabilityThreshold_three
  · exact stabilityThreshold_four
  · exact stabilityThreshold_five
  · exact stabilityThreshold_six

/-- **Complete exact characterization of `K(K_N)` for every `N ≥ 1`.** -/
theorem stabilityThreshold_eq {N : ℕ} (hN : 1 ≤ N) :
    stabilityThreshold N = if N ≤ 6 then (N + 1) / 2 else (N - 1) / 2 := by
  split_ifs with h6
  · exact stabilityThreshold_eq_of_le_six hN h6
  · exact stabilityThreshold_eq_half (by omega)

/-- **Exact graph threshold of the complete graph `K_N` for every `N ≥ 1`.** -/
theorem graphThreshold_top_eq {N : ℕ} (hN : 1 ≤ N) :
    graphThreshold (⊤ : SimpleGraph (Fin N)) =
      if N ≤ 6 then (N + 1) / 2 else (N - 1) / 2 := by
  rw [graphThreshold_top, stabilityThreshold_eq hN]

end Roommates
