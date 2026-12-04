import RoommatesGraph.MaxDegBound
import RoommatesGraph.Bipartite
import RoommatesGraph.ThreeColorableSharp
import RoommatesGraph.Transport
import Mathlib.Data.Finset.Card

/-!
# Even-order complete tripartite stability threshold bound and complete `K_{2, b, c}` classification (Theorem 41)

For every even-order complete tripartite graph `K_{a, b, c}` (`2 ∣ (a + b + c)`) and every `k ≥ 1`
with `a + b ≤ 2 * k` and `a + c ≤ 2 * k` (**no degree cap on part `A`**, whose vertices may have
degree `b + c` up to `4 * k - 4` when `a ≥ 2`), we prove `GraphBound K_{a, b, c} k`
(`K(K_{a, b, c}) ≤ k`).

The proof introduces a **Discrete Intermediate Value Theorem for bipartite Gale–Shapley matchings**
on the residual vertex set `U = U_A ⊔ U_B ⊔ U_C` left by a maximal mutual-top-`k` matching `μ₀`:
* **One-edge deletion sensitivity (`bipartite_oneEdgeDeletion_diff_card_le_two`):** deleting a single
  edge `{a₀, w₀}` from a bipartite graph changes the matchedness status of at most `2` vertices
  between any two `1`-stable matchings `μ` and `μ'`.
* **Discrete IVT (`exists_zero_or_base_ivt`):** interpolating one non-hot `U_A`–`U_B` edge at a
  time between the full bipartite graph `H_full` and the filtered graph `G_BC`, any positive
  imbalance `δ(μ) = |U_C \ V(μ)| - |U_B \ V(μ)|` forces all of `U_A` to be matched, making `δ(μ)`
  even (`≥ 2`); since deleting one edge decreases `δ` by at most `2`, either `G_BC` itself has
  `δ ≥ 0` or `δ` hits `0` exactly at an intermediate graph, yielding a `k`-stable matching via
  Stage-2 Gale–Shapley on `G[B₂, C₂]`.

Consequences:
* `graphThreshold_completeTripartite_even_diag_le`: `K(K_{2r, 2m, 2m}) ≤ r + m` for all `1 ≤ r + m`,
  strictly improving Theorem 40's `r + m + 1` across the entire 2-parameter even diagonal `1 ≤ r ≤ m`
  and recovering Theorem 19's `K(K_{2m, 2m, 2m}) = 2m` at `r = m`.
* `graphThreshold_completeTripartite_two_even_eq`: `K(K_{2, 2m, 2m}) = m + 1` for all `m ≥ 1`.
* `graphThreshold_completeTripartite_two_eq_all` / `graphThreshold_completeTripartite_two_eq_all_sym`:
  complete exact determination of `K(K_{2, b, c})` for **every** `b, c ≥ 1`:
  `K(K_{2, b, c}) = if b = c ∧ 2 ∣ b then b / 2 + 1 else (min b c + 4) / 2`.
* `graphThreshold_completeTripartite_two_even_jump`: explicit parity-jump plateau
  `K(K_{2, 2m - 1, 2m - 1}) = K(K_{2, 2m, 2m}) = m + 1 < m + 2 = K(K_{2, 2m, 2m + 1})`.
-/

namespace Roommates

section EvenTripartiteHelpers

variable {α : Type*} [Fintype α]

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `H ≤ G`. -/
private def restrictProfileET {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (p : GraphProfile G) : GraphProfile H where
  rank i j :=
    if H.Adj i j then
      ((H.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i j).card
    else
      H.degree i + 1
  rank_pos i j h := by
    rw [if_pos h]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset H i j).mpr h, le_rfl⟩⟩
  rank_le i j h := by
    rw [if_pos h, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rank_inj i j₁ j₂ h₁ h₂ heq := by
    rw [if_pos h₁, if_pos h₂] at heq
    have hlt : ∀ a b, H.Adj i a → H.Adj i b → p.rank i a < p.rank i b →
        ((H.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i a).card <
        ((H.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i b).card := by
      intro a b ha hb hab
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset H i b).mpr hb, le_rfl⟩, ?_⟩
        intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
      · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt hab)⟩
    rcases lt_trichotomy (p.rank i j₁) (p.rank i j₂) with hlt12 | hEq | hgt12
    · exact absurd heq (ne_of_lt (hlt j₁ j₂ h₁ h₂ hlt12))
    · exact p.rank_inj i j₁ j₂ (hHG h₁) (hHG h₂) hEq
    · exact absurd heq.symm (ne_of_lt (hlt j₂ j₁ h₂ h₁ hgt12))
  rank_self i := by
    rw [if_neg (H.loopless i)]

open Classical in
private lemma restrictProfileET_lt_iff {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : H.Adj i a) (hb : H.Adj i b) :
    (restrictProfileET hHG p).rank i a < (restrictProfileET hHG p).rank i b ↔
      p.rank i a < p.rank i b := by
  have hmono : ∀ u v, H.Adj i u → H.Adj i v → p.rank i u < p.rank i v →
      (restrictProfileET hHG p).rank i u < (restrictProfileET hHG p).rank i v := by
    intro u v hu hv huv
    simp only [restrictProfileET, if_pos hu, if_pos hv]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨v, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset H i v).mpr hv, le_rfl⟩, ?_⟩
      intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
    · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt huv)⟩
  constructor
  · intro hlt
    rcases lt_trichotomy (p.rank i a) (p.rank i b) with h1 | h2 | h3
    · exact h1
    · exfalso
      have heq : a = b := p.rank_inj i a b (hHG ha) (hHG hb) h2
      subst heq; exact lt_irrefl _ hlt
    · exact absurd (lt_trans hlt (hmono b a hb ha h3)) (lt_irrefl _)
  · exact hmono a b ha hb

open Classical in
private lemma restrictProfileET_lt_self {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G) (p : GraphProfile G) {i a : α} (ha : H.Adj i a) :
    (restrictProfileET hHG p).rank i a < (restrictProfileET hHG p).rank i i := by
  have hle := (restrictProfileET hHG p).rank_le i a ha
  have hself := (restrictProfileET hHG p).rank_self i
  omega

omit [Fintype α] in
/-- Even cardinality of any finset equipped with a fixed-point-free involution. -/
private lemma even_card_of_fpf_invol_et [DecidableEq α] (s : Finset α)
    (f : α → α) (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) : 2 ∣ s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases he : s = ∅
    · subst he; rw [← hn]; exact ⟨0, by simp⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hfa : f a ∈ s := hf_mem a ha
      have hne : f a ≠ a := hf_ne a ha
      let s' := (s.erase a).erase (f a)
      have hfa_er : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card = (s.erase a).card - 1 := Finset.card_erase_of_mem hfa_er
        have h2 : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
        have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨a, ha⟩
        have hpos2 : 1 ≤ (s.erase a).card := Finset.card_pos.mpr ⟨f a, hfa_er⟩
        omega
      have hsub : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hf_mem x hx2.2⟩⟩
        · intro heq; exact hx2.1 (by rw [← hf_inv x hx2.2, heq, hf_inv a ha])
        · intro heq; exact hx1.1 (by rw [← hf_inv x hx2.2, heq])
      have hdiv := ih s'.card (by omega) s' hsub
        (fun x hx ↦ hf_inv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        (fun x hx ↦ hf_ne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) rfl
      rcases hdiv with ⟨q, hq⟩
      exact ⟨q + 1, by omega⟩

end EvenTripartiteHelpers

section BipartiteSensitivity

variable {α : Type*} [Fintype α]

/-- Deterministic backward alternating walk starting at `x`: `μ'`, then `μ`, then `μ'`, … -/
private def backWalk (μ μ' : Matching α) (x : α) : ℕ → α
  | 0 => x
  | n + 1 => if n % 2 = 0 then μ'.val (backWalk μ μ' x n) else μ.val (backWalk μ μ' x n)

/-- Forward alternating walk from a vertex matched in `μ` and unmatched in `μ'`: `μ, μ', μ, …` -/
private def fwdDrop (μ μ' : Matching α) (v₀ : α) : ℕ → α
  | 0 => v₀
  | n + 1 => if n % 2 = 0 then μ.val (fwdDrop μ μ' v₀ n) else μ'.val (fwdDrop μ μ' v₀ n)

/-- Forward alternating walk from a vertex unmatched in `μ` and matched in `μ'`: `μ', μ, μ', …` -/
private def fwdGain (μ μ' : Matching α) (v₀ : α) : ℕ → α
  | 0 => v₀
  | n + 1 => if n % 2 = 0 then μ'.val (fwdGain μ μ' v₀ n) else μ.val (fwdGain μ μ' v₀ n)

omit [Fintype α] in
private lemma backWalk_fwdDrop (μ μ' : Matching α) (v₀ : α) (m : ℕ) :
    ∀ j ≤ 2 * m, backWalk μ μ' (fwdDrop μ μ' v₀ (2 * m)) j = fwdDrop μ μ' v₀ (2 * m - j) := by
  intro j hj
  induction j with
  | zero => simp [backWalk]
  | succ j ih =>
    have ih' := ih (by omega)
    simp only [backWalk]
    rw [ih']
    have hstep : 2 * m - j = (2 * m - (j + 1)) + 1 := by omega
    rw [hstep]
    simp only [fwdDrop]
    by_cases hpar : j % 2 = 0
    · have hpar' : (2 * m - (j + 1)) % 2 = 1 := by omega
      rw [if_pos hpar, if_neg (by omega : ¬ (2 * m - (j + 1)) % 2 = 0)]
      exact μ'.property _
    · have hpar' : (2 * m - (j + 1)) % 2 = 0 := by omega
      rw [if_neg hpar, if_pos hpar']
      exact μ.property _

omit [Fintype α] in
private lemma backWalk_fwdGain (μ μ' : Matching α) (v₀ : α) (m : ℕ) :
    ∀ j ≤ 2 * m + 1,
      backWalk μ μ' (fwdGain μ μ' v₀ (2 * m + 1)) j = fwdGain μ μ' v₀ (2 * m + 1 - j) := by
  intro j hj
  induction j with
  | zero => simp [backWalk]
  | succ j ih =>
    have ih' := ih (by omega)
    simp only [backWalk]
    rw [ih']
    have hstep : 2 * m + 1 - j = (2 * m + 1 - (j + 1)) + 1 := by omega
    rw [hstep]
    simp only [fwdGain]
    by_cases hpar : j % 2 = 0
    · have hpar' : (2 * m + 1 - (j + 1)) % 2 = 0 := by omega
      rw [if_pos hpar, if_pos hpar']
      exact μ'.property _
    · have hpar' : (2 * m + 1 - (j + 1)) % 2 = 1 := by omega
      rw [if_neg hpar, if_neg (by omega : ¬ (2 * m + 1 - (j + 1)) % 2 = 0)]
      exact μ.property _

/-- One `1`-stability step: if `H.Adj u v`, `μ` is `1`-stable on `(H, p|_H)`, and `u` strictly
prefers `v` over `μ u` (either `μ u = u` or `p.rank u v < p.rank u (μ u)`), then `v` is matched in
`μ` and strictly prefers `μ v` over `u`. -/
private lemma oneStable_step {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (p : GraphProfile G) {μ : Matching α}
    (hstab : IsKStable H (restrictProfileET hHG p).rank 1 μ)
    {u v : α} (hadj : H.Adj u v)
    (hu_pref : μ.val u = u ∨ p.rank u v < p.rank u (μ.val u)) :
    μ.val v ≠ v ∧ p.rank v (μ.val v) < p.rank v u := by
  have hne_uv : u ≠ v := H.ne_of_adj hadj
  have hne_match : μ.val u ≠ v := by
    rcases hu_pref with hfix | hlt
    · rw [hfix]; exact hne_uv
    · intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
  have hu_gain : (restrictProfileET hHG p).rank u v + 1 ≤
      (restrictProfileET hHG p).rank u (μ.val u) := by
    rcases hstab.1 u with hfix | hadj_um
    · rw [hfix]
      have := restrictProfileET_lt_self hHG p hadj
      omega
    · rcases hu_pref with hfix | hlt
      · rw [hfix]
        have := restrictProfileET_lt_self hHG p hadj
        omega
      · have := (restrictProfileET_lt_iff hHG p hadj hadj_um).mpr hlt
        omega
  have hnot_v_gain : ¬ ((restrictProfileET hHG p).rank v u + 1 ≤
      (restrictProfileET hHG p).rank v (μ.val v)) := by
    intro hv_gain
    exact hstab.2 u v ⟨hadj, hne_match, hu_gain, hv_gain⟩
  have hv_ne : μ.val v ≠ v := by
    intro hv_fix
    have := restrictProfileET_lt_self hHG p hadj.symm
    rw [hv_fix] at hnot_v_gain
    omega
  have hadj_vm : H.Adj v (μ.val v) := by
    rcases hstab.1 v with hfix | h
    · exact absurd hfix hv_ne
    · exact h
  have hmv_ne_u : μ.val v ≠ u := by
    intro heq
    have := μ.property v
    rw [heq] at this
    exact hne_match this
  have hlt_r : (restrictProfileET hHG p).rank v (μ.val v) < (restrictProfileET hHG p).rank v u := by
    have hle : (restrictProfileET hHG p).rank v (μ.val v) ≤ (restrictProfileET hHG p).rank v u := by
      omega
    have hne_r : (restrictProfileET hHG p).rank v (μ.val v) ≠ (restrictProfileET hHG p).rank v u := by
      intro heq
      exact hmv_ne_u ((restrictProfileET hHG p).rank_inj v _ _ hadj_vm hadj.symm heq)
    omega
  exact ⟨hv_ne, (restrictProfileET_lt_iff hHG p hadj_vm hadj.symm).mp hlt_r⟩

private lemma fwdDrop_reaches {G H H' : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel H'.Adj] (hHG : H ≤ G) (hH'H : H' ≤ H) (p : GraphProfile G)
    (col : α → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    {a₀ w₀ : α} (hdel : ∀ u v, H.Adj u v → H'.Adj u v ∨ (u = a₀ ∧ v = w₀) ∨ (u = w₀ ∧ v = a₀))
    {μ μ' : Matching α}
    (hμ : IsKStable H (restrictProfileET hHG p).rank 1 μ)
    (hμ' : IsKStable H' (restrictProfileET (le_trans hH'H hHG) p).rank 1 μ')
    {v₀ : α} (hv_m : μ.val v₀ ≠ v₀) (hv_u : μ'.val v₀ = v₀) :
    ∃ x ∈ ({a₀, w₀} : Set α), ∃ k : ℕ,
      backWalk μ μ' x k = v₀ ∧
      ∀ j < k, μ.val (backWalk μ μ' x j) ≠ backWalk μ μ' x j ∧
               μ'.val (backWalk μ μ' x j) ≠ backWalk μ μ' x j := by
  classical
  let x := fwdDrop μ μ' v₀
  let hit : ℕ → Prop := fun m ↦
    (x (2 * m) = a₀ ∧ x (2 * m + 1) = w₀) ∨ (x (2 * m) = w₀ ∧ x (2 * m + 1) = a₀)
  have hstep : ∀ n : ℕ, (∀ i < n, ¬ hit i) →
      (μ.val (x (2 * n)) ≠ x (2 * n)) ∧
      (∀ i < n,
        H'.Adj (x (2 * i)) (x (2 * i + 1)) ∧
        μ'.val (x (2 * i + 1)) ≠ x (2 * i + 1) ∧
        H'.Adj (x (2 * i + 1)) (x (2 * i + 2)) ∧
        μ.val (x (2 * i + 2)) ≠ x (2 * i + 2) ∧
        p.rank (x (2 * i + 1)) (x (2 * i + 2)) < p.rank (x (2 * i + 1)) (x (2 * i)) ∧
        p.rank (x (2 * i + 2)) (x (2 * i + 3)) < p.rank (x (2 * i + 2)) (x (2 * i + 1))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨?_, fun i hi ↦ by omega⟩
      simpa [x, fwdDrop] using hv_m
    | succ n ih =>
      intro hno
      obtain ⟨hμ_2n, hprev⟩ := ih (fun i hi ↦ hno i (by omega))
      have hx2n1 : x (2 * n + 1) = μ.val (x (2 * n)) := by
        simp [x, fwdDrop, Nat.mul_mod_right]
      have hadj_H : H.Adj (x (2 * n)) (x (2 * n + 1)) := by
        rw [hx2n1]
        rcases hμ.1 (x (2 * n)) with hfix | h
        · exact absurd hfix hμ_2n
        · exact h
      have hadj_H' : H'.Adj (x (2 * n)) (x (2 * n + 1)) := by
        rcases hdel _ _ hadj_H with h | h | h
        · exact h
        · exact absurd (Or.inl h) (hno n (by omega))
        · exact absurd (Or.inr h) (hno n (by omega))
      have hpref_μ' : μ'.val (x (2 * n)) = x (2 * n) ∨
          p.rank (x (2 * n)) (x (2 * n + 1)) < p.rank (x (2 * n)) (μ'.val (x (2 * n))) := by
        cases n with
        | zero =>
          left; simpa [x, fwdDrop] using hv_u
        | succ m =>
          right
          have hm := hprev m (by omega)
          have hback : μ'.val (x (2 * (m + 1))) = x (2 * m + 1) := by
            have hdef : x (2 * m + 2) = μ'.val (x (2 * m + 1)) := by
              simp only [x, fwdDrop]
              rw [if_neg (by omega : ¬ (2 * m + 1) % 2 = 0)]
            have heq : 2 * (m + 1) = 2 * m + 2 := by omega
            rw [heq, hdef, μ'.property]
          rw [hback]
          have h2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
          have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h2, h1]
          exact hm.2.2.2.2.2
      obtain ⟨hμ'_2n1, hlt_2n1⟩ := oneStable_step (le_trans hH'H hHG) p hμ' hadj_H' hpref_μ'
      have hx2n2 : x (2 * n + 2) = μ'.val (x (2 * n + 1)) := by
        simp only [x, fwdDrop]
        rw [if_neg (by omega : ¬ (2 * n + 1) % 2 = 0)]
      have hadj_H'_2 : H'.Adj (x (2 * n + 1)) (x (2 * n + 2)) := by
        rw [hx2n2]
        rcases hμ'.1 (x (2 * n + 1)) with hfix | h
        · exact absurd hfix hμ'_2n1
        · exact h
      have hpref_μ : μ.val (x (2 * n + 1)) = x (2 * n + 1) ∨
          p.rank (x (2 * n + 1)) (x (2 * n + 2)) < p.rank (x (2 * n + 1)) (μ.val (x (2 * n + 1))) := by
        right
        have hback : μ.val (x (2 * n + 1)) = x (2 * n) := by rw [hx2n1, μ.property]
        rw [hback, hx2n2]
        exact hlt_2n1
      obtain ⟨hμ_2n2, hlt_2n2⟩ := oneStable_step hHG p hμ (hH'H hadj_H'_2) hpref_μ
      have hx2n3 : x (2 * n + 3) = μ.val (x (2 * n + 2)) := by
        simp only [x, fwdDrop]
        rw [if_pos (by omega : (2 * n + 2) % 2 = 0)]
      refine ⟨by simpa [Nat.mul_add] using hμ_2n2, ?_⟩
      intro i hi
      by_cases hil : i < n
      · exact hprev i hil
      · have hieq : i = n := by omega
        subst hieq
        refine ⟨hadj_H', hμ'_2n1, hadj_H'_2, hμ_2n2, ?_, ?_⟩
        · rw [hx2n2]; exact hlt_2n1
        · rw [hx2n3]; exact hlt_2n2
  have hex : ∃ m : ℕ, hit m := by
    by_contra hnone
    push_neg at hnone
    let N := Fintype.card α
    obtain ⟨hμ_2N, hall⟩ := hstep N (fun i _ ↦ hnone i)
    have hadj_all : ∀ t < 2 * N, H.Adj (x t) (x (t + 1)) := by
      intro t ht
      by_cases hpar : t % 2 = 0
      · have h1 := (hall (t / 2) (by omega)).1
        have heq1 : 2 * (t / 2) = t := by omega
        rw [heq1] at h1
        exact hH'H h1
      · have := (hall (t / 2) (by omega)).2.2.1
        have heq1 : 2 * (t / 2) + 1 = t := by omega
        have heq2 : 2 * (t / 2) + 2 = t + 1 := by omega
        rw [heq1, heq2] at this
        exact hH'H this
    have hcol_x : ∀ t ≤ 2 * N, col (x t) = if t % 2 = 0 then col v₀ else !col v₀ := by
      intro t ht
      induction t with
      | zero => simp [x, fwdDrop]
      | succ t iht =>
        have hprev_c := iht (by omega)
        have hne := hcol _ _ (hadj_all t (by omega))
        rw [hprev_c] at hne
        by_cases hp : t % 2 = 0
        · rw [if_pos hp] at hne
          rw [if_neg (by omega : ¬ (t + 1) % 2 = 0)]
          cases hcv : col v₀ <;> cases hcx : col (x (t + 1)) <;> simp_all
        · rw [if_neg hp] at hne
          rw [if_pos (by omega : (t + 1) % 2 = 0)]
          cases hcv : col v₀ <;> cases hcx : col (x (t + 1)) <;> simp_all
    have hμ'_ne : ∀ t, 1 ≤ t → t ≤ 2 * N → μ'.val (x t) ≠ x t := by
      intro t ht1 ht2
      by_cases hpar : t % 2 = 1
      · have := (hall (t / 2) (by omega)).2.1
        have heq : 2 * (t / 2) + 1 = t := by omega
        rwa [heq] at this
      · have hm := hall (t / 2 - 1) (by omega)
        have heq1 : 2 * (t / 2 - 1) + 1 = t - 1 := by omega
        have heq2 : 2 * (t / 2 - 1) + 2 = t := by omega
        have hdef : x t = μ'.val (x (t - 1)) := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this]
          simp only [x, fwdDrop]
          rw [if_neg (by omega : ¬ (t - 1) % 2 = 0)]
        have hback : μ'.val (x t) = x (t - 1) := by rw [hdef, μ'.property]
        rw [hback]
        intro hEq
        have := hm.2.1
        rw [heq1] at this
        exact this (by rw [← hdef, hEq])
    have hinj : Function.Injective (fun i : Fin (2 * N + 1) ↦ x i.val) := by
      intro i j hij
      suffices h : i.val = j.val from Fin.ext h
      have hij' : x i.val = x j.val := hij
      have hpar : i.val % 2 = j.val % 2 := by
        have hci := hcol_x i.val (by omega)
        have hcj := hcol_x j.val (by omega)
        rw [hij'] at hci
        by_cases hi2 : i.val % 2 = 0 <;> by_cases hj2 : j.val % 2 = 0
        · omega
        · rw [if_pos hi2] at hci; rw [if_neg hj2] at hcj
          exfalso
          have hbad : col v₀ = !(col v₀) := hci.symm.trans hcj
          cases hcv : col v₀ <;> rw [hcv] at hbad <;> exact Bool.noConfusion hbad
        · rw [if_neg hi2] at hci; rw [if_pos hj2] at hcj
          exfalso
          have hbad : (!col v₀) = col v₀ := hci.symm.trans hcj
          cases hcv : col v₀ <;> rw [hcv] at hbad <;> exact Bool.noConfusion hbad
        · omega
      have hdesc : ∀ d a b, a ≤ 2 * N → b ≤ 2 * N → a % 2 = b % 2 → a = d → x a = x b → a = b := by
        intro d
        induction d with
        | zero =>
          intro a b _ hb _ ha0 hEq
          subst ha0
          by_cases hb0 : b = 0
          · exact hb0.symm
          · exfalso
            have h1 := hμ'_ne b (by omega) hb
            rw [← hEq] at h1
            exact h1 (by simpa [x, fwdDrop] using hv_u)
        | succ d ihd =>
          intro a b ha hb hp haEq hEq
          subst haEq
          by_cases hb0 : b = 0
          · subst hb0
            exfalso
            have h1 := hμ'_ne (d + 1) (by omega) ha
            rw [hEq] at h1
            exact h1 (by simpa [x, fwdDrop] using hv_u)
          · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
            have hstep_eq : x d = x b' := by
              simp only [x, fwdDrop] at hEq
              by_cases hd0 : d % 2 = 0
              · have hb'0 : b' % 2 = 0 := by omega
                rw [if_pos hd0, if_pos hb'0] at hEq
                have := congrArg μ.val hEq
                simpa [μ.property] using this
              · have hb'0 : ¬ b' % 2 = 0 := by omega
                rw [if_neg hd0, if_neg hb'0] at hEq
                have := congrArg μ'.val hEq
                simpa [μ'.property] using this
            have := ihd d b' (by omega) (by omega) (by omega) rfl hstep_eq
            omega
      exact hdesc i.val i.val j.val (by omega) (by omega) hpar rfl hij
    have hcard := Fintype.card_le_of_injective _ hinj
    simp [N] at hcard
    omega
  let m := Nat.find hex
  have hm_hit : hit m := Nat.find_spec hex
  have hm_min : ∀ i < m, ¬ hit i := fun i hi ↦ Nat.find_min hex hi
  obtain ⟨hμ_2m, hall⟩ := hstep m hm_min
  refine ⟨x (2 * m), ?_, 2 * m, ?_, ?_⟩
  · rcases hm_hit with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp [h1]
    · simp [h1]
  · have := backWalk_fwdDrop μ μ' v₀ m (2 * m) le_rfl
    simpa [x, fwdDrop] using this
  · intro j hj
    have hbw := backWalk_fwdDrop μ μ' v₀ m j (by omega)
    rw [hbw]
    set t := 2 * m - j with ht_def
    have ht1 : 1 ≤ t := by omega
    have ht2 : t ≤ 2 * m := by omega
    by_cases hpar : t % 2 = 1
    · have hi := hall (t / 2) (by omega)
      have heq1 : 2 * (t / 2) + 1 = t := by omega
      have heq0 : 2 * (t / 2) = t - 1 := by omega
      have hμ'_t : μ'.val (x t) ≠ x t := by have h := hi.2.1; rwa [heq1] at h
      refine ⟨?_, hμ'_t⟩
      have hdef : x t = μ.val (x (t - 1)) := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this]
        simp only [x, fwdDrop]
        rw [if_pos (by omega : (t - 1) % 2 = 0)]
      have hback : μ.val (x t) = x (t - 1) := by rw [hdef, μ.property]
      rw [hback]
      intro hEq
      have hne_adj := H'.ne_of_adj hi.1
      rw [heq1, heq0] at hne_adj
      exact hne_adj hEq
    · have hi := hall (t / 2 - 1) (by omega)
      have heq1 : 2 * (t / 2 - 1) + 1 = t - 1 := by omega
      have heq2 : 2 * (t / 2 - 1) + 2 = t := by omega
      have hμ_t : μ.val (x t) ≠ x t := by have h := hi.2.2.2.1; rwa [heq2] at h
      refine ⟨hμ_t, ?_⟩
      have hdef : x t = μ'.val (x (t - 1)) := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this]
        simp only [x, fwdDrop]
        rw [if_neg (by omega : ¬ (t - 1) % 2 = 0)]
      have hback : μ'.val (x t) = x (t - 1) := by rw [hdef, μ'.property]
      rw [hback]
      intro hEq
      have hne_adj := H'.ne_of_adj hi.2.2.1
      rw [heq2, heq1] at hne_adj
      exact hne_adj hEq

private lemma fwdGain_reaches {G H H' : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel H'.Adj] (hHG : H ≤ G) (hH'H : H' ≤ H) (p : GraphProfile G)
    (col : α → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    {a₀ w₀ : α} (hdel : ∀ u v, H.Adj u v → H'.Adj u v ∨ (u = a₀ ∧ v = w₀) ∨ (u = w₀ ∧ v = a₀))
    {μ μ' : Matching α}
    (hμ : IsKStable H (restrictProfileET hHG p).rank 1 μ)
    (hμ' : IsKStable H' (restrictProfileET (le_trans hH'H hHG) p).rank 1 μ')
    {v₀ : α} (hv_u : μ.val v₀ = v₀) (hv_m : μ'.val v₀ ≠ v₀) :
    ∃ x ∈ ({a₀, w₀} : Set α), ∃ k : ℕ,
      backWalk μ μ' x k = v₀ ∧
      ∀ j < k, μ.val (backWalk μ μ' x j) ≠ backWalk μ μ' x j ∧
               μ'.val (backWalk μ μ' x j) ≠ backWalk μ μ' x j := by
  classical
  let y := fwdGain μ μ' v₀
  let hit : ℕ → Prop := fun m ↦
    (y (2 * m + 1) = a₀ ∧ y (2 * m + 2) = w₀) ∨ (y (2 * m + 1) = w₀ ∧ y (2 * m + 2) = a₀)
  have hy01 : y 1 = μ'.val v₀ := by simp [y, fwdGain]
  have hadj01 : H'.Adj (y 0) (y 1) := by
    simp only [y, fwdGain]
    rcases hμ'.1 v₀ with hfix | h
    · exact absurd hfix hv_m
    · exact h
  have hstep0 : μ.val (y 1) ≠ y 1 ∧ p.rank (y 1) (μ.val (y 1)) < p.rank (y 1) (y 0) :=
    oneStable_step hHG p hμ (hH'H hadj01) (Or.inl (by simpa [y, fwdGain] using hv_u))
  have hstep : ∀ n : ℕ, (∀ i < n, ¬ hit i) →
      (μ.val (y (2 * n + 1)) ≠ y (2 * n + 1) ∧
       p.rank (y (2 * n + 1)) (y (2 * n + 2)) < p.rank (y (2 * n + 1)) (y (2 * n))) ∧
      (∀ i < n,
        H'.Adj (y (2 * i + 1)) (y (2 * i + 2)) ∧
        μ'.val (y (2 * i + 2)) ≠ y (2 * i + 2) ∧
        H'.Adj (y (2 * i + 2)) (y (2 * i + 3)) ∧
        μ.val (y (2 * i + 3)) ≠ y (2 * i + 3) ∧
        p.rank (y (2 * i + 2)) (y (2 * i + 3)) < p.rank (y (2 * i + 2)) (y (2 * i + 1)) ∧
        p.rank (y (2 * i + 3)) (y (2 * i + 4)) < p.rank (y (2 * i + 3)) (y (2 * i + 2))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨⟨hstep0.1, ?_⟩, fun i hi ↦ by omega⟩
      have hy2 : y 2 = μ.val (y 1) := by simp [y, fwdGain]
      rw [hy2]; exact hstep0.2
    | succ n ih =>
      intro hno
      obtain ⟨⟨hμ_2n1, hlt_2n1⟩, hprev⟩ := ih (fun i hi ↦ hno i (by omega))
      have hy2n2 : y (2 * n + 2) = μ.val (y (2 * n + 1)) := by
        simp only [y, fwdGain]
        rw [if_neg (by omega : ¬ (2 * n + 1) % 2 = 0)]
      have hadj_H : H.Adj (y (2 * n + 1)) (y (2 * n + 2)) := by
        rw [hy2n2]
        rcases hμ.1 (y (2 * n + 1)) with hfix | h
        · exact absurd hfix hμ_2n1
        · exact h
      have hadj_H' : H'.Adj (y (2 * n + 1)) (y (2 * n + 2)) := by
        rcases hdel _ _ hadj_H with h | h | h
        · exact h
        · exact absurd (Or.inl h) (hno n (by omega))
        · exact absurd (Or.inr h) (hno n (by omega))
      have hback_μ' : μ'.val (y (2 * n + 1)) = y (2 * n) := by
        have hdef : y (2 * n + 1) = μ'.val (y (2 * n)) := by
          simp only [y, fwdGain]
          rw [if_pos (by omega : (2 * n) % 2 = 0)]
        rw [hdef, μ'.property]
      have hpref_μ' : μ'.val (y (2 * n + 1)) = y (2 * n + 1) ∨
          p.rank (y (2 * n + 1)) (y (2 * n + 2)) < p.rank (y (2 * n + 1)) (μ'.val (y (2 * n + 1))) := by
        right; rw [hback_μ']; exact hlt_2n1
      obtain ⟨hμ'_2n2, hlt_2n2⟩ := oneStable_step (le_trans hH'H hHG) p hμ' hadj_H' hpref_μ'
      have hy2n3 : y (2 * n + 3) = μ'.val (y (2 * n + 2)) := by
        simp only [y, fwdGain]
        rw [if_pos (by omega : (2 * n + 2) % 2 = 0)]
      have hadj_H'_2 : H'.Adj (y (2 * n + 2)) (y (2 * n + 3)) := by
        rw [hy2n3]
        rcases hμ'.1 (y (2 * n + 2)) with hfix | h
        · exact absurd hfix hμ'_2n2
        · exact h
      have hpref_μ : μ.val (y (2 * n + 2)) = y (2 * n + 2) ∨
          p.rank (y (2 * n + 2)) (y (2 * n + 3)) < p.rank (y (2 * n + 2)) (μ.val (y (2 * n + 2))) := by
        right
        have hback : μ.val (y (2 * n + 2)) = y (2 * n + 1) := by rw [hy2n2, μ.property]
        rw [hback, hy2n3]
        exact hlt_2n2
      obtain ⟨hμ_2n3, hlt_2n3⟩ := oneStable_step hHG p hμ (hH'H hadj_H'_2) hpref_μ
      have hy2n4 : y (2 * n + 4) = μ.val (y (2 * n + 3)) := by
        simp only [y, fwdGain]
        rw [if_neg (by omega : ¬ (2 * n + 3) % 2 = 0)]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have heq : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
        rwa [heq]
      · have heq1 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
        have heq2 : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
        have heq0 : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [heq1, heq2, heq0, hy2n4]
        exact hlt_2n3
      · intro i hi
        by_cases hil : i < n
        · exact hprev i hil
        · have hieq : i = n := by omega
          subst hieq
          refine ⟨hadj_H', hμ'_2n2, hadj_H'_2, hμ_2n3, ?_, ?_⟩
          · rw [hy2n3]; exact hlt_2n2
          · rw [hy2n4]; exact hlt_2n3
  have hex : ∃ m : ℕ, hit m := by
    by_contra hnone
    push_neg at hnone
    let N := Fintype.card α
    obtain ⟨⟨hμ_2N1, _⟩, hall⟩ := hstep N (fun i _ ↦ hnone i)
    have hadj_all : ∀ t < 2 * N + 1, H.Adj (y t) (y (t + 1)) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; exact hH'H hadj01
      · by_cases hpar : t % 2 = 1
        · have h1 := (hall (t / 2) (by omega)).1
          have heq1 : 2 * (t / 2) + 1 = t := by omega
          have heq2 : 2 * (t / 2) + 2 = t + 1 := by omega
          rw [heq2, heq1] at h1
          exact hH'H h1
        · have h1 := (hall (t / 2 - 1) (by omega)).2.2.1
          have heq1 : 2 * (t / 2 - 1) + 2 = t := by omega
          have heq2 : 2 * (t / 2 - 1) + 3 = t + 1 := by omega
          rw [heq2, heq1] at h1
          exact hH'H h1
    have hcol_y : ∀ t ≤ 2 * N + 1, col (y t) = if t % 2 = 0 then col v₀ else !col v₀ := by
      intro t ht
      induction t with
      | zero => simp [y, fwdGain]
      | succ t iht =>
        have hprev_c := iht (by omega)
        have hne := hcol _ _ (hadj_all t (by omega))
        rw [hprev_c] at hne
        by_cases hp : t % 2 = 0
        · rw [if_pos hp] at hne
          rw [if_neg (by omega : ¬ (t + 1) % 2 = 0)]
          cases hcv : col v₀ <;> cases hcy : col (y (t + 1)) <;> simp_all
        · rw [if_neg hp] at hne
          rw [if_pos (by omega : (t + 1) % 2 = 0)]
          cases hcv : col v₀ <;> cases hcy : col (y (t + 1)) <;> simp_all
    have hμ_ne : ∀ t, 1 ≤ t → t ≤ 2 * N + 1 → μ.val (y t) ≠ y t := by
      intro t ht1 ht2
      by_cases hpar : t % 2 = 1
      · by_cases ht_last : t = 2 * N + 1
        · rwa [ht_last]
        · have h1 := (hall (t / 2) (by omega)).1
          have heq1 : 2 * (t / 2) + 1 = t := by omega
          have heq2 : 2 * (t / 2) + 2 = t + 1 := by omega
          have hdef : y (t + 1) = μ.val (y t) := by
            simp only [y, fwdGain]
            rw [if_neg (by omega : ¬ t % 2 = 0)]
          rw [← hdef]
          have hne := H'.ne_of_adj h1
          rw [heq2, heq1] at hne
          exact hne.symm
      · have h1 := (hall (t / 2 - 1) (by omega)).1
        have heq1 : 2 * (t / 2 - 1) + 1 = t - 1 := by omega
        have heq2 : 2 * (t / 2 - 1) + 2 = t := by omega
        have hdef : y t = μ.val (y (t - 1)) := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this]
          simp only [y, fwdGain]
          rw [if_neg (by omega : ¬ (t - 1) % 2 = 0)]
        have hback : μ.val (y t) = y (t - 1) := by rw [hdef, μ.property]
        rw [hback]
        have hne := H'.ne_of_adj h1
        rw [heq2, heq1] at hne
        exact hne
    have hinj : Function.Injective (fun i : Fin (2 * N + 2) ↦ y i.val) := by
      intro i j hij
      suffices h : i.val = j.val from Fin.ext h
      have hij' : y i.val = y j.val := hij
      have hpar : i.val % 2 = j.val % 2 := by
        have hci := hcol_y i.val (by omega)
        have hcj := hcol_y j.val (by omega)
        rw [hij'] at hci
        by_cases hi2 : i.val % 2 = 0 <;> by_cases hj2 : j.val % 2 = 0
        · omega
        · rw [if_pos hi2] at hci; rw [if_neg hj2] at hcj
          exfalso
          have hbad : col v₀ = !(col v₀) := hci.symm.trans hcj
          cases hcv : col v₀ <;> rw [hcv] at hbad <;> exact Bool.noConfusion hbad
        · rw [if_neg hi2] at hci; rw [if_pos hj2] at hcj
          exfalso
          have hbad : (!col v₀) = col v₀ := hci.symm.trans hcj
          cases hcv : col v₀ <;> rw [hcv] at hbad <;> exact Bool.noConfusion hbad
        · omega
      have hdesc : ∀ d a b, a ≤ 2 * N + 1 → b ≤ 2 * N + 1 → a % 2 = b % 2 → a = d → y a = y b → a = b := by
        intro d
        induction d with
        | zero =>
          intro a b _ hb _ ha0 hEq
          subst ha0
          by_cases hb0 : b = 0
          · exact hb0.symm
          · exfalso
            have h1 := hμ_ne b (by omega) hb
            rw [← hEq] at h1
            exact h1 (by simpa [y, fwdGain] using hv_u)
        | succ d ihd =>
          intro a b ha hb hp haEq hEq
          subst haEq
          by_cases hb0 : b = 0
          · subst hb0
            exfalso
            have h1 := hμ_ne (d + 1) (by omega) ha
            rw [hEq] at h1
            exact h1 (by simpa [y, fwdGain] using hv_u)
          · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
            have hstep_eq : y d = y b' := by
              simp only [y, fwdGain] at hEq
              by_cases hd0 : d % 2 = 0
              · have hb'0 : b' % 2 = 0 := by omega
                rw [if_pos hd0, if_pos hb'0] at hEq
                have := congrArg μ'.val hEq
                simpa [μ'.property] using this
              · have hb'0 : ¬ b' % 2 = 0 := by omega
                rw [if_neg hd0, if_neg hb'0] at hEq
                have := congrArg μ.val hEq
                simpa [μ.property] using this
            have := ihd d b' (by omega) (by omega) (by omega) rfl hstep_eq
            omega
      exact hdesc i.val i.val j.val (by omega) (by omega) hpar rfl hij'
    have hcard := Fintype.card_le_of_injective _ hinj
    simp [N] at hcard
    omega
  let m := Nat.find hex
  have hm_hit : hit m := Nat.find_spec hex
  have hm_min : ∀ i < m, ¬ hit i := fun i hi ↦ Nat.find_min hex hi
  obtain ⟨⟨hμ_2m1, _⟩, hall⟩ := hstep m hm_min
  refine ⟨y (2 * m + 1), ?_, 2 * m + 1, ?_, ?_⟩
  · rcases hm_hit with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp [h1]
    · simp [h1]
  · have := backWalk_fwdGain μ μ' v₀ m (2 * m + 1) le_rfl
    simpa [y, fwdGain] using this
  · intro j hj
    have hbw := backWalk_fwdGain μ μ' v₀ m j (by omega)
    rw [hbw]
    set t := 2 * m + 1 - j with ht_def
    have ht1 : 1 ≤ t := by omega
    have ht2 : t ≤ 2 * m + 1 := by omega
    by_cases hpar : t % 2 = 1
    · have hμ_t : μ.val (y t) ≠ y t := by
        by_cases hlast : t = 2 * m + 1
        · rwa [hlast]
        · have hi := hall (t / 2) (by omega)
          have heq1 : 2 * (t / 2) + 1 = t := by omega
          have heq2 : 2 * (t / 2) + 2 = t + 1 := by omega
          have hdef : y (t + 1) = μ.val (y t) := by
            simp only [y, fwdGain]
            rw [if_neg (by omega : ¬ t % 2 = 0)]
          rw [← hdef]
          have hne := H'.ne_of_adj hi.1
          rw [heq2, heq1] at hne
          exact hne.symm
      refine ⟨hμ_t, ?_⟩
      have hdef : y t = μ'.val (y (t - 1)) := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this]
        simp only [y, fwdGain]
        rw [if_pos (by omega : (t - 1) % 2 = 0)]
      have hback : μ'.val (y t) = y (t - 1) := by rw [hdef, μ'.property]
      rw [hback]
      by_cases ht1eq : t = 1
      · rw [ht1eq]
        exact H'.ne_of_adj hadj01
      · have hi := hall (t / 2 - 1) (by omega)
        have heq1 : 2 * (t / 2 - 1) + 2 = t - 1 := by omega
        have heq2 : 2 * (t / 2 - 1) + 3 = t := by omega
        have hne := H'.ne_of_adj hi.2.2.1
        rw [heq2, heq1] at hne
        exact hne
    · have hi := hall (t / 2 - 1) (by omega)
      have heq1 : 2 * (t / 2 - 1) + 1 = t - 1 := by omega
      have heq2 : 2 * (t / 2 - 1) + 2 = t := by omega
      have hμ'_t : μ'.val (y t) ≠ y t := by have h := hi.2.1; rwa [heq2] at h
      refine ⟨?_, hμ'_t⟩
      have hdef : y t = μ.val (y (t - 1)) := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this]
        simp only [y, fwdGain]
        rw [if_neg (by omega : ¬ (t - 1) % 2 = 0)]
      have hback : μ.val (y t) = y (t - 1) := by rw [hdef, μ.property]
      rw [hback]
      have hne := H'.ne_of_adj hi.1
      rw [heq2, heq1] at hne
      exact hne

open Classical in
/-- **Bipartite one-edge deletion sensitivity:** deleting a single edge `{a₀, w₀}` from a bipartite
graph changes the matchedness status of at most `2` vertices between any two `1`-stable matchings
`μ` (on `H`) and `μ'` (on `H' = H \ {a₀, w₀}`). -/
private lemma bipartite_oneEdgeDeletion_diff_card_le_two [DecidableEq α]
    {G H H' : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hHG : H ≤ G) (hH'H : H' ≤ H) (p : GraphProfile G)
    (col : α → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    {a₀ w₀ : α} (hdel : ∀ u v, H.Adj u v → H'.Adj u v ∨ (u = a₀ ∧ v = w₀) ∨ (u = w₀ ∧ v = a₀))
    {μ μ' : Matching α}
    (hμ : IsKStable H (restrictProfileET hHG p).rank 1 μ)
    (hμ' : IsKStable H' (restrictProfileET (le_trans hH'H hHG) p).rank 1 μ') :
    (Finset.univ.filter fun v : α ↦
      (μ.val v ≠ v ∧ μ'.val v = v) ∨ (μ.val v = v ∧ μ'.val v ≠ v)).card ≤ 2 := by
  let D := Finset.univ.filter fun v : α ↦
    (μ.val v ≠ v ∧ μ'.val v = v) ∨ (μ.val v = v ∧ μ'.val v ≠ v)
  let Reaches : α → α → Prop := fun x v ↦
    ∃ k : ℕ, backWalk μ μ' x k = v ∧
      ∀ j < k, μ.val (backWalk μ μ' x j) ≠ backWalk μ μ' x j ∧
               μ'.val (backWalk μ μ' x j) ≠ backWalk μ μ' x j
  have huniq : ∀ x v₁ v₂, v₁ ∈ D → v₂ ∈ D → Reaches x v₁ → Reaches x v₂ → v₁ = v₂ := by
    intro x v₁ v₂ hv₁ hv₂ ⟨k₁, hbw₁, hall₁⟩ ⟨k₂, hbw₂, hall₂⟩
    have hv₁_un : μ.val v₁ = v₁ ∨ μ'.val v₁ = v₁ := by
      rcases (Finset.mem_filter.mp hv₁).2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inr h
      · exact Or.inl h
    have hv₂_un : μ.val v₂ = v₂ ∨ μ'.val v₂ = v₂ := by
      rcases (Finset.mem_filter.mp hv₂).2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inr h
      · exact Or.inl h
    have hk : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | hEq | hgt
      · exfalso
        have hboth := hall₂ k₁ hlt
        rw [hbw₁] at hboth
        rcases hv₁_un with h | h
        · exact hboth.1 h
        · exact hboth.2 h
      · exact hEq
      · exfalso
        have hboth := hall₁ k₂ hgt
        rw [hbw₂] at hboth
        rcases hv₂_un with h | h
        · exact hboth.1 h
        · exact hboth.2 h
    rw [← hbw₁, ← hbw₂, hk]
  let Sa := D.filter (Reaches a₀)
  let Sw := D.filter (Reaches w₀)
  have hSa : Sa.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
    huniq a₀ v₁ v₂ (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1
      (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
  have hSw : Sw.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
    huniq w₀ v₁ v₂ (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1
      (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
  have hsub : D ⊆ Sa ∪ Sw := by
    intro v hv
    have hcond : (μ.val v ≠ v ∧ μ'.val v = v) ∨ (μ.val v = v ∧ μ'.val v ≠ v) :=
      (Finset.mem_filter.mp hv).2
    have hreach : Reaches a₀ v ∨ Reaches w₀ v := by
      rcases hcond with ⟨hm, hu⟩ | ⟨hu, hm⟩
      · obtain ⟨x, hx, k, hbw, hall⟩ := fwdDrop_reaches hHG hH'H p col hcol hdel hμ hμ' hm hu
        rcases hx with rfl | rfl
        · exact Or.inl ⟨k, hbw, hall⟩
        · exact Or.inr ⟨k, hbw, hall⟩
      · obtain ⟨x, hx, k, hbw, hall⟩ := fwdGain_reaches hHG hH'H p col hcol hdel hμ hμ' hu hm
        rcases hx with rfl | rfl
        · exact Or.inl ⟨k, hbw, hall⟩
        · exact Or.inr ⟨k, hbw, hall⟩
    rcases hreach with ha | hw
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hw⟩)
  calc
    D.card ≤ (Sa ∪ Sw).card := Finset.card_le_card hsub
    _ ≤ Sa.card + Sw.card := Finset.card_union_le Sa Sw
    _ ≤ 1 + 1 := Nat.add_le_add hSa hSw
    _ = 2 := rfl

/-- Imbalance `δ(μ) = |UC \ V(μ)| - |UB \ V(μ)|` as an integer. -/
private def deltaInt [DecidableEq α] (UB UC : Finset α) (μ : Matching α) : ℤ :=
  ((UC.filter fun z ↦ μ.val z = z).card : ℤ) - ((UB.filter fun y ↦ μ.val y = y).card : ℤ)

open Classical in
private lemma bipartite_oneEdgeDeletion_delta_sub_le_two [DecidableEq α]
    {G H H' : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (hHG : H ≤ G) (hH'H : H' ≤ H) (p : GraphProfile G)
    (col : α → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    {a₀ w₀ : α} (hdel : ∀ u v, H.Adj u v → H'.Adj u v ∨ (u = a₀ ∧ v = w₀) ∨ (u = w₀ ∧ v = a₀))
    {μ μ' : Matching α}
    (hμ : IsKStable H (restrictProfileET hHG p).rank 1 μ)
    (hμ' : IsKStable H' (restrictProfileET (le_trans hH'H hHG) p).rank 1 μ')
    {UB UC : Finset α} (hdisj : Disjoint UB UC) :
    deltaInt UB UC μ - deltaInt UB UC μ' ≤ 2 := by
  let D := Finset.univ.filter fun v : α ↦
    (μ.val v ≠ v ∧ μ'.val v = v) ∨ (μ.val v = v ∧ μ'.val v ≠ v)
  have hD : D.card ≤ 2 :=
    bipartite_oneEdgeDeletion_diff_card_le_two hHG hH'H p col hcol hdel hμ hμ'
  let C1 := UC.filter fun z ↦ μ.val z = z
  let C2 := UC.filter fun z ↦ μ'.val z = z
  let B1 := UB.filter fun y ↦ μ.val y = y
  let B2 := UB.filter fun y ↦ μ'.val y = y
  have hC : C1.card ≤ C2.card + (C1 \ C2).card := by
    have hu := Finset.card_union_le C2 (C1 \ C2)
    have hsub : C1 ⊆ C2 ∪ (C1 \ C2) := by
      intro x hx
      by_cases hx2 : x ∈ C2
      · exact Finset.mem_union_left _ hx2
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx2⟩)
    exact le_trans (Finset.card_le_card hsub) hu
  have hB : B2.card ≤ B1.card + (B2 \ B1).card := by
    have hu := Finset.card_union_le B1 (B2 \ B1)
    have hsub : B2 ⊆ B1 ∪ (B2 \ B1) := by
      intro x hx
      by_cases hx1 : x ∈ B1
      · exact Finset.mem_union_left _ hx1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx1⟩)
    exact le_trans (Finset.card_le_card hsub) hu
  have hsubC : C1 \ C2 ⊆ D := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    have hxC : x ∈ UC := (Finset.mem_filter.mp hx1).1
    have hμx : μ.val x = x := (Finset.mem_filter.mp hx1).2
    have hμ'x : μ'.val x ≠ x := fun h ↦ hx2 (Finset.mem_filter.mpr ⟨hxC, h⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hμx, hμ'x⟩⟩
  have hsubB : B2 \ B1 ⊆ D := by
    intro x hx
    obtain ⟨hx2, hx1⟩ := Finset.mem_sdiff.mp hx
    have hxB : x ∈ UB := (Finset.mem_filter.mp hx2).1
    have hμ'x : μ'.val x = x := (Finset.mem_filter.mp hx2).2
    have hμx : μ.val x ≠ x := fun h ↦ hx1 (Finset.mem_filter.mpr ⟨hxB, h⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hμx, hμ'x⟩⟩
  have hdisjCB : Disjoint (C1 \ C2) (B2 \ B1) := by
    refine Finset.disjoint_left.mpr fun x hxC hxB ↦ ?_
    have h1 : x ∈ UC := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxC).1).1
    have h2 : x ∈ UB := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxB).1).1
    exact Finset.disjoint_left.mp hdisj h2 h1
  have hsum : (C1 \ C2).card + (B2 \ B1).card ≤ D.card := by
    rw [← Finset.card_union_of_disjoint hdisjCB]
    exact Finset.card_le_card (Finset.union_subset hsubC hsubB)
  change (C1.card : ℤ) - (B1.card : ℤ) - ((C2.card : ℤ) - (B2.card : ℤ)) ≤ 2
  omega

end BipartiteSensitivity

section EvenTripartiteGluing

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- If `H` is bipartite between `UA` and `UB ∪ UC`, contains all `UA`–`UC` edges, `μ₁` is
`1`-stable on `(H, p|_H)`, and `|UA| + |UB| + |UC|` is even, then any positive imbalance
`δ(μ₁) > 0` must be even, hence `δ(μ₁) ≥ 2`. -/
private lemma even_delta_of_pos {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (p : GraphProfile G)
    {UA UB UC : Finset α}
    (hAB : Disjoint UA UB) (hAC : Disjoint UA UC) (hBC : Disjoint UB UC)
    (heven : 2 ∣ (UA.card + UB.card + UC.card))
    (hH_bip : ∀ u v, H.Adj u v → (u ∈ UA ∧ (v ∈ UB ∨ v ∈ UC)) ∨ ((u ∈ UB ∨ u ∈ UC) ∧ v ∈ UA))
    (hH_AC : ∀ a ∈ UA, ∀ z ∈ UC, H.Adj a z)
    {μ : Matching α} (hμ : IsKStable H (restrictProfileET hHG p).rank 1 μ)
    (hpos : 0 < deltaInt UB UC μ) :
    2 ≤ deltaInt UB UC μ := by
  let Cun := UC.filter fun z ↦ μ.val z = z
  let Bun := UB.filter fun y ↦ μ.val y = y
  have hC_pos : 0 < Cun.card := by
    change 0 < (Cun.card : ℤ) - (Bun.card : ℤ) at hpos
    omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hC_pos
  have hz₀C : z₀ ∈ UC := (Finset.mem_filter.mp hz₀).1
  have hz₀_fix : μ.val z₀ = z₀ := (Finset.mem_filter.mp hz₀).2
  -- Every a ∈ UA is matched in μ (otherwise {a, z₀} 1-blocks μ on H).
  have hUA_matched : ∀ a ∈ UA, μ.val a ≠ a := by
    intro a ha hfix
    have hadj := hH_AC a ha z₀ hz₀C
    have hstep := oneStable_step hHG p hμ hadj (Or.inl hfix)
    exact hstep.1 hz₀_fix
  -- μ maps UA bijectively onto (UB ∪ UC).filter (fun w ↦ μ.val w ≠ w).
  let Wmat := (UB ∪ UC).filter fun w ↦ μ.val w ≠ w
  have hcard_eq : UA.card = Wmat.card := by
    refine Finset.card_bij (fun a _ ↦ μ.val a) ?_ ?_ ?_
    · intro a ha
      have hne := hUA_matched a ha
      have hadj : H.Adj a (μ.val a) := by
        rcases hμ.1 a with h | h
        · exact absurd h hne
        · exact h
      have hmemW : μ.val a ∈ UB ∪ UC := by
        rcases hH_bip a (μ.val a) hadj with ⟨_, h⟩ | ⟨h, _⟩
        · exact Finset.mem_union.mpr h
        · exfalso
          rcases h with hB | hC
          · exact Finset.disjoint_left.mp hAB ha hB
          · exact Finset.disjoint_left.mp hAC ha hC
      refine Finset.mem_filter.mpr ⟨hmemW, ?_⟩
      rw [μ.property]
      exact Ne.symm hne
    · intro a₁ _ a₂ _ hEq
      have := congrArg μ.val hEq
      simpa [μ.property] using this
    · intro w hw
      have hwW : w ∈ UB ∪ UC := (Finset.mem_filter.mp hw).1
      have hne : μ.val w ≠ w := (Finset.mem_filter.mp hw).2
      have hadj : H.Adj w (μ.val w) := by
        rcases hμ.1 w with h | h
        · exact absurd h hne
        · exact h
      have hmemA : μ.val w ∈ UA := by
        rcases hH_bip w (μ.val w) hadj with ⟨hA, _⟩ | ⟨_, hA⟩
        · exfalso
          rcases Finset.mem_union.mp hwW with hB | hC
          · exact Finset.disjoint_left.mp hAB hA hB
          · exact Finset.disjoint_left.mp hAC hA hC
        · exact hA
      exact ⟨μ.val w, hmemA, μ.property w⟩
  have hWun : ((UB ∪ UC).filter fun w ↦ μ.val w = w).card = Bun.card + Cun.card := by
    have hsplit : (UB ∪ UC).filter (fun w ↦ μ.val w = w) = Bun ∪ Cun := by
      ext w; simp only [Bun, Cun, Finset.mem_filter, Finset.mem_union]; tauto
    rw [hsplit, Finset.card_union_of_disjoint]
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hBC
  have hWtot : Wmat.card + ((UB ∪ UC).filter fun w ↦ μ.val w = w).card = UB.card + UC.card := by
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := UB ∪ UC) (p := fun w ↦ μ.val w ≠ w)
    have h2 : (UB ∪ UC).filter (fun w ↦ ¬ μ.val w ≠ w) = (UB ∪ UC).filter (fun w ↦ μ.val w = w) := by
      ext w; simp
    rw [h2, Finset.card_union_of_disjoint hBC] at h1
    exact h1
  rcases heven with ⟨t, ht⟩
  change 2 ≤ (Cun.card : ℤ) - (Bun.card : ℤ)
  change 0 < (Cun.card : ℤ) - (Bun.card : ℤ) at hpos
  omega

open Classical in
/-- Unified Stage 1 + Stage 2 gluing criterion: given a maximal mutual-top-`k` matching `μ₀` and
a `1`-stable matching `μ₁` on a subgraph `H ≤ G` between `UA` and `UB ∪ UC` containing all hot
edges (`p.rank w a ≤ k`), if either `δ(μ₁) = 0` (balanced) or `H = G_BC` with `δ(μ₁) ≥ 0`, then
gluing `μ₀ ∪ μ₁ ∪ μ₂` (with `μ₂` a `1`-stable matching on `G[B₂, C₂]`) yields a `k`-stable
matching on `(G, p)`. -/
private lemma stage12_gluing {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) {k : ℕ} (hk : 1 ≤ k) (p : GraphProfile G)
    {A B C : Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC_ind : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hBC_comp : ∀ y ∈ B, ∀ z ∈ C, G.Adj y z)
    (hdegB : ∀ y ∈ B, G.degree y ≤ 2 * k)
    (hdegC : ∀ z ∈ C, G.degree z ≤ 2 * k)
    {μ₀ : Matching α} (hμ₀ : IsMaxGoodMatching G p k μ₀)
    {μ₁ : Matching α} (hμ₁ : IsKStable H (restrictProfileET hHG p).rank 1 μ₁)
    (hH_bip : ∀ u v, H.Adj u v →
      (u ∈ A.filter (fun x ↦ μ₀.val x = x) ∧
        (v ∈ B.filter (fun x ↦ μ₀.val x = x) ∨ v ∈ C.filter (fun x ↦ μ₀.val x = x))) ∨
      ((u ∈ B.filter (fun x ↦ μ₀.val x = x) ∨ u ∈ C.filter (fun x ↦ μ₀.val x = x)) ∧
        v ∈ A.filter (fun x ↦ μ₀.val x = x)))
    (hH_hot : ∀ a ∈ A.filter (fun x ↦ μ₀.val x = x),
      ∀ w, (w ∈ B.filter (fun x ↦ μ₀.val x = x) ∨ w ∈ C.filter (fun x ↦ μ₀.val x = x)) →
      G.Adj a w → p.rank w a ≤ k → H.Adj a w)
    (hcase :
      deltaInt (B.filter fun x ↦ μ₀.val x = x) (C.filter fun x ↦ μ₀.val x = x) μ₁ = 0 ∨
      (0 ≤ deltaInt (B.filter fun x ↦ μ₀.val x = x) (C.filter fun x ↦ μ₀.val x = x) μ₁ ∧
        (∀ a ∈ A.filter (fun x ↦ μ₀.val x = x),
          ∀ z ∈ C.filter (fun x ↦ μ₀.val x = x), G.Adj a z → H.Adj a z) ∧
        (∀ a ∈ A.filter (fun x ↦ μ₀.val x = x),
          ∀ y ∈ B.filter (fun x ↦ μ₀.val x = x), H.Adj a y → p.rank y a ≤ k))) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  let UA := A.filter fun x ↦ μ₀.val x = x
  let UB := B.filter fun x ↦ μ₀.val x = x
  let UC := C.filter fun x ↦ μ₀.val x = x
  let B₂ := UB.filter fun y ↦ μ₁.val y = y
  let C₂ := UC.filter fun z ↦ μ₁.val z = z
  have hB₂_le_C₂ : B₂.card ≤ C₂.card := by
    rcases hcase with h0 | ⟨hge, _, _⟩
    · change (C₂.card : ℤ) - (B₂.card : ℤ) = 0 at h0; omega
    · change 0 ≤ (C₂.card : ℤ) - (B₂.card : ℤ) at hge; omega
  -- Stage 2 graph G₂ = complete bipartite between B₂ and C₂.
  let G₂ : SimpleGraph α := {
    Adj := fun u v ↦ (u ∈ B₂ ∧ v ∈ C₂) ∨ (u ∈ C₂ ∧ v ∈ B₂)
    symm := by
      intro _ _ h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    loopless := fun u h ↦ by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.disjoint_left.mp hBC (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
      · exact Finset.disjoint_left.mp hBC (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
  }
  have hG₂G : G₂ ≤ G := by
    intro u v h
    rcases h with ⟨hB, hC⟩ | ⟨hC, hB⟩
    · exact hBC_comp u (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
        v (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
    · exact (hBC_comp v (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
        u (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).symm
  have hG₂_bip : ∀ u v, G₂.Adj u v → decide (u ∈ B₂) ≠ decide (v ∈ B₂) := by
    intro u v h
    rcases h with ⟨hB, hC⟩ | ⟨hC, hB⟩
    · have hv : v ∉ B₂ := fun hvB ↦
        Finset.disjoint_left.mp hBC (Finset.mem_filter.mp (Finset.mem_filter.mp hvB).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
      simp [hB, hv]
    · have hu : u ∉ B₂ := fun huB ↦
        Finset.disjoint_left.mp hBC (Finset.mem_filter.mp (Finset.mem_filter.mp huB).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
      simp [hB, hu]
  obtain ⟨μ₂, hμ₂⟩ := graphBound_one_of_bipartite (G := G₂) (fun x ↦ decide (x ∈ B₂)) hG₂_bip
    (restrictProfileET hG₂G p)
  -- μ₁ only moves vertices in UA ∪ UB ∪ UC (hence disjoint from μ₀).
  have hdisj01 : ∀ x, μ₁.val x ≠ x → μ₀.val x = x := by
    intro x hne
    rcases hμ₁.1 x with hfix | hadj
    · exact absurd hfix hne
    · rcases hH_bip x (μ₁.val x) hadj with ⟨hA, _⟩ | ⟨hBC', _⟩
      · exact (Finset.mem_filter.mp hA).2
      · rcases hBC' with hB | hC
        · exact (Finset.mem_filter.mp hB).2
        · exact (Finset.mem_filter.mp hC).2
  let μ₀₁ := unionDisjoint μ₀ μ₁ hdisj01
  -- μ₂ only moves vertices in B₂ ∪ C₂ (hence disjoint from μ₀₁).
  have hμ₂_mem : ∀ x, μ₂.val x ≠ x → x ∈ B₂ ∨ x ∈ C₂ := by
    intro x hne
    rcases hμ₂.1 x with hfix | hadj
    · exact absurd hfix hne
    · rcases hadj with ⟨hB, _⟩ | ⟨hC, _⟩
      · exact Or.inl hB
      · exact Or.inr hC
  have hdisj012 : ∀ x, μ₂.val x ≠ x → μ₀₁.val x = x := by
    intro x hne
    have hmem := hμ₂_mem x hne
    have hx_μ₀ : μ₀.val x = x := by
      rcases hmem with hB | hC
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2
    have hx_μ₁ : μ₁.val x = x := by
      rcases hmem with hB | hC
      · exact (Finset.mem_filter.mp hB).2
      · exact (Finset.mem_filter.mp hC).2
    rw [unionDisjoint_apply_of_fixed hdisj01 hx_μ₀, hx_μ₁]
  let μ := unionDisjoint μ₀₁ μ₂ hdisj012
  -- Clean characterization of μ on the 3 stages.
  have hμ_of_μ₀_moved : ∀ x, μ₀.val x ≠ x → μ.val x = μ₀.val x := by
    intro x hx
    have h01 : μ₀₁.val x = μ₀.val x := unionDisjoint_apply_of_moved hdisj01 hx
    have h01_ne : μ₀₁.val x ≠ x := by rw [h01]; exact hx
    rw [unionDisjoint_apply_of_moved hdisj012 h01_ne, h01]
  have hμ_of_μ₁_moved : ∀ x, μ₀.val x = x → μ₁.val x ≠ x → μ.val x = μ₁.val x := by
    intro x hx₀ hx₁
    have h01 : μ₀₁.val x = μ₁.val x := unionDisjoint_apply_of_fixed hdisj01 hx₀
    have h01_ne : μ₀₁.val x ≠ x := by rw [h01]; exact hx₁
    rw [unionDisjoint_apply_of_moved hdisj012 h01_ne, h01]
  have hμ_of_μ₁_fixed : ∀ x, μ₀.val x = x → μ₁.val x = x → μ.val x = μ₂.val x := by
    intro x hx₀ hx₁
    have h01 : μ₀₁.val x = x := by rw [unionDisjoint_apply_of_fixed hdisj01 hx₀, hx₁]
    rw [unionDisjoint_apply_of_fixed hdisj012 h01]
  -- μ₂ matches every vertex of B₂ (and also every vertex of C₂ if |B₂| = |C₂|).
  have hB₂_matched : ∀ y ∈ B₂, μ₂.val y ≠ y := by
    intro y hy hfix
    let B₂m := B₂.filter fun b ↦ μ₂.val b ≠ b
    let C₂m := C₂.filter fun c ↦ μ₂.val c ≠ c
    have hcard_m : B₂m.card = C₂m.card := by
      refine Finset.card_bij (fun b _ ↦ μ₂.val b) ?_ ?_ ?_
      · intro b hb
        have hne := (Finset.mem_filter.mp hb).2
        have hbB := (Finset.mem_filter.mp hb).1
        have hadj : G₂.Adj b (μ₂.val b) := by
          rcases hμ₂.1 b with h | h
          · exact absurd h hne
          · exact h
        have hmemC : μ₂.val b ∈ C₂ := by
          rcases hadj with ⟨_, hC⟩ | ⟨hC, _⟩
          · exact hC
          · exfalso
            exact Finset.disjoint_left.mp hBC
              (Finset.mem_filter.mp (Finset.mem_filter.mp hbB).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
        refine Finset.mem_filter.mpr ⟨hmemC, ?_⟩
        rw [μ₂.property]; exact Ne.symm hne
      · intro b₁ _ b₂ _ hEq
        have := congrArg μ₂.val hEq
        simpa [μ₂.property] using this
      · intro c hc
        have hne := (Finset.mem_filter.mp hc).2
        have hcC := (Finset.mem_filter.mp hc).1
        have hadj : G₂.Adj c (μ₂.val c) := by
          rcases hμ₂.1 c with h | h
          · exact absurd h hne
          · exact h
        have hmemB : μ₂.val c ∈ B₂ := by
          rcases hadj with ⟨hB, _⟩ | ⟨_, hB⟩
          · exfalso
            exact Finset.disjoint_left.mp hBC
              (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hcC).1).1
          · exact hB
        exact ⟨μ₂.val c, Finset.mem_filter.mpr ⟨hmemB, by rw [μ₂.property]; exact Ne.symm hne⟩,
          μ₂.property c⟩
    have hB₂m_lt : B₂m.card < B₂.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq ↦ by
        have : y ∈ B₂m := hEq.symm ▸ hy
        exact (Finset.mem_filter.mp this).2 hfix⟩)
    have hC₂m_lt : C₂m.card < C₂.card := by omega
    have hC₂un_pos : 0 < (C₂ \ C₂m).card := by
      have hsub : C₂m ⊆ C₂ := Finset.filter_subset _ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hC₂un_pos
    have hzC : z ∈ C₂ := (Finset.mem_sdiff.mp hz).1
    have hz_fix : μ₂.val z = z := by
      by_contra hne
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzC, hne⟩)
    have hstep := oneStable_step hG₂G p hμ₂ (Or.inl ⟨hy, hzC⟩) (Or.inl hfix)
    exact hstep.1 hz_fix
  have hC₂_matched_of_eq : B₂.card = C₂.card → ∀ z ∈ C₂, μ₂.val z ≠ z := by
    intro hEq z hz hfix
    let B₂m := B₂.filter fun b ↦ μ₂.val b ≠ b
    let C₂m := C₂.filter fun c ↦ μ₂.val c ≠ c
    have hB₂m_eq : B₂m.card = B₂.card := by
      have h1 : B₂m = B₂ := Finset.filter_true_of_mem hB₂_matched
      rw [h1]
    have hcard_le : B₂m.card ≤ C₂m.card := by
      refine Finset.card_le_card_of_injOn (fun b ↦ μ₂.val b) ?_ ?_
      · intro b hb
        have hne := (Finset.mem_filter.mp hb).2
        have hbB := (Finset.mem_filter.mp hb).1
        have hadj : G₂.Adj b (μ₂.val b) := by
          rcases hμ₂.1 b with h | h
          · exact absurd h hne
          · exact h
        have hmemC : μ₂.val b ∈ C₂ := by
          rcases hadj with ⟨_, hC⟩ | ⟨hC, _⟩
          · exact hC
          · exfalso
            exact Finset.disjoint_left.mp hBC
              (Finset.mem_filter.mp (Finset.mem_filter.mp hbB).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
        exact Finset.mem_filter.mpr ⟨hmemC, by rw [μ₂.property]; exact Ne.symm hne⟩
      · intro b₁ _ b₂ _ hEq'
        have := congrArg μ₂.val hEq'
        simpa [μ₂.property] using this
    have hC₂m_lt : C₂m.card < C₂.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq' ↦ by
        have : z ∈ C₂m := hEq'.symm ▸ hz
        exact (Finset.mem_filter.mp this).2 hfix⟩)
    omega
  -- Acceptability of μ.
  have hacc₀₁ : IsAcceptable G μ₀₁ :=
    isAcceptable_unionDisjoint hdisj01 hμ₀.1 (fun x ↦ by
      rcases hμ₁.1 x with h | h
      · exact Or.inl h
      · exact Or.inr (hHG h))
  have hacc : IsAcceptable G μ :=
    isAcceptable_unionDisjoint hdisj012 hacc₀₁ (fun x ↦ by
      rcases hμ₂.1 x with h | h
      · exact Or.inl h
      · exact Or.inr (hG₂G h))
  -- For any x with μ₀ x = x, p.rank x (μ x) ≤ p.rank x (μ₁ x).
  have hrank_le_μ₁ : ∀ x, μ₀.val x = x → p.rank x (μ.val x) ≤ p.rank x (μ₁.val x) := by
    intro x hx₀
    by_cases hμ₁x : μ₁.val x = x
    · rw [hμ₁x, p.rank_self x]
      rcases hacc x with hfix | hadj
      · rw [hfix, p.rank_self x]
      · exact le_trans (p.rank_le x _ hadj) (Nat.le_succ _)
    · rw [hμ_of_μ₁_moved x hx₀ hμ₁x]
  -- For any a ∈ UA, μ a = μ₁ a.
  have hμ_on_UA : ∀ a ∈ UA, μ.val a = μ₁.val a := by
    intro a ha
    have ha₀ : μ₀.val a = a := (Finset.mem_filter.mp ha).2
    by_cases hμ₁a : μ₁.val a = a
    · rw [hμ_of_μ₁_fixed a ha₀ hμ₁a, hμ₁a]
      by_contra hne
      rcases hμ₂_mem a hne with hB | hC
      · exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp ha).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
      · exact Finset.disjoint_left.mp hAC (Finset.mem_filter.mp ha).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
    · exact hμ_of_μ₁_moved a ha₀ hμ₁a
  -- Every y ∈ UB is matched in μ.
  have hUB_matched : ∀ y ∈ UB, μ.val y ≠ y := by
    intro y hy
    have hy₀ : μ₀.val y = y := (Finset.mem_filter.mp hy).2
    by_cases hμ₁y : μ₁.val y = y
    · rw [hμ_of_μ₁_fixed y hy₀ hμ₁y]
      exact hB₂_matched y (Finset.mem_filter.mpr ⟨hy, hμ₁y⟩)
    · rw [hμ_of_μ₁_moved y hy₀ hμ₁y]
      exact hμ₁y
  -- If u has degree ≤ 2k and is matched in μ, gaining k forces p.rank u v ≤ k.
  have hgain_imp_le_k : ∀ u v, G.degree u ≤ 2 * k → μ.val u ≠ u →
      p.rank u v + k ≤ p.rank u (μ.val u) → p.rank u v ≤ k := by
    intro u v hdeg hne hgain
    have hadj : G.Adj u (μ.val u) := by
      rcases hacc u with h | h
      · exact absurd h hne
      · exact h
    have hle := p.rank_le u (μ.val u) hadj
    omega
  -- Check that no pair (u, v) k-blocks μ.
  refine ⟨μ, hacc, ?_⟩
  intro u v ⟨hadj, hne_m, hgu, hgv⟩
  have hu₀ : μ₀.val u = u := by
    by_contra hne
    rw [hμ_of_μ₀_moved u hne] at hgu
    have hle := hμ₀.2.1 u hne
    have hpos := p.rank_pos u v hadj
    omega
  have hv₀ : μ₀.val v = v := by
    by_contra hne
    rw [hμ_of_μ₀_moved v hne] at hgv
    have hle := hμ₀.2.1 v hne
    have hpos := p.rank_pos v u hadj.symm
    omega
  -- Symmetric helper for an edge (a, w) with a ∈ UA and w ∈ UB ∪ UC.
  have hno_AW : ∀ a w, a ∈ UA → (w ∈ UB ∨ w ∈ UC) → G.Adj a w →
      p.rank a w + k ≤ p.rank a (μ.val a) → p.rank w a + k ≤ p.rank w (μ.val w) → False := by
    intro a w ha hw hadj_aw hga hgw
    have hw₀ : μ₀.val w = w := by
      rcases hw with hB | hC
      · exact (Finset.mem_filter.mp hB).2
      · exact (Finset.mem_filter.mp hC).2
    by_cases hH : H.Adj a w
    · have ha_pref : μ₁.val a = a ∨ p.rank a w < p.rank a (μ₁.val a) := by
        right; rw [← hμ_on_UA a ha]; omega
      have hstep := oneStable_step hHG p hμ₁ hH ha_pref
      have hle := hrank_le_μ₁ w hw₀
      omega
    · have hnot_hot : ¬ (p.rank w a ≤ k) := fun hle ↦ hH (hH_hot a ha w hw hadj_aw hle)
      have hw_deg : G.degree w ≤ 2 * k := by
        rcases hw with hB | hC
        · exact hdegB w (Finset.mem_filter.mp hB).1
        · exact hdegC w (Finset.mem_filter.mp hC).1
      have hw_mat : μ.val w ≠ w := by
        rcases hw with hB | hC
        · exact hUB_matched w hB
        · rcases hcase with h0 | ⟨_, hAC_all, _⟩
          · have hEq : B₂.card = C₂.card := by
              change (C₂.card : ℤ) - (B₂.card : ℤ) = 0 at h0; omega
            by_cases hμ₁w : μ₁.val w = w
            · rw [hμ_of_μ₁_fixed w hw₀ hμ₁w]
              exact hC₂_matched_of_eq hEq w (Finset.mem_filter.mpr ⟨hC, hμ₁w⟩)
            · rw [hμ_of_μ₁_moved w hw₀ hμ₁w]
              exact hμ₁w
          · exact absurd (hAC_all a ha w hC hadj_aw) hH
      exact hnot_hot (hgain_imp_le_k w a hw_deg hw_mat hgw)
  -- Symmetric helper for an edge (y, z) with y ∈ UB and z ∈ UC.
  have hno_BC : ∀ y z, y ∈ UB → z ∈ UC → G.Adj y z →
      p.rank y z + k ≤ p.rank y (μ.val y) → p.rank z y + k ≤ p.rank z (μ.val z) → False := by
    intro y z hy hz hadj_yz hgy hgz
    have hy₀ : μ₀.val y = y := (Finset.mem_filter.mp hy).2
    have hz₀ : μ₀.val z = z := (Finset.mem_filter.mp hz).2
    have hy_le : p.rank y z ≤ k :=
      hgain_imp_le_k y z (hdegB y (Finset.mem_filter.mp hy).1) (hUB_matched y hy) hgy
    by_cases hz_mat : μ.val z ≠ z
    · have hz_le : p.rank z y ≤ k :=
        hgain_imp_le_k z y (hdegC z (Finset.mem_filter.mp hz).1) hz_mat hgz
      exact hμ₀.2.2 y z hy₀ hz₀ hadj_yz ⟨hy_le, hz_le⟩
    · push_neg at hz_mat
      have hz_μ₁ : μ₁.val z = z := by
        by_contra hne
        rw [hμ_of_μ₁_moved z hz₀ hne] at hz_mat
        exact hne hz_mat
      have hzC₂ : z ∈ C₂ := Finset.mem_filter.mpr ⟨hz, hz_μ₁⟩
      have hz_μ₂ : μ₂.val z = z := by
        rw [← hμ_of_μ₁_fixed z hz₀ hz_μ₁]; exact hz_mat
      rcases hcase with h0 | ⟨_, _, hAB_hot⟩
      · have hEq : B₂.card = C₂.card := by
          change (C₂.card : ℤ) - (B₂.card : ℤ) = 0 at h0; omega
        exact hC₂_matched_of_eq hEq z hzC₂ hz_μ₂
      · by_cases hy_μ₁ : μ₁.val y = y
        · have hyB₂ : y ∈ B₂ := Finset.mem_filter.mpr ⟨hy, hy_μ₁⟩
          have hμy : μ.val y = μ₂.val y := hμ_of_μ₁_fixed y hy₀ hy_μ₁
          have hy_pref : μ₂.val y = y ∨ p.rank y z < p.rank y (μ₂.val y) := by
            right; rw [← hμy]; omega
          have hstep := oneStable_step hG₂G p hμ₂ (Or.inl ⟨hyB₂, hzC₂⟩) hy_pref
          exact hstep.1 hz_μ₂
        · have hμy : μ.val y = μ₁.val y := hμ_of_μ₁_moved y hy₀ hy_μ₁
          have hadj_H : H.Adj y (μ₁.val y) := by
            rcases hμ₁.1 y with h | h
            · exact absurd h hy_μ₁
            · exact h
          have hmemA : μ₁.val y ∈ UA := by
            rcases hH_bip y (μ₁.val y) hadj_H with ⟨hA, _⟩ | ⟨_, hA⟩
            · exact absurd (Finset.mem_filter.mp hA).1
                (Finset.disjoint_right.mp hAB (Finset.mem_filter.mp hy).1)
            · exact hA
          have hhot : p.rank y (μ₁.val y) ≤ k := hAB_hot (μ₁.val y) hmemA y hy hadj_H.symm
          rw [hμy] at hgy
          have hpos := p.rank_pos y z hadj_yz
          omega
  -- Dispatch on parts of u and v.
  rcases hcov u with huA | huB | huC <;> rcases hcov v with hvA | hvB | hvC
  · exact hA_ind u huA v hvA hadj
  · exact hno_AW u v (Finset.mem_filter.mpr ⟨huA, hu₀⟩)
      (Or.inl (Finset.mem_filter.mpr ⟨hvB, hv₀⟩)) hadj hgu hgv
  · exact hno_AW u v (Finset.mem_filter.mpr ⟨huA, hu₀⟩)
      (Or.inr (Finset.mem_filter.mpr ⟨hvC, hv₀⟩)) hadj hgu hgv
  · exact hno_AW v u (Finset.mem_filter.mpr ⟨hvA, hv₀⟩)
      (Or.inl (Finset.mem_filter.mpr ⟨huB, hu₀⟩)) hadj.symm hgv hgu
  · exact hB_ind u huB v hvB hadj
  · exact hno_BC u v (Finset.mem_filter.mpr ⟨huB, hu₀⟩)
      (Finset.mem_filter.mpr ⟨hvC, hv₀⟩) hadj hgu hgv
  · exact hno_AW v u (Finset.mem_filter.mpr ⟨hvA, hv₀⟩)
      (Or.inr (Finset.mem_filter.mpr ⟨huC, hu₀⟩)) hadj.symm hgv hgu
  · exact hno_BC v u (Finset.mem_filter.mpr ⟨hvB, hv₀⟩)
      (Finset.mem_filter.mpr ⟨huC, hu₀⟩) hadj.symm hgv hgu
  · exact hC_ind u huC v hvC hadj

end EvenTripartiteGluing

section EvenTripartiteMain

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- Given a fixed residual partition `(UA, UB, UC)` of even total order, a profile `p`, and
`S ⊆ UA × UB` (representing extra non-hot `UA`–`UB` edges on top of `G_BC`), define the bipartite
graph `H_S` on `α` with edges: all `UA`–`UC` edges, all hot `UA`–`UB` edges (`p.rank y a ≤ k`),
and all edges in `S`. -/
private def interpGraph {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (UA UB UC : Finset α) (S : Finset (α × α))
    (hAB : Disjoint UA UB) (hAC : Disjoint UA UC) : SimpleGraph α where
  Adj u v :=
    (u ∈ UA ∧ (v ∈ UC ∨ (v ∈ UB ∧ (p.rank v u ≤ k ∨ (u, v) ∈ S)))) ∨
    (v ∈ UA ∧ (u ∈ UC ∨ (u ∈ UB ∧ (p.rank u v ≤ k ∨ (v, u) ∈ S))))
  symm := by
    intro _ _ h
    rcases h with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  loopless := by
    intro u h
    rcases h with ⟨hA, hC | ⟨hB, _⟩⟩ | ⟨hA, hC | ⟨hB, _⟩⟩
    · exact Finset.disjoint_left.mp hAC hA hC
    · exact Finset.disjoint_left.mp hAB hA hB
    · exact Finset.disjoint_left.mp hAC hA hC
    · exact Finset.disjoint_left.mp hAB hA hB

open Classical in
/-- **Discrete Intermediate Value Theorem for bipartite Gale–Shapley matchings:**
Starting from `S ⊆ UA × UB` with a `1`-stable matching `μ` of `interpGraph S` having `δ(μ) ≥ 0`,
removing edges of `S` one by one drops `δ` by at most `2` at each step while every positive `δ`
is even (`≥ 2`); hence either `interpGraph ∅ = G_BC` has a `1`-stable matching with `δ ≥ 0`, or
some `S' ⊆ S` has a `1`-stable matching with `δ = 0`. -/
private lemma exists_zero_or_base_ivt {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ)
    {UA UB UC : Finset α}
    (hAB : Disjoint UA UB) (hAC : Disjoint UA UC) (hBC : Disjoint UB UC)
    (heven : 2 ∣ (UA.card + UB.card + UC.card))
    (S : Finset (α × α))
    (hS_sub : ∀ e ∈ S, e.1 ∈ UA ∧ e.2 ∈ UB)
    (hH_le : ∀ T : Finset (α × α), (∀ e ∈ T, e.1 ∈ UA ∧ e.2 ∈ UB) →
      interpGraph p k UA UB UC T hAB hAC ≤ G)
    {μ : Matching α}
    (hμ : IsKStable (interpGraph p k UA UB UC S hAB hAC)
      (restrictProfileET (hH_le S hS_sub) p).rank 1 μ)
    (hnonneg : 0 ≤ deltaInt UB UC μ) :
    (∃ μ₀ : Matching α,
      IsKStable (interpGraph p k UA UB UC ∅ hAB hAC)
        (restrictProfileET (hH_le ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _))) p).rank 1 μ₀ ∧
      0 ≤ deltaInt UB UC μ₀) ∨
    (∃ S' : Finset (α × α), ∃ hS' : ∀ e ∈ S', e.1 ∈ UA ∧ e.2 ∈ UB, ∃ μ' : Matching α,
      IsKStable (interpGraph p k UA UB UC S' hAB hAC)
        (restrictProfileET (hH_le S' hS') p).rank 1 μ' ∧
      deltaInt UB UC μ' = 0) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S μ with
  | h n ih =>
    by_cases h0 : deltaInt UB UC μ = 0
    · exact Or.inr ⟨S, hS_sub, μ, hμ, h0⟩
    · by_cases hSe : S = ∅
      · subst hSe
        exact Or.inl ⟨μ, hμ, hnonneg⟩
      · have hpos : 0 < deltaInt UB UC μ := by omega
        have hH_bip : ∀ u v, (interpGraph p k UA UB UC S hAB hAC).Adj u v →
            (u ∈ UA ∧ (v ∈ UB ∨ v ∈ UC)) ∨ ((u ∈ UB ∨ u ∈ UC) ∧ v ∈ UA) := by
          intro u v h
          rcases h with ⟨hA, hC | ⟨hB, _⟩⟩ | ⟨hA, hC | ⟨hB, _⟩⟩
          · exact Or.inl ⟨hA, Or.inr hC⟩
          · exact Or.inl ⟨hA, Or.inl hB⟩
          · exact Or.inr ⟨Or.inr hC, hA⟩
          · exact Or.inr ⟨Or.inl hB, hA⟩
        have hH_AC : ∀ a ∈ UA, ∀ z ∈ UC, (interpGraph p k UA UB UC S hAB hAC).Adj a z :=
          fun a ha z hz ↦ Or.inl ⟨ha, Or.inl hz⟩
        have hge2 : 2 ≤ deltaInt UB UC μ :=
          even_delta_of_pos (hH_le S hS_sub) p hAB hAC hBC heven hH_bip hH_AC hμ hpos
        obtain ⟨e, heS⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
        let S₁ := S.erase e
        have hS₁_sub : ∀ x ∈ S₁, x.1 ∈ UA ∧ x.2 ∈ UB :=
          fun x hx ↦ hS_sub x (Finset.mem_of_mem_erase hx)
        have hS₁_card : S₁.card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem heS
        -- Existence of a 1-stable matching μ₁ on interpGraph S₁.
        have hbip_col : ∀ T, ∀ u v, (interpGraph p k UA UB UC T hAB hAC).Adj u v →
            decide (u ∈ UA) ≠ decide (v ∈ UA) := by
          intro T u v h
          rcases h with ⟨hA, hC | ⟨hB, _⟩⟩ | ⟨hA, hC | ⟨hB, _⟩⟩
          · have hv : v ∉ UA := Finset.disjoint_right.mp hAC hC
            simp [hA, hv]
          · have hv : v ∉ UA := Finset.disjoint_right.mp hAB hB
            simp [hA, hv]
          · have hu : u ∉ UA := Finset.disjoint_right.mp hAC hC
            simp [hA, hu]
          · have hu : u ∉ UA := Finset.disjoint_right.mp hAB hB
            simp [hA, hu]
        obtain ⟨μ₁, hμ₁⟩ := graphBound_one_of_bipartite
          (G := interpGraph p k UA UB UC S₁ hAB hAC) (fun x ↦ decide (x ∈ UA)) (hbip_col S₁)
          (restrictProfileET (hH_le S₁ hS₁_sub) p)
        have hle_graph : interpGraph p k UA UB UC S₁ hAB hAC ≤
            interpGraph p k UA UB UC S hAB hAC := by
          intro u v h
          rcases h with ⟨hA, hC | ⟨hB, hhot | hmem⟩⟩ | ⟨hA, hC | ⟨hB, hhot | hmem⟩⟩
          · exact Or.inl ⟨hA, Or.inl hC⟩
          · exact Or.inl ⟨hA, Or.inr ⟨hB, Or.inl hhot⟩⟩
          · exact Or.inl ⟨hA, Or.inr ⟨hB, Or.inr (Finset.mem_of_mem_erase hmem)⟩⟩
          · exact Or.inr ⟨hA, Or.inl hC⟩
          · exact Or.inr ⟨hA, Or.inr ⟨hB, Or.inl hhot⟩⟩
          · exact Or.inr ⟨hA, Or.inr ⟨hB, Or.inr (Finset.mem_of_mem_erase hmem)⟩⟩
        have hdel : ∀ u v, (interpGraph p k UA UB UC S hAB hAC).Adj u v →
            (interpGraph p k UA UB UC S₁ hAB hAC).Adj u v ∨
            (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1) := by
          intro u v h
          rcases h with ⟨hA, hC | ⟨hB, hhot | hmem⟩⟩ | ⟨hA, hC | ⟨hB, hhot | hmem⟩⟩
          · exact Or.inl (Or.inl ⟨hA, Or.inl hC⟩)
          · exact Or.inl (Or.inl ⟨hA, Or.inr ⟨hB, Or.inl hhot⟩⟩)
          · by_cases heq : (u, v) = e
            · rcases e with ⟨e1, e2⟩
              have ⟨h1, h2⟩ : u = e1 ∧ v = e2 := Prod.mk.inj heq
              exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inl (Or.inl ⟨hA, Or.inr ⟨hB, Or.inr (Finset.mem_erase.mpr ⟨heq, hmem⟩)⟩⟩)
          · exact Or.inl (Or.inr ⟨hA, Or.inl hC⟩)
          · exact Or.inl (Or.inr ⟨hA, Or.inr ⟨hB, Or.inl hhot⟩⟩)
          · by_cases heq : (v, u) = e
            · rcases e with ⟨e1, e2⟩
              have ⟨h1, h2⟩ : v = e1 ∧ u = e2 := Prod.mk.inj heq
              exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inl (Or.inr ⟨hA, Or.inr ⟨hB, Or.inr (Finset.mem_erase.mpr ⟨heq, hmem⟩)⟩⟩)
        have hstep_drop : deltaInt UB UC μ - deltaInt UB UC μ₁ ≤ 2 :=
          bipartite_oneEdgeDeletion_delta_sub_le_two (hH_le S hS_sub) hle_graph p
            (fun x ↦ decide (x ∈ UA)) (hbip_col S) hdel hμ hμ₁ hBC
        have hnonneg₁ : 0 ≤ deltaInt UB UC μ₁ := by omega
        exact ih S₁.card hS₁_card S₁ hS₁_sub hμ₁ hnonneg₁ rfl

open Classical in
/-- Auxiliary asymmetric core: given `δ(μ_full) ≥ 0` on `H_full`, produce a `k`-stable matching. -/
private lemma exists_kStable_of_full_nonneg {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α) (p : GraphProfile G)
    {A B C : Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC_ind : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hBC_comp : ∀ y ∈ B, ∀ z ∈ C, G.Adj y z)
    (hdegB : ∀ y ∈ B, G.degree y ≤ 2 * k)
    (hdegC : ∀ z ∈ C, G.degree z ≤ 2 * k)
    {μ₀ : Matching α} (hμ₀ : IsMaxGoodMatching G p k μ₀)
    {μ_full : Matching α}
    (hH_le_full : ∀ T : Finset (α × α),
      (∀ e ∈ T, e.1 ∈ A.filter (fun x ↦ μ₀.val x = x) ∧ e.2 ∈ B.filter (fun x ↦ μ₀.val x = x)) →
      interpGraph p k (A.filter fun x ↦ μ₀.val x = x) (B.filter fun x ↦ μ₀.val x = x)
        (C.filter fun x ↦ μ₀.val x = x) T
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAB)
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAC) ≤ G)
    (hμ_full : IsKStable
      (interpGraph p k (A.filter fun x ↦ μ₀.val x = x) (B.filter fun x ↦ μ₀.val x = x)
        (C.filter fun x ↦ μ₀.val x = x)
        ((A.filter fun x ↦ μ₀.val x = x) ×ˢ (B.filter fun x ↦ μ₀.val x = x))
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAB)
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAC))
      (restrictProfileET (hH_le_full _ (fun _ he ↦ Finset.mem_product.mp he)) p).rank 1 μ_full)
    (hnonneg : 0 ≤ deltaInt (B.filter fun x ↦ μ₀.val x = x) (C.filter fun x ↦ μ₀.val x = x) μ_full) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  let UA := A.filter fun x ↦ μ₀.val x = x
  let UB := B.filter fun x ↦ μ₀.val x = x
  let UC := C.filter fun x ↦ μ₀.val x = x
  have hUAB : Disjoint UA UB := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAB
  have hUAC : Disjoint UA UC := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAC
  have hUBC : Disjoint UB UC := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hBC
  -- Even total residual size |UA| + |UB| + |UC|.
  have hU_even : 2 ∣ (UA.card + UB.card + UC.card) := by
    let M := Finset.univ.filter fun x : α ↦ μ₀.val x ≠ x
    have hM_even : 2 ∣ M.card :=
      even_card_of_fpf_invol_et M μ₀.val
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [μ₀.property]; exact Ne.symm (Finset.mem_filter.mp hx).2⟩)
        (fun x _ ↦ μ₀.property x)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    let U := Finset.univ.filter fun x : α ↦ μ₀.val x = x
    have hU_eq : U = UA ∪ UB ∪ UC := by
      ext x
      simp only [U, UA, UB, UC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx; rcases hcov x with hA | hB | hC
        · exact Or.inl (Or.inl ⟨hA, hx⟩)
        · exact Or.inl (Or.inr ⟨hB, hx⟩)
        · exact Or.inr ⟨hC, hx⟩
      · intro h; rcases h with (⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩ <;> exact hx
    have hU_card : U.card = UA.card + UB.card + UC.card := by
      rw [hU_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hUAC, hUBC⟩),
          Finset.card_union_of_disjoint hUAB]
    have htot : M.card + U.card = Fintype.card α := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset α)) (p := fun x ↦ μ₀.val x ≠ x)
      have h2 : Finset.univ.filter (fun x : α ↦ ¬ μ₀.val x ≠ x) = U := by
        ext x; simp [U]
      rw [h2, Finset.card_univ] at h1
      exact h1
    rcases hM_even with ⟨q₁, hq₁⟩
    rcases heven with ⟨q₂, hq₂⟩
    exact ⟨q₂ - q₁, by omega⟩

  have hH_bip_gen : ∀ T : Finset (α × α), ∀ u v, (interpGraph p k UA UB UC T hUAB hUAC).Adj u v →
      (u ∈ UA ∧ (v ∈ UB ∨ v ∈ UC)) ∨ ((u ∈ UB ∨ u ∈ UC) ∧ v ∈ UA) := by
    intro T u v h
    rcases h with ⟨hA, hC | ⟨hB, _⟩⟩ | ⟨hA, hC | ⟨hB, _⟩⟩
    · exact Or.inl ⟨hA, Or.inr hC⟩
    · exact Or.inl ⟨hA, Or.inl hB⟩
    · exact Or.inr ⟨Or.inr hC, hA⟩
    · exact Or.inr ⟨Or.inl hB, hA⟩
  have hH_hot_gen : ∀ T : Finset (α × α), ∀ a ∈ UA, ∀ w, (w ∈ UB ∨ w ∈ UC) →
      G.Adj a w → p.rank w a ≤ k → (interpGraph p k UA UB UC T hUAB hUAC).Adj a w := by
    intro T a ha w hw _ hle
    rcases hw with hB | hC
    · exact Or.inl ⟨ha, Or.inr ⟨hB, Or.inl hle⟩⟩
    · exact Or.inl ⟨ha, Or.inl hC⟩
  rcases exists_zero_or_base_ivt p k hUAB hUAC hUBC hU_even
      (UA ×ˢ UB) (fun _ he ↦ Finset.mem_product.mp he) hH_le_full hμ_full hnonneg with
    ⟨μ_bc, hμ_bc, hge⟩ | ⟨S', hS', μ', hμ', h0⟩
  · refine stage12_gluing (hH_le_full ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)))
      hk p hAB hAC hBC hcov hA_ind hB_ind hC_ind hBC_comp hdegB hdegC hμ₀ hμ_bc
      (hH_bip_gen ∅) (hH_hot_gen ∅) (Or.inr ⟨hge, ?_, ?_⟩)
    · intro a ha z hz _; exact Or.inl ⟨ha, Or.inl hz⟩
    · intro a ha y hy h
      rcases h with ⟨_, hC | ⟨_, hle | hmem⟩⟩ | ⟨hyA, _⟩
      · exact absurd hC (Finset.disjoint_left.mp hUBC hy)
      · exact hle
      · exact absurd hmem (Finset.notMem_empty _)
      · exact absurd hyA (Finset.disjoint_right.mp hUAB hy)
  · exact stage12_gluing (hH_le_full S' hS') hk p hAB hAC hBC hcov hA_ind hB_ind hC_ind
      hBC_comp hdegB hdegC hμ₀ hμ' (hH_bip_gen S') (hH_hot_gen S') (Or.inl h0)

open Classical in
/-- **Theorem 41a (even-order complete tripartite bound, general graph form).**
Let `G` be an even-order complete tripartite graph on `V = A ⊔ B ⊔ C` (`A, B, C` pairwise disjoint
independent sets, complete between parts) and let `k ≥ 1` satisfy `|A| + |B| ≤ 2 * k` and
`|A| + |C| ≤ 2 * k` (with **no degree cap on part `A`**). Then `GraphBound G k`. -/
theorem graphBound_of_even_completeTripartite {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α)
    (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC_ind : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hAB_comp : ∀ a ∈ A, ∀ y ∈ B, G.Adj a y)
    (hAC_comp : ∀ a ∈ A, ∀ z ∈ C, G.Adj a z)
    (hBC_comp : ∀ y ∈ B, ∀ z ∈ C, G.Adj y z)
    (hAC_le : A.card + C.card ≤ 2 * k)
    (hAB_le : A.card + B.card ≤ 2 * k) :
    GraphBound G k := by
  -- Degree bounds on B and C.
  have hdegB : ∀ y ∈ B, G.degree y ≤ 2 * k := by
    intro y hy
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset y ⊆ A ∪ C := by
      intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset G y w).mp hw
      rcases hcov w with hA | hB | hC
      · exact Finset.mem_union_left _ hA
      · exact absurd hadj (hB_ind y hy w hB)
      · exact Finset.mem_union_right _ hC
    calc (G.neighborFinset y).card ≤ (A ∪ C).card := Finset.card_le_card hsub
      _ = A.card + C.card := Finset.card_union_of_disjoint hAC
      _ ≤ 2 * k := hAC_le
  have hdegC : ∀ z ∈ C, G.degree z ≤ 2 * k := by
    intro z hz
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset z ⊆ A ∪ B := by
      intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset G z w).mp hw
      rcases hcov w with hA | hB | hC
      · exact Finset.mem_union_left _ hA
      · exact Finset.mem_union_right _ hB
      · exact absurd hadj (hC_ind z hz w hC)
    calc (G.neighborFinset z).card ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ = A.card + B.card := Finset.card_union_of_disjoint hAB
      _ ≤ 2 * k := hAB_le
  intro p
  obtain ⟨μ₀, hμ₀⟩ := exists_max_good_matching G p k
  let UA := A.filter fun x ↦ μ₀.val x = x
  let UB := B.filter fun x ↦ μ₀.val x = x
  let UC := C.filter fun x ↦ μ₀.val x = x
  have hUAB : Disjoint UA UB := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAB
  have hUAC : Disjoint UA UC := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAC
  -- Build H_full (same graph whether we pair B-C or C-B!).
  have hH_le_BC : ∀ T : Finset (α × α), (∀ e ∈ T, e.1 ∈ UA ∧ e.2 ∈ UB) →
      interpGraph p k UA UB UC T hUAB hUAC ≤ G := by
    intro T _ u v h
    rcases h with ⟨hA, hC | ⟨hB, _⟩⟩ | ⟨hA, hC | ⟨hB, _⟩⟩
    · exact hAC_comp u (Finset.mem_filter.mp hA).1 v (Finset.mem_filter.mp hC).1
    · exact hAB_comp u (Finset.mem_filter.mp hA).1 v (Finset.mem_filter.mp hB).1
    · exact (hAC_comp v (Finset.mem_filter.mp hA).1 u (Finset.mem_filter.mp hC).1).symm
    · exact (hAB_comp v (Finset.mem_filter.mp hA).1 u (Finset.mem_filter.mp hB).1).symm
  have hH_le_CB : ∀ T : Finset (α × α), (∀ e ∈ T, e.1 ∈ UA ∧ e.2 ∈ UC) →
      interpGraph p k UA UC UB T hUAC hUAB ≤ G := by
    intro T _ u v h
    rcases h with ⟨hA, hB | ⟨hC, _⟩⟩ | ⟨hA, hB | ⟨hC, _⟩⟩
    · exact hAB_comp u (Finset.mem_filter.mp hA).1 v (Finset.mem_filter.mp hB).1
    · exact hAC_comp u (Finset.mem_filter.mp hA).1 v (Finset.mem_filter.mp hC).1
    · exact (hAB_comp v (Finset.mem_filter.mp hA).1 u (Finset.mem_filter.mp hB).1).symm
    · exact (hAC_comp v (Finset.mem_filter.mp hA).1 u (Finset.mem_filter.mp hC).1).symm
  have hfull_eq : interpGraph p k UA UB UC (UA ×ˢ UB) hUAB hUAC =
      interpGraph p k UA UC UB (UA ×ˢ UC) hUAC hUAB := by
    ext u v
    simp only [interpGraph, Finset.mem_product]
    tauto
  have hbip_full : ∀ u v, (interpGraph p k UA UB UC (UA ×ˢ UB) hUAB hUAC).Adj u v →
      decide (u ∈ UA) ≠ decide (v ∈ UA) := by
    intro u v h
    rcases h with ⟨hA, hC | ⟨hB, _⟩⟩ | ⟨hA, hC | ⟨hB, _⟩⟩
    · simp [hA, Finset.disjoint_right.mp hUAC hC]
    · simp [hA, Finset.disjoint_right.mp hUAB hB]
    · simp [hA, Finset.disjoint_right.mp hUAC hC]
    · simp [hA, Finset.disjoint_right.mp hUAB hB]
  obtain ⟨μ_full, hμ_full⟩ := graphBound_one_of_bipartite
    (G := interpGraph p k UA UB UC (UA ×ˢ UB) hUAB hUAC) (fun x ↦ decide (x ∈ UA)) hbip_full
    (restrictProfileET (hH_le_BC (UA ×ˢ UB) (fun e he ↦ Finset.mem_product.mp he)) p)
  by_cases hsign : 0 ≤ deltaInt UB UC μ_full
  · exact exists_kStable_of_full_nonneg hk heven p hAB hAC hBC hcov hA_ind hB_ind hC_ind
      hBC_comp hdegB hdegC hμ₀ hH_le_BC hμ_full hsign
  · have hsign_swap : 0 ≤ deltaInt UC UB μ_full := by
      change ¬ (0 ≤ ((UC.filter fun z ↦ μ_full.val z = z).card : ℤ) -
        ((UB.filter fun y ↦ μ_full.val y = y).card : ℤ)) at hsign
      change 0 ≤ ((UB.filter fun y ↦ μ_full.val y = y).card : ℤ) -
        ((UC.filter fun z ↦ μ_full.val z = z).card : ℤ)
      omega
    have hμ_full_swap : IsKStable (interpGraph p k UA UC UB (UA ×ˢ UC) hUAC hUAB)
        (restrictProfileET (hH_le_CB (UA ×ˢ UC) (fun e he ↦ Finset.mem_product.mp he)) p).rank
        1 μ_full := by
      have hcast : ∀ (H₁ H₂ : SimpleGraph α) [d₁ : DecidableRel H₁.Adj] [d₂ : DecidableRel H₂.Adj]
          (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G), H₁ = H₂ →
          IsKStable H₁ (restrictProfileET h₁ p).rank 1 μ_full →
          IsKStable H₂ (restrictProfileET h₂ p).rank 1 μ_full := by
        intro H₁ H₂ d₁ d₂ h₁ h₂ hEq hst
        subst hEq
        have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
        subst hd
        exact hst
      exact hcast _ _ _ _ hfull_eq hμ_full
    exact exists_kStable_of_full_nonneg hk heven p hAC hAB hBC.symm
      (fun v ↦ by rcases hcov v with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      hA_ind hC_ind hB_ind (fun z hz y hy ↦ (hBC_comp y hy z hz).symm)
      hdegC hdegB hμ₀ hH_le_CB hμ_full_swap hsign_swap

open Classical in
/-- **Theorem 41b (threshold form of the even-order complete tripartite bound).** -/
theorem graphThreshold_le_of_even_completeTripartite {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α)
    (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC_ind : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hAB_comp : ∀ a ∈ A, ∀ y ∈ B, G.Adj a y)
    (hAC_comp : ∀ a ∈ A, ∀ z ∈ C, G.Adj a z)
    (hBC_comp : ∀ y ∈ B, ∀ z ∈ C, G.Adj y z)
    (hAC_le : A.card + C.card ≤ 2 * k)
    (hAB_le : A.card + B.card ≤ 2 * k) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_even_completeTripartite hk heven A B C hAB hAC hBC hcov
    hA_ind hB_ind hC_ind hAB_comp hAC_comp hBC_comp hAC_le hAB_le)

end EvenTripartiteMain

section CompleteTripartiteCorollaries

/-- Swap the second and third parts of a complete tripartite graph (`K_{a, b, c} ≅ K_{a, c, b}`). -/
private lemma graphThreshold_completeTripartite_swap_bc (a b c : ℕ) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => c | _ => b)) := by
  let p1 : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  let p2 : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => c | _ => b
  let swap12 : Fin 3 → Fin 3 := fun i ↦ match i.val with | 0 => 0 | 1 => 2 | _ => 1
  have hswap_inv : ∀ i : Fin 3, swap12 (swap12 i) = i := by decide
  have hpeq : ∀ i : Fin 3, p1 i = p2 (swap12 i) := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ => rfl
  let e : ((i : Fin 3) × Fin (p1 i)) ≃ ((i : Fin 3) × Fin (p2 i)) := {
    toFun := fun x ↦ ⟨swap12 x.1, Fin.cast (hpeq x.1) x.2⟩
    invFun := fun y ↦ ⟨swap12 y.1, Fin.cast (by
      have := hpeq (swap12 y.1); rw [hswap_inv] at this; exact this.symm) y.2⟩
    left_inv := fun ⟨⟨i, hi⟩, j⟩ ↦ by
      match i, hi with
      | 0, _ | 1, _ | 2, _ => rfl
    right_inv := fun ⟨⟨i, hi⟩, j⟩ ↦ by
      match i, hi with
      | 0, _ | 1, _ | 2, _ => rfl
  }
  have he : ∀ u v, (completeMultipartite p1).Adj u v ↔ (completeMultipartite p2).Adj (e u) (e v) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    change i₁ ≠ i₂ ↔ swap12 i₁ ≠ swap12 i₂
    constructor
    · intro h hEq
      have := congrArg swap12 hEq
      rw [hswap_inv, hswap_inv] at this
      exact h this
    · intro h hEq; exact h (congrArg swap12 hEq)
  have he_sym : ∀ u v, (completeMultipartite p2).Adj u v ↔
      (completeMultipartite p1).Adj (e.symm u) (e.symm v) := by
    intro u v
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  apply le_antisymm
  · exact graphThreshold_le (graphThreshold_spec _).1
      (GraphBound.of_equiv e he (graphThreshold_spec _).2)
  · exact graphThreshold_le (graphThreshold_spec _).1
      (GraphBound.of_equiv e.symm he_sym (graphThreshold_spec _).2)

/-- **Theorem 41c (even-order complete tripartite upper bound).**
For all `a, b, c : ℕ` with `2 ∣ (a + b + c)` and `k ≥ 1` with `a + b ≤ 2 * k` and `a + c ≤ 2 * k`,
`graphThreshold (K_{a, b, c}) ≤ k`. -/
theorem graphThreshold_completeTripartite_le_even {a b c k : ℕ} (hk : 1 ≤ k)
    (heven : 2 ∣ (a + b + c)) (hab : a + b ≤ 2 * k) (hac : a + c ≤ 2 * k) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) ≤ k := by
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  let V := (i : Fin 3) × Fin (parts i)
  let A : Finset V := Finset.univ.filter fun v ↦ v.1 = 0
  let B : Finset V := Finset.univ.filter fun v ↦ v.1 = 1
  let C : Finset V := Finset.univ.filter fun v ↦ v.1 = 2
  have hcard_part : ∀ i₀ : Fin 3, (Finset.univ.filter fun v : V ↦ v.1 = i₀).card = parts i₀ := by
    intro i₀
    have heq : (Finset.univ.filter fun v : V ↦ v.1 = i₀) =
        Finset.univ.map ⟨fun j : Fin (parts i₀) ↦ ⟨i₀, j⟩,
          fun j₁ j₂ h ↦ by injection h⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hi; subst hi; exact ⟨j, rfl⟩
      · rintro ⟨j', h⟩; injection h with hi _; exact hi.symm
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hA_card : A.card = a := hcard_part 0
  have hB_card : B.card = b := hcard_part 1
  have hC_card : C.card = c := hcard_part 2
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    have h1 := (Finset.mem_filter.mp hvA).2
    have h2 := (Finset.mem_filter.mp hvB).2
    rw [h1] at h2; exact absurd h2 (by decide)
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun v hvA hvC ↦ by
    have h1 := (Finset.mem_filter.mp hvA).2
    have h2 := (Finset.mem_filter.mp hvC).2
    rw [h1] at h2; exact absurd h2 (by decide)
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun v hvB hvC ↦ by
    have h1 := (Finset.mem_filter.mp hvB).2
    have h2 := (Finset.mem_filter.mp hvC).2
    rw [h1] at h2; exact absurd h2 (by decide)
  have hcov : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ C := by
    rintro ⟨⟨i, hi⟩, j⟩
    match i, hi with
    | 0, _ => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    | 1, _ => exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
    | 2, _ => exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  have hV_card : Fintype.card V = a + b + c := by
    have hunion : (Finset.univ : Finset V) = A ∪ B ∪ C := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      rcases hcov v with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← Finset.card_univ, hunion,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.card_union_of_disjoint hAB, hA_card, hB_card, hC_card]
  refine graphThreshold_le_of_even_completeTripartite hk (hV_card ▸ heven) A B C hAB hAC hBC hcov
    (fun u hu v hv ↦ by
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := (Finset.mem_filter.mp hv).2
      change ¬ (u.1 ≠ v.1); rw [h1, h2]; exact not_not.mpr rfl)
    (fun u hu v hv ↦ by
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := (Finset.mem_filter.mp hv).2
      change ¬ (u.1 ≠ v.1); rw [h1, h2]; exact not_not.mpr rfl)
    (fun u hu v hv ↦ by
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := (Finset.mem_filter.mp hv).2
      change ¬ (u.1 ≠ v.1); rw [h1, h2]; exact not_not.mpr rfl)
    (fun a' ha' y hy ↦ by
      have h1 := (Finset.mem_filter.mp ha').2
      have h2 := (Finset.mem_filter.mp hy).2
      change a'.1 ≠ y.1; rw [h1, h2]; decide)
    (fun a' ha' z hz ↦ by
      have h1 := (Finset.mem_filter.mp ha').2
      have h2 := (Finset.mem_filter.mp hz).2
      change a'.1 ≠ z.1; rw [h1, h2]; decide)
    (fun y hy z hz ↦ by
      have h1 := (Finset.mem_filter.mp hy).2
      have h2 := (Finset.mem_filter.mp hz).2
      change y.1 ≠ z.1; rw [h1, h2]; decide)
    (by omega) (by omega)

/-- **Theorem 41d (even-diagonal 2-parameter improvement over Theorem 40).**
For all `r, m : ℕ` with `1 ≤ r + m`, `graphThreshold (K_{2r, 2m, 2m}) ≤ r + m` (strictly improving
Theorem 40's `r + m + 1` across the entire 2-parameter even diagonal `1 ≤ r ≤ m`, and recovering
Theorem 19's `K(K_{2m, 2m, 2m}) = 2m` at `r = m`). -/
theorem graphThreshold_completeTripartite_even_diag_le {r m : ℕ} (hrm : 1 ≤ r + m) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 * r | 1 => 2 * m | _ => 2 * m)) ≤ r + m :=
  graphThreshold_completeTripartite_le_even hrm ⟨r + 2 * m, by omega⟩ (by omega) (by omega)

/-- **Theorem 41e (exact even-diagonal threshold `K(K_{2, 2m, 2m}) = m + 1`).**
Closes the unique remaining gap of Theorem 40g for every `m ≥ 1`. -/
theorem graphThreshold_completeTripartite_two_even_eq {m : ℕ} (hm : 1 ≤ m) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 | 1 => 2 * m | _ => 2 * m)) = m + 1 := by
  apply le_antisymm
  · have h := graphThreshold_completeTripartite_even_diag_le (r := 1) (m := m) (by omega)
    simpa [Nat.add_comm] using h
  · exact graphThreshold_completeTripartite_ge_of_sum (a := 2) (b := 2 * m) (c := 2 * m) (k := m)
      hm (by omega) (by omega) (by omega) (by omega)

/-- **Theorem 41f (complete exact classification of `K(K_{2, b, c})` for all `1 ≤ b ≤ c`).**
For every `1 ≤ b ≤ c`,
`graphThreshold (K_{2, b, c}) = if b = c ∧ 2 ∣ b then b / 2 + 1 else (b + 4) / 2`. -/
theorem graphThreshold_completeTripartite_two_eq_all {b c : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 | 1 => b | _ => c)) =
      if b = c ∧ 2 ∣ b then b / 2 + 1 else (b + 4) / 2 := by
  by_cases h : b = c ∧ 2 ∣ b
  · rw [if_pos h]
    rcases h with ⟨rfl, ⟨m, hm⟩⟩
    have hm1 : 1 ≤ m := by omega
    have h2m : b = 2 * m := by omega
    subst h2m
    have heq := graphThreshold_completeTripartite_two_even_eq hm1
    have harith : 2 * m / 2 + 1 = m + 1 := by omega
    rwa [harith]
  · rw [if_neg h]
    have hcond : b % 2 = 1 ∨ b < c := by
      by_cases hlt : b < c
      · exact Or.inr hlt
      · left
        have heq : b = c := by omega
        have hnot2 : ¬ (2 ∣ b) := fun hdvd ↦ h ⟨heq, hdvd⟩
        omega
    exact graphThreshold_completeTripartite_two_eq hb hbc hcond

/-- **Theorem 41g (symmetric complete exact classification of `K(K_{2, b, c})` for all `b, c ≥ 1`).** -/
theorem graphThreshold_completeTripartite_two_eq_all_sym {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 | 1 => b | _ => c)) =
      if b = c ∧ 2 ∣ b then b / 2 + 1 else (min b c + 4) / 2 := by
  by_cases hbc : b ≤ c
  · rw [graphThreshold_completeTripartite_two_eq_all hb hbc, min_eq_left hbc]
  · rw [graphThreshold_completeTripartite_swap_bc 2 b c,
        graphThreshold_completeTripartite_two_eq_all hc (by omega),
        min_eq_right (by omega)]
    have h1 : ¬ (c = b ∧ 2 ∣ c) := fun ⟨heq, _⟩ ↦ by omega
    have h2 : ¬ (b = c ∧ 2 ∣ b) := fun ⟨heq, _⟩ ↦ by omega
    rw [if_neg h1, if_neg h2]

/-- **Theorem 41h (explicit parity-jump plateau on `K_{2, b, c}`).**
For every `m ≥ 1`, `K(K_{2, 2m - 1, 2m - 1}) = m + 1`, `K(K_{2, 2m, 2m}) = m + 1`, and
`K(K_{2, 2m, 2m + 1}) = m + 2`. -/
theorem graphThreshold_completeTripartite_two_even_jump {m : ℕ} (hm : 1 ≤ m) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 | 1 => 2 * m - 1 | _ => 2 * m - 1)) = m + 1 ∧
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 | 1 => 2 * m | _ => 2 * m)) = m + 1 ∧
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 | 1 => 2 * m | _ => 2 * m + 1)) = m + 2 := by
  refine ⟨?_, graphThreshold_completeTripartite_two_even_eq hm, ?_⟩
  · have h := graphThreshold_completeTripartite_two_eq (b := 2 * m - 1) (c := 2 * m - 1)
      (by omega) le_rfl (Or.inl (by omega))
    have harith : (2 * m - 1 + 4) / 2 = m + 1 := by omega
    rwa [harith] at h
  · have h := graphThreshold_completeTripartite_two_eq (b := 2 * m) (c := 2 * m + 1)
      (by omega) (by omega) (Or.inr (by omega))
    have harith : (2 * m + 4) / 2 = m + 2 := by omega
    rwa [harith] at h

end CompleteTripartiteCorollaries

end Roommates
