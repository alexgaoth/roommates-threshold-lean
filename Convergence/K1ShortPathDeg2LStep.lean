import Convergence.K1ShortPathDeg2LCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Safe monotone step on one-sided degree-at-most-2 bipartite graphs

Proves `exists_safe_sumR_step_of_not_noBWCycle` and `exists_safe_mono_step_of_not_noBWCycle`:
on a finite bipartite graph with one side of degree at most 2, any acceptable matching `M` with no
`μ`-locked set (for a `1`-stable target `μ`) and at least one `B-W` cycle admits a `1`-blocking
step `M -> M'` preserving the absence of `μ`-locked sets, not increasing `matchedL`, and strictly
decreasing `sumR` (and thus also `pot = (2 * nL + 1) * matchedL + sumR`).
-/

namespace Roommates.Convergence.K1ShortPath

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

section Deg2LStep

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Helper: on a `μ`-locked set `W`, the map `g w = μ.val (M'.val w)` preserves `W` and
`BSet p M' μ`, is injective, and has a minimal positive period `k ≥ 1` at any `w₀ ∈ W`. -/
theorem locked_BSet_orbit {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M' μ : Matching α} {W : Finset α}
    (hM' : IsAcceptable G M') (hstab : IsKStable G p.rank 1 μ) (hL : IsLocked G c p M' μ W)
    {w₀ : α} (hw₀ : w₀ ∈ W) (hB₀ : BSet p M' μ w₀) :
    let g : α → α := fun w => μ.val (M'.val w)
    (∀ j : ℕ, g^[j] w₀ ∈ W ∧ BSet p M' μ (g^[j] w₀) ∧ WSet p M' μ (M'.val (g^[j] w₀))) ∧
    (∃ k : ℕ, 1 ≤ k ∧ g^[k] w₀ = w₀ ∧ ∀ j : ℕ, 1 ≤ j → j < k → g^[j] w₀ ≠ w₀) := by
  intro g
  have hbij := (bijective_target_on_locked hc hM' hstab hL).1
  have hg_inj : Function.Injective g := fun x y h => M'.val.injective (μ.val.injective h)
  have hstep : ∀ w ∈ W, BSet p M' μ w →
      WSet p M' μ (M'.val w) ∧ g w ∈ W ∧ BSet p M' μ (g w) := by
    intro w hw hBw
    have hadj : G.Adj w (M'.val w) := adj_partner_of_ne hM' (hL.1 w hw).2
    have hWu : WSet p M' μ (M'.val w) := by
      have h1 := rank_lt_of_kStable_of_lt hstab hadj hBw
      rw [WSet, M'.2 w]; exact h1
    have hgw : g w ∈ W := hbij w hw
    have hgw_ne : g w ≠ M'.val w := fun h => by
      have hcu := color_partner_of_isLocked hc hM' hL hw
      have hcg := (hL.1 (g w) hgw).1
      rw [h, hcu] at hcg; exact Bool.noConfusion hcg
    have hgw_adj : G.Adj (M'.val w) (g w) := adj_partner_of_ne hstab.1 hgw_ne
    have hWu' : p.rank (M'.val w) (g w) < p.rank (M'.val w) w := by
      rw [WSet, M'.2 w] at hWu; exact hWu
    have h4 := hL.2.2.2 w hw (g w) hgw_adj hWu'
    have hBgw : BSet p M' μ (g w) := by
      rw [BSet, show μ.val (g w) = M'.val w from μ.2 (M'.val w)]
      exact h4.2
    exact ⟨hWu, hgw, hBgw⟩
  have horb : ∀ j : ℕ, g^[j] w₀ ∈ W ∧ BSet p M' μ (g^[j] w₀) ∧ WSet p M' μ (M'.val (g^[j] w₀)) := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero_apply]
      exact ⟨hw₀, hB₀, (hstep w₀ hw₀ hB₀).1⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have ⟨_, hgw, hBgw⟩ := hstep (g^[j] w₀) ih.1 ih.2.1
      exact ⟨hgw, hBgw, (hstep (g (g^[j] w₀)) hgw hBgw).1⟩
  refine ⟨horb, ?_⟩
  -- Pigeonhole on `j ↦ g^[j] w₀` (`0 ≤ j ≤ W.card`) yields a positive period, hence a minimal one.
  have hex_per : ∃ k : ℕ, 1 ≤ k ∧ g^[k] w₀ = w₀ := by
    by_contra hno
    push_neg at hno
    have hinj : Function.Injective (fun j : ℕ => g^[j] w₀) := by
      intro x y hxy
      by_contra hne
      have hlt_imp : ∀ {a b : ℕ}, a < b → g^[a] w₀ ≠ g^[b] w₀ := by
        intro a b hab heq
        have hdiff : g^[b - a] w₀ = w₀ := by
          have h1 : g^[a] (g^[b - a] w₀) = g^[a] w₀ := by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hab)]
            exact heq.symm
          exact hg_inj.iterate a h1
        exact hno (b - a) (by omega) hdiff
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt_imp h hxy
      · exact hlt_imp h hxy.symm
    have hcard : (Finset.image (fun j : ℕ => g^[j] w₀) (Finset.range (W.card + 1))).card ≤ W.card := by
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact (horb j).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
    omega
  classical
  let k := Nat.find hex_per
  have hk := Nat.find_spec hex_per
  refine ⟨k, hk.1, hk.2, ?_⟩
  intro j hj1 hjk
  exact fun heq => Nat.find_min hex_per hjk ⟨hj1, heq⟩

omit [Fintype α] in
/-- Helper: if `M ->_{a, b} M'` is an `L`-FLAT step (`c a = true`, `M.val a = a`) and `b ∉ W`
with `W` consisting of `M'`-matched `R`-vertices, then `M'` agrees with `M` on `W`. -/
theorem lFlat_agree_of_not_mem {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {M : Matching α} (hM : IsAcceptable G M)
    {a b : α} (hca : c a = true) (hMa : M.val a = a) (hadj : G.Adj a b) (hneq : M.val a ≠ b)
    {W : Finset α} (hbW : b ∉ W) (hW1 : ∀ w ∈ W, c w = false ∧ (blockingMove M (G.ne_of_adj hadj) hneq).val w ≠ w) :
    ∀ w ∈ W, (blockingMove M (G.ne_of_adj hadj) hneq).val w = M.val w := by
  intro w hw
  have hwi : w ≠ a := fun h => by
    have := (hW1 w hw).1; rw [h, hca] at this; exact Bool.noConfusion this
  have hwj : w ≠ b := fun h => hbW (h ▸ hw)
  have hwmi : w ≠ M.val a := by rwa [hMa]
  have hwmj : w ≠ M.val b := fun h => by
    have hcb : c b = false := by
      have := hc a b hadj; rw [hca] at this; cases hcb' : c b <;> simp_all
    by_cases hMb : M.val b = b
    · exact hwj (h.trans hMb)
    · have hcm : c (M.val b) = true := by
        have := hc b (M.val b) (adj_partner_of_ne hM hMb)
        rw [hcb] at this; cases hcm' : c (M.val b) <;> simp_all
      have := (hW1 w hw).1; rw [h, hcm] at this; exact Bool.noConfusion this
  exact blockingMove_apply_other M (G.ne_of_adj hadj) hneq hwi hwj hwmi hwmj

/-- If an `L`-FLAT step `(a, b)` creates a `μ`-locked set `W` when `M` has no `μ`-locked set,
then `b ∈ W`. -/
theorem mem_of_lFlat_locked {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M μ : Matching α}
    (hM : IsAcceptable G M) (hno : ∀ W, ¬ IsLocked G c p M μ W)
    {a b : α} (hca : c a = true) (hMa : M.val a = a)
    (hb : IsKBlockingPair G p.rank 1 M a b)
    {W : Finset α} (hL : IsLocked G c p (blockingMove M (G.ne_of_adj hb.1) hb.2.1) μ W) :
    b ∈ W := by
  set M' := blockingMove M (G.ne_of_adj hb.1) hb.2.1
  by_contra hnot
  have hag := lFlat_agree_of_not_mem hc hM hca hMa hb.1 hb.2.1 hnot hL.1
  apply hno W
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw; rw [← hag w hw]; exact hL.1 w hw
  · rcases hL.2.1 with ⟨w, hw, hne⟩; exact ⟨w, hw, by rw [← hag w hw]; exact hne⟩
  · intro w hw u hadj hlt
    rw [← hag w hw] at hlt
    have ⟨hmu_ne, hmuW⟩ := hL.2.2.1 w hw u hadj hlt
    have hu_eq : M'.val u = M.val u := by
      have h1 := hag (M'.val u) hmuW; rw [M'.2] at h1
      exact (M.2 (M'.val u)).symm.trans (congrArg M.val h1.symm)
    rw [← hu_eq]; exact ⟨hmu_ne, hmuW⟩
  · intro w hw w' hadj hlt
    rw [← hag w hw] at hadj hlt ⊢
    have ⟨hw'W, hlt'⟩ := hL.2.2.2 w hw w' hadj hlt
    rw [← hag w' hw'W]; exact ⟨hw'W, hlt'⟩

/-- Helper for `L`-FLAT peeling: when `M' b = μ b` inside a locked set `W`, peeling `b` yields
another matched neighbor `w ≠ b` of `a` that prefers `a` over `M w`. -/
private theorem exists_peeled_witness_of_lFlat_eq_target {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {M μ : Matching α} (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W, ¬ IsLocked G c p M μ W) {a b : α} (hca : c a = true) (hMa : M.val a = a)
    (hb : IsKBlockingPair G p.rank 1 M a b)
    {W : Finset α} (hL : IsLocked G c p (blockingMove M (G.ne_of_adj hb.1) hb.2.1) μ W)
    (hbW : b ∈ W) (hb_eq : (blockingMove M (G.ne_of_adj hb.1) hb.2.1).val b = μ.val b) :
    ∃ w : α, w ≠ b ∧ G.Adj a w ∧ M.val w ≠ w ∧ p.rank w a < p.rank w (M.val w) := by
  set M' := blockingMove M (G.ne_of_adj hb.1) hb.2.1
  have hM' : IsAcceptable G M' := blockingMove_isAcceptable hM hb.1 hb.2.1
  have hM'b : M'.val b = a := blockingMove_apply_right M (G.ne_of_adj hb.1) hb.2.1
  obtain ⟨Wrem, hsub, hb_not, hdiff, hcl4, hcl3⟩ :=
    peel_D_of_eq_target hc hdegL hM' hstab hL hbW hb_eq
  have hW1 : ∀ w ∈ Wrem, c w = false ∧ M'.val w ≠ w := fun w hw => hL.1 w (hsub hw)
  have hag := lFlat_agree_of_not_mem hc hM hca hMa hb.1 hb.2.1 hb_not hW1
  by_contra hall
  push_neg at hall
  apply hno Wrem
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw; rw [← hag w hw]; exact hW1 w hw
  · rcases hdiff with ⟨w, hw, hne⟩; exact ⟨w, hw, by rw [← hag w hw]; exact hne⟩
  · intro w hw u hadj hlt
    rw [← hag w hw] at hlt
    rcases hcl3 w hw u hadj hlt with ⟨hmu_ne, hmuW⟩ | hu_eq
    · have hu_eqM : M'.val u = M.val u := by
        have h1 := hag (M'.val u) hmuW; rw [M'.2] at h1
        exact (M.2 (M'.val u)).symm.trans (congrArg M.val h1.symm)
      rw [← hu_eqM]; exact ⟨hmu_ne, hmuW⟩
    · exfalso
      rw [hu_eq, hM'b] at hadj hlt
      have hwb : w ≠ b := fun h => hb_not (h ▸ hw)
      have hMw : M.val w ≠ w := by rw [← hag w hw]; exact (hW1 w hw).2
      have hge := hall w hwb hadj.symm hMw
      rw [hag w hw] at hlt
      omega
  · intro w hw w' hadj hlt
    rw [← hag w hw] at hadj hlt ⊢
    have ⟨hw'W, hlt'⟩ := hcl4 w hw w' hadj hlt
    rw [← hag w' hw'W]; exact ⟨hw'W, hlt'⟩

/-- Lemma 2.6(1): if an `L`-FLAT step `(a, b)` with `p.rank a b = 1` creates a `μ`-locked set `W`,
then `a` has a second neighbor `b₂ ≠ b` such that `(a, b₂)` is also an `L`-FLAT step at `M`. -/
theorem exists_bot_lFlat_of_rank_one_locked {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {M μ : Matching α}
    (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W, ¬ IsLocked G c p M μ W)
    {a b : α} (hca : c a = true) (hMa : M.val a = a) (hr1 : p.rank a b = 1)
    (hb : IsKBlockingPair G p.rank 1 M a b)
    {W : Finset α} (hL : IsLocked G c p (blockingMove M (G.ne_of_adj hb.1) hb.2.1) μ W) :
    ∃ b₂ : α, b₂ ≠ b ∧ G.Adj a b₂ ∧ M.val b₂ ≠ b₂ ∧ p.rank b₂ a < p.rank b₂ (M.val b₂) := by
  set M' := blockingMove M (G.ne_of_adj hb.1) hb.2.1
  have hM' : IsAcceptable G M' := blockingMove_isAcceptable hM hb.1 hb.2.1
  have hbW : b ∈ W := mem_of_lFlat_locked hc hM hno hca hMa hb hL
  have hM'b : M'.val b = a := blockingMove_apply_right M (G.ne_of_adj hb.1) hb.2.1
  by_cases hb_eq : M'.val b = μ.val b
  · exact exists_peeled_witness_of_lFlat_eq_target hc hdegL hM hstab hno hca hMa hb hL hbW hb_eq
  · -- Case 2.2a: `M'.val b ≠ μ.val b`, so `b₂ := μ.val a ∈ W \ {b}` cannot be in `BSet`.
    set b₂ := μ.val a
    have hb₂W : b₂ ∈ W := by
      have h1 := (bijective_target_on_locked hc hM' hstab hL).1 b hbW
      rwa [hM'b] at h1
    have hb₂_ne_b : b₂ ≠ b := by
      intro h; exact hb_eq (by rw [hM'b, ← h, μ.2])
    have hb₂_ne_a : b₂ ≠ a := fun h => by
      have := (hL.1 b₂ hb₂W).1; rw [h, hca] at this; exact Bool.noConfusion this
    have hadj_ab₂ : G.Adj a b₂ := adj_partner_of_ne hstab.1 hb₂_ne_a
    have hag_b₂ : M'.val b₂ = M.val b₂ := by
      have h1 := lFlat_agree_of_not_mem hc hM hca hMa hb.1 hb.2.1 (by simp [hb₂_ne_b.symm])
        (fun w hw => hL.1 w (by simpa using Finset.mem_singleton.mp hw ▸ hb₂W)) b₂ (Finset.mem_singleton_self b₂)
      exact h1
    have hMb₂_ne : M.val b₂ ≠ b₂ := by rw [← hag_b₂]; exact (hL.1 b₂ hb₂W).2
    have hnotB : ¬ BSet p M' μ b₂ := by
      intro hB
      obtain ⟨horb, k, hk1, hk_eq, _⟩ := locked_BSet_orbit hc hM' hstab hL hb₂W hB
      let g : α → α := fun w => μ.val (M'.val w)
      have hg_inj : Function.Injective g := fun x y h => M'.val.injective (μ.val.injective h)
      have hgb : g b = b₂ := by simp [g, hM'b, b₂]
      have hprev : g^[k - 1] b₂ = b := by
        apply hg_inj
        rw [hgb, ← Function.iterate_succ_apply' g (k - 1) b₂, show (k - 1).succ = k by omega]
        exact hk_eq
      have hWa : WSet p M' μ a := by
        have h1 := (horb (k - 1)).2.2
        rw [hprev, hM'b] at h1; exact h1
      have hM'a : M'.val a = b := blockingMove_apply_left M (G.ne_of_adj hb.1) hb.2.1
      rw [WSet, hM'a, hr1] at hWa
      have hpos := p.rank_pos a (μ.val a) hadj_ab₂
      omega
    have hne_rank : p.rank b₂ (M'.val b₂) ≠ p.rank b₂ a := by
      intro h
      have hadjM' : G.Adj b₂ (M'.val b₂) := adj_partner_of_ne hM' (hL.1 b₂ hb₂W).2
      have hEq : M'.val b₂ = a := p.rank_inj b₂ (M'.val b₂) a hadjM' hadj_ab₂.symm h
      exact hb₂_ne_b (M'.val.injective (hEq.trans hM'b.symm))
    have hlt : p.rank b₂ a < p.rank b₂ (M.val b₂) := by
      rw [← hag_b₂]
      have hμb₂ : μ.val b₂ = a := μ.2 a
      rw [BSet, hμb₂] at hnotB
      omega
    exact ⟨b₂, hb₂_ne_b, hadj_ab₂, hMb₂_ne, hlt⟩


/-- Lemma 2.6(2a): if an `L`-FLAT step `(a, b)` with `p.rank a b₁ < p.rank a b` creates a
`μ`-locked set `W`, then `b₁ ∈ W`, `M'.val b₁ = M.val b₁`, and `p.rank b₁ (M.val b₁) < p.rank b₁ a`. -/
theorem rank_top_lt_of_lFlat_rank_two_locked {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M μ : Matching α}
    (hM : IsAcceptable G M) (hno : ∀ W, ¬ IsLocked G c p M μ W)
    {a b b₁ : α} (hca : c a = true) (hMa : M.val a = a)
    (hb : IsKBlockingPair G p.rank 1 M a b)
    (hb₁_adj : G.Adj a b₁) (hb₁_lt : p.rank a b₁ < p.rank a b)
    {W : Finset α} (hL : IsLocked G c p (blockingMove M (G.ne_of_adj hb.1) hb.2.1) μ W) :
    b ∈ W ∧ b₁ ∈ W ∧ (blockingMove M (G.ne_of_adj hb.1) hb.2.1).val b₁ = M.val b₁ ∧
      p.rank b₁ (M.val b₁) < p.rank b₁ a := by
  set M' := blockingMove M (G.ne_of_adj hb.1) hb.2.1
  have hbW : b ∈ W := mem_of_lFlat_locked hc hM hno hca hMa hb hL
  have hM'b : M'.val b = a := blockingMove_apply_right M (G.ne_of_adj hb.1) hb.2.1
  have h4 := hL.2.2.2 b hbW b₁ (by rwa [hM'b]) (by rwa [hM'b])
  rw [hM'b] at h4
  have hb₁_ne_b : b₁ ≠ b := fun h => by rw [h] at hb₁_lt; exact lt_irrefl _ hb₁_lt
  have hag : M'.val b₁ = M.val b₁ :=
    lFlat_agree_of_not_mem hc hM hca hMa hb.1 hb.2.1 (by simp [hb₁_ne_b.symm])
      (fun w hw => hL.1 w (by simpa using Finset.mem_singleton.mp hw ▸ h4.1)) b₁ (Finset.mem_singleton_self b₁)
  exact ⟨hbW, h4.1, hag, by rw [← hag]; exact h4.2⟩

omit [DecidableEq α] in
/-- Helper: `bwStep` is left-injective (a vertex has at most one `bwStep`-predecessor). -/
theorem bwStep_left_injective {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {M μ : Matching α} {x₁ x₂ y : α}
    (h1 : bwStep p M μ x₁ y) (h2 : bwStep p M μ x₂ y) : x₁ = x₂ :=
  μ.val.injective (M.val.injective (h1.2.2.trans h2.2.2.symm))

/-- Lemma 2.6(2b): if `M` has no `UP` blocking pair and an `L`-FLAT step `(a, b)` with
`p.rank a b₁ < p.rank a b` creates a `μ`-locked set `W`, then `p.rank (M.val b) b = 2`
and `M.val b` cannot lie on a `B-W` cycle of `M` relative to `μ`. -/
theorem not_bwCycle_of_lFlat_rank_two_locked {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {M μ : Matching α}
    (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W, ¬ IsLocked G c p M μ W)
    (hnoUP : ∀ u w, c u = true → M.val u ≠ u → M.val w ≠ w → ¬ IsKBlockingPair G p.rank 1 M u w)
    {a b b₁ : α} (hca : c a = true) (hMa : M.val a = a) (hMb : M.val b ≠ b)
    (hb : IsKBlockingPair G p.rank 1 M a b)
    (hb₁_adj : G.Adj a b₁) (hb₁_lt : p.rank a b₁ < p.rank a b)
    {W : Finset α} (hL : IsLocked G c p (blockingMove M (G.ne_of_adj hb.1) hb.2.1) μ W) :
    p.rank (M.val b) b = 2 ∧ ¬ Relation.TransGen (bwStep p M μ) (M.val b) (M.val b) := by
  set M' := blockingMove M (G.ne_of_adj hb.1) hb.2.1
  have hM' : IsAcceptable G M' := blockingMove_isAcceptable hM hb.1 hb.2.1
  have ⟨hbW, hb₁W, hag₁, hrb₁⟩ := rank_top_lt_of_lFlat_rank_two_locked hc hM hno hca hMa hb hb₁_adj hb₁_lt hL
  have hM'b : M'.val b = a := blockingMove_apply_right M (G.ne_of_adj hb.1) hb.2.1
  have hb₁_ne_b : b₁ ≠ b := fun h => by rw [h] at hb₁_lt; exact lt_irrefl _ hb₁_lt
  have hcb : c b = false := (hL.1 b hbW).1
  -- Rule out `μ.val a = b` via Lemma 2.4 (`peel_D_of_eq_target`).
  have hμa_ne_b : μ.val a ≠ b := by
    intro hμa_eq
    have hb_eq : M'.val b = μ.val b := by rw [hM'b, ← hμa_eq, μ.2]
    rcases exists_peeled_witness_of_lFlat_eq_target hc hdegL hM hstab hno hca hMa hb hL hbW hb_eq with
      ⟨w, hwb, hadj, _, hlt⟩
    rcases adj_eq_or_eq_of_deg_le_two p (hdegL a hca) hb.1 hb₁_adj hadj hb₁_ne_b.symm with h1 | h2
    · exact hwb h1
    · rw [h2] at hlt; omega
  -- Hence `μ.val a = b₁`, so `b₁ ∈ BSet p M' μ` and we trace `g w = μ (M' w)` around `W`.
  have hμa_eq_b₁ : μ.val a = b₁ := by
    have hμaW : μ.val a ∈ W := by
      have h1 := (bijective_target_on_locked hc hM' hstab hL).1 b hbW; rwa [hM'b] at h1
    have hμa_ne : μ.val a ≠ a := fun h => by
      have := (hL.1 (μ.val a) hμaW).1; rw [h, hca] at this; exact Bool.noConfusion this
    have hor := adj_eq_or_eq_of_deg_le_two p (hdegL a hca) hb.1 hb₁_adj
      (adj_partner_of_ne hstab.1 hμa_ne) hb₁_ne_b.symm
    rcases hor with h1 | h2
    · exact False.elim (hμa_ne_b h1)
    · exact h2
  have hBb₁ : BSet p M' μ b₁ := by
    change M'.val b₁ = M.val b₁ at hag₁
    rw [BSet, show μ.val b₁ = a from (congrArg μ.val hμa_eq_b₁.symm).trans (μ.2 a), hag₁]
    exact hrb₁
  obtain ⟨horb, k, hk1, hk_eq, hk_min⟩ := locked_BSet_orbit hc hM' hstab hL hb₁W hBb₁
  let g : α → α := fun w => μ.val (M'.val w)
  have hg_inj : Function.Injective g := fun x y h => M'.val.injective (μ.val.injective h)
  have hgb : g b = b₁ := by simp [g, hM'b, hμa_eq_b₁]
  have hk_prev : g^[k - 1] b₁ = b := by
    apply hg_inj
    rw [hgb, ← Function.iterate_succ_apply' g (k - 1) b₁, show (k - 1).succ = k by omega]
    exact hk_eq
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hk_is1 : k = 1 := by omega
    rw [hk_is1] at hk_prev; exact hb₁_ne_b hk_prev
  have hne_b : ∀ j : ℕ, j < k - 1 → g^[j] b₁ ≠ b := by
    intro j hj heq
    have h1 : g^[j + 1] b₁ = b₁ := by
      rw [Function.iterate_succ_apply', heq, hgb]
    exact hk_min (j + 1) (by omega) (by omega) h1
  have hag_orb : ∀ j : ℕ, j < k - 1 → M'.val (g^[j] b₁) = M.val (g^[j] b₁) := by
    intro j hj
    exact lFlat_agree_of_not_mem hc hM hca hMa hb.1 hb.2.1 (by simp [(hne_b j hj).symm])
      (fun w hw => hL.1 w (by simpa using Finset.mem_singleton.mp hw ▸ (horb j).1))
      (g^[j] b₁) (Finset.mem_singleton_self _)
  -- Set `u₂ := M'.val (g^[k - 2] b₁) = μ.val b`.
  set w₂ := g^[k - 2] b₁
  set u₂ := M'.val w₂
  have hw₂_eqM : M'.val w₂ = M.val w₂ := hag_orb (k - 2) (by omega)
  have hμu₂ : μ.val u₂ = b := by
    change g w₂ = b
    rw [← Function.iterate_succ_apply' g (k - 2) b₁]
    rw [show (k - 2).succ = k - 1 by omega]; exact hk_prev
  have hWu₂ : WSet p M' μ u₂ := (horb (k - 2)).2.2
  have hcu₂ : c u₂ = true := color_partner_of_isLocked hc hM' hL (horb (k - 2)).1
  have hMu₂_eq : M.val u₂ = w₂ := by
    calc M.val u₂ = M.val (M.val w₂) := congrArg M.val hw₂_eqM
      _ = w₂ := M.2 w₂
  have hMu₂_ne : M.val u₂ ≠ u₂ := by
    rw [hMu₂_eq]; intro h; rw [← h] at hcu₂
    have := (hL.1 w₂ (horb (k - 2)).1).1; rw [hcu₂] at this; exact Bool.noConfusion this
  have hrb_u₂ : p.rank u₂ b < p.rank u₂ (M.val u₂) := by
    rw [WSet, hμu₂, M'.2] at hWu₂; rwa [hMu₂_eq]
  have hadj_u₂b : G.Adj u₂ b := by
    have hne : b ≠ u₂ := fun h => by rw [h, hcu₂] at hcb; exact Bool.noConfusion hcb
    rw [← hμu₂]; exact adj_partner_of_ne hstab.1 (by rwa [hμu₂])
  -- Since `M` has no `UP` move, `(u₂, b)` cannot `1`-block `M`, so `p.rank b (M.val b) < p.rank b u₂`.
  have hMb_lt_u₂ : p.rank b (M.val b) < p.rank b u₂ := by
    have hnot : ¬ IsKBlockingPair G p.rank 1 M u₂ b := hnoUP u₂ b hcu₂ hMu₂_ne hMb
    have hneq : M.val u₂ ≠ b := by rw [hMu₂_eq]; exact hne_b (k - 2) (by omega)
    have hle : p.rank b (M.val b) ≤ p.rank b u₂ := by
      by_contra hgt; push_neg at hgt
      exact hnot ⟨hadj_u₂b, hneq, by omega, by omega⟩
    have hne_r : p.rank b (M.val b) ≠ p.rank b u₂ := by
      intro heq
      have h1 : M.val b = u₂ := p.rank_inj b (M.val b) u₂ (adj_partner_of_ne hM hMb) hadj_u₂b.symm heq
      exact hneq (by rw [← h1, M.2])
    omega
  -- By `1`-stability of `μ` on `{b, M.val b}` (`μ b = u₂`), `M.val b` prefers `μ (M b)` over `b`.
  set u_old := M.val b
  have huold_adj : G.Adj u_old b := (adj_partner_of_ne hM hMb).symm
  have huold_c : c u_old = true := by
    have hne := hc u_old b huold_adj
    rw [hcb] at hne; cases hc' : c u_old <;> simp_all
  have hμb_eq : μ.val b = u₂ := by rw [← hμu₂, μ.2]
  have huold_W : p.rank u_old (μ.val u_old) < p.rank u_old b :=
    rank_lt_of_kStable_of_lt hstab huold_adj.symm (by rwa [hμb_eq])
  have huold_μ_adj : G.Adj u_old (μ.val u_old) := by
    have hne : μ.val u_old ≠ u_old := fun h => by
      rw [h] at huold_W; have := p.rank_lt_self huold_adj; omega
    exact adj_partner_of_ne hstab.1 hne
  have hr2 : p.rank u_old b = 2 :=
    (rank_eq_one_two_of_lt p (hdegL u_old huold_c) huold_μ_adj huold_adj huold_W).2
  refine ⟨hr2, ?_⟩
  -- Now rule out `TransGen (bwStep p M μ) u_old u_old` by tracing backwards along the orbit in `M`.
  intro hcyc
  -- Note that `u₂` is the unique `bwStep p M μ`-predecessor of `u_old`, so `u₂` is on the cycle.
  have hbw_u₂ : bwStep p M μ u₂ u_old := by
    refine ⟨?_, ?_, ?_⟩
    · rw [WSet, hμu₂]; exact hrb_u₂
    · rw [BSet, hμu₂, hμb_eq]; exact hMb_lt_u₂
    · rw [hμu₂]
  have hcyc_u₂ : Relation.TransGen (bwStep p M μ) u₂ u₂ := by
    cases hcyc with
    | single h1 =>
      have hEq : u_old = u₂ := bwStep_left_injective h1 hbw_u₂
      rw [← hEq]; exact Relation.TransGen.single h1
    | tail hx_t hx_s =>
      rename_i x
      have hEq : x = u₂ := bwStep_left_injective hx_s hbw_u₂
      subst hEq; exact Relation.TransGen.head hbw_u₂ hx_t
  -- Show `bwStep p M μ (M' (g^[j] b₁)) (M' (g^[j+1] b₁))` for all `j < k - 2`.
  have hbw_orb : ∀ j : ℕ, j < k - 2 →
      bwStep p M μ (M'.val (g^[j] b₁)) (M'.val (g^[j + 1] b₁)) := by
    intro j hj
    have hj1 : j < k - 1 := by omega
    have hj2 : j + 1 < k - 1 := by omega
    have hMj : M.val (M'.val (g^[j] b₁)) = g^[j] b₁ := by
      rw [hag_orb j hj1, M.2]
    have hμj : μ.val (M'.val (g^[j] b₁)) = g^[j + 1] b₁ := by
      rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · have hW := (horb j).2.2
      rw [WSet, M'.2] at hW; rw [WSet, hMj]; exact hW
    · have hB := (horb (j + 1)).2.1
      rw [hμj]; rw [BSet] at hB ⊢; rwa [← hag_orb (j + 1) hj2]
    · rw [hμj, ← hag_orb (j + 1) hj2]
  -- By backward induction from `j = k - 2` down to `j = 0`, `M'.val (g^[j] b₁)` lies on `hcyc`.
  have hpred_cyc : ∀ {x y : α}, bwStep p M μ x y → Relation.TransGen (bwStep p M μ) y y →
      Relation.TransGen (bwStep p M μ) x x := by
    intro x y hxy hyy
    cases hyy with
    | single h1 =>
      have hEq : y = x := bwStep_left_injective h1 hxy
      rw [← hEq]; exact Relation.TransGen.single h1
    | tail hzt hzs =>
      rename_i z
      have hEq : z = x := bwStep_left_injective hzs hxy
      subst hEq; exact Relation.TransGen.head hxy hzt
  have hall_cyc : ∀ d : ℕ, d ≤ k - 2 →
      Relation.TransGen (bwStep p M μ) (M'.val (g^[k - 2 - d] b₁)) (M'.val (g^[k - 2 - d] b₁)) := by
    intro d
    induction d with
    | zero => intro _; simpa using hcyc_u₂
    | succ d ih =>
      intro hd
      have hstep := hbw_orb (k - 2 - (d + 1)) (by omega)
      have hidx : k - 2 - (d + 1) + 1 = k - 2 - d := by omega
      rw [hidx] at hstep
      exact hpred_cyc hstep (ih (by omega))
  have hcyc_u₁ : Relation.TransGen (bwStep p M μ) (M'.val b₁) (M'.val b₁) := by
    have h := hall_cyc (k - 2) (le_refl _)
    simpa [Nat.sub_self] using h
  -- The predecessor of `M'.val b₁` must be `a` (`M (μ a) = M b₁ = M' b₁`),
  -- and then `a` must have a predecessor `y` (`M (μ y) = a = M a` -> `μ y = a` -> `y = b₁`),
  -- contradicting `y ∈ WSet` and `b₁ ∈ BSet`.
  have hpre_u₁ : ∃ x, bwStep p M μ x (M'.val b₁) ∧ Relation.TransGen (bwStep p M μ) x x := by
    cases hcyc_u₁ with
    | single h1 => exact ⟨M'.val b₁, h1, Relation.TransGen.single h1⟩
    | tail hxt hxs => rename_i x; exact ⟨x, hxs, Relation.TransGen.head hxs hxt⟩
  rcases hpre_u₁ with ⟨x, hxs, hxc⟩
  have hxa : x = a := by
    have h1 : M.val (μ.val x) = M.val b₁ := hxs.2.2.trans hag₁
    have h2 : μ.val x = b₁ := M.val.injective h1
    exact μ.val.injective (h2.trans hμa_eq_b₁.symm)
  rw [hxa] at hxc
  have hpre_a : ∃ y, bwStep p M μ y a := by
    cases hxc with
    | single h1 => exact ⟨a, h1⟩
    | @tail y _ _ hys => exact ⟨y, hys⟩
  rcases hpre_a with ⟨y, hys⟩
  have hy_eq : y = b₁ := by
    have h1 : M.val (μ.val y) = M.val a := hys.2.2.trans hMa.symm
    have h2 : μ.val y = a := M.val.injective h1
    exact μ.val.injective (h2.trans (by rw [← hμa_eq_b₁, μ.2]))
  have hWy : WSet p M μ b₁ := hy_eq ▸ hys.1
  rw [WSet, show μ.val b₁ = a from (congrArg μ.val hμa_eq_b₁.symm).trans (μ.2 a)] at hWy
  omega

omit [DecidableEq α] in
/-- Helper: `bwStep` preserves color `c` on a bipartite graph. -/
theorem bwStep_color_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M μ : Matching α}
    (hM : IsAcceptable G M) (hμ : IsAcceptable G μ)
    {x y : α} (h : bwStep p M μ x y) : c y = c x := by
  have hx_ne : μ.val x ≠ x := by
    intro heq
    have hW := h.1; rw [WSet, heq] at hW
    have := rank_le_self_of_acc p hM x; omega
  have h1 : c (μ.val x) ≠ c x := (hc x (μ.val x) (adj_partner_of_ne hμ hx_ne)).symm
  have hμx_ne : M.val (μ.val x) ≠ μ.val x := by
    intro heq
    have hB := h.2.1; rw [BSet, heq] at hB
    have := rank_le_self_of_acc p hμ (μ.val x); omega
  have h2 : c (M.val (μ.val x)) ≠ c (μ.val x) :=
    (hc (μ.val x) (M.val (μ.val x)) (adj_partner_of_ne hM hμx_ne)).symm
  rw [← h.2.2]
  cases hx : c x <;> cases hμx : c (μ.val x) <;> cases hy : c (M.val (μ.val x)) <;> simp_all

/-- Existence of an `L`-FLAT entry `(a, b)` into `W_reach(M, C)` when `M` has no `μ`-locked set,
no `UP` move, and a `B-W` cycle (`¬ NoBWCycle p M μ`). Either `p.rank (M.val b) b = 1` or
`M.val b` lies on a `B-W` cycle of `M` relative to `μ`. -/
theorem exists_lFlat_entry_of_not_noBWCycle {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {M μ : Matching α} (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W, ¬ IsLocked G c p M μ W)
    (hnoUP : ∀ u w, c u = true → M.val u ≠ u → M.val w ≠ w → ¬ IsKBlockingPair G p.rank 1 M u w)
    (hcyc_ex : ¬ NoBWCycle p M μ) :
    ∃ a b : α, c a = true ∧ M.val a = a ∧ M.val b ≠ b ∧
      IsKBlockingPair G p.rank 1 M a b ∧
      (p.rank (M.val b) b = 1 ∨ Relation.TransGen (bwStep p M μ) (M.val b) (M.val b)) := by
  unfold NoBWCycle at hcyc_ex
  push_neg at hcyc_ex
  rcases hcyc_ex with ⟨v₀, hv₀⟩
  have hbw_det : ∀ {x y₁ y₂ : α}, bwStep p M μ x y₁ → bwStep p M μ x y₂ → y₁ = y₂ :=
    fun h1 h2 => h1.2.2.symm.trans h2.2.2
  have hhead : ∀ {x y : α}, Relation.TransGen (bwStep p M μ) x y →
      bwStep p M μ x y ∨ ∃ z, bwStep p M μ x z ∧ Relation.TransGen (bwStep p M μ) z y := by
    intro x y h
    induction h with
    | single h1 => exact Or.inl h1
    | tail _ hstep ih =>
      rcases ih with h1 | ⟨z, h1, h2⟩
      · exact Or.inr ⟨_, h1, Relation.TransGen.single hstep⟩
      · exact Or.inr ⟨z, h1, Relation.TransGen.tail h2 hstep⟩
  have hcyc_step : ∀ {y z : α}, Relation.TransGen (bwStep p M μ) y y → bwStep p M μ y z →
      Relation.TransGen (bwStep p M μ) z z := by
    intro y z hyy hyz
    rcases hhead hyy with h1 | ⟨z', hyz', htail⟩
    · have hEq : y = z := hbw_det h1 hyz
      rw [← hEq]; exact Relation.TransGen.single h1
    · have hEq : z' = z := hbw_det hyz' hyz
      subst hEq; exact Relation.TransGen.tail htail hyz
  have hreach_props : ∀ x, Relation.ReflTransGen (bwStep p M μ) v₀ x →
      Relation.TransGen (bwStep p M μ) x x ∧ c x = c v₀ ∧ WSet p M μ x ∧
      BSet p M μ (μ.val x) ∧ M.val x ≠ x ∧ μ.val x ≠ x := by
    intro x hrt
    have hcyc_x : Relation.TransGen (bwStep p M μ) x x := by
      induction hrt with
      | refl => exact hv₀
      | tail _ hstep ih => exact hcyc_step ih hstep
    have hcol_x : c x = c v₀ := by
      clear hcyc_x
      induction hrt with
      | refl => rfl
      | tail _ hstep ih => exact (bwStep_color_eq hc hM hstab.1 hstep).trans ih
    have hfirst : ∃ z, bwStep p M μ x z := by
      rcases hhead hcyc_x with h1 | ⟨z, h1, _⟩
      · exact ⟨x, h1⟩
      · exact ⟨z, h1⟩
    rcases hfirst with ⟨_, hbw_out⟩
    have hlast : ∃ z, bwStep p M μ z x := by
      cases hcyc_x with
      | single h1 => exact ⟨x, h1⟩
      | @tail z _ _ h1 => exact ⟨z, h1⟩
    rcases hlast with ⟨z, hbw_in⟩
    have hμx_ne : μ.val x ≠ x := by
      intro h; have hW := hbw_out.1; rw [WSet, h] at hW
      have := rank_le_self_of_acc p hM x; omega
    have hMx_ne : M.val x ≠ x := by
      intro h
      have hB := hbw_in.2.1
      have h1 : μ.val z = x := (M.2 (μ.val z)).symm.trans ((congrArg M.val hbw_in.2.2).trans h)
      have h2 : M.val (μ.val z) = μ.val z := hbw_in.2.2.trans h1.symm
      rw [BSet, h2] at hB; have := rank_le_self_of_acc p hstab.1 (μ.val z); omega
    exact ⟨hcyc_x, hcol_x, hbw_out.1, hbw_out.2.1, hMx_ne, hμx_ne⟩
  -- Build the cycle's `R`-set `CR`, its properties, and the backward closure `W0`.
  classical
  let CR : Finset α :=
    if c v₀ = false then Finset.univ.filter (fun w => Relation.ReflTransGen (bwStep p M μ) v₀ w)
    else Finset.univ.filter (fun w => Relation.ReflTransGen (bwStep p M μ) v₀ (M.val w))
  have hCR_props :
      (∃ w ∈ CR, M.val w ≠ μ.val w) ∧
      (∀ w ∈ CR, c w = false ∧ M.val w ≠ w ∧
        (p.rank (M.val w) w = 1 ∨ Relation.TransGen (bwStep p M μ) (M.val w) (M.val w)) ∧
        (∀ w', G.Adj (M.val w) w' → p.rank (M.val w) w' < p.rank (M.val w) w →
            w' ∈ CR ∧ p.rank w' (M.val w') < p.rank w' (M.val w))) := by
    by_cases hcv : c v₀ = false
    · -- `L`-better cycle: `CR = {w | ReflTransGen v₀ w}`, every `M w` has rank 1 to `w`.
      have hmem : ∀ w, w ∈ CR ↔ Relation.ReflTransGen (bwStep p M μ) v₀ w := by
        intro w; simp [CR, hcv]
      refine ⟨⟨v₀, (hmem v₀).mpr Relation.ReflTransGen.refl, ?_⟩, ?_⟩
      · have hW := (hreach_props v₀ Relation.ReflTransGen.refl).2.2.1
        intro h; rw [WSet, h] at hW; exact lt_irrefl _ hW
      · intro w hw
        have hrt := (hmem w).mp hw
        have ⟨hcyc_w, hcw, hWw, _, hMw_ne, _⟩ := hreach_props w hrt
        have hcw' : c w = false := hcw.trans hcv
        -- Since `w` is target of `bwStep z w`, `M w = μ z ∈ BSet`, so `p.rank (M w) w = 1`.
        have hlast : ∃ z, bwStep p M μ z w := by
          cases hcyc_w with
          | single h1 => exact ⟨w, h1⟩
          | @tail z _ _ h1 => exact ⟨z, h1⟩
        rcases hlast with ⟨z, hz⟩
        have hMw_eq : M.val w = μ.val z := (congrArg M.val hz.2.2.symm).trans (M.2 (μ.val z))
        have hBu : BSet p M μ (M.val w) := hMw_eq.symm ▸ hz.2.1
        have hu_c : c (M.val w) = true := by
          have hneq := hc w (M.val w) (adj_partner_of_ne hM hMw_ne)
          cases hc' : c (M.val w)
          · exact absurd (hcw'.trans hc'.symm) hneq
          · rfl
        have hu_adj1 : G.Adj (M.val w) w := (adj_partner_of_ne hM hMw_ne).symm
        have hr1 : p.rank (M.val w) w = 1 := by
          rw [BSet, M.2 w] at hBu
          have hμ_ne : μ.val (M.val w) ≠ M.val w := by
            intro h; rw [hMw_eq, μ.2] at h
            have hzW := hz.1; rw [WSet, ← h] at hzW
            have := rank_le_self_of_acc p hM z; omega
          have hu_adj2 : G.Adj (M.val w) (μ.val (M.val w)) := adj_partner_of_ne hstab.1 hμ_ne
          exact (rank_eq_one_two_of_lt p (hdegL (M.val w) hu_c) hu_adj1 hu_adj2 hBu).1
        refine ⟨hcw', hMw_ne, Or.inl hr1, ?_⟩
        intro w' hadj' hlt'
        have := p.rank_pos (M.val w) w' hadj'
        omega
    · have hcv_t : c v₀ = true := by
        cases hc' : c v₀
        · exact absurd hc' hcv
        · rfl
      have hmem : ∀ w, w ∈ CR ↔ Relation.ReflTransGen (bwStep p M μ) v₀ (M.val w) := by
        intro w; simp [CR, hcv]
      refine ⟨⟨M.val v₀, (hmem (M.val v₀)).mpr (by rw [M.2]), ?_⟩, ?_⟩
      · have hW := (hreach_props v₀ Relation.ReflTransGen.refl).2.2.1
        intro h
        rw [M.2] at h
        have h1 : μ.val v₀ = M.val v₀ := (congrArg μ.val h).trans (μ.2 (M.val v₀))
        rw [WSet, h1] at hW; exact lt_irrefl _ hW
      · intro w hw
        have hrt := (hmem w).mp hw
        have ⟨hcyc_u, hcu, hWu, hBμu, hMu_ne, hμu_ne⟩ := hreach_props (M.val w) hrt
        have hcu_t : c (M.val w) = true := hcu.trans hcv_t
        have hMw_ne : M.val w ≠ w := fun h => hMu_ne (by rw [h]; exact h)
        have hcw : c w = false := by
          have hneq := hc (M.val w) w (adj_partner_of_ne hM hMw_ne).symm
          cases hc' : c w
          · rfl
          · exact absurd (hcu_t.trans hc'.symm) hneq
        refine ⟨hcw, hMw_ne, Or.inr hcyc_u, ?_⟩
        intro w' hadj' hlt'
        set u := M.val w
        have hu_adj1 : G.Adj u w := (adj_partner_of_ne hM hMw_ne).symm
        have hu_adj2 : G.Adj u (μ.val u) := adj_partner_of_ne hstab.1 hμu_ne
        have hne_wμ : w ≠ μ.val u := by
          intro h; rw [WSet, M.2 w, ← h] at hWu; exact lt_irrefl _ hWu
        have hor := adj_eq_or_eq_of_deg_le_two p (hdegL u hcu_t) hu_adj1 hu_adj2 hadj' hne_wμ
        have hw'_eq : w' = μ.val u := by
          rcases hor with h1 | h2
          · rw [h1] at hlt'; exact False.elim (lt_irrefl _ hlt')
          · exact h2
        rw [hw'_eq]
        have hbw_u : bwStep p M μ u (M.val (μ.val u)) := ⟨hWu, hBμu, rfl⟩
        have hmem' : μ.val u ∈ CR := (hmem (μ.val u)).mpr (Relation.ReflTransGen.tail hrt hbw_u)
        have hlt_B : p.rank (μ.val u) (M.val (μ.val u)) < p.rank (μ.val u) u := by
          rw [BSet, μ.2 u] at hBμu; exact hBμu
        exact ⟨hmem', hlt_B⟩
  -- Define `wStep` and `W0 = W_reach(M, CR)`.
  let wStep : α → α → Prop := fun w₁ w₂ =>
    c w₁ = false ∧ M.val w₁ ≠ w₁ ∧ c w₂ = false ∧ M.val w₂ ≠ w₂ ∧
    G.Adj w₁ (M.val w₂) ∧ p.rank w₁ (M.val w₂) < p.rank w₁ (M.val w₁) ∧
    p.rank (M.val w₂) w₂ = 1
  let W0 : Finset α := Finset.univ.filter (fun w => ∃ wc ∈ CR, Relation.ReflTransGen wStep wc w)
  have hCR_sub : CR ⊆ W0 := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, w, hw, Relation.ReflTransGen.refl⟩
  have hW0_props : ∀ w ∈ W0, c w = false ∧ M.val w ≠ w ∧
      (p.rank (M.val w) w = 1 ∨ Relation.TransGen (bwStep p M μ) (M.val w) (M.val w)) ∧
      (∀ w', G.Adj (M.val w) w' → p.rank (M.val w) w' < p.rank (M.val w) w →
          w' ∈ W0 ∧ p.rank w' (M.val w') < p.rank w' (M.val w)) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨wc, hwc, hrt⟩
    cases hrt with
    | refl =>
      have ⟨h1, h2, h3, h4⟩ := hCR_props.2 w hwc
      exact ⟨h1, h2, h3, fun w' hadj hlt =>
        let ⟨hw'CR, hlt'⟩ := h4 w' hadj hlt
        ⟨hCR_sub hw'CR, hlt'⟩⟩
    | tail _ hws =>
      refine ⟨hws.2.2.1, hws.2.2.2.1, Or.inl hws.2.2.2.2.2.2, ?_⟩
      intro w' hadj' hlt'
      have := p.rank_pos (M.val w) w' hadj'
      omega
  -- Since `¬ IsLocked M μ W0`, Clause 3 must fail at some `b ∈ W0` and `a`.
  have hcl3_fail : ∃ b ∈ W0, ∃ a : α, G.Adj b a ∧ p.rank b a < p.rank b (M.val b) ∧
      ¬ (M.val a ≠ a ∧ M.val a ∈ W0) := by
    by_contra hall; push_neg at hall
    apply hno W0
    refine ⟨fun w hw => ⟨(hW0_props w hw).1, (hW0_props w hw).2.1⟩, ?_, hall,
      fun w hw => (hW0_props w hw).2.2.2⟩
    rcases hCR_props.1 with ⟨w, hw, hne⟩
    exact ⟨w, hCR_sub hw, hne⟩
  rcases hcl3_fail with ⟨b, hbW0, a, hadj_ba, hrb_a, ha_not⟩
  have ⟨hcb, hMb_ne, hb_rank_or_cyc, _⟩ := hW0_props b hbW0
  have hca : c a = true := by
    have hneq := hc b a hadj_ba
    cases hc' : c a
    · exact absurd (hcb.trans hc'.symm) hneq
    · rfl
  have hMa : M.val a = a := by
    by_contra hMa_ne
    have hMa_adj : G.Adj a (M.val a) := adj_partner_of_ne hM hMa_ne
    have hMa_ne_b : M.val a ≠ b := by
      intro h; have : M.val b = a := by rw [← h, M.2]
      rw [this] at hrb_a; exact lt_irrefl _ hrb_a
    have hMa_c : c (M.val a) = false := by
      have hneq := hc a (M.val a) hMa_adj
      cases hc' : c (M.val a)
      · rfl
      · exact absurd (hca.trans hc'.symm) hneq
    have h12 : p.rank a (M.val a) = 1 ∨ p.rank a b < p.rank a (M.val a) := by
      have hr1 := p.rank_pos a b hadj_ba.symm
      have hr1' := p.rank_pos a (M.val a) hMa_adj
      have hr2 := le_trans (p.rank_le a (M.val a) hMa_adj) (hdegL a hca)
      have hr2' := le_trans (p.rank_le a b hadj_ba.symm) (hdegL a hca)
      have hrne : p.rank a b ≠ p.rank a (M.val a) :=
        fun h => hMa_ne_b (p.rank_inj a b (M.val a) hadj_ba.symm hMa_adj h).symm
      omega
    rcases h12 with hr1 | hlt
    · have hws : wStep b (M.val a) := by
        refine ⟨hcb, hMb_ne, hMa_c, ?_, ?_, ?_, ?_⟩
        · rw [M.2]; exact Ne.symm hMa_ne
        · rw [M.2]; exact hadj_ba
        · rw [M.2]; exact hrb_a
        · rw [M.2]; exact hr1
      rcases (Finset.mem_filter.mp hbW0).2 with ⟨wc, hwc, hrt⟩
      exact ha_not ⟨hMa_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, wc, hwc, Relation.ReflTransGen.tail hrt hws⟩⟩
    · -- `(a, b)` is an `UP` blocking pair, contradicting `hnoUP`.
      exact hnoUP a b hca hMa_ne hMb_ne ⟨hadj_ba.symm, hMa_ne_b, by omega, by omega⟩
  have hb_pair : IsKBlockingPair G p.rank 1 M a b := by
    refine ⟨hadj_ba.symm, by rw [hMa]; exact (G.ne_of_adj hadj_ba).symm, ?_, by omega⟩
    rw [hMa]; have := p.rank_lt_self hadj_ba.symm; omega
  exact ⟨a, b, hca, hMa, hMb_ne, hb_pair, hb_rank_or_cyc⟩

/-- Number of `L`-side vertices (`c u = true`). -/
def nL (c : α → Bool) : ℕ :=
  (Finset.univ.filter (fun u => c u = true)).card

/-- Number of matched `L`-side vertices in `M`. -/
def matchedL (c : α → Bool) (M : Matching α) : ℕ :=
  (Finset.univ.filter (fun u => c u = true ∧ M.val u ≠ u)).card

/-- Sum of `rank_w(M(w)) - 1` over matched `R`-side vertices `w`. -/
def sumR {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (c : α → Bool)
    (M : Matching α) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w => c w = false ∧ M.val w ≠ w), (p.rank w (M.val w) - 1)

/-- Strict potential for the degree-at-most-2 one-sided bipartite dynamics. -/
def pot {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (c : α → Bool)
    (M : Matching α) : ℕ :=
  (2 * nL c + 1) * matchedL c M + sumR p c M

/-- `matchedL c M ≤ nL c`. -/
theorem matchedL_le_nL (c : α → Bool) (M : Matching α) : matchedL c M ≤ nL c :=
  Finset.card_le_card (fun _ hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.1)

/-- For any acceptable matching `M` on a bipartite graph with `deg(L) ≤ 2`, `sumR p c M ≤ 2 * nL c`. -/
theorem sumR_le_two_mul_nL {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    (p : GraphProfile G) {M : Matching α} (hM : IsAcceptable G M) :
    sumR p c M ≤ 2 * nL c := by
  let Lset : Finset α := Finset.univ.filter (fun u => c u = true)
  let Rset : Finset α := Finset.univ.filter (fun w => c w = false)
  let Rmat : Finset α := Finset.univ.filter (fun w => c w = false ∧ M.val w ≠ w)
  have h1 : sumR p c M ≤ ∑ w ∈ Rmat, G.degree w := by
    apply Finset.sum_le_sum
    intro w hw
    have hMw_ne : M.val w ≠ w := (Finset.mem_filter.mp hw).2.2
    have hle := p.rank_le w (M.val w) (adj_partner_of_ne hM hMw_ne)
    omega
  have h2 : ∑ w ∈ Rmat, G.degree w ≤ ∑ w ∈ Rset, G.degree w :=
    Finset.sum_le_sum_of_subset (fun w hw => by
      simp only [Rmat, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.1)
  have hsum_ite : ∀ (s : Finset α) (P : α → Prop) [DecidablePred P],
      (∑ x ∈ s, if P x then 1 else 0) = (s.filter P).card := by
    intro s P _
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert, ih]
      split_ifs <;> simp [ha]
      omega
  have hdeg_R : ∀ w ∈ Rset, G.degree w = ∑ u ∈ Lset, if G.Adj w u then 1 else 0 := by
    intro w hw
    have hcw : c w = false := (Finset.mem_filter.mp hw).2
    rw [← G.card_neighborFinset_eq_degree, hsum_ite]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Lset, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      have hneq := hc w u hadj
      refine ⟨?_, hadj⟩
      cases hc' : c u
      · exact absurd (hcw.trans hc'.symm) hneq
      · rfl
    · exact fun h => h.2
  have hdeg_L : ∀ u ∈ Lset, G.degree u = ∑ w ∈ Rset, if G.Adj w u then 1 else 0 := by
    intro u hu
    have hcu : c u = true := (Finset.mem_filter.mp hu).2
    rw [← G.card_neighborFinset_eq_degree, hsum_ite]
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Rset, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      have hneq := hc u w hadj
      refine ⟨?_, hadj.symm⟩
      cases hc' : c w
      · rfl
      · exact absurd (hcu.trans hc'.symm) hneq
    · exact fun h => h.2.symm
  have h3 : ∑ w ∈ Rset, G.degree w = ∑ u ∈ Lset, G.degree u := by
    calc ∑ w ∈ Rset, G.degree w
        = ∑ w ∈ Rset, ∑ u ∈ Lset, if G.Adj w u then 1 else 0 := Finset.sum_congr rfl hdeg_R
      _ = ∑ u ∈ Lset, ∑ w ∈ Rset, if G.Adj w u then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ Lset, G.degree u := Finset.sum_congr rfl (fun u hu => (hdeg_L u hu).symm)
  have h4 : ∑ u ∈ Lset, G.degree u ≤ ∑ _u ∈ Lset, 2 :=
    Finset.sum_le_sum (fun u hu => hdegL u (Finset.mem_filter.mp hu).2)
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at h4
  have hnL : Lset.card = nL c := rfl
  omega

/-- Potential upper bound: `pot p c M ≤ 2 * (nL c)^2 + 3 * nL c`. -/
theorem pot_le {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    (p : GraphProfile G) {M : Matching α} (hM : IsAcceptable G M) :
    pot p c M ≤ 2 * nL c * nL c + 3 * nL c := by
  have h1 := matchedL_le_nL c M
  have h2 := sumR_le_two_mul_nL hc hdegL p hM
  unfold pot
  have hmul : (2 * nL c + 1) * matchedL c M ≤ (2 * nL c + 1) * nL c :=
    Nat.mul_le_mul_left _ h1
  have hring : (2 * nL c + 1) * nL c = 2 * nL c * nL c + nL c := by ring
  omega

omit [DecidableEq α] [Fintype α] in
private theorem color_rMatched_step {G : SimpleGraph α}
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {M : Matching α} (hM : IsAcceptable G M)
    {u w : α} (hcu : c u = true) (hadj : G.Adj u w) (hMw : M.val w ≠ w) :
    c w = false ∧ c (M.val w) = true := by
  have hcw : c w = false := by
    have := hc u w hadj; revert this; cases c w <;> simp [hcu]
  have hcMw : c (M.val w) = true := by
    have := hc w (M.val w) (adj_partner_of_ne hM hMw)
    revert this; cases c (M.val w) <;> simp [hcw]
  exact ⟨hcw, hcMw⟩

/-- Any `1`-blocking move `(u, w)` with `u` on side `L` and `w` matched in `M`
(covering both `UP` and `L`-FLAT steps) strictly decreases `sumR`. -/
private theorem sumR_lt_of_rMatched_step {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (p : GraphProfile G) {M : Matching α} (hM : IsAcceptable G M)
    {u w : α} (hcu : c u = true) (hMw : M.val w ≠ w)
    (hbp : IsKBlockingPair G p.rank 1 M u w) :
    sumR p c (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) < sumR p c M := by
  set M' := blockingMove M (G.ne_of_adj hbp.1) hbp.2.1
  have hne_uw : u ≠ w := G.ne_of_adj hbp.1
  have ⟨hcw, hcMw⟩ := color_rMatched_step hc hM hcu hbp.1 hMw
  have hother : ∀ x, c x = false → M'.val x ≠ x → x ≠ w → M'.val x = M.val x := by
    intro x hcx hM'x hxw
    have hxu : x ≠ u := fun h => by rw [h, hcu] at hcx; cases hcx
    have hxMw : x ≠ M.val w := fun h => by rw [h, hcMw] at hcx; cases hcx
    have hxMu : x ≠ M.val u := by
      intro h
      by_cases hMu : M.val u = u
      · exact hxu (h.trans hMu)
      · apply hM'x; rw [h]
        change blockingMoveFun M u w (M.val u) = M.val u
        simp [blockingMoveFun, hMu, hbp.2.1]
    exact blockingMove_apply_other M hne_uw hbp.2.1 hxu hxw hxMu hxMw
  let R := Finset.univ.filter (fun x => c x = false ∧ M.val x ≠ x)
  let R' := Finset.univ.filter (fun x => c x = false ∧ M'.val x ≠ x)
  have hR_sub : R' ⊆ R := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hcx, hM'x⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx, ?_⟩
    by_cases hxw : x = w
    · exact hxw ▸ hMw
    · rw [← hother x hcx hM'x hxw]; exact hM'x
  have hlt1 : ∑ x ∈ R', (p.rank x (M'.val x) - 1) < ∑ x ∈ R', (p.rank x (M.val x) - 1) := by
    apply Finset.sum_lt_sum
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hcx, hM'x⟩
      by_cases hxw : x = w
      · subst hxw; rw [blockingMove_apply_right M hne_uw hbp.2.1]
        have := hbp.2.2.2; omega
      · rw [hother x hcx hM'x hxw]
    · refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hcw, ?_⟩, ?_⟩
      · rw [blockingMove_apply_right M hne_uw hbp.2.1]; exact hne_uw
      · rw [blockingMove_apply_right M hne_uw hbp.2.1]
        have hpos := p.rank_pos w u hbp.1.symm
        have := hbp.2.2.2; omega
  exact lt_of_lt_of_le hlt1 (Finset.sum_le_sum_of_subset hR_sub)

/-- Any `1`-blocking move `(u, w)` with `u` on side `L` and `w` matched in `M`
does not increase `matchedL`. -/
private theorem matchedL_le_of_rMatched_step {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M : Matching α} (hM : IsAcceptable G M)
    {u w : α} (hcu : c u = true) (hMw : M.val w ≠ w)
    (hbp : IsKBlockingPair G p.rank 1 M u w) :
    matchedL c (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) ≤ matchedL c M := by
  set M' := blockingMove M (G.ne_of_adj hbp.1) hbp.2.1
  have hne_uw : u ≠ w := G.ne_of_adj hbp.1
  have ⟨hcw, hcMw⟩ := color_rMatched_step hc hM hcu hbp.1 hMw
  have hne_Mw_u : M.val w ≠ u := fun h => hbp.2.1 (by rw [← h, M.2])
  have hM'_Mw : M'.val (M.val w) = M.val w := by
    change blockingMoveFun M u w (M.val w) = M.val w
    simp [blockingMoveFun, hne_Mw_u, hMw]
  let S := Finset.univ.filter (fun x => c x = true ∧ M.val x ≠ x)
  let S' := Finset.univ.filter (fun x => c x = true ∧ M'.val x ≠ x)
  have hsub : S' ⊆ insert u (S.erase (M.val w)) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hcx, hM'x⟩
    by_cases hxu : x = u
    · exact Finset.mem_insert.mpr (Or.inl hxu)
    · have hx_ne_Mw : x ≠ M.val w := fun h => hM'x (by rw [h]; exact hM'_Mw)
      have hx_ne_w : x ≠ w := fun h => by rw [h, hcw] at hcx; cases hcx
      have hx_ne_Mu : x ≠ M.val u := by
        intro h
        by_cases hMu : M.val u = u
        · exact hxu (h.trans hMu)
        · have hcMu := hc u (M.val u) (adj_partner_of_ne hM hMu)
          rw [hcu, ← h, hcx] at hcMu; exact hcMu rfl
      rw [blockingMove_apply_other M hne_uw hbp.2.1 hxu hx_ne_w hx_ne_Mu hx_ne_Mw] at hM'x
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
        ⟨hx_ne_Mw, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx, hM'x⟩⟩))
  have hmem_Mw : M.val w ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcMw, by rw [M.2]; exact Ne.symm hMw⟩
  calc matchedL c M' = S'.card := rfl
    _ ≤ (insert u (S.erase (M.val w))).card := Finset.card_le_card hsub
    _ ≤ (S.erase (M.val w)).card + 1 := Finset.card_insert_le _ _
    _ = matchedL c M := Finset.card_erase_add_one hmem_Mw

private theorem pot_lt_of_rMatched_step {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (p : GraphProfile G) {M : Matching α} (hM : IsAcceptable G M)
    {u w : α} (hcu : c u = true) (hMw : M.val w ≠ w)
    (hbp : IsKBlockingPair G p.rank 1 M u w) :
    pot p c (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) < pot p c M := by
  have hL := matchedL_le_of_rMatched_step hc hM hcu hMw hbp
  have hR := sumR_lt_of_rMatched_step hc p hM hcu hMw hbp
  have hmul : (2 * nL c + 1) * matchedL c (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) ≤
      (2 * nL c + 1) * matchedL c M := Nat.mul_le_mul_left _ hL
  unfold pot; omega

/-- Any `UP` blocking move strictly decreases `pot`. -/
theorem pot_lt_of_up_step {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    (p : GraphProfile G) {M : Matching α} (hM : IsAcceptable G M)
    {u w : α} (hcu : c u = true) (hMu : M.val u ≠ u) (hMw : M.val w ≠ w)
    (hbp : IsKBlockingPair G p.rank 1 M u w) :
    pot p c (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) < pot p c M := by
  have _ := hdegL; have _ := hMu
  exact pot_lt_of_rMatched_step hc p hM hcu hMw hbp

/-- Any `L`-FLAT blocking move strictly decreases `pot`. -/
theorem pot_lt_of_lFlat_step {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (p : GraphProfile G) {M : Matching α} (hM : IsAcceptable G M)
    {a b : α} (hca : c a = true) (hMa : M.val a = a) (hMb : M.val b ≠ b)
    (hbp : IsKBlockingPair G p.rank 1 M a b) :
    pot p c (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) < pot p c M := by
  have _ := hMa
  exact pot_lt_of_rMatched_step hc p hM hca hMb hbp

private theorem exists_safe_rMatched_step_of_not_noBWCycle {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {M μ : Matching α} (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W, ¬ IsLocked G c p M μ W) (hcyc_ex : ¬ NoBWCycle p M μ) :
    ∃ (u v : α) (hbp : IsKBlockingPair G p.rank 1 M u v),
      c u = true ∧ M.val v ≠ v ∧
      (∀ W, ¬ IsLocked G c p (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) μ W) := by
  by_cases hUP : ∃ u w, c u = true ∧ M.val u ≠ u ∧ M.val w ≠ w ∧ IsKBlockingPair G p.rank 1 M u w
  · rcases hUP with ⟨u, w, hcu, hMu, hMw, hbp⟩
    exact ⟨u, w, hbp, hcu, hMw, not_isLocked_of_lMatched_step hc hdegL hM hstab hno hcu hMu hbp⟩
  · push_neg at hUP
    rcases exists_lFlat_entry_of_not_noBWCycle hc hdegL hM hstab hno hUP hcyc_ex with
      ⟨a, b, hca, hMa, hMb, hbp, hrank_or_cyc⟩
    by_cases hsafe_ab : ∀ W, ¬ IsLocked G c p (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) μ W
    · exact ⟨a, b, hbp, hca, hMb, hsafe_ab⟩
    · push_neg at hsafe_ab
      rcases hsafe_ab with ⟨W, hlock_ab⟩
      have hr_pos := p.rank_pos a b hbp.1
      have hr_le := le_trans (p.rank_le a b hbp.1) (hdegL a hca)
      by_cases hr1 : p.rank a b = 1
      · -- Case `rank_a(b) = 1`: switch to `(a, b₂)` from Lemma 2.6(1), safe by Lemma 2.6(2a).
        rcases exists_bot_lFlat_of_rank_one_locked hc hdegL hM hstab hno hca hMa hr1 hbp hlock_ab with
          ⟨b₂, hb₂_ne, hb₂_adj, hb₂_M, hb₂_lt⟩
        have hbp₂ : IsKBlockingPair G p.rank 1 M a b₂ := by
          refine ⟨hb₂_adj, by rw [hMa]; exact G.ne_of_adj hb₂_adj, ?_, by omega⟩
          rw [hMa]; have := p.rank_lt_self hb₂_adj; omega
        have hr_lt : p.rank a b < p.rank a b₂ := by
          have h1 := p.rank_pos a b₂ hb₂_adj
          have hne : p.rank a b₂ ≠ p.rank a b :=
            fun h => hb₂_ne (p.rank_inj a b₂ b hb₂_adj hbp.1 h)
          omega
        refine ⟨a, b₂, hbp₂, hca, hb₂_M, ?_⟩
        intro W₂ hlock₂
        have htop := (rank_top_lt_of_lFlat_rank_two_locked hc hM hno hca hMa hbp₂ hbp.1 hr_lt hlock₂).2.2.2
        have := hbp.2.2.2
        omega
      · -- Case `rank_a(b) = 2`: `a` has a rank-1 neighbor `b₁`, so Lemma 2.6(2b) contradicts `hrank_or_cyc`.
        have hdeg_eq : (G.neighborFinset a).card = 2 := by
          have h1 := p.rank_le a b hbp.1
          have h2 := hdegL a hca
          rw [← G.card_neighborFinset_eq_degree] at h1 h2
          omega
        have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hbp.1
        have hcard_pos : 0 < ((G.neighborFinset a).erase b).card := by
          rw [Finset.card_erase_of_mem hb_mem, hdeg_eq]; omega
        rcases Finset.card_pos.mp hcard_pos with ⟨b₁, hb₁_mem⟩
        have hb₁_ne : b₁ ≠ b := (Finset.mem_erase.mp hb₁_mem).1
        have hb₁_adj : G.Adj a b₁ := (G.mem_neighborFinset a b₁).mp (Finset.mem_erase.mp hb₁_mem).2
        have hb₁_lt : p.rank a b₁ < p.rank a b := by
          have h1 := le_trans (p.rank_le a b₁ hb₁_adj) (hdegL a hca)
          have hne : p.rank a b₁ ≠ p.rank a b :=
            fun h => hb₁_ne (p.rank_inj a b₁ b hb₁_adj hbp.1 h)
          omega
        have ⟨hMb_r2, hno_cyc⟩ :=
          not_bwCycle_of_lFlat_rank_two_locked hc hdegL hM hstab hno hUP hca hMa hMb hbp hb₁_adj hb₁_lt hlock_ab
        rcases hrank_or_cyc with hrMb1 | hcyc
        · omega
        · exact absurd hcyc hno_cyc

/-- Main step lemma for `sumR`: on a finite bipartite graph with one side of degree at most 2,
for any acceptable `M` and `1`-stable `μ`, if `M` has no `μ`-locked set and `¬ NoBWCycle p M μ`,
then there exists a `1`-blocking pair `(u, v)` of `M` whose execution `M'` preserves
`∀ W, ¬ IsLocked G c p M' μ W` and strictly decreases `sumR p c`. -/
theorem exists_safe_sumR_step_of_not_noBWCycle {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {M μ : Matching α} (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W, ¬ IsLocked G c p M μ W) (hcyc_ex : ¬ NoBWCycle p M μ) :
    ∃ (u v : α) (hbp : IsKBlockingPair G p.rank 1 M u v),
      (∀ W, ¬ IsLocked G c p (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) μ W) ∧
      sumR p c (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) < sumR p c M := by
  rcases exists_safe_rMatched_step_of_not_noBWCycle hc hdegL hM hstab hno hcyc_ex with
    ⟨u, v, hbp, hcu, hMv, hsafe⟩
  exact ⟨u, v, hbp, hsafe, sumR_lt_of_rMatched_step hc p hM hcu hMv hbp⟩

/-- Main step lemma (Lemma B): if `M` has no `μ`-locked set and `¬ NoBWCycle p M μ`, then there
exists a `1`-blocking pair `(u, v)` of `M` whose execution `M'` preserves
`∀ W, ¬ IsLocked G c p M' μ W` and strictly decreases `pot p c`. -/
theorem exists_safe_mono_step_of_not_noBWCycle {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {M μ : Matching α}
    (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W, ¬ IsLocked G c p M μ W)
    (hcyc_ex : ¬ NoBWCycle p M μ) :
    ∃ (u v : α) (hbp : IsKBlockingPair G p.rank 1 M u v),
      (∀ W, ¬ IsLocked G c p (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) μ W) ∧
      pot p c (blockingMove M (G.ne_of_adj hbp.1) hbp.2.1) < pot p c M := by
  rcases exists_safe_rMatched_step_of_not_noBWCycle hc hdegL hM hstab hno hcyc_ex with
    ⟨u, v, hbp, hcu, hMv, hsafe⟩
  exact ⟨u, v, hbp, hsafe, pot_lt_of_rMatched_step hc p hM hcu hMv hbp⟩

end Deg2LStep
