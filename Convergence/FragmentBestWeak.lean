import Convergence.FragmentBestCore

/-!
# Weak convergence of best-blocking-pair dynamics on 2-colored graphs

## What is known
- H. Ackermann, P. W. Goldberg, V. S. Mirrokni, H. Röglin and B. Vöcking, "Uncoordinated two-sided
  matching markets" (SIAM J. Comput. 40(1), 2011), Theorem 4: for each two-sided market with `n`
  women and `m` men and each matching, a sequence of at most `2nm` best responses leads to a
  stable matching (two phases).
- Á. Cseh and M. Skutella, "Paths to stable allocations" (`arXiv:1211.2169`), Theorem 4.3: for
  each allocation instance on a bipartite graph with rational data and each feasible
  allocation, a finite sequence of best responses leads to a stable allocation; applied to
  a matching instance their procedure makes the steps of the two-phase procedure of
  Ackermann and others. So the statements of this file are known; they are proved again
  here for the model of this library.
- `Convergence.FragmentBestCore`: defines `IsBestBlockingFor`, `BestBlockingStep`, `BestReachable`.

## What is in Lean
- `bestReachable_k1Stable`: on any finite 2-colored simple graph with a strict preference profile
  (`GraphProfile G`, arbitrary side sizes, complete or incomplete lists), every acceptable
  matching reaches some `1`-stable matching via `BestBlockingStep` (using only firm-best steps in
  two phases).
- `exists_bestPred_k1Stable`: every acceptable unstable matching reaches a matching `M_prev` one
  `BestBlockingStep` away from a `1`-stable matching `μ₁`.

## What is not in Lean
- No explicit upper bound on the number of steps (such as Ackermann et al.'s `2nm` bound) and no
  convergence-time analysis for random best-response dynamics are proved in Lean.

## Limits
- Applies to finite 2-colored simple graphs with strict profiles (`GraphProfile G`) and `k = 1`.
  Non-bipartite graphs (where no `1`-stable matching need exist), ties, and `k ≥ 2` are outside
  scope.
-/

namespace Roommates.Convergence.FragmentBest

open Roommates
open Roommates.Convergence
open Roommates.Convergence.FragmentGen

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem exists_bestBlockingFor {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ : Matching α} {i : α}
    (hex : ∃ w : α, IsKBlockingPair G p.rank 1 μ i w) :
    ∃ j : α, IsBestBlockingFor G p.rank μ i j := by
  classical
  let S := Finset.univ.filter (fun w => IsKBlockingPair G p.rank 1 μ i w)
  have hSne : S.Nonempty := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  obtain ⟨j, hjS, hmin⟩ := Finset.exists_min_image S (fun w => p.rank i w) hSne
  exact ⟨j, (Finset.mem_filter.mp hjS).2, fun w hw =>
    hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩

omit [Fintype α] in
private theorem blockingMove_apply_old {μ : Matching α} {i j x : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (hxi : x ≠ i) (hxj : x ≠ j)
    (hold : x = μ.val i ∨ x = μ.val j) :
    (blockingMove μ hij hneq).val x = x := by
  change blockingMoveFun μ i j x = x
  simp [blockingMoveFun, hxi, hxj, hold]

private def matchedFirmRankSum {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (μ : Matching α) : ℕ :=
  ∑ f ∈ (firms c).filter (fun f => μ.val f ≠ f), p.rank f (μ.val f)

private theorem phase1_step {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {μ : Matching α} (hacc : IsAcceptable G μ)
    {f w : α} (hf : f ∈ firms c) (hmf : μ.val f ≠ f)
    (hbest : IsBestBlockingFor G p.rank μ f w) :
    let μ' := blockingMove μ (G.ne_of_adj hbest.1.1) hbest.1.2.1
    BestBlockingStep G p.rank μ μ' ∧ matchedFirmRankSum c p μ' < matchedFirmRankSum c p μ := by
  intro μ'
  have hb := hbest.1
  have hfw : f ≠ w := G.ne_of_adj hb.1
  have hcf : c f = true := mem_firms.mp hf
  have hcw : c w = false := by have := hc f w hb.1; cases h : c w <;> simp_all
  have hcmf : c (μ.val f) = false := by
    have hadj := (hacc f).resolve_left hmf
    have := hc f (μ.val f) hadj; cases h : c (μ.val f) <;> simp_all
  refine ⟨⟨hacc, f, w, Or.inl hbest, rfl⟩, ?_⟩
  let S := (firms c).filter (fun g => μ.val g ≠ g)
  let S' := (firms c).filter (fun g => μ'.val g ≠ g)
  have hsub : S' ⊆ S := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hcg : c g = true := mem_firms.mp hg'.1
    by_cases hgf : g = f
    · subst hgf; exact Finset.mem_filter.mpr ⟨hf, hmf⟩
    · have hgw : g ≠ w := fun h => by rw [h, hcw] at hcg; exact Bool.noConfusion hcg
      have hgmf : g ≠ μ.val f := fun h => by rw [h, hcmf] at hcg; exact Bool.noConfusion hcg
      have hgmw : g ≠ μ.val w := fun h =>
        hg'.2 (blockingMove_apply_old hfw hb.2.1 hgf hgw (Or.inr h))
      have heq : μ'.val g = μ.val g := blockingMove_apply_other μ hfw hb.2.1 hgf hgw hgmf hgmw
      exact Finset.mem_filter.mpr ⟨hg'.1, by rw [← heq]; exact hg'.2⟩
  have hfS' : f ∈ S' := Finset.mem_filter.mpr ⟨hf, by
    rw [blockingMove_apply_left μ hfw hb.2.1]; exact hfw.symm⟩
  have hlt1 : ∑ g ∈ S', p.rank g (μ'.val g) < ∑ g ∈ S', p.rank g (μ.val g) := by
    apply Finset.sum_lt_sum
    · intro g hg
      have hg' := Finset.mem_filter.mp hg
      have hcg : c g = true := mem_firms.mp hg'.1
      by_cases hgf : g = f
      · subst hgf; rw [blockingMove_apply_left μ hfw hb.2.1]; have := hb.2.2.1; omega
      · have hgw : g ≠ w := fun h => by rw [h, hcw] at hcg; exact Bool.noConfusion hcg
        have hgmf : g ≠ μ.val f := fun h => by rw [h, hcmf] at hcg; exact Bool.noConfusion hcg
        have hgmw : g ≠ μ.val w := fun h =>
          hg'.2 (blockingMove_apply_old hfw hb.2.1 hgf hgw (Or.inr h))
        rw [blockingMove_apply_other μ hfw hb.2.1 hgf hgw hgmf hgmw]
    · exact ⟨f, hfS', by rw [blockingMove_apply_left μ hfw hb.2.1]; have := hb.2.2.1; omega⟩
  have hle2 : ∑ g ∈ S', p.rank g (μ.val g) ≤ ∑ g ∈ S, p.rank g (μ.val g) :=
    Finset.sum_le_sum_of_subset hsub
  exact lt_of_lt_of_le hlt1 hle2

private theorem bestReach_no_matched_firm_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    ∀ n : ℕ, ∀ μ : Matching α, IsAcceptable G μ → matchedFirmRankSum c p μ = n →
      ∃ μ' : Matching α, BestReachable G p.rank μ μ' ∧ IsAcceptable G μ' ∧
        ∀ f ∈ firms c, μ'.val f ≠ f → ∀ w : α, ¬ IsKBlockingPair G p.rank 1 μ' f w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro μ hacc hsum
    by_cases hex : ∃ f ∈ firms c, μ.val f ≠ f ∧ ∃ w : α, IsKBlockingPair G p.rank 1 μ f w
    · obtain ⟨f, hf, hmf, hw⟩ := hex
      obtain ⟨w, hbest⟩ := exists_bestBlockingFor p hw
      obtain ⟨hstep, hlt⟩ := phase1_step hc p hacc hf hmf hbest
      let μ₁ := blockingMove μ (G.ne_of_adj hbest.1.1) hbest.1.2.1
      rw [hsum] at hlt
      obtain ⟨μ', hreach, hacc', hno⟩ := ih _ hlt μ₁ hstep.isAcceptable_right rfl
      exact ⟨μ', Relation.ReflTransGen.head hstep hreach, hacc', hno⟩
    · push_neg at hex
      exact ⟨μ, Relation.ReflTransGen.refl, hacc, hex⟩

private def workerRankSum {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (μ : Matching α) : ℕ :=
  ∑ w ∈ workers c, p.rank w (μ.val w)

private theorem phase2_step {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {μ : Matching α} (hacc : IsAcceptable G μ)
    (hno : ∀ g ∈ firms c, μ.val g ≠ g → ∀ w' : α, ¬ IsKBlockingPair G p.rank 1 μ g w')
    {f w : α} (hf : f ∈ firms c) (hffix : μ.val f = f)
    (hbest : IsBestBlockingFor G p.rank μ f w) :
    let μ' := blockingMove μ (G.ne_of_adj hbest.1.1) hbest.1.2.1
    BestBlockingStep G p.rank μ μ' ∧ workerRankSum c p μ' < workerRankSum c p μ ∧
      (∀ g ∈ firms c, μ'.val g ≠ g → ∀ w' : α, ¬ IsKBlockingPair G p.rank 1 μ' g w') := by
  intro μ'
  have hb := hbest.1
  have hfw : f ≠ w := G.ne_of_adj hb.1
  have hcf : c f = true := mem_firms.mp hf
  have hcw : c w = false := by have := hc f w hb.1; cases h : c w <;> simp_all
  have hw_other : ∀ w' ∈ workers c, w' ≠ w → μ'.val w' = μ.val w' := by
    intro w' hw' hne
    have hcw' : c w' = false := mem_workers.mp hw'
    have hwf : w' ≠ f := fun h => by rw [h, hcf] at hcw'; exact Bool.noConfusion hcw'
    have hwmf : w' ≠ μ.val f := by rwa [hffix]
    have hwmw : w' ≠ μ.val w := by
      intro h
      by_cases hmw : μ.val w = w
      · exact hne (h.trans hmw)
      · have hadj := (hacc w).resolve_left hmw
        have hcmw : c (μ.val w) = true := by have := hc w (μ.val w) hadj; cases hx : c (μ.val w) <;> simp_all
        rw [h, hcmw] at hcw'; exact Bool.noConfusion hcw'
    exact blockingMove_apply_other μ hfw hb.2.1 hwf hne hwmf hwmw
  refine ⟨⟨hacc, f, w, Or.inl hbest, rfl⟩, ?_, ?_⟩
  · apply Finset.sum_lt_sum
    · intro w' hw'
      by_cases hne : w' = w
      · subst hne; rw [blockingMove_apply_right μ hfw hb.2.1]; have := hb.2.2.2; omega
      · rw [hw_other w' hw' hne]
    · exact ⟨w, mem_workers.mpr hcw, by rw [blockingMove_apply_right μ hfw hb.2.1]; have := hb.2.2.2; omega⟩
  · intro g hg hgm w' hb'
    have hcg : c g = true := mem_firms.mp hg
    have hcw' : c w' = false := by have := hc g w' hb'.1; cases hx : c w' <;> simp_all
    have hw'_mem : w' ∈ workers c := mem_workers.mpr hcw'
    by_cases hgf : g = f
    · subst g
      have hμ'f : μ'.val f = w := blockingMove_apply_left μ hfw hb.2.1
      have hne_w : w' ≠ w := fun h => hb'.2.1 (by rw [hμ'f, h])
      have hμ'w' : μ'.val w' = μ.val w' := hw_other w' hw'_mem hne_w
      have hbfw' : IsKBlockingPair G p.rank 1 μ f w' := by
        refine ⟨hb'.1, by rw [hffix]; exact G.ne_of_adj hb'.1, ?_, by rw [← hμ'w']; exact hb'.2.2.2⟩
        rw [hffix]; have := p.rank_lt_self hb'.1; omega
      have hle := hbest.2 w' hbfw'
      have hlt := hb'.2.2.1; rw [hμ'f] at hlt; omega
    · have hgw : g ≠ w := fun h => by rw [h, hcw] at hcg; exact Bool.noConfusion hcg
      have hgmf : g ≠ μ.val f := by rwa [hffix]
      have hgmw : g ≠ μ.val w := fun h =>
        hgm (blockingMove_apply_old hfw hb.2.1 hgf hgw (Or.inr h))
      have hμ'g : μ'.val g = μ.val g := blockingMove_apply_other μ hfw hb.2.1 hgf hgw hgmf hgmw
      have hgm0 : μ.val g ≠ g := by rwa [← hμ'g]
      by_cases hne_w : w' = w
      · subst w'
        have hμ'w : μ'.val w = f := blockingMove_apply_right μ hfw hb.2.1
        have hlt_w : p.rank w g + 1 ≤ p.rank w (μ.val w) := by
          have h1 := hb'.2.2.2; rw [hμ'w] at h1; have h2 := hb.2.2.2; omega
        have hlt_g : p.rank g w + 1 ≤ p.rank g (μ.val g) := by rw [← hμ'g]; exact hb'.2.2.1
        have hneq_gw : μ.val g ≠ w := fun h => hgmw (by rw [← h, μ.2 g])
        exact hno g hg hgm0 w ⟨hb'.1, hneq_gw, hlt_g, hlt_w⟩
      · have hμ'w' : μ'.val w' = μ.val w' := hw_other w' hw'_mem hne_w
        exact hno g hg hgm0 w' ⟨hb'.1, by rw [← hμ'g]; exact hb'.2.1,
          by rw [← hμ'g]; exact hb'.2.2.1, by rw [← hμ'w']; exact hb'.2.2.2⟩

private theorem bestReach_k1Stable_of_no_matched_firm_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    ∀ n : ℕ, ∀ μ : Matching α, IsAcceptable G μ →
      (∀ g ∈ firms c, μ.val g ≠ g → ∀ w' : α, ¬ IsKBlockingPair G p.rank 1 μ g w') →
      workerRankSum c p μ = n →
      ∃ μ' : Matching α, BestReachable G p.rank μ μ' ∧ IsKStable G p.rank 1 μ' := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro μ hacc hno hsum
    by_cases hstab : IsKStable G p.rank 1 μ
    · exact ⟨μ, Relation.ReflTransGen.refl, hstab⟩
    · have hex : ∃ f ∈ firms c, ∃ w : α, IsKBlockingPair G p.rank 1 μ f w := by
        by_contra hall; push_neg at hall
        apply hstab; refine ⟨hacc, fun i j hb => ?_⟩
        cases hci : c i
        · have hcj : c j = true := by have := hc i j hb.1; cases hx : c j <;> simp_all
          exact hall j (mem_firms.mpr hcj) i ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2 j]), hb.2.2.2, hb.2.2.1⟩
        · exact hall i (mem_firms.mpr hci) j hb
      obtain ⟨f, hf, hw⟩ := hex
      have hffix : μ.val f = f := by
        by_contra hmf; obtain ⟨w, hbw⟩ := hw; exact hno f hf hmf w hbw
      obtain ⟨w, hbest⟩ := exists_bestBlockingFor p hw
      obtain ⟨hstep, hlt, hno'⟩ := phase2_step hc p hacc hno hf hffix hbest
      let μ₁ := blockingMove μ (G.ne_of_adj hbest.1.1) hbest.1.2.1
      rw [hsum] at hlt
      obtain ⟨μ', hreach, hstab'⟩ := ih _ hlt μ₁ hstep.isAcceptable_right hno' rfl
      exact ⟨μ', Relation.ReflTransGen.head hstep hreach, hstab'⟩

/-- Weak convergence of best-blocking-pair dynamics on any finite 2-colored graph with a strict
profile (a two-phase proof with best responses of one side, after the two known theorems that
the header names). -/
theorem bestReachable_k1Stable {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {lam : Matching α} (hacc : IsAcceptable G lam) :
    ∃ μ₁ : Matching α, BestReachable G p.rank lam μ₁ ∧ IsKStable G p.rank 1 μ₁ := by
  obtain ⟨μ₀, hr1, hacc0, hno⟩ :=
    bestReach_no_matched_firm_blocking hc p (matchedFirmRankSum c p lam) lam hacc rfl
  obtain ⟨μ₁, hr2, hstab₁⟩ :=
    bestReach_k1Stable_of_no_matched_firm_blocking hc p (workerRankSum c p μ₀) μ₀ hacc0 hno rfl
  exact ⟨μ₁, hr1.trans hr2, hstab₁⟩

/-- Every acceptable unstable matching on a finite 2-colored graph reaches a matching one
best-blocking step away from some `1`-stable matching. -/
theorem exists_bestPred_k1Stable {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {lam : Matching α} (hacc : IsAcceptable G lam) (hunstab : ¬ IsKStable G p.rank 1 lam) :
    ∃ M_prev μ₁ : Matching α, BestReachable G p.rank lam M_prev ∧
      BestBlockingStep G p.rank M_prev μ₁ ∧ IsKStable G p.rank 1 μ₁ := by
  obtain ⟨μ₁, hreach, hstab₁⟩ := bestReachable_k1Stable hc p hacc
  rcases Relation.ReflTransGen.cases_tail hreach with rfl | ⟨M_prev, hpref, hstep⟩
  · exact False.elim (hunstab hstab₁)
  · exact ⟨M_prev, μ₁, hpref, hstep, hstab₁⟩

end Roommates.Convergence.FragmentBest
