import Convergence.FragmentBestCore
import Convergence.FragmentBestWeak
import Convergence.FragmentBestBreak
import Convergence.FragmentBestMarriage
import Convergence.FragmentGenDecide

/-!
# Universal reachability under best-blocking-pair dynamics on 2-colored graphs

## What is known
- K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`): a blocking pair is a best blocking
  pair for an agent when the agent likes its partner in it more than each other partner with
  whom it could form a blocking pair; the paper says before its Theorem 1 that the theorem
  holds also when only best blocking pairs move (same number of firms and workers, complete
  lists). Lemma 2 of its Appendix A: the breakmarriage step by best blocking pairs, for
  sides of any sizes and agents that need not be acceptable. A fragment condition for such
  markets is not written out there.
- H. Ackermann, P. W. Goldberg, V. S. Mirrokni, H. Röglin and B. Vöcking, "Uncoordinated two-sided
  matching markets" (SIAM J. Comput. 40(1), 2011), Theorem 4, and Á. Cseh and M. Skutella,
  "Paths to stable allocations" (`arXiv:1211.2169`), Theorem 4.3: from each matching a finite
  sequence of best responses leads to SOME stable matching (in Lean here:
  `Convergence.FragmentBestWeak`).
- `Convergence.FragmentGenConv` (`all_stable_reached_iff_not_hasGeneralizedFragment`) and
  `Convergence.FragmentGenDecide` (`all_stable_reached_iff_algo_false`): for all blocking pairs,
  each acceptable unstable matching reaches each `1`-stable matching exactly when
  `¬ HasGeneralizedFragment G c p`, and exactly when `hasGeneralizedFragmentBool hc p = false`.
- `Convergence.FragmentBestCore`, `Convergence.FragmentBestWeak`, `Convergence.FragmentBestBreak`,
  `Convergence.FragmentBestMarriage`: the definitions and the steps of the proof.

## What is in Lean
- `bestReachable_of_not_hasGeneralizedFragment`: on any finite 2-colored graph with no generalized
  non-trivial fragment, every acceptable unstable matching reaches every `1`-stable matching via
  `BestBlockingStep`.
- `all_stable_bestReached_iff_not_hasGeneralizedFragment`: equivalence between universal
  best-blocking reachability and `¬ HasGeneralizedFragment G c p`.
- `all_stable_bestReached_iff_all_stable_reached`: on any finite 2-colored graph, universal
  best-blocking reachability is equivalent to universal `1`-blocking reachability.
- `all_stable_bestReached_iff_algo_false`, `decidableAllStableBestReached`, and
  `ex43_not_all_stable_bestReached`: decision procedure from `hasGeneralizedFragmentBool` and
  kernel `decide` check on `G43`.

## What is not in Lean
- No upper bound on the number of `BestBlockingStep` moves in `BestReachable`.
- No running-time bound for evaluating `hasGeneralizedFragmentBool` or
  `decidableAllStableBestReached`.
- No analysis of absorption probabilities or convergence times for random best-blocking dynamics.
- Pointwise reachability (`BestReachable G p.rank lam mu` for a fixed pair `(lam, mu)`) is not
  characterized when `HasGeneralizedFragment G c p` holds (pointwise `KReachable` can hold while
  `BestReachable` fails on markets with a generalized fragment).

## Limits
- Applies to finite 2-colored simple graphs with strict preference profiles (`GraphProfile G`) and
  two-sided agent-best `1`-blocking steps. Non-bipartite graphs, ties, `k ≥ 2`, one-sided active
  best responses (for universal reachability), and mutual-best steps are outside scope.
-/

namespace Roommates.Convergence.FragmentBest

open Roommates
open Roommates.Convergence
open Roommates.Convergence.FragmentGen
open Roommates.Convergence.FragmentGenConv
open Roommates.Convergence.FragmentGenDecide
open Roommates.Convergence.BipartiteK1Target

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem not_dReach_dom {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ : Matching α} {A : Finset α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hA : IsMatchInv μ₁ A)
    {u v : α} (hu_m : μ₁.val u ≠ u) (hu_nd : ¬ dReach G p μ₁ A u)
    (hadj : G.Adj u v) (hv_out : μ₁.val v = v ∨ dReach G p μ₁ A v) :
    p.rank u (μ₁.val u) < p.rank u v := by
  have hne_v : v ≠ μ₁.val u := by
    intro heq
    rcases hv_out with hfix | hvr
    · subst heq; rw [μ₁.2 u] at hfix; exact hu_m hfix.symm
    · exact hu_nd (by simpa [heq, μ₁.2 u] using dReach_partner hA hvr)
  have hadj_um : G.Adj u (μ₁.val u) := (hstab₁.1 u).resolve_left hu_m
  have hne_rk : p.rank u (μ₁.val u) ≠ p.rank u v :=
    fun h => hne_v (p.rank_inj u (μ₁.val u) v hadj_um hadj h).symm
  rcases lt_or_gt_of_ne hne_rk with hlt | hgt
  · exact hlt
  · exfalso
    by_cases hmv : μ₁.val v = v
    · exact hstab₁.2 u v ⟨hadj, hne_v.symm, by omega, by
        rw [hmv]; have := p.rank_lt_self hadj.symm; omega⟩
    · have hvr : dReach G p μ₁ A v := hv_out.resolve_left hmv
      rcases hvr with ⟨a, ha, hrt⟩
      exact hu_nd ⟨a, ha, Relation.ReflTransGen.tail hrt
        ⟨hmv, hu_m, G.ne_of_adj hadj, fun heq => hne_v (by rw [heq, μ₁.2 v]),
          v, Or.inl rfl, u, Or.inl rfl, hadj.symm, hgt⟩⟩

private theorem dReach_of_not_hasNontrivialStrictFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (hnoS : ¬ HasNontrivialStrictFragment G c p)
    {μ₁ mu : Matching α} {A : Finset α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 mu)
    (hA : IsMatchInv μ₁ A) (hAne : A.Nonempty) :
    ∀ x : α, μ₁.val x ≠ x → μ₁.val x ≠ mu.val x → dReach G p μ₁ A x := by
  intro x hx_m hdiff
  by_contra hnotx
  classical
  set F' := (firms c).filter (fun f => μ₁.val f ≠ f ∧ ¬ dReach G p μ₁ A f)
  set W' := (workers c).filter (fun w => μ₁.val w ≠ w ∧ ¬ dReach G p μ₁ A w)
  have hmapsF : ∀ f ∈ F', μ₁.val f ∈ W' := fun f hf => by
    have hf' := Finset.mem_filter.mp hf
    have hadj := (hstab₁.1 f).resolve_left hf'.2.1
    have hcw : μ₁.val f ∈ workers c := by
      have := hc f (μ₁.val f) hadj; have hcf := mem_firms.mp hf'.1
      exact mem_workers.mpr (by cases h : c (μ₁.val f) <;> simp_all)
    exact Finset.mem_filter.mpr ⟨hcw, fun h => hf'.2.1 (by rw [← h, μ₁.2 f]),
      fun h => hf'.2.2 (by simpa [μ₁.2 f] using dReach_partner hA h)⟩
  have hmapsW : ∀ w ∈ W', μ₁.val w ∈ F' := fun w hw => by
    have hw' := Finset.mem_filter.mp hw
    have hadj := (hstab₁.1 w).resolve_left hw'.2.1
    have hcf : μ₁.val w ∈ firms c := by
      have := hc w (μ₁.val w) hadj; have hcw := mem_workers.mp hw'.1
      exact mem_firms.mpr (by cases h : c (μ₁.val w) <;> simp_all)
    exact Finset.mem_filter.mpr ⟨hcf, fun h => hw'.2.1 (by rw [← h, μ₁.2 w]),
      fun h => hw'.2.2 (by simpa [μ₁.2 w] using dReach_partner hA h)⟩
  have hFne : F'.Nonempty := by
    cases hcx : c x
    · exact ⟨μ₁.val x, hmapsW x (Finset.mem_filter.mpr ⟨mem_workers.mpr hcx, hx_m, hnotx⟩)⟩
    · exact ⟨x, Finset.mem_filter.mpr ⟨mem_firms.mpr hcx, hx_m, hnotx⟩⟩
  have hprop : ∃ f ∈ firms c, μ₁.val f ≠ f ∧ f ∉ F' := by
    obtain ⟨a, ha⟩ := hAne
    cases hca : c a
    · have hadj := (hstab₁.1 a).resolve_left (hA a ha).1
      have hcf : μ₁.val a ∈ firms c := by
        have := hc a (μ₁.val a) hadj
        exact mem_firms.mpr (by cases h : c (μ₁.val a) <;> simp_all)
      exact ⟨μ₁.val a, hcf, fun h => (hA a ha).1 (by rw [← h, μ₁.2 a]),
        fun h => (Finset.mem_filter.mp h).2.2 ⟨μ₁.val a, (hA a ha).2, .refl⟩⟩
    · exact ⟨a, mem_firms.mpr hca, (hA a ha).1,
        fun h => (Finset.mem_filter.mp h).2.2 ⟨a, ha, .refl⟩⟩
  have hS : IsStrictFragmentInducedBy G c p F' W' μ₁ := by
    refine ⟨hstab₁, Finset.filter_subset _ _, Finset.filter_subset _ _, hFne, hprop,
      hmapsF, hmapsW, ?_, ?_⟩
    · intro f hf w hw hadj hw_not
      have hf' := Finset.mem_filter.mp hf
      have hv_out : μ₁.val w = w ∨ dReach G p μ₁ A w := by
        by_contra h; push_neg at h; exact hw_not (Finset.mem_filter.mpr ⟨hw, h.1, h.2⟩)
      exact not_dReach_dom hstab₁ hA hf'.2.1 hf'.2.2 hadj hv_out
    · intro w hw f hf hadj hf_not
      have hw' := Finset.mem_filter.mp hw
      have hv_out : μ₁.val f = f ∨ dReach G p μ₁ A f := by
        by_contra h; push_neg at h; exact hf_not (Finset.mem_filter.mpr ⟨hf, h.1, h.2⟩)
      exact not_dReach_dom hstab₁ hA hw'.2.1 hw'.2.2 hadj hv_out
  apply hnoS
  refine ⟨F', W', ⟨μ₁, hS⟩, fun htriv => hdiff ?_⟩
  have hagree := htriv μ₁ mu hstab₁ hstab
  cases hcx : c x
  · exact hagree.2 x (Finset.mem_filter.mpr ⟨mem_workers.mpr hcx, hx_m, hnotx⟩)
  · exact hagree.1 x (Finset.mem_filter.mpr ⟨mem_firms.mpr hcx, hx_m, hnotx⟩)

private theorem workerOptimalGen_worker_optimal {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {μ : Matching α} (hμ : IsKStable G p.rank 1 μ) :
    ∀ w ∈ firms (fun u => !c u),
      p.rank w ((workerOptimalGen hc p).val w) ≤ p.rank w (μ.val w) :=
  gsBipartite_proposer_optimal (fun u => !c u) p _ _ _ _ ((isKStable_subGraph_full_iff p μ).mpr hμ)

private theorem workerOptimalGen_firm_pessimal {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {μ : Matching α} (hμ : IsKStable G p.rank 1 μ) :
    ∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f ((workerOptimalGen hc p).val f) := by
  intro f hf
  set μW := workerOptimalGen hc p
  have hW := workerOptimalGen_isKStable hc p
  by_cases hfix : μW.val f = f
  · have hμf : μ.val f = f := by
      by_contra h; exact ((stable_matched_iff hμ hW f).mp h) hfix
    rw [hfix, hμf]
  · by_contra hgt; push_neg at hgt
    set w := μW.val f
    have hadj : G.Adj f w := (hW.1 f).resolve_left hfix
    have hwf' : w ∈ firms (fun u => !c u) := by
      have h1 := hc f w hadj; have h2 := mem_firms.mp hf
      exact mem_firms.mpr (by cases h : c w <;> simp_all)
    have hwo : p.rank w f ≤ p.rank w (μ.val w) := by
      have h1 := workerOptimalGen_worker_optimal hc p hμ w hwf'
      change p.rank w (μW.val w) ≤ p.rank w (μ.val w) at h1
      simpa [w, μW.2 f] using h1
    have hne_f : μ.val f ≠ w := fun h => by rw [h] at hgt; omega
    have hne_w : μ.val w ≠ f := fun h => hne_f (by rw [← h, μ.2 w])
    have hμw_m : μ.val w ≠ w :=
      (stable_matched_iff hW hμ w).mp (fun h => hfix (by rw [← μW.2 f]; exact h.symm))
    have hrne : p.rank w f ≠ p.rank w (μ.val w) :=
      fun h => hne_w (p.rank_inj w f (μ.val w) hadj.symm ((hμ.1 w).resolve_left hμw_m) h).symm
    exact hμ.2 f w ⟨hadj, hne_f, by omega, by omega⟩

private def firmRankDist {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (μ τ : Matching α) : ℕ :=
  ∑ f ∈ firms c, (p.rank f (τ.val f) - p.rank f (μ.val f))

private theorem exists_diff_firm_of_ne {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G} {μ τ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) (hτ : IsKStable G p.rank 1 τ) (hne : μ ≠ τ) :
    ∃ f ∈ firms c, μ.val f ≠ τ.val f := by
  by_contra hall; push_neg at hall
  apply hne; apply Subtype.ext; ext x
  cases hcx : c x
  · by_cases hmx : μ.val x = x
    · have hτx : τ.val x = x := by by_contra h; exact ((stable_matched_iff hμ hτ x).mpr h) hmx
      exact hmx.trans hτx.symm
    · have hadj := (hμ.1 x).resolve_left hmx
      have hf : μ.val x ∈ firms c :=
        mem_firms.mpr (by have := hc x (μ.val x) hadj; cases h : c (μ.val x) <;> simp_all)
      have h1 : τ.val (μ.val x) = x := by rw [← hall (μ.val x) hf, μ.2 x]
      have h2 := congrArg τ.val h1; rw [τ.2 (μ.val x)] at h2; exact h2
  · exact hall x (mem_firms.mpr hcx)

private theorem bestReach_to_target_le_aux {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (hno : ¬ HasGeneralizedFragment G c p) {τ : Matching α} (hτ : IsKStable G p.rank 1 τ) :
    ∀ k : ℕ, ∀ {M_prev μ : Matching α},
      firmRankDist c p μ τ ≤ k →
      IsKStable G p.rank 1 μ →
      (∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f (τ.val f)) →
      BestBlockingStep G p.rank M_prev μ →
      ∃ M_prev_τ : Matching α,
        BestReachable G p.rank M_prev M_prev_τ ∧ BestBlockingStep G p.rank M_prev_τ τ := by
  intro k
  induction k with
  | zero =>
    intro M_prev μ hle hμ hdom hstep
    by_cases heq : μ = τ
    · subst heq; exact ⟨M_prev, Relation.ReflTransGen.refl, hstep⟩
    · obtain ⟨f₀, hf₀, hdiff⟩ := exists_diff_firm_of_ne hc hμ hτ heq
      have hmf₀ : μ.val f₀ ≠ f₀ := fun h => hdiff (by
        have hτf : τ.val f₀ = f₀ := by by_contra h'; exact ((stable_matched_iff hμ hτ f₀).mpr h') h
        exact h.trans hτf.symm)
      have hτf₀ : τ.val f₀ ≠ f₀ := (stable_matched_iff hμ hτ f₀).mp hmf₀
      have hrne : p.rank f₀ (μ.val f₀) ≠ p.rank f₀ (τ.val f₀) :=
        fun h => hdiff (p.rank_inj f₀ (μ.val f₀) (τ.val f₀)
          ((hμ.1 f₀).resolve_left hmf₀) ((hτ.1 f₀).resolve_left hτf₀) h)
      have hpos : 0 < p.rank f₀ (τ.val f₀) - p.rank f₀ (μ.val f₀) := by
        have := hdom f₀ hf₀; omega
      have hle_sum : p.rank f₀ (τ.val f₀) - p.rank f₀ (μ.val f₀) ≤ firmRankDist c p μ τ :=
        Finset.single_le_sum (f := fun f => p.rank f (τ.val f) - p.rank f (μ.val f))
          (fun _ _ => Nat.zero_le _) hf₀
      omega
  | succ k ih =>
    intro M_prev μ hle hμ hdom hstep
    by_cases heq : μ = τ
    · subst heq; exact ⟨M_prev, Relation.ReflTransGen.refl, hstep⟩
    · obtain ⟨f₀, hf₀, hdiff⟩ := exists_diff_firm_of_ne hc hμ hτ heq
      have hmf₀ : μ.val f₀ ≠ f₀ := fun h => hdiff (by
        have hτf : τ.val f₀ = f₀ := by by_contra h'; exact ((stable_matched_iff hμ hτ f₀).mpr h') h
        exact h.trans hτf.symm)
      obtain ⟨v, hv_m, hbr1⟩ := pred_bestReach_breakPair_of_not_guarded hc
        (fun h => hno (Or.inr h)) hμ hτ heq hstep.kBlockingStep
      have hA : IsMatchInv μ ({v, μ.val v} : Finset α) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact ⟨hv_m, by simp⟩
        · exact ⟨fun h => hv_m (by rw [μ.2 v] at h; exact h.symm), by simp [μ.2 v]⟩
      have hd := dReach_of_not_hasNontrivialStrictFragment hc p (fun h => hno (Or.inl h))
        hμ hτ hA ⟨v, Finset.mem_insert_self v _⟩ f₀ hmf₀ hdiff
      have hbr2 := breakPair_bestReach_of_dReach hc hμ hd
      obtain ⟨M_prev', μ', hbr3, hstep', hμ', hbounds, hf0_lt⟩ :=
        breakmarriage_bestReach hc hμ hτ hdom hf₀ hdiff
      have hlt_dist : firmRankDist c p μ' τ < firmRankDist c p μ τ := by
        apply Finset.sum_lt_sum
        · intro f hf; have := hbounds f hf; omega
        · exact ⟨f₀, hf₀, by have := hbounds f₀ hf₀; omega⟩
      obtain ⟨M_prev_τ, hbr4, hstep_τ⟩ := ih (by omega) hμ' (fun f hf => (hbounds f hf).2) hstep'
      exact ⟨M_prev_τ, hbr1.trans (hbr2.trans (hbr3.trans hbr4)), hstep_τ⟩

/-- On any finite 2-colored graph with no generalized non-trivial fragment, every acceptable
unstable matching reaches every `1`-stable matching by best-blocking-pair steps. -/
theorem bestReachable_of_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (hno : ¬ HasGeneralizedFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    BestReachable G p.rank lam mu := by
  obtain ⟨M_prev, μ₁, hbr0, hstep0, hμ₁⟩ := exists_bestPred_k1Stable hc p hacc hunstab
  set μW := workerOptimalGen hc p
  have hμW := workerOptimalGen_isKStable hc p
  obtain ⟨M_prevW, hbrW, hstepW⟩ :=
    bestReach_to_target_le_aux hc p hno hμW (firmRankDist c p μ₁ μW) le_rfl
      hμ₁ (workerOptimalGen_firm_pessimal hc p hμ₁) hstep0
  have hc' : ∀ u v, G.Adj u v → (!c u) ≠ (!c v) := fun u v h => by
    have := hc u v h; simp [this]
  have hno' : ¬ HasGeneralizedFragment G (fun u => !c u) p := by
    rw [← all_stable_reached_iff_not_hasGeneralizedFragment hc' p,
      all_stable_reached_iff_not_hasGeneralizedFragment hc p]
    exact hno
  obtain ⟨M_prev_mu, hbr_mu, hstep_mu⟩ :=
    bestReach_to_target_le_aux hc' p hno' hstab (firmRankDist (fun u => !c u) p μW mu) le_rfl
      hμW (workerOptimalGen_worker_optimal hc p hstab) hstepW
  exact hbr0.trans (hbrW.trans (hbr_mu.trans (Relation.ReflTransGen.single hstep_mu)))

/-- Equivalence on any finite 2-colored graph: universal best-blocking reachability from
acceptable unstable matchings to `1`-stable matchings holds iff no generalized non-trivial
fragment exists. -/
theorem all_stable_bestReached_iff_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → BestReachable G p.rank lam mu) ↔
      ¬ HasGeneralizedFragment G c p := by
  constructor
  · intro hall hgen
    obtain ⟨lam, mu, hacc, hunstab, hstab, hnot⟩ := not_any_best_of_hasGeneralizedFragment hc hgen
    exact hnot (hall lam mu hacc hunstab hstab)
  · intro hno lam mu hacc hunstab hstab
    exact bestReachable_of_not_hasGeneralizedFragment hc p hno hacc hunstab hstab

/-- On any finite 2-colored graph, universal best-blocking reachability coincides with universal
`1`-blocking reachability. -/
theorem all_stable_bestReached_iff_all_stable_reached
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → BestReachable G p.rank lam mu) ↔
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) := by
  rw [all_stable_bestReached_iff_not_hasGeneralizedFragment hc p,
    all_stable_reached_iff_not_hasGeneralizedFragment hc p]

/-- Universal best-blocking reachability holds iff `hasGeneralizedFragmentBool hc p = false`. -/
theorem all_stable_bestReached_iff_algo_false
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → BestReachable G p.rank lam mu) ↔
      hasGeneralizedFragmentBool hc p = false := by
  rw [all_stable_bestReached_iff_all_stable_reached hc p,
    all_stable_reached_iff_algo_false hc p]

/-- Computable `Decidable` procedure for universal best-blocking reachability on a finite
2-colored graph. -/
def decidableAllStableBestReached
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    Decidable (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → BestReachable G p.rank lam mu) :=
  decidable_of_iff (hasGeneralizedFragmentBool hc p = false)
    (all_stable_bestReached_iff_algo_false hc p).symm

local instance : Decidable (∀ lam mu : Matching (Fin 7), IsAcceptable G43 lam →
    ¬ IsKStable G43 p43.rank 1 lam → IsKStable G43 p43.rank 1 mu →
    BestReachable G43 p43.rank lam mu) :=
  decidableAllStableBestReached G43_bipartite p43

/-- On `p43`, universal best-blocking reachability fails, certified by kernel `decide`. -/
theorem ex43_not_all_stable_bestReached :
    ¬ (∀ lam mu : Matching (Fin 7), IsAcceptable G43 lam →
      ¬ IsKStable G43 p43.rank 1 lam → IsKStable G43 p43.rank 1 mu →
      BestReachable G43 p43.rank lam mu) := by
  decide

end Roommates.Convergence.FragmentBest
