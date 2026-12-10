import Convergence.FragmentBestCore
import Convergence.FragmentGenConv

/-!
# McVitie-Wilson breakmarriage via best-blocking-pair steps on 2-colored graphs

## What is known
- K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`), Appendix A: the breakmarriage
  operation of McVitie and Wilson, for sides of any sizes and agents that need not be
  acceptable. Its Lemma 2: when breakmarriage for a stable matching `μ` and a firm `f` ends
  with a stable matching `μ'`, a finite sequence of best blocking pairs leads from `μ` with
  the pair of `f` taken away to `μ'`. The theorem of this file is that statement in the model
  of this library, proved again.
- `Convergence.FragmentBestCore`: defines `IsBestBlockingFor`, `BestBlockingStep`, `BestReachable`.
- `Convergence.FragmentGenConv` (`stable_matched_iff`): all `1`-stable matchings have the same set
  of matched agents.

## What is in Lean
- `breakmarriage_bestReach`: on any finite 2-colored graph with strict profile `p`, if `μ` and `τ`
  are `1`-stable, every firm weakly prefers `μ` to `τ`, and `f₀` is a firm with `μ f₀ ≠ τ f₀`,
  then `breakPairMatching μ f₀` reaches a predecessor `M_prev` one `BestBlockingStep` away from a
  `1`-stable matching `μ'` with `μ ≼_F μ' ≼_F τ` and `f₀` strictly worse in `μ'` than in `μ`.

## What is not in Lean
- No explicit proposal-count or step-count bound for `breakmarriage_bestReach` is proved in Lean.

## Limits
- Applies to finite 2-colored simple graphs with strict profiles (`GraphProfile G`) and `k = 1`.
-/

namespace Roommates.Convergence.FragmentBest

open Roommates
open Roommates.Convergence
open Roommates.Convergence.FragmentGen
open Roommates.Convergence.FragmentGenConv

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem worker_duality {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G} {μ τ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) (hτ : IsKStable G p.rank 1 τ)
    (hdom : ∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f (τ.val f)) :
    ∀ w ∈ workers c, p.rank w (τ.val w) ≤ p.rank w (μ.val w) := by
  intro w hw
  by_contra hgt; push_neg at hgt
  have hrτ_le : p.rank w (τ.val w) ≤ p.rank w w := by
    rcases hτ.1 w with hfix | hadj
    · rw [hfix]
    · exact le_of_lt (p.rank_lt_self hadj)
  have hmw : μ.val w ≠ w := fun h => by rw [h] at hgt; omega
  set f := μ.val w
  have hadj : G.Adj w f := (hμ.1 w).resolve_left hmw
  have hcf : f ∈ firms c := by
    have := hc w f hadj; have := mem_workers.mp hw
    exact mem_firms.mpr (by cases hx : c f <;> simp_all)
  have hne : τ.val f ≠ w := fun h => by
    have htw : τ.val w = f := by rw [← h, τ.2 f]
    rw [htw] at hgt; exact lt_irrefl _ hgt
  have hmf : μ.val f = w := μ.2 w
  have hle_f : p.rank f w ≤ p.rank f (τ.val f) := by simpa [hmf] using hdom f hcf
  have hlt_f : p.rank f w < p.rank f (τ.val f) := by
    by_cases htf : τ.val f = f
    · rw [htf]; exact p.rank_lt_self hadj.symm
    · have hadjτ : G.Adj f (τ.val f) := (hτ.1 f).resolve_left htf
      have hrne : p.rank f w ≠ p.rank f (τ.val f) :=
        fun h => hne (p.rank_inj f w (τ.val f) hadj.symm hadjτ h).symm
      omega
  exact hτ.2 f w ⟨hadj.symm, hne, by omega, by omega⟩

private structure BreakState {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (μ τ : Matching α) (f₀ : α)
    (ν : Matching α) (f_cur : α) (r_cur : ℕ) : Prop where
  acc : IsAcceptable G ν
  fcur_firm : f_cur ∈ firms c
  fcur_m : μ.val f_cur ≠ f_cur
  fcur_free : ν.val f_cur = f_cur
  w0_free : ν.val (μ.val f₀) = μ.val f₀
  unmatched_stay : ∀ x : α, μ.val x = x → ν.val x = x
  firm_bounds : ∀ f ∈ firms c, μ.val f ≠ f → f ≠ f_cur →
    ν.val f ≠ f ∧ p.rank f (μ.val f) ≤ p.rank f (ν.val f) ∧
    p.rank f (ν.val f) ≤ p.rank f (τ.val f)
  f0_strict : f₀ ≠ f_cur → p.rank f₀ (μ.val f₀) < p.rank f₀ (ν.val f₀)
  rcur_lo : p.rank f_cur (μ.val f_cur) ≤ r_cur
  rcur_hi : r_cur < p.rank f_cur (τ.val f_cur)
  worker_imp : ∀ w ∈ workers c, μ.val w ≠ w → w ≠ μ.val f₀ →
    ν.val w ≠ w ∧ p.rank w (ν.val w) ≤ p.rank w (μ.val w)
  no_envy_matched : ∀ f ∈ firms c, μ.val f ≠ f → f ≠ f_cur →
    ∀ w : α, G.Adj f w → p.rank f w < p.rank f (ν.val f) →
      (w ≠ μ.val f₀ → p.rank w (ν.val w) < p.rank w f) ∧
      (w = μ.val f₀ → p.rank (μ.val f₀) f₀ ≤ p.rank (μ.val f₀) f)
  no_envy_cur : ∀ w : α, G.Adj f_cur w → p.rank f_cur w ≤ r_cur →
    (w ≠ μ.val f₀ → p.rank w (ν.val w) < p.rank w f_cur) ∧
    (w = μ.val f₀ → p.rank (μ.val f₀) f₀ ≤ p.rank (μ.val f₀) f_cur)

private theorem breakState_init {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G} {μ τ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) (hτ : IsKStable G p.rank 1 τ)
    (hdom : ∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f (τ.val f))
    {f₀ : α} (hf₀ : f₀ ∈ firms c) (hdiff : μ.val f₀ ≠ τ.val f₀) :
    BreakState c p μ τ f₀ (breakPairMatching μ f₀) f₀ (p.rank f₀ (μ.val f₀)) := by
  have hsame := stable_matched_iff hμ hτ
  have hmf₀ : μ.val f₀ ≠ f₀ := by
    intro hfix
    have hfix2 : τ.val f₀ = f₀ := by by_contra h; exact ((hsame f₀).mpr h) hfix
    exact hdiff (hfix.trans hfix2.symm)
  have hτf₀ : τ.val f₀ ≠ f₀ := (hsame f₀).mp hmf₀
  have hcf₀ : c f₀ = true := mem_firms.mp hf₀
  have hcw₀ : c (μ.val f₀) = false := by
    have := hc f₀ (μ.val f₀) ((hμ.1 f₀).resolve_left hmf₀); cases h : c (μ.val f₀) <;> simp_all
  have hlt_f₀ : p.rank f₀ (μ.val f₀) < p.rank f₀ (τ.val f₀) := by
    have hle := hdom f₀ hf₀
    have hadj1 := (hμ.1 f₀).resolve_left hmf₀
    have hadj2 := (hτ.1 f₀).resolve_left hτf₀
    have hrne : p.rank f₀ (μ.val f₀) ≠ p.rank f₀ (τ.val f₀) :=
      fun h => hdiff (p.rank_inj f₀ (μ.val f₀) (τ.val f₀) hadj1 hadj2 h)
    omega
  have hbp_eq : ∀ x : α, x ≠ f₀ → x ≠ μ.val f₀ → (breakPairMatching μ f₀).val x = μ.val x := by
    intro x h1 h2; change breakPairFun μ f₀ x = μ.val x; simp [breakPairFun, h1, h2]
  have hstab_lt : ∀ f w : α, G.Adj f w → p.rank f w < p.rank f (μ.val f) →
      p.rank w (μ.val w) < p.rank w f := by
    intro f w hadj hlt
    have hne : μ.val f ≠ w := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hle : p.rank w (μ.val w) ≤ p.rank w f := by
      by_contra hgt; push_neg at hgt
      exact hμ.2 f w ⟨hadj, hne, by omega, by omega⟩
    have hmw : μ.val w ≠ w := fun h => by rw [h] at hle; have := p.rank_lt_self hadj.symm; omega
    have hadj_w := (hμ.1 w).resolve_left hmw
    have hnew : μ.val w ≠ f := fun h => hne (by rw [← h, μ.2 w])
    have hrne : p.rank w (μ.val w) ≠ p.rank w f :=
      fun h => hnew (p.rank_inj w (μ.val w) f hadj_w hadj.symm h)
    omega
  refine ⟨?_, hf₀, hmf₀, ?_, ?_, ?_, ?_, fun h => (h rfl).elim, le_rfl, hlt_f₀, ?_, ?_, ?_⟩
  · intro x; change breakPairFun μ f₀ x = x ∨ G.Adj x (breakPairFun μ f₀ x)
    unfold breakPairFun; split_ifs; exact Or.inl rfl; exact hμ.1 x
  · change breakPairFun μ f₀ f₀ = f₀; simp [breakPairFun]
  · change breakPairFun μ f₀ (μ.val f₀) = μ.val f₀; simp [breakPairFun]
  · intro x hx; change breakPairFun μ f₀ x = x; unfold breakPairFun; split_ifs; rfl; exact hx
  · intro f hf hmf hne
    have hne_w0 : f ≠ μ.val f₀ := fun h => by
      have := mem_firms.mp hf; rw [h, hcw₀] at this; exact Bool.noConfusion this
    rw [hbp_eq f hne hne_w0]
    exact ⟨hmf, le_rfl, hdom f hf⟩
  · intro w hw hmw hne_w0
    have hne_f0 : w ≠ f₀ := fun h => by
      have := mem_workers.mp hw; rw [h, hcf₀] at this; exact Bool.noConfusion this
    rw [hbp_eq w hne_f0 hne_w0]
    exact ⟨hmw, le_rfl⟩
  · intro f hf hmf hne w hadj hlt
    have hne_w0 : f ≠ μ.val f₀ := fun h => by
      have := mem_firms.mp hf; rw [h, hcw₀] at this; exact Bool.noConfusion this
    rw [hbp_eq f hne hne_w0] at hlt
    have hlt_w := hstab_lt f w hadj hlt
    have hne_wf0 : w ≠ f₀ := fun h => by
      have h1 := hc f w hadj; have h2 := mem_firms.mp hf; rw [h, hcf₀, h2] at h1; exact h1 rfl
    refine ⟨fun hnw => ?_, fun heq => ?_⟩
    · rw [hbp_eq w hne_wf0 hnw]; exact hlt_w
    · subst w; rw [μ.2 f₀] at hlt_w; omega
  · intro w hadj hle
    have hne_wf0 : w ≠ f₀ := G.ne_of_adj hadj.symm
    refine ⟨fun hnw => ?_, fun heq => by subst w; exact le_rfl⟩
    have hadj0 := (hμ.1 f₀).resolve_left hmf₀
    have hrne : p.rank f₀ w ≠ p.rank f₀ (μ.val f₀) :=
      fun h => hnw (p.rank_inj f₀ w (μ.val f₀) hadj hadj0 h)
    have hlt_w := hstab_lt f₀ w hadj (by omega)
    rw [hbp_eq w hne_wf0 hnw]; exact hlt_w

private theorem breakState_choose_worker {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G} {μ τ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) (hτ : IsKStable G p.rank 1 τ)
    (hdom : ∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f (τ.val f))
    {f₀ : α} (hf₀ : f₀ ∈ firms c) (hdiff : μ.val f₀ ≠ τ.val f₀)
    {ν : Matching α} {f_cur : α} {r_cur : ℕ}
    (hs : BreakState c p μ τ f₀ ν f_cur r_cur) :
    ∃ w : α, w ∈ workers c ∧ G.Adj f_cur w ∧ r_cur < p.rank f_cur w ∧
      p.rank f_cur w ≤ p.rank f_cur (τ.val f_cur) ∧ μ.val w ≠ w ∧
      (w ≠ μ.val f₀ → p.rank w f_cur < p.rank w (ν.val w)) ∧
      (w = μ.val f₀ → p.rank (μ.val f₀) f_cur < p.rank (μ.val f₀) f₀) ∧
      (∀ w' : α, G.Adj f_cur w' → r_cur < p.rank f_cur w' → p.rank f_cur w' < p.rank f_cur w →
        (w' ≠ μ.val f₀ → p.rank w' (ν.val w') < p.rank w' f_cur) ∧
        (w' = μ.val f₀ → p.rank (μ.val f₀) f₀ ≤ p.rank (μ.val f₀) f_cur)) ∧
      IsBestBlockingFor G p.rank ν w f_cur := by
  classical
  have hsame := stable_matched_iff hμ hτ
  have hmf₀ : μ.val f₀ ≠ f₀ := by
    intro hfix; exact hdiff (hfix.trans (by by_contra h; exact ((hsame f₀).mpr (Ne.symm h)) hfix))
  have hcw₀ : μ.val f₀ ∈ workers c := by
    have h1 := hc f₀ (μ.val f₀) ((hμ.1 f₀).resolve_left hmf₀); have h2 := mem_firms.mp hf₀
    exact mem_workers.mpr (by cases h : c (μ.val f₀) <;> simp_all)
  let Acc : α → Prop := fun w => G.Adj f_cur w ∧ r_cur < p.rank f_cur w ∧
    ((w ≠ μ.val f₀ ∧ p.rank w f_cur < p.rank w (ν.val w)) ∨
     (w = μ.val f₀ ∧ p.rank (μ.val f₀) f_cur < p.rank (μ.val f₀) f₀))
  have hτ_acc : Acc (τ.val f_cur) := by
    have hτm : τ.val f_cur ≠ f_cur := (hsame f_cur).mp hs.fcur_m
    have hadj_τ : G.Adj f_cur (τ.val f_cur) := (hτ.1 f_cur).resolve_left hτm
    refine ⟨hadj_τ, hs.rcur_hi, ?_⟩
    by_cases htw0 : τ.val f_cur = μ.val f₀
    · right
      have hne_f : f_cur ≠ f₀ := fun h => hdiff (by rw [h] at htw0; exact htw0.symm)
      have hdu := worker_duality hc hμ hτ hdom (μ.val f₀) hcw₀
      have hτw0 : τ.val (μ.val f₀) = f_cur := by rw [← htw0, τ.2 f_cur]
      rw [hτw0, μ.2 f₀] at hdu
      have hadj0 : G.Adj (μ.val f₀) f₀ := ((hμ.1 f₀).resolve_left hmf₀).symm
      have hrne : p.rank (μ.val f₀) f_cur ≠ p.rank (μ.val f₀) f₀ :=
        fun h => hne_f (p.rank_inj (μ.val f₀) f_cur f₀ (htw0 ▸ hadj_τ.symm) hadj0 h)
      exact ⟨htw0, by omega⟩
    · left; refine ⟨htw0, ?_⟩
      set wτ := τ.val f_cur
      have hcwτ : wτ ∈ workers c := by
        have h1 := hc f_cur wτ hadj_τ; have h2 := mem_firms.mp hs.fcur_firm
        exact mem_workers.mpr (by cases h : c wτ <;> simp_all)
      have hmwτ : μ.val wτ ≠ wτ := (hsame wτ).mpr (fun h => hτm (by rw [← h, τ.2 f_cur]))
      have hνwτ := (hs.worker_imp wτ hcwτ hmwτ htw0).1
      set g := ν.val wτ
      have hadj_g : G.Adj wτ g := (hs.acc wτ).resolve_left hνwτ
      have hg_firm : g ∈ firms c := by
        have h1 := hc wτ g hadj_g; have h2 := mem_workers.mp hcwτ
        exact mem_firms.mpr (by cases h : c g <;> simp_all)
      have hmg : μ.val g ≠ g := fun h => hνwτ (by rw [← ν.2 wτ]; exact (hs.unmatched_stay g h).symm)
      have hgf : g ≠ f_cur := fun h => hνwτ (by
        have h1 : ν.val g = wτ := ν.2 wτ; rw [h, hs.fcur_free] at h1; exact h.trans h1)
      have hgb := hs.firm_bounds g hg_firm hmg hgf
      by_contra hle; push_neg at hle
      have hrne_w : p.rank wτ g ≠ p.rank wτ f_cur :=
        fun h => hgf (p.rank_inj wτ g f_cur hadj_g hadj_τ.symm h)
      have hlt_w : p.rank wτ g < p.rank wτ (τ.val wτ) := by rw [τ.2 f_cur]; omega
      have hne_gw : τ.val g ≠ wτ := fun h => hgf (τ.val.injective h)
      have hlt_g : p.rank g wτ < p.rank g (τ.val g) := by
        have hνg : ν.val g = wτ := ν.2 wτ
        have hle_g : p.rank g wτ ≤ p.rank g (τ.val g) := by simpa [hνg] using hgb.2.2
        have hτg : τ.val g ≠ g := (hsame g).mp hmg
        have hrne_g : p.rank g wτ ≠ p.rank g (τ.val g) :=
          fun h => hne_gw (p.rank_inj g wτ (τ.val g) hadj_g.symm ((hτ.1 g).resolve_left hτg) h).symm
        omega
      exact hτ.2 g wτ ⟨hadj_g.symm, hne_gw, by omega, by omega⟩
  let S := Finset.univ.filter Acc
  have hSne : S.Nonempty := ⟨τ.val f_cur, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_acc⟩⟩
  obtain ⟨w, hwS, hmin⟩ := Finset.exists_min_image S (fun u => p.rank f_cur u) hSne
  rcases (Finset.mem_filter.mp hwS).2 with ⟨hadj_w, hgt_r, hacc_w⟩
  have hcw : w ∈ workers c := by
    have h1 := hc f_cur w hadj_w; have h2 := mem_firms.mp hs.fcur_firm
    exact mem_workers.mpr (by cases h : c w <;> simp_all)
  have hle_τ : p.rank f_cur w ≤ p.rank f_cur (τ.val f_cur) :=
    hmin (τ.val f_cur) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_acc⟩)
  have hmw : μ.val w ≠ w := by
    intro hfix
    have hτw : τ.val w = w := by by_contra h; exact ((hsame w).mpr h) hfix
    have hτm : τ.val f_cur ≠ f_cur := (hsame f_cur).mp hs.fcur_m
    have hne_wτ : w ≠ τ.val f_cur := fun h => hτm (by
      have h1 : τ.val (τ.val f_cur) = f_cur := τ.2 f_cur; rw [← h, hτw] at h1; exact h.symm.trans h1)
    have hrne : p.rank f_cur w ≠ p.rank f_cur (τ.val f_cur) :=
      fun h => hne_wτ (p.rank_inj f_cur w (τ.val f_cur) hadj_w ((hτ.1 f_cur).resolve_left hτm) h)
    have hlt_w : p.rank w f_cur < p.rank w (τ.val w) := by rw [hτw]; exact p.rank_lt_self hadj_w.symm
    exact hτ.2 f_cur w ⟨hadj_w, hne_wτ.symm, by omega, by omega⟩
  have hlt_nw : w ≠ μ.val f₀ → p.rank w f_cur < p.rank w (ν.val w) := fun hne => by
    rcases hacc_w with ⟨_, h⟩ | ⟨heq, _⟩; exact h; exact (hne heq).elim
  have hlt_w0 : w = μ.val f₀ → p.rank (μ.val f₀) f_cur < p.rank (μ.val f₀) f₀ := fun heq => by
    rcases hacc_w with ⟨hne, _⟩ | ⟨_, h⟩; exact (hne heq).elim; exact h
  have hmin_prop : ∀ w' : α, G.Adj f_cur w' → r_cur < p.rank f_cur w' →
      p.rank f_cur w' < p.rank f_cur w →
      (w' ≠ μ.val f₀ → p.rank w' (ν.val w') < p.rank w' f_cur) ∧
      (w' = μ.val f₀ → p.rank (μ.val f₀) f₀ ≤ p.rank (μ.val f₀) f_cur) := by
    intro w' hadj' hgt' hlt'
    have hnotS : ¬ Acc w' := fun ha =>
      not_le_of_gt hlt' (hmin w' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have hle' : p.rank w' (ν.val w') ≤ p.rank w' f_cur := by
        by_contra h; push_neg at h; exact hnotS ⟨hadj', hgt', Or.inl ⟨hne, h⟩⟩
      have hνw' : ν.val w' ≠ w' := fun h => by rw [h] at hle'; have := p.rank_lt_self hadj'.symm; omega
      have hne_f : ν.val w' ≠ f_cur := fun h => hνw' (by
        have h1 : ν.val (ν.val w') = w' := ν.2 w'; rw [h, hs.fcur_free] at h1; exact h.trans h1)
      have hrne : p.rank w' (ν.val w') ≠ p.rank w' f_cur :=
        fun h => hne_f (p.rank_inj w' (ν.val w') f_cur ((hs.acc w').resolve_left hνw') hadj'.symm h)
      omega
    · by_contra h; push_neg at h; exact hnotS ⟨hadj', hgt', Or.inr ⟨heq, h⟩⟩
  have hbp : IsKBlockingPair G p.rank 1 ν w f_cur := by
    refine ⟨hadj_w.symm, fun h => (G.ne_of_adj hadj_w) (by rw [← hs.fcur_free, ← h, ν.2 w]), ?_, ?_⟩
    · by_cases hw0 : w = μ.val f₀
      · rw [hw0, hs.w0_free]; have := p.rank_lt_self (hw0 ▸ hadj_w.symm); omega
      · have := hlt_nw hw0; omega
    · rw [hs.fcur_free]; have := p.rank_lt_self hadj_w; omega
  have hbest : IsBestBlockingFor G p.rank ν w f_cur := by
    refine ⟨hbp, fun g hbg => ?_⟩
    by_cases hgf : g = f_cur
    · subst g; exact le_rfl
    · have hcg : g ∈ firms c := by
        have h1 := hc w g hbg.1; have h2 := mem_workers.mp hcw
        exact mem_firms.mpr (by cases h : c g <;> simp_all)
      by_cases hmg : μ.val g = g
      · have hle_w : p.rank w (μ.val w) ≤ p.rank w g := by
          by_contra hgt; push_neg at hgt
          have hne_wg : μ.val w ≠ g := fun h => (G.ne_of_adj hbg.1.symm) (by
            have h1 : μ.val g = w := by rw [← h, μ.2 w]
            exact hmg.symm.trans h1)
          exact hμ.2 w g ⟨hbg.1, hne_wg, by omega, by rw [hmg]; have := p.rank_lt_self hbg.1.symm; omega⟩
        by_cases hw0 : w = μ.val f₀
        · subst w; rw [μ.2 f₀] at hle_w; have := hlt_w0 rfl; omega
        · have h1 := hlt_nw hw0; have h2 := (hs.worker_imp w hcw hmw hw0).2; omega
      · have hlt_g : p.rank g w < p.rank g (ν.val g) := by have := hbg.2.2.2; omega
        have hne_m := hs.no_envy_matched g hcg hmg hgf w hbg.1.symm hlt_g
        by_cases hw0 : w = μ.val f₀
        · subst w; have h1 := hlt_w0 rfl; have h2 := hne_m.2 rfl; omega
        · have h1 := hlt_nw hw0; have h2 := hne_m.1 hw0; omega
  exact ⟨w, hcw, hadj_w, hgt_r, hle_τ, hmw, hlt_nw, hlt_w0, hmin_prop, hbest⟩

private theorem breakState_term {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G} {μ τ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) (hτ : IsKStable G p.rank 1 τ)
    {f₀ : α} (hf₀ : f₀ ∈ firms c)
    {ν : Matching α} {f_cur : α} {r_cur : ℕ}
    (hs : BreakState c p μ τ f₀ ν f_cur r_cur)
    (hadj_w0 : G.Adj f_cur (μ.val f₀)) (hgt_r : r_cur < p.rank f_cur (μ.val f₀))
    (hle_τ : p.rank f_cur (μ.val f₀) ≤ p.rank f_cur (τ.val f_cur))
    (hlt_w0 : p.rank (μ.val f₀) f_cur < p.rank (μ.val f₀) f₀)
    (hmin_prop : ∀ w' : α, G.Adj f_cur w' → r_cur < p.rank f_cur w' →
      p.rank f_cur w' < p.rank f_cur (μ.val f₀) →
      (w' ≠ μ.val f₀ → p.rank w' (ν.val w') < p.rank w' f_cur) ∧
      (w' = μ.val f₀ → p.rank (μ.val f₀) f₀ ≤ p.rank (μ.val f₀) f_cur))
    (hbest : IsBestBlockingFor G p.rank ν (μ.val f₀) f_cur) :
    let ν' := blockingMove ν (G.ne_of_adj hbest.1.1) hbest.1.2.1
    BestBlockingStep G p.rank ν ν' ∧ IsKStable G p.rank 1 ν' ∧
      (∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f (ν'.val f) ∧
        p.rank f (ν'.val f) ≤ p.rank f (τ.val f)) ∧
      p.rank f₀ (μ.val f₀) < p.rank f₀ (ν'.val f₀) := by
  intro ν'
  have hstep : BestBlockingStep G p.rank ν ν' := ⟨hs.acc, μ.val f₀, f_cur, Or.inl hbest, rfl⟩
  have hfw : μ.val f₀ ≠ f_cur := G.ne_of_adj hbest.1.1
  have hν'_fcur : ν'.val f_cur = μ.val f₀ := blockingMove_apply_right ν hfw hbest.1.2.1
  have hν'_w0 : ν'.val (μ.val f₀) = f_cur := blockingMove_apply_left ν hfw hbest.1.2.1
  have hν'_other : ∀ x : α, x ≠ μ.val f₀ → x ≠ f_cur → ν'.val x = ν.val x := fun x h1 h2 =>
    blockingMove_apply_other ν hfw hbest.1.2.1 h1 h2 (by rwa [hs.w0_free]) (by rwa [hs.fcur_free])
  have hf₀_ne : f₀ ≠ f_cur := fun h => by subst h; exact lt_irrefl _ hlt_w0
  have hcw0 : c (μ.val f₀) = false := by
    have h1 := hc f_cur (μ.val f₀) hadj_w0; have h2 := mem_firms.mp hs.fcur_firm
    cases h : c (μ.val f₀) <;> simp_all
  have hstab : IsKStable G p.rank 1 ν' := by
    refine ⟨hstep.isAcceptable_right, fun i j hb => ?_⟩
    have horient : ∃ g w : α, g ∈ firms c ∧ w ∈ workers c ∧ IsKBlockingPair G p.rank 1 ν' g w := by
      cases hci : c i
      · have hcj : c j = true := by have := hc i j hb.1; cases h : c j <;> simp_all
        exact ⟨j, i, mem_firms.mpr hcj, mem_workers.mpr hci,
          ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, ν'.2 j]), hb.2.2.2, hb.2.2.1⟩⟩
      · have hcj : c j = false := by have := hc i j hb.1; cases h : c j <;> simp_all
        exact ⟨i, j, mem_firms.mpr hci, mem_workers.mpr hcj, hb⟩
    rcases horient with ⟨g, w, hg, hw, hbg⟩
    have hgw0 : g ≠ μ.val f₀ := fun h => by
      have := mem_firms.mp hg; rw [h, hcw0] at this; exact Bool.noConfusion this
    have hwfcur : w ≠ f_cur := fun h => by
      have h1 := mem_workers.mp hw; have h2 := mem_firms.mp hs.fcur_firm
      rw [h, h2] at h1; exact Bool.noConfusion h1
    by_cases hmg : μ.val g = g
    · have hne_gf : g ≠ f_cur := fun h => hs.fcur_m (h ▸ hmg)
      have hle_w : p.rank w (μ.val w) ≤ p.rank w g := by
        by_contra hgt; push_neg at hgt
        have hne_wg : μ.val w ≠ g := fun h => (G.ne_of_adj hbg.1.symm) (by
          have h1 : μ.val g = w := by rw [← h, μ.2 w]
          exact h1.symm.trans hmg)
        exact hμ.2 w g ⟨hbg.1.symm, hne_wg, by omega, by rw [hmg]; have := p.rank_lt_self hbg.1; omega⟩
      have hmw : μ.val w ≠ w := fun h => by rw [h] at hle_w; have := p.rank_lt_self hbg.1.symm; omega
      have himp : p.rank w (ν'.val w) ≤ p.rank w (μ.val w) := by
        by_cases hw0 : w = μ.val f₀
        · subst w; rw [hν'_w0, μ.2 f₀]; omega
        · rw [hν'_other w hw0 hwfcur]; exact (hs.worker_imp w hw hmw hw0).2
      have := hbg.2.2.2; omega
    · by_cases hgf : g = f_cur
      · subst g
        have hlt_f : p.rank f_cur w < p.rank f_cur (μ.val f₀) := by
          have := hbg.2.2.1; rw [hν'_fcur] at this; omega
        have hw0 : w ≠ μ.val f₀ := fun h => by rw [h] at hlt_f; exact lt_irrefl _ hlt_f
        have hν'w : ν'.val w = ν.val w := hν'_other w hw0 hwfcur
        have hlt_w : p.rank w (ν.val w) < p.rank w f_cur := by
          by_cases hr : p.rank f_cur w ≤ r_cur
          · exact (hs.no_envy_cur w hbg.1 hr).1 hw0
          · push_neg at hr; exact (hmin_prop w hbg.1 hr hlt_f).1 hw0
        have := hbg.2.2.2; rw [hν'w] at this; omega
      · have hν'g : ν'.val g = ν.val g := hν'_other g hgw0 hgf
        have hlt_g : p.rank g w < p.rank g (ν.val g) := by have := hbg.2.2.1; rw [hν'g] at this; omega
        have hne_m := hs.no_envy_matched g hg hmg hgf w hbg.1 hlt_g
        by_cases hw0 : w = μ.val f₀
        · subst w; have h1 := hne_m.2 rfl; have h2 := hbg.2.2.2; rw [hν'_w0] at h2; omega
        · have h1 := hne_m.1 hw0; have h2 := hbg.2.2.2; rw [hν'_other w hw0 hwfcur] at h2; omega
  refine ⟨hstep, hstab, ?_, ?_⟩
  · intro f hf
    have hfw0 : f ≠ μ.val f₀ := fun h => by
      have := mem_firms.mp hf; rw [h, hcw0] at this; exact Bool.noConfusion this
    by_cases hff : f = f_cur
    · subst f; rw [hν'_fcur]; exact ⟨le_trans hs.rcur_lo (le_of_lt hgt_r), hle_τ⟩
    · rw [hν'_other f hfw0 hff]
      by_cases hmf : μ.val f = f
      · have hτf : τ.val f = f := by
          by_contra h; exact ((stable_matched_iff hμ hτ f).mpr h) hmf
        rw [hs.unmatched_stay f hmf, hmf, hτf]; exact ⟨le_rfl, le_rfl⟩
      · exact ⟨(hs.firm_bounds f hf hmf hff).2.1, (hs.firm_bounds f hf hmf hff).2.2⟩
  · have hf₀w0 : f₀ ≠ μ.val f₀ := fun h => by
      have := mem_firms.mp hf₀; rw [h, hcw0] at this; exact Bool.noConfusion this
    rw [hν'_other f₀ hf₀w0 hf₀_ne]
    exact hs.f0_strict hf₀_ne

private def matchedWorkerRankSum {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (μ ν : Matching α) : ℕ :=
  ∑ w ∈ (workers c).filter (fun w => μ.val w ≠ w), p.rank w (ν.val w)

private theorem breakState_cont {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G} {μ τ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) (hτ : IsKStable G p.rank 1 τ)
    {f₀ : α} (hf₀ : f₀ ∈ firms c) (hmf₀ : μ.val f₀ ≠ f₀)
    {ν : Matching α} {f_cur : α} {r_cur : ℕ}
    (hs : BreakState c p μ τ f₀ ν f_cur r_cur)
    {w : α} (hcw : w ∈ workers c) (hadj_w : G.Adj f_cur w)
    (hgt_r : r_cur < p.rank f_cur w) (hle_τ : p.rank f_cur w ≤ p.rank f_cur (τ.val f_cur))
    (hmw : μ.val w ≠ w) (hw0 : w ≠ μ.val f₀)
    (hlt_nw : p.rank w f_cur < p.rank w (ν.val w))
    (hmin_prop : ∀ w' : α, G.Adj f_cur w' → r_cur < p.rank f_cur w' →
      p.rank f_cur w' < p.rank f_cur w →
      (w' ≠ μ.val f₀ → p.rank w' (ν.val w') < p.rank w' f_cur) ∧
      (w' = μ.val f₀ → p.rank (μ.val f₀) f₀ ≤ p.rank (μ.val f₀) f_cur))
    (hbest : IsBestBlockingFor G p.rank ν w f_cur) :
    let ν' := blockingMove ν (G.ne_of_adj hbest.1.1) hbest.1.2.1
    BestBlockingStep G p.rank ν ν' ∧
      BreakState c p μ τ f₀ ν' (ν.val w) (p.rank (ν.val w) w) ∧
      matchedWorkerRankSum c p μ ν' < matchedWorkerRankSum c p μ ν := by
  intro ν'
  have hstep : BestBlockingStep G p.rank ν ν' := ⟨hs.acc, w, f_cur, Or.inl hbest, rfl⟩
  have hwf : w ≠ f_cur := G.ne_of_adj hbest.1.1
  set f_new := ν.val w
  have hfnew_ne_w : f_new ≠ w := (hs.worker_imp w hcw hmw hw0).1
  have hadj_fn : G.Adj w f_new := (hs.acc w).resolve_left hfnew_ne_w
  have hfnew_firm : f_new ∈ firms c := by
    have h1 := hc w f_new hadj_fn; have h2 := mem_workers.mp hcw
    exact mem_firms.mpr (by cases h : c f_new <;> simp_all)
  have hfnew_m : μ.val f_new ≠ f_new := fun h =>
    hfnew_ne_w (by rw [← ν.2 w]; exact (hs.unmatched_stay f_new h).symm)
  have hfnew_ne_fcur : f_new ≠ f_cur := fun h =>
    hfnew_ne_w (by have h1 : ν.val f_new = w := ν.2 w; rw [h, hs.fcur_free] at h1; exact h.trans h1)
  have hν'_w : ν'.val w = f_cur := blockingMove_apply_left ν hwf hbest.1.2.1
  have hν'_fcur : ν'.val f_cur = w := blockingMove_apply_right ν hwf hbest.1.2.1
  have hν'_fnew : ν'.val f_new = f_new := by
    change blockingMoveFun ν w f_cur f_new = f_new
    simp [blockingMoveFun, hfnew_ne_w, hfnew_ne_fcur, f_new]
  have hν'_other : ∀ x : α, x ≠ w → x ≠ f_cur → x ≠ f_new → ν'.val x = ν.val x := fun x h1 h2 h3 =>
    blockingMove_apply_other ν hwf hbest.1.2.1 h1 h2 h3 (by rwa [hs.fcur_free])
  have hw'_other : ∀ w' : α, c w' = false → w' ≠ w → ν'.val w' = ν.val w' := fun w' hcw' hne =>
    hν'_other w' hne
      (fun h => by have := mem_firms.mp hs.fcur_firm; rw [← h, hcw'] at this; exact Bool.noConfusion this)
      (fun h => by have := mem_firms.mp hfnew_firm; rw [← h, hcw'] at this; exact Bool.noConfusion this)
  have hw'_imp : ∀ w' : α, c w' = false → p.rank w' (ν'.val w') ≤ p.rank w' (ν.val w') := fun w' hcw' => by
    by_cases hne : w' = w
    · subst w'; rw [hν'_w]; exact le_of_lt hlt_nw
    · rw [hw'_other w' hcw' hne]
  have hfb_fn := hs.firm_bounds f_new hfnew_firm hfnew_m hfnew_ne_fcur
  have hν_fn : ν.val f_new = w := ν.2 w
  have hrcur_hi : p.rank f_new w < p.rank f_new (τ.val f_new) := by
    have hle : p.rank f_new w ≤ p.rank f_new (τ.val f_new) := by simpa [hν_fn] using hfb_fn.2.2
    have hne_w : w ≠ τ.val f_new := by
      intro heq
      have hτw : τ.val w = f_new := by rw [heq, τ.2 f_new]
      have hτfcur_m : τ.val f_cur ≠ f_cur := (stable_matched_iff hμ hτ f_cur).mp hs.fcur_m
      have hne_τ : τ.val f_cur ≠ w := fun h => hfnew_ne_fcur (by rw [← hτw, ← h, τ.2 f_cur])
      have hrne : p.rank f_cur w ≠ p.rank f_cur (τ.val f_cur) :=
        fun h => hne_τ (p.rank_inj f_cur w (τ.val f_cur) hadj_w ((hτ.1 f_cur).resolve_left hτfcur_m) h).symm
      exact hτ.2 f_cur w ⟨hadj_w, hne_τ, by omega, by rw [hτw]; exact hlt_nw⟩
    have hτfn_m : τ.val f_new ≠ f_new := (stable_matched_iff hμ hτ f_new).mp hfnew_m
    have hrne : p.rank f_new w ≠ p.rank f_new (τ.val f_new) :=
      fun h => hne_w (p.rank_inj f_new w (τ.val f_new) hadj_fn.symm ((hτ.1 f_new).resolve_left hτfn_m) h)
    omega
  have hcw0 : c (μ.val f₀) = false := by
    have h1 := hc f₀ (μ.val f₀) ((hμ.1 f₀).resolve_left hmf₀); have h2 := mem_firms.mp hf₀
    cases h : c (μ.val f₀) <;> simp_all
  refine ⟨hstep, ?_, ?_⟩
  · refine ⟨hstep.isAcceptable_right, hfnew_firm, hfnew_m, hν'_fnew, ?_, ?_, ?_, ?_,
        by simpa [hν_fn] using hfb_fn.2.1, hrcur_hi, ?_, ?_, ?_⟩
    · rw [hw'_other (μ.val f₀) hcw0 hw0.symm]; exact hs.w0_free
    · intro x hx
      rw [hν'_other x (fun h => hmw (h ▸ hx)) (fun h => hs.fcur_m (h ▸ hx)) (fun h => hfnew_m (h ▸ hx))]
      exact hs.unmatched_stay x hx
    · intro f hf hmf hne_fn
      by_cases hff : f = f_cur
      · subst f; rw [hν'_fcur]
        exact ⟨hwf, le_trans hs.rcur_lo (le_of_lt hgt_r), hle_τ⟩
      · have hfw' : f ≠ w := fun h => by
          have := mem_firms.mp hf; have h2 := mem_workers.mp hcw; rw [h, h2] at this; exact Bool.noConfusion this
        rw [hν'_other f hfw' hff hne_fn]
        exact hs.firm_bounds f hf hmf hff
    · intro hf₀_ne_fn
      by_cases hff : f₀ = f_cur
      · subst f₀; rw [hν'_fcur]; exact lt_of_le_of_lt hs.rcur_lo hgt_r
      · have hf₀w : f₀ ≠ w := fun h => by
          have := mem_firms.mp hf₀; have h2 := mem_workers.mp hcw; rw [h, h2] at this; exact Bool.noConfusion this
        rw [hν'_other f₀ hf₀w hff hf₀_ne_fn]; exact hs.f0_strict hff
    · intro w' hw' hmw' hw'0
      by_cases heq : w' = w
      · subst w'; rw [hν'_w]; exact ⟨hwf.symm, le_trans (le_of_lt hlt_nw) (hs.worker_imp w hcw hmw hw0).2⟩
      · rw [hw'_other w' (mem_workers.mp hw') heq]; exact hs.worker_imp w' hw' hmw' hw'0
    · intro f hf hmf hne_fn w' hadj' hlt'
      have hcw' : c w' = false := by
        have h1 := hc f w' hadj'; have h2 := mem_firms.mp hf; cases h : c w' <;> simp_all
      by_cases hff : f = f_cur
      · subst f; rw [hν'_fcur] at hlt'
        by_cases hr : p.rank f_cur w' ≤ r_cur
        · have hne := hs.no_envy_cur w' hadj' hr
          exact ⟨fun h => lt_of_le_of_lt (hw'_imp w' hcw') (hne.1 h), hne.2⟩
        · push_neg at hr
          have hne := hmin_prop w' hadj' hr hlt'
          exact ⟨fun h => lt_of_le_of_lt (hw'_imp w' hcw') (hne.1 h), hne.2⟩
      · have hfw' : f ≠ w := fun h => by
          have := mem_firms.mp hf; have h2 := mem_workers.mp hcw; rw [h, h2] at this; exact Bool.noConfusion this
        rw [hν'_other f hfw' hff hne_fn] at hlt'
        have hne := hs.no_envy_matched f hf hmf hff w' hadj' hlt'
        exact ⟨fun h => lt_of_le_of_lt (hw'_imp w' hcw') (hne.1 h), hne.2⟩
    · intro w' hadj' hle'
      have hcw' : c w' = false := by
        have h1 := hc f_new w' hadj'; have h2 := mem_firms.mp hfnew_firm; cases h : c w' <;> simp_all
      by_cases heq : w' = w
      · subst w'; refine ⟨fun _ => by rw [hν'_w]; exact hlt_nw, fun h => (hw0 h).elim⟩
      · have hrne : p.rank f_new w' ≠ p.rank f_new w :=
          fun h => heq (p.rank_inj f_new w' w hadj' hadj_fn.symm h)
        have hlt' : p.rank f_new w' < p.rank f_new (ν.val f_new) := by rw [hν_fn]; omega
        have hne := hs.no_envy_matched f_new hfnew_firm hfnew_m hfnew_ne_fcur w' hadj' hlt'
        exact ⟨fun h => lt_of_le_of_lt (hw'_imp w' hcw') (hne.1 h), hne.2⟩
  · apply Finset.sum_lt_sum
    · intro w' hw'
      exact hw'_imp w' (mem_workers.mp (Finset.mem_filter.mp hw').1)
    · exact ⟨w, Finset.mem_filter.mpr ⟨hcw, hmw⟩, by rw [hν'_w]; exact hlt_nw⟩

private theorem breakState_run {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G} {μ τ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) (hτ : IsKStable G p.rank 1 τ)
    (hdom : ∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f (τ.val f))
    {f₀ : α} (hf₀ : f₀ ∈ firms c) (hdiff : μ.val f₀ ≠ τ.val f₀) (hmf₀ : μ.val f₀ ≠ f₀) :
    ∀ k : ℕ, ∀ {ν : Matching α} {f_cur : α} {r_cur : ℕ},
      matchedWorkerRankSum c p μ ν ≤ k →
      BreakState c p μ τ f₀ ν f_cur r_cur →
      ∃ M_prev μ' : Matching α,
        BestReachable G p.rank ν M_prev ∧
        BestBlockingStep G p.rank M_prev μ' ∧
        IsKStable G p.rank 1 μ' ∧
        (∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f (μ'.val f) ∧
          p.rank f (μ'.val f) ≤ p.rank f (τ.val f)) ∧
        p.rank f₀ (μ.val f₀) < p.rank f₀ (μ'.val f₀) := by
  intro k
  induction k with
  | zero =>
    intro ν f_cur r_cur hle hs
    rcases breakState_choose_worker hc hμ hτ hdom hf₀ hdiff hs with
      ⟨w, hcw, hadj_w, hgt_r, hle_τ, hmw, hlt_nw_fn, hlt_w0_fn, hmin_prop, hbest⟩
    by_cases hw0 : w = μ.val f₀
    · subst w
      rcases breakState_term hc hμ hτ hf₀ hs hadj_w hgt_r hle_τ (hlt_w0_fn rfl) hmin_prop hbest with
        ⟨hstep, hstab, hfb, hf0_lt⟩
      exact ⟨ν, _, Relation.ReflTransGen.refl, hstep, hstab, hfb, hf0_lt⟩
    · rcases breakState_cont hc hμ hτ hf₀ hmf₀ hs hcw hadj_w hgt_r hle_τ hmw hw0 (hlt_nw_fn hw0) hmin_prop hbest with
        ⟨_, _, hlt_sum⟩
      omega
  | succ k ih =>
    intro ν f_cur r_cur hle hs
    rcases breakState_choose_worker hc hμ hτ hdom hf₀ hdiff hs with
      ⟨w, hcw, hadj_w, hgt_r, hle_τ, hmw, hlt_nw_fn, hlt_w0_fn, hmin_prop, hbest⟩
    by_cases hw0 : w = μ.val f₀
    · subst w
      rcases breakState_term hc hμ hτ hf₀ hs hadj_w hgt_r hle_τ (hlt_w0_fn rfl) hmin_prop hbest with
        ⟨hstep, hstab, hfb, hf0_lt⟩
      exact ⟨ν, _, Relation.ReflTransGen.refl, hstep, hstab, hfb, hf0_lt⟩
    · rcases breakState_cont hc hμ hτ hf₀ hmf₀ hs hcw hadj_w hgt_r hle_τ hmw hw0 (hlt_nw_fn hw0) hmin_prop hbest with
        ⟨hstep, hs', hlt_sum⟩
      rcases ih (by omega : matchedWorkerRankSum c p μ _ ≤ k) hs' with
        ⟨M_prev, μ', hreach, hstep', hstab, hfb, hf0_lt⟩
      exact ⟨M_prev, μ', Relation.ReflTransGen.head hstep hreach, hstep', hstab, hfb, hf0_lt⟩

/-- McVitie-Wilson breakmarriage via best-blocking-pair steps: starting from `breakPairMatching μ f₀`
for a stable matching `μ ≼_F τ` with `μ(f₀) ≠ τ(f₀)`, a sequence of best-blocking-pair steps reaches
a stable matching `μ'` with `μ ≼_F μ' ≼_F τ` and `f₀` strictly worse off than in `μ`, recording the
immediate best-blocking predecessor `M_prev`. -/
theorem breakmarriage_bestReach {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G} {μ τ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) (hτ : IsKStable G p.rank 1 τ)
    (hdom : ∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f (τ.val f))
    {f₀ : α} (hf₀ : f₀ ∈ firms c) (hdiff : μ.val f₀ ≠ τ.val f₀) :
    ∃ M_prev μ' : Matching α,
      BestReachable G p.rank (breakPairMatching μ f₀) M_prev ∧
      BestBlockingStep G p.rank M_prev μ' ∧
      IsKStable G p.rank 1 μ' ∧
      (∀ f ∈ firms c, p.rank f (μ.val f) ≤ p.rank f (μ'.val f) ∧
        p.rank f (μ'.val f) ≤ p.rank f (τ.val f)) ∧
      p.rank f₀ (μ.val f₀) < p.rank f₀ (μ'.val f₀) := by
  have hmf₀ : μ.val f₀ ≠ f₀ := fun h => hdiff (by
    have hτf : τ.val f₀ = f₀ := by by_contra h'; exact ((stable_matched_iff hμ hτ f₀).mpr h') h
    exact h.trans hτf.symm)
  exact breakState_run hc hμ hτ hdom hf₀ hdiff hmf₀
    (matchedWorkerRankSum c p μ (breakPairMatching μ f₀)) le_rfl
    (breakState_init hc hμ hτ hdom hf₀ hdiff)

end Roommates.Convergence.FragmentBest
