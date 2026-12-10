import Convergence.FragmentGenStrictSound

/-!
# The computed test for a generalized fragment is complete: the condition holds exactly when the Boolean is `true`

## What is known
- D. Gale and M. Sotomayor, "Some remarks on the stable matching problem" (Discrete Applied
  Mathematics 11, 1985), for two sides and lists that need not be complete. Its Theorem 1:
  the agents that are single are the same in all stable matchings (the "rural hospitals"
  theorem for one-to-one matching). Its Corollaries 1 and 3: on stable matchings the two
  sides have opposite interests, and there is a stable matching that is the best one for
  each firm and one that is the best one for each worker. `rural_hospitals`,
  `rural_hospitals_subGraph` and `fixed_iff_extremal_eq_gen` of this file are these textbook
  facts, proved again (the second one is a short consequence of the corollaries).
- K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`), Lemma 1 (complete lists, equal
  sides): each stable matching maps the firms of a fragment onto its workers. For complete
  lists and equal sides this library has `fixed_iff_extremal_eq` (`Convergence.FragmentGS`),
  `fragment_subgraph_bijection` and `fragment_subset_maxFragAvoiding` (`Convergence.FragmentCore`).
- The Booleans and their soundness are in `Convergence.FragmentGenAlgo`,
  `Convergence.FragmentGenAlgoSound` and `Convergence.FragmentGenStrictSound`
  (`hasStrictFragmentGenBool_sound`, `hasGuardedFragmentBool_sound`,
  `hasGeneralizedFragmentBool_sound`).

## What is in Lean
- `hasGeneralizedFragment_iff_algo`: for each 2-colored graph (sides of any sizes, lists
  complete or not), `HasGeneralizedFragment G c p` holds exactly when the computable Boolean
  `hasGeneralizedFragmentBool hc p` is `true`; and the same for the two parts
  (`hasStrictFragmentGenBool_iff`, `hasGuardedFragmentBool_iff`; the directions that were
  missing: `hasStrictFragmentGenBool_complete`, `hasGuardedFragmentBool_complete`).
- `rural_hospitals_subGraph` and `rural_hospitals`: any two `1`-stable matchings of a finite
  2-colored graph (or of a symmetric 2-colored subgraph `subGraph G acc`) have the same set of
  matched agents.
- `fixed_iff_extremal_eq_gen`: an agent (firm or worker, matched or single) has the same
  partner in all `1`-stable matchings if and only if it has the same partner in
  `firmOptimalGen` and `workerOptimalGen`.
- `strictFragment_subgraph_bijection` and `strictFragment_bijects_stable`: every `1`-stable
  matching of a symmetric subgraph that keeps the pairs of a strict fragment `(F', W')` (in
  particular, every `1`-stable matching of `G`) maps `F'` into `W'` and `W'` into `F'`.
- `strictFragment_subset_fragIterGen`: for any strict fragment `(F', W')` and any `fStar ∉ F'`,
  `F'` and `W'` are contained in the final sets produced by `fragIterGen` starting from
  `((matchedFirms c (firmOptimalGen hc p)).erase fStar, matchedWorkers c (firmOptimalGen hc p))`.

## What is not in Lean
- A running time of the Booleans.
- In this file: the link from the condition to the dynamics (one direction is
  `not_any_of_hasGeneralizedFragment` of `Convergence.FragmentGenSound`).

## Limits
- Finite 2-colored graphs with strict lists (`GraphProfile G`); ordinary stability
  (`IsKStable G p.rank 1`). No statement for graphs that are not bipartite, for ties, or for
  `k ≥ 2`.
-/

namespace Roommates.Convergence.FragmentGenTest

open Roommates Roommates.Convergence Roommates.Convergence.FragmentGen

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem rural_hospitals_subGraph_dir {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} (acc : α → α → Bool)
    (hsym : ∀ u v, acc u v = acc v u) (hsub : ∀ u v, acc u v = true → G.Adj u v)
    (hbip : ∀ u v, acc u v = true → c u ≠ c v)
    {μ₁ μ₂ : Matching α}
    (h₁ : IsKStable (subGraph G acc hsym hsub) p.rank 1 μ₁)
    (h₂ : IsKStable (subGraph G acc hsym hsub) p.rank 1 μ₂) :
    (∀ f ∈ firms c, μ₁.val f ≠ f → μ₂.val f ≠ f) ∧
    (∀ w ∈ workers c, μ₂.val w ≠ w → μ₁.val w ≠ w) := by
  let A := (firms c).filter fun f =>
    μ₁.val f ≠ f ∧ (μ₂.val f = f ∨ p.rank f (μ₁.val f) < p.rank f (μ₂.val f))
  let B := (workers c).filter fun w =>
    μ₂.val w ≠ w ∧ (μ₁.val w = w ∨ p.rank w (μ₂.val w) < p.rank w (μ₁.val w))
  have hA_sub : A.image μ₁.val ⊆ B := by
    intro w hw; obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp hw
    simp only [A, B, Finset.mem_filter] at hfA ⊢
    have hacc : acc f (μ₁.val f) = true := (h₁.1 f).resolve_left hfA.2.1
    have hadj : G.Adj f (μ₁.val f) := hsub f (μ₁.val f) hacc
    have hwW : μ₁.val f ∈ workers c := by
      have hne := hbip f (μ₁.val f) hacc; have a := mem_firms.mp hfA.1
      exact mem_workers.mpr (by cases h : c (μ₁.val f) <;> simp_all)
    have hrf : p.rank f (μ₁.val f) < p.rank f (μ₂.val f) := by
      rcases hfA.2.2 with hfix | hlt
      · rw [hfix]; exact p.rank_lt_self hadj
      · exact hlt
    have hne2 : μ₂.val f ≠ μ₁.val f := fun h => by rw [h] at hrf; omega
    have hle : p.rank (μ₁.val f) (μ₂.val (μ₁.val f)) ≤ p.rank (μ₁.val f) f := by
      by_contra hgt; push_neg at hgt
      exact h₂.2 f (μ₁.val f) ⟨hacc, hne2, by omega, by omega⟩
    have hm2 : μ₂.val (μ₁.val f) ≠ μ₁.val f := fun hfix => by
      rw [hfix] at hle; have := p.rank_lt_self hadj.symm; omega
    have hadj2 : G.Adj (μ₁.val f) (μ₂.val (μ₁.val f)) := hsub _ _ ((h₂.1 (μ₁.val f)).resolve_left hm2)
    have hne2' : μ₂.val (μ₁.val f) ≠ f := fun h =>
      hne2 ((congrArg μ₂.val h).symm.trans (μ₂.2 (μ₁.val f)))
    have hrne : p.rank (μ₁.val f) (μ₂.val (μ₁.val f)) ≠ p.rank (μ₁.val f) f :=
      fun h => hne2' (p.rank_inj (μ₁.val f) _ f hadj2 hadj.symm h)
    refine ⟨hwW, hm2, Or.inr ?_⟩; rw [μ₁.2 f]; omega
  have hB_sub : B.image μ₂.val ⊆ A := by
    intro f hf; obtain ⟨w, hwB, rfl⟩ := Finset.mem_image.mp hf
    simp only [A, B, Finset.mem_filter] at hwB ⊢
    have hacc : acc w (μ₂.val w) = true := (h₂.1 w).resolve_left hwB.2.1
    have hadj : G.Adj w (μ₂.val w) := hsub w (μ₂.val w) hacc
    have hfF : μ₂.val w ∈ firms c := by
      have hne := hbip w (μ₂.val w) hacc; have a := mem_workers.mp hwB.1
      exact mem_firms.mpr (by cases h : c (μ₂.val w) <;> simp_all)
    have hrw : p.rank w (μ₂.val w) < p.rank w (μ₁.val w) := by
      rcases hwB.2.2 with hfix | hlt
      · rw [hfix]; exact p.rank_lt_self hadj
      · exact hlt
    have hne1 : μ₁.val w ≠ μ₂.val w := fun h => by rw [h] at hrw; omega
    have hle : p.rank (μ₂.val w) (μ₁.val (μ₂.val w)) ≤ p.rank (μ₂.val w) w := by
      by_contra hgt; push_neg at hgt
      exact h₁.2 w (μ₂.val w) ⟨hacc, hne1, by omega, by omega⟩
    have hm1 : μ₁.val (μ₂.val w) ≠ μ₂.val w := fun hfix => by
      rw [hfix] at hle; have := p.rank_lt_self hadj.symm; omega
    have hadj1 : G.Adj (μ₂.val w) (μ₁.val (μ₂.val w)) := hsub _ _ ((h₁.1 (μ₂.val w)).resolve_left hm1)
    have hne1' : μ₁.val (μ₂.val w) ≠ w := fun h =>
      hne1 ((congrArg μ₁.val h).symm.trans (μ₁.2 (μ₂.val w)))
    have hrne : p.rank (μ₂.val w) (μ₁.val (μ₂.val w)) ≠ p.rank (μ₂.val w) w :=
      fun h => hne1' (p.rank_inj (μ₂.val w) _ w hadj1 hadj.symm h)
    refine ⟨hfF, hm1, Or.inr ?_⟩; rw [μ₂.2 w]; omega
  have hcard : A.card = B.card := by
    have h1 : A.card ≤ B.card := by
      rw [← Finset.card_image_of_injective A μ₁.val.injective]; exact Finset.card_le_card hA_sub
    have h2 : B.card ≤ A.card := by
      rw [← Finset.card_image_of_injective B μ₂.val.injective]; exact Finset.card_le_card hB_sub
    omega
  have hA_eq : B.image μ₂.val = A :=
    Finset.eq_of_subset_of_card_le hB_sub (by rw [Finset.card_image_of_injective B μ₂.val.injective, hcard])
  have hB_eq : A.image μ₁.val = B :=
    Finset.eq_of_subset_of_card_le hA_sub (by rw [Finset.card_image_of_injective A μ₁.val.injective, hcard])
  refine ⟨fun f hfF hf1 hf2 => ?_, fun w hwW hw2 hw1 => ?_⟩
  · have hfA : f ∈ A := Finset.mem_filter.mpr ⟨hfF, hf1, Or.inl hf2⟩
    rw [← hA_eq] at hfA; obtain ⟨w, hwB, hwf⟩ := Finset.mem_image.mp hfA
    have heq : w = f := by rw [← μ₂.2 w, hwf, hf2]
    have h1 := mem_firms.mp hfF; have h2 := mem_workers.mp (Finset.mem_filter.mp hwB).1
    rw [heq] at h2; simp_all
  · have hwB : w ∈ B := Finset.mem_filter.mpr ⟨hwW, hw2, Or.inl hw1⟩
    rw [← hB_eq] at hwB; obtain ⟨f, hfA, hfw⟩ := Finset.mem_image.mp hwB
    have heq : f = w := by rw [← μ₁.2 f, hfw, hw1]
    have h1 := mem_workers.mp hwW; have h2 := mem_firms.mp (Finset.mem_filter.mp hfA).1
    rw [heq] at h2; simp_all

theorem rural_hospitals_subGraph {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} (acc : α → α → Bool)
    (hsym : ∀ u v, acc u v = acc v u) (hsub : ∀ u v, acc u v = true → G.Adj u v)
    (hbip : ∀ u v, acc u v = true → c u ≠ c v)
    {μ₁ μ₂ : Matching α}
    (h₁ : IsKStable (subGraph G acc hsym hsub) p.rank 1 μ₁)
    (h₂ : IsKStable (subGraph G acc hsym hsub) p.rank 1 μ₂) :
    ∀ u : α, μ₁.val u ≠ u ↔ μ₂.val u ≠ u := by
  have d1 := rural_hospitals_subGraph_dir acc hsym hsub hbip h₁ h₂
  have d2 := rural_hospitals_subGraph_dir acc hsym hsub hbip h₂ h₁
  intro u
  cases hc : c u
  · have hw : u ∈ workers c := mem_workers.mpr hc
    exact ⟨d2.2 u hw, d1.2 u hw⟩
  · have hf : u ∈ firms c := mem_firms.mpr hc
    exact ⟨d1.1 u hf, d2.1 u hf⟩

theorem rural_hospitals {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    {μ₁ μ₂ : Matching α} (h₁ : IsKStable G p.rank 1 μ₁) (h₂ : IsKStable G p.rank 1 μ₂) :
    ∀ u : α, μ₁.val u ≠ u ↔ μ₂.val u ≠ u :=
  rural_hospitals_subGraph (fun u v => decide (G.Adj u v))
    (fun u v => by simp [SimpleGraph.adj_comm]) (fun _ _ h => of_decide_eq_true h)
    (fun u v h => hc u v (of_decide_eq_true h))
    ((isKStable_subGraph_full_iff p μ₁).mpr h₁) ((isKStable_subGraph_full_iff p μ₂).mpr h₂)

private theorem rank_le_of_other_gs {G : SimpleGraph α} [DecidableRel G.Adj]
    {c2 : α → Bool} (hc2 : ∀ u v, G.Adj u v → c2 u ≠ c2 v) (p : GraphProfile G)
    {μ : Matching α} (hμ : IsKStable G p.rank 1 μ) {u : α}
    (hmatch : (firmOptimalGen hc2 p).val u ≠ u)
    (hcol : c2 ((firmOptimalGen hc2 p).val u) = true) :
    p.rank u (μ.val u) ≤ p.rank u ((firmOptimalGen hc2 p).val u) := by
  by_contra hgt; push_neg at hgt
  set τ := firmOptimalGen hc2 p
  set w := τ.val u
  have hτ := firmOptimalGen_isKStable hc2 p
  have hadj : G.Adj u w := (hτ.1 u).resolve_left hmatch
  have hwo : p.rank w (τ.val w) ≤ p.rank w (μ.val w) :=
    gsBipartite_proposer_optimal c2 p _ _ _ _ ((isKStable_subGraph_full_iff p μ).mpr hμ)
      w (mem_firms.mpr hcol)
  have hmw : τ.val w = u := τ.2 u
  rw [hmw] at hwo
  have hne : μ.val u ≠ w := fun h => by rw [h] at hgt; omega
  have hne' : μ.val w ≠ u := fun h => hne (by rw [← h, μ.2 w])
  have hrlt : p.rank w u < p.rank w (μ.val w) := by
    by_cases hmw_fix : μ.val w = w
    · rw [hmw_fix]; exact p.rank_lt_self hadj.symm
    · have hadjμw : G.Adj w (μ.val w) := (hμ.1 w).resolve_left hmw_fix
      have hrne : p.rank w u ≠ p.rank w (μ.val w) :=
        fun h => hne' (p.rank_inj w u (μ.val w) hadj.symm hadjμw h).symm
      omega
  exact hμ.2 u w ⟨hadj, hne, by omega, by omega⟩

theorem fixed_iff_extremal_eq_gen {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) (u : α) :
    (firmOptimalGen hc p).val u = (workerOptimalGen hc p).val u ↔
      ∀ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ₂ →
        μ₁.val u = μ₂.val u := by
  constructor
  · intro heq μ₁ μ₂ h1 h2
    set μF := firmOptimalGen hc p
    set μW := workerOptimalGen hc p
    have hF := firmOptimalGen_isKStable hc p
    have hW := workerOptimalGen_isKStable hc p
    have hpin : ∀ μ : Matching α, IsKStable G p.rank 1 μ → μ.val u = μF.val u := by
      intro μ hμ
      by_cases hfix : μF.val u = u
      · rw [hfix]; by_contra hne
        exact ((rural_hospitals hc hF hμ u).mpr hne) hfix
      · have hμm : μ.val u ≠ u := (rural_hospitals hc hF hμ u).mp hfix
        have hWm : μW.val u ≠ u := (rural_hospitals hc hF hW u).mp hfix
        have hadjF : G.Adj u (μF.val u) := (hF.1 u).resolve_left hfix
        have hadjμ : G.Adj u (μ.val u) := (hμ.1 u).resolve_left hμm
        have hadjW : G.Adj u (μW.val u) := (hW.1 u).resolve_left hWm
        have hreq : p.rank u (μ.val u) = p.rank u (μF.val u) := by
          cases hcu : c u
          · have hlo : p.rank u (μW.val u) ≤ p.rank u (μ.val u) :=
              gsBipartite_proposer_optimal (fun x => !c x) p _ _ _ _
                ((isKStable_subGraph_full_iff p μ).mpr hμ) u (by simp [mem_firms, hcu])
            have hcol : c (μF.val u) = true := by
              have hne := hc u (μF.val u) hadjF; cases h : c (μF.val u) <;> simp_all
            have hhi : p.rank u (μ.val u) ≤ p.rank u (μF.val u) :=
              rank_le_of_other_gs hc p hμ hfix hcol
            rw [← heq] at hlo; omega
          · have hlo : p.rank u (μF.val u) ≤ p.rank u (μ.val u) :=
              gsBipartite_proposer_optimal c p _ _ _ _
                ((isKStable_subGraph_full_iff p μ).mpr hμ) u (mem_firms.mpr hcu)
            have hc_not : ∀ x y, G.Adj x y → (!c x) ≠ (!c y) := fun x y hxy => by
              have := hc x y hxy; simp [this]
            have hcol : (!c (μW.val u)) = true := by
              have hne := hc u (μW.val u) hadjW; cases h : c (μW.val u) <;> simp_all
            have hhi : p.rank u (μ.val u) ≤ p.rank u (μW.val u) :=
              rank_le_of_other_gs hc_not p hμ hWm hcol
            rw [← heq] at hhi; omega
        exact p.rank_inj u (μ.val u) (μF.val u) hadjμ hadjF hreq
    rw [hpin μ₁ h1, hpin μ₂ h2]
  · intro hall
    exact hall _ _ (firmOptimalGen_isKStable hc p) (workerOptimalGen_isKStable hc p)

theorem strictFragment_subgraph_bijection {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    {F' W' : Finset α} {μbar : Matching α}
    (hfrag : IsStrictFragmentInducedBy G c p F' W' μbar)
    (acc : α → α → Bool) (hsym : ∀ u v, acc u v = acc v u)
    (hsub : ∀ u v, acc u v = true → G.Adj u v)
    (hkeep : ∀ f ∈ F', acc f (μbar.val f) = true)
    {τ : Matching α} (hτ : IsKStable (subGraph G acc hsym hsub) p.rank 1 τ) :
    (∀ f ∈ F', τ.val f ∈ W') ∧ (∀ w ∈ W', τ.val w ∈ F') := by
  have hcard_eq : F'.card = W'.card :=
    Finset.card_bij (fun f _ => μbar.val f) (fun f hf => hfrag.maps_firms f hf)
      (fun _ _ _ _ h => μbar.val.injective h) (fun w hw => ⟨μbar.val w, hfrag.maps_workers w hw, μbar.2 w⟩)
  let A := F'.filter fun f => τ.val f ≠ f ∧ p.rank f (τ.val f) < p.rank f (μbar.val f)
  let B := W'.filter fun w => τ.val w = w ∨ p.rank w (μbar.val w) < p.rank w (τ.val w)
  have hB_le_A : B.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn μbar.val ?_ fun _ _ _ _ h => μbar.val.injective h
    intro w hwB; simp only [Finset.mem_coe, B, A, Finset.mem_filter] at hwB ⊢
    have hfF' : μbar.val w ∈ F' := hfrag.maps_workers w hwB.1
    set f := μbar.val w
    have hmf : μbar.val f = w := μbar.2 w
    have hacc : acc f w = true := by simpa [hmf] using hkeep f hfF'
    have hadj : G.Adj f w := hsub f w hacc
    have hwf : τ.val w ≠ f ∧ p.rank w f < p.rank w (τ.val w) := by
      rcases hwB.2 with hfix | hlt
      · rw [hfix]; exact ⟨G.ne_of_adj hadj.symm, p.rank_lt_self hadj.symm⟩
      · exact ⟨fun h => by rw [h] at hlt; omega, hlt⟩
    have hfw : τ.val f ≠ w := fun h => hwf.1 (by rw [← h, τ.2 f])
    have hle : p.rank f (τ.val f) ≤ p.rank f w := by
      by_contra hgt; push_neg at hgt; exact hτ.2 f w ⟨hacc, hfw, by omega, by omega⟩
    have hne : τ.val f ≠ f := fun hfix => by rw [hfix] at hle; have := p.rank_lt_self hadj; omega
    have hadjτ : G.Adj f (τ.val f) := hsub f (τ.val f) ((hτ.1 f).resolve_left hne)
    have hrne : p.rank f (τ.val f) ≠ p.rank f w :=
      fun h => hfw (p.rank_inj f (τ.val f) w hadjτ hadj h)
    exact ⟨hfF', hne, by rw [hmf]; omega⟩
  have hτA_sub_B : A.image τ.val ⊆ B := by
    intro w hw; obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp hw
    simp only [A, B, Finset.mem_filter] at hfA ⊢
    have hadj : G.Adj f (τ.val f) := hsub f (τ.val f) ((hτ.1 f).resolve_left hfA.2.1)
    have hwW : τ.val f ∈ workers c := by
      have hne := hc f (τ.val f) hadj; have a := mem_firms.mp (hfrag.sub_firms hfA.1)
      exact mem_workers.mpr (by cases h : c (τ.val f) <;> simp_all)
    have hwW' : τ.val f ∈ W' := by
      by_contra hnot; have := hfrag.firm_dom f hfA.1 (τ.val f) hwW hadj hnot; omega
    have hne_bar : μbar.val f ≠ τ.val f := fun h => by rw [h] at hfA; omega
    have hle : p.rank (τ.val f) (μbar.val (τ.val f)) ≤ p.rank (τ.val f) f := by
      by_contra hgt; push_neg at hgt
      exact hfrag.stable.2 f (τ.val f) ⟨hadj, hne_bar, by omega, by omega⟩
    have hm_ne : μbar.val (τ.val f) ≠ τ.val f := fun hfix => by
      have a := mem_firms.mp (hfrag.sub_firms (hfrag.maps_workers (τ.val f) hwW'))
      have b := mem_workers.mp hwW; rw [hfix] at a; simp_all
    have hadj_bar : G.Adj (τ.val f) (μbar.val (τ.val f)) := (hfrag.stable.1 (τ.val f)).resolve_left hm_ne
    have hne_bar' : μbar.val (τ.val f) ≠ f := fun h =>
      hne_bar ((congrArg μbar.val h).symm.trans (μbar.2 (τ.val f)))
    have hrne : p.rank (τ.val f) (μbar.val (τ.val f)) ≠ p.rank (τ.val f) f :=
      fun h => hne_bar' (p.rank_inj (τ.val f) _ f hadj_bar hadj.symm h)
    refine ⟨hwW', Or.inr ?_⟩; rw [τ.2 f]; omega
  have hτA_eq_B : A.image τ.val = B :=
    Finset.eq_of_subset_of_card_le hτA_sub_B (by rw [Finset.card_image_of_injective A τ.val.injective]; exact hB_le_A)
  have hW_to_F : ∀ w ∈ W', τ.val w ∈ F' := by
    intro w hwW'; by_contra hnotF'
    have hwB : w ∈ B := by
      refine Finset.mem_filter.mpr ⟨hwW', ?_⟩
      by_cases hfix : τ.val w = w
      · exact Or.inl hfix
      · right
        have hadj : G.Adj w (τ.val w) := hsub w (τ.val w) ((hτ.1 w).resolve_left hfix)
        have hτF : τ.val w ∈ firms c := by
          have hne := hc w (τ.val w) hadj; have a := mem_workers.mp (hfrag.sub_workers hwW')
          exact mem_firms.mpr (by cases h : c (τ.val w) <;> simp_all)
        exact hfrag.worker_dom w hwW' (τ.val w) hτF hadj hnotF'
    rw [← hτA_eq_B] at hwB; obtain ⟨f, hfA, hfw⟩ := Finset.mem_image.mp hwB
    have hτw : τ.val w = f := by rw [← hfw, τ.2 f]
    exact hnotF' (hτw ▸ (Finset.mem_filter.mp hfA).1)
  have hF_to_W : ∀ f ∈ F', τ.val f ∈ W' := by
    have himg : W'.image τ.val = F' :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx; exact hW_to_F w hw)
        (by rw [Finset.card_image_of_injective W' τ.val.injective, hcard_eq])
    intro f hfF'; rw [← himg] at hfF'; obtain ⟨w, hwW', hwf⟩ := Finset.mem_image.mp hfF'
    rw [← hwf, τ.2 w]; exact hwW'
  exact ⟨hF_to_W, hW_to_F⟩

theorem strictFragment_bijects_stable {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    {F' W' : Finset α} (hfrag : IsStrictFragment G c p F' W')
    {μ : Matching α} (hμ : IsKStable G p.rank 1 μ) :
    (∀ f ∈ F', μ.val f ∈ W') ∧ (∀ w ∈ W', μ.val w ∈ F') := by
  obtain ⟨μbar, hbar⟩ := hfrag
  refine strictFragment_subgraph_bijection hc hbar (fun u v => decide (G.Adj u v))
    (fun u v => by simp [SimpleGraph.adj_comm]) (fun _ _ h => of_decide_eq_true h) ?_
    ((isKStable_subGraph_full_iff p μ).mpr hμ)
  intro f hfF'
  have hne : μbar.val f ≠ f := fun hfix => by
    have a := mem_firms.mp (hbar.sub_firms hfF')
    have b := mem_workers.mp (hbar.sub_workers (hbar.maps_firms f hfF')); rw [hfix] at b; simp_all
  exact decide_eq_true ((hbar.stable.1 f).resolve_left hne)

private theorem fragIterGen_eq_iterate {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    ∀ k st, fragIterGen hc p k st = (fragStepGen hc p)^[k] st := by
  intro k
  induction k with
  | zero => intro st; rfl
  | succ k ih =>
    intro st; simp only [fragIterGen]
    split_ifs with hfix
    · rw [Function.iterate_fixed hfix]
    · rw [ih, Function.iterate_succ_apply]

theorem strictFragment_subset_fragIterGen {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {F' W' : Finset α} (hfrag : IsStrictFragment G c p F' W')
    {fStar : α} (hnot : fStar ∉ F') :
    F' ⊆ (fragIterGen hc p (Fintype.card α)
      ((matchedFirms c (firmOptimalGen hc p)).erase fStar,
       matchedWorkers c (firmOptimalGen hc p))).1 ∧
    W' ⊆ (fragIterGen hc p (Fintype.card α)
      ((matchedFirms c (firmOptimalGen hc p)).erase fStar,
       matchedWorkers c (firmOptimalGen hc p))).2 := by
  obtain ⟨μbar, hbar⟩ := hfrag
  have hstep : ∀ st : Finset α × Finset α, F' ⊆ st.1 ∧ W' ⊆ st.2 →
      F' ⊆ (fragStepGen hc p st).1 ∧ W' ⊆ (fragStepGen hc p st).2 := by
    intro st ⟨hF, hW⟩
    have hkeep : ∀ f ∈ F', prunedAccGen c p st.1 st.2 f (μbar.val f) = true := by
      intro f hfF'
      have hwW' := hbar.maps_firms f hfF'
      have hne : μbar.val f ≠ f := fun hfix => by
        have a := mem_firms.mp (hbar.sub_firms hfF')
        have b := mem_workers.mp (hbar.sub_workers hwW'); rw [hfix] at b; simp_all
      have hadj : G.Adj f (μbar.val f) := (hbar.stable.1 f).resolve_left hne
      refine decide_eq_true ⟨hadj, Or.inl ⟨hF hfF', hW hwW', ?_, ?_⟩⟩
      · intro w' hw' ⟨ha, hnotW⟩; exact hbar.firm_dom f hfF' w' hw' ha (fun h => hnotW (hW h))
      · intro f' hf' ⟨ha, hnotF⟩
        have := hbar.worker_dom (μbar.val f) hwW' f' hf' ha (fun h => hnotF (hF h))
        rwa [μbar.2 f] at this
    have hbij := strictFragment_subgraph_bijection hc hbar (prunedAccGen c p st.1 st.2)
      (prunedAccGen_symm c p st.1 st.2) (prunedAccGen_sub c p st.1 st.2) hkeep
      (gsBipartite_isKStable c p (prunedAccGen c p st.1 st.2)
        (prunedAccGen_symm c p st.1 st.2) (prunedAccGen_sub c p st.1 st.2)
        (fun u v ha => hc u v (prunedAccGen_sub c p st.1 st.2 u v ha)))
    constructor
    · intro f hfF'
      refine Finset.mem_filter.mpr ⟨hF hfF', fun hfix => ?_⟩
      have hwW' : f ∈ W' := hfix ▸ hbij.1 f hfF'
      have h1 := mem_firms.mp (hbar.sub_firms hfF')
      have h2 := mem_workers.mp (hbar.sub_workers hwW'); simp_all
    · intro w hwW'
      refine Finset.mem_filter.mpr ⟨hW hwW', fun hfix => ?_⟩
      have hfF' : w ∈ F' := hfix ▸ hbij.2 w hwW'
      have h1 := mem_firms.mp (hbar.sub_firms hfF')
      have h2 := mem_workers.mp (hbar.sub_workers hwW'); simp_all
  have hind : ∀ k : ℕ, ∀ st : Finset α × Finset α, F' ⊆ st.1 ∧ W' ⊆ st.2 →
      F' ⊆ ((fragStepGen hc p)^[k] st).1 ∧ W' ⊆ ((fragStepGen hc p)^[k] st).2 := by
    intro k
    induction k with
    | zero => intro st h; exact h
    | succ k ih => intro st h; rw [Function.iterate_succ_apply]; exact ih _ (hstep st h)
  rw [fragIterGen_eq_iterate]
  refine hind (Fintype.card α) _ ⟨?_, ?_⟩
  · intro f hfF'
    have hne : μbar.val f ≠ f := fun hfix => by
      have a := mem_firms.mp (hbar.sub_firms hfF')
      have b := mem_workers.mp (hbar.sub_workers (hbar.maps_firms f hfF')); rw [hfix] at b; simp_all
    exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hfF'), Finset.mem_filter.mpr
      ⟨hbar.sub_firms hfF', (rural_hospitals hc hbar.stable (firmOptimalGen_isKStable hc p) f).mp hne⟩⟩
  · intro w hwW'
    have hne : μbar.val w ≠ w := fun hfix => by
      have a := mem_workers.mp (hbar.sub_workers hwW')
      have b := mem_firms.mp (hbar.sub_firms (hbar.maps_workers w hwW')); rw [hfix] at b; simp_all
    exact Finset.mem_filter.mpr
      ⟨hbar.sub_workers hwW', (rural_hospitals hc hbar.stable (firmOptimalGen_isKStable hc p) w).mp hne⟩

theorem hasStrictFragmentGenBool_complete {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (h : HasNontrivialStrictFragment G c p) :
    hasStrictFragmentGenBool hc p = true := by
  rcases h with ⟨F', W', hfrag, hnt⟩
  obtain ⟨μbar, hbar⟩ := hfrag
  obtain ⟨fStar, hfS_f, hfS_m, hfS_not⟩ := hbar.proper_matched
  have hfS_FM : fStar ∈ matchedFirms c (firmOptimalGen hc p) :=
    Finset.mem_filter.mpr ⟨hfS_f,
      (rural_hospitals hc hbar.stable (firmOptimalGen_isKStable hc p) fStar).mp hfS_m⟩
  have hsub := (strictFragment_subset_fragIterGen hc p ⟨μbar, hbar⟩ hfS_not).1
  have hex : ∃ f ∈ F', (firmOptimalGen hc p).val f ≠ (workerOptimalGen hc p).val f := by
    by_contra hall; push_neg at hall
    apply hnt; intro μ₁ μ₂ h1 h2
    have hF : ∀ f ∈ F', μ₁.val f = μ₂.val f :=
      fun f hf => ((fixed_iff_extremal_eq_gen hc p f).mp (hall f hf)) μ₁ μ₂ h1 h2
    refine ⟨hF, fun w hw => ?_⟩
    have h1w : μ₁.val w ∈ F' := (strictFragment_bijects_stable hc ⟨μbar, hbar⟩ h1).2 w hw
    have heq := hF (μ₁.val w) h1w
    rw [μ₁.2 w] at heq
    exact ((congrArg μ₂.val heq).trans (μ₂.2 (μ₁.val w))).symm
  obtain ⟨f, hfF', hdiff⟩ := hex
  unfold hasStrictFragmentGenBool
  exact decide_eq_true ⟨fStar, hfS_FM, f, hsub hfF', hdiff⟩

theorem hasStrictFragmentGenBool_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasNontrivialStrictFragment G c p ↔ hasStrictFragmentGenBool hc p = true :=
  ⟨hasStrictFragmentGenBool_complete hc p, hasStrictFragmentGenBool_sound hc p⟩

private theorem guard_restrict_matched_all {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {μ : Matching α} {fStar wStar uF uW : α}
    (hG : IsGuardedFragment G c p μ fStar wStar uF uW) :
    ∀ f ∈ (matchedFirms c (firmOptimalGen hc p)).erase fStar,
      (guardGSGen hc p (matchedFirms c (firmOptimalGen hc p))
        (matchedWorkers c (firmOptimalGen hc p))
        (unmatchedFirms c (firmOptimalGen hc p))
        (unmatchedWorkers c (firmOptimalGen hc p)) fStar wStar).val f ≠ f := by
  set μF := firmOptimalGen hc p
  set FM := matchedFirms c μF
  set WM := matchedWorkers c μF
  set UF := unmatchedFirms c μF
  set UW := unmatchedWorkers c μF
  have hF := firmOptimalGen_isKStable hc p
  have hrh := rural_hospitals hc hG.stable hF
  have hmapsF : ∀ f ∈ FM.erase fStar, μ.val f ∈ WM.erase wStar := by
    intro f hf
    rcases Finset.mem_erase.mp hf with ⟨hfn, hfFM⟩
    rcases Finset.mem_filter.mp hfFM with ⟨hf_f, hf_mF⟩
    have hf_m : μ.val f ≠ f := (hrh f).mpr hf_mF
    have hadj : G.Adj f (μ.val f) := (hG.stable.1 f).resolve_left hf_m
    have hw_w : μ.val f ∈ workers c := by
      have hne := hc f (μ.val f) hadj; have a := mem_firms.mp hf_f
      exact mem_workers.mpr (by cases h : c (μ.val f) <;> simp_all)
    have hw_m : μ.val (μ.val f) ≠ μ.val f := by rw [μ.2 f]; exact hf_m.symm
    exact Finset.mem_erase.mpr ⟨fun h => hfn (μ.val.injective (h.trans hG.matched.symm)),
      Finset.mem_filter.mpr ⟨hw_w, (hrh (μ.val f)).mp hw_m⟩⟩
  have hmapsW : ∀ w ∈ WM.erase wStar, μ.val w ∈ FM.erase fStar := by
    intro w hw
    rcases Finset.mem_erase.mp hw with ⟨hwn, hwWM⟩
    rcases Finset.mem_filter.mp hwWM with ⟨hw_w, hw_mF⟩
    have hw_m : μ.val w ≠ w := (hrh w).mpr hw_mF
    have hadj : G.Adj w (μ.val w) := (hG.stable.1 w).resolve_left hw_m
    have hf_f : μ.val w ∈ firms c := by
      have hne := hc w (μ.val w) hadj; have a := mem_workers.mp hw_w
      exact mem_firms.mpr (by cases h : c (μ.val w) <;> simp_all)
    have hf_m : μ.val (μ.val w) ≠ μ.val w := by rw [μ.2 w]; exact hw_m.symm
    exact Finset.mem_erase.mpr ⟨fun h => hwn (by rw [← hG.matched, ← h, μ.2 w]),
      Finset.mem_filter.mpr ⟨hf_f, (hrh (μ.val w)).mp hf_m⟩⟩
  have hdir : ∀ f ∈ FM.erase fStar, guardAccDir p FM WM UF UW fStar wStar f (μ.val f) := by
    intro f hf
    have hw := hmapsF f hf
    rcases Finset.mem_erase.mp hf with ⟨hfn, hfFM⟩
    rcases Finset.mem_filter.mp hfFM with ⟨hf_f, hf_mF⟩
    rcases Finset.mem_erase.mp hw with ⟨hwn, hwWM⟩
    rcases Finset.mem_filter.mp hwWM with ⟨hw_w, _⟩
    have hf_m : μ.val f ≠ f := (hrh f).mpr hf_mF
    have hw_m : μ.val (μ.val f) ≠ μ.val f := by rw [μ.2 f]; exact hf_m.symm
    have hadj : G.Adj f (μ.val f) := (hG.stable.1 f).resolve_left hf_m
    refine ⟨hadj, hf, hw, ?_, ?_, ?_, ?_⟩
    · intro u hu hadj_fu
      have hu_fix : μ.val u = u := by
        by_contra hne; exact ((hrh u).mp hne) (Finset.mem_filter.mp hu).2
      have hne : μ.val f ≠ u := fun h => hw_m (by rw [h, hu_fix])
      have hrne : p.rank f (μ.val f) ≠ p.rank f u := fun h => hne (p.rank_inj f _ u hadj hadj_fu h)
      by_contra hge; push_neg at hge
      have hru : p.rank u f < p.rank u (μ.val u) := by rw [hu_fix]; exact p.rank_lt_self hadj_fu.symm
      exact hG.stable.2 f u ⟨hadj_fu, hne, by omega, by omega⟩
    · intro u hu hadj_uw
      have hu_fix : μ.val u = u := by
        by_contra hne; exact ((hrh u).mp hne) (Finset.mem_filter.mp hu).2
      have hne : μ.val (μ.val f) ≠ u := fun h => hf_m (by rw [μ.2 f] at h; rw [h, hu_fix])
      have hne' : f ≠ u := by rwa [μ.2 f] at hne
      have hrne : p.rank (μ.val f) f ≠ p.rank (μ.val f) u :=
        fun h => hne' (p.rank_inj (μ.val f) f u hadj.symm hadj_uw.symm h)
      by_contra hge; push_neg at hge
      have hru : p.rank u (μ.val f) < p.rank u (μ.val u) := by
        rw [hu_fix]; exact p.rank_lt_self hadj_uw
      exact hG.stable.2 (μ.val f) u ⟨hadj_uw.symm, hne, by rw [μ.2 f]; omega, by omega⟩
    · rintro ⟨hadj_fwS, hbeat⟩
      by_contra hge; push_neg at hge
      have hrne : p.rank f (μ.val f) ≠ p.rank f wStar :=
        fun h => hwn (p.rank_inj f _ wStar hadj hadj_fwS h)
      have ⟨huF_ne, hruF⟩ := hG.firm_guarded f hf_f hf_m hfn hadj_fwS (by omega)
      have ⟨huF_f, huF_m, huF_adj⟩ := hG.uF_guard.resolve_left huF_ne
      have huF_UF : uF ∈ UF :=
        Finset.mem_filter.mpr ⟨huF_f, by by_contra hne; exact ((hrh uF).mpr hne) huF_m⟩
      have := hbeat uF huF_UF huF_adj; omega
    · rintro ⟨hadj_fSw, hbeat⟩
      by_contra hge; push_neg at hge
      have hrne : p.rank (μ.val f) f ≠ p.rank (μ.val f) fStar :=
        fun h => hfn (p.rank_inj (μ.val f) f fStar hadj.symm hadj_fSw.symm h)
      have ⟨huW_ne, hruW⟩ := hG.worker_guarded (μ.val f) hw_w hw_m hwn hadj_fSw (by rw [μ.2 f]; omega)
      have ⟨huW_w, huW_m, huW_adj⟩ := hG.uW_guard.resolve_left huW_ne
      have huW_UW : uW ∈ UW :=
        Finset.mem_filter.mpr ⟨huW_w, by by_contra hne; exact ((hrh uW).mpr hne) huW_m⟩
      have := hbeat uW huW_UW huW_adj; omega
  set μ' := restrictMatching hmapsF hmapsW
  have hμ'_stab : IsKStable (subGraph G (guardAccGen p FM WM UF UW fStar wStar)
      (guardAccGen_symm p FM WM UF UW fStar wStar) (guardAccGen_sub p FM WM UF UW fStar wStar))
      p.rank 1 μ' := by
    refine ⟨fun x => ?_, fun x y hb => ?_⟩
    · by_cases hx : x ∈ FM.erase fStar ∨ x ∈ WM.erase wStar
      · right; change guardAccGen p FM WM UF UW fStar wStar x (restrictFun _ _ μ x) = true
        simp only [restrictFun, hx, ↓reduceIte]
        rcases hx with hf | hw
        · exact decide_eq_true (Or.inl (hdir x hf))
        · have h := hdir (μ.val x) (hmapsW x hw); rw [μ.2 x] at h
          exact decide_eq_true (Or.inr h)
      · left; change restrictFun _ _ μ x = x; simp only [restrictFun, hx, ↓reduceIte]
    · rcases of_decide_eq_true hb.1 with hd | hd
      · have hx : μ'.val x = μ.val x := by
          change restrictFun _ _ μ x = μ.val x; simp [restrictFun, hd.2.1]
        have hy : μ'.val y = μ.val y := by
          change restrictFun _ _ μ y = μ.val y; simp [restrictFun, hd.2.2.1]
        exact hG.stable.2 x y ⟨hd.1, hx ▸ hb.2.1, hx ▸ hb.2.2.1, hy ▸ hb.2.2.2⟩
      · have hx : μ'.val x = μ.val x := by
          change restrictFun _ _ μ x = μ.val x; simp [restrictFun, hd.2.2.1]
        have hy : μ'.val y = μ.val y := by
          change restrictFun _ _ μ y = μ.val y; simp [restrictFun, hd.2.1]
        exact hG.stable.2 x y ⟨hd.1.symm, hx ▸ hb.2.1, hx ▸ hb.2.2.1, hy ▸ hb.2.2.2⟩
  have hgs_stab := gsBipartite_isKStable c p (guardAccGen p FM WM UF UW fStar wStar)
    (guardAccGen_symm p FM WM UF UW fStar wStar) (guardAccGen_sub p FM WM UF UW fStar wStar)
    (fun u v ha => hc u v (guardAccGen_sub p FM WM UF UW fStar wStar u v ha))
  intro f hf
  have hf_m : μ'.val f ≠ f := by
    have heq : μ'.val f = μ.val f := by
      change restrictFun _ _ μ f = μ.val f; simp [restrictFun, hf]
    rw [heq]; exact (hrh f).mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hf).2).2
  exact (rural_hospitals_subGraph (guardAccGen p FM WM UF UW fStar wStar)
    (guardAccGen_symm p FM WM UF UW fStar wStar) (guardAccGen_sub p FM WM UF UW fStar wStar)
    (fun u v ha => hc u v (guardAccGen_sub p FM WM UF UW fStar wStar u v ha))
    hμ'_stab hgs_stab f).mp hf_m

theorem hasGuardedFragmentBool_complete {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (h : HasNontrivialGuardedFragment G c p) :
    hasGuardedFragmentBool hc p = true := by
  rcases h with ⟨μ, μ₂, fStar, wStar, uF, uW, hG, hμ₂, f₀, hf₀_f, hf₀_m, hf₀_ne, hdiff₀⟩
  set μF := firmOptimalGen hc p
  set μW := workerOptimalGen hc p
  set FM := matchedFirms c μF
  set WM := matchedWorkers c μF
  set UF := unmatchedFirms c μF
  set UW := unmatchedWorkers c μF
  have hF := firmOptimalGen_isKStable hc p
  have hrh := rural_hospitals hc hG.stable hF
  have hfS_m : μ.val fStar ≠ fStar := fun hfix => by
    have a := mem_firms.mp hG.fStar_firm; have b := mem_workers.mp hG.wStar_worker
    rw [← hG.matched, hfix] at b; simp_all
  have hwS_m : μ.val wStar ≠ wStar := by
    rw [← hG.matched, μ.2 fStar]; exact hfS_m.symm
  have hfS_FM : fStar ∈ FM := Finset.mem_filter.mpr ⟨hG.fStar_firm, (hrh fStar).mp hfS_m⟩
  have hwS_WM : wStar ∈ WM := Finset.mem_filter.mpr ⟨hG.wStar_worker, (hrh wStar).mp hwS_m⟩
  have hadj_fw : G.Adj fStar wStar := by
    have := (hG.stable.1 fStar).resolve_left hfS_m; rwa [hG.matched] at this
  have hf₀_FM : f₀ ∈ FM.erase fStar :=
    Finset.mem_erase.mpr ⟨hf₀_ne, Finset.mem_filter.mpr ⟨hf₀_f, (hrh f₀).mp hf₀_m⟩⟩
  have hdiff_ext : μF.val f₀ ≠ μW.val f₀ := fun heq =>
    hdiff₀ (((fixed_iff_extremal_eq_gen hc p f₀).mp heq) μ₂ μ hμ₂ hG.stable)
  have huf_star : ∀ u ∈ UF, G.Adj u wStar → p.rank wStar fStar < p.rank wStar u := by
    intro u hu hadj_uw
    have hu_fix : μ.val u = u := by
      by_contra hne; exact ((hrh u).mp hne) (Finset.mem_filter.mp hu).2
    have hmwS : μ.val wStar = fStar := by rw [← hG.matched, μ.2 fStar]
    have hne : fStar ≠ u := fun h => hfS_m (by rw [h, hu_fix])
    have hrne : p.rank wStar fStar ≠ p.rank wStar u :=
      fun h => hne (p.rank_inj wStar fStar u hadj_fw.symm hadj_uw.symm h)
    by_contra hge; push_neg at hge
    have hru : p.rank u wStar < p.rank u (μ.val u) := by
      rw [hu_fix]; exact p.rank_lt_self hadj_uw
    exact hG.stable.2 wStar u ⟨hadj_uw.symm, by rw [hmwS]; exact hne, by rw [hmwS]; omega, by omega⟩
  have huw_star : ∀ u ∈ UW, G.Adj fStar u → p.rank fStar wStar < p.rank fStar u := by
    intro u hu hadj_fu
    have hu_fix : μ.val u = u := by
      by_contra hne; exact ((hrh u).mp hne) (Finset.mem_filter.mp hu).2
    have hne : wStar ≠ u := fun h => hwS_m (by rw [h, hu_fix])
    have hrne : p.rank fStar wStar ≠ p.rank fStar u :=
      fun h => hne (p.rank_inj fStar wStar u hadj_fw hadj_fu h)
    by_contra hge; push_neg at hge
    have hru : p.rank u fStar < p.rank u (μ.val u) := by
      rw [hu_fix]; exact p.rank_lt_self hadj_fu.symm
    exact hG.stable.2 fStar u ⟨hadj_fu, by rw [hG.matched]; exact hne, by rw [hG.matched]; omega, by omega⟩
  unfold hasGuardedFragmentBool
  exact decide_eq_true ⟨fStar, hfS_FM, wStar, hwS_WM, hadj_fw, ⟨f₀, hf₀_FM, hdiff_ext⟩,
    huf_star, huw_star, guard_restrict_matched_all hc p hG⟩

theorem hasGuardedFragmentBool_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasNontrivialGuardedFragment G c p ↔ hasGuardedFragmentBool hc p = true :=
  ⟨hasGuardedFragmentBool_complete hc p, hasGuardedFragmentBool_sound hc p⟩

theorem hasGeneralizedFragment_iff_algo {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasGeneralizedFragment G c p ↔ hasGeneralizedFragmentBool hc p = true := by
  unfold HasGeneralizedFragment hasGeneralizedFragmentBool
  rw [Bool.or_eq_true_iff, hasStrictFragmentGenBool_iff hc p, hasGuardedFragmentBool_iff hc p]

end Roommates.Convergence.FragmentGenTest
