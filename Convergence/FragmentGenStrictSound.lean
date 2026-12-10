import Convergence.FragmentGenAlgoSound

/-!
# Soundness of the Outsider-Pruning Strict-Fragment Test

Proves `hasStrictFragmentGenBool_sound`: whenever `hasStrictFragmentGenBool hc p = true` on any
2-colored graph `(G, c, p)`, a non-trivial strict fragment exists (`HasNontrivialStrictFragment`),
establishing soundness of `hasGeneralizedFragmentBool` (`hasGeneralizedFragmentBool_sound`
and `not_any_of_hasGeneralizedFragmentBool`).
-/

namespace Roommates.Convergence.FragmentGen

open Roommates Roommates.Convergence

section StrictAlgoSound

variable {α : Type*} [Fintype α] [DecidableEq α]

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

private theorem fragStepGen_sub {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (st : Finset α × Finset α) :
    (fragStepGen hc p st).1 ⊆ st.1 ∧ (fragStepGen hc p st).2 ⊆ st.2 :=
  ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩

private theorem fragStepGen_iterate_sub {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (st : Finset α × Finset α) :
    ∀ k, ((fragStepGen hc p)^[k] st).1 ⊆ st.1 ∧ ((fragStepGen hc p)^[k] st).2 ⊆ st.2 := by
  intro k
  induction k with
  | zero => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := fragStepGen_sub hc p ((fragStepGen hc p)^[k] st)
    exact ⟨hs.1.trans ih.1, hs.2.trans ih.2⟩

private theorem fragIterGen_fixed {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {st₀ : Finset α × Finset α} (h1 : st₀.1 ⊆ firms c) (h2 : st₀.2 ⊆ workers c) :
    fragStepGen hc p (fragIterGen hc p (Fintype.card α) st₀) =
      fragIterGen hc p (Fintype.card α) st₀ := by
  rw [fragIterGen_eq_iterate]
  refine iterate_fixed_of_measure (fragStepGen hc p) (fun s => s.1.card + s.2.card) ?_
    (Fintype.card α) st₀ ?_
  · intro s hne
    have ⟨hs1, hs2⟩ := fragStepGen_sub hc p s
    have hle1 := Finset.card_le_card hs1
    have hle2 := Finset.card_le_card hs2
    by_contra hge; push_neg at hge
    have heq1 : (fragStepGen hc p s).1 = s.1 := Finset.eq_of_subset_of_card_le hs1 (by omega)
    have heq2 : (fragStepGen hc p s).2 = s.2 := Finset.eq_of_subset_of_card_le hs2 (by omega)
    exact hne (Prod.ext heq1 heq2)
  · have hdisj : Disjoint st₀.1 st₀.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have a := mem_firms.mp (h1 hx1); have b := mem_workers.mp (h2 hx2)
      rw [b] at a; exact Bool.noConfusion a
    dsimp only
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _

/-- The statement of Lemma 1 of Rudov's paper (see the header of `Convergence.FragmentGen`), on
any 2-colored graph: if `τ` bijects `F'` onto `W'`, is internally
`1`-stable on `F' × W'`, and dominates all outsiders, then every whole-market `1`-stable
matching `μ` bijects `F'` onto `W'`. -/
private theorem strict_pigeonhole_gen {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    {F' W' : Finset α} {τ μ : Matching α}
    (hF : F' ⊆ firms c) (hW : W' ⊆ workers c)
    (hτF : ∀ f ∈ F', τ.val f ∈ W') (hτW : ∀ w ∈ W', τ.val w ∈ F')
    (hτ_acc : ∀ f ∈ F', G.Adj f (τ.val f))
    (hτ_stab : ∀ f ∈ F', ∀ w ∈ W', G.Adj f w → τ.val f ≠ w →
      ¬ (p.rank f w < p.rank f (τ.val f) ∧ p.rank w f < p.rank w (τ.val w)))
    (hfdom : ∀ f ∈ F', ∀ w ∈ workers c, G.Adj f w → w ∉ W' → p.rank f (τ.val f) < p.rank f w)
    (hwdom : ∀ w ∈ W', ∀ f ∈ firms c, G.Adj w f → f ∉ F' → p.rank w (τ.val w) < p.rank w f)
    (hμ : IsKStable G p.rank 1 μ) :
    (∀ f ∈ F', μ.val f ∈ W') ∧ (∀ w ∈ W', μ.val w ∈ F') := by
  let A := F'.filter fun f => μ.val f ≠ f ∧ p.rank f (μ.val f) < p.rank f (τ.val f)
  let B := W'.filter fun w => μ.val w = w ∨ p.rank w (τ.val w) < p.rank w (μ.val w)
  have hB_le_A : B.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn τ.val ?_ fun _ _ _ _ h => τ.val.injective h
    intro w hwB
    simp only [Finset.mem_coe, B, A, Finset.mem_filter] at hwB ⊢
    have hfF' : τ.val w ∈ F' := hτW w hwB.1
    set f := τ.val w
    have hmf : τ.val f = w := τ.2 w
    have hadj : G.Adj f w := by simpa [hmf] using hτ_acc f hfF'
    have hwf : μ.val w ≠ f ∧ p.rank w f < p.rank w (μ.val w) := by
      rcases hwB.2 with hfix | hlt
      · rw [hfix]; exact ⟨G.ne_of_adj hadj.symm, p.rank_lt_self hadj.symm⟩
      · exact ⟨fun h => by rw [h] at hlt; omega, hlt⟩
    have hfw : μ.val f ≠ w := fun h => hwf.1 (by rw [← h, μ.2 f])
    have hle : p.rank f (μ.val f) ≤ p.rank f w := by
      by_contra hgt; push_neg at hgt
      exact hμ.2 f w ⟨hadj, hfw, by omega, by omega⟩
    have hne : μ.val f ≠ f := by
      intro hfix; rw [hfix] at hle; have := p.rank_lt_self hadj; omega
    have hadjμ : G.Adj f (μ.val f) := (hμ.1 f).resolve_left hne
    have hrne : p.rank f (μ.val f) ≠ p.rank f w :=
      fun h => hfw (p.rank_inj f (μ.val f) w hadjμ hadj h)
    exact ⟨hfF', hne, by rw [hmf]; omega⟩
  have hA_maps_B : ∀ f ∈ A, μ.val f ∈ B := by
    intro f hfA
    simp only [A, B, Finset.mem_filter] at hfA ⊢
    have hadjμ : G.Adj f (μ.val f) := (hμ.1 f).resolve_left hfA.2.1
    have hwW : μ.val f ∈ workers c := by
      have hne := hc f (μ.val f) hadjμ; have a := mem_firms.mp (hF hfA.1)
      exact mem_workers.mpr (by cases h : c (μ.val f) <;> simp_all)
    have hwW' : μ.val f ∈ W' := by
      by_contra hnot; have := hfdom f hfA.1 (μ.val f) hwW hadjμ hnot; omega
    refine ⟨hwW', Or.inr ?_⟩
    set w := μ.val f
    rw [μ.2 f]
    by_contra hle; push_neg at hle
    have hne_fw : τ.val f ≠ w := fun h => by rw [h] at hfA; exact lt_irrefl _ hfA.2.2
    have hne_wf : τ.val w ≠ f := fun h => hne_fw (by rw [← h, τ.2 w])
    have hadjτ : G.Adj w (τ.val w) := by
      have := hτ_acc (τ.val w) (hτW w hwW'); rw [τ.2 w] at this; exact this.symm
    have hrne : p.rank w (τ.val w) ≠ p.rank w f :=
      fun h => hne_wf (p.rank_inj w (τ.val w) f hadjτ hadjμ.symm h)
    exact hτ_stab f hfA.1 w hwW' hadjμ hne_fw ⟨hfA.2.2, by omega⟩
  have hB_eq_img : A.image μ.val = B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw; rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩; exact hA_maps_B f hf
    · rw [Finset.card_image_of_injective _ μ.val.injective]; exact hB_le_A
  have hW_maps : ∀ w ∈ W', μ.val w ∈ F' := by
    intro w hw
    by_cases hwB : w ∈ B
    · rw [← hB_eq_img] at hwB
      rcases Finset.mem_image.mp hwB with ⟨f, hfA, rfl⟩
      rw [μ.2 f]; exact (Finset.mem_filter.mp hfA).1
    · have hnot : ¬ (μ.val w = w ∨ p.rank w (τ.val w) < p.rank w (μ.val w)) :=
        fun h => hwB (Finset.mem_filter.mpr ⟨hw, h⟩)
      push_neg at hnot
      have hadjμ : G.Adj w (μ.val w) := (hμ.1 w).resolve_left hnot.1
      have hfF : μ.val w ∈ firms c := by
        have hne := hc w (μ.val w) hadjμ; have a := mem_workers.mp (hW hw)
        exact mem_firms.mpr (by cases h : c (μ.val w) <;> simp_all)
      by_contra hnotF
      have := hwdom w hw (μ.val w) hfF hadjμ hnotF; omega
  have hcard_eq : F'.card = W'.card :=
    Finset.card_bij (fun f _ => τ.val f) (fun f hf => hτF f hf)
      (fun _ _ _ _ h => τ.val.injective h) (fun w hw => ⟨τ.val w, hτW w hw, τ.2 w⟩)
  have hF_eq_img : W'.image μ.val = F' := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro f hf; rcases Finset.mem_image.mp hf with ⟨w, hw, rfl⟩; exact hW_maps w hw
    · rw [Finset.card_image_of_injective _ μ.val.injective, hcard_eq]
  refine ⟨fun f hf => ?_, hW_maps⟩
  rw [← hF_eq_img] at hf
  rcases Finset.mem_image.mp hf with ⟨w, hw, rfl⟩
  rwa [μ.2 w]

/-- Soundness of the outsider-pruning strict-fragment test: whenever
`hasStrictFragmentGenBool hc p = true` on any 2-colored graph `(G, c, p)`, a non-trivial
strict fragment exists. -/
theorem hasStrictFragmentGenBool_sound {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (h : hasStrictFragmentGenBool hc p = true) :
    HasNontrivialStrictFragment G c p := by
  unfold hasStrictFragmentGenBool at h
  rcases of_decide_eq_true h with ⟨fStar, hfS, f₀, hf₀, hdiff0⟩
  set μF := firmOptimalGen hc p
  set μW := workerOptimalGen hc p
  set FM := matchedFirms c μF
  set WM := matchedWorkers c μF
  set st := fragIterGen hc p (Fintype.card α) (FM.erase fStar, WM)
  set F' := st.1
  set W' := st.2
  have hFM_sub : FM.erase fStar ⊆ firms c :=
    (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hWM_sub : WM ⊆ workers c := Finset.filter_subset _ _
  have hsub := fragStepGen_iterate_sub hc p (FM.erase fStar, WM) (Fintype.card α)
  rw [← fragIterGen_eq_iterate hc p (Fintype.card α) (FM.erase fStar, WM)] at hsub
  have hF_sub : F' ⊆ firms c := hsub.1.trans hFM_sub
  have hW_sub : W' ⊆ workers c := hsub.2.trans hWM_sub
  have hfix : fragStepGen hc p st = st := fragIterGen_fixed hc p hFM_sub hWM_sub
  set τ := gsBipartite c p (prunedAccGen c p F' W')
    (prunedAccGen_symm c p F' W') (prunedAccGen_sub c p F' W')
    (fun u v ha => hc u v (prunedAccGen_sub c p F' W' u v ha))
  have hτ := gsBipartite_isKStable c p (prunedAccGen c p F' W')
    (prunedAccGen_symm c p F' W') (prunedAccGen_sub c p F' W')
    (fun u v ha => hc u v (prunedAccGen_sub c p F' W' u v ha))
  have hfixF : (F'.filter fun f => τ.val f ≠ f) = F' := congrArg Prod.fst hfix
  have hfixW : (W'.filter fun w => τ.val w ≠ w) = W' := congrArg Prod.snd hfix
  have hτ_neF : ∀ f ∈ F', τ.val f ≠ f := fun f hf => by
    rw [← hfixF] at hf; exact (Finset.mem_filter.mp hf).2
  have hτ_neW : ∀ w ∈ W', τ.val w ≠ w := fun w hw => by
    rw [← hfixW] at hw; exact (Finset.mem_filter.mp hw).2
  have hτ_dirF : ∀ f ∈ F', G.Adj f (τ.val f) ∧ τ.val f ∈ W' ∧
      (∀ w' ∈ workers c, (G.Adj f w' ∧ w' ∉ W') → p.rank f (τ.val f) < p.rank f w') ∧
      (∀ f' ∈ firms c, (G.Adj (τ.val f) f' ∧ f' ∉ F') → p.rank (τ.val f) f < p.rank (τ.val f) f') := by
    intro f hf
    have hacc : prunedAccGen c p F' W' f (τ.val f) = true := (hτ.1 f).resolve_left (hτ_neF f hf)
    rcases of_decide_eq_true hacc with ⟨hadj, h1 | h2⟩
    · exact ⟨hadj, h1.2.1, h1.2.2.1, h1.2.2.2⟩
    · exfalso
      have a := mem_firms.mp (hF_sub hf); have b := mem_workers.mp (hW_sub h2.2.1)
      rw [b] at a; exact Bool.noConfusion a
  have hτ_dirW : ∀ w ∈ W', τ.val w ∈ F' ∧
      (∀ f' ∈ firms c, (G.Adj w f' ∧ f' ∉ F') → p.rank w (τ.val w) < p.rank w f') := by
    intro w hw
    have hacc : prunedAccGen c p F' W' w (τ.val w) = true := (hτ.1 w).resolve_left (hτ_neW w hw)
    rcases of_decide_eq_true hacc with ⟨_, h1 | h2⟩
    · exfalso
      have a := mem_firms.mp (hF_sub h1.1); have b := mem_workers.mp (hW_sub hw)
      rw [b] at a; exact Bool.noConfusion a
    · exact ⟨h2.1, h2.2.2.2⟩
  have hτ_stab : ∀ f ∈ F', ∀ w ∈ W', G.Adj f w → τ.val f ≠ w →
      ¬ (p.rank f w < p.rank f (τ.val f) ∧ p.rank w f < p.rank w (τ.val w)) := by
    intro f hf w hw hadj hne ⟨hrf, hrw⟩
    have hacc : prunedAccGen c p F' W' f w = true := by
      refine decide_eq_true ⟨hadj, Or.inl ⟨hf, hw, ?_, ?_⟩⟩
      · intro w' hw' ⟨ha', hnot'⟩
        have := (hτ_dirF f hf).2.2.1 w' hw' ⟨ha', hnot'⟩; omega
      · intro f' hf' ⟨ha', hnot'⟩
        have := (hτ_dirW w hw).2 f' hf' ⟨ha', hnot'⟩; omega
    exact hτ.2 f w ⟨hacc, hne, Nat.succ_le_of_lt hrf, Nat.succ_le_of_lt hrw⟩
  have hF_stab := firmOptimalGen_isKStable hc p
  have hW_stab := workerOptimalGen_isKStable hc p
  have ⟨hμFF, hμFW⟩ := strict_pigeonhole_gen hc hF_sub hW_sub
    (fun f hf => (hτ_dirF f hf).2.1) (fun w hw => (hτ_dirW w hw).1)
    (fun f hf => (hτ_dirF f hf).1) hτ_stab
    (fun f hf w hw ha hn => (hτ_dirF f hf).2.2.1 w hw ⟨ha, hn⟩)
    (fun w hw f hf ha hn => (hτ_dirW w hw).2 f hf ⟨ha, hn⟩) hF_stab
  set μ := spliceMatching (fun f hf => (hτ_dirF f hf).2.1) (fun w hw => (hτ_dirW w hw).1) hμFF hμFW
  have hμ_val : ∀ x, μ.val x = if x ∈ F' ∨ x ∈ W' then τ.val x else μF.val x := fun _ => rfl
  have hdisjF : ∀ f ∈ firms c, f ∉ W' := fun f hf hw => by
    have a := mem_firms.mp hf; have b := mem_workers.mp (hW_sub hw); rw [b] at a; exact Bool.noConfusion a
  have hdisjW : ∀ w ∈ workers c, w ∉ F' := fun w hw hf => by
    have a := mem_workers.mp hw; have b := mem_firms.mp (hF_sub hf); rw [b] at a; exact Bool.noConfusion a
  have hμ_stable : IsKStable G p.rank 1 μ := by
    constructor
    · intro x; rw [hμ_val x]; split_ifs with hx
      · rcases hx with hf | hw
        · exact Or.inr (hτ_dirF x hf).1
        · have hf := (hτ_dirW x hw).1
          have ha := (hτ_dirF (τ.val x) hf).1
          rw [τ.2 x] at ha; exact Or.inr ha.symm
      · exact hF_stab.1 x
    · have hno_fw : ∀ f ∈ firms c, ∀ w ∈ workers c, ¬ IsKBlockingPair G p.rank 1 μ f w := by
        intro f hf w hw ⟨hadj, hne, hrf, hrw⟩
        by_cases hf' : f ∈ F' <;> by_cases hw' : w ∈ W'
        · simp only [hμ_val, hf', hw', true_or, or_true, ↓reduceIte] at hne hrf hrw
          exact hτ_stab f hf' w hw' hadj hne ⟨by omega, by omega⟩
        · simp only [hμ_val, hf', true_or, ↓reduceIte] at hrf
          have := (hτ_dirF f hf').2.2.1 w hw ⟨hadj, hw'⟩; omega
        · simp only [hμ_val, hw', or_true, ↓reduceIte] at hrw
          have := (hτ_dirW w hw').2 f hf ⟨hadj.symm, hf'⟩; omega
        · simp only [hμ_val, hf', hdisjF f hf, hw', hdisjW w hw, or_self, ↓reduceIte] at hne hrf hrw
          exact hF_stab.2 f w ⟨hadj, hne, hrf, hrw⟩
      intro u v hb
      have hcol := hc u v hb.1
      cases hcu : c u
      · have hcv : c v = true := by cases hv : c v <;> simp_all
        have hne' : μ.val v ≠ u := fun heq => hb.2.1 ((congrArg μ.val heq).symm.trans (μ.2 v))
        exact hno_fw v (mem_firms.mpr hcv) u (mem_workers.mpr hcu)
          ⟨hb.1.symm, hne', hb.2.2.2, hb.2.2.1⟩
      · have hcv : c v = false := by cases hv : c v <;> simp_all
        exact hno_fw u (mem_firms.mpr hcu) v (mem_workers.mpr hcv) hb
  have hfS_out : fStar ∉ F' := fun hx => (Finset.notMem_erase fStar FM) (hsub.1 hx)
  have hfS_f : fStar ∈ firms c := (Finset.mem_filter.mp hfS).1
  have hfS_m : μ.val fStar ≠ fStar := by
    rw [hμ_val fStar]; simp only [hfS_out, hdisjF fStar hfS_f, or_self, ↓reduceIte]
    exact (Finset.mem_filter.mp hfS).2
  refine ⟨F', W', ⟨μ, ⟨hμ_stable, hF_sub, hW_sub, ⟨f₀, hf₀⟩, ⟨fStar, hfS_f, hfS_m, hfS_out⟩,
    ?_, ?_, ?_, ?_⟩⟩, fun htriv => hdiff0 ((htriv μF μW hF_stab hW_stab).1 f₀ hf₀)⟩
  · intro f hf; rw [hμ_val f]; simp [hf, (hτ_dirF f hf).2.1]
  · intro w hw; rw [hμ_val w]; simp [hw, (hτ_dirW w hw).1]
  · intro f hf w hw ha hn; rw [hμ_val f]; simp [hf, (hτ_dirF f hf).2.2.1 w hw ⟨ha, hn⟩]
  · intro w hw f hf ha hn; rw [hμ_val w]; simp [hw, (hτ_dirW w hw).2 f hf ⟨ha, hn⟩]

/-- Soundness of `hasGeneralizedFragmentBool`:
whenever it returns `true` on any 2-colored graph `(G, c, p)`, `HasGeneralizedFragment G c p`
holds. -/
theorem hasGeneralizedFragmentBool_sound {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (h : hasGeneralizedFragmentBool hc p = true) :
    HasGeneralizedFragment G c p := by
  unfold hasGeneralizedFragmentBool at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact Or.inl (hasStrictFragmentGenBool_sound hc p h1)
  · exact Or.inr (hasGuardedFragmentBool_sound hc p h2)

/-- Corollary: whenever the no-stable-search test
`hasGeneralizedFragmentBool` returns `true`, some `1`-stable matching is not reached from some
acceptable unstable matching. -/
theorem not_any_of_hasGeneralizedFragmentBool {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (h : hasGeneralizedFragmentBool hc p = true) :
    ∃ M₀ μ₂ : Matching α,
      IsAcceptable G M₀ ∧ ¬ IsKStable G p.rank 1 M₀ ∧
      IsKStable G p.rank 1 μ₂ ∧ ¬ KReachable G p.rank 1 M₀ μ₂ :=
  not_any_of_hasGeneralizedFragment hc (hasGeneralizedFragmentBool_sound hc p h)

end StrictAlgoSound

end Roommates.Convergence.FragmentGen
