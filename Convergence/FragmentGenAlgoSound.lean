import Convergence.FragmentGenAlgo

/-!
# Soundness of the Guarded Fragment Test

Proves `hasGuardedFragmentBool_sound`: whenever `hasGuardedFragmentBool hc p = true` on any
2-colored graph `(G, c, p)`, a non-trivial guarded co-singleton fragment exists
(`HasNontrivialGuardedFragment G c p`), and hence some `1`-stable matching is not reached from some
acceptable unstable matching (`not_any_of_hasGuardedFragmentBool`).
-/

namespace Roommates.Convergence.FragmentGen

open Roommates Roommates.Convergence

section AlgoSound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Splice `(fStar, wStar)` onto a matching `τ` that leaves `fStar` and `wStar` single. -/
private def pairSpliceFun (τ : Matching α) (fStar wStar x : α) : α :=
  if x = fStar then wStar else if x = wStar then fStar else τ.val x

omit [Fintype α] in
private theorem pairSpliceFun_involutive (τ : Matching α) {fStar wStar : α}
    (hne : fStar ≠ wStar) (hf : τ.val fStar = fStar) (hw : τ.val wStar = wStar) :
    Function.Involutive (pairSpliceFun τ fStar wStar) := by
  intro x; unfold pairSpliceFun
  by_cases hxf : x = fStar
  · rw [hxf]; simp [hne.symm]
  by_cases hxw : x = wStar
  · rw [hxw]; simp
  · have h1 : τ.val x ≠ fStar := fun h => hxf (τ.val.injective (h.trans hf.symm))
    have h2 : τ.val x ≠ wStar := fun h => hxw (τ.val.injective (h.trans hw.symm))
    simp [hxf, hxw, h1, h2, τ.2 x]

private def pairSplice (τ : Matching α) {fStar wStar : α}
    (hne : fStar ≠ wStar) (hf : τ.val fStar = fStar) (hw : τ.val wStar = wStar) : Matching α :=
  ⟨(pairSpliceFun_involutive τ hne hf hw).toPerm _, pairSpliceFun_involutive τ hne hf hw⟩

/-- Helper: extract the firm-to-worker direction of `guardAccGen` using the 2-coloring. -/
private theorem guardAccDir_of_true {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} {μF : Matching α}
    {fStar wStar f w : α} (hf : c f = true)
    (hacc : guardAccGen p (matchedFirms c μF) (matchedWorkers c μF)
      (unmatchedFirms c μF) (unmatchedWorkers c μF) fStar wStar f w = true) :
    guardAccDir p (matchedFirms c μF) (matchedWorkers c μF)
      (unmatchedFirms c μF) (unmatchedWorkers c μF) fStar wStar f w := by
  rcases of_decide_eq_true hacc with h1 | h2
  · exact h1
  · exfalso
    have hwF : f ∈ matchedWorkers c μF := Finset.mem_of_mem_erase h2.2.2.1
    have hcf : c f = false := mem_workers.mp (Finset.mem_filter.mp hwF).1
    rw [hf] at hcf; exact Bool.noConfusion hcf

/-- Helper: `matchedFirms` and `matchedWorkers` of any `1`-stable matching have equal size. -/
private theorem card_matchedFirms_eq_matchedWorkers {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {μ : Matching α} (hμ : IsKStable G p.rank 1 μ) :
    (matchedFirms c μ).card = (matchedWorkers c μ).card := by
  refine Finset.card_bij (fun f _ => μ.val f) ?_ (fun _ _ _ _ h => μ.val.injective h) ?_
  · intro f hf
    simp only [matchedFirms, matchedWorkers, Finset.mem_filter, mem_firms, mem_workers] at hf ⊢
    have hadj := (hμ.1 f).resolve_left hf.2
    have hcol := hc f (μ.val f) hadj
    exact ⟨by cases h : c (μ.val f) <;> simp_all, fun h => hf.2 (h.symm.trans (μ.2 f))⟩
  · intro w hw
    simp only [matchedFirms, matchedWorkers, Finset.mem_filter, mem_firms, mem_workers] at hw ⊢
    have hadj := (hμ.1 w).resolve_left hw.2
    have hcol := hc w (μ.val w) hadj
    exact ⟨μ.val w, ⟨by cases h : c (μ.val w) <;> simp_all,
      fun h => hw.2 (h.symm.trans (μ.2 w))⟩, μ.2 w⟩

/-- Helper: if `guardGSGen` matches every firm in `FM.erase fStar`, then it bijects
`FM.erase fStar` onto `WM.erase wStar` and leaves every other vertex fixed. -/
private theorem guardGS_bijects {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {fStar wStar : α}
    (hfS : fStar ∈ matchedFirms c (firmOptimalGen hc p))
    (hwS : wStar ∈ matchedWorkers c (firmOptimalGen hc p))
    (hall : ∀ f ∈ (matchedFirms c (firmOptimalGen hc p)).erase fStar,
      (guardGSGen hc p (matchedFirms c (firmOptimalGen hc p))
        (matchedWorkers c (firmOptimalGen hc p))
        (unmatchedFirms c (firmOptimalGen hc p))
        (unmatchedWorkers c (firmOptimalGen hc p)) fStar wStar).val f ≠ f) :
    let μF := firmOptimalGen hc p
    let FM := matchedFirms c μF
    let WM := matchedWorkers c μF
    let τ := guardGSGen hc p FM WM (unmatchedFirms c μF) (unmatchedWorkers c μF) fStar wStar
    (∀ f ∈ FM.erase fStar, τ.val f ∈ WM.erase wStar ∧
      guardAccDir p FM WM (unmatchedFirms c μF) (unmatchedWorkers c μF) fStar wStar f (τ.val f)) ∧
    (∀ w ∈ WM.erase wStar, τ.val w ∈ FM.erase fStar ∧
      guardAccDir p FM WM (unmatchedFirms c μF) (unmatchedWorkers c μF) fStar wStar (τ.val w) w) ∧
    (∀ x, x ∉ FM.erase fStar → x ∉ WM.erase wStar → τ.val x = x) := by
  set μF := firmOptimalGen hc p
  set FM := matchedFirms c μF
  set WM := matchedWorkers c μF
  set UF := unmatchedFirms c μF
  set UW := unmatchedWorkers c μF
  set τ := guardGSGen hc p FM WM UF UW fStar wStar
  have hτ := gsBipartite_isKStable c p (guardAccGen p FM WM UF UW fStar wStar)
    (guardAccGen_symm p FM WM UF UW fStar wStar) (guardAccGen_sub p FM WM UF UW fStar wStar)
    (fun u v h => hc u v (guardAccGen_sub p FM WM UF UW fStar wStar u v h))
  have hF_maps : ∀ f ∈ FM.erase fStar, τ.val f ∈ WM.erase wStar ∧
      guardAccDir p FM WM UF UW fStar wStar f (τ.val f) := by
    intro f hf
    have hacc : guardAccGen p FM WM UF UW fStar wStar f (τ.val f) = true :=
      (hτ.1 f).resolve_left (hall f hf)
    have hcf : c f = true := mem_firms.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hf)).1
    have hdir := guardAccDir_of_true hcf hacc
    exact ⟨hdir.2.2.1, hdir⟩
  have hcard_eq : (FM.erase fStar).card = (WM.erase wStar).card := by
    rw [Finset.card_erase_of_mem hfS, Finset.card_erase_of_mem hwS,
      card_matchedFirms_eq_matchedWorkers hc (firmOptimalGen_isKStable hc p)]
  have himg_eq : (FM.erase fStar).image τ.val = WM.erase wStar := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
      exact (hF_maps f hf).1
    · rw [Finset.card_image_of_injective _ τ.val.injective, hcard_eq]
  have hW_maps : ∀ w ∈ WM.erase wStar, τ.val w ∈ FM.erase fStar ∧
      guardAccDir p FM WM UF UW fStar wStar (τ.val w) w := by
    intro w hw
    rw [← himg_eq] at hw
    rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
    rw [τ.2 f]
    exact ⟨hf, (hF_maps f hf).2⟩
  have hout : ∀ x, x ∉ FM.erase fStar → x ∉ WM.erase wStar → τ.val x = x := by
    intro x hxf hxw
    by_contra hne
    have hacc : guardAccGen p FM WM UF UW fStar wStar x (τ.val x) = true :=
      (hτ.1 x).resolve_left hne
    rcases of_decide_eq_true hacc with h1 | h2
    · exact hxf h1.2.1
    · exact hxw h2.2.2.1
  exact ⟨hF_maps, hW_maps, hout⟩

/-- Soundness of the guarded-fragment test: if `hasGuardedFragmentBool`
returns `true` on any 2-colored graph `(G, c, p)`, then a non-trivial guarded co-singleton
fragment exists. -/
theorem hasGuardedFragmentBool_sound {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (h : hasGuardedFragmentBool hc p = true) :
    HasNontrivialGuardedFragment G c p := by
  unfold hasGuardedFragmentBool at h
  rcases of_decide_eq_true h with
    ⟨fStar, hfS, wStar, hwS, hadj_fw, ⟨f₀, hf₀, hdiff0⟩, huf_star, huw_star, hall⟩
  set μF := firmOptimalGen hc p
  set μW := workerOptimalGen hc p
  set FM := matchedFirms c μF
  set WM := matchedWorkers c μF
  set UF := unmatchedFirms c μF
  set UW := unmatchedWorkers c μF
  set τ := guardGSGen hc p FM WM UF UW fStar wStar
  have hF := firmOptimalGen_isKStable hc p
  have hW := workerOptimalGen_isKStable hc p
  have hτ := gsBipartite_isKStable c p (guardAccGen p FM WM UF UW fStar wStar)
    (guardAccGen_symm p FM WM UF UW fStar wStar) (guardAccGen_sub p FM WM UF UW fStar wStar)
    (fun u v ha => hc u v (guardAccGen_sub p FM WM UF UW fStar wStar u v ha))
  have ⟨hF_maps, hW_maps, hτ_out⟩ := guardGS_bijects hc p hfS hwS hall
  have hfS_f : fStar ∈ firms c := (Finset.mem_filter.mp hfS).1
  have hwS_w : wStar ∈ workers c := (Finset.mem_filter.mp hwS).1
  have hfw_ne : fStar ≠ wStar := G.ne_of_adj hadj_fw
  have hf_notW : fStar ∉ WM.erase wStar := fun hx => by
    have a := mem_firms.mp hfS_f
    have b := mem_workers.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
    rw [b] at a; exact Bool.noConfusion a
  have hw_notF : wStar ∉ FM.erase fStar := fun hx => by
    have a := mem_workers.mp hwS_w
    have b := mem_firms.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
    rw [b] at a; exact Bool.noConfusion a
  have hτf : τ.val fStar = fStar := hτ_out fStar (Finset.notMem_erase _ _) hf_notW
  have hτw : τ.val wStar = wStar := hτ_out wStar hw_notF (Finset.notMem_erase _ _)
  set μ := pairSplice τ hfw_ne hτf hτw
  have hμ_val : ∀ x, μ.val x = if x = fStar then wStar else if x = wStar then fStar else τ.val x :=
    fun _ => rfl
  have hμ_f : μ.val fStar = wStar := by simp [hμ_val]
  have hμ_w : μ.val wStar = fStar := by simp [hμ_val, hfw_ne.symm]
  have hμ_out : ∀ x, x ≠ fStar → x ≠ wStar → μ.val x = τ.val x := by
    intro x h1 h2; simp [hμ_val, h1, h2]
  have hμ_acc : IsAcceptable G μ := by
    intro x; rw [hμ_val x]; split_ifs with h1 h2
    · subst h1; exact Or.inr hadj_fw
    · subst h2; exact Or.inr hadj_fw.symm
    · rcases hτ.1 x with hfix | hacc
      · exact Or.inl hfix
      · exact Or.inr (guardAccGen_sub p FM WM UF UW fStar wStar x (τ.val x) hacc)
  have hno_fw : ∀ f ∈ firms c, ∀ w ∈ workers c, ¬ IsKBlockingPair G p.rank 1 μ f w := by
    intro f hf w hw ⟨hadj, hne, hrf, hrw⟩
    have hf_ne_wS : f ≠ wStar := fun h => by
      have a := mem_firms.mp hf; have b := mem_workers.mp hwS_w; rw [h, b] at a; exact Bool.noConfusion a
    have hw_ne_fS : w ≠ fStar := fun h => by
      have a := mem_workers.mp hw; have b := mem_firms.mp hfS_f; rw [h, b] at a; exact Bool.noConfusion a
    by_cases hfM : f ∈ FM <;> by_cases hwM : w ∈ WM
    · by_cases hfe : f = fStar <;> by_cases hwe : w = wStar
      · rw [hfe, hwe] at hne; exact hne hμ_f
      · rw [hfe] at hadj hrf hrw
        have hw_er : w ∈ WM.erase wStar := Finset.mem_erase.mpr ⟨hwe, hwM⟩
        have hdir := (hW_maps w hw_er).2
        rw [hμ_f] at hrf
        rw [hμ_out w hw_ne_fS hwe] at hrw
        have hlt_uw : ∀ u ∈ UW, G.Adj fStar u → p.rank fStar w < p.rank fStar u := by
          intro u hu ha; have := huw_star u hu ha; omega
        have hlt_wf : p.rank w (τ.val w) < p.rank w fStar := hdir.2.2.2.2.2.2 ⟨hadj, hlt_uw⟩
        omega
      · rw [hwe] at hadj hrf hrw
        have hf_er : f ∈ FM.erase fStar := Finset.mem_erase.mpr ⟨hfe, hfM⟩
        have hdir := (hF_maps f hf_er).2
        rw [hμ_w] at hrw
        rw [hμ_out f hfe hf_ne_wS] at hrf
        have hlt_uf : ∀ u ∈ UF, G.Adj u wStar → p.rank wStar f < p.rank wStar u := by
          intro u hu ha; have := huf_star u hu ha; omega
        have hlt_fw : p.rank f (τ.val f) < p.rank f wStar := hdir.2.2.2.2.2.1 ⟨hadj, hlt_uf⟩
        omega
      · have hf_er : f ∈ FM.erase fStar := Finset.mem_erase.mpr ⟨hfe, hfM⟩
        have hw_er : w ∈ WM.erase wStar := Finset.mem_erase.mpr ⟨hwe, hwM⟩
        have hdirF := (hF_maps f hf_er).2
        have hdirW := (hW_maps w hw_er).2
        rw [hμ_out f hfe hf_ne_wS] at hne hrf
        rw [hμ_out w hw_ne_fS hwe] at hrw
        have hdir_fw : guardAccDir p FM WM UF UW fStar wStar f w := by
          refine ⟨hadj, hf_er, hw_er, ?_, ?_, ?_, ?_⟩
          · intro u hu ha
            have : p.rank f (τ.val f) < p.rank f u := hdirF.2.2.2.1 u hu ha; omega
          · intro u hu ha
            have : p.rank w (τ.val w) < p.rank w u := hdirW.2.2.2.2.1 u hu ha; omega
          · intro hc1
            have : p.rank f (τ.val f) < p.rank f wStar := hdirF.2.2.2.2.2.1 hc1; omega
          · intro hc2
            have : p.rank w (τ.val w) < p.rank w fStar := hdirW.2.2.2.2.2.2 hc2; omega
        have hacc_fw : guardAccGen p FM WM UF UW fStar wStar f w = true :=
          decide_eq_true (Or.inl hdir_fw)
        exact hτ.2 f w ⟨hacc_fw, hne, hrf, hrw⟩
    · have hwU : w ∈ UW := Finset.mem_filter.mpr ⟨hw, by
        by_contra hne_w; exact hwM (Finset.mem_filter.mpr ⟨hw, hne_w⟩)⟩
      by_cases hfe : f = fStar
      · rw [hfe] at hadj hrf; rw [hμ_f] at hrf; have := huw_star w hwU hadj; omega
      · have hf_er : f ∈ FM.erase fStar := Finset.mem_erase.mpr ⟨hfe, hfM⟩
        have hdir := (hF_maps f hf_er).2
        rw [hμ_out f hfe hf_ne_wS] at hrf
        have : p.rank f (τ.val f) < p.rank f w := hdir.2.2.2.1 w hwU hadj; omega
    · have hfU : f ∈ UF := Finset.mem_filter.mpr ⟨hf, by
        by_contra hne_f; exact hfM (Finset.mem_filter.mpr ⟨hf, hne_f⟩)⟩
      by_cases hwe : w = wStar
      · rw [hwe] at hadj hrw; rw [hμ_w] at hrw; have := huf_star f hfU hadj; omega
      · have hw_er : w ∈ WM.erase wStar := Finset.mem_erase.mpr ⟨hwe, hwM⟩
        have hdir := (hW_maps w hw_er).2
        rw [hμ_out w hw_ne_fS hwe] at hrw
        have : p.rank w (τ.val w) < p.rank w f := hdir.2.2.2.2.1 f hfU hadj; omega
    · have hf_fix : μF.val f = f := by
        by_contra hne_f; exact hfM (Finset.mem_filter.mpr ⟨hf, hne_f⟩)
      have hw_fix : μF.val w = w := by
        by_contra hne_w; exact hwM (Finset.mem_filter.mpr ⟨hw, hne_w⟩)
      exact stable_not_adj_single hF hadj hf_fix hw_fix
  have hμ_stable : IsKStable G p.rank 1 μ := by
    refine ⟨hμ_acc, fun u v hb => ?_⟩
    have hcol := hc u v hb.1
    cases hcu : c u
    · have hcv : c v = true := by cases hv : c v <;> simp_all
      have hne' : μ.val v ≠ u := fun h => hb.2.1 ((congrArg μ.val h).symm.trans (μ.2 v))
      exact hno_fw v (mem_firms.mpr hcv) u (mem_workers.mpr hcu)
        ⟨hb.1.symm, hne', hb.2.2.2, hb.2.2.1⟩
    · have hcv : c v = false := by cases hv : c v <;> simp_all
      exact hno_fw u (mem_firms.mpr hcu) v (mem_workers.mpr hcv) hb
  -- Choose optimal guards `uF` (for `wStar`) and `uW` (for `fStar`).
  have hex_uF : ∃ uF : α,
      (uF = wStar ∨ (uF ∈ firms c ∧ μ.val uF = uF ∧ G.Adj uF wStar)) ∧
      (∀ u ∈ UF, G.Adj u wStar → uF ≠ wStar ∧ p.rank wStar uF ≤ p.rank wStar u) := by
    set SF := UF.filter fun u => G.Adj u wStar
    by_cases hne : SF.Nonempty
    · obtain ⟨uF, huF_mem, huF_min⟩ := Finset.exists_min_image SF (p.rank wStar) hne
      have ⟨huF_U, huF_adj⟩ := Finset.mem_filter.mp huF_mem
      have ⟨huF_f, huF_fixF⟩ := Finset.mem_filter.mp huF_U
      have huF_notF : uF ∉ FM.erase fStar := fun hx =>
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2 huF_fixF
      have huF_notW : uF ∉ WM.erase wStar := fun hx => by
        have a := mem_firms.mp huF_f
        have b := mem_workers.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
        rw [b] at a; exact Bool.noConfusion a
      have huF_ne_f : uF ≠ fStar := fun heq => (Finset.mem_filter.mp hfS).2 (heq ▸ huF_fixF)
      have huF_ne_w : uF ≠ wStar := G.ne_of_adj huF_adj
      have huF_fix : μ.val uF = uF := by
        rw [hμ_out uF huF_ne_f huF_ne_w]; exact hτ_out uF huF_notF huF_notW
      exact ⟨uF, Or.inr ⟨huF_f, huF_fix, huF_adj⟩,
        fun u hu ha => ⟨huF_ne_w, huF_min u (Finset.mem_filter.mpr ⟨hu, ha⟩)⟩⟩
    · refine ⟨wStar, Or.inl rfl, fun u hu ha => False.elim (hne ⟨u, Finset.mem_filter.mpr ⟨hu, ha⟩⟩)⟩
  have hex_uW : ∃ uW : α,
      (uW = fStar ∨ (uW ∈ workers c ∧ μ.val uW = uW ∧ G.Adj fStar uW)) ∧
      (∀ u ∈ UW, G.Adj fStar u → uW ≠ fStar ∧ p.rank fStar uW ≤ p.rank fStar u) := by
    set SW := UW.filter fun u => G.Adj fStar u
    by_cases hne : SW.Nonempty
    · obtain ⟨uW, huW_mem, huW_min⟩ := Finset.exists_min_image SW (p.rank fStar) hne
      have ⟨huW_U, huW_adj⟩ := Finset.mem_filter.mp huW_mem
      have ⟨huW_w, huW_fixF⟩ := Finset.mem_filter.mp huW_U
      have huW_notW : uW ∉ WM.erase wStar := fun hx =>
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2 huW_fixF
      have huW_notF : uW ∉ FM.erase fStar := fun hx => by
        have a := mem_workers.mp huW_w
        have b := mem_firms.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
        rw [b] at a; exact Bool.noConfusion a
      have huW_ne_w : uW ≠ wStar := fun heq => (Finset.mem_filter.mp hwS).2 (heq ▸ huW_fixF)
      have huW_ne_f : uW ≠ fStar := G.ne_of_adj huW_adj.symm
      have huW_fix : μ.val uW = uW := by
        rw [hμ_out uW huW_ne_f huW_ne_w]; exact hτ_out uW huW_notF huW_notW
      exact ⟨uW, Or.inr ⟨huW_w, huW_fix, huW_adj⟩,
        fun u hu ha => ⟨huW_ne_f, huW_min u (Finset.mem_filter.mpr ⟨hu, ha⟩)⟩⟩
    · refine ⟨fStar, Or.inl rfl, fun u hu ha => False.elim (hne ⟨u, Finset.mem_filter.mpr ⟨hu, ha⟩⟩)⟩
  rcases hex_uF with ⟨uF, huF_g, huF_best⟩
  rcases hex_uW with ⟨uW, huW_g, huW_best⟩
  have hf₀_ne : f₀ ≠ fStar := (Finset.mem_erase.mp hf₀).1
  have hf₀_f : f₀ ∈ firms c := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hf₀)).1
  have hf₀_ne_w : f₀ ≠ wStar := fun heq => by
    have a := mem_firms.mp hf₀_f; have b := mem_workers.mp hwS_w; rw [heq, b] at a
    exact Bool.noConfusion a
  have hf₀_m : μ.val f₀ ≠ f₀ := by rw [hμ_out f₀ hf₀_ne hf₀_ne_w]; exact hall f₀ hf₀
  have hGuarded : IsGuardedFragment G c p μ fStar wStar uF uW := by
    refine ⟨hμ_stable, hfS_f, hwS_w, hμ_f, ⟨f₀, hf₀_f, hf₀_m, hf₀_ne⟩, huF_g, huW_g, ?_, ?_⟩
    · intro f hf hmf hfn hadj hlt
      have hf_notW : f ∉ WM.erase wStar := fun hx => by
        have a := mem_firms.mp hf
        have b := mem_workers.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
        rw [b] at a; exact Bool.noConfusion a
      have hf_er : f ∈ FM.erase fStar := by
        by_contra hnot
        rw [hμ_out f hfn (G.ne_of_adj hadj)] at hmf
        exact hmf (hτ_out f hnot hf_notW)
      have hdir := (hF_maps f hf_er).2
      rw [hμ_out f hfn (G.ne_of_adj hadj)] at hlt
      have hex : ∃ u ∈ UF, G.Adj u wStar ∧ p.rank wStar u ≤ p.rank wStar f := by
        by_contra hall_gt; push_neg at hall_gt
        have : p.rank f (τ.val f) < p.rank f wStar := hdir.2.2.2.2.2.1 ⟨hadj, hall_gt⟩; omega
      rcases hex with ⟨u, huU, ha_u, hle_u⟩
      have ⟨huF_ne, hle_best⟩ := huF_best u huU ha_u
      have huF_adj : G.Adj uF wStar := (huF_g.resolve_left huF_ne).2.2
      have huF_fix : μ.val uF = uF := (huF_g.resolve_left huF_ne).2.1
      have hne_uf : uF ≠ f := fun heq => hmf (heq ▸ huF_fix)
      have hrne : p.rank wStar uF ≠ p.rank wStar f :=
        fun heq => hne_uf (p.rank_inj wStar uF f huF_adj.symm hadj.symm heq)
      exact ⟨huF_ne, by omega⟩
    · intro w hw hmw hwn hadj hlt
      have hw_notF : w ∉ FM.erase fStar := fun hx => by
        have a := mem_workers.mp hw
        have b := mem_firms.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
        rw [b] at a; exact Bool.noConfusion a
      have hw_er : w ∈ WM.erase wStar := by
        by_contra hnot
        rw [hμ_out w (G.ne_of_adj hadj.symm) hwn] at hmw
        exact hmw (hτ_out w hw_notF hnot)
      have hdir := (hW_maps w hw_er).2
      rw [hμ_out w (G.ne_of_adj hadj.symm) hwn] at hlt
      have hex : ∃ u ∈ UW, G.Adj fStar u ∧ p.rank fStar u ≤ p.rank fStar w := by
        by_contra hall_gt; push_neg at hall_gt
        have : p.rank w (τ.val w) < p.rank w fStar := hdir.2.2.2.2.2.2 ⟨hadj, hall_gt⟩; omega
      rcases hex with ⟨u, huU, ha_u, hle_u⟩
      have ⟨huW_ne, hle_best⟩ := huW_best u huU ha_u
      have huW_adj : G.Adj fStar uW := (huW_g.resolve_left huW_ne).2.2
      have huW_fix : μ.val uW = uW := (huW_g.resolve_left huW_ne).2.1
      have hne_uw : uW ≠ w := fun heq => hmw (heq ▸ huW_fix)
      have hrne : p.rank fStar uW ≠ p.rank fStar w :=
        fun heq => hne_uw (p.rank_inj fStar uW w huW_adj hadj heq)
      exact ⟨huW_ne, by omega⟩
  by_cases hμF_eq : μF.val f₀ = μ.val f₀
  · exact ⟨μ, μW, fStar, wStar, uF, uW, hGuarded, hW, f₀, hf₀_f, hf₀_m, hf₀_ne,
      fun heq => hdiff0 (hμF_eq.trans heq.symm)⟩
  · exact ⟨μ, μF, fStar, wStar, uF, uW, hGuarded, hF, f₀, hf₀_f, hf₀_m, hf₀_ne, hμF_eq⟩

/-- Direct corollary: whenever `hasGuardedFragmentBool` returns `true`, some `1`-stable matching
is not reached from some acceptable unstable matching. -/
theorem not_any_of_hasGuardedFragmentBool {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (h : hasGuardedFragmentBool hc p = true) :
    ∃ M₀ μ₂ : Matching α,
      IsAcceptable G M₀ ∧ ¬ IsKStable G p.rank 1 M₀ ∧
      IsKStable G p.rank 1 μ₂ ∧ ¬ KReachable G p.rank 1 M₀ μ₂ :=
  not_any_of_hasGeneralizedFragment hc (Or.inr (hasGuardedFragmentBool_sound hc p h))

end AlgoSound

end Roommates.Convergence.FragmentGen
