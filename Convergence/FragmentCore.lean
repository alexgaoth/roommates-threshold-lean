import Convergence.FragmentGS

/-!
# Iterated Outsider-Pruning Algorithm for Non-Trivial Fragments

Proves the subgraph bijection lemma (`fragment_subgraph_bijection`, yielding Rudov's Lemma 1),
defines the computable decision procedure `hasNontrivialFragmentBool` (no search over subsets or
all stable matchings; running-time bounds are analyzed informally and not proved in Lean), and
establishes the equivalence `hasNontrivialFragment_iff_algo`.
-/

namespace Roommates.Convergence

section CoreAlgo

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Subgraph bijection lemma: any `1`-stable matching of a subgraph containing the inducing
edges of a fragment `(F', W')` bijects `F'` onto `W'`. -/
theorem fragment_subgraph_bijection {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) {p : GraphProfile G}
    {F' W' : Finset α} {μbar : Matching α} (hfrag : IsFragmentInducedBy G c p F' W' μbar)
    (acc : α → α → Bool) (hsym : ∀ u v, acc u v = acc v u)
    (hsub : ∀ u v, acc u v = true → G.Adj u v)
    (hkeep : ∀ f ∈ F', acc f (μbar.val f) = true)
    {τ : Matching α} (hτ : IsKStable (subGraph G acc hsym hsub) p.rank 1 τ) :
    (∀ f ∈ F', τ.val f ∈ W') ∧ (∀ w ∈ W', τ.val w ∈ F') := by
  let A := F'.filter fun f => τ.val f ≠ f ∧ p.rank f (τ.val f) < p.rank f (μbar.val f)
  let B := W'.filter fun w => τ.val w = w ∨ p.rank w (μbar.val w) < p.rank w (τ.val w)
  have hB_le_A : B.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn μbar.val ?_ fun _ _ _ _ h => μbar.val.injective h
    intro w hwB
    simp only [Finset.mem_coe, B, A, Finset.mem_filter] at hwB ⊢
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
      by_contra hgt; push_neg at hgt
      exact hτ.2 f w ⟨hacc, hfw, by omega, by omega⟩
    have hne : τ.val f ≠ f := by
      intro hfix; rw [hfix] at hle; have := p.rank_lt_self hadj; omega
    have hadjτ : G.Adj f (τ.val f) := hsub f (τ.val f) ((hτ.1 f).resolve_left hne)
    have hrne : p.rank f (τ.val f) ≠ p.rank f w :=
      fun h => hfw (p.rank_inj f (τ.val f) w hadjτ hadj h)
    exact ⟨hfF', hne, by rw [hmf]; omega⟩
  have hτA_sub_B : A.image τ.val ⊆ B := by
    intro w hw
    obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp hw
    simp only [A, B, Finset.mem_filter] at hfA ⊢
    have hadj : G.Adj f (τ.val f) := hsub f (τ.val f) ((hτ.1 f).resolve_left hfA.2.1)
    have hfF : f ∈ firms c := hfrag.sub_firms hfA.1
    have hwW : τ.val f ∈ workers c := by
      have hcol := (hM.complete f (τ.val f)).mp hadj
      simp only [mem_firms] at hfF; simp only [mem_workers]
      cases h : c (τ.val f) <;> simp_all
    have hwW' : τ.val f ∈ W' := by
      by_contra hnot
      have := hfrag.firm_dom f hfA.1 (τ.val f) hwW hnot
      omega
    have hne_bar : μbar.val f ≠ τ.val f := fun h => by rw [h] at hfA; omega
    have hle : p.rank (τ.val f) (μbar.val (τ.val f)) ≤ p.rank (τ.val f) f := by
      by_contra hgt; push_neg at hgt
      exact hfrag.internal_stable f hfA.1 (τ.val f) hwW' hne_bar ⟨hfA.2.2, hgt⟩
    have hne_bar' : μbar.val (τ.val f) ≠ f := fun h => hne_bar ((congrArg μbar.val h).symm.trans (μbar.2 (τ.val f)))
    have hadj_bar : G.Adj (τ.val f) (μbar.val (τ.val f)) := by
      apply (hM.complete _ _).mpr
      have h1 := mem_workers.mp hwW
      have h2 := mem_firms.mp (hfrag.sub_firms (hfrag.maps_workers (τ.val f) hwW'))
      simp [h1, h2]
    have hrne : p.rank (τ.val f) (μbar.val (τ.val f)) ≠ p.rank (τ.val f) f :=
      fun h => hne_bar' (p.rank_inj (τ.val f) _ f hadj_bar hadj.symm h)
    refine ⟨hwW', Or.inr ?_⟩
    rw [τ.2 f]; omega
  have hτA_eq_B : A.image τ.val = B := by
    refine Finset.eq_of_subset_of_card_le hτA_sub_B ?_
    rw [Finset.card_image_of_injective A τ.val.injective]
    exact hB_le_A
  have hW_to_F : ∀ w ∈ W', τ.val w ∈ F' := by
    intro w hwW'
    by_contra hnotF'
    have hwB : w ∈ B := by
      refine Finset.mem_filter.mpr ⟨hwW', ?_⟩
      by_cases hfix : τ.val w = w
      · exact Or.inl hfix
      · right
        have hadj : G.Adj w (τ.val w) := hsub w (τ.val w) ((hτ.1 w).resolve_left hfix)
        have hcol := (hM.complete w (τ.val w)).mp hadj
        have hcw := mem_workers.mp (hfrag.sub_workers hwW')
        have hτF : τ.val w ∈ firms c := by
          simp only [mem_firms]; cases h : c (τ.val w) <;> simp_all
        exact hfrag.worker_dom w hwW' (τ.val w) hτF hnotF'
    rw [← hτA_eq_B] at hwB
    obtain ⟨f, hfA, hfw⟩ := Finset.mem_image.mp hwB
    have hτw : τ.val w = f := by rw [← hfw, τ.2 f]
    exact hnotF' (hτw ▸ (Finset.mem_filter.mp hfA).1)
  have hF_to_W : ∀ f ∈ F', τ.val f ∈ W' := by
    have himg : W'.image τ.val = F' := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        exact hW_to_F w hw
      · rw [Finset.card_image_of_injective W' τ.val.injective, hfrag.card_eq]
    intro f hfF'
    rw [← himg] at hfF'
    obtain ⟨w, hwW', hwf⟩ := Finset.mem_image.mp hfF'
    rw [← hwf, τ.2 w]; exact hwW'
  exact ⟨hF_to_W, hW_to_F⟩

/-- Lemma 1 of Rudov's paper (compare Lemma 17 of Hoffman, Moeller and Paturi; see the header of
`Convergence.Fragment`): every stable matching of the full market maps `F'` bijectively onto `W'`. -/
theorem rudov_lemma1 {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) {p : GraphProfile G}
    {F' W' : Finset α} (hfrag : IsFragment G c p F' W')
    {μ : Matching α} (hμ : IsKStable G p.rank 1 μ) :
    (∀ f ∈ F', μ.val f ∈ W') ∧ (∀ w ∈ W', μ.val w ∈ F') := by
  obtain ⟨μbar, hbar⟩ := hfrag
  refine fragment_subgraph_bijection hM hbar (fun u v => decide (G.Adj u v))
    (fun u v => by simp [SimpleGraph.adj_comm]) (fun _ _ h => of_decide_eq_true h) ?_
    ((isKStable_subGraph_full_iff p μ).mpr hμ)
  intro f hfF'
  refine decide_eq_true ((hM.complete f (μbar.val f)).mpr ?_)
  have h1 := mem_firms.mp (hbar.sub_firms hfF')
  have h2 := mem_workers.mp (hbar.sub_workers (hbar.maps_firms f hfF'))
  simp [h1, h2]

/-- Outsider-pruned symmetric bipartite acceptability predicate on `(F_in, W_in)`. -/
def prunedAcc {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (F_in W_in : Finset α) (u v : α) : Bool :=
  decide (G.Adj u v ∧
    ((u ∈ F_in ∧ v ∈ W_in ∧
      (∀ w' ∈ workers c, w' ∉ W_in → p.rank u v < p.rank u w') ∧
      (∀ f' ∈ firms c, f' ∉ F_in → p.rank v u < p.rank v f')) ∨
     (v ∈ F_in ∧ u ∈ W_in ∧
      (∀ w' ∈ workers c, w' ∉ W_in → p.rank v u < p.rank v w') ∧
      (∀ f' ∈ firms c, f' ∉ F_in → p.rank u v < p.rank u f'))))

theorem prunedAcc_symm {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool)
    (p : GraphProfile G) (F_in W_in : Finset α) (u v : α) :
    prunedAcc c p F_in W_in u v = prunedAcc c p F_in W_in v u := by
  simp only [prunedAcc, SimpleGraph.adj_comm, or_comm]

theorem prunedAcc_sub {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool)
    (p : GraphProfile G) (F_in W_in : Finset α) (u v : α)
    (h : prunedAcc c p F_in W_in u v = true) : G.Adj u v :=
  (of_decide_eq_true h).1

/-- Gale-Shapley matching on the outsider-pruned subgraph `H(F_in, W_in)`. -/
def prunedGS {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (F_in W_in : Finset α) : Matching α :=
  gsBipartite c p (prunedAcc c p F_in W_in)
    (prunedAcc_symm c p F_in W_in) (prunedAcc_sub c p F_in W_in)
    (fun u v h => (hM.complete u v).mp (prunedAcc_sub c p F_in W_in u v h))

theorem prunedGS_isKStable {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (F_in W_in : Finset α) :
    IsKStable (subGraph G (prunedAcc c p F_in W_in) (prunedAcc_symm c p F_in W_in)
      (prunedAcc_sub c p F_in W_in)) p.rank 1 (prunedGS hM p F_in W_in) :=
  gsBipartite_isKStable _ _ _ _ _ _

/-- One pruning step: keep agents matched in `prunedGS`. -/
def fragStep {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (st : Finset α × Finset α) :
    Finset α × Finset α :=
  let τ := prunedGS hM p st.1 st.2
  (st.1.filter fun f => τ.val f ≠ f, st.2.filter fun w => τ.val w ≠ w)

/-- Early-stopping iteration of `fragStep` for fast concrete `#eval`. -/
def fragIter {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    ℕ → Finset α × Finset α → Finset α × Finset α
  | 0, st => st
  | k + 1, st =>
    let st' := fragStep hM p st
    if st' = st then st else fragIter hM p k st'

theorem fragIter_eq_iterate {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    ∀ k st, fragIter hM p k st = (fragStep hM p)^[k] st := by
  intro k
  induction k with
  | zero => intro st; rfl
  | succ k ih =>
    intro st
    simp only [fragIter]
    split_ifs with hfix
    · rw [Function.iterate_fixed hfix]
    · rw [ih, Function.iterate_succ_apply]

/-- Canonical candidate `(U_F(f*), U_W(f*))` computed in at most `|α|` pruning rounds avoiding `f*`. -/
def maxFragAvoiding {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (fStar : α) : Finset α × Finset α :=
  fragIter hM p (Fintype.card α) ((firms c).erase fStar, workers c)

theorem maxFragAvoiding_eq_iterate {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (fStar : α) :
    maxFragAvoiding hM p fStar = (fragStep hM p)^[Fintype.card α] ((firms c).erase fStar, workers c) :=
  fragIter_eq_iterate hM p _ _

/-- Computable decision procedure for `HasNontrivialFragment` (no subset or matching search; running time not proved in Lean). -/
def hasNontrivialFragmentBool {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) : Bool :=
  let μF := firmOptimal hM p
  let μW := workerOptimal hM p
  decide (∃ fStar ∈ firms c, ∃ f ∈ (maxFragAvoiding hM p fStar).1, μF.val f ≠ μW.val f)

theorem fragStep_sub {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (st : Finset α × Finset α) :
    (fragStep hM p st).1 ⊆ st.1 ∧ (fragStep hM p st).2 ⊆ st.2 :=
  ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩

theorem fragStep_iterate_sub {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (k : ℕ) (st : Finset α × Finset α) :
    ((fragStep hM p)^[k] st).1 ⊆ st.1 ∧ ((fragStep hM p)^[k] st).2 ⊆ st.2 := by
  induction k generalizing st with
  | zero => exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (fragStep hM p st)
    have h2 := fragStep_sub hM p st
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem maxFragAvoiding_fixed {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (fStar : α) :
    fragStep hM p (maxFragAvoiding hM p fStar) = maxFragAvoiding hM p fStar := by
  rw [maxFragAvoiding_eq_iterate]
  refine iterate_fixed_of_measure (fragStep hM p) (fun st => st.1.card + st.2.card) ?_ _ _ ?_
  · intro st hne
    have hsub := fragStep_sub hM p st
    have hc1 := Finset.card_le_card hsub.1
    have hc2 := Finset.card_le_card hsub.2
    have hne' : (fragStep hM p st).1 ≠ st.1 ∨ (fragStep hM p st).2 ≠ st.2 := by
      by_contra h; push_neg at h; exact hne (Prod.ext h.1 h.2)
    dsimp only
    rcases hne' with h1 | h2
    · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub.1, h1⟩); omega
    · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub.2, h2⟩); omega
  · dsimp only
    have h1 : ((firms c).erase fStar).card ≤ (firms c).card := Finset.card_erase_le
    have hw_eq : workers c = Finset.univ.filter (fun u => ¬ c u = true) := by
      ext u; simp [workers]
    have h2 : (firms c).card + (workers c).card = Fintype.card α := by
      rw [hw_eq]
      exact Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
        (p := fun u => c u = true)
    omega

/-- Maximality: every fragment avoiding `f*` is contained in `maxFragAvoiding f*`. -/
theorem fragment_subset_maxFragAvoiding {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G)
    {F' W' : Finset α} (hfrag : IsFragment G c p F' W') {fStar : α} (hnot : fStar ∉ F') :
    F' ⊆ (maxFragAvoiding hM p fStar).1 ∧ W' ⊆ (maxFragAvoiding hM p fStar).2 := by
  obtain ⟨μbar, hbar⟩ := hfrag
  have hstep : ∀ st : Finset α × Finset α, F' ⊆ st.1 ∧ W' ⊆ st.2 →
      F' ⊆ (fragStep hM p st).1 ∧ W' ⊆ (fragStep hM p st).2 := by
    intro st ⟨hF, hW⟩
    have hkeep : ∀ f ∈ F', prunedAcc c p st.1 st.2 f (μbar.val f) = true := by
      intro f hfF'
      have hwW' := hbar.maps_firms f hfF'
      have hadj : G.Adj f (μbar.val f) := (hM.complete _ _).mpr (by
        have h1 := mem_firms.mp (hbar.sub_firms hfF')
        have h2 := mem_workers.mp (hbar.sub_workers hwW'); simp [h1, h2])
      refine decide_eq_true ⟨hadj, Or.inl ⟨hF hfF', hW hwW', ?_, ?_⟩⟩
      · intro w' hw' hnotW; exact hbar.firm_dom f hfF' w' hw' (fun h => hnotW (hW h))
      · intro f' hf' hnotF
        have := hbar.worker_dom (μbar.val f) hwW' f' hf' (fun h => hnotF (hF h))
        rwa [μbar.2 f] at this
    have hbij := fragment_subgraph_bijection hM hbar (prunedAcc c p st.1 st.2)
      (prunedAcc_symm c p st.1 st.2) (prunedAcc_sub c p st.1 st.2) hkeep
      (prunedGS_isKStable hM p st.1 st.2)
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
      F' ⊆ ((fragStep hM p)^[k] st).1 ∧ W' ⊆ ((fragStep hM p)^[k] st).2 := by
    intro k
    induction k with
    | zero => intro st h; exact h
    | succ k ih =>
      intro st h; rw [Function.iterate_succ_apply]; exact ih _ (hstep st h)
  rw [maxFragAvoiding_eq_iterate]
  refine hind (Fintype.card α) ((firms c).erase fStar, workers c) ⟨?_, hbar.sub_workers⟩
  intro f hfF'
  exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hfF'), hbar.sub_firms hfF'⟩

/-- Soundness: whenever `U_F(f*)` is nonempty, `maxFragAvoiding f*` is a fragment. -/
theorem maxFragAvoiding_isFragment {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G)
    {fStar : α} (hfStar : fStar ∈ firms c) (hne : (maxFragAvoiding hM p fStar).1.Nonempty) :
    IsFragment G c p (maxFragAvoiding hM p fStar).1 (maxFragAvoiding hM p fStar).2 := by
  set U := maxFragAvoiding hM p fStar
  set τ := prunedGS hM p U.1 U.2
  have hτ : IsKStable (subGraph G (prunedAcc c p U.1 U.2) (prunedAcc_symm c p U.1 U.2)
      (prunedAcc_sub c p U.1 U.2)) p.rank 1 τ := prunedGS_isKStable hM p U.1 U.2
  have hsub : U.1 ⊆ (firms c).erase fStar ∧ U.2 ⊆ workers c := by
    simpa [U, maxFragAvoiding_eq_iterate] using
      fragStep_iterate_sub hM p (Fintype.card α) ((firms c).erase fStar, workers c)
  have hUF : U.1 ⊆ firms c := hsub.1.trans (Finset.erase_subset fStar (firms c))
  have hUW : U.2 ⊆ workers c := hsub.2
  have hfix : fragStep hM p U = U := maxFragAvoiding_fixed hM p fStar
  have hmatchF : ∀ f ∈ U.1, τ.val f ≠ f := fun f hf => by
    have hf' : f ∈ (fragStep hM p U).1 := by rwa [hfix]
    exact (Finset.mem_filter.mp hf').2
  have hmatchW : ∀ w ∈ U.2, τ.val w ≠ w := fun w hw => by
    have hw' : w ∈ (fragStep hM p U).2 := by rwa [hfix]
    exact (Finset.mem_filter.mp hw').2
  have hdisj : ∀ f ∈ U.1, f ∉ U.2 := fun f hf hw => by
    have h1 := mem_firms.mp (hUF hf); have h2 := mem_workers.mp (hUW hw); simp_all
  have hdisj' : ∀ w ∈ U.2, w ∉ U.1 := fun w hw hf => hdisj w hf hw
  have haccF : ∀ f ∈ U.1, τ.val f ∈ U.2 ∧
      (∀ w' ∈ workers c, w' ∉ U.2 → p.rank f (τ.val f) < p.rank f w') := by
    intro f hf
    have hacc : prunedAcc c p U.1 U.2 f (τ.val f) = true := (hτ.1 f).resolve_left (hmatchF f hf)
    rcases (of_decide_eq_true hacc).2 with ⟨_, hw, hfd, _⟩ | ⟨_, hfW, _, _⟩
    · exact ⟨hw, hfd⟩
    · exact absurd hfW (hdisj f hf)
  have haccW : ∀ w ∈ U.2, τ.val w ∈ U.1 ∧
      (∀ f' ∈ firms c, f' ∉ U.1 → p.rank w (τ.val w) < p.rank w f') := by
    intro w hw
    have hacc : prunedAcc c p U.1 U.2 w (τ.val w) = true := (hτ.1 w).resolve_left (hmatchW w hw)
    rcases (of_decide_eq_true hacc).2 with ⟨hwF, _, _, _⟩ | ⟨hf, _, _, hwd⟩
    · exact absurd hwF (hdisj' w hw)
    · exact ⟨hf, hwd⟩
  refine ⟨τ, ⟨hUF, hUW, hne, ?_, ?_, fun f hf => (haccF f hf).1, fun w hw => (haccW w hw).1, ?_,
      ?_, fun f hf => (haccF f hf).2, fun w hw => (haccW w hw).2⟩⟩
  · refine Finset.card_bij (fun f _ => τ.val f) (fun f hf => (haccF f hf).1)
      (fun _ _ _ _ h => τ.val.injective h) (fun w hw => ⟨τ.val w, (haccW w hw).1, τ.2 w⟩)
  · calc U.1.card ≤ ((firms c).erase fStar).card := Finset.card_le_card hsub.1
      _ < (firms c).card := Finset.card_erase_lt_of_mem hfStar
  · intro x hxF hxW
    by_contra hne_x
    have hacc : prunedAcc c p U.1 U.2 x (τ.val x) = true := (hτ.1 x).resolve_left hne_x
    rcases (of_decide_eq_true hacc).2 with ⟨h1, _, _, _⟩ | ⟨_, h2, _, _⟩
    · exact hxF h1
    · exact hxW h2
  · intro f hf w hw hne_fw ⟨hrf, hrw⟩
    have hadj : G.Adj f w := (hM.complete f w).mpr (by
      have h1 := mem_firms.mp (hUF hf); have h2 := mem_workers.mp (hUW hw); simp [h1, h2])
    have hacc : prunedAcc c p U.1 U.2 f w = true := by
      refine decide_eq_true ⟨hadj, Or.inl ⟨hf, hw, ?_, ?_⟩⟩
      · intro w' hw' hnot; exact lt_trans hrf ((haccF f hf).2 w' hw' hnot)
      · intro f' hf' hnot; exact lt_trans hrw ((haccW w hw).2 f' hf' hnot)
    exact hτ.2 f w ⟨hacc, hne_fw, by omega, by omega⟩

/-- Main equivalence: `HasNontrivialFragment` holds iff `hasNontrivialFragmentBool` returns `true`. -/
theorem hasNontrivialFragment_iff_algo {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    HasNontrivialFragment G c p ↔ hasNontrivialFragmentBool hM p = true := by
  simp only [hasNontrivialFragmentBool, decide_eq_true_eq]
  constructor
  · rintro ⟨F', W', hfrag, hnt⟩
    obtain ⟨μbar, hbar⟩ := hfrag
    have hss : F' ⊂ firms c := Finset.ssubset_iff_subset_ne.mpr
      ⟨hbar.sub_firms, fun heq => by rw [heq] at hbar; exact lt_irrefl _ hbar.proper⟩
    obtain ⟨fStar, hfStarF, hnotF'⟩ := Finset.exists_of_ssubset hss
    have hdiffF : ∃ f ∈ F', ∃ μ₁ μ₂ : Matching α,
        IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ₂ ∧ μ₁.val f ≠ μ₂.val f := by
      by_contra hall; push_neg at hall
      apply hnt
      intro μ₁ μ₂ h1 h2
      refine ⟨fun f hf => hall f hf μ₁ μ₂ h1 h2, fun w hw => ?_⟩
      have hfF' : μ₁.val w ∈ F' := (rudov_lemma1 hM ⟨μbar, hbar⟩ h1).2 w hw
      have heq := hall (μ₁.val w) hfF' μ₁ μ₂ h1 h2
      rw [μ₁.2 w] at heq
      have := congrArg μ₂.val heq
      rw [μ₂.2 (μ₁.val w)] at this
      exact this.symm
    obtain ⟨f, hfF', μ₁, μ₂, h1, h2, hne⟩ := hdiffF
    have hne_ext : (firmOptimal hM p).val f ≠ (workerOptimal hM p).val f := fun heq =>
      hne ((fixed_iff_extremal_eq hM p (hbar.sub_firms hfF')).mp heq μ₁ μ₂ h1 h2)
    have hsubU := fragment_subset_maxFragAvoiding hM p ⟨μbar, hbar⟩ hnotF'
    exact ⟨fStar, hfStarF, f, hsubU.1 hfF', hne_ext⟩
  · rintro ⟨fStar, hfStar, f, hfU, hne⟩
    refine ⟨(maxFragAvoiding hM p fStar).1, (maxFragAvoiding hM p fStar).2,
      maxFragAvoiding_isFragment hM p hfStar ⟨f, hfU⟩, fun htriv => ?_⟩
    exact hne ((htriv _ _ (firmOptimal_isKStable hM p) (workerOptimal_isKStable hM p)).1 f hfU)

end CoreAlgo

end Roommates.Convergence
