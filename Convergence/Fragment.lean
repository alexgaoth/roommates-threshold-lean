import Convergence.FragmentCore

/-!
# Fragments in balanced marriage markets with complete lists: a computable test for "a non-trivial fragment exists", and structure

## What is known
- Fragments and trivial fragments: K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`),
  Section 3.1. Its Lemma 1: each stable matching maps the firms of a fragment onto its workers.
  Its Theorem 1: from each unstable matching each stable matching is reached by blocking pairs
  exactly when no non-trivial fragment exists. Its online appendix, Lemma 4: a matching that
  induces a fragment agrees on the fragment with a stable matching of the whole market.
- M. Hoffman, D. Moeller and R. Paturi, "Jealousy graphs: structure and complexity of
  decentralized stable matching", Lemmas 16 to 18: the agents of a downset of the jealousy graph
  of a stable matching like their partners more than each agent outside; the common part of
  two such sets, for two stable matchings, is matched to itself by both; one stable matching on
  such a set together with another one outside is a stable matching.
- Gale-Shapley and the firm-optimal and worker-optimal stable matchings are textbook facts,
  proved again in `Convergence.FragmentGS`.

## What is in Lean
- `Roommates.Convergence.hasNontrivialFragment_iff_algo`: `HasNontrivialFragment G c p` (the
  definition of Section 3.1, in `Convergence.FragmentDefs`) holds exactly when the computable
  Boolean `hasNontrivialFragmentBool hM p` is `true`. The Boolean has no search over subsets and
  no search over all stable matchings: for each firm `fStar` it starts from all firms but
  `fStar` and all workers and repeats "keep the pairs in which each of the two likes the other
  more than each agent outside the present sets; run Gale-Shapley on these pairs; keep the
  matched agents" (`fragStep`), and it asks whether a firm of the result has different partners
  in the two extremal matchings.
- `fragment_subset_maxFragAvoiding`, `maxFragAvoiding_isFragment`: the result of that iteration
  holds each fragment that avoids `fStar`, and it is a fragment when it has a firm.
- Known statements, proved again: `rudov_lemma1` (Lemma 1 of Rudov; compare Lemma 17 of Hoffman,
  Moeller and Paturi); `isFragment_iff_exists_stable_closed` (a fragment is a proper, not empty
  pair of sets that is closed for some stable matching of the whole market; compare Lemma 4 of
  Rudov's online appendix and Lemmas 16 and 18 of Hoffman, Moeller and Paturi);
  `isMuClosed_union`, `isMuClosed_inter`, `fragment_proper_union`.

## What is not in Lean
- A running time. By a hand count the Boolean needs a number of rank comparisons that is
  polynomial in the number of agents.
- In this file: Theorem 1 of Rudov. The sentence "the Boolean decides whether each stable
  matching is reached from each unstable matching" rests on that theorem; it is proved again in
  `Convergence.FragmentDyn`, which imports this file.

## Limits
- Complete strict lists and the same number of agents on the two sides (`IsMarriageMarket`);
  ordinary stability (`IsKStable G p.rank 1`). No statement for incomplete lists.
-/

namespace Roommates.Convergence

section Structural

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Splice matching `μ₁` on `F' ∪ W'` with `μ₂` outside `F' ∪ W'`. -/
def spliceFun (F' W' : Finset α) (μ₁ μ₂ : Matching α) (x : α) : α :=
  if x ∈ F' ∨ x ∈ W' then μ₁.val x else μ₂.val x

omit [Fintype α] in
theorem spliceFun_involutive {F' W' : Finset α} {μ₁ μ₂ : Matching α}
    (h1F : ∀ f ∈ F', μ₁.val f ∈ W') (h1W : ∀ w ∈ W', μ₁.val w ∈ F')
    (h2F : ∀ f ∈ F', μ₂.val f ∈ W') (h2W : ∀ w ∈ W', μ₂.val w ∈ F') :
    Function.Involutive (spliceFun F' W' μ₁ μ₂) := by
  intro x
  unfold spliceFun
  by_cases hx : x ∈ F' ∨ x ∈ W'
  · have hm : μ₁.val x ∈ F' ∨ μ₁.val x ∈ W' := by
      rcases hx with hf | hw
      · exact Or.inr (h1F x hf)
      · exact Or.inl (h1W x hw)
    simp [hx, hm, μ₁.2 x]
  · have hm : ¬ (μ₂.val x ∈ F' ∨ μ₂.val x ∈ W') := by
      rintro (hf | hw)
      · exact hx (Or.inr (by simpa [μ₂.2 x] using h2F (μ₂.val x) hf))
      · exact hx (Or.inl (by simpa [μ₂.2 x] using h2W (μ₂.val x) hw))
    simp [hx, hm, μ₂.2 x]

def spliceMatching {F' W' : Finset α} {μ₁ μ₂ : Matching α}
    (h1F : ∀ f ∈ F', μ₁.val f ∈ W') (h1W : ∀ w ∈ W', μ₁.val w ∈ F')
    (h2F : ∀ f ∈ F', μ₂.val f ∈ W') (h2W : ∀ w ∈ W', μ₂.val w ∈ F') : Matching α :=
  ⟨(spliceFun_involutive h1F h1W h2F h2W).toPerm _, spliceFun_involutive h1F h1W h2F h2W⟩

/-- Restrict matching `μ` to `F' ∪ W'`, making all outsiders single. -/
def restrictFun (F' W' : Finset α) (μ : Matching α) (x : α) : α :=
  if x ∈ F' ∨ x ∈ W' then μ.val x else x

omit [Fintype α] in
theorem restrictFun_involutive {F' W' : Finset α} {μ : Matching α}
    (hF : ∀ f ∈ F', μ.val f ∈ W') (hW : ∀ w ∈ W', μ.val w ∈ F') :
    Function.Involutive (restrictFun F' W' μ) := by
  intro x
  unfold restrictFun
  by_cases hx : x ∈ F' ∨ x ∈ W'
  · have hm : μ.val x ∈ F' ∨ μ.val x ∈ W' := by
      rcases hx with hf | hw
      · exact Or.inr (hF x hf)
      · exact Or.inl (hW x hw)
    simp [hx, hm, μ.2 x]
  · simp [hx]

def restrictMatching {F' W' : Finset α} {μ : Matching α}
    (hF : ∀ f ∈ F', μ.val f ∈ W') (hW : ∀ w ∈ W', μ.val w ∈ F') : Matching α :=
  ⟨(restrictFun_involutive hF hW).toPerm _, restrictFun_involutive hF hW⟩

theorem splice_stable {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) {p : GraphProfile G} {F' W' : Finset α}
    {μ₁ μ₂ : Matching α} (h1 : IsFragmentInducedBy G c p F' W' μ₁)
    (h2 : IsKStable G p.rank 1 μ₂) :
    IsKStable G p.rank 1 (spliceMatching h1.maps_firms h1.maps_workers
      (rudov_lemma1 hM ⟨μ₁, h1⟩ h2).1 (rudov_lemma1 hM ⟨μ₁, h1⟩ h2).2) := by
  set μ := spliceMatching h1.maps_firms h1.maps_workers
    (rudov_lemma1 hM ⟨μ₁, h1⟩ h2).1 (rudov_lemma1 hM ⟨μ₁, h1⟩ h2).2
  have hval : ∀ x, μ.val x = if x ∈ F' ∨ x ∈ W' then μ₁.val x else μ₂.val x := fun _ => rfl
  constructor
  · intro x
    rw [hval x]
    split_ifs with hx
    · right
      rcases hx with hf | hw
      · exact (hM.complete _ _).mpr (by
          have a := mem_firms.mp (h1.sub_firms hf)
          have b := mem_workers.mp (h1.sub_workers (h1.maps_firms x hf)); simp [a, b])
      · exact (hM.complete _ _).mpr (by
          have a := mem_workers.mp (h1.sub_workers hw)
          have b := mem_firms.mp (h1.sub_firms (h1.maps_workers x hw)); simp [a, b])
    · exact h2.1 x
  · have hno_fw : ∀ f ∈ firms c, ∀ w ∈ workers c,
        ¬ IsKBlockingPair G p.rank 1 μ f w := by
      intro f hf w hw ⟨hadj, hne, hrf, hrw⟩
      have hfW : f ∉ W' := fun h => by
        have a := mem_firms.mp hf; have b := mem_workers.mp (h1.sub_workers h); simp_all
      have hwF : w ∉ F' := fun h => by
        have a := mem_workers.mp hw; have b := mem_firms.mp (h1.sub_firms h); simp_all
      by_cases hf' : f ∈ F' <;> by_cases hw' : w ∈ W'
      · simp only [hval, hf', hw', true_or, or_true, ↓reduceIte] at hne hrf hrw
        exact h1.internal_stable f hf' w hw' hne ⟨by omega, by omega⟩
      · simp only [hval, hf', true_or, ↓reduceIte] at hrf
        have := h1.firm_dom f hf' w hw hw'; omega
      · simp only [hval, hw', or_true, ↓reduceIte] at hrw
        have := h1.worker_dom w hw' f hf hf'; omega
      · simp only [hval, hf', hfW, hwF, hw', or_self, ↓reduceIte] at hne hrf hrw
        exact h2.2 f w ⟨hadj, hne, hrf, hrw⟩
    intro u v ⟨hadj, hne, hru, hrv⟩
    have hcol := (hM.complete u v).mp hadj
    cases hcu : c u
    · have hcv : c v = true := by cases h : c v <;> simp_all
      have hne' : μ.val v ≠ u := fun h => hne ((congrArg μ.val h).symm.trans (μ.2 v))
      exact hno_fw v (mem_firms.mpr hcv) u (mem_workers.mpr hcu) ⟨hadj.symm, hne', hrv, hru⟩
    · have hcv : c v = false := by cases h : c v <;> simp_all
      exact hno_fw u (mem_firms.mpr hcu) v (mem_workers.mpr hcv) ⟨hadj, hne, hru, hrv⟩
/-- Closed-set characterization (compare Lemmas 16 and 18 of Hoffman, Moeller and Paturi, and Lemma 4 of
Rudov's online appendix; see the header): `(F', W')` is a fragment iff `F'` is proper non-empty and
`(F', W')` is `μ`-closed for some whole-market `1`-stable matching `μ`. -/
theorem isFragment_iff_exists_stable_closed {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (F' W' : Finset α) :
    IsFragment G c p F' W' ↔
      F'.Nonempty ∧ F'.card < (firms c).card ∧
        ∃ μ : Matching α, IsKStable G p.rank 1 μ ∧ IsMuClosed G c p μ F' W' := by
  constructor
  · rintro ⟨μbar, hbar⟩
    have hF := firmOptimal_isKStable hM p
    set μ := spliceMatching hbar.maps_firms hbar.maps_workers
      (rudov_lemma1 hM ⟨μbar, hbar⟩ hF).1 (rudov_lemma1 hM ⟨μbar, hbar⟩ hF).2
    refine ⟨hbar.nonempty, hbar.proper, μ, splice_stable hM hbar hF,
      ⟨hbar.sub_firms, hbar.sub_workers, ?_, ?_, ?_, ?_⟩⟩
    · intro f hf; show (if f ∈ F' ∨ f ∈ W' then μbar.val f else _) ∈ W'
      simp [hf, hbar.maps_firms f hf]
    · intro w hw; show (if w ∈ F' ∨ w ∈ W' then μbar.val w else _) ∈ F'
      simp [hw, hbar.maps_workers w hw]
    · intro f hf w hw hnot; show p.rank f (if f ∈ F' ∨ f ∈ W' then μbar.val f else _) < p.rank f w
      simp [hf, hbar.firm_dom f hf w hw hnot]
    · intro w hw f hf hnot; show p.rank w (if w ∈ F' ∨ w ∈ W' then μbar.val w else _) < p.rank w f
      simp [hw, hbar.worker_dom w hw f hf hnot]
  · rintro ⟨hne, hprop, μ, hμ, hcl⟩
    set μbar := restrictMatching hcl.maps_firms hcl.maps_workers
    have hval : ∀ x, μbar.val x = if x ∈ F' ∨ x ∈ W' then μ.val x else x := fun _ => rfl
    refine ⟨μbar, ⟨hcl.sub_firms, hcl.sub_workers, hne, ?_, hprop, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact Finset.card_bij (fun f _ => μ.val f) (fun f hf => hcl.maps_firms f hf)
        (fun _ _ _ _ h => μ.val.injective h) (fun w hw => ⟨μ.val w, hcl.maps_workers w hw, μ.2 w⟩)
    · intro f hf; rw [hval f]; simp [hf, hcl.maps_firms f hf]
    · intro w hw; rw [hval w]; simp [hw, hcl.maps_workers w hw]
    · intro x hxF hxW; rw [hval x]; simp [hxF, hxW]
    · intro f hf w hw hne_fw ⟨hrf, hrw⟩
      simp only [hval, hf, hw, true_or, or_true, ↓reduceIte] at hne_fw hrf hrw
      have hadj : G.Adj f w := (hM.complete f w).mpr (by
        have a := mem_firms.mp (hcl.sub_firms hf)
        have b := mem_workers.mp (hcl.sub_workers hw); simp [a, b])
      exact hμ.2 f w ⟨hadj, hne_fw, by omega, by omega⟩
    · intro f hf w hw hnot; rw [hval f]; simp [hf, hcl.firm_dom f hf w hw hnot]
    · intro w hw f hf hnot; rw [hval w]; simp [hw, hcl.worker_dom w hw f hf hnot]

/-- For a fixed matching `μ`, `μ`-closed sets are closed under union. -/
theorem isMuClosed_union {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} {μ : Matching α}
    {F₁ W₁ F₂ W₂ : Finset α}
    (h1 : IsMuClosed G c p μ F₁ W₁) (h2 : IsMuClosed G c p μ F₂ W₂) :
    IsMuClosed G c p μ (F₁ ∪ F₂) (W₁ ∪ W₂) := by
  refine ⟨Finset.union_subset h1.sub_firms h2.sub_firms,
    Finset.union_subset h1.sub_workers h2.sub_workers, ?_, ?_, ?_, ?_⟩
  · intro f hf; rcases Finset.mem_union.mp hf with h | h
    · exact Finset.mem_union_left W₂ (h1.maps_firms f h)
    · exact Finset.mem_union_right W₁ (h2.maps_firms f h)
  · intro w hw; rcases Finset.mem_union.mp hw with h | h
    · exact Finset.mem_union_left F₂ (h1.maps_workers w h)
    · exact Finset.mem_union_right F₁ (h2.maps_workers w h)
  · intro f hf w hw hnot
    have hnot1 : w ∉ W₁ := fun h => hnot (Finset.mem_union_left W₂ h)
    have hnot2 : w ∉ W₂ := fun h => hnot (Finset.mem_union_right W₁ h)
    rcases Finset.mem_union.mp hf with h | h
    · exact h1.firm_dom f h w hw hnot1
    · exact h2.firm_dom f h w hw hnot2
  · intro w hw f hf hnot
    have hnot1 : f ∉ F₁ := fun h => hnot (Finset.mem_union_left F₂ h)
    have hnot2 : f ∉ F₂ := fun h => hnot (Finset.mem_union_right F₁ h)
    rcases Finset.mem_union.mp hw with h | h
    · exact h1.worker_dom w h f hf hnot1
    · exact h2.worker_dom w h f hf hnot2

/-- For a fixed matching `μ`, `μ`-closed sets are closed under intersection. -/
theorem isMuClosed_inter {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} {p : GraphProfile G} {μ : Matching α}
    {F₁ W₁ F₂ W₂ : Finset α}
    (h1 : IsMuClosed G c p μ F₁ W₁) (h2 : IsMuClosed G c p μ F₂ W₂) :
    IsMuClosed G c p μ (F₁ ∩ F₂) (W₁ ∩ W₂) := by
  refine ⟨Finset.inter_subset_left.trans h1.sub_firms,
    Finset.inter_subset_left.trans h1.sub_workers, ?_, ?_, ?_, ?_⟩
  · intro f hf; have ⟨hf1, hf2⟩ := Finset.mem_inter.mp hf
    exact Finset.mem_inter.mpr ⟨h1.maps_firms f hf1, h2.maps_firms f hf2⟩
  · intro w hw; have ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_inter.mpr ⟨h1.maps_workers w hw1, h2.maps_workers w hw2⟩
  · intro f hf w hw hnot; have ⟨hf1, hf2⟩ := Finset.mem_inter.mp hf
    by_cases hw1 : w ∈ W₁
    · exact h2.firm_dom f hf2 w hw fun hw2 => hnot (Finset.mem_inter.mpr ⟨hw1, hw2⟩)
    · exact h1.firm_dom f hf1 w hw hw1
  · intro w hw f hf hnot; have ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    by_cases hf1 : f ∈ F₁
    · exact h2.worker_dom w hw2 f hf fun hf2 => hnot (Finset.mem_inter.mpr ⟨hf1, hf2⟩)
    · exact h1.worker_dom w hw1 f hf hf1

/-- Cross-matching union closure: any proper union of two fragments (even across different inducing matchings)
is again a fragment. -/
theorem fragment_proper_union {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G)
    {F₁ W₁ F₂ W₂ : Finset α}
    (h1 : IsFragment G c p F₁ W₁) (h2 : IsFragment G c p F₂ W₂)
    (hprop : (F₁ ∪ F₂).card < (firms c).card) :
    IsFragment G c p (F₁ ∪ F₂) (W₁ ∪ W₂) := by
  obtain ⟨μbar1, hbar1⟩ := h1
  obtain ⟨hne2, _, μ2, hμ2, hcl2⟩ := (isFragment_iff_exists_stable_closed hM p F₂ W₂).mp h2
  set μ := spliceMatching hbar1.maps_firms hbar1.maps_workers
    (rudov_lemma1 hM ⟨μbar1, hbar1⟩ hμ2).1 (rudov_lemma1 hM ⟨μbar1, hbar1⟩ hμ2).2
  have hval : ∀ x, μ.val x = if x ∈ F₁ ∨ x ∈ W₁ then μbar1.val x else μ2.val x := fun _ => rfl
  have hdisj1 : ∀ f ∈ firms c, f ∉ W₁ := fun f hf hw => by
    have a := mem_firms.mp hf; have b := mem_workers.mp (hbar1.sub_workers hw); simp_all
  have hdisj1' : ∀ w ∈ workers c, w ∉ F₁ := fun w hw hf => by
    have a := mem_workers.mp hw; have b := mem_firms.mp (hbar1.sub_firms hf); simp_all
  refine (isFragment_iff_exists_stable_closed hM p (F₁ ∪ F₂) (W₁ ∪ W₂)).mpr
    ⟨hbar1.nonempty.mono Finset.subset_union_left, hprop, μ, splice_stable hM hbar1 hμ2,
      ⟨Finset.union_subset hbar1.sub_firms hcl2.sub_firms,
       Finset.union_subset hbar1.sub_workers hcl2.sub_workers, ?_, ?_, ?_, ?_⟩⟩
  · intro f hf; rw [hval f]
    by_cases hf1 : f ∈ F₁
    · simp [hf1, hbar1.maps_firms f hf1]
    · have hf2 : f ∈ F₂ := (Finset.mem_union.mp hf).resolve_left hf1
      simp [hf1, hdisj1 f (hcl2.sub_firms hf2), hcl2.maps_firms f hf2]
  · intro w hw; rw [hval w]
    by_cases hw1 : w ∈ W₁
    · simp [hw1, hbar1.maps_workers w hw1]
    · have hw2 : w ∈ W₂ := (Finset.mem_union.mp hw).resolve_left hw1
      simp [hw1, hdisj1' w (hcl2.sub_workers hw2), hcl2.maps_workers w hw2]
  · intro f hf w hw hnot; rw [hval f]
    have hnot1 : w ∉ W₁ := fun h => hnot (Finset.mem_union_left W₂ h)
    have hnot2 : w ∉ W₂ := fun h => hnot (Finset.mem_union_right W₁ h)
    by_cases hf1 : f ∈ F₁
    · simp [hf1, hbar1.firm_dom f hf1 w hw hnot1]
    · have hf2 : f ∈ F₂ := (Finset.mem_union.mp hf).resolve_left hf1
      simp [hf1, hdisj1 f (hcl2.sub_firms hf2), hcl2.firm_dom f hf2 w hw hnot2]
  · intro w hw f hf hnot; rw [hval w]
    have hnot1 : f ∉ F₁ := fun h => hnot (Finset.mem_union_left F₂ h)
    have hnot2 : f ∉ F₂ := fun h => hnot (Finset.mem_union_right F₁ h)
    by_cases hw1 : w ∈ W₁
    · simp [hw1, hbar1.worker_dom w hw1 f hf hnot1]
    · have hw2 : w ∈ W₂ := (Finset.mem_union.mp hw).resolve_left hw1
      simp [hw1, hdisj1' w (hcl2.sub_workers hw2), hcl2.worker_dom w hw2 f hf hnot2]

end Structural

end Roommates.Convergence
