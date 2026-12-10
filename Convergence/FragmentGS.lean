import Convergence.FragmentDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Computable Gale-Shapley on Any Bipartite Subgraph

Simultaneous-proposal Deferred Acceptance `gsBipartite` on any symmetric bipartite subgraph
`acc` of a marriage market `(G, c, p)`, proving `1`-stability, proposer-optimality, and
extremal characterization (`μ_F f = μ_W f ↔` all stable matchings agree on `f`).
-/

namespace Roommates.Convergence

section GS

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `w` is the best available partner for `f` in `S` under `p.rank f`. -/
def IsBest {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (f : α) (S : Finset α) (w : α) : Prop :=
  w ∈ S ∧ ∀ w' ∈ S, p.rank f w ≤ p.rank f w'

instance {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (f : α) (S : Finset α) (w : α) : Decidable (IsBest p f S w) :=
  inferInstanceAs (Decidable (w ∈ S ∧ ∀ w' ∈ S, p.rank f w ≤ p.rank f w'))

/-- Initial available sets for proposers (`c f = true`) in subgraph `acc`. -/
def gsInit (c : α → Bool) (acc : α → α → Bool) (f : α) : Finset α :=
  if c f = true then Finset.univ.filter fun w => acc f w = true else ∅

/-- One simultaneous-proposal Gale-Shapley step: reject every non-best proposer to each `w`. -/
def gsStep {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (avail : α → Finset α) (f : α) : Finset α :=
  (avail f).filter fun w =>
    ¬ (IsBest p f (avail f) w ∧
       ∃ f' ∈ firms c, IsBest p f' (avail f') w ∧ p.rank w f' < p.rank w f)

/-- Convert an `avail` map to a concrete `Finset` of surviving `(f, w)` pairs. -/
def availToEdges (av : α → Finset α) : Finset (α × α) :=
  Finset.univ.biUnion fun f => (av f).image fun w => (f, w)

/-- Recover the available set of `f` from a concrete edge set `E`. -/
def edgesToAvail (E : Finset (α × α)) (f : α) : Finset α :=
  (E.filter fun e => e.1 = f).image Prod.snd

theorem edgesToAvail_availToEdges (av : α → Finset α) :
    edgesToAvail (availToEdges av) = av := by
  funext f; ext w
  simp [edgesToAvail, availToEdges]

/-- Concrete edge-set step avoiding nested closures during `#eval` (running time not proved in Lean). -/
def gsStepE {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (E : Finset (α × α)) : Finset (α × α) :=
  availToEdges (gsStep c p (edgesToAvail E))

/-- Early-stopping concrete iteration of `gsStepE`. -/
def gsIterE {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G) :
    ℕ → Finset (α × α) → Finset (α × α)
  | 0, E => E
  | k + 1, E =>
    let E' := gsStepE c p E
    if E' = E then E else gsIterE c p k E'

theorem edgesToAvail_gsIterE {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool)
    (p : GraphProfile G) :
    ∀ k E, edgesToAvail (gsIterE c p k E) = (gsStep c p)^[k] (edgesToAvail E) := by
  intro k
  induction k with
  | zero => intro E; rfl
  | succ k ih =>
    intro E
    simp only [gsIterE]
    split_ifs with hfix
    · have hst : gsStep c p (edgesToAvail E) = edgesToAvail E := by
        rw [← edgesToAvail_availToEdges (gsStep c p (edgesToAvail E))]
        exact congrArg edgesToAvail hfix
      rw [Function.iterate_fixed hst]
    · rw [ih, gsStepE, edgesToAvail_availToEdges, Function.iterate_succ_apply]

/-- Fixed-point available sets after at most `|α|²` concrete steps of `gsStep`. -/
def gsAvail {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (acc : α → α → Bool) : α → Finset α :=
  edgesToAvail (gsIterE c p (Fintype.card α * Fintype.card α) (availToEdges (gsInit c acc)))

theorem gsAvail_eq_iterate {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool)
    (p : GraphProfile G) (acc : α → α → Bool) :
    gsAvail c p acc = (gsStep c p)^[Fintype.card α * Fintype.card α] (gsInit c acc) := by
  rw [gsAvail, edgesToAvail_gsIterE, edgesToAvail_availToEdges]

/-- Helper: extract the unique element of a `Finset` when it has size 1, else default `u`. -/
def pickOrSelf (u : α) (S : Finset α) (h : ∀ a ∈ S, ∀ b ∈ S, a = b) : α :=
  if hne : S.Nonempty then
    S.choose (fun _ => True) ⟨hne.choose, by
      refine ⟨⟨hne.choose_spec, trivial⟩, fun y hy => h y hy.1 hne.choose hne.choose_spec⟩⟩
  else u

/-- Generic finite fixed-point lemma: any map that strictly lowers a `ℕ` measure whenever it
moves reaches a fixed point within `m x` iterations. -/
theorem iterate_fixed_of_measure {β : Type*} (f : β → β) (m : β → ℕ)
    (hdec : ∀ x, f x ≠ x → m (f x) < m x) :
    ∀ k x, m x ≤ k → f (f^[k] x) = f^[k] x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    by_contra hne
    have := hdec x hne
    omega
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    by_cases hfix : f x = x
    · rw [hfix, Function.iterate_fixed hfix, hfix]
    · have hlt := hdec x hfix
      exact ih (f x) (by omega)

omit [Fintype α] [DecidableEq α] in
theorem pickOrSelf_eq {u a : α} {S : Finset α} (h : ∀ x ∈ S, ∀ y ∈ S, x = y) (ha : a ∈ S) :
    pickOrSelf u S h = a := by
  have hne : S.Nonempty := ⟨a, ha⟩
  simp only [pickOrSelf, hne, ↓reduceDIte]
  exact h _ (Finset.choose_mem _ _ _) a ha

omit [Fintype α] [DecidableEq α] in
theorem pickOrSelf_empty {u : α} {S : Finset α} (h : ∀ x ∈ S, ∀ y ∈ S, x = y) (he : S = ∅) :
    pickOrSelf u S h = u := by
  have hne : ¬ S.Nonempty := by simp [he]
  simp [pickOrSelf, hne]

omit [DecidableEq α] in
theorem isBest_exists {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (f : α) {S : Finset α} (hne : S.Nonempty) : ∃ w, IsBest p f S w :=
  Finset.exists_min_image S (p.rank f) hne

omit [DecidableEq α] in
theorem isBest_unique {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {f : α} {S : Finset α} (hadj : ∀ w ∈ S, G.Adj f w)
    {w₁ w₂ : α} (h1 : IsBest p f S w₁) (h2 : IsBest p f S w₂) : w₁ = w₂ := by
  have hle1 := h1.2 w₂ h2.1
  have hle2 := h2.2 w₁ h1.1
  exact p.rank_inj f w₁ w₂ (hadj w₁ h1.1) (hadj w₂ h2.1) (le_antisymm hle1 hle2)

theorem gsStep_subset {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool)
    (p : GraphProfile G) (avail : α → Finset α) (f : α) :
    gsStep c p avail f ⊆ avail f :=
  Finset.filter_subset _ _

theorem gsStep_iterate_subset {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool)
    (p : GraphProfile G) (avail : α → Finset α) (k : ℕ) (f : α) :
    ((gsStep c p)^[k] avail) f ⊆ avail f := by
  induction k generalizing avail with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (gsStep c p avail)).trans (gsStep_subset c p avail f)

theorem gsAvail_fixed {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool)
    (p : GraphProfile G) (acc : α → α → Bool) :
    gsStep c p (gsAvail c p acc) = gsAvail c p acc := by
  rw [gsAvail_eq_iterate]
  refine iterate_fixed_of_measure (gsStep c p) (fun av => ∑ f : α, (av f).card) ?_ _ _ ?_
  · intro av hne
    have hex : ∃ f : α, gsStep c p av f ≠ av f := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    obtain ⟨f₀, hf₀⟩ := hex
    refine Finset.sum_lt_sum (fun f _ => Finset.card_le_card (gsStep_subset c p av f)) ?_
    refine ⟨f₀, Finset.mem_univ f₀, Finset.card_lt_card ?_⟩
    exact Finset.ssubset_iff_subset_ne.mpr ⟨gsStep_subset c p av f₀, hf₀⟩
  · calc ∑ f : α, (gsInit c acc f).card
      _ ≤ ∑ _f : α, Fintype.card α :=
          Finset.sum_le_sum fun f _ => Finset.card_le_univ (gsInit c acc f)
      _ = Fintype.card α * Fintype.card α := by simp
theorem gsAvail_mem_acc {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    {p : GraphProfile G} {acc : α → α → Bool} {f w : α}
    (hw : w ∈ gsAvail c p acc f) : c f = true ∧ acc f w = true := by
  rw [gsAvail_eq_iterate] at hw
  have hsub := gsStep_iterate_subset c p (gsInit c acc) (Fintype.card α * Fintype.card α) f hw
  simp only [gsInit] at hsub
  split_ifs at hsub with hcf
  · exact ⟨hcf, (Finset.mem_filter.mp hsub).2⟩
  · exact absurd hsub (Finset.notMem_empty w)

theorem gsAvail_best_unique_worker {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    {p : GraphProfile G} {acc : α → α → Bool} (hsub : ∀ u v, acc u v = true → G.Adj u v)
    {f w₁ w₂ : α} (h1 : IsBest p f (gsAvail c p acc f) w₁)
    (h2 : IsBest p f (gsAvail c p acc f) w₂) : w₁ = w₂ :=
  isBest_unique p (fun w hw => hsub f w (gsAvail_mem_acc hw).2) h1 h2

theorem gsAvail_best_unique_firm {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    {p : GraphProfile G} {acc : α → α → Bool} (hsub : ∀ u v, acc u v = true → G.Adj u v)
    {f₁ f₂ w : α} (hf1 : f₁ ∈ firms c) (hf2 : f₂ ∈ firms c)
    (h1 : IsBest p f₁ (gsAvail c p acc f₁) w) (h2 : IsBest p f₂ (gsAvail c p acc f₂) w) :
    f₁ = f₂ := by
  by_contra hne
  have hadj1 : G.Adj w f₁ := (hsub f₁ w (gsAvail_mem_acc h1.1).2).symm
  have hadj2 : G.Adj w f₂ := (hsub f₂ w (gsAvail_mem_acc h2.1).2).symm
  have hrne : p.rank w f₁ ≠ p.rank w f₂ := fun heq => hne (p.rank_inj w f₁ f₂ hadj1 hadj2 heq)
  have hfix := gsAvail_fixed c p acc
  rcases Nat.lt_or_gt_of_ne hrne with hlt | hlt
  · have hmem : w ∈ gsStep c p (gsAvail c p acc) f₂ := by
      rw [hfix]; exact h2.1
    exact (Finset.mem_filter.mp hmem).2 ⟨h2, f₁, hf1, h1, hlt⟩
  · have hmem : w ∈ gsStep c p (gsAvail c p acc) f₁ := by
      rw [hfix]; exact h1.1
    exact (Finset.mem_filter.mp hmem).2 ⟨h1, f₂, hf2, h2, hlt⟩

/-- Raw involution underlying `gsBipartite`. -/
def gsFun {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (acc : α → α → Bool) (hsub : ∀ u v, acc u v = true → G.Adj u v) (u : α) : α :=
  let av := gsAvail c p acc
  if c u = true then
    pickOrSelf u ((av u).filter fun w => IsBest p u (av u) w) fun _ hx _ hy =>
      gsAvail_best_unique_worker hsub (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  else
    pickOrSelf u ((firms c).filter fun f => IsBest p f (av f) u) fun _ hx _ hy =>
      gsAvail_best_unique_firm hsub (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

theorem gsFun_apply_of_best {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    {p : GraphProfile G} {acc : α → α → Bool} (hsub : ∀ u v, acc u v = true → G.Adj u v)
    (hbip : ∀ u v, acc u v = true → c u ≠ c v) {f w : α}
    (hb : IsBest p f (gsAvail c p acc f) w) :
    gsFun c p acc hsub f = w ∧ gsFun c p acc hsub w = f := by
  have ⟨hcf, hacc⟩ := gsAvail_mem_acc hb.1
  have hcw : c w = false := by
    have := hbip f w hacc; cases h : c w <;> simp_all
  constructor
  · simp only [gsFun, hcf, ↓reduceIte]
    exact pickOrSelf_eq _ (Finset.mem_filter.mpr ⟨hb.1, hb⟩)
  · simp only [gsFun, hcw, Bool.false_eq_true, ↓reduceIte]
    exact pickOrSelf_eq _ (Finset.mem_filter.mpr ⟨mem_firms.mpr hcf, hb⟩)

theorem gsFun_involutive {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool)
    (p : GraphProfile G) (acc : α → α → Bool)
    (hsub : ∀ u v, acc u v = true → G.Adj u v)
    (hbip : ∀ u v, acc u v = true → c u ≠ c v) :
    Function.Involutive (gsFun c p acc hsub) := by
  intro u
  by_cases hcu : c u = true
  · by_cases hne : (gsAvail c p acc u).Nonempty
    · obtain ⟨w, hw⟩ := isBest_exists p u hne
      have ⟨h1, h2⟩ := gsFun_apply_of_best hsub hbip hw
      rw [h1, h2]
    · have hem : gsAvail c p acc u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hfix : gsFun c p acc hsub u = u := by
        simp only [gsFun, hcu, ↓reduceIte]
        exact pickOrSelf_empty _ (by simp [hem])
      rw [hfix, hfix]
  · by_cases hex : ∃ f ∈ firms c, IsBest p f (gsAvail c p acc f) u
    · obtain ⟨f, _, hf⟩ := hex
      have ⟨h1, h2⟩ := gsFun_apply_of_best hsub hbip hf
      rw [h2, h1]
    · have hfix : gsFun c p acc hsub u = u := by
        simp only [gsFun, if_neg hcu]
        refine pickOrSelf_empty _ (Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_)
        exact hex ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩
      rw [hfix, hfix]

/-- Computable Gale-Shapley matching on any symmetric bipartite subgraph `acc`. -/
def gsBipartite {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (acc : α → α → Bool) (_hsym : ∀ u v, acc u v = acc v u)
    (hsub : ∀ u v, acc u v = true → G.Adj u v)
    (hbip : ∀ u v, acc u v = true → c u ≠ c v) : Matching α :=
  ⟨(gsFun_involutive c p acc hsub hbip).toPerm _, gsFun_involutive c p acc hsub hbip⟩

theorem gsStep_best_proposer_survives {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    {p : GraphProfile G} {av : α → Finset α}
    (hadj : ∀ f w, w ∈ av f → G.Adj f w)
    {w f₁ : α} (hf1 : f₁ ∈ firms c) (hb1 : IsBest p f₁ (av f₁) w) :
    ∃ fStar ∈ firms c, IsBest p fStar (gsStep c p av fStar) w ∧ p.rank w fStar ≤ p.rank w f₁ := by
  let P := (firms c).filter fun f => IsBest p f (av f) w
  have hne : P.Nonempty := ⟨f₁, Finset.mem_filter.mpr ⟨hf1, hb1⟩⟩
  obtain ⟨fStar, hfStarP, hmin⟩ := Finset.exists_min_image P (p.rank w) hne
  have ⟨hfStarF, hbStar⟩ := Finset.mem_filter.mp hfStarP
  have hle1 : p.rank w fStar ≤ p.rank w f₁ := hmin f₁ (Finset.mem_filter.mpr ⟨hf1, hb1⟩)
  have hkeep : gsStep c p av fStar = av fStar := by
    refine Finset.filter_true_of_mem fun w' hw' => ?_
    rintro ⟨hbw', f', hf'F, hbf', hlt⟩
    have hww' : w' = w := isBest_unique p (hadj fStar) hbw' hbStar
    subst hww'
    have := hmin f' (Finset.mem_filter.mpr ⟨hf'F, hbf'⟩)
    omega
  exact ⟨fStar, hfStarF, by rwa [hkeep], hle1⟩

theorem gsStep_rej_inv {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    {p : GraphProfile G} {acc : α → α → Bool} (hsub : ∀ u v, acc u v = true → G.Adj u v) :
    ∀ k : ℕ, ∀ f ∈ firms c, ∀ w, acc f w = true →
      w ∉ ((gsStep c p)^[k] (gsInit c acc)) f →
      ∃ f' ∈ firms c, IsBest p f' (((gsStep c p)^[k] (gsInit c acc)) f') w ∧
        p.rank w f' < p.rank w f := by
  intro k
  induction k with
  | zero =>
    intro f hf w hacc hnot
    exfalso; apply hnot
    simp only [Function.iterate_zero_apply, gsInit, mem_firms.mp hf, ↓reduceIte]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hacc⟩
  | succ k ih =>
    intro f hf w hacc hnot
    rw [Function.iterate_succ_apply'] at hnot ⊢
    set av := (gsStep c p)^[k] (gsInit c acc)
    have hadj : ∀ f' w', w' ∈ av f' → G.Adj f' w' := fun f' w' hw' => by
      have h0 := gsStep_iterate_subset c p (gsInit c acc) k f' hw'
      simp only [gsInit] at h0
      split_ifs at h0 with hcf
      · exact hsub f' w' (Finset.mem_filter.mp h0).2
      · exact absurd h0 (Finset.notMem_empty w')
    by_cases hmem : w ∈ av f
    · have hrej : IsBest p f (av f) w ∧
          ∃ f₁ ∈ firms c, IsBest p f₁ (av f₁) w ∧ p.rank w f₁ < p.rank w f := by
        by_contra hno
        exact hnot (Finset.mem_filter.mpr ⟨hmem, hno⟩)
      obtain ⟨_, f₁, hf1, hb1, hlt1⟩ := hrej
      obtain ⟨fStar, hfStar, hbStar, hle⟩ := gsStep_best_proposer_survives hadj hf1 hb1
      exact ⟨fStar, hfStar, hbStar, lt_of_le_of_lt hle hlt1⟩
    · obtain ⟨f₁, hf1, hb1, hlt1⟩ := ih f hf w hacc hmem
      obtain ⟨fStar, hfStar, hbStar, hle⟩ := gsStep_best_proposer_survives hadj hf1 hb1
      exact ⟨fStar, hfStar, hbStar, lt_of_le_of_lt hle hlt1⟩

theorem gsBipartite_isKStable {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (acc : α → α → Bool)
    (hsym : ∀ u v, acc u v = acc v u) (hsub : ∀ u v, acc u v = true → G.Adj u v)
    (hbip : ∀ u v, acc u v = true → c u ≠ c v) :
    IsKStable (subGraph G acc hsym hsub) p.rank 1
      (gsBipartite c p acc hsym hsub hbip) := by
  set τ := gsBipartite c p acc hsym hsub hbip
  set av := gsAvail c p acc
  have hval : ∀ u, τ.val u = gsFun c p acc hsub u := fun _ => rfl
  constructor
  · intro u
    by_cases hcu : c u = true
    · by_cases hne : (av u).Nonempty
      · obtain ⟨w, hw⟩ := isBest_exists p u hne
        have ⟨h1, _⟩ := gsFun_apply_of_best hsub hbip hw
        right; rw [hval u, h1]; exact (gsAvail_mem_acc hw.1).2
      · left; rw [hval u]; simp only [gsFun, hcu, ↓reduceIte]
        have hem : gsAvail c p acc u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact pickOrSelf_empty _ (by simp [hem])
    · by_cases hex : ∃ f ∈ firms c, IsBest p f (av f) u
      · obtain ⟨f, _, hf⟩ := hex
        have ⟨_, h2⟩ := gsFun_apply_of_best hsub hbip hf
        right; rw [hval u, h2]; show acc u f = true; rw [hsym]; exact (gsAvail_mem_acc hf.1).2
      · left; rw [hval u]; simp only [gsFun, if_neg hcu]
        refine pickOrSelf_empty _ (Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_)
        exact hex ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩
  · have hno_fw : ∀ f w, c f = true → acc f w = true →
        ¬ (τ.val f ≠ w ∧ p.rank f w + 1 ≤ p.rank f (τ.val f) ∧
           p.rank w f + 1 ≤ p.rank w (τ.val w)) := by
      intro f w hcf hacc ⟨_, hrf, hrw⟩
      by_cases hw : w ∈ av f
      · obtain ⟨w', hw'⟩ := isBest_exists p f ⟨w, hw⟩
        have ⟨h1, _⟩ := gsFun_apply_of_best hsub hbip hw'
        have hle := hw'.2 w hw
        rw [hval f, h1] at hrf; omega
      · rw [show av = (gsStep c p)^[Fintype.card α * Fintype.card α] (gsInit c acc) from
          gsAvail_eq_iterate c p acc] at hw
        obtain ⟨f', _, hbf', hlt⟩ := gsStep_rej_inv hsub (Fintype.card α * Fintype.card α)
          f (mem_firms.mpr hcf) w hacc hw
        rw [← gsAvail_eq_iterate c p acc] at hbf'
        have ⟨_, h2⟩ := gsFun_apply_of_best hsub hbip hbf'
        rw [hval w, h2] at hrw; omega
    intro u v ⟨hadj, hne, hru, hrv⟩
    have hacc : acc u v = true := hadj
    have hcol := hbip u v hacc
    cases hcu : c u
    · have hcv : c v = true := by cases h : c v <;> simp_all
      have hne' : τ.val v ≠ u := fun h => hne (by rw [← h, τ.2 v])
      exact hno_fw v u hcv (by rw [hsym]; exact hacc) ⟨hne', hrv, hru⟩
    · exact hno_fw u v hcu hacc ⟨hne, hru, hrv⟩

theorem gsStep_stable_inv {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    {p : GraphProfile G} {acc : α → α → Bool}
    (hsym : ∀ u v, acc u v = acc v u) (hsub : ∀ u v, acc u v = true → G.Adj u v)
    {μ : Matching α} (hμ : IsKStable (subGraph G acc hsym hsub) p.rank 1 μ) :
    ∀ k : ℕ, ∀ f ∈ firms c, μ.val f ≠ f →
      μ.val f ∈ ((gsStep c p)^[k] (gsInit c acc)) f := by
  intro k
  induction k with
  | zero =>
    intro f hf hne
    have hacc : acc f (μ.val f) = true := (hμ.1 f).resolve_left hne
    simp only [Function.iterate_zero_apply, gsInit, mem_firms.mp hf, ↓reduceIte]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩
  | succ k ih =>
    intro f hf hne
    rw [Function.iterate_succ_apply']
    set av := (gsStep c p)^[k] (gsInit c acc)
    have hmem : μ.val f ∈ av f := ih f hf hne
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    rintro ⟨_, f', hf', hbf', hlt⟩
    set w := μ.val f
    have hacc' : acc f' w = true := by
      have h0 := gsStep_iterate_subset c p (gsInit c acc) k f' hbf'.1
      simp only [gsInit, mem_firms.mp hf', ↓reduceIte] at h0
      exact (Finset.mem_filter.mp h0).2
    have hne_f : f' ≠ f := fun h => by subst h; omega
    have hne_w : μ.val f' ≠ w := fun h => hne_f (μ.val.injective h)
    have hr_f' : p.rank f' w < p.rank f' (μ.val f') := by
      by_cases hfix' : μ.val f' = f'
      · rw [hfix']; exact p.rank_lt_self (hsub f' w hacc')
      · have hmem' : μ.val f' ∈ av f' := ih f' hf' hfix'
        have hle := hbf'.2 (μ.val f') hmem'
        have hadj' : G.Adj f' (μ.val f') := hsub f' (μ.val f') ((hμ.1 f').resolve_left hfix')
        have hrne : p.rank f' w ≠ p.rank f' (μ.val f') :=
          fun heq => hne_w (p.rank_inj f' w (μ.val f') (hsub f' w hacc') hadj' heq).symm
        omega
    have hmw : μ.val w = f := μ.2 f
    exact hμ.2 f' w ⟨hacc', hne_w, by omega, by rw [hmw]; omega⟩

theorem gsBipartite_proposer_optimal {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (acc : α → α → Bool)
    (hsym : ∀ u v, acc u v = acc v u) (hsub : ∀ u v, acc u v = true → G.Adj u v)
    (hbip : ∀ u v, acc u v = true → c u ≠ c v)
    {μ : Matching α} (hμ : IsKStable (subGraph G acc hsym hsub) p.rank 1 μ) :
    ∀ f ∈ firms c,
      p.rank f ((gsBipartite c p acc hsym hsub hbip).val f) ≤ p.rank f (μ.val f) := by
  intro f hf
  set τ := gsBipartite c p acc hsym hsub hbip
  by_cases hfix : μ.val f = f
  · rw [hfix]
    rcases (gsBipartite_isKStable c p acc hsym hsub hbip).1 f with hτf | hadj
    · rw [hτf]
    · exact le_of_lt (p.rank_lt_self (hsub f (τ.val f) hadj))
  · have hmem : μ.val f ∈ gsAvail c p acc f := by
      rw [gsAvail_eq_iterate]
      exact gsStep_stable_inv hsym hsub hμ (Fintype.card α * Fintype.card α) f hf hfix
    obtain ⟨w, hw⟩ := isBest_exists p f ⟨μ.val f, hmem⟩
    have ⟨h1, _⟩ := gsFun_apply_of_best hsub hbip hw
    change p.rank f (gsFun c p acc hsub f) ≤ p.rank f (μ.val f)
    rw [h1]
    exact hw.2 (μ.val f) hmem

omit [DecidableEq α] in
theorem isKStable_subGraph_full_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (μ : Matching α) :
    IsKStable (subGraph G (fun u v => decide (G.Adj u v))
      (fun u v => by simp [SimpleGraph.adj_comm]) (fun _ _ h => of_decide_eq_true h))
      p.rank 1 μ ↔ IsKStable G p.rank 1 μ := by
  have heq : subGraph G (fun u v => decide (G.Adj u v))
      (fun u v => by simp [SimpleGraph.adj_comm]) (fun _ _ h => of_decide_eq_true h) = G := by
    ext u v; simp [subGraph]
  rw [heq]

/-- Firm-optimal stable matching `μ_F` of a marriage market. -/
def firmOptimal {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) : Matching α :=
  gsBipartite c p (fun u v => decide (G.Adj u v))
    (fun u v => by simp [SimpleGraph.adj_comm])
    (fun _ _ h => of_decide_eq_true h)
    (fun u v h => (hM.complete u v).mp (of_decide_eq_true h))

/-- Worker-optimal stable matching `μ_W` of a marriage market (by flipping colors). -/
def workerOptimal {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) : Matching α :=
  gsBipartite (fun u => !c u) p (fun u v => decide (G.Adj u v))
    (fun u v => by simp [SimpleGraph.adj_comm])
    (fun _ _ h => of_decide_eq_true h)
    (fun u v h => by have := (hM.complete u v).mp (of_decide_eq_true h); simp [this])

theorem firmOptimal_isKStable {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    IsKStable G p.rank 1 (firmOptimal hM p) :=
  (isKStable_subGraph_full_iff p _).mp (gsBipartite_isKStable _ _ _ _ _ _)

theorem workerOptimal_isKStable {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    IsKStable G p.rank 1 (workerOptimal hM p) :=
  (isKStable_subGraph_full_iff p _).mp (gsBipartite_isKStable _ _ _ _ _ _)

theorem fixed_iff_extremal_eq {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) {f : α} (hf : f ∈ firms c) :
    (firmOptimal hM p).val f = (workerOptimal hM p).val f ↔
      ∀ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ₂ →
        μ₁.val f = μ₂.val f := by
  constructor
  · intro heq μ₁ μ₂ h1 h2
    have hpin : ∀ μ : Matching α, IsKStable G p.rank 1 μ → μ.val f = (firmOptimal hM p).val f := by
      intro μ hμ
      have hlo : p.rank f ((firmOptimal hM p).val f) ≤ p.rank f (μ.val f) :=
        gsBipartite_proposer_optimal c p _ _ _ _ ((isKStable_subGraph_full_iff p μ).mpr hμ) f hf
      have hhi : p.rank f (μ.val f) ≤ p.rank f ((workerOptimal hM p).val f) := by
        by_contra hgt; push_neg at hgt
        set w := (workerOptimal hM p).val f
        have hW := workerOptimal_isKStable hM p
        have hwW : w ∈ workers c := hM.stable_maps_firms hW hf
        have hwf' : w ∈ firms (fun u => !c u) := by simp [mem_firms, mem_workers.mp hwW]
        have hwo : p.rank w ((workerOptimal hM p).val w) ≤ p.rank w (μ.val w) :=
          gsBipartite_proposer_optimal (fun u => !c u) p _ _ _ _
            ((isKStable_subGraph_full_iff p μ).mpr hμ) w hwf'
        have hmw : (workerOptimal hM p).val w = f := (workerOptimal hM p).2 f
        rw [hmw] at hwo
        have hadj : G.Adj f w := (hW.1 f).resolve_left (hM.stable_isPerfect hW f)
        have hne : μ.val f ≠ w := fun h => by rw [h] at hgt; omega
        have hne' : μ.val w ≠ f := fun h => hne (by rw [← h, μ.2 w])
        have hadjμw : G.Adj w (μ.val w) := (hμ.1 w).resolve_left (hM.stable_isPerfect hμ w)
        have hrne : p.rank w f ≠ p.rank w (μ.val w) :=
          fun h => hne' (p.rank_inj w f (μ.val w) hadj.symm hadjμw h).symm
        exact hμ.2 f w ⟨hadj, hne, by omega, by omega⟩
      rw [← heq] at hhi
      have hF := firmOptimal_isKStable hM p
      have hadj1 : G.Adj f (μ.val f) := (hμ.1 f).resolve_left (hM.stable_isPerfect hμ f)
      have hadj2 : G.Adj f ((firmOptimal hM p).val f) :=
        (hF.1 f).resolve_left (hM.stable_isPerfect hF f)
      exact p.rank_inj f (μ.val f) ((firmOptimal hM p).val f) hadj1 hadj2 (le_antisymm hhi hlo)
    rw [hpin μ₁ h1, hpin μ₂ h2]
  · intro hall
    exact hall _ _ (firmOptimal_isKStable hM p) (workerOptimal_isKStable hM p)

end GS

end Roommates.Convergence
