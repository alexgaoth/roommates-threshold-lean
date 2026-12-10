import RoommatesGraph.Defs
import Mathlib.Data.Fintype.Card

/-!
# Rudov Fragments in Balanced Complete Marriage Markets: Definitions

Formalization of fragments from Section 3.1 of K. Rudov, *Fragile Stable Matchings*
(`arXiv:2403.12183`), using `Roommates.GraphProfile` and `Roommates.IsKStable G p.rank 1`.
Submarket matchings are encoded as whole-market `Matching α` involutions that fix all
agents outside `F' ∪ W'` (`fixed_out`), with `F'.Nonempty` made explicit.
-/

namespace Roommates.Convergence

section MarketDefs

variable {α : Type*} [Fintype α]

/-- Firms are the agents with color `true`. -/
def firms (c : α → Bool) : Finset α :=
  Finset.univ.filter fun u => c u = true

/-- Workers are the agents with color `false`. -/
def workers (c : α → Bool) : Finset α :=
  Finset.univ.filter fun u => c u = false

@[simp] theorem mem_firms {c : α → Bool} {u : α} : u ∈ firms c ↔ c u = true := by
  simp [firms]

@[simp] theorem mem_workers {c : α → Bool} {u : α} : u ∈ workers c ↔ c u = false := by
  simp [workers]

variable [DecidableEq α]

/-- A balanced complete marriage market on a 2-colored graph `(G, c)`. -/
structure IsMarriageMarket (G : SimpleGraph α) (c : α → Bool) : Prop where
  complete : ∀ u v, G.Adj u v ↔ c u ≠ c v
  balanced : (firms c).card = (workers c).card

/-- Rudov (Section 3.1): `(F', W')` is a fragment induced by matching `μ`. -/
structure IsFragmentInducedBy (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) (μ : Matching α) : Prop where
  sub_firms : F' ⊆ firms c
  sub_workers : W' ⊆ workers c
  nonempty : F'.Nonempty
  card_eq : F'.card = W'.card
  proper : F'.card < (firms c).card
  maps_firms : ∀ f ∈ F', μ.val f ∈ W'
  maps_workers : ∀ w ∈ W', μ.val w ∈ F'
  fixed_out : ∀ x, x ∉ F' → x ∉ W' → μ.val x = x
  internal_stable : ∀ f ∈ F', ∀ w ∈ W', μ.val f ≠ w →
    ¬ (p.rank f w < p.rank f (μ.val f) ∧ p.rank w f < p.rank w (μ.val w))
  firm_dom : ∀ f ∈ F', ∀ w ∈ workers c, w ∉ W' → p.rank f (μ.val f) < p.rank f w
  worker_dom : ∀ w ∈ W', ∀ f ∈ firms c, f ∉ F' → p.rank w (μ.val w) < p.rank w f

/-- `(F', W')` is a fragment of `(G, c, p)` if some matching induces it. -/
def IsFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  ∃ μ : Matching α, IsFragmentInducedBy G c p F' W' μ

/-- A fragment is trivial if every pair of stable matchings agrees on `F' ∪ W'`. -/
def IsTrivialFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  ∀ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ₂ →
    (∀ f ∈ F', μ₁.val f = μ₂.val f) ∧ (∀ w ∈ W', μ₁.val w = μ₂.val w)

/-- A non-trivial fragment is a fragment that is not trivial. -/
def IsNontrivialFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  IsFragment G c p F' W' ∧ ¬ IsTrivialFragment G p F' W'

/-- Decision predicate: does `(G, c, p)` admit a non-trivial fragment? -/
def HasNontrivialFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) : Prop :=
  ∃ F' W' : Finset α, IsNontrivialFragment G c p F' W'

/-- Simple subgraph determined by a symmetric boolean edge predicate `acc` inside `G`. -/
def subGraph (G : SimpleGraph α) (acc : α → α → Bool)
    (hsym : ∀ u v, acc u v = acc v u) (hsub : ∀ u v, acc u v = true → G.Adj u v) :
    SimpleGraph α where
  Adj u v := acc u v = true
  symm _ _ h := by dsimp only at h ⊢; rw [hsym]; exact h
  loopless u h := G.loopless u (hsub u u h)

/-- A pair `(F', W')` is `μ`-closed (a union of downsets of the jealousy graph of `μ` of Hoffman, Moeller and
Paturi; see the header of `Convergence.Fragment`). -/
structure IsMuClosed (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (μ : Matching α) (F' W' : Finset α) : Prop where
  sub_firms : F' ⊆ firms c
  sub_workers : W' ⊆ workers c
  maps_firms : ∀ f ∈ F', μ.val f ∈ W'
  maps_workers : ∀ w ∈ W', μ.val w ∈ F'
  firm_dom : ∀ f ∈ F', ∀ w ∈ workers c, w ∉ W' → p.rank f (μ.val f) < p.rank f w
  worker_dom : ∀ w ∈ W', ∀ f ∈ firms c, f ∉ F' → p.rank w (μ.val w) < p.rank w f

theorem IsMarriageMarket.stable_isPerfect {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) {p : GraphProfile G} {μ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) : ∀ u : α, μ.val u ≠ u := by
  have hcard_eq : ((firms c).filter fun f => μ.val f ≠ f).card =
      ((workers c).filter fun w => μ.val w ≠ w).card := by
    refine Finset.card_bij (fun f _ => μ.val f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, mem_firms, mem_workers] at hf ⊢
      rcases hμ.1 f with hfix | hadj
      · exact absurd hfix hf.2
      · have hne := (hM.complete f (μ.val f)).mp hadj
        refine ⟨by cases hc : c (μ.val f) <;> simp_all, ?_⟩
        intro h; exact hf.2 (h.symm.trans (μ.2 f))
    · intro f₁ _ f₂ _ h; exact μ.val.injective h
    · intro w hw
      simp only [Finset.mem_filter, mem_firms, mem_workers] at hw ⊢
      rcases hμ.1 w with hfix | hadj
      · exact absurd hfix hw.2
      · have hne := (hM.complete w (μ.val w)).mp hadj
        refine ⟨μ.val w, ⟨by cases hc : c (μ.val w) <;> simp_all, ?_⟩, μ.2 w⟩
        intro h; exact hw.2 (h.symm.trans (μ.2 w))
  have hno_both : ∀ f ∈ firms c, ∀ w ∈ workers c, μ.val f = f → μ.val w = w → False := by
    intro f hf w hw hff hww
    have hadj : G.Adj f w := (hM.complete f w).mpr (by simp_all)
    have hne : μ.val f ≠ w := by rw [hff]; exact G.ne_of_adj hadj
    have h1 := p.rank_lt_self hadj
    have h2 := p.rank_lt_self hadj.symm
    exact hμ.2 f w ⟨hadj, hne, by rw [hff]; omega, by rw [hww]; omega⟩
  intro u hu
  have hpartF := Finset.filter_card_add_filter_neg_card_eq_card (s := firms c) (p := fun f => μ.val f ≠ f)
  have hpartW := Finset.filter_card_add_filter_neg_card_eq_card (s := workers c) (p := fun w => μ.val w ≠ w)
  have hbal := hM.balanced
  cases hcu : c u
  · have hw : u ∈ (workers c).filter fun w => ¬ μ.val w ≠ w := by simp [hcu, hu]
    have hpos : 0 < ((firms c).filter fun f => ¬ μ.val f ≠ f).card := by
      have := Finset.card_pos.mpr ⟨u, hw⟩; omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, not_not] at hf
    exact hno_both f hf.1 u (by simp [hcu]) hf.2 hu
  · have hf : u ∈ (firms c).filter fun f => ¬ μ.val f ≠ f := by simp [hcu, hu]
    have hpos : 0 < ((workers c).filter fun w => ¬ μ.val w ≠ w).card := by
      have := Finset.card_pos.mpr ⟨u, hf⟩; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, not_not] at hw
    exact hno_both u (by simp [hcu]) w hw.1 hu hw.2

theorem IsMarriageMarket.stable_maps_firms {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) {p : GraphProfile G} {μ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) {f : α} (hf : f ∈ firms c) : μ.val f ∈ workers c := by
  have hne := hM.stable_isPerfect hμ f
  have hadj := (hμ.1 f).resolve_left hne
  have hcol := (hM.complete f (μ.val f)).mp hadj
  simp only [mem_firms] at hf
  simp only [mem_workers]
  cases hc : c (μ.val f) <;> simp_all

theorem IsMarriageMarket.stable_maps_workers {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) {p : GraphProfile G} {μ : Matching α}
    (hμ : IsKStable G p.rank 1 μ) {w : α} (hw : w ∈ workers c) : μ.val w ∈ firms c := by
  have hne := hM.stable_isPerfect hμ w
  have hadj := (hμ.1 w).resolve_left hne
  have hcol := (hM.complete w (μ.val w)).mp hadj
  simp only [mem_workers] at hw
  simp only [mem_firms]
  cases hc : c (μ.val w) <;> simp_all

end MarketDefs

end Roommates.Convergence
