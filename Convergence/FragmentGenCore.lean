import Convergence.Defs
import Convergence.Fragment

/-!
# Generalized Fragment Obstruction and Floor-Set Invariant

Defines `IsFloorSet` on any finite graph `G` (arbitrary degrees and sizes), proves its
rank-floor invariance under `1`-blocking steps (`isFloorSet_step_inv`, `not_kReachable_of_isFloorSet`),
and defines strict fragments and guarded co-singleton fragments on arbitrary 2-colored graphs.
-/

namespace Roommates.Convergence.FragmentGen

open Roommates Roommates.Convergence

section FloorSet

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A floor set `S` for a matching `M₀` on a graph `G`: every `u ∈ S` is matched in `M₀`,
and for every neighbor `v` of `u ∈ S` at or above `M₀ u`, either `v ∈ S` strictly prefers `M₀ v`
to `u`, or every neighbor `w` of `v` preferred by `v` to `u` lies in `S` with `M₀ w` at or above `v`. -/
def IsFloorSet (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (S : Finset α) (M₀ : Matching α) : Prop :=
  (∀ u ∈ S, M₀.val u ≠ u) ∧
  (∀ u ∈ S, ∀ v, G.Adj u v → p.rank u v ≤ p.rank u (M₀.val u) →
    (v ∈ S ∧ p.rank v (M₀.val v) < p.rank v u) ∨
    (∀ w, G.Adj v w → p.rank v w < p.rank v u →
      w ∈ S ∧ p.rank w (M₀.val w) ≤ p.rank w v))

/-- Every agent in `S` has a partner in `M` at least as good as in `M₀`. -/
def AtLeastAsGood {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (S : Finset α) (M₀ M : Matching α) : Prop :=
  ∀ u ∈ S, p.rank u (M.val u) ≤ p.rank u (M₀.val u)

omit [DecidableEq α] in
theorem atLeastAsGood_refl {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (S : Finset α) (M₀ : Matching α) : AtLeastAsGood p S M₀ M₀ :=
  fun _ _ => le_refl _

omit [DecidableEq α] in
/-- Helper: an agent `u ∈ S` cannot be abandoned by its partner `a` when `(a, b)` `1`-blocks `M`. -/
private theorem not_abandoned_of_isFloorSet {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {M₀ M : Matching α}
    (hF : IsFloorSet G p S M₀) (hG : AtLeastAsGood p S M₀ M)
    (hAcc : IsAcceptable G M) {a b : α}
    (hab : G.Adj a b) (hra : p.rank a b < p.rank a (M.val a))
    (hrb : p.rank b a < p.rank b (M.val b))
    (hmem : M.val a ∈ S) (hne : M.val a ≠ a) : False := by
  have hmu : M.val (M.val a) = a := M.2 a
  have hadj_ua : G.Adj (M.val a) a := by
    rcases hAcc (M.val a) with hfix | hadj
    · exact absurd (hmu.symm.trans hfix) hne.symm
    · rwa [hmu] at hadj
  have hru : p.rank (M.val a) a ≤ p.rank (M.val a) (M₀.val (M.val a)) := by
    have := hG (M.val a) hmem; rwa [hmu] at this
  rcases hF.2 (M.val a) hmem a hadj_ua hru with ⟨haS, haLt⟩ | hbranch
  · have hga := hG a haS
    omega
  · have ⟨hbS, hbLe⟩ := hbranch b hab hra
    have hgb := hG b hbS
    omega

/-- Step invariance of `AtLeastAsGood` under any `1`-blocking step on any finite graph `G`. -/
theorem isFloorSet_step_inv {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {M₀ M M' : Matching α}
    (hF : IsFloorSet G p S M₀) (hG : AtLeastAsGood p S M₀ M)
    (hstep : KBlockingStep G p.rank 1 M M') :
    AtLeastAsGood p S M₀ M' := by
  rcases hstep with ⟨hAcc, i, j, hb, rfl⟩
  have hij : i ≠ j := G.ne_of_adj hb.1
  have hri : p.rank i j < p.rank i (M.val i) := by have := hb.2.2.1; omega
  have hrj : p.rank j i < p.rank j (M.val j) := by have := hb.2.2.2; omega
  intro u hu
  by_cases hui : u = i
  · subst hui; rw [blockingMove_apply_left]; have := hG u hu; omega
  by_cases huj : u = j
  · subst huj; rw [blockingMove_apply_right]; have := hG u hu; omega
  by_cases hmi : u = M.val i
  · subst hmi; exact False.elim (not_abandoned_of_isFloorSet hF hG hAcc hb.1 hri hrj hu hui)
  by_cases hmj : u = M.val j
  · subst hmj
    exact False.elim (not_abandoned_of_isFloorSet hF hG hAcc hb.1.symm hrj hri hu huj)
  rw [blockingMove_apply_other M hij hb.2.1 hui huj hmi hmj]
  exact hG u hu

/-- Along any `1`-blocking path starting from `M₀`, every agent in a floor set `S` keeps a
partner at least as good as in `M₀`. -/
theorem isFloorSet_reachable {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {M₀ M : Matching α}
    (hF : IsFloorSet G p S M₀) (hreach : KReachable G p.rank 1 M₀ M) :
    AtLeastAsGood p S M₀ M := by
  induction hreach with
  | refl => exact atLeastAsGood_refl p S M₀
  | tail _ hstep ih => exact isFloorSet_step_inv hF ih hstep

/-- Obstruction theorem: if `S` is a floor set of `M₀` and some `u ∈ S` is strictly
worse off in `μ` than in `M₀`, then `μ` is not `1`-reachable from `M₀`. -/
theorem not_kReachable_of_isFloorSet {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {M₀ μ : Matching α}
    (hF : IsFloorSet G p S M₀)
    (hworse : ∃ u ∈ S, p.rank u (M₀.val u) < p.rank u (μ.val u)) :
    ¬ KReachable G p.rank 1 M₀ μ := by
  intro hreach
  rcases hworse with ⟨u, hu, hlt⟩
  have hle := isFloorSet_reachable hF hreach u hu
  omega

end FloorSet

section GeneralizedFragment

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Strict fragment `(F', W')` induced by a whole-market `1`-stable matching `μ` on any
2-colored graph `(G, c, p)` (arbitrary side sizes, complete or incomplete lists):
`(F', W')` is a nonempty proper subset of the matched pairs of `μ` closed under `μ` and
under strictly preferred acceptable partners outside `(F', W')`. -/
structure IsStrictFragmentInducedBy (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) (μ : Matching α) : Prop where
  stable : IsKStable G p.rank 1 μ
  sub_firms : F' ⊆ firms c
  sub_workers : W' ⊆ workers c
  nonempty : F'.Nonempty
  proper_matched : ∃ f ∈ firms c, μ.val f ≠ f ∧ f ∉ F'
  maps_firms : ∀ f ∈ F', μ.val f ∈ W'
  maps_workers : ∀ w ∈ W', μ.val w ∈ F'
  firm_dom : ∀ f ∈ F', ∀ w ∈ workers c, G.Adj f w → w ∉ W' →
    p.rank f (μ.val f) < p.rank f w
  worker_dom : ∀ w ∈ W', ∀ f ∈ firms c, G.Adj w f → f ∉ F' →
    p.rank w (μ.val w) < p.rank w f

/-- `(F', W')` is a strict fragment of `(G, c, p)` if some `1`-stable matching induces it. -/
def IsStrictFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  ∃ μ : Matching α, IsStrictFragmentInducedBy G c p F' W' μ

/-- Non-trivial strict fragment: a strict fragment on which not all `1`-stable matchings agree. -/
def IsNontrivialStrictFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  IsStrictFragment G c p F' W' ∧ ¬ IsTrivialFragment G p F' W'

/-- Does `(G, c, p)` admit a non-trivial strict fragment? -/
def HasNontrivialStrictFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) : Prop :=
  ∃ F' W' : Finset α, IsNontrivialStrictFragment G c p F' W'

/-- Agreement with public `IsFragment` on balanced complete marriage markets. -/
theorem isStrictFragment_iff_isFragment {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (F' W' : Finset α) :
    IsStrictFragment G c p F' W' ↔ IsFragment G c p F' W' := by
  rw [isFragment_iff_exists_stable_closed hM p F' W']
  constructor
  · rintro ⟨μ, h⟩
    have hss : F' ⊂ firms c := Finset.ssubset_iff_subset_ne.mpr
      ⟨h.sub_firms, fun heq => by
        rcases h.proper_matched with ⟨f, hf, _, hnot⟩; exact hnot (heq.symm ▸ hf)⟩
    refine ⟨h.nonempty, Finset.card_lt_card hss, μ, h.stable,
      ⟨h.sub_firms, h.sub_workers, h.maps_firms, h.maps_workers, ?_, ?_⟩⟩
    · intro f hf w hw hnot
      have hadj : G.Adj f w := (hM.complete f w).mpr (by
        have a := mem_firms.mp (h.sub_firms hf); have b := mem_workers.mp hw; simp [a, b])
      exact h.firm_dom f hf w hw hadj hnot
    · intro w hw f hf hnot
      have hadj : G.Adj w f := (hM.complete w f).mpr (by
        have a := mem_workers.mp (h.sub_workers hw); have b := mem_firms.mp hf; simp [a, b])
      exact h.worker_dom w hw f hf hadj hnot
  · rintro ⟨hne, hcard, μ, hμ, hcl⟩
    have hss : F' ⊂ firms c := Finset.ssubset_iff_of_subset hcl.sub_firms |>.mpr
      (by
        by_contra hall; push_neg at hall
        have := Finset.card_le_card (show firms c ⊆ F' from hall); omega)
    obtain ⟨f0, hf0, hnot0⟩ := Finset.exists_of_ssubset hss
    refine ⟨μ, ⟨hμ, hcl.sub_firms, hcl.sub_workers, hne,
      ⟨f0, hf0, hM.stable_isPerfect hμ f0, hnot0⟩,
      hcl.maps_firms, hcl.maps_workers,
      fun f hf w hw _ hnot => hcl.firm_dom f hf w hw hnot,
      fun w hw f hf _ hnot => hcl.worker_dom w hw f hf hnot⟩⟩

/-- Guarded co-singleton fragment of a `1`-stable matching `μ` on any 2-colored graph `(G, c, p)`:
a matched pair `(fStar, wStar)` of `μ` with guards `uF` (either `wStar` itself, or an unmatched
firm adjacent to `wStar`) and `uW` (either `fStar` itself, or an unmatched worker adjacent to
`fStar`) blocking every other matched agent from poaching `wStar` or `fStar`. -/
structure IsGuardedFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G)
    (μ : Matching α) (fStar wStar uF uW : α) : Prop where
  stable : IsKStable G p.rank 1 μ
  fStar_firm : fStar ∈ firms c
  wStar_worker : wStar ∈ workers c
  matched : μ.val fStar = wStar
  other_matched : ∃ f ∈ firms c, μ.val f ≠ f ∧ f ≠ fStar
  uF_guard : uF = wStar ∨ (uF ∈ firms c ∧ μ.val uF = uF ∧ G.Adj uF wStar)
  uW_guard : uW = fStar ∨ (uW ∈ workers c ∧ μ.val uW = uW ∧ G.Adj fStar uW)
  firm_guarded : ∀ f ∈ firms c, μ.val f ≠ f → f ≠ fStar →
    G.Adj f wStar → p.rank f wStar < p.rank f (μ.val f) →
    uF ≠ wStar ∧ p.rank wStar uF < p.rank wStar f
  worker_guarded : ∀ w ∈ workers c, μ.val w ≠ w → w ≠ wStar →
    G.Adj fStar w → p.rank w fStar < p.rank w (μ.val w) →
    uW ≠ fStar ∧ p.rank fStar uW < p.rank fStar w

/-- Existence of a non-trivial guarded co-singleton fragment (with a second `1`-stable matching
disagreeing with `μ` on some matched firm `f ≠ fStar`). -/
def HasNontrivialGuardedFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) : Prop :=
  ∃ μ μ₂ : Matching α, ∃ fStar wStar uF uW : α,
    IsGuardedFragment G c p μ fStar wStar uF uW ∧
    IsKStable G p.rank 1 μ₂ ∧
    ∃ f ∈ firms c, μ.val f ≠ f ∧ f ≠ fStar ∧ μ₂.val f ≠ μ.val f

/-- Generalized non-trivial fragment condition for arbitrary 2-colored graphs (complete or
incomplete, balanced or unbalanced). -/
def HasGeneralizedFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) : Prop :=
  HasNontrivialStrictFragment G c p ∨ HasNontrivialGuardedFragment G c p

/-- On a balanced complete marriage market, `HasNontrivialStrictFragment` agrees with public
`HasNontrivialFragment`. -/
theorem hasNontrivialStrictFragment_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    HasNontrivialStrictFragment G c p ↔ HasNontrivialFragment G c p := by
  constructor <;> rintro ⟨F', W', hfrag, hnt⟩
  · exact ⟨F', W', (isStrictFragment_iff_isFragment hM p F' W').mp hfrag, hnt⟩
  · exact ⟨F', W', (isStrictFragment_iff_isFragment hM p F' W').mpr hfrag, hnt⟩

/-- On a balanced complete marriage market, every non-trivial guarded fragment yields a
co-singleton non-trivial strict fragment, so `HasGeneralizedFragment` is equivalent to
`HasNontrivialFragment`. -/
theorem hasGeneralizedFragment_iff_hasNontrivialFragment {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    HasGeneralizedFragment G c p ↔ HasNontrivialFragment G c p := by
  rw [← hasNontrivialStrictFragment_iff hM p]
  constructor
  · rintro (hs | ⟨μ, μ₂, fStar, wStar, uF, uW, hG, hμ₂, f₀, hf₀, _, hne₀, hdiff₀⟩)
    · exact hs
    · have huF : uF = wStar := hG.uF_guard.resolve_right fun h => hM.stable_isPerfect hG.stable uF h.2.1
      have huW : uW = fStar := hG.uW_guard.resolve_right fun h => hM.stable_isPerfect hG.stable uW h.2.1
      refine ⟨(firms c).erase fStar, (workers c).erase wStar, ⟨μ, ?_⟩, ?_⟩
      · refine ⟨hG.stable, Finset.erase_subset _ _, Finset.erase_subset _ _,
          ⟨f₀, Finset.mem_erase.mpr ⟨hne₀, hf₀⟩⟩,
          ⟨fStar, hG.fStar_firm, hM.stable_isPerfect hG.stable fStar, Finset.notMem_erase _ _⟩,
          ?_, ?_, ?_, ?_⟩
        · intro f hf
          rcases Finset.mem_erase.mp hf with ⟨hfn, hff⟩
          have hw : μ.val f ∈ workers c := by
            have hadj := (hG.stable.1 f).resolve_left (hM.stable_isPerfect hG.stable f)
            have hcol := (hM.complete f (μ.val f)).mp hadj
            have hcf := mem_firms.mp hff
            exact mem_workers.mpr (by cases h : c (μ.val f) <;> simp_all)
          exact Finset.mem_erase.mpr ⟨fun h => hfn (μ.val.injective (h.trans hG.matched.symm)), hw⟩
        · intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hwn, hww⟩
          have hf : μ.val w ∈ firms c := by
            have hadj := (hG.stable.1 w).resolve_left (hM.stable_isPerfect hG.stable w)
            have hcol := (hM.complete w (μ.val w)).mp hadj
            have hcw := mem_workers.mp hww
            exact mem_firms.mpr (by cases h : c (μ.val w) <;> simp_all)
          have hmw : μ.val w ≠ fStar := fun h => hwn (by rw [← hG.matched, ← h, μ.2 w])
          exact Finset.mem_erase.mpr ⟨hmw, hf⟩
        · intro f hf w hw hadj hnot
          rcases Finset.mem_erase.mp hf with ⟨hfn, hff⟩
          have hweq : w = wStar := by
            by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hw⟩)
          rw [hweq] at hadj ⊢
          have hne_fw : μ.val f ≠ wStar := fun h => hfn (μ.val.injective (h.trans hG.matched.symm))
          have hadj_m := (hG.stable.1 f).resolve_left (hM.stable_isPerfect hG.stable f)
          have hrne : p.rank f (μ.val f) ≠ p.rank f wStar :=
            fun h => hne_fw (p.rank_inj f (μ.val f) wStar hadj_m hadj h)
          by_contra hle; push_neg at hle
          exact (hG.firm_guarded f hff (hM.stable_isPerfect hG.stable f) hfn hadj (by omega)).1 huF
        · intro w hw f hf hadj hnot
          rcases Finset.mem_erase.mp hw with ⟨hwn, hww⟩
          have hfeq : f = fStar := by
            by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hf⟩)
          rw [hfeq] at hadj ⊢
          have hne_wf : μ.val w ≠ fStar := fun h => hwn (by rw [← hG.matched, ← h, μ.2 w])
          have hadj_m := (hG.stable.1 w).resolve_left (hM.stable_isPerfect hG.stable w)
          have hrne : p.rank w (μ.val w) ≠ p.rank w fStar :=
            fun h => hne_wf (p.rank_inj w (μ.val w) fStar hadj_m hadj h)
          by_contra hle; push_neg at hle
          exact (hG.worker_guarded w hww (hM.stable_isPerfect hG.stable w) hwn hadj.symm (by omega)).1 huW
      · intro htriv
        exact hdiff₀ ((htriv μ μ₂ hG.stable hμ₂).1 f₀ (Finset.mem_erase.mpr ⟨hne₀, hf₀⟩)).symm
  · exact Or.inl

end GeneralizedFragment

end Roommates.Convergence.FragmentGen
