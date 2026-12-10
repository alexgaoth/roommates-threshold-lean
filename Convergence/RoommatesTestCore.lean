import Convergence.Defs
import Convergence.FragmentGenConv
import Convergence.RoommatesAnyCore
import Convergence.RoommatesAnyConv
import Convergence.RoommatesShort

/-!
# Per-matching closure and guard tests for roommates universal reachability

## What is known

- E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability in the roommate problem":
  some stable matching is always reached by blocking-pair moves; and, at the end of Section 2,
  a marriage example with 3 men and 3 women and incomplete preference lists shows that not every
  stable matching need be reached (a matching with a single blocking pair leading to one of two
  stable matchings).
- K. Rudov, "Fragile Stable Matchings" (`arXiv:2403.12183`, Theorem 1): in balanced complete
  two-sided marriage markets, every unstable matching reaches every stable matching iff there
  is no non-trivial fragment.
- In this library (`RoommatesAnyConv.lean`, `RoommatesShort.lean`, `FragmentGenConv.lean`): on
  every finite simple graph, every acceptable unstable matching reaches every `1`-stable matching
  iff neither `HasStrictBlockedSubmatching` nor `HasUniqueBlockingPred` holds
  (`all_stable_reached_iff_one_step`), and all `1`-stable matchings have the same matched vertices
  (`stable_matched_iff`).
- For two-sided markets (`FragmentGenAlgo.lean`, `FragmentGenTest.lean`, `FragmentGenDecide.lean`),
  the obstruction condition is equivalent to a computed Boolean using Gale-Shapley runs.

## What is in Lean

- `strictClosure G p μ x₀`: a computed `Finset` iterating one step from `{x₀}` that adds
  `μ`-partners and strictly preferred neighbors, with `strictClosure_isLeast` showing it is the
  least such closed set containing `x₀`.
- `hasStrictAtBool`, `hasGuardedAtBool`, `hasRoommatesAtBool`: computable per-matching Boolean
  tests given one matching `μ` and the set `NF` of non-fixed agents.
- `hasStrictBlockedSubmatching_iff_exists_closure`, `hasUniqueBlockingPred_iff_exists_guarded`,
  and `all_stable_reached_iff_forall_atBool_false`: exact equivalences relating these per-matching
  Booleans to `HasStrictBlockedSubmatching`, `HasUniqueBlockingPred`, and universal `1`-blocking
  reachability.

## What is not in Lean

- COMPUTED (not in Lean): on 18,216 different instances with two or more `1`-stable matchings on
  4 to 8 agents (all 216 such instances on 4 agents and 4,500 each on 5 to 8 agents, 97.7 percent
  not bipartite), `hasStrictAtBool`, `hasGuardedAtBool`, and `hasRoommatesAtBool` can vary across
  the `1`-stable matchings of the same instance (1,608, 1,722, and 1,747 instances respectively).
- Computing a `1`-stable matching and the non-fixed agent set `NF` is not in Lean.
- Running-time bounds are not in Lean.

## Limits

- The theorems of this file take the non-fixed agent set `NF` with its specification hypothesis as
  a parameter and quantify over all `1`-stable matchings `μ`. `RoommatesTestPhase1.lean` removes
  the quantification over all `1`-stable matchings so that one `1`-stable matching and `NF`
  suffice.
-/

namespace Roommates.Convergence.RoommatesTest

open Roommates Roommates.Convergence Roommates.Convergence.RoommatesAny
open Roommates.Convergence.RoommatesShort Roommates.Convergence.FragmentGenConv

section PerMatchingDefs

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- An agent is non-fixed if two `1`-stable matchings assign it different partners. -/
def IsNonFixed (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (x : α) : Prop :=
  ∃ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ₂ ∧
    μ₁.val x ≠ μ₂.val x

/-- One closure step for `μ`: add partners under `μ` and neighbors strictly preferred to them. -/
def strictStep (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) (S : Finset α) : Finset α :=
  S ∪ S.image (fun x => μ.val x) ∪
    Finset.univ.filter (fun y => ∃ x ∈ S, G.Adj x y ∧ p.rank x y < p.rank x (μ.val x))

/-- Iterate `strictStep` for `k` steps, stopping early at a fixed point. -/
def strictIter (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) : ℕ → Finset α → Finset α
  | 0, S => S
  | k + 1, S =>
      let S' := strictStep G p μ S
      if S' = S then S else strictIter G p μ k S'

/-- Computed closure of `{x₀}` under `μ` and strictly preferred neighbors. -/
def strictClosure (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) (x₀ : α) : Finset α :=
  strictIter G p μ (Fintype.card α) {x₀}

/-- Computable strict-fragment test at one matching `μ` given the non-fixed agents `NF`. -/
def hasStrictAtBool (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) (NF : Finset α) : Bool :=
  decide (∃ x₀ ∈ NF, ∃ y : α, μ.val y ≠ y ∧ y ∉ strictClosure G p μ x₀)

/-- Computable guard check for a fixed quadruple `(a, b, uA, uB)` at matching `μ`. -/
def isGuardedAtBool (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) (NF : Finset α) (a b uA uB : α) : Bool :=
  decide (a ≠ b) && decide (μ.val a = b) &&
  decide (uA = a ∨ (μ.val uA = uA ∧ G.Adj a uA)) &&
  decide (uB = b ∨ (μ.val uB = uB ∧ G.Adj b uB)) &&
  decide (∀ x : α, μ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x a →
    p.rank x a < p.rank x (μ.val x) → uA ≠ a ∧ p.rank a uA < p.rank a x) &&
  decide (∀ x : α, μ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x b →
    p.rank x b < p.rank x (μ.val x) → uB ≠ b ∧ p.rank b uB < p.rank b x) &&
  decide (uA ≠ a → G.Adj uA b → p.rank uA b < p.rank uA a → uB ≠ b ∧ p.rank b uB < p.rank b uA) &&
  decide (uB ≠ b → G.Adj uB a → p.rank uB a < p.rank uB b → uA ≠ a ∧ p.rank a uA < p.rank a uB) &&
  decide (∃ x ∈ NF, x ≠ a ∧ x ≠ b)

/-- Computable guarded-fragment test at one matching `μ` given the non-fixed agents `NF`. -/
def hasGuardedAtBool (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) (NF : Finset α) : Bool :=
  decide (∃ a : α, ∃ b : α, ∃ uA : α, ∃ uB : α, isGuardedAtBool G p μ NF a b uA uB = true)

/-- Combined per-matching Boolean test for `μ` given the non-fixed agents `NF`. -/
def hasRoommatesAtBool (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) (NF : Finset α) : Bool :=
  hasStrictAtBool G p μ NF || hasGuardedAtBool G p μ NF

end PerMatchingDefs

section ClosureHelpers

variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem subset_strictStep {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) (S : Finset α) : S ⊆ strictStep G p μ S := by
  intro x hx
  simp only [strictStep, Finset.mem_union]
  exact Or.inl (Or.inl hx)

private theorem subset_strictIter {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) : ∀ (k : ℕ) (S : Finset α), S ⊆ strictIter G p μ k S
  | 0, _ => Finset.Subset.refl _
  | k + 1, S => by
      simp only [strictIter]
      split_ifs with h
      · exact Finset.Subset.refl _
      · exact (subset_strictStep p μ S).trans (subset_strictIter p μ k _)

private theorem strictIter_fp {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) :
    ∀ (k : ℕ) (S : Finset α), Fintype.card α - S.card ≤ k →
      strictStep G p μ (strictIter G p μ k S) = strictIter G p μ k S
  | 0, S, hk => by
      have hcard : S.card = Fintype.card α := le_antisymm (Finset.card_le_univ S) (by omega)
      have hsub := subset_strictStep p μ S
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard]; exact Finset.card_le_univ _)).symm
  | k + 1, S, hk => by
      simp only [strictIter]
      split_ifs with h
      · exact h
      · have hlt : S.card < (strictStep G p μ S).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_strictStep p μ S, Ne.symm h⟩)
        exact strictIter_fp p μ k (strictStep G p μ S) (by omega)

private theorem strictStep_subset_of_closed {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (μ : Matching α) {S T : Finset α} (hST : S ⊆ T)
    (hμ : ∀ x ∈ T, μ.val x ∈ T)
    (hpref : ∀ x ∈ T, ∀ y : α, G.Adj x y → p.rank x y < p.rank x (μ.val x) → y ∈ T) :
    strictStep G p μ S ⊆ T := by
  intro y hy
  simp only [strictStep, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hy
  rcases hy with (hy | ⟨x, hxS, rfl⟩) | ⟨x, hxS, hadj, hlt⟩
  · exact hST hy
  · exact hμ x (hST hxS)
  · exact hpref x (hST hxS) y hadj hlt

private theorem strictIter_subset_of_closed {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (μ : Matching α) {T : Finset α}
    (hμ : ∀ x ∈ T, μ.val x ∈ T)
    (hpref : ∀ x ∈ T, ∀ y : α, G.Adj x y → p.rank x y < p.rank x (μ.val x) → y ∈ T) :
    ∀ (k : ℕ) (S : Finset α), S ⊆ T → strictIter G p μ k S ⊆ T
  | 0, _, hST => hST
  | k + 1, S, hST => by
      simp only [strictIter]
      split_ifs with h
      · exact hST
      · exact strictIter_subset_of_closed p μ hμ hpref k _
          (strictStep_subset_of_closed p μ hST hμ hpref)

end ClosureHelpers

section EndStatements

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `strictClosure G p μ x₀` contains `x₀`, is closed under `μ` and strictly preferred neighbors,
and is a subset of every `Finset` with those properties. -/
theorem strictClosure_isLeast {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ : Matching α) (x₀ : α) :
    x₀ ∈ strictClosure G p μ x₀ ∧
    (∀ x ∈ strictClosure G p μ x₀, μ.val x ∈ strictClosure G p μ x₀) ∧
    (∀ x ∈ strictClosure G p μ x₀, ∀ y : α, G.Adj x y → p.rank x y < p.rank x (μ.val x) →
      y ∈ strictClosure G p μ x₀) ∧
    ∀ T : Finset α, x₀ ∈ T → (∀ x ∈ T, μ.val x ∈ T) →
      (∀ x ∈ T, ∀ y : α, G.Adj x y → p.rank x y < p.rank x (μ.val x) → y ∈ T) →
      strictClosure G p μ x₀ ⊆ T := by
  have hfp : strictStep G p μ (strictClosure G p μ x₀) = strictClosure G p μ x₀ :=
    strictIter_fp p μ (Fintype.card α) {x₀} (by simp)
  refine ⟨subset_strictIter p μ (Fintype.card α) {x₀} (Finset.mem_singleton_self x₀), ?_, ?_, ?_⟩
  · intro x hx
    rw [← hfp]; simp only [strictStep, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
  · intro x hx y hadj hlt
    rw [← hfp]; simp only [strictStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨x, hx, hadj, hlt⟩
  · intro T hx₀T hμ hpref
    exact strictIter_subset_of_closed p μ hμ hpref (Fintype.card α) {x₀}
      (Finset.singleton_subset_iff.mpr hx₀T)

/-- `HasStrictBlockedSubmatching G p` holds iff some `1`-stable matching `μ` satisfies the
computed closure test `hasStrictAtBool G p μ NF = true`. -/
theorem hasStrictBlockedSubmatching_iff_exists_closure {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    HasStrictBlockedSubmatching G p ↔
      ∃ μ : Matching α, IsKStable G p.rank 1 μ ∧ hasStrictAtBool G p μ NF = true := by
  rw [← hasNontrivialStrictRoommatesFragment_iff_strictBlockedSubmatching p,
    hasNontrivialStrictRoommatesFragment_iff_small p]
  constructor
  · rintro ⟨S, ⟨μ, hS⟩, hnt⟩
    have hex : ∃ x₀ ∈ S, IsNonFixed G p x₀ := by
      by_contra hall; push_neg at hall
      exact hnt fun μ₁ μ₂ h1 h2 x hx => by
        by_contra hne; exact hall x hx ⟨μ₁, μ₂, h1, h2, hne⟩
    obtain ⟨x₀, hx₀S, hnf₀⟩ := hex
    have hsub : strictClosure G p μ x₀ ⊆ S :=
      (strictClosure_isLeast p μ x₀).2.2.2 S hx₀S hS.maps_closed fun x hx y hadj hlt => by
        by_contra hyS; have := hS.dom x hx y hadj hyS; omega
    obtain ⟨y, hmy, hyS⟩ := hS.proper_matched
    exact ⟨μ, hS.stable, by
      simp only [hasStrictAtBool, decide_eq_true_eq]
      exact ⟨x₀, (hNF x₀).mpr hnf₀, y, hmy, fun hyc => hyS (hsub hyc)⟩⟩
  · rintro ⟨μ, hstab, hbool⟩
    simp only [hasStrictAtBool, decide_eq_true_eq] at hbool
    obtain ⟨x₀, hx₀NF, y, hmy, hyc⟩ := hbool
    obtain ⟨hx₀, hcl, hpref, _⟩ := strictClosure_isLeast p μ x₀
    refine ⟨strictClosure G p μ x₀, ⟨μ, ⟨hstab, ⟨y, hmy, hyc⟩, hcl, ?_⟩⟩, ?_⟩
    · intro x hx z hadj hz
      have hnotlt : ¬ p.rank x z < p.rank x (μ.val x) := fun hlt => hz (hpref x hx z hadj hlt)
      have hne : p.rank x (μ.val x) ≠ p.rank x z := by
        intro heq
        by_cases hmx : μ.val x = x
        · rw [hmx] at heq; have := p.rank_lt_self hadj; omega
        · exact hz (p.rank_inj x (μ.val x) z ((hstab.1 x).resolve_left hmx) hadj heq ▸ hcl x hx)
      omega
    · intro htriv
      obtain ⟨μ₁, μ₂, h1, h2, hne⟩ := (hNF x₀).mp hx₀NF
      exact hne (htriv μ₁ μ₂ h1 h2 x₀ hx₀)

/-- `HasUniqueBlockingPred G p` holds iff some `1`-stable matching `μ` satisfies the computed
guard test `hasGuardedAtBool G p μ NF = true`. -/
theorem hasUniqueBlockingPred_iff_exists_guarded {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    HasUniqueBlockingPred G p ↔
      ∃ μ : Matching α, IsKStable G p.rank 1 μ ∧ hasGuardedAtBool G p μ NF = true := by
  rw [← hasNontrivialGuardedRoommatesFragment_iff p,
    hasNontrivialGuardedRoommatesFragment_iff_small p]
  constructor
  · rintro ⟨μ, μ₂, a, b, uA, uB, hG, h2, x, _, hxa, hxb, hdiff⟩
    refine ⟨μ, hG.stable, ?_⟩
    simp only [hasGuardedAtBool, isGuardedAtBool, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨a, b, uA, uB,
      ⟨⟨⟨⟨⟨⟨⟨⟨hG.ne_pair, hG.matched⟩, hG.uA_guard⟩, hG.uB_guard⟩, hG.a_guarded⟩,
        hG.b_guarded⟩, hG.uA_tri⟩, hG.uB_tri⟩,
      ⟨x, (hNF x).mpr ⟨μ₂, μ, h2, hG.stable, hdiff⟩, hxa, hxb⟩⟩⟩
  · rintro ⟨μ, hstab, hbool⟩
    simp only [hasGuardedAtBool, isGuardedAtBool, decide_eq_true_eq, Bool.and_eq_true] at hbool
    obtain ⟨a, b, uA, uB,
      ⟨⟨⟨⟨⟨⟨⟨⟨hne, hmat⟩, huA⟩, huB⟩, haG⟩, hbG⟩, huAt⟩, huBt⟩, ⟨x, hxNF, hxa, hxb⟩⟩⟩ := hbool
    obtain ⟨μ₁, μ₂, h1, h2, hdiff⟩ := (hNF x).mp hxNF
    have hmx : μ.val x ≠ x := by
      intro heq
      have h1x : μ₁.val x = x := not_not.mp fun h => ((stable_matched_iff h1 hstab x).mp h) heq
      have h2x : μ₂.val x = x := not_not.mp fun h => ((stable_matched_iff h2 hstab x).mp h) heq
      exact hdiff (h1x.trans h2x.symm)
    by_cases h1eq : μ₁.val x = μ.val x
    · exact ⟨μ, μ₂, a, b, uA, uB, ⟨hstab, hne, hmat, huA, huB, haG, hbG, huAt, huBt⟩,
        h2, x, hmx, hxa, hxb, fun h => hdiff (h1eq.trans h.symm)⟩
    · exact ⟨μ, μ₁, a, b, uA, uB, ⟨hstab, hne, hmat, huA, huB, haG, hbG, huAt, huBt⟩,
        h1, x, hmx, hxa, hxb, h1eq⟩

/-- Universal `1`-blocking reachability from acceptable unstable matchings to `1`-stable
matchings holds iff `hasRoommatesAtBool G p μ NF = false` at every `1`-stable matching `μ`. -/
theorem all_stable_reached_iff_forall_atBool_false {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ∀ μ : Matching α, IsKStable G p.rank 1 μ → hasRoommatesAtBool G p μ NF = false := by
  rw [all_stable_reached_iff_one_step p, hasStrictBlockedSubmatching_iff_exists_closure p hNF,
    hasUniqueBlockingPred_iff_exists_guarded p hNF]
  simp only [hasRoommatesAtBool, Bool.or_eq_false_iff, not_exists, not_and,
    Bool.not_eq_true]
  exact ⟨fun ⟨h1, h2⟩ μ hs => ⟨h1 μ hs, h2 μ hs⟩,
    fun h => ⟨fun μ hs => (h μ hs).1, fun μ hs => (h μ hs).2⟩⟩

end EndStatements

end Roommates.Convergence.RoommatesTest
