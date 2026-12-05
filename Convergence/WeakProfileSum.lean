import Convergence.Defs
import Convergence.WeakProfileEachStart
import Convergence.WeakProfileCoNP

/-!
# Disjoint Sum of Strict Profiles and DP-Hardness of Single-Instance `WeakConverges`

This module proves two results for single-instance weak `k`-convergence (`WeakConverges`):
1. **Disjoint-sum decomposition (`weakConverges_sum_iff`, `weakConvergesFromEmpty_sum_iff`,
   `exists_isKStable_sum_iff`)**: for any two finite acceptability graphs `G₁` on `α` and `G₂` on
   `β`, any strict preference profiles `p₁ : GraphProfile G₁` and `p₂ : GraphProfile G₂`, and any
   `k : ℕ`, the disjoint-sum profile `(sumGraph G₁ G₂, sumProfile p₁ p₂)` on `α ⊕ β` (with no
   edges between `α` and `β` and unchanged preference lists on each summand) satisfies
   `WeakConverges` if and only if both `(G₁, p₁)` and `(G₂, p₂)` satisfy `WeakConverges` (and
   similarly for `WeakConvergesFromEmpty` and existence of a `k`-stable matching).
2. **SAT-UNSAT reduction for `WeakConverges` (`weakConverges_dp_iff`, `weakConverges_dp_2_iff`)**:
   taking the disjoint sum of `Convergence.WeakProfileEachStart.cleanProfileInc φ`
   (`WeakConverges ↔ φ.Satisfiable`) and `Convergence.WeakProfileCoNP.conpNormProfile ψ`
   (`WeakConverges ↔ ¬ ψ.Satisfiable`) yields, for every pair of 3-CNF formulas `(φ, ψ)` and every
   `k ≥ 2`, one strict incomplete-list profile on `CleanV φ k ⊕ CoNPV (normFormula ψ) k`
   (at most `4n₁ + 12m₁ + 3n₂ + 8m₂ + 8k + 18` agents) satisfying
   `WeakConverges ↔ φ.Satisfiable ∧ ¬ ψ.Satisfiable`.

Combined with two external complexity facts not formalized in Lean — (1) SAT-UNSAT is DP-complete
and (2) for each fixed (or unary) `k ≥ 2`, the explicit linear-size disjoint-sum profile is
computable in polynomial time — deciding `WeakConverges` on incomplete lists is DP-hard for each
fixed `k ≥ 2`. Caveats: this reduction uses incomplete preference lists (disconnected acceptability
graph with unbounded degree) and establishes no complexity upper bound (DP vs. `Π₂ᵖ` vs. PSPACE).
-/

namespace Roommates.Convergence.WeakProfileSum

open Roommates
open Roommates.Convergence
open Roommates.Complexity

/-! ## Section 1: Disjoint Sum of Two Strict Profiles -/

section DisjointSum

variable {α β : Type*}

/-- Disjoint union of two simple graphs `G₁` on `α` and `G₂` on `β`, with no cross-edges. -/
def sumGraph (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) : SimpleGraph (α ⊕ β) where
  Adj x y := match x, y with
    | .inl a, .inl a' => G₁.Adj a a'
    | .inr b, .inr b' => G₂.Adj b b'
    | _, _ => False
  symm x y h := by
    cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]
  loopless x := by
    cases x <;> simp [SimpleGraph.irrefl]

instance instDecidableRelSumGraph (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (sumGraph G₁ G₂).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [sumGraph] <;> infer_instance

@[simp] theorem sumGraph_adj_inl_inl (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) (a a' : α) :
    (sumGraph G₁ G₂).Adj (.inl a) (.inl a') ↔ G₁.Adj a a' := Iff.rfl

@[simp] theorem sumGraph_adj_inr_inr (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) (b b' : β) :
    (sumGraph G₁ G₂).Adj (.inr b) (.inr b') ↔ G₂.Adj b b' := Iff.rfl

@[simp] theorem sumGraph_adj_inl_inr (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) (a : α) (b : β) :
    ¬ (sumGraph G₁ G₂).Adj (.inl a) (.inr b) := by
  simp [sumGraph]

@[simp] theorem sumGraph_adj_inr_inl (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) (b : β) (a : α) :
    ¬ (sumGraph G₁ G₂).Adj (.inr b) (.inl a) := by
  simp [sumGraph]

theorem sumGraph_degree_inl [Fintype α] [Fintype β]
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (a : α) :
    (sumGraph G₁ G₂).degree (.inl a) = G₁.degree a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun a' _ => Sum.inl a') ?_ ?_ ?_
  · intro a' ha'
    rw [SimpleGraph.mem_neighborFinset] at ha' ⊢
    exact ha'
  · intro a₁ _ a₂ _ h
    exact Sum.inl.inj h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    cases y with
    | inl a' => exact ⟨a', (SimpleGraph.mem_neighborFinset _ _ _).mpr hy, rfl⟩
    | inr b' => exact False.elim hy

theorem sumGraph_degree_inr [Fintype α] [Fintype β]
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (b : β) :
    (sumGraph G₁ G₂).degree (.inr b) = G₂.degree b := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun b' _ => Sum.inr b') ?_ ?_ ?_
  · intro b' hb'
    rw [SimpleGraph.mem_neighborFinset] at hb' ⊢
    exact hb'
  · intro b₁ _ b₂ _ h
    exact Sum.inr.inj h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    cases y with
    | inl a' => exact False.elim hy
    | inr b' => exact ⟨b', (SimpleGraph.mem_neighborFinset _ _ _).mpr hy, rfl⟩

/-- Disjoint sum of two rank functions (cross-entries are unused since there are no cross-edges). -/
def sumRank (r₁ : α → α → ℕ) (r₂ : β → β → ℕ) : (α ⊕ β) → (α ⊕ β) → ℕ
  | .inl a, .inl a' => r₁ a a'
  | .inr b, .inr b' => r₂ b b'
  | _, _ => 0

/-- Disjoint sum of two strict preference profiles `p₁` on `G₁` and `p₂` on `G₂`. -/
def sumProfile [Fintype α] [Fintype β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p₁ : GraphProfile G₁) (p₂ : GraphProfile G₂) : GraphProfile (sumGraph G₁ G₂) where
  rank := sumRank p₁.rank p₂.rank
  rank_pos x y h := by
    cases x <;> cases y
    · exact p₁.rank_pos _ _ h
    · exact False.elim h
    · exact False.elim h
    · exact p₂.rank_pos _ _ h
  rank_le x y h := by
    cases x <;> cases y
    · rw [sumGraph_degree_inl]; exact p₁.rank_le _ _ h
    · exact False.elim h
    · exact False.elim h
    · rw [sumGraph_degree_inr]; exact p₂.rank_le _ _ h
  rank_inj x y y' hy hy' heq := by
    cases x <;> cases y <;> cases y'
    · exact congrArg Sum.inl (p₁.rank_inj _ _ _ hy hy' heq)
    · exact False.elim hy'
    · exact False.elim hy
    · exact False.elim hy
    · exact False.elim hy
    · exact False.elim hy
    · exact False.elim hy'
    · exact congrArg Sum.inr (p₂.rank_inj _ _ _ hy hy' heq)
  rank_self x := by
    cases x with
    | inl a => rw [sumGraph_degree_inl]; exact p₁.rank_self a
    | inr b => rw [sumGraph_degree_inr]; exact p₂.rank_self b

@[simp] theorem sumProfile_rank [Fintype α] [Fintype β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p₁ : GraphProfile G₁) (p₂ : GraphProfile G₂) :
    (sumProfile p₁ p₂).rank = sumRank p₁.rank p₂.rank := rfl

/-- Disjoint union of matchings `μ₁` on `α` and `μ₂` on `β`. -/
def sumMatching (μ₁ : Matching α) (μ₂ : Matching β) : Matching (α ⊕ β) :=
  ⟨Equiv.sumCongr μ₁.val μ₂.val, fun x => by
    cases x with
    | inl a => exact congrArg (Sum.inl : α → α ⊕ β) (μ₁.2 a)
    | inr b => exact congrArg (Sum.inr : β → α ⊕ β) (μ₂.2 b)⟩

@[simp] theorem sumMatching_apply_inl (μ₁ : Matching α) (μ₂ : Matching β) (a : α) :
    (sumMatching μ₁ μ₂).val (.inl a) = .inl (μ₁.val a) := rfl

@[simp] theorem sumMatching_apply_inr (μ₁ : Matching α) (μ₂ : Matching β) (b : β) :
    (sumMatching μ₁ μ₂).val (.inr b) = .inr (μ₂.val b) := rfl

theorem sumMatching_empty :
    sumMatching (emptyMatching α) (emptyMatching β) = emptyMatching (α ⊕ β) := by
  apply Subtype.ext
  ext x
  cases x <;> rfl

theorem sumMatching_isAcceptable_iff {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (μ₁ : Matching α) (μ₂ : Matching β) :
    IsAcceptable (sumGraph G₁ G₂) (sumMatching μ₁ μ₂) ↔
      IsAcceptable G₁ μ₁ ∧ IsAcceptable G₂ μ₂ := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun b => ?_⟩
    · rcases h (.inl a) with heq | hadj
      · exact Or.inl (Sum.inl.inj heq)
      · exact Or.inr hadj
    · rcases h (.inr b) with heq | hadj
      · exact Or.inl (Sum.inr.inj heq)
      · exact Or.inr hadj
  · rintro ⟨h₁, h₂⟩ x
    cases x with
    | inl a =>
      rcases h₁ a with heq | hadj
      · exact Or.inl (congrArg Sum.inl heq)
      · exact Or.inr hadj
    | inr b =>
      rcases h₂ b with heq | hadj
      · exact Or.inl (congrArg Sum.inr heq)
      · exact Or.inr hadj

/-- Every acceptable matching on `sumGraph G₁ G₂` decomposes as `sumMatching μ₁ μ₂` of acceptable
matchings on `G₁` and `G₂`. -/
theorem exists_sumMatching_of_isAcceptable {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {μ : Matching (α ⊕ β)} (hμ : IsAcceptable (sumGraph G₁ G₂) μ) :
    ∃ (μ₁ : Matching α) (μ₂ : Matching β),
      IsAcceptable G₁ μ₁ ∧ IsAcceptable G₂ μ₂ ∧ μ = sumMatching μ₁ μ₂ := by
  have hL : ∀ a : α, ∃ a' : α, μ.val (.inl a) = .inl a' := fun a => by
    rcases hμ (.inl a) with heq | hadj
    · exact ⟨a, heq⟩
    · cases hval : μ.val (.inl a) with
      | inl a' => exact ⟨a', rfl⟩
      | inr b' => rw [hval] at hadj; exact False.elim hadj
  have hR : ∀ b : β, ∃ b' : β, μ.val (.inr b) = .inr b' := fun b => by
    rcases hμ (.inr b) with heq | hadj
    · exact ⟨b, heq⟩
    · cases hval : μ.val (.inr b) with
      | inl a' => rw [hval] at hadj; exact False.elim hadj
      | inr b' => exact ⟨b', rfl⟩
  let f₁ : α → α := fun a => Classical.choose (hL a)
  have hf₁ : ∀ a, μ.val (.inl a) = .inl (f₁ a) := fun a => Classical.choose_spec (hL a)
  let f₂ : β → β := fun b => Classical.choose (hR b)
  have hf₂ : ∀ b, μ.val (.inr b) = .inr (f₂ b) := fun b => Classical.choose_spec (hR b)
  have hinv₁ : Function.Involutive f₁ := fun a => by
    have h1 := μ.2 (.inl a)
    rw [hf₁ a, hf₁ (f₁ a)] at h1
    exact Sum.inl.inj h1
  have hinv₂ : Function.Involutive f₂ := fun b => by
    have h1 := μ.2 (.inr b)
    rw [hf₂ b, hf₂ (f₂ b)] at h1
    exact Sum.inr.inj h1
  let μ₁ : Matching α := ⟨hinv₁.toPerm f₁, hinv₁⟩
  let μ₂ : Matching β := ⟨hinv₂.toPerm f₂, hinv₂⟩
  have heq : μ = sumMatching μ₁ μ₂ := by
    apply Subtype.ext
    ext x
    cases x with
    | inl a => exact hf₁ a
    | inr b => exact hf₂ b
  have hacc : IsAcceptable G₁ μ₁ ∧ IsAcceptable G₂ μ₂ :=
    (sumMatching_isAcceptable_iff μ₁ μ₂).mp (heq ▸ hμ)
  exact ⟨μ₁, μ₂, hacc.1, hacc.2, heq⟩

theorem isKBlockingPair_sumMatching_inl {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {r₁ : α → α → ℕ} {r₂ : β → β → ℕ} {k : ℕ}
    (μ₁ : Matching α) (μ₂ : Matching β) (a a' : α) :
    IsKBlockingPair (sumGraph G₁ G₂) (sumRank r₁ r₂) k (sumMatching μ₁ μ₂) (.inl a) (.inl a') ↔
      IsKBlockingPair G₁ r₁ k μ₁ a a' := by
  simp [IsKBlockingPair, sumGraph, sumRank]

theorem isKBlockingPair_sumMatching_inr {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {r₁ : α → α → ℕ} {r₂ : β → β → ℕ} {k : ℕ}
    (μ₁ : Matching α) (μ₂ : Matching β) (b b' : β) :
    IsKBlockingPair (sumGraph G₁ G₂) (sumRank r₁ r₂) k (sumMatching μ₁ μ₂) (.inr b) (.inr b') ↔
      IsKBlockingPair G₂ r₂ k μ₂ b b' := by
  simp [IsKBlockingPair, sumGraph, sumRank]

theorem isKStable_sumMatching_iff {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {r₁ : α → α → ℕ} {r₂ : β → β → ℕ} {k : ℕ}
    (μ₁ : Matching α) (μ₂ : Matching β) :
    IsKStable (sumGraph G₁ G₂) (sumRank r₁ r₂) k (sumMatching μ₁ μ₂) ↔
      IsKStable G₁ r₁ k μ₁ ∧ IsKStable G₂ r₂ k μ₂ := by
  constructor
  · rintro ⟨hacc, hnobp⟩
    have ⟨hacc₁, hacc₂⟩ := (sumMatching_isAcceptable_iff μ₁ μ₂).mp hacc
    refine ⟨⟨hacc₁, fun a a' hb => hnobp (.inl a) (.inl a')
      ((isKBlockingPair_sumMatching_inl μ₁ μ₂ a a').mpr hb)⟩,
      ⟨hacc₂, fun b b' hb => hnobp (.inr b) (.inr b')
      ((isKBlockingPair_sumMatching_inr μ₁ μ₂ b b').mpr hb)⟩⟩
  · rintro ⟨⟨hacc₁, hnobp₁⟩, ⟨hacc₂, hnobp₂⟩⟩
    refine ⟨(sumMatching_isAcceptable_iff μ₁ μ₂).mpr ⟨hacc₁, hacc₂⟩, fun x y hb => ?_⟩
    cases x <;> cases y
    · exact hnobp₁ _ _ ((isKBlockingPair_sumMatching_inl μ₁ μ₂ _ _).mp hb)
    · exact hb.1
    · exact hb.1
    · exact hnobp₂ _ _ ((isKBlockingPair_sumMatching_inr μ₁ μ₂ _ _).mp hb)

theorem blockingMove_sumMatching_inl [DecidableEq α] [DecidableEq β]
    (μ₁ : Matching α) (μ₂ : Matching β) {a a' : α} (hne : a ≠ a') (hnm : μ₁.val a ≠ a') :
    blockingMove (sumMatching μ₁ μ₂) (by simpa using hne : (Sum.inl a : α ⊕ β) ≠ .inl a')
      (by simpa using hnm) =
      sumMatching (blockingMove μ₁ hne hnm) μ₂ := by
  apply Subtype.ext
  ext x
  cases x with
  | inl u =>
    show blockingMoveFun (sumMatching μ₁ μ₂) (.inl a) (.inl a') (.inl u) =
      .inl (blockingMoveFun μ₁ a a' u)
    unfold blockingMoveFun
    by_cases hu1 : u = a
    · subst hu1; simp
    by_cases hu2 : u = a'
    · subst hu2; simp [hu1]
    by_cases hu3 : u = μ₁.val a ∨ u = μ₁.val a'
    · simp [hu1, hu2, hu3]
    · push_neg at hu3
      simp [hu1, hu2, hu3.1, hu3.2]
  | inr v =>
    show blockingMoveFun (sumMatching μ₁ μ₂) (.inl a) (.inl a') (.inr v) = .inr (μ₂.val v)
    simp [blockingMoveFun]

theorem blockingMove_sumMatching_inr [DecidableEq α] [DecidableEq β]
    (μ₁ : Matching α) (μ₂ : Matching β) {b b' : β} (hne : b ≠ b') (hnm : μ₂.val b ≠ b') :
    blockingMove (sumMatching μ₁ μ₂) (by simpa using hne : (Sum.inr b : α ⊕ β) ≠ .inr b')
      (by simpa using hnm) =
      sumMatching μ₁ (blockingMove μ₂ hne hnm) := by
  apply Subtype.ext
  ext x
  cases x with
  | inl u =>
    show blockingMoveFun (sumMatching μ₁ μ₂) (.inr b) (.inr b') (.inl u) = .inl (μ₁.val u)
    simp [blockingMoveFun]
  | inr v =>
    show blockingMoveFun (sumMatching μ₁ μ₂) (.inr b) (.inr b') (.inr v) =
      .inr (blockingMoveFun μ₂ b b' v)
    unfold blockingMoveFun
    by_cases hv1 : v = b
    · subst hv1; simp
    by_cases hv2 : v = b'
    · subst hv2; simp [hv1]
    by_cases hv3 : v = μ₂.val b ∨ v = μ₂.val b'
    · simp [hv1, hv2, hv3]
    · push_neg at hv3
      simp [hv1, hv2, hv3.1, hv3.2]

theorem kBlockingStep_sumMatching_left [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {r₁ : α → α → ℕ} {r₂ : β → β → ℕ} {k : ℕ}
    {μ₁ μ₁' : Matching α} (hstep : KBlockingStep G₁ r₁ k μ₁ μ₁')
    {μ₂ : Matching β} (hacc₂ : IsAcceptable G₂ μ₂) :
    KBlockingStep (sumGraph G₁ G₂) (sumRank r₁ r₂) k
      (sumMatching μ₁ μ₂) (sumMatching μ₁' μ₂) := by
  rcases hstep with ⟨hacc₁, a, a', hb, rfl⟩
  refine ⟨(sumMatching_isAcceptable_iff μ₁ μ₂).mpr ⟨hacc₁, hacc₂⟩,
    .inl a, .inl a', (isKBlockingPair_sumMatching_inl μ₁ μ₂ a a').mpr hb, ?_⟩
  exact (blockingMove_sumMatching_inl μ₁ μ₂ (G₁.ne_of_adj hb.1) hb.2.1).symm

theorem kBlockingStep_sumMatching_right [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {r₁ : α → α → ℕ} {r₂ : β → β → ℕ} {k : ℕ}
    {μ₁ : Matching α} (hacc₁ : IsAcceptable G₁ μ₁)
    {μ₂ μ₂' : Matching β} (hstep : KBlockingStep G₂ r₂ k μ₂ μ₂') :
    KBlockingStep (sumGraph G₁ G₂) (sumRank r₁ r₂) k
      (sumMatching μ₁ μ₂) (sumMatching μ₁ μ₂') := by
  rcases hstep with ⟨hacc₂, b, b', hb, rfl⟩
  refine ⟨(sumMatching_isAcceptable_iff μ₁ μ₂).mpr ⟨hacc₁, hacc₂⟩,
    .inr b, .inr b', (isKBlockingPair_sumMatching_inr μ₁ μ₂ b b').mpr hb, ?_⟩
  exact (blockingMove_sumMatching_inr μ₁ μ₂ (G₂.ne_of_adj hb.1) hb.2.1).symm

theorem kReachable_sumMatching_left [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {r₁ : α → α → ℕ} {r₂ : β → β → ℕ} {k : ℕ}
    {μ₁ μ₁' : Matching α} (hreach : KReachable G₁ r₁ k μ₁ μ₁')
    {μ₂ : Matching β} (hacc₂ : IsAcceptable G₂ μ₂) :
    KReachable (sumGraph G₁ G₂) (sumRank r₁ r₂) k
      (sumMatching μ₁ μ₂) (sumMatching μ₁' μ₂) := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact ih.tail (kBlockingStep_sumMatching_left hstep hacc₂)

theorem kReachable_sumMatching_right [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {r₁ : α → α → ℕ} {r₂ : β → β → ℕ} {k : ℕ}
    {μ₁ : Matching α} (hacc₁ : IsAcceptable G₁ μ₁)
    {μ₂ μ₂' : Matching β} (hreach : KReachable G₂ r₂ k μ₂ μ₂') :
    KReachable (sumGraph G₁ G₂) (sumRank r₁ r₂) k
      (sumMatching μ₁ μ₂) (sumMatching μ₁ μ₂') := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact ih.tail (kBlockingStep_sumMatching_right hacc₁ hstep)

theorem kBlockingStep_isAcceptable_right [DecidableEq α]
    {G : SimpleGraph α} {r : α → α → ℕ} {k : ℕ} {μ μ' : Matching α}
    (hstep : KBlockingStep G r k μ μ') : IsAcceptable G μ' := by
  rcases hstep with ⟨hacc, i, j, hb, rfl⟩
  exact blockingMove_isAcceptable hacc hb.1 hb.2.1

theorem kReachable_isAcceptable_right [DecidableEq α]
    {G : SimpleGraph α} {r : α → α → ℕ} {k : ℕ} {μ μ' : Matching α}
    (hacc : IsAcceptable G μ) (hreach : KReachable G r k μ μ') : IsAcceptable G μ' := by
  induction hreach with
  | refl => exact hacc
  | tail _ hstep _ => exact kBlockingStep_isAcceptable_right hstep

theorem kReachable_sumMatching_iff [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {r₁ : α → α → ℕ} {r₂ : β → β → ℕ} {k : ℕ}
    {μ₁ : Matching α} {μ₂ : Matching β}
    (hacc₁ : IsAcceptable G₁ μ₁) (hacc₂ : IsAcceptable G₂ μ₂)
    (μ' : Matching (α ⊕ β)) :
    KReachable (sumGraph G₁ G₂) (sumRank r₁ r₂) k (sumMatching μ₁ μ₂) μ' ↔
      ∃ μ₁' μ₂', KReachable G₁ r₁ k μ₁ μ₁' ∧ KReachable G₂ r₂ k μ₂ μ₂' ∧
        μ' = sumMatching μ₁' μ₂' := by
  constructor
  · intro hreach
    induction hreach with
    | refl => exact ⟨μ₁, μ₂, .refl, .refl, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨ν₁, ν₂, hr₁, hr₂, rfl⟩
      rcases hstep with ⟨hacc, x, y, hb, rfl⟩
      have ⟨hν₁, hν₂⟩ := (sumMatching_isAcceptable_iff ν₁ ν₂).mp hacc
      cases x <;> cases y
      · rename_i a a'
        have hb₁ : IsKBlockingPair G₁ r₁ k ν₁ a a' :=
          (isKBlockingPair_sumMatching_inl ν₁ ν₂ a a').mp hb
        refine ⟨blockingMove ν₁ (G₁.ne_of_adj hb₁.1) hb₁.2.1, ν₂,
          hr₁.tail ⟨hν₁, a, a', hb₁, rfl⟩, hr₂, ?_⟩
        exact blockingMove_sumMatching_inl ν₁ ν₂ (G₁.ne_of_adj hb₁.1) hb₁.2.1
      · exact False.elim hb.1
      · exact False.elim hb.1
      · rename_i b b'
        have hb₂ : IsKBlockingPair G₂ r₂ k ν₂ b b' :=
          (isKBlockingPair_sumMatching_inr ν₁ ν₂ b b').mp hb
        refine ⟨ν₁, blockingMove ν₂ (G₂.ne_of_adj hb₂.1) hb₂.2.1,
          hr₁, hr₂.tail ⟨hν₂, b, b', hb₂, rfl⟩, ?_⟩
        exact blockingMove_sumMatching_inr ν₁ ν₂ (G₂.ne_of_adj hb₂.1) hb₂.2.1
  · rintro ⟨μ₁', μ₂', hr₁, hr₂, rfl⟩
    have hacc₁' : IsAcceptable G₁ μ₁' := kReachable_isAcceptable_right hacc₁ hr₁
    exact (kReachable_sumMatching_left hr₁ hacc₂).trans
      (kReachable_sumMatching_right hacc₁' hr₂)

private theorem emptyMatching_isAcceptable {γ : Type*} [DecidableEq γ] (G : SimpleGraph γ) :
    IsAcceptable G (emptyMatching γ) := fun _ => Or.inl rfl

/-- **Disjoint-sum decomposition for `WeakConverges` (all `k : ℕ`, arbitrary strict profiles)**:
the disjoint sum `(sumGraph G₁ G₂, sumProfile p₁ p₂)` satisfies `WeakConverges` if and only if
both summands satisfy `WeakConverges`. -/
theorem weakConverges_sum_iff [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p₁ : GraphProfile G₁) (p₂ : GraphProfile G₂) (k : ℕ) :
    WeakConverges (sumGraph G₁ G₂) (sumProfile p₁ p₂).rank k ↔
      WeakConverges G₁ p₁.rank k ∧ WeakConverges G₂ p₂.rank k := by
  simp only [sumProfile_rank]
  constructor
  · intro hw
    constructor
    · intro μ₁ hacc₁
      have hacc : IsAcceptable (sumGraph G₁ G₂) (sumMatching μ₁ (emptyMatching β)) :=
        (sumMatching_isAcceptable_iff _ _).mpr ⟨hacc₁, emptyMatching_isAcceptable G₂⟩
      obtain ⟨μ', hr', hst'⟩ := hw _ hacc
      obtain ⟨μ₁', μ₂', hr₁, _, rfl⟩ :=
        (kReachable_sumMatching_iff hacc₁ (emptyMatching_isAcceptable G₂) μ').mp hr'
      exact ⟨μ₁', hr₁, ((isKStable_sumMatching_iff μ₁' μ₂').mp hst').1⟩
    · intro μ₂ hacc₂
      have hacc : IsAcceptable (sumGraph G₁ G₂) (sumMatching (emptyMatching α) μ₂) :=
        (sumMatching_isAcceptable_iff _ _).mpr ⟨emptyMatching_isAcceptable G₁, hacc₂⟩
      obtain ⟨μ', hr', hst'⟩ := hw _ hacc
      obtain ⟨μ₁', μ₂', _, hr₂, rfl⟩ :=
        (kReachable_sumMatching_iff (emptyMatching_isAcceptable G₁) hacc₂ μ').mp hr'
      exact ⟨μ₂', hr₂, ((isKStable_sumMatching_iff μ₁' μ₂').mp hst').2⟩
  · rintro ⟨hw₁, hw₂⟩ μ hacc
    obtain ⟨μ₁, μ₂, hacc₁, hacc₂, rfl⟩ := exists_sumMatching_of_isAcceptable hacc
    obtain ⟨μ₁', hr₁, hst₁⟩ := hw₁ μ₁ hacc₁
    obtain ⟨μ₂', hr₂, hst₂⟩ := hw₂ μ₂ hacc₂
    refine ⟨sumMatching μ₁' μ₂',
      (kReachable_sumMatching_iff hacc₁ hacc₂ _).mpr ⟨μ₁', μ₂', hr₁, hr₂, rfl⟩,
      (isKStable_sumMatching_iff μ₁' μ₂').mpr ⟨hst₁, hst₂⟩⟩

/-- **Disjoint-sum decomposition for `WeakConvergesFromEmpty` (all `k : ℕ`)**:
the disjoint sum satisfies `WeakConvergesFromEmpty` if and only if both summands do. -/
theorem weakConvergesFromEmpty_sum_iff [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p₁ : GraphProfile G₁) (p₂ : GraphProfile G₂) (k : ℕ) :
    WeakConvergesFromEmpty (sumGraph G₁ G₂) (sumProfile p₁ p₂).rank k ↔
      WeakConvergesFromEmpty G₁ p₁.rank k ∧ WeakConvergesFromEmpty G₂ p₂.rank k := by
  simp only [sumProfile_rank, WeakConvergesFromEmpty, ← sumMatching_empty]
  constructor
  · rintro ⟨μ', hr', hst'⟩
    obtain ⟨μ₁', μ₂', hr₁, hr₂, rfl⟩ :=
      (kReachable_sumMatching_iff (emptyMatching_isAcceptable G₁)
        (emptyMatching_isAcceptable G₂) μ').mp hr'
    have ⟨hst₁, hst₂⟩ := (isKStable_sumMatching_iff μ₁' μ₂').mp hst'
    exact ⟨⟨μ₁', hr₁, hst₁⟩, ⟨μ₂', hr₂, hst₂⟩⟩
  · rintro ⟨⟨μ₁', hr₁, hst₁⟩, ⟨μ₂', hr₂, hst₂⟩⟩
    exact ⟨sumMatching μ₁' μ₂',
      (kReachable_sumMatching_iff (emptyMatching_isAcceptable G₁)
        (emptyMatching_isAcceptable G₂) _).mpr ⟨μ₁', μ₂', hr₁, hr₂, rfl⟩,
      (isKStable_sumMatching_iff μ₁' μ₂').mpr ⟨hst₁, hst₂⟩⟩

/-- **Disjoint-sum decomposition for existence of a `k`-stable matching (all `k : ℕ`)**. -/
theorem exists_isKStable_sum_iff [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p₁ : GraphProfile G₁) (p₂ : GraphProfile G₂) (k : ℕ) :
    (∃ μ, IsKStable (sumGraph G₁ G₂) (sumProfile p₁ p₂).rank k μ) ↔
      (∃ μ₁, IsKStable G₁ p₁.rank k μ₁) ∧ (∃ μ₂, IsKStable G₂ p₂.rank k μ₂) := by
  simp only [sumProfile_rank]
  constructor
  · rintro ⟨μ, hst⟩
    obtain ⟨μ₁, μ₂, _, _, rfl⟩ := exists_sumMatching_of_isAcceptable hst.1
    have ⟨hst₁, hst₂⟩ := (isKStable_sumMatching_iff μ₁ μ₂).mp hst
    exact ⟨⟨μ₁, hst₁⟩, ⟨μ₂, hst₂⟩⟩
  · rintro ⟨⟨μ₁, hst₁⟩, ⟨μ₂, hst₂⟩⟩
    exact ⟨sumMatching μ₁ μ₂, (isKStable_sumMatching_iff μ₁ μ₂).mpr ⟨hst₁, hst₂⟩⟩

end DisjointSum

/-! ## Section 2: SAT-UNSAT Reduction for Incomplete-List `WeakConverges` (`k ≥ 2`) -/

section DPHardness

open Roommates.Convergence.WeakProfileEachStart
open Roommates.Convergence.WeakProfileCoNP

/-- Vertex set of the SAT-UNSAT disjoint-sum reduction for `WeakConverges`:
`CleanV φ k` (from `Convergence.WeakProfileEachStart`) disjoint union
`CoNPV (normFormula ψ) k` (from `Convergence.WeakProfileCoNP`). -/
abbrev DPV (φ ψ : Formula) (k : ℕ) : Type :=
  CleanV φ k ⊕ CoNPV (normFormula ψ) k

instance instDecidableEqDPV (φ ψ : Formula) (k : ℕ) : DecidableEq (DPV φ ψ k) :=
  @instDecidableEqSum (CleanV φ k) (CoNPV (normFormula ψ) k)
    (inferInstanceAs (DecidableEq (Fin 4 ⊕ V φ k)))
    (inferInstanceAs (DecidableEq (CoNPV (normFormula ψ) k)))

/-- Acceptability graph of the SAT-UNSAT disjoint-sum reduction (`k ≥ 1`). -/
abbrev dpGraph (φ ψ : Formula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (DPV φ ψ k) :=
  sumGraph (cleanGraphInc φ hk) (conpNormGraph ψ hk)

/-- Strict preference profile of the SAT-UNSAT disjoint-sum reduction (`k ≥ 1`). -/
abbrev dpProfile (φ ψ : Formula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (dpGraph φ ψ hk) :=
  sumProfile (cleanProfileInc φ hk) (conpNormProfile ψ hk)

/-- Linear size upper bound on `DPV φ ψ k` for every pair `(φ, ψ)` and `k ≥ 1`. -/
theorem card_DPV_le (φ ψ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DPV φ ψ k) ≤
      4 * φ.numVars + 12 * φ.clauses.length +
      3 * ψ.numVars + 8 * ψ.clauses.length + 8 * k + 18 := by
  rw [Fintype.card_sum, card_CleanV_eq φ k hk]
  have h2 := card_CoNPV_norm_le ψ hk
  omega

/-- **SAT-UNSAT equivalence for incomplete-list `WeakConverges` (`k ≥ 2`)**:
the single strict profile `(dpGraph φ ψ _, dpProfile φ ψ _)` satisfies `WeakConverges` if and only
if `φ` is satisfiable and `ψ` is unsatisfiable. Combined with external complexity facts (SAT-UNSAT
is DP-complete; polynomial-time computability for each fixed or unary `k ≥ 2`), deciding
`WeakConverges` on incomplete lists is DP-hard for each fixed `k ≥ 2`. -/
theorem weakConverges_dp_iff (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (dpGraph φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (dpProfile φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  rw [weakConverges_sum_iff, weakConverges_cleanInc_iff φ hk, weakConverges_conp_iff ψ hk]

/-- Specialization of `weakConverges_dp_iff` at `k = 2`. -/
theorem weakConverges_dp_2_iff (φ ψ : Formula) :
    WeakConverges (dpGraph φ ψ (by decide : 1 ≤ 2))
      (dpProfile φ ψ (by decide : 1 ≤ 2)).rank 2 ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable :=
  weakConverges_dp_iff φ ψ (le_refl 2)

/-- Empty-start weak `k`-convergence on `(dpGraph φ ψ _, dpProfile φ ψ _)` depends only on
`φ.Satisfiable`, whereas all-start `WeakConverges` tests `φ.Satisfiable ∧ ¬ ψ.Satisfiable`. -/
theorem weakConvergesFromEmpty_dp_iff (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (dpGraph φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (dpProfile φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  rw [weakConvergesFromEmpty_sum_iff, (cleanInc_all_equiv φ hk).2.1,
    iff_true_intro (weakConvergesFromEmpty_conp ψ hk1), and_true]

/-- Summary existential theorem: for every `k ≥ 2` and pair of 3-CNF formulas `(φ, ψ)`, there is
a finite strict incomplete-list profile on at most
`4n₁ + 12m₁ + 3n₂ + 8m₂ + 8k + 18` vertices that satisfies `WeakConverges` if and only if
`φ.Satisfiable ∧ ¬ ψ.Satisfiable`. -/
theorem exists_profile_weakConverges_iff_sat_and_not_sat (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G),
      Fintype.card V ≤ 4 * φ.numVars + 12 * φ.clauses.length +
        3 * ψ.numVars + 8 * ψ.clauses.length + 8 * k + 18 ∧
      (WeakConverges G p.rank k ↔ φ.Satisfiable ∧ ¬ ψ.Satisfiable) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  exact ⟨DPV φ ψ k, inferInstance, inferInstance,
    dpGraph φ ψ hk1, inferInstance, dpProfile φ ψ hk1,
    card_DPV_le φ ψ hk1, weakConverges_dp_iff φ ψ hk⟩

end DPHardness

end Roommates.Convergence.WeakProfileSum
