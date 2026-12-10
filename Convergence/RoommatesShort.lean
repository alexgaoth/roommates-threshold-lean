import Convergence.RoommatesAnyCore
import Convergence.RoommatesAnyConv
import Convergence.RoommatesAnyEx
import Convergence.FragmentGenConv
import Convergence.BipartiteK1Target

/-!
# Short forms of the guarded and strict fragment conditions for universal `1`-blocking reachability

## What is known
- E. Diamantoudi, E. Miyagawa and L. Xue, "Random Paths to Stability in the Roommate Problem"
  (working paper, revised April 2003): some stable matching is reached from every matching
  (Theorem 1); and, at the end of Section 2, the remark that not every stable matching
  need be reached, with a 3-man 3-woman incomplete marriage example whose matching has a unique
  blocking pair leading to one of two stable matchings (a witness of both `HasUniqueBlockingPred`
  and `HasStrictBlockedSubmatching`).
- K. Rudov, "Fragile Stable Matchings" (arXiv:2403.12183, March 2024): for balanced complete
  two-sided markets, Theorem 1 gives equivalence between universal reachability, reachability from
  every almost stable matching (one blocking pair away from a stable matching), and absence of
  non-trivial fragments.
- Public equivalences of this library restated here:
  `Convergence.RoommatesAnyConv.all_stable_reached_iff_not_hasRoommatesFragment`,
  `Convergence.FragmentGenConv.all_stable_reached_iff_not_hasGeneralizedFragment`,
  `Convergence.FragmentGenConv.stable_matched_iff`,
  `Convergence.RoommatesAnyCore.hasNontrivialStrictRoommatesFragment_iff_bipartite`, and
  `Convergence.BipartiteK1Target.kReachable_iff_dReach_of_submatching_kStable`.

## What is in Lean
- `HasUniqueBlockingPred`: two distinct `1`-stable matchings exist, and some acceptable matching
  has a unique `1`-blocking pair (as an unordered pair) whose `blockingMove` is `1`-stable.
- `hasNontrivialGuardedRoommatesFragment_iff`: on each finite undirected graph,
  `HasNontrivialGuardedRoommatesFragment G p ↔ HasUniqueBlockingPred G p`.
- `all_stable_reached_iff_short` and `all_stable_reached_iff_short_bipartite`: universal
  `1`-blocking reachability written with `¬ HasUniqueBlockingPred G p`, on each finite graph and
  on each 2-colored graph.
- Reduced-field forms: `IsGuardedRoommatesFragmentSmall.guards_ne`,
  `hasNontrivialGuardedRoommatesFragment_iff_small` (omitting `guards_ne` and `other_matched`),
  `hasNontrivialStrictRoommatesFragment_iff_noNonempty` (omitting `nonempty`), and
  `hasNontrivialStrictRoommatesFragment_iff_small` (omitting `nonempty` and `μ.val x ≠ x`).
- Alternative forms of the strict part: `HasStrictBlockedSubmatching` (one-step, without
  `KReachable`), `HasFrozenProperSubmatching` and `HasUnreachableFromProperSubmatching` (both
  using `KReachable`), their equivalences with `HasNontrivialStrictRoommatesFragment`, and the
  combined equivalences `all_stable_reached_iff_one_step` (without `KReachable` on the right) and
  `all_stable_reached_iff_submatching_and_no_unique_pred` (using `KReachable` on the right).
- Concrete examples on `ex6NegProfile`, `ex7NegProfile`, and `ex7PosProfile` from
  `Convergence.RoommatesAnyEx`.

## What is not in Lean
- A computed test, decision procedure, or running-time bound for `HasUniqueBlockingPred` or
  `HasStrictBlockedSubmatching`.
- Best blocking pairs (best-blocking-pair dynamics).
- Ties in preference lists and thresholds `k ≥ 2`.

## Limits
- Finite undirected graphs (`SimpleGraph α`) with strict preference lists (`GraphProfile G`, no
  ties) and ordinary `1`-stability (`IsKStable G p.rank 1`).
- With zero or one `1`-stable matching, `HasUniqueBlockingPred` and the strict-fragment
  predicates are false and both sides of the reachability equivalences agree.
-/

namespace Roommates.Convergence.RoommatesShort

open Roommates Roommates.Convergence Roommates.Convergence.RoommatesAny

section ShortDefs

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Short form of the guarded roommates fragment condition: there exist two distinct `1`-stable
matchings, and an acceptable matching `M₀` admitting a unique `1`-blocking pair (as an unordered
pair `{a, b}`, both orientations permitted) whose `blockingMove` is `1`-stable. -/
def HasUniqueBlockingPred (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) : Prop :=
  (∃ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ₂ ∧ μ₁ ≠ μ₂) ∧
  ∃ (M₀ : Matching α) (a b : α) (hb : IsKBlockingPair G p.rank 1 M₀ a b),
    IsAcceptable G M₀ ∧
    (∀ i j : α, IsKBlockingPair G p.rank 1 M₀ i j → (i = a ∧ j = b) ∨ (i = b ∧ j = a)) ∧
    IsKStable G p.rank 1 (blockingMove M₀ (G.ne_of_adj hb.1) hb.2.1)

/-- Guarded co-singleton roommates fragment without `guards_ne` (implied by the remaining fields)
and without `other_matched` (implied inside `HasNontrivialGuardedRoommatesFragment`). -/
structure IsGuardedRoommatesFragmentSmall (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (μ : Matching α) (a b uA uB : α) : Prop where
  stable : IsKStable G p.rank 1 μ
  ne_pair : a ≠ b
  matched : μ.val a = b
  uA_guard : uA = a ∨ (μ.val uA = uA ∧ G.Adj a uA)
  uB_guard : uB = b ∨ (μ.val uB = uB ∧ G.Adj b uB)
  a_guarded : ∀ x : α, μ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x a →
    p.rank x a < p.rank x (μ.val x) → uA ≠ a ∧ p.rank a uA < p.rank a x
  b_guarded : ∀ x : α, μ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x b →
    p.rank x b < p.rank x (μ.val x) → uB ≠ b ∧ p.rank b uB < p.rank b x
  uA_tri : uA ≠ a → G.Adj uA b → p.rank uA b < p.rank uA a →
    uB ≠ b ∧ p.rank b uB < p.rank b uA
  uB_tri : uB ≠ b → G.Adj uB a → p.rank uB a < p.rank uB b →
    uA ≠ a ∧ p.rank a uA < p.rank a uB

/-- Non-trivial guarded roommates fragment using `IsGuardedRoommatesFragmentSmall`. -/
def HasNontrivialGuardedRoommatesFragmentSmall (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ μ μ₂ : Matching α, ∃ a b uA uB : α,
    IsGuardedRoommatesFragmentSmall G p μ a b uA uB ∧
    IsKStable G p.rank 1 μ₂ ∧
    ∃ x : α, μ.val x ≠ x ∧ x ≠ a ∧ x ≠ b ∧ μ₂.val x ≠ μ.val x

/-- Strict roommates fragment induced by `μ` without `nonempty` (implied inside
`HasNontrivialStrictRoommatesFragment`). -/
structure IsStrictRoommatesFragmentNoNonempty (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) (μ : Matching α) : Prop where
  stable : IsKStable G p.rank 1 μ
  proper_matched : ∃ y : α, μ.val y ≠ y ∧ y ∉ S
  maps_closed : ∀ x ∈ S, μ.val x ≠ x ∧ μ.val x ∈ S
  dom : ∀ x ∈ S, ∀ y : α, G.Adj x y → y ∉ S → p.rank x (μ.val x) < p.rank x y

/-- Non-trivial strict roommates fragment using `IsStrictRoommatesFragmentNoNonempty`. -/
def HasNontrivialStrictRoommatesFragmentNoNonempty (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ S : Finset α, (∃ μ : Matching α, IsStrictRoommatesFragmentNoNonempty G p S μ) ∧
    ¬ IsTrivialRoommatesFragment G p S

/-- Strict roommates fragment induced by `μ` without `nonempty` and without `μ.val x ≠ x` inside
`maps_closed` (both are recovered inside `HasNontrivialStrictRoommatesFragment`). -/
structure IsStrictRoommatesFragmentSmall (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) (μ : Matching α) : Prop where
  stable : IsKStable G p.rank 1 μ
  proper_matched : ∃ y : α, μ.val y ≠ y ∧ y ∉ S
  maps_closed : ∀ x ∈ S, μ.val x ∈ S
  dom : ∀ x ∈ S, ∀ y : α, G.Adj x y → y ∉ S → p.rank x (μ.val x) < p.rank x y

/-- Non-trivial strict roommates fragment using `IsStrictRoommatesFragmentSmall`. -/
def HasNontrivialStrictRoommatesFragmentSmall (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ S : Finset α, (∃ μ : Matching α, IsStrictRoommatesFragmentSmall G p S μ) ∧
    ¬ IsTrivialRoommatesFragment G p S

/-- One-step short form of `HasNontrivialStrictRoommatesFragment`: a proper submatching `M₀` of
a `1`-stable matching `μ` whose `1`-blocking pairs involve only `M₀`-single agents, with another
`1`-stable matching `μ₂` disagreeing on an `M₀`-matched agent. -/
def HasStrictBlockedSubmatching (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ μ μ₂ M₀ : Matching α,
    IsKStable G p.rank 1 μ ∧ IsKStable G p.rank 1 μ₂ ∧
    BipartiteK1Target.IsSubmatching M₀ μ ∧ M₀ ≠ μ ∧
    (∀ i j : α, IsKBlockingPair G p.rank 1 M₀ i j → M₀.val i = i ∧ M₀.val j = j) ∧
    ∃ x : α, M₀.val x ≠ x ∧ μ₂.val x ≠ M₀.val x

/-- Frozen-partner dynamical form (using `KReachable`) of `HasNontrivialStrictRoommatesFragment`:
a proper submatching `M₀` of a `1`-stable matching `μ` from which no `1`-blocking sequence changes
the partner of an agent on which `μ` and another `1`-stable matching `μ₂` differ. -/
def HasFrozenProperSubmatching (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ μ μ₂ M₀ : Matching α,
    IsKStable G p.rank 1 μ ∧ IsKStable G p.rank 1 μ₂ ∧
    BipartiteK1Target.IsSubmatching M₀ μ ∧ M₀ ≠ μ ∧
    ∃ x : α, μ₂.val x ≠ μ.val x ∧
      ∀ M' : Matching α, KReachable G p.rank 1 M₀ M' → M'.val x = M₀.val x

/-- Proper-submatching reachability form (using `KReachable`) of
`HasNontrivialStrictRoommatesFragment`: a proper submatching of a `1`-stable matching that cannot
reach another `1`-stable matching. -/
def HasUnreachableFromProperSubmatching (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ μ μ₂ M₀ : Matching α,
    IsKStable G p.rank 1 μ ∧ IsKStable G p.rank 1 μ₂ ∧
    BipartiteK1Target.IsSubmatching M₀ μ ∧ M₀ ≠ μ ∧
    ¬ KReachable G p.rank 1 M₀ μ₂

end ShortDefs

section UniqueBlockingHelpers

variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem exists_diff_outside_pair
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ μ₂ : Matching α} (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂)
    (hne : μ₁ ≠ μ₂) {a b : α} (hab : a ≠ b) (hμa : μ₁.val a = b) :
    ∃ x : α, μ₁.val x ≠ x ∧ x ≠ a ∧ x ≠ b ∧ μ₂.val x ≠ μ₁.val x := by
  have hex : ∃ y : α, μ₂.val y ≠ μ₁.val y := by
    by_contra hall; push_neg at hall
    exact hne (Subtype.ext (Equiv.ext (fun y => (hall y).symm)))
  obtain ⟨y, hy⟩ := hex
  have hmy : μ₁.val y ≠ y := by
    intro hfix
    have h2fix : μ₂.val y = y := by
      by_contra h; exact ((FragmentGenConv.stable_matched_iff h1 h2 y).mpr h) hfix
    exact hy (h2fix.trans hfix.symm)
  by_cases hya : y = a
  · subst hya
    set z := μ₂.val y
    have hzm2 : μ₂.val y ≠ y := (FragmentGenConv.stable_matched_iff h1 h2 y).mp hmy
    have hza : z ≠ y := hzm2
    have hzb : z ≠ b := by rw [← hμa]; exact hy
    have hmz2 : μ₂.val z ≠ z := by rw [μ₂.2 y]; exact hza.symm
    have hmz1 : μ₁.val z ≠ z := (FragmentGenConv.stable_matched_iff h1 h2 z).mpr hmz2
    have hdiffz : μ₂.val z ≠ μ₁.val z := by
      intro heq; rw [μ₂.2 y] at heq
      have := congrArg μ₁.val heq; rw [μ₁.2 z, hμa] at this; exact hzb this.symm
    exact ⟨z, hmz1, hza, hzb, hdiffz⟩
  by_cases hyb : y = b
  · subst hyb
    have hμb : μ₁.val y = a := by rw [← hμa, μ₁.2 a]
    set z := μ₂.val y
    have hzm2 : μ₂.val y ≠ y := (FragmentGenConv.stable_matched_iff h1 h2 y).mp hmy
    have hzb : z ≠ y := hzm2
    have hza : z ≠ a := by rw [← hμb]; exact hy
    have hmz2 : μ₂.val z ≠ z := by rw [μ₂.2 y]; exact hzb.symm
    have hmz1 : μ₁.val z ≠ z := (FragmentGenConv.stable_matched_iff h1 h2 z).mpr hmz2
    have hdiffz : μ₂.val z ≠ μ₁.val z := by
      intro heq; rw [μ₂.2 y] at heq
      have := congrArg μ₁.val heq; rw [μ₁.2 z, hμb] at this; exact hza this.symm
    exact ⟨z, hmz1, hza, hzb, hdiffz⟩
  · exact ⟨y, hmy, hya, hyb, hy⟩

private theorem hasNontrivialGuarded_of_hasUniqueBlockingPred
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    (hU : HasUniqueBlockingPred G p) :
    HasNontrivialGuardedRoommatesFragment G p := by
  rcases hU with ⟨⟨μ₁, μ₂, h1, h2, h12⟩, M₀, a, b, hb, hacc, huniq, hstab⟩
  set hab : a ≠ b := G.ne_of_adj hb.1
  set μ : Matching α := blockingMove M₀ hab hb.2.1
  have hμa : μ.val a = b := blockingMove_apply_left M₀ hab hb.2.1
  have hM0b_ne_a : M₀.val b ≠ a := fun h => hb.2.1 (by rw [← h, M₀.2 b])
  obtain ⟨μ', hstab', hne'⟩ : ∃ μ' : Matching α, IsKStable G p.rank 1 μ' ∧ μ ≠ μ' := by
    by_cases h : μ = μ₁
    · exact ⟨μ₂, h2, by rw [h]; exact h12⟩
    · exact ⟨μ₁, h1, h⟩
  obtain ⟨x₀, hmx₀, hx₀a, hx₀b, hdiff₀⟩ := exists_diff_outside_pair hstab hstab' hne' hab hμa
  set uA := M₀.val a
  set uB := M₀.val b
  have huA_guard : uA = a ∨ (μ.val uA = uA ∧ G.Adj a uA) := by
    by_cases h : uA = a
    · exact Or.inl h
    · refine Or.inr ⟨?_, (hacc a).resolve_left (fun heq => h heq)⟩
      change blockingMoveFun M₀ a b uA = uA
      simp [blockingMoveFun, h, hb.2.1, uA]
  have huB_guard : uB = b ∨ (μ.val uB = uB ∧ G.Adj b uB) := by
    by_cases h : uB = b
    · exact Or.inl h
    · refine Or.inr ⟨?_, (hacc b).resolve_left (fun heq => h heq)⟩
      change blockingMoveFun M₀ a b uB = uB
      simp [blockingMoveFun, h, hM0b_ne_a, uB]
  have hguard_side : ∀ {a' b' : α} (hab' : a' ≠ b') (huniq' : ∀ i j, IsKBlockingPair G p.rank 1 M₀ i j → (i = a' ∧ j = b') ∨ (i = b' ∧ j = a')),
      (∀ x : α, μ.val x ≠ x → x ≠ a' → x ≠ b' → M₀.val x = μ.val x) →
      (M₀.val a' = a' ∨ G.Adj a' (M₀.val a')) →
      ∀ x : α, μ.val x ≠ x → x ≠ a' → x ≠ b' → G.Adj x a' →
        p.rank x a' < p.rank x (μ.val x) →
        M₀.val a' ≠ a' ∧ p.rank a' (M₀.val a') < p.rank a' x := by
    intro a' b' hab' huniq' hM0x hacc_a' x hmx hxa hxb hadj hlt
    have hmx_eq : M₀.val x = μ.val x := hM0x x hmx hxa hxb
    have hM0x_ne : M₀.val x ≠ a' := by
      intro h; rw [← hmx_eq, h] at hlt; exact lt_irrefl _ hlt
    have hnot : ¬ IsKBlockingPair G p.rank 1 M₀ x a' := fun hbp => by
      rcases huniq' x a' hbp with ⟨rfl, h⟩ | ⟨rfl, _⟩
      · exact hab' h
      · exact hxb rfl
    have hle : p.rank a' (M₀.val a') ≤ p.rank a' x := by
      by_contra hgt; push_neg at hgt
      exact hnot ⟨hadj, hM0x_ne, by rw [hmx_eq]; omega, by omega⟩
    have hne_a' : M₀.val a' ≠ a' := by
      intro heq; rw [heq] at hle; have := p.rank_lt_self hadj.symm; omega
    have hadj_u : G.Adj a' (M₀.val a') := hacc_a'.resolve_left hne_a'
    have hne_xu : M₀.val a' ≠ x := fun h => hM0x_ne (by rw [← h, M₀.2 a'])
    have hne_rk : p.rank a' (M₀.val a') ≠ p.rank a' x :=
      fun h => hne_xu (p.rank_inj a' (M₀.val a') x hadj_u hadj.symm h)
    exact ⟨hne_a', by omega⟩
  have hM0_other : ∀ x : α, μ.val x ≠ x → x ≠ a → x ≠ b → M₀.val x = μ.val x := by
    intro x hmx hxa hxb
    have hxuA : x ≠ uA := by
      rcases huA_guard with h | ⟨hfix, _⟩
      · rw [h]; exact hxa
      · intro h; exact hmx (h ▸ hfix)
    have hxuB : x ≠ uB := by
      rcases huB_guard with h | ⟨hfix, _⟩
      · rw [h]; exact hxb
      · intro h; exact hmx (h ▸ hfix)
    exact (blockingMove_apply_other M₀ hab hb.2.1 hxa hxb hxuA hxuB).symm
  have hguards_ne : uA ≠ a → uB ≠ b → uA ≠ uB := fun _ _ heq =>
    hab (by have h1' := M₀.2 a; have h2' := M₀.2 b; change M₀.val uA = a at h1'; change M₀.val uB = b at h2'; rw [heq] at h1'; exact h1'.symm.trans h2')
  have htri_side : ∀ {a' b' : α} (hab' : a' ≠ b') (hM0a'_ne_b' : M₀.val a' ≠ b')
      (huniq' : ∀ i j, IsKBlockingPair G p.rank 1 M₀ i j → (i = a' ∧ j = b') ∨ (i = b' ∧ j = a'))
      (hacc_b' : M₀.val b' = b' ∨ G.Adj b' (M₀.val b')),
      M₀.val a' ≠ a' → G.Adj (M₀.val a') b' → p.rank (M₀.val a') b' < p.rank (M₀.val a') a' →
        M₀.val b' ≠ b' ∧ p.rank b' (M₀.val b') < p.rank b' (M₀.val a') := by
    intro a' b' hab' hM0a'_ne_b' huniq' hacc_b' huA' hadj hlt
    have hM0_u : M₀.val (M₀.val a') = a' := M₀.2 a'
    have hnot : ¬ IsKBlockingPair G p.rank 1 M₀ (M₀.val a') b' := fun hbp => by
      rcases huniq' (M₀.val a') b' hbp with ⟨h1', _⟩ | ⟨h1', h2'⟩
      · exact huA' h1'
      · exact hM0a'_ne_b' h1'
    have hle : p.rank b' (M₀.val b') ≤ p.rank b' (M₀.val a') := by
      by_contra hgt; push_neg at hgt
      exact hnot ⟨hadj, by rw [hM0_u]; exact hab', by rw [hM0_u]; omega, by omega⟩
    have hne_b' : M₀.val b' ≠ b' := by
      intro heq; rw [heq] at hle; have := p.rank_lt_self hadj.symm; omega
    have hadj_uB : G.Adj b' (M₀.val b') := hacc_b'.resolve_left hne_b'
    have hne_u : M₀.val b' ≠ M₀.val a' := fun heq => by
      have h1' := M₀.2 a'; have h2' := M₀.2 b'; rw [heq] at h2'; exact hab' (h1'.symm.trans h2')
    have hne_rk : p.rank b' (M₀.val b') ≠ p.rank b' (M₀.val a') :=
      fun h => hne_u (p.rank_inj b' (M₀.val b') (M₀.val a') hadj_uB hadj.symm h)
    exact ⟨hne_b', by omega⟩
  have huniq_symm : ∀ i j, IsKBlockingPair G p.rank 1 M₀ i j → (i = b ∧ j = a) ∨ (i = a ∧ j = b) :=
    fun i j h => (huniq i j h).symm
  refine ⟨μ, μ', a, b, uA, uB, ?_, hstab', x₀, hmx₀, hx₀a, hx₀b, hdiff₀⟩
  exact ⟨hstab, hab, hμa, ⟨x₀, hmx₀, hx₀a, hx₀b⟩, huA_guard, huB_guard, hguards_ne,
    hguard_side hab huniq hM0_other (hacc a),
    fun x hmx hxa hxb => hguard_side hab.symm huniq_symm (fun z hmz hzb hza => hM0_other z hmz hza hzb) (hacc b) x hmx hxb hxa,
    htri_side hab hb.2.1 huniq (hacc b),
    htri_side hab.symm hM0b_ne_a huniq_symm (hacc a)⟩

omit [DecidableEq α] in
private theorem exists_min_guarded {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    ∃ uA' uB' : α, IsGuardedRoommatesFragment G p μ a b uA' uB' ∧
      ∀ vA vB : α, IsGuardedRoommatesFragment G p μ a b vA vB →
        p.rank a uA' + p.rank b uB' ≤ p.rank a vA + p.rank b vB := by
  classical
  let T := (Finset.univ : Finset (α × α)).filter
    (fun q => IsGuardedRoommatesFragment G p μ a b q.1 q.2)
  have hne : T.Nonempty := ⟨(uA, uB), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩⟩
  obtain ⟨⟨uA', uB'⟩, hmem, hmin⟩ :=
    Finset.exists_min_image T (fun q => p.rank a q.1 + p.rank b q.2) hne
  exact ⟨uA', uB', (Finset.mem_filter.mp hmem).2,
    fun vA vB hV => hmin (vA, vB) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩)⟩

omit [DecidableEq α] in
private theorem guarded_uA_ne_b {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) : uA ≠ b := by
  rcases hG.uA_guard with rfl | ⟨hfix, _⟩
  · exact hG.ne_pair
  · intro heq; rw [heq] at hfix; have hba : μ.val b = a := by rw [← hG.matched, μ.2 a]
    exact hG.ne_pair (hba.symm.trans hfix)

private def guardedMatchFun (μ : Matching α) (a b uA uB x : α) : α :=
  if x = a then uA else if x = b then uB else if x = uA then a else if x = uB then b else μ.val x

private theorem guardedMatchFun_involutive {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    Function.Involutive (guardedMatchFun μ a b uA uB) := by
  have hab := hG.ne_pair
  have huAb := guarded_uA_ne_b hG
  have huBa := guarded_uA_ne_b hG.symm
  have huAB : uA ≠ uB := by
    by_cases h1 : uA = a
    · subst h1; exact huBa.symm
    · by_cases h2 : uB = b
      · subst h2; exact huAb
      · exact hG.guards_ne h1 h2
  intro x; unfold guardedMatchFun
  by_cases hxa : x = a
  · subst x; by_cases huAa : uA = a <;> simp [huAa, huAb]
  by_cases hxb : x = b
  · subst x; by_cases huBb : uB = b <;> simp [hab.symm, huBb, huBa, huAB.symm]
  by_cases hxuA : x = uA
  · subst hxuA; simp [hxa, hxb]
  by_cases hxuB : x = uB
  · subst hxuB; simp [hxa, hxb, hxuA, hab.symm]
  have hmx_a : μ.val x ≠ a := fun h => hxb (by rw [← hG.matched, ← h, μ.2 x])
  have hmx_b : μ.val x ≠ b := fun h => hxa (by
    have h1 := μ.2 x; rw [h] at h1; have hba : μ.val b = a := by rw [← hG.matched, μ.2 a]
    exact h1.symm.trans hba)
  have hmx_uA : μ.val x ≠ uA := by
    rcases hG.uA_guard with rfl | ⟨hfix, _⟩
    · exact hmx_a
    · intro h; exact hxuA (by rw [← μ.2 x, h, hfix])
  have hmx_uB : μ.val x ≠ uB := by
    rcases hG.uB_guard with rfl | ⟨hfix, _⟩
    · exact hmx_b
    · intro h; exact hxuB (by rw [← μ.2 x, h, hfix])
  simp [hxa, hxb, hxuA, hxuB, hmx_a, hmx_b, hmx_uA, hmx_uB, μ.2 x]

private def guardedMatch {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) : Matching α :=
  ⟨(guardedMatchFun_involutive hG).toPerm _, guardedMatchFun_involutive hG⟩

private theorem guardedMatch_isAcceptable {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    IsAcceptable G (guardedMatch hG) := by
  intro x; change guardedMatchFun μ a b uA uB x = x ∨ G.Adj x (guardedMatchFun μ a b uA uB x)
  unfold guardedMatchFun
  by_cases hxa : x = a
  · subst hxa; simp only [ite_true]; rcases hG.uA_guard with rfl | ⟨_, h⟩; exact Or.inl rfl; exact Or.inr h
  by_cases hxb : x = b
  · subst hxb; simp only [hxa, ite_false, ite_true]; rcases hG.uB_guard with rfl | ⟨_, h⟩; exact Or.inl rfl; exact Or.inr h
  by_cases hxuA : x = uA
  · subst hxuA; simp only [hxa, hxb, ite_false, ite_true]; rcases hG.uA_guard with h | ⟨_, h⟩; exact absurd h hxa; exact Or.inr h.symm
  by_cases hxuB : x = uB
  · subst hxuB; simp only [hxa, hxb, hxuA, ite_false, ite_true]; rcases hG.uB_guard with h | ⟨_, h⟩; exact absurd h hxb; exact Or.inr h.symm
  simp only [hxa, hxb, hxuA, hxuB, ite_false]; exact hG.stable.1 x

private theorem guardedMatch_apply_a {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    (guardedMatch hG).val a = uA := by
  change guardedMatchFun μ a b uA uB a = uA; simp [guardedMatchFun]

private theorem guardedMatch_apply_b {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    (guardedMatch hG).val b = uB := by
  change guardedMatchFun μ a b uA uB b = uB; simp [guardedMatchFun, hG.ne_pair.symm]

private theorem guardedMatch_symm_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    guardedMatch hG.symm = guardedMatch hG := by
  have hab := hG.ne_pair
  have huAb := guarded_uA_ne_b hG
  have huBa := guarded_uA_ne_b hG.symm
  have huAB : uA ≠ uB := by
    by_cases h1 : uA = a
    · subst h1; exact huBa.symm
    · by_cases h2 : uB = b
      · subst h2; exact huAb
      · exact hG.guards_ne h1 h2
  apply Subtype.ext; apply Equiv.ext; intro x
  change guardedMatchFun μ b a uB uA x = guardedMatchFun μ a b uA uB x
  unfold guardedMatchFun
  by_cases hxa : x = a
  · subst hxa; simp [hab]
  by_cases hxb : x = b
  · subst hxb; simp [hab.symm]
  by_cases hxuA : x = uA
  · subst hxuA; simp [hxa, hxb, huAB]
  by_cases hxuB : x = uB
  · subst hxuB; simp [hxa, hxb, hxuA]
  simp [hxa, hxb, hxuA, hxuB]

private theorem guardedMatch_rank_le_of_ne {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB z : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) (hza : z ≠ a) (hzb : z ≠ b) :
    p.rank z ((guardedMatch hG).val z) ≤ p.rank z (μ.val z) := by
  change p.rank z (guardedMatchFun μ a b uA uB z) ≤ p.rank z (μ.val z)
  unfold guardedMatchFun
  by_cases hzuA : z = uA
  · subst hzuA
    obtain ⟨hfix, hadj⟩ := hG.uA_guard.resolve_left hza
    simp only [hza, hzb, ite_false, ite_true, hfix]
    exact le_of_lt (p.rank_lt_self hadj.symm)
  by_cases hzuB : z = uB
  · subst hzuB
    obtain ⟨hfix, hadj⟩ := hG.uB_guard.resolve_left hzb
    simp only [hza, hzb, hzuA, ite_false, ite_true, hfix]
    exact le_of_lt (p.rank_lt_self hadj.symm)
  simp [hza, hzb, hzuA, hzuB]

private theorem guardedMatch_blocking_ab {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    IsKBlockingPair G p.rank 1 (guardedMatch hG) a b := by
  have hadj_ab : G.Adj a b := by
    have := (hG.stable.1 a).resolve_left (by rw [hG.matched]; exact hG.ne_pair.symm)
    rwa [hG.matched] at this
  have hμb : μ.val b = a := by rw [← hG.matched, μ.2 a]
  refine ⟨hadj_ab, ?_, ?_, ?_⟩
  · rw [guardedMatch_apply_a hG]; exact guarded_uA_ne_b hG
  · rw [guardedMatch_apply_a hG]
    rcases hG.uA_guard with rfl | ⟨hfix, hadj_u⟩
    · have := p.rank_lt_self hadj_ab; omega
    · by_contra hge; push_neg at hge
      have hne_rk : p.rank a uA ≠ p.rank a b :=
        fun h => guarded_uA_ne_b hG (p.rank_inj a uA b hadj_u hadj_ab h)
      exact hG.stable.2 a uA ⟨hadj_u, by rw [hG.matched]; exact (guarded_uA_ne_b hG).symm,
        by rw [hG.matched]; omega, by rw [hfix]; have := p.rank_lt_self hadj_u.symm; omega⟩
  · rw [guardedMatch_apply_b hG]
    rcases hG.uB_guard with rfl | ⟨hfix, hadj_u⟩
    · have := p.rank_lt_self hadj_ab.symm; omega
    · by_contra hge; push_neg at hge
      have hne_rk : p.rank b uB ≠ p.rank b a :=
        fun h => guarded_uA_ne_b hG.symm (p.rank_inj b uB a hadj_u hadj_ab.symm h)
      exact hG.stable.2 b uB ⟨hadj_u, by rw [hμb]; exact (guarded_uA_ne_b hG.symm).symm,
        by rw [hμb]; omega, by rw [hfix]; have := p.rank_lt_self hadj_u.symm; omega⟩

private theorem blockingMove_guardedMatch_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB)
    (hb : IsKBlockingPair G p.rank 1 (guardedMatch hG) a b) :
    blockingMove (guardedMatch hG) (G.ne_of_adj hb.1) hb.2.1 = μ := by
  apply Subtype.ext; apply Equiv.ext; intro x
  change blockingMoveFun (guardedMatch hG) a b x = μ.val x
  unfold blockingMoveFun
  rw [guardedMatch_apply_a hG, guardedMatch_apply_b hG]
  by_cases hxa : x = a
  · subst hxa; simp [hG.matched]
  by_cases hxb : x = b
  · subst hxb; simp [← hG.matched, μ.2 a]
  by_cases hxuA : x = uA
  · subst hxuA; simp only [hxa, hxb, ite_false, true_or, ite_true]
    exact (hG.uA_guard.resolve_left hxa).1.symm
  by_cases hxuB : x = uB
  · subst hxuB; simp only [hxa, hxb, ite_false, or_true, ite_true]
    exact (hG.uB_guard.resolve_left hxb).1.symm
  simp only [hxa, hxb, hxuA, hxuB, or_self, ite_false]
  change guardedMatchFun μ a b uA uB x = μ.val x
  simp [guardedMatchFun, hxa, hxb, hxuA, hxuB]

private theorem guardedMatch_not_blocking_at_a {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB)
    (hmin : ∀ vA vB : α, IsGuardedRoommatesFragment G p μ a b vA vB →
      p.rank a uA + p.rank b uB ≤ p.rank a vA + p.rank b vB)
    {v : α} (hvb : v ≠ b) (hbp : IsKBlockingPair G p.rank 1 (guardedMatch hG) a v) : False := by
  have hadj : G.Adj a v := hbp.1
  have hva : v ≠ a := (G.ne_of_adj hadj).symm
  have hvuA : v ≠ uA := by
    have h := hbp.2.1; rw [guardedMatch_apply_a hG] at h; exact h.symm
  have hlt_a : p.rank a v < p.rank a uA := by
    have h := hbp.2.2.1; rw [guardedMatch_apply_a hG] at h; omega
  have hlt_v : p.rank v a < p.rank v ((guardedMatch hG).val v) := by
    have h := hbp.2.2.2; omega
  by_cases hvuB : v = uB
  · subst hvuB
    have hMv : (guardedMatch hG).val v = b := by
      change guardedMatchFun μ a b uA v v = b; simp [guardedMatchFun, hva, hvb, hvuA]
    rw [hMv] at hlt_v
    have := (hG.uB_tri hvb hadj.symm hlt_v).2
    omega
  by_cases hmv : μ.val v = v
  · by_cases hbad : G.Adj v b ∧ p.rank v b < p.rank v a ∧ ¬ (uB ≠ b ∧ p.rank b uB < p.rank b v)
    · rcases hbad with ⟨hadj_vb, hlt_vba, hnotB⟩
      have hbv_lt : p.rank b v < p.rank b uB := by
        rcases hG.uB_guard with rfl | ⟨_, hadj_uB⟩
        · exact p.rank_lt_self hadj_vb.symm
        · have huBb : uB ≠ b := (G.ne_of_adj hadj_uB).symm
          have hne_rk : p.rank b v ≠ p.rank b uB :=
            fun h => hvuB (p.rank_inj b v uB hadj_vb.symm hadj_uB h)
          have : ¬ p.rank b uB < p.rank b v := fun h => hnotB ⟨huBb, h⟩
          omega
      have hnew : IsGuardedRoommatesFragment G p μ a b uA v :=
        ⟨hG.stable, hG.ne_pair, hG.matched, hG.other_matched, hG.uA_guard,
          Or.inr ⟨hmv, hadj_vb.symm⟩, fun _ _ heq => hvuA heq.symm, hG.a_guarded,
          fun x hmx hxa hxb hxadj hxlt => ⟨hvb, by have := (hG.b_guarded x hmx hxa hxb hxadj hxlt).2; omega⟩,
          fun hua h1 h2 => ⟨hvb, by have := (hG.uA_tri hua h1 h2).2; omega⟩,
          fun _ _ hlt_va => by omega⟩
      have := hmin uA v hnew; omega
    · have hnew : IsGuardedRoommatesFragment G p μ a b v uB :=
        ⟨hG.stable, hG.ne_pair, hG.matched, hG.other_matched,
          Or.inr ⟨hmv, hadj⟩, hG.uB_guard, fun _ _ heq => hvuB heq,
          fun x hmx hxa hxb hxadj hxlt => ⟨hva, by have := (hG.a_guarded x hmx hxa hxb hxadj hxlt).2; omega⟩,
          hG.b_guarded,
          fun _ h1 h2 => by by_contra h; exact hbad ⟨h1, h2, h⟩,
          fun hub h1 h2 => ⟨hva, by have := (hG.uB_tri hub h1 h2).2; omega⟩⟩
      have := hmin v uB hnew; omega
  · have hMv : (guardedMatch hG).val v = μ.val v := by
      change guardedMatchFun μ a b uA uB v = μ.val v; simp [guardedMatchFun, hva, hvb, hvuA, hvuB]
    rw [hMv] at hlt_v
    have := (hG.a_guarded v hmv hva hvb hadj.symm hlt_v).2
    omega

omit [DecidableEq α] [Fintype α] in
private theorem isKBlockingPair_symm_local {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} {i j : α} (h : IsKBlockingPair G rank k μ i j) :
    IsKBlockingPair G rank k μ j i :=
  ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, μ.2 j]), h.2.2.2, h.2.2.1⟩

private theorem hasUniqueBlockingPred_of_hasNontrivialGuarded
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    (hGex : HasNontrivialGuardedRoommatesFragment G p) :
    HasUniqueBlockingPred G p := by
  rcases hGex with ⟨μ, μ₂, a, b, uA₀, uB₀, hG₀, hstab₂, x₀, _, _, _, hdiff₀⟩
  have hneμ : μ ≠ μ₂ := fun h => hdiff₀ (by rw [h])
  obtain ⟨uA, uB, hG, hmin⟩ := exists_min_guarded hG₀
  have hmin_symm : ∀ vB vA : α, IsGuardedRoommatesFragment G p μ b a vB vA →
      p.rank b uB + p.rank a uA ≤ p.rank b vB + p.rank a vA := fun vB vA hV => by
    have := hmin vA vB hV.symm; omega
  have hb : IsKBlockingPair G p.rank 1 (guardedMatch hG) a b := guardedMatch_blocking_ab hG
  refine ⟨⟨μ, μ₂, hG.stable, hstab₂, hneμ⟩, guardedMatch hG, a, b, hb, guardedMatch_isAcceptable hG, ?_, ?_⟩
  · intro i j hbp
    by_cases hia : i = a
    · subst i
      by_cases hjb : j = b
      · exact Or.inl ⟨rfl, hjb⟩
      · exact False.elim (guardedMatch_not_blocking_at_a hG hmin hjb hbp)
    by_cases hja : j = a
    · subst j
      by_cases hib : i = b
      · exact Or.inr ⟨hib, rfl⟩
      · exact False.elim (guardedMatch_not_blocking_at_a hG hmin hib (isKBlockingPair_symm_local hbp))
    by_cases hib : i = b
    · subst i
      have hbp' : IsKBlockingPair G p.rank 1 (guardedMatch hG.symm) b j := by
        rwa [guardedMatch_symm_eq hG]
      exact False.elim (guardedMatch_not_blocking_at_a hG.symm hmin_symm hja hbp')
    by_cases hjb : j = b
    · subst j
      have hbp' : IsKBlockingPair G p.rank 1 (guardedMatch hG.symm) b i := by
        rw [guardedMatch_symm_eq hG]; exact isKBlockingPair_symm_local hbp
      exact False.elim (guardedMatch_not_blocking_at_a hG.symm hmin_symm hia hbp')
    · have hi := guardedMatch_rank_le_of_ne hG hia hib
      have hj := guardedMatch_rank_le_of_ne hG hja hjb
      have hbp1 := hbp.2.2.1
      have hbp2 := hbp.2.2.2
      have hμij : μ.val i ≠ j := fun heq => by rw [heq] at hi; omega
      exact False.elim (hG.stable.2 i j ⟨hbp.1, hμij, by omega, by omega⟩)
  · rw [blockingMove_guardedMatch_eq hG hb]; exact hG.stable

private theorem strict_step_preserves_S {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {μ M M' : Matching α}
    (hS : IsStrictRoommatesFragmentInducedBy G p S μ)
    (hag : ∀ x ∈ S, M.val x = μ.val x) (hstep : KBlockingStep G p.rank 1 M M') :
    ∀ x ∈ S, M'.val x = μ.val x := by
  rcases hstep with ⟨_, i, j, hb, rfl⟩
  have hnotS : ∀ u v : α, IsKBlockingPair G p.rank 1 M u v → u ∉ S := by
    intro u v hbp huS
    by_cases hvS : v ∈ S
    · exact hS.stable.2 u v ⟨hbp.1, by rw [← hag u huS]; exact hbp.2.1,
        by rw [← hag u huS]; exact hbp.2.2.1, by rw [← hag v hvS]; exact hbp.2.2.2⟩
    · have hdom := hS.dom u huS v hbp.1 hvS
      have h1 := hbp.2.2.1; rw [hag u huS] at h1; omega
  have hiS : i ∉ S := hnotS i j hb
  have hjS : j ∉ S := hnotS j i (isKBlockingPair_symm_local hb)
  have hMiS : M.val i ∉ S := fun h =>
    hiS (by have := (hS.maps_closed _ h).2; rw [← hag _ h, M.2 i] at this; exact this)
  have hMjS : M.val j ∉ S := fun h =>
    hjS (by have := (hS.maps_closed _ h).2; rw [← hag _ h, M.2 j] at this; exact this)
  intro x hxS
  rw [blockingMove_apply_other M (G.ne_of_adj hb.1) hb.2.1
    (fun h => hiS (h ▸ hxS)) (fun h => hjS (h ▸ hxS))
    (fun h => hMiS (h ▸ hxS)) (fun h => hMjS (h ▸ hxS)), hag x hxS]

private theorem strict_subMatching_props {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {μ : Matching α}
    (hS : IsStrictRoommatesFragmentInducedBy G p S μ) :
    ∃ M₀ : Matching α, BipartiteK1Target.IsSubmatching M₀ μ ∧ M₀ ≠ μ ∧
      (∀ x ∈ S, M₀.val x = μ.val x) ∧
      (∀ i j : α, IsKBlockingPair G p.rank 1 M₀ i j → M₀.val i = i ∧ M₀.val j = j) ∧
      (∀ M' : Matching α, KReachable G p.rank 1 M₀ M' → ∀ x ∈ S, M'.val x = M₀.val x) := by
  let A : Finset α := Finset.univ.filter (fun u => μ.val u ≠ u ∧ u ∉ S)
  have hA : BipartiteK1Target.IsMatchInv μ A := by
    intro u hu
    obtain ⟨_, hmu, huS⟩ := Finset.mem_filter.mp hu
    refine ⟨hmu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hmu (by rw [← h, μ.2 u]), ?_⟩⟩
    intro hmem; exact huS (by simpa [μ.2 u] using (hS.maps_closed _ hmem).2)
  let M₀ := BipartiteK1Target.subMatching μ hA
  have hsub : BipartiteK1Target.IsSubmatching M₀ μ := fun u hne => by
    by_cases huA : u ∈ A
    · exact absurd (BipartiteK1Target.subMatching_apply_mem hA huA) hne
    · exact BipartiteK1Target.subMatching_apply_not_mem hA huA
  have hneμ : M₀ ≠ μ := by
    obtain ⟨y, hmy, hyS⟩ := hS.proper_matched
    have hyA : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmy, hyS⟩
    intro heq
    have hval : (BipartiteK1Target.subMatching μ hA).val y = μ.val y :=
      congrArg (fun m : Matching α => m.val y) heq
    rw [BipartiteK1Target.subMatching_apply_mem hA hyA] at hval
    exact hmy hval.symm
  have hag0 : ∀ x ∈ S, M₀.val x = μ.val x := fun x hxS =>
    BipartiteK1Target.subMatching_apply_not_mem hA (fun h => (Finset.mem_filter.mp h).2.2 hxS)
  have hM0_single_of_notS : ∀ u : α, u ∉ S → M₀.val u = u := fun u huS => by
    by_cases hmu : μ.val u = u
    · by_cases huA : u ∈ A
      · exact BipartiteK1Target.subMatching_apply_mem hA huA
      · rw [BipartiteK1Target.subMatching_apply_not_mem hA huA, hmu]
    · exact BipartiteK1Target.subMatching_apply_mem hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu, huS⟩)
  have hbp_single : ∀ i j : α, IsKBlockingPair G p.rank 1 M₀ i j → M₀.val i = i ∧ M₀.val j = j := by
    have hnotS : ∀ u v : α, IsKBlockingPair G p.rank 1 M₀ u v → u ∉ S := fun u v hbp huS => by
      by_cases hvS : v ∈ S
      · exact hS.stable.2 u v ⟨hbp.1, by rw [← hag0 u huS]; exact hbp.2.1,
          by rw [← hag0 u huS]; exact hbp.2.2.1, by rw [← hag0 v hvS]; exact hbp.2.2.2⟩
      · have hdom := hS.dom u huS v hbp.1 hvS
        have h1 := hbp.2.2.1; rw [hag0 u huS] at h1; omega
    intro i j hbp
    exact ⟨hM0_single_of_notS i (hnotS i j hbp),
      hM0_single_of_notS j (hnotS j i (isKBlockingPair_symm_local hbp))⟩
  have hreach : ∀ M' : Matching α, KReachable G p.rank 1 M₀ M' → ∀ x ∈ S, M'.val x = M₀.val x := by
    intro M' hkr
    have hinv : ∀ x ∈ S, M'.val x = μ.val x := by
      induction hkr with
      | refl => exact hag0
      | tail _ hstep ih => exact strict_step_preserves_S hS ih hstep
    intro x hxS; rw [hinv x hxS, hag0 x hxS]
  exact ⟨M₀, hsub, hneμ, hag0, hbp_single, hreach⟩

private theorem strict_of_strictBlockedSubmatching {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} (h : HasStrictBlockedSubmatching G p) :
    HasNontrivialStrictRoommatesFragment G p := by
  rcases h with ⟨μ, μ₂, M₀, hstab, hstab₂, hsub, hneμ, hbp_single, x₀, hM0x₀, hdiff₀⟩
  let S : Finset α := Finset.univ.filter (fun x => M₀.val x ≠ x)
  have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM0x₀⟩
  have hS : IsStrictRoommatesFragmentInducedBy G p S μ := by
    refine ⟨hstab, ⟨x₀, hx₀S⟩, ?_, ?_, ?_⟩
    · have hex : ∃ y : α, M₀.val y ≠ μ.val y := by
        by_contra hall; push_neg at hall
        exact hneμ (Subtype.ext (Equiv.ext hall))
      obtain ⟨y, hy⟩ := hex
      have hM0y : M₀.val y = y := by by_contra hne; exact hy (hsub y hne)
      exact ⟨y, by rw [hM0y] at hy; exact hy.symm, fun h => (Finset.mem_filter.mp h).2 hM0y⟩
    · intro x hx
      have hM0x : M₀.val x ≠ x := (Finset.mem_filter.mp hx).2
      have hEq : M₀.val x = μ.val x := hsub x hM0x
      refine ⟨hEq ▸ hM0x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hfix; rw [← hEq, M₀.2 x] at hfix; exact hM0x hfix.symm
    · intro x hx y hadj hyS
      have hM0x : M₀.val x ≠ x := (Finset.mem_filter.mp hx).2
      have hEq : M₀.val x = μ.val x := hsub x hM0x
      have hM0y : M₀.val y = y := by
        by_contra hne; exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hM0x_ne_y : M₀.val x ≠ y := fun heq =>
        G.ne_of_adj hadj (by rw [← M₀.2 x, heq, hM0y])
      have hnot : ¬ IsKBlockingPair G p.rank 1 M₀ x y := fun hbp => hM0x (hbp_single x y hbp).1
      have hle : p.rank x (M₀.val x) ≤ p.rank x y := by
        by_contra hgt; push_neg at hgt
        exact hnot ⟨hadj, hM0x_ne_y, by omega, by rw [hM0y]; have := p.rank_lt_self hadj.symm; omega⟩
      have hadj_x : G.Adj x (μ.val x) := (hstab.1 x).resolve_left (hEq ▸ hM0x)
      have hne_rk : p.rank x (μ.val x) ≠ p.rank x y :=
        fun h => (hEq ▸ hM0x_ne_y) (p.rank_inj x (μ.val x) y hadj_x hadj h)
      rw [hEq] at hle; omega
  refine ⟨S, ⟨μ, hS⟩, fun htriv => hdiff₀ ?_⟩
  rw [hsub x₀ hM0x₀]
  exact htriv μ₂ μ hstab₂ hstab x₀ hx₀S

private theorem unreachable_of_frozenProperSubmatching {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} (h : HasFrozenProperSubmatching G p) :
    HasUnreachableFromProperSubmatching G p := by
  rcases h with ⟨μ, μ₂, M₀, hstab, hstab₂, hsub, hneμ, x, hdiff, hfrozen⟩
  refine ⟨μ, μ₂, M₀, hstab, hstab₂, hsub, hneμ, fun hkr => ?_⟩
  by_cases hM0x : M₀.val x = x
  · have hmx : μ.val x ≠ x := by
      intro hfix
      have h2fix : μ₂.val x = x := by
        by_contra hne; exact ((FragmentGenConv.stable_matched_iff hstab hstab₂ x).mpr hne) hfix
      exact hdiff (h2fix.trans hfix.symm)
    have hadj : G.Adj x (μ.val x) := (hstab.1 x).resolve_left hmx
    have hM0_y : M₀.val (μ.val x) = μ.val x := by
      by_contra hne
      have h1 := hsub (μ.val x) hne; rw [μ.2 x] at h1
      have h2 := M₀.2 (μ.val x); rw [h1, hM0x] at h2; exact hmx h2.symm
    have haccM₀ : IsAcceptable G M₀ := by
      rw [← BipartiteK1Target.subMatching_missingVerts hsub]
      exact BipartiteK1Target.subMatching_isAcceptable hstab.1 (BipartiteK1Target.missingVerts_isMatchInv hsub)
    have hbp : IsKBlockingPair G p.rank 1 M₀ x (μ.val x) :=
      ⟨hadj, by rw [hM0x]; exact hmx.symm,
        by rw [hM0x]; have := p.rank_lt_self hadj; omega,
        by rw [hM0_y]; have := p.rank_lt_self hadj.symm; omega⟩
    let M' := blockingMove M₀ (G.ne_of_adj hbp.1) hbp.2.1
    have hstep : KBlockingStep G p.rank 1 M₀ M' := ⟨haccM₀, x, μ.val x, hbp, rfl⟩
    have heq := hfrozen M' (Relation.ReflTransGen.single hstep)
    have hM'x : M'.val x = μ.val x := blockingMove_apply_left M₀ (G.ne_of_adj hbp.1) hbp.2.1
    rw [hM'x, hM0x] at heq; exact hmx heq
  · have heq := hfrozen μ₂ hkr
    rw [hsub x hM0x] at heq; exact hdiff heq

private theorem strict_of_unreachableFromProperSubmatching {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} (h : HasUnreachableFromProperSubmatching G p) :
    HasNontrivialStrictRoommatesFragment G p := by
  rcases h with ⟨μ, μ₂, M₀, hstab, hstab₂, hsub, hneμ, hnotkr⟩
  have hnot_all : ¬ ∀ x : α, μ.val x ≠ x → μ.val x ≠ μ₂.val x →
      BipartiteK1Target.dReach G p μ (BipartiteK1Target.missingVerts μ M₀) x := fun hall =>
    hnotkr ((BipartiteK1Target.kReachable_iff_dReach_of_submatching_kStable G p hstab hstab₂ hsub).mpr hall)
  push_neg at hnot_all
  obtain ⟨x, hmx, hdiff, hnotd⟩ := hnot_all
  let A := BipartiteK1Target.missingVerts μ M₀
  have hA : BipartiteK1Target.IsMatchInv μ A := BipartiteK1Target.missingVerts_isMatchInv hsub
  have hAne : A.Nonempty := by
    have hex : ∃ y : α, M₀.val y ≠ μ.val y := by
      by_contra hall; push_neg at hall
      exact hneμ (Subtype.ext (Equiv.ext hall))
    obtain ⟨y, hy⟩ := hex
    have hM0y : M₀.val y = y := by by_contra hne; exact hy (hsub y hne)
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hM0y] at hy; exact hy.symm, hM0y⟩⟩
  classical
  let S : Finset α := Finset.univ.filter (fun u => μ.val u ≠ u ∧ ¬ BipartiteK1Target.dReach G p μ A u)
  have hS : IsStrictRoommatesFragmentInducedBy G p S μ := by
    refine ⟨hstab, ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmx, hnotd⟩⟩, ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hAne
      exact ⟨a, (hA a ha).1, fun hm => (Finset.mem_filter.mp hm).2.2 ⟨a, ha, .refl⟩⟩
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      refine ⟨hu'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun heq => hu'.1 (by rw [← heq, μ.2 u]),
        fun hdr => hu'.2 (by simpa [μ.2 u] using BipartiteK1Target.dReach_partner hA hdr)⟩⟩
    · intro u hu v hadj hvS
      have hu' := (Finset.mem_filter.mp hu).2
      have hv_out : μ.val v = v ∨ BipartiteK1Target.dReach G p μ A v := by
        by_contra h1; push_neg at h1
        exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2⟩)
      have hne_v : v ≠ μ.val u := by
        intro heq
        rcases hv_out with hfix | hvr
        · subst heq; rw [μ.2 u] at hfix; exact hu'.1 hfix.symm
        · exact hu'.2 (by simpa [heq, μ.2 u] using BipartiteK1Target.dReach_partner hA hvr)
      have hadj_um : G.Adj u (μ.val u) := (hstab.1 u).resolve_left hu'.1
      have hne_rk : p.rank u (μ.val u) ≠ p.rank u v :=
        fun hr => hne_v (p.rank_inj u (μ.val u) v hadj_um hadj hr).symm
      rcases lt_or_gt_of_ne hne_rk with hlt | hgt
      · exact hlt
      · exfalso
        by_cases hmv : μ.val v = v
        · exact hstab.2 u v ⟨hadj, hne_v.symm, by omega,
            by rw [hmv]; have := p.rank_lt_self hadj.symm; omega⟩
        · rcases hv_out.resolve_left hmv with ⟨a, ha, hrt⟩
          exact hu'.2 ⟨a, ha, Relation.ReflTransGen.tail hrt
            ⟨hmv, hu'.1, G.ne_of_adj hadj, fun heq => hne_v (by rw [heq, μ.2 v]),
              v, Or.inl rfl, u, Or.inl rfl, hadj.symm, hgt⟩⟩
  refine ⟨S, ⟨μ, hS⟩, fun htriv => hdiff ?_⟩
  exact htriv μ μ₂ hstab hstab₂ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmx, hnotd⟩)

end UniqueBlockingHelpers

section EndStatements

variable {α : Type*} [DecidableEq α] [Fintype α]

theorem hasNontrivialGuardedRoommatesFragment_iff
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    HasNontrivialGuardedRoommatesFragment G p ↔ HasUniqueBlockingPred G p :=
  ⟨hasUniqueBlockingPred_of_hasNontrivialGuarded, hasNontrivialGuarded_of_hasUniqueBlockingPred⟩

theorem all_stable_reached_iff_short
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ¬ HasNontrivialStrictRoommatesFragment G p ∧ ¬ HasUniqueBlockingPred G p := by
  rw [all_stable_reached_iff_not_hasRoommatesFragment p, HasRoommatesFragment, not_or,
    hasNontrivialGuardedRoommatesFragment_iff p]

theorem all_stable_reached_iff_short_bipartite
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v : α, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ¬ FragmentGen.HasNontrivialStrictFragment G c p ∧ ¬ HasUniqueBlockingPred G p := by
  rw [all_stable_reached_iff_short p, hasNontrivialStrictRoommatesFragment_iff_bipartite hc p]

omit [DecidableEq α] in
/-- The `guards_ne` condition follows from the remaining fields of a guarded fragment. -/
theorem IsGuardedRoommatesFragmentSmall.guards_ne
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ : Matching α} {a b uA uB : α}
    (h : IsGuardedRoommatesFragmentSmall G p μ a b uA uB)
    (huAa : uA ≠ a) (huBb : uB ≠ b) : uA ≠ uB := by
  intro heq
  subst heq
  obtain ⟨_, hadjA⟩ := h.uA_guard.resolve_left huAa
  obtain ⟨_, hadjB⟩ := h.uB_guard.resolve_left huBb
  have hne : p.rank uA a ≠ p.rank uA b :=
    fun hr => h.ne_pair (p.rank_inj uA a b hadjA.symm hadjB.symm hr)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := (h.uB_tri huBb hadjA.symm hlt).2; omega
  · have := (h.uA_tri huAa hadjB.symm hlt).2; omega

omit [DecidableEq α] in
theorem hasNontrivialGuardedRoommatesFragment_iff_small
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    HasNontrivialGuardedRoommatesFragment G p ↔ HasNontrivialGuardedRoommatesFragmentSmall G p := by
  constructor
  · rintro ⟨μ, μ₂, a, b, uA, uB, hG, h2, x, hmx, hxa, hxb, hdiff⟩
    exact ⟨μ, μ₂, a, b, uA, uB,
      ⟨hG.stable, hG.ne_pair, hG.matched, hG.uA_guard, hG.uB_guard,
        hG.a_guarded, hG.b_guarded, hG.uA_tri, hG.uB_tri⟩,
      h2, x, hmx, hxa, hxb, hdiff⟩
  · rintro ⟨μ, μ₂, a, b, uA, uB, hG, h2, x, hmx, hxa, hxb, hdiff⟩
    exact ⟨μ, μ₂, a, b, uA, uB,
      ⟨hG.stable, hG.ne_pair, hG.matched, ⟨x, hmx, hxa, hxb⟩,
        hG.uA_guard, hG.uB_guard, hG.guards_ne,
        hG.a_guarded, hG.b_guarded, hG.uA_tri, hG.uB_tri⟩,
      h2, x, hmx, hxa, hxb, hdiff⟩

omit [DecidableEq α] in
theorem hasNontrivialStrictRoommatesFragment_iff_noNonempty
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    HasNontrivialStrictRoommatesFragment G p ↔
      HasNontrivialStrictRoommatesFragmentNoNonempty G p := by
  constructor
  · rintro ⟨S, ⟨μ, hS⟩, hnt⟩
    exact ⟨S, ⟨μ, ⟨hS.stable, hS.proper_matched, hS.maps_closed, hS.dom⟩⟩, hnt⟩
  · rintro ⟨S, ⟨μ, hS⟩, hnt⟩
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      exact hnt (fun _ _ _ _ _ hx => absurd hx (Finset.notMem_empty _))
    exact ⟨S, ⟨μ, ⟨hS.stable, hne, hS.proper_matched, hS.maps_closed, hS.dom⟩⟩, hnt⟩

theorem hasNontrivialStrictRoommatesFragment_iff_small
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    HasNontrivialStrictRoommatesFragment G p ↔ HasNontrivialStrictRoommatesFragmentSmall G p := by
  constructor
  · rintro ⟨S, ⟨μ, hS⟩, hnt⟩
    exact ⟨S, ⟨μ, ⟨hS.stable, hS.proper_matched, fun x hx => (hS.maps_closed x hx).2, hS.dom⟩⟩, hnt⟩
  · rintro ⟨S, ⟨μ, hS⟩, hnt⟩
    let S' : Finset α := S.filter (fun x => μ.val x ≠ x)
    have hsub : S' ⊆ S := Finset.filter_subset _ _
    have hnt' : ¬ IsTrivialRoommatesFragment G p S' := by
      intro htriv
      apply hnt
      intro μ₁ μ₂ h1 h2 x hx
      by_cases hmx : μ.val x = x
      · have h1x : μ₁.val x = x := by
          by_contra hne
          exact ((FragmentGenConv.stable_matched_iff hS.stable h1 x).mpr hne) hmx
        have h2x : μ₂.val x = x := by
          by_contra hne
          exact ((FragmentGenConv.stable_matched_iff hS.stable h2 x).mpr hne) hmx
        rw [h1x, h2x]
      · exact htriv μ₁ μ₂ h1 h2 x (Finset.mem_filter.mpr ⟨hx, hmx⟩)
    have hne' : S'.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hnt' (fun _ _ _ _ _ hx => absurd (hempty ▸ hx) (Finset.notMem_empty _))
    refine ⟨S', ⟨μ, ⟨hS.stable, hne', ?_, ?_, ?_⟩⟩, hnt'⟩
    · rcases hS.proper_matched with ⟨y, hmy, hyS⟩
      exact ⟨y, hmy, fun hy => hyS (hsub hy)⟩
    · intro x hx
      obtain ⟨hxS, hmx⟩ := Finset.mem_filter.mp hx
      refine ⟨hmx, Finset.mem_filter.mpr ⟨hS.maps_closed x hxS, ?_⟩⟩
      intro heq; rw [μ.2 x] at heq; exact hmx heq.symm
    · intro x hx y hadj hyS'
      obtain ⟨hxS, hmx⟩ := Finset.mem_filter.mp hx
      by_cases hyS : y ∈ S
      · have hmy : μ.val y = y := by
          by_contra hne; exact hyS' (Finset.mem_filter.mpr ⟨hyS, hne⟩)
        have hmx_ne_y : μ.val x ≠ y := fun h => by
          have h2 := μ.2 x; rw [h, hmy] at h2; exact hmx (h.trans h2)
        have hnot := hS.stable.2 x y
        have hlt_y : p.rank y x < p.rank y (μ.val y) := by
          rw [hmy]; exact p.rank_lt_self hadj.symm
        have hle : p.rank x (μ.val x) ≤ p.rank x y := by
          by_contra hgt; push_neg at hgt
          exact hnot ⟨hadj, hmx_ne_y, by omega, by omega⟩
        have hadj_x : G.Adj x (μ.val x) := (hS.stable.1 x).resolve_left hmx
        have hne_rk : p.rank x (μ.val x) ≠ p.rank x y :=
          fun h => hmx_ne_y (p.rank_inj x (μ.val x) y hadj_x hadj h)
        omega
      · exact hS.dom x hxS y hadj hyS

theorem hasNontrivialStrictRoommatesFragment_iff_strictBlockedSubmatching
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    HasNontrivialStrictRoommatesFragment G p ↔ HasStrictBlockedSubmatching G p := by
  constructor
  · rintro ⟨S, ⟨μ, hS⟩, hnt⟩
    have hex : ∃ μ₂ : Matching α, IsKStable G p.rank 1 μ₂ ∧ ∃ x ∈ S, μ₂.val x ≠ μ.val x := by
      by_contra hall; push_neg at hall
      exact hnt (fun μ₁ μ₂ h1 h2 x hx => (hall μ₁ h1 x hx).trans (hall μ₂ h2 x hx).symm)
    obtain ⟨μ₂, hstab₂, x₀, hx₀S, hdiff₀⟩ := hex
    obtain ⟨M₀, hsub, hneμ, hag, hbp_single, _⟩ := strict_subMatching_props hS
    exact ⟨μ, μ₂, M₀, hS.stable, hstab₂, hsub, hneμ, hbp_single, x₀,
      by rw [hag x₀ hx₀S]; exact (hS.maps_closed x₀ hx₀S).1, by rw [hag x₀ hx₀S]; exact hdiff₀⟩
  · exact strict_of_strictBlockedSubmatching

theorem hasNontrivialStrictRoommatesFragment_iff_frozenProperSubmatching
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    HasNontrivialStrictRoommatesFragment G p ↔ HasFrozenProperSubmatching G p := by
  constructor
  · rintro ⟨S, ⟨μ, hS⟩, hnt⟩
    have hex : ∃ μ₂ : Matching α, IsKStable G p.rank 1 μ₂ ∧ ∃ x ∈ S, μ₂.val x ≠ μ.val x := by
      by_contra hall; push_neg at hall
      exact hnt (fun μ₁ μ₂ h1 h2 x hx => (hall μ₁ h1 x hx).trans (hall μ₂ h2 x hx).symm)
    obtain ⟨μ₂, hstab₂, x₀, hx₀S, hdiff₀⟩ := hex
    obtain ⟨M₀, hsub, hneμ, _, _, hreach⟩ := strict_subMatching_props hS
    exact ⟨μ, μ₂, M₀, hS.stable, hstab₂, hsub, hneμ, x₀, hdiff₀,
      fun M' hkr => hreach M' hkr x₀ hx₀S⟩
  · exact fun h => strict_of_unreachableFromProperSubmatching (unreachable_of_frozenProperSubmatching h)

theorem hasNontrivialStrictRoommatesFragment_iff_unreachableFromProperSubmatching
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    HasNontrivialStrictRoommatesFragment G p ↔ HasUnreachableFromProperSubmatching G p :=
  ⟨fun h => unreachable_of_frozenProperSubmatching
      ((hasNontrivialStrictRoommatesFragment_iff_frozenProperSubmatching p).mp h),
   strict_of_unreachableFromProperSubmatching⟩

theorem all_stable_reached_iff_one_step
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ¬ HasStrictBlockedSubmatching G p ∧ ¬ HasUniqueBlockingPred G p := by
  rw [all_stable_reached_iff_short p,
    hasNontrivialStrictRoommatesFragment_iff_strictBlockedSubmatching p]

theorem all_stable_reached_iff_submatching_and_no_unique_pred
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      (∀ μ μ₂ M₀ : Matching α, IsKStable G p.rank 1 μ → IsKStable G p.rank 1 μ₂ →
        BipartiteK1Target.IsSubmatching M₀ μ → M₀ ≠ μ → KReachable G p.rank 1 M₀ μ₂) ∧
      ¬ HasUniqueBlockingPred G p := by
  rw [all_stable_reached_iff_short p,
    hasNontrivialStrictRoommatesFragment_iff_unreachableFromProperSubmatching p]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hno μ μ₂ M₀ h1 h2 hsub hne
    by_contra hnot
    exact hno ⟨μ, μ₂, M₀, h1, h2, hsub, hne, hnot⟩
  · rintro hall ⟨μ, μ₂, M₀, h1, h2, hsub, hne, hnot⟩
    exact hnot (hall μ μ₂ M₀ h1 h2 hsub hne)

end EndStatements

section Examples

theorem ex7Neg_hasUniqueBlockingPred :
    HasUniqueBlockingPred ex7Graph ex7NegProfile :=
  (hasNontrivialGuardedRoommatesFragment_iff ex7NegProfile).mp ex7Neg_hasGuarded

theorem ex7Neg_hasNontrivialGuardedSmall :
    HasNontrivialGuardedRoommatesFragmentSmall ex7Graph ex7NegProfile :=
  (hasNontrivialGuardedRoommatesFragment_iff_small ex7NegProfile).mp ex7Neg_hasGuarded

theorem ex7Neg_not_hasStrictBlockedSubmatching :
    ¬ HasStrictBlockedSubmatching ex7Graph ex7NegProfile :=
  fun h => ex7Neg_no_strict
    ((hasNontrivialStrictRoommatesFragment_iff_strictBlockedSubmatching ex7NegProfile).mpr h)

theorem ex7Pos_not_hasUniqueBlockingPred :
    ¬ HasUniqueBlockingPred ex7Graph ex7PosProfile :=
  fun h => ex7Pos_not_hasRoommatesFragment
    (Or.inr ((hasNontrivialGuardedRoommatesFragment_iff ex7PosProfile).mpr h))

theorem ex6Neg_hasStrictBlockedSubmatching :
    HasStrictBlockedSubmatching ex6Graph ex6NegProfile := by
  have hS : HasNontrivialStrictRoommatesFragment ex6Graph ex6NegProfile := by
    refine ⟨{0, 1, 2, 3}, ⟨ex6μ₁, ex6μ₁_stable_neg, ⟨0, by decide⟩, ⟨4, by decide, by decide⟩,
      by decide, by decide⟩, fun htriv => ?_⟩
    have h0 := htriv ex6μ₁ ex6μ₂ ex6μ₁_stable_neg ex6μ₂_stable_neg 0 (by decide)
    revert h0; decide
  exact (hasNontrivialStrictRoommatesFragment_iff_strictBlockedSubmatching ex6NegProfile).mp hS

end Examples

end Roommates.Convergence.RoommatesShort
