import Convergence.RoommatesTestCore

/-!
# Stable-matching-invariant Phase-1 edge-pruning test for roommates universal reachability

## What is known

- R. W. Irving, "An Efficient Algorithm for the 'Stable Roommates' Problem", Journal of
  Algorithms 6, 577-595 (1985): an `O(n^2)` algorithm for complete roommates instances. Its
  first phase rejects only pairs that are in no stable matching (Lemma 1) and leaves reduced
  lists in which `y` is first on the list of `x` and `x` is last on the list of `y`, when `y` holds
  the proposal of `x` (Corollary 1.3).
- J. Chen, D. Hermelin, M. Sorge and H. Yedidsion, "How hard is it to satisfy (almost) all
  roommates?" (`arXiv:1707.04316v3`, Algorithm 1 and Proposition 1): a version of that first
  phase which marks pairs in place of deleting them, with the properties of its result.
- T. Fleiner, R. W. Irving and D. F. Manlove, "Efficient algorithms for generalized Stable
  Marriage and Roommates problems", Theoretical Computer Science 381(1-3), 162-176 (2007): its
  introduction recalls an `O(m)` algorithm that finds a stable matching or reports that none
  exists when lists are not complete, and an `O(nm)` algorithm of T. Feder for all pairs that
  are in some stable matching (and hence for the fixed and the non-fixed agents).
- In this library (`FragmentGenConv.lean`, `RoommatesAnyConv.lean`, `RoommatesShort.lean`), all
  `1`-stable matchings match the same set of agents (`stable_matched_iff`), and universal
  `1`-blocking reachability is equivalent to the absence of `HasStrictBlockedSubmatching` and
  `HasUniqueBlockingPred`.
- `RoommatesTestCore.lean` formalizes the per-matching closure and guard Booleans that quantify
  over all `1`-stable matchings.

## What is in Lean

- `p1Fix`: synchronous monotone edge pruning in the manner of Phase 1 of Irving's algorithm on a
  symmetric relation over a subset of the matched vertices of one `1`-stable matching `μ₀`.
- `hasStrictPhase1Bool`, `hasGuardedPhase1Bool`, `hasRoommatesFragmentPhase1Bool`: computable
  Boolean tests taking the preference profile, one `1`-stable matching `μ₀`, and the non-fixed
  agent set `NF` (no enumeration of all `1`-stable matchings). `hasStrictPhase1Bool` depends on
  `μ₀` only through `matchedSet μ₀`; `hasGuardedPhase1Bool` depends on `μ₀` through
  `matchedSet μ₀` and `μ₀.val a` for fixed matched agents `a ∉ NF`.
- `strictRoommatesFragment_stable_closed`: every strict fragment set `S` is closed under all
  `1`-stable matchings.
- `guardedRoommatesFragment_pair_fixed`: in every guarded fragment pair `{x, y}`, both `x` and
  `y` are fixed across all `1`-stable matchings.
- `hasStrictBlockedSubmatching_iff_phase1Bool`, `hasUniqueBlockingPred_iff_phase1Bool`, and
  `hasRoommatesFragment_iff_phase1Bool`: exact equivalences proving that the Phase-1 Booleans
  evaluated at any single `1`-stable matching `μ₀` match the existential obstructions over all
  `1`-stable matchings, assuming `NF` equals the set of non-fixed agents.
- `hasRoommatesFragmentPhase1Bool_eq_of_stable`: invariance across every pair of `1`-stable
  matchings `μ₁`, `μ₂`.

## What is not in Lean

- COMPUTED (not in Lean): on 18,216 different instances with two or more `1`-stable matchings on
  4 to 8 agents (97.7 percent not bipartite), `hasStrictPhase1Bool`, `hasGuardedPhase1Bool`, and
  `hasRoommatesFragmentPhase1Bool` agree with the existential per-matching obstructions of
  `RoommatesTestCore.lean` on every instance (0 discrepancies) and agree across all `1`-stable
  matchings of each instance; exact reachability search agreed on 346 of those instances (all 216
  on 4 agents, 100 on 5, and 30 on 6). On 3,500 additional instances on 8 to 10 agents,
  `hasStrictPhase1Bool` agreed with the existential strict obstruction (0 discrepancies).
- Computing `μ₀` and `NF` in polynomial time (known: the papers above) is not in Lean.
  COMPUTED (not in Lean): the first phase alone does not find all fixed pairs (an instance on
  6 agents).
- Running-time bounds are not in Lean (by a hand argument, not in Lean, each Phase-1 Boolean
  executes a fixed number of nested finite loops over agents and pairs and runs in polynomial
  time in the number of agents given `μ₀` and `NF`).

## Limits

- `hasStrictPhase1Bool`, `hasGuardedPhase1Bool`, and `hasRoommatesFragmentPhase1Bool` require one
  `1`-stable matching `μ₀` and the non-fixed agent set `NF` satisfying
  `∀ x, x ∈ NF ↔ IsNonFixed G p x` as inputs; supplying a wrong set `NF` can change the Boolean
  output. `RoommatesTest.lean` combines these equivalences with `all_stable_reached_iff_not_hasRoommatesFragment`
  to obtain the main equivalence and witness-based `Decidable` instance.
-/

namespace Roommates.Convergence.RoommatesTest

open Roommates Roommates.Convergence Roommates.Convergence.RoommatesAny
open Roommates.Convergence.RoommatesShort Roommates.Convergence.FragmentGenConv

section Phase1Defs

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Matched vertices of a matching `μ`. -/
def matchedSet (μ : Matching α) : Finset α :=
  Finset.univ.filter fun x => μ.val x ≠ x

/-- `y` is the best neighbor of `x` in the edge table `A`. -/
def isBest {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (A : Finset (α × α)) (x y : α) : Prop :=
  (x, y) ∈ A ∧ ∀ z : α, (x, z) ∈ A → p.rank x y ≤ p.rank x z

instance instDecidableIsBest {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (A : Finset (α × α)) (x y : α) : Decidable (isBest p A x y) := by
  unfold isBest; exact inferInstance

/-- `y` is the worst neighbor of `x` in the edge table `A`. -/
def isWorst {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (A : Finset (α × α)) (x y : α) : Prop :=
  (x, y) ∈ A ∧ ∀ z : α, (x, z) ∈ A → p.rank x z ≤ p.rank x y

/-- One monotone Phase-1 edge-pruning step on a symmetric table `A`. -/
def p1Step {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (A : Finset (α × α)) : Finset (α × α) :=
  A.filter fun e =>
    (∀ x : α, isBest p A x e.1 → p.rank e.1 e.2 ≤ p.rank e.1 x) ∧
    (∀ x : α, isBest p A x e.2 → p.rank e.2 e.1 ≤ p.rank e.2 x)

/-- Iterate `p1Step` for `k` rounds, stopping early at a fixed point. -/
def p1Iter {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    ℕ → Finset (α × α) → Finset (α × α)
  | 0, A => A
  | k + 1, A =>
      let A' := p1Step p A
      if A' = A then A else p1Iter p k A'

/-- Monotone Phase-1 fixed point of edge table `H`. -/
def p1Fix {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (H : Finset (α × α)) : Finset (α × α) :=
  p1Iter p H.card H

/-- Outsider-pruned symmetric edge table inside `S`. -/
def prunedEdges (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (S : Finset α) : Finset (α × α) :=
  (S ×ˢ S).filter fun e =>
    G.Adj e.1 e.2 ∧
    (∀ z : α, G.Adj e.1 z → z ∉ S → p.rank e.1 e.2 < p.rank e.1 z) ∧
    (∀ z : α, G.Adj e.2 z → z ∉ S → p.rank e.2 e.1 < p.rank e.2 z)

/-- One outer pruning step for strict roommates fragments. -/
def strictPhase1Step (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (S : Finset α) : Finset α :=
  let A := p1Fix p (prunedEdges G p S)
  S.filter fun x => ∃ y ∈ S, (x, y) ∈ A

/-- Iterate `strictPhase1Step` for `k` rounds, stopping early at a fixed point. -/
def strictPhase1Iter (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) :
    ℕ → Finset α → Finset α
  | 0, S => S
  | k + 1, S =>
      let S' := strictPhase1Step G p S
      if S' = S then S else strictPhase1Iter G p k S'

/-- Computable Phase-1 strict-fragment test using one stable matching `μ₀` and `NF`. -/
def hasStrictPhase1Bool (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₀ : Matching α) (NF : Finset α) : Bool :=
  let M := matchedSet μ₀
  decide (∃ vStar ∈ M, ∃ x ∈ strictPhase1Iter G p M.card (M.erase vStar), x ∈ NF)

/-- Endpoint threshold predicate for guard-truncated edges in `M \ {a, b}`. -/
def guardGoodEnd (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (M : Finset α) (a b uA uB x y : α) : Prop :=
  (∀ u : α, u ∉ M → G.Adj x u → p.rank x y < p.rank x u) ∧
  ((G.Adj x a ∧ (uA = a ∨ p.rank a x < p.rank a uA)) → p.rank x y < p.rank x a) ∧
  ((G.Adj x b ∧ (uB = b ∨ p.rank b x < p.rank b uB)) → p.rank x y < p.rank x b)

instance instDecidableGuardGoodEnd {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (M : Finset α) (a b uA uB x y : α) : Decidable (guardGoodEnd G p M a b uA uB x y) := by
  unfold guardGoodEnd; exact inferInstance

/-- Guard-truncated symmetric edge table on `M \ {a, b}`. -/
def guardEdges (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (M : Finset α) (a b uA uB : α) : Finset (α × α) :=
  let V := (M.erase a).erase b
  (V ×ˢ V).filter fun e =>
    G.Adj e.1 e.2 ∧ guardGoodEnd G p M a b uA uB e.1 e.2 ∧ guardGoodEnd G p M a b uA uB e.2 e.1

/-- Computable guard + Phase-1 check for one pair `(a, b)` and guards `(uA, uB)`. -/
def guardPairOkBool (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (M : Finset α) (a b uA uB : α) : Bool :=
  decide (uA = a ∨ (uA ∉ M ∧ G.Adj a uA)) &&
  decide (uB = b ∨ (uB ∉ M ∧ G.Adj b uB)) &&
  decide (uA ≠ a → G.Adj uA b → p.rank uA b < p.rank uA a → uB ≠ b ∧ p.rank b uB < p.rank b uA) &&
  decide (uB ≠ b → G.Adj uB a → p.rank uB a < p.rank uB b → uA ≠ a ∧ p.rank a uA < p.rank a uB) &&
  decide (let V := (M.erase a).erase b; let A := p1Fix p (guardEdges G p M a b uA uB);
    ∀ x ∈ V, ∃ y ∈ V, (x, y) ∈ A)

/-- Computable Phase-1 guarded-fragment test using one stable matching `μ₀` and `NF`. -/
def hasGuardedPhase1Bool (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₀ : Matching α) (NF : Finset α) : Bool :=
  let M := matchedSet μ₀
  decide NF.Nonempty &&
  decide (∃ a ∈ M, a ∉ NF ∧ ∃ uA : α, ∃ uB : α, guardPairOkBool G p M a (μ₀.val a) uA uB = true)

/-- Combined Phase-1 test from one stable matching `μ₀` and the non-fixed agents `NF`. -/
def hasRoommatesFragmentPhase1Bool (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₀ : Matching α) (NF : Finset α) : Bool :=
  hasStrictPhase1Bool G p μ₀ NF || hasGuardedPhase1Bool G p μ₀ NF

end Phase1Defs

section Phase1Engine

variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem p1Step_subset {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (A : Finset (α × α)) : p1Step p A ⊆ A :=
  Finset.filter_subset _ _

private theorem p1Iter_subset {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    ∀ (k : ℕ) (A : Finset (α × α)), p1Iter p k A ⊆ A
  | 0, _ => Finset.Subset.refl _
  | k + 1, A => by
      simp only [p1Iter]
      split_ifs
      · exact Finset.Subset.refl _
      · exact (p1Iter_subset p k _).trans (p1Step_subset p A)

private theorem p1Fix_subset {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (H : Finset (α × α)) : p1Fix p H ⊆ H :=
  p1Iter_subset p H.card H

private theorem p1Step_symm {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {A : Finset (α × α)} (hsym : ∀ u v, (u, v) ∈ A → (v, u) ∈ A) :
    ∀ u v, (u, v) ∈ p1Step p A → (v, u) ∈ p1Step p A := by
  intro u v huv
  simp only [p1Step, Finset.mem_filter] at huv ⊢
  exact ⟨hsym u v huv.1, huv.2.2, huv.2.1⟩

private theorem p1Iter_symm {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    ∀ (k : ℕ) {A : Finset (α × α)}, (∀ u v, (u, v) ∈ A → (v, u) ∈ A) →
      ∀ u v, (u, v) ∈ p1Iter p k A → (v, u) ∈ p1Iter p k A
  | 0, _, hsym => hsym
  | k + 1, A, hsym => by
      simp only [p1Iter]
      split_ifs
      · exact hsym
      · exact p1Iter_symm p k (p1Step_symm p hsym)

private theorem p1Fix_symm {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {H : Finset (α × α)} (hsym : ∀ u v, (u, v) ∈ H → (v, u) ∈ H) :
    ∀ u v, (u, v) ∈ p1Fix p H → (v, u) ∈ p1Fix p H :=
  p1Iter_symm p H.card hsym

private theorem p1Iter_fp {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    ∀ (k : ℕ) (A : Finset (α × α)), A.card ≤ k → p1Step p (p1Iter p k A) = p1Iter p k A
  | 0, A, hk => by
      have h0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      subst h0; simp [p1Iter, p1Step]
  | k + 1, A, hk => by
      simp only [p1Iter]
      split_ifs with h
      · exact h
      · have hlt : (p1Step p A).card < A.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨p1Step_subset p A, h⟩)
        exact p1Iter_fp p k (p1Step p A) (by omega)

private theorem p1Fix_fp {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (H : Finset (α × α)) : p1Step p (p1Fix p H) = p1Fix p H :=
  p1Iter_fp p H.card H le_rfl

private def DeletedByWorst {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (H A : Finset (α × α)) : Prop :=
  ∀ u v, (u, v) ∈ H → (u, v) ∉ A →
    (∀ w, (u, w) ∈ A → p.rank u w < p.rank u v) ∨ (∀ w, (v, w) ∈ A → p.rank v w < p.rank v u)

private theorem deletedByWorst_step {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {H A : Finset (α × α)} (hdel : DeletedByWorst p H A) : DeletedByWorst p H (p1Step p A) := by
  intro u v huvH huv'
  by_cases huvA : (u, v) ∈ A
  · simp only [p1Step, Finset.mem_filter, not_and, not_forall, not_le] at huv'
    rcases Classical.em (∀ x, isBest p A x u → p.rank u v ≤ p.rank u x) with h1 | h1
    · obtain ⟨x, hbx, hlt⟩ := huv' huvA h1
      right; intro w hw
      have hle := (Finset.mem_filter.mp hw).2.1 x hbx
      dsimp only at hle; omega
    · push_neg at h1; obtain ⟨x, hbx, hlt⟩ := h1
      left; intro w hw
      have hle := (Finset.mem_filter.mp hw).2.1 x hbx
      dsimp only at hle; omega
  · rcases hdel u v huvH huvA with h1 | h2
    · exact Or.inl fun w hw => h1 w (p1Step_subset p A hw)
    · exact Or.inr fun w hw => h2 w (p1Step_subset p A hw)

private theorem p1Iter_deletedByWorst {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {H : Finset (α × α)} :
    ∀ (k : ℕ) {A : Finset (α × α)}, DeletedByWorst p H A → DeletedByWorst p H (p1Iter p k A)
  | 0, _, h => h
  | k + 1, A, h => by
      simp only [p1Iter]
      split_ifs
      · exact h
      · exact p1Iter_deletedByWorst p k (deletedByWorst_step p h)

private theorem p1Fix_deletedByWorst {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (H : Finset (α × α)) : DeletedByWorst p H (p1Fix p H) :=
  p1Iter_deletedByWorst p H.card fun _ _ h1 h2 => absurd h1 h2

private theorem p1Step_preserves_matching {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {H A : Finset (α × α)} {μ : Matching α} {T : Finset α}
    (hstab : IsKStable G p.rank 1 μ) (hAG : ∀ u v, (u, v) ∈ A → G.Adj u v)
    (hsym : ∀ u v, (u, v) ∈ A → (v, u) ∈ A)
    (hAH : A ⊆ H) (hA : ∀ x ∈ T, (x, μ.val x) ∈ A)
    (hclosed : ∀ x ∈ T, ∀ y, (x, y) ∈ H → p.rank x y < p.rank x (μ.val x) → y ∈ T)
    (hTμ : ∀ x ∈ T, μ.val x ∈ T) :
    ∀ x ∈ T, (x, μ.val x) ∈ p1Step p A := by
  have hside : ∀ u ∈ T, ∀ z, isBest p A z u → p.rank u (μ.val u) ≤ p.rank u z := by
    intro u hu z hbz
    by_contra hlt; push_neg at hlt
    have hadj : G.Adj z u := hAG z u hbz.1
    have hne : μ.val z ≠ u := fun h => by
      have : μ.val u = z := by rw [← h, μ.prop z]
      rw [this] at hlt; exact lt_irrefl _ hlt
    have hzT : z ∈ T := hclosed u hu z (hAH (hsym z u hbz.1)) hlt
    have hnb := hstab.2 z u
    have hltz : p.rank z (μ.val z) < p.rank z u := by
      by_contra hge; push_neg at hge
      have hne_rk : p.rank z u ≠ p.rank z (μ.val z) := by
        intro heq
        by_cases hmz : μ.val z = z
        · rw [hmz] at heq; have := p.rank_lt_self hadj; omega
        · exact hne (p.rank_inj z u (μ.val z) hadj ((hstab.1 z).resolve_left hmz) heq).symm
      exact hnb ⟨hadj, hne, by omega, by omega⟩
    have := hbz.2 (μ.val z) (hA z hzT)
    omega
  intro x hx
  simp only [p1Step, Finset.mem_filter]
  refine ⟨hA x hx, hside x hx, ?_⟩
  have := hside (μ.val x) (hTμ x hx)
  simpa only [μ.prop x] using this

private theorem p1Iter_preserves_matching {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {H : Finset (α × α)} {μ : Matching α} {T : Finset α}
    (hstab : IsKStable G p.rank 1 μ) (hHG : ∀ u v, (u, v) ∈ H → G.Adj u v)
    (hclosed : ∀ x ∈ T, ∀ y, (x, y) ∈ H → p.rank x y < p.rank x (μ.val x) → y ∈ T)
    (hTμ : ∀ x ∈ T, μ.val x ∈ T) :
    ∀ (k : ℕ) {A : Finset (α × α)}, A ⊆ H → (∀ u v, (u, v) ∈ A → (v, u) ∈ A) →
      (∀ x ∈ T, (x, μ.val x) ∈ A) → ∀ x ∈ T, (x, μ.val x) ∈ p1Iter p k A
  | 0, _, _, _, hA => hA
  | k + 1, A, hAH, hsym, hA => by
      simp only [p1Iter]
      split_ifs
      · exact hA
      · exact p1Iter_preserves_matching hstab hHG hclosed hTμ k
          ((p1Step_subset p A).trans hAH) (p1Step_symm p hsym)
          (p1Step_preserves_matching hstab (fun u v h => hHG u v (hAH h)) hsym hAH hA hclosed hTμ)

private theorem p1Fix_preserves_matching {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {H : Finset (α × α)} {μ : Matching α} {T : Finset α}
    (hstab : IsKStable G p.rank 1 μ) (hHG : ∀ u v, (u, v) ∈ H → G.Adj u v)
    (hsym : ∀ u v, (u, v) ∈ H → (v, u) ∈ H)
    (hH : ∀ x ∈ T, (x, μ.val x) ∈ H)
    (hclosed : ∀ x ∈ T, ∀ y, (x, y) ∈ H → p.rank x y < p.rank x (μ.val x) → y ∈ T)
    (hTμ : ∀ x ∈ T, μ.val x ∈ T) :
    ∀ x ∈ T, (x, μ.val x) ∈ p1Fix p H :=
  p1Iter_preserves_matching hstab hHG hclosed hTμ H.card Finset.Subset.rfl hsym hH

private theorem exists_isBest {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {A : Finset (α × α)} {x : α} (hne : ∃ y, (x, y) ∈ A) : ∃ y, isBest p A x y := by
  let N := Finset.univ.filter fun y => (x, y) ∈ A
  have hN : N.Nonempty := by
    obtain ⟨y, hy⟩ := hne; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  obtain ⟨y, hyN, hymin⟩ := Finset.exists_min_image N (fun z => p.rank x z) hN
  exact ⟨y, (Finset.mem_filter.mp hyN).2, fun z hz =>
    hymin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)⟩

private theorem exists_isWorst {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {A : Finset (α × α)} {x : α} (hne : ∃ y, (x, y) ∈ A) : ∃ y, isWorst p A x y := by
  let N := Finset.univ.filter fun y => (x, y) ∈ A
  have hN : N.Nonempty := by
    obtain ⟨y, hy⟩ := hne; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  obtain ⟨y, hyN, hymax⟩ := Finset.exists_max_image N (fun z => p.rank x z) hN
  exact ⟨y, (Finset.mem_filter.mp hyN).2, fun z hz =>
    hymax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)⟩

omit [DecidableEq α] in
private theorem isWorst_unique {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {A : Finset (α × α)} (hAG : ∀ u v, (u, v) ∈ A → G.Adj u v)
    {x y₁ y₂ : α} (h1 : isWorst p A x y₁) (h2 : isWorst p A x y₂) : y₁ = y₂ :=
  p.rank_inj x y₁ y₂ (hAG x y₁ h1.1) (hAG x y₂ h2.1)
    (le_antisymm (h2.2 y₁ h1.1) (h1.2 y₂ h2.1))

private theorem isBest_imp_isWorst {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {A : Finset (α × α)} (hfp : p1Step p A = A)
    (hsym : ∀ u v, (u, v) ∈ A → (v, u) ∈ A) {x y : α} (hb : isBest p A x y) :
    isWorst p A y x := by
  refine ⟨hsym x y hb.1, fun z hz => ?_⟩
  have hz' : (y, z) ∈ p1Step p A := hfp.symm ▸ hz
  exact (Finset.mem_filter.mp hz').2.1 x hb

private theorem p1Fix_bijection {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {S : Finset α} {H : Finset (α × α)}
    (hHS : ∀ u v, (u, v) ∈ H → u ∈ S ∧ v ∈ S)
    (hHG : ∀ u v, (u, v) ∈ H → G.Adj u v)
    (hsym : ∀ u v, (u, v) ∈ H → (v, u) ∈ H)
    (hne : ∀ x ∈ S, ∃ y, (x, y) ∈ p1Fix p H) :
    ∃ f l : α → α,
      (∀ x ∈ S, f x ∈ S ∧ isBest p (p1Fix p H) x (f x)) ∧
      (∀ x ∈ S, l x ∈ S ∧ isWorst p (p1Fix p H) x (l x)) ∧
      (∀ x ∈ S, l (f x) = x) ∧ (∀ x ∈ S, f (l x) = x) := by
  classical
  let A := p1Fix p H
  have hAG : ∀ u v, (u, v) ∈ A → G.Adj u v := fun u v h => hHG u v (p1Fix_subset p H h)
  have hAS : ∀ u v, (u, v) ∈ A → u ∈ S ∧ v ∈ S := fun u v h => hHS u v (p1Fix_subset p H h)
  have hAsym : ∀ u v, (u, v) ∈ A → (v, u) ∈ A := p1Fix_symm p hsym
  let f : α → α := fun x => if hx : x ∈ S then (exists_isBest (p := p) (hne x hx)).choose else x
  let l : α → α := fun x => if hx : x ∈ S then (exists_isWorst (p := p) (hne x hx)).choose else x
  have hf : ∀ x ∈ S, f x ∈ S ∧ isBest p A x (f x) := fun x hx => by
    have hb : isBest p A x (f x) := by
      simp only [f, dif_pos hx]; exact (exists_isBest (p := p) (hne x hx)).choose_spec
    exact ⟨(hAS x (f x) hb.1).2, hb⟩
  have hl : ∀ x ∈ S, l x ∈ S ∧ isWorst p A x (l x) := fun x hx => by
    have hw : isWorst p A x (l x) := by
      simp only [l, dif_pos hx]; exact (exists_isWorst (p := p) (hne x hx)).choose_spec
    exact ⟨(hAS x (l x) hw.1).2, hw⟩
  have hlf : ∀ x ∈ S, l (f x) = x := fun x hx =>
    isWorst_unique hAG (hl (f x) (hf x hx).1).2 (isBest_imp_isWorst (p1Fix_fp p H) hAsym (hf x hx).2)
  have hsurj : ∀ y ∈ S, ∃ x ∈ S, f x = y := by
    have hinj : Set.InjOn f (S : Set α) := fun x₁ hx₁ x₂ hx₂ heq => by
      rw [← hlf x₁ hx₁, ← hlf x₂ hx₂, heq]
    have himg : S.image f ⊆ S := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (hf x hx).1
    have heq : S.image f = S :=
      Finset.eq_of_subset_of_card_le himg (by rw [Finset.card_image_of_injOn hinj])
    intro y hy; rw [← heq] at hy; exact Finset.mem_image.mp hy
  refine ⟨f, l, hf, hl, hlf, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hsurj y hy
  rw [hlf x hx]

private theorem phase1_reconstruct {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {S : Finset α} {H : Finset (α × α)} {μ₀ : Matching α}
    (hstab : IsKStable G p.rank 1 μ₀) (hSM : ∀ x ∈ S, μ₀.val x ≠ x)
    (hHS : ∀ u v, (u, v) ∈ H → u ∈ S ∧ v ∈ S) (hHG : ∀ u v, (u, v) ∈ H → G.Adj u v)
    (hsym : ∀ u v, (u, v) ∈ H → (v, u) ∈ H)
    (hup : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      (∃ z, (x, z) ∈ H ∧ p.rank x y ≤ p.rank x z) →
      (∃ w, (y, w) ∈ H ∧ p.rank y x ≤ p.rank y w) → (x, y) ∈ H)
    (hbnd : ∀ x ∈ S, (∃ z, (x, z) ∈ H ∧ p.rank x (μ₀.val x) ≤ p.rank x z) → μ₀.val x ∈ S)
    (hne : ∀ x ∈ S, ∃ y, (x, y) ∈ p1Fix p H) :
    (∀ x ∈ S, μ₀.val x ∈ S) ∧
    ∃ τ : Matching α, (∀ x ∈ S, (x, τ.val x) ∈ H) ∧ (∀ x, x ∉ S → τ.val x = μ₀.val x) ∧
      (∀ x ∈ S, ∀ y ∈ S, (x, y) ∈ H → ¬ IsKBlockingPair G p.rank 1 τ x y) := by
  let A := p1Fix p H
  have hAH : A ⊆ H := p1Fix_subset p H
  obtain ⟨f, l, hf, hl, hlf, hfl⟩ := p1Fix_bijection hHS hHG hsym hne
  let L : Finset α := S.filter fun x => p.rank x (l x) < p.rank x (μ₀.val x)
  let Gp : Finset α := S.filter fun x => p.rank x (μ₀.val x) < p.rank x (f x)
  have hdisj : ∀ x, x ∈ L → x ∉ Gp := fun x hxL hxG => by
    have h1 := (Finset.mem_filter.mp hxL).2; have h2 := (Finset.mem_filter.mp hxG).2
    have h3 := (hl x (Finset.mem_filter.mp hxL).1).2.2 (f x) (hf x (Finset.mem_filter.mp hxL).1).2.1
    omega
  have hl_map : ∀ x ∈ L, l x ∈ Gp := fun x hxL => by
    have hxS := (Finset.mem_filter.mp hxL).1; have hlt := (Finset.mem_filter.mp hxL).2
    have hlyS := (hl x hxS).1; have hadj := hHG x (l x) (hAH (hl x hxS).2.1)
    have hneμ : μ₀.val x ≠ l x := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hnb := hstab.2 x (l x)
    have hle : p.rank (l x) (μ₀.val (l x)) ≤ p.rank (l x) x := by
      by_contra hgt; push_neg at hgt; exact hnb ⟨hadj, hneμ, by omega, by omega⟩
    have hne_lx : μ₀.val (l x) ≠ x := fun h => hneμ (by
      have h' := congrArg μ₀.val h; rw [μ₀.prop (l x)] at h'; exact h'.symm)
    have hlt_lx : p.rank (l x) (μ₀.val (l x)) < p.rank (l x) x := by
      have hne_rk : p.rank (l x) (μ₀.val (l x)) ≠ p.rank (l x) x := fun heq =>
        hne_lx (p.rank_inj (l x) (μ₀.val (l x)) x ((hstab.1 (l x)).resolve_left (hSM (l x) hlyS))
          hadj.symm heq)
      omega
    exact Finset.mem_filter.mpr ⟨hlyS, by rwa [hfl x hxS]⟩
  have hμ_map : ∀ y ∈ Gp, μ₀.val y ∈ L := fun y hyG => by
    have hyS := (Finset.mem_filter.mp hyG).1; have hlt := (Finset.mem_filter.mp hyG).2
    have hzS : μ₀.val y ∈ S := hbnd y hyS ⟨f y, hAH (hf y hyS).2.1, le_of_lt hlt⟩
    refine Finset.mem_filter.mpr ⟨hzS, ?_⟩
    by_contra hge; push_neg at hge
    have hge' : p.rank (μ₀.val y) y ≤ p.rank (μ₀.val y) (l (μ₀.val y)) := by
      simpa only [μ₀.prop y] using hge
    have hyzH : (y, μ₀.val y) ∈ H := hup y hyS (μ₀.val y) hzS ((hstab.1 y).resolve_left (hSM y hyS))
      ⟨f y, hAH (hf y hyS).2.1, le_of_lt hlt⟩ ⟨l (μ₀.val y), hAH (hl (μ₀.val y) hzS).2.1, hge'⟩
    have hyzA : (y, μ₀.val y) ∈ A := by
      by_contra hnotA
      rcases p1Fix_deletedByWorst p H y (μ₀.val y) hyzH hnotA with h1 | h2
      · have := h1 (f y) (hf y hyS).2.1; omega
      · have := h2 (l (μ₀.val y)) (hl (μ₀.val y) hzS).2.1; omega
    have := (hf y hyS).2.2 (μ₀.val y) hyzA; omega
  have hl_img : L.image l = Gp := by
    have hsub : L.image l ⊆ Gp := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hl_map x hx
    have hinjL : Set.InjOn l (L : Set α) := fun x₁ hx₁ x₂ hx₂ h => by
      rw [← hfl x₁ (Finset.mem_filter.mp hx₁).1, ← hfl x₂ (Finset.mem_filter.mp hx₂).1, h]
    have hinjG : Set.InjOn (fun y => μ₀.val y) (Gp : Set α) := fun _ _ _ _ h => μ₀.val.injective h
    have hsubG : Gp.image (fun y => μ₀.val y) ⊆ L := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hμ_map y hy
    have hcard : Gp.card ≤ (L.image l).card := by
      rw [Finset.card_image_of_injOn hinjL]
      calc Gp.card = (Gp.image (fun y => μ₀.val y)).card := (Finset.card_image_of_injOn hinjG).symm
        _ ≤ L.card := Finset.card_le_card hsubG
    exact Finset.eq_of_subset_of_card_le hsub hcard
  have hμ_img : Gp.image (fun y => μ₀.val y) = L := by
    have hsubG : Gp.image (fun y => μ₀.val y) ⊆ L := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hμ_map y hy
    have hinjG : Set.InjOn (fun y => μ₀.val y) (Gp : Set α) := fun _ _ _ _ h => μ₀.val.injective h
    have hinjL : Set.InjOn l (L : Set α) := fun x₁ hx₁ x₂ hx₂ h => by
      rw [← hfl x₁ (Finset.mem_filter.mp hx₁).1, ← hfl x₂ (Finset.mem_filter.mp hx₂).1, h]
    have hcard : L.card ≤ (Gp.image (fun y => μ₀.val y)).card := by
      rw [Finset.card_image_of_injOn hinjG, ← hl_img, Finset.card_image_of_injOn hinjL]
    exact Finset.eq_of_subset_of_card_le hsubG hcard
  have hf_map : ∀ y ∈ Gp, f y ∈ L := fun y hy => by
    rw [← hl_img] at hy; obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp hy
    rwa [hfl x (Finset.mem_filter.mp hxL).1]
  have hμL_map : ∀ x ∈ L, μ₀.val x ∈ Gp := fun x hx => by
    rw [← hμ_img] at hx; obtain ⟨y, hyG, rfl⟩ := Finset.mem_image.mp hx
    simpa only [μ₀.prop y] using hyG
  have hμS : ∀ x ∈ S, μ₀.val x ∈ S := fun x hxS => by
    by_cases hxL : x ∈ L
    · exact (Finset.mem_filter.mp (hμL_map x hxL)).1
    · have hle : p.rank x (μ₀.val x) ≤ p.rank x (l x) := by
        simp only [L, Finset.mem_filter, hxS, true_and, not_lt] at hxL; exact hxL
      exact hbnd x hxS ⟨l x, hAH (hl x hxS).2.1, hle⟩
  let τFun : α → α := fun x => if x ∈ L then l x else if x ∈ Gp then f x else μ₀.val x
  have hinv : Function.Involutive τFun := fun x => by
    by_cases hxL : x ∈ L
    · have h1 := hl_map x hxL
      simp only [τFun, if_pos hxL, if_neg (fun h => hdisj _ h h1), if_pos h1]
      exact hfl x (Finset.mem_filter.mp hxL).1
    · by_cases hxG : x ∈ Gp
      · have h1 := hf_map x hxG
        simp only [τFun, if_neg hxL, if_pos hxG, if_pos h1]
        exact hlf x (Finset.mem_filter.mp hxG).1
      · have hμnL : μ₀.val x ∉ L := fun h => hxG (by simpa only [μ₀.prop x] using hμL_map _ h)
        have hμnG : μ₀.val x ∉ Gp := fun h => hxL (by simpa only [μ₀.prop x] using hμ_map _ h)
        simp only [τFun, if_neg hxL, if_neg hxG, if_neg hμnL, if_neg hμnG, μ₀.prop x]
  refine ⟨hμS, ⟨hinv.toPerm _, hinv⟩, ?_, ?_, ?_⟩
  · intro x hxS
    change (x, τFun x) ∈ H
    by_cases hxL : x ∈ L
    · simp only [τFun, if_pos hxL]; exact hAH (hl x hxS).2.1
    · by_cases hxG : x ∈ Gp
      · simp only [τFun, if_neg hxL, if_pos hxG]; exact hAH (hf x hxS).2.1
      · simp only [τFun, if_neg hxL, if_neg hxG]
        have hyS := hμS x hxS
        have hyL : μ₀.val x ∉ L := fun h => hxG (by simpa only [μ₀.prop x] using hμL_map _ h)
        have hlex : p.rank x (μ₀.val x) ≤ p.rank x (l x) := by
          simp only [L, Finset.mem_filter, hxS, true_and, not_lt] at hxL; exact hxL
        have hley : p.rank (μ₀.val x) x ≤ p.rank (μ₀.val x) (l (μ₀.val x)) := by
          simp only [L, Finset.mem_filter, hyS, true_and, not_lt] at hyL
          simpa only [μ₀.prop x] using hyL
        exact hup x hxS (μ₀.val x) hyS ((hstab.1 x).resolve_left (hSM x hxS))
          ⟨l x, hAH (hl x hxS).2.1, hlex⟩ ⟨l (μ₀.val x), hAH (hl (μ₀.val x) hyS).2.1, hley⟩
  · intro x hxS
    have hxL : x ∉ L := fun h => hxS (Finset.mem_filter.mp h).1
    have hxG : x ∉ Gp := fun h => hxS (Finset.mem_filter.mp h).1
    change τFun x = μ₀.val x; simp only [τFun, if_neg hxL, if_neg hxG]
  · intro x hxS y hyS hxyH hbp
    obtain ⟨hadj, _, hbx, hby⟩ := hbp
    have hle_l : ∀ w ∈ S, p.rank w (τFun w) ≤ p.rank w (l w) := fun w hwS => by
      by_cases hwL : w ∈ L
      · simp only [τFun, if_pos hwL, le_refl]
      · by_cases hwG : w ∈ Gp
        · simp only [τFun, if_neg hwL, if_pos hwG]; exact (hl w hwS).2.2 (f w) (hf w hwS).2.1
        · simp only [τFun, if_neg hwL, if_neg hwG]
          simp only [L, Finset.mem_filter, hwS, true_and, not_lt] at hwL; exact hwL
    have hxyA : (x, y) ∈ A := by
      by_contra hnotA
      have hxlt := hle_l x hxS; have hylt := hle_l y hyS
      rcases p1Fix_deletedByWorst p H x y hxyH hnotA with h1 | h2
      · have := h1 (l x) (hl x hxS).2.1; change p.rank x y + 1 ≤ p.rank x (τFun x) at hbx; omega
      · have := h2 (l y) (hl y hyS).2.1; change p.rank y x + 1 ≤ p.rank y (τFun y) at hby; omega
    have hxnG : x ∉ Gp := fun hxG => by
      have hxnL := fun h => hdisj x h hxG
      have h1 : p.rank x (f x) ≤ p.rank x y := (hf x hxS).2.2 y hxyA
      change p.rank x y + 1 ≤ p.rank x (τFun x) at hbx
      simp only [τFun, if_neg hxnL, if_pos hxG] at hbx; omega
    have hynG : y ∉ Gp := fun hyG => by
      have hynL := fun h => hdisj y h hyG
      have h1 : p.rank y (f y) ≤ p.rank y x := (hf y hyS).2.2 x (p1Fix_symm p hsym x y hxyA)
      change p.rank y x + 1 ≤ p.rank y (τFun y) at hby
      simp only [τFun, if_neg hynL, if_pos hyG] at hby; omega
    have hle_μ : ∀ w ∈ S, w ∉ Gp → p.rank w (τFun w) ≤ p.rank w (μ₀.val w) := fun w hwS hwnG => by
      by_cases hwL : w ∈ L
      · simp only [τFun, if_pos hwL]; exact le_of_lt (Finset.mem_filter.mp hwL).2
      · simp only [τFun, if_neg hwL, if_neg hwnG, le_refl]
    have hxμ := hle_μ x hxS hxnG; have hyμ := hle_μ y hyS hynG
    change p.rank x y + 1 ≤ p.rank x (τFun x) at hbx
    change p.rank y x + 1 ≤ p.rank y (τFun y) at hby
    exact hstab.2 x y ⟨hadj, fun heq => by rw [heq] at hxμ; omega, by omega, by omega⟩

private theorem prunedEdges_reconstruct {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {μ₀ : Matching α}
    (hstab : IsKStable G p.rank 1 μ₀) (hSM : ∀ x ∈ S, μ₀.val x ≠ x)
    (hne : ∀ x ∈ S, ∃ y, (x, y) ∈ p1Fix p (prunedEdges G p S)) :
    (∀ x ∈ S, μ₀.val x ∈ S) ∧
    ∃ τ : Matching α, IsKStable G p.rank 1 τ ∧ (∀ x ∈ S, τ.val x ≠ x ∧ τ.val x ∈ S) ∧
      (∀ x ∈ S, ∀ y, G.Adj x y → y ∉ S → p.rank x (τ.val x) < p.rank x y) := by
  have hHS : ∀ u v, (u, v) ∈ prunedEdges G p S → u ∈ S ∧ v ∈ S := fun u v h =>
    Finset.mem_product.mp (Finset.mem_filter.mp h).1
  have hHG : ∀ u v, (u, v) ∈ prunedEdges G p S → G.Adj u v := fun u v h =>
    (Finset.mem_filter.mp h).2.1
  have hsym : ∀ u v, (u, v) ∈ prunedEdges G p S → (v, u) ∈ prunedEdges G p S := fun u v h => by
    simp only [prunedEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, h.2.2.2, h.2.2.1⟩
  have hup : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      (∃ z, (x, z) ∈ prunedEdges G p S ∧ p.rank x y ≤ p.rank x z) →
      (∃ w, (y, w) ∈ prunedEdges G p S ∧ p.rank y x ≤ p.rank y w) →
      (x, y) ∈ prunedEdges G p S := fun x hx y hy hadj ⟨z, hz, hxz⟩ ⟨w, hw, hyw⟩ => by
    simp only [prunedEdges, Finset.mem_filter, Finset.mem_product] at hz hw ⊢
    exact ⟨⟨hx, hy⟩, hadj, fun u hau hu => lt_of_le_of_lt hxz (hz.2.2.1 u hau hu),
      fun u hau hu => lt_of_le_of_lt hyw (hw.2.2.1 u hau hu)⟩
  have hbnd : ∀ x ∈ S, (∃ z, (x, z) ∈ prunedEdges G p S ∧ p.rank x (μ₀.val x) ≤ p.rank x z) →
      μ₀.val x ∈ S := fun x hx ⟨z, hz, hxz⟩ => by
    by_contra hnotS
    have := (Finset.mem_filter.mp hz).2.2.1 (μ₀.val x) ((hstab.1 x).resolve_left (hSM x hx)) hnotS
    dsimp only at this; omega
  obtain ⟨hμS, τ, hτH, hτout, hτnb⟩ := phase1_reconstruct hstab hSM hHS hHG hsym hup hbnd hne
  refine ⟨hμS, τ, ⟨?_, ?_⟩, fun x hx => ?_, fun x hx y hadj hy => ?_⟩
  · intro x
    by_cases hxS : x ∈ S
    · exact Or.inr (hHG x (τ.val x) (hτH x hxS))
    · rw [hτout x hxS]; exact hstab.1 x
  · intro x y hbp
    obtain ⟨hadj, hne_xy, hbx, hby⟩ := hbp
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · exact hτnb x hxS y hyS (hup x hxS y hyS hadj ⟨τ.val x, hτH x hxS, by omega⟩
        ⟨τ.val y, hτH y hyS, by omega⟩) ⟨hadj, hne_xy, hbx, hby⟩
    · have := (Finset.mem_filter.mp (hτH x hxS)).2.2.1 y hadj hyS; dsimp only at this; omega
    · have := (Finset.mem_filter.mp (hτH y hyS)).2.2.1 x hadj.symm hxS; dsimp only at this; omega
    · rw [hτout x hxS] at hbx hne_xy; rw [hτout y hyS] at hby
      exact hstab.2 x y ⟨hadj, hne_xy, hbx, hby⟩
  · exact ⟨(G.ne_of_adj (hHG x (τ.val x) (hτH x hx))).symm, (hHS x (τ.val x) (hτH x hx)).2⟩
  · exact (Finset.mem_filter.mp (hτH x hx)).2.2.1 y hadj hy

private theorem strictPhase1Step_subset {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) : strictPhase1Step G p S ⊆ S :=
  Finset.filter_subset _ _

private theorem strictPhase1Iter_subset {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) : ∀ (k : ℕ) (S : Finset α), strictPhase1Iter G p k S ⊆ S
  | 0, _ => Finset.Subset.refl _
  | k + 1, S => by
      simp only [strictPhase1Iter]; split_ifs
      · exact Finset.Subset.refl _
      · exact (strictPhase1Iter_subset p k _).trans (strictPhase1Step_subset p S)

private theorem strictPhase1Iter_fp {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    ∀ (k : ℕ) (S : Finset α), S.card ≤ k →
      strictPhase1Step G p (strictPhase1Iter G p k S) = strictPhase1Iter G p k S
  | 0, S, hk => by
      have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      subst h0; simp [strictPhase1Iter, strictPhase1Step]
  | k + 1, S, hk => by
      simp only [strictPhase1Iter]; split_ifs with h
      · exact h
      · have hlt : (strictPhase1Step G p S).card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨strictPhase1Step_subset p S, h⟩)
        exact strictPhase1Iter_fp p k (strictPhase1Step G p S) (by omega)

private theorem strictPhase1Iter_preserves {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {T : Finset α} {μ : Matching α}
    (hT : IsStrictRoommatesFragmentInducedBy G p T μ) :
    ∀ (k : ℕ) (S : Finset α), T ⊆ S → T ⊆ strictPhase1Iter G p k S
  | 0, _, hTS => hTS
  | k + 1, S, hTS => by
      simp only [strictPhase1Iter]; split_ifs
      · exact hTS
      · refine strictPhase1Iter_preserves hT k (strictPhase1Step G p S) fun x hxT => ?_
        have hmem : ∀ u ∈ T, (u, μ.val u) ∈ prunedEdges G p S := fun u hu => by
          have hmu := hT.maps_closed u hu
          have hadj := (hT.stable.1 u).resolve_left hmu.1
          simp only [prunedEdges, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hTS hu, hTS hmu.2⟩, hadj,
            fun z haz hz => hT.dom u hu z haz (fun h => hz (hTS h)),
            fun z haz hz => ?_⟩
          have hd := hT.dom (μ.val u) hmu.2 z haz (fun h => hz (hTS h))
          rwa [μ.prop u] at hd
        have hpres := p1Fix_preserves_matching hT.stable
          (fun u v h => (Finset.mem_filter.mp h).2.1)
          (fun u v h => by
            simp only [prunedEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
            exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, h.2.2.2, h.2.2.1⟩)
          hmem
          (fun u hu y hy hlt => by
            by_contra hyT
            have := hT.dom u hu y (Finset.mem_filter.mp hy).2.1 hyT; omega)
          (fun u hu => (hT.maps_closed u hu).2) x hxT
        exact Finset.mem_filter.mpr ⟨hTS hxT, μ.val x, hTS (hT.maps_closed x hxT).2, hpres⟩

omit [DecidableEq α] in
private theorem guardGoodEnd_mono {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {M : Finset α} {a b uA uB x y z : α} (h : guardGoodEnd G p M a b uA uB x z)
    (hle : p.rank x y ≤ p.rank x z) : guardGoodEnd G p M a b uA uB x y :=
  ⟨fun u hu hau => lt_of_le_of_lt hle (h.1 u hu hau),
   fun ha => lt_of_le_of_lt hle (h.2.1 ha),
   fun hb => lt_of_le_of_lt hle (h.2.2 hb)⟩

private theorem guardEdges_reconstruct {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₀ : Matching α} {a b uA uB : α}
    (hstab : IsKStable G p.rank 1 μ₀)
    (haM : a ∈ matchedSet μ₀) (hne_ab : a ≠ b)
    (huA : uA = a ∨ (uA ∉ matchedSet μ₀ ∧ G.Adj a uA))
    (huB : uB = b ∨ (uB ∉ matchedSet μ₀ ∧ G.Adj b uB))
    (hne : ∀ x ∈ ((matchedSet μ₀).erase a).erase b,
      ∃ y, (x, y) ∈ p1Fix p (guardEdges G p (matchedSet μ₀) a b uA uB)) :
    μ₀.val a = b ∧
    ((uA ≠ a → G.Adj uA b → p.rank uA b < p.rank uA a → uB ≠ b ∧ p.rank b uB < p.rank b uA) →
     (uB ≠ b → G.Adj uB a → p.rank uB a < p.rank uB b → uA ≠ a ∧ p.rank a uA < p.rank a uB) →
     ∃ τ : Matching α, IsGuardedRoommatesFragmentSmall G p τ a b uA uB) := by
  set M := matchedSet μ₀; set V := (M.erase a).erase b
  set H := guardEdges G p M a b uA uB
  have hSM : ∀ x ∈ V, μ₀.val x ≠ x := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2
  have hHS : ∀ u v, (u, v) ∈ H → u ∈ V ∧ v ∈ V := fun u v h =>
    Finset.mem_product.mp (Finset.mem_filter.mp h).1
  have hHG : ∀ u v, (u, v) ∈ H → G.Adj u v := fun u v h => (Finset.mem_filter.mp h).2.1
  have hsym : ∀ u v, (u, v) ∈ H → (v, u) ∈ H := fun u v h => by
    simp only [H, guardEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, h.2.2.2, h.2.2.1⟩
  have hup : ∀ x ∈ V, ∀ y ∈ V, G.Adj x y →
      (∃ z, (x, z) ∈ H ∧ p.rank x y ≤ p.rank x z) →
      (∃ w, (y, w) ∈ H ∧ p.rank y x ≤ p.rank y w) → (x, y) ∈ H :=
    fun x hx y hy hadj ⟨z, hz, hxz⟩ ⟨w, hw, hyw⟩ => by
      simp only [H, guardEdges, Finset.mem_filter, Finset.mem_product] at hz hw ⊢
      exact ⟨⟨hx, hy⟩, hadj, guardGoodEnd_mono hz.2.2.1 hxz, guardGoodEnd_mono hw.2.2.1 hyw⟩
  have hnot_u : ∀ c uC x : α, x ∈ V →
      (uC = c ∨ (uC ∉ M ∧ G.Adj c uC)) →
      ((G.Adj x c ∧ (uC = c ∨ p.rank c x < p.rank c uC)) → p.rank x (μ₀.val x) < p.rank x c) →
      μ₀.val x ≠ c := by
    intro c uC x hx huC hgood heq
    have hadj : G.Adj x c := heq ▸ (hstab.1 x).resolve_left (hSM x hx)
    by_cases hcond : uC = c ∨ p.rank c x < p.rank c uC
    · have := hgood ⟨hadj, hcond⟩; rw [heq] at this; exact lt_irrefl _ this
    · push_neg at hcond
      obtain ⟨huM, hadj_u⟩ := huC.resolve_left hcond.1
      have hμu : μ₀.val uC = uC := by
        simp only [M, matchedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at huM; exact huM
      have hμc : μ₀.val c = x := by rw [← heq, μ₀.prop x]
      have hne_ux : uC ≠ x := fun h => huM (h ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2)
      have hlt_c : p.rank c uC < p.rank c x := by
        have hne_rk : p.rank c uC ≠ p.rank c x := fun hr =>
          hne_ux (p.rank_inj c uC x hadj_u hadj.symm hr)
        omega
      have hlt_u : p.rank uC c < p.rank uC uC := p.rank_lt_self hadj_u.symm
      exact hstab.2 c uC ⟨hadj_u, by rw [hμc]; exact hne_ux.symm, by rw [hμc]; omega, by rw [hμu]; omega⟩
  have hbnd : ∀ x ∈ V, (∃ z, (x, z) ∈ H ∧ p.rank x (μ₀.val x) ≤ p.rank x z) → μ₀.val x ∈ V := by
    intro x hx ⟨z, hz, hxz⟩
    have hge := guardGoodEnd_mono (Finset.mem_filter.mp hz).2.2.1 hxz
    have hmxM : μ₀.val x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h =>
      hSM x hx (by rw [← h, μ₀.prop x])⟩
    exact Finset.mem_erase.mpr ⟨hnot_u b uB x hx huB hge.2.2,
      Finset.mem_erase.mpr ⟨hnot_u a uA x hx huA hge.2.1, hmxM⟩⟩
  obtain ⟨hμV, τ, hτH, hτout, hτnb⟩ := phase1_reconstruct hstab hSM hHS hHG hsym hup hbnd hne
  have hμab : μ₀.val a = b := by
    by_contra hne'
    have hmaM : μ₀.val a ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h =>
      (Finset.mem_filter.mp haM).2 (by rw [← h, μ₀.prop a])⟩
    have hmaV : μ₀.val a ∈ V := Finset.mem_erase.mpr ⟨hne',
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp haM).2, hmaM⟩⟩
    have haV : a ∈ V := by simpa only [μ₀.prop a] using hμV (μ₀.val a) hmaV
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp haV).2).1 rfl
  refine ⟨hμab, fun huAt huBt => ⟨τ, ?_⟩⟩
  have haV : a ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hbV : b ∉ V := fun h => (Finset.mem_erase.mp h).1 rfl
  have hτa : τ.val a = b := by rw [hτout a haV, hμab]
  have hτb : τ.val b = a := by rw [hτout b hbV, ← hμab, μ₀.prop a]
  have hτu : ∀ u, u ∉ M → τ.val u = u := fun u hu => by
    have huV : u ∉ V := fun h => hu (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    rw [hτout u huV]
    simp only [M, matchedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu; exact hu
  have hlt_m_u : ∀ c uC : α, c ∈ M → uC ∉ M → G.Adj c uC → p.rank c (μ₀.val c) < p.rank c uC := by
    intro c uC hcM huM hadj_u
    have hmc := (Finset.mem_filter.mp hcM).2
    have hμu : μ₀.val uC = uC := by
      simp only [M, matchedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at huM; exact huM
    have hne_uc : μ₀.val c ≠ uC := fun h => huM (by
      rw [← h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => hmc (by rw [← h2, μ₀.prop c])⟩)
    have hne_rk : p.rank c (μ₀.val c) ≠ p.rank c uC := fun hr =>
      hne_uc (p.rank_inj c (μ₀.val c) uC ((hstab.1 c).resolve_left hmc) hadj_u hr)
    have hlt_u : p.rank uC c < p.rank uC uC := p.rank_lt_self hadj_u.symm
    by_contra hge; push_neg at hge
    exact hstab.2 c uC ⟨hadj_u, hne_uc, by omega, by rw [hμu]; omega⟩
  have hbM : b ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
    have h' := congrArg μ₀.val hμab; rw [μ₀.prop a, h] at h'; exact hne_ab h'⟩
  have hτ_bp_V_a : ∀ x ∈ V, ¬ IsKBlockingPair G p.rank 1 τ x a := by
    intro x hx ⟨hadj, _, hbx, hba⟩
    have hge := (Finset.mem_filter.mp (hτH x hx)).2.2.1
    dsimp only at hge
    rw [hτout a haV] at hba
    have hlt_a : uA = a ∨ p.rank a x < p.rank a uA := by
      rcases huA with rfl | ⟨huM, hadj_u⟩
      · exact Or.inl rfl
      · have := hlt_m_u a uA haM huM hadj_u; exact Or.inr (by omega)
    have := hge.2.1 ⟨hadj, hlt_a⟩; omega
  have hτ_bp_V_b : ∀ x ∈ V, ¬ IsKBlockingPair G p.rank 1 τ x b := by
    intro x hx ⟨hadj, _, hbx, hbb⟩
    have hge := (Finset.mem_filter.mp (hτH x hx)).2.2.1
    dsimp only at hge
    rw [hτout b hbV] at hbb
    have hlt_b : uB = b ∨ p.rank b x < p.rank b uB := by
      rcases huB with rfl | ⟨huM, hadj_u⟩
      · exact Or.inl rfl
      · have := hlt_m_u b uB hbM huM hadj_u; exact Or.inr (by omega)
    have := hge.2.2 ⟨hadj, hlt_b⟩; omega
  have hτstab : IsKStable G p.rank 1 τ := by
    refine ⟨fun x => ?_, fun x y hbp => ?_⟩
    · by_cases hxV : x ∈ V
      · exact Or.inr (hHG x (τ.val x) (hτH x hxV))
      · rw [hτout x hxV]; exact hstab.1 x
    · by_cases hxV : x ∈ V <;> by_cases hyV : y ∈ V
      · obtain ⟨hadj, hne_xy, hbx, hby⟩ := hbp
        exact hτnb x hxV y hyV (hup x hxV y hyV hadj ⟨τ.val x, hτH x hxV, by omega⟩
          ⟨τ.val y, hτH y hyV, by omega⟩) ⟨hadj, hne_xy, hbx, hby⟩
      · by_cases hyM : y ∈ M
        · have hy_ab : y = a ∨ y = b := by
            by_contra h; push_neg at h
            exact hyV (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hyM⟩⟩)
          rcases hy_ab with hya | hyb
          · rw [hya] at hbp; exact hτ_bp_V_a x hxV hbp
          · rw [hyb] at hbp; exact hτ_bp_V_b x hxV hbp
        · obtain ⟨hadj, _, hbx, _⟩ := hbp
          have := (Finset.mem_filter.mp (hτH x hxV)).2.2.1.1 y hyM hadj; dsimp only at this; omega
      · have hbp' : IsKBlockingPair G p.rank 1 τ y x :=
          ⟨hbp.1.symm, fun h => hbp.2.1 (by rw [← h, τ.prop y]), hbp.2.2.2, hbp.2.2.1⟩
        by_cases hxM : x ∈ M
        · have hx_ab : x = a ∨ x = b := by
            by_contra h; push_neg at h
            exact hxV (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hxM⟩⟩)
          rcases hx_ab with hxa | hxb
          · rw [hxa] at hbp'; exact hτ_bp_V_a y hyV hbp'
          · rw [hxb] at hbp'; exact hτ_bp_V_b y hyV hbp'
        · obtain ⟨hadj, _, hby, _⟩ := hbp'
          have := (Finset.mem_filter.mp (hτH y hyV)).2.2.1.1 x hxM hadj; dsimp only at this; omega
      · obtain ⟨hadj, hne_xy, hbx, hby⟩ := hbp
        rw [hτout x hxV] at hbx hne_xy; rw [hτout y hyV] at hby
        exact hstab.2 x y ⟨hadj, hne_xy, hbx, hby⟩
  have hguard_side : ∀ c uC x : α, (c = a ∧ uC = uA ∨ c = b ∧ uC = uB) →
      (uC = c ∨ (uC ∉ M ∧ G.Adj c uC)) →
      τ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x c → p.rank x c < p.rank x (τ.val x) →
      uC ≠ c ∧ p.rank c uC < p.rank c x := by
    intro c uC x hcase huC hmx hxa hxb hadj hlt
    have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (stable_matched_iff hτstab hstab x).mp hmx⟩
    have hxV : x ∈ V := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxM⟩⟩
    have hge := (Finset.mem_filter.mp (hτH x hxV)).2.2.1
    dsimp only at hge
    have hnot : ¬ (uC = c ∨ p.rank c x < p.rank c uC) := fun hc => by
      rcases hcase with ⟨hce, hue⟩ | ⟨hce, hue⟩
      · rw [hce] at hadj hlt; rw [hce, hue] at hc; have := hge.2.1 ⟨hadj, hc⟩; omega
      · rw [hce] at hadj hlt; rw [hce, hue] at hc; have := hge.2.2 ⟨hadj, hc⟩; omega
    push_neg at hnot
    obtain ⟨huM, hadj_u⟩ := huC.resolve_left hnot.1
    have hne_ux : uC ≠ x := fun h => huM (h ▸ hxM)
    have hne_rk : p.rank c uC ≠ p.rank c x := fun hr =>
      hne_ux (p.rank_inj c uC x hadj_u hadj.symm hr)
    exact ⟨hnot.1, by omega⟩
  exact ⟨hτstab, hne_ab, hτa,
    huA.imp id (fun ⟨huM, ha⟩ => ⟨hτu uA huM, ha⟩),
    huB.imp id (fun ⟨huM, hb⟩ => ⟨hτu uB huM, hb⟩),
    fun x hmx hxa hxb hadj hlt => hguard_side a uA x (Or.inl ⟨rfl, rfl⟩) huA hmx hxa hxb hadj hlt,
    fun x hmx hxa hxb hadj hlt => hguard_side b uB x (Or.inr ⟨rfl, rfl⟩) huB hmx hxa hxb hadj hlt,
    huAt, huBt⟩

end Phase1Engine

section Phase1EndStatements

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Every strict roommates fragment set `S` is closed under every `1`-stable matching `μ`. -/
theorem strictRoommatesFragment_stable_closed {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {μ μ' : Matching α}
    (hS : IsStrictRoommatesFragmentInducedBy G p S μ) (hstab' : IsKStable G p.rank 1 μ') :
    ∀ x ∈ S, μ'.val x ∈ S := by
  have hSM : ∀ x ∈ S, μ'.val x ≠ x := fun x hx =>
    (stable_matched_iff hS.stable hstab' x).mp (hS.maps_closed x hx).1
  have hmem : ∀ u ∈ S, (u, μ.val u) ∈ prunedEdges G p S := fun u hu => by
    have hmu := hS.maps_closed u hu
    simp only [prunedEdges, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hu, hmu.2⟩, (hS.stable.1 u).resolve_left hmu.1,
      fun z haz hz => hS.dom u hu z haz hz,
      fun z haz hz => by simpa only [μ.prop u] using hS.dom (μ.val u) hmu.2 z haz hz⟩
  have hne : ∀ x ∈ S, ∃ y, (x, y) ∈ p1Fix p (prunedEdges G p S) := fun x hx =>
    ⟨μ.val x, p1Fix_preserves_matching hS.stable
      (fun u v h => (Finset.mem_filter.mp h).2.1)
      (fun u v h => by
        simp only [prunedEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, h.2.2.2, h.2.2.1⟩)
      hmem (fun u hu y hy _ => (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).2)
      (fun u hu => (hS.maps_closed u hu).2) x hx⟩
  exact (prunedEdges_reconstruct hstab' hSM hne).1

private theorem guarded_mem_p1Fix {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ μ' : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragmentSmall G p μ a b uA uB) (hstab' : IsKStable G p.rank 1 μ') :
    ∀ x ∈ ((matchedSet μ').erase a).erase b,
      (x, μ.val x) ∈ p1Fix p (guardEdges G p (matchedSet μ') a b uA uB) := by
  set M := matchedSet μ'; set V := (M.erase a).erase b
  have hμV : ∀ x ∈ V, μ.val x ∈ V := fun x hx => by
    have hxb := (Finset.mem_erase.mp hx).1
    have hxa := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxM := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    have hmx : μ.val x ≠ x := (stable_matched_iff hstab' hG.stable x).mp (Finset.mem_filter.mp hxM).2
    have hμxM : μ.val x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (stable_matched_iff hG.stable hstab' (μ.val x)).mp fun h => hmx (by rw [← h, μ.prop x])⟩
    have hne_a : μ.val x ≠ a := fun h => hxb (by rw [← hG.matched, ← h, μ.prop x])
    have hne_b : μ.val x ≠ b := fun h => hxa (by
      have := congrArg μ.val h; rw [μ.prop x, ← hG.matched, μ.prop a] at this; exact this)
    exact Finset.mem_erase.mpr ⟨hne_b, Finset.mem_erase.mpr ⟨hne_a, hμxM⟩⟩
  have hgood : ∀ x ∈ V, guardGoodEnd G p M a b uA uB x (μ.val x) := fun x hx => by
    have hxb := (Finset.mem_erase.mp hx).1
    have hxa := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxM := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    have hmx : μ.val x ≠ x := (stable_matched_iff hstab' hG.stable x).mp (Finset.mem_filter.mp hxM).2
    have hadj_x : G.Adj x (μ.val x) := (hG.stable.1 x).resolve_left hmx
    have hμxV := hμV x hx
    refine ⟨fun u hu hadj_u => ?_, fun ⟨hadj_a, hcond⟩ => ?_, fun ⟨hadj_b, hcond⟩ => ?_⟩
    · have hμu : μ.val u = u := by
        by_contra hmu; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (stable_matched_iff hG.stable hstab' u).mp hmu⟩)
      have hne_u : μ.val x ≠ u := fun h => hu (h ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hμxV).2).2)
      have hne_rk : p.rank x (μ.val x) ≠ p.rank x u := fun hr =>
        hne_u (p.rank_inj x (μ.val x) u hadj_x hadj_u hr)
      have hlt_u : p.rank u x < p.rank u u := p.rank_lt_self hadj_u.symm
      by_contra hge; push_neg at hge
      exact hG.stable.2 x u ⟨hadj_u, hne_u, by omega, by rw [hμu]; omega⟩
    · have hne_a : μ.val x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hμxV).2).1
      have hne_rk : p.rank x (μ.val x) ≠ p.rank x a := fun hr =>
        hne_a (p.rank_inj x (μ.val x) a hadj_x hadj_a hr)
      by_contra hge; push_neg at hge
      have ⟨h1, h2⟩ := hG.a_guarded x hmx hxa hxb hadj_a (by omega)
      rcases hcond with rfl | hlt; · exact h1 rfl
      · omega
    · have hne_b : μ.val x ≠ b := (Finset.mem_erase.mp hμxV).1
      have hne_rk : p.rank x (μ.val x) ≠ p.rank x b := fun hr =>
        hne_b (p.rank_inj x (μ.val x) b hadj_x hadj_b hr)
      by_contra hge; push_neg at hge
      have ⟨h1, h2⟩ := hG.b_guarded x hmx hxa hxb hadj_b (by omega)
      rcases hcond with rfl | hlt; · exact h1 rfl
      · omega
  have hmem : ∀ x ∈ V, (x, μ.val x) ∈ guardEdges G p M a b uA uB := fun x hx => by
    have hmx : μ.val x ≠ x := (stable_matched_iff hstab' hG.stable x).mp
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2
    simp only [guardEdges, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hx, hμV x hx⟩, (hG.stable.1 x).resolve_left hmx, hgood x hx, ?_⟩
    have := hgood (μ.val x) (hμV x hx); rwa [μ.prop x] at this
  exact p1Fix_preserves_matching hG.stable (fun u v h => (Finset.mem_filter.mp h).2.1)
    (fun u v h => by
      simp only [guardEdges, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, h.2.2.2, h.2.2.1⟩)
    hmem (fun _ _ y hy _ => (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).2) hμV

/-- For every guarded roommates fragment pair `{x, y}`, every `1`-stable matching matches `x`
with `y` (neither `x` nor `y` is non-fixed). -/
theorem guardedRoommatesFragment_pair_fixed {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ μ' : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragmentSmall G p μ a b uA uB) (hstab' : IsKStable G p.rank 1 μ') :
    μ'.val a = b := by
  have haM : a ∈ matchedSet μ' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (stable_matched_iff hG.stable hstab' a).mp (by rw [hG.matched]; exact hG.ne_pair.symm)⟩
  have huA : uA = a ∨ (uA ∉ matchedSet μ' ∧ G.Adj a uA) :=
    hG.uA_guard.imp id fun ⟨h1, h2⟩ => ⟨fun hm =>
      (stable_matched_iff hstab' hG.stable uA).mp (Finset.mem_filter.mp hm).2 h1, h2⟩
  have huB : uB = b ∨ (uB ∉ matchedSet μ' ∧ G.Adj b uB) :=
    hG.uB_guard.imp id fun ⟨h1, h2⟩ => ⟨fun hm =>
      (stable_matched_iff hstab' hG.stable uB).mp (Finset.mem_filter.mp hm).2 h1, h2⟩
  exact (guardEdges_reconstruct hstab' haM hG.ne_pair huA huB
    (fun x hx => ⟨μ.val x, guarded_mem_p1Fix hG hstab' x hx⟩)).1

/-- Given any single `1`-stable matching `μ₀` and the non-fixed agent set `NF`,
`HasStrictBlockedSubmatching G p` holds iff `hasStrictPhase1Bool G p μ₀ NF = true`. -/
theorem hasStrictBlockedSubmatching_iff_phase1Bool {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₀ : Matching α} (hstab : IsKStable G p.rank 1 μ₀)
    {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    HasStrictBlockedSubmatching G p ↔ hasStrictPhase1Bool G p μ₀ NF = true := by
  rw [← hasNontrivialStrictRoommatesFragment_iff_strictBlockedSubmatching p]
  simp only [hasStrictPhase1Bool, decide_eq_true_eq]
  constructor
  · rintro ⟨T, ⟨μ, hT⟩, hnt⟩
    obtain ⟨vStar, hmv, hvT⟩ := hT.proper_matched
    have hvM : vStar ∈ matchedSet μ₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (stable_matched_iff hT.stable hstab vStar).mp hmv⟩
    have hTsub : T ⊆ (matchedSet μ₀).erase vStar := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => hvT (heq ▸ hx),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (stable_matched_iff hT.stable hstab x).mp (hT.maps_closed x hx).1⟩⟩
    have hex : ∃ x₀ ∈ T, IsNonFixed G p x₀ := by
      by_contra hall; push_neg at hall
      exact hnt fun μ₁ μ₂ h1 h2 x hx => by
        by_contra hne; exact hall x hx ⟨μ₁, μ₂, h1, h2, hne⟩
    obtain ⟨x₀, hx₀T, hnf₀⟩ := hex
    exact ⟨vStar, hvM, x₀, strictPhase1Iter_preserves hT (matchedSet μ₀).card _ hTsub hx₀T,
      (hNF x₀).mpr hnf₀⟩
  · rintro ⟨vStar, hvM, x₀, hx₀S, hx₀NF⟩
    set S := strictPhase1Iter G p (matchedSet μ₀).card ((matchedSet μ₀).erase vStar)
    have hSsub : S ⊆ (matchedSet μ₀).erase vStar := strictPhase1Iter_subset p _ _
    have hfp : strictPhase1Step G p S = S :=
      strictPhase1Iter_fp p (matchedSet μ₀).card ((matchedSet μ₀).erase vStar)
        (Finset.card_erase_le)
    have hSM : ∀ x ∈ S, μ₀.val x ≠ x := fun x hx =>
      (Finset.mem_filter.mp (Finset.mem_erase.mp (hSsub hx)).2).2
    have hne : ∀ x ∈ S, ∃ y, (x, y) ∈ p1Fix p (prunedEdges G p S) := fun x hx => by
      have hx' : x ∈ strictPhase1Step G p S := hfp.symm ▸ hx
      obtain ⟨y, _, hxy⟩ := (Finset.mem_filter.mp hx').2
      exact ⟨y, hxy⟩
    obtain ⟨_, τ, hτstab, hτcl, hτdom⟩ := prunedEdges_reconstruct hstab hSM hne
    have hvτ : τ.val vStar ≠ vStar :=
      (stable_matched_iff hstab hτstab vStar).mp (Finset.mem_filter.mp hvM).2
    have hvS : vStar ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
    refine ⟨S, ⟨τ, ⟨hτstab, ⟨x₀, hx₀S⟩, ⟨vStar, hvτ, hvS⟩, hτcl, hτdom⟩⟩, fun htriv => ?_⟩
    obtain ⟨μ₁, μ₂, h1, h2, hdiff⟩ := (hNF x₀).mp hx₀NF
    exact hdiff (htriv μ₁ μ₂ h1 h2 x₀ hx₀S)

/-- Given any single `1`-stable matching `μ₀` and the non-fixed agent set `NF`,
`HasUniqueBlockingPred G p` holds iff `hasGuardedPhase1Bool G p μ₀ NF = true`. -/
theorem hasUniqueBlockingPred_iff_phase1Bool {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₀ : Matching α} (hstab : IsKStable G p.rank 1 μ₀)
    {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    HasUniqueBlockingPred G p ↔ hasGuardedPhase1Bool G p μ₀ NF = true := by
  rw [← hasNontrivialGuardedRoommatesFragment_iff p,
    hasNontrivialGuardedRoommatesFragment_iff_small p]
  simp only [hasGuardedPhase1Bool, guardPairOkBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨μ, μ₂, a, b, uA, uB, hG, h2, x, _, _, _, hdiff⟩
    have hμ₀ab : μ₀.val a = b := guardedRoommatesFragment_pair_fixed hG hstab
    have haM : a ∈ matchedSet μ₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [hμ₀ab]; exact hG.ne_pair.symm⟩
    have haNF : a ∉ NF := fun h => by
      obtain ⟨μ₁, μ₃, h1, h3, hne⟩ := (hNF a).mp h
      exact hne ((guardedRoommatesFragment_pair_fixed hG h1).trans
        (guardedRoommatesFragment_pair_fixed hG h3).symm)
    refine ⟨⟨x, (hNF x).mpr ⟨μ₂, μ, h2, hG.stable, hdiff⟩⟩, a, haM, haNF, uA, uB, ?_⟩
    rw [hμ₀ab]
    have huA : uA = a ∨ (uA ∉ matchedSet μ₀ ∧ G.Adj a uA) :=
      hG.uA_guard.imp id fun ⟨h1, h2⟩ => ⟨fun hm =>
        (stable_matched_iff hstab hG.stable uA).mp (Finset.mem_filter.mp hm).2 h1, h2⟩
    have huB : uB = b ∨ (uB ∉ matchedSet μ₀ ∧ G.Adj b uB) :=
      hG.uB_guard.imp id fun ⟨h1, h2⟩ => ⟨fun hm =>
        (stable_matched_iff hstab hG.stable uB).mp (Finset.mem_filter.mp hm).2 h1, h2⟩
    refine ⟨⟨⟨⟨huA, huB⟩, hG.uA_tri⟩, hG.uB_tri⟩, fun y hy => ?_⟩
    have hmem := guarded_mem_p1Fix hG hstab y hy
    have hy' := (Finset.mem_product.mp (Finset.mem_filter.mp (p1Fix_subset p _ hmem)).1).2
    exact ⟨μ.val y, hy', hmem⟩
  · rintro ⟨⟨x, hxNF⟩, a, haM, haNF, uA, uB, ⟨⟨⟨⟨huA, huB⟩, huAt⟩, huBt⟩, hne⟩⟩
    have hne_ab : a ≠ μ₀.val a := (Finset.mem_filter.mp haM).2.symm
    obtain ⟨_, hτex⟩ := guardEdges_reconstruct hstab haM hne_ab huA huB
      (fun y hy => by obtain ⟨z, _, hyz⟩ := hne y hy; exact ⟨z, hyz⟩)
    obtain ⟨τ, hG⟩ := hτex huAt huBt
    obtain ⟨μ₁, μ₂, h1, h2, hdiff⟩ := (hNF x).mp hxNF
    have hxa : x ≠ a := fun h => haNF (h ▸ hxNF)
    have hxb : x ≠ μ₀.val a := fun h => by
      have h1a : μ₁.val a = μ₀.val a := by
        by_contra hne'; exact haNF ((hNF a).mpr ⟨μ₁, μ₀, h1, hstab, hne'⟩)
      have h2a : μ₂.val a = μ₀.val a := by
        by_contra hne'; exact haNF ((hNF a).mpr ⟨μ₂, μ₀, h2, hstab, hne'⟩)
      have h1x : μ₁.val x = a := by rw [h, ← h1a, μ₁.prop a]
      have h2x : μ₂.val x = a := by rw [h, ← h2a, μ₂.prop a]
      exact hdiff (h1x.trans h2x.symm)
    have hmx : τ.val x ≠ x := by
      intro heq
      have h1x : μ₁.val x = x := not_not.mp fun h => ((stable_matched_iff h1 hG.stable x).mp h) heq
      have h2x : μ₂.val x = x := not_not.mp fun h => ((stable_matched_iff h2 hG.stable x).mp h) heq
      exact hdiff (h1x.trans h2x.symm)
    by_cases h1eq : μ₁.val x = τ.val x
    · exact ⟨τ, μ₂, a, μ₀.val a, uA, uB, hG, h2, x, hmx, hxa, hxb, fun h => hdiff (h1eq.trans h.symm)⟩
    · exact ⟨τ, μ₁, a, μ₀.val a, uA, uB, hG, h1, x, hmx, hxa, hxb, h1eq⟩

/-- Given any single `1`-stable matching `μ₀` and the non-fixed agent set `NF`,
`HasRoommatesFragment G p` holds iff `hasRoommatesFragmentPhase1Bool G p μ₀ NF = true`. -/
theorem hasRoommatesFragment_iff_phase1Bool {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₀ : Matching α} (hstab : IsKStable G p.rank 1 μ₀)
    {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    HasRoommatesFragment G p ↔ hasRoommatesFragmentPhase1Bool G p μ₀ NF = true := by
  rw [HasRoommatesFragment, hasNontrivialStrictRoommatesFragment_iff_strictBlockedSubmatching p,
    hasNontrivialGuardedRoommatesFragment_iff p,
    hasStrictBlockedSubmatching_iff_phase1Bool p hstab hNF,
    hasUniqueBlockingPred_iff_phase1Bool p hstab hNF,
    hasRoommatesFragmentPhase1Bool, Bool.or_eq_true]

/-- `hasRoommatesFragmentPhase1Bool` returns the same Boolean at every `1`-stable matching `μ₁`
and `μ₂` of the same preference profile. -/
theorem hasRoommatesFragmentPhase1Bool_eq_of_stable {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₁ μ₂ : Matching α}
    (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂)
    {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    hasRoommatesFragmentPhase1Bool G p μ₁ NF = hasRoommatesFragmentPhase1Bool G p μ₂ NF :=
  Bool.eq_iff_iff.mpr
    ((hasRoommatesFragment_iff_phase1Bool p h1 hNF).symm.trans
      (hasRoommatesFragment_iff_phase1Bool p h2 hNF))

end Phase1EndStatements

end Roommates.Convergence.RoommatesTest
