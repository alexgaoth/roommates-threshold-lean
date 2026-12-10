import Convergence.Defs
import Convergence.BipartiteK1TargetCore
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

/-!
# Family of 2-colored instances needing 3 * r + 1 moves to a stable target: definitions

## What is known
- E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability in the roommate problem"
  (working paper, revised April 2003): when a stable matching exists, some stable matching is
  reached from each matching (Theorem 1); not each stable matching need be reached (end of
  Section 2, with a marriage example of 3 men and 3 women whose lists are not complete).
- M. Hoefer and L. Wagner, "Matching dynamics with constraints" (`arXiv:1409.4304`; Theorem 3
  in the numbers of its PDF): to decide whether a given stable matching is reached is
  NP-complete; no bound on the least number of moves to a matching that is reached is given
  there.
- H. Ackermann, P. W. Goldberg, V. S. Mirrokni, H. Röglin and B. Vöcking, "Uncoordinated
  two-sided matching markets" (Theorems 2 and 6), and K. Rudov, "Fragile stable matchings"
  (`arXiv:2403.12183`, Theorem 2): exponential lower bounds for the number of steps of RANDOM
  sequences of moves; these are not bounds on the least number of moves.
- Upper bounds in this library:
  * `Convergence.TargetLinearCore`
    (`Roommates.Convergence.TargetLinear.kReachable_linear_of_submatching_kStable`): on each finite
    graph, from each submatching `μ₀` of a `1`-stable matching `μ₁` to each `1`-stable matching `μ`
    that is reached, at most `2 * Fintype.card α` moves.
  * `Convergence.TargetLinear` (`kReachable_linear_of_universal_kStable` and
    `kReachable_linear_of_universal_kStable_of_two_coloring`): when each acceptable matching that
    is not stable reaches `μ`, at most `3 * Fintype.card α + 5` moves (at most
    `3 * Fintype.card α + 1` on 2-colored graphs).
  * `Convergence.BipartiteK1Target` (`kReachable_short_of_submatching_kStable`): the quadratic
    upper bound for submatching starts.
- Where this family comes from: it was found by computation in a check of the linear upper
  bounds of this library (a cycle of length `2 * r`, a cycle of length 4 and a bridge, on
  `2 * r + 4` vertices); it is not from a paper. No earlier lower bound above `n` on the least
  number of moves from a submatching of a `1`-stable matching to a given `1`-stable matching
  that is reached was found in a search made for this file (not in Lean).

## What is in Lean
- For every `r ≥ 2`, this file defines the 2-colored acceptability graph `G r hr` on
  `2 * r + 4` vertices (`V r`, with `card_V` and `color_valid`), the strict preference profile
  `profile r hr`, the `1`-stable matchings `mu1 r` and `mu r hr` (`mu1_isKStable`,
  `mu_isKStable`), the acceptable unstable submatching `mu0 r hr` of `mu1 r`
  (`mu0_isSubmatching`, `mu0_isAcceptable`, `mu0_not_isKStable`), and an explicit
  `(3 * r + 1)`-step `1`-blocking dynamics from `mu0 r hr` to `mu r hr` (`mu0_to_mu_exact`,
  `mu0_kReachable_mu`).

## What is not in Lean
- The lower bound `3 * r + 1 ≤ h` for every `1`-blocking dynamics from `mu0 r hr` to `mu r hr`
  is proved in the companion file `Convergence.TargetLower`, not in this file.
- The best asymptotic constant between `3 / 2` and `2` for worst-case shortest `1`-blocking
  paths from a submatching of a `1`-stable matching to a reachable `1`-stable target.
- Lower bounds for starting matchings that are not submatchings of a `1`-stable matching, or a
  Lean proof that `mu r hr` is universally reachable from every acceptable unstable matching in
  this family.
- Complete preference lists, weak preferences (ties), higher thresholds `k ≥ 2`, and
  best-blocking-pair dynamics.

## Limits
- Applies to strict incomplete-list preferences (`GraphProfile`, maximum degree 3), even vertex
  counts `n = 2 * r + 4` (`r ≥ 2`), and ordinary blocking-pair stability (`k = 1`).
- Fixes one explicit 2-colored family, one submatching start `mu0 r hr`, and one `1`-stable
  target `mu r hr`; no lower bound for complete-list instances or arbitrary starts is claimed
  here.
-/

namespace Roommates.Convergence.TargetLower

/-- Vertices of the family on `2 * r + 4` agents: a `2 * r`-cycle (`m i`, `w i`) and a
4-cycle (`a0`, `a1`, `b0`, `b1`). -/
inductive V (r : ℕ) where
  | m (i : Fin r)
  | w (i : Fin r)
  | a0
  | a1
  | b0
  | b1
  deriving DecidableEq, Repr

/-- Equivalence `V r ≃ (Fin r ⊕ Fin r) ⊕ Fin 4`, used to endow `V r` with `Fintype`. -/
def equivSum (r : ℕ) : V r ≃ (Fin r ⊕ Fin r) ⊕ Fin 4 where
  toFun
    | .m i => Sum.inl (Sum.inl i)
    | .w i => Sum.inl (Sum.inr i)
    | .a0 => Sum.inr 0
    | .a1 => Sum.inr 1
    | .b0 => Sum.inr 2
    | .b1 => Sum.inr 3
  invFun
    | Sum.inl (Sum.inl i) => .m i
    | Sum.inl (Sum.inr i) => .w i
    | Sum.inr ⟨0, _⟩ => .a0
    | Sum.inr ⟨1, _⟩ => .a1
    | Sum.inr ⟨2, _⟩ => .b0
    | Sum.inr ⟨3, _⟩ => .b1
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (i | i) | ⟨k, hk⟩
    · rfl
    · rfl
    · match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl

instance instFintypeV (r : ℕ) : Fintype (V r) :=
  Fintype.ofEquiv _ (equivSum r).symm

theorem card_V (r : ℕ) : Fintype.card (V r) = 2 * r + 4 := by
  rw [Fintype.card_congr (equivSum r)]
  simp [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Index `0` in `Fin r` for `r ≥ 2`. -/
def zeroIdx {r : ℕ} (hr : 2 ≤ r) : Fin r := ⟨0, by omega⟩

/-- Index `r - 1` in `Fin r` for `r ≥ 2`. -/
def lastIdx {r : ℕ} (hr : 2 ≤ r) : Fin r := ⟨r - 1, by omega⟩

/-- Cyclic successor in `Fin r`. -/
def nextIdx {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : Fin r :=
  ⟨if i.val + 1 < r then i.val + 1 else 0, by split_ifs <;> omega⟩

/-- Cyclic predecessor in `Fin r`. -/
def prevIdx {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : Fin r :=
  ⟨if i.val = 0 then r - 1 else i.val - 1, by split_ifs <;> omega⟩

private theorem prevIdx_nextIdx {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    prevIdx hr (nextIdx hr i) = i := by
  have hi := i.isLt; ext; by_cases h : i.val + 1 < r
  · simp [prevIdx, nextIdx, h]
  · simp [prevIdx, nextIdx, h]; omega

private theorem nextIdx_prevIdx {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    nextIdx hr (prevIdx hr i) = i := by
  have hi := i.isLt; ext; by_cases h : i.val = 0
  · simp [prevIdx, nextIdx, h]; omega
  · simp [prevIdx, nextIdx, h]; split_ifs <;> omega

private theorem prevIdx_ne {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    prevIdx hr i ≠ i := by
  have hi := i.isLt; intro h; have hv := congrArg Fin.val h; dsimp [prevIdx] at hv; split_ifs at hv <;> omega

private theorem nextIdx_ne {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    nextIdx hr i ≠ i := by
  have hi := i.isLt; intro h; have hv := congrArg Fin.val h; dsimp [nextIdx] at hv; split_ifs at hv <;> omega

private theorem prevIdx_eq_iff {r : ℕ} (hr : 2 ≤ r) (i j : Fin r) :
    j = prevIdx hr i ↔ i = nextIdx hr j := by
  constructor <;> intro h <;> subst h
  · exact (nextIdx_prevIdx hr i).symm
  · exact (prevIdx_nextIdx hr j).symm

/-- Proper 2-coloring of `G r hr`: men have color `false`, women have color `true`. -/
def color (r : ℕ) : V r → Bool
  | .m _ => false
  | .w _ => true
  | .a0 => false
  | .a1 => false
  | .b0 => true
  | .b1 => true

/-- Adjacency predicate of the acceptability graph `G r hr`. -/
def adj {r : ℕ} (hr : 2 ≤ r) : V r → V r → Prop
  | .m i, .w j => j = i ∨ j = prevIdx hr i
  | .w j, .m i => j = i ∨ j = prevIdx hr i
  | .m i, .b0 => i = lastIdx hr
  | .b0, .m i => i = lastIdx hr
  | .a0, .b0 | .b0, .a0 | .a0, .b1 | .b1, .a0 => True
  | .a1, .b0 | .b0, .a1 | .a1, .b1 | .b1, .a1 => True
  | _, _ => False

instance instDecidableRelAdj {r : ℕ} (hr : 2 ≤ r) : DecidableRel (adj hr) := by
  intro u v; cases u <;> cases v <;> dsimp [adj] <;> infer_instance

/-- The 2-colored acceptability graph on `2 * r + 4` vertices: a `2 * r`-cycle, a 4-cycle,
and the bridge `{m (lastIdx hr), b0}`. -/
def G (r : ℕ) (hr : 2 ≤ r) : SimpleGraph (V r) where
  Adj := adj hr
  symm u v h := by cases u <;> cases v <;> exact h
  loopless u h := by cases u <;> simp [adj] at h

instance instDecidableRelGAdj (r : ℕ) (hr : 2 ≤ r) : DecidableRel (G r hr).Adj :=
  instDecidableRelAdj hr

theorem color_valid {r : ℕ} (hr : 2 ≤ r) :
    ∀ u v : V r, (G r hr).Adj u v → color r u ≠ color r v := by
  intro u v h; cases u <;> cases v <;> simp [G, adj, color] at h ⊢

/-- Strict preference ranking on `G r hr` (rank 1 = best, self = deg + 1). -/
def rankFun {r : ℕ} (hr : 2 ≤ r) : V r → V r → ℕ
  | .m i, .w j => if j = prevIdx hr i then 1 else if j = i then 2 else 0
  | .m i, .b0 => if i = lastIdx hr then 3 else 0
  | .m i, .m i' => if i' = i then (if i = lastIdx hr then 4 else 3) else 0
  | .w j, .m i => if i = j then 1 else if i = nextIdx hr j then 2 else 0
  | .w j, .w j' => if j' = j then 3 else 0
  | .a0, .b0 => 1
  | .a0, .b1 => 2
  | .a0, .a0 => 3
  | .a1, .b1 => 1
  | .a1, .b0 => 2
  | .a1, .a1 => 3
  | .b0, .a1 => 1
  | .b0, .m i => if i = lastIdx hr then 2 else 0
  | .b0, .a0 => 3
  | .b0, .b0 => 4
  | .b1, .a0 => 1
  | .b1, .a1 => 2
  | .b1, .b1 => 3
  | _, _ => 0

/-- Strict `GraphProfile` on `G r hr`. -/
def profile (r : ℕ) (hr : 2 ≤ r) : GraphProfile (G r hr) :=
  GraphProfile.ofSurj (rankFun hr)
    (fun u => by cases u <;> dsimp [rankFun] <;> (try split_ifs) <;> omega)
    (fun u v h => by
      cases u <;> cases v <;> simp only [G, adj, rankFun] at h ⊢
      · rcases h with rfl | rfl <;> (try split_ifs) <;> omega
      · subst h; simp
      · rcases h with rfl | rfl
        · simp
        · rw [if_neg (prevIdx_ne hr _).symm, if_pos ((prevIdx_eq_iff hr _ _).mp rfl)]; omega
      · omega
      · omega
      · omega
      · omega
      · subst h; simp
      · omega
      · omega
      · omega
      · omega)
    (fun u v h => by
      cases u <;> cases v <;> simp only [G, adj, rankFun] at h ⊢
      · rcases h with rfl | rfl <;> (try split_ifs) <;> omega
      · subst h; simp
      · rcases h with rfl | rfl <;> (try split_ifs) <;> omega
      · omega
      · omega
      · omega
      · omega
      · subst h; simp
      · omega
      · omega
      · omega
      · omega)
    (fun u v v' hv hv' heq => by
      cases u with
      | m i =>
        cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq
        · rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
          · rfl
          · simp [(prevIdx_ne hr _).symm] at heq
          · simp [(prevIdx_ne hr _).symm] at heq
          · rfl
        · subst hv'; rcases hv with rfl | rfl <;> simp [(prevIdx_ne hr _).symm] at heq
        · subst hv; rcases hv' with rfl | rfl <;> simp [(prevIdx_ne hr _).symm] at heq
        · rfl
      | w j =>
        cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq
        · rw [prevIdx_eq_iff hr] at hv hv'
          rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
          · rfl
          · simp [nextIdx_ne hr j] at heq
          · simp [nextIdx_ne hr j] at heq
          · rfl
      | a0 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega
      | a1 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega
      | b0 =>
        cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq
        · subst hv hv'; rfl
        · subst hv; simp at heq
        · subst hv; simp at heq
        · subst hv'; simp at heq
        · rfl
        · omega
        · subst hv'; simp at heq
        · omega
        · rfl
      | b1 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega)
    (fun u k h1 hlt => by
      cases u with
      | m i =>
        dsimp [rankFun] at hlt
        by_cases hil : i = lastIdx hr
        · rw [if_pos rfl, if_pos hil] at hlt
          match k, h1, hlt with
          | 1, _, _ => exact ⟨.w (prevIdx hr i), Or.inr rfl, by simp [rankFun]⟩
          | 2, _, _ => exact ⟨.w i, Or.inl rfl, by simp [rankFun, (prevIdx_ne hr i).symm]⟩
          | 3, _, _ => exact ⟨.b0, hil, by simp [rankFun, hil]⟩
        · rw [if_pos rfl, if_neg hil] at hlt
          match k, h1, hlt with
          | 1, _, _ => exact ⟨.w (prevIdx hr i), Or.inr rfl, by simp [rankFun]⟩
          | 2, _, _ => exact ⟨.w i, Or.inl rfl, by simp [rankFun, (prevIdx_ne hr i).symm]⟩
      | w j =>
        dsimp [rankFun] at hlt; rw [if_pos rfl] at hlt
        match k, h1, hlt with
        | 1, _, _ => exact ⟨.m j, Or.inl rfl, by simp [rankFun]⟩
        | 2, _, _ =>
          exact ⟨.m (nextIdx hr j), Or.inr (prevIdx_nextIdx hr j).symm,
            by simp [rankFun, nextIdx_ne hr j]⟩
      | a0 =>
        dsimp [rankFun] at hlt
        match k, h1, hlt with
        | 1, _, _ => exact ⟨.b0, trivial, rfl⟩
        | 2, _, _ => exact ⟨.b1, trivial, rfl⟩
      | a1 =>
        dsimp [rankFun] at hlt
        match k, h1, hlt with
        | 1, _, _ => exact ⟨.b1, trivial, rfl⟩
        | 2, _, _ => exact ⟨.b0, trivial, rfl⟩
      | b0 =>
        dsimp [rankFun] at hlt
        match k, h1, hlt with
        | 1, _, _ => exact ⟨.a1, trivial, rfl⟩
        | 2, _, _ => exact ⟨.m (lastIdx hr), rfl, by simp [rankFun]⟩
        | 3, _, _ => exact ⟨.a0, trivial, rfl⟩
      | b1 =>
        dsimp [rankFun] at hlt
        match k, h1, hlt with
        | 1, _, _ => exact ⟨.a0, trivial, rfl⟩
        | 2, _, _ => exact ⟨.a1, trivial, rfl⟩)

/-- The `1`-stable matching `μ₁`: `(m i, w i)` on C1 and `(a0, b0), (a1, b1)` on C2. -/
def mu1Fun (r : ℕ) : V r → V r
  | .m i => .w i
  | .w i => .m i
  | .a0 => .b0
  | .b0 => .a0
  | .a1 => .b1
  | .b1 => .a1

private theorem mu1Fun_involutive (r : ℕ) : Function.Involutive (mu1Fun r) := by
  intro x; cases x <;> rfl

def mu1 (r : ℕ) : Matching (V r) :=
  ⟨(mu1Fun_involutive r).toPerm _, mu1Fun_involutive r⟩

@[simp] theorem mu1_apply (r : ℕ) (x : V r) : (mu1 r).val x = mu1Fun r x := rfl

/-- The target `1`-stable matching `μ`: `(m i, w (prevIdx hr i))` on C1 and
`(a0, b1), (a1, b0)` on C2. -/
def muFun {r : ℕ} (hr : 2 ≤ r) : V r → V r
  | .m i => .w (prevIdx hr i)
  | .w j => .m (nextIdx hr j)
  | .a0 => .b1
  | .b1 => .a0
  | .a1 => .b0
  | .b0 => .a1

private theorem muFun_involutive {r : ℕ} (hr : 2 ≤ r) : Function.Involutive (muFun hr) := by
  intro x; cases x <;> simp [muFun, nextIdx_prevIdx hr, prevIdx_nextIdx hr]

def mu (r : ℕ) (hr : 2 ≤ r) : Matching (V r) :=
  ⟨(muFun_involutive hr).toPerm _, muFun_involutive hr⟩

@[simp] theorem mu_apply {r : ℕ} (hr : 2 ≤ r) (x : V r) : (mu r hr).val x = muFun hr x := rfl

/-- The start matching `μ₀`: `μ₁` with edge `(m 0, w 0)` removed. -/
def mu0Fun {r : ℕ} (hr : 2 ≤ r) : V r → V r
  | .m i => if i = zeroIdx hr then .m i else .w i
  | .w i => if i = zeroIdx hr then .w i else .m i
  | .a0 => .b0
  | .b0 => .a0
  | .a1 => .b1
  | .b1 => .a1

private theorem mu0Fun_involutive {r : ℕ} (hr : 2 ≤ r) : Function.Involutive (mu0Fun hr) := by
  intro x; cases x <;> dsimp [mu0Fun] <;> (try split_ifs <;> simp [*])

def mu0 (r : ℕ) (hr : 2 ≤ r) : Matching (V r) :=
  ⟨(mu0Fun_involutive hr).toPerm _, mu0Fun_involutive hr⟩

@[simp] theorem mu0_apply {r : ℕ} (hr : 2 ≤ r) (x : V r) : (mu0 r hr).val x = mu0Fun hr x := rfl

theorem mu1_isKStable {r : ℕ} (hr : 2 ≤ r) :
    IsKStable (G r hr) (profile r hr).rank 1 (mu1 r) := by
  refine ⟨fun u => by cases u <;> right <;> simp [G, adj, mu1Fun], fun u v hb => ?_⟩
  rcases hb with ⟨hadj, _, hu, hv⟩
  cases u <;> cases v <;> simp only [G, adj, profile, GraphProfile.ofSurj,
    mu1_apply, mu1Fun, rankFun] at hadj hu hv
  · rcases hadj with rfl | rfl <;> simp [(prevIdx_ne hr _).symm, nextIdx_prevIdx hr] at hu hv
  · subst hadj; simp [(prevIdx_ne hr _).symm] at hu
  · rcases hadj with rfl | rfl <;> simp [(prevIdx_ne hr _).symm, nextIdx_prevIdx hr] at hu
  · omega
  · omega
  · omega
  · omega
  · subst hadj; simp [(prevIdx_ne hr _).symm] at hv
  · omega
  · omega
  · omega
  · omega

theorem mu_isKStable {r : ℕ} (hr : 2 ≤ r) :
    IsKStable (G r hr) (profile r hr).rank 1 (mu r hr) := by
  refine ⟨fun u => by cases u <;> right <;> simp [G, adj, muFun, prevIdx_nextIdx hr],
    fun u v hb => ?_⟩
  rcases hb with ⟨hadj, _, hu, hv⟩
  cases u <;> cases v <;> simp only [G, adj, profile, GraphProfile.ofSurj,
    mu_apply, muFun, rankFun] at hadj hu hv
  · rcases hadj with rfl | rfl <;> simp [(prevIdx_ne hr _).symm] at hu
  · subst hadj; simp at hu
  · rcases hadj with rfl | rfl <;> simp [(prevIdx_ne hr _).symm] at hv
  · omega
  · omega
  · omega
  · omega
  · subst hadj; simp at hv
  · omega
  · omega
  · omega
  · omega

theorem mu0_isSubmatching {r : ℕ} (hr : 2 ≤ r) :
    BipartiteK1Target.IsSubmatching (mu0 r hr) (mu1 r) := by
  intro u hu
  cases u <;> simp only [mu0_apply, mu0Fun, mu1_apply, mu1Fun] at hu ⊢
  · split_ifs at hu ⊢
    · exact absurd rfl hu
    · rfl
  · split_ifs at hu ⊢
    · exact absurd rfl hu
    · rfl

theorem mu0_isAcceptable {r : ℕ} (hr : 2 ≤ r) :
    IsAcceptable (G r hr) (mu0 r hr) := by
  intro u
  cases u <;> simp only [G, adj, mu0_apply, mu0Fun]
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr trivial
  · exact Or.inr trivial
  · exact Or.inr trivial
  · exact Or.inr trivial

theorem mu0_not_isKStable {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsKStable (G r hr) (profile r hr).rank 1 (mu0 r hr) := by
  intro hst
  let i1 : Fin r := ⟨1, by omega⟩
  have h10 : i1 ≠ zeroIdx hr := by intro h; have := congrArg Fin.val h; simp [i1, zeroIdx] at this
  have hp1 : prevIdx hr i1 = zeroIdx hr := by ext; simp [prevIdx, i1, zeroIdx]
  have hn0 : nextIdx hr (zeroIdx hr) = i1 := by
    rw [← hp1, nextIdx_prevIdx hr]
  refine hst.2 (.m i1) (.w (zeroIdx hr)) ⟨Or.inr hp1.symm, ?_, ?_, ?_⟩
  · simp [mu0Fun, h10]
  · simp [profile, GraphProfile.ofSurj, rankFun, mu0Fun, h10, hp1]
  · simp [profile, GraphProfile.ofSurj, rankFun, mu0Fun, hn0, h10]

private def KReachIn {r : ℕ} (hr : 2 ≤ r) (h : ℕ) (M₁ M₂ : Matching (V r)) : Prop :=
  ∃ σ : Fin (h + 1) → Matching (V r),
    IsKDynamics (G r hr) (profile r hr).rank 1 σ ∧ σ 0 = M₁ ∧ σ (Fin.last h) = M₂

private theorem kReachIn_zero {r : ℕ} (hr : 2 ≤ r) {M : Matching (V r)}
    (hacc : IsAcceptable (G r hr) M) : KReachIn hr 0 M M :=
  ⟨fun _ => M, ⟨hacc, fun t => Fin.elim0 t⟩, rfl, rfl⟩

private theorem kReachIn_snoc {r : ℕ} (hr : 2 ≤ r) {h : ℕ} {M₁ M₂ M₃ : Matching (V r)}
    (hrch : KReachIn hr h M₁ M₂)
    (hs : KBlockingStep (G r hr) (profile r hr).rank 1 M₂ M₃) :
    KReachIn hr (h + 1) M₁ M₃ := by
  rcases hrch with ⟨σ, hd, h0, hl⟩
  let σ' : Fin (h + 2) → Matching (V r) := fun i =>
    if hi : i.val ≤ h then σ ⟨i.val, by omega⟩ else M₃
  refine ⟨σ', ⟨?_, fun t => ?_⟩, ?_, ?_⟩
  · simpa [σ'] using hd.1
  · by_cases ht : t.val < h
    · have h1 : t.castSucc.val ≤ h := by simp [Fin.castSucc]; omega
      have h2 : t.succ.val ≤ h := by simp [Fin.succ]; omega
      dsimp only [σ']; rw [dif_pos h1, dif_pos h2]
      exact hd.2 ⟨t.val, ht⟩
    · have hteq : t.val = h := by omega
      have h1 : t.castSucc.val ≤ h := by simp [Fin.castSucc]; omega
      have h2 : ¬ t.succ.val ≤ h := by simp [Fin.succ]; omega
      dsimp only [σ']; rw [dif_pos h1, dif_neg h2]
      have hlast : (⟨t.castSucc.val, by omega⟩ : Fin (h + 1)) = Fin.last h := by
        ext; simp [Fin.castSucc, Fin.last, hteq]
      rw [hlast, hl]; exact hs
  · simp [σ', h0]
  · have hne : ¬ (Fin.last (h + 1)).val ≤ h := by simp [Fin.last]
    dsimp only [σ']; rw [dif_neg hne]

private theorem kReachIn_to_kReachable {r : ℕ} (hr : 2 ≤ r) {h : ℕ} {M₁ M₂ : Matching (V r)}
    (hrch : KReachIn hr h M₁ M₂) : KReachable (G r hr) (profile r hr).rank 1 M₁ M₂ := by
  rcases hrch with ⟨σ, hd, rfl, rfl⟩
  suffices ∀ (k : ℕ) (hk : k ≤ h),
      KReachable (G r hr) (profile r hr).rank 1 (σ 0) (σ ⟨k, by omega⟩) by
    simpa [Fin.last] using this h le_rfl
  intro k hk
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact Relation.ReflTransGen.tail (ih (by omega)) (hd.2 ⟨k, by omega⟩)

private def holeFun {r : ℕ} (k : Fin r) : V r → V r
  | .m i => if i = k then .m i else .w i
  | .w i => if i = k then .w i else .m i
  | .a0 => .b0
  | .b0 => .a0
  | .a1 => .b1
  | .b1 => .a1

private theorem holeFun_involutive {r : ℕ} (k : Fin r) : Function.Involutive (holeFun k) := by
  intro x; cases x <;> dsimp [holeFun] <;> (try split_ifs <;> simp [*])

private def holeM {r : ℕ} (k : Fin r) : Matching (V r) :=
  ⟨(holeFun_involutive k).toPerm _, holeFun_involutive k⟩

@[simp] private theorem holeM_apply {r : ℕ} (k : Fin r) (x : V r) :
    (holeM k).val x = holeFun k x := rfl

private theorem holeM_isAcceptable {r : ℕ} (hr : 2 ≤ r) (k : Fin r) :
    IsAcceptable (G r hr) (holeM k) := by
  intro u; cases u <;> simp only [G, adj, holeM_apply, holeFun]
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr trivial
  · exact Or.inr trivial
  · exact Or.inr trivial
  · exact Or.inr trivial

private theorem holeM_step {r : ℕ} (hr : 2 ≤ r) (k : ℕ) (hk : k + 1 < r) :
    ∃ M_mid : Matching (V r),
      KBlockingStep (G r hr) (profile r hr).rank 1 (holeM ⟨k, by omega⟩) M_mid ∧
      KBlockingStep (G r hr) (profile r hr).rank 1 M_mid (holeM ⟨k + 1, hk⟩) := by
  let ik : Fin r := ⟨k, by omega⟩
  let ik1 : Fin r := ⟨k + 1, hk⟩
  have hne : ik1 ≠ ik := by intro h; have := congrArg Fin.val h; simp [ik, ik1] at this
  have hp : prevIdx hr ik1 = ik := by ext; simp [prevIdx, ik, ik1]
  have hn : nextIdx hr ik = ik1 := by rw [← hp, nextIdx_prevIdx hr]
  have hkl : ik ≠ lastIdx hr := by intro h; have := congrArg Fin.val h; simp [ik, lastIdx] at this; omega
  have hb1 : IsKBlockingPair (G r hr) (profile r hr).rank 1 (holeM ik) (.m ik1) (.w ik) := by
    refine ⟨Or.inr hp.symm, ?_, ?_, ?_⟩
    · simp [holeFun, hne]
    · simp [profile, GraphProfile.ofSurj, rankFun, holeFun, hne, hp]
    · simp [profile, GraphProfile.ofSurj, rankFun, holeFun, hn, hne]
  let M_mid := blockingMove (holeM ik) (G r hr |>.ne_of_adj hb1.1) hb1.2.1
  have hstep1 : KBlockingStep (G r hr) (profile r hr).rank 1 (holeM ik) M_mid :=
    ⟨holeM_isAcceptable hr ik, .m ik1, .w ik, hb1, rfl⟩
  have hb2 : IsKBlockingPair (G r hr) (profile r hr).rank 1 M_mid (.m ik) (.w ik) := by
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · simp [M_mid, blockingMove, blockingMoveFun, holeFun, hne, hne.symm]
    · simp [M_mid, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun,
        holeFun, hne, hne.symm, hkl, (prevIdx_ne hr ik).symm]
    · simp [M_mid, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun, hn, hne]
  refine ⟨M_mid, hstep1, hstep1.isAcceptable_right, .m ik, .w ik, hb2, ?_⟩
  change holeM ik1 = blockingMove M_mid _ _
  ext u
  cases u with
  | m i =>
    by_cases h1 : i = ik <;> by_cases h2 : i = ik1 <;>
      simp [M_mid, blockingMove, blockingMoveFun, holeFun, h1, h2, hne, hne.symm]
  | w i =>
    by_cases h1 : i = ik <;> by_cases h2 : i = ik1 <;>
      simp [M_mid, blockingMove, blockingMoveFun, holeFun, h1, h2, hne, hne.symm]
  | a0 => simp [M_mid, blockingMove, blockingMoveFun, holeFun, hne, hne.symm]
  | a1 => simp [M_mid, blockingMove, blockingMoveFun, holeFun, hne, hne.symm]
  | b0 => simp [M_mid, blockingMove, blockingMoveFun, holeFun, hne, hne.symm]
  | b1 => simp [M_mid, blockingMove, blockingMoveFun, holeFun, hne, hne.symm]

private theorem phase1_reach {r : ℕ} (hr : 2 ≤ r) :
    KReachIn hr (2 * (r - 1)) (mu0 r hr) (holeM (lastIdx hr)) := by
  have h0 : holeM (zeroIdx hr) = mu0 r hr := by ext u; cases u <;> rfl
  suffices ∀ (k : ℕ) (hk : k < r),
      KReachIn hr (2 * k) (mu0 r hr) (holeM ⟨k, hk⟩) by
    simpa [lastIdx] using this (r - 1) (by omega)
  intro k hk
  induction k with
  | zero =>
    have heq : (⟨0, hk⟩ : Fin r) = zeroIdx hr := rfl
    rw [heq, h0]; exact kReachIn_zero hr (mu0_isAcceptable hr)
  | succ k ih =>
    obtain ⟨M_mid, hs1, hs2⟩ := holeM_step hr k hk
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2]
    exact kReachIn_snoc hr (kReachIn_snoc hr (ih (by omega)) hs1) hs2

private def phase3Fun {r : ℕ} (hr : 2 ≤ r) (t : ℕ) : V r → V r
  | .m i =>
    if i.val < t then .w (prevIdx hr i)
    else if i = lastIdx hr then .m i
    else .w i
  | .w j =>
    if (nextIdx hr j).val < t then .m (nextIdx hr j)
    else if j = lastIdx hr ∨ j.val + 1 = t then .w j
    else .m j
  | .a0 => .b1
  | .b1 => .a0
  | .a1 => .b0
  | .b0 => .a1

private theorem phase3Fun_involutive {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    Function.Involutive (phase3Fun hr t) := by
  intro x
  cases x with
  | m i =>
    have hi := i.isLt
    dsimp only [phase3Fun]
    split_ifs with h1 h2
    · dsimp only [phase3Fun]; rw [nextIdx_prevIdx hr, if_pos h1]
    · dsimp only [phase3Fun]; rw [if_neg h1, if_pos h2]
    · have hne_l : i.val ≠ r - 1 := fun h => h2 (Fin.ext (by simp [lastIdx, h]))
      have hni : ¬ (nextIdx hr i).val < t := by simp only [nextIdx]; split_ifs <;> omega
      have hne_t : ¬ (i = lastIdx hr ∨ i.val + 1 = t) := by
        rintro (h | h)
        · exact h2 h
        · omega
      dsimp only [phase3Fun]; rw [if_neg hni, if_neg hne_t]
  | w j =>
    have hj := j.isLt
    dsimp only [phase3Fun]
    split_ifs with h1 h2
    · dsimp only [phase3Fun]; rw [if_pos h1, prevIdx_nextIdx hr]
    · dsimp only [phase3Fun]; rw [if_neg h1, if_pos h2]
    · have hne_l : j.val ≠ r - 1 := fun h => h2 (Or.inl (Fin.ext (by simp [lastIdx, h])))
      have hne_t : j.val + 1 ≠ t := fun h => h2 (Or.inr h)
      have hjlt : ¬ j.val < t := by simp only [nextIdx] at h1; split_ifs at h1 <;> omega
      have hjl : j ≠ lastIdx hr := fun h => h2 (Or.inl h)
      dsimp only [phase3Fun]; rw [if_neg hjlt, if_neg hjl]
  | a0 => rfl
  | a1 => rfl
  | b0 => rfl
  | b1 => rfl

private def phase3M {r : ℕ} (hr : 2 ≤ r) (t : ℕ) : Matching (V r) :=
  ⟨(phase3Fun_involutive hr t).toPerm _, phase3Fun_involutive hr t⟩

@[simp] private theorem phase3M_apply {r : ℕ} (hr : 2 ≤ r) (t : ℕ) (x : V r) :
    (phase3M hr t).val x = phase3Fun hr t x := rfl

private theorem phase2_steps {r : ℕ} (hr : 2 ≤ r) :
    KReachIn hr (2 * (r - 1) + 3) (mu0 r hr) (phase3M hr 0) := by
  let M0 := holeM (lastIdx hr)
  have hb1 : IsKBlockingPair (G r hr) (profile r hr).rank 1 M0 (.m (lastIdx hr)) .b0 := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [M0, holeFun]
    · simp [M0, profile, GraphProfile.ofSurj, rankFun, holeFun]
    · simp [M0, profile, GraphProfile.ofSurj, rankFun, holeFun]
  let M1 := blockingMove M0 (G r hr |>.ne_of_adj hb1.1) hb1.2.1
  have hs1 : KBlockingStep (G r hr) (profile r hr).rank 1 M0 M1 :=
    ⟨holeM_isAcceptable hr (lastIdx hr), .m (lastIdx hr), .b0, hb1, rfl⟩
  have hb2 : IsKBlockingPair (G r hr) (profile r hr).rank 1 M1 .a0 .b1 := by
    refine ⟨trivial, ?_, ?_, ?_⟩
    · simp [M1, M0, blockingMove, blockingMoveFun, holeFun]
    · simp [M1, M0, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun, holeFun]
    · simp [M1, M0, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun, holeFun]
  let M2 := blockingMove M1 (G r hr |>.ne_of_adj hb2.1) hb2.2.1
  have hs2 : KBlockingStep (G r hr) (profile r hr).rank 1 M1 M2 :=
    ⟨hs1.isAcceptable_right, .a0, .b1, hb2, rfl⟩
  have hb3 : IsKBlockingPair (G r hr) (profile r hr).rank 1 M2 .a1 .b0 := by
    refine ⟨trivial, ?_, ?_, ?_⟩
    · simp [M2, M1, M0, blockingMove, blockingMoveFun, holeFun]
    · simp [M2, M1, M0, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun, holeFun]
    · simp [M2, M1, M0, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun, holeFun]
  have hs3 : KBlockingStep (G r hr) (profile r hr).rank 1 M2 (phase3M hr 0) := by
    refine ⟨hs2.isAcceptable_right, .a1, .b0, hb3, ?_⟩
    ext u; cases u <;> simp [M2, M1, M0, blockingMove, blockingMoveFun, holeFun, phase3Fun]
    split_ifs <;> rfl
  exact kReachIn_snoc hr (kReachIn_snoc hr (kReachIn_snoc hr (phase1_reach hr) hs1) hs2) hs3

private theorem phase3M_isAcceptable {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    IsAcceptable (G r hr) (phase3M hr t) := by
  intro u
  cases u with
  | m i =>
    simp only [G, adj, phase3M_apply, phase3Fun]
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | w j =>
    simp only [G, adj, phase3M_apply, phase3Fun]
    split_ifs
    · exact Or.inr (Or.inr (prevIdx_nextIdx hr j).symm)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | a0 => exact Or.inr trivial
  | a1 => exact Or.inr trivial
  | b0 => exact Or.inr trivial
  | b1 => exact Or.inr trivial

private theorem phase3_step {r : ℕ} (hr : 2 ≤ r) (t : ℕ) (ht : t < r) :
    KBlockingStep (G r hr) (profile r hr).rank 1 (phase3M hr t) (phase3M hr (t + 1)) := by
  let it : Fin r := ⟨t, ht⟩
  let jp : Fin r := prevIdx hr it
  have hnj : nextIdx hr jp = it := nextIdx_prevIdx hr it
  have hjp_not_lt : ¬ (nextIdx hr jp).val < t := by rw [hnj]; simp [it]
  have hjp_sing : jp = lastIdx hr ∨ jp.val + 1 = t := by
    by_cases h0 : t = 0
    · left; ext; simp [jp, prevIdx, it, lastIdx, h0]
    · right; simp [jp, prevIdx, it, h0]; omega
  have h_mt : (phase3M hr t).val (.m it) = if it = lastIdx hr then .m it else .w it := by
    simp [phase3Fun, it]
  have h_wjp : (phase3M hr t).val (.w jp) = .w jp := by
    simp [phase3Fun, hjp_not_lt, hjp_sing]
  have hne_it_jp : it ≠ jp := (prevIdx_ne hr it).symm
  have hb : IsKBlockingPair (G r hr) (profile r hr).rank 1 (phase3M hr t) (.m it) (.w jp) := by
    refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
    · rw [h_mt]; split_ifs <;> simp [hne_it_jp]
    · simp only [profile, GraphProfile.ofSurj, h_mt]
      split_ifs with h
      · simp [rankFun, jp, h]
      · simp [rankFun, jp, hne_it_jp]
    · simp only [profile, GraphProfile.ofSurj, h_wjp, rankFun, hnj, hne_it_jp, ↓reduceIte]
      omega
  refine ⟨phase3M_isAcceptable hr t, .m it, .w jp, hb, ?_⟩
  ext u
  change (phase3M hr (t + 1)).val u = blockingMoveFun (phase3M hr t) (.m it) (.w jp) u
  simp only [blockingMoveFun, h_mt, h_wjp]
  cases u with
  | m i =>
    have hi := i.isLt
    by_cases him : i = it
    · subst him; simp [phase3Fun, it, jp]
    · have hne_t : i.val ≠ t := fun h => him (Fin.ext h)
      have hlt_iff : (i.val < t + 1) ↔ (i.val < t) := by omega
      have hne_mt : V.m i ≠ (if it = lastIdx hr then V.m it else V.w it) := by
        split_ifs <;> simp [him]
      simp only [V.m.injEq, him, hne_mt, reduceCtorEq, ↓reduceIte, or_false,
        phase3M_apply, phase3Fun, hlt_iff]
  | w j =>
    have hj := j.isLt
    by_cases hjj : j = jp
    · subst hjj; simp [phase3Fun, hnj, it]
    · have hnj_ne : nextIdx hr j ≠ it := fun h => hjj (by rw [← prevIdx_nextIdx hr j, h])
      have hnj_val : (nextIdx hr j).val ≠ t := fun h => hnj_ne (Fin.ext h)
      have hlt_iff : ((nextIdx hr j).val < t + 1) ↔ ((nextIdx hr j).val < t) := by omega
      by_cases hjt : j = it
      · subst hjt
        by_cases hlast : it = lastIdx hr
        · have htpos : 0 < t := by
            have := congrArg Fin.val hlast; simp [it, lastIdx] at this; omega
          have h0 : (nextIdx hr (lastIdx hr)).val = 0 := by simp [nextIdx, lastIdx]; omega
          rw [hlast] at hjj
          simp [hlast, h0, htpos, phase3Fun, hjj]
        · have hne_l : t ≠ r - 1 := fun h => hlast (Fin.ext (by simp [it, lastIdx, h]))
          have hni : (nextIdx hr it).val = t + 1 := by simp only [nextIdx, it]; split_ifs <;> omega
          simp [hlast, hni, hjj, phase3Fun, it]
      · have hjt_val : j.val ≠ t := fun h => hjt (Fin.ext h)
        have hjt1 : j.val + 1 ≠ t := by
          intro h; apply hjj; ext; simp only [jp, prevIdx, it]; split_ifs <;> omega
        have hjt2 : j.val + 1 ≠ t + 1 := by omega
        have hne_mt : V.w j ≠ (if it = lastIdx hr then V.m it else V.w it) := by
          split_ifs <;> simp [hjt]
        simp only [V.w.injEq, hjj, hne_mt, reduceCtorEq, ↓reduceIte, or_false,
          phase3M_apply, phase3Fun, hlt_iff, hjt1, hjt2]
  | a0 =>
    have hne_mt : V.a0 ≠ (if it = lastIdx hr then V.m it else V.w it) := by split_ifs <;> simp
    simp [hne_mt, phase3Fun]
  | a1 =>
    have hne_mt : V.a1 ≠ (if it = lastIdx hr then V.m it else V.w it) := by split_ifs <;> simp
    simp [hne_mt, phase3Fun]
  | b0 =>
    have hne_mt : V.b0 ≠ (if it = lastIdx hr then V.m it else V.w it) := by split_ifs <;> simp
    simp [hne_mt, phase3Fun]
  | b1 =>
    have hne_mt : V.b1 ≠ (if it = lastIdx hr then V.m it else V.w it) := by split_ifs <;> simp
    simp [hne_mt, phase3Fun]

/-- Explicit `(3 * r + 1)`-step `1`-blocking dynamics from `mu0 r hr` to `mu r hr`. -/
theorem mu0_to_mu_exact {r : ℕ} (hr : 2 ≤ r) :
    ∃ σ : Fin ((3 * r + 1) + 1) → Matching (V r),
      IsKDynamics (G r hr) (profile r hr).rank 1 σ ∧
      σ 0 = mu0 r hr ∧ σ (Fin.last (3 * r + 1)) = mu r hr := by
  have hreach : ∀ (t : ℕ) (ht : t ≤ r),
      KReachIn hr (2 * (r - 1) + 3 + t) (mu0 r hr) (phase3M hr t) := by
    intro t ht
    induction t with
    | zero => simpa using phase2_steps hr
    | succ t ih => exact kReachIn_snoc hr (ih (by omega)) (phase3_step hr t (by omega))
  have hfin : phase3M hr r = mu r hr := by
    ext u; cases u with
    | m i => simp [phase3Fun, muFun, i.isLt]
    | w j => simp [phase3Fun, muFun, (nextIdx hr j).isLt]
    | a0 => rfl
    | a1 => rfl
    | b0 => rfl
    | b1 => rfl
  have hlen : 2 * (r - 1) + 3 + r = 3 * r + 1 := by omega
  have hres := hreach r le_rfl
  rw [hlen, hfin] at hres
  exact hres

theorem mu0_kReachable_mu {r : ℕ} (hr : 2 ≤ r) :
    KReachable (G r hr) (profile r hr).rank 1 (mu0 r hr) (mu r hr) :=
  kReachIn_to_kReachable hr (mu0_to_mu_exact hr)

end Roommates.Convergence.TargetLower
