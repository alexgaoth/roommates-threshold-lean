import Convergence.Defs
import Convergence.BipartiteK1TargetCore
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

/-!
# Family of 2-colored instances needing 3 * r + 8 moves to a stable target: definitions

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
    (`Roommates.Convergence.TargetLinear.kReachable_linear_of_submatching_kStable`): on each
    finite simple graph, from each submatching `μ₀` of a `1`-stable matching `μ₁` to each
    `1`-stable matching `μ` that is reached, at most `2 * Fintype.card α` moves.
  * `Convergence.TargetLinear` (`kReachable_linear_of_universal_kStable` and
    `kReachable_linear_of_universal_kStable_of_two_coloring`): when each acceptable matching
    that is not stable reaches `μ`, at most `3 * Fintype.card α + 5` moves (at most
    `3 * Fintype.card α + 1` on 2-colored graphs).
  * `Convergence.BipartiteK1Target` (`kReachable_short_of_submatching_kStable`): the quadratic
    upper bound for submatching starts.
- Earlier lower bound in this library: `Convergence.TargetLower`
  (`Roommates.Convergence.TargetLower.lower_bound_card_of_dynamics` and
  `exists_two_colored_target_lower_bound`): a 2-colored family on `2 * r + 4` agents needing
  `3 * r + 1` moves (`3 * Fintype.card (V r) ≤ 2 * h + 10`) for every `r ≥ 2`.
- Where this family comes from: it generalizes the 2-colored 12-agent instance needing 14 moves
  found by computation and recorded in `Convergence.TargetLower` (a `2 * r`-cycle, two 4-cycles,
  and two bridges on `2 * r + 8` vertices); it is not from a paper. No earlier lower bound above
  `n` on the least number of moves from a submatching of a `1`-stable matching to a given
  `1`-stable matching that is reached was found in a search made for this file (not in Lean).

## What is in Lean
- For every `r ≥ 2`, this file defines the 2-colored acceptability graph `G r hr` on
  `2 * r + 8` vertices (`V r`, with `card_V` and `color_valid`), the strict preference profile
  `profile r hr`, the `1`-stable matchings `mu1 r` and `mu r hr` (`mu1_isKStable`,
  `mu_isKStable`), the acceptable unstable submatching `mu0 r hr` of `mu1 r`
  (`mu0_isSubmatching`, `mu0_isAcceptable`, `mu0_not_isKStable`), and an explicit
  `(3 * r + 8)`-step `1`-blocking dynamics from `mu0 r hr` to `mu r hr` (`mu0_to_mu_exact`,
  `mu0_kReachable_mu`).

## What is not in Lean
- The lower bound `3 * r + 8 ≤ h` for every `1`-blocking dynamics from `mu0 r hr` to `mu r hr`
  is proved in the companion file `Convergence.TargetLowerMore`, not in this file.
- Whether `(3 / 2) * n - 4`, or any linear bound below `2 * n`, is an upper bound for all
  finite simple graphs (the upper bound proved in Lean is `2 * n` in
  `Convergence.TargetLinearCore`; only a hand sketch with gaps and computational checks exist
  outside Lean).
- The largest value for a given number of agents `n`. COMPUTED (not in Lean): the largest
  values found for 6 to 14 agents are 4, 4, 7, 7, 10, 10, 14, 14, 17 (complete searches for 4
  to 6 agents with each degree at most 3; hill climbing for more agents, which can miss
  instances).
- Lower bounds for starting matchings that are not submatchings of a `1`-stable matching, or a
  Lean proof that `mu r hr` is universally reachable from every acceptable unstable matching in
  this family.

## Limits
- Applies to strict incomplete-list preferences (`GraphProfile`) and `k = 1`.
- Covers even agent counts `n = 2 * r + 8 ≥ 12` with maximum degree 3; no claim is made here
  for complete-list instances, odd vertex counts, weak preferences (ties), higher thresholds
  `k ≥ 2`, or best-blocking-pair dynamics.
-/

namespace Roommates.Convergence.TargetLowerMore

/-- Vertices of the 3-block family on `2 * r + 8` agents: a `2 * r`-cycle (`m i`, `w i`),
a middle 4-cycle (`a0`, `a1`, `b0`, `b1`), and an outer 4-cycle (`c0`, `c1`, `d0`, `d1`). -/
inductive V (r : ℕ) where
  | m (i : Fin r)
  | w (i : Fin r)
  | a0 | a1 | b0 | b1
  | c0 | c1 | d0 | d1
  deriving DecidableEq, Repr

/-- Equivalence `V r ≃ (Fin r ⊕ Fin r) ⊕ Fin 8`, used to endow `V r` with `Fintype`. -/
def equivSum (r : ℕ) : V r ≃ (Fin r ⊕ Fin r) ⊕ Fin 8 where
  toFun
    | .m i => Sum.inl (Sum.inl i)
    | .w i => Sum.inl (Sum.inr i)
    | .a0 => Sum.inr 0 | .a1 => Sum.inr 1 | .b0 => Sum.inr 2 | .b1 => Sum.inr 3
    | .c0 => Sum.inr 4 | .c1 => Sum.inr 5 | .d0 => Sum.inr 6 | .d1 => Sum.inr 7
  invFun
    | Sum.inl (Sum.inl i) => .m i
    | Sum.inl (Sum.inr i) => .w i
    | Sum.inr ⟨0, _⟩ => .a0 | Sum.inr ⟨1, _⟩ => .a1 | Sum.inr ⟨2, _⟩ => .b0 | Sum.inr ⟨3, _⟩ => .b1
    | Sum.inr ⟨4, _⟩ => .c0 | Sum.inr ⟨5, _⟩ => .c1 | Sum.inr ⟨6, _⟩ => .d0 | Sum.inr ⟨7, _⟩ => .d1
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (i | i) | ⟨k, hk⟩
    · rfl
    · rfl
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

instance instFintypeV (r : ℕ) : Fintype (V r) :=
  Fintype.ofEquiv _ (equivSum r).symm

theorem card_V (r : ℕ) : Fintype.card (V r) = 2 * r + 8 := by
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

theorem prevIdx_nextIdx {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    prevIdx hr (nextIdx hr i) = i := by
  have hi := i.isLt; ext; by_cases h : i.val + 1 < r
  · simp [prevIdx, nextIdx, h]
  · simp [prevIdx, nextIdx, h]; omega

theorem nextIdx_prevIdx {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    nextIdx hr (prevIdx hr i) = i := by
  have hi := i.isLt; ext; by_cases h : i.val = 0
  · simp [prevIdx, nextIdx, h]; omega
  · simp [prevIdx, nextIdx, h]; split_ifs <;> omega

theorem prevIdx_ne {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : prevIdx hr i ≠ i := by
  have hi := i.isLt; intro h; have hv := congrArg Fin.val h
  dsimp [prevIdx] at hv; split_ifs at hv <;> omega

theorem nextIdx_ne {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : nextIdx hr i ≠ i := by
  have hi := i.isLt; intro h; have hv := congrArg Fin.val h
  dsimp [nextIdx] at hv; split_ifs at hv <;> omega

theorem prevIdx_eq_iff {r : ℕ} (hr : 2 ≤ r) (i j : Fin r) :
    j = prevIdx hr i ↔ i = nextIdx hr j := by
  constructor <;> intro h <;> subst h
  · exact (nextIdx_prevIdx hr i).symm
  · exact (prevIdx_nextIdx hr j).symm

/-- Proper 2-coloring of `G r hr`. -/
def color (r : ℕ) : V r → Bool
  | .m _ | .a0 | .a1 | .c0 | .c1 => false
  | .w _ | .b0 | .b1 | .d0 | .d1 => true

/-- Adjacency predicate of the acceptability graph `G r hr`. -/
def adj {r : ℕ} (hr : 2 ≤ r) : V r → V r → Prop
  | .m i, .w j | .w j, .m i => j = i ∨ j = prevIdx hr i
  | .w j, .a0 | .a0, .w j => j = lastIdx hr
  | .a0, .b0 | .b0, .a0 | .a0, .b1 | .b1, .a0 => True
  | .a1, .b0 | .b0, .a1 | .a1, .b1 | .b1, .a1 => True
  | .a1, .d0 | .d0, .a1 => True
  | .c0, .d0 | .d0, .c0 | .c0, .d1 | .d1, .c0 => True
  | .c1, .d0 | .d0, .c1 | .c1, .d1 | .d1, .c1 => True
  | _, _ => False

instance instDecidableRelAdj {r : ℕ} (hr : 2 ≤ r) : DecidableRel (adj hr) := by
  intro u v; cases u <;> cases v <;> dsimp [adj] <;> infer_instance

/-- The 2-colored acceptability graph on `2 * r + 8` vertices: a `2 * r`-cycle, two 4-cycles,
and two bridges `{w (lastIdx hr), a0}` and `{a1, d0}`. -/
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
  | .m i, .m i' => if i' = i then 3 else 0
  | .w j, .m i => if i = j then 1
      else if i = nextIdx hr j then (if j = lastIdx hr then 3 else 2) else 0
  | .w j, .a0 => if j = lastIdx hr then 2 else 0
  | .w j, .w j' => if j' = j then (if j = lastIdx hr then 4 else 3) else 0
  | .a0, .b1 => 1 | .a0, .w j => if j = lastIdx hr then 2 else 0 | .a0, .b0 => 3 | .a0, .a0 => 4
  | .b0, .a0 => 1 | .b0, .a1 => 2 | .b0, .b0 => 3
  | .a1, .b0 => 1 | .a1, .b1 => 2 | .a1, .d0 => 3 | .a1, .a1 => 4
  | .b1, .a1 => 1 | .b1, .a0 => 2 | .b1, .b1 => 3
  | .c0, .d0 => 1 | .c0, .d1 => 2 | .c0, .c0 => 3
  | .d0, .c1 => 1 | .d0, .a1 => 2 | .d0, .c0 => 3 | .d0, .d0 => 4
  | .c1, .d1 => 1 | .c1, .d0 => 2 | .c1, .c1 => 3
  | .d1, .c0 => 1 | .d1, .c1 => 2 | .d1, .d1 => 3
  | _, _ => 0

private theorem rankFun_self_pos {r : ℕ} (hr : 2 ≤ r) (u : V r) :
    0 < rankFun hr u u := by
  cases u <;> dsimp [rankFun] <;> (try split_ifs) <;> omega

private theorem rankFun_pos {r : ℕ} (hr : 2 ≤ r) {u v : V r} (h : (G r hr).Adj u v) :
    0 < rankFun hr u v := by
  cases u <;> cases v <;> simp only [G, adj, rankFun] at h ⊢ <;>
    first
    | omega
    | (subst h; simp)
    | (rcases h with rfl | rfl <;> simp only [nextIdx_prevIdx hr] <;> (try split_ifs) <;> omega)

private theorem rankFun_lt_self {r : ℕ} (hr : 2 ≤ r) {u v : V r} (h : (G r hr).Adj u v) :
    rankFun hr u v < rankFun hr u u := by
  cases u <;> cases v <;> simp only [G, adj, rankFun] at h ⊢ <;>
    first
    | omega
    | (subst h; simp)
    | (rcases h with rfl | rfl <;> (try split_ifs) <;> omega)

private theorem rankFun_inj {r : ℕ} (hr : 2 ≤ r) (u v v' : V r)
    (hv : (G r hr).Adj u v) (hv' : (G r hr).Adj u v')
    (heq : rankFun hr u v = rankFun hr u v') : v = v' := by
  cases u with
  | m i =>
    cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;>
      first | rfl | (simp [(prevIdx_ne hr _).symm] at heq)
  | w j =>
    cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq
    · rw [prevIdx_eq_iff hr] at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;>
        first | rfl | (simp [nextIdx_ne hr j] at heq; try split_ifs at heq <;> omega)
    · subst hv'; rw [prevIdx_eq_iff hr] at hv
      rcases hv with rfl | rfl <;> simp [nextIdx_ne hr (lastIdx hr)] at heq
    · subst hv; rw [prevIdx_eq_iff hr] at hv'
      rcases hv' with rfl | rfl <;> simp [nextIdx_ne hr (lastIdx hr)] at heq
    · rfl
  | a0 =>
    cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;>
      first | rfl | omega | (subst hv hv'; rfl) | (subst hv; simp at heq) | (subst hv'; simp at heq)
  | b0 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega
  | a1 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega
  | b1 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega
  | c0 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega
  | d0 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega
  | c1 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega
  | d1 => cases v <;> cases v' <;> simp only [G, adj, rankFun] at hv hv' heq <;> first | rfl | omega

private theorem rankFun_surj {r : ℕ} (hr : 2 ≤ r) (u : V r) (k : ℕ)
    (h1 : 1 ≤ k) (hlt : k < rankFun hr u u) :
    ∃ v : V r, (G r hr).Adj u v ∧ rankFun hr u v = k := by
  cases u with
  | m i =>
    dsimp [rankFun] at hlt; rw [if_pos rfl] at hlt
    match k, h1, hlt with
    | 1, _, _ => exact ⟨.w (prevIdx hr i), Or.inr rfl, by simp [rankFun]⟩
    | 2, _, _ => exact ⟨.w i, Or.inl rfl, by simp [rankFun, (prevIdx_ne hr i).symm]⟩
  | w j =>
    dsimp [rankFun] at hlt; rw [if_pos rfl] at hlt
    by_cases hjl : j = lastIdx hr
    · rw [if_pos hjl] at hlt
      match k, h1, hlt with
      | 1, _, _ => exact ⟨.m j, Or.inl rfl, by simp [rankFun]⟩
      | 2, _, _ => exact ⟨.a0, hjl, by simp [rankFun, hjl]⟩
      | 3, _, _ => exact ⟨.m (nextIdx hr j), Or.inr (prevIdx_nextIdx hr j).symm,
          by simp [rankFun, hjl, nextIdx_ne hr (lastIdx hr)]⟩
    · rw [if_neg hjl] at hlt
      match k, h1, hlt with
      | 1, _, _ => exact ⟨.m j, Or.inl rfl, by simp [rankFun]⟩
      | 2, _, _ => exact ⟨.m (nextIdx hr j), Or.inr (prevIdx_nextIdx hr j).symm,
          by simp [rankFun, nextIdx_ne hr j, hjl]⟩
  | a0 => dsimp [rankFun] at hlt; match k, h1, hlt with
    | 1, _, _ => exact ⟨.b1, trivial, rfl⟩
    | 2, _, _ => exact ⟨.w (lastIdx hr), rfl, by simp [rankFun]⟩
    | 3, _, _ => exact ⟨.b0, trivial, rfl⟩
  | b0 => dsimp [rankFun] at hlt; match k, h1, hlt with
    | 1, _, _ => exact ⟨.a0, trivial, rfl⟩ | 2, _, _ => exact ⟨.a1, trivial, rfl⟩
  | a1 => dsimp [rankFun] at hlt; match k, h1, hlt with
    | 1, _, _ => exact ⟨.b0, trivial, rfl⟩ | 2, _, _ => exact ⟨.b1, trivial, rfl⟩
    | 3, _, _ => exact ⟨.d0, trivial, rfl⟩
  | b1 => dsimp [rankFun] at hlt; match k, h1, hlt with
    | 1, _, _ => exact ⟨.a1, trivial, rfl⟩ | 2, _, _ => exact ⟨.a0, trivial, rfl⟩
  | c0 => dsimp [rankFun] at hlt; match k, h1, hlt with
    | 1, _, _ => exact ⟨.d0, trivial, rfl⟩ | 2, _, _ => exact ⟨.d1, trivial, rfl⟩
  | d0 => dsimp [rankFun] at hlt; match k, h1, hlt with
    | 1, _, _ => exact ⟨.c1, trivial, rfl⟩ | 2, _, _ => exact ⟨.a1, trivial, rfl⟩
    | 3, _, _ => exact ⟨.c0, trivial, rfl⟩
  | c1 => dsimp [rankFun] at hlt; match k, h1, hlt with
    | 1, _, _ => exact ⟨.d1, trivial, rfl⟩ | 2, _, _ => exact ⟨.d0, trivial, rfl⟩
  | d1 => dsimp [rankFun] at hlt; match k, h1, hlt with
    | 1, _, _ => exact ⟨.c0, trivial, rfl⟩ | 2, _, _ => exact ⟨.c1, trivial, rfl⟩

/-- Strict `GraphProfile` on `G r hr`. -/
def profile (r : ℕ) (hr : 2 ≤ r) : GraphProfile (G r hr) :=
  GraphProfile.ofSurj (rankFun hr) (rankFun_self_pos hr) (fun _ _ h => rankFun_pos hr h)
    (fun _ _ h => rankFun_lt_self hr h) (rankFun_inj hr) (rankFun_surj hr)

/-- The `1`-stable matching `μ₁`: `(m i, w i)`, `(a0, b0)`, `(a1, b1)`, `(c0, d0)`, `(c1, d1)`. -/
def mu1Fun (r : ℕ) : V r → V r
  | .m i => .w i | .w i => .m i
  | .a0 => .b0 | .b0 => .a0 | .a1 => .b1 | .b1 => .a1
  | .c0 => .d0 | .d0 => .c0 | .c1 => .d1 | .d1 => .c1

private theorem mu1Fun_involutive (r : ℕ) : Function.Involutive (mu1Fun r) := by
  intro x; cases x <;> rfl

def mu1 (r : ℕ) : Matching (V r) :=
  ⟨(mu1Fun_involutive r).toPerm _, mu1Fun_involutive r⟩

@[simp] theorem mu1_apply (r : ℕ) (x : V r) : (mu1 r).val x = mu1Fun r x := rfl

/-- The target `1`-stable matching `μ`: `(m i, w (prevIdx hr i))`, `(a0, b1)`, `(a1, b0)`,
`(c0, d1)`, `(c1, d0)`. -/
def muFun {r : ℕ} (hr : 2 ≤ r) : V r → V r
  | .m i => .w (prevIdx hr i) | .w j => .m (nextIdx hr j)
  | .a0 => .b1 | .b1 => .a0 | .a1 => .b0 | .b0 => .a1
  | .c0 => .d1 | .d1 => .c0 | .c1 => .d0 | .d0 => .c1

private theorem muFun_involutive {r : ℕ} (hr : 2 ≤ r) : Function.Involutive (muFun hr) := by
  intro x; cases x <;> simp [muFun, nextIdx_prevIdx hr, prevIdx_nextIdx hr]

def mu (r : ℕ) (hr : 2 ≤ r) : Matching (V r) :=
  ⟨(muFun_involutive hr).toPerm _, muFun_involutive hr⟩

@[simp] theorem mu_apply {r : ℕ} (hr : 2 ≤ r) (x : V r) : (mu r hr).val x = muFun hr x := rfl

/-- The start matching `μ₀`: `μ₁` with edge `(m 0, w 0)` removed. -/
def mu0Fun {r : ℕ} (hr : 2 ≤ r) : V r → V r
  | .m i => if i = zeroIdx hr then .m i else .w i
  | .w i => if i = zeroIdx hr then .w i else .m i
  | .a0 => .b0 | .b0 => .a0 | .a1 => .b1 | .b1 => .a1
  | .c0 => .d0 | .d0 => .c0 | .c1 => .d1 | .d1 => .c1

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
    mu1_apply, mu1Fun, rankFun] at hadj hu hv <;>
    first
    | omega
    | (subst hadj; simp at hu hv)
    | (rcases hadj with rfl | rfl <;>
        (simp [(prevIdx_ne hr _).symm, nextIdx_prevIdx hr] at hu hv;
         try split_ifs at hu hv))

theorem mu_isKStable {r : ℕ} (hr : 2 ≤ r) :
    IsKStable (G r hr) (profile r hr).rank 1 (mu r hr) := by
  refine ⟨fun u => by cases u <;> right <;> simp [G, adj, muFun, prevIdx_nextIdx hr],
    fun u v hb => ?_⟩
  rcases hb with ⟨hadj, _, hu, hv⟩
  cases u <;> cases v <;> simp only [G, adj, profile, GraphProfile.ofSurj,
    mu_apply, muFun, rankFun] at hadj hu hv <;>
    first
    | omega
    | (subst hadj; simp at hu hv)
    | (rcases hadj with rfl | rfl <;> simp [(prevIdx_ne hr _).symm] at hu hv)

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
  all_goals exact Or.inr trivial

theorem mu0_not_isKStable {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsKStable (G r hr) (profile r hr).rank 1 (mu0 r hr) := by
  intro hst
  let i1 : Fin r := ⟨1, by omega⟩
  have h10 : i1 ≠ zeroIdx hr := by
    intro h; have := congrArg Fin.val h; simp [i1, zeroIdx] at this
  have hp1 : prevIdx hr i1 = zeroIdx hr := by ext; simp [prevIdx, i1, zeroIdx]
  have hn0 : nextIdx hr (zeroIdx hr) = i1 := by rw [← hp1, nextIdx_prevIdx hr]
  have h0l : zeroIdx hr ≠ lastIdx hr := by
    intro h; have := congrArg Fin.val h; simp [zeroIdx, lastIdx] at this; omega
  refine hst.2 (.m i1) (.w (zeroIdx hr)) ⟨Or.inr hp1.symm, ?_, ?_, ?_⟩
  · simp [mu0Fun, h10]
  · simp [profile, GraphProfile.ofSurj, rankFun, mu0Fun, h10, hp1]
  · simp [profile, GraphProfile.ofSurj, rankFun, mu0Fun, hn0, h10, h0l]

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
      dsimp only [σ']; rw [dif_pos h1, dif_pos h2]; exact hd.2 ⟨t.val, ht⟩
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

private def holeFun {r : ℕ} (k : Fin r) : V r → V r
  | .m i => if i = k then .m i else .w i
  | .w i => if i = k then .w i else .m i
  | .a0 => .b0 | .b0 => .a0 | .a1 => .b1 | .b1 => .a1
  | .c0 => .d0 | .d0 => .c0 | .c1 => .d1 | .d1 => .c1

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
  all_goals exact Or.inr trivial

private theorem holeM_step {r : ℕ} (hr : 2 ≤ r) (k : ℕ) (hk : k + 1 < r) :
    ∃ M_mid : Matching (V r),
      KBlockingStep (G r hr) (profile r hr).rank 1 (holeM ⟨k, by omega⟩) M_mid ∧
      KBlockingStep (G r hr) (profile r hr).rank 1 M_mid (holeM ⟨k + 1, hk⟩) := by
  let ik : Fin r := ⟨k, by omega⟩
  let ik1 : Fin r := ⟨k + 1, hk⟩
  have hne : ik1 ≠ ik := by intro h; have := congrArg Fin.val h; simp [ik, ik1] at this
  have hp : prevIdx hr ik1 = ik := by ext; simp [prevIdx, ik, ik1]
  have hn : nextIdx hr ik = ik1 := by rw [← hp, nextIdx_prevIdx hr]
  have hkl : ik ≠ lastIdx hr := by
    intro h; have := congrArg Fin.val h; simp [ik, lastIdx] at this; omega
  have hb1 : IsKBlockingPair (G r hr) (profile r hr).rank 1 (holeM ik) (.m ik1) (.w ik) := by
    refine ⟨Or.inr hp.symm, ?_, ?_, ?_⟩
    · simp [holeFun, hne]
    · simp [profile, GraphProfile.ofSurj, rankFun, holeFun, hne, hp]
    · simp [profile, GraphProfile.ofSurj, rankFun, holeFun, hn, hne, hkl]
  let M_mid := blockingMove (holeM ik) (G r hr |>.ne_of_adj hb1.1) hb1.2.1
  have hstep1 : KBlockingStep (G r hr) (profile r hr).rank 1 (holeM ik) M_mid :=
    ⟨holeM_isAcceptable hr ik, .m ik1, .w ik, hb1, rfl⟩
  have hb2 : IsKBlockingPair (G r hr) (profile r hr).rank 1 M_mid (.m ik) (.w ik) := by
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · simp [M_mid, blockingMove, blockingMoveFun, holeFun, hne, hne.symm]
    · simp [M_mid, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun,
        holeFun, hne, hne.symm, (prevIdx_ne hr ik).symm]
    · simp [M_mid, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun,
        hn, hne, hkl]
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
  | _ => simp [M_mid, blockingMove, blockingMoveFun, holeFun, hne, hne.symm]

private theorem phase1_reach {r : ℕ} (hr : 2 ≤ r) :
    KReachIn hr (2 * (r - 1)) (mu0 r hr) (holeM (lastIdx hr)) := by
  have h0 : holeM (zeroIdx hr) = mu0 r hr := by ext u; cases u <;> rfl
  suffices ∀ (k : ℕ) (hk : k < r), KReachIn hr (2 * k) (mu0 r hr) (holeM ⟨k, hk⟩) by
    simpa [lastIdx] using this (r - 1) (by omega)
  intro k hk
  induction k with
  | zero =>
    have heq : (⟨0, hk⟩ : Fin r) = zeroIdx hr := rfl
    rw [heq, h0]; exact kReachIn_zero hr (mu0_isAcceptable hr)
  | succ k ih =>
    obtain ⟨M_mid, hs1, hs2⟩ := holeM_step hr k hk
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2]; exact kReachIn_snoc hr (kReachIn_snoc hr (ih (by omega)) hs1) hs2

private def unravelFun {r : ℕ} (hr : 2 ≤ r) (t : ℕ) : V r → V r
  | .m i => if i = zeroIdx hr then .m i
      else if i.val ≤ t then .w (prevIdx hr i) else .w i
  | .w j => if j.val < t then .m (nextIdx hr j)
      else if j.val = t then .w j else .m j
  | .a0 => .a0 | .b0 => .b0 | .a1 => .b1 | .b1 => .a1
  | .c0 => .d0 | .d0 => .c0 | .c1 => .d1 | .d1 => .c1

private theorem unravelFun_involutive {r : ℕ} (hr : 2 ≤ r) (t : ℕ) (ht : t < r) :
    Function.Involutive (unravelFun hr t) := by
  intro x
  cases x with
  | m i =>
    have hi := i.isLt
    dsimp [unravelFun]
    by_cases h0 : i = zeroIdx hr
    · simp [h0]
    · have hi0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      by_cases hle : i.val ≤ t
      · have hp : (prevIdx hr i).val < t := by dsimp [prevIdx]; simp [hi0]; omega
        simp [h0, hle, hp, nextIdx_prevIdx hr]
      · have h1 : ¬ i.val < t := by omega
        have h2 : i.val ≠ t := by omega
        simp [h0, hle, h1, h2]
  | w j =>
    have hj := j.isLt
    dsimp [unravelFun]
    by_cases hlt : j.val < t
    · have hn : (nextIdx hr j).val = j.val + 1 := by
        dsimp [nextIdx]; split_ifs <;> omega
      have hn0 : nextIdx hr j ≠ zeroIdx hr := by
        intro h; have := congrArg Fin.val h; dsimp [zeroIdx] at this; omega
      have hnle : (nextIdx hr j).val ≤ t := by omega
      simp [hlt, hn0, hnle, prevIdx_nextIdx hr]
    · by_cases heq : j.val = t
      · simp [heq]
      · have hj0 : j ≠ zeroIdx hr := by
          intro h; have := congrArg Fin.val h; dsimp [zeroIdx] at this; omega
        have hjle : ¬ j.val ≤ t := by omega
        simp [hlt, heq, hj0, hjle]
  | _ => rfl

private def unravelM {r : ℕ} (hr : 2 ≤ r) (t : ℕ) (ht : t < r) : Matching (V r) :=
  ⟨(unravelFun_involutive hr t ht).toPerm _, unravelFun_involutive hr t ht⟩

@[simp] private theorem unravelM_apply {r : ℕ} (hr : 2 ≤ r) (t : ℕ) (ht : t < r) (x : V r) :
    (unravelM hr t ht).val x = unravelFun hr t x := rfl

private theorem phase2_reach {r : ℕ} (hr : 2 ≤ r) :
    KReachIn hr (2 * (r - 1) + 3) (mu0 r hr) (unravelM hr 0 (by omega)) := by
  have h0l : zeroIdx hr ≠ lastIdx hr := by
    intro h; have := congrArg Fin.val h; simp [zeroIdx, lastIdx] at this; omega
  have hp0 : prevIdx hr (zeroIdx hr) = lastIdx hr := by ext; simp [prevIdx, zeroIdx, lastIdx]
  have hnl : nextIdx hr (lastIdx hr) = zeroIdx hr := by rw [← hp0, nextIdx_prevIdx hr]
  have hb1 : IsKBlockingPair (G r hr) (profile r hr).rank 1
      (holeM (lastIdx hr)) (.m (zeroIdx hr)) (.w (lastIdx hr)) := by
    refine ⟨Or.inr hp0.symm, ?_, ?_, ?_⟩
    · simp [holeFun, h0l]
    · simp [profile, GraphProfile.ofSurj, rankFun, holeFun, h0l, hp0]
    · simp [profile, GraphProfile.ofSurj, rankFun, holeFun, hnl, h0l]
  let M1 := blockingMove (holeM (lastIdx hr)) (G r hr |>.ne_of_adj hb1.1) hb1.2.1
  have hs1 : KBlockingStep (G r hr) (profile r hr).rank 1 (holeM (lastIdx hr)) M1 :=
    ⟨holeM_isAcceptable hr (lastIdx hr), .m (zeroIdx hr), .w (lastIdx hr), hb1, rfl⟩
  have hb2 : IsKBlockingPair (G r hr) (profile r hr).rank 1 M1 (.w (lastIdx hr)) .a0 := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [M1, blockingMove, blockingMoveFun]
    · simp [M1, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun, hnl, h0l]
    · simp [M1, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun, holeFun, h0l]
  let M2 := blockingMove M1 (G r hr |>.ne_of_adj hb2.1) hb2.2.1
  have hs2 : KBlockingStep (G r hr) (profile r hr).rank 1 M1 M2 :=
    ⟨hs1.isAcceptable_right, .w (lastIdx hr), .a0, hb2, rfl⟩
  have hb3 : IsKBlockingPair (G r hr) (profile r hr).rank 1
      M2 (.m (lastIdx hr)) (.w (lastIdx hr)) := by
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · simp [M2, M1, blockingMove, blockingMoveFun, holeFun, h0l.symm]
    · simp [M2, M1, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun,
        holeFun, h0l.symm, (prevIdx_ne hr (lastIdx hr)).symm]
    · simp [M2, M1, blockingMove, blockingMoveFun, profile, GraphProfile.ofSurj, rankFun]
  have hs3 : KBlockingStep (G r hr) (profile r hr).rank 1 M2 (unravelM hr 0 (by omega)) := by
    refine ⟨hs2.isAcceptable_right, .m (lastIdx hr), .w (lastIdx hr), hb3, ?_⟩
    change unravelM hr 0 (by omega) = blockingMove M2 _ _
    ext u
    cases u with
    | m i =>
      by_cases h1 : i = zeroIdx hr <;> by_cases h2 : i = lastIdx hr
      · exact absurd (h1.symm.trans h2) h0l
      · subst h1; simp [M2, M1, blockingMove, blockingMoveFun, holeFun, unravelFun, h0l]
      · subst h2; have hl0 : (lastIdx hr).val ≠ 0 := by simp [lastIdx]; omega
        simp [M2, M1, blockingMove, blockingMoveFun, unravelFun, h0l.symm, hl0]
      · have hi0 : i.val ≠ 0 := fun h => h1 (Fin.ext h)
        simp [M2, M1, blockingMove, blockingMoveFun, holeFun, unravelFun, h1, h2, h0l, h0l.symm, hi0]
    | w j =>
      by_cases h1 : j = zeroIdx hr <;> by_cases h2 : j = lastIdx hr
      · exact absurd (h1.symm.trans h2) h0l
      · subst h1; have hz0 : (zeroIdx hr).val = 0 := rfl
        simp [M2, M1, blockingMove, blockingMoveFun, holeFun, unravelFun, h0l, h0l.symm, hz0]
      · subst h2; have hl0 : (lastIdx hr).val ≠ 0 := by simp [lastIdx]; omega
        simp [M2, M1, blockingMove, blockingMoveFun, unravelFun, hl0]
      · have hj0 : j.val ≠ 0 := fun h => h1 (Fin.ext h)
        simp [M2, M1, blockingMove, blockingMoveFun, holeFun, unravelFun, h1, h2, h0l, h0l.symm, hj0]
    | _ => simp [M2, M1, blockingMove, blockingMoveFun, holeFun, unravelFun, h0l, h0l.symm]
  exact kReachIn_snoc hr (kReachIn_snoc hr (kReachIn_snoc hr (phase1_reach hr) hs1) hs2) hs3

private theorem unravelM_isAcceptable {r : ℕ} (hr : 2 ≤ r) (t : ℕ) (ht : t < r) :
    IsAcceptable (G r hr) (unravelM hr t ht) := by
  intro u; cases u with
  | m i =>
    dsimp [G, adj, unravelFun]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  | w j =>
    dsimp [G, adj, unravelFun]; split_ifs
    · exact Or.inr (Or.inr (prevIdx_nextIdx hr j).symm)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | a0 | b0 => exact Or.inl rfl
  | _ => exact Or.inr trivial

private theorem unravel_step {r : ℕ} (hr : 2 ≤ r) (t : ℕ) (ht1 : t + 1 < r) :
    KBlockingStep (G r hr) (profile r hr).rank 1
      (unravelM hr t (by omega)) (unravelM hr (t + 1) ht1) := by
  let it : Fin r := ⟨t, by omega⟩
  let it1 : Fin r := ⟨t + 1, ht1⟩
  have htl : it ≠ lastIdx hr := by
    intro h; have := congrArg Fin.val h; simp [it, lastIdx] at this; omega
  have ht10 : it1 ≠ zeroIdx hr := by
    intro h; have := congrArg Fin.val h; simp [it1, zeroIdx] at this
  have hne : it1 ≠ it := by intro h; have := congrArg Fin.val h; simp [it, it1] at this
  have hp : prevIdx hr it1 = it := by ext; simp [prevIdx, it, it1]
  have hn : nextIdx hr it = it1 := by rw [← hp, nextIdx_prevIdx hr]
  have hb : IsKBlockingPair (G r hr) (profile r hr).rank 1
      (unravelM hr t (by omega)) (.m it1) (.w it) := by
    refine ⟨Or.inr hp.symm, ?_, ?_, ?_⟩
    · simp [unravelFun, ht10, it1, hne]
    · have hnotle : ¬ it1.val ≤ t := by simp [it1]
      simp [profile, GraphProfile.ofSurj, rankFun, unravelFun, ht10, hnotle, hp, hne]
    · simp [profile, GraphProfile.ofSurj, rankFun, unravelFun, it, hn, hne, htl]
  refine ⟨unravelM_isAcceptable hr t (by omega), .m it1, .w it, hb, ?_⟩
  change unravelM hr (t + 1) ht1 = blockingMove (unravelM hr t (by omega)) _ _
  ext u
  cases u with
  | m i =>
    by_cases h1 : i = it1
    · subst h1; simp [blockingMove, blockingMoveFun, unravelFun, ht10, hp, it1]
    · have hv : i.val ≠ t + 1 := fun h => h1 (Fin.ext h)
      have hiff : i.val ≤ t + 1 ↔ i.val ≤ t := by omega
      simp [blockingMove, blockingMoveFun, unravelFun, h1, ht10, it1, it, hiff]
  | w j =>
    by_cases h1 : j = it
    · subst h1; simp [blockingMove, blockingMoveFun, unravelFun, it, hn]
    · by_cases h2 : j = it1
      · subst h2; simp [blockingMove, blockingMoveFun, unravelFun, ht10, it1, hne]
      · have hv1 : j.val ≠ t := fun h => h1 (Fin.ext h)
        have hv2 : j.val ≠ t + 1 := fun h => h2 (Fin.ext h)
        have hlt : j.val < t + 1 ↔ j.val < t := by omega
        simp [blockingMove, blockingMoveFun, unravelFun, h1, h2, ht10, it1, it, hv1, hv2, hlt]
  | _ => simp [blockingMove, blockingMoveFun, unravelFun, ht10, it1, it]

private def c0DoneFun {r : ℕ} (hr : 2 ≤ r) : V r → V r
  | .m i => .w (prevIdx hr i) | .w j => .m (nextIdx hr j)
  | .a0 => .a0 | .b0 => .b0 | .a1 => .b1 | .b1 => .a1
  | .c0 => .d0 | .d0 => .c0 | .c1 => .d1 | .d1 => .c1

private theorem c0DoneFun_involutive {r : ℕ} (hr : 2 ≤ r) : Function.Involutive (c0DoneFun hr) := by
  intro x; cases x <;> simp [c0DoneFun, nextIdx_prevIdx hr, prevIdx_nextIdx hr]

private def c0DoneM {r : ℕ} (hr : 2 ≤ r) : Matching (V r) :=
  ⟨(c0DoneFun_involutive hr).toPerm _, c0DoneFun_involutive hr⟩

@[simp] private theorem c0DoneM_apply {r : ℕ} (hr : 2 ≤ r) (x : V r) :
    (c0DoneM hr).val x = c0DoneFun hr x := rfl

private theorem phase3_reach {r : ℕ} (hr : 2 ≤ r) :
    KReachIn hr (3 * r + 1) (mu0 r hr) (c0DoneM hr) := by
  have hmid : ∀ (t : ℕ) (ht : t < r),
      KReachIn hr (2 * (r - 1) + 3 + t) (mu0 r hr) (unravelM hr t ht) := by
    intro t ht; induction t with
    | zero => simpa using phase2_reach hr
    | succ t ih => exact kReachIn_snoc hr (ih (by omega)) (unravel_step hr t ht)
  have h0l : zeroIdx hr ≠ lastIdx hr := by
    intro h; have := congrArg Fin.val h; simp [zeroIdx, lastIdx] at this; omega
  have hp0 : prevIdx hr (zeroIdx hr) = lastIdx hr := by ext; simp [prevIdx, zeroIdx, lastIdx]
  have hnl : nextIdx hr (lastIdx hr) = zeroIdx hr := by rw [← hp0, nextIdx_prevIdx hr]
  have hlv : (lastIdx hr).val = r - 1 := rfl
  have hb : IsKBlockingPair (G r hr) (profile r hr).rank 1
      (unravelM hr (r - 1) (by omega)) (.m (zeroIdx hr)) (.w (lastIdx hr)) := by
    refine ⟨Or.inr hp0.symm, ?_, ?_, ?_⟩
    · simp [unravelFun]
    · simp [profile, GraphProfile.ofSurj, rankFun, unravelFun, hp0]
    · simp [profile, GraphProfile.ofSurj, rankFun, unravelFun, hlv, hnl, h0l]
  have hs : KBlockingStep (G r hr) (profile r hr).rank 1
      (unravelM hr (r - 1) (by omega)) (c0DoneM hr) := by
    refine ⟨unravelM_isAcceptable hr (r - 1) (by omega), .m (zeroIdx hr), .w (lastIdx hr), hb, ?_⟩
    change c0DoneM hr = blockingMove (unravelM hr (r - 1) (by omega)) _ _
    ext u; cases u with
    | m i =>
      by_cases h1 : i = zeroIdx hr
      · subst h1; simp [blockingMove, blockingMoveFun, c0DoneFun, hp0]
      · have hle : i.val ≤ r - 1 := by omega
        simp [blockingMove, blockingMoveFun, unravelFun, c0DoneFun, h1, hle, hlv]
    | w j =>
      by_cases h1 : j = lastIdx hr
      · subst h1; simp [blockingMove, blockingMoveFun, c0DoneFun, hnl]
      · have hlt : j.val < r - 1 := by
          have := j.isLt
          have hne : j.val ≠ r - 1 := fun h => h1 (Fin.ext h)
          omega
        simp [blockingMove, blockingMoveFun, unravelFun, c0DoneFun, h1, hlt, hlv]
    | _ => simp [blockingMove, blockingMoveFun, unravelFun, c0DoneFun, hlv]
  have hlen : 2 * (r - 1) + 3 + (r - 1) + 1 = 3 * r + 1 := by omega
  rw [← hlen]
  exact kReachIn_snoc hr (hmid (r - 1) (by omega)) hs
private def c12Fun {r : ℕ} (hr : 2 ≤ r) (fa0 fb0 fa1 fb1 fc0 fd0 fc1 fd1 : V r) : V r → V r
  | .m i => .w (prevIdx hr i)
  | .w j => .m (nextIdx hr j)
  | .a0 => fa0 | .b0 => fb0 | .a1 => fa1 | .b1 => fb1
  | .c0 => fc0 | .d0 => fd0 | .c1 => fc1 | .d1 => fd1

private def mkC12 {r : ℕ} (hr : 2 ≤ r) (fa0 fb0 fa1 fb1 fc0 fd0 fc1 fd1 : V r)
    (hinv : Function.Involutive (c12Fun hr fa0 fb0 fa1 fb1 fc0 fd0 fc1 fd1)) : Matching (V r) :=
  ⟨hinv.toPerm _, hinv⟩

@[simp] private theorem mkC12_apply {r : ℕ} (hr : 2 ≤ r) (fa0 fb0 fa1 fb1 fc0 fd0 fc1 fd1 : V r)
    (hinv : Function.Involutive (c12Fun hr fa0 fb0 fa1 fb1 fc0 fd0 fc1 fd1)) (x : V r) :
    (mkC12 hr fa0 fb0 fa1 fb1 fc0 fd0 fc1 fd1 hinv).val x =
      c12Fun hr fa0 fb0 fa1 fb1 fc0 fd0 fc1 fd1 x := rfl

private theorem c12_step {r : ℕ} (hr : 2 ≤ r) {M₁ M₂ : Matching (V r)}
    (hacc : IsAcceptable (G r hr) M₁) (u v : V r)
    (hb : IsKBlockingPair (G r hr) (profile r hr).rank 1 M₁ u v)
    (heq : ∀ x : V r, M₂.val x = blockingMoveFun M₁ u v x) :
    KBlockingStep (G r hr) (profile r hr).rank 1 M₁ M₂ :=
  ⟨hacc, u, v, hb, by ext x; exact heq x⟩

private theorem phase4_reach {r : ℕ} (hr : 2 ≤ r) :
    KReachIn hr (3 * r + 8) (mu0 r hr) (mu r hr) := by
  let M0 := c0DoneM hr
  let M1 := mkC12 hr .a0 .a1 .b0 .b1 .d0 .c0 .d1 .c1 (fun x => by
    cases x <;> simp [c12Fun, nextIdx_prevIdx hr, prevIdx_nextIdx hr])
  let M2 := mkC12 hr .b0 .a0 .a1 .b1 .d0 .c0 .d1 .c1 (fun x => by
    cases x <;> simp [c12Fun, nextIdx_prevIdx hr, prevIdx_nextIdx hr])
  let M3 := mkC12 hr .b1 .b0 .a1 .a0 .d0 .c0 .d1 .c1 (fun x => by
    cases x <;> simp [c12Fun, nextIdx_prevIdx hr, prevIdx_nextIdx hr])
  let M4 := mkC12 hr .b1 .b0 .d0 .a0 .c0 .a1 .d1 .c1 (fun x => by
    cases x <;> simp [c12Fun, nextIdx_prevIdx hr, prevIdx_nextIdx hr])
  let M5 := mkC12 hr .b1 .b0 .d0 .a0 .d1 .a1 .c1 .c0 (fun x => by
    cases x <;> simp [c12Fun, nextIdx_prevIdx hr, prevIdx_nextIdx hr])
  let M6 := mkC12 hr .b1 .b0 .a1 .a0 .d1 .c1 .d0 .c0 (fun x => by
    cases x <;> simp [c12Fun, nextIdx_prevIdx hr, prevIdx_nextIdx hr])
  have hacc0 : IsAcceptable (G r hr) M0 := fun u => by
    cases u <;> simp [M0, G, adj, c0DoneFun, prevIdx_nextIdx hr]
  have hs1 : KBlockingStep (G r hr) (profile r hr).rank 1 M0 M1 :=
    c12_step hr hacc0 .a1 .b0
      ⟨trivial, by simp [M0, c0DoneFun],
        by simp [M0, profile, GraphProfile.ofSurj, rankFun, c0DoneFun],
        by simp [M0, profile, GraphProfile.ofSurj, rankFun, c0DoneFun]⟩
      (fun x => by cases x <;> simp [M0, M1, c0DoneFun, c12Fun, blockingMoveFun])
  have hs2 : KBlockingStep (G r hr) (profile r hr).rank 1 M1 M2 :=
    c12_step hr hs1.isAcceptable_right .a0 .b0
      ⟨trivial, by simp [M1, c12Fun],
        by simp [M1, profile, GraphProfile.ofSurj, rankFun, c12Fun],
        by simp [M1, profile, GraphProfile.ofSurj, rankFun, c12Fun]⟩
      (fun x => by cases x <;> simp [M1, M2, c12Fun, blockingMoveFun])
  have hs3 : KBlockingStep (G r hr) (profile r hr).rank 1 M2 M3 :=
    c12_step hr hs2.isAcceptable_right .a0 .b1
      ⟨trivial, by simp [M2, c12Fun],
        by simp [M2, profile, GraphProfile.ofSurj, rankFun, c12Fun],
        by simp [M2, profile, GraphProfile.ofSurj, rankFun, c12Fun]⟩
      (fun x => by cases x <;> simp [M2, M3, c12Fun, blockingMoveFun])
  have hs4 : KBlockingStep (G r hr) (profile r hr).rank 1 M3 M4 :=
    c12_step hr hs3.isAcceptable_right .a1 .d0
      ⟨trivial, by simp [M3, c12Fun],
        by simp [M3, profile, GraphProfile.ofSurj, rankFun, c12Fun],
        by simp [M3, profile, GraphProfile.ofSurj, rankFun, c12Fun]⟩
      (fun x => by cases x <;> simp [M3, M4, c12Fun, blockingMoveFun])
  have hs5 : KBlockingStep (G r hr) (profile r hr).rank 1 M4 M5 :=
    c12_step hr hs4.isAcceptable_right .c0 .d1
      ⟨trivial, by simp [M4, c12Fun],
        by simp [M4, profile, GraphProfile.ofSurj, rankFun, c12Fun],
        by simp [M4, profile, GraphProfile.ofSurj, rankFun, c12Fun]⟩
      (fun x => by cases x <;> simp [M4, M5, c12Fun, blockingMoveFun])
  have hs6 : KBlockingStep (G r hr) (profile r hr).rank 1 M5 M6 :=
    c12_step hr hs5.isAcceptable_right .c1 .d0
      ⟨trivial, by simp [M5, c12Fun],
        by simp [M5, profile, GraphProfile.ofSurj, rankFun, c12Fun],
        by simp [M5, profile, GraphProfile.ofSurj, rankFun, c12Fun]⟩
      (fun x => by cases x <;> simp [M5, M6, c12Fun, blockingMoveFun])
  have hs7 : KBlockingStep (G r hr) (profile r hr).rank 1 M6 (mu r hr) :=
    c12_step hr hs6.isAcceptable_right .a1 .b0
      ⟨trivial, by simp [M6, c12Fun],
        by simp [M6, profile, GraphProfile.ofSurj, rankFun, c12Fun],
        by simp [M6, profile, GraphProfile.ofSurj, rankFun, c12Fun]⟩
      (fun x => by cases x <;> simp [M6, c12Fun, muFun, blockingMoveFun])
  exact kReachIn_snoc hr (kReachIn_snoc hr (kReachIn_snoc hr (kReachIn_snoc hr
    (kReachIn_snoc hr (kReachIn_snoc hr (kReachIn_snoc hr (phase3_reach hr)
      hs1) hs2) hs3) hs4) hs5) hs6) hs7

/-- Explicit `(3 * r + 8)`-step `1`-blocking dynamics from `mu0 r hr` to `mu r hr`. -/
theorem mu0_to_mu_exact {r : ℕ} (hr : 2 ≤ r) :
    ∃ σ : Fin ((3 * r + 8) + 1) → Matching (V r),
      IsKDynamics (G r hr) (profile r hr).rank 1 σ ∧
      σ 0 = mu0 r hr ∧ σ (Fin.last (3 * r + 8)) = mu r hr :=
  phase4_reach hr

end Roommates.Convergence.TargetLowerMore
