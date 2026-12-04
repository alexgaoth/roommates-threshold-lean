import Convergence.Defs
import Convergence.SingleInstance

/-!
# Computable Sink-Peeling Decision Procedure for Theorem 5 (`SingleInstance`)

This module provides a **computable** decision procedure `decideStrongConvergesWithSteps`
for single-instance strong vector-`k`-convergence on `Fin n`, together with:

1. **Correctness (`decideStrongConverges_iff_activeJumpAcyclic`,
   `decideStrongConverges_iff_vecStrongConverges`)**: the returned Boolean is `true` if and
   only if the instance is `ActiveJumpAcyclic`, hence (by Theorem 5,
   `Convergence.SingleInstance`) if and only if `VecStrongConverges G p.rank k` holds.
2. **Arithmetic bound on the per-round tally (`decideStrongConverges_steps_le`,
   `decideStrongConverges_steps_le_poly`)**: the function returns a per-round worst-case tally
   `steps = 2 * n ^ 2 + ∑_r |rem_r| ^ 2` (an upper bound for the `pairJumpBool` calls during
   peeling, since `List.any` short-circuits, plus a `2 * n ^ 2` initialization allowance),
   proved in Lean to satisfy `steps ≤ 2 * n ^ 2 + m ^ 3 ≤ 2 * n ^ 2 + n ^ 6`, where
   `m = (activeEdgeList G rank k).length ≤ n ^ 2`. Lean has no formalized machine cost model,
   and `steps` is not an exact count of all list traversals/allocations, `List.length` calls,
   `Array` reads, `Fin`/`Nat` operations, or black-box oracle calls (`G.Adj`, `rank`, `k`).
   At the meta level, in the unit-cost RAM/oracle model (not formalized in Lean), the algorithm
   runs in `O(n ^ 2 + m ^ 3) ≤ O(n ^ 6)` operations and can genuinely require up to `m` rounds.
3. **Zero `noncomputable` / `Classical.choice` in the algorithm**: `decideStrongConvergesWithSteps`
   and `decideStrongConverges` are fully computable (axioms `[propext, Quot.sound]`) and
   executable via `#eval`.

Note on `Fin n` vs `[Fintype α]`: unlike `SingleInstance.lean` (polymorphic over `[Fintype α]`),
this module takes `Fin n` because `Fintype.equivFin` is `noncomputable` (`Classical.choice`).
Calling `decideStrongConverges` computably on an arbitrary finite vertex type requires an
explicit computable vertex numbering `α ≃ Fin n`.

Note on the algorithm: `degArray G := Array.ofFn (degList G)` evaluates `G.Adj` on all `n ^ 2`
ordered pairs, and `activeEdgeList` evaluates `isActivePairWithDegs` on the `n * (n - 1) / 2`
pairs with `u.val < v.val` (short-circuiting on `u.val < v.val`). Iterative sink elimination
(`peelWithSteps`) then deletes every edge in `rem` with no outgoing `activeJumpRel` edge into
`rem`, stopping when `rem` is empty (`true`) or reaches a nonempty fixed point (`false`).
(Remark: in the unit-cost RAM model, Kahn's queue on adjacency lists gives `O(|E| · Δ)`; here
we formalize the simpler sink-peeling procedure and its `2 * n ^ 2 + m ^ 3` tally bound.)
-/

namespace Roommates.Convergence.PolyDecision

open Roommates
open Roommates.Convergence
open Roommates.Convergence.SingleInstance

section Algorithm

variable {n : ℕ}

/-- Computable degree of vertex `u : Fin n` in `G` (counts neighbors via `List.finRange n`). -/
def degList (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  ((List.finRange n).filter (fun v => decide (G.Adj u v))).length

theorem degList_eq_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    degList G u = G.degree u := by
  unfold degList
  rw [← G.card_neighborFinset_eq_degree]
  have hnodup : ((List.finRange n).filter (fun v => decide (G.Adj u v))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

/-- Precomputed degree array of `G` on `Fin n` (evaluates `G.Adj` on all `n ^ 2` ordered pairs). -/
def degArray (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Array ℕ :=
  Array.ofFn (degList G)

theorem degArray_getElem (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (degArray G)[u.val]'(by simp [degArray]) = G.degree u := by
  simp [degArray, degList_eq_degree]

/-- Computable check that `(u, v)` is an active edge using a precomputed degree array
(avoids recomputing vertex degrees; `Array` indexing is `O(1)` only in compiled/VM runtime,
not formalized in Lean). -/
def isActivePairWithDegs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degs : Array ℕ) (hsz : degs.size = n)
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) (u v : Fin n) : Bool :=
  decide (G.Adj u v) &&
  decide (rank u v + k u ≤ degs[u.val]'(by omega) + 1) &&
  decide (rank v u + k v ≤ degs[v.val]'(by omega) + 1)

theorem isActivePairWithDegs_eq_true_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) {u v : Fin n} :
    isActivePairWithDegs G (degArray G) (by simp [degArray]) rank k u v = true ↔
      IsActiveEdge G rank k s(u, v) := by
  simp only [isActivePairWithDegs, Bool.and_eq_true, decide_eq_true_eq, degArray_getElem]
  constructor
  · rintro ⟨⟨hadj, hu⟩, hv⟩
    exact ⟨u, v, rfl, hadj, hu, hv⟩
  · intro h
    obtain ⟨hadj, hu, hv⟩ := isActiveEdge_symm h
    exact ⟨⟨hadj, hu⟩, hv⟩

/-- Canonical duplicate-free list of active edges `(u, v)` with `u < v`, computed using the
precomputed degree array `degArray G`. -/
def activeEdgeList (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) : List (Fin n × Fin n) :=
  let degs := degArray G
  have hsz : degs.size = n := by simp [degs, degArray]
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v =>
      decide (u.val < v.val) && isActivePairWithDegs G degs hsz rank k u v).map
      fun v => (u, v)

theorem mem_activeEdgeList_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) {e : Fin n × Fin n} :
    e ∈ activeEdgeList G rank k ↔ e.1.val < e.2.val ∧ IsActiveEdge G rank k s(e.1, e.2) := by
  rcases e with ⟨u, v⟩
  simp only [activeEdgeList, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, isActivePairWithDegs_eq_true_iff]
  constructor
  · rintro ⟨u', v', ⟨hlt, hact⟩, hpair⟩
    cases hpair
    exact ⟨hlt, hact⟩
  · rintro ⟨hlt, hact⟩
    exact ⟨u, v, ⟨hlt, hact⟩, rfl⟩

theorem activeEdgeList_length_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) :
    (activeEdgeList G rank k).length ≤ n ^ 2 := by
  unfold activeEdgeList
  rw [List.length_flatMap]
  calc
    ((List.finRange n).map fun u =>
        (((List.finRange n).filter fun v =>
          decide (u.val < v.val) &&
            isActivePairWithDegs G (degArray G) (by simp [degArray]) rank k u v).map
            (fun v => (u, v))).length).sum
      ≤ ((List.finRange n).map fun _ => n).sum := by
        apply List.sum_le_sum
        intro u _
        rw [List.length_map]
        calc
          ((List.finRange n).filter _).length ≤ (List.finRange n).length :=
            List.length_filter_le _ _
          _ = n := List.length_finRange
    _ = n * n := by simp
    _ = n ^ 2 := by rw [sq]

/-- Computable check for an active jump from `e₁ = (u₁, v₁)` to `e₂ = (u₂, v₂)` assuming both
are active edges: they share an endpoint `x` that strictly improves by at least `k x`. -/
def pairJumpBool (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ)
    (e₁ e₂ : Fin n × Fin n) : Bool :=
  (decide (e₁.1 = e₂.1) && decide (rank e₁.1 e₂.2 + k e₁.1 ≤ rank e₁.1 e₁.2)) ||
  (decide (e₁.1 = e₂.2) && decide (rank e₁.1 e₂.1 + k e₁.1 ≤ rank e₁.1 e₁.2)) ||
  (decide (e₁.2 = e₂.1) && decide (rank e₁.2 e₂.2 + k e₁.2 ≤ rank e₁.2 e₁.1)) ||
  (decide (e₁.2 = e₂.2) && decide (rank e₁.2 e₂.1 + k e₁.2 ≤ rank e₁.2 e₁.1))

theorem pairJumpBool_eq_true_iff {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {rank : Fin n → Fin n → ℕ} {k : Fin n → ℕ} {e₁ e₂ : Fin n × Fin n}
    (h1 : IsActiveEdge G rank k s(e₁.1, e₁.2)) (h2 : IsActiveEdge G rank k s(e₂.1, e₂.2)) :
    pairJumpBool rank k e₁ e₂ = true ↔
      activeJumpRel G rank k s(e₁.1, e₁.2) s(e₂.1, e₂.2) := by
  rcases e₁ with ⟨a, b⟩
  rcases e₂ with ⟨c, d⟩
  simp only [pairJumpBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨h1, h2, ?_⟩
    rcases h with ((⟨rfl, hr⟩ | ⟨rfl, hr⟩) | ⟨rfl, hr⟩) | ⟨rfl, hr⟩
    · exact ⟨a, b, d, rfl, rfl, hr⟩
    · exact ⟨a, b, c, rfl, Sym2.eq_swap, hr⟩
    · exact ⟨b, a, d, Sym2.eq_swap, rfl, hr⟩
    · exact ⟨b, a, c, Sym2.eq_swap, Sym2.eq_swap, hr⟩
  · rintro ⟨_, _, x, y₁, y₂, he1, he2, hr⟩
    rw [Sym2.eq_iff] at he1 he2
    rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; left; left; exact ⟨rfl, hr⟩
    · left; left; right; exact ⟨rfl, hr⟩
    · left; right; exact ⟨rfl, hr⟩
    · right; exact ⟨rfl, hr⟩

/-- Iterative sink peeling paired with a per-round upper-bound tally (`rem.length ^ 2` added
per round, upper-bounding the `pairJumpBool` calls in that round since `List.any` short-circuits).
Deletes every edge in `rem` that has no outgoing jump to any edge in `rem`, stopping as soon
as `rem` is empty (`true`) or reaches a nonempty fixed point (`false`). -/
def peelWithSteps (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) :
    ℕ → List (Fin n × Fin n) → Bool × ℕ
  | _, [] => (true, 0)
  | 0, _ => (false, 0)
  | fuel + 1, rem =>
    let roundCost := rem.length * rem.length
    let rem' := rem.filter (fun e => rem.any (fun e' => pairJumpBool rank k e e'))
    if rem'.length = rem.length then
      (false, roundCost)
    else
      let res := peelWithSteps rank k fuel rem'
      (res.1, roundCost + res.2)

/-- Computable decision procedure for single-instance strong convergence (Theorem 5), returning
`(isAcyclic, steps)` where `steps` is the per-round upper-bound tally
`2 * n ^ 2 + ∑_r |rem_r| ^ 2` (not an exact count of all list, array, or oracle operations). -/
def decideStrongConvergesWithSteps (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) : Bool × ℕ :=
  let edges := activeEdgeList G rank k
  let res := peelWithSteps rank k edges.length edges
  (res.1, 2 * n ^ 2 + res.2)

/-- Computable Boolean decision function for single-instance strong convergence. -/
def decideStrongConverges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) : Bool :=
  (decideStrongConvergesWithSteps G rank k).1

end Algorithm

section CorrectnessAndComplexity

variable {n : ℕ}

/-- Every round of `peelWithSteps` strictly shrinks `rem.length` before recursing, so the
returned per-round tally is at most `fuel * rem.length ^ 2`. -/
theorem peelWithSteps_steps_le (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) :
    ∀ (fuel : ℕ) (rem : List (Fin n × Fin n)),
      (peelWithSteps rank k fuel rem).2 ≤ fuel * rem.length ^ 2
  | _, [] => by simp [peelWithSteps]
  | 0, _ :: _ => by simp [peelWithSteps]
  | fuel + 1, a :: tl => by
    unfold peelWithSteps
    dsimp only
    split_ifs with hfix
    · have h1 : (a :: tl).length * (a :: tl).length = (a :: tl).length ^ 2 := (sq _).symm
      rw [h1]
      calc (a :: tl).length ^ 2 = 1 * (a :: tl).length ^ 2 := (one_mul _).symm
        _ ≤ (fuel + 1) * (a :: tl).length ^ 2 := Nat.mul_le_mul_right _ (by omega)
    · have hsub : ((a :: tl).filter
          (fun e => (a :: tl).any (fun e' => pairJumpBool rank k e e'))).length ≤
          (a :: tl).length := List.length_filter_le _ _
      have ih := peelWithSteps_steps_le rank k fuel
        ((a :: tl).filter (fun e => (a :: tl).any (fun e' => pairJumpBool rank k e e')))
      have hsq : ((a :: tl).filter
          (fun e => (a :: tl).any (fun e' => pairJumpBool rank k e e'))).length ^ 2 ≤
          (a :: tl).length ^ 2 := Nat.pow_le_pow_left hsub 2
      have hmul : fuel * ((a :: tl).filter
          (fun e => (a :: tl).any (fun e' => pairJumpBool rank k e e'))).length ^ 2 ≤
          fuel * (a :: tl).length ^ 2 := Nat.mul_le_mul_left fuel hsq
      have h1 : (a :: tl).length * (a :: tl).length = (a :: tl).length ^ 2 := (sq _).symm
      rw [h1]
      calc (a :: tl).length ^ 2 +
            (peelWithSteps rank k fuel ((a :: tl).filter _)).2
          ≤ (a :: tl).length ^ 2 + fuel * (a :: tl).length ^ 2 := Nat.add_le_add_left (le_trans ih hmul) _
        _ = (fuel + 1) * (a :: tl).length ^ 2 := by rw [Nat.add_mul, one_mul, Nat.add_comm]

/-- **Arithmetic tally bound**: the per-round tally returned by `decideStrongConvergesWithSteps`
is at most `2 * n ^ 2 + m ^ 3`, where `m = (activeEdgeList G rank k).length` is the number
of active edges. -/
theorem decideStrongConverges_steps_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) :
    (decideStrongConvergesWithSteps G rank k).2 ≤
      2 * n ^ 2 + (activeEdgeList G rank k).length ^ 3 := by
  unfold decideStrongConvergesWithSteps
  dsimp only
  have h := peelWithSteps_steps_le rank k (activeEdgeList G rank k).length (activeEdgeList G rank k)
  have hcube : (activeEdgeList G rank k).length * (activeEdgeList G rank k).length ^ 2 =
      (activeEdgeList G rank k).length ^ 3 := by
    rw [Nat.pow_succ (activeEdgeList G rank k).length 2, Nat.mul_comm]
  rw [hcube] at h
  exact Nat.add_le_add_left h (2 * n ^ 2)

/-- **Polynomial tally bound in `n`**: the per-round tally returned by
`decideStrongConvergesWithSteps` is at most `2 * n ^ 2 + n ^ 6`. -/
theorem decideStrongConverges_steps_le_poly (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) :
    (decideStrongConvergesWithSteps G rank k).2 ≤ 2 * n ^ 2 + n ^ 6 := by
  have h1 := decideStrongConverges_steps_le G rank k
  have h2 := activeEdgeList_length_le G rank k
  have h3 : (activeEdgeList G rank k).length ^ 3 ≤ (n ^ 2) ^ 3 := Nat.pow_le_pow_left h2 3
  have h4 : (n ^ 2) ^ 3 = n ^ 6 := by rw [← Nat.pow_mul]
  rw [h4] at h3
  exact le_trans h1 (Nat.add_le_add_left h3 (2 * n ^ 2))

/-- If every element of a nonempty list `rem` has a successor in `rem` under `pairJumpBool`,
then `rem` contains a directed cycle under `pairJumpBool`. -/
private theorem exists_cycle_of_serial {rank : Fin n → Fin n → ℕ} {k : Fin n → ℕ}
    {rem : List (Fin n × Fin n)} (hne : rem ≠ [])
    (hser : ∀ e ∈ rem, ∃ e' ∈ rem, pairJumpBool rank k e e' = true) :
    ∃ (m : ℕ) (hm : 0 < m) (c : Fin m → Fin n × Fin n),
      (∀ i : Fin m, c i ∈ rem) ∧
      ∀ i : Fin m, pairJumpBool rank k (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) = true := by
  classical
  have hhead : ∃ e₀, e₀ ∈ rem := by
    cases rem with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, List.mem_cons_self⟩
  obtain ⟨e₀, he₀⟩ := hhead
  let nextSub : {e : Fin n × Fin n // e ∈ rem} → {e : Fin n × Fin n // e ∈ rem} := fun x =>
    ⟨Classical.choose (hser x.1 x.2), (Classical.choose_spec (hser x.1 x.2)).1⟩
  have hnext : ∀ x, pairJumpBool rank k x.1 (nextSub x).1 = true := fun x =>
    (Classical.choose_spec (hser x.1 x.2)).2
  let seq : ℕ → {e : Fin n × Fin n // e ∈ rem} := fun t => nextSub^[t] ⟨e₀, he₀⟩
  have hseq_step : ∀ t, pairJumpBool rank k (seq t).1 (seq (t + 1)).1 = true := by
    intro t
    dsimp only [seq]
    rw [Function.iterate_succ_apply']
    exact hnext (nextSub^[t] ⟨e₀, he₀⟩)
  let M : ℕ := Fintype.card (Fin n × Fin n)
  let f : Fin (M + 1) → Fin n × Fin n := fun t => (seq t.val).1
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp [M] at hle
  unfold Function.Injective at hnotinj
  push_neg at hnotinj
  obtain ⟨t₁, t₂, heq, hne_t⟩ := hnotinj
  have hord : ∃ a b : Fin (M + 1), a.val < b.val ∧ f a = f b := by
    have : t₁.val ≠ t₂.val := fun h => hne_t (Fin.ext h)
    rcases lt_or_gt_of_ne this with hlt | hgt
    · exact ⟨t₁, t₂, hlt, heq⟩
    · exact ⟨t₂, t₁, hgt, heq.symm⟩
  obtain ⟨a, b, hlt, hab⟩ := hord
  let m := b.val - a.val
  have hm : 0 < m := by omega
  refine ⟨m, hm, fun i => (seq (a.val + i.val)).1, fun i => (seq (a.val + i.val)).2, fun i => ?_⟩
  dsimp only
  by_cases hlast : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlast]
    have hidx : a.val + (i.val + 1) = (a.val + i.val) + 1 := by omega
    rw [hidx]
    exact hseq_step (a.val + i.val)
  · have hm1 : i.val + 1 = m := by omega
    rw [hm1, Nat.mod_self]
    simp only [Nat.add_zero]
    have hstep := hseq_step (a.val + i.val)
    have hba : (a.val + i.val) + 1 = b.val := by omega
    rw [hba] at hstep
    have hfeq : (seq b.val).1 = (seq a.val).1 := hab.symm
    rwa [hfeq] at hstep

/-- Soundness of `peelWithSteps`: if it returns `true`, no nonempty subset of `rem` can be
closed under outgoing `pairJumpBool` steps (in particular, `rem` contains no `pairJumpBool` cycle). -/
private theorem peelWithSteps_true_no_cycle (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) :
    ∀ (fuel : ℕ) (rem : List (Fin n × Fin n)),
      (peelWithSteps rank k fuel rem).1 = true →
      ∀ (m : ℕ) (hm : 0 < m) (c : Fin m → Fin n × Fin n),
        (∀ i : Fin m, c i ∈ rem) →
        ¬ (∀ i : Fin m, pairJumpBool rank k (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) = true)
  | _, [], _, m, hm, c, hmem, _ => by
    have := hmem ⟨0, hm⟩; simp at this
  | 0, _ :: _, htrue, _, _, _, _, _ => by
    simp [peelWithSteps] at htrue
  | fuel + 1, a :: tl, htrue, m, hm, c, hmem, hcyc => by
    unfold peelWithSteps at htrue
    dsimp only at htrue
    split_ifs at htrue with hfix
    refine peelWithSteps_true_no_cycle rank k fuel _ htrue m hm c (fun i => ?_) hcyc
    rw [List.mem_filter]
    refine ⟨hmem i, ?_⟩
    change ((a :: tl).any (fun e' => pairJumpBool rank k (c i) e')) = true
    rw [List.any_eq_true]
    exact ⟨c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩, hmem _, hcyc i⟩


/-- Completeness of `peelWithSteps`: whenever `rem.length ≤ fuel` and `peelWithSteps` returns
`false`, there exists a directed cycle in `rem` under `pairJumpBool`. -/
private theorem peelWithSteps_false_exists_cycle (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) :
    ∀ (fuel : ℕ) (rem : List (Fin n × Fin n)),
      rem.length ≤ fuel →
      (peelWithSteps rank k fuel rem).1 = false →
      ∃ (m : ℕ) (hm : 0 < m) (c : Fin m → Fin n × Fin n),
        (∀ i : Fin m, c i ∈ rem) ∧
        ∀ i : Fin m, pairJumpBool rank k (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) = true
  | _, [], _, hfalse => by
    simp [peelWithSteps] at hfalse
  | 0, _ :: _, hlen, _ => by
    simp at hlen
  | fuel + 1, a :: tl, hlen, hfalse => by
    unfold peelWithSteps at hfalse
    dsimp only at hfalse
    split_ifs at hfalse with hfix
    · -- Fixed point: every element of `a :: tl` survived filtering, so every element has a successor!
      have hser : ∀ e ∈ (a :: tl), ∃ e' ∈ (a :: tl), pairJumpBool rank k e e' = true := by
        -- Since `(l.filter p).length = l.length`, `p e = true` for every `e ∈ l`.
        have hall : ∀ e ∈ (a :: tl),
            ((a :: tl).any (fun e' => pairJumpBool rank k e e')) = true := by
          have heq := List.filter_eq_self.mp (List.Sublist.eq_of_length (List.filter_sublist) hfix)
          exact heq
        intro e he
        exact List.any_eq_true.mp (hall e he)
      exact exists_cycle_of_serial (List.cons_ne_nil _ _) hser
    · have hle : ((a :: tl).filter
          (fun e => (a :: tl).any (fun e' => pairJumpBool rank k e e'))).length ≤
          (a :: tl).length := List.length_filter_le _ _
      have hlt : ((a :: tl).filter
          (fun e => (a :: tl).any (fun e' => pairJumpBool rank k e e'))).length ≤ fuel := by
        omega
      obtain ⟨m, hm, c, hmem, hcyc⟩ :=
        peelWithSteps_false_exists_cycle rank k fuel _ hlt hfalse
      exact ⟨m, hm, c, fun i => (List.mem_filter.mp (hmem i)).1, hcyc⟩

/-- Every active edge `e : Sym2 (Fin n)` has a canonical ordered representative in `activeEdgeList`. -/
private theorem exists_rep_in_activeEdgeList {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {rank : Fin n → Fin n → ℕ} {k : Fin n → ℕ} {e : Sym2 (Fin n)}
    (hact : IsActiveEdge G rank k e) :
    ∃ p ∈ activeEdgeList G rank k, s(p.1, p.2) = e := by
  obtain ⟨u, v, rfl, hadj, hu, hv⟩ := hact
  have hne : u ≠ v := G.ne_of_adj hadj
  have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · refine ⟨(u, v), ?_, rfl⟩
    rw [mem_activeEdgeList_iff]
    exact ⟨hlt, ⟨u, v, rfl, hadj, hu, hv⟩⟩
  · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
    rw [mem_activeEdgeList_iff]
    exact ⟨hgt, ⟨v, u, rfl, hadj.symm, hv, hu⟩⟩

/-- **Exact correctness of `decideStrongConverges` with respect to `ActiveJumpAcyclic`**:
the computable decision procedure returns `true` if and only if the active-jump graph is acyclic. -/
theorem decideStrongConverges_iff_activeJumpAcyclic
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → Fin n → ℕ) (k : Fin n → ℕ) :
    decideStrongConverges G rank k = true ↔ ActiveJumpAcyclic G rank k := by
  unfold decideStrongConverges decideStrongConvergesWithSteps
  dsimp only
  constructor
  · intro htrue m hm c hcyc
    have hact : ∀ i : Fin m, IsActiveEdge G rank k (c i) := fun i => (hcyc i).1
    have hrep : ∀ i : Fin m, ∃ p ∈ activeEdgeList G rank k, s(p.1, p.2) = c i :=
      fun i => exists_rep_in_activeEdgeList (hact i)
    let cp : Fin m → Fin n × Fin n := fun i => Classical.choose (hrep i)
    have hcp_mem : ∀ i : Fin m, cp i ∈ activeEdgeList G rank k :=
      fun i => (Classical.choose_spec (hrep i)).1
    have hcp_eq : ∀ i : Fin m, s((cp i).1, (cp i).2) = c i :=
      fun i => (Classical.choose_spec (hrep i)).2
    refine peelWithSteps_true_no_cycle rank k _ _ htrue m hm cp hcp_mem fun i => ?_
    have h1 := ((mem_activeEdgeList_iff G rank k).mp (hcp_mem i)).2
    have h2 := ((mem_activeEdgeList_iff G rank k).mp
      (hcp_mem ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)).2
    rw [pairJumpBool_eq_true_iff h1 h2, hcp_eq i, hcp_eq]
    exact hcyc i
  · intro hacyc
    by_contra hne
    have hfalse : (peelWithSteps rank k (activeEdgeList G rank k).length
        (activeEdgeList G rank k)).1 = false := by
      cases h : (peelWithSteps rank k (activeEdgeList G rank k).length
          (activeEdgeList G rank k)).1
      · rfl
      · exact absurd h hne
    obtain ⟨m, hm, cp, hmem, hcyc⟩ :=
      peelWithSteps_false_exists_cycle rank k _ _ le_rfl hfalse
    refine hacyc m hm (fun i => s((cp i).1, (cp i).2)) fun i => ?_
    have h1 := ((mem_activeEdgeList_iff G rank k).mp (hmem i)).2
    have h2 := ((mem_activeEdgeList_iff G rank k).mp
      (hmem ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)).2
    exact (pairJumpBool_eq_true_iff h1 h2).mp (hcyc i)

/-- **Decision theorem for Theorem 5 (vector form)**:
on any strict profile `p` on `Fin n` and any threshold vector `k` (`∀ v, 1 ≤ k v`),
`decideStrongConverges G p.rank k = true ↔ VecStrongConverges G p.rank k`.
(See `decideStrongConvergesWithSteps_spec` for the accompanying arithmetic tally bounds.) -/
theorem decideStrongConverges_iff_vecStrongConverges
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : GraphProfile G)
    {k : Fin n → ℕ} (hk : ∀ v, 1 ≤ k v) :
    decideStrongConverges G p.rank k = true ↔ VecStrongConverges G p.rank k :=
  (decideStrongConverges_iff_activeJumpAcyclic G p.rank k).trans
    (vecStrongConverges_iff_activeJumpAcyclic p hk).symm

/-- **Decision theorem for Theorem 5 (scalar form)**. -/
theorem decideStrongConverges_iff_strongConverges
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : GraphProfile G)
    {k : ℕ} (hk : 1 ≤ k) :
    decideStrongConverges G p.rank (fun _ => k) = true ↔ StrongConverges G p.rank k :=
  decideStrongConverges_iff_vecStrongConverges G p (fun _ => hk)

/-- Combined correctness theorem and arithmetic tally bounds for Theorem 5. -/
theorem decideStrongConvergesWithSteps_spec
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : GraphProfile G)
    {k : Fin n → ℕ} (hk : ∀ v, 1 ≤ k v) :
    let res := decideStrongConvergesWithSteps G p.rank k
    (res.1 = true ↔ VecStrongConverges G p.rank k) ∧
    res.2 ≤ 2 * n ^ 2 + (activeEdgeList G p.rank k).length ^ 3 ∧
    res.2 ≤ 2 * n ^ 2 + n ^ 6 :=
  ⟨decideStrongConverges_iff_vecStrongConverges G p hk,
   decideStrongConverges_steps_le G p.rank k,
   decideStrongConverges_steps_le_poly G p.rank k⟩

end CorrectnessAndComplexity

end Roommates.Convergence.PolyDecision
