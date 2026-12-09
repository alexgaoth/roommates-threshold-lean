import Convergence.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-
# Polynomial-Length `k`-Dynamics Reachability at Maximum Degree `2k`

For any finite simple graph `G` on `n = Fintype.card α` vertices with maximum degree at most
`2 * k` (`1 ≤ k`), any strict preference profile `p : GraphProfile G`, and any acceptable start
matching `μ₀`, this module proves that every matching `μ` reachable from `μ₀` by `k`-blocking
moves is reached by a `k`-dynamics of length at most `n ^ 3`:

- `kReachable_short_of_degree_le_two_mul`:
  `KReachable G p.rank k μ₀ μ → ∃ h' σ, h' ≤ (Fintype.card α) ^ 3 ∧ IsKDynamics G p.rank k σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ`.
- `exists_kStable_reachable_iff_short_of_degree_le_two_mul`:
  reaching a `k`-stable matching from `μ₀` is equivalent to reaching one by a `k`-dynamics of
  length at most `(Fintype.card α) ^ 3`.

## Proof summary
Assign integer edge weights in `{0, 1, 2, 5}`: `5` for `Frozen` edges (both endpoints rank each
other `≤ k`), `2` for `ERevUndir` edges (one endpoint has degree `2 * k` and ranks the other
`k + 1` while the other ranks it `1`), `1` for remaining edges where both ranks are `≤ k + 1`,
and `0` otherwise. Twice the sum of weights over matched edges gives an even potential
`psi2 ≤ 10 * (n / 2)`. At maximum degree at most `2 * k`, every `k`-blocking step either increases
`psi2` by at least `2` or is a reversible token step along a directed edge pair `u → v → w` of the
subgraph `ERev` (whose out-degree and in-degree are both at most `1`). Between potential
increases, token steps partition into independent directed paths and directed cycles (cycles have
length `L ≥ 3`, and components of size `≤ 2` admit no token steps). Each path component uses at
most `L ^ 2 / 4` steps directly, and each cycle component is lifted to periodic sequences on `ℤ`,
shifted by a maximal even offset, and rebuilt greedily in at most `L ^ 2 / 4` steps. Summing over
at most `5 * (n / 2) + 1` token phases and `5 * (n / 2)` potential-increasing steps gives at most
`(5 * (n / 2) + 1) * (if n ≤ 2 then 0 else n ^ 2 / 4) + 5 * (n / 2) ≤ n ^ 3` moves.

## External complexity facts (not formalized in Lean)
- Because validity of a `k`-blocking move and `k`-stability of a matching are verifiable in
  polynomial time in `n`, a `k`-dynamics of length at most `n ^ 3` is a polynomial-size witness.
  Hence both target reachability (`KReachable G p.rank k μ₀ μ`) and reachability to a `k`-stable
  matching (`∃ μ, KReachable G p.rank k μ₀ μ ∧ IsKStable G p.rank k μ`) at maximum degree at most
  `2 * k` belong to NP.
- Combined with the degree-`2k` 3-SAT reduction from the empty matching in
  `Convergence.WeakProfileDeg2k` (for `k ≥ 2`) and NP-completeness of 3-SAT, deciding reachability
  to a `k`-stable matching at maximum degree at most `2 * k` is NP-complete for each fixed `k ≥ 2`
  (or unary `k`).

## Relation to other modules
- Contrasts with exponential shortest-path lengths to a `k`-stable matching on complete lists in
  `Convergence.ShortestPathExp` (`k ≥ 2`), and with PSPACE-hardness of reachability to a `k`-stable
  matching at higher maximum degree (`Convergence.ReachQBFComplete`, `Convergence.ReachQBFDeg` at
  degree `4k + 2`, and `Convergence.ReachQBFLow` at degree `3k`).
- Distinct from `Convergence.ExponentialLength`, which gives lower bounds on longest dynamics
  rather than shortest paths.

## Scope and limits
- Applies to strict incomplete-list profiles (`GraphProfile G`) with maximum degree at most
  `2 * k` and `1 ≤ k`.
- Makes no claim for graphs of maximum degree `2 * k + 1` or higher (where `psi2` monotonicity
  fails and `ERev` no longer has bounded in-degree and out-degree `≤ 1`).
- Makes no claim about deciding `WeakConverges` (reachability from every acceptable start
  simultaneously); see `Convergence.WeakProfileEachDeg` for the degree-`2k` coNP reduction of the
  each-start problem.
- Makes no claim that the cubic exponent `3` in `n ^ 3` is minimal; computed pure `ERev` cycle
  families (not formalized in Lean) already achieve quadratic shortest paths `Ω(n ^ 2)`.
-/

namespace Roommates.Convergence.ReachDeg2kShort

open Roommates Roommates.Convergence

private theorem kReachable_of_isKDynamics {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ}
    {σ : Fin (h + 1) → Matching α} (hd : IsKDynamics G rank k σ) :
    KReachable G rank k (σ 0) (σ (Fin.last h)) := by
  induction h with
  | zero => exact Relation.ReflTransGen.refl
  | succ h ih =>
    have hpre : IsKDynamics G rank k (fun i : Fin (h + 1) => σ i.castSucc) :=
      ⟨hd.1, fun t => hd.2 t.castSucc⟩
    exact Relation.ReflTransGen.tail (ih hpre) (hd.2 (Fin.last h))

private theorem kReachable_isAcceptable_right {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ₀ μ : Matching α}
    (hacc : IsAcceptable G μ₀) (hr : KReachable G rank k μ₀ μ) : IsAcceptable G μ := by
  induction hr with
  | refl => exact hacc
  | tail _ hstep _ => exact hstep.isAcceptable_right

private theorem exists_isKDynamics_zero {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ : Matching α}
    (hacc : IsAcceptable G μ) :
    ∃ (σ : Fin 1 → Matching α), IsKDynamics G rank k σ ∧ σ 0 = μ ∧ σ (Fin.last 0) = μ :=
  ⟨fun _ => μ, ⟨hacc, fun t => Fin.elim0 t⟩, rfl, rfl⟩

private theorem exists_isKDynamics_one {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ₁ μ₂ : Matching α}
    (hstep : KBlockingStep G rank k μ₁ μ₂) :
    ∃ (σ : Fin 2 → Matching α), IsKDynamics G rank k σ ∧ σ 0 = μ₁ ∧ σ (Fin.last 1) = μ₂ := by
  refine ⟨fun i => if i.val = 0 then μ₁ else μ₂, ⟨hstep.1, fun t => ?_⟩, rfl, rfl⟩
  rcases t with ⟨tv, htv⟩
  have ht0 : tv = 0 := by omega
  subst ht0
  exact hstep

private theorem exists_isKDynamics_append {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k h₁ h₂ : ℕ}
    {σ₁ : Fin (h₁ + 1) → Matching α} {σ₂ : Fin (h₂ + 1) → Matching α}
    (hd₁ : IsKDynamics G rank k σ₁) (hd₂ : IsKDynamics G rank k σ₂)
    (hjoin : σ₁ (Fin.last h₁) = σ₂ 0) :
    ∃ (σ : Fin (h₁ + h₂ + 1) → Matching α),
      IsKDynamics G rank k σ ∧ σ 0 = σ₁ 0 ∧ σ (Fin.last (h₁ + h₂)) = σ₂ (Fin.last h₂) := by
  let σ : Fin (h₁ + h₂ + 1) → Matching α := fun i =>
    if hi : i.val ≤ h₁ then σ₁ ⟨i.val, by omega⟩
    else σ₂ ⟨i.val - h₁, by omega⟩
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [σ] using hd₁.1
  · intro t
    by_cases ht : t.val < h₁
    · have h1 : σ t.castSucc = σ₁ ⟨t.val, by omega⟩ := by
        simp only [σ, Fin.coe_castSucc, show t.val ≤ h₁ by omega, dite_true]
      have h2 : σ t.succ = σ₁ ⟨t.val + 1, by omega⟩ := by
        simp only [σ, Fin.val_succ, show t.val + 1 ≤ h₁ by omega, dite_true]
      rw [h1, h2]
      exact hd₁.2 ⟨t.val, ht⟩
    · have h1 : σ t.castSucc = σ₂ ⟨t.val - h₁, by omega⟩ := by
        by_cases heq : t.val = h₁
        · simp only [σ, Fin.coe_castSucc, heq, le_refl, dite_true]
          have hfin : (⟨h₁, by omega⟩ : Fin (h₁ + 1)) = Fin.last h₁ := Fin.ext rfl
          rw [hfin, hjoin]
          congr 1; exact Fin.ext (by simp)
        · simp only [σ, Fin.coe_castSucc, show ¬ t.val ≤ h₁ by omega, dite_false]
      have h2 : σ t.succ = σ₂ ⟨t.val - h₁ + 1, by omega⟩ := by
        simp only [σ, Fin.val_succ, show ¬ t.val + 1 ≤ h₁ by omega, dite_false]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [h1, h2]
      exact hd₂.2 ⟨t.val - h₁, by omega⟩
  · simp [σ]
  · by_cases hh2 : h₂ = 0
    · subst hh2
      simp only [σ, Nat.add_zero, Fin.val_last, le_refl, dite_true]
      have hfin : (⟨h₁, by omega⟩ : Fin (h₁ + 1)) = Fin.last h₁ := Fin.ext rfl
      rw [hfin, hjoin]; rfl
    · simp only [σ, Fin.val_last, show ¬ h₁ + h₂ ≤ h₁ by omega, dite_false]
      congr 1; exact Fin.ext (by dsimp [Fin.last]; omega)

private theorem poly_bound_arith (n : ℕ) :
    (5 * (n / 2) + 1) * (if n ≤ 2 then 0 else n ^ 2 / 4) + 5 * (n / 2) ≤ n ^ 3 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n + 5 =>
    set m := n + 5
    have hm : 5 ≤ m := by omega
    rw [if_neg (by omega)]
    have h1 : 8 * ((5 * (m / 2) + 1) * (m ^ 2 / 4) + 5 * (m / 2)) ≤
        (5 * m + 2) * m ^ 2 + 20 * m := by
      have ha : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have hb : 4 * (m ^ 2 / 4) ≤ m ^ 2 := Nat.mul_div_le (m ^ 2) 4
      have hmul : (2 * (5 * (m / 2) + 1)) * (4 * (m ^ 2 / 4)) ≤ (5 * m + 2) * m ^ 2 :=
        Nat.mul_le_mul (by omega) hb
      calc 8 * ((5 * (m / 2) + 1) * (m ^ 2 / 4) + 5 * (m / 2))
          = (2 * (5 * (m / 2) + 1)) * (4 * (m ^ 2 / 4)) + 20 * (2 * (m / 2)) := by ring
        _ ≤ (5 * m + 2) * m ^ 2 + 20 * m := Nat.add_le_add hmul (Nat.mul_le_mul_left 20 ha)
    have h2 : (5 * m + 2) * m ^ 2 + 20 * m ≤ 8 * m ^ 3 := by
      have h3 : 2 * m + 20 ≤ 3 * m ^ 2 := by
        have : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm
        have : m ^ 2 = m * m := sq m
        omega
      have h4 : (2 * m + 20) * m ≤ (3 * m ^ 2) * m := Nat.mul_le_mul_right m h3
      calc (5 * m + 2) * m ^ 2 + 20 * m
          = 5 * m ^ 3 + (2 * m + 20) * m := by ring
        _ ≤ 5 * m ^ 3 + (3 * m ^ 2) * m := Nat.add_le_add_left h4 _
        _ = 8 * m ^ 3 := by ring
    omega

private theorem sq_div4_add_le (a b : ℕ) :
    a ^ 2 / 4 + b ^ 2 / 4 ≤ (a + b) ^ 2 / 4 := by
  have ha : 4 * (a ^ 2 / 4) ≤ a ^ 2 := Nat.mul_div_le (a ^ 2) 4
  have hb : 4 * (b ^ 2 / 4) ≤ b ^ 2 := Nat.mul_div_le (b ^ 2) 4
  have h1 : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
    calc a ^ 2 + b ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * a * b := Nat.le_add_right _ _
      _ = (a + b) ^ 2 := by ring
  have h2 : 4 * (a ^ 2 / 4 + b ^ 2 / 4) ≤ (a + b) ^ 2 := by omega
  omega

section EdgeWeights

variable {α : Type*} [Fintype α]
variable (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (k : ℕ)

private def Frozen (a b : α) : Prop :=
  G.Adj a b ∧ p.rank a b ≤ k ∧ p.rank b a ≤ k

private def ERev (a b : α) : Prop :=
  G.Adj a b ∧ G.degree a = 2 * k ∧ p.rank a b = k + 1 ∧ p.rank b a = 1

private def ERevUndir (a b : α) : Prop :=
  ERev G p k a b ∨ ERev G p k b a

private noncomputable def edgeWeight (a b : α) : ℕ :=
  open Classical in
  if Frozen G p k a b then 5
  else if ERevUndir G p k a b then 2
  else if G.Adj a b ∧ p.rank a b ≤ k + 1 ∧ p.rank b a ≤ k + 1 then 1
  else 0

private noncomputable def psi2 (μ : Matching α) : ℕ :=
  ∑ v : α, edgeWeight G p k v (μ.val v)

private theorem frozen_symm {a b : α} (h : Frozen G p k a b) : Frozen G p k b a :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem erevUndir_symm {a b : α} (h : ERevUndir G p k a b) : ERevUndir G p k b a :=
  h.symm

private theorem edgeWeight_symm (a b : α) :
    edgeWeight G p k a b = edgeWeight G p k b a := by
  classical
  unfold edgeWeight
  have hf : Frozen G p k a b ↔ Frozen G p k b a := ⟨frozen_symm G p k, frozen_symm G p k⟩
  have he : ERevUndir G p k a b ↔ ERevUndir G p k b a := ⟨erevUndir_symm G p k, erevUndir_symm G p k⟩
  have ha : (G.Adj a b ∧ p.rank a b ≤ k + 1 ∧ p.rank b a ≤ k + 1) ↔
      (G.Adj b a ∧ p.rank b a ≤ k + 1 ∧ p.rank a b ≤ k + 1) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  simp only [hf, he, ha]

private theorem edgeWeight_self (a : α) : edgeWeight G p k a a = 0 := by
  classical
  simp [edgeWeight, Frozen, ERevUndir, ERev]

private theorem edgeWeight_le_five (a b : α) : edgeWeight G p k a b ≤ 5 := by
  classical
  unfold edgeWeight
  split_ifs <;> omega

private theorem erev_irrefl {a : α} : ¬ ERev G p k a a :=
  fun h => G.loopless a h.1

private theorem erev_asymm {a b : α} (hk : 1 ≤ k) (h1 : ERev G p k a b) (h2 : ERev G p k b a) :
    False := by
  have := h1.2.2.1; have := h2.2.2.2; omega

private theorem erev_out_unique {u v₁ v₂ : α} (h1 : ERev G p k u v₁) (h2 : ERev G p k u v₂) :
    v₁ = v₂ :=
  p.rank_inj u v₁ v₂ h1.1 h2.1 (by rw [h1.2.2.1, h2.2.2.1])

private theorem erev_in_unique {u₁ u₂ v : α} (h1 : ERev G p k u₁ v) (h2 : ERev G p k u₂ v) :
    u₁ = u₂ :=
  p.rank_inj v u₁ u₂ h1.1.symm h2.1.symm (by rw [h1.2.2.2, h2.2.2.2])

private theorem psi2_even_and_le (μ : Matching α) :
    2 ∣ psi2 G p k μ ∧ psi2 G p k μ ≤ 10 * (Fintype.card α / 2) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let Lo : Finset α := Finset.univ.filter (fun v => (e v).val < (e (μ.val v)).val)
  let Hi : Finset α := Finset.univ.filter (fun v => (e (μ.val v)).val < (e v).val)
  have hdisj : Disjoint Lo Hi := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hbij : ∑ v ∈ Hi, edgeWeight G p k v (μ.val v) = ∑ v ∈ Lo, edgeWeight G p k v (μ.val v) := by
    refine Finset.sum_nbij (fun v => μ.val v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Lo, Hi, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [μ.2 v]
    · intro a _ b _ hab; exact μ.val.injective hab
    · intro v hv
      simp only [Lo, Hi, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image,
        Finset.mem_coe] at hv ⊢
      exact ⟨μ.val v, by rwa [μ.2 v], μ.2 v⟩
    · intro v _; rw [μ.2 v, edgeWeight_symm]
  have hcard_eq : Hi.card = Lo.card := by
    refine Finset.card_bij (fun v _ => μ.val v) ?_ ?_ ?_
    · intro v hv
      simp only [Lo, Hi, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [μ.2 v]
    · intro a _ b _ hab; exact μ.val.injective hab
    · intro v hv
      simp only [Lo, Hi, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨μ.val v, by rwa [μ.2 v], μ.2 v⟩
  have hsum : psi2 G p k μ = 2 * ∑ v ∈ Lo, edgeWeight G p k v (μ.val v) := by
    unfold psi2
    have hsplit : ∑ v : α, edgeWeight G p k v (μ.val v) =
        ∑ v ∈ Lo ∪ Hi, edgeWeight G p k v (μ.val v) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro v _ hv
      simp only [Lo, Hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hv
      have heq : (e v).val = (e (μ.val v)).val := by omega
      have hvv : v = μ.val v := e.injective (Fin.ext heq)
      rw [← hvv, edgeWeight_self]
    rw [hsplit, Finset.sum_union hdisj, hbij, two_mul]
  have hcard_le : 2 * Lo.card ≤ Fintype.card α := by
    have hsub : (Lo ∪ Hi).card ≤ (Finset.univ : Finset α).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_univ] at hsub
    omega
  have hlo_sum : ∑ v ∈ Lo, edgeWeight G p k v (μ.val v) ≤ Lo.card * 5 := by
    calc ∑ v ∈ Lo, edgeWeight G p k v (μ.val v)
        ≤ ∑ _v ∈ Lo, 5 := Finset.sum_le_sum (fun v _ => edgeWeight_le_five G p k v (μ.val v))
      _ = Lo.card * 5 := by simp
  refine ⟨⟨∑ v ∈ Lo, edgeWeight G p k v (μ.val v), hsum⟩, ?_⟩
  omega

end EdgeWeights

section StepAnalysis

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (k : ℕ)

private theorem psi2_blockingMove_eq (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    psi2 G p k (blockingMove μ hij hneq) +
      2 * edgeWeight G p k i (μ.val i) + 2 * edgeWeight G p k j (μ.val j) =
    psi2 G p k μ + 2 * edgeWeight G p k i j := by
  classical
  let μ' := blockingMove μ hij hneq
  let S : Finset α := {i, j, μ.val i, μ.val j}
  have hout : ∀ x ∈ (Finset.univ \ S),
      edgeWeight G p k x (μ'.val x) = edgeWeight G p k x (μ.val x) := by
    intro x hx
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    rw [blockingMove_apply_other μ hij hneq hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
  have hsplit : ∀ f : α → ℕ, ∑ x : α, f x = (∑ x ∈ S, f x) + ∑ x ∈ Finset.univ \ S, f x := by
    intro f
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hsum_out : ∑ x ∈ Finset.univ \ S, edgeWeight G p k x (μ'.val x) =
      ∑ x ∈ Finset.univ \ S, edgeWeight G p k x (μ.val x) :=
    Finset.sum_congr rfl hout
  have hji : j ≠ i := hij.symm
  have hneq' : μ.val j ≠ i := fun h => hneq (by rw [← h, μ.2])
  have hmu_ne : μ.val i ≠ μ.val j := fun h => hij (μ.val.injective h)
  have hμ'i : μ'.val i = j := blockingMove_apply_left μ hij hneq
  have hμ'j : μ'.val j = i := blockingMove_apply_right μ hij hneq
  have hμ'oi : μ.val i ≠ i → μ'.val (μ.val i) = μ.val i := by
    intro hne
    simp [μ', blockingMove, blockingMoveFun, hne, hneq]
  have hμ'oj : μ.val j ≠ j → μ'.val (μ.val j) = μ.val j := by
    intro hne
    simp [μ', blockingMove, blockingMoveFun, hne, hneq']
  have hS : (∑ x ∈ S, edgeWeight G p k x (μ'.val x)) +
      2 * edgeWeight G p k i (μ.val i) + 2 * edgeWeight G p k j (μ.val j) =
      (∑ x ∈ S, edgeWeight G p k x (μ.val x)) + 2 * edgeWeight G p k i j := by
    by_cases hi : μ.val i = i <;> by_cases hj : μ.val j = j
    · have hSeq : S = {i, j} := by
        ext x; simp [S, hi, hj]
      rw [hSeq, Finset.sum_pair hij, Finset.sum_pair hij, hi, hj, hμ'i, hμ'j,
        edgeWeight_self, edgeWeight_self, edgeWeight_symm G p k j i]
      omega
    · have hSeq : S = {i, j, μ.val j} := by
        ext x; simp [S, hi]; tauto
      have hj_notin : j ∉ ({μ.val j} : Finset α) := by simp [Ne.symm hj]
      have hi_notin : i ∉ ({j, μ.val j} : Finset α) := by simp [hij, Ne.symm hneq']
      rw [hSeq, Finset.sum_insert hi_notin, Finset.sum_insert hj_notin, Finset.sum_singleton,
        Finset.sum_insert hi_notin, Finset.sum_insert hj_notin, Finset.sum_singleton,
        hμ'i, hμ'j, hμ'oj hj, hi, μ.2 j, edgeWeight_self, edgeWeight_self,
        edgeWeight_symm G p k j i, edgeWeight_symm G p k (μ.val j) j]
      omega
    · have hSeq : S = {i, j, μ.val i} := by
        ext x; simp [S, hj]; tauto
      have hj_notin : j ∉ ({μ.val i} : Finset α) := by simp [Ne.symm hneq]
      have hi_notin : i ∉ ({j, μ.val i} : Finset α) := by simp [hij, Ne.symm hi]
      rw [hSeq, Finset.sum_insert hi_notin, Finset.sum_insert hj_notin, Finset.sum_singleton,
        Finset.sum_insert hi_notin, Finset.sum_insert hj_notin, Finset.sum_singleton,
        hμ'i, hμ'j, hμ'oi hi, hj, μ.2 i, edgeWeight_self, edgeWeight_self,
        edgeWeight_symm G p k j i, edgeWeight_symm G p k (μ.val i) i]
      omega
    · have hoi_notin : μ.val i ∉ ({μ.val j} : Finset α) := by simp [hmu_ne]
      have hj_notin : j ∉ ({μ.val i, μ.val j} : Finset α) := by simp [Ne.symm hneq, Ne.symm hj]
      have hi_notin : i ∉ ({j, μ.val i, μ.val j} : Finset α) := by
        simp [hij, Ne.symm hi, Ne.symm hneq']
      change (∑ x ∈ insert i (insert j (insert (μ.val i) {μ.val j})), edgeWeight G p k x (μ'.val x)) +
          2 * edgeWeight G p k i (μ.val i) + 2 * edgeWeight G p k j (μ.val j) =
        (∑ x ∈ insert i (insert j (insert (μ.val i) {μ.val j})), edgeWeight G p k x (μ.val x)) +
          2 * edgeWeight G p k i j
      rw [Finset.sum_insert hi_notin, Finset.sum_insert hj_notin, Finset.sum_insert hoi_notin,
        Finset.sum_singleton, Finset.sum_insert hi_notin, Finset.sum_insert hj_notin,
        Finset.sum_insert hoi_notin, Finset.sum_singleton,
        hμ'i, hμ'j, hμ'oi hi, hμ'oj hj, μ.2 i, μ.2 j,
        edgeWeight_self, edgeWeight_self, edgeWeight_symm G p k j i,
        edgeWeight_symm G p k (μ.val i) i, edgeWeight_symm G p k (μ.val j) j]
      omega
  unfold psi2
  rw [hsplit (fun x => edgeWeight G p k x (μ'.val x)),
    hsplit (fun x => edgeWeight G p k x (μ.val x)), hsum_out]
  omega

private def TokenStepAt (u v w : α) (μ μ' : Matching α) : Prop :=
  ERev G p k u v ∧ ERev G p k v w ∧ μ.val u = u ∧ μ.val v = w ∧
  μ'.val u = v ∧ μ'.val v = u ∧ μ'.val w = w ∧
  ∀ x, x ≠ u → x ≠ v → x ≠ w → μ'.val x = μ.val x

omit [DecidableEq α] in
private theorem tokenStepAt_distinct {u v w : α} {μ μ' : Matching α}
    (ht : TokenStepAt G p k u v w μ μ') : u ≠ v ∧ v ≠ w ∧ u ≠ w := by
  have huv : u ≠ v := G.ne_of_adj ht.1.1
  have hvw : v ≠ w := G.ne_of_adj ht.2.1.1
  have huw : u ≠ w := by
    intro h; subst h
    have h1 : μ.val u = v := by rw [← ht.2.2.2.1, μ.2]
    rw [ht.2.2.1] at h1
    exact huv h1
  exact ⟨huv, hvw, huw⟩

private theorem tokenStepAt_to_kBlockingStep {u v w : α} {μ μ' : Matching α}
    (hacc : IsAcceptable G μ) (ht : TokenStepAt G p k u v w μ μ') :
    KBlockingStep G p.rank k μ μ' ∧ psi2 G p k μ' = psi2 G p k μ := by
  rcases ht with ⟨huv, hvw, hmu, hmv, hmu', hmv', hmw', hoth⟩
  have hne : μ.val u ≠ v := by rw [hmu]; exact G.ne_of_adj huv.1
  have hb : IsKBlockingPair G p.rank k μ u v := by
    refine ⟨huv.1, hne, ?_, ?_⟩
    · rw [hmu, p.rank_self u, huv.2.1, huv.2.2.1]; omega
    · rw [hmv, huv.2.2.2, hvw.2.2.1]; omega
  have heq : μ' = blockingMove μ (G.ne_of_adj hb.1) hb.2.1 := by
    apply Subtype.ext; apply Equiv.ext; intro x
    by_cases hxu : x = u
    · subst hxu; rw [hmu', blockingMove_apply_left]
    by_cases hxv : x = v
    · subst hxv; rw [hmv', blockingMove_apply_right]
    by_cases hxw : x = w
    · subst hxw; rw [hmw']
      simp [blockingMove, blockingMoveFun, hxu, hxv, hmv]
    · rw [hoth x hxu hxv hxw, blockingMove_apply_other μ (G.ne_of_adj hb.1) hb.2.1 hxu hxv
        (by rwa [hmu]) (by rwa [hmv])]
  have hpsi : psi2 G p k μ' = psi2 G p k μ := by
    have hpeq := psi2_blockingMove_eq G p k μ (G.ne_of_adj hb.1) hb.2.1
    rw [← heq, hmu, hmv, edgeWeight_self] at hpeq
    have hwu : edgeWeight G p k u v = 2 := by
      classical
      have hnf : ¬ Frozen G p k u v := fun hf => by have := hf.2.1; have := huv.2.2.1; omega
      simp [edgeWeight, hnf, ERevUndir, huv]
    have hwv : edgeWeight G p k v w = 2 := by
      classical
      have hnf : ¬ Frozen G p k v w := fun hf => by have := hf.2.1; have := hvw.2.2.1; omega
      simp [edgeWeight, hnf, ERevUndir, hvw]
    rw [hwu, hwv] at hpeq
    omega
  exact ⟨⟨hacc, u, v, hb, heq⟩, hpsi⟩

omit [DecidableEq α] in
private theorem not_frozen_of_improve {a b c : α} (hacc_ab : G.Adj a b)
    (himp : p.rank a b + k ≤ p.rank a c) : ¬ Frozen G p k a c := by
  intro hf
  have h1 := p.rank_pos a b hacc_ab
  have h2 := hf.2.1
  omega

private theorem step_classify_single_matched (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    {μ : Matching α} (hacc : IsAcceptable G μ) {u v : α}
    (hb : IsKBlockingPair G p.rank k μ u v) (hu : μ.val u = u) (hv : μ.val v ≠ v) :
    let μ' := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
    psi2 G p k μ + 2 ≤ psi2 G p k μ' ∨
      (psi2 G p k μ' = psi2 G p k μ ∧ TokenStepAt G p k u v (μ.val v) μ μ') := by
  classical
  set w := μ.val v
  set μ' := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hadj_vw : G.Adj v w := (hacc v).resolve_left hv
  have hdu := hdeg u; have hdv := hdeg v
  have hru_le : p.rank u v ≤ k + 1 := by
    have := hb.2.2.1; rw [hu, p.rank_self u] at this; omega
  have hrv_le : p.rank v u ≤ k := by
    have h1 : p.rank v u + k ≤ p.rank v w := hb.2.2.2
    have h2 := p.rank_le v w hadj_vw
    omega
  have hnf_vw : ¬ Frozen G p k v w := not_frozen_of_improve G p k hb.1.symm hb.2.2.2
  have hpeq := psi2_blockingMove_eq G p k μ (G.ne_of_adj hb.1) hb.2.1
  have hw_u : edgeWeight G p k u (μ.val u) = 0 := by rw [hu, edgeWeight_self]
  rw [hw_u] at hpeq
  change psi2 G p k μ' + 2 * 0 + 2 * edgeWeight G p k v w = psi2 G p k μ + 2 * edgeWeight G p k u v at hpeq
  have hw_vw_le2 : edgeWeight G p k v w ≤ 2 := by
    unfold edgeWeight; simp only [hnf_vw, ite_false]; split_ifs <;> omega
  by_cases hru_k : p.rank u v ≤ k
  · left
    have hf_uv : Frozen G p k u v := ⟨hb.1, hru_k, hrv_le⟩
    have hw_uv : edgeWeight G p k u v = 5 := by simp [edgeWeight, hf_uv]
    omega
  · have hru_eq : p.rank u v = k + 1 := by omega
    have hdu_eq : G.degree u = 2 * k := by
      have := hb.2.2.1; rw [hu, p.rank_self u] at this; omega
    by_cases hvw_bad : k + 2 ≤ p.rank v w
    · left
      have hw_vw : edgeWeight G p k v w = 0 := by
        have hne : ¬ ERevUndir G p k v w := by
          rintro (h | h)
          · have := h.2.2.1; omega
          · have := h.2.2.2; omega
        have hnb : ¬ (G.Adj v w ∧ p.rank v w ≤ k + 1 ∧ p.rank w v ≤ k + 1) := by omega
        simp [edgeWeight, hnf_vw, hne, hnb]
      have hw_uv_ge1 : 1 ≤ edgeWeight G p k u v := by
        unfold edgeWeight
        split_ifs with h1 h2 h3
        · omega
        · omega
        · omega
        · exact absurd ⟨hb.1, hru_le, by omega⟩ h3
      omega
    · have h1 : p.rank v u + k ≤ p.rank v w := hb.2.2.2
      have hrv_1 : p.rank v u = 1 := by
        have := p.rank_pos v u hb.1.symm; omega
      have hvw_k1 : p.rank v w = k + 1 := by omega
      have herev_uv : ERev G p k u v := ⟨hb.1, hdu_eq, hru_eq, hrv_1⟩
      have hw_uv : edgeWeight G p k u v = 2 := by
        have hnf : ¬ Frozen G p k u v := fun hf => by have := hf.2.1; omega
        simp [edgeWeight, hnf, ERevUndir, herev_uv]
      by_cases herev_vw : ERev G p k v w
      · right
        have hw_vw : edgeWeight G p k v w = 2 := by
          simp [edgeWeight, hnf_vw, ERevUndir, herev_vw]
        refine ⟨by omega, herev_uv, herev_vw, hu, rfl,
          blockingMove_apply_left _ _ _, blockingMove_apply_right _ _ _, ?_, ?_⟩
        · have hwu : μ.val v ≠ u := fun h => G.ne_of_adj hb.1 (by rw [← hu, ← h, μ.2])
          have hmv : μ.val v ≠ v := hv
          simp [μ', blockingMove, blockingMoveFun, hwu, hmv]
        · intro x hxu hxv hxw
          exact blockingMove_apply_other μ (G.ne_of_adj hb.1) hb.2.1 hxu hxv
            (by rwa [hu]) hxw
      · left
        have hne_vw : ¬ ERevUndir G p k v w := by
          rintro (h | h)
          · exact herev_vw h
          · have := h.2.2.2; omega
        have hw_vw_le1 : edgeWeight G p k v w ≤ 1 := by
          unfold edgeWeight; simp only [hnf_vw, hne_vw, ite_false]; split_ifs <;> omega
        omega

omit [Fintype α] in
private theorem blockingMove_symm_eq (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2])) := by
  apply Subtype.ext; apply Equiv.ext; intro x
  by_cases hxi : x = i
  · subst hxi; simp [blockingMove, blockingMoveFun, hij]
  by_cases hxj : x = j
  · subst hxj; simp [blockingMove, blockingMoveFun, hij.symm]
  simp [blockingMove, blockingMoveFun, hxi, hxj, or_comm]

private theorem step_classify (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    {μ μ' : Matching α} (hstep : KBlockingStep G p.rank k μ μ') :
    psi2 G p k μ + 2 ≤ psi2 G p k μ' ∨
      (psi2 G p k μ' = psi2 G p k μ ∧ ∃ u v w, TokenStepAt G p k u v w μ μ') := by
  classical
  rcases hstep with ⟨hacc, i, j, hb, rfl⟩
  by_cases hi : μ.val i = i <;> by_cases hj : μ.val j = j
  · left
    have hpeq := psi2_blockingMove_eq G p k μ (G.ne_of_adj hb.1) hb.2.1
    have hwi : edgeWeight G p k i (μ.val i) = 0 := by rw [hi, edgeWeight_self]
    have hwj : edgeWeight G p k j (μ.val j) = 0 := by rw [hj, edgeWeight_self]
    rw [hwi, hwj] at hpeq
    have hri : p.rank i j ≤ k + 1 := by
      have := hb.2.2.1; rw [hi, p.rank_self i] at this; have := hdeg i; omega
    have hrj : p.rank j i ≤ k + 1 := by
      have := hb.2.2.2; rw [hj, p.rank_self j] at this; have := hdeg j; omega
    have hw_ge1 : 1 ≤ edgeWeight G p k i j := by
      unfold edgeWeight; split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · exact absurd ⟨hb.1, hri, hrj⟩ h3
    omega
  · rcases step_classify_single_matched G p k hk hdeg hacc hb hi hj with h | ⟨hpsi, ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨hpsi, i, j, μ.val j, ht⟩
  · have hb' : IsKBlockingPair G p.rank k μ j i :=
      ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩
    rw [blockingMove_symm_eq μ (G.ne_of_adj hb.1) hb.2.1]
    rcases step_classify_single_matched G p k hk hdeg hacc hb' hj hi with h | ⟨hpsi, ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨hpsi, j, i, μ.val i, ht⟩
  · left
    have hpeq := psi2_blockingMove_eq G p k μ (G.ne_of_adj hb.1) hb.2.1
    have hadj_i : G.Adj i (μ.val i) := (hacc i).resolve_left hi
    have hadj_j : G.Adj j (μ.val j) := (hacc j).resolve_left hj
    have hri : p.rank i j ≤ k := by
      have := hb.2.2.1; have := p.rank_le i (μ.val i) hadj_i; have := hdeg i; omega
    have hrj : p.rank j i ≤ k := by
      have := hb.2.2.2; have := p.rank_le j (μ.val j) hadj_j; have := hdeg j; omega
    have hf : Frozen G p k i j := ⟨hb.1, hri, hrj⟩
    have hw_ij : edgeWeight G p k i j = 5 := by simp [edgeWeight, hf]
    have hnf_i : ¬ Frozen G p k i (μ.val i) := not_frozen_of_improve G p k hb.1 hb.2.2.1
    have hnf_j : ¬ Frozen G p k j (μ.val j) := not_frozen_of_improve G p k hb.1.symm hb.2.2.2
    have hwi_le2 : edgeWeight G p k i (μ.val i) ≤ 2 := by
      unfold edgeWeight; simp only [hnf_i, ite_false]; split_ifs <;> omega
    have hwj_le2 : edgeWeight G p k j (μ.val j) ≤ 2 := by
      unfold edgeWeight; simp only [hnf_j, ite_false]; split_ifs <;> omega
    omega

private def TokenStep (μ μ' : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∃ u v w, TokenStepAt G p k u v w μ μ'

private def TokenReachable : Matching α → Matching α → Prop :=
  Relation.ReflTransGen (TokenStep G p k)

private theorem tokenStep_psi2_eq {μ μ' : Matching α} (h : TokenStep G p k μ μ') :
    psi2 G p k μ' = psi2 G p k μ := by
  rcases h with ⟨hacc, u, v, w, ht⟩
  exact (tokenStepAt_to_kBlockingStep G p k hacc ht).2

private theorem tokenReachable_psi2_eq {μ₁ μ₂ : Matching α} (h : TokenReachable G p k μ₁ μ₂) :
    psi2 G p k μ₂ = psi2 G p k μ₁ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [tokenStep_psi2_eq G p k hstep, ih]

private theorem kReachable_psi2_le (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    {μ₁ μ₂ : Matching α} (h : KReachable G p.rank k μ₁ μ₂) :
    psi2 G p k μ₁ ≤ psi2 G p k μ₂ := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih =>
    rcases step_classify G p k hk hdeg hstep with hinc | ⟨heq, _⟩
    · omega
    · omega

private theorem split_first_nontoken (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    {μ₀ μ : Matching α} (hr : KReachable G p.rank k μ₀ μ) :
    TokenReachable G p k μ₀ μ ∨
      ∃ μ₁ μ₂, TokenReachable G p k μ₀ μ₁ ∧ KBlockingStep G p.rank k μ₁ μ₂ ∧
        psi2 G p k μ₁ + 2 ≤ psi2 G p k μ₂ ∧ KReachable G p.rank k μ₂ μ := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl .refl
  | head hstep hrest ih =>
    rcases step_classify G p k hk hdeg hstep with hinc | ⟨_, u, v, w, ht⟩
    · exact Or.inr ⟨_, _, .refl, hstep, hinc, hrest⟩
    · have hts : TokenStep G p k _ _ := ⟨hstep.1, u, v, w, ht⟩
      rcases ih with htr | ⟨μ₁, μ₂, htr, hst, hinc, htail⟩
      · exact Or.inl (.head hts htr)
      · exact Or.inr ⟨μ₁, μ₂, .head hts htr, hst, hinc, htail⟩

private theorem phase_decompose (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k) (T : ℕ)
    (htok : ∀ {μ₁ μ₂ : Matching α}, IsAcceptable G μ₁ → TokenReachable G p k μ₁ μ₂ →
      ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α), h ≤ T ∧
        IsKDynamics G p.rank k σ ∧ σ 0 = μ₁ ∧ σ (Fin.last h) = μ₂) :
    ∀ (d : ℕ) {μ₀ μ : Matching α}, IsAcceptable G μ₀ → KReachable G p.rank k μ₀ μ →
      psi2 G p k μ ≤ psi2 G p k μ₀ + 2 * d →
      ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α), h ≤ (d + 1) * T + d ∧
        IsKDynamics G p.rank k σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ := by
  intro d
  induction d with
  | zero =>
    intro μ₀ μ hacc hr hle
    rcases split_first_nontoken G p k hk hdeg hr with htr | ⟨μ₁, μ₂, htr, _, hinc, htail⟩
    · obtain ⟨h, σ, hl, hd, h0, hlast⟩ := htok hacc htr
      exact ⟨h, σ, by omega, hd, h0, hlast⟩
    · have h1 := tokenReachable_psi2_eq G p k htr
      have h2 := kReachable_psi2_le G p k hk hdeg htail
      omega
  | succ d ih =>
    intro μ₀ μ hacc hr hle
    rcases split_first_nontoken G p k hk hdeg hr with htr | ⟨μ₁, μ₂, htr, hst, hinc, htail⟩
    · obtain ⟨h, σ, hl, hd, h0, hlast⟩ := htok hacc htr
      have hT : T ≤ (d + 1 + 1) * T + (d + 1) := by
        have : 1 * T ≤ (d + 1 + 1) * T := Nat.mul_le_mul_right T (by omega)
        omega
      exact ⟨h, σ, le_trans hl hT, hd, h0, hlast⟩
    · have h1 := tokenReachable_psi2_eq G p k htr
      obtain ⟨h₁, σ₁, hl₁, hd₁, h0₁, hlast₁⟩ := htok hacc htr
      obtain ⟨σ₂, hd₂, h0₂, hlast₂⟩ := exists_isKDynamics_one hst
      obtain ⟨h₃, σ₃, hl₃, hd₃, h0₃, hlast₃⟩ :=
        ih hst.isAcceptable_right htail (by omega)
      obtain ⟨σ₁₂, hd₁₂, h0₁₂, hlast₁₂⟩ :=
        exists_isKDynamics_append hd₁ hd₂ (by rw [hlast₁, h0₂])
      obtain ⟨σ, hd, h0, hlast⟩ :=
        exists_isKDynamics_append hd₁₂ hd₃ (by rw [hlast₁₂, hlast₂, h0₃])
      refine ⟨h₁ + 1 + h₃, σ, ?_, hd, by rw [h0, h0₁₂, h0₁], by rw [hlast, hlast₃]⟩
      have hmul : (d + 1 + 1) * T = T + (d + 1) * T := by ring
      omega

end StepAnalysis

section UniversalCover

private structure PeriodicLift (L t : ℕ) (x : ℤ → ℤ) : Prop where
  ht : 1 ≤ t
  htL : t < L
  period : ∀ i : ℤ, x (i + (t : ℤ)) = x i + (L : ℤ)
  strict : ∀ i : ℤ, x i < x (i + 1)
  gap_odd : ∀ i : ℤ, ∃ m : ℤ, x (i + 1) - x i = 2 * m + 1

private theorem periodicLift_period_sub {L t : ℕ} {x : ℤ → ℤ} (hx : PeriodicLift L t x)
    (i : ℤ) : x (i - (t : ℤ)) = x i - (L : ℤ) := by
  have h := hx.period (i - (t : ℤ))
  rw [sub_add_cancel] at h
  omega

private theorem periodicLift_period_mul {L t : ℕ} {x : ℤ → ℤ} (hx : PeriodicLift L t x)
    (i q : ℤ) : x (i + q * (t : ℤ)) = x i + q * (L : ℤ) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : i + ((n : ℤ) + 1) * (t : ℤ) = (i + (n : ℤ) * (t : ℤ)) + (t : ℤ) := by ring
    rw [h1, hx.period, ih]; ring
  | pred n ih =>
    have h1 : i + (-(n : ℤ) - 1) * (t : ℤ) = (i + (-(n : ℤ)) * (t : ℤ)) - (t : ℤ) := by ring
    rw [h1, periodicLift_period_sub hx, ih]; ring

private theorem periodicLift_add_nat_le {L t : ℕ} {x : ℤ → ℤ} (hx : PeriodicLift L t x)
    (i : ℤ) (r : ℕ) : x i + (r : ℤ) ≤ x (i + (r : ℤ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : i + ((r + 1 : ℕ) : ℤ) = (i + (r : ℤ)) + 1 := by push_cast; ring
    have h2 := hx.strict (i + (r : ℤ))
    rw [h1]; push_cast; omega

private theorem periodicLift_shift2_even {L t : ℕ} {x : ℤ → ℤ} (hx : PeriodicLift L t x)
    (i : ℤ) (q : ℕ) : ∃ m : ℤ, x i - x (i - 2 * (q : ℤ)) = 2 * m := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    rcases ih with ⟨m, hm⟩
    set j := i - 2 * ((q + 1 : ℕ) : ℤ)
    rcases hx.gap_odd j with ⟨a, ha⟩
    rcases hx.gap_odd (j + 1) with ⟨b, hb⟩
    have hj2 : j + 1 + 1 = i - 2 * (q : ℤ) := by simp only [j]; push_cast; ring
    rw [hj2] at hb
    exact ⟨m + a + b + 1, by omega⟩

private theorem periodicLift_shift {L t : ℕ} {x : ℤ → ℤ} (hx : PeriodicLift L t x) (c : ℤ) :
    PeriodicLift L t (fun i => x (i - c)) where
  ht := hx.ht
  htL := hx.htL
  period i := by
    have h : i + (t : ℤ) - c = (i - c) + (t : ℤ) := by ring
    rw [h, hx.period]
  strict i := by
    have h : i + 1 - c = (i - c) + 1 := by ring
    rw [h]; exact hx.strict (i - c)
  gap_odd i := by
    have h : i + 1 - c = (i - c) + 1 := by ring
    rw [h]; exact hx.gap_odd (i - c)

private theorem exists_last_good (P : ℕ → Prop) (h0 : P 0) {N : ℕ} (hN : ¬ P N) :
    ∃ q : ℕ, P q ∧ ¬ P (q + 1) := by
  induction N with
  | zero => exact absurd h0 hN
  | succ n ih =>
    by_cases hn : P n
    · exact ⟨n, hn, hN⟩
    · exact ih hn

private theorem exists_shift_bound {L t : ℕ} {x y : ℤ → ℤ}
    (hx : PeriodicLift L t x) (hy : PeriodicLift L t y)
    (hle : ∀ i : ℤ, x i ≤ y i) (heven : ∀ i : ℤ, ∃ m : ℤ, y i - x i = 2 * m) :
    ∃ q : ℕ, let z : ℤ → ℤ := fun i => y (i - 2 * (q : ℤ))
      PeriodicLift L t z ∧ (∀ i : ℤ, x i ≤ z i) ∧
      (∀ i : ℤ, ∃ m : ℤ, z i - x i = 2 * m) ∧
      (∑ r : Fin t, (z (r : ℤ) - x (r : ℤ)).toNat / 2) ≤ L ^ 2 / 4 := by
  let Good : ℕ → Prop := fun q => ∀ i : ℤ, x i ≤ y (i - 2 * (q : ℤ))
  have hG0 : Good 0 := fun i => by simpa using hle i
  let N : ℕ := ((y 0 - x 0).toNat + 1) * t
  have hGN : ¬ Good N := by
    intro h
    have h0 := h 0
    have hmul : (0 : ℤ) - 2 * (N : ℤ) = 0 + (-2 * (((y 0 - x 0).toNat + 1 : ℕ) : ℤ)) * (t : ℤ) := by
      simp only [N]; push_cast; ring
    rw [hmul, periodicLift_period_mul hy] at h0
    have hLnat : 2 ≤ L := by have := hx.ht; have := hx.htL; omega
    have hmnat : 2 * ((y 0 - x 0).toNat + 1) * 2 ≤ 2 * ((y 0 - x 0).toNat + 1) * L :=
      Nat.mul_le_mul_left _ hLnat
    have hmulL : (2 * ((y 0 - x 0).toNat + 1) * 2 : ℤ) ≤
        2 * (((y 0 - x 0).toNat + 1 : ℕ) : ℤ) * (L : ℤ) := by exact_mod_cast hmnat
    have hneg : (-2 * (((y 0 - x 0).toNat + 1 : ℕ) : ℤ)) * (L : ℤ) =
        -(2 * (((y 0 - x 0).toNat + 1 : ℕ) : ℤ) * (L : ℤ)) := by ring
    rw [hneg] at h0
    have h0le := hle 0
    omega
  obtain ⟨q, hGq, hGq1⟩ := exists_last_good Good hG0 hGN
  refine ⟨q, ?_⟩
  dsimp only
  let z : ℤ → ℤ := fun i => y (i - 2 * (q : ℤ))
  have hz : PeriodicLift L t z := periodicLift_shift hy (2 * (q : ℤ))
  have hz_even : ∀ i : ℤ, ∃ m : ℤ, z i - x i = 2 * m := by
    intro i
    rcases heven i with ⟨m₁, hm₁⟩
    rcases periodicLift_shift2_even hy i q with ⟨m₂, hm₂⟩
    exact ⟨m₁ - m₂, by simp only [z]; omega⟩
  have hnot : ∃ j : ℤ, z (j - 2) < x j := by
    by_contra hall
    push_neg at hall
    apply hGq1; intro i
    have h := hall i
    have heq : i - 2 * ((q + 1 : ℕ) : ℤ) = i - 2 - 2 * (q : ℤ) := by push_cast; ring
    rw [heq]; exact h
  obtain ⟨j, hj⟩ := hnot
  have hj_gap : z (j - 2) + 2 ≤ x j := by
    rcases hz_even j with ⟨m₁, hm₁⟩
    rcases periodicLift_shift2_even hz j 1 with ⟨m₂, hm₂⟩
    simp only [Nat.cast_one, mul_one] at hm₂
    omega
  have hdiff_le : ∀ i : ℤ, z i - x i ≤ 2 * ((L - t : ℕ) : ℤ) := by
    intro i
    have htpos : (0 : ℤ) < (t : ℤ) := by have := hx.ht; omega
    set rInt := (i - j) % (t : ℤ)
    set mInt := (i - j) / (t : ℤ)
    have hr0 : 0 ≤ rInt := Int.emod_nonneg (i - j) (by omega)
    have hrt : rInt < (t : ℤ) := Int.emod_lt_of_pos (i - j) htpos
    have hi_eq : i = (j + rInt) + mInt * (t : ℤ) := by
      have h : mInt * (t : ℤ) + rInt = i - j := by
        rw [mul_comm]; exact Int.mul_ediv_add_emod (i - j) (t : ℤ)
      omega
    have hzx_eq : z i - x i = z (j + rInt) - x (j + rInt) := by
      rw [hi_eq, periodicLift_period_mul hz, periodicLift_period_mul hx]; ring
    rw [hzx_eq]
    by_cases ht1 : t = 1
    · have hrzero : rInt = 0 := by omega
      rw [hrzero, add_zero]
      have hz2 : z (j - 2) = z j - 2 * (L : ℤ) := by
        have h1 : j - 2 = j + (-2 : ℤ) * (t : ℤ) := by rw [ht1]; simp; ring
        rw [h1, periodicLift_period_mul hz]; ring
      have hLt := hx.htL
      omega
    · have ht2 : 2 ≤ t := by have := hx.ht; omega
      have hzj_le : z j - x j ≤ ((L - t : ℕ) : ℤ) := by
        have h1 : j - 2 = (j + ((t - 2 : ℕ) : ℤ)) - (t : ℤ) := by
          have : ((t - 2 : ℕ) : ℤ) = (t : ℤ) - 2 := by omega
          omega
        have h2 := periodicLift_period_sub hz (j + ((t - 2 : ℕ) : ℤ))
        rw [← h1] at h2
        have h3 := periodicLift_add_nat_le hz j (t - 2)
        have hLt := hx.htL
        omega
      set r := rInt.toNat
      have hr_eq : (r : ℤ) = rInt := Int.toNat_of_nonneg hr0
      have hr_lt : r < t := by omega
      have hx_step := periodicLift_add_nat_le hx j r
      have hz_step := periodicLift_add_nat_le hz (j + (r : ℤ)) (t - r)
      have hjrt : j + (r : ℤ) + ((t - r : ℕ) : ℤ) = j + (t : ℤ) := by
        have : ((t - r : ℕ) : ℤ) = (t : ℤ) - (r : ℤ) := by omega
        omega
      rw [hjrt, hz.period] at hz_step
      rw [← hr_eq]
      have hLt := hx.htL
      omega
  have hsum_le : (∑ r : Fin t, (z (r : ℤ) - x (r : ℤ)).toNat / 2) ≤ L ^ 2 / 4 := by
    have hterm : ∀ r : Fin t, (z (r : ℤ) - x (r : ℤ)).toNat / 2 ≤ L - t := by
      intro r
      have h1 := hdiff_le (r : ℤ)
      have h2 := hGq (r : ℤ)
      omega
    have hsum1 : ∑ r : Fin t, (z (r : ℤ) - x (r : ℤ)).toNat / 2 ≤ t * (L - t) := by
      calc ∑ r : Fin t, (z (r : ℤ) - x (r : ℤ)).toNat / 2
          ≤ ∑ _r : Fin t, (L - t) := Finset.sum_le_sum (fun r _ => hterm r)
        _ = t * (L - t) := by simp
    have hquad : 4 * (t * (L - t)) ≤ L ^ 2 := by
      have hLt : t ≤ L := le_of_lt hx.htL
      set a := L - t
      have hL_eq : L = a + t := by omega
      rw [hL_eq]
      by_cases hat : a ≤ t
      · obtain ⟨d, hd⟩ : ∃ d, t = a + d := ⟨t - a, by omega⟩
        rw [hd]
        have : (a + (a + d)) ^ 2 = 4 * ((a + d) * a) + d ^ 2 := by ring
        omega
      · obtain ⟨d, hd⟩ : ∃ d, a = t + d := ⟨a - t, by omega⟩
        rw [hd]
        have : ((t + d) + t) ^ 2 = 4 * (t * (t + d)) + d ^ 2 := by ring
        omega
    omega
  exact ⟨hz, hGq, hz_even, hsum_le⟩

private def LiftStep (t : ℕ) (x x' : ℤ → ℤ) : Prop :=
  ∃ r : Fin t, 3 ≤ x ((r : ℤ) + 1) - x (r : ℤ) ∧
    ∀ i : ℤ, x' i = if i % (t : ℤ) = (r : ℤ) then x i + 2 else x i

private theorem liftStep_preserves {L t : ℕ} {x x' : ℤ → ℤ}
    (hx : PeriodicLift L t x) (hs : LiftStep t x x') : PeriodicLift L t x' := by
  rcases hs with ⟨r, hgap, hdef⟩
  have hmod_add : ∀ i : ℤ, (i + (t : ℤ)) % (t : ℤ) = i % (t : ℤ) := fun i =>
    Int.add_emod_right i (t : ℤ)
  have hgap_all : ∀ i : ℤ, i % (t : ℤ) = (r : ℤ) → 3 ≤ x (i + 1) - x i := by
    intro i hi
    set q := i / (t : ℤ)
    have hdiv : i = (r : ℤ) + q * (t : ℤ) := by
      have h : q * (t : ℤ) + i % (t : ℤ) = i := by
        rw [mul_comm]; exact Int.mul_ediv_add_emod i (t : ℤ)
      omega
    have h1 : i + 1 = ((r : ℤ) + 1) + q * (t : ℤ) := by omega
    rw [h1, periodicLift_period_mul hx, hdiv, periodicLift_period_mul hx]
    omega
  refine ⟨hx.ht, hx.htL, ?_, ?_, ?_⟩
  · intro i
    rw [hdef (i + (t : ℤ)), hdef i, hmod_add i, hx.period i]
    split_ifs <;> ring
  · intro i
    rw [hdef (i + 1), hdef i]
    have hst := hx.strict i
    by_cases h1 : (i + 1) % (t : ℤ) = (r : ℤ) <;> by_cases h2 : i % (t : ℤ) = (r : ℤ)
    · simp only [h1, h2, ite_true]; omega
    · simp only [h1, h2, ite_true, ite_false]; omega
    · simp only [h1, h2, ite_true, ite_false]
      have := hgap_all i h2; omega
    · simp only [h1, h2, ite_false]; omega
  · intro i
    rw [hdef (i + 1), hdef i]
    rcases hx.gap_odd i with ⟨m, hm⟩
    split_ifs
    · exact ⟨m, by omega⟩
    · exact ⟨m + 1, by omega⟩
    · exact ⟨m - 1, by omega⟩
    · exact ⟨m, by omega⟩

private theorem lift_greedy_step {L t : ℕ} {x z : ℤ → ℤ}
    (hx : PeriodicLift L t x) (hz : PeriodicLift L t z)
    (hle : ∀ i : ℤ, x i ≤ z i) (heven : ∀ i : ℤ, ∃ m : ℤ, z i - x i = 2 * m)
    (hpos : 0 < ∑ r : Fin t, (z (r : ℤ) - x (r : ℤ)).toNat / 2) :
    ∃ r : Fin t, 3 ≤ x ((r : ℤ) + 1) - x (r : ℤ) ∧ 2 ≤ z (r : ℤ) - x (r : ℤ) := by
  let f : Fin t → ℕ := fun r => (z (r : ℤ) - x (r : ℤ)).toNat
  have hdiff_mod : ∀ i : ℤ, z i - x i = z (i % (t : ℤ)) - x (i % (t : ℤ)) := by
    intro i
    have h : i = i % (t : ℤ) + (i / (t : ℤ)) * (t : ℤ) := by
      have h1 : (i / (t : ℤ)) * (t : ℤ) + i % (t : ℤ) = i := by
        rw [mul_comm]; exact Int.mul_ediv_add_emod i (t : ℤ)
      omega
    conv_lhs => rw [h, periodicLift_period_mul hz, periodicLift_period_mul hx]
    ring
  have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, hx.ht⟩, Finset.mem_univ _⟩
  obtain ⟨r₁, _, hr₁_max⟩ := Finset.exists_max_image Finset.univ f hne
  have hr₁_ge2 : 2 ≤ f r₁ := by
    by_contra hlt
    have hzero : ∑ r : Fin t, f r / 2 = 0 := Finset.sum_eq_zero fun r _ => by
      have := hr₁_max r (Finset.mem_univ r); omega
    dsimp only [f] at hzero
    omega
  by_cases hall : ∀ r : Fin t, f r = f r₁
  · have hex : ∃ r : Fin t, 2 ≤ x ((r : ℤ) + 1) - x (r : ℤ) := by
      by_contra hno
      push_neg at hno
      have hlin : ∀ m : ℕ, m ≤ t → x (m : ℤ) = x 0 + (m : ℤ) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hstep := hno ⟨m, by omega⟩
          have hst := hx.strict (m : ℤ)
          have h1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
          rw [h1, ih (by omega)] at *
          omega
      have ht_eq := hlin t (le_refl t)
      have hper := hx.period 0
      rw [zero_add] at hper
      have := hx.htL
      omega
    obtain ⟨r, hr⟩ := hex
    rcases hx.gap_odd (r : ℤ) with ⟨m, hm⟩
    have hfr : (z (r : ℤ) - x (r : ℤ)).toNat = f r₁ := hall r
    have hle_r := hle (r : ℤ)
    exact ⟨r, by omega, by omega⟩
  · push_neg at hall
    obtain ⟨r₂, hr₂⟩ := hall
    let P : ℕ → Prop := fun s => f ⟨(r₁.val + s) % t, Nat.mod_lt _ hx.ht⟩ = f r₁
    have hP0 : P 0 := by simp [P, Nat.mod_eq_of_lt r₁.isLt]
    let d : ℕ := (r₂.val + t - r₁.val) % t
    have hPd : ¬ P d := by
      simp only [P, d]
      have hmod : (r₁.val + (r₂.val + t - r₁.val) % t) % t = r₂.val := by
        rw [Nat.add_mod_mod, show r₁.val + (r₂.val + t - r₁.val) = r₂.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt r₂.isLt]
      have hfin : (⟨(r₁.val + (r₂.val + t - r₁.val) % t) % t, Nat.mod_lt _ hx.ht⟩ : Fin t) = r₂ :=
        Fin.ext hmod
      rw [hfin]; exact hr₂
    obtain ⟨s, hPs, hPs1⟩ := exists_last_good P hP0 hPd
    let r : Fin t := ⟨(r₁.val + s) % t, Nat.mod_lt _ hx.ht⟩
    let r' : Fin t := ⟨(r.val + 1) % t, Nat.mod_lt _ hx.ht⟩
    have hr'_eq : r' = ⟨(r₁.val + (s + 1)) % t, Nat.mod_lt _ hx.ht⟩ := by
      ext; dsimp [r, r']; rw [Nat.mod_add_mod, add_assoc]
    have hfr : (z (r : ℤ) - x (r : ℤ)).toNat = f r₁ := hPs
    have hfr'_lt : (z (r' : ℤ) - x (r' : ℤ)).toNat < f r₁ := by
      have hle' := hr₁_max r' (Finset.mem_univ r')
      have hne' : f r' ≠ f r₁ := by rw [hr'_eq]; exact hPs1
      dsimp only [f] at hle' hne' ⊢
      omega
    have hmod_r : ((r : ℤ) + 1) % (t : ℤ) = (r' : ℤ) := by
      simp [r']
    have hnext_eq : z ((r : ℤ) + 1) - x ((r : ℤ) + 1) = z (r' : ℤ) - x (r' : ℤ) := by
      rw [hdiff_mod ((r : ℤ) + 1), hmod_r]
    rcases heven (r : ℤ) with ⟨m₁, hm₁⟩
    rcases heven (r' : ℤ) with ⟨m₂, hm₂⟩
    have hz_st := hz.strict (r : ℤ)
    have hle_r := hle (r : ℤ)
    have hle_r' := hle (r' : ℤ)
    exact ⟨r, by omega, by omega⟩

private theorem lift_greedy_reach {L t : ℕ} :
    ∀ (M : ℕ) (x z : ℤ → ℤ),
      PeriodicLift L t x → PeriodicLift L t z →
      (∀ i : ℤ, x i ≤ z i) → (∀ i : ℤ, ∃ m : ℤ, z i - x i = 2 * m) →
      (∑ r : Fin t, (z (r : ℤ) - x (r : ℤ)).toNat / 2) = M →
      ∃ (τ : Fin (M + 1) → (ℤ → ℤ)),
        τ 0 = x ∧ τ (Fin.last M) = z ∧
        ∀ s : Fin M, LiftStep t (τ s.castSucc) (τ s.succ) := by
  intro M
  induction M with
  | zero =>
    intro x z hx hz hle heven hsum
    have heq : x = z := by
      funext i
      have htpos : (0 : ℤ) < (t : ℤ) := by have := hx.ht; omega
      set q := i / (t : ℤ)
      set rInt := i % (t : ℤ)
      have hr0 : 0 ≤ rInt := Int.emod_nonneg i (by omega)
      have hrt : rInt < (t : ℤ) := Int.emod_lt_of_pos i htpos
      let r : Fin t := ⟨rInt.toNat, by omega⟩
      have hr_eq : (r : ℤ) = rInt := Int.toNat_of_nonneg hr0
      have hi_eq : i = (r : ℤ) + q * (t : ℤ) := by
        have h : q * (t : ℤ) + rInt = i := by rw [mul_comm]; exact Int.mul_ediv_add_emod i (t : ℤ)
        omega
      have hzero : (z (r : ℤ) - x (r : ℤ)).toNat / 2 = 0 :=
        Finset.sum_eq_zero_iff.mp hsum r (Finset.mem_univ r)
      rcases heven (r : ℤ) with ⟨m, hm⟩
      have hle_r := hle (r : ℤ)
      rw [hi_eq, periodicLift_period_mul hx, periodicLift_period_mul hz]
      omega
    exact ⟨fun _ => x, rfl, heq, fun s => Fin.elim0 s⟩
  | succ M ih =>
    intro x z hx hz hle heven hsum
    obtain ⟨r, hgap, hr_ge2⟩ := lift_greedy_step hx hz hle heven (by omega)
    let x' : ℤ → ℤ := fun i => if i % (t : ℤ) = (r : ℤ) then x i + 2 else x i
    have hstep : LiftStep t x x' := ⟨r, hgap, fun _ => rfl⟩
    have hx' : PeriodicLift L t x' := liftStep_preserves hx hstep
    have hle' : ∀ i : ℤ, x' i ≤ z i := by
      intro i
      dsimp only [x']
      split_ifs with hmod
      · set q := i / (t : ℤ)
        have hi_eq : i = (r : ℤ) + q * (t : ℤ) := by
          have h : q * (t : ℤ) + i % (t : ℤ) = i := by
            rw [mul_comm]; exact Int.mul_ediv_add_emod i (t : ℤ)
          omega
        rw [hi_eq, periodicLift_period_mul hx, periodicLift_period_mul hz]
        omega
      · exact hle i
    have heven' : ∀ i : ℤ, ∃ m : ℤ, z i - x' i = 2 * m := by
      intro i
      rcases heven i with ⟨m, hm⟩
      dsimp only [x']
      split_ifs
      · exact ⟨m - 1, by omega⟩
      · exact ⟨m, hm⟩
    have hsum' : (∑ r' : Fin t, (z (r' : ℤ) - x' (r' : ℤ)).toNat / 2) = M := by
      have hdiff : ∑ r' : Fin t, (z (r' : ℤ) - x (r' : ℤ)).toNat / 2 =
          (∑ r' : Fin t, (z (r' : ℤ) - x' (r' : ℤ)).toNat / 2) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        have hrest : ∑ r' ∈ Finset.univ.erase r, (z (r' : ℤ) - x (r' : ℤ)).toNat / 2 =
            ∑ r' ∈ Finset.univ.erase r, (z (r' : ℤ) - x' (r' : ℤ)).toNat / 2 := by
          refine Finset.sum_congr rfl fun r' hr' => ?_
          have hne : r' ≠ r := Finset.ne_of_mem_erase hr'
          have hmod_ne : (r' : ℤ) % (t : ℤ) ≠ (r : ℤ) := by
            rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r'.isLt)]
            intro heq; exact hne (Fin.ext (by exact_mod_cast heq))
          simp [x', hmod_ne]
        have hmod_r : (r : ℤ) % (t : ℤ) = (r : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)
        have hat_r : x' (r : ℤ) = x (r : ℤ) + 2 := by simp [x', hmod_r]
        rw [hrest, hat_r]
        omega
      omega
    obtain ⟨τ', hτ'0, hτ'last, hτ'step⟩ := ih x' z hx' hz hle' heven' hsum'
    let τ : Fin (M + 1 + 1) → (ℤ → ℤ) := fun i =>
      if hi : i.val = 0 then x else τ' ⟨i.val - 1, by omega⟩
    refine ⟨τ, by simp [τ], ?_, ?_⟩
    · simp only [τ, Fin.val_last, show ¬ M + 1 = 0 by omega, dite_false]
      simpa using hτ'last
    · intro s
      by_cases hs0 : s.val = 0
      · have h1 : τ s.castSucc = x := by
          simp only [τ, Fin.coe_castSucc, hs0, dite_true]
        have h2 : τ s.succ = x' := by
          simp only [τ, Fin.val_succ, hs0, zero_add, one_ne_zero, dite_false]
          exact hτ'0
        rw [h1, h2]; exact hstep
      · have h1 : τ s.castSucc = τ' ⟨s.val - 1, by omega⟩ := by
          simp only [τ, Fin.coe_castSucc, hs0, dite_false]
        have h2 : τ s.succ = τ' ⟨s.val - 1 + 1, by omega⟩ := by
          simp only [τ, Fin.val_succ, show ¬ s.val + 1 = 0 by omega, dite_false]
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [h1, h2]
        exact hτ'step ⟨s.val - 1, by omega⟩

end UniversalCover

section TokenComponents

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (k : ℕ)

private def Active (μ : Matching α) (x : α) : Prop :=
  μ.val x = x ∨ ERevUndir G p k x (μ.val x)

private def TokenStepIn (S : Finset α) (μ μ' : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∃ u v w, u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ TokenStepAt G p k u v w μ μ'

private def TokenReachableIn (S : Finset α) : Matching α → Matching α → Prop :=
  Relation.ReflTransGen (TokenStepIn G p k S)

private theorem tokenStepIn_isAcceptable_right {S : Finset α} {μ μ' : Matching α}
    (h : TokenStepIn G p k S μ μ') : IsAcceptable G μ' := by
  rcases h with ⟨hacc, u, v, w, _, _, _, ht⟩
  exact (tokenStepAt_to_kBlockingStep G p k hacc ht).1.isAcceptable_right

private theorem tokenStepAt_preserves_active {u v w : α} {μ μ' : Matching α}
    (ht : TokenStepAt G p k u v w μ μ') (x : α) :
    Active G p k μ' x ↔ Active G p k μ x := by
  rcases ht with ⟨huv, hvw, hmu, hmv, hmu', hmv', hmw', hoth⟩
  have hmw : μ.val w = v := by rw [← hmv, μ.2]
  by_cases hxu : x = u
  · subst hxu; simp [Active, hmu, hmu', ERevUndir, huv]
  by_cases hxv : x = v
  · subst hxv; simp [Active, hmv, hmv', ERevUndir, huv, hvw]
  by_cases hxw : x = w
  · subst hxw; simp [Active, hmw, hmw', ERevUndir, hvw]
  · simp [Active, hoth x hxu hxv hxw]

omit [DecidableEq α] in
private theorem tokenStepAt_mem_active {u v w : α} {μ μ' : Matching α}
    (ht : TokenStepAt G p k u v w μ μ') :
    Active G p k μ u ∧ Active G p k μ v ∧ Active G p k μ w := by
  rcases ht with ⟨_, hvw, hmu, hmv, _, _, _, _⟩
  have hmw : μ.val w = v := by rw [← hmv, μ.2]
  exact ⟨Or.inl hmu, Or.inr (Or.inl (by rwa [hmv])), Or.inr (Or.inr (by rwa [hmw]))⟩

private theorem tokenStepIn_swap {C S' : Finset α} (hdisj : Disjoint C S')
    {μ₁ μ₂ μ₃ : Matching α}
    (h1 : TokenStepIn G p k S' μ₁ μ₂) (h2 : TokenStepIn G p k C μ₂ μ₃) :
    ∃ μ₂', TokenStepIn G p k C μ₁ μ₂' ∧ TokenStepIn G p k S' μ₂' μ₃ := by
  rcases h1 with ⟨hacc₁, u', v', w', hu', hv', hw', ht1⟩
  rcases h2 with ⟨_, u, v, w, hu, hv, hw, ht2⟩
  have hdist2 := tokenStepAt_distinct G p k ht2
  rcases ht1 with ⟨he1_uv, he1_vw, h1u, h1v, h1u', h1v', h1w', h1oth⟩
  rcases ht2 with ⟨he2_uv, he2_vw, h2u, h2v, h2u', h2v', h2w', h2oth⟩
  have hne : ∀ a ∈ C, ∀ b ∈ S', a ≠ b := fun a ha b hb hab =>
    Finset.disjoint_left.mp hdisj ha (hab ▸ hb)
  have hu_ne : u ≠ u' ∧ u ≠ v' ∧ u ≠ w' := ⟨hne u hu u' hu', hne u hu v' hv', hne u hu w' hw'⟩
  have hv_ne : v ≠ u' ∧ v ≠ v' ∧ v ≠ w' := ⟨hne v hv u' hu', hne v hv v' hv', hne v hv w' hw'⟩
  have hw_ne : w ≠ u' ∧ w ≠ v' ∧ w ≠ w' := ⟨hne w hw u' hu', hne w hw v' hv', hne w hw w' hw'⟩
  have hμ1_u : μ₁.val u = u := by
    have := h1oth u hu_ne.1 hu_ne.2.1 hu_ne.2.2; rw [← this, h2u]
  have hμ1_v : μ₁.val v = w := by
    have := h1oth v hv_ne.1 hv_ne.2.1 hv_ne.2.2; rw [← this, h2v]
  have hne_uv : μ₁.val u ≠ v := by rw [hμ1_u]; exact G.ne_of_adj he2_uv.1
  let μ₂' := blockingMove μ₁ (G.ne_of_adj he2_uv.1) hne_uv
  have hCu' : μ₂'.val u = v := blockingMove_apply_left _ _ _
  have hCv' : μ₂'.val v = u := blockingMove_apply_right _ _ _
  have hCw' : μ₂'.val w = w := by
    simp [μ₂', blockingMove, blockingMoveFun, hdist2.2.2.symm, hdist2.2.1.symm, hμ1_v]
  have hCoth : ∀ x, x ≠ u → x ≠ v → x ≠ w → μ₂'.val x = μ₁.val x := fun x hxu hxv hxw =>
    blockingMove_apply_other μ₁ _ _ hxu hxv (by rwa [hμ1_u]) (by rwa [hμ1_v])
  have ht_C : TokenStepAt G p k u v w μ₁ μ₂' :=
    ⟨he2_uv, he2_vw, hμ1_u, hμ1_v, hCu', hCv', hCw', hCoth⟩
  have hstep_C : TokenStepIn G p k C μ₁ μ₂' := ⟨hacc₁, u, v, w, hu, hv, hw, ht_C⟩
  have hacc₂' : IsAcceptable G μ₂' := tokenStepIn_isAcceptable_right G p k hstep_C
  have ht_S' : TokenStepAt G p k u' v' w' μ₂' μ₃ := by
    refine ⟨he1_uv, he1_vw, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hCoth u' hu_ne.1.symm hv_ne.1.symm hw_ne.1.symm, h1u]
    · rw [hCoth v' hu_ne.2.1.symm hv_ne.2.1.symm hw_ne.2.1.symm, h1v]
    · rw [h2oth u' hu_ne.1.symm hv_ne.1.symm hw_ne.1.symm, h1u']
    · rw [h2oth v' hu_ne.2.1.symm hv_ne.2.1.symm hw_ne.2.1.symm, h1v']
    · rw [h2oth w' hu_ne.2.2.symm hv_ne.2.2.symm hw_ne.2.2.symm, h1w']
    · intro x hxu' hxv' hxw'
      by_cases hxu : x = u
      · subst hxu; rw [h2u', hCu']
      by_cases hxv : x = v
      · subst hxv; rw [h2v', hCv']
      by_cases hxw : x = w
      · subst hxw; rw [h2w', hCw']
      · rw [h2oth x hxu hxv hxw, h1oth x hxu' hxv' hxw', hCoth x hxu hxv hxw]
  exact ⟨μ₂', hstep_C, ⟨hacc₂', u', v', w', hu', hv', hw', ht_S'⟩⟩

private theorem tokenStepIn_comm_left {C S' : Finset α} (hdisj : Disjoint C S')
    {μ₁ μ₂ μ₃ : Matching α}
    (hS' : TokenReachableIn G p k S' μ₁ μ₂) (hC : TokenStepIn G p k C μ₂ μ₃) :
    ∃ μ₂', TokenStepIn G p k C μ₁ μ₂' ∧ TokenReachableIn G p k S' μ₂' μ₃ := by
  induction hS' using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨μ₃, hC, .refl⟩
  | head hstep _ ih =>
    obtain ⟨μm, hCm, hS'm⟩ := ih
    obtain ⟨μn, hCn, hS'n⟩ := tokenStepIn_swap G p k hdisj hstep hCm
    exact ⟨μn, hCn, .head hS'n hS'm⟩

private theorem tokenReachableIn_split_disjoint {C S' : Finset α} (hdisj : Disjoint C S')
    (hclosed : ∀ u ∈ C, ∀ v ∈ C ∪ S', ERevUndir G p k u v → v ∈ C)
    {μ₁ μ₂ : Matching α} (hr : TokenReachableIn G p k (C ∪ S') μ₁ μ₂) :
    ∃ μ_mid, TokenReachableIn G p k C μ₁ μ_mid ∧ TokenReachableIn G p k S' μ_mid μ₂ := by
  induction hr with
  | refl => exact ⟨μ₁, .refl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨μ_mid, hC, hS'⟩ := ih
    rcases hstep with ⟨hacc, u, v, w, hu, hv, hw, ht⟩
    by_cases huC : u ∈ C
    · have hvC : v ∈ C := hclosed u huC v hv (Or.inl ht.1)
      have hwC : w ∈ C := hclosed v hvC w hw (Or.inl ht.2.1)
      have hCstep : TokenStepIn G p k C _ _ := ⟨hacc, u, v, w, huC, hvC, hwC, ht⟩
      obtain ⟨μ_mid', hCm, hS'm⟩ := tokenStepIn_comm_left G p k hdisj hS' hCstep
      exact ⟨μ_mid', .tail hC hCm, hS'm⟩
    · have huS' : u ∈ S' := (Finset.mem_union.mp hu).resolve_left huC
      have hvC : v ∉ C := fun hvC => huC (hclosed v hvC u hu (Or.inr ht.1))
      have hvS' : v ∈ S' := (Finset.mem_union.mp hv).resolve_left hvC
      have hwC : w ∉ C := fun hwC => hvC (hclosed w hwC v hv (Or.inr ht.2.1))
      have hwS' : w ∈ S' := (Finset.mem_union.mp hw).resolve_left hwC
      exact ⟨μ_mid, hC, .tail hS' ⟨hacc, u, v, w, huS', hvS', hwS', ht⟩⟩

private noncomputable def nxtIn (S : Finset α) (u : α) : Option α :=
  open Classical in
  if h : ∃ v ∈ S, ERev G p k u v then some h.choose else none

private noncomputable def prvIn (S : Finset α) (v : α) : Option α :=
  open Classical in
  if h : ∃ u ∈ S, ERev G p k u v then some h.choose else none

omit [DecidableEq α] in
private theorem nxtIn_eq_some {S : Finset α} {u v : α} :
    nxtIn G p k S u = some v ↔ v ∈ S ∧ ERev G p k u v := by
  classical
  unfold nxtIn
  constructor
  · intro h
    split_ifs at h with hex
    · injection h with hveq
      subst hveq; exact hex.choose_spec
  · rintro ⟨hv, he⟩
    have hex : ∃ w ∈ S, ERev G p k u w := ⟨v, hv, he⟩
    simp only [hex, dite_true, Option.some.injEq]
    exact erev_out_unique G p k hex.choose_spec.2 he

omit [DecidableEq α] in
private theorem prvIn_eq_some {S : Finset α} {u v : α} :
    prvIn G p k S v = some u ↔ u ∈ S ∧ ERev G p k u v := by
  classical
  unfold prvIn
  constructor
  · intro h
    split_ifs at h with hex
    · injection h with hueq
      subst hueq; exact hex.choose_spec
  · rintro ⟨hu, he⟩
    have hex : ∃ w ∈ S, ERev G p k w v := ⟨u, hu, he⟩
    simp only [hex, dite_true, Option.some.injEq]
    exact erev_in_unique G p k hex.choose_spec.2 he

private noncomputable def walkNxt (S : Finset α) (s₀ : α) : ℕ → Option α
  | 0 => some s₀
  | n + 1 => (walkNxt S s₀ n).bind (nxtIn G p k S)

private noncomputable def walkPrv (S : Finset α) (v₀ : α) : ℕ → Option α
  | 0 => some v₀
  | n + 1 => (walkPrv S v₀ n).bind (prvIn G p k S)

omit [DecidableEq α] in
private theorem walkNxt_mem {S : Finset α} {s₀ : α} (hs₀ : s₀ ∈ S) :
    ∀ {n : ℕ} {x : α}, walkNxt G p k S s₀ n = some x → x ∈ S
  | 0, x, h => by simp only [walkNxt, Option.some.injEq] at h; exact h ▸ hs₀
  | n + 1, x, h => by
    simp only [walkNxt, Option.bind_eq_some_iff] at h
    rcases h with ⟨y, _, hy⟩
    exact ((nxtIn_eq_some G p k).mp hy).1

omit [DecidableEq α] in
private theorem walkPrv_mem {S : Finset α} {v₀ : α} (hv₀ : v₀ ∈ S) :
    ∀ {n : ℕ} {x : α}, walkPrv G p k S v₀ n = some x → x ∈ S
  | 0, x, h => by simp only [walkPrv, Option.some.injEq] at h; exact h ▸ hv₀
  | n + 1, x, h => by
    simp only [walkPrv, Option.bind_eq_some_iff] at h
    rcases h with ⟨y, _, hy⟩
    exact ((prvIn_eq_some G p k).mp hy).1

omit [DecidableEq α] in
private theorem walkNxt_inj_of_source {S : Finset α} {s₀ : α}
    (hsrc : prvIn G p k S s₀ = none) (hs₀ : s₀ ∈ S) :
    ∀ {a b : ℕ} {x y : α}, a < b →
      walkNxt G p k S s₀ a = some x → walkNxt G p k S s₀ b = some y → x ≠ y := by
  intro a
  induction a with
  | zero =>
    intro b x y hab hx hy hxy
    simp only [walkNxt, Option.some.injEq] at hx
    subst hx; subst hxy
    cases b with
    | zero => omega
    | succ b' =>
      simp only [walkNxt, Option.bind_eq_some_iff] at hy
      rcases hy with ⟨z, hz_walk, hz_nxt⟩
      have hzS : z ∈ S := walkNxt_mem G p k hs₀ hz_walk
      have he : ERev G p k z s₀ := ((nxtIn_eq_some G p k).mp hz_nxt).2
      have hprv : prvIn G p k S s₀ = some z := (prvIn_eq_some G p k).mpr ⟨hzS, he⟩
      rw [hsrc] at hprv; exact Option.noConfusion hprv
  | succ a ih =>
    intro b x y hab hx hy hxy
    subst hxy
    cases b with
    | zero => omega
    | succ b' =>
      simp only [walkNxt, Option.bind_eq_some_iff] at hx hy
      rcases hx with ⟨x₀, hx₀_walk, hx₀_nxt⟩
      rcases hy with ⟨y₀, hy₀_walk, hy₀_nxt⟩
      have he1 : ERev G p k x₀ x := ((nxtIn_eq_some G p k).mp hx₀_nxt).2
      have he2 : ERev G p k y₀ x := ((nxtIn_eq_some G p k).mp hy₀_nxt).2
      have heq : x₀ = y₀ := erev_in_unique G p k he1 he2
      exact ih (by omega) hx₀_walk hy₀_walk heq

private def IsERevPath (S : Finset α) (L : ℕ) (f : Fin L → α) : Prop :=
  ∃ hL : 1 ≤ L, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    (∀ (i : Fin L) (hi : i.val + 1 < L), ERev G p k (f i) (f ⟨i.val + 1, hi⟩)) ∧
    (∀ (i : Fin L) (v : α), v ∈ S → ERevUndir G p k (f i) v → ∃ j : Fin L, f j = v) ∧
    ¬ ERev G p k (f ⟨L - 1, by omega⟩) (f ⟨0, by omega⟩)

private def IsERevCycle (S : Finset α) (L : ℕ) (f : Fin L → α) : Prop :=
  ∃ hL : 3 ≤ L, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    (∀ i : Fin L, ERev G p k (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∧
    (∀ (i : Fin L) (v : α), v ∈ S → ERevUndir G p k (f i) v → ∃ j : Fin L, f j = v)

private theorem exists_path_of_source {S : Finset α} {s₀ : α}
    (hs₀ : s₀ ∈ S) (hsrc : prvIn G p k S s₀ = none) :
    ∃ (L : ℕ) (f : Fin L → α), IsERevPath G p k S L f := by
  have hnone : walkNxt G p k S s₀ S.card = none := by
    by_contra hne
    have hsome : ∀ i : Fin (S.card + 1), (walkNxt G p k S s₀ i.val).isSome := by
      intro i
      by_contra hni
      have h0 : walkNxt G p k S s₀ i.val = none := Option.not_isSome_iff_eq_none.mp hni
      have hprop : ∀ d : ℕ, walkNxt G p k S s₀ (i.val + d) = none := by
        intro d; induction d with
        | zero => simpa using h0
        | succ d ih => simp [walkNxt, ih]
      have := hprop (S.card - i.val)
      rw [show i.val + (S.card - i.val) = S.card by omega] at this
      exact hne this
    let g : Fin (S.card + 1) → α := fun i => (walkNxt G p k S s₀ i.val).get (hsome i)
    have hginj : Function.Injective g := by
      intro a b hab
      by_contra hneab
      have hlt : a.val < b.val ∨ b.val < a.val := by omega
      rcases hlt with h | h
      · exact walkNxt_inj_of_source G p k hsrc hs₀ h (Option.some_get (hsome a)).symm
          (Option.some_get (hsome b)).symm hab
      · exact walkNxt_inj_of_source G p k hsrc hs₀ h (Option.some_get (hsome b)).symm
          (Option.some_get (hsome a)).symm hab.symm
    have hsub : Finset.univ.image g ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact walkNxt_mem G p k hs₀ (Option.some_get (hsome i)).symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨m, hm_some, hm_none⟩ := exists_last_good
    (fun n => (walkNxt G p k S s₀ n).isSome) (by simp [walkNxt]) (N := S.card) (by simp [hnone])
  have hall_some : ∀ i : Fin (m + 1), (walkNxt G p k S s₀ i.val).isSome := by
    intro i
    by_contra hni
    have h0 : walkNxt G p k S s₀ i.val = none := Option.not_isSome_iff_eq_none.mp hni
    have hprop : ∀ d : ℕ, walkNxt G p k S s₀ (i.val + d) = none := by
      intro d; induction d with
      | zero => simpa using h0
      | succ d ih => simp [walkNxt, ih]
    have := hprop (m - i.val)
    rw [show i.val + (m - i.val) = m by omega] at this
    rw [this] at hm_some; simp at hm_some
  let f : Fin (m + 1) → α := fun i => (walkNxt G p k S s₀ i.val).get (hall_some i)
  have hf_eq : ∀ i : Fin (m + 1), walkNxt G p k S s₀ i.val = some (f i) := fun i =>
    (Option.some_get (hall_some i)).symm
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hneab
    rcases (show a.val < b.val ∨ b.val < a.val by omega) with h | h
    · exact walkNxt_inj_of_source G p k hsrc hs₀ h (hf_eq a) (hf_eq b) hab
    · exact walkNxt_inj_of_source G p k hsrc hs₀ h (hf_eq b) (hf_eq a) hab.symm
  have hf_mem : ∀ i, f i ∈ S := fun i => walkNxt_mem G p k hs₀ (hf_eq i)
  have hf_step : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
      ERev G p k (f i) (f ⟨i.val + 1, hi⟩) := by
    intro i hi
    have h := hf_eq ⟨i.val + 1, hi⟩
    simp only [walkNxt, hf_eq i, Option.bind_some] at h
    exact ((nxtIn_eq_some G p k).mp h).2
  have hf0 : f ⟨0, by omega⟩ = s₀ := by
    have h := hf_eq ⟨0, by omega⟩; simp only [walkNxt, Option.some.injEq] at h; exact h.symm
  have hflast_none : nxtIn G p k S (f ⟨m, by omega⟩) = none := by
    have h0 : walkNxt G p k S s₀ (m + 1) = none := Option.not_isSome_iff_eq_none.mp hm_none
    simpa [walkNxt, hf_eq ⟨m, by omega⟩] using h0
  refine ⟨m + 1, f, by omega, hfinj, hf_mem, hf_step, ?_, ?_⟩
  · intro i v hv hdir
    rcases hdir with hout | hin
    · by_cases hi : i.val + 1 < m + 1
      · exact ⟨⟨i.val + 1, hi⟩, erev_out_unique G p k (hf_step i hi) hout⟩
      · have him : i = ⟨m, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [him] at hout
        have hsome := (nxtIn_eq_some G p k).mpr ⟨hv, hout⟩
        rw [hflast_none] at hsome; exact Option.noConfusion hsome
    · by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi0, hf0] at hin
        have hsome := (prvIn_eq_some G p k).mpr ⟨hv, hin⟩
        rw [hsrc] at hsome; exact Option.noConfusion hsome
      · have hilt := i.isLt
        have hprev := hf_step ⟨i.val - 1, by omega⟩ (by dsimp; omega)
        have hieq : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
        rw [hieq] at hprev
        exact ⟨⟨i.val - 1, by omega⟩, erev_in_unique G p k hprev hin⟩
  · intro hback
    rw [hf0] at hback
    have hsome := (prvIn_eq_some G p k).mpr ⟨hf_mem ⟨m, by omega⟩, hback⟩
    rw [hsrc] at hsome; exact Option.noConfusion hsome

private theorem exists_cycle_of_inf_prv (hk : 1 ≤ k) {S : Finset α} {v₀ : α}
    (hv₀ : v₀ ∈ S) (hinf : ∀ m : ℕ, (walkPrv G p k S v₀ m).isSome) :
    ∃ (L : ℕ) (f : Fin L → α), IsERevCycle G p k S L f := by
  classical
  let g : ℕ → α := fun m => (walkPrv G p k S v₀ m).get (hinf m)
  have hg_eq : ∀ m, walkPrv G p k S v₀ m = some (g m) := fun m => (Option.some_get (hinf m)).symm
  have hg_mem : ∀ m, g m ∈ S := fun m => walkPrv_mem G p k hv₀ (hg_eq m)
  have hg_step : ∀ m, ERev G p k (g (m + 1)) (g m) := by
    intro m
    have h := hg_eq (m + 1)
    simp only [walkPrv, hg_eq m, Option.bind_some] at h
    exact ((prvIn_eq_some G p k).mp h).2
  have hg_shift : ∀ {a b : ℕ} (d : ℕ), g (a + d) = g (b + d) → g a = g b := by
    intro a b d
    induction d with
    | zero => intro h; simpa using h
    | succ d ih =>
      intro h
      have h1 : ERev G p k (g (a + d + 1)) (g (a + d)) := hg_step (a + d)
      have h2 : ERev G p k (g (b + d + 1)) (g (b + d)) := hg_step (b + d)
      rw [show a + (d + 1) = a + d + 1 by omega, show b + (d + 1) = b + d + 1 by omega] at h
      rw [h] at h1
      exact ih (erev_out_unique G p k h1 h2)
  have hrep : ∃ a b : Fin (S.card + 1), a.val < b.val ∧ g a.val = g b.val := by
    by_contra hno
    have hinj : Function.Injective (fun i : Fin (S.card + 1) => g i.val) := by
      intro a b hab
      by_contra hne
      push_neg at hno
      rcases (show a.val < b.val ∨ b.val < a.val by omega) with h | h
      · exact hno a b h hab
      · exact hno b a h hab.symm
    have hsub : Finset.univ.image (fun i : Fin (S.card + 1) => g i.val) ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hg_mem i.val
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨a, b, hab, hgab⟩ := hrep
  have hexL : ∃ L : ℕ, 1 ≤ L ∧ g (a.val + L) = g a.val :=
    ⟨b.val - a.val, by omega, by rw [show a.val + (b.val - a.val) = b.val by omega]; exact hgab.symm⟩
  let L := Nat.find hexL
  have hL_spec : 1 ≤ L ∧ g (a.val + L) = g a.val := Nat.find_spec hexL
  have hL_min : ∀ d, 1 ≤ d → d < L → g (a.val + d) ≠ g a.val := fun d hd1 hdl =>
    fun heq => Nat.find_min hexL hdl ⟨hd1, heq⟩
  let f : Fin L → α := fun i => g (a.val + (L - 1 - i.val))
  have hf_step : ∀ i : Fin L,
      ERev G p k (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hilt := i.isLt
    by_cases hlt : i.val + 1 < L
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [f, hmod]
      have hidx : a.val + (L - 1 - i.val) = a.val + (L - 1 - (i.val + 1)) + 1 := by omega
      rw [hidx]; exact hg_step _
    · have him : i.val = L - 1 := by omega
      have hmod : (i.val + 1) % L = 0 := by rw [show i.val + 1 = L by omega, Nat.mod_self]
      dsimp only [f]
      rw [hmod, him, Nat.sub_self, Nat.sub_zero, add_zero,
        ← hL_spec.2, show a.val + L = a.val + (L - 1) + 1 by omega]
      exact hg_step _
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hilt := i.isLt; have hjlt := j.isLt
    rcases (show i.val < j.val ∨ j.val < i.val by omega) with h | h
    · have h1 : g (a.val + (j.val - i.val) + (L - 1 - j.val)) = g (a.val + (L - 1 - j.val)) := by
        rw [show a.val + (j.val - i.val) + (L - 1 - j.val) = a.val + (L - 1 - i.val) by omega]
        exact hij
      exact hL_min (j.val - i.val) (by omega) (by omega) (hg_shift (L - 1 - j.val) h1)
    · have h1 : g (a.val + (i.val - j.val) + (L - 1 - i.val)) = g (a.val + (L - 1 - i.val)) := by
        rw [show a.val + (i.val - j.val) + (L - 1 - i.val) = a.val + (L - 1 - j.val) by omega]
        exact hij.symm
      exact hL_min (i.val - j.val) (by omega) (by omega) (hg_shift (L - 1 - i.val) h1)
  have hL3 : 3 ≤ L := by
    by_contra hlt3
    by_cases hL1 : L = 1
    · have h := hf_step ⟨0, by omega⟩
      have heq : (⟨(0 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [hL1])
      rw [heq] at h; exact erev_irrefl G p k h
    · have hL2 : L = 2 := by omega
      have h0 := hf_step ⟨0, by omega⟩
      have h1 := hf_step ⟨1, by omega⟩
      have heq0 : (⟨(0 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨1, by omega⟩ :=
        Fin.ext (by simp [hL2])
      have heq1 : (⟨(1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [hL2])
      rw [heq0] at h0; rw [heq1] at h1
      exact erev_asymm G p k hk h0 h1
  refine ⟨L, f, hL3, hfinj, fun i => hg_mem _, hf_step, ?_⟩
  intro i v _ hdir
  rcases hdir with hout | hin
  · exact ⟨⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩, erev_out_unique G p k (hf_step i) hout⟩
  · let j : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hj_next : (⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      ext; dsimp [j]
      rw [Nat.mod_add_mod, show i.val + L - 1 + 1 = i.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hstep := hf_step j
    rw [hj_next] at hstep
    exact ⟨j, erev_in_unique G p k hstep hin⟩

private theorem exists_component_decomp (hk : 1 ≤ k) {S : Finset α} (hS : S.Nonempty) :
    (∃ (L : ℕ) (f : Fin L → α), IsERevPath G p k S L f) ∨
    (∃ (L : ℕ) (f : Fin L → α), IsERevCycle G p k S L f) := by
  obtain ⟨v₀, hv₀⟩ := hS
  by_cases hfin : ∃ m : ℕ, walkPrv G p k S v₀ m = none
  · left
    obtain ⟨M, hM⟩ := hfin
    obtain ⟨m, hm_some, hm_none⟩ := exists_last_good
      (fun n => (walkPrv G p k S v₀ n).isSome) (by simp [walkPrv]) (N := M) (by simp [hM])
    let s₀ := (walkPrv G p k S v₀ m).get hm_some
    have hs₀_eq : walkPrv G p k S v₀ m = some s₀ := (Option.some_get hm_some).symm
    have hs₀_mem : s₀ ∈ S := walkPrv_mem G p k hv₀ hs₀_eq
    have hsrc : prvIn G p k S s₀ = none := by
      have h0 : walkPrv G p k S v₀ (m + 1) = none := Option.not_isSome_iff_eq_none.mp hm_none
      simpa [walkPrv, hs₀_eq] using h0
    exact exists_path_of_source G p k hs₀_mem hsrc
  · right
    push_neg at hfin
    exact exists_cycle_of_inf_prv G p k hk hv₀ (fun m => Option.isSome_iff_ne_none.mpr (hfin m))

private theorem sum_fin_ge_card_mul {L : ℕ} (T : Finset (Fin L)) :
    T.card * (T.card - 1) ≤ 2 * ∑ i ∈ T, i.val := by
  classical
  induction hcard : T.card generalizing T with
  | zero => simp
  | succ c ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmT, hm_max⟩ := Finset.exists_max_image T (fun i : Fin L => i.val) hne
    have hcm : c ≤ m.val := by
      have hsub : T ⊆ Finset.univ.filter (fun i : Fin L => i.val ≤ m.val) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_max i hi⟩
      have hcard_le := Finset.card_le_card hsub
      have hflt : (Finset.univ.filter (fun i : Fin L => i.val ≤ m.val)).card ≤ m.val + 1 := by
        have hinj : Set.InjOn (fun i : Fin L => i.val)
            ((Finset.univ.filter (fun i : Fin L => i.val ≤ m.val)) : Set (Fin L)) :=
          fun a _ b _ hab => Fin.ext hab
        have himg : (Finset.univ.filter (fun i : Fin L => i.val ≤ m.val)).image (fun i : Fin L => i.val) ⊆
            Finset.range (m.val + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        have h1 := Finset.card_le_card himg
        rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
        exact h1
      omega
    have hT' : (T.erase m).card = c := by rw [Finset.card_erase_of_mem hmT, hcard]; omega
    have hih := ih (T.erase m) hT'
    rw [← Finset.add_sum_erase _ _ hmT]
    have hmul : (c + 1) * c = c * (c - 1) + 2 * c := by
      cases c with
      | zero => simp
      | succ c' => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel]
    omega

private theorem sum_fin_diff_le {L : ℕ} (T₁ T₂ : Finset (Fin L)) (heq : T₁.card = T₂.card) :
    ∑ i ∈ T₂, i.val ≤ ∑ i ∈ T₁, i.val + T₁.card * (L - T₁.card) := by
  classical
  set t := T₁.card
  by_cases ht0 : t = 0
  · have h1 : T₁ = ∅ := Finset.card_eq_zero.mp ht0
    have h2 : T₂ = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [h1, h2]
  · have hL_pos : 1 ≤ L := by
      have hne : T₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, _⟩ := hne; exact Nat.succ_le_of_lt i.pos
    have ht_le : t ≤ L := by
      have := Finset.card_le_univ T₁; rwa [Fintype.card_fin] at this
    let rev : Fin L → Fin L := fun i => ⟨L - 1 - i.val, by have := i.isLt; omega⟩
    have hrev_inj : Function.Injective rev := by
      intro a b hab
      have hval : L - 1 - a.val = L - 1 - b.val := congrArg Fin.val hab
      have := a.isLt; have := b.isLt
      exact Fin.ext (by omega)
    have h1 := sum_fin_ge_card_mul T₁
    have h2 := sum_fin_ge_card_mul (T₂.image rev)
    rw [Finset.card_image_of_injective _ hrev_inj, Finset.sum_image (fun _ _ _ _ h => hrev_inj h)] at h2
    have hsum_add : (∑ i ∈ T₂, i.val) + (∑ i ∈ T₂, (rev i).val) = t * (L - 1) := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i ∈ T₂, i.val + (rev i).val = L - 1 := fun i _ => by
        have := i.isLt; dsimp [rev]; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, ← heq]
    have halg : t * (L - 1) = t * (L - t) + t * (t - 1) := by
      have : L - 1 = (L - t) + (t - 1) := by omega
      rw [this, Nat.mul_add]
    rw [← heq] at h2
    change t * (t - 1) ≤ 2 * ∑ i ∈ T₁, i.val at h1
    change t * (t - 1) ≤ 2 * ∑ i ∈ T₂, (rev i).val at h2
    omega

omit [DecidableEq α] in
private theorem isERevPath_step_eq {S : Finset α} {L : ℕ} {f : Fin L → α}
    (hp : IsERevPath G p k S L f) {i j : Fin L} (he : ERev G p k (f i) (f j)) :
    j.val = i.val + 1 := by
  rcases hp with ⟨hL, hinj, _, hstep, _, hnoback⟩
  by_cases hi : i.val + 1 < L
  · have heq := erev_out_unique G p k (hstep i hi) he
    exact (congrArg Fin.val (hinj heq)).symm
  · have him : i = ⟨L - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
    rw [him] at he
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj] at he; exact absurd he hnoback
    · have hjlt := j.isLt
      have hprev := hstep ⟨j.val - 1, by omega⟩ (by dsimp; omega)
      have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
      rw [hjeq] at hprev
      have heq := congrArg Fin.val (hinj (erev_in_unique G p k hprev he))
      dsimp at heq; omega

private theorem tokenReachableIn_path_short {S : Finset α} {L : ℕ} {f : Fin L → α}
    (hp : IsERevPath G p k S L f) {μ₁ μ₂ : Matching α}
    (hacc : IsAcceptable G μ₁) (hr : TokenReachableIn G p k (Finset.univ.image f) μ₁ μ₂) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α), h ≤ L ^ 2 / 4 ∧
      IsKDynamics G p.rank k σ ∧ σ 0 = μ₁ ∧ σ (Fin.last h) = μ₂ := by
  classical
  let sng : Matching α → Finset (Fin L) := fun μ => Finset.univ.filter (fun i => μ.val (f i) = f i)
  have hind : ∀ {μ : Matching α}, TokenReachableIn G p k (Finset.univ.image f) μ₁ μ →
      ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
        IsKDynamics G p.rank k σ ∧ σ 0 = μ₁ ∧ σ (Fin.last h) = μ ∧
        (sng μ).card = (sng μ₁).card ∧ (∑ i ∈ sng μ, i.val) = (∑ i ∈ sng μ₁, i.val) + 2 * h := by
    intro μ hrm
    induction hrm with
    | refl =>
      obtain ⟨σ, hd, h0, hl⟩ := exists_isKDynamics_zero (G := G) (rank := p.rank) (k := k) hacc
      exact ⟨0, σ, hd, h0, hl, rfl, by simp⟩
    | @tail μ_a μ_b _ hstep ih =>
      obtain ⟨h, σ, hd, h0, hl, hcard, hpot⟩ := ih
      rcases hstep with ⟨hacc_m, u, v, w, hu, hv, hw, ht⟩
      rcases Finset.mem_image.mp hu with ⟨iu, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨iv, _, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨iw, _, rfl⟩
      have hiv : iv.val = iu.val + 1 := isERevPath_step_eq G p k hp ht.1
      have hiw : iw.val = iv.val + 1 := isERevPath_step_eq G p k hp ht.2.1
      have hdist := tokenStepAt_distinct G p k ht
      have hkb := (tokenStepAt_to_kBlockingStep G p k hacc_m ht).1
      rcases ht with ⟨_, _, hmu, hmv, hmu', hmv', hmw', hoth⟩
      obtain ⟨σ1, hd1, h01, hl1⟩ := exists_isKDynamics_one hkb
      obtain ⟨σ', hd', h0', hl'⟩ := exists_isKDynamics_append hd hd1 (by rw [hl, h01])
      have hiu_in : iu ∈ sng μ_a := by simp [sng, hmu]
      have hiw_notin : iw ∉ sng μ_a := by
        simp only [sng, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        have hmw_old : μ_a.val (f iw) = f iv := by rw [← hmv, μ_a.2]
        rw [h] at hmw_old; exact hdist.2.1 hmw_old.symm
      have hsng_eq : sng μ_b = insert iw ((sng μ_a).erase iu) := by
        ext j
        simp only [sng, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]
        by_cases hju : j = iu
        · subst hju
          have hne_uw : j ≠ iw := fun h => hdist.2.2 (congrArg f h)
          simp [hmu', hdist.1.symm, hne_uw]
        by_cases hjv : j = iv
        · subst hjv
          have hne_vw : j ≠ iw := fun h => hdist.2.1 (congrArg f h)
          simp [hmv, hmv', hdist.1, hdist.2.1.symm, hne_vw]
        by_cases hjw : j = iw
        · subst hjw; simp [hmw']
        · have hne_u : f j ≠ f iu := fun h => hju (hp.2.1 h)
          have hne_v : f j ≠ f iv := fun h => hjv (hp.2.1 h)
          have hne_w : f j ≠ f iw := fun h => hjw (hp.2.1 h)
          simp [hoth (f j) hne_u hne_v hne_w, hju, hjw]
      have hiw_ne_erase : iw ∉ (sng μ_a).erase iu := fun h => hiw_notin (Finset.mem_of_mem_erase h)
      have hcard' : (sng μ_b).card = (sng μ₁).card := by
        rw [hsng_eq, Finset.card_insert_of_notMem hiw_ne_erase, Finset.card_erase_of_mem hiu_in]
        have hpos : 1 ≤ (sng μ_a).card := Finset.card_pos.mpr ⟨iu, hiu_in⟩
        omega
      have hpot' : ∑ i ∈ sng μ_b, i.val = (∑ i ∈ sng μ₁, i.val) + 2 * (h + 1) := by
        rw [hsng_eq, Finset.sum_insert hiw_ne_erase]
        have hsum_old : iu.val + ∑ i ∈ (sng μ_a).erase iu, i.val = ∑ i ∈ sng μ_a, i.val :=
          Finset.add_sum_erase (sng μ_a) (fun i : Fin L => i.val) hiu_in
        omega
      exact ⟨h + 1, σ', hd', by rw [h0', h0], by rw [hl', hl1], hcard', hpot'⟩
  obtain ⟨h, σ, hd, h0, hl, hcard, hpot⟩ := hind hr
  have hdiff := sum_fin_diff_le (sng μ₁) (sng μ₂) hcard.symm
  set t := (sng μ₁).card
  have ht_le : t ≤ L := by have := Finset.card_le_univ (sng μ₁); rwa [Fintype.card_fin] at this
  have hquad : 4 * (t * (L - t)) ≤ L ^ 2 := by
    set a := L - t
    have hL_eq : L = a + t := by omega
    rw [hL_eq]
    by_cases hat : a ≤ t
    · obtain ⟨d, hd'⟩ : ∃ d, t = a + d := ⟨t - a, by omega⟩
      rw [hd']
      have : (a + (a + d)) ^ 2 = 4 * ((a + d) * a) + d ^ 2 := by ring
      omega
    · obtain ⟨d, hd'⟩ : ∃ d, a = t + d := ⟨a - t, by omega⟩
      rw [hd']
      have : ((t + d) + t) ^ 2 = 4 * (t * (t + d)) + d ^ 2 := by ring
      omega
  exact ⟨h, σ, by omega, hd, h0, hl⟩

private theorem nat_add_mod_ne {n d L : ℕ} (hd1 : 1 ≤ d) (hdL : d < L) :
    (n + d) % L ≠ n % L := by
  intro h
  have h1 : ((n % L) + d) % L = n % L := by rwa [Nat.mod_add_mod]
  have hlt : n % L < L := Nat.mod_lt n (by omega)
  by_cases hsum : n % L + d < L
  · rw [Nat.mod_eq_of_lt hsum] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

private def OnCycleMatching {L : ℕ} (hL : 3 ≤ L) (f : Fin L → α) (μ : Matching α) : Prop :=
  ∀ i : Fin L, μ.val (f i) = f i ∨
    μ.val (f i) = f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∨
    μ.val (f i) = f ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩

private def MatchesLift {L : ℕ} (t : ℕ) (hL : 3 ≤ L) (f : Fin L → α) (μ : Matching α) (x : ℤ → ℤ) : Prop :=
  OnCycleMatching hL f μ ∧ PeriodicLift L t x ∧
  ∀ i : Fin L, μ.val (f i) = f i ↔ ∃ m : ℤ, x m % (L : ℤ) = (i : ℤ)

omit [Fintype α] in
private theorem onCycleMatching_eq_of_singles_eq {L : ℕ} (hL : 3 ≤ L) {f : Fin L → α}
    (hinj : Function.Injective f) {μ μ' : Matching α}
    (h1 : OnCycleMatching hL f μ) (h2 : OnCycleMatching hL f μ')
    (hout : ∀ v, v ∉ Finset.univ.image f → μ'.val v = μ.val v)
    (hsng : ∀ i : Fin L, μ.val (f i) = f i ↔ μ'.val (f i) = f i)
    (hex : ∃ i₀ : Fin L, μ.val (f i₀) = f i₀) : μ' = μ := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hwalk : ∀ d : ℕ,
      μ'.val (f ⟨(i₀.val + d) % L, Nat.mod_lt _ (by omega)⟩) =
      μ.val (f ⟨(i₀.val + d) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro d
    induction d with
    | zero =>
      have h0 : (⟨(i₀.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i₀ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt])
      rw [h0, hi₀, (hsng i₀).mp hi₀]
    | succ d ih =>
      let a : Fin L := ⟨(i₀.val + d) % L, Nat.mod_lt _ (by omega)⟩
      let b : Fin L := ⟨(i₀.val + (d + 1)) % L, Nat.mod_lt _ (by omega)⟩
      let c : Fin L := ⟨(b.val + 1) % L, Nat.mod_lt _ (by omega)⟩
      have hb_next : (⟨(a.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = b := by
        ext; dsimp [a, b]; rw [Nat.mod_add_mod, add_assoc]
      have hb_prev : (⟨(b.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a := by
        ext; dsimp [a, b]
        have h1 : (i₀.val + (d + 1)) % L + L - 1 = ((i₀.val + d) % L + 1) % L + L - 1 := by
          rw [Nat.mod_add_mod, add_assoc]
        rw [h1]
        have hlt := Nat.mod_lt (i₀.val + d) (show 0 < L by omega)
        by_cases hm : (i₀.val + d) % L + 1 < L
        · rw [Nat.mod_eq_of_lt hm, show (i₀.val + d) % L + 1 + L - 1 = (i₀.val + d) % L + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have heq : (i₀.val + d) % L + 1 = L := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      have hne_ac : f a ≠ f c := by
        intro h; have hval := congrArg Fin.val (hinj h)
        dsimp [a, b, c] at hval
        rw [Nat.mod_add_mod, show i₀.val + (d + 1) + 1 = (i₀.val + d) + 2 by omega] at hval
        exact nat_add_mod_ne (by omega) (by omega) hval.symm
      change μ'.val (f b) = μ.val (f b)
      rcases h1 b with hb1 | hb1 | hb1
      · rw [hb1, (hsng b).mp hb1]
      · rw [hb1]
        rcases h2 b with hb2 | hb2 | hb2
        · exfalso; have := (hsng b).mpr hb2
          rw [hb1] at this; have hbc := congrArg Fin.val (hinj this)
          dsimp [c] at hbc
          have hblt := b.isLt
          by_cases hlt : b.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at hbc; omega
          · rw [show b.val + 1 = L by omega, Nat.mod_self] at hbc; omega
        · exact hb2
        · exfalso
          rw [hb_prev] at hb2
          have hμ'a : μ'.val (f a) = f b := by rw [← hb2, μ'.2]
          have hμa : μ.val (f a) = f b := by rw [← ih, hμ'a]
          have hμb : μ.val (f b) = f a := by rw [← hμa, μ.2]
          rw [hb1] at hμb; exact hne_ac hμb.symm
      · rw [hb_prev] at hb1
        have hμa : μ.val (f a) = f b := by rw [← hb1, μ.2]
        have hμ'a : μ'.val (f a) = f b := by rw [ih, hμa]
        rw [hb1, ← hμ'a, μ'.2]
  apply Subtype.ext; apply Equiv.ext; intro v
  by_cases hv : v ∈ Finset.univ.image f
  · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    let d := (i.val + L - i₀.val) % L
    have heq : (⟨(i₀.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      ext; dsimp [d]
      rw [Nat.add_mod_mod, show i₀.val + (i.val + L - i₀.val) = i.val + L by have := i₀.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [← heq]; exact hwalk d
  · exact hout v hv

omit [Fintype α] in
private theorem onCycleMatching_gap_odd {L : ℕ} (hL : 3 ≤ L) {f : Fin L → α}
    (hinj : Function.Injective f) {μ : Matching α} (hm : OnCycleMatching hL f μ)
    {a : Fin L} {g : ℕ} (hg1 : 1 ≤ g)
    (ha : μ.val (f a) = f a)
    (hnone : ∀ r : ℕ, 1 ≤ r → r < g → μ.val (f ⟨(a.val + r) % L, Nat.mod_lt _ (by omega)⟩) ≠
      f ⟨(a.val + r) % L, Nat.mod_lt _ (by omega)⟩)
    (hend : μ.val (f ⟨(a.val + g) % L, Nat.mod_lt _ (by omega)⟩) =
      f ⟨(a.val + g) % L, Nat.mod_lt _ (by omega)⟩) :
    ∃ m : ℕ, g = 2 * m + 1 := by
  have hpair : ∀ r : ℕ, r < g →
      (r % 2 = 1 → μ.val (f ⟨(a.val + r) % L, Nat.mod_lt _ (by omega)⟩) =
        f ⟨(a.val + r + 1) % L, Nat.mod_lt _ (by omega)⟩) ∧
      (r % 2 = 0 → 1 ≤ r → μ.val (f ⟨(a.val + r) % L, Nat.mod_lt _ (by omega)⟩) =
        f ⟨(a.val + r - 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨by omega, by omega⟩
    | succ r ih =>
      intro hrlt
      let cur : Fin L := ⟨(a.val + (r + 1)) % L, Nat.mod_lt _ (by omega)⟩
      let prv : Fin L := ⟨(a.val + r) % L, Nat.mod_lt _ (by omega)⟩
      let nxt : Fin L := ⟨(a.val + (r + 1) + 1) % L, Nat.mod_lt _ (by omega)⟩
      have hcur_nxt : (⟨(cur.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = nxt := by
        ext; dsimp [cur, nxt]; rw [Nat.mod_add_mod]
      have hcur_prv : (⟨(cur.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = prv := by
        ext; dsimp [cur, prv]
        rw [show a.val + (r + 1) = (a.val + r) + 1 by omega, ← Nat.mod_add_mod]
        have hlt := Nat.mod_lt (a.val + r) (show 0 < L by omega)
        by_cases hm1 : (a.val + r) % L + 1 < L
        · rw [Nat.mod_eq_of_lt hm1, show (a.val + r) % L + 1 + L - 1 = (a.val + r) % L + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have heq : (a.val + r) % L + 1 = L := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      constructor
      · intro hodd
        have hns := hnone (r + 1) (by omega) hrlt
        rcases hm cur with hcur | hcur | hcur
        · exact absurd hcur hns
        · rw [hcur_nxt] at hcur; exact hcur
        · exfalso
          rw [hcur_prv] at hcur
          have hμprv : μ.val (f prv) = f cur := by rw [← hcur, μ.2]
          by_cases hr0 : r = 0
          · subst hr0
            have hprv_a : prv = a := Fin.ext (by simp [prv, Nat.mod_eq_of_lt a.isLt])
            rw [hprv_a, ha] at hμprv
            have h1 := congrArg Fin.val (hinj hμprv)
            dsimp [cur] at h1
            have halt := a.isLt
            by_cases hlt : a.val + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · rw [show a.val + 1 = L by omega, Nat.mod_self] at h1; omega
          · have hprv_eq := (ih (by omega)).2 (by omega) (by omega)
            rw [hμprv] at hprv_eq
            have h1 := congrArg Fin.val (hinj hprv_eq)
            dsimp [cur] at h1
            have h2 : (a.val + r - 1 + 2) % L = (a.val + (r + 1)) % L := by congr 1; omega
            rw [← h2] at h1
            exact nat_add_mod_ne (by omega) (by omega) h1
      · intro heven _
        have hprv_eq := (ih (by omega)).1 (by omega)
        have h1 : (⟨(a.val + r + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = cur :=
          Fin.ext (by dsimp [cur]; rw [Nat.add_assoc])
        rw [h1] at hprv_eq
        have h2 : (⟨(a.val + (r + 1) - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = prv :=
          Fin.ext (by dsimp [prv])
        rw [h2, ← hprv_eq, μ.2]
  by_cases hodd : g % 2 = 1
  · exact ⟨g / 2, by omega⟩
  · exfalso
    have hprev := (hpair (g - 1) (by omega)).1 (by omega)
    have h1 : (⟨(a.val + (g - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨(a.val + g) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
    rw [h1] at hprev
    have hμend : μ.val (f ⟨(a.val + g) % L, Nat.mod_lt _ (by omega)⟩) =
        f ⟨(a.val + (g - 1)) % L, Nat.mod_lt _ (by omega)⟩ := by rw [← hprev, μ.2]
    rw [hend] at hμend
    have hval := congrArg Fin.val (hinj hμend)
    dsimp at hval
    have h2 : (a.val + (g - 1) + 1) % L = (a.val + g) % L := by congr 1; omega
    rw [← h2, ← Nat.mod_add_mod] at hval
    have hlt := Nat.mod_lt (a.val + (g - 1)) (show 0 < L by omega)
    by_cases hlt1 : (a.val + (g - 1)) % L + 1 < L
    · rw [Nat.mod_eq_of_lt hlt1] at hval; omega
    · rw [show (a.val + (g - 1)) % L + 1 = L by omega, Nat.mod_self] at hval; omega

omit [Fintype α] in
private theorem exists_initial_lift {L : ℕ} (hL : 3 ≤ L) {f : Fin L → α}
    (hinj : Function.Injective f) {μ : Matching α} (hm : OnCycleMatching hL f μ)
    (ht1 : 1 ≤ (Finset.univ.filter (fun i : Fin L => μ.val (f i) = f i)).card)
    (htL : (Finset.univ.filter (fun i : Fin L => μ.val (f i) = f i)).card < L) :
    ∃ x : ℤ → ℤ, MatchesLift (Finset.univ.filter (fun i : Fin L => μ.val (f i) = f i)).card hL f μ x := by
  set sng : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => μ.val (f i) = f i)
  set t := sng.card
  let emb : Fin t ↪o Fin L := sng.orderEmbOfFin rfl
  have hemb_mem : ∀ r : Fin t, emb r ∈ sng := fun r => Finset.orderEmbOfFin_mem sng rfl r
  have hemb_sng : ∀ r : Fin t, μ.val (f (emb r)) = f (emb r) := fun r =>
    (Finset.mem_filter.mp (hemb_mem r)).2
  have hemb_surj : ∀ i : Fin L, μ.val (f i) = f i → ∃ r : Fin t, emb r = i := by
    intro i hi
    have hmem : i ∈ (sng : Set (Fin L)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [← Finset.range_orderEmbOfFin sng rfl] at hmem
    rcases Set.mem_range.mp hmem with ⟨r, hr⟩
    exact ⟨r, hr⟩
  have hmod_lt : ∀ i : ℤ, (i % (t : ℤ)).toNat < t := fun i => by
    have hnn := Int.emod_nonneg i (show (t : ℤ) ≠ 0 by omega)
    have hlt := Int.emod_lt_of_pos i (show (0 : ℤ) < t by omega)
    omega
  let x : ℤ → ℤ := fun i =>
    ((emb ⟨(i % (t : ℤ)).toNat, hmod_lt i⟩).val : ℤ) + (i / (t : ℤ)) * (L : ℤ)
  have hx_per : ∀ i : ℤ, x (i + (t : ℤ)) = x i + (L : ℤ) := by
    intro i
    dsimp only [x]
    have h1 : (i + (t : ℤ)) % (t : ℤ) = i % (t : ℤ) := Int.add_emod_right i (t : ℤ)
    have h2 : (i + (t : ℤ)) / (t : ℤ) = i / (t : ℤ) + 1 := by
      rw [show i + (t : ℤ) = i + 1 * (t : ℤ) by ring, Int.add_mul_ediv_right _ _ (by omega)]
    simp only [h1, h2]
    ring
  have hx_step : ∀ i : ℤ, x i < x (i + 1) ∧ ∃ m : ℤ, x (i + 1) - x i = 2 * m + 1 := by
    intro i
    set r : Fin t := ⟨(i % (t : ℤ)).toNat, hmod_lt i⟩
    have hr_val : (r.val : ℤ) = i % (t : ℤ) := by
      have hnn := Int.emod_nonneg i (show (t : ℤ) ≠ 0 by omega)
      dsimp only [r]; omega
    have hi_eq : i = (i / (t : ℤ)) * (t : ℤ) + (r.val : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod i (t : ℤ)
      rw [mul_comm] at hdiv; omega
    by_cases hlast : r.val + 1 < t
    · let r' : Fin t := ⟨r.val + 1, hlast⟩
      have hmod1 : (i + 1) % (t : ℤ) = (r'.val : ℤ) := by
        rw [hi_eq, show (i / (t : ℤ)) * (t : ℤ) + (r.val : ℤ) + 1 =
            (r.val + 1 : ℤ) + (i / (t : ℤ)) * (t : ℤ) by ring,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        dsimp [r']
      have hdiv1 : (i + 1) / (t : ℤ) = i / (t : ℤ) := by
        conv_lhs => rw [hi_eq]
        rw [show (i / (t : ℤ)) * (t : ℤ) + (r.val : ℤ) + 1 =
            (r.val + 1 : ℤ) + (i / (t : ℤ)) * (t : ℤ) by ring,
          Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
          zero_add]
      have hx_diff : x (i + 1) - x i = ((emb r').val : ℤ) - ((emb r).val : ℤ) := by
        dsimp only [x]
        have hfin : (⟨((i + 1) % (t : ℤ)).toNat, hmod_lt (i + 1)⟩ : Fin t) = r' :=
          Fin.ext (by dsimp only; rw [hmod1]; omega)
        rw [hfin, hdiv1]; ring
      have hlt_emb : (emb r).val < (emb r').val := emb.strictMono (Fin.lt_def.mpr (by dsimp [r']; omega))
      have hnone : ∀ d : ℕ, 1 ≤ d → d < (emb r').val - (emb r).val →
          μ.val (f ⟨((emb r).val + d) % L, Nat.mod_lt _ (by omega)⟩) ≠
          f ⟨((emb r).val + d) % L, Nat.mod_lt _ (by omega)⟩ := by
        intro d hd1 hdlt hs
        have hltL : (emb r).val + d < L := by have := (emb r').isLt; omega
        have heq_fin : (⟨((emb r).val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(emb r).val + d, hltL⟩ := Fin.ext (Nat.mod_eq_of_lt hltL)
        rw [heq_fin] at hs
        obtain ⟨r₂, hr₂⟩ := hemb_surj ⟨(emb r).val + d, hltL⟩ hs
        have hgt : r < r₂ := emb.lt_iff_lt.mp (Fin.lt_def.mpr (by rw [hr₂]; dsimp; omega))
        have hlt2 : r₂ < r' := emb.lt_iff_lt.mp (Fin.lt_def.mpr (by rw [hr₂]; dsimp; omega))
        have : r.val < r₂.val := hgt
        have : r₂.val < r.val + 1 := hlt2
        omega
      have hend : μ.val (f ⟨((emb r).val + ((emb r').val - (emb r).val)) % L, Nat.mod_lt _ (by omega)⟩) =
          f ⟨((emb r).val + ((emb r').val - (emb r).val)) % L, Nat.mod_lt _ (by omega)⟩ := by
        have heq_fin : (⟨((emb r).val + ((emb r').val - (emb r).val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            emb r' := Fin.ext (by
          dsimp only
          rw [show (emb r).val + ((emb r').val - (emb r).val) = (emb r').val by omega,
            Nat.mod_eq_of_lt (emb r').isLt])
        rw [heq_fin]; exact hemb_sng r'
      obtain ⟨m, hm_odd⟩ := onCycleMatching_gap_odd hL hinj hm (by omega) (hemb_sng r) hnone hend
      exact ⟨by omega, (m : ℤ), by omega⟩
    · have hr_last : r.val + 1 = t := by have := r.isLt; omega
      let r0 : Fin t := ⟨0, by omega⟩
      have hadd_eq : i + 1 = ((i / (t : ℤ)) + 1) * (t : ℤ) := by
        have h1 : (r.val : ℤ) + 1 = (t : ℤ) := by omega
        calc i + 1 = (i / (t : ℤ)) * (t : ℤ) + ((r.val : ℤ) + 1) := by omega
          _ = (i / (t : ℤ)) * (t : ℤ) + (t : ℤ) := by rw [h1]
          _ = ((i / (t : ℤ)) + 1) * (t : ℤ) := by ring
      have hmod1 : (i + 1) % (t : ℤ) = 0 := by rw [hadd_eq, Int.mul_emod_left]
      have hdiv1 : (i + 1) / (t : ℤ) = i / (t : ℤ) + 1 := by
        rw [hadd_eq, Int.mul_ediv_cancel _ (by omega)]
      have hx_diff : x (i + 1) - x i = (L : ℤ) + ((emb r0).val : ℤ) - ((emb r).val : ℤ) := by
        dsimp only [x]
        have hfin : (⟨((i + 1) % (t : ℤ)).toNat, hmod_lt (i + 1)⟩ : Fin t) = r0 :=
          Fin.ext (by dsimp only [r0]; rw [hmod1]; rfl)
        rw [hfin, hdiv1]; ring
      have hle_emb : (emb r0).val ≤ (emb r).val := emb.monotone (Fin.le_def.mpr (Nat.zero_le r.val))
      set g : ℕ := L + (emb r0).val - (emb r).val
      have hg1 : 1 ≤ g := by have := (emb r).isLt; omega
      have hnone : ∀ d : ℕ, 1 ≤ d → d < g →
          μ.val (f ⟨((emb r).val + d) % L, Nat.mod_lt _ (by omega)⟩) ≠
          f ⟨((emb r).val + d) % L, Nat.mod_lt _ (by omega)⟩ := by
        intro d hd1 hdlt hs
        obtain ⟨r₂, hr₂⟩ := hemb_surj _ hs
        by_cases hwrap : (emb r).val + d < L
        · have hval : (emb r₂).val = (emb r).val + d := by
            have h := congrArg Fin.val hr₂
            dsimp only at h
            rwa [Nat.mod_eq_of_lt hwrap] at h
          have hgt : r < r₂ := emb.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
          have : r.val < r₂.val := hgt
          have : r₂.val < t := r₂.isLt
          omega
        · have hval : (emb r₂).val = (emb r).val + d - L := by
            have h := congrArg Fin.val hr₂
            dsimp only at h
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
            exact h
          have hlt0 : r₂ < r0 := emb.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
          have : r₂.val < 0 := hlt0
          omega
      have hend : μ.val (f ⟨((emb r).val + g) % L, Nat.mod_lt _ (by omega)⟩) =
          f ⟨((emb r).val + g) % L, Nat.mod_lt _ (by omega)⟩ := by
        have heq_fin : (⟨((emb r).val + g) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = emb r0 := by
          ext; dsimp [g]
          rw [show (emb r).val + (L + (emb r0).val - (emb r).val) = (emb r0).val + L by
                have := (emb r).isLt; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (emb r0).isLt]
        rw [heq_fin]; exact hemb_sng r0
      obtain ⟨m, hm_odd⟩ := onCycleMatching_gap_odd hL hinj hm hg1 (hemb_sng r) hnone hend
      exact ⟨by have := (emb r).isLt; omega, (m : ℤ), by omega⟩
  refine ⟨x, hm, ⟨ht1, htL, hx_per, fun i => (hx_step i).1, fun i => (hx_step i).2⟩, ?_⟩
  intro i
  constructor
  · intro hi
    obtain ⟨r, hr⟩ := hemb_surj i hi
    refine ⟨(r.val : ℤ), ?_⟩
    dsimp only [x]
    have hmod_r : (r.val : ℤ) % (t : ℤ) = (r.val : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by have := r.isLt; omega)
    have hdiv_r : (r.val : ℤ) / (t : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by have := r.isLt; omega)
    have hfin : (⟨((r.val : ℤ) % (t : ℤ)).toNat, hmod_lt (r.val : ℤ)⟩ : Fin t) = r :=
      Fin.ext (by dsimp only; rw [hmod_r]; omega)
    rw [hfin, hdiv_r, zero_mul, add_zero, hr]
    exact Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)
  · rintro ⟨m, hm_eq⟩
    dsimp only [x] at hm_eq
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by have := (emb ⟨(m % (t : ℤ)).toNat, hmod_lt m⟩).isLt; omega)] at hm_eq
    have heq_fin : emb ⟨(m % (t : ℤ)).toNat, hmod_lt m⟩ = i := Fin.ext (by omega)
    rw [← heq_fin]; exact hemb_sng _

private theorem periodicLift_strictMono {L t : ℕ} {x : ℤ → ℤ} (hx : PeriodicLift L t x)
    {a b : ℤ} (hab : a < b) : x a < x b := by
  have hd : 1 ≤ (b - a).toNat := by omega
  have hba : b = a + ((b - a).toNat : ℤ) := by omega
  rw [hba]
  have hle := periodicLift_add_nat_le hx a (b - a).toNat
  omega

private theorem periodicLift_mod_eq_iff {L t : ℕ} {x : ℤ → ℤ} (hx : PeriodicLift L t x)
    {a b : ℤ} (hmod : x a % (L : ℤ) = x b % (L : ℤ)) : a % (t : ℤ) = b % (t : ℤ) := by
  have hLpos : (0 : ℤ) < (L : ℤ) := by have := hx.ht; have := hx.htL; omega
  have hda := Int.mul_ediv_add_emod (x a) (L : ℤ)
  have hdb := Int.mul_ediv_add_emod (x b) (L : ℤ)
  set q : ℤ := x b / (L : ℤ) - x a / (L : ℤ)
  have hxb : x b = x (a + q * (t : ℤ)) := by
    rw [periodicLift_period_mul hx]
    calc x b = (L : ℤ) * (x b / (L : ℤ)) + x b % (L : ℤ) := hdb.symm
      _ = (L : ℤ) * (x b / (L : ℤ)) + x a % (L : ℤ) := by rw [← hmod]
      _ = ((L : ℤ) * (x a / (L : ℤ)) + x a % (L : ℤ)) + q * (L : ℤ) := by dsimp [q]; ring
      _ = x a + q * (L : ℤ) := by rw [hda]
  have hba : b = a + q * (t : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hxb (ne_of_lt (periodicLift_strictMono hx hlt))
    · exact absurd hxb.symm (ne_of_lt (periodicLift_strictMono hx hgt))
  rw [hba, Int.add_mul_emod_self_right]

private theorem periodicLift_no_mod_between {L t : ℕ} {x : ℤ → ℤ} (hx : PeriodicLift L t x)
    {r c : ℤ} (h1 : x r < c) (h2 : c < x (r + 1)) (m : ℤ) :
    x m % (L : ℤ) ≠ c % (L : ℤ) := by
  intro hmod
  have hdm := Int.mul_ediv_add_emod (x m) (L : ℤ)
  have hdc := Int.mul_ediv_add_emod c (L : ℤ)
  set q : ℤ := x m / (L : ℤ) - c / (L : ℤ)
  have hxm : x m = c + q * (L : ℤ) := by
    calc x m = (L : ℤ) * (x m / (L : ℤ)) + x m % (L : ℤ) := hdm.symm
      _ = (L : ℤ) * (x m / (L : ℤ)) + c % (L : ℤ) := by rw [hmod]
      _ = ((L : ℤ) * (c / (L : ℤ)) + c % (L : ℤ)) + q * (L : ℤ) := by dsimp [q]; ring
      _ = c + q * (L : ℤ) := by rw [hdc]
  have hlo : x (r + q * (t : ℤ)) < x m := by rw [periodicLift_period_mul hx, hxm]; omega
  have hhi : x m < x ((r + q * (t : ℤ)) + 1) := by
    rw [show (r + q * (t : ℤ)) + 1 = (r + 1) + q * (t : ℤ) by ring,
      periodicLift_period_mul hx, hxm]; omega
  have hm1 : r + q * (t : ℤ) < m := by
    by_contra hle; push_neg at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hlo; omega
    · exact absurd hlo (not_lt.mpr (le_of_lt (periodicLift_strictMono hx hlt)))
  have hm2 : m < (r + q * (t : ℤ)) + 1 := by
    by_contra hle; push_neg at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hhi; omega
    · exact absurd hhi (not_lt.mpr (le_of_lt (periodicLift_strictMono hx hlt)))
  omega

omit [DecidableEq α] in
private theorem isERevCycle_step_eq {S : Finset α} {L : ℕ} {f : Fin L → α}
    (hc : IsERevCycle G p k S L f) {i j : Fin L} (he : ERev G p k (f i) (f j)) :
    j = ⟨(i.val + 1) % L, Nat.mod_lt _ (by have := hc.1; omega)⟩ :=
  hc.2.1 (erev_out_unique G p k he (hc.2.2.2.1 i))

private theorem tokenStepIn_to_liftStep {S : Finset α} {L t : ℕ} {f : Fin L → α}
    (hc : IsERevCycle G p k S L f) {μ μ' : Matching α} {x : ℤ → ℤ}
    (hm : MatchesLift t hc.1 f μ x)
    (hstep : TokenStepIn G p k (Finset.univ.image f) μ μ') :
    ∃ x' : ℤ → ℤ, LiftStep t x x' ∧ MatchesLift t hc.1 f μ' x' := by
  have hL : 3 ≤ L := hc.1
  rcases hstep with ⟨_, u, v, w, hu, hv, hw, ht⟩
  rcases Finset.mem_image.mp hu with ⟨iu, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨iv, _, rfl⟩
  rcases Finset.mem_image.mp hw with ⟨iw, _, rfl⟩
  have hiv : iv = ⟨(iu.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := isERevCycle_step_eq G p k hc ht.1
  have hiw : iw = ⟨(iv.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := isERevCycle_step_eq G p k hc ht.2.1
  have hdist := tokenStepAt_distinct G p k ht
  rcases ht with ⟨_, _, hmu, hmv, hmu', hmv', hmw', hoth⟩
  rcases (hm.2.2 iu).mp hmu with ⟨m₀, hm₀⟩
  have htpos : 0 < t := hm.2.1.ht
  let r : Fin t := ⟨(m₀ % (t : ℤ)).toNat, by
    have h1 := Int.emod_nonneg m₀ (show (t : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos m₀ (show (0 : ℤ) < (t : ℤ) by omega); omega⟩
  have hr_mod : (r : ℤ) = m₀ % (t : ℤ) := by
    have h1 := Int.emod_nonneg m₀ (show (t : ℤ) ≠ 0 by omega); dsimp [r]; omega
  have hxr_mod : x (r : ℤ) % (L : ℤ) = (iu.val : ℤ) := by
    have hm_eq : m₀ = (r : ℤ) + (m₀ / (t : ℤ)) * (t : ℤ) := by
      have hd := Int.mul_ediv_add_emod m₀ (t : ℤ); rw [mul_comm] at hd; omega
    rw [hm_eq, periodicLift_period_mul hm.2.1, Int.add_mul_emod_self_right] at hm₀
    exact hm₀
  have hgap : 3 ≤ x ((r : ℤ) + 1) - x (r : ℤ) := by
    rcases hm.2.1.gap_odd (r : ℤ) with ⟨q, hq⟩
    have hlt := hm.2.1.strict (r : ℤ)
    by_contra hlt3
    have h1 : x ((r : ℤ) + 1) = x (r : ℤ) + 1 := by omega
    have hiv_mod : x ((r : ℤ) + 1) % (L : ℤ) = (iv.val : ℤ) := by
      rw [h1, Int.add_emod, hxr_mod,
        Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by omega) (show (1 : ℤ) < (L : ℤ) by omega), hiv]
      dsimp only; exact_mod_cast rfl
    have hvsng : μ.val (f iv) = f iv := (hm.2.2 iv).mpr ⟨(r : ℤ) + 1, hiv_mod⟩
    rw [hmv] at hvsng; exact hdist.2.1 hvsng.symm
  let x' : ℤ → ℤ := fun i => if i % (t : ℤ) = (r : ℤ) then x i + 2 else x i
  have hls : LiftStep t x x' := ⟨r, hgap, fun _ => rfl⟩
  have hx' : PeriodicLift L t x' := liftStep_preserves hm.2.1 hls
  have hon' : OnCycleMatching hL f μ' := by
    intro i
    by_cases hiu : i = iu
    · subst hiu; right; left; rw [hmu', hiv]
    by_cases hiv' : i = iv
    · subst hiv'; right; right
      have hprev : (⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = iu := by
        ext; dsimp only; rw [hiv]; dsimp only
        have hilt := iu.isLt
        by_cases hlt1 : iu.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt1, show iu.val + 1 + L - 1 = iu.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
        · rw [show iu.val + 1 = L by omega, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmv', hprev]
    by_cases hiw' : i = iw
    · subst hiw'; left; exact hmw'
    · rw [hoth (f i) (fun h => hiu (hc.2.1 h)) (fun h => hiv' (hc.2.1 h)) (fun h => hiw' (hc.2.1 h))]
      exact hm.1 i
  have hiw_mod : (x (r : ℤ) + 2) % (L : ℤ) = (iw.val : ℤ) := by
    rw [Int.add_emod, hxr_mod,
      Int.emod_eq_of_lt (show (0 : ℤ) ≤ 2 by omega) (show (2 : ℤ) < (L : ℤ) by omega), hiw, hiv]
    dsimp only
    rw [Nat.mod_add_mod, show iu.val + 1 + 1 = iu.val + 2 by omega]
    exact_mod_cast rfl
  have hm_mod_r : ∀ m : ℤ, m % (t : ℤ) = (r : ℤ) →
      x m % (L : ℤ) = (iu.val : ℤ) ∧ x' m % (L : ℤ) = (iw.val : ℤ) := by
    intro m hm_eq
    have hdiv : m = (r : ℤ) + (m / (t : ℤ)) * (t : ℤ) := by
      have hd := Int.mul_ediv_add_emod m (t : ℤ); rw [mul_comm] at hd; omega
    have hxm : x m = x (r : ℤ) + (m / (t : ℤ)) * (L : ℤ) := by
      conv_lhs => rw [hdiv]
      rw [periodicLift_period_mul hm.2.1]
    constructor
    · rw [hxm, Int.add_mul_emod_self_right, hxr_mod]
    · simp only [x', hm_eq, ↓reduceIte, hxm]
      rw [show x (r : ℤ) + m / (t : ℤ) * (L : ℤ) + 2 = (x (r : ℤ) + 2) + m / (t : ℤ) * (L : ℤ) by ring,
        Int.add_mul_emod_self_right, hiw_mod]
  refine ⟨x', hls, hon', hx', ?_⟩
  intro i
  by_cases hiu : i = iu
  · subst hiu
    constructor
    · intro h; rw [hmu'] at h; exact absurd h hdist.1.symm
    · rintro ⟨m, hm_eq⟩
      by_cases hmr : m % (t : ℤ) = (r : ℤ)
      · rw [(hm_mod_r m hmr).2] at hm_eq
        exact absurd (congrArg f (Fin.ext (by omega))) hdist.2.2.symm
      · simp only [x', hmr, ↓reduceIte] at hm_eq
        have heq_mod := periodicLift_mod_eq_iff hm.2.1 (hm_eq.trans hxr_mod.symm)
        have hr_emod : (r : ℤ) % (t : ℤ) = (r : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by have := r.isLt; omega)
        rw [hr_emod] at heq_mod
        exact absurd heq_mod hmr
  by_cases hiw' : i = iw
  · subst hiw'
    constructor
    · intro _; exact ⟨(r : ℤ), (hm_mod_r (r : ℤ) (Int.emod_eq_of_lt (by omega) (by have := r.isLt; omega))).2⟩
    · intro _; exact hmw'
  · have hiff_m : (∃ m : ℤ, x' m % (L : ℤ) = (i.val : ℤ)) ↔
        (∃ m : ℤ, x m % (L : ℤ) = (i.val : ℤ)) := by
      constructor
      · rintro ⟨m, hm_eq⟩
        by_cases hmr : m % (t : ℤ) = (r : ℤ)
        · rw [(hm_mod_r m hmr).2] at hm_eq
          exact absurd (Fin.ext (by omega)) hiw'
        · simp only [x', hmr, ↓reduceIte] at hm_eq; exact ⟨m, hm_eq⟩
      · rintro ⟨m, hm_eq⟩
        by_cases hmr : m % (t : ℤ) = (r : ℤ)
        · rw [(hm_mod_r m hmr).1] at hm_eq
          exact absurd (Fin.ext (by omega)) hiu
        · exact ⟨m, by simp only [x', hmr, ↓reduceIte]; exact hm_eq⟩
    rw [hiff_m, ← hm.2.2 i]
    by_cases hiv' : i = iv
    · subst hiv'
      simp [hmv, hmv', hdist.2.1.symm, hdist.1]
    · rw [hoth (f i) (fun h => hiu (hc.2.1 h)) (fun h => hiv' (hc.2.1 h)) (fun h => hiw' (hc.2.1 h))]

private theorem tokenReachableIn_to_lift {S : Finset α} {L t : ℕ} {f : Fin L → α}
    (hc : IsERevCycle G p k S L f) {μ₁ μ₂ : Matching α} {x : ℤ → ℤ}
    (hm : MatchesLift t hc.1 f μ₁ x)
    (hr : TokenReachableIn G p k (Finset.univ.image f) μ₁ μ₂) :
    ∃ y : ℤ → ℤ, MatchesLift t hc.1 f μ₂ y ∧ (∀ i : ℤ, x i ≤ y i) ∧
      (∀ i : ℤ, ∃ m : ℤ, y i - x i = 2 * m) ∧
      (∀ v, v ∉ Finset.univ.image f → μ₂.val v = μ₁.val v) := by
  induction hr with
  | refl => exact ⟨x, hm, fun _ => le_refl _, fun _ => ⟨0, by ring⟩, fun _ _ => rfl⟩
  | @tail μ_a μ_b _ hstep ih =>
    obtain ⟨ya, hma, hle, heven, hout⟩ := ih
    obtain ⟨yb, hls, hmb⟩ := tokenStepIn_to_liftStep G p k hc hma hstep
    rcases hls with ⟨r, _, hdef⟩
    refine ⟨yb, hmb, ?_, ?_, ?_⟩
    · intro i; rw [hdef i]; split_ifs <;> have := hle i <;> omega
    · intro i; rcases heven i with ⟨m, hm_eq⟩; rw [hdef i]
      split_ifs
      · exact ⟨m + 1, by omega⟩
      · exact ⟨m, by omega⟩
    · intro v hv
      rcases hstep with ⟨_, u, v', w, hu, hv', hw, ht⟩
      rw [ht.2.2.2.2.2.2.2 v (fun h => hv (h ▸ hu)) (fun h => hv (h ▸ hv')) (fun h => hv (h ▸ hw))]
      exact hout v hv

private theorem liftStep_to_tokenStepIn {S : Finset α} {L t : ℕ} {f : Fin L → α}
    (hc : IsERevCycle G p k S L f) {μ : Matching α} {x x' : ℤ → ℤ}
    (hacc : IsAcceptable G μ) (hm : MatchesLift t hc.1 f μ x) (hls : LiftStep t x x') :
    ∃ μ' : Matching α, KBlockingStep G p.rank k μ μ' ∧ IsAcceptable G μ' ∧
      MatchesLift t hc.1 f μ' x' ∧ (∀ v, v ∉ Finset.univ.image f → μ'.val v = μ.val v) := by
  have hL : 3 ≤ L := hc.1
  have htpos : 0 < t := hm.2.1.ht
  rcases hls with ⟨r, hgap, hdef⟩
  let iu : Fin L := ⟨(x (r : ℤ) % (L : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (x (r : ℤ)) (show (L : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (x (r : ℤ)) (show (0 : ℤ) < (L : ℤ) by omega); omega⟩
  let iv : Fin L := ⟨(iu.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let iw : Fin L := ⟨(iv.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hiu_mod : (iu.val : ℤ) = x (r : ℤ) % (L : ℤ) := by
    have h1 := Int.emod_nonneg (x (r : ℤ)) (show (L : ℤ) ≠ 0 by omega); dsimp [iu]; omega
  have hiv_mod : (iv.val : ℤ) = (x (r : ℤ) + 1) % (L : ℤ) := by
    rw [Int.add_emod, ← hiu_mod,
      Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by omega) (show (1 : ℤ) < (L : ℤ) by omega)]
    dsimp [iv]
  have hiw_mod : (iw.val : ℤ) = (x (r : ℤ) + 2) % (L : ℤ) := by
    rw [Int.add_emod, ← hiu_mod,
      Int.emod_eq_of_lt (show (0 : ℤ) ≤ 2 by omega) (show (2 : ℤ) < (L : ℤ) by omega)]
    dsimp [iw, iv]
    have hnat : ((iu.val + 1) % L + 1) % L = (iu.val + 2) % L := by
      rw [Nat.mod_add_mod, show iu.val + 1 + 1 = iu.val + 2 by omega]
    exact_mod_cast hnat
  have hmu : μ.val (f iu) = f iu := (hm.2.2 iu).mpr ⟨(r : ℤ), hiu_mod.symm⟩
  have hne_uv : f iu ≠ f iv := fun h => by
    have hv := congrArg Fin.val (hc.2.1 h); dsimp [iv] at hv
    have := nat_add_mod_ne (n := iu.val) (d := 1) (L := L) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt iu.isLt] at this; exact this hv.symm
  have hne_vw : f iv ≠ f iw := fun h => by
    have hv := congrArg Fin.val (hc.2.1 h); dsimp [iw] at hv
    have := nat_add_mod_ne (n := iv.val) (d := 1) (L := L) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt iv.isLt] at this; exact this hv.symm
  have hne_uw : f iu ≠ f iw := fun h => by
    have hv := congrArg Fin.val (hc.2.1 h); dsimp [iw, iv] at hv
    rw [Nat.mod_add_mod, show iu.val + 1 + 1 = iu.val + 2 by omega] at hv
    have := nat_add_mod_ne (n := iu.val) (d := 2) (L := L) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt iu.isLt] at this; exact this hv.symm
  have hv_ns : μ.val (f iv) ≠ f iv := by
    intro hs
    rcases (hm.2.2 iv).mp hs with ⟨m, hm_eq⟩
    exact periodicLift_no_mod_between hm.2.1 (r := (r : ℤ)) (c := x (r : ℤ) + 1)
      (by omega) (by omega) m (hm_eq.trans hiv_mod)
  have hprev_v : (⟨(iv.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = iu := by
    ext; dsimp [iv]
    have hilt := iu.isLt
    by_cases hlt1 : iu.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt1, show iu.val + 1 + L - 1 = iu.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
    · rw [show iu.val + 1 = L by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hmv : μ.val (f iv) = f iw := by
    rcases hm.1 iv with h1 | h1 | h1
    · exact absurd h1 hv_ns
    · exact h1
    · rw [hprev_v] at h1
      have hμu : μ.val (f iu) = f iv := by rw [← h1, μ.2]
      rw [hmu] at hμu; exact absurd hμu hne_uv
  have he_uv : ERev G p k (f iu) (f iv) := hc.2.2.2.1 iu
  have he_vw : ERev G p k (f iv) (f iw) := hc.2.2.2.1 iv
  have hne_mu : μ.val (f iu) ≠ f iv := by rw [hmu]; exact hne_uv
  let μ' := blockingMove μ (G.ne_of_adj he_uv.1) hne_mu
  have hts : TokenStepAt G p k (f iu) (f iv) (f iw) μ μ' := by
    refine ⟨he_uv, he_vw, hmu, hmv, blockingMove_apply_left _ _ _, blockingMove_apply_right _ _ _, ?_, ?_⟩
    · simp [μ', blockingMove, blockingMoveFun, hne_uw.symm, hne_vw.symm, hmv]
    · intro x hxu hxv hxw
      exact blockingMove_apply_other μ (G.ne_of_adj he_uv.1) hne_mu hxu hxv
        (by rw [hmu]; exact hxu) (by rw [hmv]; exact hxw)
  have hkb_acc := tokenStepAt_to_kBlockingStep G p k hacc hts
  have hstep_in : TokenStepIn G p k (Finset.univ.image f) μ μ' :=
    ⟨hacc, f iu, f iv, f iw, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), hts⟩
  obtain ⟨x'', hls'', hm''⟩ := tokenStepIn_to_liftStep G p k hc hm hstep_in
  have hx''_eq : x'' = x' := by
    rcases hls'' with ⟨r', _, hdef'⟩
    have hr'_eq : r' = r := by
      have hiu_r' : x (r' : ℤ) % (L : ℤ) = (iu.val : ℤ) := by
        have h1 := (hm''.2.2 iw).mp hts.2.2.2.2.2.2.1
        have hnot_iu : ∀ m : ℤ, x'' m % (L : ℤ) ≠ (iu.val : ℤ) := by
          intro m hm_eq
          have := (hm''.2.2 iu).mpr ⟨m, hm_eq⟩
          rw [hts.2.2.2.2.1] at this; exact hne_uv this.symm
        by_contra hne_r'
        have hmod_r : (r : ℤ) % (t : ℤ) ≠ (r' : ℤ) := by
          rw [Int.emod_eq_of_lt (by omega) (by have := r.isLt; omega)]
          intro h; apply hne_r'
          have : r = r' := Fin.ext (by omega)
          rw [this] at hiu_mod; exact hiu_mod.symm
        have := hnot_iu (r : ℤ)
        rw [hdef' (r : ℤ), if_neg hmod_r] at this
        exact this hiu_mod.symm
      have heq_mod := periodicLift_mod_eq_iff hm.2.1 (hiu_r'.trans hiu_mod)
      rw [Int.emod_eq_of_lt (by omega) (by have := r'.isLt; omega),
        Int.emod_eq_of_lt (by omega) (by have := r.isLt; omega)] at heq_mod
      exact Fin.ext (by omega)
    funext i; rw [hdef' i, hdef i, hr'_eq]
  rw [hx''_eq] at hm''
  refine ⟨μ', hkb_acc.1, hkb_acc.1.isAcceptable_right, hm'', ?_⟩
  intro v hv
  exact hts.2.2.2.2.2.2.2 v (fun h => hv (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    (fun h => hv (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    (fun h => hv (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))

private theorem lift_reach_to_dynamics {S : Finset α} {L t : ℕ} {f : Fin L → α}
    (hc : IsERevCycle G p k S L f) :
    ∀ (M : ℕ) (τ : Fin (M + 1) → (ℤ → ℤ)) (μ₁ : Matching α),
      IsAcceptable G μ₁ → MatchesLift t hc.1 f μ₁ (τ 0) →
      (∀ s : Fin M, LiftStep t (τ s.castSucc) (τ s.succ)) →
      ∃ σ : Fin (M + 1) → Matching α,
        IsKDynamics G p.rank k σ ∧ σ 0 = μ₁ ∧
        MatchesLift t hc.1 f (σ (Fin.last M)) (τ (Fin.last M)) ∧
        (∀ v, v ∉ Finset.univ.image f → (σ (Fin.last M)).val v = μ₁.val v) := by
  intro M
  induction M with
  | zero =>
    intro τ μ₁ hacc hm _
    obtain ⟨σ, hd, h0, hl⟩ := exists_isKDynamics_zero hacc
    exact ⟨σ, hd, h0, by rw [hl]; simpa using hm, fun v _ => by rw [hl]⟩
  | succ M ih =>
    intro τ μ₁ hacc hm hsteps
    have hpre : ∀ s : Fin M, LiftStep t (τ s.castSucc.castSucc) (τ s.succ.castSucc) :=
      fun s => hsteps s.castSucc
    obtain ⟨σ, hd, h0, hm_last, hout⟩ :=
      ih (fun i : Fin (M + 1) => τ i.castSucc) μ₁ hacc hm hpre
    have hacc_last : IsAcceptable G (σ (Fin.last M)) :=
      kReachable_isAcceptable_right hacc (by rw [← h0]; exact kReachable_of_isKDynamics hd)
    have hlast_step : LiftStep t (τ (Fin.last M).castSucc) (τ (Fin.last (M + 1))) :=
      hsteps (Fin.last M)
    obtain ⟨μ', hkb, _, hm', hout'⟩ :=
      liftStep_to_tokenStepIn G p k hc hacc_last hm_last hlast_step
    obtain ⟨σ1, hd1, h01, hl1⟩ := exists_isKDynamics_one hkb
    obtain ⟨σ', hd', h0', hl'⟩ := exists_isKDynamics_append hd hd1 (by rw [h01])
    refine ⟨σ', hd', by rw [h0', h0], by rw [hl', hl1]; exact hm', fun v hv => by
      rw [hl', hl1, hout' v hv, hout v hv]⟩

private theorem tokenReachableIn_cycle_short {S : Finset α} {L : ℕ} {f : Fin L → α}
    (hc : IsERevCycle G p k S L f) {μ₁ μ₂ : Matching α}
    (hacc : IsAcceptable G μ₁) (hon : OnCycleMatching hc.1 f μ₁)
    (hr : TokenReachableIn G p k (Finset.univ.image f) μ₁ μ₂) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α), h ≤ L ^ 2 / 4 ∧
      IsKDynamics G p.rank k σ ∧ σ 0 = μ₁ ∧ σ (Fin.last h) = μ₂ := by
  have hL : 3 ≤ L := hc.1
  set sng : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => μ₁.val (f i) = f i)
  set t := sng.card
  have ht_le : t ≤ L := by
    have := Finset.card_le_univ sng; rwa [Fintype.card_fin] at this
  by_cases ht0 : t = 0
  · rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨_, hstep, _⟩
    · obtain ⟨σ, hd, h0, hl⟩ := exists_isKDynamics_zero hacc
      exact ⟨0, σ, Nat.zero_le _, hd, h0, hl⟩
    · exfalso
      rcases hstep with ⟨_, u, _, _, hu, _, _, ht⟩
      rcases Finset.mem_image.mp hu with ⟨iu, _, rfl⟩
      have hmem : iu ∈ sng := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2.1⟩
      have hpos : 0 < t := Finset.card_pos.mpr ⟨iu, hmem⟩
      omega
  by_cases htL : t = L
  · rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨_, hstep, _⟩
    · obtain ⟨σ, hd, h0, hl⟩ := exists_isKDynamics_zero hacc
      exact ⟨0, σ, Nat.zero_le _, hd, h0, hl⟩
    · exfalso
      rcases hstep with ⟨_, u, v, w, _, hv, _, ht⟩
      rcases Finset.mem_image.mp hv with ⟨iv, _, rfl⟩
      have hsng_univ : sng = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      have hvsng : μ₁.val (f iv) = f iv := by
        have hmem : iv ∈ sng := by rw [hsng_univ]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp hmem).2
      have hdist := tokenStepAt_distinct G p k ht
      rw [ht.2.2.2.1] at hvsng
      exact hdist.2.1 hvsng.symm
  · have ht1 : 1 ≤ t := by omega
    have ht_lt : t < L := by omega
    obtain ⟨x, hm⟩ := exists_initial_lift hL hc.2.1 hon ht1 ht_lt
    obtain ⟨y, hmy, hle, heven, hout_y⟩ := tokenReachableIn_to_lift G p k hc hm hr
    obtain ⟨q, hz, hxz, hzeven, hsum_le⟩ := exists_shift_bound hm.2.1 hmy.2.1 hle heven
    set z : ℤ → ℤ := fun i => y (i - 2 * (q : ℤ))
    set M := ∑ r : Fin t, (z (r : ℤ) - x (r : ℤ)).toNat / 2
    obtain ⟨τ, hτ0, hτl, hτsteps⟩ := lift_greedy_reach M x z hm.2.1 hz hxz hzeven rfl
    obtain ⟨σ, hd, h0, hm_last, hout_σ⟩ :=
      lift_reach_to_dynamics G p k hc M τ μ₁ hacc (by rw [hτ0]; exact hm) hτsteps
    rw [hτl] at hm_last
    have hsame_sng : ∀ i : Fin L, μ₂.val (f i) = f i ↔ (σ (Fin.last M)).val (f i) = f i := by
      intro i
      rw [hmy.2.2 i, hm_last.2.2 i]
      constructor
      · rintro ⟨m, hm_eq⟩
        exact ⟨m + 2 * (q : ℤ), by dsimp [z]; rw [add_sub_cancel_right]; exact hm_eq⟩
      · rintro ⟨m, hm_eq⟩
        exact ⟨m - 2 * (q : ℤ), hm_eq⟩
    let i₀ : Fin L := ⟨(y 0 % (L : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (y 0) (show (L : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (y 0) (show (0 : ℤ) < (L : ℤ) by omega); omega⟩
    have hi₀ : μ₂.val (f i₀) = f i₀ := by
      apply (hmy.2.2 i₀).mpr
      refine ⟨0, ?_⟩
      have h1 := Int.emod_nonneg (y 0) (show (L : ℤ) ≠ 0 by omega)
      dsimp [i₀]; omega
    have hlast_eq : σ (Fin.last M) = μ₂ :=
      onCycleMatching_eq_of_singles_eq hL hc.2.1 hmy.1 hm_last.1
        (fun v hv => (hout_σ v hv).trans (hout_y v hv).symm) hsame_sng ⟨i₀, hi₀⟩
    exact ⟨M, σ, hsum_le, hd, h0, hlast_eq⟩

omit [DecidableEq α] in
private theorem active_closed_onCycleMatching {S : Finset α} {L : ℕ} {f : Fin L → α}
    (hc : IsERevCycle G p k S L f) {μ : Matching α}
    (hact : ∀ v ∈ S, Active G p k μ v ∧ μ.val v ∈ S) :
    OnCycleMatching hc.1 f μ := by
  have hL : 3 ≤ L := hc.1
  intro i
  have hfi_S : f i ∈ S := hc.2.2.1 i
  rcases hact (f i) hfi_S with ⟨hact_i, hμ_S⟩
  rcases hact_i with hsng | hundir
  · exact Or.inl hsng
  · obtain ⟨j, hj⟩ := hc.2.2.2.2 i (μ.val (f i)) hμ_S hundir
    rw [← hj] at hundir
    rcases hundir with he | he
    · have hj_eq := isERevCycle_step_eq G p k hc he
      right; left; rw [← hj, hj_eq]
    · have hi_eq := isERevCycle_step_eq G p k hc he
      right; right
      have hj_prev : j = ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp only; rw [hi_eq]; dsimp only
        have hjlt := j.isLt
        by_cases hlt1 : j.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt1, show j.val + 1 + L - 1 = j.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
        · rw [show j.val + 1 = L by omega, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega)]; omega
      rw [← hj, hj_prev]

omit [DecidableEq α] in
private theorem tokenReachableIn_eq_outside {C : Finset α} {μ₁ μ₂ : Matching α}
    (hr : TokenReachableIn G p k C μ₁ μ₂) {v : α} (hv : v ∉ C) : μ₂.val v = μ₁.val v := by
  induction hr with
  | refl => rfl
  | @tail μ_a μ_b _ hstep ih =>
    rcases hstep with ⟨_, u, v', w, hu, hv', hw, ht⟩
    rw [ht.2.2.2.2.2.2.2 v (fun h => hv (h ▸ hu)) (fun h => hv (h ▸ hv')) (fun h => hv (h ▸ hw)), ih]

private theorem tokenReachableIn_small {C : Finset α} {μ₁ μ₂ : Matching α}
    (hcard : C.card ≤ 2) (hr : TokenReachableIn G p k C μ₁ μ₂) : μ₂ = μ₁ := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨_, hstep, _⟩
  · rfl
  · exfalso
    rcases hstep with ⟨_, u, v, w, hu, hv, hw, ht⟩
    have hdist := tokenStepAt_distinct G p k ht
    have hsub : ({u, v, w} : Finset α) ⊆ C := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({u, v, w} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.2]),
        Finset.card_insert_of_notMem (by simp [hdist.2.1]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    omega

private theorem bound_mono {a b : ℕ} (hab : a ≤ b) :
    (if a ≤ 2 then 0 else a ^ 2 / 4) ≤ (if b ≤ 2 then 0 else b ^ 2 / 4) := by
  split_ifs with ha hb hb
  · exact le_refl 0
  · exact Nat.zero_le _
  · omega
  · exact Nat.div_le_div_right (Nat.pow_le_pow_left hab 2)

private theorem bound_add_le (a b : ℕ) :
    (if a ≤ 2 then 0 else a ^ 2 / 4) + (if b ≤ 2 then 0 else b ^ 2 / 4) ≤
      (if a + b ≤ 2 then 0 else (a + b) ^ 2 / 4) := by
  split_ifs with ha hb hab hb hab hab
  · omega
  · omega
  · omega
  · rw [zero_add]; exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
  · omega
  · rw [add_zero]; exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
  · omega
  · exact sq_div4_add_le a b

private theorem tokenReachableIn_short (hk : 1 ≤ k) :
    ∀ (n : ℕ) (S : Finset α) (μ₁ μ₂ : Matching α),
      S.card = n → IsAcceptable G μ₁ →
      (∀ v ∈ S, Active G p k μ₁ v ∧ μ₁.val v ∈ S) →
      TokenReachableIn G p k S μ₁ μ₂ →
      ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
        h ≤ (if n ≤ 2 then 0 else n ^ 2 / 4) ∧
        IsKDynamics G p.rank k σ ∧ σ 0 = μ₁ ∧ σ (Fin.last h) = μ₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S μ₁ μ₂ hcard hacc hact hr
    by_cases hne : S.Nonempty
    · have hcomp : ∃ (C : Finset α), C ⊆ S ∧ C.Nonempty ∧
          (∀ u ∈ C, ∀ v ∈ S, ERevUndir G p k u v → v ∈ C) ∧
          ((∃ (L : ℕ) (f : Fin L → α), C = Finset.univ.image f ∧ C.card = L ∧ IsERevPath G p k S L f) ∨
           (∃ (L : ℕ) (f : Fin L → α), C = Finset.univ.image f ∧ C.card = L ∧ IsERevCycle G p k S L f)) := by
        rcases exists_component_decomp G p k hk hne with ⟨L, f, hp⟩ | ⟨L, f, hc⟩
        · refine ⟨Finset.univ.image f, ?_, ?_, ?_, Or.inl ⟨L, f, rfl, ?_, hp⟩⟩
          · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hp.2.2.1 i
          · exact ⟨f ⟨0, hp.1⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          · intro u hu v hv huv
            rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
            obtain ⟨j, rfl⟩ := hp.2.2.2.2.1 i v hv huv
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · rw [Finset.card_image_of_injective _ hp.2.1, Finset.card_univ, Fintype.card_fin]
        · refine ⟨Finset.univ.image f, ?_, ?_, ?_, Or.inr ⟨L, f, rfl, ?_, hc⟩⟩
          · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hc.2.2.1 i
          · exact ⟨f ⟨0, by have := hc.1; omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          · intro u hu v hv huv
            rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
            obtain ⟨j, rfl⟩ := hc.2.2.2.2 i v hv huv
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · rw [Finset.card_image_of_injective _ hc.2.1, Finset.card_univ, Fintype.card_fin]
      obtain ⟨C, hCsub, hCne, hCclosed, hdecomp⟩ := hcomp
      set S' := S \ C
      have hdisj : Disjoint C S' := Finset.disjoint_sdiff
      have hunion : C ∪ S' = S := Finset.union_sdiff_of_subset hCsub
      have hS'_closed : ∀ u ∈ S', ∀ v ∈ S, ERevUndir G p k u v → v ∈ S' := by
        intro u hu v hv huv
        rw [Finset.mem_sdiff] at hu ⊢
        refine ⟨hv, fun hvC => hu.2 (hCclosed v hvC u hu.1 (Or.elim huv Or.inr Or.inl))⟩
      have hC_closed_union : ∀ u ∈ C, ∀ v ∈ C ∪ S', ERevUndir G p k u v → v ∈ C := by
        rw [hunion]; exact hCclosed
      rw [← hunion] at hr
      obtain ⟨μ_mid, hrC, hrS'⟩ :=
        tokenReachableIn_split_disjoint G p k hdisj hC_closed_union hr
      have hC_short : ∃ (h₁ : ℕ) (σ₁ : Fin (h₁ + 1) → Matching α),
          h₁ ≤ (if C.card ≤ 2 then 0 else C.card ^ 2 / 4) ∧
          IsKDynamics G p.rank k σ₁ ∧ σ₁ 0 = μ₁ ∧ σ₁ (Fin.last h₁) = μ_mid := by
        rcases hdecomp with ⟨L, f, hCimg, hCcard, hpath⟩ | ⟨L, f, hCimg, hCcard, hcyc⟩
        · by_cases hC2 : C.card ≤ 2
          · have heq := tokenReachableIn_small G p k hC2 hrC
            obtain ⟨σ₁, hd₁, h0₁, hl₁⟩ := exists_isKDynamics_zero hacc
            exact ⟨0, σ₁, Nat.zero_le _, hd₁, h0₁, hl₁.trans heq.symm⟩
          · rw [hCimg] at hrC
            obtain ⟨h₁, σ₁, hle₁, hd₁, h0₁, hl₁⟩ := tokenReachableIn_path_short G p k hpath hacc hrC
            exact ⟨h₁, σ₁, by rw [if_neg hC2, hCcard]; exact hle₁, hd₁, h0₁, hl₁⟩
        · have hC3 : 3 ≤ L := hcyc.1
          have hon := active_closed_onCycleMatching G p k hcyc hact
          rw [hCimg] at hrC
          obtain ⟨h₁, σ₁, hle₁, hd₁, h0₁, hl₁⟩ :=
            tokenReachableIn_cycle_short G p k hcyc hacc hon hrC
          exact ⟨h₁, σ₁, by rw [hCcard, if_neg (by omega)]; exact hle₁, hd₁, h0₁, hl₁⟩
      obtain ⟨h₁, σ₁, hle₁, hd₁, h0₁, hl₁⟩ := hC_short
      have hacc_mid : IsAcceptable G μ_mid :=
        kReachable_isAcceptable_right hacc (by rw [← h0₁, ← hl₁]; exact kReachable_of_isKDynamics hd₁)
      have hact_mid : ∀ v ∈ S', Active G p k μ_mid v ∧ μ_mid.val v ∈ S' := by
        intro v hv
        have hv_sdiff := Finset.mem_sdiff.mp hv
        have heq_v : μ_mid.val v = μ₁.val v := tokenReachableIn_eq_outside G p k hrC hv_sdiff.2
        rcases hact v hv_sdiff.1 with ⟨hact_v, hμ_S⟩
        refine ⟨?_, ?_⟩
        · rcases hact_v with hsng | hundir
          · left; rw [heq_v, hsng]
          · right; rw [heq_v]; exact hundir
        · rw [heq_v]
          rcases hact_v with hsng | hundir
          · rw [hsng]; exact hv
          · exact hS'_closed v hv (μ₁.val v) hμ_S hundir
      have hcard_sum : C.card + S'.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
      have hS'_lt : S'.card < n := by
        have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
        omega
      obtain ⟨h₂, σ₂, hle₂, hd₂, h0₂, hl₂⟩ := ih S'.card hS'_lt S' μ_mid μ₂ rfl hacc_mid hact_mid hrS'
      obtain ⟨σ, hd, h0, hl⟩ := exists_isKDynamics_append hd₁ hd₂ (by rw [hl₁, h0₂])
      have hbound : h₁ + h₂ ≤ (if n ≤ 2 then 0 else n ^ 2 / 4) := by
        rw [← hcard_sum]
        exact le_trans (Nat.add_le_add hle₁ hle₂) (bound_add_le C.card S'.card)
      exact ⟨h₁ + h₂, σ, hbound, hd, by rw [h0, h0₁], by rw [hl, hl₂]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have heq := tokenReachableIn_small G p k (by simp) hr
      obtain ⟨σ, hd, h0, hl⟩ := exists_isKDynamics_zero hacc
      exact ⟨0, σ, Nat.zero_le _, hd, h0, hl.trans heq.symm⟩

private theorem tokenStep_active_iff {μ μ' : Matching α} (hstep : TokenStep G p k μ μ') (x : α) :
    Active G p k μ' x ↔ Active G p k μ x := by
  rcases hstep with ⟨_, u, v, w, he_uv, he_vw, hmu, hmv, hmu', hmv', hmw', hoth⟩
  by_cases hxu : x = u
  · subst hxu; simp only [Active, hmu, hmu', true_or, iff_true]; right; left; exact he_uv
  by_cases hxv : x = v
  · subst hxv
    have h1 : Active G p k μ' x := Or.inr (by rw [hmv']; exact Or.inr he_uv)
    have h2 : Active G p k μ x := Or.inr (by rw [hmv]; exact Or.inl he_vw)
    exact ⟨fun _ => h2, fun _ => h1⟩
  by_cases hxw : x = w
  · subst hxw
    have hmw : μ.val x = v := by rw [← hmv, μ.2]
    have h1 : Active G p k μ' x := Or.inl hmw'
    have h2 : Active G p k μ x := Or.inr (by rw [hmw]; exact Or.inr he_vw)
    exact ⟨fun _ => h2, fun _ => h1⟩
  · simp only [Active, hoth x hxu hxv hxw]

private theorem tokenReachable_short (hk : 1 ≤ k) {μ₁ μ₂ : Matching α}
    (hacc : IsAcceptable G μ₁) (hr : TokenReachable G p k μ₁ μ₂) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ (if Fintype.card α ≤ 2 then 0 else (Fintype.card α) ^ 2 / 4) ∧
      IsKDynamics G p.rank k σ ∧ σ 0 = μ₁ ∧ σ (Fin.last h) = μ₂ := by
  classical
  set S : Finset α := Finset.univ.filter (fun v : α => Active G p k μ₁ v)
  have htr_in : ∀ {μ_a : Matching α}, TokenReachable G p k μ₁ μ_a →
      TokenReachableIn G p k S μ₁ μ_a ∧ ∀ x : α, Active G p k μ_a x ↔ Active G p k μ₁ x := by
    intro μ_a hra
    induction hra with
    | refl => exact ⟨.refl, fun _ => Iff.rfl⟩
    | @tail μ_a μ_b _ hstep ih =>
      rcases ih with ⟨hin, hact_eq⟩
      refine ⟨.tail hin ?_, fun x => (tokenStep_active_iff G p k hstep x).trans (hact_eq x)⟩
      rcases hstep with ⟨hacc_a, u, v, w, ht⟩
      have hu : Active G p k μ_a u := Or.inl ht.2.2.1
      have hv : Active G p k μ_a v := Or.inr (by rw [ht.2.2.2.1]; exact Or.inl ht.2.1)
      have hmw : μ_a.val w = v := by rw [← ht.2.2.2.1, μ_a.2]
      have hw : Active G p k μ_a w := Or.inr (by rw [hmw]; exact Or.inr ht.2.1)
      exact ⟨hacc_a, u, v, w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hact_eq u).mp hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hact_eq v).mp hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hact_eq w).mp hw⟩, ht⟩
  have hS_act : ∀ v ∈ S, Active G p k μ₁ v ∧ μ₁.val v ∈ S := by
    intro v hv
    have hav : Active G p k μ₁ v := (Finset.mem_filter.mp hv).2
    refine ⟨hav, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases hav with hsng | hundir
    · rw [hsng]; exact Or.inl hsng
    · right; rw [μ₁.2]; exact Or.elim hundir Or.inr Or.inl
  obtain ⟨h, σ, hle, hd, h0, hl⟩ :=
    tokenReachableIn_short G p k hk S.card S μ₁ μ₂ rfl hacc hS_act (htr_in hr).1
  have hcard_le : S.card ≤ Fintype.card α := Finset.card_le_univ S
  exact ⟨h, σ, le_trans hle (bound_mono hcard_le), hd, h0, hl⟩

end TokenComponents

/-- Short reachability at maximum degree `2 * k`. -/
theorem kReachable_short_of_degree_le_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) {μ₀ μ : Matching α}
    (hacc : IsAcceptable G μ₀) (h : KReachable G p.rank k μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α), h' ≤ (Fintype.card α) ^ 3 ∧
      IsKDynamics G p.rank k σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  set n := Fintype.card α
  set T := if n ≤ 2 then 0 else n ^ 2 / 4
  have hpsi_bound : psi2 G p k μ ≤ psi2 G p k μ₀ + 2 * (5 * (n / 2)) := by
    have hle := (psi2_even_and_le G p k μ).2
    omega
  obtain ⟨h', σ, hlen, hd, h0, hl⟩ :=
    phase_decompose G p k hk hdeg T (fun hacc₁ htr => tokenReachable_short G p k hk hacc₁ htr)
      (5 * (n / 2)) hacc h hpsi_bound
  exact ⟨h', σ, le_trans hlen (poly_bound_arith n), hd, h0, hl⟩

/-- Corollary: reaching a `k`-stable matching is equivalent to reaching one in at most `n^3` moves. -/
theorem exists_kStable_reachable_iff_short_of_degree_le_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) {μ₀ : Matching α} (hacc : IsAcceptable G μ₀) :
    (∃ μ, KReachable G p.rank k μ₀ μ ∧ IsKStable G p.rank k μ) ↔
      ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α), h' ≤ (Fintype.card α) ^ 3 ∧
        IsKDynamics G p.rank k σ ∧ σ 0 = μ₀ ∧ IsKStable G p.rank k (σ (Fin.last h')) := by
  constructor
  · rintro ⟨μ, hreach, hstab⟩
    obtain ⟨h', σ, hlen, hdyn, h0, hlast⟩ :=
      kReachable_short_of_degree_le_two_mul G p hk hdeg hacc hreach
    exact ⟨h', σ, hlen, hdyn, h0, hlast ▸ hstab⟩
  · rintro ⟨h', σ, _, hdyn, h0, hstab⟩
    exact ⟨σ (Fin.last h'), h0 ▸ kReachable_of_isKDynamics hdyn, hstab⟩

end Roommates.Convergence.ReachDeg2kShort
