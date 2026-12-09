import Convergence.ReachQBFLowInst
import Convergence.ReachQBFDeg

/-
Reachability to a `k`-Stable Matching from a Given Start at Maximum Degree `3k`
(One Profile, One Given Start, Incomplete Lists, Fixed `k ≥ 2`)

For every fixed integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module constructs an incomplete-list acceptability graph `qbfLowGraph Φ hk`, one strict
preference profile `qbfLowProfile Φ hk : GraphProfile (qbfLowGraph Φ hk)`, and one acceptable
start matching `qbfLowStart Φ hk` on `QBFLowV Φ k = PrivV (SplitCore (qbfNumWires Φ)) (PadV k)`
(at most `(4 * k - 3) * 728 * Φ.size` vertices; at most `3640 * Φ.size` for `k = 2`), with
every vertex of degree at most `3 * k` (`6` for `k = 2`), and proves:

  `(∃ μ', KReachable (qbfLowGraph Φ hk) (qbfLowProfile Φ hk).rank k (qbfLowStart Φ hk) μ' ∧
          IsKStable (qbfLowGraph Φ hk) (qbfLowProfile Φ hk).rank k μ') ↔ Φ.eval = true`

Relation to earlier modules in this library:
- `Convergence.ReachQBFDeg` previously gave the same equivalence at maximum degree `4 * k + 2`
  (`10` for `k = 2`).
- This file uses `Convergence.ReachQBFDeg.reach_kStable_privPad_iff` (private padding of degree
  at most `2 ≤ 3 * k`) on top of `Convergence.ReachQBFLowInst` and `Convergence.ReachQBFLowSplit`,
  which in turn use the public instance in `Convergence.ReachQBFDefs`, the soundness invariant
  `Inv` in `Convergence.ReachQBFSoundInv`, and the equivalence `reach_qbf_iff` in
  `Convergence.ReachQBFIff`.

Facts not formalized in Lean (needed for complexity conclusions):
1. Deciding truth of a quantified Boolean formula in prenex CNF (`QBF.eval Φ = true`) is
   PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the degree-`3k` instance is constructed in polynomial
   time in `Φ.size`; together with (1) and `reach_qbfLow_iff`, deciding reachability to a
   `k`-stable matching from a given start at maximum degree `3k` is PSPACE-hard.
3. Membership of this reachability problem in PSPACE follows from polynomial-space reachability
   search (Savitch 1970); membership in PSPACE is not formalized in Lean, and together with
   this unformalized upper bound and (1)–(2), the problem is PSPACE-complete at maximum
   degree `3k` (degree `6` for `k = 2`).
4. For `k = 1`, reachability to a `1`-stable matching is polynomial-time solvable
   (Irving 1985; Diamantoudi, Miyagawa and Xue 2004).

What this file does not give:
- The each-start question (`WeakConverges`, reachability from every acceptable start matching).
- Maximum degrees below `3 * k`.
- Instances with `k` given in binary (the vertex bound is linear in `k`).
- Complete preference lists.
-/

namespace Roommates.Convergence.ReachQBFLow

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.ReachQBF
open Roommates.Convergence.ReachQBFDeg

/-- Vertex set of the degree-`3k` QBF reachability instance: split core vertices (pieces and
wires) together with private padding copies per split core vertex. -/
abbrev QBFLowV (Φ : QBF) (k : ℕ) :=
  PrivV (SplitCore (qbfNumWires Φ)) (ReachQBF.PadV k)

/-- Preference lists of the degree-`3k` QBF reachability instance. -/
def qbfLowPref (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : QBFLowV Φ k → List (QBFLowV Φ k) :=
  privPref (qbfSplitSpec Φ hk).splitPref ReachQBF.padMate

/-- Acceptability graph of the degree-`3k` QBF reachability instance. -/
def qbfLowGraph (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : SimpleGraph (QBFLowV Φ k) :=
  privGraph (qbfSplitSpec Φ hk).splitPref ReachQBF.padMate
    (qbfSplitSpec Φ hk).splitPref_irrefl (qbfSplitSpec Φ hk).splitPref_symm
    padMate_involutive padMate_ne

instance qbfLowGraphDecidable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    DecidableRel (qbfLowGraph Φ hk).Adj :=
  privGraphDecidable (qbfSplitSpec Φ hk).splitPref ReachQBF.padMate
    (qbfSplitSpec Φ hk).splitPref_irrefl (qbfSplitSpec Φ hk).splitPref_symm
    padMate_involutive padMate_ne

/-- Strict preference profile on `qbfLowGraph Φ hk`. -/
def qbfLowProfile (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (qbfLowGraph Φ hk) :=
  privProfile (qbfSplitSpec Φ hk).splitPref ReachQBF.padMate
    (qbfSplitSpec Φ hk).splitPref_nodup (qbfSplitSpec Φ hk).splitPref_irrefl
    (qbfSplitSpec Φ hk).splitPref_symm padMate_involutive padMate_ne

/-- Acceptable starting matching of the degree-`3k` QBF reachability instance. -/
def qbfLowStart (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : Matching (QBFLowV Φ k) :=
  liftMatching ReachQBF.padMate padMate_involutive
    ((qbfSplitSpec Φ hk).settledMatching (qbfStart Φ k) (fun _ => 0) (fun _ => Nat.zero_le _))

private theorem qbfSplitPref_pad_head (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (p : ReachQBF.PadV k) :
    ∃ rest, (qbfSplitSpec Φ hk).splitPref (.inr p) = .inr (ReachQBF.padMate p) :: rest :=
  ⟨_, rfl⟩

private theorem qbfSplitStart_pad (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (p : ReachQBF.PadV k) :
    ((qbfSplitSpec Φ hk).settledMatching (qbfStart Φ k) (fun _ => 0) (fun _ => Nat.zero_le _)).val
      (.inr p) = .inr (ReachQBF.padMate p) :=
  rfl

/-- The start matching `qbfLowStart Φ hk` is acceptable in `qbfLowGraph Φ hk`. -/
theorem qbfLowStart_isAcceptable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (qbfLowGraph Φ hk) (qbfLowStart Φ hk) := by
  set S := qbfSplitSpec Φ hk
  set ν₀ := S.settledMatching (qbfStart Φ k) (fun _ => 0) (fun _ => Nat.zero_le _)
  have hacc₀ : IsAcceptable S.splitGraph ν₀ :=
    S.settledMatching_isAcceptable (qbfStart_isAcceptable Φ hk) (fun _ => 0) (fun _ => Nat.zero_le _)
  intro u
  rcases u with c | ⟨c, p⟩
  · change liftMatchingFun ReachQBF.padMate ν₀ (.inl c) = .inl c ∨
      (qbfLowGraph Φ hk).Adj (.inl c) (liftMatchingFun ReachQBF.padMate ν₀ (.inl c))
    dsimp only [liftMatchingFun]
    cases hν : ν₀.val (.inl c) with
    | inr p => exact Or.inl rfl
    | inl d =>
      rcases hacc₀ (.inl c) with hfix | hadj
      · rw [hν] at hfix; exact Or.inl (congrArg Sum.inl (Sum.inl.inj hfix))
      · right
        rw [hν] at hadj
        change (Sum.inl d : QBFLowV Φ k) ∈ qbfLowPref Φ hk (.inl c)
        exact List.mem_map.mpr ⟨.inl d, hadj, rfl⟩
  · right
    change (Sum.inr (c, ReachQBF.padMate p) : QBFLowV Φ k) ∈ qbfLowPref Φ hk (.inr (c, p))
    dsimp only [qbfLowPref, privPref]
    split_ifs <;> simp

private theorem privPref_nodup' {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (u : PrivV C P) :
    (privPref pref mate u).Nodup := by
  rcases u with c | ⟨c, p⟩
  · exact (hnodup (.inl c)).map fun x y h => by
      cases x <;> cases y <;> simp [privMap] at h
      · exact congrArg Sum.inl h
      · exact congrArg Sum.inr h
  · dsimp only [privPref]
    split_ifs <;> simp

/-- Maximum degree bound: every vertex of `qbfLowGraph Φ hk` has degree at most `3 * k`. -/
theorem qbfLowGraph_degree_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : QBFLowV Φ k) :
    (qbfLowGraph Φ hk).degree u ≤ 3 * k := by
  set S := qbfSplitSpec Φ hk
  have hdeg : (qbfLowGraph Φ hk).degree u = (qbfLowPref Φ hk u).length := by
    change (@SimpleGraph.degree (QBFLowV Φ k) (qbfLowGraph Φ hk) u _) = (qbfLowPref Φ hk u).length
    rw [SimpleGraph.degree]
    have hset : (qbfLowGraph Φ hk).neighborFinset u = (qbfLowPref Φ hk u).toFinset := by
      ext y
      simp [SimpleGraph.mem_neighborFinset, qbfLowGraph, privGraph, listGraph, qbfLowPref]
    rw [hset]
    exact List.toFinset_card_of_nodup (privPref_nodup' S.splitPref ReachQBF.padMate S.splitPref_nodup u)
  rw [hdeg]
  rcases u with c | ⟨c, p⟩
  · simp only [qbfLowPref, privPref, List.length_map]
    exact qbfSplitCorePref_length_le Φ hk c
  · dsimp only [qbfLowPref, privPref]
    split_ifs <;> simp <;> omega

/-- Specialization of `qbfLowGraph_degree_le` to `k = 2`: every vertex has degree at most `6`. -/
theorem qbfLowGraph_2_degree_le (Φ : QBF) (u : QBFLowV Φ 2) :
    (qbfLowGraph Φ (by omega : 2 ≤ 2)).degree u ≤ 6 :=
  qbfLowGraph_degree_le Φ (by omega) u

/-- Vertex count bound: `|QBFLowV Φ k| ≤ (4 * k - 3) * 728 * Φ.size` for every `k ≥ 1`. -/
theorem card_QBFLowV_le (Φ : QBF) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (QBFLowV Φ k) ≤ (4 * k - 3) * 728 * Φ.size := by
  have hcore : Fintype.card (SplitCore (qbfNumWires Φ)) ≤ 728 * Φ.size :=
    card_QBFSplitCore_le Φ
  have hcard : Fintype.card (QBFLowV Φ k) =
      (4 * k - 3) * Fintype.card (SplitCore (qbfNumWires Φ)) := by
    have h1 : Fintype.card (QBFLowV Φ k) =
        Fintype.card (SplitCore (qbfNumWires Φ)) +
          Fintype.card (SplitCore (qbfNumWires Φ)) * Fintype.card (ReachQBF.PadV k) := by
      simp [QBFLowV, PrivV, Fintype.card_sum, Fintype.card_prod]
    have hpad : Fintype.card (ReachQBF.PadV k) = 4 * (k - 1) := by
      simp [ReachQBF.PadV, Fintype.card_prod]
    rw [h1, hpad]
    have h4 : 1 + 4 * (k - 1) = 4 * k - 3 := by omega
    rw [← h4, Nat.add_mul, Nat.one_mul, Nat.mul_comm (4 * (k - 1))]
  rw [hcard, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hcore

/-- Degree-`3k` reachability equivalence for every `k ≥ 2`: a `k`-stable matching is reachable
from `qbfLowStart Φ hk` in `(qbfLowGraph Φ hk, (qbfLowProfile Φ hk).rank)` iff `Φ.eval = true`. -/
theorem reach_qbfLow_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (qbfLowGraph Φ hk) (qbfLowProfile Φ hk).rank k (qbfLowStart Φ hk) μ' ∧
           IsKStable (qbfLowGraph Φ hk) (qbfLowProfile Φ hk).rank k μ') ↔ Φ.eval = true := by
  have hpriv := reach_kStable_privPad_iff (qbfSplitSpec Φ hk).splitPref ReachQBF.padMate
    (qbfSplitSpec Φ hk).splitPref_nodup (qbfSplitSpec Φ hk).splitPref_irrefl
    (qbfSplitSpec Φ hk).splitPref_symm padMate_involutive padMate_ne
    (qbfSplitPref_pad_head Φ hk) (by omega : 1 ≤ k) (qbfSplitStart_pad Φ hk)
  exact hpriv.trans (reach_qbfSplit_iff Φ hk)

/-- Specialization of `reach_qbfLow_iff` to `k = 2` (maximum degree at most `6`). -/
theorem reach_qbfLow_2_iff (Φ : QBF) :
    (∃ μ', KReachable (qbfLowGraph Φ (by omega : 2 ≤ 2))
             (qbfLowProfile Φ (by omega : 2 ≤ 2)).rank 2 (qbfLowStart Φ (by omega : 2 ≤ 2)) μ' ∧
           IsKStable (qbfLowGraph Φ (by omega : 2 ≤ 2))
             (qbfLowProfile Φ (by omega : 2 ≤ 2)).rank 2 μ') ↔ Φ.eval = true :=
  reach_qbfLow_iff Φ (by omega)

/-- Existential summary for every `k ≥ 2`: there exist a finite graph `G` on at most
`(4 * k - 3) * 728 * Φ.size` vertices with maximum degree at most `3 * k` (strictly below
`4 * k + 2`), a strict preference profile `p` on `G`, and an acceptable start matching `μ₀` such
that reachability from `μ₀` to a `k`-stable matching holds if and only if `Φ.eval = true`. -/
theorem exists_deg3k_profile_start_reach_kStable_iff_qbf (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching V),
      Fintype.card V ≤ (4 * k - 3) * 728 * Φ.size ∧
      (∀ u : V, G.degree u ≤ 3 * k) ∧
      IsAcceptable G μ₀ ∧
      ((∃ μ', KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ') ↔ Φ.eval = true) :=
  ⟨QBFLowV Φ k, inferInstance, inferInstance, qbfLowGraph Φ hk, inferInstance, qbfLowProfile Φ hk,
    qbfLowStart Φ hk, card_QBFLowV_le Φ (by omega), qbfLowGraph_degree_le Φ hk,
    qbfLowStart_isAcceptable Φ hk, reach_qbfLow_iff Φ hk⟩

/-- Existential degree-6 summary for `k = 2`: there exist a finite graph `G` on at most
`3640 * Φ.size` vertices with maximum degree at most `6`, a strict preference profile `p` on `G`,
and an acceptable start matching `μ₀` such that reachability from `μ₀` to a `2`-stable matching
holds if and only if `Φ.eval = true`. -/
theorem exists_deg6_profile_start_reach_2Stable_iff_qbf (Φ : QBF) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching V),
      Fintype.card V ≤ 3640 * Φ.size ∧
      (∀ u : V, G.degree u ≤ 6) ∧
      IsAcceptable G μ₀ ∧
      ((∃ μ', KReachable G p.rank 2 μ₀ μ' ∧ IsKStable G p.rank 2 μ') ↔ Φ.eval = true) :=
  exists_deg3k_profile_start_reach_kStable_iff_qbf Φ (k := 2) (by omega)

end Roommates.Convergence.ReachQBFLow
