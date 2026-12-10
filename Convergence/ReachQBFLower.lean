import Convergence.ReachQBFLowerComp
import Convergence.ReachQBFLowerSound

/-
Reachability to a `k`-Stable Matching from a Given Start at Maximum Degree `2k + 1`
(PSPACE-Hardness for Fixed `k ≥ 2`, Strictly Below `3k`)

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module constructs an incomplete-list instance `(qbfLowerGraph Φ k, qbfLowerProfile Φ k)`
on `QBFLowerV Φ k = HTPrivV (LowerCoreV Φ) k` (at most `(2 * k - 1) * 350 * Φ.size` vertices;
`≤ 1050 * Φ.size` for `k = 2`) with maximum degree at most `2 * k + 1` (`5` for `k = 2`,
strictly below `3 * k` for every `k ≥ 2`) and one acceptable start matching `qbfLowerStart Φ k`,
and proves:

  `(∃ μ', KReachable (qbfLowerGraph Φ k) (qbfLowerProfile Φ k).rank k (qbfLowerStart Φ k) μ' ∧
          IsKStable (qbfLowerGraph Φ k) (qbfLowerProfile Φ k).rank k μ') ↔ Φ.eval = true`

The result combines:
1. `Convergence.ReachQBFLowerHT`: the head/tail-pad `(2k + 1)`-degree framework (`HTGraph`),
   reducing `k`-stable reachability in private-padded graphs of maximum degree `≤ 2k + 1`
   to `k`-independent single-token `HTReachable` / `HTStable` core reachability
   (`ht_reach_kStable_priv_iff`, `htPrivGraph_degree_le`, `card_htPrivV`).
2. `Convergence.ReachQBFLowerDefs`: the `(in ≤ 2, out ≤ 2)` oriented
   core circuit `lowerHT Φ` and start matching `lowerStart Φ` implementing `QBF` evaluation
   via `2`-phase reversible `Call` gadgets, even-cycle `Bit` registers with `Raw4` read/toggle
   ports, and a `Forall` controller, with `card_lowerCoreV_le : |LowerCoreV Φ| ≤ 350 * Φ.size`.
3. `Convergence.ReachQBFLowerComp`: completeness (`lower_completeness`), constructing an
   `HTReachable` execution from `lowerStart Φ` to an `HTStable` matching whenever `Φ.eval = true`.
4. `Convergence.ReachQBFLowerSound` (with `ReachQBFLowerCallAuto`, `ReachQBFLowerSoundCall`,
   and `ReachQBFLowerSoundBit`): soundness (`lower_soundness`), showing via an exact 162-state
   `Call` automaton and global bit/module invariant that any `HTStable` matching reachable from
   `lowerStart Φ` witnesses `Φ.eval = true`.

Facts not formalized in Lean:
1. Deciding truth of a quantified Boolean formula in prenex CNF (`QBF.eval Φ = true`) is
   PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the degree-`(2k + 1)` instance is constructed in
   polynomial time in the size of `Φ`.
3. Membership of reachability to a `k`-stable matching in PSPACE follows from polynomial-space
   reachability search (Savitch 1970); together with this reduction, the problem is PSPACE-complete
   at maximum degree `2k + 1` (degree `5` for `k = 2`).
4. For `k = 1`, reachability to a `1`-stable matching is polynomial-time solvable
   (Irving 1985; Diamantoudi, Miyagawa and Xue 2004).

Scope and limits:
- One given start matching `qbfLowerStart Φ k`; this does not address the each-start question
  (`WeakConverges`, reachability from every acceptable start).
- Maximum degree bound `2 * k + 1` (`5` at `k = 2`), strictly below `3 * k` for every `k ≥ 2`;
  degree bounds below `2 * k + 1` are not established here.
- Applies to each fixed (or unary) `k ≥ 2`; `k` given in binary is not covered.
-/

namespace Roommates.Convergence.ReachQBFLower

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.ReachQBF

/-- Vertex set of the degree-`(2k + 1)` QBF reachability instance: core vertices
`LowerCoreV Φ` together with private head/tail padding copies per core vertex. -/
abbrev QBFLowerV (Φ : QBF) (k : ℕ) :=
  HTPrivV (LowerCoreV Φ) k

instance qbfLowerVDecEq (Φ : QBF) (k : ℕ) : DecidableEq (QBFLowerV Φ k) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance)

/-- Acceptability graph of the degree-`(2k + 1)` QBF reachability instance. -/
noncomputable def qbfLowerGraph (Φ : QBF) (k : ℕ) : SimpleGraph (QBFLowerV Φ k) :=
  htPrivGraph (lowerHT Φ) k

noncomputable instance qbfLowerGraphDecidable (Φ : QBF) (k : ℕ) :
    DecidableRel (qbfLowerGraph Φ k).Adj :=
  htPrivGraphDecidable (lowerHT Φ) k

/-- Strict preference profile on `qbfLowerGraph Φ k`. -/
noncomputable def qbfLowerProfile (Φ : QBF) (k : ℕ) : GraphProfile (qbfLowerGraph Φ k) :=
  htPrivProfile (lowerHT Φ) k

/-- Acceptable starting matching of the degree-`(2k + 1)` QBF reachability instance. -/
def qbfLowerStart (Φ : QBF) (k : ℕ) : Matching (QBFLowerV Φ k) :=
  htLiftPriv k (lowerStart Φ)

/-- The start matching `qbfLowerStart Φ k` is acceptable in `qbfLowerGraph Φ k`. -/
theorem qbfLowerStart_isAcceptable (Φ : QBF) (k : ℕ) :
    IsAcceptable (qbfLowerGraph Φ k) (qbfLowerStart Φ k) :=
  htLiftPriv_isAcceptable (lowerHT Φ) k (lowerStart_accept Φ)

/-- Maximum degree bound: every vertex of `qbfLowerGraph Φ k` has degree at most `2 * k + 1`. -/
theorem qbfLowerGraph_degree_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : QBFLowerV Φ k) :
    (qbfLowerGraph Φ k).degree u ≤ 2 * k + 1 :=
  htPrivGraph_degree_le (lowerHT Φ) hk u

/-- Strict sub-`3k` degree bound: every vertex of `qbfLowerGraph Φ k` has degree strictly
below `3 * k` for every `k ≥ 2`. -/
theorem qbfLowerGraph_degree_lt_3k (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : QBFLowerV Φ k) :
    (qbfLowerGraph Φ k).degree u < 3 * k := by
  have h := qbfLowerGraph_degree_le Φ hk u
  omega

/-- Specialization of `qbfLowerGraph_degree_le` to `k = 2`: every vertex has degree at most `5`. -/
theorem qbfLowerGraph_2_degree_le (Φ : QBF) (u : QBFLowerV Φ 2) :
    (qbfLowerGraph Φ 2).degree u ≤ 5 :=
  qbfLowerGraph_degree_le Φ (by omega) u

/-- Vertex count bound: `|QBFLowerV Φ k| ≤ (2 * k - 1) * 350 * Φ.size` for every `k ≥ 1`. -/
theorem card_QBFLowerV_le (Φ : QBF) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (QBFLowerV Φ k) ≤ (2 * k - 1) * 350 * Φ.size := by
  have hcard := card_htPrivV (C := LowerCoreV Φ) hk
  have hcore := card_lowerCoreV_le Φ
  calc Fintype.card (QBFLowerV Φ k)
      = Fintype.card (LowerCoreV Φ) * (2 * k - 1) := hcard
    _ = (2 * k - 1) * Fintype.card (LowerCoreV Φ) := Nat.mul_comm _ _
    _ ≤ (2 * k - 1) * (350 * Φ.size) := Nat.mul_le_mul_left _ hcore
    _ = (2 * k - 1) * 350 * Φ.size := (Nat.mul_assoc _ _ _).symm

/-- Degree-`(2k + 1)` reachability equivalence for every `k ≥ 2`: a `k`-stable matching is
reachable from `qbfLowerStart Φ k` in `(qbfLowerGraph Φ k, (qbfLowerProfile Φ k).rank)`
if and only if `Φ.eval = true`. -/
theorem reach_qbfLower_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (qbfLowerGraph Φ k) (qbfLowerProfile Φ k).rank k (qbfLowerStart Φ k) μ' ∧
           IsKStable (qbfLowerGraph Φ k) (qbfLowerProfile Φ k).rank k μ') ↔ Φ.eval = true :=
  (ht_reach_kStable_priv_iff (lowerHT Φ) hk (lowerStart Φ)).trans
    ⟨lower_soundness Φ, lower_completeness Φ⟩

/-- Specialization of `reach_qbfLower_iff` to `k = 2` (maximum degree at most `5`). -/
theorem reach_qbfLower_2_iff (Φ : QBF) :
    (∃ μ', KReachable (qbfLowerGraph Φ 2) (qbfLowerProfile Φ 2).rank 2 (qbfLowerStart Φ 2) μ' ∧
           IsKStable (qbfLowerGraph Φ 2) (qbfLowerProfile Φ 2).rank 2 μ') ↔ Φ.eval = true :=
  reach_qbfLower_iff Φ (by omega)

/-- Existential summary for every `k ≥ 2`: there exist a finite graph `G` on at most
`(2 * k - 1) * 350 * Φ.size` vertices with maximum degree at most `2 * k + 1` (strictly below
`3 * k`), a strict preference profile `p` on `G`, and an acceptable start matching `μ₀` such
that reachability from `μ₀` to a `k`-stable matching holds if and only if `Φ.eval = true`. -/
theorem exists_deg2k1_profile_start_reach_kStable_iff_qbf (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching V),
      Fintype.card V ≤ (2 * k - 1) * 350 * Φ.size ∧
      (∀ u : V, G.degree u ≤ 2 * k + 1) ∧
      IsAcceptable G μ₀ ∧
      ((∃ μ', KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ') ↔ Φ.eval = true) :=
  ⟨QBFLowerV Φ k, inferInstance, inferInstance, qbfLowerGraph Φ k, inferInstance,
    qbfLowerProfile Φ k, qbfLowerStart Φ k, card_QBFLowerV_le Φ (by omega),
    qbfLowerGraph_degree_le Φ hk, qbfLowerStart_isAcceptable Φ k, reach_qbfLower_iff Φ hk⟩

/-- Existential degree-5 summary for `k = 2`: there exist a finite graph `G` on at most
`1050 * Φ.size` vertices with maximum degree at most `5`, a strict preference profile `p` on `G`,
and an acceptable start matching `μ₀` such that reachability from `μ₀` to a `2`-stable matching
holds if and only if `Φ.eval = true`. -/
theorem exists_deg5_profile_start_reach_2Stable_iff_qbf (Φ : QBF) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching V),
      Fintype.card V ≤ 1050 * Φ.size ∧
      (∀ u : V, G.degree u ≤ 5) ∧
      IsAcceptable G μ₀ ∧
      ((∃ μ', KReachable G p.rank 2 μ₀ μ' ∧ IsKStable G p.rank 2 μ') ↔ Φ.eval = true) :=
  exists_deg2k1_profile_start_reach_kStable_iff_qbf Φ (k := 2) (by omega)

end Roommates.Convergence.ReachQBFLower
