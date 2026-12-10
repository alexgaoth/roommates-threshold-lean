import Convergence.ReachTargetBipComp
import Convergence.ReachTargetBipSound

/-!
# Target Reachability to a Given `k`-Stable Matching in Bipartite Graphs of Degree `≤ 2k + 1`
(PSPACE-Hardness for Fixed `k ≥ 2`)

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module constructs a bipartite incomplete-list instance
`(bipQBFGraph Φ k, bipQBFProfile Φ k)` on `BipQBFV Φ k = BipLiftV (QCore Φ) k` with:
- an explicit 2-coloring `bipQBFColor Φ k : BipQBFV Φ k → Bool` (`bipQBFGraph_bipartite`),
- at most `(4 * k - 3) * (42 * Φ.size)` vertices (`≤ 210 * Φ.size` for `k = 2`),
- maximum degree at most `2 * k + 1` (`≤ 5` for `k = 2`, strictly below `3 * k` for every `k ≥ 2`),
- an acceptable start matching `bipQBFStart Φ k`, and
- an acceptable target matching `bipQBFTarget Φ k` that is unconditionally `k`-stable
  (`IsKStable (bipQBFGraph Φ k) (bipQBFProfile Φ k).rank k (bipQBFTarget Φ k)` for every `Φ`),

and proves:

  `KReachable (bipQBFGraph Φ k) (bipQBFProfile Φ k).rank k (bipQBFStart Φ k) (bipQBFTarget Φ k)
    ↔ Φ.eval = true`

The proof combines:
1. `Convergence.ReachTargetBipCore`: the bipartite 2-edge pad-chain lifting framework (`BipCore`,
   `BipLiftV`, `liftGraph`, `liftProfile`), eliminating `k ≥ 2` via `kReachable_mkCoreMatching_iff`
   and `isKStable_mkCoreMatching_iff` while preserving bipartiteness and degree `≤ 2k + 1`.
2. `Convergence.ReachTargetBipDefs`: the bipartite QBF core `qBipCore Φ` on `QCore Φ`
   (`|QCore Φ| ≤ 42 * Φ.size`), using 2-token `Bit` registers with spliced read-slot chains,
   a self-resetting `bar` barrier bit, and a 6-vertex `TopV` finish gadget, together with
   `startCore Φ` and the unconditionally stable `targetCore Φ`.
3. `Convergence.ReachTargetBipBit` & `Convergence.ReachTargetBipComp`: completeness
   (`core_complete : Φ.eval = true → QReach Φ (startCore Φ) (targetCore Φ)`).
4. `Convergence.ReachTargetBipFrozen`, `Convergence.ReachTargetBipFlip`, &
   `Convergence.ReachTargetBipSound`: soundness
   (`core_sound : QReach Φ (startCore Φ) (targetCore Φ) → Φ.eval = true`), via the closed global
   invariant `SoundInv` combining active trails (`TrailInv`), active bit flips (`FlipInv`),
   read-slot traps (`ChainTrap`), frozen-B zones (`FrozenBInv`), and zero-B-single states (`NoSingleB`).

Facts not formalized in Lean:
1. Deciding truth of a quantified Boolean formula in prenex CNF (`QBF.eval Φ = true`) is
   PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the bipartite degree-`(2k + 1)` instance and both matchings
   `(μ₀, μ)` are constructed in polynomial time in `Φ.size`.
3. Membership of `k`-blocking target reachability in PSPACE follows from polynomial-space
   reachability search (Savitch 1970); together with this reduction, bipartite target reachability
   to a given `k`-stable matching is PSPACE-complete at maximum degree `2k + 1` (`5` for `k = 2`).
4. For `k = 1` on bipartite graphs with incomplete strict preferences, deciding target
   reachability from an arbitrary start matching to a given `1`-stable matching is NP-hard
   (Hoefer and Wagner, WINE 2014, arXiv:1409.4304, Theorem 2.3(5); Hoefer, Vaz, and Wagner,
   Artificial Intelligence 262, 2018, Theorem 3(6)). Polynomial-length paths are known for
   correlated preferences, and for submatchings or fragment-free bipartite instances
   (`Convergence.BipartiteK1Target`), whereas reaching some `1`-stable matching from any
   acceptable start takes at most `n ^ 2 / 2` moves (Ackermann et al. 2011;
   `Convergence.BipartiteShort`).

Scope and limits:
- Covers target reachability to a given `k`-stable matching `μ` from a given acceptable start
  `μ₀` (`KReachable G p.rank k μ₀ μ`), not existential reachability to some `k`-stable matching:
  on any bipartite graph (`k ≥ 1`), some `k`-stable matching is reached within `n ^ 2 / 2` moves
  (`Convergence.BipartiteShort`), and in each tested case (112 formulas, `k = 2, 3, 4`) the start
  `bipQBFStart Φ k` reaches another `k`-stable matching in 1 move, by the pair of its two single
  vertices (computed, not a Lean statement).
- Relation to sibling modules: `Convergence.ReachQBFLower` proves QBF-equivalence for reaching
  some `k`-stable matching on non-bipartite graphs of degree at most `2 * k + 1`;
  `Convergence.ShortestPathExpBip` proves an exponential shortest path to a given `k`-stable
  target on bipartite graphs of degree at most `2 * k + 1`, with a lift of the same kind (private
  chains of two padding vertices); `Convergence.ReachDeg2kShort` proves every reached matching at
  maximum degree at most `2 * k` (`k ≥ 1`) is reached in at most `n ^ 3` moves.
- Applies to each fixed (or unary) `k ≥ 2`; `k` encoded in binary is not covered. The condition
  `2 ≤ k` is a hypothesis of each theorem: at `k = 1` there are no padding vertices, and for the
  14 tested formulas `bipQBFTarget Φ 1` has a `1`-blocking pair, the two vertices `goA` and `goB`
  of the top gadget (computed, not a Lean statement).
-/

namespace Roommates.Convergence.ReachTargetBip

open Roommates
open Roommates.Convergence
open Roommates.Convergence.ReachQBF

/-- Vertex set of the bipartite degree-`(2k + 1)` QBF target-reachability instance. -/
abbrev BipQBFV (Φ : QBF) (k : ℕ) :=
  BipLiftV (QCore Φ) k

/-- Acceptability graph of the bipartite degree-`(2k + 1)` QBF target-reachability instance. -/
def bipQBFGraph (Φ : QBF) (k : ℕ) : SimpleGraph (BipQBFV Φ k) :=
  liftGraph (qBipCore Φ) k

instance bipQBFGraphDecidable (Φ : QBF) (k : ℕ) :
    DecidableRel (bipQBFGraph Φ k).Adj :=
  liftGraph_decidableRel (qBipCore Φ) k

/-- Explicit 2-coloring witnessing bipartiteness of `bipQBFGraph Φ k`. -/
def bipQBFColor (Φ : QBF) (k : ℕ) : BipQBFV Φ k → Bool :=
  liftSide (qBipCore Φ)

/-- Strict preference profile on `bipQBFGraph Φ k`. -/
def bipQBFProfile (Φ : QBF) (k : ℕ) : GraphProfile (bipQBFGraph Φ k) :=
  liftProfile (qBipCore Φ) k

/-- Acceptable start matching of the bipartite degree-`(2k + 1)` QBF instance. -/
def bipQBFStart (Φ : QBF) (k : ℕ) : Matching (BipQBFV Φ k) :=
  mkCoreMatching (k := k) (startCore Φ) (startCore_involutive Φ)

/-- Given unconditionally `k`-stable target matching of the bipartite QBF instance. -/
def bipQBFTarget (Φ : QBF) (k : ℕ) : Matching (BipQBFV Φ k) :=
  mkCoreMatching (k := k) (targetCore Φ) (targetCore_involutive Φ)

/-- Bipartiteness: every edge of `bipQBFGraph Φ k` connects vertices of opposite color. -/
theorem bipQBFGraph_bipartite (Φ : QBF) (k : ℕ) (u v : BipQBFV Φ k)
    (h : (bipQBFGraph Φ k).Adj u v) :
    bipQBFColor Φ k u ≠ bipQBFColor Φ k v :=
  liftGraph_bipartite (qBipCore Φ) k u v h

/-- Maximum degree bound: every vertex of `bipQBFGraph Φ k` has degree at most `2 * k + 1`. -/
theorem bipQBFGraph_degree_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : BipQBFV Φ k) :
    (bipQBFGraph Φ k).degree u ≤ 2 * k + 1 :=
  liftGraph_degree_le (qBipCore Φ) hk u

/-- Strict sub-`3k` degree bound for every `k ≥ 2`. -/
theorem bipQBFGraph_degree_lt_3k (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : BipQBFV Φ k) :
    (bipQBFGraph Φ k).degree u < 3 * k := by
  have h := bipQBFGraph_degree_le Φ hk u
  omega

/-- Specialization of `bipQBFGraph_degree_le` to `k = 2`: every vertex has degree at most `5`. -/
theorem bipQBFGraph_2_degree_le (Φ : QBF) (u : BipQBFV Φ 2) :
    (bipQBFGraph Φ 2).degree u ≤ 5 :=
  bipQBFGraph_degree_le Φ (by omega) u

/-- Vertex count bound: `|BipQBFV Φ k| ≤ (4 * k - 3) * (42 * Φ.size)` for every `k ≥ 2`. -/
theorem card_BipQBFV_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (BipQBFV Φ k) ≤ (4 * k - 3) * (42 * Φ.size) := by
  rw [card_bipLiftV (QCore Φ) k hk, Nat.mul_comm]
  exact Nat.mul_le_mul_left (4 * k - 3) (card_QCore_le Φ)

/-- Specialization of `card_BipQBFV_le` to `k = 2`: at most `210 * Φ.size` vertices. -/
theorem card_BipQBFV_2_le (Φ : QBF) :
    Fintype.card (BipQBFV Φ 2) ≤ 210 * Φ.size := by
  have h := card_BipQBFV_le Φ (k := 2) (by omega)
  omega

/-- The start matching `bipQBFStart Φ k` is acceptable in `bipQBFGraph Φ k`. -/
theorem bipQBFStart_isAcceptable (Φ : QBF) (k : ℕ) :
    IsAcceptable (bipQBFGraph Φ k) (bipQBFStart Φ k) :=
  mkCoreMatching_isAcceptable (qBipCore Φ) k (startCore_involutive Φ) (startCore_acceptable Φ)

/-- The target matching `bipQBFTarget Φ k` is acceptable in `bipQBFGraph Φ k`. -/
theorem bipQBFTarget_isAcceptable (Φ : QBF) (k : ℕ) :
    IsAcceptable (bipQBFGraph Φ k) (bipQBFTarget Φ k) :=
  mkCoreMatching_isAcceptable (qBipCore Φ) k (targetCore_involutive Φ) (targetCore_acceptable Φ)

/-- The given target matching `bipQBFTarget Φ k` is `k`-stable for EVERY `Φ : QBF` and `k ≥ 2`. -/
theorem bipQBFTarget_isKStable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (bipQBFGraph Φ k) (bipQBFProfile Φ k).rank k (bipQBFTarget Φ k) :=
  (isKStable_mkCoreMatching_iff (qBipCore Φ) hk
    (targetCore_involutive Φ) (targetCore_acceptable Φ)).mpr (targetCore_stable Φ)

/-- Main target-reachability equivalence for every `k ≥ 2`: the given `k`-stable matching
`bipQBFTarget Φ k` is reachable from `bipQBFStart Φ k` via `k`-blocking pairs in the bipartite
degree-`(2k + 1)` instance if and only if `Φ.eval = true`. -/
theorem reach_target_bip_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (bipQBFGraph Φ k) (bipQBFProfile Φ k).rank k
      (bipQBFStart Φ k) (bipQBFTarget Φ k) ↔ Φ.eval = true := by
  exact (kReachable_mkCoreMatching_iff (qBipCore Φ) hk
    (startCore_involutive Φ) (targetCore_involutive Φ) (startCore_acceptable Φ)).trans
    ⟨core_sound Φ, core_complete Φ⟩

/-- Specialization of `reach_target_bip_iff` to `k = 2` (bipartite, maximum degree `≤ 5`). -/
theorem reach_target_bip_2_iff (Φ : QBF) :
    KReachable (bipQBFGraph Φ 2) (bipQBFProfile Φ 2).rank 2
      (bipQBFStart Φ 2) (bipQBFTarget Φ 2) ↔ Φ.eval = true :=
  reach_target_bip_iff Φ (by omega)

/-- Existential summary for every `k ≥ 2`: for every `Φ : QBF`, there exist a finite bipartite
graph `G` with explicit 2-coloring `col`, at most `(4 * k - 3) * (42 * Φ.size)` vertices, and
maximum degree at most `2 * k + 1`, a strict preference profile `p` on `G`, an acceptable start
matching `μ₀`, and an acceptable `k`-stable target matching `μ` such that `μ` is reachable from
`μ₀` via `k`-blocking pairs if and only if `Φ.eval = true`. -/
theorem exists_bipartite_deg2k1_reach_target_kStable_iff_qbf (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V ≤ (4 * k - 3) * (42 * Φ.size) ∧
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      (∀ u : V, G.degree u ≤ 2 * k + 1) ∧
      IsAcceptable G μ₀ ∧
      IsAcceptable G μ ∧
      IsKStable G p.rank k μ ∧
      (KReachable G p.rank k μ₀ μ ↔ Φ.eval = true) :=
  ⟨BipQBFV Φ k, inferInstance, inferInstance, bipQBFGraph Φ k, inferInstance,
    bipQBFColor Φ k, bipQBFProfile Φ k, bipQBFStart Φ k, bipQBFTarget Φ k,
    card_BipQBFV_le Φ hk, bipQBFGraph_bipartite Φ k, bipQBFGraph_degree_le Φ hk,
    bipQBFStart_isAcceptable Φ k, bipQBFTarget_isAcceptable Φ k,
    bipQBFTarget_isKStable Φ hk, reach_target_bip_iff Φ hk⟩

/-- Existential degree-5 bipartite summary for `k = 2` (at most `210 * Φ.size` vertices). -/
theorem exists_bipartite_deg5_reach_target_2Stable_iff_qbf (Φ : QBF) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V ≤ 210 * Φ.size ∧
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      (∀ u : V, G.degree u ≤ 5) ∧
      IsAcceptable G μ₀ ∧
      IsAcceptable G μ ∧
      IsKStable G p.rank 2 μ ∧
      (KReachable G p.rank 2 μ₀ μ ↔ Φ.eval = true) :=
  ⟨BipQBFV Φ 2, inferInstance, inferInstance, bipQBFGraph Φ 2, inferInstance,
    bipQBFColor Φ 2, bipQBFProfile Φ 2, bipQBFStart Φ 2, bipQBFTarget Φ 2,
    card_BipQBFV_2_le Φ, bipQBFGraph_bipartite Φ 2, bipQBFGraph_2_degree_le Φ,
    bipQBFStart_isAcceptable Φ 2, bipQBFTarget_isAcceptable Φ 2,
    bipQBFTarget_isKStable Φ (by omega), reach_target_bip_2_iff Φ⟩

end Roommates.Convergence.ReachTargetBip
