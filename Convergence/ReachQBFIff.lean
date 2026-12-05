import Convergence.ReachQBFSoundEnd

/-
Reachability to a `k`-Stable Matching from a Given Start (PSPACE-Hardness for Fixed `k ≥ 2`)

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module joins `reach_qbf_complete` (from `Convergence.ReachQBF`) and `reach_qbf_sound'`
(from `Convergence.ReachQBFSoundEnd`) on the incomplete-list acceptability graph
`qbfGraph Φ hk`, strict preference profile `qbfProfile Φ hk : GraphProfile (qbfGraph Φ hk)`,
and acceptable start matching `qbfStart Φ k` over `QBFV Φ k` (with
`Fintype.card (QBFV Φ k) ≤ 104 * Φ.size + 4 * k`, proved in `card_QBFV_le`) to establish:

  `(∃ μ', KReachable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k (qbfStart Φ k) μ' ∧
          IsKStable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k μ') ↔ Φ.eval = true`

(`reach_qbf_iff`, specialized to `k = 2` in `reach_qbf_2_iff`, and summarized existentially
with the vertex bound and acceptability of the start in
`exists_profile_start_reach_kStable_iff_qbf`).

Facts not formalized in Lean:
1. Deciding truth of a quantified Boolean formula with a CNF matrix (`QBF.eval Φ = true`)
   is PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the instance `(qbfGraph Φ hk, qbfProfile Φ hk, qbfStart Φ k)`
   is built in polynomial time in the size of `Φ`.
3. Membership of reachability to a `k`-stable matching in PSPACE follows from a search using
   polynomial space (Savitch 1970); together with this upper bound (not formalized in Lean),
   the problem is PSPACE-complete.

Scope and limits:
- One fixed start matching `qbfStart Φ k`; this does not address the each-start question
  (`WeakConverges`, reachability from every acceptable start).
- Applies to each fixed (or unary) `k ≥ 2`; `k` given in binary is not covered (`card_QBFV_le`
  is linear in `k`), and no statement is made for `k = 1`, where reachability to a `1`-stable
  matching is polynomial-time solvable (Irving 1985; Gusfield and Irving 1989 §4.5.2;
  Diamantoudi, Miyagawa and Xue 2004).
- Incomplete preference lists (`qbfGraph Φ hk` is not `⊤`); complete lists are not formalized here.
- No constant bound on the maximum degree of `qbfGraph Φ hk` is proved (the `4 * (k - 1)`
  padding vertices are shared across core vertices).

Closest earlier work:
- V. Mirrokni and A. Skopalik, EC 2009 (arXiv:0902.0382): PSPACE-completeness of weak
  acyclicity (absence of non-singleton sink equilibria) for classes of succinctly represented
  games (weighted/player-specific congestion, anonymous, and many-to-one cardinal-utility
  two-sided market games under unilateral Nash dynamics).
- A. Fabrikant, C. Papadimitriou and K. Talwar, STOC 2004: complexity of pure Nash equilibria
  and dynamics in congestion games.
- M. Hoefer and L. Wagner, "Locally stable marriage with strict preferences", ICALP 2013
  (arXiv:1207.1265): NP-hardness and exponential path lengths for locally stable matching in
  a model with a visibility rule.
-/

namespace Roommates.Convergence.ReachQBF

open Roommates
open Roommates.Complexity
open Roommates.Convergence

/-- Equivalence for every `k ≥ 2`: a `k`-stable matching is reachable from `qbfStart Φ k` in
`(qbfGraph Φ hk, (qbfProfile Φ hk).rank)` if and only if `Φ.eval = true`. -/
theorem reach_qbf_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k (qbfStart Φ k) μ' ∧
           IsKStable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k μ') ↔ Φ.eval = true :=
  ⟨reach_qbf_sound' Φ hk, reach_qbf_complete Φ hk⟩

/-- Specialization of `reach_qbf_iff` to `k = 2`. -/
theorem reach_qbf_2_iff (Φ : QBF) :
    (∃ μ', KReachable (qbfGraph Φ (by omega : 2 ≤ 2)) (qbfProfile Φ (by omega : 2 ≤ 2)).rank 2
             (qbfStart Φ 2) μ' ∧
           IsKStable (qbfGraph Φ (by omega : 2 ≤ 2)) (qbfProfile Φ (by omega : 2 ≤ 2)).rank 2 μ') ↔
      Φ.eval = true :=
  reach_qbf_iff Φ (by omega)

/-- Existential summary for every `k ≥ 2`: there exist a finite graph `G` on at most
`104 * Φ.size + 4 * k` vertices, a strict preference profile `p` on `G`, and an acceptable
start matching `μ₀` such that reachability from `μ₀` to a `k`-stable matching holds if and
only if `Φ.eval = true`. -/
theorem exists_profile_start_reach_kStable_iff_qbf (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching V),
      Fintype.card V ≤ 104 * Φ.size + 4 * k ∧
      IsAcceptable G μ₀ ∧
      ((∃ μ', KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ') ↔ Φ.eval = true) :=
  ⟨QBFV Φ k, inferInstance, inferInstance, qbfGraph Φ hk, inferInstance, qbfProfile Φ hk,
    qbfStart Φ k, card_QBFV_le Φ k, qbfStart_isAcceptable Φ hk, reach_qbf_iff Φ hk⟩

end Roommates.Convergence.ReachQBF
