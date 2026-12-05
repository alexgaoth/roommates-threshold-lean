import Convergence.ReachQBFSoundAct

/-
Reachability to a `k`-Stable Matching from a Given Start (PSPACE-Hardness for Fixed `k ≥ 2`):
Soundness Direction (`inv_step`, `reach_qbf_sound'`)

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module proves `inv_step` and `reach_qbf_sound'`: if a `k`-stable matching is reachable
from `qbfStart Φ k` in `(qbfGraph Φ hk, (qbfProfile Φ hk).rank)`, then `Φ.eval = true`.
Joined with `reach_qbf_complete` in `Convergence.ReachQBFIff`.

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

private theorem invAt_step_aux {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)} {div : Option (PortId Φ)}
    {τ w : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hacc : IsAcceptable (qbfGraph Φ hk) μ)
    (hinv : InvAt Φ k a br div τ μ)
    (hbp : IsKBlockingPair (qbfGraph Φ hk) (qbfRank Φ hk) k μ τ w) :
    Inv Φ k (blockingMove μ ((qbfGraph Φ hk).ne_of_adj hbp.1) hbp.2.1) := by
  have hne : τ ≠ w := (qbfGraph Φ hk).ne_of_adj hbp.1
  have hneq : μ.val τ ≠ w := hbp.2.1
  obtain ⟨h1, h2⟩ := (isKBlockingPair_iff_swants Φ hk).mp hbp
  obtain ⟨hτ, huniq⟩ := inv_unique_single Φ hinv
  have hw_ne : μ.val w ≠ w := huniq w hne.symm
  cases div with
  | some dpid => exact invAt_div_step hk hinv hτ hne hneq h1 h2
  | none =>
    cases br with
    | none =>
      exact root_step hk hinv (fun _ h => by cases h) hacc hτ hw_ne h1 h2 hne hneq
    | some req =>
      cases hm : req.mode with
      | both =>
        exact root_step hk hinv (fun r hr => by injection hr with hr; rw [← hr, hm])
          hacc hτ hw_ne h1 h2 hne hneq
      | inOnly =>
        exact invAt_bit_step hk hinv (Or.inl hm) hacc h1 h2 hne hneq
      | cOnly =>
        exact invAt_bit_step hk hinv (Or.inr hm) hacc h1 h2 hne hneq

theorem inv_step (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (QBFV Φ k)}
    (hinv : Inv Φ k μ) (hstep : KBlockingStep (qbfGraph Φ hk) (qbfRank Φ hk) k μ μ') :
    Inv Φ k μ' := by
  rcases hinv with ⟨a, br, div, τ, hinvAt⟩
  rcases hstep with ⟨hacc, u, v, hbp, rfl⟩
  rcases inv_no_double_divorce Φ hk hacc hinvAt hbp with rfl | rfl
  · exact invAt_step_aux hk hacc hinvAt hbp
  · have hbp' := isKBlockingPair_symm hk hbp
    rw [blockingMove_symm μ ((qbfGraph Φ hk).ne_of_adj hbp.1) hbp.2.1]
    exact invAt_step_aux hk hacc hinvAt hbp'

/-- Soundness: if a `k`-stable matching is reachable from `qbfStart Φ k`, then `Φ.eval = true`. -/
theorem reach_qbf_sound' (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    (h : ∃ μ', KReachable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k (qbfStart Φ k) μ' ∧
               IsKStable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k μ') :
    Φ.eval = true := by
  rcases h with ⟨μ', hreach, hstab⟩
  have hinv : Inv Φ k μ' := by
    clear hstab
    induction hreach with
    | refl => exact inv_start Φ k
    | tail _ hstep ih => exact inv_step Φ hk ih hstep
  rcases inv_stable Φ hk hinv hstab with ⟨a0, a, hms⟩
  exact modSound_compileProg_eval Φ hms

end Roommates.Convergence.ReachQBF
