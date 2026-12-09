import Convergence.ShortestPathExpBipRet
import Convergence.ShortestPathExpBipFlip

/-
# Bipartite exponential shortest `k`-blocking paths at maximum degree `2k + 1`

The public bound `kReachable_short_of_degree_le_two_mul` (`Convergence.ReachDeg2kShort`) proves
that at maximum degree at most `2 * k` (`k ≥ 1`), every matching reached from an acceptable start
matching `μ₀` is reached by a `k`-dynamics of length at most `n ^ 3`. Meanwhile,
`kStable_reached_short_of_isBipartite` (`Convergence.BipartiteShort`) proves that on every finite
bipartite graph for every `k ≥ 1`, some `k`-stable matching is reached from every acceptable start
`μ₀` in at most `n ^ 2 / 2` moves. For every `m ≥ 1` and `k ≥ 2`, this file constructs on
`N = (18 * m + 6) * (4 * k - 3)` vertices one bipartite acceptability graph of maximum degree at
most `2 * k + 1`, one strict incomplete-list preference profile, one acceptable start matching `μ₀`
(`bipStart`), and one `k`-stable matching `μ` (`bipTarget`) reachable from `μ₀`, such that every
`k`-dynamics from `μ₀` to `μ` has exact length `28 * 2 ^ m - 2 * m - 26` (and hence length at
least `2 ^ m`).

## Construction

For every `m ≥ 1` and `k ≥ 2`, the vertex type `BipV m k` has `N = (18 * m + 6) * (4 * k - 3)`
vertices with explicit proper 2-coloring `bipSide`:
- `18 * m + 6` core vertices (`Core m`): `m` symmetric 18-vertex counter bits (`BitV`, 9 on side
  `A` and 9 on side `B`) plus a 6-vertex top termination gadget (`TopV`, 3 on each side), driven
  by two synchronized single-vertex tokens (one on each bipartition side), and
- `4 * (k - 1)` private pad vertices per core vertex, organized into `2 * (k - 1)` length-2 pad
  paths `c — pA(c, j, b) — pB(c, j, b)` that keep the graph bipartite, stay matched under every
  `k`-blocking sequence from `bipStart`, and enforce the `CanFire` step rules while keeping every
  vertex degree at most `2 * k + 1`.

## Main results

- `card_bipV`: `Fintype.card (BipV m k) = (18 * m + 6) * (4 * k - 3)` (`ShortestPathExpBipCore`).
- `bipGraph_bipartite` and `bipGraph_degree_le`: proper 2-coloring and degree at most `2 * k + 1`.
- `bipStart_isAcceptable`, `bipTarget_isKStable`, and `bipTarget_kReachable`.
- `length_eq_of_dynamics_to_bipTarget`: every `k`-dynamics from `bipStart m hm k` to
  `bipTarget m k` has exact length `28 * 2 ^ m - 2 * m - 26`.
- `exp_le_length_of_dynamics_to_bipTarget`: length at least `2 ^ m`.
- `exists_bipartite_deg_two_mul_add_one_exp_shortest_path` and
  `exists_bipartite_deg5_exp_shortest_path`: type-free existential statements on `Fin N`.

## Supporting modules

- `Convergence.ShortestPathExpBipCore`: bipartite graph, path-padding profile, degree bound
  `2 * k + 1`, `PadsMatched` preservation, and `CanFire` characterization of `KBlockingStep`.
- `Convergence.ShortestPathExpBipDead`: `bipTarget`, `bipTarget_isKStable`, and closed dead-end
  invariants (`IsDead`, `ClosedLock0`, `FrozenB`, local pair locks).
- `Convergence.ShortestPathExpBipCfg`: live configuration space `Cfg m`, `cfgMatch`, `bipStart`,
  and exact distance potential `cfgPhi`.
- `Convergence.ShortestPathExpBipSteps1`: `cfgPhi_lt_term` and step classification / witnesses
  for `top` and `carry` configurations.
- `Convergence.ShortestPathExpBipRet`: step classification and witness for `ret` configurations.
- `Convergence.ShortestPathExpBipFlip`: step classification and witness for `flip` configurations.

## Closest earlier work

- A. Fanelli and L. Moscardelli, "Approximately Stable Matching", ECAI 2025
  (`doi:10.3233/FAIA251234`): the source of the `k`-blocking pairs and of the dynamics of
  `Convergence.Defs`.
- M. Hoefer and L. Wagner, "Matching Dynamics with Constraints", WINE 2014 / arXiv:1409.4304
  (journal version with D. Vaz in Artificial Intelligence 262, 2018): proves NP-hardness of
  deciding reachability of a given stable matching in ordinary bipartite `k = 1` matching with
  strict preferences, and polynomial shortest-path bounds for correlated preferences.
- M. Hoefer and L. Wagner, "Locally Stable Marriage with Strict Preferences", ICALP 2013 /
  SIAM J. Discrete Math. 2017, arXiv:1207.1265 (Theorem 5): a bipartite instance in which each
  sequence of local improvement steps from the empty matching to a locally stable matching has
  exponential length, under a visibility rule (the two agents of a blocking pair must be at
  distance at most 2 in the graph of the social links and the matched pairs).
- Compare `Convergence.ShortestPathExpLow` for non-bipartite graphs at maximum degree `2 * k + 1`.

## Scope and limits

- Fixes one prescribed target matching `μ` (`bipTarget`) and gives no exponential lower bound on
  sequences from `μ₀` to an arbitrary `k`-stable matching (in complete searches for `m = 1` to `7`
  another `k`-stable matching is reached from `bipStart` after 1 move; this is computed, not a
  Lean statement, and it agrees with `Convergence.BipartiteShort`).
- Gives one strict incomplete-list profile and one acceptable start matching `μ₀`; it gives no
  bound for arbitrary start matchings (such as the empty matching) and makes no claim about
  `WeakConverges`.
- Does not cover `k = 1` (each theorem has the hypothesis `2 ≤ k`; at `k = 1` the pad index
  `Fin (k - 1)` is empty, and for `m = 1, 2, 3` the matching `bipTarget` has a 1-blocking pair:
  computed, not a Lean statement) or `m = 0`.
- Makes no statement about the computational complexity of any decision problem at maximum degree
  `2 * k + 1`.
-/

namespace Roommates.Convergence.ShortestPathExpBip

open Roommates Roommates.Convergence Roommates.Convergence.BipExp

/-- Unified step classification from any valid configuration `c : Cfg m`: every `k`-blocking step
either advances to a valid configuration with `cfgPhi c' = cfgPhi c + 1`, or enters a dead
matching from which `bipTarget m k` is not `k`-reachable. -/
theorem cfg_step {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (c : Cfg m) (hv : CfgValid c) {μ' : Matching (BipV m k)}
    (hst : KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
      (cfgMatch hm k hv) μ') :
    (∃ (c' : Cfg m) (hv' : CfgValid c'), μ' = cfgMatch hm k hv' ∧
        cfgPhi c' = cfgPhi c + 1) ∨
      IsDead m hm k μ' := by
  cases c with
  | flip s i st => exact cfg_step_flip hm hk s i st hv hst
  | carry s i pa => exact cfg_step_carry hm hk s i pa hv hst
  | ret s i pa pb => exact cfg_step_ret hm hk s i pa pb hv hst
  | top aDone bDone => exact cfg_step_top hm hk aDone bDone hst

/-- Every non-terminal valid configuration admits a canonical `k`-blocking step increasing
`cfgPhi` by `1`. -/
theorem cfg_exists_next {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (c : Cfg m) (hv : CfgValid c) (hne : c ≠ .top true true) :
    ∃ (c' : Cfg m) (hv' : CfgValid c'),
      KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
        (cfgMatch hm k hv) (cfgMatch hm k hv') ∧
      cfgPhi c' = cfgPhi c + 1 := by
  cases c with
  | flip s i st => exact cfg_exists_next_flip hm hk s i st hv
  | carry s i pa => exact cfg_exists_next_carry hm hk s i pa hv
  | ret s i pa pb => exact cfg_exists_next_ret hm hk s i pa pb hv
  | top aDone bDone => exact cfg_exists_next_top hm hk aDone bDone hne

/-- Every valid configuration reaches `bipTarget m k` by `k`-blocking steps. -/
theorem cfg_kReachable_target {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (c : Cfg m) (hv : CfgValid c) :
    KReachable (bipGraph m hm k) (bipProfile m hm k).rank k
      (cfgMatch hm k hv) (bipTarget m k) := by
  have haux : ∀ (d : ℕ) (c : Cfg m) (hv : CfgValid c),
      cfgPhi (Cfg.top (m := m) true true) - cfgPhi c = d →
      KReachable (bipGraph m hm k) (bipProfile m hm k).rank k
        (cfgMatch hm k hv) (bipTarget m k) := by
    intro d
    induction d with
    | zero =>
        intro c hv hd
        by_cases hterm : c = .top true true
        · subst hterm
          rw [cfgMatch_top_true_true]
          exact Relation.ReflTransGen.refl
        · have hlt := cfgPhi_lt_term hv hterm
          omega
    | succ d ih =>
        intro c hv hd
        have hne : c ≠ .top true true := by
          intro h; subst h; simp at hd
        have hlt := cfgPhi_lt_term hv hne
        rcases cfg_exists_next hm hk c hv hne with ⟨c', hv', hst, hphi⟩
        exact Relation.ReflTransGen.head hst (ih c' hv' (by omega))
  exact haux _ c hv rfl

/-- The initial matching `bipStart m hm k` is acceptable in `bipGraph m hm k`. -/
theorem bipStart_isAcceptable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    IsAcceptable (bipGraph m hm k) (bipStart m hm k) :=
  cfgMatch_isAcceptable hm k (initCfg_valid m hm)

/-- The `k`-stable matching `bipTarget m k` is `k`-reachable from `bipStart m hm k`. -/
theorem bipTarget_kReachable (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (bipGraph m hm k) (bipProfile m hm k).rank k
      (bipStart m hm k) (bipTarget m k) :=
  cfg_kReachable_target hm hk (initCfg m hm) (initCfg_valid m hm)

/-- Any suffix of a `k`-dynamics witnesses `KReachable` to its final matching. -/
private theorem kReachable_suffix {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ}
    {σ : Fin (h + 1) → Matching α} (hdyn : IsKDynamics G rank k σ)
    (t : ℕ) (ht : t ≤ h) :
    KReachable G rank k (σ ⟨t, by omega⟩) (σ (Fin.last h)) := by
  have haux : ∀ d : ℕ, ∀ (hd : d ≤ h),
      KReachable G rank k (σ ⟨h - d, by omega⟩) (σ (Fin.last h)) := by
    intro d
    induction d with
    | zero =>
        intro _
        have heq : (⟨h - 0, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
        rw [heq]
        exact Relation.ReflTransGen.refl
    | succ d ih =>
        intro hd
        have hstep := hdyn.2 ⟨h - (d + 1), by omega⟩
        have hsucc : (⟨h - (d + 1), by omega⟩ : Fin h).succ = ⟨h - d, by omega⟩ :=
          Fin.ext (by dsimp [Fin.succ]; omega)
        rw [hsucc] at hstep
        exact Relation.ReflTransGen.head hstep (ih (by omega))
  have hEq : h - (h - t) = t := by omega
  have hfin : (⟨h - (h - t), by omega⟩ : Fin (h + 1)) = ⟨t, by omega⟩ := Fin.ext hEq
  rw [← hfin]
  exact haux (h - t) (by omega)

/-- A valid configuration whose matching equals `bipTarget m k` must be `.top true true`. -/
private theorem eq_top_true_true_of_cfgMatch_eq_target {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {c : Cfg m} (hv : CfgValid c) (heq : cfgMatch hm k hv = bipTarget m k) :
    c = .top true true := by
  by_contra hne
  rcases cfg_exists_next hm hk c hv hne with ⟨c', hv', hst, _⟩
  rw [heq] at hst
  rcases hst with ⟨_, u, v, hb, _⟩
  exact (bipTarget_isKStable hm hk).2 u v hb

/-- Every `k`-blocking dynamics from `bipStart m hm k` to `bipTarget m k` has exact length
`28 * 2 ^ m - 2 * m - 26`. -/
theorem length_eq_of_dynamics_to_bipTarget (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (BipV m k))
    (hdyn : IsKDynamics (bipGraph m hm k) (bipProfile m hm k).rank k σ)
    (h0 : σ 0 = bipStart m hm k)
    (hlast : σ (Fin.last h) = bipTarget m k) :
    h = 28 * 2 ^ m - 2 * m - 26 := by
  have htrack : ∀ (t : ℕ) (ht : t ≤ h),
      ∃ (c : Cfg m) (hv : CfgValid c),
        σ ⟨t, by omega⟩ = cfgMatch hm k hv ∧ cfgPhi c = t := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨initCfg m hm, initCfg_valid m hm, h0, cfgPhi_init m hm⟩
    | succ t ih =>
        intro ht
        rcases ih (by omega) with ⟨c, hv, hσt, hphi⟩
        have hstep : KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
            (cfgMatch hm k hv) (σ ⟨t + 1, by omega⟩) := by
          have hs := hdyn.2 ⟨t, by omega⟩
          have hcast : (⟨t, by omega⟩ : Fin h).castSucc = ⟨t, by omega⟩ := rfl
          have hsucc : (⟨t, by omega⟩ : Fin h).succ = ⟨t + 1, by omega⟩ := rfl
          rw [hcast, hsucc, hσt] at hs
          exact hs
        rcases cfg_step hm hk c hv hstep with ⟨c', hv', hσ', hphi'⟩ | hdead
        · exact ⟨c', hv', hσ', by omega⟩
        · exfalso
          have hreach := kReachable_suffix hdyn (t + 1) ht
          rw [hlast] at hreach
          exact hdead hreach
  rcases htrack h le_rfl with ⟨c, hv, hσh, hphi⟩
  have hlast' : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext rfl
  rw [hlast', hlast] at hσh
  have hterm := eq_top_true_true_of_cfgMatch_eq_target hm hk hv hσh.symm
  subst hterm
  rw [cfgPhi_term m] at hphi
  exact hphi.symm

/-- Every `k`-blocking dynamics from `bipStart m hm k` to `bipTarget m k` has length at least
`2 ^ m`. -/
theorem exp_le_length_of_dynamics_to_bipTarget (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (BipV m k))
    (hdyn : IsKDynamics (bipGraph m hm k) (bipProfile m hm k).rank k σ)
    (h0 : σ 0 = bipStart m hm k)
    (hlast : σ (Fin.last h) = bipTarget m k) :
    2 ^ m ≤ h := by
  have heq := length_eq_of_dynamics_to_bipTarget m hm hk h σ hdyn h0 hlast
  have hle := exp_le_cfgPhi_term m hm
  rw [cfgPhi_term m] at hle
  omega

private def mapMatching {α β : Type*} (e : α ≃ β) (μ : Matching α) : Matching β :=
  ⟨(e.symm.trans μ.val).trans e, fun y => by
    change e (μ.val (e.symm (e (μ.val (e.symm y))))) = y
    rw [Equiv.symm_apply_apply, μ.2, Equiv.apply_symm_apply]⟩

@[simp] private theorem mapMatching_apply {α β : Type*} (e : α ≃ β) (μ : Matching α) (y : β) :
    (mapMatching e μ).val y = e (μ.val (e.symm y)) := rfl

private theorem mapMatching_symm_apply {α β : Type*} (e : α ≃ β) (μ : Matching α) :
    mapMatching e.symm (mapMatching e μ) = μ := by
  apply Subtype.ext; ext x; simp

/-- Main type-free theorem: for every `k ≥ 2` and `m ≥ 1`, on `N = (18 * m + 6) * (4 * k - 3)`
vertices there exists a bipartite graph `G` (explicitly 2-colored by `col : Fin N → Bool`) with
maximum degree at most `2 * k + 1`, a strict preference profile `p`, an acceptable start matching
`μ₀`, and a `k`-stable matching `μ` reachable from `μ₀` such that every `k`-blocking dynamics
from `μ₀` to `μ` has length at least `2 ^ m` (no bound is claimed for sequences to
other `k`-stable matchings). -/
theorem exists_bipartite_deg_two_mul_add_one_exp_shortest_path
    (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin ((18 * m + 6) * (4 * k - 3)))) (_ : DecidableRel G.Adj)
      (col : Fin ((18 * m + 6) * (4 * k - 3)) → Bool)
      (p : GraphProfile G)
      (μ₀ μ : Matching (Fin ((18 * m + 6) * (4 * k - 3)))),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧
      (∀ v, G.degree v ≤ 2 * k + 1) ∧
      IsAcceptable G μ₀ ∧
      KReachable G p.rank k μ₀ μ ∧
      IsKStable G p.rank k μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((18 * m + 6) * (4 * k - 3)))),
        IsKDynamics G p.rank k σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 2 ^ m ≤ h) := by
  let N := (18 * m + 6) * (4 * k - 3)
  let e : BipV m k ≃ Fin N := Fintype.equivFinOfCardEq (card_bipV m k hk)
  let G0 := bipGraph m hm k
  let p0 := bipProfile m hm k
  let G : SimpleGraph (Fin N) := G0.comap e.symm
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (G0.Adj (e.symm u) (e.symm v)))
  let col : Fin N → Bool := fun v => bipSide (e.symm v)
  have hdeg : ∀ v : Fin N, G.degree v = G0.degree (e.symm v) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx
    · intro x _ y _ h; exact e.symm.injective h
    · intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      refine ⟨e b, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset]; simpa [G] using hb
  let p : GraphProfile G :=
    { rank := fun u v => p0.rank (e.symm u) (e.symm v)
      rank_pos := fun u v h => p0.rank_pos _ _ h
      rank_le := fun u v h => by rw [hdeg]; exact p0.rank_le _ _ h
      rank_inj := fun u v v' hv hv' h => e.symm.injective (p0.rank_inj _ _ _ hv hv' h)
      rank_self := fun u => by rw [hdeg]; exact p0.rank_self _ }
  have hacc_map : ∀ {ν : Matching (BipV m k)},
      IsAcceptable G0 ν → IsAcceptable G (mapMatching e ν) := fun hν y => by
    rcases hν (e.symm y) with h | h
    · left; simp [h]
    · right; simpa [G] using h
  have hacc_unmap : ∀ {ν : Matching (Fin N)},
      IsAcceptable G ν → IsAcceptable G0 (mapMatching e.symm ν) := fun hν x => by
    rcases hν (e x) with h | h
    · left; simp [h]
    · right; simpa [G] using h
  have hbp_map : ∀ {ν : Matching (BipV m k)} {a b : BipV m k},
      IsKBlockingPair G0 p0.rank k ν a b →
        IsKBlockingPair G p.rank k (mapMatching e ν) (e a) (e b) := by
    intro ν a b hb
    refine ⟨by simpa [G] using hb.1, fun h => hb.2.1 (e.injective (by simpa using h)), ?_, ?_⟩
    · simpa [p] using hb.2.2.1
    · simpa [p] using hb.2.2.2
  have hbp_unmap : ∀ {ν : Matching (Fin N)} {u v : Fin N},
      IsKBlockingPair G p.rank k ν u v →
        IsKBlockingPair G0 p0.rank k (mapMatching e.symm ν) (e.symm u) (e.symm v) := by
    intro ν u v hb
    refine ⟨hb.1, fun h => hb.2.1 (by have := congrArg e h; simpa using this), ?_, ?_⟩
    · simpa [p] using hb.2.2.1
    · simpa [p] using hb.2.2.2
  have hbm_map : ∀ (ν : Matching (BipV m k)) {a b : BipV m k} (hab : a ≠ b) (hneq : ν.val a ≠ b),
      mapMatching e (blockingMove ν hab hneq) =
        blockingMove (mapMatching e ν) (e.injective.ne hab)
          (fun h => hneq (e.injective (by simpa using h))) := by
    intro ν a b hab hneq
    apply Subtype.ext; apply Equiv.ext; intro y
    change e (blockingMoveFun ν a b (e.symm y)) =
      blockingMoveFun (mapMatching e ν) (e a) (e b) y
    unfold blockingMoveFun
    by_cases h1 : y = e a
    · subst h1; simp
    · by_cases h2 : y = e b
      · subst h2; simp [hab.symm]
      · have h1' : e.symm y ≠ a := fun h => h1 (by rw [← h]; simp)
        have h2' : e.symm y ≠ b := fun h => h2 (by rw [← h]; simp)
        simp only [h1, h2, h1', h2', ↓reduceIte, mapMatching_apply, Equiv.symm_apply_apply]
        by_cases h3 : e.symm y = ν.val a ∨ e.symm y = ν.val b
        · have h3' : y = e (ν.val a) ∨ y = e (ν.val b) :=
            h3.imp (fun h => by rw [← h]; simp) (fun h => by rw [← h]; simp)
          simp [h3, h3']
        · have h3' : ¬(y = e (ν.val a) ∨ y = e (ν.val b)) := fun h =>
            h3 (h.imp (fun he => by rw [he]; simp) (fun he => by rw [he]; simp))
          simp [h3, h3']
  have hstep_map : ∀ {ν₁ ν₂ : Matching (BipV m k)},
      KBlockingStep G0 p0.rank k ν₁ ν₂ →
        KBlockingStep G p.rank k (mapMatching e ν₁) (mapMatching e ν₂) := by
    rintro ν₁ ν₂ ⟨hacc, a, b, hb, rfl⟩
    refine ⟨hacc_map hacc, e a, e b, hbp_map hb, ?_⟩
    exact hbm_map ν₁ (G0.ne_of_adj hb.1) hb.2.1
  have hstep_unmap : ∀ {ν₁ ν₂ : Matching (Fin N)},
      KBlockingStep G p.rank k ν₁ ν₂ →
        KBlockingStep G0 p0.rank k (mapMatching e.symm ν₁) (mapMatching e.symm ν₂) := by
    rintro ν₁ ν₂ ⟨hacc, u, v, hb, rfl⟩
    refine ⟨hacc_unmap hacc, e.symm u, e.symm v, hbp_unmap hb, ?_⟩
    apply Subtype.ext; ext x
    change e.symm (blockingMoveFun ν₁ u v (e x)) =
      blockingMoveFun (mapMatching e.symm ν₁) (e.symm u) (e.symm v) x
    unfold blockingMoveFun
    by_cases h1 : e x = u
    · have h1' : x = e.symm u := by rw [← h1]; simp
      rw [if_pos h1, if_pos h1']
    · have h1' : x ≠ e.symm u := fun h => h1 (by rw [h]; simp)
      by_cases h2 : e x = v
      · have h2' : x = e.symm v := by rw [← h2]; simp
        rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
      · have h2' : x ≠ e.symm v := fun h => h2 (by rw [h]; simp)
        simp only [h1, h2, h1', h2', ↓reduceIte, mapMatching_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply]
        by_cases h3 : e x = ν₁.val u ∨ e x = ν₁.val v
        · have h3' : x = e.symm (ν₁.val u) ∨ x = e.symm (ν₁.val v) :=
            h3.imp (fun h => by rw [← h]; simp) (fun h => by rw [← h]; simp)
          simp [h3, h3']
        · have h3' : ¬(x = e.symm (ν₁.val u) ∨ x = e.symm (ν₁.val v)) := fun h =>
            h3 (h.imp (fun he => by rw [he]; simp) (fun he => by rw [he]; simp))
          simp [h3, h3']
  refine ⟨G, inferInstance, col, p, mapMatching e (bipStart m hm k), mapMatching e (bipTarget m k),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hadj; exact bipGraph_bipartite hm k _ _ hadj
  · intro v; rw [hdeg]; exact bipGraph_degree_le hm hk (e.symm v)
  · exact hacc_map (bipStart_isAcceptable m hm k)
  · exact (bipTarget_kReachable m hm hk).lift (mapMatching e) (fun _ _ h => hstep_map h)
  · refine ⟨hacc_map (bipTarget_isAcceptable hm k), fun u v hb => ?_⟩
    have hb0 := hbp_unmap hb
    rw [mapMatching_symm_apply] at hb0
    exact (bipTarget_isKStable hm hk).2 _ _ hb0
  · intro h σ hdyn h0 hlast
    let σ0 : Fin (h + 1) → Matching (BipV m k) := fun t => mapMatching e.symm (σ t)
    have hdyn0 : IsKDynamics G0 p0.rank k σ0 :=
      ⟨hacc_unmap hdyn.1, fun t => hstep_unmap (hdyn.2 t)⟩
    have h0' : σ0 0 = bipStart m hm k := by
      dsimp only [σ0]; rw [h0, mapMatching_symm_apply]
    have hlast' : σ0 (Fin.last h) = bipTarget m k := by
      dsimp only [σ0]; rw [hlast, mapMatching_symm_apply]
    exact exp_le_length_of_dynamics_to_bipTarget m hm hk h σ0 hdyn0 h0' hlast'

/-- Specialization at `k = 2`: bipartite graph of maximum degree at most `5` on
`(18 * m + 6) * 5` vertices. -/
theorem exists_bipartite_deg5_exp_shortest_path (m : ℕ) (hm : 1 ≤ m) :
    ∃ (G : SimpleGraph (Fin ((18 * m + 6) * 5))) (_ : DecidableRel G.Adj)
      (col : Fin ((18 * m + 6) * 5) → Bool)
      (p : GraphProfile G)
      (μ₀ μ : Matching (Fin ((18 * m + 6) * 5))),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧
      (∀ v, G.degree v ≤ 5) ∧
      IsAcceptable G μ₀ ∧
      KReachable G p.rank 2 μ₀ μ ∧
      IsKStable G p.rank 2 μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((18 * m + 6) * 5))),
        IsKDynamics G p.rank 2 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 2 ^ m ≤ h) :=
  exists_bipartite_deg_two_mul_add_one_exp_shortest_path m 2 hm (by decide)

end Roommates.Convergence.ShortestPathExpBip
