import Convergence.TargetLowerMoreDef

/-!
# Linear lower bound 3 * r + 8 = (3/2) * n - 4 for target 1-stable reachability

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
  `exists_two_colored_target_lower_bound`): `3 * Fintype.card (V r) ≤ 2 * h + 10` (`3 * r + 1`
  moves on `2 * r + 4` agents for every `r ≥ 2`).
- Where this family comes from: it generalizes the 2-colored 12-agent instance needing 14 moves
  found by computation and recorded in `Convergence.TargetLower` (a `2 * r`-cycle, two 4-cycles,
  and two bridges on `2 * r + 8` vertices); it is not from a paper. No earlier lower bound above
  `n` on the least number of moves from a submatching of a `1`-stable matching to a given
  `1`-stable matching that is reached was found in a search made for this file (not in Lean).

## What is in Lean
- For every `r ≥ 2`, on the 2-colored graph `G r hr` with `n = 2 * r + 8` vertices (`V r`),
  strict preference profile `profile r hr`, `1`-stable matchings `mu1 r` and `mu r hr`, and
  acceptable unstable submatching `mu0 r hr` of `mu1 r` (from `Convergence.TargetLowerMoreDef`):
  * `lower_bound_of_dynamics`: every `1`-blocking dynamics from `mu0 r hr` to `mu r hr` has
    length `h ≥ 3 * r + 8`.
  * `lower_bound_card_of_dynamics`: the same bound written in terms of `Fintype.card (V r)` as
    `3 * Fintype.card (V r) ≤ 2 * h + 8`.
  * `target_lower_more_family` and `exists_two_colored_target_lower_more`: combined statements
    on `V r` and on `Fin (2 * r + 8)` giving exact reachability in `3 * r + 8` moves and the
    lower bound `3 * r + 8 ≤ h` (acceptability of `μ₀` follows from `IsKDynamics` at step `0`,
    and is proved separately on `V r` as `mu0_isAcceptable` in `Convergence.TargetLowerMoreDef`).

## What is not in Lean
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
  this family (universal-target / no-fragment instances).
- Complete preference lists, odd vertex counts, weak preferences (ties), higher thresholds
  `k ≥ 2`, and best-blocking-pair dynamics.

## Limits
- Uses incomplete preference lists (maximum degree 3) and fixes one start submatching `μ₀` and
  one `1`-stable target `μ` on even vertex counts `n = 2 * r + 8 ≥ 12`; no lower bound for
  complete lists, odd vertex counts, or universal-target instances is proved here.
- Leaves a gap between the lower bound `(3 / 2) * n - 4` proved here and the upper bound
  `2 * n` of `Convergence.TargetLinearCore`
  (`Roommates.Convergence.TargetLinear.kReachable_linear_of_submatching_kStable`).
-/

namespace Roommates.Convergence.TargetLowerMore

private noncomputable def stepLeft {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ) (t : Fin h) : V r :=
  (hdyn.2 t).2.choose

private noncomputable def stepRight {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ) (t : Fin h) : V r :=
  (hdyn.2 t).2.choose_spec.choose

private theorem stepPair {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ) (t : Fin h) :
    IsKBlockingPair (G r hr) (profile r hr).rank 1 (σ t.castSucc)
      (stepLeft hdyn t) (stepRight hdyn t) :=
  (hdyn.2 t).2.choose_spec.choose_spec.choose

private theorem stepEq {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ) (t : Fin h) :
    σ t.succ = blockingMove (σ t.castSucc)
      ((G r hr).ne_of_adj (stepPair hdyn t).1) (stepPair hdyn t).2.1 :=
  (hdyn.2 t).2.choose_spec.choose_spec.choose_spec

private noncomputable def stepEdge {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ) (t : Fin h) : Sym2 (V r) :=
  s(stepLeft hdyn t, stepRight hdyn t)

private theorem isAcceptable_at {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ) (t : Fin (h + 1)) :
    IsAcceptable (G r hr) (σ t) := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => exact hdyn.1
  | succ k ih => exact (hdyn.2 ⟨k, by omega⟩).isAcceptable_right

private theorem step_creates_edge {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ) (t : Fin h) {u v : V r}
    (huv : u ≠ v) (hbefore : (σ t.castSucc).val u ≠ v) (hafter : (σ t.succ).val u = v) :
    stepEdge hdyn t = s(u, v) := by
  rw [stepEq hdyn t] at hafter
  change blockingMoveFun (σ t.castSucc) (stepLeft hdyn t) (stepRight hdyn t) u = v at hafter
  unfold blockingMoveFun at hafter
  by_cases h1 : u = stepLeft hdyn t
  · subst h1; simp only [↓reduceIte] at hafter; subst hafter; rfl
  · by_cases h2 : u = stepRight hdyn t
    · subst h2; simp only [h1, ↓reduceIte] at hafter; subst hafter; exact Sym2.eq_swap
    · simp only [h1, h2, ↓reduceIte] at hafter
      split_ifs at hafter
      · exact absurd hafter huv
      · exact absurd hafter hbefore

private theorem exists_step_of_partner_change {r h : ℕ} {hr : 2 ≤ r}
    {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ t₂) (ht₂ : t₂ ≤ h) {u v : V r} (huv : u ≠ v)
    (hbefore : (σ ⟨t₁, by omega⟩).val u ≠ v) (hafter : (σ ⟨t₂, by omega⟩).val u = v) :
    ∃ t : Fin h, t₁ ≤ t.val ∧ t.val < t₂ ∧ stepEdge hdyn t = s(u, v) := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact absurd hafter hbefore
  | succ k ih =>
    have hle : t₁ ≤ k := by
      by_contra hgt
      have heq : t₁ = k + 1 := by omega
      subst heq; exact hbefore hafter
    by_cases hprev : (σ ⟨k, by omega⟩).val u = v
    · obtain ⟨t, ht1, ht2, hedge⟩ := ih hle (by omega) hbefore hprev
      exact ⟨t, ht1, by omega, hedge⟩
    · refine ⟨⟨k, by omega⟩, by simpa using hle, by simp, ?_⟩
      exact step_creates_edge hdyn ⟨k, by omega⟩ huv hprev hafter

private theorem isKBlockingPair_symm {r : ℕ} {hr : 2 ≤ r} {M : Matching (V r)} {u v : V r}
    (hb : IsKBlockingPair (G r hr) (profile r hr).rank 1 M u v) :
    IsKBlockingPair (G r hr) (profile r hr).rank 1 M v u :=
  ⟨(G r hr).symm hb.1, fun h => hb.2.1 (by
    have := congrArg M.val h; rw [M.2] at this; exact this.symm), hb.2.2.2, hb.2.2.1⟩
private theorem step_of_becomes_single {r h : ℕ} {hr : 2 ≤ r}
    {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ) (t : Fin h) {x : V r}
    (hbefore : (σ t.castSucc).val x ≠ x) (hafter : (σ t.succ).val x = x) :
    ∃ v : V r,
      IsKBlockingPair (G r hr) (profile r hr).rank 1 (σ t.castSucc) ((σ t.castSucc).val x) v ∧
      stepEdge hdyn t = s((σ t.castSucc).val x, v) := by
  have hstep := stepPair hdyn t
  have hne : stepLeft hdyn t ≠ stepRight hdyn t := (G r hr).ne_of_adj hstep.1
  rw [stepEq hdyn t] at hafter
  change blockingMoveFun (σ t.castSucc) (stepLeft hdyn t) (stepRight hdyn t) x = x at hafter
  unfold blockingMoveFun at hafter
  by_cases h1 : x = stepLeft hdyn t
  · subst h1; simp only [↓reduceIte] at hafter; exact absurd hafter.symm hne
  · by_cases h2 : x = stepRight hdyn t
    · subst h2; simp only [h1, ↓reduceIte] at hafter; exact absurd hafter hne
    · simp only [h1, h2, ↓reduceIte] at hafter
      split_ifs at hafter with hor
      · rcases hor with hmi | hmj
        · have hux : (σ t.castSucc).val x = stepLeft hdyn t := by
            rw [hmi, (σ t.castSucc).2]
          exact ⟨stepRight hdyn t, by rwa [hux], by rw [hux]; rfl⟩
        · have hux : (σ t.castSucc).val x = stepRight hdyn t := by
            rw [hmj, (σ t.castSucc).2]
          exact ⟨stepLeft hdyn t, by rw [hux]; exact isKBlockingPair_symm hstep,
            by rw [hux]; exact Sym2.eq_swap⟩
      · exact absurd hafter hbefore

private def C2Intact {r : ℕ} (M : Matching (V r)) : Prop :=
  M.val .c0 = .d0 ∧ M.val .c1 = .d1

private theorem exists_bridge2_step {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr) :
    ∃ t2 : Fin h,
      (∀ t : ℕ, (ht : t ≤ t2.val) → C2Intact (σ ⟨t, by omega⟩)) ∧
      stepEdge hdyn t2 = s(.a1, .d0) ∧
      (σ t2.castSucc).val .a1 = .a1 := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k ≤ h, ¬ C2Intact (σ ⟨k, by omega⟩) := by
    refine ⟨h, le_rfl, ?_⟩
    have hl : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
    rw [hl, hend]; intro hc; exact absurd hc.1 (by simp [muFun])
  let k0 := Nat.find hex
  have hk0_spec : ∃ hk : k0 ≤ h, ¬ C2Intact (σ ⟨k0, by omega⟩) := Nat.find_spec hex
  have hk0_le : k0 ≤ h := hk0_spec.1
  have hk0_not : ¬ C2Intact (σ ⟨k0, by omega⟩) := hk0_spec.2
  have hk0_pos : 0 < k0 := by
    by_contra hle; have hz : k0 = 0 := by omega
    apply hk0_not; have h0' : (⟨k0, by omega⟩ : Fin (h + 1)) = 0 := by ext; simp [hz]
    rw [h0', h0]; exact ⟨rfl, rfl⟩
  let t2 : Fin h := ⟨k0 - 1, by omega⟩
  have hintact : ∀ t : ℕ, (ht : t ≤ t2.val) → C2Intact (σ ⟨t, by omega⟩) := by
    intro t ht; dsimp [t2] at ht; by_contra hnot
    exact Nat.find_min hex (show t < k0 by omega) ⟨by omega, hnot⟩
  have hc2 := hintact t2.val le_rfl
  have hcast : (⟨t2.val, by omega⟩ : Fin (h + 1)) = t2.castSucc := rfl
  rw [hcast] at hc2
  have hd0 : (σ t2.castSucc).val .d0 = .c0 := by rw [← hc2.1, (σ t2.castSucc).2]
  have hd1 : (σ t2.castSucc).val .d1 = .c1 := by rw [← hc2.2, (σ t2.castSucc).2]
  have hpair := stepPair hdyn t2
  have hne_c : ∀ x y : V r, IsKBlockingPair (G r hr) (profile r hr).rank 1 (σ t2.castSucc) x y →
      x ≠ .c0 ∧ x ≠ .c1 := by
    intro x y hb; constructor <;> rintro rfl
    · have hp := (profile r hr).rank_pos .c0 y hb.1
      have hle := hb.2.2.1; rw [hc2.1] at hle
      simp [profile, GraphProfile.ofSurj, rankFun] at hp hle; omega
    · have hp := (profile r hr).rank_pos .c1 y hb.1
      have hle := hb.2.2.1; rw [hc2.2] at hle
      simp [profile, GraphProfile.ofSurj, rankFun] at hp hle; omega
  have hsym_pair := isKBlockingPair_symm hpair
  have hedge : stepEdge hdyn t2 = s(.a1, .d0) := by
    by_contra hne_e
    have hnotC2 : ∀ z : V r, (z = stepLeft hdyn t2 ∨ z = stepRight hdyn t2) →
        z ≠ .c0 ∧ z ≠ .c1 ∧ z ≠ .d0 ∧ z ≠ .d1 := by
      intro z hz
      have hother : ∃ w, IsKBlockingPair (G r hr) (profile r hr).rank 1 (σ t2.castSucc) z w ∧
          s(z, w) = stepEdge hdyn t2 := by
        rcases hz with rfl | rfl
        · exact ⟨stepRight hdyn t2, hpair, rfl⟩
        · exact ⟨stepLeft hdyn t2, hsym_pair, Sym2.eq_swap⟩
      rcases hother with ⟨w, hbw, hsw⟩
      have hzc := hne_c z w hbw
      have hwc := hne_c w z (isKBlockingPair_symm hbw)
      have hadjw := hbw.1
      refine ⟨hzc.1, hzc.2, ?_, ?_⟩
      · rintro rfl; cases w <;> simp [G, adj] at hadjw
        · exact hne_e (by rw [← hsw]; exact Sym2.eq_swap)
        · exact hwc.1 rfl
        · exact hwc.2 rfl
      · rintro rfl; cases w <;> simp [G, adj] at hadjw
        · exact hwc.1 rfl
        · exact hwc.2 rfl
    have hl := hnotC2 (stepLeft hdyn t2) (Or.inl rfl)
    have hr_v := hnotC2 (stepRight hdyn t2) (Or.inr rfl)
    have hsucc : (⟨k0, by omega⟩ : Fin (h + 1)) = t2.succ := by ext; simp [t2]; omega
    apply hk0_not; rw [hsucc, stepEq hdyn t2]
    constructor
    · change blockingMoveFun (σ t2.castSucc) (stepLeft hdyn t2) (stepRight hdyn t2) .c0 = .d0
      unfold blockingMoveFun
      have h1 : (V.c0 : V r) ≠ stepLeft hdyn t2 := hl.1.symm
      have h2 : (V.c0 : V r) ≠ stepRight hdyn t2 := hr_v.1.symm
      have h3 : (V.c0 : V r) ≠ (σ t2.castSucc).val (stepLeft hdyn t2) := fun h =>
        hl.2.2.1 (by rw [← (σ t2.castSucc).2 (stepLeft hdyn t2), ← h, hc2.1])
      have h4 : (V.c0 : V r) ≠ (σ t2.castSucc).val (stepRight hdyn t2) := fun h =>
        hr_v.2.2.1 (by rw [← (σ t2.castSucc).2 (stepRight hdyn t2), ← h, hc2.1])
      simp [h1, h2, h3, h4, hc2.1]
    · change blockingMoveFun (σ t2.castSucc) (stepLeft hdyn t2) (stepRight hdyn t2) .c1 = .d1
      unfold blockingMoveFun
      have h1 : (V.c1 : V r) ≠ stepLeft hdyn t2 := hl.2.1.symm
      have h2 : (V.c1 : V r) ≠ stepRight hdyn t2 := hr_v.2.1.symm
      have h3 : (V.c1 : V r) ≠ (σ t2.castSucc).val (stepLeft hdyn t2) := fun h =>
        hl.2.2.2 (by rw [← (σ t2.castSucc).2 (stepLeft hdyn t2), ← h, hc2.2])
      have h4 : (V.c1 : V r) ≠ (σ t2.castSucc).val (stepRight hdyn t2) := fun h =>
        hr_v.2.2.2 (by rw [← (σ t2.castSucc).2 (stepRight hdyn t2), ← h, hc2.2])
      simp [h1, h2, h3, h4, hc2.2]
  have ha1_rank : (profile r hr).rank .a1 .d0 + 1 ≤
      (profile r hr).rank .a1 ((σ t2.castSucc).val .a1) := by
    have hcases := Sym2.eq_iff.mp hedge
    rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have := hpair.2.2.1; rwa [hL, hR] at this
    · have := hpair.2.2.2; rwa [hL, hR] at this
  have ha1_acc := isAcceptable_at hdyn t2.castSucc .a1
  have ha1_sing : (σ t2.castSucc).val .a1 = .a1 := by
    rcases ha1_acc with hs | hadj
    · exact hs
    · generalize hp : (σ t2.castSucc).val .a1 = p at hadj ha1_rank
      cases p <;> simp [G, adj, profile, GraphProfile.ofSurj, rankFun] at hadj ha1_rank
  exact ⟨t2, hintact, hedge, ha1_sing⟩
private theorem first_a1_single_step {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr)
    {t2 : Fin h}
    (hc2_all : ∀ t : ℕ, (ht : t ≤ t2.val) → C2Intact (σ ⟨t, by omega⟩))
    (ha1_t2 : (σ t2.castSucc).val .a1 = .a1) :
    ∃ (T_a1 : ℕ) (hT : T_a1 ≤ t2.val) (s_a1 p_a1 q_a1 : Fin h),
      0 < T_a1 ∧
      s_a1.val + 1 = T_a1 ∧
      (∀ t : ℕ, (ht : t < T_a1) → (σ ⟨t, by omega⟩).val .a1 ≠ .a1) ∧
      stepEdge hdyn s_a1 = s(.a0, .b0) ∧
      (σ s_a1.castSucc).val .a0 = .a0 ∧
      p_a1.val < s_a1.val ∧ s_a1.val < q_a1.val ∧
      stepEdge hdyn p_a1 = s(.a1, .b0) ∧
      stepEdge hdyn q_a1 = s(.a1, .b0) := by
  classical
  have hex : ∃ t : ℕ, ∃ ht : t ≤ t2.val, (σ ⟨t, by omega⟩).val .a1 = .a1 :=
    ⟨t2.val, le_rfl, ha1_t2⟩
  let T_a1 := Nat.find hex
  have hT_spec : ∃ ht : T_a1 ≤ t2.val, (σ ⟨T_a1, by omega⟩).val .a1 = .a1 := Nat.find_spec hex
  have hT_le : T_a1 ≤ t2.val := hT_spec.1
  have hT_sing : (σ ⟨T_a1, by omega⟩).val .a1 = .a1 := hT_spec.2
  have hT_min : ∀ t : ℕ, (ht : t < T_a1) → (σ ⟨t, by omega⟩).val .a1 ≠ .a1 := by
    intro t ht hsing; exact Nat.find_min hex ht ⟨by omega, hsing⟩
  have hT_pos : 0 < T_a1 := by
    by_contra hle; have hz : T_a1 = 0 := by omega
    have h0' : (⟨T_a1, by omega⟩ : Fin (h + 1)) = 0 := by ext; simp [hz]
    rw [h0', h0] at hT_sing; exact absurd hT_sing (by simp [mu0Fun])
  let s_a1 : Fin h := ⟨T_a1 - 1, by omega⟩
  have hs_succ : s_a1.succ = ⟨T_a1, by omega⟩ := by ext; simp [s_a1]; omega
  have hnot_s : (σ s_a1.castSucc).val .a1 ≠ .a1 := by
    simpa [s_a1] using hT_min (T_a1 - 1) (by omega)
  have hsing_succ : (σ s_a1.succ).val .a1 = .a1 := by rw [hs_succ]; exact hT_sing
  obtain ⟨v, hbv, hedge_v⟩ := step_of_becomes_single hdyn s_a1 hnot_s hsing_succ
  have hpartner : (σ s_a1.castSucc).val .a1 = .b0 := by
    have hacc := isAcceptable_at hdyn s_a1.castSucc .a1
    rcases hacc with hsing | hadj
    · exact absurd hsing hnot_s
    · generalize hp : (σ s_a1.castSucc).val .a1 = p at hadj hbv
      cases p <;> simp [G, adj] at hadj
      · rfl
      · have hb1 : (σ s_a1.castSucc).val .b1 = .a1 := by rw [← hp, (σ s_a1.castSucc).2]
        have hp1 := (profile r hr).rank_pos .b1 v hbv.1
        have hle := hbv.2.2.1; rw [hb1] at hle
        simp [profile, GraphProfile.ofSurj, rankFun] at hp1 hle; omega
      · have hc2 := hc2_all s_a1.val (by dsimp [s_a1]; omega)
        have hd0 : (σ s_a1.castSucc).val .d0 = .c0 := by
          have : (⟨s_a1.val, by omega⟩ : Fin (h + 1)) = s_a1.castSucc := rfl
          rw [this] at hc2; rw [← hc2.1, (σ s_a1.castSucc).2]
        have : (σ s_a1.castSucc).val .d0 = .a1 := by rw [← hp, (σ s_a1.castSucc).2]
        rw [hd0] at this; exact absurd this (by simp)
  rw [hpartner] at hbv hedge_v
  have hv_a0 : v = .a0 := by
    have hadj := hbv.1; have hle := hbv.2.2.1
    have hb0 : (σ s_a1.castSucc).val .b0 = .a1 := by rw [← hpartner, (σ s_a1.castSucc).2]
    rw [hb0] at hle
    cases v <;> simp [G, adj, profile, GraphProfile.ofSurj, rankFun] at hadj hle
    rfl
  subst hv_a0
  have ha0_sing : (σ s_a1.castSucc).val .a0 = .a0 := by
    have hacc := isAcceptable_at hdyn s_a1.castSucc .a0
    rcases hacc with hs | hadj
    · exact hs
    · have hle := hbv.2.2.2
      generalize hp : (σ s_a1.castSucc).val .a0 = p at hadj hle
      cases p <;> simp [G, adj, profile, GraphProfile.ofSurj, rankFun] at hadj hle
      subst hadj; simp at hle
  have h0_ne : (σ ⟨0, by omega⟩).val .a1 ≠ .b0 := by
    have h0' : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := rfl
    rw [h0', h0]; simp [mu0Fun]
  obtain ⟨p_a1, _, hp_lt, hp_e⟩ := exists_step_of_partner_change hdyn (Nat.zero_le s_a1.val)
    (by omega) (by simp) h0_ne hpartner
  have hT_ne : (σ ⟨T_a1, by omega⟩).val .a1 ≠ .b0 := by rw [hT_sing]; simp
  have hend_a1 : (σ ⟨h, by omega⟩).val .a1 = .b0 := by
    have hl : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
    rw [hl, hend]; rfl
  obtain ⟨q_a1, hq_ge, _, hq_e⟩ := exists_step_of_partner_change hdyn (by omega) le_rfl
    (by simp) hT_ne hend_a1
  exact ⟨T_a1, hT_le, s_a1, p_a1, q_a1, hT_pos, by dsimp [s_a1]; omega, hT_min,
    by rw [hedge_v]; exact Sym2.eq_swap, ha0_sing, hp_lt, by dsimp [s_a1] at *; omega, hp_e, hq_e⟩
private theorem first_a0_single_step {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr)
    {t2 : Fin h} {T_a1 : ℕ} {s_a1 : Fin h}
    (hT1_le : T_a1 ≤ t2.val) (hs1_eq : s_a1.val + 1 = T_a1)
    (hc2_all : ∀ t : ℕ, (ht : t ≤ t2.val) → C2Intact (σ ⟨t, by omega⟩))
    (hT1_min : ∀ t : ℕ, (ht : t < T_a1) → (σ ⟨t, by omega⟩).val .a1 ≠ .a1)
    (ha0_s1 : (σ s_a1.castSucc).val .a0 = .a0) :
    ∃ (T_a0 : ℕ) (hT : T_a0 ≤ s_a1.val) (s_a0 t_br1 : Fin h),
      0 < T_a0 ∧
      s_a0.val + 1 = T_a0 ∧
      stepEdge hdyn s_a0 = s(.m (lastIdx hr), .w (lastIdx hr)) ∧
      (σ s_a0.castSucc).val (.m (lastIdx hr)) = .m (lastIdx hr) ∧
      (σ ⟨T_a0, by omega⟩).val (.m (lastIdx hr)) = .w (lastIdx hr) ∧
      t_br1.val < s_a0.val ∧
      stepEdge hdyn t_br1 = s(.w (lastIdx hr), .a0) := by
  classical
  have hex : ∃ t : ℕ, ∃ ht : t ≤ s_a1.val, (σ ⟨t, by omega⟩).val .a0 = .a0 :=
    ⟨s_a1.val, le_rfl, ha0_s1⟩
  let T_a0 := Nat.find hex
  have hT_spec : ∃ ht : T_a0 ≤ s_a1.val, (σ ⟨T_a0, by omega⟩).val .a0 = .a0 := Nat.find_spec hex
  have hT_le : T_a0 ≤ s_a1.val := hT_spec.1
  have hT_sing : (σ ⟨T_a0, by omega⟩).val .a0 = .a0 := hT_spec.2
  have hT_min : ∀ t : ℕ, (ht : t < T_a0) → (σ ⟨t, by omega⟩).val .a0 ≠ .a0 := by
    intro t ht hsing; exact Nat.find_min hex ht ⟨by omega, hsing⟩
  have hT_pos : 0 < T_a0 := by
    by_contra hle; have hz : T_a0 = 0 := by omega
    have h0' : (⟨T_a0, by omega⟩ : Fin (h + 1)) = 0 := by ext; simp [hz]
    rw [h0', h0] at hT_sing; exact absurd hT_sing (by simp [mu0Fun])
  let s_a0 : Fin h := ⟨T_a0 - 1, by omega⟩
  have hs_succ : s_a0.succ = ⟨T_a0, by omega⟩ := by ext; simp [s_a0]; omega
  have hnot_s : (σ s_a0.castSucc).val .a0 ≠ .a0 := by
    simpa [s_a0] using hT_min (T_a0 - 1) (by omega)
  have hsing_succ : (σ s_a0.succ).val .a0 = .a0 := by rw [hs_succ]; exact hT_sing
  obtain ⟨v, hbv, hedge_v⟩ := step_of_becomes_single hdyn s_a0 hnot_s hsing_succ
  have hpartner : (σ s_a0.castSucc).val .a0 = .w (lastIdx hr) := by
    have hacc := isAcceptable_at hdyn s_a0.castSucc .a0
    rcases hacc with hsing | hadj
    · exact absurd hsing hnot_s
    · generalize hp : (σ s_a0.castSucc).val .a0 = p at hadj hbv
      cases p <;> simp [G, adj] at hadj
      · subst hadj; rfl
      · have hb0 : (σ s_a0.castSucc).val .b0 = .a0 := by rw [← hp, (σ s_a0.castSucc).2]
        have hp1 := (profile r hr).rank_pos .b0 v hbv.1
        have hle := hbv.2.2.1; rw [hb0] at hle
        simp [profile, GraphProfile.ofSurj, rankFun] at hp1 hle; omega
      · have hb1 : (σ s_a0.castSucc).val .b1 = .a0 := by rw [← hp, (σ s_a0.castSucc).2]
        have hv_a1 : v = .a1 := by
          have hadjv := hbv.1; have hle := hbv.2.2.1; rw [hb1] at hle
          cases v <;> simp [G, adj, profile, GraphProfile.ofSurj, rankFun] at hadjv hle
          rfl
        subst hv_a1
        have ha1_le := hbv.2.2.2
        have ha1_acc := isAcceptable_at hdyn s_a0.castSucc .a1
        rcases ha1_acc with ha1_sing | ha1_adj
        · exact absurd ha1_sing (by simpa [s_a0] using hT1_min s_a0.val (by dsimp [s_a0]; omega))
        · generalize hpa1 : (σ s_a0.castSucc).val .a1 = pa1 at ha1_adj ha1_le
          cases pa1 <;> simp [G, adj, profile, GraphProfile.ofSurj, rankFun] at ha1_adj ha1_le
          have hc2 := hc2_all s_a0.val (by dsimp [s_a0]; omega)
          have hd0 : (σ s_a0.castSucc).val .d0 = .c0 := by
            have : (⟨s_a0.val, by omega⟩ : Fin (h + 1)) = s_a0.castSucc := rfl
            rw [this] at hc2; rw [← hc2.1, (σ s_a0.castSucc).2]
          have : (σ s_a0.castSucc).val .d0 = .a1 := by rw [← hpa1, (σ s_a0.castSucc).2]
          rw [hd0] at this; exact absurd this (by simp)
  rw [hpartner] at hbv hedge_v
  have hwl : (σ s_a0.castSucc).val (.w (lastIdx hr)) = .a0 := by
    rw [← hpartner, (σ s_a0.castSucc).2]
  have hv_ml : v = .m (lastIdx hr) := by
    have hadj := hbv.1; have hle := hbv.2.2.1; rw [hwl] at hle
    cases v <;> simp [G, adj, profile, GraphProfile.ofSurj, rankFun] at hadj hle
    rcases hadj with rfl | hprev
    · rfl
    · rw [prevIdx_eq_iff hr] at hprev; subst hprev
      simp [nextIdx_ne hr (lastIdx hr)] at hle
  subst hv_ml
  have hml_sing : (σ s_a0.castSucc).val (.m (lastIdx hr)) = .m (lastIdx hr) := by
    have hacc := isAcceptable_at hdyn s_a0.castSucc (.m (lastIdx hr))
    rcases hacc with hs | hadj
    · exact hs
    · have hle := hbv.2.2.2
      generalize hp : (σ s_a0.castSucc).val (.m (lastIdx hr)) = p at hadj hle
      cases p <;> simp [G, adj, profile, GraphProfile.ofSurj, rankFun] at hadj hle
      rcases hadj with rfl | rfl <;> simp [(prevIdx_ne hr (lastIdx hr)).symm] at hle
  have hml_after : (σ ⟨T_a0, by omega⟩).val (.m (lastIdx hr)) = .w (lastIdx hr) := by
    rw [← hs_succ, stepEq hdyn s_a0]
    change blockingMoveFun (σ s_a0.castSucc) (stepLeft hdyn s_a0) (stepRight hdyn s_a0)
      (.m (lastIdx hr)) = .w (lastIdx hr)
    have hcases := Sym2.eq_iff.mp hedge_v
    rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · unfold blockingMoveFun; rw [hL, hR]; simp
    · unfold blockingMoveFun; rw [hL, hR]; simp
  have h0_ne : (σ ⟨0, by omega⟩).val .a0 ≠ .w (lastIdx hr) := by
    have h0' : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := rfl
    rw [h0', h0]; simp [mu0Fun]
  obtain ⟨t_br1, _, ht_lt, ht_e⟩ := exists_step_of_partner_change hdyn (Nat.zero_le s_a0.val)
    (by omega) (by simp) h0_ne hpartner
  exact ⟨T_a0, hT_le, s_a0, t_br1, hT_pos, by dsimp [s_a0]; omega,
    by rw [hedge_v]; exact Sym2.eq_swap, hml_sing, hml_after, ht_lt,
    by rw [ht_e]; exact Sym2.eq_swap⟩
private theorem prev_single_step {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr)
    {B : ℕ} (hB : B < h) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < r)
    (hex : ∃ t : ℕ, ∃ ht : t ≤ B, (σ ⟨t, by omega⟩).val (.m ⟨k, hkr⟩) = .m ⟨k, hkr⟩) :
    ∃ (T : ℕ) (hT : T ≤ B) (s p q : Fin h),
      0 < T ∧ s.val + 1 = T ∧
      (∀ t : ℕ, (ht : t < T) → (σ ⟨t, by omega⟩).val (.m ⟨k, hkr⟩) ≠ .m ⟨k, hkr⟩) ∧
      (σ s.castSucc).val (.m ⟨k - 1, by omega⟩) = .m ⟨k - 1, by omega⟩ ∧
      (σ ⟨T, by omega⟩).val (.m ⟨k - 1, by omega⟩) = .w ⟨k - 1, by omega⟩ ∧
      p.val < T ∧ T ≤ q.val ∧
      stepEdge hdyn s = s(.m ⟨k - 1, by omega⟩, .w ⟨k - 1, by omega⟩) ∧
      stepEdge hdyn p = s(.m ⟨k, hkr⟩, .w ⟨k - 1, by omega⟩) ∧
      stepEdge hdyn q = s(.m ⟨k, hkr⟩, .w ⟨k - 1, by omega⟩) := by
  classical
  let ik : Fin r := ⟨k, hkr⟩
  let ik1 : Fin r := ⟨k - 1, by omega⟩
  have hk0 : ik ≠ zeroIdx hr := by intro h; have := congrArg Fin.val h; simp [ik, zeroIdx] at this; omega
  have hprev : prevIdx hr ik = ik1 := by ext; simp [prevIdx, ik, ik1]; omega
  have hnext : nextIdx hr ik1 = ik := by rw [← hprev, nextIdx_prevIdx hr]
  have hk1l : ik1 ≠ lastIdx hr := by intro h; have := congrArg Fin.val h; simp [ik1, lastIdx] at this; omega
  let T := Nat.find hex
  have hT_spec : ∃ ht : T ≤ B, (σ ⟨T, by omega⟩).val (.m ik) = .m ik := Nat.find_spec hex
  have hT_le : T ≤ B := hT_spec.1
  have hT_sing : (σ ⟨T, by omega⟩).val (.m ik) = .m ik := hT_spec.2
  have hT_min : ∀ t : ℕ, (ht : t < T) → (σ ⟨t, by omega⟩).val (.m ik) ≠ .m ik := by
    intro t ht hs; exact Nat.find_min hex ht ⟨by omega, hs⟩
  have hT_pos : 0 < T := by
    by_contra hle; have hz : T = 0 := by omega
    have h0' : (⟨T, by omega⟩ : Fin (h + 1)) = 0 := by ext; simp [hz]
    rw [h0', h0] at hT_sing; simp [mu0Fun, hk0] at hT_sing
  let s : Fin h := ⟨T - 1, by omega⟩
  have hs_succ : s.succ = ⟨T, by omega⟩ := by ext; simp [s]; omega
  have hnot_s : (σ s.castSucc).val (.m ik) ≠ .m ik := by simpa [s] using hT_min (T - 1) (by omega)
  have hsing_succ : (σ s.succ).val (.m ik) = .m ik := by rw [hs_succ]; exact hT_sing
  obtain ⟨v, hbv, hedge_v⟩ := step_of_becomes_single hdyn s hnot_s hsing_succ
  have hpartner : (σ s.castSucc).val (.m ik) = .w ik1 := by
    have hacc := isAcceptable_at hdyn s.castSucc (.m ik)
    rcases hacc with hsing | hadj
    · exact absurd hsing hnot_s
    · generalize hp : (σ s.castSucc).val (.m ik) = p at hadj hbv
      cases p <;> simp [G, adj] at hadj
      rcases hadj with rfl | rfl
      · have hw : (σ s.castSucc).val (.w ik) = .m ik := by rw [← hp, (σ s.castSucc).2]
        have hp1 := (profile r hr).rank_pos (.w ik) v hbv.1
        have hle := hbv.2.2.1; rw [hw] at hle
        simp [profile, GraphProfile.ofSurj, rankFun] at hp1 hle; omega
      · rw [hprev]
  rw [hpartner] at hbv hedge_v
  have hwik1 : (σ s.castSucc).val (.w ik1) = .m ik := by rw [← hpartner, (σ s.castSucc).2]
  have hv_eq : v = .m ik1 := by
    have hadj := hbv.1; have hle := hbv.2.2.1; rw [hwik1] at hle
    cases v <;> simp [G, adj, profile, GraphProfile.ofSurj, rankFun, hk1l] at hadj hle
    rcases hadj with rfl | hpr
    · rfl
    · rw [prevIdx_eq_iff hr] at hpr; subst hpr
      simp [hnext] at hle
  subst hv_eq
  have hm1_sing : (σ s.castSucc).val (.m ik1) = .m ik1 := by
    have hacc := isAcceptable_at hdyn s.castSucc (.m ik1)
    rcases hacc with hs | hadj
    · exact hs
    · have hle := hbv.2.2.2
      generalize hp : (σ s.castSucc).val (.m ik1) = p at hadj hle
      cases p <;> simp [G, adj, profile, GraphProfile.ofSurj, rankFun] at hadj hle
      rcases hadj with rfl | rfl <;> simp [(prevIdx_ne hr ik1).symm] at hle
  have hm1_after : (σ ⟨T, by omega⟩).val (.m ik1) = .w ik1 := by
    rw [← hs_succ, stepEq hdyn s]
    change blockingMoveFun (σ s.castSucc) (stepLeft hdyn s) (stepRight hdyn s) (.m ik1) = .w ik1
    have hcases := Sym2.eq_iff.mp hedge_v
    rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> (unfold blockingMoveFun; rw [hL, hR]; simp)
  have h0_ne : (σ ⟨0, by omega⟩).val (.m ik) ≠ .w ik1 := by
    have h0' : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := rfl
    rw [h0', h0]; simp [mu0Fun, hk0, ← hprev, (prevIdx_ne hr ik).symm]
  obtain ⟨p, _, hp_lt, hp_e⟩ := exists_step_of_partner_change hdyn (Nat.zero_le s.val)
    (by omega) (by simp) h0_ne hpartner
  have hT_ne : (σ ⟨T, by omega⟩).val (.m ik) ≠ .w ik1 := by rw [hT_sing]; simp
  have hend_k : (σ ⟨h, by omega⟩).val (.m ik) = .w ik1 := by
    have hl : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
    rw [hl, hend]; simp [muFun, hprev]
  obtain ⟨q, hq_ge, _, hq_e⟩ := exists_step_of_partner_change hdyn (by omega) le_rfl
    (by simp) hT_ne hend_k
  exact ⟨T, hT_le, s, p, q, hT_pos, by dsimp [s]; omega, hT_min, hm1_sing, hm1_after,
    by dsimp [s] at hp_lt; omega, hq_ge, by rw [hedge_v]; exact Sym2.eq_swap, hp_e, hq_e⟩
private def C0Intact {r : ℕ} (M : Matching (V r)) : Prop :=
  ∀ i : Fin r, M.val (.m i) = .w i

private theorem c0Intact_preserved {r : ℕ} {hr : 2 ≤ r} {M M' : Matching (V r)}
    (hc : C0Intact M) (hs : KBlockingStep (G r hr) (profile r hr).rank 1 M M') :
    C0Intact M' := by
  rcases hs with ⟨_, u, v, hb, rfl⟩
  have hnw : ∀ x y : V r, IsKBlockingPair (G r hr) (profile r hr).rank 1 M x y →
      ∀ j : Fin r, x ≠ .w j := by
    intro x y hxy j hxj; subst hxj
    have hw : M.val (.w j) = .m j := by rw [← hc j, M.2]
    have hp := (profile r hr).rank_pos (.w j) y hxy.1
    have hle := hxy.2.2.1; rw [hw] at hle
    simp [profile, GraphProfile.ofSurj, rankFun] at hp hle; omega
  have hnm : ∀ x y : V r, IsKBlockingPair (G r hr) (profile r hr).rank 1 M x y →
      ∀ i : Fin r, x ≠ .m i := by
    intro x y hxy i hxi; subst hxi
    have hadj := hxy.1; cases y <;> simp [G, adj] at hadj
    exact hnw _ _ (isKBlockingPair_symm hxy) _ rfl
  have hu_m := hnm u v hb; have hv_m := hnm v u (isKBlockingPair_symm hb)
  have hu_w := hnw u v hb; have hv_w := hnw v u (isKBlockingPair_symm hb)
  intro i
  change blockingMoveFun M u v (.m i) = .w i
  unfold blockingMoveFun
  have h1 : V.m i ≠ u := (hu_m i).symm
  have h2 : V.m i ≠ v := (hv_m i).symm
  have h3 : V.m i ≠ M.val u := fun h => hu_w i (by rw [← M.2 u, ← h, hc i])
  have h4 : V.m i ≠ M.val v := fun h => hv_w i (by rw [← M.2 v, ← h, hc i])
  simp [h1, h2, h3, h4, hc i]

private theorem exists_extra_f_step {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (hend : σ (Fin.last h) = mu r hr)
    {T_a0 : ℕ} (hTa0 : T_a0 ≤ h)
    (hml_after : (σ ⟨T_a0, by omega⟩).val (.m (lastIdx hr)) = .w (lastIdx hr))
    (T_next : Fin (r - 1) → ℕ)
    (hTn_lt : ∀ j : Fin (r - 1), T_next j < T_a0)
    (hTn_eq : ∀ j : Fin (r - 1),
      (σ ⟨T_next j, by have := hTn_lt j; omega⟩).val (.m ⟨j.val, by omega⟩) = .w ⟨j.val, by omega⟩) :
    ∃ (i0 : Fin (r - 1)) (t_extra q_after : Fin h),
      T_next i0 ≤ t_extra.val ∧ t_extra.val < T_a0 ∧ T_a0 ≤ q_after.val ∧
      stepEdge hdyn t_extra = s(.m ⟨i0.val, by omega⟩, .w (prevIdx hr ⟨i0.val, by omega⟩)) ∧
      stepEdge hdyn q_after = s(.m ⟨i0.val, by omega⟩, .w (prevIdx hr ⟨i0.val, by omega⟩)) := by
  classical
  have hnot_c0 : ¬ C0Intact (σ ⟨T_a0, by omega⟩) := by
    intro hc0
    have hall : ∀ d : ℕ, (hd : T_a0 + d ≤ h) → C0Intact (σ ⟨T_a0 + d, by omega⟩) := by
      intro d hd; induction d with
      | zero => simpa using hc0
      | succ d ih => exact c0Intact_preserved (ih (by omega)) (hdyn.2 ⟨T_a0 + d, by omega⟩)
    have hlast := hall (h - T_a0) (by omega)
    have heq : (⟨T_a0 + (h - T_a0), by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp; omega
    rw [heq, hend] at hlast
    have h0 := hlast (zeroIdx hr); simp [muFun] at h0
    exact (prevIdx_ne hr (zeroIdx hr)) h0
  have hex_i : ∃ i : ℕ, ∃ hi : i < r, (σ ⟨T_a0, by omega⟩).val (.m ⟨i, hi⟩) ≠ .w ⟨i, hi⟩ := by
    by_contra hnone; apply hnot_c0; intro i; by_contra hne; exact hnone ⟨i.val, i.isLt, hne⟩
  let i0v := Nat.find hex_i
  have hi0_spec := Nat.find_spec hex_i
  have hi0_r : i0v < r := hi0_spec.1
  have hi0_ne : (σ ⟨T_a0, by omega⟩).val (.m ⟨i0v, hi0_r⟩) ≠ .w ⟨i0v, hi0_r⟩ := hi0_spec.2
  have hi0_lt : i0v < r - 1 := by
    by_contra hge; have heq : (⟨i0v, hi0_r⟩ : Fin r) = lastIdx hr := by ext; simp [lastIdx]; omega
    rw [heq] at hi0_ne; exact hi0_ne hml_after
  let i0 : Fin (r - 1) := ⟨i0v, hi0_lt⟩
  let ii : Fin r := ⟨i0v, hi0_r⟩
  have hii_sing : (σ ⟨T_a0, by omega⟩).val (.m ii) = .m ii := by
    have hacc := isAcceptable_at hdyn ⟨T_a0, by omega⟩ (.m ii)
    rcases hacc with hs | hadj
    · exact hs
    · generalize hp : (σ ⟨T_a0, by omega⟩).val (.m ii) = p at hadj
      cases p <;> simp [G, adj] at hadj
      rcases hadj with rfl | rfl
      · exact absurd hp hi0_ne
      · have hw : (σ ⟨T_a0, by omega⟩).val (.w (prevIdx hr ii)) = .m ii := by
          rw [← hp, (σ ⟨T_a0, by omega⟩).2]
        by_cases hz : i0v = 0
        · have hpr : prevIdx hr ii = lastIdx hr := by ext; simp [prevIdx, ii, hz, lastIdx]
          have hwl : (σ ⟨T_a0, by omega⟩).val (.w (lastIdx hr)) = .m (lastIdx hr) := by
            rw [← hml_after, (σ ⟨T_a0, by omega⟩).2]
          rw [hpr, hwl] at hw; have := V.m.inj hw
          have := congrArg Fin.val this; simp [lastIdx, ii, hz] at this; omega
        · have hpr : prevIdx hr ii = ⟨i0v - 1, by omega⟩ := by ext; simp [prevIdx, ii, hz]
          have hmin : (σ ⟨T_a0, by omega⟩).val (.m ⟨i0v - 1, by omega⟩) = .w ⟨i0v - 1, by omega⟩ := by
            by_contra hne; exact Nat.find_min hex_i (show i0v - 1 < i0v by omega) ⟨by omega, hne⟩
          have hw1 : (σ ⟨T_a0, by omega⟩).val (.w ⟨i0v - 1, by omega⟩) = .m ⟨i0v - 1, by omega⟩ := by
            rw [← hmin, (σ ⟨T_a0, by omega⟩).2]
          rw [hpr, hw1] at hw; have := V.m.inj hw
          have := congrArg Fin.val this; simp [ii] at this; omega
  have hTn_i := hTn_lt i0
  have hTn_w := hTn_eq i0
  have hex_d : ∃ d : ℕ, ∃ hd : T_next i0 + d ≤ T_a0,
      (σ ⟨T_next i0 + d, by omega⟩).val (.m ii) = .m ii :=
    ⟨T_a0 - T_next i0, by omega, by simpa [show T_next i0 + (T_a0 - T_next i0) = T_a0 by omega] using hii_sing⟩
  let d0 := Nat.find hex_d
  have hd0_spec := Nat.find_spec hex_d
  have hd0_le : T_next i0 + d0 ≤ T_a0 := hd0_spec.1
  have hd0_sing : (σ ⟨T_next i0 + d0, by omega⟩).val (.m ii) = .m ii := hd0_spec.2
  have hd0_pos : 0 < d0 := by
    by_contra hle; have hz : d0 = 0 := by omega
    have : (σ ⟨T_next i0, by omega⟩).val (.m ii) = .m ii := by
      simpa [hz] using hd0_sing
    rw [hTn_w] at this; exact absurd this (by simp)
  let su : Fin h := ⟨T_next i0 + d0 - 1, by omega⟩
  have hsu_succ : su.succ = ⟨T_next i0 + d0, by omega⟩ := by ext; simp [su]; omega
  have hsu_not : (σ su.castSucc).val (.m ii) ≠ .m ii := by
    intro hs; exact Nat.find_min hex_d (show d0 - 1 < d0 by omega)
      ⟨by omega, by simpa [su, show T_next i0 + (d0 - 1) = T_next i0 + d0 - 1 by omega] using hs⟩
  obtain ⟨v, hbv, _⟩ := step_of_becomes_single hdyn su hsu_not (by rw [hsu_succ]; exact hd0_sing)
  have hsu_p : (σ su.castSucc).val (.m ii) = .w (prevIdx hr ii) := by
    have hacc := isAcceptable_at hdyn su.castSucc (.m ii)
    rcases hacc with hs | hadj
    · exact absurd hs hsu_not
    · generalize hp : (σ su.castSucc).val (.m ii) = p at hadj hbv
      cases p <;> simp [G, adj] at hadj
      rcases hadj with rfl | rfl
      · have hw : (σ su.castSucc).val (.w ii) = .m ii := by rw [← hp, (σ su.castSucc).2]
        have hp1 := (profile r hr).rank_pos (.w ii) v hbv.1
        have hle := hbv.2.2.1; rw [hw] at hle
        simp [profile, GraphProfile.ofSurj, rankFun] at hp1 hle; omega
      · rfl
  have hTn_ne : (σ ⟨T_next i0, by omega⟩).val (.m ii) ≠ .w (prevIdx hr ii) := by
    rw [hTn_w]; intro h; exact (prevIdx_ne hr ii).symm (V.w.inj h)
  obtain ⟨t_extra, hte_ge, hte_lt, hte_e⟩ := exists_step_of_partner_change hdyn
    (by dsimp [su]; omega) (by dsimp [su]; omega) (by simp) hTn_ne hsu_p
  have hTa0_ne : (σ ⟨T_a0, by omega⟩).val (.m ii) ≠ .w (prevIdx hr ii) := by rw [hii_sing]; simp
  have hend_ii : (σ ⟨h, by omega⟩).val (.m ii) = .w (prevIdx hr ii) := by
    have hl : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
    rw [hl, hend]; rfl
  obtain ⟨q_after, hqa_ge, _, hqa_e⟩ := exists_step_of_partner_change hdyn hTa0 le_rfl
    (by simp) hTa0_ne hend_ii
  exact ⟨i0, t_extra, q_after, hte_ge, by dsimp [su] at hte_lt; omega, hqa_ge, hte_e, hqa_e⟩
private inductive StepTag (r : ℕ) where
  | fBefore (j : Fin (r - 1))
  | fAfter (j : Fin (r - 1))
  | eMid (j : Fin (r - 1))
  | eLast | fZero | extra | br1 | h0 | g0 | g1Before | g1After | br2 | k0 | k1
  deriving DecidableEq

private def stepTagEquiv (r : ℕ) :
    StepTag r ≃ (Fin (r - 1) ⊕ Fin (r - 1) ⊕ Fin (r - 1)) ⊕ Fin 11 where
  toFun
    | .fBefore j => Sum.inl (Sum.inl j)
    | .fAfter j => Sum.inl (Sum.inr (Sum.inl j))
    | .eMid j => Sum.inl (Sum.inr (Sum.inr j))
    | .eLast => Sum.inr 0 | .fZero => Sum.inr 1 | .extra => Sum.inr 2 | .br1 => Sum.inr 3
    | .h0 => Sum.inr 4 | .g0 => Sum.inr 5 | .g1Before => Sum.inr 6 | .g1After => Sum.inr 7
    | .br2 => Sum.inr 8 | .k0 => Sum.inr 9 | .k1 => Sum.inr 10
  invFun
    | Sum.inl (Sum.inl j) => .fBefore j
    | Sum.inl (Sum.inr (Sum.inl j)) => .fAfter j
    | Sum.inl (Sum.inr (Sum.inr j)) => .eMid j
    | Sum.inr ⟨0, _⟩ => .eLast | Sum.inr ⟨1, _⟩ => .fZero | Sum.inr ⟨2, _⟩ => .extra
    | Sum.inr ⟨3, _⟩ => .br1 | Sum.inr ⟨4, _⟩ => .h0 | Sum.inr ⟨5, _⟩ => .g0
    | Sum.inr ⟨6, _⟩ => .g1Before | Sum.inr ⟨7, _⟩ => .g1After | Sum.inr ⟨8, _⟩ => .br2
    | Sum.inr ⟨9, _⟩ => .k0 | Sum.inr ⟨10, _⟩ => .k1
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (j | j | j) | ⟨k, hk⟩
    · rfl
    · rfl
    · rfl
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl

private instance instFintypeStepTag (r : ℕ) : Fintype (StepTag r) :=
  Fintype.ofEquiv _ (stepTagEquiv r).symm

private theorem card_stepTag {r : ℕ} (hr : 2 ≤ r) :
    Fintype.card (StepTag r) = 3 * r + 8 := by
  rw [Fintype.card_congr (stepTagEquiv r)]
  simp [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem exists_edge_of_init_end {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr)
    {u v : V r} (huv : u ≠ v) (hb : (mu0 r hr).val u ≠ v) (ha : (mu r hr).val u = v) :
    ∃ t : Fin h, stepEdge hdyn t = s(u, v) := by
  have hb' : (σ ⟨0, by omega⟩).val u ≠ v := by
    have h0' : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := rfl; rw [h0', h0]; exact hb
  have ha' : (σ ⟨h, by omega⟩).val u = v := by
    have hl : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl; rw [hl, hend]; exact ha
  obtain ⟨t, _, _, he⟩ := exists_step_of_partner_change hdyn (Nat.zero_le h) le_rfl huv hb' ha'
  exact ⟨t, he⟩
private def vCode {r : ℕ} : V r → ℕ
  | .m i => i.val
  | .w i => r + i.val
  | .a0 => 2 * r | .a1 => 2 * r + 1 | .b0 => 2 * r + 2 | .b1 => 2 * r + 3
  | .c0 => 2 * r + 4 | .c1 => 2 * r + 5 | .d0 => 2 * r + 6 | .d1 => 2 * r + 7

private def symCode {r : ℕ} : Sym2 (V r) → ℕ × ℕ :=
  Sym2.lift ⟨fun u v => (min (vCode u) (vCode v), max (vCode u) (vCode v)),
    fun u v => by simp [min_comm, max_comm]⟩

private def tagEdge {r : ℕ} (hr : 2 ≤ r) (i0 : Fin (r - 1)) : StepTag r → Sym2 (V r)
  | .fBefore j | .fAfter j => s(.m ⟨j.val + 1, by omega⟩, .w ⟨j.val, by omega⟩)
  | .eMid j => s(.m ⟨j.val, by omega⟩, .w ⟨j.val, by omega⟩)
  | .eLast => s(.m (lastIdx hr), .w (lastIdx hr))
  | .fZero => s(.m (zeroIdx hr), .w (lastIdx hr))
  | .extra => s(.m ⟨i0.val, by omega⟩, .w (prevIdx hr ⟨i0.val, by omega⟩))
  | .br1 => s(.w (lastIdx hr), .a0)
  | .h0 => s(.a0, .b0)
  | .g0 => s(.a0, .b1)
  | .g1Before | .g1After => s(.a1, .b0)
  | .br2 => s(.a1, .d0)
  | .k0 => s(.c0, .d1)
  | .k1 => s(.c1, .d0)

private theorem symCode_tagEdge {r : ℕ} (hr : 2 ≤ r) (i0 : Fin (r - 1)) (x : StepTag r) :
    symCode (tagEdge hr i0 x) = match x with
    | .fBefore j | .fAfter j => (j.val + 1, r + j.val)
    | .eMid j => (j.val, r + j.val)
    | .eLast => (r - 1, 2 * r - 1)
    | .fZero => (0, 2 * r - 1)
    | .extra => if i0.val = 0 then (0, 2 * r - 1) else (i0.val, r + (i0.val - 1))
    | .br1 => (2 * r - 1, 2 * r)
    | .h0 => (2 * r, 2 * r + 2)
    | .g0 => (2 * r, 2 * r + 3)
    | .g1Before | .g1After => (2 * r + 1, 2 * r + 2)
    | .br2 => (2 * r + 1, 2 * r + 6)
    | .k0 => (2 * r + 4, 2 * r + 7)
    | .k1 => (2 * r + 5, 2 * r + 6) := by
  have hi0 := i0.isLt
  cases x with
  | extra =>
    dsimp [tagEdge, symCode, vCode, prevIdx]
    split_ifs <;> (ext <;> simp <;> omega)
  | fBefore j | fAfter j | eMid j =>
    have := j.isLt; dsimp [tagEdge, symCode, vCode]; ext <;> simp <;> omega
  | _ => dsimp [tagEdge, symCode, vCode, zeroIdx, lastIdx]; ext <;> simp <;> omega

private theorem stepTag_inj {r h : ℕ} (hr : 2 ≤ r) (i0 : Fin (r - 1))
    (f : StepTag r → Fin h) (edge : Fin h → Sym2 (V r))
    (hedge : ∀ x, edge (f x) = tagEdge hr i0 x)
    (hfa : ∀ j : Fin (r - 1), (f (.fBefore j)).val < (f (.fAfter j)).val)
    (hg1 : (f .g1Before).val < (f .g1After).val)
    (hex0 : i0.val = 0 → (f .extra).val < (f .fZero).val)
    (hexp : ∀ j : Fin (r - 1), j.val + 1 = i0.val →
      (f (.fBefore j)).val < (f .extra).val ∧ (f .extra).val < (f (.fAfter j)).val) :
    Function.Injective f := by
  intro x y hxy
  have hi0 := i0.isLt
  have hval : (f x).val = (f y).val := congrArg Fin.val hxy
  have hc : symCode (tagEdge hr i0 x) = symCode (tagEdge hr i0 y) := by
    rw [← hedge x, ← hedge y, hxy]
  rw [symCode_tagEdge hr i0 x, symCode_tagEdge hr i0 y] at hc
  have hnot_ex : ∀ (j : Fin (r - 1)), f (.fBefore j) ≠ f .extra ∧ f (.fAfter j) ≠ f .extra := by
    intro j; constructor <;> intro heq
    · have hce : symCode (tagEdge hr i0 (.fBefore j)) = symCode (tagEdge hr i0 .extra) := by
        rw [← hedge (.fBefore j), ← hedge .extra, heq]
      rw [symCode_tagEdge, symCode_tagEdge] at hce
      dsimp only at hce; have := j.isLt; split_ifs at hce <;> simp only [Prod.mk.injEq] at hce
      · omega
      · have := hexp j (by omega); have := congrArg Fin.val heq; omega
    · have hce : symCode (tagEdge hr i0 (.fAfter j)) = symCode (tagEdge hr i0 .extra) := by
        rw [← hedge (.fAfter j), ← hedge .extra, heq]
      rw [symCode_tagEdge, symCode_tagEdge] at hce
      dsimp only at hce; have := j.isLt; split_ifs at hce <;> simp only [Prod.mk.injEq] at hce
      · omega
      · have := hexp j (by omega); have := congrArg Fin.val heq; omega
  cases x <;> cases y <;>
    dsimp only at hc <;>
    (try rename_i j₁ j₂; have := j₁.isLt; have := j₂.isLt) <;>
    (try rename_i j; have := j.isLt) <;>
    (try split_ifs at hc) <;>
    simp only [Prod.mk.injEq] at hc <;>
    first
    | rfl
    | omega
    | (exact congrArg _ (Fin.ext (by omega)))
    | (have hjeq : j₁ = j₂ := Fin.ext (by omega); subst hjeq; have := hfa j₁; omega)
    | (have := hg1; omega)
    | (exact absurd hxy (hnot_ex _).1)
    | (exact absurd hxy (hnot_ex _).2)
    | (exact absurd hxy.symm (hnot_ex _).1)
    | (exact absurd hxy.symm (hnot_ex _).2)
/-- Every `1`-blocking dynamics from `mu0 r hr` to `mu r hr` has length at least `3 * r + 8`. -/
theorem lower_bound_of_dynamics {r : ℕ} (hr : 2 ≤ r) {h : ℕ}
    (σ : Fin (h + 1) → Matching (V r))
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr) :
    3 * r + 8 ≤ h := by
  classical
  obtain ⟨t2, hc2_all, ht2_e, ha1_t2⟩ := exists_bridge2_step hdyn h0 hend
  obtain ⟨T_a1, hT1_le, s_a1, p_a1, q_a1, _, hs1_eq, hT1_min, hs1_e, ha0_s1,
    hp1_lt, hq1_gt, hp1_e, hq1_e⟩ := first_a1_single_step hdyn h0 hend hc2_all ha1_t2
  obtain ⟨T_a0, hT0_le, s_a0, t_br1, hT0_pos, hs0_eq, hs0_e, hml_s0, hml_after,
    _, hbr1_e⟩ := first_a0_single_step hdyn h0 hT1_le hs1_eq hc2_all hT1_min ha0_s1
  have hsing_all : ∀ d : ℕ, d < r - 1 →
      ∃ t : ℕ, ∃ ht : t ≤ s_a0.val,
        (σ ⟨t, by omega⟩).val (.m ⟨r - 1 - d, by omega⟩) = .m ⟨r - 1 - d, by omega⟩ := by
    intro d hd; induction d with
    | zero => exact ⟨s_a0.val, le_rfl, by simpa [lastIdx] using hml_s0⟩
    | succ d ih =>
      obtain ⟨T, hT, s, _, _, _, hs_eq, _, hm_sing, _, _, _, _, _, _⟩ :=
        prev_single_step hdyn h0 hend s_a0.isLt (k := r - 1 - d) (by omega) (by omega) (ih (by omega))
      refine ⟨s.val, by omega, ?_⟩
      have heq : r - 1 - d - 1 = r - 1 - (d + 1) := by omega
      simpa [heq] using hm_sing
  have htri : ∀ j : Fin (r - 1),
      ∃ (T : ℕ) (hT : T ≤ s_a0.val) (s p q : Fin h),
        0 < T ∧ s.val + 1 = T ∧
        (∀ t : ℕ, (ht : t < T) → (σ ⟨t, by omega⟩).val (.m ⟨j.val + 1, by omega⟩) ≠ .m ⟨j.val + 1, by omega⟩) ∧
        (σ s.castSucc).val (.m ⟨j.val, by omega⟩) = .m ⟨j.val, by omega⟩ ∧
        (σ ⟨T, by omega⟩).val (.m ⟨j.val, by omega⟩) = .w ⟨j.val, by omega⟩ ∧
        p.val < T ∧ T ≤ q.val ∧
        stepEdge hdyn s = s(.m ⟨j.val, by omega⟩, .w ⟨j.val, by omega⟩) ∧
        stepEdge hdyn p = s(.m ⟨j.val + 1, by omega⟩, .w ⟨j.val, by omega⟩) ∧
        stepEdge hdyn q = s(.m ⟨j.val + 1, by omega⟩, .w ⟨j.val, by omega⟩) := by
    intro j
    have hj := j.isLt
    have hsing_j := hsing_all (r - 2 - j.val) (by omega)
    have hk_eq : r - 1 - (r - 2 - j.val) = j.val + 1 := by omega
    have hex_j : ∃ t : ℕ, ∃ ht : t ≤ s_a0.val,
        (σ ⟨t, by omega⟩).val (.m ⟨j.val + 1, by omega⟩) = .m ⟨j.val + 1, by omega⟩ := by
      simpa [hk_eq] using hsing_j
    simpa using prev_single_step hdyn h0 hend s_a0.isLt (k := j.val + 1) (by omega) (by omega) hex_j
  let Tj : Fin (r - 1) → ℕ := fun j => (htri j).choose
  have hTj_le : ∀ j, Tj j ≤ s_a0.val := fun j => (htri j).choose_spec.choose
  have hTj_lt : ∀ j, Tj j < T_a0 := fun j => by have := hTj_le j; omega
  have hTj_eq : ∀ j : Fin (r - 1),
      (σ ⟨Tj j, by have := hTj_lt j; omega⟩).val (.m ⟨j.val, by omega⟩) = .w ⟨j.val, by omega⟩ :=
    fun j => (htri j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  obtain ⟨i0, t_extra, q_after, hte_ge, hte_lt, hqa_ge, hte_e, hqa_e⟩ :=
    exists_extra_f_step hdyn hend (by omega) hml_after Tj hTj_lt hTj_eq
  have hf0_ex := exists_edge_of_init_end hdyn h0 hend (u := .m (zeroIdx hr)) (v := .w (lastIdx hr))
    (by simp) (by simp [mu0Fun]) (by simp [muFun, prevIdx, zeroIdx, lastIdx])
  have hg0_ex := exists_edge_of_init_end hdyn h0 hend (u := .a0) (v := .b1) (by simp) (by simp [mu0Fun]) rfl
  have hk0_ex := exists_edge_of_init_end hdyn h0 hend (u := .c0) (v := .d1) (by simp) (by simp [mu0Fun]) rfl
  have hk1_ex := exists_edge_of_init_end hdyn h0 hend (u := .c1) (v := .d0) (by simp) (by simp [mu0Fun]) rfl
  let fStep : StepTag r → Fin h
    | .fBefore j => (htri j).choose_spec.choose_spec.choose_spec.choose
    | .fAfter j => if j.val + 1 = i0.val then q_after
        else (htri j).choose_spec.choose_spec.choose_spec.choose_spec.choose
    | .eMid j => (htri j).choose_spec.choose_spec.choose
    | .eLast => s_a0
    | .fZero => if i0.val = 0 then q_after else hf0_ex.choose
    | .extra => t_extra
    | .br1 => t_br1 | .h0 => s_a1 | .g0 => hg0_ex.choose
    | .g1Before => p_a1 | .g1After => q_a1 | .br2 => t2 | .k0 => hk0_ex.choose | .k1 => hk1_ex.choose
  have hedge : ∀ x : StepTag r, stepEdge hdyn (fStep x) = tagEdge hr i0 x := by
    intro x; cases x with
    | fBefore j => exact (htri j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1
    | fAfter j =>
      dsimp [fStep, tagEdge]; split_ifs with hij
      · rw [hqa_e]
        exact congrArg₂ (fun a b => s(a, b)) (congrArg V.m (Fin.ext hij.symm))
          (congrArg V.w (Fin.ext (by dsimp [prevIdx]; split_ifs <;> omega)))
      · exact (htri j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2
    | eMid j => exact (htri j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
    | eLast => exact hs0_e
    | fZero =>
      dsimp [fStep, tagEdge]; split_ifs with hz
      · rw [hqa_e]
        exact congrArg₂ (fun a b => s(a, b)) (congrArg V.m (Fin.ext hz))
          (congrArg V.w (Fin.ext (by dsimp [prevIdx, lastIdx]; simp [hz])))
      · exact hf0_ex.choose_spec
    | extra => exact hte_e
    | br1 => exact hbr1_e | h0 => exact hs1_e | g0 => exact hg0_ex.choose_spec
    | g1Before => exact hp1_e | g1After => exact hq1_e | br2 => exact ht2_e
    | k0 => exact hk0_ex.choose_spec | k1 => exact hk1_ex.choose_spec
  have hfa : ∀ j : Fin (r - 1), (fStep (.fBefore j)).val < (fStep (.fAfter j)).val := by
    intro j
    have hp := (htri j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
    have hq := (htri j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
    have hlt := hTj_lt j; dsimp [Tj] at hlt
    dsimp [fStep]; split_ifs <;> omega
  have hexp : ∀ j : Fin (r - 1), j.val + 1 = i0.val →
      (fStep (.fBefore j)).val < (fStep .extra).val ∧ (fStep .extra).val < (fStep (.fAfter j)).val := by
    intro j hij
    have hp := (htri j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
    have hmin_j := (htri j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    have hs_eq_i0 := (htri i0).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hsing_i0 := (htri i0).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
    have hT_le : Tj j ≤ (htri i0).choose_spec.choose_spec.choose.val := by
      by_contra hlt_s
      have hs_lt : (htri i0).choose_spec.choose_spec.choose.val < Tj j := by omega
      have hne := hmin_j (htri i0).choose_spec.choose_spec.choose.val hs_lt
      have heqm : (V.m ⟨j.val + 1, by omega⟩ : V r) = V.m ⟨i0.val, by omega⟩ :=
        congrArg V.m (Fin.ext hij)
      have hs_sing' : (σ ⟨(htri i0).choose_spec.choose_spec.choose.val, by omega⟩).val
          (.m ⟨j.val + 1, by omega⟩) = .m ⟨j.val + 1, by omega⟩ := by
        rw [heqm]; exact hsing_i0
      exact hne hs_sing'
    dsimp [fStep]; rw [if_pos hij]
    exact ⟨by dsimp [Tj] at hT_le hp hte_ge; omega, by omega⟩
  have hinj := stepTag_inj hr i0 fStep (stepEdge hdyn) hedge hfa (by dsimp [fStep]; omega)
    (fun hz => by dsimp [fStep]; rw [if_pos hz]; omega) hexp
  have hcard := Fintype.card_le_of_injective fStep hinj
  rw [card_stepTag hr, Fintype.card_fin] at hcard
  exact hcard

/-- Lower bound expressed in terms of `Fintype.card (V r) = 2 * r + 8`:
`3 * Fintype.card (V r) ≤ 2 * h + 8`. -/
theorem lower_bound_card_of_dynamics {r : ℕ} (hr : 2 ≤ r) {h : ℕ}
    (σ : Fin (h + 1) → Matching (V r))
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr) :
    3 * Fintype.card (V r) ≤ 2 * h + 8 := by
  have h1 := lower_bound_of_dynamics hr σ hdyn h0 hend
  have hc := card_V r
  omega

/-- Combined statement on `V r` for every `r ≥ 2`. -/
theorem target_lower_more_family {r : ℕ} (hr : 2 ≤ r) :
    Fintype.card (V r) = 2 * r + 8 ∧
    (∀ u v : V r, (G r hr).Adj u v → color r u ≠ color r v) ∧
    IsKStable (G r hr) (profile r hr).rank 1 (mu1 r) ∧
    IsKStable (G r hr) (profile r hr).rank 1 (mu r hr) ∧
    BipartiteK1Target.IsSubmatching (mu0 r hr) (mu1 r) ∧
    ¬ IsKStable (G r hr) (profile r hr).rank 1 (mu0 r hr) ∧
    (∃ σ : Fin ((3 * r + 8) + 1) → Matching (V r),
      IsKDynamics (G r hr) (profile r hr).rank 1 σ ∧
      σ 0 = mu0 r hr ∧ σ (Fin.last (3 * r + 8)) = mu r hr) ∧
    (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (V r)),
      IsKDynamics (G r hr) (profile r hr).rank 1 σ →
      σ 0 = mu0 r hr → σ (Fin.last h) = mu r hr → 3 * r + 8 ≤ h) :=
  ⟨card_V r, color_valid hr, mu1_isKStable hr, mu_isKStable hr, mu0_isSubmatching hr,
    mu0_not_isKStable hr, mu0_to_mu_exact hr, fun _ σ hd h0 he =>
      lower_bound_of_dynamics hr σ hd h0 he⟩

private def equivFin (r : ℕ) : V r ≃ Fin (2 * r + 8) where
  toFun
    | .m i => ⟨i.val, by omega⟩
    | .w i => ⟨r + i.val, by omega⟩
    | .a0 => ⟨2 * r, by omega⟩ | .a1 => ⟨2 * r + 1, by omega⟩
    | .b0 => ⟨2 * r + 2, by omega⟩ | .b1 => ⟨2 * r + 3, by omega⟩
    | .c0 => ⟨2 * r + 4, by omega⟩ | .c1 => ⟨2 * r + 5, by omega⟩
    | .d0 => ⟨2 * r + 6, by omega⟩ | .d1 => ⟨2 * r + 7, by omega⟩
  invFun x :=
    if h1 : x.val < r then .m ⟨x.val, h1⟩
    else if h2 : x.val < 2 * r then .w ⟨x.val - r, by omega⟩
    else match x.val - 2 * r with
      | 0 => .a0 | 1 => .a1 | 2 => .b0 | 3 => .b1
      | 4 => .c0 | 5 => .c1 | 6 => .d0 | _ => .d1
  left_inv x := by
    cases x with
    | m i => have hi := i.isLt; simp [hi]
    | w i =>
      have hi := i.isLt
      have h1 : ¬ r + i.val < r := by omega
      have h2 : r + i.val < 2 * r := by omega
      simp [h1, h2]
    | _ =>
      have h1 : ¬ 2 * r < r := by omega
      have h2 : ¬ 2 * r < 2 * r := by omega
      dsimp only
      split_ifs <;> try omega
      all_goals simp
  right_inv x := by
    have hx := x.isLt; ext; dsimp only
    by_cases h1 : x.val < r
    · simp [h1]
    · by_cases h2 : x.val < 2 * r
      · simp [h1, h2]; omega
      · simp only [h1, h2, ↓reduceDIte]
        have hd : x.val - 2 * r < 8 := by omega
        generalize hk : x.val - 2 * r = k at hd ⊢
        match k, hd with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => dsimp only; omega

private def mapMatching {α β : Type*} (e : α ≃ β) (M : Matching α) : Matching β :=
  ⟨(e.symm.trans M.val).trans e, fun y => by
    simp only [Equiv.trans_apply]
    rw [e.symm_apply_apply, M.2, e.apply_symm_apply]⟩

@[simp] private theorem mapMatching_apply {α β : Type*} (e : α ≃ β) (M : Matching α) (y : β) :
    (mapMatching e M).val y = e (M.val (e.symm y)) := rfl

private theorem mapMatching_symm_cancel {α β : Type*} (e : α ≃ β) (M : Matching β) :
    mapMatching e (mapMatching e.symm M) = M := by
  ext y; simp

private def mapGraph {α β : Type*} (e : α ≃ β) (H : SimpleGraph α) : SimpleGraph β where
  Adj u v := H.Adj (e.symm u) (e.symm v)
  symm _ _ h := H.symm h
  loopless _ h := H.loopless _ h

private theorem mapBlockingMove {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matching α) {i j : α} (hij : i ≠ j) (hneq : M.val i ≠ j) :
    mapMatching e (blockingMove M hij hneq) =
      blockingMove (mapMatching e M) (fun h => hij (e.injective h))
        (by simpa [e.symm_apply_apply] using fun h => hneq (e.injective h)) := by
  ext y
  change e (blockingMoveFun M i j (e.symm y)) =
    blockingMoveFun (mapMatching e M) (e i) (e j) y
  unfold blockingMoveFun
  by_cases h1 : y = e i
  · subst h1; simp
  · by_cases h2 : y = e j
    · subst h2; simp [show e j ≠ e i from fun h => hij (e.injective h.symm)]
    · have h1' : e.symm y ≠ i := fun h => h1 (by rw [← h, e.apply_symm_apply])
      have h2' : e.symm y ≠ j := fun h => h2 (by rw [← h, e.apply_symm_apply])
      have hor : (e.symm y = M.val i ∨ e.symm y = M.val j) ↔
          (y = e (M.val i) ∨ y = e (M.val j)) := by
        constructor <;> rintro (h | h)
        · left; rw [← h, e.apply_symm_apply]
        · right; rw [← h, e.apply_symm_apply]
        · left; rw [h, e.symm_apply_apply]
        · right; rw [h, e.symm_apply_apply]
      simp only [h1, h2, h1', h2', ↓reduceIte, mapMatching_apply, e.symm_apply_apply, hor]
      split_ifs
      · exact e.apply_symm_apply y
      · rfl
/-- Type-free existential statement on `Fin (2 * r + 8)` for every `r ≥ 2`. -/
theorem exists_two_colored_target_lower_more {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G' : SimpleGraph (Fin (2 * r + 8))) (inst : DecidableRel G'.Adj)
      (c : Fin (2 * r + 8) → Bool) (p : @GraphProfile _ _ G' inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 8))),
      (∀ u v, G'.Adj u v → c u ≠ c v) ∧
      IsKStable G' p.rank 1 μ₁ ∧
      IsKStable G' p.rank 1 μ ∧
      BipartiteK1Target.IsSubmatching μ₀ μ₁ ∧
      ¬ IsKStable G' p.rank 1 μ₀ ∧
      (∃ σ : Fin ((3 * r + 8) + 1) → Matching (Fin (2 * r + 8)),
        IsKDynamics G' p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last (3 * r + 8)) = μ) ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 8))),
        IsKDynamics G' p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 8 ≤ h) := by
  let e := equivFin r
  let G' : SimpleGraph (Fin (2 * r + 8)) := mapGraph e (G r hr)
  letI : DecidableRel G'.Adj :=
    fun u v => inferInstanceAs (Decidable ((G r hr).Adj (e.symm u) (e.symm v)))
  let p' : GraphProfile G' :=
    GraphProfile.ofSurj (fun u v => (profile r hr).rank (e.symm u) (e.symm v))
      (fun u => by dsimp only; rw [(profile r hr).rank_self (e.symm u)]; omega)
      (fun u v h => (profile r hr).rank_pos (e.symm u) (e.symm v) h)
      (fun u v h => (profile r hr).rank_lt_self h)
      (fun u v v' hv hv' heq => e.symm.injective ((profile r hr).rank_inj _ _ _ hv hv' heq))
      (fun u k h1 hlt => by
        dsimp only at hlt; rw [(profile r hr).rank_self (e.symm u)] at hlt
        obtain ⟨j, hj, hjk⟩ := (profile r hr).exists_rank_eq (e.symm u) h1 (by omega)
        exact ⟨e j, by simpa [G', mapGraph] using hj, by simpa using hjk⟩)
  have hacc_iff : ∀ M : Matching (V r),
      IsAcceptable G' (mapMatching e M) ↔ IsAcceptable (G r hr) M := by
    intro M; constructor
    · intro h u; rcases h (e u) with h1 | h2
      · left; exact e.injective (by simpa using h1)
      · right; simpa [G', mapGraph] using h2
    · intro h u; rcases h (e.symm u) with h1 | h2
      · left; simp [h1]
      · right; simpa [G', mapGraph] using h2
  have hbp_iff : ∀ (M : Matching (V r)) (u v : Fin (2 * r + 8)),
      IsKBlockingPair G' p'.rank 1 (mapMatching e M) u v ↔
      IsKBlockingPair (G r hr) (profile r hr).rank 1 M (e.symm u) (e.symm v) := by
    intro M u v
    simp only [IsKBlockingPair, G', mapGraph, p', GraphProfile.ofSurj, mapMatching_apply,
      e.symm_apply_apply]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, fun h => h2 (by rw [h, e.apply_symm_apply]), h3, h4⟩
    · exact ⟨h1, fun h => h2 (e.injective (by simpa using h)), h3, h4⟩
  have hstab_iff : ∀ M : Matching (V r),
      IsKStable G' p'.rank 1 (mapMatching e M) ↔ IsKStable (G r hr) (profile r hr).rank 1 M := by
    intro M; constructor
    · rintro ⟨ha, hnb⟩
      exact ⟨(hacc_iff M).mp ha, fun i j hb =>
        hnb (e i) (e j) ((hbp_iff M (e i) (e j)).mpr (by simpa using hb))⟩
    · rintro ⟨ha, hnb⟩
      exact ⟨(hacc_iff M).mpr ha, fun u v hb => hnb (e.symm u) (e.symm v) ((hbp_iff M u v).mp hb)⟩
  have hstep_fwd : ∀ M₁ M₂ : Matching (V r),
      KBlockingStep (G r hr) (profile r hr).rank 1 M₁ M₂ →
      KBlockingStep G' p'.rank 1 (mapMatching e M₁) (mapMatching e M₂) := by
    rintro M₁ M₂ ⟨ha, i, j, hb, rfl⟩
    refine ⟨(hacc_iff M₁).mpr ha, e i, e j, (hbp_iff M₁ (e i) (e j)).mpr (by simpa using hb), ?_⟩
    exact mapBlockingMove e M₁ _ _
  have hstep_bwd : ∀ N₁ N₂ : Matching (Fin (2 * r + 8)),
      KBlockingStep G' p'.rank 1 N₁ N₂ →
      KBlockingStep (G r hr) (profile r hr).rank 1 (mapMatching e.symm N₁) (mapMatching e.symm N₂) := by
    rintro N₁ N₂ ⟨ha, u, v, hb, rfl⟩
    have hN1 : N₁ = mapMatching e (mapMatching e.symm N₁) := (mapMatching_symm_cancel e N₁).symm
    have ha' : IsAcceptable (G r hr) (mapMatching e.symm N₁) := (hacc_iff _).mp (hN1 ▸ ha)
    have hb' : IsKBlockingPair (G r hr) (profile r hr).rank 1 (mapMatching e.symm N₁)
        (e.symm u) (e.symm v) := (hbp_iff _ u v).mp (hN1 ▸ hb)
    exact ⟨ha', e.symm u, e.symm v, hb', mapBlockingMove e.symm N₁ _ _⟩
  refine ⟨G', inferInstance, fun u => color r (e.symm u), p',
    mapMatching e (mu1 r), mapMatching e (mu r hr), mapMatching e (mu0 r hr),
    fun u v h => color_valid hr _ _ h,
    (hstab_iff (mu1 r)).mpr (mu1_isKStable hr),
    (hstab_iff (mu r hr)).mpr (mu_isKStable hr),
    fun u hu => by
      have hne : (mu0 r hr).val (e.symm u) ≠ e.symm u := fun h => hu (by simp [h])
      simp [mu0_isSubmatching hr (e.symm u) hne],
    fun hst => mu0_not_isKStable hr ((hstab_iff (mu0 r hr)).mp hst), ?_, ?_⟩
  · obtain ⟨σ, hd, h0, hend⟩ := mu0_to_mu_exact hr
    exact ⟨fun t => mapMatching e (σ t),
      ⟨(hacc_iff _).mpr hd.1, fun t => hstep_fwd _ _ (hd.2 t)⟩,
      by simp [h0], by simp [hend]⟩
  · intro h σ hd h0 hend
    let σ' : Fin (h + 1) → Matching (V r) := fun t => mapMatching e.symm (σ t)
    have hd' : IsKDynamics (G r hr) (profile r hr).rank 1 σ' := by
      refine ⟨?_, fun t => hstep_bwd _ _ (hd.2 t)⟩
      have h0eq : σ 0 = mapMatching e (σ' 0) := (mapMatching_symm_cancel e (σ 0)).symm
      exact (hacc_iff _).mp (h0eq ▸ hd.1)
    have h0' : σ' 0 = mu0 r hr := by ext x; simp [σ', h0]
    have hend' : σ' (Fin.last h) = mu r hr := by ext x; simp [σ', hend]
    exact lower_bound_of_dynamics hr σ' hd' h0' hend'

end Roommates.Convergence.TargetLowerMore
