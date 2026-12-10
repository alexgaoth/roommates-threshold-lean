import Convergence.TargetLowerDef

/-!
# Linear lower bound 3 * r + 1 = (3/2) * n - 5 for target 1-stable reachability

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
    (`Roommates.Convergence.TargetLinear.kReachable_linear_of_submatching_kStable`): on each finite
    graph, from each submatching `μ₀` of a `1`-stable matching `μ₁` to each `1`-stable matching `μ`
    that is reached, at most `2 * Fintype.card α` moves.
  * `Convergence.TargetLinear` (`kReachable_linear_of_universal_kStable` and
    `kReachable_linear_of_universal_kStable_of_two_coloring`): when each acceptable matching that
    is not stable reaches `μ`, at most `3 * Fintype.card α + 5` moves (at most
    `3 * Fintype.card α + 1` on 2-colored graphs).
  * `Convergence.BipartiteK1Target` (`kReachable_short_of_submatching_kStable`): the quadratic
    upper bound for submatching starts.
- Where this family comes from: it was found by computation in a check of the linear upper
  bounds of this library (a cycle of length `2 * r`, a cycle of length 4 and a bridge, on
  `2 * r + 4` vertices); it is not from a paper. No earlier lower bound above `n` on the least
  number of moves from a submatching of a `1`-stable matching to a given `1`-stable matching
  that is reached was found in a search made for this file (not in Lean).

## What is in Lean
- For every `r ≥ 2`, on the 2-colored graph `G r hr` with `n = 2 * r + 4` vertices (`V r`),
  strict preference profile `profile r hr`, `1`-stable matchings `mu1 r` and `mu r hr`, and
  acceptable unstable submatching `mu0 r hr` of `mu1 r` (from `Convergence.TargetLowerDef`):
  * `lower_bound_of_dynamics`: every `1`-blocking dynamics from `mu0 r hr` to `mu r hr` has
    length `h ≥ 3 * r + 1`.
  * `lower_bound_card_of_dynamics`: the same bound written in terms of `Fintype.card (V r)` as
    `3 * Fintype.card (V r) ≤ 2 * h + 10`.
  * `target_lower_bound_family`: combined statement on `V r` bundling vertex count, 2-coloring,
    `1`-stability of `mu1 r` and `mu r hr`, submatching and instability of `mu0 r hr`, exact
    reachability in `3 * r + 1` moves, and the lower bound `3 * r + 1 ≤ h` on every `1`-blocking
    dynamics from `mu0 r hr` to `mu r hr`.
  * `exists_two_colored_target_lower_bound`: type-free existential theorem on `Fin (2 * r + 4)`
    combining the 2-colored graph, strict profile, `1`-stable matchings `μ₁` and `μ`, unstable
    submatching `μ₀` of `μ₁`, reachability in `3 * r + 1` moves, and the lower bound
    `3 * r + 1 ≤ h` for every `1`-blocking dynamics from `μ₀` to `μ`.

## What is not in Lean
- The best asymptotic constant between `3 / 2` and `2` for worst-case shortest `1`-blocking
  paths from a submatching of a `1`-stable matching to a reachable `1`-stable target.
- The largest value for a given number of agents. COMPUTED (not in Lean): a 2-colored
  instance on 12 agents has a submatching of a `1`-stable matching and a `1`-stable matching that
  is reached from it by 14 moves and by no fewer; that is one more than `3 * 4 + 1 = 13`. So this
  family does not give the largest value at 12 agents.
- Lower bounds for starting matchings that are not submatchings of a `1`-stable matching, or a
  Lean proof that `mu r hr` is universally reachable from every acceptable unstable matching in
  this family (universal-target / no-fragment instances).
- Complete preference lists, odd vertex counts, weak preferences (ties), higher thresholds
  `k ≥ 2`, and best-blocking-pair dynamics.

## Limits
- Uses strict incomplete preference lists (`GraphProfile`, maximum degree 3), even vertex counts
  `n = 2 * r + 4` (`r ≥ 2`), and ordinary blocking-pair stability (`k = 1`).
- Fixes one explicit 2-colored family, one submatching start `μ₀`, and one `1`-stable target
  `μ`; it does not prove a lower bound for complete lists or for starts outside submatchings of
  a `1`-stable matching.
- Leaves a gap between the asymptotic lower bound `(3 / 2) * n - 5` proved here and the upper
  bound `2 * n` of `Roommates.Convergence.TargetLinear.kReachable_linear_of_submatching_kStable`
  in `Convergence.TargetLinearCore`.
-/

namespace Roommates.Convergence.TargetLower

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
    · subst h2; simp only [h1, ↓reduceIte] at hafter; subst hafter
      exact Sym2.eq_swap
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
    by_cases hprev : (σ ⟨k, by omega⟩).val u = v
    · have hle : t₁ ≤ k := by
        by_contra hgt
        have heq : t₁ = k + 1 := by omega
        subst heq; exact hbefore hafter
      obtain ⟨t, ht1, ht2, hedge⟩ := ih hle (by omega) hbefore hprev
      exact ⟨t, ht1, by omega, hedge⟩
    · have hle : t₁ ≤ k := by
        by_contra hgt
        have heq : t₁ = k + 1 := by omega
        subst heq; exact hbefore hafter
      refine ⟨⟨k, by omega⟩, by simpa using hle, by simp, ?_⟩
      exact step_creates_edge hdyn ⟨k, by omega⟩ huv hprev hafter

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
            rw [hmi]; exact (σ t.castSucc).2 (stepLeft hdyn t)
          exact ⟨stepRight hdyn t, hux ▸ hstep, by simp [stepEdge, hux]⟩
        · have hux : (σ t.castSucc).val x = stepRight hdyn t := by
            rw [hmj]; exact (σ t.castSucc).2 (stepRight hdyn t)
          refine ⟨stepLeft hdyn t, ?_, by rw [hux]; exact Sym2.eq_swap⟩
          rw [hux]
          exact ⟨hstep.1.symm, fun h => hstep.2.1 (by rw [← h, (σ t.castSucc).2]),
            hstep.2.2.2, hstep.2.2.1⟩
      · exact absurd hafter hbefore

private def C2Intact {r : ℕ} (M : Matching (V r)) : Prop :=
  M.val .a0 = .b0 ∧ M.val .a1 = .b1 ∧ M.val .b0 = .a0 ∧ M.val .b1 = .a1

private theorem blockingPair_of_C2Intact {r : ℕ} (hr : 2 ≤ r) {M : Matching (V r)}
    (hacc : IsAcceptable (G r hr) M) (hc2 : C2Intact M) {i j : V r}
    (hb : IsKBlockingPair (G r hr) (profile r hr).rank 1 M i j)
    (htouch : i = .a0 ∨ i = .a1 ∨ i = .b0 ∨ i = .b1 ∨
              j = .a0 ∨ j = .a1 ∨ j = .b0 ∨ j = .b1) :
    s(i, j) = s(.m (lastIdx hr), .b0) ∧ M.val (.m (lastIdx hr)) = .m (lastIdx hr) := by
  rcases hb with ⟨hadj, hne, hi, hj⟩
  rcases hc2 with ⟨ha0, ha1, hb0, hb1⟩
  have hml_sing :
      3 + 1 ≤ (profile r hr).rank (.m (lastIdx hr)) (M.val (.m (lastIdx hr))) →
      M.val (.m (lastIdx hr)) = .m (lastIdx hr) := by
    intro hle
    rcases hacc (.m (lastIdx hr)) with hs | ha
    · exact hs
    · exfalso
      have := (profile r hr).rank_le (.m (lastIdx hr)) (M.val (.m (lastIdx hr))) ha
      have hdeg : (G r hr).degree (.m (lastIdx hr)) + 1 = 4 := by
        have := (profile r hr).rank_self (.m (lastIdx hr))
        simp [profile, GraphProfile.ofSurj, rankFun] at this; omega
      omega
  cases i <;> cases j <;> simp only [G, adj, profile, GraphProfile.ofSurj, rankFun,
    reduceCtorEq, or_false, or_true] at hadj htouch hi hj
  · subst hadj; exact ⟨rfl, hml_sing (by simpa [profile, GraphProfile.ofSurj, rankFun] using hi)⟩
  · rw [ha0] at hi; simp at hi
  · rw [ha0] at hi; simp at hi
  · rw [ha1] at hi; simp at hi
  · rw [ha1] at hi; simp at hi
  · subst hadj
    exact ⟨Sym2.eq_swap, hml_sing (by simpa [profile, GraphProfile.ofSurj, rankFun] using hj)⟩
  · rw [ha0] at hj; simp at hj
  · rw [ha1] at hj; simp at hj
  · rw [ha0] at hj; simp at hj
  · rw [ha1] at hj; simp at hj

private theorem exists_bridge_step {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr) :
    ∃ tbr : Fin h,
      (∀ t : Fin (h + 1), t.val ≤ tbr.val → C2Intact (σ t)) ∧
      stepEdge hdyn tbr = s(.m (lastIdx hr), .b0) ∧
      (σ tbr.castSucc).val (.m (lastIdx hr)) = .m (lastIdx hr) := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k ≤ h, ¬ C2Intact (σ ⟨k, by omega⟩) := by
    refine ⟨h, le_rfl, fun hc => ?_⟩
    have h1 := hc.1
    have hlast : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
    rw [hlast, hend] at h1
    simp [muFun] at h1
  let k0 := Nat.find hex
  obtain ⟨hk0_le, hk0_not⟩ := Nat.find_spec hex
  have hk0_pos : 0 < k0 := by
    by_contra hle
    have hz : k0 = 0 := by omega
    apply hk0_not
    have h0' : (⟨k0, by omega⟩ : Fin (h + 1)) = 0 := by ext; exact hz
    rw [h0', h0]; exact ⟨rfl, rfl, rfl, rfl⟩
  let tbr : Fin h := ⟨k0 - 1, by omega⟩
  have hintact : ∀ t : Fin (h + 1), t.val ≤ tbr.val → C2Intact (σ t) := by
    intro t ht
    by_contra hnot
    have hge : k0 ≤ t.val := Nat.find_min' hex ⟨by omega, hnot⟩
    simp [tbr] at ht; omega
  have hc2_br : C2Intact (σ tbr.castSucc) := hintact tbr.castSucc (by simp [tbr])
  have hnot_succ : ¬ C2Intact (σ tbr.succ) := by
    have heq : tbr.succ = ⟨k0, by omega⟩ := by ext; simp [tbr]; omega
    rwa [heq]
  have htouch : stepLeft hdyn tbr = .a0 ∨ stepLeft hdyn tbr = .a1 ∨
      stepLeft hdyn tbr = .b0 ∨ stepLeft hdyn tbr = .b1 ∨
      stepRight hdyn tbr = .a0 ∨ stepRight hdyn tbr = .a1 ∨
      stepRight hdyn tbr = .b0 ∨ stepRight hdyn tbr = .b1 := by
    by_contra hno
    push_neg at hno
    rcases hno with ⟨hl1, hl2, hl3, hl4, hr1, hr2, hr3, hr4⟩
    apply hnot_succ
    rcases hc2_br with ⟨ha0, ha1, hb0, hb1⟩
    have hstep := stepEq hdyn tbr
    have hkeep : ∀ x : V r, x ≠ stepLeft hdyn tbr → x ≠ stepRight hdyn tbr →
        x ≠ (σ tbr.castSucc).val (stepLeft hdyn tbr) →
        x ≠ (σ tbr.castSucc).val (stepRight hdyn tbr) →
        (σ tbr.succ).val x = (σ tbr.castSucc).val x := by
      intro x hx1 hx2 hx3 hx4
      rw [hstep]
      exact blockingMove_apply_other (σ tbr.castSucc) _ _ hx1 hx2 hx3 hx4
    have hne_m : ∀ (c p y : V r), (σ tbr.castSucc).val c = p → y ≠ p → c ≠ (σ tbr.castSucc).val y := by
      intro c p y hcp hyp heq
      apply hyp; rw [← hcp, heq, (σ tbr.castSucc).2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hkeep .a0 hl1.symm hr1.symm (hne_m .a0 .b0 _ ha0 hl3) (hne_m .a0 .b0 _ ha0 hr3), ha0]
    · rw [hkeep .a1 hl2.symm hr2.symm (hne_m .a1 .b1 _ ha1 hl4) (hne_m .a1 .b1 _ ha1 hr4), ha1]
    · rw [hkeep .b0 hl3.symm hr3.symm (hne_m .b0 .a0 _ hb0 hl1) (hne_m .b0 .a0 _ hb0 hr1), hb0]
    · rw [hkeep .b1 hl4.symm hr4.symm (hne_m .b1 .a1 _ hb1 hl2) (hne_m .b1 .a1 _ hb1 hr2), hb1]
  obtain ⟨hedge, hsing⟩ := blockingPair_of_C2Intact hr (isAcceptable_at hdyn tbr.castSucc)
    hc2_br (stepPair hdyn tbr) htouch
  exact ⟨tbr, hintact, hedge, hsing⟩

private theorem prev_single_step {r h : ℕ} {hr : 2 ≤ r} {σ : Fin (h + 1) → Matching (V r)}
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr)
    {tbr : Fin h} (hintact : ∀ t : Fin (h + 1), t.val ≤ tbr.val → C2Intact (σ t))
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < r)
    (hsing : ∃ t : ℕ, ∃ ht : t ≤ tbr.val,
      (σ ⟨t, Nat.lt_succ_of_le (le_trans ht (Nat.le_of_lt tbr.isLt))⟩).val (.m ⟨k, hkr⟩) =
        .m ⟨k, hkr⟩) :
    (∃ t : ℕ, ∃ ht : t ≤ tbr.val,
      (σ ⟨t, Nat.lt_succ_of_le (le_trans ht (Nat.le_of_lt tbr.isLt))⟩).val (.m ⟨k - 1, by omega⟩) =
        .m ⟨k - 1, by omega⟩) ∧
    (∃ p s q : Fin h,
      p.val < q.val ∧
      stepEdge hdyn p = s(.m ⟨k, hkr⟩, .w ⟨k - 1, by omega⟩) ∧
      stepEdge hdyn s = s(.m ⟨k - 1, by omega⟩, .w ⟨k - 1, by omega⟩) ∧
      stepEdge hdyn q = s(.m ⟨k, hkr⟩, .w ⟨k - 1, by omega⟩)) := by
  classical
  have htbr_lt : tbr.val < h := tbr.isLt
  let mk : Fin r := ⟨k, hkr⟩
  let mk1 : Fin r := ⟨k - 1, by omega⟩
  have hprev_k : prevIdx hr mk = mk1 := by ext; simp [prevIdx, mk, mk1]; omega
  have hnext_k1 : nextIdx hr mk1 = mk := by
    ext; simp only [nextIdx, mk, mk1]; split_ifs <;> omega
  have hne_k : mk ≠ mk1 := by intro heq; have := congrArg Fin.val heq; simp [mk, mk1] at this; omega
  have hk0 : mk ≠ zeroIdx hr := by intro heq; have := congrArg Fin.val heq; simp [mk, zeroIdx] at this; omega
  have hk1_nl : mk1 ≠ lastIdx hr := by
    intro heq; have := congrArg Fin.val heq; simp [mk1, lastIdx] at this; omega
  have hmk1_ne_prev : mk1 ≠ prevIdx hr mk1 := by
    intro heq; have := congrArg Fin.val heq; simp only [prevIdx, mk1] at this; split_ifs at this <;> omega
  let T := Nat.find hsing
  obtain ⟨hT_le, hT_sing⟩ := Nat.find_spec hsing
  have hT_pos : 0 < T := by
    by_contra hle
    have hz : T = 0 := by omega
    have h0' : (⟨T, Nat.lt_succ_of_le (le_trans hT_le (Nat.le_of_lt htbr_lt))⟩ : Fin (h + 1)) = 0 := by
      ext; exact hz
    rw [h0', h0] at hT_sing
    simp [mu0Fun] at hT_sing
    exact hk0 hT_sing
  let s_idx : Fin h := ⟨T - 1, by omega⟩
  have hs_lt_T : s_idx.val < T := by simp [s_idx]; omega
  have hs_succ : s_idx.succ = ⟨T, Nat.lt_succ_of_le (le_trans hT_le (Nat.le_of_lt htbr_lt))⟩ := by
    ext; simp [s_idx]; omega
  have hs_notsing : (σ s_idx.castSucc).val (.m mk) ≠ .m mk := by
    intro heq
    have hge : T ≤ s_idx.val := Nat.find_min' hsing ⟨by omega, heq⟩
    omega
  have hs_after : (σ s_idx.succ).val (.m mk) = .m mk := by rwa [hs_succ]
  obtain ⟨v, hbv, hedge_s⟩ := step_of_becomes_single hdyn s_idx hs_notsing hs_after
  have hacc_s := isAcceptable_at hdyn s_idx.castSucc
  have hadj_mu : (G r hr).Adj (.m mk) ((σ s_idx.castSucc).val (.m mk)) := by
    rcases hacc_s (.m mk) with h1 | h2
    · exact absurd h1 hs_notsing
    · exact h2
  have hu_eq : (σ s_idx.castSucc).val (.m mk) = .w mk1 := by
    have hc2_s := hintact s_idx.castSucc (by simp [s_idx]; omega)
    cases hu : (σ s_idx.castSucc).val (.m mk) with
    | w j =>
      rw [hu] at hadj_mu hbv
      simp only [G, adj] at hadj_mu
      rcases hadj_mu with rfl | hjp
      · exfalso
        have hu_rk : (profile r hr).rank (.w mk) (.m mk) = 1 := by
          simp [profile, GraphProfile.ofSurj, rankFun]
        have hpos := (profile r hr).rank_pos (.w mk) v hbv.1
        have hinv : (σ s_idx.castSucc).val (.w mk) = .m mk := by
          rw [← hu]; exact (σ s_idx.castSucc).2 (.m mk)
        have hbi := hbv.2.2.1
        rw [hinv, hu_rk] at hbi; omega
      · rw [hjp, hprev_k]
    | b0 =>
      exfalso
      have hb0 := hc2_s.2.2.1
      have hinv : (σ s_idx.castSucc).val .b0 = .m mk := by
        rw [← hu]; exact (σ s_idx.castSucc).2 (.m mk)
      rw [hb0] at hinv; exact V.noConfusion hinv
    | m _ | a0 | a1 | b1 => rw [hu] at hadj_mu; simp [G, adj] at hadj_mu
  have hv_eq : v = .m mk1 := by
    rw [hu_eq] at hbv
    have hinv : (σ s_idx.castSucc).val (.w mk1) = .m mk := by
      rw [← hu_eq]; exact (σ s_idx.castSucc).2 (.m mk)
    have hbi := hbv.2.2.1
    rw [hinv] at hbi
    have hr2 : (profile r hr).rank (.w mk1) (.m mk) = 2 := by
      simp [profile, GraphProfile.ofSurj, rankFun, hne_k, hnext_k1]
    rw [hr2] at hbi
    have hadj_v := hbv.1
    cases v with
    | m i =>
      simp only [G, adj] at hadj_v
      rcases hadj_v with rfl | hjp
      · rfl
      · exfalso
        have hi_eq : i = mk := by
          have hi_lt := i.isLt
          have hval := congrArg Fin.val hjp
          simp only [prevIdx, mk1] at hval
          ext; simp only [mk]; split_ifs at hval <;> omega
        subst hi_eq
        simp [profile, GraphProfile.ofSurj, rankFun, hne_k, hnext_k1] at hbi
    | w _ | a0 | a1 | b0 | b1 => simp [G, adj] at hadj_v
  have hmk1_sing : (σ s_idx.castSucc).val (.m mk1) = .m mk1 := by
    rw [hu_eq, hv_eq] at hbv
    have hbj := hbv.2.2.2
    have hr2 : (profile r hr).rank (.m mk1) (.w mk1) = 2 := by
      simp [profile, GraphProfile.ofSurj, rankFun, hmk1_ne_prev]
    rw [hr2] at hbj
    rcases hacc_s (.m mk1) with hs | ha
    · exact hs
    · exfalso
      have hle := (profile r hr).rank_le (.m mk1) ((σ s_idx.castSucc).val (.m mk1)) ha
      have hdeg : (G r hr).degree (.m mk1) + 1 = 3 := by
        have := (profile r hr).rank_self (.m mk1)
        simp [profile, GraphProfile.ofSurj, rankFun, hk1_nl] at this; omega
      omega
  have hp_ex : ∃ p : Fin h, p.val < s_idx.val ∧ stepEdge hdyn p = s(.m mk, .w mk1) := by
    have hb0 : (σ ⟨0, by omega⟩).val (.m mk) ≠ .w mk1 := by
      have h0' : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := rfl
      rw [h0', h0]; simp [mu0Fun, hk0, hne_k]
    have ha_s : (σ ⟨s_idx.val, by omega⟩).val (.m mk) = .w mk1 := hu_eq
    obtain ⟨p, _, hp_lt, hp_e⟩ :=
      exists_step_of_partner_change hdyn (Nat.zero_le _) (by omega) (by simp) hb0 ha_s
    exact ⟨p, hp_lt, hp_e⟩
  have hq_ex : ∃ q : Fin h, T ≤ q.val ∧ stepEdge hdyn q = s(.m mk, .w mk1) := by
    have hbT : (σ ⟨T, by omega⟩).val (.m mk) ≠ .w mk1 := by rw [hT_sing]; simp
    have hah : (σ ⟨h, by omega⟩).val (.m mk) = .w mk1 := by
      have hl : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
      rw [hl, hend]; simp [muFun, hprev_k]
    obtain ⟨q, hq_ge, _, hq_e⟩ :=
      exists_step_of_partner_change hdyn (by omega) le_rfl (by simp) hbT hah
    exact ⟨q, hq_ge, hq_e⟩
  obtain ⟨p, hp_lt, hp_e⟩ := hp_ex
  obtain ⟨q, hq_ge, hq_e⟩ := hq_ex
  refine ⟨⟨s_idx.val, by simp [s_idx]; omega, hmk1_sing⟩, p, s_idx, q, by omega, hp_e, ?_, hq_e⟩
  rw [hedge_s, hu_eq, hv_eq, Sym2.eq_swap]

private inductive StepTag (r : ℕ) where
  | fBefore (k : Fin (r - 1))
  | fAfter (k : Fin (r - 1))
  | eMid (k : Fin (r - 1))
  | fZero
  | bridge
  | gZero
  | gOne
  deriving DecidableEq

private def stepTagEquiv (r : ℕ) :
    StepTag r ≃ ((Fin (r - 1) ⊕ Fin (r - 1)) ⊕ Fin (r - 1)) ⊕ Fin 4 where
  toFun
    | .fBefore k => Sum.inl (Sum.inl (Sum.inl k))
    | .fAfter k => Sum.inl (Sum.inl (Sum.inr k))
    | .eMid k => Sum.inl (Sum.inr k)
    | .fZero => Sum.inr 0
    | .bridge => Sum.inr 1
    | .gZero => Sum.inr 2
    | .gOne => Sum.inr 3
  invFun
    | Sum.inl (Sum.inl (Sum.inl k)) => .fBefore k
    | Sum.inl (Sum.inl (Sum.inr k)) => .fAfter k
    | Sum.inl (Sum.inr k) => .eMid k
    | Sum.inr ⟨0, _⟩ => .fZero
    | Sum.inr ⟨1, _⟩ => .bridge
    | Sum.inr ⟨2, _⟩ => .gZero
    | Sum.inr ⟨3, _⟩ => .gOne
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ((k | k) | k) | ⟨n, hn⟩
    · rfl
    · rfl
    · rfl
    · match n, hn with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl

private instance instFintypeStepTag (r : ℕ) : Fintype (StepTag r) :=
  Fintype.ofEquiv _ (stepTagEquiv r).symm

private theorem card_stepTag {r : ℕ} (hr : 2 ≤ r) :
    Fintype.card (StepTag r) = 3 * r + 1 := by
  rw [Fintype.card_congr (stepTagEquiv r)]
  simp [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Every `1`-blocking dynamics from `mu0 r hr` to `mu r hr` has length at least `3 * r + 1`. -/
theorem lower_bound_of_dynamics {r : ℕ} (hr : 2 ≤ r) {h : ℕ}
    (σ : Fin (h + 1) → Matching (V r))
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr) :
    3 * r + 1 ≤ h := by
  classical
  obtain ⟨tbr, hintact, hbr_e, hbr_sing⟩ := exists_bridge_step hdyn h0 hend
  have htbr_lt : tbr.val < h := tbr.isLt
  have hsing_all : ∀ d : ℕ, d < r →
      ∃ t : ℕ, ∃ ht : t ≤ tbr.val,
        (σ ⟨t, Nat.lt_succ_of_le (le_trans ht (Nat.le_of_lt htbr_lt))⟩).val
          (.m ⟨r - 1 - d, by omega⟩) = .m ⟨r - 1 - d, by omega⟩ := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨tbr.val, le_rfl, ?_⟩
      simpa [lastIdx] using hbr_sing
    | succ d ih =>
      have hprev := prev_single_step hdyn h0 hend hintact (k := r - 1 - d) (by omega) (by omega)
        (ih (by omega))
      have heq : r - 1 - d - 1 = r - 1 - (d + 1) := by omega
      simpa [heq] using hprev.1
  have htri : ∀ j : Fin (r - 1),
      ∃ p s q : Fin h,
        p.val < q.val ∧
        stepEdge hdyn p = s(.m ⟨j.val + 1, by omega⟩, .w ⟨j.val, by omega⟩) ∧
        stepEdge hdyn s = s(.m ⟨j.val, by omega⟩, .w ⟨j.val, by omega⟩) ∧
        stepEdge hdyn q = s(.m ⟨j.val + 1, by omega⟩, .w ⟨j.val, by omega⟩) := by
    intro j
    have hj := j.isLt
    have hsing_j := hsing_all (r - 2 - j.val) (by omega)
    have hk_eq : r - 1 - (r - 2 - j.val) = j.val + 1 := by omega
    have hsing_j' : ∃ t : ℕ, ∃ ht : t ≤ tbr.val,
        (σ ⟨t, Nat.lt_succ_of_le (le_trans ht (Nat.le_of_lt htbr_lt))⟩).val
          (.m ⟨j.val + 1, by omega⟩) = .m ⟨j.val + 1, by omega⟩ := by
      simpa [hk_eq] using hsing_j
    have hres := (prev_single_step hdyn h0 hend hintact (k := j.val + 1) (by omega) (by omega)
      hsing_j').2
    simpa using hres
  have hf0_ex : ∃ t : Fin h, stepEdge hdyn t = s(.m (zeroIdx hr), .w (lastIdx hr)) := by
    have hb : (σ ⟨0, by omega⟩).val (.m (zeroIdx hr)) ≠ .w (lastIdx hr) := by
      have h0' : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := rfl
      rw [h0', h0]; simp [mu0Fun]
    have ha : (σ ⟨h, by omega⟩).val (.m (zeroIdx hr)) = .w (lastIdx hr) := by
      have hl : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
      rw [hl, hend]; simp [muFun, prevIdx, zeroIdx, lastIdx]
    obtain ⟨t, _, _, he⟩ := exists_step_of_partner_change hdyn (Nat.zero_le _) le_rfl (by simp) hb ha
    exact ⟨t, he⟩
  have hg0_ex : ∃ t : Fin h, stepEdge hdyn t = s(.a0, .b1) := by
    have hb : (σ ⟨0, by omega⟩).val .a0 ≠ .b1 := by
      have h0' : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := rfl
      rw [h0', h0]; simp [mu0Fun]
    have ha : (σ ⟨h, by omega⟩).val .a0 = .b1 := by
      have hl : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
      rw [hl, hend]; rfl
    obtain ⟨t, _, _, he⟩ := exists_step_of_partner_change hdyn (Nat.zero_le _) le_rfl (by simp) hb ha
    exact ⟨t, he⟩
  have hg1_ex : ∃ t : Fin h, stepEdge hdyn t = s(.a1, .b0) := by
    have hb : (σ ⟨0, by omega⟩).val .a1 ≠ .b0 := by
      have h0' : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := rfl
      rw [h0', h0]; simp [mu0Fun]
    have ha : (σ ⟨h, by omega⟩).val .a1 = .b0 := by
      have hl : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
      rw [hl, hend]; rfl
    obtain ⟨t, _, _, he⟩ := exists_step_of_partner_change hdyn (Nat.zero_le _) le_rfl (by simp) hb ha
    exact ⟨t, he⟩
  let tagStep : StepTag r → Fin h
    | .fBefore j => (htri j).choose
    | .fAfter j => (htri j).choose_spec.choose_spec.choose
    | .eMid j => (htri j).choose_spec.choose
    | .fZero => hf0_ex.choose
    | .bridge => tbr
    | .gZero => hg0_ex.choose
    | .gOne => hg1_ex.choose
  have htagEdge : ∀ x : StepTag r, stepEdge hdyn (tagStep x) = match x with
    | .fBefore j => s(.m ⟨j.val + 1, by omega⟩, .w ⟨j.val, by omega⟩)
    | .fAfter j => s(.m ⟨j.val + 1, by omega⟩, .w ⟨j.val, by omega⟩)
    | .eMid j => s(.m ⟨j.val, by omega⟩, .w ⟨j.val, by omega⟩)
    | .fZero => s(.m (zeroIdx hr), .w (lastIdx hr))
    | .bridge => s(.m (lastIdx hr), .b0)
    | .gZero => s(.a0, .b1)
    | .gOne => s(.a1, .b0) := by
    intro x; cases x with
    | fBefore j => exact (htri j).choose_spec.choose_spec.choose_spec.2.1
    | fAfter j => exact (htri j).choose_spec.choose_spec.choose_spec.2.2.2
    | eMid j => exact (htri j).choose_spec.choose_spec.choose_spec.2.2.1
    | fZero => exact hf0_ex.choose_spec
    | bridge => exact hbr_e
    | gZero => exact hg0_ex.choose_spec
    | gOne => exact hg1_ex.choose_spec
  have hlt_ba : ∀ j : Fin (r - 1), (tagStep (.fBefore j)).val < (tagStep (.fAfter j)).val :=
    fun j => (htri j).choose_spec.choose_spec.choose_spec.1
  have hinj : Function.Injective tagStep := by
    intro x y hxy
    have hedge : stepEdge hdyn (tagStep x) = stepEdge hdyn (tagStep y) := congrArg _ hxy
    rw [htagEdge x, htagEdge y] at hedge
    cases x <;> cases y <;> simp only [Sym2.eq_iff, V.m.injEq, V.w.injEq, Fin.mk.injEq,
      reduceCtorEq, false_and, or_false, and_false] at hedge
    · exact congrArg StepTag.fBefore (Fin.ext (by omega))
    · rename_i j₁ j₂
      have hjeq : j₁ = j₂ := Fin.ext (by omega)
      subst hjeq
      have hlt := hlt_ba j₁
      have heq := congrArg Fin.val hxy
      omega
    · omega
    · have := hedge.1; simp [zeroIdx] at this
    · rename_i j₁ j₂
      have hjeq : j₁ = j₂ := Fin.ext (by omega)
      subst hjeq
      have hlt := hlt_ba j₁
      have heq := congrArg Fin.val hxy
      omega
    · exact congrArg StepTag.fAfter (Fin.ext (by omega))
    · omega
    · have := hedge.1; simp [zeroIdx] at this
    · omega
    · omega
    · exact congrArg StepTag.eMid (Fin.ext hedge.1)
    · have := hedge.2; simp [lastIdx] at this; omega
    · have := hedge.1; simp [zeroIdx] at this
    · have := hedge.1; simp [zeroIdx] at this
    · have := hedge.2; simp [lastIdx] at this; omega
    · rfl
    · rfl
    · rfl
    · rfl
  have hcard := Fintype.card_le_of_injective tagStep hinj
  rw [card_stepTag hr, Fintype.card_fin] at hcard
  exact hcard

/-- Lower bound expressed in terms of `Fintype.card (V r) = 2 * r + 4`:
`3 * Fintype.card (V r) ≤ 2 * h + 10`. -/
theorem lower_bound_card_of_dynamics {r : ℕ} (hr : 2 ≤ r) {h : ℕ}
    (σ : Fin (h + 1) → Matching (V r))
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr) :
    3 * Fintype.card (V r) ≤ 2 * h + 10 := by
  have h1 := lower_bound_of_dynamics hr σ hdyn h0 hend
  have hc := card_V r
  omega

/-- Combined statement on `V r` for every `r ≥ 2`: 2-colored graph on `2 * r + 4` vertices,
`1`-stable matchings `μ₁` and `μ`, unstable submatching `μ₀` of `μ₁` (acceptability of `μ₀`
follows from `IsKDynamics` at step 0 and is proved separately as `mu0_isAcceptable`), exact
reachability in `3 * r + 1` moves, and lower bound `3 * r + 1 ≤ h` on every `1`-dynamics
from `μ₀` to `μ`. -/
theorem target_lower_bound_family {r : ℕ} (hr : 2 ≤ r) :
    Fintype.card (V r) = 2 * r + 4 ∧
    (∀ u v : V r, (G r hr).Adj u v → color r u ≠ color r v) ∧
    IsKStable (G r hr) (profile r hr).rank 1 (mu1 r) ∧
    IsKStable (G r hr) (profile r hr).rank 1 (mu r hr) ∧
    BipartiteK1Target.IsSubmatching (mu0 r hr) (mu1 r) ∧
    ¬ IsKStable (G r hr) (profile r hr).rank 1 (mu0 r hr) ∧
    (∃ σ : Fin ((3 * r + 1) + 1) → Matching (V r),
      IsKDynamics (G r hr) (profile r hr).rank 1 σ ∧
      σ 0 = mu0 r hr ∧ σ (Fin.last (3 * r + 1)) = mu r hr) ∧
    (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (V r)),
      IsKDynamics (G r hr) (profile r hr).rank 1 σ →
      σ 0 = mu0 r hr → σ (Fin.last h) = mu r hr → 3 * r + 1 ≤ h) :=
  ⟨card_V r, color_valid hr, mu1_isKStable hr, mu_isKStable hr, mu0_isSubmatching hr,
    mu0_not_isKStable hr, mu0_to_mu_exact hr, fun _ σ hd h0 he =>
      lower_bound_of_dynamics hr σ hd h0 he⟩

private def equivFin (r : ℕ) : V r ≃ Fin (2 * r + 4) where
  toFun
    | .m i => ⟨i.val, by omega⟩
    | .w i => ⟨r + i.val, by omega⟩
    | .a0 => ⟨2 * r, by omega⟩
    | .a1 => ⟨2 * r + 1, by omega⟩
    | .b0 => ⟨2 * r + 2, by omega⟩
    | .b1 => ⟨2 * r + 3, by omega⟩
  invFun x :=
    if h1 : x.val < r then .m ⟨x.val, h1⟩
    else if h2 : x.val < 2 * r then .w ⟨x.val - r, by omega⟩
    else if x.val = 2 * r then .a0
    else if x.val = 2 * r + 1 then .a1
    else if x.val = 2 * r + 2 then .b0
    else .b1
  left_inv x := by
    cases x with
    | m i =>
      have hi := i.isLt; simp [hi]
    | w i =>
      have hi := i.isLt
      have h1 : ¬ r + i.val < r := by omega
      have h2 : r + i.val < 2 * r := by omega
      simp [h1, h2]
    | a0 =>
      have h1 : ¬ 2 * r < r := by omega
      simp [h1]
    | a1 =>
      have h1 : ¬ 2 * r + 1 < r := by omega
      have h2 : ¬ 2 * r + 1 < 2 * r := by omega
      simp [h1, h2]
    | b0 =>
      have h1 : ¬ 2 * r + 2 < r := by omega
      have h2 : ¬ 2 * r + 2 < 2 * r := by omega
      simp [h1, h2]
    | b1 =>
      have h1 : ¬ 2 * r + 3 < r := by omega
      have h2 : ¬ 2 * r + 3 < 2 * r := by omega
      simp [h1, h2]
  right_inv x := by
    have hx := x.isLt; ext; dsimp only
    split_ifs <;> dsimp only <;> omega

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

/-- Type-free existential statement on `Fin (2 * r + 4)` for every `r ≥ 2`: there exist a
2-colored acceptability graph `G`, a strict preference profile `p`, `1`-stable matchings
`μ₁` and `μ`, and an unstable submatching `μ₀` of `μ₁` (whose acceptability follows from
`IsKDynamics` at step 0) such that `μ` is reached from `μ₀` in `3 * r + 1` moves and every
`1`-blocking dynamics from `μ₀` to `μ` has length at least `3 * r + 1`. -/
theorem exists_two_colored_target_lower_bound {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G' : SimpleGraph (Fin (2 * r + 4))) (inst : DecidableRel G'.Adj)
      (c : Fin (2 * r + 4) → Bool) (p : @GraphProfile _ _ G' inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 4))),
      (∀ u v, G'.Adj u v → c u ≠ c v) ∧
      IsKStable G' p.rank 1 μ₁ ∧
      IsKStable G' p.rank 1 μ ∧
      BipartiteK1Target.IsSubmatching μ₀ μ₁ ∧
      ¬ IsKStable G' p.rank 1 μ₀ ∧
      (∃ σ : Fin ((3 * r + 1) + 1) → Matching (Fin (2 * r + 4)),
        IsKDynamics G' p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last (3 * r + 1)) = μ) ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 4))),
        IsKDynamics G' p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 1 ≤ h) := by
  let e := equivFin r
  let G' : SimpleGraph (Fin (2 * r + 4)) := mapGraph e (G r hr)
  letI : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable ((G r hr).Adj (e.symm u) (e.symm v)))
  let p' : GraphProfile G' :=
    GraphProfile.ofSurj (fun u v => (profile r hr).rank (e.symm u) (e.symm v))
      (fun u => by dsimp only; rw [(profile r hr).rank_self (e.symm u)]; omega)
      (fun u v h => (profile r hr).rank_pos (e.symm u) (e.symm v) h)
      (fun u v h => (profile r hr).rank_lt_self h)
      (fun u v v' hv hv' heq => e.symm.injective ((profile r hr).rank_inj _ _ _ hv hv' heq))
      (fun u k h1 hlt => by
        dsimp only at hlt
        rw [(profile r hr).rank_self (e.symm u)] at hlt
        obtain ⟨j, hj, hjk⟩ := (profile r hr).exists_rank_eq (e.symm u) h1 (by omega)
        exact ⟨e j, by simpa [G', mapGraph] using hj, by simpa using hjk⟩)
  have hacc_iff : ∀ M : Matching (V r), IsAcceptable G' (mapMatching e M) ↔ IsAcceptable (G r hr) M := by
    intro M; constructor
    · intro h u; rcases h (e u) with h1 | h2
      · left; exact e.injective (by simpa using h1)
      · right; simpa [G', mapGraph] using h2
    · intro h u; rcases h (e.symm u) with h1 | h2
      · left; simp [h1]
      · right; simpa [G', mapGraph] using h2
  have hbp_iff : ∀ (M : Matching (V r)) (u v : Fin (2 * r + 4)),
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
      exact ⟨(hacc_iff M).mp ha, fun i j hb => hnb (e i) (e j) ((hbp_iff M (e i) (e j)).mpr (by simpa using hb))⟩
    · rintro ⟨ha, hnb⟩
      exact ⟨(hacc_iff M).mpr ha, fun u v hb => hnb (e.symm u) (e.symm v) ((hbp_iff M u v).mp hb)⟩
  have hstep_fwd : ∀ M₁ M₂ : Matching (V r),
      KBlockingStep (G r hr) (profile r hr).rank 1 M₁ M₂ →
      KBlockingStep G' p'.rank 1 (mapMatching e M₁) (mapMatching e M₂) := by
    rintro M₁ M₂ ⟨ha, i, j, hb, rfl⟩
    refine ⟨(hacc_iff M₁).mpr ha, e i, e j, (hbp_iff M₁ (e i) (e j)).mpr (by simpa using hb), ?_⟩
    exact mapBlockingMove e M₁ _ _
  have hstep_bwd : ∀ N₁ N₂ : Matching (Fin (2 * r + 4)),
      KBlockingStep G' p'.rank 1 N₁ N₂ →
      KBlockingStep (G r hr) (profile r hr).rank 1 (mapMatching e.symm N₁) (mapMatching e.symm N₂) := by
    rintro N₁ N₂ ⟨ha, u, v, hb, rfl⟩
    have hN1 : N₁ = mapMatching e (mapMatching e.symm N₁) := (mapMatching_symm_cancel e N₁).symm
    have ha' : IsAcceptable (G r hr) (mapMatching e.symm N₁) := (hacc_iff _).mp (hN1 ▸ ha)
    have hb' : IsKBlockingPair (G r hr) (profile r hr).rank 1 (mapMatching e.symm N₁)
        (e.symm u) (e.symm v) := (hbp_iff _ u v).mp (hN1 ▸ hb)
    refine ⟨ha', e.symm u, e.symm v, hb', ?_⟩
    exact mapBlockingMove e.symm N₁ _ _
  refine ⟨G', inferInstance, fun u => color r (e.symm u), p',
    mapMatching e (mu1 r), mapMatching e (mu r hr), mapMatching e (mu0 r hr),
    fun u v h => color_valid hr _ _ h,
    (hstab_iff _).mpr (mu1_isKStable hr),
    (hstab_iff _).mpr (mu_isKStable hr),
    fun u hu => by
      have hu' : (mu0 r hr).val (e.symm u) ≠ e.symm u := fun h => hu (by simp [h])
      simpa [mapMatching_apply] using congrArg e (mu0_isSubmatching hr (e.symm u) hu'),
    fun hst => mu0_not_isKStable hr ((hstab_iff _).mp hst),
    ?_, ?_⟩
  · obtain ⟨σ, hd, h0, hl⟩ := mu0_to_mu_exact hr
    exact ⟨fun t => mapMatching e (σ t), ⟨(hacc_iff _).mpr hd.1, fun t => hstep_fwd _ _ (hd.2 t)⟩,
      by simp [h0], by simp [hl]⟩
  · intro h σ hd h0 hl
    have hd' : IsKDynamics (G r hr) (profile r hr).rank 1 (fun t => mapMatching e.symm (σ t)) :=
      ⟨(hacc_iff _).mp (by rw [mapMatching_symm_cancel]; exact hd.1), fun t => hstep_bwd _ _ (hd.2 t)⟩
    have h0' : mapMatching e.symm (σ 0) = mu0 r hr := by ext x; simp [h0]
    have hl' : mapMatching e.symm (σ (Fin.last h)) = mu r hr := by ext x; simp [hl]
    exact lower_bound_of_dynamics hr _ hd' h0' hl'

end Roommates.Convergence.TargetLower
