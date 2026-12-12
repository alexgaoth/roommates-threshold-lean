import Convergence.TargetUpperDecomp

/-!
# Local move primitives for the (3/2) n - 4 target upper bound

## What is known
- `Convergence.Defs` defines `IsAcceptable`, `IsKStable`, `IsKBlockingPair`, `blockingMove`,
  `KBlockingStep`, and `IsKDynamics`.
- `Convergence.BipartiteK1TargetCore` defines `KReachableIn`, `WSet`, `BSet`, and proves
  `kReachableIn_refl`, `kReachableIn_single`, `kReachableIn_trans`.
- E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability in the roommate problem"
  (working paper, revised April 16, 2003; Theorem 1): when a stable matching exists and
  preferences are strict, from any unstable matching there exists a finite sequence of
  blocking-pair moves leading to some stable matching (no path-length bound is stated).

## What is in Lean
- Local `1`-blocking move lemmas with explicit frame conditions (`step_frame`), single-cycle
  unraveling lemmas (`cycle_unravel_full`, `cycle_unravel_leaf_multi`), static-pair and
  general-cycle node handlers (`proc_static`, `proc_cycle_general`), and chain-pivot handlers
  (`chain_wrap`, `proc_chain_pivot`).

## What is not in Lean
- The tree induction and `(3 / 2) * n - 4` bound are in `Convergence.TargetUpper`
  (not in this file).
- Whether `(3 / 2) * n - 4` is met for odd `n` or for `n ∈ {6, 8, 10}`.
- Starting matchings that are not submatchings of a `1`-stable matching, weak preferences
  (ties), and higher thresholds `k ≥ 2`.

## Limits
- Applies to finite simple graphs with strict preference profiles (`GraphProfile G`) and
  `k = 1` blocking-pair dynamics.
-/

namespace Roommates.Convergence.TargetUpper

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

section Moves

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- One `1`-blocking step `(u, v)` with its partner updates and frame condition. -/
theorem step_frame {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {M : Matching α} (hM : IsAcceptable G M) {u v : α}
    (hadj : G.Adj u v) (hne : M.val u ≠ v)
    (hu : p.rank u v < p.rank u (M.val u)) (hv : p.rank v u < p.rank v (M.val v)) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 1 M M' ∧ IsAcceptable G M' ∧
      M'.val u = v ∧ M'.val v = u ∧
      (M.val u ≠ u → M'.val (M.val u) = M.val u) ∧
      (M.val v ≠ v → M'.val (M.val v) = M.val v) ∧
      (∀ x, x ≠ u → x ≠ v → x ≠ M.val u → x ≠ M.val v → M'.val x = M.val x) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  let M' := blockingMove M huv hne
  have hstep : KBlockingStep G p.rank 1 M M' :=
    ⟨hM, u, v, ⟨hadj, hne, by omega, by omega⟩, rfl⟩
  refine ⟨M', kReachableIn_single hstep, hstep.isAcceptable_right,
    blockingMove_apply_left M huv hne, blockingMove_apply_right M huv hne,
    fun h => ?_, fun h => ?_,
    fun x h1 h2 h3 h4 => blockingMove_apply_other M huv hne h1 h2 h3 h4⟩
  · have h1 : M.val u ≠ u := h
    have h2 : M.val u ≠ v := hne
    simp [M', blockingMove, blockingMoveFun, h1, h2]
  · have h1 : M.val v ≠ u := fun heq => hne (by rw [← heq, M.2 v])
    have h2 : M.val v ≠ v := h
    simp [M', blockingMove, blockingMoveFun, h1, h2]

/-- Fire vertex `u` through a finite set `S` of disjoint `μ₁`-matched targets in `S.card` moves,
in decreasing order of `p.rank u ·`. -/
private theorem fire_finset {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ M : Matching α} (hM : IsAcceptable G M) {u : α} {S : Finset α}
    (hu_notin : ∀ v ∈ S, u ≠ v ∧ u ≠ μ₁.val v ∧ M.val u ≠ v ∧ M.val u ≠ μ₁.val v)
    (hpair_disj : ∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ → v₁ ≠ μ₁.val v₂)
    (hS : ∀ v ∈ S, G.Adj u v ∧ μ₁.val v ≠ v ∧ M.val v = μ₁.val v ∧
      p.rank u v < p.rank u (M.val u) ∧ p.rank v u < p.rank v (μ₁.val v)) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 S.card M M' ∧ IsAcceptable G M' ∧
      (S = ∅ → M' = M) ∧
      (S.Nonempty → ∃ v_last ∈ S, M'.val u = v_last ∧ M'.val v_last = u ∧
        (M.val u ≠ u → M'.val (M.val u) = M.val u) ∧
        (∀ v ∈ S, M'.val (μ₁.val v) = μ₁.val v ∧ (v ≠ v_last → M'.val v = v))) ∧
      (∀ x, x ≠ u → x ≠ M.val u → (∀ v ∈ S, x ≠ v ∧ x ≠ μ₁.val v) → M'.val x = M.val x) := by
  classical
  induction hcard : S.card generalizing M S with
  | zero =>
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hSe
    exact ⟨M, kReachableIn_refl hM, hM, fun _ => rfl, fun h => False.elim (Finset.not_nonempty_empty h),
      fun _ _ _ _ => rfl⟩
  | succ k ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀S, hv₀_max⟩ := S.exists_max_image (fun v => p.rank u v) hSne
    obtain ⟨hadj₀, hv₀_ne, hMv₀, hu_lt₀, hv_lt₀⟩ := hS v₀ hv₀S
    obtain ⟨huv₀, hu_mv₀, hMu_v₀, hMu_mv₀⟩ := hu_notin v₀ hv₀S
    obtain ⟨M₁, hkr₁, hM₁_acc, hM₁u, hM₁v₀, hM₁_old_u, hM₁_old_v₀, hM₁_fr⟩ :=
      step_frame p hM hadj₀ hMu_v₀ hu_lt₀ (by rw [hMv₀]; exact hv_lt₀)
    have hM₁_mv₀ : M₁.val (μ₁.val v₀) = μ₁.val v₀ := by
      rw [← hMv₀]; exact hM₁_old_v₀ (by rw [hMv₀]; exact hv₀_ne)
    let S' := S.erase v₀
    have hS'card : S'.card = k := by simp only [S']; have := Finset.card_erase_add_one hv₀S; omega
    have hu_notin' : ∀ v ∈ S', u ≠ v ∧ u ≠ μ₁.val v ∧ M₁.val u ≠ v ∧ M₁.val u ≠ μ₁.val v := by
      intro v hv; rcases Finset.mem_erase.mp hv with ⟨hvv₀, hvS⟩
      have h1 := hu_notin v hvS
      exact ⟨h1.1, h1.2.1, hM₁u.symm ▸ hvv₀.symm, hM₁u.symm ▸ hpair_disj v₀ hv₀S v hvS hvv₀.symm⟩
    have hS' : ∀ v ∈ S', G.Adj u v ∧ μ₁.val v ≠ v ∧ M₁.val v = μ₁.val v ∧
        p.rank u v < p.rank u (M₁.val u) ∧ p.rank v u < p.rank v (μ₁.val v) := by
      intro v hv; rcases Finset.mem_erase.mp hv with ⟨hvv₀, hvS⟩
      obtain ⟨hadj, hne, hMv, _, hvlt⟩ := hS v hvS
      have hM₁v : M₁.val v = μ₁.val v := by
        rw [hM₁_fr v (hu_notin v hvS).1.symm hvv₀ (hu_notin v hvS).2.2.1.symm
          (by rw [hMv₀]; exact hpair_disj v hvS v₀ hv₀S hvv₀), hMv]
      have hle := hv₀_max v hvS
      have hneq : p.rank u v ≠ p.rank u v₀ := fun h => hvv₀ (p.rank_inj u v v₀ hadj hadj₀ h)
      exact ⟨hadj, hne, hM₁v, by rw [hM₁u]; omega, hvlt⟩
    obtain ⟨M', hkr₂, hM'_acc, hM'_empty, hM'_ne, hM'_fr⟩ :=
      ih hM₁_acc hu_notin' (fun a ha b hb => hpair_disj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)) hS' hS'card
    have hkr : KReachableIn G p.rank 1 (k + 1) M M' := by
      rw [Nat.add_comm]; exact kReachableIn_trans hkr₁ hkr₂
    refine ⟨M', hkr, hM'_acc, fun h => False.elim (Finset.Nonempty.ne_empty hSne h), fun _ => ?_, ?_⟩
    · by_cases hS'e : S' = ∅
      · have hEq : M' = M₁ := hM'_empty hS'e
        subst hEq
        refine ⟨v₀, hv₀S, hM₁u, hM₁v₀, hM₁_old_u, fun v hvS => ?_⟩
        have hvv₀ : v = v₀ := by by_contra hne; exact Finset.notMem_empty v (hS'e ▸ Finset.mem_erase.mpr ⟨hne, hvS⟩)
        subst hvv₀; exact ⟨hM₁_mv₀, fun h => False.elim (h rfl)⟩
      · obtain ⟨v_last, hvl', hM'u, hM'vl, hM'_old_v₀, hM'_S'⟩ := hM'_ne (Finset.nonempty_iff_ne_empty.mpr hS'e)
        have hvlS : v_last ∈ S := Finset.mem_of_mem_erase hvl'
        have hv₀_ne_vl : v₀ ≠ v_last := (Finset.mem_erase.mp hvl').1.symm
        have hM'v₀ : M'.val v₀ = v₀ := by rw [← hM₁u]; exact hM'_old_v₀ (by rw [hM₁u]; exact huv₀.symm)
        have hM'mv₀ : M'.val (μ₁.val v₀) = μ₁.val v₀ := by
          rw [hM'_fr (μ₁.val v₀) hu_mv₀.symm (by rw [hM₁u]; exact hv₀_ne) (fun v hv => by
            rcases Finset.mem_erase.mp hv with ⟨hvv₀, hvS⟩
            refine ⟨(hpair_disj v hvS v₀ hv₀S hvv₀).symm, fun heq => hvv₀ ?_⟩
            calc v = μ₁.val (μ₁.val v) := (μ₁.2 v).symm
              _ = μ₁.val (μ₁.val v₀) := congrArg μ₁.val heq.symm
              _ = v₀ := μ₁.2 v₀), hM₁_mv₀]
        refine ⟨v_last, hvlS, hM'u, hM'vl, fun hMu => ?_, fun v hvS => ?_⟩
        · rw [hM'_fr (M.val u) hMu (by rw [hM₁u]; exact hMu_v₀) (fun v hv =>
            ⟨(hu_notin v (Finset.mem_of_mem_erase hv)).2.2.1, (hu_notin v (Finset.mem_of_mem_erase hv)).2.2.2⟩),
            hM₁_old_u hMu]
        · by_cases hvv₀ : v = v₀
          · subst hvv₀; exact ⟨hM'mv₀, fun _ => hM'v₀⟩
          · exact hM'_S' v (Finset.mem_erase.mpr ⟨hvv₀, hvS⟩)
    · intro x hxu hxMu hxS
      have hx_S' : ∀ v ∈ S', x ≠ v ∧ x ≠ μ₁.val v := fun v hv => hxS v (Finset.mem_of_mem_erase hv)
      rw [hM'_fr x hxu (by rw [hM₁u]; exact (hxS v₀ hv₀S).1) hx_S',
          hM₁_fr x hxu (hxS v₀ hv₀S).1 hxMu (by rw [hMv₀]; exact (hxS v₀ hv₀S).2)]

end Moves

section CyclePrimitives

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α}

omit [DecidableEq α] in
/-- `μ₁ (C.w i) = C.m i`. -/
theorem CycleData.mu1_w (C : CycleData p μ₁ μ) (i : Fin C.L) : μ₁.val (C.w i) = C.m i :=
  μ₁.2 _

omit [DecidableEq α] in
/-- `μ₁ (C.m i) = C.w i`. -/
theorem CycleData.mu1_m (C : CycleData p μ₁ μ) (i : Fin C.L) : μ₁.val (C.m i) = C.w i := rfl

/-- `C.m i ∈ C.verts`. -/
theorem CycleData.m_mem_verts (C : CycleData p μ₁ μ) (i : Fin C.L) : C.m i ∈ C.verts :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem C.m (Finset.mem_univ _))

/-- `C.w i ∈ C.verts`. -/
theorem CycleData.w_mem_verts (C : CycleData p μ₁ μ) (i : Fin C.L) : C.w i ∈ C.verts :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem C.w (Finset.mem_univ _))

/-- Membership in `C.verts`. -/
theorem CycleData.mem_verts_iff (C : CycleData p μ₁ μ) (x : α) :
    x ∈ C.verts ↔ (∃ i, C.m i = x) ∨ (∃ i, C.w i = x) := by
  simp [CycleData.verts]

/-- Forward sweep along `j = 1 .. k` (`k < C.L`): plays `(m 1, w 0), ..., (m k, w (k-1))`
in `k` moves, leaving `m 0` untouched, `w k` single, `(m j, w (j-1))` matched for `1 ≤ j ≤ k`,
and pairs `j > k` untouched. -/
private theorem cycle_forward_sweep (C : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M) {k : ℕ} (hk : k < C.L)
    (hw0 : M.val (C.w ⟨0, by have := C.hL; omega⟩) = C.w ⟨0, by have := C.hL; omega⟩)
    (hmu1 : ∀ j : Fin C.L, 1 ≤ j.val → j.val ≤ k → M.val (C.m j) = C.w j) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 k M M' ∧ IsAcceptable G M' ∧
      M'.val (C.w ⟨k, hk⟩) = C.w ⟨k, hk⟩ ∧
      (∀ j : Fin C.L, 1 ≤ j.val → j.val ≤ k →
        M'.val (C.m j) = C.w (C.prev j) ∧ M'.val (C.w (C.prev j)) = C.m j) ∧
      (∀ x, (∀ j : Fin C.L, j.val < k → x ≠ C.w j) →
            (∀ j : Fin C.L, 1 ≤ j.val → j.val ≤ k → x ≠ C.m j ∧ x ≠ C.w j) →
            M'.val x = M.val x) := by
  induction k with
  | zero =>
    exact ⟨M, kReachableIn_refl hM, hM, hw0, fun j h1 h2 => by omega, fun _ _ _ => rfl⟩
  | succ m ih =>
    have hm : m < C.L := by omega
    obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_wm, hM₁_done, hM₁_fr⟩ :=
      ih hm hw0 (fun j h1 h2 => hmu1 j h1 (by omega))
    let jm : Fin C.L := ⟨m, hm⟩
    let j1 : Fin C.L := ⟨m + 1, hk⟩
    have hprev_j1 : C.prev j1 = jm := by ext; simp [CycleData.prev, j1, jm]
    have hmu_j1 : μ.val (C.m j1) = C.w jm := by rw [C.mu_m, hprev_j1]
    have hM₁_m : M₁.val (C.m j1) = C.w j1 := by
      rw [hM₁_fr (C.m j1) (fun j _ => C.m_ne_w hstab₁ hstab j1 j)
        (fun j _ hj => ⟨fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j1] at this; omega,
          C.m_ne_w hstab₁ hstab j1 j⟩)]
      exact hmu1 j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)
    have hadj : G.Adj (C.m j1) (C.w jm) := by
      have hne : μ.val (C.m j1) ≠ C.m j1 := (matched_of_wSet p hstab₁ hstab (C.hm_W j1)).2
      rw [← hmu_j1]; exact (hstab.1 (C.m j1)).resolve_left hne
    have hM₁_ne : M₁.val (C.m j1) ≠ C.w jm := by
      rw [hM₁_m]; intro h; have := congrArg Fin.val (C.hw_inj h); dsimp [j1, jm] at this; omega
    have hm_lt : p.rank (C.m j1) (C.w jm) < p.rank (C.m j1) (M₁.val (C.m j1)) := by
      rw [hM₁_m, ← hmu_j1, ← C.mu1_m j1]; exact C.hm_W j1
    have hw_lt : p.rank (C.w jm) (C.m j1) < p.rank (C.w jm) (M₁.val (C.w jm)) := by
      rw [hM₁_wm]; exact p.rank_lt_self hadj.symm
    obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_m, hM₂_w, hM₂_old_m, _, hM₂_fr⟩ :=
      step_frame p hM₁_acc hadj hM₁_ne hm_lt hw_lt
    have hM₂_w1 : M₂.val (C.w j1) = C.w j1 := by
      rw [← hM₁_m]; exact hM₂_old_m (by rw [hM₁_m]; exact (C.m_ne_w hstab₁ hstab j1 j1).symm)
    refine ⟨M₂, kReachableIn_trans hkr₁ hkr₂, hM₂_acc, hM₂_w1, fun j h1 h2 => ?_, fun x hx1 hx2 => ?_⟩
    · by_cases hjm : j.val = m + 1
      · have hj : j = j1 := Fin.ext hjm; subst hj; rw [hprev_j1]; exact ⟨hM₂_m, hM₂_w⟩
      · have hle : j.val ≤ m := by omega
        obtain ⟨hm_j, hw_j⟩ := hM₁_done j h1 hle
        have hprev_lt : (C.prev j).val < m := by
          dsimp only [CycleData.prev]; split_ifs <;> omega
        have hm_eq : M₂.val (C.m j) = M₁.val (C.m j) :=
          hM₂_fr _ (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j1] at this; omega)
            (C.m_ne_w hstab₁ hstab j jm)
            (by rw [hM₁_m]; exact C.m_ne_w hstab₁ hstab j j1)
            (by rw [hM₁_wm]; exact C.m_ne_w hstab₁ hstab j jm)
        have hw_eq : M₂.val (C.w (C.prev j)) = M₁.val (C.w (C.prev j)) :=
          hM₂_fr _ (C.m_ne_w hstab₁ hstab j1 (C.prev j)).symm
            (fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jm] at this; omega)
            (by rw [hM₁_m]; exact fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [j1] at this; omega)
            (by rw [hM₁_wm]; exact fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jm] at this; omega)
        rw [hm_eq, hw_eq]; exact ⟨hm_j, hw_j⟩
    · have hx_m : x ≠ C.m j1 := (hx2 j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)).1
      have hx_w1 : x ≠ C.w j1 := (hx2 j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)).2
      have hx_wm : x ≠ C.w jm := hx1 jm (by dsimp [jm]; omega)
      rw [hM₂_fr x hx_m hx_wm (by rw [hM₁_m]; exact hx_w1) (by rw [hM₁_wm]; exact hx_wm),
          hM₁_fr x (fun j hj => hx1 j (by omega)) (fun j h1 h2 => hx2 j h1 (by omega))]

/-- Full unraveling of `C` in `C.L` moves starting with `w 0` single, pairs `1 .. L - 1` in `μ₁`,
and `m 0` preferring `w (L - 1) = μ (m 0)` over its current partner `M (m 0)` (which lies
outside `C.verts` or equals `m 0`). Ends with all of `C.verts` in `μ` and dumps `M (m 0)`. -/
theorem cycle_unravel_full (C : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M)
    (hw0 : M.val (C.w ⟨0, by have := C.hL; omega⟩) = C.w ⟨0, by have := C.hL; omega⟩)
    (hmu1 : ∀ j : Fin C.L, 1 ≤ j.val → M.val (C.m j) = C.w j)
    (hm0_lt : p.rank (C.m ⟨0, by have := C.hL; omega⟩) (C.w ⟨C.L - 1, by have := C.hL; omega⟩) <
      p.rank (C.m ⟨0, by have := C.hL; omega⟩) (M.val (C.m ⟨0, by have := C.hL; omega⟩)))
    (hm0_out : M.val (C.m ⟨0, by have := C.hL; omega⟩) = C.m ⟨0, by have := C.hL; omega⟩ ∨
      M.val (C.m ⟨0, by have := C.hL; omega⟩) ∉ C.verts) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 C.L M M' ∧ IsAcceptable G M' ∧
      (∀ x ∈ C.verts, M'.val x = μ.val x) ∧
      (M.val (C.m ⟨0, by have := C.hL; omega⟩) ≠ C.m ⟨0, by have := C.hL; omega⟩ →
        M'.val (M.val (C.m ⟨0, by have := C.hL; omega⟩)) = M.val (C.m ⟨0, by have := C.hL; omega⟩)) ∧
      (∀ x, x ∉ C.verts → x ≠ M.val (C.m ⟨0, by have := C.hL; omega⟩) → M'.val x = M.val x) := by
  have hL := C.hL
  let j0 : Fin C.L := ⟨0, by omega⟩
  let jlast : Fin C.L := ⟨C.L - 1, by omega⟩
  obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_wlast, hM₁_done, hM₁_fr⟩ :=
    cycle_forward_sweep C hstab₁ hstab hM (k := C.L - 1) (by omega) hw0 (fun j h1 _ => hmu1 j h1)
  have hM₁_m0 : M₁.val (C.m j0) = M.val (C.m j0) :=
    hM₁_fr (C.m j0) (fun j _ => C.m_ne_w hstab₁ hstab j0 j)
      (fun j h1 _ => ⟨fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0] at this; omega,
        C.m_ne_w hstab₁ hstab j0 j⟩)
  have hprev0 : C.prev j0 = jlast := by ext; simp [CycleData.prev, j0, jlast]
  have hmu_m0 : μ.val (C.m j0) = C.w jlast := by rw [C.mu_m, hprev0]
  have hadj : G.Adj (C.m j0) (C.w jlast) := by
    rw [← hmu_m0]; exact (hstab.1 (C.m j0)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W j0)).2
  have hM₁_ne : M₁.val (C.m j0) ≠ C.w jlast := by
    rw [hM₁_m0]; rcases hm0_out with h | h
    · rw [h]; exact C.m_ne_w hstab₁ hstab j0 jlast
    · exact fun heq => h (heq ▸ C.w_mem_verts jlast)
  have hm0_lt' : p.rank (C.m j0) (C.w jlast) < p.rank (C.m j0) (M₁.val (C.m j0)) := by
    rw [hM₁_m0]; exact hm0_lt
  have hwlast_lt : p.rank (C.w jlast) (C.m j0) < p.rank (C.w jlast) (M₁.val (C.w jlast)) := by
    rw [hM₁_wlast]; exact p.rank_lt_self hadj.symm
  obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_m0, hM₂_wlast, hM₂_old, _, hM₂_fr⟩ :=
    step_frame p hM₁_acc hadj hM₁_ne hm0_lt' hwlast_lt
  have hkr : KReachableIn G p.rank 1 C.L M M₂ := by
    have h1 : C.L - 1 + 1 = C.L := by omega
    rw [← h1]; exact kReachableIn_trans hkr₁ hkr₂
  refine ⟨M₂, hkr, hM₂_acc, ?_, ?_, ?_⟩
  · intro x hx
    rcases (C.mem_verts_iff x).mp hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · by_cases hj0 : j.val = 0
      · have hj : j = j0 := Fin.ext hj0; subst hj; rw [hM₂_m0, hmu_m0]
      · have h1 : 1 ≤ j.val := by omega
        have h2 : j.val ≤ C.L - 1 := by have := j.isLt; omega
        have hne_old : C.m j ≠ M₁.val (C.m j0) := by
          rw [hM₁_m0]; rcases hm0_out with h | h
          · rw [h]; exact fun heq => hj0 (congrArg Fin.val (C.hm_inj heq))
          · exact fun heq => h (heq ▸ C.m_mem_verts j)
        rw [hM₂_fr _ (fun heq => hj0 (congrArg Fin.val (C.hm_inj heq)))
          (C.m_ne_w hstab₁ hstab j jlast) hne_old
          (by rw [hM₁_wlast]; exact C.m_ne_w hstab₁ hstab j jlast),
          (hM₁_done j h1 h2).1, C.mu_m]
    · by_cases hjl : j.val = C.L - 1
      · have hj : j = jlast := Fin.ext hjl; subst hj
        have hnext_last : C.next jlast = j0 := by ext; simp [CycleData.next, jlast, j0]; omega
        rw [hM₂_wlast, C.mu_w, hnext_last]
      · have hjnext_ge : 1 ≤ (C.next j).val := by dsimp [CycleData.next]; have := j.isLt; split_ifs <;> omega
        have hjnext_le : (C.next j).val ≤ C.L - 1 := by have := (C.next j).isLt; omega
        have hne_old : C.w j ≠ M₁.val (C.m j0) := by
          rw [hM₁_m0]; rcases hm0_out with h | h
          · rw [h]; exact (C.m_ne_w hstab₁ hstab j0 j).symm
          · exact fun heq => h (heq ▸ C.w_mem_verts j)
        have hne_jl : C.w j ≠ C.w jlast := fun heq => hjl (congrArg Fin.val (C.hw_inj heq))
        rw [hM₂_fr _ (C.m_ne_w hstab₁ hstab j0 j).symm hne_jl hne_old (by rw [hM₁_wlast]; exact hne_jl)]
        have hd := (hM₁_done (C.next j) hjnext_ge hjnext_le).2
        rw [C.prev_next j] at hd; rw [hd, C.mu_w]
  · intro hne; rw [← hM₁_m0] at hne ⊢; exact hM₂_old hne
  · intro x hx hxold
    have hx_notin : ∀ j : Fin C.L, x ≠ C.m j ∧ x ≠ C.w j :=
      fun j => ⟨fun h => hx (h ▸ C.m_mem_verts j), fun h => hx (h ▸ C.w_mem_verts j)⟩
    rw [hM₂_fr x (hx_notin j0).1 (hx_notin jlast).2 (by rw [hM₁_m0]; exact hxold)
      (by rw [hM₁_wlast]; exact (hx_notin jlast).2),
      hM₁_fr x (fun j _ => (hx_notin j).2) (fun j _ _ => hx_notin j)]

/-- Prefix restore along `j = 0 .. k - 1` (`k < C.L`): starting with `m 0` single and
`M (w j) = m (next j)` for `j < k`, plays `(m 0, w 0), ..., (m (k-1), w (k-1))` in `k` moves,
restoring pairs `0 .. k - 1` to `μ₁`, leaving `m k` single, and touching no other vertices. -/
private theorem cycle_restore_prefix (C : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M) {k : ℕ} (hk : k < C.L)
    (hm0 : M.val (C.m ⟨0, by have := C.hL; omega⟩) = C.m ⟨0, by have := C.hL; omega⟩)
    (hmu : ∀ j : Fin C.L, j.val < k → M.val (C.w j) = C.m (C.next j)) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 k M M' ∧ IsAcceptable G M' ∧
      M'.val (C.m ⟨k, hk⟩) = C.m ⟨k, hk⟩ ∧
      (∀ j : Fin C.L, j.val < k → M'.val (C.m j) = C.w j ∧ M'.val (C.w j) = C.m j) ∧
      (∀ x, (∀ j : Fin C.L, j.val ≤ k → x ≠ C.m j) →
            (∀ j : Fin C.L, j.val < k → x ≠ C.w j) → M'.val x = M.val x) := by
  induction k with
  | zero =>
    exact ⟨M, kReachableIn_refl hM, hM, hm0, fun j hj => by omega, fun _ _ _ => rfl⟩
  | succ m ih =>
    have hm : m < C.L := by omega
    obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_mm, hM₁_done, hM₁_fr⟩ :=
      ih hm hm0 (fun j hj => hmu j (by omega))
    let jm : Fin C.L := ⟨m, hm⟩
    let j1 : Fin C.L := ⟨m + 1, hk⟩
    have hnext_jm : C.next jm = j1 := by ext; simp [CycleData.next, jm, j1, hk]
    have hM₁_wm : M₁.val (C.w jm) = C.m j1 := by
      rw [hM₁_fr (C.w jm) (fun j _ => (C.m_ne_w hstab₁ hstab j jm).symm)
        (fun j hj => fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jm] at this; omega),
        hmu jm (by dsimp [jm]; omega), hnext_jm]
    have hadj : G.Adj (C.m jm) (C.w jm) := by
      have hne : μ₁.val (C.m jm) ≠ C.m jm := (matched_of_wSet p hstab₁ hstab (C.hm_W jm)).1
      rw [← C.mu1_m jm]; exact (hstab₁.1 (C.m jm)).resolve_left hne
    have hM₁_ne : M₁.val (C.m jm) ≠ C.w jm := by
      rw [hM₁_mm]; exact C.m_ne_w hstab₁ hstab jm jm
    have hm_lt : p.rank (C.m jm) (C.w jm) < p.rank (C.m jm) (M₁.val (C.m jm)) := by
      rw [hM₁_mm]; exact p.rank_lt_self hadj
    have hw_lt : p.rank (C.w jm) (C.m jm) < p.rank (C.w jm) (M₁.val (C.w jm)) := by
      rw [hM₁_wm, ← C.mu1_w jm, ← hnext_jm, ← C.mu_w jm]; exact C.hw_B hstab₁ hstab jm
    obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_m, hM₂_w, _, hM₂_old_w, hM₂_fr⟩ :=
      step_frame p hM₁_acc hadj hM₁_ne hm_lt hw_lt
    have hM₂_m1 : M₂.val (C.m j1) = C.m j1 := by
      rw [← hM₁_wm]; exact hM₂_old_w (by rw [hM₁_wm]; exact C.m_ne_w hstab₁ hstab j1 jm)
    refine ⟨M₂, kReachableIn_trans hkr₁ hkr₂, hM₂_acc, hM₂_m1, fun j hj => ?_, fun x hx1 hx2 => ?_⟩
    · by_cases hjm : j.val = m
      · have hj' : j = jm := Fin.ext hjm; subst hj'; exact ⟨hM₂_m, hM₂_w⟩
      · have hlt : j.val < m := by omega
        obtain ⟨h1, h2⟩ := hM₁_done j hlt
        have hm_eq : M₂.val (C.m j) = M₁.val (C.m j) :=
          hM₂_fr _ (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [jm] at this; omega)
            (C.m_ne_w hstab₁ hstab j jm)
            (by rw [hM₁_mm]; exact fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [jm] at this; omega)
            (by rw [hM₁_wm]; exact fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j1] at this; omega)
        have hw_eq : M₂.val (C.w j) = M₁.val (C.w j) :=
          hM₂_fr _ (C.m_ne_w hstab₁ hstab jm j).symm
            (fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jm] at this; omega)
            (by rw [hM₁_mm]; exact (C.m_ne_w hstab₁ hstab jm j).symm)
            (by rw [hM₁_wm]; exact (C.m_ne_w hstab₁ hstab j1 j).symm)
        rw [hm_eq, hw_eq]; exact ⟨h1, h2⟩
    · rw [hM₂_fr x (hx1 jm (by dsimp [jm]; omega)) (hx2 jm (by dsimp [jm]; omega))
        (by rw [hM₁_mm]; exact hx1 jm (by dsimp [jm]; omega))
        (by rw [hM₁_wm]; exact hx1 j1 (by dsimp [j1]; omega)),
        hM₁_fr x (fun j hj => hx1 j (by omega)) (fun j hj => hx2 j (by omega))]

/-- Unraveling of `C` in `C.L` moves starting with pairs `0 .. L - 2` in `μ₁`, `w (L - 1)`
preferring `m 0 = μ (w (L - 1))` over `M (w (L - 1))`, and `m (L - 1)` preferring
`w (L - 2) = μ (m (L - 1))` over `M (m (L - 1))` (with both partners outside `C.verts` or self).
Ends with all of `C.verts` in `μ` and dumps both old partners. -/
private theorem cycle_unravel_from_last (C : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M)
    (hmu1 : ∀ j : Fin C.L, j.val < C.L - 1 → M.val (C.m j) = C.w j)
    (hwlast_lt : p.rank (C.w ⟨C.L - 1, by have := C.hL; omega⟩) (C.m ⟨0, by have := C.hL; omega⟩) <
      p.rank (C.w ⟨C.L - 1, by have := C.hL; omega⟩) (M.val (C.w ⟨C.L - 1, by have := C.hL; omega⟩)))
    (hmlast_lt : p.rank (C.m ⟨C.L - 1, by have := C.hL; omega⟩) (C.w ⟨C.L - 2, by have := C.hL; omega⟩) <
      p.rank (C.m ⟨C.L - 1, by have := C.hL; omega⟩) (M.val (C.m ⟨C.L - 1, by have := C.hL; omega⟩)))
    (hwlast_out : M.val (C.w ⟨C.L - 1, by have := C.hL; omega⟩) = C.w ⟨C.L - 1, by have := C.hL; omega⟩ ∨
      M.val (C.w ⟨C.L - 1, by have := C.hL; omega⟩) ∉ C.verts)
    (hmlast_out : M.val (C.m ⟨C.L - 1, by have := C.hL; omega⟩) = C.m ⟨C.L - 1, by have := C.hL; omega⟩ ∨
      M.val (C.m ⟨C.L - 1, by have := C.hL; omega⟩) ∉ C.verts) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 C.L M M' ∧ IsAcceptable G M' ∧
      (∀ x ∈ C.verts, M'.val x = μ.val x) ∧
      (M.val (C.w ⟨C.L - 1, by have := C.hL; omega⟩) ≠ C.w ⟨C.L - 1, by have := C.hL; omega⟩ →
        M'.val (M.val (C.w ⟨C.L - 1, by have := C.hL; omega⟩)) = M.val (C.w ⟨C.L - 1, by have := C.hL; omega⟩)) ∧
      (M.val (C.m ⟨C.L - 1, by have := C.hL; omega⟩) ≠ C.m ⟨C.L - 1, by have := C.hL; omega⟩ →
        M'.val (M.val (C.m ⟨C.L - 1, by have := C.hL; omega⟩)) = M.val (C.m ⟨C.L - 1, by have := C.hL; omega⟩)) ∧
      (∀ x, x ∉ C.verts → x ≠ M.val (C.w ⟨C.L - 1, by have := C.hL; omega⟩) →
        x ≠ M.val (C.m ⟨C.L - 1, by have := C.hL; omega⟩) → M'.val x = M.val x) := by
  have hL := C.hL
  let j0 : Fin C.L := ⟨0, by omega⟩
  let jlast : Fin C.L := ⟨C.L - 1, by omega⟩
  let jprev : Fin C.L := ⟨C.L - 2, by omega⟩
  have hprev0 : C.prev j0 = jlast := by ext; simp [CycleData.prev, j0, jlast]
  have hnext_last : C.next jlast = j0 := by ext; simp [CycleData.next, jlast, j0]; omega
  have hprev_last : C.prev jlast = jprev := by ext; dsimp [CycleData.prev, jlast, jprev]; split_ifs <;> omega
  have hnext_prev : C.next jprev = jlast := by ext; dsimp [CycleData.next, jprev, jlast]; split_ifs <;> omega
  have hmu_m0 : μ.val (C.m j0) = C.w jlast := by rw [C.mu_m, hprev0]
  have hmu_mlast : μ.val (C.m jlast) = C.w jprev := by rw [C.mu_m, hprev_last]
  have hadj0 : G.Adj (C.m j0) (C.w jlast) := by
    rw [← hmu_m0]; exact (hstab.1 (C.m j0)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W j0)).2
  have hMm0 : M.val (C.m j0) = C.w j0 := hmu1 j0 (by dsimp [j0]; omega)
  have hMm0_ne : M.val (C.m j0) ≠ C.w jlast := by
    rw [hMm0]; intro h; have := congrArg Fin.val (C.hw_inj h); dsimp [j0, jlast] at this; omega
  have hm0_lt : p.rank (C.m j0) (C.w jlast) < p.rank (C.m j0) (M.val (C.m j0)) := by
    rw [hMm0, ← hmu_m0, ← C.mu1_m j0]; exact C.hm_W j0
  -- Step 1: play (m 0, w (L - 1))
  obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_m0, hM₁_wlast, hM₁_old_m0, hM₁_old_wlast, hM₁_fr⟩ :=
    step_frame p hM hadj0 hMm0_ne hm0_lt hwlast_lt
  have hM₁_w0 : M₁.val (C.w j0) = C.w j0 := by
    rw [← hMm0]; exact hM₁_old_m0 (by rw [hMm0]; exact (C.m_ne_w hstab₁ hstab j0 j0).symm)
  have hM₁_mu1 : ∀ j : Fin C.L, 1 ≤ j.val → j.val ≤ C.L - 2 → M₁.val (C.m j) = C.w j := by
    intro j h1 h2
    have hne_out : C.m j ≠ M.val (C.w jlast) := by
      rcases hwlast_out with h | h
      · rw [h]; exact C.m_ne_w hstab₁ hstab j jlast
      · exact fun heq => h (heq ▸ C.m_mem_verts j)
    rw [hM₁_fr _ (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0] at this; omega)
      (C.m_ne_w hstab₁ hstab j jlast) (by rw [hMm0]; exact C.m_ne_w hstab₁ hstab j j0) hne_out]
    exact hmu1 j (by omega)
  -- Step 2: forward sweep j = 1 .. L - 2
  obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_wprev, hM₂_done, hM₂_fr⟩ :=
    cycle_forward_sweep C hstab₁ hstab hM₁_acc (k := C.L - 2) (by omega) hM₁_w0 hM₁_mu1
  have hM₂_mlast : M₂.val (C.m jlast) = M.val (C.m jlast) := by
    have hne_w : C.m jlast ≠ M.val (C.w jlast) := by
      rcases hwlast_out with h | h
      · rw [h]; exact C.m_ne_w hstab₁ hstab jlast jlast
      · exact fun heq => h (heq ▸ C.m_mem_verts jlast)
    rw [hM₂_fr (C.m jlast) (fun j _ => C.m_ne_w hstab₁ hstab jlast j)
      (fun j _ hj => ⟨fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [jlast] at this; omega,
        C.m_ne_w hstab₁ hstab jlast j⟩),
      hM₁_fr (C.m jlast) (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0, jlast] at this; omega)
        (C.m_ne_w hstab₁ hstab jlast jlast) (by rw [hMm0]; exact C.m_ne_w hstab₁ hstab jlast j0) hne_w]
  have hadj_last : G.Adj (C.m jlast) (C.w jprev) := by
    rw [← hmu_mlast]; exact (hstab.1 (C.m jlast)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W jlast)).2
  have hM₂_ne : M₂.val (C.m jlast) ≠ C.w jprev := by
    rw [hM₂_mlast]; rcases hmlast_out with h | h
    · rw [h]; exact C.m_ne_w hstab₁ hstab jlast jprev
    · exact fun heq => h (heq ▸ C.w_mem_verts jprev)
  -- Step 3: play (m (L - 1), w (L - 2))
  obtain ⟨M₃, hkr₃, hM₃_acc, hM₃_mlast, hM₃_wprev, hM₃_old_mlast, _, hM₃_fr⟩ :=
    step_frame p hM₂_acc hadj_last hM₂_ne (by rw [hM₂_mlast]; exact hmlast_lt)
      (by rw [hM₂_wprev]; exact p.rank_lt_self hadj_last.symm)
  have hkr : KReachableIn G p.rank 1 C.L M M₃ := by
    have h1 : 1 + (C.L - 2) + 1 = C.L := by omega
    rw [← h1]; exact kReachableIn_trans (kReachableIn_trans hkr₁ hkr₂) hkr₃
  have hne_mlast_verts : ∀ x ∈ C.verts, x ≠ C.m jlast → x ≠ M₂.val (C.m jlast) := by
    intro x hx hxm; rw [hM₂_mlast]; rcases hmlast_out with h | h
    · rw [h]; exact hxm
    · exact fun heq => h (heq ▸ hx)
  refine ⟨M₃, hkr, hM₃_acc, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (C.mem_verts_iff x).mp hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · by_cases hj0 : j.val = 0
      · have hj : j = j0 := Fin.ext hj0; subst hj
        rw [hM₃_fr _ (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0, jlast] at this; omega)
          (C.m_ne_w hstab₁ hstab j0 jprev) (hne_mlast_verts _ (C.m_mem_verts j0)
            (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0, jlast] at this; omega))
          (by rw [hM₂_wprev]; exact C.m_ne_w hstab₁ hstab j0 jprev),
          hM₂_fr _ (fun k _ => C.m_ne_w hstab₁ hstab j0 k)
            (fun k hk _ => ⟨fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0] at this; omega,
              C.m_ne_w hstab₁ hstab j0 k⟩),
          hM₁_m0, hmu_m0]
      · by_cases hjl : j.val = C.L - 1
        · have hj : j = jlast := Fin.ext hjl; subst hj; rw [hM₃_mlast, hmu_mlast]
        · have h1 : 1 ≤ j.val := by omega
          have h2 : j.val ≤ C.L - 2 := by have := j.isLt; omega
          have hne_l : C.m j ≠ C.m jlast := fun h => hjl (congrArg Fin.val (C.hm_inj h))
          rw [hM₃_fr _ hne_l (C.m_ne_w hstab₁ hstab j jprev)
            (hne_mlast_verts _ (C.m_mem_verts j) hne_l)
            (by rw [hM₂_wprev]; exact C.m_ne_w hstab₁ hstab j jprev),
            (hM₂_done j h1 h2).1, C.mu_m]
    · by_cases hjl : j.val = C.L - 1
      · have hj : j = jlast := Fin.ext hjl; subst hj
        have hne_p : C.w jlast ≠ C.w jprev := fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jlast, jprev] at this; omega
        rw [hM₃_fr _ (C.m_ne_w hstab₁ hstab jlast jlast).symm hne_p
          (hne_mlast_verts _ (C.w_mem_verts jlast) (C.m_ne_w hstab₁ hstab jlast jlast).symm)
          (by rw [hM₂_wprev]; exact hne_p),
          hM₂_fr _ (fun k hk => fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jlast] at this; omega)
            (fun k _ hk => ⟨(C.m_ne_w hstab₁ hstab k jlast).symm,
              fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jlast] at this; omega⟩),
          hM₁_wlast, C.mu_w, hnext_last]
      · by_cases hjp : j.val = C.L - 2
        · have hj : j = jprev := Fin.ext hjp; subst hj; rw [hM₃_wprev, C.mu_w, hnext_prev]
        · have hne_p : C.w j ≠ C.w jprev := fun h => hjp (congrArg Fin.val (C.hw_inj h))
          have hjnext_ge : 1 ≤ (C.next j).val := by dsimp [CycleData.next]; have := j.isLt; split_ifs <;> omega
          have hjnext_le : (C.next j).val ≤ C.L - 2 := by dsimp [CycleData.next]; have := j.isLt; split_ifs <;> omega
          rw [hM₃_fr _ (C.m_ne_w hstab₁ hstab jlast j).symm hne_p
            (hne_mlast_verts _ (C.w_mem_verts j) (C.m_ne_w hstab₁ hstab jlast j).symm)
            (by rw [hM₂_wprev]; exact hne_p)]
          have hd := (hM₂_done (C.next j) hjnext_ge hjnext_le).2
          rw [C.prev_next j] at hd; rw [hd, C.mu_w]
  · intro hne
    have hnotC : M.val (C.w jlast) ∉ C.verts := hwlast_out.resolve_left hne
    have hne_ml : M.val (C.w jlast) ≠ M.val (C.m jlast) := by
      intro heq
      have h2 : C.w jlast = C.m jlast := by
        calc C.w jlast = M.val (M.val (C.w jlast)) := (M.2 _).symm
          _ = M.val (M.val (C.m jlast)) := congrArg M.val heq
          _ = C.m jlast := M.2 _
      exact C.m_ne_w hstab₁ hstab jlast jlast h2.symm
    rw [hM₃_fr (M.val (C.w jlast)) (fun h => hnotC (h ▸ C.m_mem_verts jlast))
      (fun h => hnotC (h ▸ C.w_mem_verts jprev)) (by rw [hM₂_mlast]; exact hne_ml)
      (by rw [hM₂_wprev]; exact fun h => hnotC (h ▸ C.w_mem_verts jprev)),
      hM₂_fr (M.val (C.w jlast)) (fun j _ h => hnotC (h ▸ C.w_mem_verts j))
        (fun j _ _ => ⟨fun h => hnotC (h ▸ C.m_mem_verts j), fun h => hnotC (h ▸ C.w_mem_verts j)⟩),
      hM₁_old_wlast hne]
  · intro hne; rw [← hM₂_mlast] at hne ⊢; exact hM₃_old_mlast hne
  · intro x hx hxw hxm
    have hxn : ∀ j : Fin C.L, x ≠ C.m j ∧ x ≠ C.w j :=
      fun j => ⟨fun h => hx (h ▸ C.m_mem_verts j), fun h => hx (h ▸ C.w_mem_verts j)⟩
    rw [hM₃_fr x (hxn jlast).1 (hxn jprev).2 (by rw [hM₂_mlast]; exact hxm)
      (by rw [hM₂_wprev]; exact (hxn jprev).2),
      hM₂_fr x (fun j _ => (hxn j).2) (fun j _ _ => hxn j),
      hM₁_fr x (hxn j0).1 (hxn jlast).2 (by rw [hMm0]; exact (hxn j0).2) hxw]

/-- Static-pair handler: fires `Sx` from `x`, fires `Sy` from `y`, then plays `(x, y)` in
`Sx.card + Sy.card + 1` moves, leaving `{x, y}` matched in `μ₁` and every entry pair `{v, μ₁ v}`
for `v ∈ Sx ∪ Sy` completely single. -/
theorem proc_static (p : GraphProfile G) {μ₁ M : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hM : IsAcceptable G M)
    {x y : α} (hy : y = μ₁.val x) (hxy : x ≠ y)
    (hMx : M.val x = x) (hMy : M.val y = y)
    {Sx Sy : Finset α} (hdisj : Disjoint Sx Sy)
    (hxy_notin : ∀ v ∈ Sx ∪ Sy, x ≠ v ∧ x ≠ μ₁.val v ∧ y ≠ v ∧ y ≠ μ₁.val v)
    (hpair_disj : ∀ v₁ ∈ Sx ∪ Sy, ∀ v₂ ∈ Sx ∪ Sy, v₁ ≠ v₂ → v₁ ≠ μ₁.val v₂)
    (hSx : ∀ v ∈ Sx, G.Adj x v ∧ μ₁.val v ≠ v ∧ M.val v = μ₁.val v ∧
      p.rank x (μ₁.val x) < p.rank x v ∧ p.rank v x < p.rank v (μ₁.val v))
    (hSy : ∀ v ∈ Sy, G.Adj y v ∧ μ₁.val v ≠ v ∧ M.val v = μ₁.val v ∧
      p.rank y (μ₁.val y) < p.rank y v ∧ p.rank v y < p.rank v (μ₁.val v)) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 (Sx.card + Sy.card + 1) M M' ∧ IsAcceptable G M' ∧
      M'.val x = y ∧ M'.val y = x ∧
      (∀ v ∈ Sx ∪ Sy, M'.val v = v ∧ M'.val (μ₁.val v) = μ₁.val v) ∧
      (∀ z, z ≠ x → z ≠ y → (∀ v ∈ Sx ∪ Sy, z ≠ v ∧ z ≠ μ₁.val v) → M'.val z = M.val z) := by
  have hmem_l : ∀ v ∈ Sx, v ∈ Sx ∪ Sy := fun v hv => Finset.mem_union_left _ hv
  have hmem_r : ∀ v ∈ Sy, v ∈ Sx ∪ Sy := fun v hv => Finset.mem_union_right _ hv
  obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_e, hM₁_ne, hM₁_fr⟩ :=
    fire_finset p hM (μ₁ := μ₁) (u := x) (S := Sx)
      (fun v hv => by have h := hxy_notin v (hmem_l v hv); rw [hMx]; exact ⟨h.1, h.2.1, h.1, h.2.1⟩)
      (fun a ha b hb => hpair_disj a (hmem_l a ha) b (hmem_l b hb))
      (fun v hv => by
        obtain ⟨hadj, hne, hMv, _, hvlt⟩ := hSx v hv
        exact ⟨hadj, hne, hMv, by rw [hMx]; exact p.rank_lt_self hadj, hvlt⟩)
  have hM₁y : M₁.val y = y := by
    rw [hM₁_fr y hxy.symm (by rw [hMx]; exact hxy.symm)
      (fun v hv => ⟨(hxy_notin v (hmem_l v hv)).2.2.1, (hxy_notin v (hmem_l v hv)).2.2.2⟩), hMy]
  obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_e, hM₂_ne, hM₂_fr⟩ :=
    fire_finset p hM₁_acc (μ₁ := μ₁) (u := y) (S := Sy)
      (fun v hv => by have h := hxy_notin v (hmem_r v hv); rw [hM₁y]; exact ⟨h.2.2.1, h.2.2.2, h.2.2.1, h.2.2.2⟩)
      (fun a ha b hb => hpair_disj a (hmem_r a ha) b (hmem_r b hb))
      (fun v hv => by
        obtain ⟨hadj, hne, hMv, _, hvlt⟩ := hSy v hv
        have hM₁v : M₁.val v = μ₁.val v := by
          rw [hM₁_fr v (hxy_notin v (hmem_r v hv)).1.symm (by rw [hMx]; exact (hxy_notin v (hmem_r v hv)).1.symm)
            (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj hw (h ▸ hv),
              hpair_disj v (hmem_r v hv) w (hmem_l w hw) (fun h => Finset.disjoint_left.mp hdisj hw (h ▸ hv))⟩), hMv]
        exact ⟨hadj, hne, hM₁v, by rw [hM₁y]; exact p.rank_lt_self hadj, hvlt⟩)
  have hM₂x : M₂.val x = M₁.val x :=
    hM₂_fr x hxy (by rw [hM₁y]; exact hxy)
      (fun v hv => ⟨(hxy_notin v (hmem_r v hv)).1, (hxy_notin v (hmem_r v hv)).2.1⟩)
  have hadj_xy : G.Adj x y := by rw [hy]; exact (hstab₁.1 x).resolve_left (by rw [← hy]; exact hxy.symm)
  have hM₂x_lt : p.rank x y < p.rank x (M₂.val x) := by
    rw [hM₂x]; by_cases hSe : Sx = ∅
    · rw [hM₁_e hSe, hMx]; exact p.rank_lt_self hadj_xy
    · obtain ⟨vl, hvl, hM₁x, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hSe)
      rw [hM₁x, hy]; exact (hSx vl hvl).2.2.2.1
  have hM₂y_lt : p.rank y x < p.rank y (M₂.val y) := by
    by_cases hSe : Sy = ∅
    · rw [hM₂_e hSe, hM₁y]; exact p.rank_lt_self hadj_xy.symm
    · obtain ⟨vl, hvl, hM₂y, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr hSe)
      have hmu1y : μ₁.val y = x := by rw [hy, μ₁.2 x]
      rw [hM₂y, ← hmu1y]; exact (hSy vl hvl).2.2.2.1
  have hM₂x_ne : M₂.val x ≠ y := by intro h; rw [h] at hM₂x_lt; omega
  obtain ⟨M₃, hkr₃, hM₃_acc, hM₃x, hM₃y, hM₃_ox, hM₃_oy, hM₃_fr⟩ :=
    step_frame p hM₂_acc hadj_xy hM₂x_ne hM₂x_lt hM₂y_lt
  refine ⟨M₃, kReachableIn_trans (kReachableIn_trans hkr₁ hkr₂) hkr₃, hM₃_acc, hM₃x, hM₃y, ?_, ?_⟩
  · intro v hv
    have hvx := (hxy_notin v hv).1.symm
    have hvy := (hxy_notin v hv).2.2.1.symm
    have hmvx := (hxy_notin v hv).2.1.symm
    have hmvy := (hxy_notin v hv).2.2.2.symm
    rcases Finset.mem_union.mp hv with hvx' | hvy'
    · have hneS : Sx.Nonempty := ⟨v, hvx'⟩
      obtain ⟨vl, hvl, hM₁x, _, _, hM₁S⟩ := hM₁_ne hneS
      have hM₂v : M₂.val v = M₁.val v :=
        hM₂_fr v hvy (by rw [hM₁y]; exact hvy)
          (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj hvx' (h ▸ hw),
            hpair_disj v hv w (hmem_r w hw) (fun h => Finset.disjoint_left.mp hdisj hvx' (h ▸ hw))⟩)
      have hM₂mv : M₂.val (μ₁.val v) = μ₁.val v := by
        rw [hM₂_fr (μ₁.val v) hmvy (by rw [hM₁y]; exact hmvy)
          (fun w hw => ⟨(hpair_disj w (hmem_r w hw) v hv (fun h => Finset.disjoint_left.mp hdisj hvx' (h ▸ hw))).symm,
            fun h => Finset.disjoint_left.mp hdisj hvx' (by
              have : v = w := by calc v = μ₁.val (μ₁.val v) := (μ₁.2 v).symm
                _ = μ₁.val (μ₁.val w) := congrArg μ₁.val h
                _ = w := μ₁.2 w
              rw [this]; exact hw)⟩), (hM₁S v hvx').1]
      have hM₂y_ne_v : v ≠ M₂.val y := by
        by_cases hSe : Sy = ∅
        · rw [hM₂_e hSe, hM₁y]; exact hvy
        · obtain ⟨wl, hwl, hM₂y, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr hSe)
          rw [hM₂y]; exact fun h => Finset.disjoint_left.mp hdisj hvx' (h ▸ hwl)
      have hM₂y_ne_mv : μ₁.val v ≠ M₂.val y := by
        by_cases hSe : Sy = ∅
        · rw [hM₂_e hSe, hM₁y]; exact hmvy
        · obtain ⟨wl, hwl, hM₂y, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr hSe)
          rw [hM₂y]; exact (hpair_disj wl (hmem_r wl hwl) v hv (fun h => Finset.disjoint_left.mp hdisj hvx' (h ▸ hwl))).symm
      have hM₂x_ne_mv : μ₁.val v ≠ M₂.val x := by
        rw [hM₂x, hM₁x]
        by_cases hvl' : v = vl
        · subst hvl'; exact (hSx v hvx').2.1
        · exact (hpair_disj vl (hmem_l vl hvl) v hv (Ne.symm hvl')).symm
      refine ⟨?_, by rw [hM₃_fr _ hmvx hmvy hM₂x_ne_mv hM₂y_ne_mv, hM₂mv]⟩
      by_cases hvl' : v = vl
      · subst hvl'; rw [← hM₁x, ← hM₂x]; exact hM₃_ox (by rw [hM₂x, hM₁x]; exact hvx)
      · rw [hM₃_fr v hvx hvy (by rw [hM₂x, hM₁x]; exact hvl') hM₂y_ne_v, hM₂v, (hM₁S v hvx').2 hvl']
    · have hneS : Sy.Nonempty := ⟨v, hvy'⟩
      obtain ⟨vl, hvl, hM₂y, _, _, hM₂S⟩ := hM₂_ne hneS
      have hM₂x_ne_v : v ≠ M₂.val x := by
        rw [hM₂x]; by_cases hSe : Sx = ∅
        · rw [hM₁_e hSe, hMx]; exact hvx
        · obtain ⟨wl, hwl, hM₁x, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hSe)
          rw [hM₁x]; exact fun h => Finset.disjoint_left.mp hdisj hwl (h ▸ hvy')
      have hM₂x_ne_mv : μ₁.val v ≠ M₂.val x := by
        rw [hM₂x]; by_cases hSe : Sx = ∅
        · rw [hM₁_e hSe, hMx]; exact hmvx
        · obtain ⟨wl, hwl, hM₁x, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hSe)
          rw [hM₁x]; exact (hpair_disj wl (hmem_l wl hwl) v hv (fun h => Finset.disjoint_left.mp hdisj hwl (h ▸ hvy'))).symm
      have hM₂y_ne_mv : μ₁.val v ≠ M₂.val y := by
        rw [hM₂y]
        by_cases hvl' : v = vl
        · subst hvl'; exact (hSy v hvy').2.1
        · exact (hpair_disj vl (hmem_r vl hvl) v hv (Ne.symm hvl')).symm
      refine ⟨?_, by rw [hM₃_fr _ hmvx hmvy hM₂x_ne_mv hM₂y_ne_mv, (hM₂S v hvy').1]⟩
      by_cases hvl' : v = vl
      · subst hvl'; rw [← hM₂y]; exact hM₃_oy (by rw [hM₂y]; exact hvy)
      · rw [hM₃_fr v hvx hvy hM₂x_ne_v (by rw [hM₂y]; exact hvl'), (hM₂S v hvy').2 hvl']
  · intro z hzx hzy hzS
    have hne_Mx : z ≠ M₂.val x := by
      rw [hM₂x]; by_cases hSe : Sx = ∅
      · rw [hM₁_e hSe, hMx]; exact hzx
      · obtain ⟨wl, hwl, hM₁x, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hSe)
        rw [hM₁x]; exact (hzS wl (hmem_l wl hwl)).1
    have hne_My : z ≠ M₂.val y := by
      by_cases hSe : Sy = ∅
      · rw [hM₂_e hSe, hM₁y]; exact hzy
      · obtain ⟨wl, hwl, hM₂y, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr hSe)
        rw [hM₂y]; exact (hzS wl (hmem_r wl hwl)).1
    rw [hM₃_fr z hzx hzy hne_Mx hne_My,
      hM₂_fr z hzy (by rw [hM₁y]; exact hzy) (fun v hv => hzS v (hmem_r v hv)),
      hM₁_fr z hzx (by rw [hMx]; exact hzx) (fun v hv => hzS v (hmem_l v hv))]

/-- Closed-next step on pair `i` of cycle `C`: starting with `(m i, w i)` single and
`(m (next i), w (next i))` in `μ₁`, fires `mc` from `m i`, `wt1` from `w i`, plays
`(m (next i), w i)`, fires `wt2` from `w i`, and plays `(m i, w i)`. Uses
`mc.card + wt1.card + wt2.card + 2` moves, restores `(m i, w i)` to `μ₁`, leaves
`(m (next i), w (next i))` single, and opens every child pair `{v, μ₁ v}` for `v ∈ mc ∪ wt1 ∪ wt2`. -/
private theorem proc_cycle_step_closed (C : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M) (i : Fin C.L)
    (hmi : M.val (C.m i) = C.m i) (hwi : M.val (C.w i) = C.w i)
    (hm_next : M.val (C.m (C.next i)) = C.w (C.next i))
    {mc wt1 wt2 : Finset α}
    (hdisj_mw1 : Disjoint mc wt1) (hdisj_mw2 : Disjoint mc wt2) (hdisj_w12 : Disjoint wt1 wt2)
    (hout : ∀ v ∈ mc ∪ wt1 ∪ wt2, v ∉ C.verts ∧ μ₁.val v ∉ C.verts)
    (hpair_disj : ∀ v₁ ∈ mc ∪ wt1 ∪ wt2, ∀ v₂ ∈ mc ∪ wt1 ∪ wt2, v₁ ≠ v₂ → v₁ ≠ μ₁.val v₂)
    (hmc : ∀ v ∈ mc, G.Adj (C.m i) v ∧ μ₁.val v ≠ v ∧ M.val v = μ₁.val v ∧
      p.rank (C.m i) (C.w i) < p.rank (C.m i) v ∧ p.rank v (C.m i) < p.rank v (μ₁.val v))
    (hwt1 : ∀ v ∈ wt1, G.Adj (C.w i) v ∧ μ₁.val v ≠ v ∧ M.val v = μ₁.val v ∧
      p.rank (C.w i) (C.m (C.next i)) < p.rank (C.w i) v ∧ p.rank v (C.w i) < p.rank v (μ₁.val v))
    (hwt2 : ∀ v ∈ wt2, G.Adj (C.w i) v ∧ μ₁.val v ≠ v ∧ M.val v = μ₁.val v ∧
      p.rank (C.w i) (C.m i) < p.rank (C.w i) v ∧ p.rank (C.w i) v < p.rank (C.w i) (C.m (C.next i)) ∧
      p.rank v (C.w i) < p.rank v (μ₁.val v)) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 (mc.card + wt1.card + wt2.card + 2) M M' ∧
      IsAcceptable G M' ∧
      M'.val (C.m i) = C.w i ∧ M'.val (C.w i) = C.m i ∧
      M'.val (C.m (C.next i)) = C.m (C.next i) ∧ M'.val (C.w (C.next i)) = C.w (C.next i) ∧
      (∀ v ∈ mc ∪ wt1 ∪ wt2, M'.val v = v ∧ M'.val (μ₁.val v) = μ₁.val v) ∧
      (∀ z, z ≠ C.m i → z ≠ C.w i → z ≠ C.m (C.next i) → z ≠ C.w (C.next i) →
        (∀ v ∈ mc ∪ wt1 ∪ wt2, z ≠ v ∧ z ≠ μ₁.val v) → M'.val z = M.val z) := by
  let S := mc ∪ wt1 ∪ wt2
  have hmcS : ∀ v ∈ mc, v ∈ S := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have h1S : ∀ v ∈ wt1, v ∈ S := fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  have h2S : ∀ v ∈ wt2, v ∈ S := fun v hv => Finset.mem_union_right _ hv
  have hni : C.next i ≠ i := by
    intro h; have hL := C.hL; have hi := i.isLt
    have := congrArg Fin.val h; dsimp [CycleData.next] at this; split_ifs at this <;> omega
  have hm_ne_mn : C.m i ≠ C.m (C.next i) := fun h => hni (C.hm_inj h).symm
  have hw_ne_wn : C.w i ≠ C.w (C.next i) := fun h => hni (C.hw_inj h).symm
  have hC_ne : ∀ c ∈ C.verts, ∀ v ∈ S, c ≠ v ∧ c ≠ μ₁.val v :=
    fun c hc v hv => ⟨fun h => (hout v hv).1 (h ▸ hc), fun h => (hout v hv).2 (h ▸ hc)⟩
  -- Step 1: fire mc from m i
  obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_e, hM₁_ne, hM₁_fr⟩ :=
    fire_finset p hM (μ₁ := μ₁) (u := C.m i) (S := mc)
      (fun v hv => by have h := hC_ne _ (C.m_mem_verts i) v (hmcS v hv); rw [hmi]; exact ⟨h.1, h.2, h.1, h.2⟩)
      (fun a ha b hb => hpair_disj a (hmcS a ha) b (hmcS b hb))
      (fun v hv => by obtain ⟨hadj, hne, hMv, _, hvlt⟩ := hmc v hv
                      exact ⟨hadj, hne, hMv, by rw [hmi]; exact p.rank_lt_self hadj, hvlt⟩)
  have hM₁_wi : M₁.val (C.w i) = C.w i := by
    rw [hM₁_fr _ (C.m_ne_w hstab₁ hstab i i).symm (by rw [hmi]; exact (C.m_ne_w hstab₁ hstab i i).symm)
      (fun v hv => hC_ne _ (C.w_mem_verts i) v (hmcS v hv)), hwi]
  -- Step 2: fire wt1 from w i
  obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_e, hM₂_ne, hM₂_fr⟩ :=
    fire_finset p hM₁_acc (μ₁ := μ₁) (u := C.w i) (S := wt1)
      (fun v hv => by have h := hC_ne _ (C.w_mem_verts i) v (h1S v hv); rw [hM₁_wi]; exact ⟨h.1, h.2, h.1, h.2⟩)
      (fun a ha b hb => hpair_disj a (h1S a ha) b (h1S b hb))
      (fun v hv => by
        obtain ⟨hadj, hne, hMv, _, hvlt⟩ := hwt1 v hv
        have hM₁v : M₁.val v = μ₁.val v := by
          rw [hM₁_fr v (hC_ne _ (C.m_mem_verts i) v (h1S v hv)).1.symm
            (by rw [hmi]; exact (hC_ne _ (C.m_mem_verts i) v (h1S v hv)).1.symm)
            (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj_mw1 hw (h ▸ hv),
              hpair_disj v (h1S v hv) w (hmcS w hw) (fun h => Finset.disjoint_left.mp hdisj_mw1 hw (h ▸ hv))⟩), hMv]
        exact ⟨hadj, hne, hM₁v, by rw [hM₁_wi]; exact p.rank_lt_self hadj, hvlt⟩)
  have hM₂_mn : M₂.val (C.m (C.next i)) = C.w (C.next i) := by
    rw [hM₂_fr _ (C.m_ne_w hstab₁ hstab (C.next i) i) (by rw [hM₁_wi]; exact C.m_ne_w hstab₁ hstab (C.next i) i)
      (fun v hv => hC_ne _ (C.m_mem_verts (C.next i)) v (h1S v hv)),
      hM₁_fr _ hm_ne_mn.symm (by rw [hmi]; exact hm_ne_mn.symm)
        (fun v hv => hC_ne _ (C.m_mem_verts (C.next i)) v (hmcS v hv)), hm_next]
  have hadj_n : G.Adj (C.m (C.next i)) (C.w i) := by
    have hmu : μ.val (C.w i) = C.m (C.next i) := C.mu_w i
    have hne : μ.val (C.w i) ≠ C.w i := (matched_of_bSet p hstab₁ hstab (C.hw_B hstab₁ hstab i)).2
    exact ((hstab.1 (C.w i)).resolve_left hne).symm |> fun h => hmu ▸ h
  have hmn_lt : p.rank (C.m (C.next i)) (C.w i) < p.rank (C.m (C.next i)) (M₂.val (C.m (C.next i))) := by
    have hmu : μ.val (C.m (C.next i)) = C.w i := by rw [C.mu_m, C.prev_next]
    rw [hM₂_mn, ← hmu, ← C.mu1_m (C.next i)]; exact C.hm_W (C.next i)
  have hwi_lt : p.rank (C.w i) (C.m (C.next i)) < p.rank (C.w i) (M₂.val (C.w i)) := by
    by_cases h1e : wt1 = ∅
    · rw [hM₂_e h1e, hM₁_wi]; exact p.rank_lt_self hadj_n.symm
    · obtain ⟨vl, hvl, hM₂w, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr h1e)
      rw [hM₂w]; exact (hwt1 vl hvl).2.2.2.1
  -- Step 3: play (m (next i), w i)
  obtain ⟨M₃, hkr₃, hM₃_acc, hM₃_mn, hM₃_wi, hM₃_old_mn, hM₃_old_wi, hM₃_fr⟩ :=
    step_frame p hM₂_acc hadj_n (by rw [hM₂_mn]; exact hw_ne_wn.symm) hmn_lt hwi_lt
  have hM₃_wn : M₃.val (C.w (C.next i)) = C.w (C.next i) := by
    rw [← hM₂_mn]; exact hM₃_old_mn (by rw [hM₂_mn]; exact (C.m_ne_w hstab₁ hstab (C.next i) (C.next i)).symm)
  -- Step 4: fire wt2 from w i
  obtain ⟨M₄, hkr₄, hM₄_acc, hM₄_e, hM₄_ne, hM₄_fr⟩ :=
    fire_finset p hM₃_acc (μ₁ := μ₁) (u := C.w i) (S := wt2)
      (fun v hv => by
        have h1 := hC_ne _ (C.w_mem_verts i) v (h2S v hv)
        have h2 := hC_ne _ (C.m_mem_verts (C.next i)) v (h2S v hv)
        rw [hM₃_wi]; exact ⟨h1.1, h1.2, h2.1, h2.2⟩)
      (fun a ha b hb => hpair_disj a (h2S a ha) b (h2S b hb))
      (fun v hv => by
        obtain ⟨hadj, hne, hMv, _, hvlt_n, hvlt⟩ := hwt2 v hv
        have hM₂v_ne_wi : v ≠ M₂.val (C.w i) := by
          by_cases h1e : wt1 = ∅
          · rw [hM₂_e h1e, hM₁_wi]; exact (hC_ne _ (C.w_mem_verts i) v (h2S v hv)).1.symm
          · obtain ⟨wl, hwl, hM₂w, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr h1e)
            rw [hM₂w]; exact fun h => Finset.disjoint_left.mp hdisj_w12 hwl (h ▸ hv)
        have hM₃v : M₃.val v = μ₁.val v := by
          rw [hM₃_fr v (hC_ne _ (C.m_mem_verts (C.next i)) v (h2S v hv)).1.symm
            (hC_ne _ (C.w_mem_verts i) v (h2S v hv)).1.symm
            (by rw [hM₂_mn]; exact (hC_ne _ (C.w_mem_verts (C.next i)) v (h2S v hv)).1.symm) hM₂v_ne_wi,
            hM₂_fr v (hC_ne _ (C.w_mem_verts i) v (h2S v hv)).1.symm
              (by rw [hM₁_wi]; exact (hC_ne _ (C.w_mem_verts i) v (h2S v hv)).1.symm)
              (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj_w12 hw (h ▸ hv),
                hpair_disj v (h2S v hv) w (h1S w hw) (fun h => Finset.disjoint_left.mp hdisj_w12 hw (h ▸ hv))⟩),
            hM₁_fr v (hC_ne _ (C.m_mem_verts i) v (h2S v hv)).1.symm
              (by rw [hmi]; exact (hC_ne _ (C.m_mem_verts i) v (h2S v hv)).1.symm)
              (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj_mw2 hw (h ▸ hv),
                hpair_disj v (h2S v hv) w (hmcS w hw) (fun h => Finset.disjoint_left.mp hdisj_mw2 hw (h ▸ hv))⟩), hMv]
        exact ⟨hadj, hne, hM₃v, by rw [hM₃_wi]; exact hvlt_n, hvlt⟩)
  -- Check M₄ (m i) = M₁ (m i) and M₄ (w (next i)) = w (next i)
  have hM₂_mi : M₂.val (C.m i) = M₁.val (C.m i) :=
    hM₂_fr _ (C.m_ne_w hstab₁ hstab i i) (by rw [hM₁_wi]; exact C.m_ne_w hstab₁ hstab i i)
      (fun v hv => hC_ne _ (C.m_mem_verts i) v (h1S v hv))
  have hM₃_mi : M₃.val (C.m i) = M₁.val (C.m i) := by
    have hne_M₂w : C.m i ≠ M₂.val (C.w i) := by
      by_cases h1e : wt1 = ∅
      · rw [hM₂_e h1e, hM₁_wi]; exact C.m_ne_w hstab₁ hstab i i
      · obtain ⟨wl, hwl, hM₂w, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr h1e)
        rw [hM₂w]; exact (hC_ne _ (C.m_mem_verts i) wl (h1S wl hwl)).1
    rw [hM₃_fr _ hm_ne_mn (C.m_ne_w hstab₁ hstab i i)
      (by rw [hM₂_mn]; exact C.m_ne_w hstab₁ hstab i (C.next i)) hne_M₂w, hM₂_mi]
  have hM₄_mi : M₄.val (C.m i) = M₁.val (C.m i) := by
    rw [hM₄_fr _ (C.m_ne_w hstab₁ hstab i i) (by rw [hM₃_wi]; exact hm_ne_mn)
      (fun v hv => hC_ne _ (C.m_mem_verts i) v (h2S v hv)), hM₃_mi]
  have hM₄_wn : M₄.val (C.w (C.next i)) = C.w (C.next i) := by
    rw [hM₄_fr _ hw_ne_wn.symm (by rw [hM₃_wi]; exact (C.m_ne_w hstab₁ hstab (C.next i) (C.next i)).symm)
      (fun v hv => hC_ne _ (C.w_mem_verts (C.next i)) v (h2S v hv)), hM₃_wn]
  have hadj_i : G.Adj (C.m i) (C.w i) := by
    rw [← C.mu1_m i]; exact (hstab₁.1 (C.m i)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W i)).1
  have hM₄_mi_lt : p.rank (C.m i) (C.w i) < p.rank (C.m i) (M₄.val (C.m i)) := by
    rw [hM₄_mi]; by_cases hme : mc = ∅
    · rw [hM₁_e hme, hmi]; exact p.rank_lt_self hadj_i
    · obtain ⟨vl, hvl, hM₁m, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hme)
      rw [hM₁m]; exact (hmc vl hvl).2.2.2.1
  have hM₄_wi_lt : p.rank (C.w i) (C.m i) < p.rank (C.w i) (M₄.val (C.w i)) := by
    by_cases h2e : wt2 = ∅
    · rw [hM₄_e h2e, hM₃_wi, ← C.mu1_w i, ← C.mu_w i]; exact C.hw_B hstab₁ hstab i
    · obtain ⟨vl, hvl, hM₄w, _, _, _⟩ := hM₄_ne (Finset.nonempty_iff_ne_empty.mpr h2e)
      rw [hM₄w]; exact (hwt2 vl hvl).2.2.2.1
  -- Step 5: play (m i, w i)
  obtain ⟨M₅, hkr₅, hM₅_acc, hM₅_mi, hM₅_wi, hM₅_om, hM₅_ow, hM₅_fr⟩ :=
    step_frame p hM₄_acc hadj_i (by intro h; rw [h] at hM₄_mi_lt; omega) hM₄_mi_lt hM₄_wi_lt
  have hkr : KReachableIn G p.rank 1 (mc.card + wt1.card + wt2.card + 2) M M₅ := by
    have h1 : mc.card + wt1.card + 1 + wt2.card + 1 = mc.card + wt1.card + wt2.card + 2 := by omega
    rw [← h1]
    exact kReachableIn_trans (kReachableIn_trans (kReachableIn_trans (kReachableIn_trans hkr₁ hkr₂) hkr₃) hkr₄) hkr₅
  have hM₄_mi_ne_C : ∀ c ∈ C.verts, c ≠ C.m i → c ≠ M₄.val (C.m i) := by
    intro c hc hcm; rw [hM₄_mi]; by_cases hme : mc = ∅
    · rw [hM₁_e hme, hmi]; exact hcm
    · obtain ⟨vl, hvl, hM₁m, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hme)
      rw [hM₁m]; exact (hC_ne c hc vl (hmcS vl hvl)).1
  have hM₄_wi_ne_wn : C.w (C.next i) ≠ M₄.val (C.w i) := by
    by_cases h2e : wt2 = ∅
    · rw [hM₄_e h2e, hM₃_wi]; exact (C.m_ne_w hstab₁ hstab (C.next i) (C.next i)).symm
    · obtain ⟨vl, hvl, hM₄w, _, _, _⟩ := hM₄_ne (Finset.nonempty_iff_ne_empty.mpr h2e)
      rw [hM₄w]; exact (hC_ne _ (C.w_mem_verts (C.next i)) vl (h2S vl hvl)).1
  refine ⟨M₅, hkr, hM₅_acc, hM₅_mi, hM₅_wi, ?_, ?_, ?_, ?_⟩
  · -- M₅ (m (next i)) = m (next i)
    by_cases h2e : wt2 = ∅
    · have hEq : M₄.val (C.w i) = C.m (C.next i) := by rw [hM₄_e h2e, hM₃_wi]
      rw [← hEq]; exact hM₅_ow (by rw [hEq]; exact C.m_ne_w hstab₁ hstab (C.next i) i)
    · obtain ⟨vl, hvl, hM₄w, _, hM₄_om, _⟩ := hM₄_ne (Finset.nonempty_iff_ne_empty.mpr h2e)
      have hM₄_mn : M₄.val (C.m (C.next i)) = C.m (C.next i) := by
        rw [← hM₃_wi]; exact hM₄_om (by rw [hM₃_wi]; exact C.m_ne_w hstab₁ hstab (C.next i) i)
      rw [hM₅_fr _ hm_ne_mn.symm (C.m_ne_w hstab₁ hstab (C.next i) i)
        (hM₄_mi_ne_C _ (C.m_mem_verts (C.next i)) hm_ne_mn.symm)
        (by rw [hM₄w]; exact (hC_ne _ (C.m_mem_verts (C.next i)) vl (h2S vl hvl)).1), hM₄_mn]
  · -- M₅ (w (next i)) = w (next i)
    rw [hM₅_fr _ (C.m_ne_w hstab₁ hstab i (C.next i)).symm hw_ne_wn.symm
      (hM₄_mi_ne_C _ (C.w_mem_verts (C.next i)) (C.m_ne_w hstab₁ hstab i (C.next i)).symm)
      hM₄_wi_ne_wn, hM₄_wn]
  · -- All children v ∈ S have v and μ₁ v single
    intro v hv
    have hvC : ∀ c ∈ C.verts, v ≠ c ∧ μ₁.val v ≠ c :=
      fun c hc => ⟨(hC_ne c hc v hv).1.symm, (hC_ne c hc v hv).2.symm⟩
    have hM₄_mi_ne : ∀ u ∈ ({v, μ₁.val v} : Finset α), v ∉ mc → u ≠ M₄.val (C.m i) := by
      intro u hu hvnm; rw [hM₄_mi]; by_cases hme : mc = ∅
      · rw [hM₁_e hme, hmi]
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact (hvC _ (C.m_mem_verts i)).1
        · rw [Finset.mem_singleton.mp hu']; exact (hvC _ (C.m_mem_verts i)).2
      · obtain ⟨wl, hwl, hM₁m, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hme)
        rw [hM₁m]; have hne : v ≠ wl := fun h => hvnm (h ▸ hwl)
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hne
        · rw [Finset.mem_singleton.mp hu']; exact (hpair_disj wl (hmcS wl hwl) v hv hne.symm).symm
    have hM₄_wi_ne : ∀ u ∈ ({v, μ₁.val v} : Finset α), v ∉ wt2 → u ≠ M₄.val (C.w i) := by
      intro u hu hvn2; by_cases h2e : wt2 = ∅
      · rw [hM₄_e h2e, hM₃_wi]
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact (hvC _ (C.m_mem_verts (C.next i))).1
        · rw [Finset.mem_singleton.mp hu']; exact (hvC _ (C.m_mem_verts (C.next i))).2
      · obtain ⟨wl, hwl, hM₄w, _, _, _⟩ := hM₄_ne (Finset.nonempty_iff_ne_empty.mpr h2e)
        rw [hM₄w]; have hne : v ≠ wl := fun h => hvn2 (h ▸ hwl)
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hne
        · rw [Finset.mem_singleton.mp hu']; exact (hpair_disj wl (h2S wl hwl) v hv hne.symm).symm
    have hstep234_fix : ∀ x, x ∉ C.verts →
        (∀ w ∈ wt1, x ≠ w ∧ x ≠ μ₁.val w) → (∀ w ∈ wt2, x ≠ w ∧ x ≠ μ₁.val w) →
        M₄.val x = M₁.val x := by
      intro x hx hx1 hx2
      have hne_M₂w : x ≠ M₂.val (C.w i) := by
        by_cases h1e : wt1 = ∅
        · rw [hM₂_e h1e, hM₁_wi]; exact fun h => hx (h ▸ C.w_mem_verts i)
        · obtain ⟨wl, hwl, hM₂w, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr h1e)
          rw [hM₂w]; exact (hx1 wl hwl).1
      rw [hM₄_fr x (fun h => hx (h ▸ C.w_mem_verts i)) (by rw [hM₃_wi]; exact fun h => hx (h ▸ C.m_mem_verts (C.next i))) hx2,
        hM₃_fr x (fun h => hx (h ▸ C.m_mem_verts (C.next i))) (fun h => hx (h ▸ C.w_mem_verts i))
          (by rw [hM₂_mn]; exact fun h => hx (h ▸ C.w_mem_verts (C.next i))) hne_M₂w,
        hM₂_fr x (fun h => hx (h ▸ C.w_mem_verts i)) (by rw [hM₁_wi]; exact fun h => hx (h ▸ C.w_mem_verts i)) hx1]
    rcases Finset.mem_union.mp hv with hv12 | hv2
    · rcases Finset.mem_union.mp hv12 with hvm | hv1
      · -- v ∈ mc
        obtain ⟨vl, hvl, hM₁m, _, _, hM₁S⟩ := hM₁_ne ⟨v, hvm⟩
        have hvn2 : v ∉ wt2 := Finset.disjoint_left.mp hdisj_mw2 hvm
        have hfix_v : M₄.val v = M₁.val v :=
          hstep234_fix v (hout v hv).1
            (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj_mw1 hvm (h ▸ hw),
              hpair_disj v hv w (h1S w hw) (fun h => Finset.disjoint_left.mp hdisj_mw1 hvm (h ▸ hw))⟩)
            (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj_mw2 hvm (h ▸ hw),
              hpair_disj v hv w (h2S w hw) (fun h => Finset.disjoint_left.mp hdisj_mw2 hvm (h ▸ hw))⟩)
        have hfix_mv : M₄.val (μ₁.val v) = M₁.val (μ₁.val v) :=
          hstep234_fix (μ₁.val v) (hout v hv).2
            (fun w hw => ⟨(hpair_disj w (h1S w hw) v hv (fun h => Finset.disjoint_left.mp hdisj_mw1 hvm (h ▸ hw))).symm,
              fun h => Finset.disjoint_left.mp hdisj_mw1 hvm (by
                have : v = w := by calc v = μ₁.val (μ₁.val v) := (μ₁.2 v).symm
                  _ = μ₁.val (μ₁.val w) := congrArg μ₁.val h
                  _ = w := μ₁.2 w
                rw [this]; exact hw)⟩)
            (fun w hw => ⟨(hpair_disj w (h2S w hw) v hv (fun h => Finset.disjoint_left.mp hdisj_mw2 hvm (h ▸ hw))).symm,
              fun h => Finset.disjoint_left.mp hdisj_mw2 hvm (by
                have : v = w := by calc v = μ₁.val (μ₁.val v) := (μ₁.2 v).symm
                  _ = μ₁.val (μ₁.val w) := congrArg μ₁.val h
                  _ = w := μ₁.2 w
                rw [this]; exact hw)⟩)
        have hM₄_mi_ne_mv : μ₁.val v ≠ M₄.val (C.m i) := by
          rw [hM₄_mi, hM₁m]; by_cases heq : v = vl
          · subst heq; exact (hmc v hvm).2.1
          · exact (hpair_disj vl (hmcS vl hvl) v hv (Ne.symm heq)).symm
        refine ⟨?_, by rw [hM₅_fr _ (hvC _ (C.m_mem_verts i)).2 (hvC _ (C.w_mem_verts i)).2 hM₄_mi_ne_mv
          (hM₄_wi_ne _ (by simp) hvn2), hfix_mv, (hM₁S v hvm).1]⟩
        by_cases heq : v = vl
        · subst heq; rw [← hM₁m, ← hM₄_mi]; exact hM₅_om (by rw [hM₄_mi, hM₁m]; exact (hvC _ (C.m_mem_verts i)).1)
        · rw [hM₅_fr v (hvC _ (C.m_mem_verts i)).1 (hvC _ (C.w_mem_verts i)).1
            (by rw [hM₄_mi, hM₁m]; exact heq) (hM₄_wi_ne _ (by simp) hvn2), hfix_v, (hM₁S v hvm).2 heq]
      · -- v ∈ wt1
        obtain ⟨vl, hvl, hM₂w, _, _, hM₂S⟩ := hM₂_ne ⟨v, hv1⟩
        have hvnm : v ∉ mc := Finset.disjoint_right.mp hdisj_mw1 hv1
        have hvn2 : v ∉ wt2 := Finset.disjoint_left.mp hdisj_w12 hv1
        have hM₃_v : M₃.val v = v := by
          by_cases heq : v = vl
          · subst heq; rw [← hM₂w]; exact hM₃_old_wi (by rw [hM₂w]; exact (hvC _ (C.w_mem_verts i)).1)
          · rw [hM₃_fr v (hvC _ (C.m_mem_verts (C.next i))).1 (hvC _ (C.w_mem_verts i)).1
              (by rw [hM₂_mn]; exact (hvC _ (C.w_mem_verts (C.next i))).1) (by rw [hM₂w]; exact heq), (hM₂S v hv1).2 heq]
        have hM₃_mv : M₃.val (μ₁.val v) = μ₁.val v := by
          have hne_vl : μ₁.val v ≠ vl := by
            by_cases heq : v = vl
            · subst heq; exact (hwt1 v hv1).2.1
            · exact (hpair_disj vl (h1S vl hvl) v hv (Ne.symm heq)).symm
          rw [hM₃_fr _ (hvC _ (C.m_mem_verts (C.next i))).2 (hvC _ (C.w_mem_verts i)).2
            (by rw [hM₂_mn]; exact (hvC _ (C.w_mem_verts (C.next i))).2) (by rw [hM₂w]; exact hne_vl), (hM₂S v hv1).1]
        have hM₄_v : M₄.val v = v := by
          rw [hM₄_fr v (hvC _ (C.w_mem_verts i)).1 (by rw [hM₃_wi]; exact (hvC _ (C.m_mem_verts (C.next i))).1)
            (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj_w12 hv1 (h ▸ hw),
              hpair_disj v hv w (h2S w hw) (fun h => Finset.disjoint_left.mp hdisj_w12 hv1 (h ▸ hw))⟩), hM₃_v]
        have hM₄_mv : M₄.val (μ₁.val v) = μ₁.val v := by
          rw [hM₄_fr _ (hvC _ (C.w_mem_verts i)).2 (by rw [hM₃_wi]; exact (hvC _ (C.m_mem_verts (C.next i))).2)
            (fun w hw => ⟨(hpair_disj w (h2S w hw) v hv (fun h => Finset.disjoint_left.mp hdisj_w12 hv1 (h ▸ hw))).symm,
              fun h => Finset.disjoint_left.mp hdisj_w12 hv1 (by
                have : v = w := by calc v = μ₁.val (μ₁.val v) := (μ₁.2 v).symm
                  _ = μ₁.val (μ₁.val w) := congrArg μ₁.val h
                  _ = w := μ₁.2 w
                rw [this]; exact hw)⟩), hM₃_mv]
        exact ⟨by rw [hM₅_fr v (hvC _ (C.m_mem_verts i)).1 (hvC _ (C.w_mem_verts i)).1
            (hM₄_mi_ne _ (by simp) hvnm) (hM₄_wi_ne _ (by simp) hvn2), hM₄_v],
          by rw [hM₅_fr _ (hvC _ (C.m_mem_verts i)).2 (hvC _ (C.w_mem_verts i)).2
            (hM₄_mi_ne _ (by simp) hvnm) (hM₄_wi_ne _ (by simp) hvn2), hM₄_mv]⟩
    · -- v ∈ wt2
      obtain ⟨vl, hvl, hM₄w, _, _, hM₄S⟩ := hM₄_ne ⟨v, hv2⟩
      have hvnm : v ∉ mc := Finset.disjoint_right.mp hdisj_mw2 hv2
      have hM₄_wi_ne_mv : μ₁.val v ≠ M₄.val (C.w i) := by
        rw [hM₄w]; by_cases heq : v = vl
        · subst heq; exact (hwt2 v hv2).2.1
        · exact (hpair_disj vl (h2S vl hvl) v hv (Ne.symm heq)).symm
      refine ⟨?_, by rw [hM₅_fr _ (hvC _ (C.m_mem_verts i)).2 (hvC _ (C.w_mem_verts i)).2
        (hM₄_mi_ne _ (by simp) hvnm) hM₄_wi_ne_mv, (hM₄S v hv2).1]⟩
      by_cases heq : v = vl
      · subst heq; rw [← hM₄w]; exact hM₅_ow (by rw [hM₄w]; exact (hvC _ (C.w_mem_verts i)).1)
      · rw [hM₅_fr v (hvC _ (C.m_mem_verts i)).1 (hvC _ (C.w_mem_verts i)).1
          (hM₄_mi_ne _ (by simp) hvnm) (by rw [hM₄w]; exact heq), (hM₄S v hv2).2 heq]
  · -- Frame outside {m i, w i, m (next i), w (next i)} and children
    intro z hzm hzw hzmn hzwn hzS
    have hz_M₁m : z ≠ M₁.val (C.m i) := by
      by_cases hme : mc = ∅
      · rw [hM₁_e hme, hmi]; exact hzm
      · obtain ⟨wl, hwl, hM₁m, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hme)
        rw [hM₁m]; exact (hzS wl (hmcS wl hwl)).1
    have hz_M₂w : z ≠ M₂.val (C.w i) := by
      by_cases h1e : wt1 = ∅
      · rw [hM₂_e h1e, hM₁_wi]; exact hzw
      · obtain ⟨wl, hwl, hM₂w, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr h1e)
        rw [hM₂w]; exact (hzS wl (h1S wl hwl)).1
    have hz_M₄w : z ≠ M₄.val (C.w i) := by
      by_cases h2e : wt2 = ∅
      · rw [hM₄_e h2e, hM₃_wi]; exact hzmn
      · obtain ⟨wl, hwl, hM₄w, _, _, _⟩ := hM₄_ne (Finset.nonempty_iff_ne_empty.mpr h2e)
        rw [hM₄w]; exact (hzS wl (h2S wl hwl)).1
    rw [hM₅_fr z hzm hzw (by rw [hM₄_mi]; exact hz_M₁m) hz_M₄w,
      hM₄_fr z hzw (by rw [hM₃_wi]; exact hzmn) (fun v hv => hzS v (h2S v hv)),
      hM₃_fr z hzmn hzw (by rw [hM₂_mn]; exact hzwn) hz_M₂w,
      hM₂_fr z hzw (by rw [hM₁_wi]; exact hzw) (fun v hv => hzS v (h1S v hv)),
      hM₁_fr z hzm (by rw [hmi]; exact hzm) (fun v hv => hzS v (hmcS v hv))]

/-- Final step on pair `L - 1` of cycle `C` when `wt2 = ∅`: fires `mc` from `m (L - 1)`,
fires `wt1` from `w (L - 1)`, and runs `cycle_unravel_from_last`. Uses `mc.card + wt1.card + C.L`
moves, puts all of `C.verts` in `μ`, and opens every child pair `{v, μ₁ v}` for `v ∈ mc ∪ wt1`. -/
private theorem proc_cycle_last_no_wt2 (C : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M)
    (hmu1 : ∀ j : Fin C.L, j.val < C.L - 1 → M.val (C.m j) = C.w j)
    (hmlast : M.val (C.m ⟨C.L - 1, by have := C.hL; omega⟩) = C.m ⟨C.L - 1, by have := C.hL; omega⟩)
    (hwlast : M.val (C.w ⟨C.L - 1, by have := C.hL; omega⟩) = C.w ⟨C.L - 1, by have := C.hL; omega⟩)
    {mc wt1 : Finset α} (hdisj : Disjoint mc wt1)
    (hout : ∀ v ∈ mc ∪ wt1, v ∉ C.verts ∧ μ₁.val v ∉ C.verts)
    (hpair_disj : ∀ v₁ ∈ mc ∪ wt1, ∀ v₂ ∈ mc ∪ wt1, v₁ ≠ v₂ → v₁ ≠ μ₁.val v₂)
    (hmc : ∀ v ∈ mc, G.Adj (C.m ⟨C.L - 1, by have := C.hL; omega⟩) v ∧ μ₁.val v ≠ v ∧
      M.val v = μ₁.val v ∧
      p.rank (C.m ⟨C.L - 1, by have := C.hL; omega⟩) (C.w ⟨C.L - 1, by have := C.hL; omega⟩) <
        p.rank (C.m ⟨C.L - 1, by have := C.hL; omega⟩) v ∧
      p.rank v (C.m ⟨C.L - 1, by have := C.hL; omega⟩) < p.rank v (μ₁.val v))
    (hwt1 : ∀ v ∈ wt1, G.Adj (C.w ⟨C.L - 1, by have := C.hL; omega⟩) v ∧ μ₁.val v ≠ v ∧
      M.val v = μ₁.val v ∧
      p.rank (C.w ⟨C.L - 1, by have := C.hL; omega⟩) (C.m ⟨0, by have := C.hL; omega⟩) <
        p.rank (C.w ⟨C.L - 1, by have := C.hL; omega⟩) v ∧
      p.rank v (C.w ⟨C.L - 1, by have := C.hL; omega⟩) < p.rank v (μ₁.val v)) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 (mc.card + wt1.card + C.L) M M' ∧
      IsAcceptable G M' ∧
      (∀ x ∈ C.verts, M'.val x = μ.val x) ∧
      (∀ v ∈ mc ∪ wt1, M'.val v = v ∧ M'.val (μ₁.val v) = μ₁.val v) ∧
      (∀ z, z ∉ C.verts → (∀ v ∈ mc ∪ wt1, z ≠ v ∧ z ≠ μ₁.val v) → M'.val z = M.val z) := by
  have hL := C.hL
  let j0 : Fin C.L := ⟨0, by omega⟩
  let jlast : Fin C.L := ⟨C.L - 1, by omega⟩
  let jprev : Fin C.L := ⟨C.L - 2, by omega⟩
  have hC_ne : ∀ c ∈ C.verts, ∀ v ∈ mc ∪ wt1, c ≠ v ∧ c ≠ μ₁.val v :=
    fun c hc v hv => ⟨fun h => (hout v hv).1 (h ▸ hc), fun h => (hout v hv).2 (h ▸ hc)⟩
  -- Step 1: fire mc from m jlast
  obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_e, hM₁_ne, hM₁_fr⟩ :=
    fire_finset p hM (μ₁ := μ₁) (u := C.m jlast) (S := mc)
      (fun v hv => by have h := hC_ne _ (C.m_mem_verts jlast) v (Finset.mem_union_left _ hv); rw [hmlast]; exact ⟨h.1, h.2, h.1, h.2⟩)
      (fun a ha b hb => hpair_disj a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))
      (fun v hv => by obtain ⟨hadj, hne, hMv, _, hvlt⟩ := hmc v hv
                      exact ⟨hadj, hne, hMv, by rw [hmlast]; exact p.rank_lt_self hadj, hvlt⟩)
  have hM₁_wl : M₁.val (C.w jlast) = C.w jlast := by
    rw [hM₁_fr _ (C.m_ne_w hstab₁ hstab jlast jlast).symm (by rw [hmlast]; exact (C.m_ne_w hstab₁ hstab jlast jlast).symm)
      (fun v hv => hC_ne _ (C.w_mem_verts jlast) v (Finset.mem_union_left _ hv)), hwlast]
  -- Step 2: fire wt1 from w jlast
  obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_e, hM₂_ne, hM₂_fr⟩ :=
    fire_finset p hM₁_acc (μ₁ := μ₁) (u := C.w jlast) (S := wt1)
      (fun v hv => by have h := hC_ne _ (C.w_mem_verts jlast) v (Finset.mem_union_right _ hv); rw [hM₁_wl]; exact ⟨h.1, h.2, h.1, h.2⟩)
      (fun a ha b hb => hpair_disj a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))
      (fun v hv => by
        obtain ⟨hadj, hne, hMv, _, hvlt⟩ := hwt1 v hv
        have hM₁v : M₁.val v = μ₁.val v := by
          rw [hM₁_fr v (hC_ne _ (C.m_mem_verts jlast) v (Finset.mem_union_right _ hv)).1.symm
            (by rw [hmlast]; exact (hC_ne _ (C.m_mem_verts jlast) v (Finset.mem_union_right _ hv)).1.symm)
            (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj hw (h ▸ hv),
              hpair_disj v (Finset.mem_union_right _ hv) w (Finset.mem_union_left _ hw)
                (fun h => Finset.disjoint_left.mp hdisj hw (h ▸ hv))⟩), hMv]
        exact ⟨hadj, hne, hM₁v, by rw [hM₁_wl]; exact p.rank_lt_self hadj, hvlt⟩)
  have hM₂_ml : M₂.val (C.m jlast) = M₁.val (C.m jlast) :=
    hM₂_fr _ (C.m_ne_w hstab₁ hstab jlast jlast) (by rw [hM₁_wl]; exact C.m_ne_w hstab₁ hstab jlast jlast)
      (fun v hv => hC_ne _ (C.m_mem_verts jlast) v (Finset.mem_union_right _ hv))
  have hM₂_mu1 : ∀ j : Fin C.L, j.val < C.L - 1 → M₂.val (C.m j) = C.w j := by
    intro j hj
    rw [hM₂_fr _ (C.m_ne_w hstab₁ hstab j jlast) (by rw [hM₁_wl]; exact C.m_ne_w hstab₁ hstab j jlast)
      (fun v hv => hC_ne _ (C.m_mem_verts j) v (Finset.mem_union_right _ hv)),
      hM₁_fr _ (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [jlast] at this; omega)
        (by rw [hmlast]; exact fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [jlast] at this; omega)
        (fun v hv => hC_ne _ (C.m_mem_verts j) v (Finset.mem_union_left _ hv)), hmu1 j hj]
  have hnext_last : C.next jlast = j0 := by ext; simp [CycleData.next, jlast, j0]; omega
  have hprev_last : C.prev jlast = jprev := by ext; dsimp [CycleData.prev, jlast, jprev]; split_ifs <;> omega
  have hwlast_lt : p.rank (C.w jlast) (C.m j0) < p.rank (C.w jlast) (M₂.val (C.w jlast)) := by
    by_cases h1e : wt1 = ∅
    · rw [hM₂_e h1e, hM₁_wl]
      have hmu : μ.val (C.w jlast) = C.m j0 := by rw [C.mu_w, hnext_last]
      rw [← hmu]
      exact p.rank_lt_self ((hstab.1 (C.w jlast)).resolve_left (matched_of_bSet p hstab₁ hstab (C.hw_B hstab₁ hstab jlast)).2)
    · obtain ⟨vl, hvl, hM₂w, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr h1e)
      rw [hM₂w]; exact (hwt1 vl hvl).2.2.2.1
  have hmlast_lt : p.rank (C.m jlast) (C.w jprev) < p.rank (C.m jlast) (M₂.val (C.m jlast)) := by
    have hmu : μ.val (C.m jlast) = C.w jprev := by rw [C.mu_m, hprev_last]
    have hW : p.rank (C.m jlast) (C.w jprev) < p.rank (C.m jlast) (C.w jlast) := by
      rw [← hmu, ← C.mu1_m jlast]; exact C.hm_W jlast
    rw [hM₂_ml]; by_cases hme : mc = ∅
    · rw [hM₁_e hme, hmlast]
      rw [← hmu]
      exact p.rank_lt_self ((hstab.1 (C.m jlast)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W jlast)).2)
    · obtain ⟨vl, hvl, hM₁m, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hme)
      rw [hM₁m]; have hlt := (hmc vl hvl).2.2.2.1; dsimp only [jlast] at hW ⊢; omega
  have hwlast_out : M₂.val (C.w jlast) = C.w jlast ∨ M₂.val (C.w jlast) ∉ C.verts := by
    by_cases h1e : wt1 = ∅
    · left; rw [hM₂_e h1e, hM₁_wl]
    · right; obtain ⟨vl, hvl, hM₂w, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr h1e)
      rw [hM₂w]; exact (hout vl (Finset.mem_union_right _ hvl)).1
  have hmlast_out : M₂.val (C.m jlast) = C.m jlast ∨ M₂.val (C.m jlast) ∉ C.verts := by
    rw [hM₂_ml]; by_cases hme : mc = ∅
    · left; rw [hM₁_e hme, hmlast]
    · right; obtain ⟨vl, hvl, hM₁m, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hme)
      rw [hM₁m]; exact (hout vl (Finset.mem_union_left _ hvl)).1
  -- Step 3: unravel from last
  obtain ⟨M₃, hkr₃, hM₃_acc, hM₃_C, hM₃_ow, hM₃_om, hM₃_fr⟩ :=
    cycle_unravel_from_last C hstab₁ hstab hM₂_acc hM₂_mu1 hwlast_lt hmlast_lt hwlast_out hmlast_out
  refine ⟨M₃, kReachableIn_trans (kReachableIn_trans hkr₁ hkr₂) hkr₃, hM₃_acc, hM₃_C, ?_, ?_⟩
  · intro v hv
    have hvnotC := (hout v hv).1
    have hmvnotC := (hout v hv).2
    rcases Finset.mem_union.mp hv with hvm | hv1
    · obtain ⟨vl, hvl, hM₁m, _, _, hM₁S⟩ := hM₁_ne ⟨v, hvm⟩
      have hM₂v : M₂.val v = M₁.val v :=
        hM₂_fr v (fun h => hvnotC (h ▸ C.w_mem_verts jlast))
          (by rw [hM₁_wl]; exact fun h => hvnotC (h ▸ C.w_mem_verts jlast))
          (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj hvm (h ▸ hw),
            hpair_disj v hv w (Finset.mem_union_right _ hw) (fun h => Finset.disjoint_left.mp hdisj hvm (h ▸ hw))⟩)
      have hM₂mv : M₂.val (μ₁.val v) = μ₁.val v := by
        rw [hM₂_fr (μ₁.val v) (fun h => hmvnotC (h ▸ C.w_mem_verts jlast))
          (by rw [hM₁_wl]; exact fun h => hmvnotC (h ▸ C.w_mem_verts jlast))
          (fun w hw => ⟨(hpair_disj w (Finset.mem_union_right _ hw) v hv (fun h => Finset.disjoint_left.mp hdisj hvm (h ▸ hw))).symm,
            fun h => Finset.disjoint_left.mp hdisj hvm (by
              have : v = w := by calc v = μ₁.val (μ₁.val v) := (μ₁.2 v).symm
                _ = μ₁.val (μ₁.val w) := congrArg μ₁.val h
                _ = w := μ₁.2 w
              rw [this]; exact hw)⟩), (hM₁S v hvm).1]
      have hne_M₂w : ∀ u ∈ ({v, μ₁.val v} : Finset α), u ≠ M₂.val (C.w jlast) := by
        intro u hu; by_cases h1e : wt1 = ∅
        · rw [hM₂_e h1e, hM₁_wl]
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact fun h => hvnotC (h ▸ C.w_mem_verts jlast)
          · rw [Finset.mem_singleton.mp hu']; exact fun h => hmvnotC (h ▸ C.w_mem_verts jlast)
        · obtain ⟨wl, hwl, hM₂w, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr h1e)
          rw [hM₂w]; have hvw : v ≠ wl := fun h => Finset.disjoint_left.mp hdisj hvm (h ▸ hwl)
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hvw
          · rw [Finset.mem_singleton.mp hu']; exact (hpair_disj wl (Finset.mem_union_right _ hwl) v hv hvw.symm).symm
      have hne_M₂m_mv : μ₁.val v ≠ M₂.val (C.m jlast) := by
        rw [hM₂_ml, hM₁m]; by_cases heq : v = vl
        · subst heq; exact (hmc v hvm).2.1
        · exact (hpair_disj vl (Finset.mem_union_left _ hvl) v hv (Ne.symm heq)).symm
      refine ⟨?_, by rw [hM₃_fr _ hmvnotC (hne_M₂w _ (by simp)) hne_M₂m_mv, hM₂mv]⟩
      by_cases heq : v = vl
      · subst heq; rw [← hM₁m, ← hM₂_ml]; exact hM₃_om (by rw [hM₂_ml, hM₁m]; exact fun h => hvnotC (h ▸ C.m_mem_verts jlast))
      · rw [hM₃_fr v hvnotC (hne_M₂w _ (by simp)) (by rw [hM₂_ml, hM₁m]; exact heq), hM₂v, (hM₁S v hvm).2 heq]
    · obtain ⟨vl, hvl, hM₂w, _, _, hM₂S⟩ := hM₂_ne ⟨v, hv1⟩
      have hne_M₂m : ∀ u ∈ ({v, μ₁.val v} : Finset α), u ≠ M₂.val (C.m jlast) := by
        intro u hu; rw [hM₂_ml]; by_cases hme : mc = ∅
        · rw [hM₁_e hme, hmlast]
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact fun h => hvnotC (h ▸ C.m_mem_verts jlast)
          · rw [Finset.mem_singleton.mp hu']; exact fun h => hmvnotC (h ▸ C.m_mem_verts jlast)
        · obtain ⟨wl, hwl, hM₁m, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hme)
          rw [hM₁m]; have hvw : v ≠ wl := fun h => Finset.disjoint_left.mp hdisj hwl (h ▸ hv1)
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hvw
          · rw [Finset.mem_singleton.mp hu']; exact (hpair_disj wl (Finset.mem_union_left _ hwl) v hv hvw.symm).symm
      have hne_M₂w_mv : μ₁.val v ≠ M₂.val (C.w jlast) := by
        rw [hM₂w]; by_cases heq : v = vl
        · subst heq; exact (hwt1 v hv1).2.1
        · exact (hpair_disj vl (Finset.mem_union_right _ hvl) v hv (Ne.symm heq)).symm
      refine ⟨?_, by rw [hM₃_fr _ hmvnotC hne_M₂w_mv (hne_M₂m _ (by simp)), (hM₂S v hv1).1]⟩
      by_cases heq : v = vl
      · subst heq; rw [← hM₂w]; exact hM₃_ow (by rw [hM₂w]; exact fun h => hvnotC (h ▸ C.w_mem_verts jlast))
      · rw [hM₃_fr v hvnotC (by rw [hM₂w]; exact heq) (hne_M₂m _ (by simp)), (hM₂S v hv1).2 heq]
  · intro z hzC hzS
    have hne_M₂w : z ≠ M₂.val (C.w jlast) := by
      by_cases h1e : wt1 = ∅
      · rw [hM₂_e h1e, hM₁_wl]; exact fun h => hzC (h ▸ C.w_mem_verts jlast)
      · obtain ⟨wl, hwl, hM₂w, _, _, _⟩ := hM₂_ne (Finset.nonempty_iff_ne_empty.mpr h1e)
        rw [hM₂w]; exact (hzS wl (Finset.mem_union_right _ hwl)).1
    have hne_M₂m : z ≠ M₂.val (C.m jlast) := by
      rw [hM₂_ml]; by_cases hme : mc = ∅
      · rw [hM₁_e hme, hmlast]; exact fun h => hzC (h ▸ C.m_mem_verts jlast)
      · obtain ⟨wl, hwl, hM₁m, _, _, _⟩ := hM₁_ne (Finset.nonempty_iff_ne_empty.mpr hme)
        rw [hM₁m]; exact (hzS wl (Finset.mem_union_left _ hwl)).1
    rw [hM₃_fr z hzC hne_M₂w hne_M₂m,
      hM₂_fr z (fun h => hzC (h ▸ C.w_mem_verts jlast)) (by rw [hM₁_wl]; exact fun h => hzC (h ▸ C.w_mem_verts jlast))
        (fun v hv => hzS v (Finset.mem_union_right _ hv)),
      hM₁_fr z (fun h => hzC (h ▸ C.m_mem_verts jlast)) (by rw [hmlast]; exact fun h => hzC (h ▸ C.m_mem_verts jlast))
        (fun v hv => hzS v (Finset.mem_union_left _ hv))]

/-- General cycle handler: given a cycle `C`, a nonempty set `holes` containing `0` of initially
single pairs of `C` (all other pairs of `C` in `μ₁`), and pairwise disjoint child sets
`ch_m i` (attached to `C.m i`) and `ch_w i` (attached to `C.w i`), moves all of `C.verts` to `μ`
and opens every child pair `{v, μ₁ v}` in
`allCh.card + 3 * C.L - holes.card - 1 + (if wt2_last.Nonempty then 2 else 0)` moves. -/
theorem proc_cycle_general (C : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M)
    (holes : Finset (Fin C.L)) (h0_hole : (⟨0, by have := C.hL; omega⟩ : Fin C.L) ∈ holes)
    (hholes : ∀ j ∈ holes, M.val (C.m j) = C.m j ∧ M.val (C.w j) = C.w j)
    (hnonholes : ∀ j : Fin C.L, j ∉ holes → M.val (C.m j) = C.w j)
    (ch_m ch_w : Fin C.L → Finset α)
    (hdisj_mm : ∀ i j, i ≠ j → Disjoint (ch_m i) (ch_m j))
    (hdisj_ww : ∀ i j, i ≠ j → Disjoint (ch_w i) (ch_w j))
    (hdisj_mw : ∀ i j, Disjoint (ch_m i) (ch_w j))
    (hout : ∀ v ∈ Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w,
      v ∉ C.verts ∧ μ₁.val v ∉ C.verts)
    (hpair_disj : ∀ v₁ ∈ Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w,
      ∀ v₂ ∈ Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w, v₁ ≠ v₂ → v₁ ≠ μ₁.val v₂)
    (hch_m : ∀ i, ∀ v ∈ ch_m i, G.Adj (C.m i) v ∧ μ₁.val v ≠ v ∧ M.val v = μ₁.val v ∧
      p.rank (C.m i) (C.w i) < p.rank (C.m i) v ∧ p.rank v (C.m i) < p.rank v (μ₁.val v))
    (hch_w : ∀ i, ∀ v ∈ ch_w i, G.Adj (C.w i) v ∧ μ₁.val v ≠ v ∧ M.val v = μ₁.val v ∧
      p.rank (C.w i) (C.m i) < p.rank (C.w i) v ∧ p.rank v (C.w i) < p.rank v (μ₁.val v)) :
    let allCh := Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w
    let jlast : Fin C.L := ⟨C.L - 1, by have := C.hL; omega⟩
    let j0 : Fin C.L := ⟨0, by have := C.hL; omega⟩
    let wt2_last := (ch_w jlast).filter (fun v => p.rank (C.w jlast) v < p.rank (C.w jlast) (C.m j0))
    ∃ M' : Matching α,
      KReachableIn G p.rank 1
        (allCh.card + 3 * C.L - holes.card - 1 + if wt2_last.Nonempty then 2 else 0) M M' ∧
      IsAcceptable G M' ∧
      (∀ x ∈ C.verts, M'.val x = μ.val x) ∧
      (∀ v ∈ allCh, M'.val v = v ∧ M'.val (μ₁.val v) = μ₁.val v) ∧
      (∀ z, z ∉ C.verts → (∀ v ∈ allCh, z ≠ v ∧ z ≠ μ₁.val v) → M'.val z = M.val z) := by
  classical
  have hL := C.hL
  let allCh := Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w
  let j0 : Fin C.L := ⟨0, by omega⟩
  let jlast : Fin C.L := ⟨C.L - 1, by omega⟩
  have hmem_m : ∀ i, ∀ v ∈ ch_m i, v ∈ allCh := fun i v hv =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)
  have hmem_w : ∀ i, ∀ v ∈ ch_w i, v ∈ allCh := fun i v hv =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)
  have hdisj_all : Disjoint (Finset.univ.biUnion ch_m) (Finset.univ.biUnion ch_w) := by
    rw [Finset.disjoint_left]; intro v hvm hvw
    rcases Finset.mem_biUnion.mp hvm with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hvw with ⟨j, _, hj⟩
    exact Finset.disjoint_left.mp (hdisj_mw i j) hi hj
  have hallCh_card : allCh.card =
      ∑ i : Fin C.L, ((ch_m i).card + (ch_w i).card) := by
    rw [show allCh = Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w from rfl,
      Finset.card_union_of_disjoint hdisj_all,
      Finset.card_biUnion (fun i _ j _ hij => hdisj_mm i j hij),
      Finset.card_biUnion (fun i _ j _ hij => hdisj_ww i j hij),
      Finset.sum_add_distrib]
  -- Partition ch_w i into wt1 i and wt2 i
  let wt1 (i : Fin C.L) : Finset α :=
    (ch_w i).filter (fun v => p.rank (C.w i) (C.m (C.next i)) < p.rank (C.w i) v)
  let wt2 (i : Fin C.L) : Finset α :=
    (ch_w i).filter (fun v => p.rank (C.w i) v < p.rank (C.w i) (C.m (C.next i)))
  have hwt_disj : ∀ i, Disjoint (wt1 i) (wt2 i) := by
    intro i; rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hwt_union : ∀ i, wt1 i ∪ wt2 i = ch_w i := by
    intro i; ext v; simp only [wt1, wt2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hadj_v : G.Adj (C.w i) v := (hch_w i v hv).1
      have hadj_n : G.Adj (C.w i) (C.m (C.next i)) := by
        rw [← C.mu_w i]
        exact (hstab.1 (C.w i)).resolve_left (matched_of_bSet p hstab₁ hstab (C.hw_B hstab₁ hstab i)).2
      have hne_v : v ≠ C.m (C.next i) := fun h => (hout v (hmem_w i v hv)).1 (h ▸ C.m_mem_verts (C.next i))
      have hne_r : p.rank (C.w i) v ≠ p.rank (C.w i) (C.m (C.next i)) :=
        fun h => hne_v (p.rank_inj (C.w i) v (C.m (C.next i)) hadj_v hadj_n h)
      rcases lt_or_gt_of_ne hne_r with hlt | hgt
      · exact Or.inr ⟨hv, hlt⟩
      · exact Or.inl ⟨hv, hgt⟩
  have hwt_card : ∀ i, (wt1 i).card + (wt2 i).card = (ch_w i).card := by
    intro i; rw [← Finset.card_union_of_disjoint (hwt_disj i), hwt_union i]
  -- Prefix induction on k ≤ C.L - 1
  have hprefix : ∀ (k : ℕ) (hk : k < C.L),
      let preS := Finset.univ.filter (fun j : Fin C.L => j.val < k)
      let preH := holes.filter (fun j : Fin C.L => 1 ≤ j.val ∧ j.val ≤ k)
      let preCh := preS.biUnion (fun j => ch_m j ∪ ch_w j)
      ∃ Mk : Matching α,
        KReachableIn G p.rank 1
          ((∑ j ∈ preS, ((ch_m j).card + (ch_w j).card)) + 2 * k - preH.card) M Mk ∧
        IsAcceptable G Mk ∧
        Mk.val (C.m ⟨k, hk⟩) = C.m ⟨k, hk⟩ ∧
        Mk.val (C.w ⟨k, hk⟩) = C.w ⟨k, hk⟩ ∧
        (∀ j : Fin C.L, j.val < k → Mk.val (C.m j) = C.w j) ∧
        (∀ j : Fin C.L, k < j.val → Mk.val (C.m j) = M.val (C.m j) ∧ Mk.val (C.w j) = M.val (C.w j)) ∧
        (∀ v ∈ preCh, Mk.val v = v ∧ Mk.val (μ₁.val v) = μ₁.val v) ∧
        (∀ z, z ∉ C.verts → (∀ v ∈ preCh, z ≠ v ∧ z ≠ μ₁.val v) → Mk.val z = M.val z) := by
    intro k; induction k with
    | zero =>
      intro hk
      refine ⟨M, ?_, hM, (hholes j0 h0_hole).1, (hholes j0 h0_hole).2,
        fun j hj => by omega, fun j _ => ⟨rfl, rfl⟩, by simp, fun _ _ _ => rfl⟩
      have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin C.L => j.val < 0), ((ch_m j).card + (ch_w j).card)) +
          2 * 0 - (holes.filter (fun j : Fin C.L => 1 ≤ j.val ∧ j.val ≤ 0)).card = 0 := by simp
      rw [h0]; exact kReachableIn_refl hM
    | succ k ih =>
      intro hk
      have hk' : k < C.L := by omega
      obtain ⟨Mk, hkr_k, hMk_acc, hMk_mk, hMk_wk, hMk_lt, hMk_gt, hMk_pre, hMk_fr⟩ := ih hk'
      let jk : Fin C.L := ⟨k, hk'⟩
      let jk1 : Fin C.L := ⟨k + 1, hk⟩
      have hnext_k : C.next jk = jk1 := by ext; dsimp [CycleData.next, jk, jk1]; simp [hk]
      let preS := Finset.univ.filter (fun j : Fin C.L => j.val < k)
      let preS1 := Finset.univ.filter (fun j : Fin C.L => j.val < k + 1)
      let preH := holes.filter (fun j : Fin C.L => 1 ≤ j.val ∧ j.val ≤ k)
      let preH1 := holes.filter (fun j : Fin C.L => 1 ≤ j.val ∧ j.val ≤ k + 1)
      let preCh := preS.biUnion (fun j => ch_m j ∪ ch_w j)
      let preCh1 := preS1.biUnion (fun j => ch_m j ∪ ch_w j)
      have hpreS1 : preS1 = insert jk preS := by
        ext j; simp only [preS1, preS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jk]
        constructor
        · intro h; by_cases hjk : j.val = k
          · left; exact Fin.ext hjk
          · right; omega
        · rintro (rfl | h)
          · simp
          · omega
      have hjk_not_preS : jk ∉ preS := by simp [preS, jk]
      have hsum_step : ∑ j ∈ preS1, ((ch_m j).card + (ch_w j).card) =
          (∑ j ∈ preS, ((ch_m j).card + (ch_w j).card)) + ((ch_m jk).card + (ch_w jk).card) := by
        rw [hpreS1, Finset.sum_insert hjk_not_preS, add_comm]
      have hpreCh_sub : ∀ v ∈ preCh, v ∈ allCh := by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨j, _, hj⟩
        rcases Finset.mem_union.mp hj with h | h
        · exact hmem_m j v h
        · exact hmem_w j v h
      have hdisj_cur_pre : Disjoint (ch_m jk ∪ ch_w jk) preCh := by
        rw [Finset.disjoint_left]; intro v hv hvp
        rcases Finset.mem_biUnion.mp hvp with ⟨j, hjS, hjv⟩
        have hjk_ne : jk ≠ j := fun h => hjk_not_preS (h ▸ hjS)
        rcases Finset.mem_union.mp hv with hm | hw <;> rcases Finset.mem_union.mp hjv with hjm | hjw
        · exact Finset.disjoint_left.mp (hdisj_mm jk j hjk_ne) hm hjm
        · exact Finset.disjoint_left.mp (hdisj_mw jk j) hm hjw
        · exact Finset.disjoint_left.mp (hdisj_mw j jk) hjm hw
        · exact Finset.disjoint_left.mp (hdisj_ww jk j hjk_ne) hw hjw
      have hMk_cur_v : ∀ v ∈ ch_m jk ∪ ch_w jk, Mk.val v = μ₁.val v := by
        intro v hv
        have hvall : v ∈ allCh := by
          rcases Finset.mem_union.mp hv with h | h
          · exact hmem_m jk v h
          · exact hmem_w jk v h
        rw [hMk_fr v (hout v hvall).1 (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj_cur_pre hv (h ▸ hw),
          hpair_disj v hvall w (hpreCh_sub w hw) (fun h => Finset.disjoint_left.mp hdisj_cur_pre hv (h ▸ hw))⟩)]
        rcases Finset.mem_union.mp hv with h | h
        · exact (hch_m jk v h).2.2.1
        · exact (hch_w jk v h).2.2.1
      have hpreH_le : preH.card ≤ k := by
        have hsub : preH ⊆ Finset.univ.filter (fun j : Fin C.L => 1 ≤ j.val ∧ j.val ≤ k) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        calc preH.card ≤ (Finset.univ.filter (fun j : Fin C.L => 1 ≤ j.val ∧ j.val ≤ k)).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun j : Fin C.L => j.val < k)).card := by
            refine Finset.card_le_card_of_injOn (fun j => ⟨j.val - 1, by have := j.isLt; omega⟩) ?_ ?_
            · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
            · intro a ha b hb hab
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              ext; have := congrArg Fin.val hab; dsimp at this; omega
          _ ≤ k := by
            have hcard_lt : (Finset.univ.filter (fun j : Fin C.L => j.val < k)).card = k := by
              have hbij : (Finset.univ.filter (fun j : Fin C.L => j.val < k)) =
                  (Finset.range k).attach.image (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin C.L)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range]
                exact ⟨fun h => ⟨j.val, h, Fin.ext rfl⟩, fun ⟨a, ha, heq⟩ => by rw [← heq]; exact ha⟩
              rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Finset.card_range]
            omega
      -- Helper to prove postconditions from step Mk → Mnext with cost delta
      have hfinish_step : ∀ (delta : ℕ) (Mnext : Matching α),
          KReachableIn G p.rank 1 ((ch_m jk).card + (ch_w jk).card + delta) Mk Mnext →
          IsAcceptable G Mnext →
          preH1.card + delta = preH.card + 2 →
          Mnext.val (C.m jk) = C.w jk →
          Mnext.val (C.m jk1) = C.m jk1 → Mnext.val (C.w jk1) = C.w jk1 →
          (∀ v ∈ ch_m jk ∪ ch_w jk, Mnext.val v = v ∧ Mnext.val (μ₁.val v) = μ₁.val v) →
          (∀ z, z ≠ C.m jk → z ≠ C.w jk → z ≠ C.m jk1 → z ≠ C.w jk1 →
            (∀ v ∈ ch_m jk ∪ ch_w jk, z ≠ v ∧ z ≠ μ₁.val v) → Mnext.val z = Mk.val z) →
          ∃ M', KReachableIn G p.rank 1
              ((∑ j ∈ preS1, ((ch_m j).card + (ch_w j).card)) + 2 * (k + 1) - preH1.card) M M' ∧
            IsAcceptable G M' ∧
            M'.val (C.m jk1) = C.m jk1 ∧ M'.val (C.w jk1) = C.w jk1 ∧
            (∀ j : Fin C.L, j.val < k + 1 → M'.val (C.m j) = C.w j) ∧
            (∀ j : Fin C.L, k + 1 < j.val → M'.val (C.m j) = M.val (C.m j) ∧ M'.val (C.w j) = M.val (C.w j)) ∧
            (∀ v ∈ preCh1, M'.val v = v ∧ M'.val (μ₁.val v) = μ₁.val v) ∧
            (∀ z, z ∉ C.verts → (∀ v ∈ preCh1, z ≠ v ∧ z ≠ μ₁.val v) → M'.val z = M.val z) := by
        intro delta Mnext hkr_s hMn_acc hcnt hMn_mk hMn_m1 hMn_w1 hMn_ch hMn_fr
        have htot : ((∑ j ∈ preS, ((ch_m j).card + (ch_w j).card)) + 2 * k - preH.card) +
            ((ch_m jk).card + (ch_w jk).card + delta) =
            (∑ j ∈ preS1, ((ch_m j).card + (ch_w j).card)) + 2 * (k + 1) - preH1.card := by
          rw [hsum_step]; omega
        have hcur_sub : ∀ v ∈ ch_m jk ∪ ch_w jk, v ∈ allCh := fun v hv =>
          (Finset.mem_union.mp hv).elim (hmem_m jk v) (hmem_w jk v)
        refine ⟨Mnext, htot ▸ kReachableIn_trans hkr_k hkr_s, hMn_acc, hMn_m1, hMn_w1, ?_, ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjk : j.val = k
          · have : j = jk := Fin.ext hjk; subst this; exact hMn_mk
          · have hlt : j.val < k := by omega
            rw [hMn_fr _ (fun h => hjk (congrArg Fin.val (C.hm_inj h))) (C.m_ne_w hstab₁ hstab j jk)
              (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [jk1] at this; omega)
              (C.m_ne_w hstab₁ hstab j jk1)
              (fun v hv => ⟨fun h => (hout v (hcur_sub v hv)).1 (h ▸ C.m_mem_verts j),
                fun h => (hout v (hcur_sub v hv)).2 (h ▸ C.m_mem_verts j)⟩), hMk_lt j hlt]
        · intro j hj
          have hgt : k < j.val := by omega
          have hmne : C.m j ≠ C.m jk ∧ C.m j ≠ C.m jk1 :=
            ⟨fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [jk] at this; omega,
             fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [jk1] at this; omega⟩
          have hwne : C.w j ≠ C.w jk ∧ C.w j ≠ C.w jk1 :=
            ⟨fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jk] at this; omega,
             fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jk1] at this; omega⟩
          exact ⟨by rw [hMn_fr _ hmne.1 (C.m_ne_w hstab₁ hstab j jk) hmne.2 (C.m_ne_w hstab₁ hstab j jk1)
              (fun v hv => ⟨fun h => (hout v (hcur_sub v hv)).1 (h ▸ C.m_mem_verts j),
                fun h => (hout v (hcur_sub v hv)).2 (h ▸ C.m_mem_verts j)⟩), (hMk_gt j hgt).1],
            by rw [hMn_fr _ (C.m_ne_w hstab₁ hstab jk j).symm hwne.1 (C.m_ne_w hstab₁ hstab jk1 j).symm hwne.2
              (fun v hv => ⟨fun h => (hout v (hcur_sub v hv)).1 (h ▸ C.w_mem_verts j),
                fun h => (hout v (hcur_sub v hv)).2 (h ▸ C.w_mem_verts j)⟩), (hMk_gt j hgt).2]⟩
        · intro v hv
          have hmem1 : v ∈ (ch_m jk ∪ ch_w jk) ∪ preCh := by
            simpa only [preCh1, hpreS1, Finset.biUnion_insert] using hv
          rcases Finset.mem_union.mp hmem1 with hcur | hpre
          · exact hMn_ch v hcur
          · have hvall := hpreCh_sub v hpre
            have hvnotC := (hout v hvall).1; have hmvnotC := (hout v hvall).2
            have hdisj_v : ∀ w ∈ ch_m jk ∪ ch_w jk, v ≠ w ∧ v ≠ μ₁.val w := fun w hw =>
              ⟨fun h => Finset.disjoint_left.mp hdisj_cur_pre hw (h ▸ hpre),
               hpair_disj v hvall w (hcur_sub w hw) (fun h => Finset.disjoint_left.mp hdisj_cur_pre hw (h ▸ hpre))⟩
            have hdisj_mv : ∀ w ∈ ch_m jk ∪ ch_w jk, μ₁.val v ≠ w ∧ μ₁.val v ≠ μ₁.val w := fun w hw =>
              ⟨(hpair_disj w (hcur_sub w hw) v hvall (fun h => Finset.disjoint_left.mp hdisj_cur_pre hw (h ▸ hpre))).symm,
               fun h => Finset.disjoint_left.mp hdisj_cur_pre hw (by
                 have : v = w := by calc v = μ₁.val (μ₁.val v) := (μ₁.2 v).symm
                   _ = μ₁.val (μ₁.val w) := congrArg μ₁.val h
                   _ = w := μ₁.2 w
                 rw [← this]; exact hpre)⟩
            exact ⟨by rw [hMn_fr v (fun h => hvnotC (h ▸ C.m_mem_verts jk)) (fun h => hvnotC (h ▸ C.w_mem_verts jk))
                (fun h => hvnotC (h ▸ C.m_mem_verts jk1)) (fun h => hvnotC (h ▸ C.w_mem_verts jk1)) hdisj_v,
                (hMk_pre v hpre).1],
              by rw [hMn_fr (μ₁.val v) (fun h => hmvnotC (h ▸ C.m_mem_verts jk)) (fun h => hmvnotC (h ▸ C.w_mem_verts jk))
                (fun h => hmvnotC (h ▸ C.m_mem_verts jk1)) (fun h => hmvnotC (h ▸ C.w_mem_verts jk1)) hdisj_mv,
                (hMk_pre v hpre).2]⟩
        · intro z hzC hz1
          have hz_cur : ∀ v ∈ ch_m jk ∪ ch_w jk, z ≠ v ∧ z ≠ μ₁.val v := fun v hv =>
            hz1 v (by simp only [preCh1, hpreS1, Finset.biUnion_insert]; exact Finset.mem_union_left _ hv)
          have hz_pre : ∀ v ∈ preCh, z ≠ v ∧ z ≠ μ₁.val v := fun v hv =>
            hz1 v (by simp only [preCh1, hpreS1, Finset.biUnion_insert]; exact Finset.mem_union_right _ hv)
          rw [hMn_fr z (fun h => hzC (h ▸ C.m_mem_verts jk)) (fun h => hzC (h ▸ C.w_mem_verts jk))
            (fun h => hzC (h ▸ C.m_mem_verts jk1)) (fun h => hzC (h ▸ C.w_mem_verts jk1)) hz_cur,
            hMk_fr z hzC hz_pre]
      -- Case split on whether jk1 ∈ holes
      by_cases hk1_hole : jk1 ∈ holes
      · -- Open next pair: call proc_static on (C.m jk, C.w jk) (delta = 1)
        have hpreH1 : preH1 = insert jk1 preH := by
          ext j; simp only [preH1, preH, Finset.mem_filter, Finset.mem_insert, jk1]
          constructor
          · rintro ⟨hj, h1, h2⟩; by_cases heq : j.val = k + 1
            · left; exact Fin.ext heq
            · right; exact ⟨hj, h1, by omega⟩
          · rintro (rfl | ⟨hj, h1, h2⟩)
            · exact ⟨hk1_hole, by dsimp [jk1]; omega, by simp⟩
            · exact ⟨hj, h1, by omega⟩
        have hjk1_not_preH : jk1 ∉ preH := by simp [preH, jk1]
        have hcnt : preH1.card + 1 = preH.card + 2 := by rw [hpreH1, Finset.card_insert_of_notMem hjk1_not_preH]
        obtain ⟨Mn, hkr_s, hMn_acc, hMn_mk, _, hMn_ch, hMn_fr⟩ :=
          proc_static p hstab₁ hMk_acc (x := C.m jk) (y := C.w jk) rfl (C.m_ne_w hstab₁ hstab jk jk)
            hMk_mk hMk_wk (hdisj_mw jk jk)
            (fun v hv => by
              have hva : v ∈ allCh := (Finset.mem_union.mp hv).elim (hmem_m jk v) (hmem_w jk v)
              exact ⟨fun h => (hout v hva).1 (h ▸ C.m_mem_verts jk), fun h => (hout v hva).2 (h ▸ C.m_mem_verts jk),
                fun h => (hout v hva).1 (h ▸ C.w_mem_verts jk), fun h => (hout v hva).2 (h ▸ C.w_mem_verts jk)⟩)
            (fun a ha b hb => hpair_disj a ((Finset.mem_union.mp ha).elim (hmem_m jk a) (hmem_w jk a))
              b ((Finset.mem_union.mp hb).elim (hmem_m jk b) (hmem_w jk b)))
            (fun v hv => by
              obtain ⟨hadj, hne, _, hlt1, hlt2⟩ := hch_m jk v hv
              exact ⟨hadj, hne, hMk_cur_v v (Finset.mem_union_left _ hv), by rw [C.mu1_m]; exact hlt1, hlt2⟩)
            (fun v hv => by
              obtain ⟨hadj, hne, _, hlt1, hlt2⟩ := hch_w jk v hv
              exact ⟨hadj, hne, hMk_cur_v v (Finset.mem_union_right _ hv), by rw [C.mu1_w]; exact hlt1, hlt2⟩)
        have hMn_m1 : Mn.val (C.m jk1) = C.m jk1 := by
          rw [hMn_fr _ (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [jk, jk1] at this; omega)
            (C.m_ne_w hstab₁ hstab jk1 jk)
            (fun v hv => by
              have hva : v ∈ allCh := (Finset.mem_union.mp hv).elim (hmem_m jk v) (hmem_w jk v)
              exact ⟨fun h => (hout v hva).1 (h ▸ C.m_mem_verts jk1), fun h => (hout v hva).2 (h ▸ C.m_mem_verts jk1)⟩),
            (hMk_gt jk1 (by dsimp [jk1]; omega)).1, (hholes jk1 hk1_hole).1]
        have hMn_w1 : Mn.val (C.w jk1) = C.w jk1 := by
          rw [hMn_fr _ (C.m_ne_w hstab₁ hstab jk jk1).symm
            (fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jk, jk1] at this; omega)
            (fun v hv => by
              have hva : v ∈ allCh := (Finset.mem_union.mp hv).elim (hmem_m jk v) (hmem_w jk v)
              exact ⟨fun h => (hout v hva).1 (h ▸ C.w_mem_verts jk1), fun h => (hout v hva).2 (h ▸ C.w_mem_verts jk1)⟩),
            (hMk_gt jk1 (by dsimp [jk1]; omega)).2, (hholes jk1 hk1_hole).2]
        exact hfinish_step 1 Mn hkr_s hMn_acc hcnt hMn_mk hMn_m1 hMn_w1 hMn_ch
          (fun z h1 h2 _ _ h5 => hMn_fr z h1 h2 h5)
      · -- Closed next pair: call proc_cycle_step_closed on jk (delta = 2)
        have hpreH1 : preH1 = preH := by
          ext j; simp only [preH1, preH, Finset.mem_filter]
          constructor
          · rintro ⟨hj, h1, h2⟩; refine ⟨hj, h1, ?_⟩
            by_contra hgt; have : j = jk1 := Fin.ext (by dsimp [jk1]; omega); exact hk1_hole (this ▸ hj)
          · rintro ⟨hj, h1, h2⟩; exact ⟨hj, h1, by omega⟩
        have hcnt : preH1.card + 2 = preH.card + 2 := by rw [hpreH1]
        have hMk_m1 : Mk.val (C.m (C.next jk)) = C.w (C.next jk) := by
          rw [hnext_k, (hMk_gt jk1 (by dsimp [jk1]; omega)).1, hnonholes jk1 hk1_hole]
        have hunion_eq : ch_m jk ∪ wt1 jk ∪ wt2 jk = ch_m jk ∪ ch_w jk := by
          rw [Finset.union_assoc, hwt_union jk]
        obtain ⟨Mn, hkr_s, hMn_acc, hMn_mk, _, hMn_m1, hMn_w1, hMn_ch, hMn_fr⟩ :=
          proc_cycle_step_closed C hstab₁ hstab hMk_acc jk hMk_mk hMk_wk hMk_m1
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hdisj_mw jk jk))
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hdisj_mw jk jk))
            (hwt_disj jk)
            (fun v hv => by
              rw [hunion_eq] at hv
              exact hout v ((Finset.mem_union.mp hv).elim (hmem_m jk v) (hmem_w jk v)))
            (fun a ha b hb => by
              rw [hunion_eq] at ha hb
              exact hpair_disj a ((Finset.mem_union.mp ha).elim (hmem_m jk a) (hmem_w jk a))
                b ((Finset.mem_union.mp hb).elim (hmem_m jk b) (hmem_w jk b)))
            (fun v hv => by
              obtain ⟨hadj, hne, _, hlt1, hlt2⟩ := hch_m jk v hv
              exact ⟨hadj, hne, hMk_cur_v v (Finset.mem_union_left _ hv), hlt1, hlt2⟩)
            (fun v hv => by
              rcases Finset.mem_filter.mp hv with ⟨hvw, hlt_n⟩
              obtain ⟨hadj, hne, _, _, hlt2⟩ := hch_w jk v hvw
              exact ⟨hadj, hne, hMk_cur_v v (Finset.mem_union_right _ hvw), hlt_n, hlt2⟩)
            (fun v hv => by
              rcases Finset.mem_filter.mp hv with ⟨hvw, hlt_n⟩
              obtain ⟨hadj, hne, _, hlt1, hlt2⟩ := hch_w jk v hvw
              exact ⟨hadj, hne, hMk_cur_v v (Finset.mem_union_right _ hvw), hlt1, hlt_n, hlt2⟩)
        rw [hunion_eq] at hMn_ch hMn_fr
        rw [hnext_k] at hMn_m1 hMn_w1 hMn_fr
        have hcost_s : (ch_m jk).card + (wt1 jk).card + (wt2 jk).card + 2 =
            (ch_m jk).card + (ch_w jk).card + 2 := by have := hwt_card jk; omega
        rw [hcost_s] at hkr_s
        exact hfinish_step 2 Mn hkr_s hMn_acc hcnt hMn_mk hMn_m1 hMn_w1 hMn_ch hMn_fr
  -- Apply hprefix at k = C.L - 1
  obtain ⟨Mpre, hkr_pre, hMpre_acc, hMpre_ml, hMpre_wl, hMpre_lt, _, hMpre_ch, hMpre_fr⟩ :=
    hprefix (C.L - 1) (by omega)
  let preS := Finset.univ.filter (fun j : Fin C.L => j.val < C.L - 1)
  let preH := holes.filter (fun j : Fin C.L => 1 ≤ j.val ∧ j.val ≤ C.L - 1)
  let preCh := preS.biUnion (fun j => ch_m j ∪ ch_w j)
  have hpreH_card : preH.card = holes.card - 1 := by
    have heq : preH = holes.erase j0 := by
      ext j; simp only [preH, Finset.mem_filter, Finset.mem_erase, j0]
      constructor
      · rintro ⟨hj, h1, _⟩; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hj⟩
      · rintro ⟨hne, hj⟩; have hlt := j.isLt
        have hne0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
        exact ⟨hj, by omega, by omega⟩
    rw [heq, Finset.card_erase_of_mem h0_hole]
  have hholes_card_le : holes.card ≤ C.L := by
    calc holes.card ≤ Fintype.card (Fin C.L) := Finset.card_le_univ holes
      _ = C.L := Fintype.card_fin C.L
  have hholes_pos : 1 ≤ holes.card := Finset.card_pos.mpr ⟨j0, h0_hole⟩
  have hsum_all : (∑ j ∈ preS, ((ch_m j).card + (ch_w j).card)) + ((ch_m jlast).card + (ch_w jlast).card) =
      allCh.card := by
    rw [hallCh_card]
    have h1 : insert jlast preS = Finset.univ := by
      ext j; simp only [Finset.mem_insert, preS, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, jlast]
      have := j.isLt; by_cases h : j.val = C.L - 1
      · left; exact Fin.ext h
      · right; omega
    have hnot : jlast ∉ preS := by simp [preS, jlast]
    rw [← h1, Finset.sum_insert hnot, add_comm]
  have hpreCh_sub : ∀ v ∈ preCh, v ∈ allCh := by
    intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨j, _, hj⟩
    exact (Finset.mem_union.mp hj).elim (hmem_m j v) (hmem_w j v)
  have hallCh_split : allCh = (ch_m jlast ∪ ch_w jlast) ∪ preCh := by
    ext v; simp only [allCh, preCh, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      preS, Finset.mem_filter]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · by_cases h : i.val = C.L - 1
        · left; left; rwa [show i = jlast from Fin.ext h] at hi
        · right; exact ⟨i, by have := i.isLt; omega, Or.inl hi⟩
      · by_cases h : i.val = C.L - 1
        · left; right; rwa [show i = jlast from Fin.ext h] at hi
        · right; exact ⟨i, by have := i.isLt; omega, Or.inr hi⟩
    · rintro ((h | h) | ⟨i, _, h | h⟩)
      · exact Or.inl ⟨jlast, h⟩
      · exact Or.inr ⟨jlast, h⟩
      · exact Or.inl ⟨i, h⟩
      · exact Or.inr ⟨i, h⟩
  have hdisj_last_pre : Disjoint (ch_m jlast ∪ ch_w jlast) preCh := by
    rw [Finset.disjoint_left]; intro v hv hvp
    rcases Finset.mem_biUnion.mp hvp with ⟨j, hjS, hjv⟩
    have hne : jlast ≠ j := fun h => by
      simp only [preS, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
      rw [← h] at hjS; dsimp [jlast] at hjS; omega
    rcases Finset.mem_union.mp hv with hm | hw <;> rcases Finset.mem_union.mp hjv with hjm | hjw
    · exact Finset.disjoint_left.mp (hdisj_mm jlast j hne) hm hjm
    · exact Finset.disjoint_left.mp (hdisj_mw jlast j) hm hjw
    · exact Finset.disjoint_left.mp (hdisj_mw j jlast) hjm hw
    · exact Finset.disjoint_left.mp (hdisj_ww jlast j hne) hw hjw
  have hMpre_last_v : ∀ v ∈ ch_m jlast ∪ ch_w jlast, Mpre.val v = μ₁.val v := by
    intro v hv
    have hva : v ∈ allCh := (Finset.mem_union.mp hv).elim (hmem_m jlast v) (hmem_w jlast v)
    rw [hMpre_fr v (hout v hva).1 (fun w hw => ⟨fun h => Finset.disjoint_left.mp hdisj_last_pre hv (h ▸ hw),
      hpair_disj v hva w (hpreCh_sub w hw) (fun h => Finset.disjoint_left.mp hdisj_last_pre hv (h ▸ hw))⟩)]
    exact (Finset.mem_union.mp hv).elim (fun h => (hch_m jlast v h).2.2.1) (fun h => (hch_w jlast v h).2.2.1)
  have hnext_last : C.next jlast = j0 := by ext; simp [CycleData.next, jlast, j0]; omega
  -- Helper for combining Mpre → Mfin on last pair
  have hfinish_last : ∀ (extra : ℕ) (Mfin : Matching α),
      KReachableIn G p.rank 1 ((ch_m jlast).card + (ch_w jlast).card + C.L + extra) Mpre Mfin →
      IsAcceptable G Mfin →
      (∀ x ∈ C.verts, Mfin.val x = μ.val x) →
      (∀ v ∈ ch_m jlast ∪ ch_w jlast, Mfin.val v = v ∧ Mfin.val (μ₁.val v) = μ₁.val v) →
      (∀ z, z ∉ C.verts → (∀ v ∈ ch_m jlast ∪ ch_w jlast, z ≠ v ∧ z ≠ μ₁.val v) → Mfin.val z = Mpre.val z) →
      ∃ M', KReachableIn G p.rank 1 (allCh.card + 3 * C.L - holes.card - 1 + extra) M M' ∧
        IsAcceptable G M' ∧ (∀ x ∈ C.verts, M'.val x = μ.val x) ∧
        (∀ v ∈ allCh, M'.val v = v ∧ M'.val (μ₁.val v) = μ₁.val v) ∧
        (∀ z, z ∉ C.verts → (∀ v ∈ allCh, z ≠ v ∧ z ≠ μ₁.val v) → M'.val z = M.val z) := by
    intro extra Mfin hkr_f hMf_acc hMf_C hMf_last hMf_fr
    have htot : ((∑ j ∈ preS, ((ch_m j).card + (ch_w j).card)) + 2 * (C.L - 1) - preH.card) +
        ((ch_m jlast).card + (ch_w jlast).card + C.L + extra) =
        allCh.card + 3 * C.L - holes.card - 1 + extra := by
      rw [hpreH_card]; omega
    refine ⟨Mfin, htot ▸ kReachableIn_trans hkr_pre hkr_f, hMf_acc, hMf_C, ?_, ?_⟩
    · intro v hv; rw [hallCh_split] at hv
      rcases Finset.mem_union.mp hv with hl | hp
      · exact hMf_last v hl
      · have hva := hpreCh_sub v hp
        have hdisj_v : ∀ w ∈ ch_m jlast ∪ ch_w jlast, v ≠ w ∧ v ≠ μ₁.val w := fun w hw =>
          ⟨fun h => Finset.disjoint_left.mp hdisj_last_pre hw (h ▸ hp),
           hpair_disj v hva w ((Finset.mem_union.mp hw).elim (hmem_m jlast w) (hmem_w jlast w))
             (fun h => Finset.disjoint_left.mp hdisj_last_pre hw (h ▸ hp))⟩
        have hdisj_mv : ∀ w ∈ ch_m jlast ∪ ch_w jlast, μ₁.val v ≠ w ∧ μ₁.val v ≠ μ₁.val w := fun w hw =>
          ⟨(hpair_disj w ((Finset.mem_union.mp hw).elim (hmem_m jlast w) (hmem_w jlast w)) v hva
             (fun h => Finset.disjoint_left.mp hdisj_last_pre hw (h ▸ hp))).symm,
           fun h => Finset.disjoint_left.mp hdisj_last_pre hw (by
             have : v = w := by calc v = μ₁.val (μ₁.val v) := (μ₁.2 v).symm
               _ = μ₁.val (μ₁.val w) := congrArg μ₁.val h
               _ = w := μ₁.2 w
             rw [← this]; exact hp)⟩
        exact ⟨by rw [hMf_fr v (hout v hva).1 hdisj_v, (hMpre_ch v hp).1],
          by rw [hMf_fr (μ₁.val v) (hout v hva).2 hdisj_mv, (hMpre_ch v hp).2]⟩
    · intro z hzC hzAll
      rw [hMf_fr z hzC (fun v hv => hzAll v (hallCh_split ▸ Finset.mem_union_left _ hv)),
        hMpre_fr z hzC (fun v hv => hzAll v (hallCh_split ▸ Finset.mem_union_right _ hv))]
  -- Case split on whether wt2_last is nonempty
  have hwt2_eq : (ch_w jlast).filter (fun v => p.rank (C.w jlast) v < p.rank (C.w jlast) (C.m j0)) = wt2 jlast := by
    simp only [wt2, hnext_last]
  dsimp only; rw [hwt2_eq]
  by_cases hwt2_ne : (wt2 jlast).Nonempty
  · -- Subcase C2: wt2 jlast nonempty → proc_cycle_step_closed jlast + cycle_unravel_full
    simp only [hwt2_ne, ↓reduceIte]
    have hunion_eq : ch_m jlast ∪ wt1 jlast ∪ wt2 jlast = ch_m jlast ∪ ch_w jlast := by
      rw [Finset.union_assoc, hwt_union jlast]
    have hMpre_m0 : Mpre.val (C.m (C.next jlast)) = C.w (C.next jlast) := by
      rw [hnext_last]; exact hMpre_lt j0 (by dsimp [j0]; omega)
    obtain ⟨M1, hkr1, hM1_acc, hM1_ml, _, hM1_m0, hM1_w0, hM1_ch, hM1_fr⟩ :=
      proc_cycle_step_closed C hstab₁ hstab hMpre_acc jlast hMpre_ml hMpre_wl hMpre_m0
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hdisj_mw jlast jlast))
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hdisj_mw jlast jlast))
        (hwt_disj jlast)
        (fun v hv => by rw [hunion_eq] at hv; exact hout v ((Finset.mem_union.mp hv).elim (hmem_m jlast v) (hmem_w jlast v)))
        (fun a ha b hb => by
          rw [hunion_eq] at ha hb
          exact hpair_disj a ((Finset.mem_union.mp ha).elim (hmem_m jlast a) (hmem_w jlast a))
            b ((Finset.mem_union.mp hb).elim (hmem_m jlast b) (hmem_w jlast b)))
        (fun v hv => by
          obtain ⟨hadj, hne, _, hlt1, hlt2⟩ := hch_m jlast v hv
          exact ⟨hadj, hne, hMpre_last_v v (Finset.mem_union_left _ hv), hlt1, hlt2⟩)
        (fun v hv => by
          rcases Finset.mem_filter.mp hv with ⟨hvw, hlt_n⟩
          obtain ⟨hadj, hne, _, _, hlt2⟩ := hch_w jlast v hvw
          exact ⟨hadj, hne, hMpre_last_v v (Finset.mem_union_right _ hvw), hlt_n, hlt2⟩)
        (fun v hv => by
          rcases Finset.mem_filter.mp hv with ⟨hvw, hlt_n⟩
          obtain ⟨hadj, hne, _, hlt1, hlt2⟩ := hch_w jlast v hvw
          exact ⟨hadj, hne, hMpre_last_v v (Finset.mem_union_right _ hvw), hlt1, hlt_n, hlt2⟩)
    rw [hunion_eq] at hM1_ch hM1_fr
    rw [hnext_last] at hM1_m0 hM1_w0 hM1_fr
    have hM1_mu1 : ∀ j : Fin C.L, 1 ≤ j.val → M1.val (C.m j) = C.w j := by
      intro j hj
      by_cases hjl : j.val = C.L - 1
      · rw [show j = jlast from Fin.ext hjl]; exact hM1_ml
      · rw [hM1_fr _ (fun h => hjl (congrArg Fin.val (C.hm_inj h))) (C.m_ne_w hstab₁ hstab j jlast)
          (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0] at this; omega)
          (C.m_ne_w hstab₁ hstab j j0)
          (fun v hv => by
            have hva := (Finset.mem_union.mp hv).elim (hmem_m jlast v) (hmem_w jlast v)
            exact ⟨fun h => (hout v hva).1 (h ▸ C.m_mem_verts j), fun h => (hout v hva).2 (h ▸ C.m_mem_verts j)⟩),
          hMpre_lt j (by have := j.isLt; omega)]
    have hm0_lt : p.rank (C.m j0) (C.w jlast) < p.rank (C.m j0) (M1.val (C.m j0)) := by
      rw [hM1_m0]
      have hprev0 : C.prev j0 = jlast := by ext; simp [CycleData.prev, j0, jlast]
      have hmu : μ.val (C.m j0) = C.w jlast := by rw [C.mu_m, hprev0]
      rw [← hmu]; exact p.rank_lt_self ((hstab.1 (C.m j0)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W j0)).2)
    obtain ⟨M2, hkr2, hM2_acc, hM2_C, _, hM2_fr⟩ :=
      cycle_unravel_full C hstab₁ hstab hM1_acc hM1_w0 hM1_mu1 hm0_lt (Or.inl hM1_m0)
    have hkr_f : KReachableIn G p.rank 1 ((ch_m jlast).card + (ch_w jlast).card + C.L + 2) Mpre M2 := by
      have h1 : (ch_m jlast).card + (wt1 jlast).card + (wt2 jlast).card + 2 + C.L =
          (ch_m jlast).card + (ch_w jlast).card + C.L + 2 := by have := hwt_card jlast; omega
      exact h1 ▸ kReachableIn_trans hkr1 hkr2
    exact hfinish_last 2 M2 hkr_f hM2_acc hM2_C
      (fun v hv => by
        have hva := (Finset.mem_union.mp hv).elim (hmem_m jlast v) (hmem_w jlast v)
        exact ⟨by rw [hM2_fr v (hout v hva).1 (by rw [hM1_m0]; exact fun h => (hout v hva).1 (h ▸ C.m_mem_verts j0)), (hM1_ch v hv).1],
          by rw [hM2_fr (μ₁.val v) (hout v hva).2 (by rw [hM1_m0]; exact fun h => (hout v hva).2 (h ▸ C.m_mem_verts j0)), (hM1_ch v hv).2]⟩)
      (fun z hzC hzL => by
        rw [hM2_fr z hzC (by rw [hM1_m0]; exact fun h => hzC (h ▸ C.m_mem_verts j0)),
          hM1_fr z (fun h => hzC (h ▸ C.m_mem_verts jlast)) (fun h => hzC (h ▸ C.w_mem_verts jlast))
            (fun h => hzC (h ▸ C.m_mem_verts j0)) (fun h => hzC (h ▸ C.w_mem_verts j0)) hzL])
  · -- Subcase C1: wt2 jlast empty → proc_cycle_last_no_wt2
    simp only [hwt2_ne, ↓reduceIte]
    have hwt2_e : wt2 jlast = ∅ := Finset.not_nonempty_iff_eq_empty.mp hwt2_ne
    have hwt1_eq : wt1 jlast = ch_w jlast := by rw [← hwt_union jlast, hwt2_e, Finset.union_empty]
    obtain ⟨Mfin, hkr_f, hMf_acc, hMf_C, hMf_ch, hMf_fr⟩ :=
      proc_cycle_last_no_wt2 C hstab₁ hstab hMpre_acc hMpre_lt hMpre_ml hMpre_wl (hdisj_mw jlast jlast)
        (fun v hv => hout v ((Finset.mem_union.mp hv).elim (hmem_m jlast v) (hmem_w jlast v)))
        (fun a ha b hb => hpair_disj a ((Finset.mem_union.mp ha).elim (hmem_m jlast a) (hmem_w jlast a))
          b ((Finset.mem_union.mp hb).elim (hmem_m jlast b) (hmem_w jlast b)))
        (fun v hv => by
          obtain ⟨hadj, hne, _, hlt1, hlt2⟩ := hch_m jlast v hv
          exact ⟨hadj, hne, hMpre_last_v v (Finset.mem_union_left _ hv), hlt1, hlt2⟩)
        (fun v hv => by
          have hv1 : v ∈ wt1 jlast := hwt1_eq.symm ▸ hv
          have hlt_n := (Finset.mem_filter.mp hv1).2
          rw [hnext_last] at hlt_n
          obtain ⟨hadj, hne, _, _, hlt2⟩ := hch_w jlast v hv
          exact ⟨hadj, hne, hMpre_last_v v (Finset.mem_union_right _ hv), hlt_n, hlt2⟩)
    exact hfinish_last 0 Mfin hkr_f hMf_acc hMf_C hMf_ch hMf_fr

/-- One step of a Type-B chain wrap: given cycle `B` (`w 0` single, pairs `1 .. L - 1` in `μ₁`,
`m 0` preferring `w (L - 1)` over `M (m 0)` which is self or outside `B.verts ∪ V_in`), a disjoint
inner set `V_in` containing `{v, μ₁ v}` (`v` matched to `μ₁ v` in `M`), a Type-II bridge
`(B.w (L - 1), v)`, and an inner execution taking `k` moves from the bridged state to `μ` on
`V_in` while dumping `B.w (L - 1)` to single, executes `B` and `V_in` together in `B.L + k + 1`
moves, putting `B.verts ∪ V_in` in `μ` and dumping `M (B.m 0)` (if `≠ B.m 0`). -/
theorem chain_wrap (B : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M) {V_in : Finset α} (hdisj : Disjoint B.verts V_in)
    {v : α} (hv_in : v ∈ V_in) (hmv_in : μ₁.val v ∈ V_in)
    (hw0 : M.val (B.w ⟨0, by have := B.hL; omega⟩) = B.w ⟨0, by have := B.hL; omega⟩)
    (hmu1 : ∀ j : Fin B.L, 1 ≤ j.val → M.val (B.m j) = B.w j)
    (hm0_lt : p.rank (B.m ⟨0, by have := B.hL; omega⟩) (B.w ⟨B.L - 1, by have := B.hL; omega⟩) <
      p.rank (B.m ⟨0, by have := B.hL; omega⟩) (M.val (B.m ⟨0, by have := B.hL; omega⟩)))
    (hm0_out : M.val (B.m ⟨0, by have := B.hL; omega⟩) = B.m ⟨0, by have := B.hL; omega⟩ ∨
      (M.val (B.m ⟨0, by have := B.hL; omega⟩) ∉ B.verts ∧ M.val (B.m ⟨0, by have := B.hL; omega⟩) ∉ V_in))
    (hadj_br : G.Adj (B.w ⟨B.L - 1, by have := B.hL; omega⟩) v)
    (hv_ne : μ₁.val v ≠ v) (hMv : M.val v = μ₁.val v)
    (hv_lt : p.rank v (B.w ⟨B.L - 1, by have := B.hL; omega⟩) < p.rank v (μ₁.val v))
    {P : ℕ → Prop}
    (hinner : ∀ M_mid : Matching α, IsAcceptable G M_mid →
      M_mid.val (B.w ⟨B.L - 1, by have := B.hL; omega⟩) = v →
      M_mid.val v = B.w ⟨B.L - 1, by have := B.hL; omega⟩ →
      M_mid.val (μ₁.val v) = μ₁.val v →
      (∀ z ∈ V_in, z ≠ v → z ≠ μ₁.val v → M_mid.val z = M.val z) →
      ∃ (k : ℕ) (M_out : Matching α), P k ∧ KReachableIn G p.rank 1 k M_mid M_out ∧ IsAcceptable G M_out ∧
        (∀ z ∈ V_in, M_out.val z = μ.val z) ∧
        M_out.val (B.w ⟨B.L - 1, by have := B.hL; omega⟩) = B.w ⟨B.L - 1, by have := B.hL; omega⟩ ∧
        (∀ z, z ∉ V_in → z ≠ B.w ⟨B.L - 1, by have := B.hL; omega⟩ → M_out.val z = M_mid.val z)) :
    ∃ (k : ℕ) (M' : Matching α), P k ∧ KReachableIn G p.rank 1 (B.L + k + 1) M M' ∧ IsAcceptable G M' ∧
      (∀ z ∈ B.verts ∪ V_in, M'.val z = μ.val z) ∧
      (M.val (B.m ⟨0, by have := B.hL; omega⟩) ≠ B.m ⟨0, by have := B.hL; omega⟩ →
        M'.val (M.val (B.m ⟨0, by have := B.hL; omega⟩)) = M.val (B.m ⟨0, by have := B.hL; omega⟩)) ∧
      (∀ z, z ∉ B.verts → z ∉ V_in → z ≠ M.val (B.m ⟨0, by have := B.hL; omega⟩) → M'.val z = M.val z) := by
  have hL := B.hL
  let j0 : Fin B.L := ⟨0, by omega⟩
  let jlast : Fin B.L := ⟨B.L - 1, by omega⟩
  have hprev0 : B.prev j0 = jlast := by ext; simp [CycleData.prev, j0, jlast]
  have hnext_last : B.next jlast = j0 := by ext; simp [CycleData.next, jlast, j0]; omega
  have hnotB_of_in : ∀ z ∈ V_in, z ∉ B.verts := fun z hz => Finset.disjoint_right.mp hdisj hz
  -- Step 1: forward sweep on B (B.L - 1 moves)
  obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_wl, hM₁_done, hM₁_fr⟩ :=
    cycle_forward_sweep B hstab₁ hstab hM (k := B.L - 1) (by omega) hw0 (fun j h1 _ => hmu1 j h1)
  have hM₁_outB : ∀ z, z ∉ B.verts → M₁.val z = M.val z := fun z hz =>
    hM₁_fr z (fun j _ h => hz (h ▸ B.w_mem_verts j))
      (fun j _ _ => ⟨fun h => hz (h ▸ B.m_mem_verts j), fun h => hz (h ▸ B.w_mem_verts j)⟩)
  have hM₁_m0 : M₁.val (B.m j0) = M.val (B.m j0) :=
    hM₁_fr (B.m j0) (fun j _ => B.m_ne_w hstab₁ hstab j0 j)
      (fun j h1 _ => ⟨fun h => by have := congrArg Fin.val (B.hm_inj h); dsimp [j0] at this; omega,
        B.m_ne_w hstab₁ hstab j0 j⟩)
  have hM₁v : M₁.val v = μ₁.val v := by rw [hM₁_outB v (hnotB_of_in v hv_in), hMv]
  -- Step 2: bridge (B.w jlast, v) (1 move)
  obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_wl, hM₂_v, _, hM₂_old_v, hM₂_fr⟩ :=
    step_frame p hM₁_acc hadj_br
      (by rw [hM₁_wl]; exact fun h => hnotB_of_in v hv_in (h ▸ B.w_mem_verts jlast))
      (by rw [hM₁_wl]; exact p.rank_lt_self hadj_br)
      (by rw [hM₁v]; exact hv_lt)
  have hM₂_mv : M₂.val (μ₁.val v) = μ₁.val v := by
    rw [← hM₁v]; exact hM₂_old_v (by rw [hM₁v]; exact hv_ne)
  have hM₂_in : ∀ z ∈ V_in, z ≠ v → z ≠ μ₁.val v → M₂.val z = M.val z := by
    intro z hz hzv hzmv
    rw [hM₂_fr z (fun h => hnotB_of_in z hz (h ▸ B.w_mem_verts jlast)) hzv
      (by rw [hM₁_wl]; exact fun h => hnotB_of_in z hz (h ▸ B.w_mem_verts jlast))
      (by rw [hM₁v]; exact hzmv), hM₁_outB z (hnotB_of_in z hz)]
  -- Step 3: inner procedure (k moves)
  obtain ⟨k, M₃, hkP, hkr₃, hM₃_acc, hM₃_in, hM₃_wl, hM₃_fr⟩ :=
    hinner M₂ hM₂_acc hM₂_wl hM₂_v hM₂_mv hM₂_in
  have hM₃_B : ∀ z ∈ B.verts, z ≠ B.w jlast → M₃.val z = M₁.val z := by
    intro z hz hzwl
    have hz_notIn : z ∉ V_in := Finset.disjoint_left.mp hdisj hz
    rw [hM₃_fr z hz_notIn hzwl,
      hM₂_fr z hzwl (fun h => hz_notIn (h ▸ hv_in)) (by rw [hM₁_wl]; exact hzwl)
        (by rw [hM₁v]; exact fun h => hz_notIn (h ▸ hmv_in))]
  have hM₃_m0 : M₃.val (B.m j0) = M.val (B.m j0) := by
    rw [hM₃_B (B.m j0) (B.m_mem_verts j0) (B.m_ne_w hstab₁ hstab j0 jlast), hM₁_m0]
  have hmu_m0 : μ.val (B.m j0) = B.w jlast := by rw [B.mu_m, hprev0]
  have hadj0 : G.Adj (B.m j0) (B.w jlast) := by
    rw [← hmu_m0]; exact (hstab.1 (B.m j0)).resolve_left (matched_of_wSet p hstab₁ hstab (B.hm_W j0)).2
  have hM₃_m0_ne : M₃.val (B.m j0) ≠ B.w jlast := by
    rw [hM₃_m0]; rcases hm0_out with h | ⟨hB, _⟩
    · rw [h]; exact B.m_ne_w hstab₁ hstab j0 jlast
    · exact fun heq => hB (heq ▸ B.w_mem_verts jlast)
  -- Step 4: unwind (B.m 0, B.w (L - 1)) (1 move)
  obtain ⟨M₄, hkr₄, hM₄_acc, hM₄_m0, hM₄_wl, hM₄_old_m0, _, hM₄_fr⟩ :=
    step_frame p hM₃_acc hadj0 hM₃_m0_ne (by rw [hM₃_m0]; exact hm0_lt)
      (by rw [hM₃_wl]; exact p.rank_lt_self hadj0.symm)
  have hkr : KReachableIn G p.rank 1 (B.L + k + 1) M M₄ := by
    have h1 : (B.L - 1) + 1 + k + 1 = B.L + k + 1 := by omega
    exact h1 ▸ kReachableIn_trans (kReachableIn_trans (kReachableIn_trans hkr₁ hkr₂) hkr₃) hkr₄
  have hne_old_BV : ∀ z ∈ B.verts ∪ V_in, z ≠ B.m j0 → z ≠ M₃.val (B.m j0) := by
    intro z hz hzm; rw [hM₃_m0]; rcases hm0_out with h | ⟨hB, hV⟩
    · rw [h]; exact hzm
    · rcases Finset.mem_union.mp hz with hzB | hzV
      · exact fun heq => hB (heq ▸ hzB)
      · exact fun heq => hV (heq ▸ hzV)
  refine ⟨k, M₄, hkP, hkr, hM₄_acc, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hzB | hzV
    · rcases (B.mem_verts_iff z).mp hzB with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · by_cases hj0 : j.val = 0
        · rw [show j = j0 from Fin.ext hj0, hM₄_m0, hmu_m0]
        · have h1 : 1 ≤ j.val := by omega
          have h2 : j.val ≤ B.L - 1 := by have := j.isLt; omega
          have hne0 : B.m j ≠ B.m j0 := fun h => hj0 (congrArg Fin.val (B.hm_inj h))
          rw [hM₄_fr _ hne0 (B.m_ne_w hstab₁ hstab j jlast) (hne_old_BV _ hz hne0)
            (by rw [hM₃_wl]; exact B.m_ne_w hstab₁ hstab j jlast),
            hM₃_B _ hzB (B.m_ne_w hstab₁ hstab j jlast), (hM₁_done j h1 h2).1, B.mu_m]
      · by_cases hjl : j.val = B.L - 1
        · rw [show j = jlast from Fin.ext hjl, hM₄_wl, B.mu_w, hnext_last]
        · have hne_l : B.w j ≠ B.w jlast := fun h => hjl (congrArg Fin.val (B.hw_inj h))
          have h1 : 1 ≤ (B.next j).val := by dsimp [CycleData.next]; have := j.isLt; split_ifs <;> omega
          have h2 : (B.next j).val ≤ B.L - 1 := by have := (B.next j).isLt; omega
          rw [hM₄_fr _ (B.m_ne_w hstab₁ hstab j0 j).symm hne_l
            (hne_old_BV _ hz (B.m_ne_w hstab₁ hstab j0 j).symm) (by rw [hM₃_wl]; exact hne_l),
            hM₃_B _ hzB hne_l]
          have hd := (hM₁_done (B.next j) h1 h2).2
          rw [B.prev_next j] at hd; rw [hd, B.mu_w]
    · have hz_notB := hnotB_of_in z hzV
      rw [hM₄_fr z (fun h => hz_notB (h ▸ B.m_mem_verts j0)) (fun h => hz_notB (h ▸ B.w_mem_verts jlast))
        (hne_old_BV z hz (fun h => hz_notB (h ▸ B.m_mem_verts j0)))
        (by rw [hM₃_wl]; exact fun h => hz_notB (h ▸ B.w_mem_verts jlast)), hM₃_in z hzV]
  · intro hne; rw [← hM₃_m0] at hne ⊢; exact hM₄_old_m0 hne
  · intro z hzB hzV hzold
    rw [hM₄_fr z (fun h => hzB (h ▸ B.m_mem_verts j0)) (fun h => hzB (h ▸ B.w_mem_verts jlast))
      (by rw [hM₃_m0]; exact hzold) (by rw [hM₃_wl]; exact fun h => hzB (h ▸ B.w_mem_verts jlast)),
      hM₃_fr z hzV (fun h => hzB (h ▸ B.w_mem_verts jlast)),
      hM₂_fr z (fun h => hzB (h ▸ B.w_mem_verts jlast)) (fun h => hzV (h ▸ hv_in))
        (by rw [hM₁_wl]; exact fun h => hzB (h ▸ B.w_mem_verts jlast))
        (by rw [hM₁v]; exact fun h => hzV (h ▸ hmv_in)),
      hM₁_outB z hzB]

/-- Pivot handler for the last cycle `B` of a non-leaf Type-B chain (`t ≥ 2`): starting with
`B.w 0` single, `B.m 0` held by external parent `u_prev` (Type-II incoming bridge), pairs
`1 .. L - 1` of `B` in `μ₁`, and outgoing Type-II child target `v_X` matched to `μ₁ v_X`,
executes `3 * B.L + 2` moves ending with all of `B.verts` in `μ`, `u_prev` single, and both
`v_X` and `μ₁ v_X` single (and nothing outside `B.verts ∪ {u_prev, v_X, μ₁ v_X}` changed). -/
theorem proc_chain_pivot (B : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M)
    {u_prev v_X : α}
    (hu_out : u_prev ∉ B.verts) (hv_out : v_X ∉ B.verts) (hmv_out : μ₁.val v_X ∉ B.verts)
    (huv_ne : u_prev ≠ v_X) (humv_ne : u_prev ≠ μ₁.val v_X)
    (hw0 : M.val (B.w ⟨0, by have := B.hL; omega⟩) = B.w ⟨0, by have := B.hL; omega⟩)
    (hm0 : M.val (B.m ⟨0, by have := B.hL; omega⟩) = u_prev)
    (hmu1 : ∀ j : Fin B.L, 1 ≤ j.val → M.val (B.m j) = B.w j)
    (hadj_in : G.Adj u_prev (B.m ⟨0, by have := B.hL; omega⟩))
    (hm0_lt_in : p.rank (B.m ⟨0, by have := B.hL; omega⟩) (B.w ⟨B.L - 1, by have := B.hL; omega⟩) <
      p.rank (B.m ⟨0, by have := B.hL; omega⟩) u_prev)
    (hm0_in_lt_mu1 : p.rank (B.m ⟨0, by have := B.hL; omega⟩) u_prev <
      p.rank (B.m ⟨0, by have := B.hL; omega⟩) (B.w ⟨0, by have := B.hL; omega⟩))
    (hadj_out : G.Adj (B.w ⟨B.L - 1, by have := B.hL; omega⟩) v_X)
    (hv_ne : μ₁.val v_X ≠ v_X) (hMv : M.val v_X = μ₁.val v_X)
    (hwl_lt_out : p.rank (B.w ⟨B.L - 1, by have := B.hL; omega⟩) (B.m ⟨B.L - 1, by have := B.hL; omega⟩) <
      p.rank (B.w ⟨B.L - 1, by have := B.hL; omega⟩) v_X)
    (hwl_out_lt_mu : p.rank (B.w ⟨B.L - 1, by have := B.hL; omega⟩) v_X <
      p.rank (B.w ⟨B.L - 1, by have := B.hL; omega⟩) (B.m ⟨0, by have := B.hL; omega⟩))
    (hv_lt_out : p.rank v_X (B.w ⟨B.L - 1, by have := B.hL; omega⟩) < p.rank v_X (μ₁.val v_X)) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 (3 * B.L + 2) M M' ∧ IsAcceptable G M' ∧
      (∀ z ∈ B.verts, M'.val z = μ.val z) ∧
      M'.val u_prev = u_prev ∧ M'.val v_X = v_X ∧ M'.val (μ₁.val v_X) = μ₁.val v_X ∧
      (∀ z, z ∉ B.verts → z ≠ u_prev → z ≠ v_X → z ≠ μ₁.val v_X → M'.val z = M.val z) := by
  have hL := B.hL
  let j0 : Fin B.L := ⟨0, by omega⟩
  let jlast : Fin B.L := ⟨B.L - 1, by omega⟩
  have hnext_last : B.next jlast = j0 := by ext; simp [CycleData.next, jlast, j0]; omega
  -- Step 1: cycle_unravel_full B (L moves) → B in μ, u_prev single
  obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_B, hM₁_old_u, hM₁_fr⟩ :=
    cycle_unravel_full B hstab₁ hstab hM hw0 hmu1 (by rw [hm0]; exact hm0_lt_in) (Or.inr (hm0 ▸ hu_out))
  have hM₁_u : M₁.val u_prev = u_prev := by
    rw [← hm0]; exact hM₁_old_u (by rw [hm0]; exact fun h => hu_out (h ▸ B.m_mem_verts j0))
  have hM₁_v : M₁.val v_X = μ₁.val v_X := by
    rw [hM₁_fr v_X hv_out (by rw [hm0]; exact huv_ne.symm), hMv]
  have hM₁_wl : M₁.val (B.w jlast) = B.m j0 := by
    rw [hM₁_B _ (B.w_mem_verts jlast), B.mu_w, hnext_last]
  -- Step 2: bridge (B.w jlast, v_X) (1 move) → m 0 single, μ₁ v_X single
  obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_wl, hM₂_v, hM₂_old_wl, hM₂_old_v, hM₂_fr⟩ :=
    step_frame p hM₁_acc hadj_out
      (by rw [hM₁_wl]; exact fun h => hv_out (h ▸ B.m_mem_verts j0))
      (by rw [hM₁_wl]; exact hwl_out_lt_mu)
      (by rw [hM₁_v]; exact hv_lt_out)
  have hM₂_m0 : M₂.val (B.m j0) = B.m j0 := by
    rw [← hM₁_wl]; exact hM₂_old_wl (by rw [hM₁_wl]; exact B.m_ne_w hstab₁ hstab j0 jlast)
  have hM₂_mv : M₂.val (μ₁.val v_X) = μ₁.val v_X := by
    rw [← hM₁_v]; exact hM₂_old_v (by rw [hM₁_v]; exact hv_ne)
  have hM₂_u : M₂.val u_prev = u_prev := by
    rw [hM₂_fr u_prev (fun h => hu_out (h ▸ B.w_mem_verts jlast)) huv_ne
      (by rw [hM₁_wl]; exact fun h => hu_out (h ▸ B.m_mem_verts j0))
      (by rw [hM₁_v]; exact humv_ne), hM₁_u]
  have hM₂_mu_pre : ∀ j : Fin B.L, j.val < B.L - 1 → M₂.val (B.w j) = B.m (B.next j) := by
    intro j hj
    rw [hM₂_fr (B.w j) (fun h => by have := congrArg Fin.val (B.hw_inj h); dsimp [jlast] at this; omega)
      (fun h => hv_out (h ▸ B.w_mem_verts j))
      (by rw [hM₁_wl]; exact (B.m_ne_w hstab₁ hstab j0 j).symm)
      (by rw [hM₁_v]; exact fun h => hmv_out (h ▸ B.w_mem_verts j)),
      hM₁_B _ (B.w_mem_verts j), B.mu_w]
  -- Step 3: cycle_restore_prefix B (L - 1 moves) → pairs 0..L-2 in μ₁, m (L-1) single
  obtain ⟨M₃, hkr₃, hM₃_acc, hM₃_ml, hM₃_pre, hM₃_fr⟩ :=
    cycle_restore_prefix B hstab₁ hstab hM₂_acc (k := B.L - 1) (by omega) hM₂_m0 hM₂_mu_pre
  have hM₃_out : ∀ z, z ∉ B.verts → M₃.val z = M₂.val z := fun z hz =>
    hM₃_fr z (fun j _ h => hz (h ▸ B.m_mem_verts j)) (fun j _ h => hz (h ▸ B.w_mem_verts j))
  have hM₃_u : M₃.val u_prev = u_prev := by rw [hM₃_out u_prev hu_out, hM₂_u]
  have hM₃_wl : M₃.val (B.w jlast) = v_X := by
    rw [hM₃_fr (B.w jlast) (fun j _ => (B.m_ne_w hstab₁ hstab j jlast).symm)
      (fun j hj h => by have := congrArg Fin.val (B.hw_inj h); dsimp [jlast] at this; omega), hM₂_wl]
  have hM₃_m0 : M₃.val (B.m j0) = B.w j0 := (hM₃_pre j0 (by dsimp [j0]; omega)).1
  -- Step 4: re-bridge (u_prev, B.m 0) (1 move) → w 0 single, (u_prev, m 0) matched
  obtain ⟨M₄, hkr₄, hM₄_acc, hM₄_u, hM₄_m0, _, hM₄_old_m0, hM₄_fr⟩ :=
    step_frame p hM₃_acc hadj_in
      (by rw [hM₃_u]; exact fun h => hu_out (h ▸ B.m_mem_verts j0))
      (by rw [hM₃_u]; exact p.rank_lt_self hadj_in)
      (by rw [hM₃_m0]; exact hm0_in_lt_mu1)
  have hM₄_w0 : M₄.val (B.w j0) = B.w j0 := by
    rw [← hM₃_m0]; exact hM₄_old_m0 (by rw [hM₃_m0]; exact (B.m_ne_w hstab₁ hstab j0 j0).symm)
  have hM₄_ml : M₄.val (B.m jlast) = B.m jlast := by
    rw [hM₄_fr (B.m jlast) (fun h => hu_out (h ▸ B.m_mem_verts jlast))
      (fun h => by have := congrArg Fin.val (B.hm_inj h); dsimp [j0, jlast] at this; omega)
      (by rw [hM₃_u]; exact fun h => hu_out (h ▸ B.m_mem_verts jlast))
      (by rw [hM₃_m0]; exact B.m_ne_w hstab₁ hstab jlast j0), hM₃_ml]
  have hM₄_wl : M₄.val (B.w jlast) = v_X := by
    rw [hM₄_fr (B.w jlast) (fun h => hu_out (h ▸ B.w_mem_verts jlast))
      (B.m_ne_w hstab₁ hstab j0 jlast).symm
      (by rw [hM₃_u]; exact fun h => hu_out (h ▸ B.w_mem_verts jlast))
      (by rw [hM₃_m0]; exact fun h => by have := congrArg Fin.val (B.hw_inj h); dsimp [j0, jlast] at this; omega), hM₃_wl]
  -- Step 5: restore last pair (B.m (L-1), B.w (L-1)) (1 move) → pair L-1 in μ₁, v_X single
  have hadj_l : G.Adj (B.m jlast) (B.w jlast) := by
    rw [← B.mu1_m jlast]; exact (hstab₁.1 (B.m jlast)).resolve_left (matched_of_wSet p hstab₁ hstab (B.hm_W jlast)).1
  obtain ⟨M₅, hkr₅, hM₅_acc, hM₅_ml, hM₅_wl, _, hM₅_old_wl, hM₅_fr⟩ :=
    step_frame p hM₄_acc hadj_l
      (by rw [hM₄_ml]; exact B.m_ne_w hstab₁ hstab jlast jlast)
      (by rw [hM₄_ml]; exact p.rank_lt_self hadj_l)
      (by rw [hM₄_wl]; exact hwl_lt_out)
  have hM₅_v : M₅.val v_X = v_X := by
    rw [← hM₄_wl]; exact hM₅_old_wl (by rw [hM₄_wl]; exact fun h => hv_out (h ▸ B.w_mem_verts jlast))
  have hM₅_m0 : M₅.val (B.m j0) = u_prev := by
    rw [hM₅_fr (B.m j0) (fun h => by have := congrArg Fin.val (B.hm_inj h); dsimp [j0, jlast] at this; omega)
      (B.m_ne_w hstab₁ hstab j0 jlast)
      (by rw [hM₄_ml]; exact fun h => by have := congrArg Fin.val (B.hm_inj h); dsimp [j0, jlast] at this; omega)
      (by rw [hM₄_wl]; exact fun h => hv_out (h ▸ B.m_mem_verts j0)), hM₄_m0]
  have hM₅_w0 : M₅.val (B.w j0) = B.w j0 := by
    rw [hM₅_fr (B.w j0) (B.m_ne_w hstab₁ hstab jlast j0).symm
      (fun h => by have := congrArg Fin.val (B.hw_inj h); dsimp [j0, jlast] at this; omega)
      (by rw [hM₄_ml]; exact (B.m_ne_w hstab₁ hstab jlast j0).symm)
      (by rw [hM₄_wl]; exact fun h => hv_out (h ▸ B.w_mem_verts j0)), hM₄_w0]
  have hM₅_mu1 : ∀ j : Fin B.L, 1 ≤ j.val → M₅.val (B.m j) = B.w j := by
    intro j hj
    by_cases hjl : j.val = B.L - 1
    · rw [show j = jlast from Fin.ext hjl]; exact hM₅_ml
    · have hne_l : B.m j ≠ B.m jlast := fun h => hjl (congrArg Fin.val (B.hm_inj h))
      have hne_0 : B.m j ≠ B.m j0 := fun h => by have := congrArg Fin.val (B.hm_inj h); dsimp [j0] at this; omega
      rw [hM₅_fr (B.m j) hne_l (B.m_ne_w hstab₁ hstab j jlast)
        (by rw [hM₄_ml]; exact hne_l) (by rw [hM₄_wl]; exact fun h => hv_out (h ▸ B.m_mem_verts j)),
        hM₄_fr (B.m j) (fun h => hu_out (h ▸ B.m_mem_verts j)) hne_0
          (by rw [hM₃_u]; exact fun h => hu_out (h ▸ B.m_mem_verts j))
          (by rw [hM₃_m0]; exact B.m_ne_w hstab₁ hstab j j0),
        (hM₃_pre j (by have := j.isLt; omega)).1]
  -- Step 6: cycle_unravel_full B (L moves) → B in μ, u_prev single
  obtain ⟨M₆, hkr₆, hM₆_acc, hM₆_B, hM₆_old_u, hM₆_fr⟩ :=
    cycle_unravel_full B hstab₁ hstab hM₅_acc hM₅_w0 hM₅_mu1 (by rw [hM₅_m0]; exact hm0_lt_in) (Or.inr (hM₅_m0 ▸ hu_out))
  have hkr : KReachableIn G p.rank 1 (3 * B.L + 2) M M₆ := by
    have h1 : B.L + 1 + (B.L - 1) + 1 + 1 + B.L = 3 * B.L + 2 := by omega
    exact h1 ▸ kReachableIn_trans (kReachableIn_trans (kReachableIn_trans
      (kReachableIn_trans (kReachableIn_trans hkr₁ hkr₂) hkr₃) hkr₄) hkr₅) hkr₆
  have hM₆_mv : M₆.val (μ₁.val v_X) = μ₁.val v_X := by
    rw [hM₆_fr (μ₁.val v_X) hmv_out (by rw [hM₅_m0]; exact humv_ne.symm),
      hM₅_fr (μ₁.val v_X) (fun h => hmv_out (h ▸ B.m_mem_verts jlast)) (fun h => hmv_out (h ▸ B.w_mem_verts jlast))
        (by rw [hM₄_ml]; exact fun h => hmv_out (h ▸ B.m_mem_verts jlast)) (by rw [hM₄_wl]; exact hv_ne),
      hM₄_fr (μ₁.val v_X) humv_ne.symm (fun h => hmv_out (h ▸ B.m_mem_verts j0))
        (by rw [hM₃_u]; exact humv_ne.symm) (by rw [hM₃_m0]; exact fun h => hmv_out (h ▸ B.w_mem_verts j0)),
      hM₃_out _ hmv_out, hM₂_mv]
  refine ⟨M₆, hkr, hM₆_acc, hM₆_B, ?_, ?_, hM₆_mv, ?_⟩
  · rw [← hM₅_m0]; exact hM₆_old_u (by rw [hM₅_m0]; exact fun h => hu_out (h ▸ B.m_mem_verts j0))
  · rw [hM₆_fr v_X hv_out (by rw [hM₅_m0]; exact huv_ne.symm), hM₅_v]
  · intro z hzB hzu hzv hzmv
    rw [hM₆_fr z hzB (by rw [hM₅_m0]; exact hzu),
      hM₅_fr z (fun h => hzB (h ▸ B.m_mem_verts jlast)) (fun h => hzB (h ▸ B.w_mem_verts jlast))
        (by rw [hM₄_ml]; exact fun h => hzB (h ▸ B.m_mem_verts jlast)) (by rw [hM₄_wl]; exact hzv),
      hM₄_fr z hzu (fun h => hzB (h ▸ B.m_mem_verts j0))
        (by rw [hM₃_u]; exact hzu) (by rw [hM₃_m0]; exact fun h => hzB (h ▸ B.w_mem_verts j0)),
      hM₃_out z hzB,
      hM₂_fr z (fun h => hzB (h ▸ B.w_mem_verts jlast)) hzv
        (by rw [hM₁_wl]; exact fun h => hzB (h ▸ B.m_mem_verts j0)) (by rw [hM₁_v]; exact hzmv),
      hM₁_fr z hzB (by rw [hm0]; exact hzu)]

/-- Leaf cycle unraveling with arbitrary initial holes (`w 0` single, every pair `j ≥ 1` either
in `μ₁` or both single, and `m 0` single): finishes all of `C.verts` in `μ` in `C.L` moves
without touching any vertex outside `C.verts`. -/
theorem cycle_unravel_leaf_multi (C : CycleData p μ₁ μ)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {M : Matching α} (hM : IsAcceptable G M)
    (hm0 : M.val (C.m ⟨0, by have := C.hL; omega⟩) = C.m ⟨0, by have := C.hL; omega⟩)
    (hw0 : M.val (C.w ⟨0, by have := C.hL; omega⟩) = C.w ⟨0, by have := C.hL; omega⟩)
    (hsub : ∀ j : Fin C.L, 1 ≤ j.val →
      M.val (C.m j) = C.w j ∨ (M.val (C.m j) = C.m j ∧ M.val (C.w j) = C.w j)) :
    ∃ M' : Matching α, KReachableIn G p.rank 1 C.L M M' ∧ IsAcceptable G M' ∧
      (∀ x ∈ C.verts, M'.val x = μ.val x) ∧
      (∀ x, x ∉ C.verts → M'.val x = M.val x) := by
  have hL := C.hL
  let j0 : Fin C.L := ⟨0, by omega⟩
  let jlast : Fin C.L := ⟨C.L - 1, by omega⟩
  have hsweep : ∀ (k : ℕ) (hk : k < C.L),
      ∃ Mk : Matching α, KReachableIn G p.rank 1 k M Mk ∧ IsAcceptable G Mk ∧
        Mk.val (C.w ⟨k, hk⟩) = C.w ⟨k, hk⟩ ∧
        (∀ j : Fin C.L, 1 ≤ j.val → j.val ≤ k →
          Mk.val (C.m j) = C.w (C.prev j) ∧ Mk.val (C.w (C.prev j)) = C.m j) ∧
        (∀ x, (∀ j : Fin C.L, j.val < k → x ≠ C.w j) →
              (∀ j : Fin C.L, 1 ≤ j.val → j.val ≤ k → x ≠ C.m j ∧ x ≠ C.w j) →
              Mk.val x = M.val x) := by
    intro k; induction k with
    | zero => intro _; exact ⟨M, kReachableIn_refl hM, hM, hw0, fun _ h1 h2 => by omega, fun _ _ _ => rfl⟩
    | succ m ih =>
      intro hk
      have hm : m < C.L := by omega
      obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_wm, hM₁_done, hM₁_fr⟩ := ih hm
      let jm : Fin C.L := ⟨m, hm⟩
      let j1 : Fin C.L := ⟨m + 1, hk⟩
      have hprev_j1 : C.prev j1 = jm := by ext; simp [CycleData.prev, j1, jm]
      have hmu_j1 : μ.val (C.m j1) = C.w jm := by rw [C.mu_m, hprev_j1]
      have hadj : G.Adj (C.m j1) (C.w jm) := by
        rw [← hmu_j1]; exact (hstab.1 (C.m j1)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W j1)).2
      have hM₁_m_eq : M₁.val (C.m j1) = M.val (C.m j1) :=
        hM₁_fr (C.m j1) (fun j _ => C.m_ne_w hstab₁ hstab j1 j)
          (fun j _ hj => ⟨fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j1] at this; omega,
            C.m_ne_w hstab₁ hstab j1 j⟩)
      have hM₁_w_eq : M₁.val (C.w j1) = M.val (C.w j1) :=
        hM₁_fr (C.w j1) (fun j hj h => by have := congrArg Fin.val (C.hw_inj h); dsimp [j1] at this; omega)
          (fun j _ hj => ⟨(C.m_ne_w hstab₁ hstab j j1).symm,
            fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [j1] at this; omega⟩)
      have hsub1 := hsub j1 (by dsimp [j1]; omega)
      have hM₁_ne : M₁.val (C.m j1) ≠ C.w jm := by
        rw [hM₁_m_eq]; rcases hsub1 with h | ⟨h, _⟩
        · rw [h]; intro heq; have := congrArg Fin.val (C.hw_inj heq); dsimp [j1, jm] at this; omega
        · rw [h]; exact C.m_ne_w hstab₁ hstab j1 jm
      have hm_lt : p.rank (C.m j1) (C.w jm) < p.rank (C.m j1) (M₁.val (C.m j1)) := by
        rw [hM₁_m_eq]; rcases hsub1 with h | ⟨h, _⟩
        · rw [h, ← hmu_j1, ← C.mu1_m j1]; exact C.hm_W j1
        · rw [h]; exact p.rank_lt_self hadj
      obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_m, hM₂_w, hM₂_old, _, hM₂_fr⟩ :=
        step_frame p hM₁_acc hadj hM₁_ne hm_lt (by rw [hM₁_wm]; exact p.rank_lt_self hadj.symm)
      have hM₂_w1 : M₂.val (C.w j1) = C.w j1 := by
        rcases hsub1 with h | ⟨hm_s, hw_s⟩
        · have hEq : M₁.val (C.m j1) = C.w j1 := hM₁_m_eq.trans h
          rw [← hEq]; exact hM₂_old (by rw [hEq]; exact (C.m_ne_w hstab₁ hstab j1 j1).symm)
        · rw [hM₂_fr (C.w j1) (C.m_ne_w hstab₁ hstab j1 j1).symm
            (fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [j1, jm] at this; omega)
            (by rw [hM₁_m_eq, hm_s]; exact (C.m_ne_w hstab₁ hstab j1 j1).symm)
            (by rw [hM₁_wm]; exact fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [j1, jm] at this; omega),
            hM₁_w_eq, hw_s]
      have hne_old : ∀ x, x ≠ C.m j1 → x ≠ C.w j1 → x ≠ M₁.val (C.m j1) := by
        intro x hxm hxw; rw [hM₁_m_eq]; rcases hsub1 with h | ⟨h, _⟩
        · rw [h]; exact hxw
        · rw [h]; exact hxm
      refine ⟨M₂, kReachableIn_trans hkr₁ hkr₂, hM₂_acc, hM₂_w1, fun j h1 h2 => ?_, fun x hx1 hx2 => ?_⟩
      · by_cases hjm : j.val = m + 1
        · rw [show j = j1 from Fin.ext hjm, hprev_j1]; exact ⟨hM₂_m, hM₂_w⟩
        · have hle : j.val ≤ m := by omega
          obtain ⟨hm_j, hw_j⟩ := hM₁_done j h1 hle
          have hprev_lt : (C.prev j).val < m := by dsimp only [CycleData.prev]; split_ifs <;> omega
          have hne_mj : C.m j ≠ C.m j1 := fun h => hjm (congrArg Fin.val (C.hm_inj h))
          have hne_wp : C.w (C.prev j) ≠ C.w j1 := fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [j1] at this; omega
          rw [hM₂_fr (C.m j) hne_mj (C.m_ne_w hstab₁ hstab j jm) (hne_old _ hne_mj (C.m_ne_w hstab₁ hstab j j1))
            (by rw [hM₁_wm]; exact C.m_ne_w hstab₁ hstab j jm),
            hM₂_fr (C.w (C.prev j)) (C.m_ne_w hstab₁ hstab j1 (C.prev j)).symm
              (fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jm] at this; omega)
              (hne_old _ (C.m_ne_w hstab₁ hstab j1 (C.prev j)).symm hne_wp)
              (by rw [hM₁_wm]; exact fun h => by have := congrArg Fin.val (C.hw_inj h); dsimp [jm] at this; omega)]
          exact ⟨hm_j, hw_j⟩
      · have hx_m : x ≠ C.m j1 := (hx2 j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)).1
        have hx_w1 : x ≠ C.w j1 := (hx2 j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)).2
        have hx_wm : x ≠ C.w jm := hx1 jm (by dsimp [jm]; omega)
        rw [hM₂_fr x hx_m hx_wm (hne_old x hx_m hx_w1) (by rw [hM₁_wm]; exact hx_wm),
          hM₁_fr x (fun j hj => hx1 j (by omega)) (fun j h1 h2 => hx2 j h1 (by omega))]
  obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_wl, hM₁_done, hM₁_fr⟩ := hsweep (C.L - 1) (by omega)
  have hM₁_m0 : M₁.val (C.m j0) = C.m j0 := by
    rw [hM₁_fr (C.m j0) (fun j _ => C.m_ne_w hstab₁ hstab j0 j)
      (fun j h1 _ => ⟨fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0] at this; omega,
        C.m_ne_w hstab₁ hstab j0 j⟩), hm0]
  have hprev0 : C.prev j0 = jlast := by ext; simp [CycleData.prev, j0, jlast]
  have hmu_m0 : μ.val (C.m j0) = C.w jlast := by rw [C.mu_m, hprev0]
  have hadj0 : G.Adj (C.m j0) (C.w jlast) := by
    rw [← hmu_m0]; exact (hstab.1 (C.m j0)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W j0)).2
  obtain ⟨M₂, hkr₂, hM₂_acc, hM₂_m0, hM₂_wl, _, _, hM₂_fr⟩ :=
    step_frame p hM₁_acc hadj0 (by rw [hM₁_m0]; exact C.m_ne_w hstab₁ hstab j0 jlast)
      (by rw [hM₁_m0]; exact p.rank_lt_self hadj0) (by rw [hM₁_wl]; exact p.rank_lt_self hadj0.symm)
  have hkr : KReachableIn G p.rank 1 C.L M M₂ := by
    have h1 : C.L - 1 + 1 = C.L := by omega
    exact h1 ▸ kReachableIn_trans hkr₁ hkr₂
  refine ⟨M₂, hkr, hM₂_acc, ?_, ?_⟩
  · intro x hx
    rcases (C.mem_verts_iff x).mp hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · by_cases hj0 : j.val = 0
      · rw [show j = j0 from Fin.ext hj0, hM₂_m0, hmu_m0]
      · have hne0 : C.m j ≠ C.m j0 := fun h => hj0 (congrArg Fin.val (C.hm_inj h))
        rw [hM₂_fr _ hne0 (C.m_ne_w hstab₁ hstab j jlast) (by rw [hM₁_m0]; exact hne0)
          (by rw [hM₁_wl]; exact C.m_ne_w hstab₁ hstab j jlast),
          (hM₁_done j (by omega) (by have := j.isLt; omega)).1, C.mu_m]
    · by_cases hjl : j.val = C.L - 1
      · have hnext_last : C.next jlast = j0 := by ext; simp [CycleData.next, jlast, j0]; omega
        rw [show j = jlast from Fin.ext hjl, hM₂_wl, C.mu_w, hnext_last]
      · have hne_l : C.w j ≠ C.w jlast := fun h => hjl (congrArg Fin.val (C.hw_inj h))
        rw [hM₂_fr _ (C.m_ne_w hstab₁ hstab j0 j).symm hne_l (by rw [hM₁_m0]; exact (C.m_ne_w hstab₁ hstab j0 j).symm)
          (by rw [hM₁_wl]; exact hne_l)]
        have h1 : 1 ≤ (C.next j).val := by dsimp [CycleData.next]; have := j.isLt; split_ifs <;> omega
        have h2 : (C.next j).val ≤ C.L - 1 := by have := (C.next j).isLt; omega
        have hd := (hM₁_done (C.next j) h1 h2).2
        rw [C.prev_next j] at hd; rw [hd, C.mu_w]
  · intro x hx
    rw [hM₂_fr x (fun h => hx (h ▸ C.m_mem_verts j0)) (fun h => hx (h ▸ C.w_mem_verts jlast))
      (by rw [hM₁_m0]; exact fun h => hx (h ▸ C.m_mem_verts j0))
      (by rw [hM₁_wl]; exact fun h => hx (h ▸ C.w_mem_verts jlast)),
      hM₁_fr x (fun j _ h => hx (h ▸ C.w_mem_verts j))
        (fun j _ _ => ⟨fun h => hx (h ▸ C.m_mem_verts j), fun h => hx (h ▸ C.w_mem_verts j)⟩)]

end CyclePrimitives

end Roommates.Convergence.TargetUpper
