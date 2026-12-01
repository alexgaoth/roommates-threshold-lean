import RoommatesGraph.EvenMultipartite
import RoommatesGraph.HighDegBipartite
import RoommatesGraph.Mono
import RoommatesGraph.Upper

/-!
# Exact stability threshold of `K_{3,3,3}` and complete tripartite sharpness (Theorem 30)

Proves `K(K_{3,3,3}) = 4` in pure Lean via an explicit `3`-fold cyclically symmetric preference
profile on `completeTripartite 3` (`Fin 3 × Fin 3`) and a short structural domino refutation
(three cases after modding out by the cyclic shift automorphism; zero brute-force matching
enumeration, zero `native_decide`).

This formalizes the exact sharpness contrast referenced in `EvenMultipartite.lean` (Theorem 14:
`K(K_{2m,2m,2m}) = 2m` for all even `2m ≥ 2`, versus odd `t = 3` where `K(K_{3,3,3}) = 4`) and in
`HighDegBipartite.lean` (Theorem 27: `K(K_{2,3,4}) ≤ 3` and `K(K_{1,3,5}) ≤ 3`, sharp against
`K(K_{3,3,3}) = 4`).

Combining `4 ≤ K(K_{3,3,3})` with subgraph monotonicity (`GraphBound.of_injective`) and Theorem 27
(`graphThreshold_completeTripartite_le_of_sum_le`) yields exact thresholds for an entire family of
complete tripartite graphs:

* `Roommates.graphThreshold_completeTripartite_three`:
  `graphThreshold (completeTripartite 3) = 4`.
* `Roommates.graphThreshold_completeMultipartite_three`:
  `graphThreshold (completeMultipartite (fun _ : Fin 3 ↦ 3)) = 4`.
* `Roommates.four_le_graphThreshold_completeTripartite_of_ge_three`:
  for all `a ≥ 3, b ≥ 3, c ≥ 3`, `4 ≤ K(K_{a,b,c})`.
* `Roommates.graphThreshold_completeTripartite_eq_four`:
  for all `a ≥ 3, b ≥ 3, c ≥ 3` with `a + c ≤ 8` and `a + b < 8`
  (covering `K_{3,3,4}`, `K_{3,3,5}`, `K_{3,4,4}`, `K_{3,4,5}`), `K(K_{a,b,c}) = 4`.
-/

namespace Roommates

namespace OddTripartiteThree

/-- Vertex aliases for `completeTripartite 3` (`Fin 3 × Fin 3`):
`pV s = (s, 0)` is the party vertex in part `s`, `xV s = (s + 1, 1)` is its `x`-pad in part
`s + 1`, and `yV s = (s + 2, 2)` is the mate of `xV s` in part `s + 2`. -/
def pV (s : Fin 3) : Fin 3 × Fin 3 := (s, 0)
def xV (s : Fin 3) : Fin 3 × Fin 3 := (s + 1, 1)
def yV (s : Fin 3) : Fin 3 × Fin 3 := (s + 2, 2)

/-- `3`-fold cyclic shift automorphism of `completeTripartite 3`. -/
def shift : (Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3) where
  toFun v := (v.1 + 1, v.2)
  invFun v := (v.1 + 2, v.2)
  left_inv := by decide
  right_inv := by decide

/-- Explicit `3`-fold shift-invariant ranking on `completeTripartite 3`:
* `p s`: `[p (s+1), x s, x (s+1), p (s+2), y (s+2), y s]`
* `x s`: `[y s, y (s+1), x (s+2), p s, x (s+1), p (s+2)]`
* `y s`: `[x s, y (s+1), p s, x (s+2), y (s+2), p (s+1)]` -/
def k333Rank (u v : Fin 3 × Fin 3) : ℕ :=
  let δ : Fin 3 := v.1 - u.1
  if δ = 0 then
    if u.2 = v.2 then 7 else 0
  else
    match u.2.val, δ.val, v.2.val with
    | 0, 1, 0 => 1
    | 0, 1, 1 => 2
    | 0, 2, 1 => 3
    | 0, 2, 0 => 4
    | 0, 1, 2 => 5
    | 0, 2, 2 => 6
    | 1, 1, 2 => 1
    | 1, 2, 2 => 2
    | 1, 2, 1 => 3
    | 1, 2, 0 => 4
    | 1, 1, 1 => 5
    | 1, 1, 0 => 6
    | 2, 2, 1 => 1
    | 2, 1, 2 => 2
    | 2, 1, 0 => 3
    | 2, 1, 1 => 4
    | 2, 2, 2 => 5
    | 2, 2, 0 => 6
    | _, _, _ => 0

private theorem k333_deg (u : Fin 3 × Fin 3) : (completeTripartite 3).degree u = 6 := by
  simpa using completeTripartite_degree 3 u

/-- The explicit `3`-fold symmetric preference profile on `completeTripartite 3`. -/
def k333Profile : GraphProfile (completeTripartite 3) where
  rank := k333Rank
  rank_pos := by decide
  rank_le := by
    intro i j hij
    rw [k333_deg]
    revert i j hij
    decide
  rank_inj := by decide
  rank_self := by
    intro i
    rw [k333_deg]
    revert i
    decide

private theorem k333Rank_shift (u v : Fin 3 × Fin 3) :
    k333Rank (shift u) (shift v) = k333Rank u v := by
  revert u v; decide

/-- Conjugating a matching by `shift` preserves `3`-stability of `k333Profile`. -/
private def conjShift (μ : Matching (Fin 3 × Fin 3)) : Matching (Fin 3 × Fin 3) :=
  ⟨shift.symm.trans (μ.val.trans shift), fun v ↦ by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [μ.2, Equiv.apply_symm_apply]⟩

private theorem conjShift_isKStable {μ : Matching (Fin 3 × Fin 3)}
    (hμ : IsKStable (completeTripartite 3) k333Profile.rank 3 μ) :
    IsKStable (completeTripartite 3) k333Profile.rank 3 (conjShift μ) := by
  constructor
  · intro u
    rcases hμ.1 (shift.symm u) with hfix | hadj
    · left
      show shift (μ.val (shift.symm u)) = u
      rw [hfix, Equiv.apply_symm_apply]
    · right
      show u.1 ≠ (shift (μ.val (shift.symm u))).1
      have hshift_adj : ∀ a b : Fin 3 × Fin 3, a.1 ≠ b.1 → (shift a).1 ≠ (shift b).1 := by decide
      have := hshift_adj (shift.symm u) (μ.val (shift.symm u)) hadj
      simpa [Equiv.apply_symm_apply] using this
  · intro u v ⟨hadj, hne, h1, h2⟩
    have hshift_adj_inv : ∀ a b : Fin 3 × Fin 3, a.1 ≠ b.1 →
        (shift.symm a).1 ≠ (shift.symm b).1 := by decide
    have hne' : μ.val (shift.symm u) ≠ shift.symm v := by
      intro h
      apply hne
      show shift (μ.val (shift.symm u)) = v
      rw [h, Equiv.apply_symm_apply]
    have hu : k333Profile.rank (shift.symm u) (shift.symm v) = k333Profile.rank u v := by
      simpa [k333Profile, Equiv.apply_symm_apply] using
        (k333Rank_shift (shift.symm u) (shift.symm v)).symm
    have hum : k333Profile.rank (shift.symm u) (μ.val (shift.symm u)) =
        k333Profile.rank u ((conjShift μ).val u) := by
      simpa [k333Profile, conjShift, Equiv.apply_symm_apply] using
        (k333Rank_shift (shift.symm u) (μ.val (shift.symm u))).symm
    have hv : k333Profile.rank (shift.symm v) (shift.symm u) = k333Profile.rank v u := by
      simpa [k333Profile, Equiv.apply_symm_apply] using
        (k333Rank_shift (shift.symm v) (shift.symm u)).symm
    have hvm : k333Profile.rank (shift.symm v) (μ.val (shift.symm v)) =
        k333Profile.rank v ((conjShift μ).val v) := by
      simpa [k333Profile, conjShift, Equiv.apply_symm_apply] using
        (k333Rank_shift (shift.symm v) (μ.val (shift.symm v))).symm
    refine hμ.2 (shift.symm u) (shift.symm v) ⟨hshift_adj_inv u v hadj, hne', ?_, ?_⟩
    · rw [hu, hum]; exact h1
    · rw [hv, hvm]; exact h2

/-- Helper: every acceptable matching of `completeTripartite 3` (odd order `9`) has a fixed point. -/
private theorem exists_fixed_point (μ : Matching (Fin 3 × Fin 3)) :
    ∃ u : Fin 3 × Fin 3, μ.val u = u := by
  by_contra h
  push_neg at h
  have heven : 2 ∣ (Finset.univ.filter fun u : Fin 3 × Fin 3 ↦ μ.val u ≠ u).card := by
    have hcard_moved : ∀ S : Finset (Fin 3 × Fin 3),
        (∀ x ∈ S, μ.val x ∈ S) → (∀ x ∈ S, μ.val x ≠ x) → 2 ∣ S.card := by
      intro S
      induction S using Finset.strongInduction with
      | H S ih =>
        intro hcl hne
        by_cases hemp : S = ∅
        · subst hemp; exact ⟨0, rfl⟩
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hma : μ.val a ∈ S := hcl a ha
          have hane : μ.val a ≠ a := hne a ha
          let S' := (S.erase a).erase (μ.val a)
          have hsub : S' ⊂ S := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
            · intro heq
              have : a ∈ S' := heq ▸ ha
              exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
          have hcl' : ∀ x ∈ S', μ.val x ∈ S' := by
            intro x hx
            have hx1 : x ≠ μ.val a := (Finset.mem_erase.mp hx).1
            have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hcl x hxS⟩⟩
            · intro heq; exact hx2 (by have := congrArg μ.val heq; rw [μ.2 x, μ.2 a] at this; exact this)
            · intro heq; exact hx1 (by have := congrArg μ.val heq; rw [μ.2 x] at this; exact this)
          have h2' := ih S' hsub hcl' (fun x hx ↦
            hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          have hma_in : μ.val a ∈ S.erase a := Finset.mem_erase.mpr ⟨hane, hma⟩
          have hcard' : S'.card + 2 = S.card := by
            have h1 := Finset.card_erase_add_one hma_in
            have h2 := Finset.card_erase_add_one ha
            dsimp only [S'] at *
            omega
          obtain ⟨q, hq⟩ := h2'
          exact ⟨q + 1, by omega⟩
    exact hcard_moved _ (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦
      (Finset.mem_filter.mp hx).2 (by rw [μ.2 x] at heq; exact heq.symm)⟩)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
  have hall : (Finset.univ.filter fun u : Fin 3 × Fin 3 ↦ μ.val u ≠ u) = Finset.univ := by
    ext u; simp [h u]
  rw [hall] at heven
  have h9 : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
  rw [h9] at heven
  obtain ⟨q, hq⟩ := heven
  omega

/-- Generic rank-elimination helper: if `u` and `v` are adjacent and `u` already `3`-prefers `v`
to `μ u`, then `k333Rank v (μ v) < k333Rank v u + 3`. -/
private theorem rank_lt_of_stable {μ : Matching (Fin 3 × Fin 3)}
    (hμ : IsKStable (completeTripartite 3) k333Profile.rank 3 μ)
    {u v : Fin 3 × Fin 3} (hadj : (completeTripartite 3).Adj u v)
    (hu : k333Rank u v + 3 ≤ k333Rank u (μ.val u)) :
    k333Rank v (μ.val v) < k333Rank v u + 3 := by
  by_contra h
  push_neg at h
  have hne : μ.val u ≠ v := by
    intro heq
    rw [heq] at hu
    omega
  exact hμ.2 u v ⟨hadj, hne, hu, h⟩

/-- Top-3 characterizations for the vertices used in the domino refutation. -/
private theorem p2_top3 (w : Fin 3 × Fin 3)
    (hacc : w = pV 2 ∨ (completeTripartite 3).Adj (pV 2) w)
    (hr : k333Rank (pV 2) w < 4) : w = pV 0 ∨ w = xV 2 ∨ w = xV 0 := by
  revert w hacc hr; decide

private theorem x0_top3 (w : Fin 3 × Fin 3)
    (hacc : w = xV 0 ∨ (completeTripartite 3).Adj (xV 0) w)
    (hr : k333Rank (xV 0) w < 4) : w = yV 0 ∨ w = yV 1 ∨ w = xV 2 := by
  revert w hacc hr; decide

private theorem x1_top3 (w : Fin 3 × Fin 3)
    (hacc : w = xV 1 ∨ (completeTripartite 3).Adj (xV 1) w)
    (hr : k333Rank (xV 1) w < 4) : w = yV 1 ∨ w = yV 2 ∨ w = xV 0 := by
  revert w hacc hr; decide

private theorem x2_top3 (w : Fin 3 × Fin 3)
    (hacc : w = xV 2 ∨ (completeTripartite 3).Adj (xV 2) w)
    (hr : k333Rank (xV 2) w < 4) : w = yV 2 ∨ w = yV 0 ∨ w = xV 1 := by
  revert w hacc hr; decide

private theorem y0_top3 (w : Fin 3 × Fin 3)
    (hacc : w = yV 0 ∨ (completeTripartite 3).Adj (yV 0) w)
    (hr : k333Rank (yV 0) w < 4) : w = xV 0 ∨ w = yV 1 ∨ w = pV 0 := by
  revert w hacc hr; decide

private theorem y2_top3 (w : Fin 3 × Fin 3)
    (hacc : w = yV 2 ∨ (completeTripartite 3).Adj (yV 2) w)
    (hr : k333Rank (yV 2) w < 4) : w = xV 2 ∨ w = yV 0 ∨ w = pV 2 := by
  revert w hacc hr; decide

/-- Shared domino contradiction: if `μ (x 1) = y 2` and `μ (y 0) ≠ x 2`, then no `3`-stable
matching exists (because `{x 2, y 2}` forces `μ (x 2) ∈ {y 2, y 0, x 1}`, all unavailable). -/
private theorem contra_of_x1_y2 {μ : Matching (Fin 3 × Fin 3)}
    (hμ : IsKStable (completeTripartite 3) k333Profile.rank 3 μ)
    (hx1 : μ.val (xV 1) = yV 2) (hy0 : μ.val (yV 0) ≠ xV 2) : False := by
  have hy2 : μ.val (yV 2) = xV 1 := by rw [← hx1, μ.2]
  have hr : k333Rank (xV 2) (μ.val (xV 2)) < 4 := by
    have hlt := rank_lt_of_stable hμ (u := yV 2) (v := xV 2) (by decide) (by rw [hy2]; decide)
    have h1 : k333Rank (xV 2) (yV 2) = 1 := by decide
    omega
  rcases x2_top3 (μ.val (xV 2)) (hμ.1 (xV 2)) hr with h | h | h
  · have := congrArg μ.val h; rw [μ.2, hy2] at this; exact (by decide : xV 2 ≠ xV 1) this
  · exact hy0 (by have := congrArg μ.val h; rw [μ.2] at this; exact this.symm)
  · have := congrArg μ.val h; rw [μ.2, hx1] at this; exact (by decide : xV 2 ≠ yV 2) this

/-- Shared domino contradiction: if `μ (y 0) = y 1` and `μ (x 0) ≠ x 1`, then `μ (x 1) = y 2`
is forced, triggering `contra_of_x1_y2`. -/
private theorem contra_of_y0_y1 {μ : Matching (Fin 3 × Fin 3)}
    (hμ : IsKStable (completeTripartite 3) k333Profile.rank 3 μ)
    (hy0 : μ.val (yV 0) = yV 1) (hx0 : μ.val (xV 0) ≠ xV 1) : False := by
  have hy1 : μ.val (yV 1) = yV 0 := by rw [← hy0, μ.2]
  have hr : k333Rank (xV 1) (μ.val (xV 1)) < 4 := by
    have hlt := rank_lt_of_stable hμ (u := yV 1) (v := xV 1) (by decide) (by rw [hy1]; decide)
    have h1 : k333Rank (xV 1) (yV 1) = 1 := by decide
    omega
  rcases x1_top3 (μ.val (xV 1)) (hμ.1 (xV 1)) hr with h | h | h
  · have := congrArg μ.val h; rw [μ.2, hy1] at this; exact (by decide : xV 1 ≠ yV 0) this
  · exact contra_of_x1_y2 hμ h (by rw [hy0]; decide)
  · exact hx0 (by have := congrArg μ.val h; rw [μ.2] at this; exact this.symm)

/-- Case 1: `p 0` is unmatched. -/
private theorem no_stable_of_p0_fixed {μ : Matching (Fin 3 × Fin 3)}
    (hμ : IsKStable (completeTripartite 3) k333Profile.rank 3 μ)
    (hp0 : μ.val (pV 0) = pV 0) : False := by
  have hr_p2 : k333Rank (pV 2) (μ.val (pV 2)) < 4 := by
    have hlt := rank_lt_of_stable hμ (u := pV 0) (v := pV 2) (by decide) (by rw [hp0]; decide)
    have h1 : k333Rank (pV 2) (pV 0) = 1 := by decide
    omega
  rcases p2_top3 (μ.val (pV 2)) (hμ.1 (pV 2)) hr_p2 with hp2 | hp2 | hp2
  · have := congrArg μ.val hp2; rw [μ.2, hp0] at this; exact (by decide : pV 2 ≠ pV 0) this
  · -- Subcase `μ (p 2) = x 2`: forces `μ (y 2) = y 0`, then `μ (x 0) = y 1`, contradicting `x 1`.
    have hx2 : μ.val (xV 2) = pV 2 := by rw [← hp2, μ.2]
    have hr_y2 : k333Rank (yV 2) (μ.val (yV 2)) < 4 := by
      have hlt := rank_lt_of_stable hμ (u := xV 2) (v := yV 2) (by decide) (by rw [hx2]; decide)
      have h1 : k333Rank (yV 2) (xV 2) = 1 := by decide
      omega
    have hy2 : μ.val (yV 2) = yV 0 := by
      rcases y2_top3 (μ.val (yV 2)) (hμ.1 (yV 2)) hr_y2 with h | h | h
      · exfalso
        have := congrArg μ.val h; rw [μ.2, hx2] at this; exact (by decide : yV 2 ≠ pV 2) this
      · exact h
      · exfalso
        have := congrArg μ.val h; rw [μ.2, hp2] at this; exact (by decide : yV 2 ≠ xV 2) this
    have hy0 : μ.val (yV 0) = yV 2 := by rw [← hy2, μ.2]
    have hr_x0 : k333Rank (xV 0) (μ.val (xV 0)) < 4 := by
      have hlt := rank_lt_of_stable hμ (u := yV 0) (v := xV 0) (by decide) (by rw [hy0]; decide)
      have h1 : k333Rank (xV 0) (yV 0) = 1 := by decide
      omega
    have hx0 : μ.val (xV 0) = yV 1 := by
      rcases x0_top3 (μ.val (xV 0)) (hμ.1 (xV 0)) hr_x0 with h | h | h
      · exfalso
        have := congrArg μ.val h; rw [μ.2, hy0] at this; exact (by decide : xV 0 ≠ yV 2) this
      · exact h
      · exfalso
        have := congrArg μ.val h; rw [μ.2, hx2] at this; exact (by decide : xV 0 ≠ pV 2) this
    have hy1 : μ.val (yV 1) = xV 0 := by rw [← hx0, μ.2]
    have hr_x1 : k333Rank (xV 1) (μ.val (xV 1)) < 4 := by
      have hlt := rank_lt_of_stable hμ (u := yV 1) (v := xV 1) (by decide) (by rw [hy1]; decide)
      have h1 : k333Rank (xV 1) (yV 1) = 1 := by decide
      omega
    rcases x1_top3 (μ.val (xV 1)) (hμ.1 (xV 1)) hr_x1 with h | h | h
    · have := congrArg μ.val h; rw [μ.2, hy1] at this; exact (by decide : xV 1 ≠ xV 0) this
    · have := congrArg μ.val h; rw [μ.2, hy2] at this; exact (by decide : xV 1 ≠ yV 0) this
    · have := congrArg μ.val h; rw [μ.2, hx0] at this; exact (by decide : xV 1 ≠ yV 1) this
  · -- Subcase `μ (p 2) = x 0`: forces `μ (y 0) = y 1`, triggering `contra_of_y0_y1`.
    have hx0 : μ.val (xV 0) = pV 2 := by rw [← hp2, μ.2]
    have hr_y0 : k333Rank (yV 0) (μ.val (yV 0)) < 4 := by
      have hlt := rank_lt_of_stable hμ (u := xV 0) (v := yV 0) (by decide) (by rw [hx0]; decide)
      have h1 : k333Rank (yV 0) (xV 0) = 1 := by decide
      omega
    rcases y0_top3 (μ.val (yV 0)) (hμ.1 (yV 0)) hr_y0 with h | h | h
    · have := congrArg μ.val h; rw [μ.2, hx0] at this; exact (by decide : yV 0 ≠ pV 2) this
    · exact contra_of_y0_y1 hμ h (by rw [hx0]; decide)
    · have := congrArg μ.val h; rw [μ.2, hp0] at this; exact (by decide : yV 0 ≠ pV 0) this

/-- Case 2: `x 0` is unmatched. -/
private theorem no_stable_of_x0_fixed {μ : Matching (Fin 3 × Fin 3)}
    (hμ : IsKStable (completeTripartite 3) k333Profile.rank 3 μ)
    (hx0 : μ.val (xV 0) = xV 0) : False := by
  have hr_y0 : k333Rank (yV 0) (μ.val (yV 0)) < 4 := by
    have hlt := rank_lt_of_stable hμ (u := xV 0) (v := yV 0) (by decide) (by rw [hx0]; decide)
    have h1 : k333Rank (yV 0) (xV 0) = 1 := by decide
    omega
  rcases y0_top3 (μ.val (yV 0)) (hμ.1 (yV 0)) hr_y0 with h | h | h
  · have := congrArg μ.val h; rw [μ.2, hx0] at this; exact (by decide : yV 0 ≠ xV 0) this
  · exact contra_of_y0_y1 hμ h (by rw [hx0]; decide)
  · -- `μ (y 0) = p 0`: then `{x 0, p 0}` `3`-blocks `μ`.
    have hp0 : μ.val (pV 0) = yV 0 := by rw [← h, μ.2]
    exact hμ.2 (xV 0) (pV 0)
      ⟨by decide, by rw [hx0]; decide, by rw [hx0]; decide, by rw [hp0]; decide⟩

/-- Case 3: `y 0` is unmatched. -/
private theorem no_stable_of_y0_fixed {μ : Matching (Fin 3 × Fin 3)}
    (hμ : IsKStable (completeTripartite 3) k333Profile.rank 3 μ)
    (hy0 : μ.val (yV 0) = yV 0) : False := by
  have hr_x0 : k333Rank (xV 0) (μ.val (xV 0)) < 4 := by
    have hlt := rank_lt_of_stable hμ (u := yV 0) (v := xV 0) (by decide) (by rw [hy0]; decide)
    have h1 : k333Rank (xV 0) (yV 0) = 1 := by decide
    omega
  rcases x0_top3 (μ.val (xV 0)) (hμ.1 (xV 0)) hr_x0 with h | h | h
  · have := congrArg μ.val h; rw [μ.2, hy0] at this; exact (by decide : xV 0 ≠ yV 0) this
  · -- `μ (x 0) = y 1`: forces `μ (x 1) = y 2`, triggering `contra_of_x1_y2`.
    have hy1 : μ.val (yV 1) = xV 0 := by rw [← h, μ.2]
    have hr_x1 : k333Rank (xV 1) (μ.val (xV 1)) < 4 := by
      have hlt := rank_lt_of_stable hμ (u := yV 1) (v := xV 1) (by decide) (by rw [hy1]; decide)
      have h1 : k333Rank (xV 1) (yV 1) = 1 := by decide
      omega
    rcases x1_top3 (μ.val (xV 1)) (hμ.1 (xV 1)) hr_x1 with h1 | h1 | h1
    · have := congrArg μ.val h1; rw [μ.2, hy1] at this; exact (by decide : xV 1 ≠ xV 0) this
    · exact contra_of_x1_y2 hμ h1 (by rw [hy0]; decide)
    · have := congrArg μ.val h1; rw [μ.2, h] at this; exact (by decide : xV 1 ≠ yV 1) this
  · -- `μ (x 0) = x 2`: then `{y 0, x 2}` `3`-blocks `μ`.
    have hx2 : μ.val (xV 2) = xV 0 := by rw [← h, μ.2]
    exact hμ.2 (yV 0) (xV 2)
      ⟨by decide, by rw [hy0]; decide, by rw [hy0]; decide, by rw [hx2]; decide⟩

/-- The `3`-fold symmetric profile `k333Profile` on `completeTripartite 3` admits no `3`-stable
matching. -/
theorem no_three_stable (μ : Matching (Fin 3 × Fin 3)) :
    ¬IsKStable (completeTripartite 3) k333Profile.rank 3 μ := by
  intro hμ
  obtain ⟨⟨r, j⟩, hu⟩ := exists_fixed_point μ
  have h1 := conjShift_isKStable hμ
  have h2 := conjShift_isKStable h1
  match r, j with
  | 0, 0 => exact no_stable_of_p0_fixed hμ hu
  | 0, 1 => exact no_stable_of_x0_fixed h1 (by
      show shift (μ.val (shift.symm (xV 0))) = xV 0
      simpa [shift, xV] using congrArg shift hu)
  | 0, 2 => exact no_stable_of_y0_fixed h2 (by
      show shift (shift (μ.val (shift.symm (shift.symm (yV 0))))) = yV 0
      simpa [shift, yV] using congrArg (fun v ↦ shift (shift v)) hu)
  | 1, 0 => exact no_stable_of_p0_fixed h2 (by
      show shift (shift (μ.val (shift.symm (shift.symm (pV 0))))) = pV 0
      simpa [shift, pV] using congrArg (fun v ↦ shift (shift v)) hu)
  | 1, 1 => exact no_stable_of_x0_fixed hμ hu
  | 1, 2 => exact no_stable_of_y0_fixed h1 (by
      show shift (μ.val (shift.symm (yV 0))) = yV 0
      simpa [shift, yV] using congrArg shift hu)
  | 2, 0 => exact no_stable_of_p0_fixed h1 (by
      show shift (μ.val (shift.symm (pV 0))) = pV 0
      simpa [shift, pV] using congrArg shift hu)
  | 2, 1 => exact no_stable_of_x0_fixed h2 (by
      show shift (shift (μ.val (shift.symm (shift.symm (xV 0))))) = xV 0
      simpa [shift, xV] using congrArg (fun v ↦ shift (shift v)) hu)
  | 2, 2 => exact no_stable_of_y0_fixed hμ hu

theorem not_graphBound_three : ¬GraphBound (completeTripartite 3) 3 := by
  intro hb
  obtain ⟨μ, hμ⟩ := hb k333Profile
  exact no_three_stable μ hμ

end OddTripartiteThree

/-- **Exact stability threshold of `K_{3,3,3}` (Theorem 30(1)).**
`graphThreshold (completeTripartite 3) = 4`, proving that Theorem 14 (`K(K_{2m,2m,2m}) = 2m`)
depends on part parity and that Theorem 27 (`K(K_{2,3,4}) ≤ 3`, `K(K_{1,3,5}) ≤ 3`) is sharp. -/
theorem graphThreshold_completeTripartite_three :
    graphThreshold (completeTripartite 3) = 4 := by
  apply le_antisymm
  · refine graphThreshold_le (by omega) ?_
    intro p
    exact exists_isKStable_of_rank_self_le (completeTripartite 3) p.rank 4 p.rank_pos fun v ↦ by
      rw [p.rank_self, completeTripartite_degree]; omega
  · by_contra hlt
    have hle3 : graphThreshold (completeTripartite 3) ≤ 3 := by omega
    exact OddTripartiteThree.not_graphBound_three
      ((graphThreshold_spec (completeTripartite 3)).2.of_le hle3)

/-- **Exact stability threshold of `completeMultipartite (fun _ : Fin 3 ↦ 3)` (Theorem 30(2)).** -/
theorem graphThreshold_completeMultipartite_three :
    graphThreshold (completeMultipartite (fun _ : Fin 3 ↦ 3)) = 4 := by
  apply le_antisymm
  · refine graphThreshold_le (by omega) ?_
    intro p
    exact exists_isKStable_of_rank_self_le _ p.rank 4 p.rank_pos fun v ↦ by
      rw [p.rank_self, completeMultipartite_degree]
      have hsum : (∑ _ : Fin 3, (3 : ℕ)) = 9 := by decide
      rw [hsum]; omega
  · by_contra hlt
    have hle3 : graphThreshold (completeMultipartite (fun _ : Fin 3 ↦ 3)) ≤ 3 := by omega
    have hb : GraphBound (completeTripartite 3) 3 :=
      ((graphThreshold_spec (completeMultipartite (fun _ : Fin 3 ↦ 3))).2.of_le hle3).of_injective
        (fun v : Fin 3 × Fin 3 ↦ (⟨v.1, v.2⟩ : (_ : Fin 3) × Fin 3))
        (fun a b h ↦ by cases a; cases b; cases h; rfl)
        (fun _ _ h ↦ h)
    exact OddTripartiteThree.not_graphBound_three hb

/-- **Lower bound for all complete tripartite graphs with parts `≥ 3` (Theorem 30(3)).**
Every `K_{a,b,c}` with `a, b, c ≥ 3` contains `K_{3,3,3}`, hence satisfies `K(K_{a,b,c}) ≥ 4`. -/
theorem four_le_graphThreshold_completeTripartite_of_ge_three {a b c : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) :
    4 ≤ graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) := by
  set parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  have hle : ∀ i : Fin 3, 3 ≤ parts i := fun i ↦ by
    match i with
    | 0 => exact ha
    | 1 => exact hb
    | 2 => exact hc
  let f : Fin 3 × Fin 3 → (i : Fin 3) × Fin (parts i) :=
    fun v ↦ ⟨v.1, ⟨v.2.val, lt_of_lt_of_le v.2.isLt (hle v.1)⟩⟩
  have hfinj : Function.Injective f := by
    intro u v h
    rcases u with ⟨u1, u2⟩
    rcases v with ⟨v1, v2⟩
    have h1 : u1 = v1 := congrArg Sigma.fst h
    subst h1
    have h2 : u2.val = v2.val := Fin.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
    exact Prod.ext rfl (Fin.ext h2)
  change 4 ≤ graphThreshold (completeMultipartite parts)
  by_contra hlt
  have hle3 : graphThreshold (completeMultipartite parts) ≤ 3 := by omega
  have hbound : GraphBound (completeTripartite 3) 3 :=
    ((graphThreshold_spec (completeMultipartite parts)).2.of_le hle3).of_injective f hfinj
      (fun _ _ h ↦ h)
  exact OddTripartiteThree.not_graphBound_three hbound

/-- **Exact stability threshold `K(K_{a,b,c}) = 4` family (Theorem 30(4)).**
Combines `four_le_graphThreshold_completeTripartite_of_ge_three` with Theorem 27
(`graphThreshold_completeTripartite_le_of_sum_le`): whenever `3 ≤ a, b, c`, `a + c ≤ 8`, and
`a + b < 8` (covering `K_{3,3,4}`, `K_{3,3,5}`, `K_{3,4,4}`, `K_{3,4,5}`),
`K(K_{a,b,c}) = 4`. -/
theorem graphThreshold_completeTripartite_eq_four {a b c : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hac : a + c ≤ 8) (hab : a + b < 8) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) = 4 :=
  le_antisymm
    (graphThreshold_completeTripartite_le_of_sum_le (k := 4) (by omega) hac hab)
    (four_le_graphThreshold_completeTripartite_of_ge_three ha hb hc)

end Roommates
