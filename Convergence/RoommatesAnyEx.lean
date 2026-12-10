import Convergence.RoommatesAnyCore
import Convergence.RoommatesAnySound
import Convergence.RoommatesAnyConv

/-!
# Concrete Non-Bipartite Examples for Universal 1-Blocking Reachability

Constructs concrete non-bipartite 6-agent instances on `Fin 6` (containing the triangles
`{0,1,2}` and `{0,2,3}`), each with two distinct `1`-stable matchings:
- `ex6PosProfile`: satisfies universal `1`-blocking reachability (ANY) via `¬ HasRoommatesFragment`;
- `ex6NegProfile`: fails ANY via a non-trivial strict roommates fragment `{0,1,2,3}`.
Also constructs a concrete 7-agent non-bipartite triangle-guard pair on `Fin 7` separating
guarded-only obstructions (`ex7NegProfile`) from triangle escapes (`ex7PosProfile`).
-/

namespace Roommates.Convergence.RoommatesAny

open Roommates Roommates.Convergence

section Ex6

private def ex6AdjBool : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 => true
  | 0, 2 | 2, 0 => true
  | 0, 3 | 3, 0 => true
  | 0, 4 | 4, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 4, 5 | 5, 4 => true
  | _, _ => false

/-- Connected 7-edge non-bipartite graph on `Fin 6` (triangles `{0,1,2}` and `{0,2,3}`). -/
def ex6Graph : SimpleGraph (Fin 6) where
  Adj u v := ex6AdjBool u v = true
  symm := fun u v h => by revert u v h; decide
  loopless := fun u h => by revert u h; decide

instance : DecidableRel ex6Graph.Adj := fun u v => inferInstanceAs (Decidable (ex6AdjBool u v = true))

theorem ex6Graph_not_bipartite : ¬ ex6Graph.IsBipartite := by
  rintro ⟨col⟩
  have h01 : col 0 ≠ col 1 := col.valid (by decide)
  have h12 : col 1 ≠ col 2 := col.valid (by decide)
  have h02 : col 0 ≠ col 2 := col.valid (by decide)
  have c0 := (col 0).isLt; have c1 := (col 1).isLt; have c2 := (col 2).isLt
  have : (col 0).val ≠ (col 1).val := fun h => h01 (Fin.ext h)
  have : (col 1).val ≠ (col 2).val := fun h => h12 (Fin.ext h)
  have : (col 0).val ≠ (col 2).val := fun h => h02 (Fin.ext h)
  omega

private def ex6PosRank : Fin 6 → Fin 6 → ℕ
  | 0, 4 => 1 | 0, 3 => 2 | 0, 1 => 3 | 0, 2 => 4 | 0, 0 => 5
  | 1, 0 => 1 | 1, 2 => 2 | 1, 1 => 3
  | 2, 1 => 1 | 2, 3 => 2 | 2, 0 => 3 | 2, 2 => 4
  | 3, 2 => 1 | 3, 0 => 2 | 3, 3 => 3
  | 4, 5 => 1 | 4, 0 => 2 | 4, 4 => 3
  | 5, 4 => 1 | 5, 5 => 2
  | _, _ => 6

private def ex6NegRank : Fin 6 → Fin 6 → ℕ
  | 0, 3 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 4 => 4 | 0, 0 => 5
  | 1, 0 => 1 | 1, 2 => 2 | 1, 1 => 3
  | 2, 1 => 1 | 2, 3 => 2 | 2, 0 => 3 | 2, 2 => 4
  | 3, 2 => 1 | 3, 0 => 2 | 3, 3 => 3
  | 4, 5 => 1 | 4, 0 => 2 | 4, 4 => 3
  | 5, 4 => 1 | 5, 5 => 2
  | _, _ => 6

/-- 6-agent non-bipartite profile where ANY holds (`0: 4 > 3 > 1 > 2`). -/
def ex6PosProfile : GraphProfile ex6Graph where
  rank := ex6PosRank
  rank_pos := by decide
  rank_le := by decide
  rank_self := by decide
  rank_inj := by decide

/-- 6-agent non-bipartite profile where ANY fails (`0: 3 > 1 > 2 > 4`). -/
def ex6NegProfile : GraphProfile ex6Graph where
  rank := ex6NegRank
  rank_pos := by decide
  rank_le := by decide
  rank_self := by decide
  rank_inj := by decide

private def ex6μ₁Fun : Fin 6 → Fin 6
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

private def ex6μ₂Fun : Fin 6 → Fin 6
  | 0 => 3 | 3 => 0 | 1 => 2 | 2 => 1 | 4 => 5 | 5 => 4

private theorem ex6μ₁Fun_inv : Function.Involutive ex6μ₁Fun := fun x => by revert x; decide
private theorem ex6μ₂Fun_inv : Function.Involutive ex6μ₂Fun := fun x => by revert x; decide

/-- Matching `ex6μ₁`: `1`-stable matching `{(0,1), (2,3), (4,5)}` on `ex6Graph`. -/
def ex6μ₁ : Matching (Fin 6) := ⟨ex6μ₁Fun_inv.toPerm _, ex6μ₁Fun_inv⟩

/-- Second `1`-stable matching `{(0,3), (1,2), (4,5)}` on `ex6Graph`. -/
def ex6μ₂ : Matching (Fin 6) := ⟨ex6μ₂Fun_inv.toPerm _, ex6μ₂Fun_inv⟩

theorem ex6μ₁_ne_ex6μ₂ : ex6μ₁ ≠ ex6μ₂ := by
  intro h; have := congrArg (fun m : Matching (Fin 6) => m.val 0) h; revert this; decide

theorem ex6μ₁_stable_pos : IsKStable ex6Graph ex6PosProfile.rank 1 ex6μ₁ := by
  refine ⟨fun x => by revert x; decide, fun u v hb => ?_⟩
  rcases hb with ⟨hadj, hne, hr1, hr2⟩; revert u v hadj hne hr1 hr2; decide

theorem ex6μ₂_stable_pos : IsKStable ex6Graph ex6PosProfile.rank 1 ex6μ₂ := by
  refine ⟨fun x => by revert x; decide, fun u v hb => ?_⟩
  rcases hb with ⟨hadj, hne, hr1, hr2⟩; revert u v hadj hne hr1 hr2; decide

theorem ex6μ₁_stable_neg : IsKStable ex6Graph ex6NegProfile.rank 1 ex6μ₁ := by
  refine ⟨fun x => by revert x; decide, fun u v hb => ?_⟩
  rcases hb with ⟨hadj, hne, hr1, hr2⟩; revert u v hadj hne hr1 hr2; decide

theorem ex6μ₂_stable_neg : IsKStable ex6Graph ex6NegProfile.rank 1 ex6μ₂ := by
  refine ⟨fun x => by revert x; decide, fun u v hb => ?_⟩
  rcases hb with ⟨hadj, hne, hr1, hr2⟩; revert u v hadj hne hr1 hr2; decide

theorem ex6Neg_hasRoommatesFragment : HasRoommatesFragment ex6Graph ex6NegProfile := by
  left
  refine ⟨{0, 1, 2, 3}, ⟨ex6μ₁, ex6μ₁_stable_neg, ⟨0, by decide⟩, ⟨4, by decide, by decide⟩,
    by decide, by decide⟩, ?_⟩
  intro htriv
  have := htriv ex6μ₁ ex6μ₂ ex6μ₁_stable_neg ex6μ₂_stable_neg 0 (by decide)
  revert this; decide

/-- Non-bipartite 6-agent instance with two distinct `1`-stable matchings where ANY fails. -/
theorem ex6Neg_not_any :
    ∃ M₀ μ₂ : Matching (Fin 6), IsAcceptable ex6Graph M₀ ∧
      ¬ IsKStable ex6Graph ex6NegProfile.rank 1 M₀ ∧
      IsKStable ex6Graph ex6NegProfile.rank 1 μ₂ ∧
      ¬ KReachable ex6Graph ex6NegProfile.rank 1 M₀ μ₂ :=
  not_any_of_hasRoommatesFragment ex6Neg_hasRoommatesFragment

private theorem ex6Pos_stable_eq {μ : Matching (Fin 6)}
    (h : IsKStable ex6Graph ex6PosProfile.rank 1 μ) : μ = ex6μ₁ ∨ μ = ex6μ₂ := by
  have h45 : μ.val 4 = 5 := by
    by_contra hne
    have h4 : ex6PosProfile.rank 4 5 + 1 ≤ ex6PosProfile.rank 4 (μ.val 4) := by
      have hacc4 := h.1 4; revert hacc4 hne; generalize μ.val 4 = y; revert y; decide
    have h5ne : μ.val 5 ≠ 4 := fun h5 => hne (by rw [← h5, μ.2 5])
    have h5 : ex6PosProfile.rank 5 4 + 1 ≤ ex6PosProfile.rank 5 (μ.val 5) := by
      have hacc5 := h.1 5; revert hacc5 h5ne; generalize μ.val 5 = y; revert y; decide
    exact h.2 4 5 ⟨by decide, hne, h4, h5⟩
  have h54 : μ.val 5 = 4 := by rw [← h45, μ.2 4]
  have h1_cases : μ.val 1 = 0 ∨ μ.val 1 = 2 := by
    rcases h.1 1 with hfix | hadj
    · exfalso
      have h0_3 : μ.val 0 = 3 := by
        by_contra h0ne
        have h0_ne4 : μ.val 0 ≠ 4 := fun h04 => by
          have := congrArg μ.val h04; rw [μ.2 0, h45] at this; revert this; decide
        have h0_ne1 : μ.val 0 ≠ 1 := fun h01 => by
          have := congrArg μ.val h01; rw [μ.2 0, hfix] at this; revert this; decide
        have h0r : ex6PosProfile.rank 0 1 + 1 ≤ ex6PosProfile.rank 0 (μ.val 0) := by
          have hacc0 := h.1 0; revert hacc0 h0ne h0_ne4 h0_ne1; generalize μ.val 0 = y; revert y; decide
        exact h.2 0 1 ⟨by decide, h0_ne1, h0r, by rw [hfix]; decide⟩
      have h2_fix : μ.val 2 = 2 := by
        have hacc2 := h.1 2
        have h20 : μ.val 2 ≠ 0 := fun h20 => by
          have := congrArg μ.val h20; rw [μ.2 2, h0_3] at this; revert this; decide
        have h21 : μ.val 2 ≠ 1 := fun h21 => by
          have := congrArg μ.val h21; rw [μ.2 2, hfix] at this; revert this; decide
        have h23 : μ.val 2 ≠ 3 := fun h23 => by
          have := congrArg μ.val h23; rw [μ.2 2, ← h0_3, μ.2 0] at this; revert this; decide
        revert hacc2 h20 h21 h23; generalize μ.val 2 = y; revert y; decide
      exact h.2 1 2 ⟨by decide, by rw [hfix]; decide, by rw [hfix]; decide, by rw [h2_fix]; decide⟩
    · revert hadj; generalize μ.val 1 = y; revert y; decide
  rcases h1_cases with h10 | h12
  · left; have h01 : μ.val 0 = 1 := by rw [← h10, μ.2 1]
    have h23 : μ.val 2 = 3 := by
      have hacc2 := h.1 2
      have h20 : μ.val 2 ≠ 0 := fun heq => by have := congrArg μ.val heq; rw [μ.2 2, h01] at this; revert this; decide
      have h21 : μ.val 2 ≠ 1 := fun heq => by have := congrArg μ.val heq; rw [μ.2 2, h10] at this; revert this; decide
      have h2_cases : μ.val 2 = 2 ∨ μ.val 2 = 3 := by
        revert hacc2 h20 h21; generalize μ.val 2 = y; revert y; decide
      rcases h2_cases with h22 | h23
      · exfalso
        have h33 : μ.val 3 = 3 := by
          have hacc3 := h.1 3
          have h30 : μ.val 3 ≠ 0 := fun heq => by have := congrArg μ.val heq; rw [μ.2 3, h01] at this; revert this; decide
          have h32 : μ.val 3 ≠ 2 := fun heq => by have := congrArg μ.val heq; rw [μ.2 3, h22] at this; revert this; decide
          revert hacc3 h30 h32; generalize μ.val 3 = y; revert y; decide
        exact h.2 2 3 ⟨by decide, by rw [h22]; decide, by rw [h22]; decide, by rw [h33]; decide⟩
      · exact h23
    have h32 : μ.val 3 = 2 := by rw [← h23, μ.2 2]
    apply Subtype.ext; apply Equiv.ext; intro x; fin_cases x <;> first | exact h01 | exact h10 | exact h23 | exact h32 | exact h45 | exact h54
  · right; have h21 : μ.val 2 = 1 := by rw [← h12, μ.2 1]
    have h03 : μ.val 0 = 3 := by
      have hacc0 := h.1 0
      have h01 : μ.val 0 ≠ 1 := fun heq => by have := congrArg μ.val heq; rw [μ.2 0, h12] at this; revert this; decide
      have h02 : μ.val 0 ≠ 2 := fun heq => by have := congrArg μ.val heq; rw [μ.2 0, h21] at this; revert this; decide
      have h04 : μ.val 0 ≠ 4 := fun heq => by have := congrArg μ.val heq; rw [μ.2 0, h45] at this; revert this; decide
      have h0_cases : μ.val 0 = 0 ∨ μ.val 0 = 3 := by
        revert hacc0 h01 h02 h04; generalize μ.val 0 = y; revert y; decide
      rcases h0_cases with h00 | h03
      · exfalso
        have h33 : μ.val 3 = 3 := by
          have hacc3 := h.1 3
          have h30 : μ.val 3 ≠ 0 := fun heq => by have := congrArg μ.val heq; rw [μ.2 3, h00] at this; revert this; decide
          have h32 : μ.val 3 ≠ 2 := fun heq => by have := congrArg μ.val heq; rw [μ.2 3, h21] at this; revert this; decide
          revert hacc3 h30 h32; generalize μ.val 3 = y; revert y; decide
        exact h.2 0 3 ⟨by decide, by rw [h00]; decide, by rw [h00]; decide, by rw [h33]; decide⟩
      · exact h03
    have h30 : μ.val 3 = 0 := by rw [← h03, μ.2 0]
    apply Subtype.ext; apply Equiv.ext; intro x; fin_cases x <;> first | exact h03 | exact h12 | exact h21 | exact h30 | exact h45 | exact h54

theorem ex6Pos_not_hasRoommatesFragment : ¬ HasRoommatesFragment ex6Graph ex6PosProfile := by
  rintro (⟨S, ⟨μ, hInd⟩, hnt⟩ | ⟨μ, μ₂, a, b, uA, uB, hG, _, _, _, _, _, _⟩)
  · have hS0123 : ∃ x ∈ S, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
      by_contra hall; push_neg at hall
      apply hnt; intro μ₁ μ₂ h1 h2 x hx
      have hx45 : x = 4 ∨ x = 5 := by
        have h0 := (hall x hx).1; have h1' := (hall x hx).2.1
        have h2' := (hall x hx).2.2.1; have h3' := (hall x hx).2.2.2
        fin_cases x <;> simp_all
      rcases ex6Pos_stable_eq h1 with rfl | rfl <;> rcases ex6Pos_stable_eq h2 with rfl | rfl <;>
        rcases hx45 with rfl | rfl <;> rfl
    rcases ex6Pos_stable_eq hInd.stable with rfl | rfl
    · have h0_to_all : (0 : Fin 6) ∈ S → ∀ y : Fin 6, y ∈ S := by
        intro h0
        have h1 : (1 : Fin 6) ∈ S := hInd.maps_closed 0 h0 |>.2
        have h4 : (4 : Fin 6) ∈ S := by by_contra h; have := hInd.dom 0 h0 4 (by decide) h; revert this; decide
        have h5 : (5 : Fin 6) ∈ S := hInd.maps_closed 4 h4 |>.2
        have h3 : (3 : Fin 6) ∈ S := by by_contra h; have := hInd.dom 0 h0 3 (by decide) h; revert this; decide
        have h2 : (2 : Fin 6) ∈ S := hInd.maps_closed 3 h3 |>.2
        intro y; fin_cases y <;> assumption
      have h0 : (0 : Fin 6) ∈ S := by
        rcases hS0123 with ⟨x, hx, rfl | rfl | rfl | rfl⟩
        · exact hx
        · exact hInd.maps_closed 1 hx |>.2
        · have h1 : (1 : Fin 6) ∈ S := by by_contra h; have := hInd.dom 2 hx 1 (by decide) h; revert this; decide
          exact hInd.maps_closed 1 h1 |>.2
        · have h2 : (2 : Fin 6) ∈ S := hInd.maps_closed 3 hx |>.2
          have h1 : (1 : Fin 6) ∈ S := by by_contra h; have := hInd.dom 2 h2 1 (by decide) h; revert this; decide
          exact hInd.maps_closed 1 h1 |>.2
      obtain ⟨y, _, hy_not⟩ := hInd.proper_matched
      exact hy_not (h0_to_all h0 y)
    · have h0_to_all : (0 : Fin 6) ∈ S → ∀ y : Fin 6, y ∈ S := by
        intro h0
        have h3 : (3 : Fin 6) ∈ S := hInd.maps_closed 0 h0 |>.2
        have h4 : (4 : Fin 6) ∈ S := by by_contra h; have := hInd.dom 0 h0 4 (by decide) h; revert this; decide
        have h5 : (5 : Fin 6) ∈ S := hInd.maps_closed 4 h4 |>.2
        have h2 : (2 : Fin 6) ∈ S := by by_contra h; have := hInd.dom 3 h3 2 (by decide) h; revert this; decide
        have h1 : (1 : Fin 6) ∈ S := hInd.maps_closed 2 h2 |>.2
        intro y; fin_cases y <;> assumption
      have h0 : (0 : Fin 6) ∈ S := by
        rcases hS0123 with ⟨x, hx, rfl | rfl | rfl | rfl⟩
        · exact hx
        · by_contra h; have := hInd.dom 1 hx 0 (by decide) h; revert this; decide
        · have h1 : (1 : Fin 6) ∈ S := hInd.maps_closed 2 hx |>.2
          by_contra h; have := hInd.dom 1 h1 0 (by decide) h; revert this; decide
        · exact hInd.maps_closed 3 hx |>.2
      obtain ⟨y, _, hy_not⟩ := hInd.proper_matched
      exact hy_not (h0_to_all h0 y)
  · rcases ex6Pos_stable_eq hG.stable with rfl | rfl
    · have hallm : ∀ y : Fin 6, ex6μ₁.val y ≠ y := by decide
      have huA : uA = a := hG.uA_guard.resolve_right (fun ⟨hfix, _⟩ => hallm uA hfix)
      have huB : uB = b := hG.uB_guard.resolve_right (fun ⟨hfix, _⟩ => hallm uB hfix)
      subst uA; subst uB; rcases hG.matched with rfl
      fin_cases a
      · exact (hG.b_guarded 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.a_guarded 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.b_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.a_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.a_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.b_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
    · have hallm : ∀ y : Fin 6, ex6μ₂.val y ≠ y := by decide
      have huA : uA = a := hG.uA_guard.resolve_right (fun ⟨hfix, _⟩ => hallm uA hfix)
      have huB : uB = b := hG.uB_guard.resolve_right (fun ⟨hfix, _⟩ => hallm uB hfix)
      subst uA; subst uB; rcases hG.matched with rfl
      fin_cases a
      · exact (hG.a_guarded 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.b_guarded 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.a_guarded 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.b_guarded 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.a_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl
      · exact (hG.b_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1 rfl

/-- Non-bipartite 6-agent instance with two distinct `1`-stable matchings where ANY holds. -/
theorem ex6Pos_any :
    ∀ lam mu : Matching (Fin 6), IsAcceptable ex6Graph lam →
      ¬ IsKStable ex6Graph ex6PosProfile.rank 1 lam →
      IsKStable ex6Graph ex6PosProfile.rank 1 mu →
      KReachable ex6Graph ex6PosProfile.rank 1 lam mu :=
  fun _ _ hacc hunstab hstab =>
    kReachable_of_not_hasRoommatesFragment ex6PosProfile ex6Pos_not_hasRoommatesFragment
      hacc hunstab hstab

end Ex6

section Ex7

private def ex7AdjBool : Fin 7 → Fin 7 → Bool
  | 0, 1 | 1, 0 => true
  | 0, 2 | 2, 0 => true
  | 0, 3 | 3, 0 => true
  | 0, 4 | 4, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 4, 5 | 5, 4 => true
  | 4, 6 | 6, 4 => true
  | 5, 6 | 6, 5 => true
  | _, _ => false

/-- Connected 9-edge non-bipartite graph on `Fin 7` with guard triangle `{4,5,6}`. -/
def ex7Graph : SimpleGraph (Fin 7) where
  Adj u v := ex7AdjBool u v = true
  symm := fun u v h => by revert u v h; decide
  loopless := fun u h => by revert u h; decide

instance : DecidableRel ex7Graph.Adj := fun u v => inferInstanceAs (Decidable (ex7AdjBool u v = true))

theorem ex7Graph_not_bipartite : ¬ ex7Graph.IsBipartite := by
  rintro ⟨col⟩
  have h45 : col 4 ≠ col 5 := col.valid (by decide)
  have h56 : col 5 ≠ col 6 := col.valid (by decide)
  have h46 : col 4 ≠ col 6 := col.valid (by decide)
  have c4 := (col 4).isLt; have c5 := (col 5).isLt; have c6 := (col 6).isLt
  have : (col 4).val ≠ (col 5).val := fun h => h45 (Fin.ext h)
  have : (col 5).val ≠ (col 6).val := fun h => h56 (Fin.ext h)
  have : (col 4).val ≠ (col 6).val := fun h => h46 (Fin.ext h)
  omega

private def ex7NegRank : Fin 7 → Fin 7 → ℕ
  | 0, 4 => 1 | 0, 3 => 2 | 0, 1 => 3 | 0, 2 => 4 | 0, 0 => 5
  | 1, 0 => 1 | 1, 2 => 2 | 1, 1 => 3
  | 2, 1 => 1 | 2, 3 => 2 | 2, 0 => 3 | 2, 2 => 4
  | 3, 2 => 1 | 3, 0 => 2 | 3, 3 => 3
  | 4, 5 => 1 | 4, 6 => 2 | 4, 0 => 3 | 4, 4 => 4
  | 5, 4 => 1 | 5, 6 => 2 | 5, 5 => 3
  | 6, 4 => 1 | 6, 5 => 2 | 6, 6 => 3
  | _, _ => 7

private def ex7PosRank : Fin 7 → Fin 7 → ℕ
  | 0, 4 => 1 | 0, 3 => 2 | 0, 1 => 3 | 0, 2 => 4 | 0, 0 => 5
  | 1, 0 => 1 | 1, 2 => 2 | 1, 1 => 3
  | 2, 1 => 1 | 2, 3 => 2 | 2, 0 => 3 | 2, 2 => 4
  | 3, 2 => 1 | 3, 0 => 2 | 3, 3 => 3
  | 4, 5 => 1 | 4, 6 => 2 | 4, 0 => 3 | 4, 4 => 4
  | 5, 4 => 1 | 5, 6 => 2 | 5, 5 => 3
  | 6, 5 => 1 | 6, 4 => 2 | 6, 6 => 3
  | _, _ => 7

/-- 7-agent non-bipartite profile (`6: 4 > 5`): no strict fragment, guarded fragment holds, ANY fails. -/
def ex7NegProfile : GraphProfile ex7Graph where
  rank := ex7NegRank
  rank_pos := by decide
  rank_le := by decide
  rank_self := by decide
  rank_inj := by decide

/-- 7-agent non-bipartite profile (`6: 5 > 4`): triangle guard breaks, ANY holds. -/
def ex7PosProfile : GraphProfile ex7Graph where
  rank := ex7PosRank
  rank_pos := by decide
  rank_le := by decide
  rank_self := by decide
  rank_inj := by decide

private def ex7μ₁Fun : Fin 7 → Fin 7
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 6

private def ex7μ₂Fun : Fin 7 → Fin 7
  | 0 => 3 | 3 => 0 | 1 => 2 | 2 => 1 | 4 => 5 | 5 => 4 | 6 => 6

private theorem ex7μ₁Fun_inv : Function.Involutive ex7μ₁Fun := fun x => by revert x; decide
private theorem ex7μ₂Fun_inv : Function.Involutive ex7μ₂Fun := fun x => by revert x; decide

def ex7μ₁ : Matching (Fin 7) := ⟨ex7μ₁Fun_inv.toPerm _, ex7μ₁Fun_inv⟩
def ex7μ₂ : Matching (Fin 7) := ⟨ex7μ₂Fun_inv.toPerm _, ex7μ₂Fun_inv⟩

theorem ex7μ₁_ne_ex7μ₂ : ex7μ₁ ≠ ex7μ₂ := by
  intro h; have := congrArg (fun m : Matching (Fin 7) => m.val 0) h; revert this; decide

theorem ex7μ₁_stable_neg : IsKStable ex7Graph ex7NegProfile.rank 1 ex7μ₁ := by
  refine ⟨fun x => by revert x; decide, fun u v hb => ?_⟩
  rcases hb with ⟨hadj, hne, hr1, hr2⟩; revert u v hadj hne hr1 hr2; decide

theorem ex7μ₂_stable_neg : IsKStable ex7Graph ex7NegProfile.rank 1 ex7μ₂ := by
  refine ⟨fun x => by revert x; decide, fun u v hb => ?_⟩
  rcases hb with ⟨hadj, hne, hr1, hr2⟩; revert u v hadj hne hr1 hr2; decide

theorem ex7μ₁_stable_pos : IsKStable ex7Graph ex7PosProfile.rank 1 ex7μ₁ := by
  refine ⟨fun x => by revert x; decide, fun u v hb => ?_⟩
  rcases hb with ⟨hadj, hne, hr1, hr2⟩; revert u v hadj hne hr1 hr2; decide

theorem ex7μ₂_stable_pos : IsKStable ex7Graph ex7PosProfile.rank 1 ex7μ₂ := by
  refine ⟨fun x => by revert x; decide, fun u v hb => ?_⟩
  rcases hb with ⟨hadj, hne, hr1, hr2⟩; revert u v hadj hne hr1 hr2; decide

theorem ex7Neg_hasGuarded : HasNontrivialGuardedRoommatesFragment ex7Graph ex7NegProfile := by
  refine ⟨ex7μ₁, ex7μ₂, 4, 5, 6, 5, ?_, ex7μ₂_stable_neg, 0, by decide, by decide, by decide, by decide⟩
  exact ⟨ex7μ₁_stable_neg, by decide, by decide, ⟨0, by decide, by decide, by decide⟩,
    Or.inr ⟨by decide, by decide⟩, Or.inl rfl, fun _ h => False.elim (h rfl),
    by decide, by decide, by decide, fun h => False.elim (h rfl)⟩

theorem ex7Neg_not_any :
    ∃ M₀ μ₂ : Matching (Fin 7), IsAcceptable ex7Graph M₀ ∧
      ¬ IsKStable ex7Graph ex7NegProfile.rank 1 M₀ ∧
      IsKStable ex7Graph ex7NegProfile.rank 1 μ₂ ∧
      ¬ KReachable ex7Graph ex7NegProfile.rank 1 M₀ μ₂ :=
  not_any_of_hasRoommatesFragment (Or.inr ex7Neg_hasGuarded)


private theorem ex7_stable_eq {p : GraphProfile ex7Graph}
    (h05 : ∀ u : Fin 7, u ≠ 6 → ∀ v : Fin 7, p.rank u v = ex7PosRank u v)
    {μ : Matching (Fin 7)} (h : IsKStable ex7Graph p.rank 1 μ) :
    μ = ex7μ₁ ∨ μ = ex7μ₂ := by
  have h45 : μ.val 4 = 5 := by
    by_contra hne
    have h4 : p.rank 4 5 + 1 ≤ p.rank 4 (μ.val 4) := by
      rw [h05 4 (by decide), h05 4 (by decide)]
      have hacc4 := h.1 4; revert hacc4 hne; generalize μ.val 4 = y; revert y; decide
    have h5ne : μ.val 5 ≠ 4 := fun h5 => hne (by rw [← h5, μ.2 5])
    have h5 : p.rank 5 4 + 1 ≤ p.rank 5 (μ.val 5) := by
      rw [h05 5 (by decide), h05 5 (by decide)]
      have hacc5 := h.1 5; revert hacc5 h5ne; generalize μ.val 5 = y; revert y; decide
    exact h.2 4 5 ⟨by decide, hne, h4, h5⟩
  have h54 : μ.val 5 = 4 := by rw [← h45, μ.2 4]
  have h66 : μ.val 6 = 6 := by
    have hacc6 := h.1 6
    have h64 : μ.val 6 ≠ 4 := fun heq => by have := congrArg μ.val heq; rw [μ.2 6, h45] at this; revert this; decide
    have h65 : μ.val 6 ≠ 5 := fun heq => by have := congrArg μ.val heq; rw [μ.2 6, h54] at this; revert this; decide
    revert hacc6 h64 h65; generalize μ.val 6 = y; revert y; decide
  have h1_cases : μ.val 1 = 0 ∨ μ.val 1 = 2 := by
    rcases h.1 1 with hfix | hadj
    · exfalso
      have h0_3 : μ.val 0 = 3 := by
        by_contra h0ne
        have h0_ne4 : μ.val 0 ≠ 4 := fun h04 => by have := congrArg μ.val h04; rw [μ.2 0, h45] at this; revert this; decide
        have h0_ne1 : μ.val 0 ≠ 1 := fun h01 => by have := congrArg μ.val h01; rw [μ.2 0, hfix] at this; revert this; decide
        have h0r : p.rank 0 1 + 1 ≤ p.rank 0 (μ.val 0) := by
          rw [h05 0 (by decide), h05 0 (by decide)]
          have hacc0 := h.1 0; revert hacc0 h0ne h0_ne4 h0_ne1; generalize μ.val 0 = y; revert y; decide
        have h1r : p.rank 1 0 + 1 ≤ p.rank 1 (μ.val 1) := by
          rw [hfix, h05 1 (by decide), h05 1 (by decide)]; decide
        exact h.2 0 1 ⟨by decide, h0_ne1, h0r, h1r⟩
      have h2_fix : μ.val 2 = 2 := by
        have hacc2 := h.1 2
        have h20 : μ.val 2 ≠ 0 := fun heq => by have := congrArg μ.val heq; rw [μ.2 2, h0_3] at this; revert this; decide
        have h21 : μ.val 2 ≠ 1 := fun heq => by have := congrArg μ.val heq; rw [μ.2 2, hfix] at this; revert this; decide
        have h23 : μ.val 2 ≠ 3 := fun heq => by have := congrArg μ.val heq; rw [μ.2 2, ← h0_3, μ.2 0] at this; revert this; decide
        revert hacc2 h20 h21 h23; generalize μ.val 2 = y; revert y; decide
      exact h.2 1 2 ⟨by decide, by rw [hfix]; decide,
        by rw [hfix, h05 1 (by decide), h05 1 (by decide)]; decide,
        by rw [h2_fix, h05 2 (by decide), h05 2 (by decide)]; decide⟩
    · revert hadj; generalize μ.val 1 = y; revert y; decide
  rcases h1_cases with h10 | h12
  · left; have h01 : μ.val 0 = 1 := by rw [← h10, μ.2 1]
    have h23 : μ.val 2 = 3 := by
      have hacc2 := h.1 2
      have h20 : μ.val 2 ≠ 0 := fun heq => by have := congrArg μ.val heq; rw [μ.2 2, h01] at this; revert this; decide
      have h21 : μ.val 2 ≠ 1 := fun heq => by have := congrArg μ.val heq; rw [μ.2 2, h10] at this; revert this; decide
      have h2_cases : μ.val 2 = 2 ∨ μ.val 2 = 3 := by revert hacc2 h20 h21; generalize μ.val 2 = y; revert y; decide
      rcases h2_cases with h22 | h23
      · exfalso
        have h33 : μ.val 3 = 3 := by
          have hacc3 := h.1 3
          have h30 : μ.val 3 ≠ 0 := fun heq => by have := congrArg μ.val heq; rw [μ.2 3, h01] at this; revert this; decide
          have h32 : μ.val 3 ≠ 2 := fun heq => by have := congrArg μ.val heq; rw [μ.2 3, h22] at this; revert this; decide
          revert hacc3 h30 h32; generalize μ.val 3 = y; revert y; decide
        exact h.2 2 3 ⟨by decide, by rw [h22]; decide,
          by rw [h22, h05 2 (by decide), h05 2 (by decide)]; decide,
          by rw [h33, h05 3 (by decide), h05 3 (by decide)]; decide⟩
      · exact h23
    have h32 : μ.val 3 = 2 := by rw [← h23, μ.2 2]
    apply Subtype.ext; apply Equiv.ext; intro x
    fin_cases x <;> first | exact h01 | exact h10 | exact h23 | exact h32 | exact h45 | exact h54 | exact h66
  · right; have h21 : μ.val 2 = 1 := by rw [← h12, μ.2 1]
    have h03 : μ.val 0 = 3 := by
      have hacc0 := h.1 0
      have h01 : μ.val 0 ≠ 1 := fun heq => by have := congrArg μ.val heq; rw [μ.2 0, h12] at this; revert this; decide
      have h02 : μ.val 0 ≠ 2 := fun heq => by have := congrArg μ.val heq; rw [μ.2 0, h21] at this; revert this; decide
      have h04 : μ.val 0 ≠ 4 := fun heq => by have := congrArg μ.val heq; rw [μ.2 0, h45] at this; revert this; decide
      have h0_cases : μ.val 0 = 0 ∨ μ.val 0 = 3 := by revert hacc0 h01 h02 h04; generalize μ.val 0 = y; revert y; decide
      rcases h0_cases with h00 | h03
      · exfalso
        have h33 : μ.val 3 = 3 := by
          have hacc3 := h.1 3
          have h30 : μ.val 3 ≠ 0 := fun heq => by have := congrArg μ.val heq; rw [μ.2 3, h00] at this; revert this; decide
          have h32 : μ.val 3 ≠ 2 := fun heq => by have := congrArg μ.val heq; rw [μ.2 3, h21] at this; revert this; decide
          revert hacc3 h30 h32; generalize μ.val 3 = y; revert y; decide
        exact h.2 0 3 ⟨by decide, by rw [h00]; decide,
          by rw [h00, h05 0 (by decide), h05 0 (by decide)]; decide,
          by rw [h33, h05 3 (by decide), h05 3 (by decide)]; decide⟩
      · exact h03
    have h30 : μ.val 3 = 0 := by rw [← h03, μ.2 0]
    apply Subtype.ext; apply Equiv.ext; intro x
    fin_cases x <;> first | exact h03 | exact h12 | exact h21 | exact h30 | exact h45 | exact h54 | exact h66

private theorem ex7_no_strict {p : GraphProfile ex7Graph}
    (h05 : ∀ u : Fin 7, u ≠ 6 → ∀ v : Fin 7, p.rank u v = ex7PosRank u v) :
    ¬ HasNontrivialStrictRoommatesFragment ex7Graph p := by
  rintro ⟨S, ⟨μ, hInd⟩, hnt⟩
  have hS0123 : ∃ x ∈ S, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    by_contra hall; push_neg at hall
    apply hnt; intro μ₁ μ₂ h1 h2 x hx
    have hx456 : x = 4 ∨ x = 5 ∨ x = 6 := by
      have h0 := (hall x hx).1; have h1' := (hall x hx).2.1
      have h2' := (hall x hx).2.2.1; have h3' := (hall x hx).2.2.2
      fin_cases x <;> simp_all
    rcases ex7_stable_eq h05 h1 with rfl | rfl <;> rcases ex7_stable_eq h05 h2 with rfl | rfl <;>
      rcases hx456 with rfl | rfl | rfl <;> rfl
  rcases ex7_stable_eq h05 hInd.stable with rfl | rfl
  · have h0_to_m : (0 : Fin 7) ∈ S → ∀ y : Fin 7, ex7μ₁.val y ≠ y → y ∈ S := by
      intro h0
      have h1 : (1 : Fin 7) ∈ S := (hInd.maps_closed 0 h0).2
      have h4 : (4 : Fin 7) ∈ S := by
        by_contra h; have := hInd.dom 0 h0 4 (by decide) h; rw [h05 0 (by decide), h05 0 (by decide)] at this; revert this; decide
      have h5 : (5 : Fin 7) ∈ S := (hInd.maps_closed 4 h4).2
      have h3 : (3 : Fin 7) ∈ S := by
        by_contra h; have := hInd.dom 0 h0 3 (by decide) h; rw [h05 0 (by decide), h05 0 (by decide)] at this; revert this; decide
      have h2 : (2 : Fin 7) ∈ S := (hInd.maps_closed 3 h3).2
      intro y hmy; fin_cases y <;> first | assumption | exact False.elim (hmy rfl)
    have h0 : (0 : Fin 7) ∈ S := by
      rcases hS0123 with ⟨x, hx, rfl | rfl | rfl | rfl⟩
      · exact hx
      · exact (hInd.maps_closed 1 hx).2
      · have h1 : (1 : Fin 7) ∈ S := by
          by_contra h; have := hInd.dom 2 hx 1 (by decide) h; rw [h05 2 (by decide), h05 2 (by decide)] at this; revert this; decide
        exact (hInd.maps_closed 1 h1).2
      · have h2 : (2 : Fin 7) ∈ S := (hInd.maps_closed 3 hx).2
        have h1 : (1 : Fin 7) ∈ S := by
          by_contra h; have := hInd.dom 2 h2 1 (by decide) h; rw [h05 2 (by decide), h05 2 (by decide)] at this; revert this; decide
        exact (hInd.maps_closed 1 h1).2
    obtain ⟨y, hmy, hy_not⟩ := hInd.proper_matched
    exact hy_not (h0_to_m h0 y hmy)
  · have h0_to_m : (0 : Fin 7) ∈ S → ∀ y : Fin 7, ex7μ₂.val y ≠ y → y ∈ S := by
      intro h0
      have h3 : (3 : Fin 7) ∈ S := (hInd.maps_closed 0 h0).2
      have h4 : (4 : Fin 7) ∈ S := by
        by_contra h; have := hInd.dom 0 h0 4 (by decide) h; rw [h05 0 (by decide), h05 0 (by decide)] at this; revert this; decide
      have h5 : (5 : Fin 7) ∈ S := (hInd.maps_closed 4 h4).2
      have h2 : (2 : Fin 7) ∈ S := by
        by_contra h; have := hInd.dom 3 h3 2 (by decide) h; rw [h05 3 (by decide), h05 3 (by decide)] at this; revert this; decide
      have h1 : (1 : Fin 7) ∈ S := (hInd.maps_closed 2 h2).2
      intro y hmy; fin_cases y <;> first | assumption | exact False.elim (hmy rfl)
    have h0 : (0 : Fin 7) ∈ S := by
      rcases hS0123 with ⟨x, hx, rfl | rfl | rfl | rfl⟩
      · exact hx
      · by_contra h; have := hInd.dom 1 hx 0 (by decide) h; rw [h05 1 (by decide), h05 1 (by decide)] at this; revert this; decide
      · have h1 : (1 : Fin 7) ∈ S := (hInd.maps_closed 2 hx).2
        by_contra h; have := hInd.dom 1 h1 0 (by decide) h; rw [h05 1 (by decide), h05 1 (by decide)] at this; revert this; decide
      · exact (hInd.maps_closed 3 hx).2
    obtain ⟨y, hmy, hy_not⟩ := hInd.proper_matched
    exact hy_not (h0_to_m h0 y hmy)

/-- `ex7NegProfile` has no non-trivial strict roommates fragment (only a guarded fragment). -/
theorem ex7Neg_no_strict : ¬ HasNontrivialStrictRoommatesFragment ex7Graph ex7NegProfile :=
  ex7_no_strict (fun u hu v => by revert u hu v; decide)

theorem ex7Pos_not_hasRoommatesFragment : ¬ HasRoommatesFragment ex7Graph ex7PosProfile := by
  rintro (hS | ⟨μ, μ₂, a, b, uA, uB, hG, _, _, _, _, _, _⟩)
  · exact ex7_no_strict (fun _ _ _ => rfl) hS
  · rcases ex7_stable_eq (fun _ _ _ => rfl) hG.stable with rfl | rfl
    · have hu_only : ∀ y : Fin 7, ex7μ₁.val y = y → y = 6 := by decide
      have ha_ne6 : a ≠ 6 := fun h => hG.ne_pair (by rw [← hG.matched, h]; rfl)
      have hb_eq := hG.matched; subst b
      fin_cases a
      · have huB : uB = 1 := hG.uB_guard.resolve_right (fun ⟨hfix, hadj⟩ => by rw [hu_only uB hfix] at hadj; revert hadj; decide)
        exact (hG.b_guarded 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1 huB
      · have huA : uA = 1 := hG.uA_guard.resolve_right (fun ⟨hfix, hadj⟩ => by rw [hu_only uA hfix] at hadj; revert hadj; decide)
        exact (hG.a_guarded 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1 huA
      · have huB : uB = 3 := hG.uB_guard.resolve_right (fun ⟨hfix, hadj⟩ => by rw [hu_only uB hfix] at hadj; revert hadj; decide)
        exact (hG.b_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1 huB
      · have huA : uA = 3 := hG.uA_guard.resolve_right (fun ⟨hfix, hadj⟩ => by rw [hu_only uA hfix] at hadj; revert hadj; decide)
        exact (hG.a_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1 huA
      · have huA_ne : uA ≠ 4 := (hG.a_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1
        have huA6 : uA = 6 := hu_only uA (hG.uA_guard.resolve_left huA_ne).1
        have huB_ne : uB ≠ 5 := (hG.uA_tri huA_ne (by rw [huA6]; decide) (by rw [huA6]; decide)).1
        have huB6 : uB = 6 := hu_only uB (hG.uB_guard.resolve_left huB_ne).1
        exact hG.guards_ne huA_ne huB_ne (huA6.trans huB6.symm)
      · have huB_ne : uB ≠ 4 := (hG.b_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1
        have huB6 : uB = 6 := hu_only uB (hG.uB_guard.resolve_left huB_ne).1
        have huA_ne : uA ≠ 5 := (hG.uB_tri huB_ne (by rw [huB6]; decide) (by rw [huB6]; decide)).1
        have huA6 : uA = 6 := hu_only uA (hG.uA_guard.resolve_left huA_ne).1
        exact hG.guards_ne huA_ne huB_ne (huA6.trans huB6.symm)
      · exact ha_ne6 rfl
    · have hu_only : ∀ y : Fin 7, ex7μ₂.val y = y → y = 6 := by decide
      have ha_ne6 : a ≠ 6 := fun h => hG.ne_pair (by rw [← hG.matched, h]; rfl)
      have hb_eq := hG.matched; subst b
      fin_cases a
      · have huA : uA = 0 := hG.uA_guard.resolve_right (fun ⟨hfix, hadj⟩ => by rw [hu_only uA hfix] at hadj; revert hadj; decide)
        exact (hG.a_guarded 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1 huA
      · have huB : uB = 2 := hG.uB_guard.resolve_right (fun ⟨hfix, hadj⟩ => by rw [hu_only uB hfix] at hadj; revert hadj; decide)
        exact (hG.b_guarded 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1 huB
      · have huA : uA = 2 := hG.uA_guard.resolve_right (fun ⟨hfix, hadj⟩ => by rw [hu_only uA hfix] at hadj; revert hadj; decide)
        exact (hG.a_guarded 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1 huA
      · have huB : uB = 0 := hG.uB_guard.resolve_right (fun ⟨hfix, hadj⟩ => by rw [hu_only uB hfix] at hadj; revert hadj; decide)
        exact (hG.b_guarded 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1 huB
      · have huA_ne : uA ≠ 4 := (hG.a_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1
        have huA6 : uA = 6 := hu_only uA (hG.uA_guard.resolve_left huA_ne).1
        have huB_ne : uB ≠ 5 := (hG.uA_tri huA_ne (by rw [huA6]; decide) (by rw [huA6]; decide)).1
        have huB6 : uB = 6 := hu_only uB (hG.uB_guard.resolve_left huB_ne).1
        exact hG.guards_ne huA_ne huB_ne (huA6.trans huB6.symm)
      · have huB_ne : uB ≠ 4 := (hG.b_guarded 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1
        have huB6 : uB = 6 := hu_only uB (hG.uB_guard.resolve_left huB_ne).1
        have huA_ne : uA ≠ 5 := (hG.uB_tri huB_ne (by rw [huB6]; decide) (by rw [huB6]; decide)).1
        have huA6 : uA = 6 := hu_only uA (hG.uA_guard.resolve_left huA_ne).1
        exact hG.guards_ne huA_ne huB_ne (huA6.trans huB6.symm)
      · exact ha_ne6 rfl

/-- Non-bipartite 7-agent triangle-escape instance (`6: 5 > 4`): ANY holds. -/
theorem ex7Pos_any :
    ∀ lam mu : Matching (Fin 7), IsAcceptable ex7Graph lam →
      ¬ IsKStable ex7Graph ex7PosProfile.rank 1 lam →
      IsKStable ex7Graph ex7PosProfile.rank 1 mu →
      KReachable ex7Graph ex7PosProfile.rank 1 lam mu :=
  fun _ _ hacc hunstab hstab =>
    kReachable_of_not_hasRoommatesFragment ex7PosProfile ex7Pos_not_hasRoommatesFragment
      hacc hunstab hstab

end Ex7
end Roommates.Convergence.RoommatesAny
