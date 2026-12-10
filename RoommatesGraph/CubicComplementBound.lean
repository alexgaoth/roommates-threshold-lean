import RoommatesGraph.EvenDense4Struct
import RoommatesGraph.DenseBound
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Cubic complements and `2k`-regular `(2k + 4)`-vertex graphs for `2 ≤ k ≤ 7` (Theorem 63)

In any `2k`-regular finite simple graph `G` on `|V(G)| = 2k + 4` vertices (equivalently, the
complement `Hᶜ` of a `3`-regular graph `H` on `2k + 4` vertices) with `k ≥ 2`, if a strict
preference profile `p` admits no `k`-stable matching, then by
`even_minDeg_sub_four_unmatched_dichotomy` (`EvenDense4.lean`), any maximum-size mutual-top-`k`
(`M_k`) matching `μ₀` leaves an unmatched set `U` inducing either `K_3 ⊔ K_3` (`|U| = 6`) or
`K_3 ⊔ K_1` (`|U| = 4`).

This file proves purely in Lean (standard axioms only, no SAT/LRAT, no `native_decide`):

* `Roommates.k3k3_forces_ge_ten` (with corollaries `k3k3_forces_ge_nine`, `k3k3_forces_ge_six`):
  the `K_3 ⊔ K_3` branch (`|U| = 6`) forces `10 ≤ k` (hence is impossible for every `2 ≤ k ≤ 9`),
  via alternating-path 1-swap / 2-swap / 5-vertex-swap blocking, a one-way rank-gap law
  (`k3k3_oneWay_kill` / `k3k3_oneWay_kill_qswap`), and global `Q`-degree + mutual-bottom
  double-counting on a maximum-size `M_k`-matching `μ₀`.
* `Roommates.graphBound_of_twoK_regular_order_add_four_le_seven` and
  `Roommates.graphThreshold_le_of_twoK_regular_order_add_four_le_seven` (with `_le_six` and
  `_le_five` corollaries): for every `2 ≤ k ≤ 7`, every `2k`-regular simple graph `G` on
  `2k + 4` vertices satisfies `GraphBound G k` (`graphThreshold G ≤ k`). The `K_3 ⊔ K_1` branch
  (`|U| = 4`) is ruled out by structural matching-swap laws (`no_top_a`, `no_top_B`, `Rd_mate`,
  `Q_mate`, `Rd_Q_killer`, one-way rank-gap laws `oneWay_kill*`, `oneWay_kill_wB*`, and
  `degQ_add_eU_le_of_Qnbr_pg`), sharpened mutual-bottom bounds (`degBot_of_Sgood` with `W2_out`
  cancellation and `degBot_at_Z`), exact mutual-bottom double-counting
  (`6k - 6 + ∑_{v ∈ M} degBot(v) = ∑_{v ∈ M} degQ(v) + 2|R_d|`), and case analysis on the
  zero-`B`-degree set `Z = {v ∈ M : N(v) ∩ {a, b, c} = ∅}` (`|Z| ∈ {0, 1, 2}`, reducing the
  `|Z| = 2` mated case to the non-mated case via a single `2`-mate-pair `Q`-swap). Sharp at
  `k = 1` via `K_3 ⊔ K_3` (`RoommatesGraph/DenseBound.lean`, `two_le_graphThreshold_twoTrianglesGraph`).
* `Roommates.graphBound_of_twoK_regular_even_card_le_add_four_le_seven` and
  `Roommates.graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_seven` (with `_le_six`
  and `_le_five` corollaries): every even-order `2k`-regular simple graph `G` with
  `|V(G)| ≤ 2k + 4` and `2 ≤ k ≤ 7` satisfies `GraphBound G k` (`graphThreshold G ≤ k`).

In particular, this settles all `6` cubic complements on `8` vertices (`k = 2`), all `21` on `10`
vertices (`k = 3`), all `94` on `12` vertices (`k = 4`), all `540` on `14` vertices (`k = 5`),
all `4,207` on `16` vertices (`k = 6`), and all `42,110` on `18` vertices (`k = 7`, complements
of the `41,301` connected + `809` disconnected `3`-regular `18`-vertex graphs), i.e. `46,978`
cubic complements in total, in pure Lean.
-/

namespace Roommates

section CubicComplementBound

variable {α : Type*} [Fintype α]

/-! ### Part 1: Matching patching, maximum-size `M_k`-matchings, and rank helpers -/

/-- Replace a matching `μ₀` on a `μ₀`-invariant subset `S` by an involution `g` preserving `S`. -/
private def patchMatching [DecidableEq α] (μ₀ : Matching α) (S : Finset α)
    (hS : ∀ x, x ∈ S ↔ μ₀.val x ∈ S)
    (g : α → α) (hg_inv : ∀ x ∈ S, g (g x) = x) (hg_mem : ∀ x ∈ S, g x ∈ S) : Matching α := by
  let f : α → α := fun x ↦ if x ∈ S then g x else μ₀.val x
  have hff : ∀ x, f (f x) = x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [f, if_pos hx, if_pos (hg_mem x hx), hg_inv x hx]
    · have hmx : μ₀.val x ∉ S := fun h ↦ hx ((hS x).mpr h)
      simp only [f, if_neg hx, if_neg hmx, μ₀.2 x]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

omit [Fintype α] in
private lemma patchMatching_of_mem [DecidableEq α] (μ₀ : Matching α) (S : Finset α)
    (hS : ∀ x, x ∈ S ↔ μ₀.val x ∈ S)
    (g : α → α) (hg_inv : ∀ x ∈ S, g (g x) = x) (hg_mem : ∀ x ∈ S, g x ∈ S)
    {x : α} (hx : x ∈ S) :
    (patchMatching μ₀ S hS g hg_inv hg_mem).val x = g x := by
  simp [patchMatching, hx]

omit [Fintype α] in
private lemma patchMatching_of_notMem [DecidableEq α] (μ₀ : Matching α) (S : Finset α)
    (hS : ∀ x, x ∈ S ↔ μ₀.val x ∈ S)
    (g : α → α) (hg_inv : ∀ x ∈ S, g (g x) = x) (hg_mem : ∀ x ∈ S, g x ∈ S)
    {x : α} (hx : x ∉ S) :
    (patchMatching μ₀ S hS g hg_inv hg_mem).val x = μ₀.val x := by
  simp [patchMatching, hx]

/-- Build an involution swapping two disjoint pairs `(a₁, b₁)` and `(a₂, b₂)`. -/
private def swap2 [DecidableEq α] (a₁ b₁ a₂ b₂ : α) : α → α :=
  Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂

/-- Build an involution swapping three disjoint pairs. -/
private def swap3 [DecidableEq α] (a₁ b₁ a₂ b₂ a₃ b₃ : α) : α → α :=
  Equiv.swap a₁ b₁ * (Equiv.swap a₂ b₂ * Equiv.swap a₃ b₃)

/-- Build an involution swapping four disjoint pairs. -/
private def swap4 [DecidableEq α] (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : α) : α → α :=
  Equiv.swap a₁ b₁ * (Equiv.swap a₂ b₂ * (Equiv.swap a₃ b₃ * Equiv.swap a₄ b₄))

/-- Build an involution swapping five disjoint pairs. -/
private def swap5 [DecidableEq α] (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ : α) : α → α :=
  Equiv.swap a₁ b₁ * (Equiv.swap a₂ b₂ * (Equiv.swap a₃ b₃ * (Equiv.swap a₄ b₄ * Equiv.swap a₅ b₅)))

omit [Fintype α] in
private lemma swap2_eval [DecidableEq α] {a₁ b₁ a₂ b₂ : α}
    (h13 : a₁ ≠ a₂) (h14 : a₁ ≠ b₂) (h23 : b₁ ≠ a₂) (h24 : b₁ ≠ b₂) :
    swap2 a₁ b₁ a₂ b₂ a₁ = b₁ ∧ swap2 a₁ b₁ a₂ b₂ b₁ = a₁ ∧
    swap2 a₁ b₁ a₂ b₂ a₂ = b₂ ∧ swap2 a₁ b₁ a₂ b₂ b₂ = a₂ := by
  simp only [swap2, Equiv.Perm.coe_mul, Function.comp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne h23 h24, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]

omit [Fintype α] in
private lemma swap3_eval [DecidableEq α] {a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h13 : a₁ ≠ a₂) (h14 : a₁ ≠ b₂) (h15 : a₁ ≠ a₃) (h16 : a₁ ≠ b₃)
    (h23 : b₁ ≠ a₂) (h24 : b₁ ≠ b₂) (h25 : b₁ ≠ a₃) (h26 : b₁ ≠ b₃)
    (h35 : a₂ ≠ a₃) (h36 : a₂ ≠ b₃) (h45 : b₂ ≠ a₃) (h46 : b₂ ≠ b₃) :
    swap3 a₁ b₁ a₂ b₂ a₃ b₃ a₁ = b₁ ∧ swap3 a₁ b₁ a₂ b₂ a₃ b₃ b₁ = a₁ ∧
    swap3 a₁ b₁ a₂ b₂ a₃ b₃ a₂ = b₂ ∧ swap3 a₁ b₁ a₂ b₂ a₃ b₃ b₂ = a₂ ∧
    swap3 a₁ b₁ a₂ b₂ a₃ b₃ a₃ = b₃ ∧ swap3 a₁ b₁ a₂ b₂ a₃ b₃ b₃ = a₃ := by
  simp only [swap3, Equiv.Perm.coe_mul, Function.comp_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne h15 h16, Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne h25 h26, Equiv.swap_apply_of_ne_of_ne h23 h24, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne h35 h36, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne h45 h46, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h36.symm h46.symm, Equiv.swap_apply_of_ne_of_ne h16.symm h26.symm]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h35.symm h45.symm, Equiv.swap_apply_of_ne_of_ne h15.symm h25.symm]

omit [Fintype α] in
private lemma swap4_eval [DecidableEq α] {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : α}
    (h13 : a₁ ≠ a₂) (h14 : a₁ ≠ b₂) (h15 : a₁ ≠ a₃) (h16 : a₁ ≠ b₃) (h17 : a₁ ≠ a₄) (h18 : a₁ ≠ b₄)
    (h23 : b₁ ≠ a₂) (h24 : b₁ ≠ b₂) (h25 : b₁ ≠ a₃) (h26 : b₁ ≠ b₃) (h27 : b₁ ≠ a₄) (h28 : b₁ ≠ b₄)
    (h35 : a₂ ≠ a₃) (h36 : a₂ ≠ b₃) (h37 : a₂ ≠ a₄) (h38 : a₂ ≠ b₄)
    (h45 : b₂ ≠ a₃) (h46 : b₂ ≠ b₃) (h47 : b₂ ≠ a₄) (h48 : b₂ ≠ b₄)
    (h57 : a₃ ≠ a₄) (h58 : a₃ ≠ b₄) (h67 : b₃ ≠ a₄) (h68 : b₃ ≠ b₄) :
    swap4 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₁ = b₁ ∧ swap4 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ b₁ = a₁ ∧
    swap4 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₂ = b₂ ∧ swap4 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ b₂ = a₂ ∧
    swap4 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₃ = b₃ ∧ swap4 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ b₃ = a₃ ∧
    swap4 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₄ = b₄ ∧ swap4 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ b₄ = a₄ := by
  simp only [swap4, Equiv.Perm.coe_mul, Function.comp_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne h17 h18, Equiv.swap_apply_of_ne_of_ne h15 h16, Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne h27 h28, Equiv.swap_apply_of_ne_of_ne h25 h26, Equiv.swap_apply_of_ne_of_ne h23 h24, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne h37 h38, Equiv.swap_apply_of_ne_of_ne h35 h36, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne h47 h48, Equiv.swap_apply_of_ne_of_ne h45 h46, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne h57 h58, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h36.symm h46.symm, Equiv.swap_apply_of_ne_of_ne h16.symm h26.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne h67 h68, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h35.symm h45.symm, Equiv.swap_apply_of_ne_of_ne h15.symm h25.symm]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h58.symm h68.symm, Equiv.swap_apply_of_ne_of_ne h38.symm h48.symm, Equiv.swap_apply_of_ne_of_ne h18.symm h28.symm]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h57.symm h67.symm, Equiv.swap_apply_of_ne_of_ne h37.symm h47.symm, Equiv.swap_apply_of_ne_of_ne h17.symm h27.symm]

omit [Fintype α] in
private lemma swap5_eval [DecidableEq α] {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ : α}
    (h13 : a₁ ≠ a₂) (h14 : a₁ ≠ b₂) (h15 : a₁ ≠ a₃) (h16 : a₁ ≠ b₃)
    (h17 : a₁ ≠ a₄) (h18 : a₁ ≠ b₄) (h19 : a₁ ≠ a₅) (h10 : a₁ ≠ b₅)
    (h23 : b₁ ≠ a₂) (h24 : b₁ ≠ b₂) (h25 : b₁ ≠ a₃) (h26 : b₁ ≠ b₃)
    (h27 : b₁ ≠ a₄) (h28 : b₁ ≠ b₄) (h29 : b₁ ≠ a₅) (h20 : b₁ ≠ b₅)
    (h35 : a₂ ≠ a₃) (h36 : a₂ ≠ b₃) (h37 : a₂ ≠ a₄) (h38 : a₂ ≠ b₄) (h39 : a₂ ≠ a₅) (h30 : a₂ ≠ b₅)
    (h45 : b₂ ≠ a₃) (h46 : b₂ ≠ b₃) (h47 : b₂ ≠ a₄) (h48 : b₂ ≠ b₄) (h49 : b₂ ≠ a₅) (h40 : b₂ ≠ b₅)
    (h57 : a₃ ≠ a₄) (h58 : a₃ ≠ b₄) (h59 : a₃ ≠ a₅) (h50 : a₃ ≠ b₅)
    (h67 : b₃ ≠ a₄) (h68 : b₃ ≠ b₄) (h69 : b₃ ≠ a₅) (h60 : b₃ ≠ b₅)
    (h79 : a₄ ≠ a₅) (h70 : a₄ ≠ b₅) (h89 : b₄ ≠ a₅) (h80 : b₄ ≠ b₅) :
    swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₁ = b₁ ∧ swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ b₁ = a₁ ∧
    swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₂ = b₂ ∧ swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ b₂ = a₂ ∧
    swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₃ = b₃ ∧ swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ b₃ = a₃ ∧
    swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₄ = b₄ ∧ swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ b₄ = a₄ ∧
    swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₅ = b₅ ∧ swap5 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ b₅ = a₅ := by
  simp only [swap5, Equiv.Perm.coe_mul, Function.comp_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne h19 h10, Equiv.swap_apply_of_ne_of_ne h17 h18,
      Equiv.swap_apply_of_ne_of_ne h15 h16, Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne h29 h20, Equiv.swap_apply_of_ne_of_ne h27 h28,
      Equiv.swap_apply_of_ne_of_ne h25 h26, Equiv.swap_apply_of_ne_of_ne h23 h24, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne h39 h30, Equiv.swap_apply_of_ne_of_ne h37 h38,
      Equiv.swap_apply_of_ne_of_ne h35 h36, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne h49 h40, Equiv.swap_apply_of_ne_of_ne h47 h48,
      Equiv.swap_apply_of_ne_of_ne h45 h46, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne h59 h50, Equiv.swap_apply_of_ne_of_ne h57 h58,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h36.symm h46.symm, Equiv.swap_apply_of_ne_of_ne h16.symm h26.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne h69 h60, Equiv.swap_apply_of_ne_of_ne h67 h68,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h35.symm h45.symm, Equiv.swap_apply_of_ne_of_ne h15.symm h25.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne h79 h70, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h58.symm h68.symm, Equiv.swap_apply_of_ne_of_ne h38.symm h48.symm,
      Equiv.swap_apply_of_ne_of_ne h18.symm h28.symm]
  · rw [Equiv.swap_apply_of_ne_of_ne h89 h80, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h57.symm h67.symm, Equiv.swap_apply_of_ne_of_ne h37.symm h47.symm,
      Equiv.swap_apply_of_ne_of_ne h17.symm h27.symm]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h70.symm h80.symm,
      Equiv.swap_apply_of_ne_of_ne h50.symm h60.symm, Equiv.swap_apply_of_ne_of_ne h30.symm h40.symm,
      Equiv.swap_apply_of_ne_of_ne h10.symm h20.symm]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h79.symm h89.symm,
      Equiv.swap_apply_of_ne_of_ne h59.symm h69.symm, Equiv.swap_apply_of_ne_of_ne h39.symm h49.symm,
      Equiv.swap_apply_of_ne_of_ne h19.symm h29.symm]

/-- A maximum-size mutual-top-`k` (`M_k`) matching. -/
def IsMaxCardGoodMatching [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧
  (∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k) ∧
  (∀ μ' : Matching α, IsAcceptable G μ' →
    (∀ x, μ'.val x ≠ x → p.rank x (μ'.val x) ≤ k) →
    (Finset.univ.filter fun x ↦ μ'.val x ≠ x).card ≤
      (Finset.univ.filter fun x ↦ μ.val x ≠ x).card)

/-- Every strict profile on a finite graph admits a maximum-size `M_k`-matching. -/
private lemma exists_maxCard_good_matching [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (p : GraphProfile G) (k : ℕ) :
    ∃ μ₀ : Matching α, IsMaxCardGoodMatching G p k μ₀ := by
  classical
  let Good : Matching α → Prop := fun μ ↦
    IsAcceptable G μ ∧ ∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k
  have hne : ((Finset.univ : Finset (Matching α)).filter Good).Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.2 ⟨Finset.mem_univ _, isAcceptable_emptyMatching G,
      fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀, hmax⟩ :=
    Finset.exists_max_image _ (fun μ : Matching α ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card) hne
  have hgood := (Finset.mem_filter.1 hμ₀).2
  exact ⟨μ₀, hgood.1, hgood.2, fun μ' h1 h2 ↦ hmax μ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)⟩

/-- Every maximum-size `M_k`-matching is a maximal `M_k`-matching (`IsMaxGoodMatching`). -/
private lemma isMaxGoodMatching_of_maxCard [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {p : GraphProfile G} {k : ℕ} {μ₀ : Matching α}
    (hmax : IsMaxCardGoodMatching G p k μ₀) : IsMaxGoodMatching G p k μ₀ := by
  refine ⟨hmax.1, hmax.2.1, fun u v hfu hfv huv ⟨hru, hrv⟩ ↦ ?_⟩
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let S : Finset α := {u, v}
  have hS : ∀ x, x ∈ S ↔ μ₀.val x ∈ S := by
    intro x
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hx | hx)
      · left; rw [hx, hfu]
      · right; rw [hx, hfv]
    · rintro (h | h)
      · left; have := μ₀.2 x; rw [h, hfu] at this; exact this.symm
      · right; have := μ₀.2 x; rw [h, hfv] at this; exact this.symm
  let μ' := patchMatching μ₀ S hS (Equiv.swap u v)
    (fun x _ ↦ Equiv.swap_apply_self u v x)
    (fun x hx ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx
      · right; rw [hx, Equiv.swap_apply_left]
      · left; rw [hx, Equiv.swap_apply_right])
  have hval_u : μ'.val u = v := by
    rw [patchMatching_of_mem (hx := by simp [S]), Equiv.swap_apply_left]
  have hval_v : μ'.val v = u := by
    rw [patchMatching_of_mem (hx := by simp [S]), Equiv.swap_apply_right]
  have hval_o : ∀ x, x ≠ u → x ≠ v → μ'.val x = μ₀.val x := fun x h1 h2 ↦
    patchMatching_of_notMem _ _ _ _ _ _ (by simp [S, h1, h2])
  have hacc' : IsAcceptable G μ' := by
    intro x
    by_cases hxu : x = u; · subst hxu; right; rw [hval_u]; exact huv
    by_cases hxv : x = v; · subst hxv; right; rw [hval_v]; exact huv.symm
    rw [hval_o x hxu hxv]; exact hmax.1 x
  have htop' : ∀ x, μ'.val x ≠ x → p.rank x (μ'.val x) ≤ k := by
    intro x hx
    by_cases hxu : x = u; · subst hxu; rw [hval_u]; exact hru
    by_cases hxv : x = v; · subst hxv; rw [hval_v]; exact hrv
    rw [hval_o x hxu hxv] at hx ⊢; exact hmax.2.1 x hx
  have hle := hmax.2.2 μ' hacc' htop'
  have hsub : (Finset.univ.filter fun x ↦ μ₀.val x ≠ x) ⊆
      (Finset.univ.filter fun x ↦ μ'.val x ≠ x) := by
    intro x hx
    have hxmv := (Finset.mem_filter.mp hx).2
    have hxu : x ≠ u := fun h ↦ hxmv (h ▸ hfu)
    have hxv : x ≠ v := fun h ↦ hxmv (h ▸ hfv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval_o x hxu hxv]; exact hxmv⟩
  have hu_in : u ∈ Finset.univ.filter fun x ↦ μ'.val x ≠ x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval_u]; exact huv_ne.symm⟩
  have hu_out : u ∉ Finset.univ.filter fun x ↦ μ₀.val x ≠ x :=
    fun h ↦ (Finset.mem_filter.mp h).2 hfu
  have hlt : (Finset.univ.filter fun x ↦ μ₀.val x ≠ x).card <
      (Finset.univ.filter fun x ↦ μ'.val x ≠ x).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hu_out (h ▸ hu_in)⟩)
  omega

/-- Replace matched edge `{u, v}` (`u = μ₀ v`) by an `M_k`-edge `{w, v}` where `w` is unmatched;
the resulting matching `μ₀'` has the same matched cardinality and is still maximum-size `M_k`. -/
private lemma swapOne_maxCard_good [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : ℕ} {μ₀ : Matching α}
    (hmax : IsMaxCardGoodMatching G p k μ₀) {w v : α}
    (hfw : μ₀.val w = w) (hv : μ₀.val v ≠ v)
    (hwv : G.Adj w v) (hrw : p.rank w v ≤ k) (hrv : p.rank v w ≤ k) :
    ∃ μ₀' : Matching α, IsMaxCardGoodMatching G p k μ₀' ∧
      (∀ z, μ₀'.val z = z ↔ (μ₀.val z = z ∧ z ≠ w) ∨ z = μ₀.val v) := by
  let u := μ₀.val v
  have hmu : μ₀.val u = v := μ₀.2 v
  have huv : u ≠ v := hv
  have hwu : w ≠ u := fun h ↦ by
    have h1 : μ₀.val w = v := h ▸ hmu
    rw [hfw] at h1
    exact huv (h.symm.trans h1)
  have hwv_ne : w ≠ v := G.ne_of_adj hwv
  let S : Finset α := {w, v, u}
  have hS : ∀ z, z ∈ S ↔ μ₀.val z ∈ S := by
    intro z
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hz | hz | hz)
      · left; rw [hz, hfw]
      · right; right; rw [hz]
      · right; left; rw [hz, hmu]
    · rintro (h | h | h)
      · left; have := μ₀.2 z; rw [h, hfw] at this; exact this.symm
      · right; right; have := μ₀.2 z; rw [h] at this; exact this.symm
      · right; left; have := μ₀.2 z; rw [h, hmu] at this; exact this.symm
  let μ₀' := patchMatching μ₀ S hS (Equiv.swap w v)
    (fun z _ ↦ Equiv.swap_apply_self w v z)
    (fun z hz ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with hz | hz | hz
      · right; left; rw [hz, Equiv.swap_apply_left]
      · left; rw [hz, Equiv.swap_apply_right]
      · right; right; rw [hz, Equiv.swap_apply_of_ne_of_ne hwu.symm huv])
  have hvw : μ₀'.val w = v := by
    rw [patchMatching_of_mem (hx := by simp [S]), Equiv.swap_apply_left]
  have hvv : μ₀'.val v = w := by
    rw [patchMatching_of_mem (hx := by simp [S]), Equiv.swap_apply_right]
  have hvu : μ₀'.val u = u := by
    rw [patchMatching_of_mem (hx := by simp [S]), Equiv.swap_apply_of_ne_of_ne hwu.symm huv]
  have hvo : ∀ z, z ≠ w → z ≠ v → z ≠ u → μ₀'.val z = μ₀.val z := fun z h1 h2 h3 ↦
    patchMatching_of_notMem _ _ _ _ _ _ (by simp [S, h1, h2, h3])
  have hacc' : IsAcceptable G μ₀' := by
    intro z
    by_cases h1 : z = w; · subst h1; right; rw [hvw]; exact hwv
    by_cases h2 : z = v; · subst h2; right; rw [hvv]; exact hwv.symm
    by_cases h3 : z = u; · subst h3; left; exact hvu
    rw [hvo z h1 h2 h3]; exact hmax.1 z
  have htop' : ∀ z, μ₀'.val z ≠ z → p.rank z (μ₀'.val z) ≤ k := by
    intro z hz
    by_cases h1 : z = w; · subst h1; rw [hvw]; exact hrw
    by_cases h2 : z = v; · subst h2; rw [hvv]; exact hrv
    by_cases h3 : z = u; · subst h3; exact absurd hvu hz
    rw [hvo z h1 h2 h3] at hz ⊢; exact hmax.2.1 z hz
  have hfix' : ∀ z, μ₀'.val z = z ↔ (μ₀.val z = z ∧ z ≠ w) ∨ z = u := by
    intro z
    by_cases h1 : z = w; · subst h1; simp [hvw, hwv_ne.symm, hwu]
    by_cases h2 : z = v; · subst h2; simp [hvv, hwv_ne, hv, huv.symm]
    by_cases h3 : z = u; · subst h3; simp [hvu]
    rw [hvo z h1 h2 h3]; simp [h1, h3]
  have hcard : (Finset.univ.filter fun z ↦ μ₀'.val z ≠ z).card =
      (Finset.univ.filter fun z ↦ μ₀.val z ≠ z).card := by
    have heqS : (Finset.univ.filter fun z ↦ μ₀'.val z ≠ z) =
        insert w ((Finset.univ.filter fun z ↦ μ₀.val z ≠ z).erase u) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
        ne_eq, hfix' z]
      by_cases h1 : z = w; · subst h1; simp [hwu]
      by_cases h3 : z = u; · subst h3; simp [hwu.symm]
      simp [h1, h3]
    have hu_in : u ∈ Finset.univ.filter fun z ↦ μ₀.val z ≠ z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ huv (h.symm.trans hmu)⟩
    have hw_not : w ∉ (Finset.univ.filter fun z ↦ μ₀.val z ≠ z).erase u :=
      fun h ↦ (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2 hfw
    rw [heqS, Finset.card_insert_of_notMem hw_not, Finset.card_erase_add_one hu_in]
  exact ⟨μ₀', ⟨hacc', htop', fun μ'' h1 h2 ↦ hcard ▸ hmax.2.2 μ'' h1 h2⟩, hfix'⟩

/-- Replace two disjoint matched edges `{x, y}` and `{z, w}` in a maximal `M_k`-matching `μ₀`
by two `M_k`-edges `{y, z}` and `{x, w}`; the resulting matching `μ₀'` is still a maximal
`M_k`-matching with the exact same fixed-point set. -/
private lemma swapTwo_maxGood [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : ℕ} {μ₀ : Matching α}
    (hmax : IsMaxGoodMatching G p k μ₀) {x y z w : α}
    (hy : μ₀.val x = y) (hw : μ₀.val z = w)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hyz_adj : G.Adj y z) (hryz : p.rank y z ≤ k) (hrzy : p.rank z y ≤ k)
    (hxw_adj : G.Adj x w) (hrxw : p.rank x w ≤ k) (hrwx : p.rank w x ≤ k) :
    ∃ μ₀' : Matching α, IsMaxGoodMatching G p k μ₀' ∧
      μ₀'.val x = w ∧ μ₀'.val w = x ∧ μ₀'.val y = z ∧ μ₀'.val z = y ∧
      (∀ v, v ≠ x → v ≠ y → v ≠ z → v ≠ w → μ₀'.val v = μ₀.val v) ∧
      (∀ v, μ₀'.val v = v ↔ μ₀.val v = v) := by
  have hyx : μ₀.val y = x := by rw [← hy, μ₀.2 x]
  have hwz : μ₀.val w = z := by rw [← hw, μ₀.2 z]
  let S : Finset α := {x, w, y, z}
  have hS : ∀ v, v ∈ S ↔ μ₀.val v ∈ S := by
    intro v
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hv | hv | hv | hv) <;> rw [hv]
      · right; right; left; exact hy
      · right; right; right; exact hwz
      · left; exact hyx
      · right; left; exact hw
    · rintro (h | h | h | h)
      · right; right; left; have := μ₀.2 v; rw [h, hy] at this; exact this.symm
      · right; right; right; have := μ₀.2 v; rw [h, hwz] at this; exact this.symm
      · left; have := μ₀.2 v; rw [h, hyx] at this; exact this.symm
      · right; left; have := μ₀.2 v; rw [h, hw] at this; exact this.symm
  obtain ⟨hgx, hgw, hgy, hgz⟩ := swap2_eval hxy hxz hyw.symm hzw.symm
  let μ₀' := patchMatching μ₀ S hS (swap2 x w y z)
    (fun v hv ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv | hv <;> rw [hv]
      · rw [hgx, hgw]
      · rw [hgw, hgx]
      · rw [hgy, hgz]
      · rw [hgz, hgy])
    (fun v hv ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with hv | hv | hv | hv <;> rw [hv]
      · right; left; exact hgx
      · left; exact hgw
      · right; right; right; exact hgy
      · right; right; left; exact hgz)
  have hvx : μ₀'.val x = w := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hvw : μ₀'.val w = x := by rw [patchMatching_of_mem (hx := by simp [S]), hgw]
  have hvy : μ₀'.val y = z := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hvz : μ₀'.val z = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgz]
  have hvo : ∀ v, v ≠ x → v ≠ y → v ≠ z → v ≠ w → μ₀'.val v = μ₀.val v := fun v h1 h2 h3 h4 ↦
    patchMatching_of_notMem _ _ _ _ _ _ (by simp [S, h1, h2, h3, h4])
  have hfix : ∀ v, μ₀'.val v = v ↔ μ₀.val v = v := by
    intro v
    by_cases h1 : v = x; · subst h1; simp [hvx, hy, hxw.symm, hxy.symm]
    by_cases h2 : v = y; · subst h2; simp [hvy, hyx, hyz.symm, hxy]
    by_cases h3 : v = z; · subst h3; simp [hvz, hw, hyz, hzw.symm]
    by_cases h4 : v = w; · subst h4; simp [hvw, hwz, hxw, hzw]
    rw [hvo v h1 h2 h3 h4]
  refine ⟨μ₀', ⟨?_, ?_, ?_⟩, hvx, hvw, hvy, hvz, hvo, hfix⟩
  · intro v
    by_cases h1 : v = x; · subst h1; right; rw [hvx]; exact hxw_adj
    by_cases h2 : v = y; · subst h2; right; rw [hvy]; exact hyz_adj
    by_cases h3 : v = z; · subst h3; right; rw [hvz]; exact hyz_adj.symm
    by_cases h4 : v = w; · subst h4; right; rw [hvw]; exact hxw_adj.symm
    rw [hvo v h1 h2 h3 h4]; exact hmax.1 v
  · intro v hv
    by_cases h1 : v = x; · subst h1; rw [hvx]; exact hrxw
    by_cases h2 : v = y; · subst h2; rw [hvy]; exact hryz
    by_cases h3 : v = z; · subst h3; rw [hvz]; exact hrzy
    by_cases h4 : v = w; · subst h4; rw [hvw]; exact hrwx
    rw [hvo v h1 h2 h3 h4] at hv ⊢; exact hmax.2.1 v hv
  · intro u v hfu hfv huv
    exact hmax.2.2 u v ((hfix u).mp hfu) ((hfix v).mp hfv) huv

/-- Any `k`-blocking pair of a perfect matching in a graph with `Δ(G) ≤ 2k` is an `M_k`-edge. -/
private lemma perfect_matching_blocker_is_mk {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    {μ : Matching α} (hacc : IsAcceptable G μ) (hpm : ∀ v, μ.val v ≠ v)
    {u v : α} (hblk : IsKBlockingPair G p.rank k μ u v) :
    p.rank u v ≤ k ∧ p.rank v u ≤ k := by
  obtain ⟨hadj, _, hu, hv⟩ := hblk
  have hu_adj : G.Adj u (μ.val u) := (hacc u).resolve_left (hpm u)
  have hv_adj : G.Adj v (μ.val v) := (hacc v).resolve_left (hpm v)
  have h1 := p.rank_le u (μ.val u) hu_adj
  have h2 := p.rank_le v (μ.val v) hv_adj
  have h3 := hdeg u
  have h4 := hdeg v
  omega

/-- Every vertex `v` with `k ≤ G.degree v` has exactly `k` neighbours of rank at most `k`. -/
private lemma card_rank_le_k [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (v : α) {k : ℕ} (hk : k ≤ G.degree v) :
    ((G.neighborFinset v).filter fun w ↦ p.rank v w ≤ k).card = k := by
  have hbij : Finset.image (fun w ↦ p.rank v w) ((G.neighborFinset v).filter fun w ↦ p.rank v w ≤ k) =
      Finset.Icc 1 k := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨w, ⟨hvw, hrw⟩, rfl⟩
      exact ⟨p.rank_pos v w hvw, hrw⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hvw, hrw⟩ := p.exists_rank_eq v h1 (le_trans h2 hk)
      exact ⟨w, ⟨hvw, hrw.le.trans h2⟩, hrw⟩
  have hinj : Set.InjOn (fun w ↦ p.rank v w)
      ((G.neighborFinset v).filter fun w ↦ p.rank v w ≤ k : Set α) := by
    intro w₁ hw₁ w₂ hw₂ heq
    exact p.rank_inj v w₁ w₂
      ((SimpleGraph.mem_neighborFinset G v w₁).mp (Finset.mem_filter.mp hw₁).1)
      ((SimpleGraph.mem_neighborFinset G v w₂).mp (Finset.mem_filter.mp hw₂).1) heq
  rw [← Finset.card_image_of_injOn hinj, hbij, Nat.card_Icc]; omega

/-- Every vertex `v` with `b ≤ G.degree v` and `a ≤ b` has exactly `b - a` neighbours with rank
in `(a, b]`. -/
private lemma card_rank_Ioc [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (v : α) {a b : ℕ} (hb : b ≤ G.degree v) :
    ((G.neighborFinset v).filter fun w ↦ a < p.rank v w ∧ p.rank v w ≤ b).card = b - a := by
  have hbij : Finset.image (fun w ↦ p.rank v w)
      ((G.neighborFinset v).filter fun w ↦ a < p.rank v w ∧ p.rank v w ≤ b) =
      Finset.Ioc a b := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_Ioc]
    constructor
    · rintro ⟨w, ⟨_, h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hvw, hrw⟩ := p.exists_rank_eq v (by omega) (le_trans h2 hb)
      exact ⟨w, ⟨hvw, hrw ▸ h1, hrw ▸ h2⟩, hrw⟩
  have hinj : Set.InjOn (fun w ↦ p.rank v w)
      ((G.neighborFinset v).filter fun w ↦ a < p.rank v w ∧ p.rank v w ≤ b : Set α) := by
    intro w₁ hw₁ w₂ hw₂ heq
    exact p.rank_inj v w₁ w₂
      ((SimpleGraph.mem_neighborFinset G v w₁).mp (Finset.mem_filter.mp hw₁).1)
      ((SimpleGraph.mem_neighborFinset G v w₂).mp (Finset.mem_filter.mp hw₂).1) heq
  rw [← Finset.card_image_of_injOn hinj, hbij, Nat.card_Ioc]

/-- Upper bound on the number of neighbours of `v` whose rank is at most `t`. -/
private lemma card_rank_le_bound [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (v : α) (t : ℕ) :
    ((G.neighborFinset v).filter fun w ↦ p.rank v w ≤ t).card ≤ t := by
  have hsub : Finset.image (fun w ↦ p.rank v w)
      ((G.neighborFinset v).filter fun w ↦ p.rank v w ≤ t) ⊆ Finset.Icc 1 t := by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Icc.mpr ⟨p.rank_pos v w
      ((SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_filter.mp hw).1),
      (Finset.mem_filter.mp hw).2⟩
  have hinj : Set.InjOn (fun w ↦ p.rank v w)
      ((G.neighborFinset v).filter fun w ↦ p.rank v w ≤ t : Set α) := by
    intro w₁ hw₁ w₂ hw₂ heq
    exact p.rank_inj v w₁ w₂
      ((SimpleGraph.mem_neighborFinset G v w₁).mp (Finset.mem_filter.mp hw₁).1)
      ((SimpleGraph.mem_neighborFinset G v w₂).mp (Finset.mem_filter.mp hw₂).1) heq
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hle
  omega

/-- If `w` is a neighbour of `v` with `p.rank v w + k ≤ p.rank v u` for every `u` in a nonempty
subset `S ⊆ G.neighborFinset v`, then `p.rank v w + S.card + k ≤ G.degree v + 1`. -/
private lemma rank_add_card_le_of_le_all [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (v w : α) {k : ℕ} {S : Finset α}
    (hS : S ⊆ G.neighborFinset v) (hne : S.Nonempty)
    (hall : ∀ u ∈ S, p.rank v w + k ≤ p.rank v u) :
    p.rank v w + S.card + k ≤ G.degree v + 1 := by
  have hsub : Finset.image (fun u ↦ p.rank v u) S ⊆ Finset.Icc (p.rank v w + k) (G.degree v) := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Icc.mpr ⟨hall u hu, p.rank_le v u ((SimpleGraph.mem_neighborFinset G v u).mp (hS hu))⟩
  have hinj : Set.InjOn (fun u ↦ p.rank v u) (S : Set α) := by
    intro u₁ hu₁ u₂ hu₂ heq
    exact p.rank_inj v u₁ u₂
      ((SimpleGraph.mem_neighborFinset G v u₁).mp (hS hu₁))
      ((SimpleGraph.mem_neighborFinset G v u₂).mp (hS hu₂)) heq
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hle
  obtain ⟨u, hu⟩ := hne
  have h1 := hall u hu
  have h2 := p.rank_le v u ((SimpleGraph.mem_neighborFinset G v u).mp (hS hu))
  omega

/-! ### Part 2: Elimination of `K_3 ⊔ K_3` for `2 ≤ k ≤ 8` (`9 ≤ k`) -/

/-- On a triangle `{a, b, c}` (`1 ≤ k`), either `{a, b, c}` is a cyclic 3-party (in one of the two
orientations), or some vertex does not `k`-block the edge between the other two. -/
private lemma triangle_cyclic_or_unblocked {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    {a b c : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (p.rank a b = 1 ∧ p.rank b c = 1 ∧ p.rank c a = 1 ∧
      p.rank a c = k + 1 ∧ p.rank b a = k + 1 ∧ p.rank c b = k + 1) ∨
    (p.rank a c = 1 ∧ p.rank c b = 1 ∧ p.rank b a = 1 ∧
      p.rank a b = k + 1 ∧ p.rank c a = k + 1 ∧ p.rank b c = k + 1) ∨
    (∃ u v w : α,
      ((u = a ∧ v = b ∧ w = c) ∨ (u = b ∧ v = c ∧ w = a) ∨ (u = c ∧ v = a ∧ w = b)) ∧
      ¬(p.rank u v ≤ k + 1 ∧ p.rank v u + k ≤ p.rank v w) ∧
      ¬(p.rank u w ≤ k + 1 ∧ p.rank w u + k ≤ p.rank w v)) := by
  by_cases ha : (p.rank a b ≤ k + 1 ∧ p.rank b a + k ≤ p.rank b c) ∨
      (p.rank a c ≤ k + 1 ∧ p.rank c a + k ≤ p.rank c b)
  · by_cases hb : (p.rank b c ≤ k + 1 ∧ p.rank c b + k ≤ p.rank c a) ∨
        (p.rank b a ≤ k + 1 ∧ p.rank a b + k ≤ p.rank a c)
    · by_cases hc : (p.rank c a ≤ k + 1 ∧ p.rank a c + k ≤ p.rank a b) ∨
          (p.rank c b ≤ k + 1 ∧ p.rank b c + k ≤ p.rank b a)
      · have h1 := p.rank_pos a b hab; have h2 := p.rank_pos a c hca.symm
        have h3 := p.rank_pos b c hbc; have h4 := p.rank_pos b a hab.symm
        have h5 := p.rank_pos c a hca; have h6 := p.rank_pos c b hbc.symm
        rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
        rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
        rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · right; left; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · left; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · push_neg at hc
        right; right; exact ⟨c, a, b, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩),
          fun ⟨h1, h2⟩ ↦ absurd h2 (not_le.mpr (hc.1 h1)),
          fun ⟨h1, h2⟩ ↦ absurd h2 (not_le.mpr (hc.2 h1))⟩
    · push_neg at hb
      right; right; exact ⟨b, c, a, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩),
        fun ⟨h1, h2⟩ ↦ absurd h2 (not_le.mpr (hb.1 h1)),
        fun ⟨h1, h2⟩ ↦ absurd h2 (not_le.mpr (hb.2 h1))⟩
  · push_neg at ha
    right; right; exact ⟨a, b, c, Or.inl ⟨rfl, rfl, rfl⟩,
      fun ⟨h1, h2⟩ ↦ absurd h2 (not_le.mpr (ha.1 h1)),
      fun ⟨h1, h2⟩ ↦ absurd h2 (not_le.mpr (ha.2 h1))⟩

/-- Core swap for `K_3 ⊔ K_3`: given a cyclic triangle `(p₁, p₂, p₃)` and the opposite triangle
`(q₁, q₂, q₃)` forming `U`, with no cross-`M_k` edges between `U` and `M = V \ U`, no `u ∈ M`
can rank either `p₁` or `q₁` in its top `k`. -/
private lemma k3k3_no_top_core [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (hreg : ∀ v, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {p₁ p₂ p₃ q₁ q₂ q₃ u : α}
    (hUp : (Finset.univ.filter fun w ↦ μ₀.val w = w) = {p₁, p₂, p₃, q₁, q₂, q₃})
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    (hq12 : q₁ ≠ q₂) (hq13 : q₁ ≠ q₃) (hq23 : q₂ ≠ q₃)
    (hpq11 : p₁ ≠ q₁) (hpq12 : p₁ ≠ q₂) (hpq13 : p₁ ≠ q₃)
    (hpq21 : p₂ ≠ q₁) (hpq22 : p₂ ≠ q₂) (hpq23 : p₂ ≠ q₃)
    (hpq31 : p₃ ≠ q₁) (hpq32 : p₃ ≠ q₂) (hpq33 : p₃ ≠ q₃)
    (hp23_a : G.Adj p₂ p₃) (hq23_a : G.Adj q₂ q₃) (hp31_a : G.Adj p₃ p₁)
    (hnpq11 : ¬G.Adj p₁ q₁) (hnpq12 : ¬G.Adj p₁ q₂) (hnpq13 : ¬G.Adj p₁ q₃)
    (hr23 : p.rank p₂ p₃ = 1) (hr31 : p.rank p₃ p₁ = 1)
    (hr32 : p.rank p₃ p₂ = k + 1) (hr13 : p.rank p₁ p₃ = k + 1)
    (hall_adj : ∀ w, μ₀.val w = w → ∀ z, μ₀.val z ≠ z → G.Adj w z)
    (hno_cross : ∀ w, μ₀.val w = w → ∀ z, μ₀.val z ≠ z → ¬(p.rank w z ≤ k ∧ p.rank z w ≤ k))
    (hk1 : 1 ≤ k) (hu_mv : μ₀.val u ≠ u) (htop : p.rank u p₁ ≤ k ∨ p.rank u q₁ ≤ k) : False := by
  let U : Finset α := Finset.univ.filter fun w ↦ μ₀.val w = w
  have hUp' : U = {p₁, p₂, p₃, q₁, q₂, q₃} := hUp
  have hfixU : ∀ w ∈ U, μ₀.val w = w := fun w hw ↦ (Finset.mem_filter.mp hw).2
  have hp1U : p₁ ∈ U := hUp' ▸ by simp
  have hp2U : p₂ ∈ U := hUp' ▸ by simp
  have hp3U : p₃ ∈ U := hUp' ▸ by simp
  have hq1U : q₁ ∈ U := hUp' ▸ by simp
  have hq2U : q₂ ∈ U := hUp' ▸ by simp
  have hq3U : q₃ ∈ U := hUp' ▸ by simp
  have hfp1_0 := hfixU p₁ hp1U; have hfp2_0 := hfixU p₂ hp2U; have hfp3_0 := hfixU p₃ hp3U
  have hfq1_0 := hfixU q₁ hq1U; have hfq2_0 := hfixU q₂ hq2U; have hfq3_0 := hfixU q₃ hq3U
  let v := μ₀.val u
  have hmv : μ₀.val v = u := μ₀.2 u
  have hv_mv : μ₀.val v ≠ v := fun h ↦ hu_mv (h.symm.trans hmv)
  have hne_U : ∀ t, μ₀.val t = t → t ≠ u ∧ t ≠ v := fun t ht ↦
    ⟨fun h ↦ hu_mv (h ▸ ht), fun h ↦ hv_mv (h ▸ ht)⟩
  have hex_pair : ∃ r₁ r₂ : α, ((r₁ = u ∧ r₂ = v) ∨ (r₁ = v ∧ r₂ = u)) ∧
      μ₀.val r₁ = r₂ ∧ μ₀.val r₂ = r₁ ∧ μ₀.val r₁ ≠ r₁ ∧ μ₀.val r₂ ≠ r₂ ∧ r₁ ≠ r₂ ∧
      ((r₁ = u ∧ p.rank u p₁ ≤ k) ∨ (r₂ = u ∧ p.rank u q₁ ≤ k)) := by
    rcases htop with h1 | h2
    · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, rfl, hmv, hu_mv, hv_mv, hu_mv.symm, Or.inl ⟨rfl, h1⟩⟩
    · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, hmv, rfl, hv_mv, hu_mv, hu_mv, Or.inr ⟨rfl, h2⟩⟩
  obtain ⟨r₁, r₂, hrr, hμr1, hμr2, hr1_mv, hr2_mv, hr12, hu_sh⟩ := hex_pair
  have hne_r : ∀ t, μ₀.val t = t → t ≠ r₁ ∧ t ≠ r₂ := fun t ht ↦
    ⟨fun h ↦ hr1_mv (h ▸ ht), fun h ↦ hr2_mv (h ▸ ht)⟩
  have hp1_r1 := (hne_r p₁ hfp1_0).1; have hp1_r2 := (hne_r p₁ hfp1_0).2
  have hp2_r1 := (hne_r p₂ hfp2_0).1; have hp2_r2 := (hne_r p₂ hfp2_0).2
  have hp3_r1 := (hne_r p₃ hfp3_0).1; have hp3_r2 := (hne_r p₃ hfp3_0).2
  have hq1_r1 := (hne_r q₁ hfq1_0).1; have hq1_r2 := (hne_r q₁ hfq1_0).2
  have hq2_r1 := (hne_r q₂ hfq2_0).1; have hq2_r2 := (hne_r q₂ hfq2_0).2
  have hq3_r1 := (hne_r q₃ hfq3_0).1; have hq3_r2 := (hne_r q₃ hfq3_0).2
  let S : Finset α := {p₁, r₁, p₂, p₃, q₁, r₂, q₂, q₃}
  have hS : ∀ t, t ∈ S ↔ μ₀.val t ∈ S := by
    intro t
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (ht | ht | ht | ht | ht | ht | ht | ht) <;> rw [ht]
      · simp [hfp1_0]
      · simp [hμr1]
      · simp [hfp2_0]
      · simp [hfp3_0]
      · simp [hfq1_0]
      · simp [hμr2]
      · simp [hfq2_0]
      · simp [hfq3_0]
    · rintro (h | h | h | h | h | h | h | h)
      · have := μ₀.2 t; rw [h, hfp1_0] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hμr1] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfp2_0] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfp3_0] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfq1_0] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hμr2] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfq2_0] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfq3_0] at this; simp [this.symm]
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩ := swap4_eval
    hp12 hp13 hpq11 hp1_r2 hpq12 hpq13
    hp2_r1.symm hp3_r1.symm hq1_r1.symm hr12 hq2_r1.symm hq3_r1.symm
    hpq21 hp2_r2 hpq22 hpq23
    hpq31 hp3_r2 hpq32 hpq33
    hq12 hq13 hq2_r2.symm hq3_r2.symm
  let μ := patchMatching μ₀ S hS (swap4 p₁ r₁ p₂ p₃ q₁ r₂ q₂ q₃)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hg1, hg2]
      · rw [hg2, hg1]
      · rw [hg3, hg4]
      · rw [hg4, hg3]
      · rw [hg5, hg6]
      · rw [hg6, hg5]
      · rw [hg7, hg8]
      · rw [hg8, hg7])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hg1]; simp
      · rw [hg2]; simp
      · rw [hg3]; simp
      · rw [hg4]; simp
      · rw [hg5]; simp
      · rw [hg6]; simp
      · rw [hg7]; simp
      · rw [hg8]; simp)
  have hfp1 : μ.val p₁ = r₁ := by rw [patchMatching_of_mem (hx := by simp [S]), hg1]
  have hfr1 : μ.val r₁ = p₁ := by rw [patchMatching_of_mem (hx := by simp [S]), hg2]
  have hfp2 : μ.val p₂ = p₃ := by rw [patchMatching_of_mem (hx := by simp [S]), hg3]
  have hfp3 : μ.val p₃ = p₂ := by rw [patchMatching_of_mem (hx := by simp [S]), hg4]
  have hfq1 : μ.val q₁ = r₂ := by rw [patchMatching_of_mem (hx := by simp [S]), hg5]
  have hfr2 : μ.val r₂ = q₁ := by rw [patchMatching_of_mem (hx := by simp [S]), hg6]
  have hfq2 : μ.val q₂ = q₃ := by rw [patchMatching_of_mem (hx := by simp [S]), hg7]
  have hfq3 : μ.val q₃ = q₂ := by rw [patchMatching_of_mem (hx := by simp [S]), hg8]
  have hfo : ∀ t, t ∉ S → μ.val t = μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → μ₀.val t ≠ t := by
    intro t htS hfix
    have htU : t ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
    rw [hUp'] at htU; simp only [Finset.mem_insert, Finset.mem_singleton] at htU
    apply htS; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases htU with h | h | h | h | h | h <;> simp [h]
  have hpm : ∀ t, μ.val t ≠ t := by
    intro t
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hfp1]; exact hp1_r1.symm
      · rw [hfr1]; exact hp1_r1
      · rw [hfp2]; exact hp23.symm
      · rw [hfp3]; exact hp23
      · rw [hfq1]; exact hq1_r2.symm
      · rw [hfr2]; exact hq1_r2
      · rw [hfq2]; exact hq23.symm
      · rw [hfq3]; exact hq23
    · rw [hfo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := by
    intro t
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · right; rw [hfp1]; exact hall_adj p₁ hfp1_0 r₁ hr1_mv
      · right; rw [hfr1]; exact (hall_adj p₁ hfp1_0 r₁ hr1_mv).symm
      · right; rw [hfp2]; exact hp23_a
      · right; rw [hfp3]; exact hp23_a.symm
      · right; rw [hfq1]; exact hall_adj q₁ hfq1_0 r₂ hr2_mv
      · right; rw [hfr2]; exact (hall_adj q₁ hfq1_0 r₂ hr2_mv).symm
      · right; rw [hfq2]; exact hq23_a
      · right; rw [hfq3]; exact hq23_a.symm
    · rw [hfo t htS]; exact hmax.1 t
  apply hno μ
  refine ⟨hacc, fun s₁ s₂ hblk ↦ ?_⟩
  obtain ⟨hadj, hne_m, hs1, hs2⟩ := hblk
  have hdeg_le : ∀ w, G.degree w ≤ 2 * k := fun w ↦ (hreg w).le
  have hmk := perfect_matching_blocker_is_mk p hdeg_le hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hnot_p3 : ∀ t, G.Adj p₃ t → p.rank p₃ t + k ≤ p.rank p₃ (μ.val p₃) →
      p.rank t p₃ + k ≤ p.rank t (μ.val t) → False := by
    intro t h3t hg3 hgt
    rw [hfp3, hr32] at hg3
    have hpos := p.rank_pos p₃ t h3t
    have hteq : t = p₁ := p.rank_inj p₃ t p₁ h3t hp31_a (by omega)
    rw [hteq, hfp1, hr13] at hgt
    have hle := p.rank_le p₁ r₁ (hall_adj p₁ hfp1_0 r₁ hr1_mv)
    have hdeg1 := hreg p₁
    omega
  have hin_act : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) →
      t = p₁ ∨ t = q₁ ∨ t = q₂ ∨ t = q₃ ∨ t = v := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hklt : k < p.rank t (μ.val t) := by omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht
      · exact Or.inl ht
      · rw [ht, hfr1] at hklt
        rcases hrr with ⟨hr1u, hr2v⟩ | ⟨hr1v, hr2u⟩
        · rcases hu_sh with ⟨_, hru1⟩ | ⟨huv', _⟩
          · rw [hr1u] at hklt; omega
          · exfalso; exact hr12 (hr1u.trans huv'.symm)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (ht.trans hr1v))))
      · rw [ht, hfp2, hr23] at hklt; omega
      · rw [ht] at hts hgt hgs; exact absurd hgs (fun h ↦ hnot_p3 s hts hgt h)
      · exact Or.inr (Or.inl ht)
      · rw [ht, hfr2] at hklt
        rcases hrr with ⟨hr1u, hr2v⟩ | ⟨hr1v, hr2u⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (ht.trans hr2v))))
        · rcases hu_sh with ⟨huv', _⟩ | ⟨_, hru2⟩
          · exfalso; exact hr12 (huv'.trans hr2u.symm)
          · rw [hr2u] at hklt; omega
      · exact Or.inr (Or.inr (Or.inl ht))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
    · rw [hfo t htS] at hklt
      have := hmax.2.1 t (hnotS_mv t htS)
      omega
  have hs1_in := hin_act s₁ s₂ hadj hs1 hs2
  have hs2_in := hin_act s₂ s₁ hadj.symm hs2 hs1
  rcases hs1_in with h1 | h1 | h1 | h1 | h1 <;>
  rcases hs2_in with h2 | h2 | h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hmk
  · exact G.loopless _ hadj
  · exact hnpq11 hadj
  · exact hnpq12 hadj
  · exact hnpq13 hadj
  · exact hno_cross p₁ hfp1_0 v hv_mv hmk
  · exact hnpq11 hadj.symm
  · exact G.loopless _ hadj
  · exact hmax.2.2 q₁ q₂ hfq1_0 hfq2_0 hadj hmk
  · exact hmax.2.2 q₁ q₃ hfq1_0 hfq3_0 hadj hmk
  · exact hno_cross q₁ hfq1_0 v hv_mv hmk
  · exact hnpq12 hadj.symm
  · exact hmax.2.2 q₂ q₁ hfq2_0 hfq1_0 hadj hmk
  · exact G.loopless _ hadj
  · exact hmax.2.2 q₂ q₃ hfq2_0 hfq3_0 hadj hmk
  · exact hno_cross q₂ hfq2_0 v hv_mv hmk
  · exact hnpq13 hadj.symm
  · exact hmax.2.2 q₃ q₁ hfq3_0 hfq1_0 hadj hmk
  · exact hmax.2.2 q₃ q₂ hfq3_0 hfq2_0 hadj hmk
  · exact G.loopless _ hadj
  · exact hno_cross q₃ hfq3_0 v hv_mv hmk
  · exact hno_cross p₁ hfp1_0 v hv_mv ⟨hmk.2, hmk.1⟩
  · exact hno_cross q₁ hfq1_0 v hv_mv ⟨hmk.2, hmk.1⟩
  · exact hno_cross q₂ hfq2_0 v hv_mv ⟨hmk.2, hmk.1⟩
  · exact hno_cross q₃ hfq3_0 v hv_mv ⟨hmk.2, hmk.1⟩
  · exact G.loopless _ hadj

omit [Fintype α] in
private lemma finset6_rotL [DecidableEq α] (a b c x y z : α) :
    ({a, b, c, x, y, z} : Finset α) = {b, c, a, x, y, z} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype α] in
private lemma finset6_rotR [DecidableEq α] (a b c x y z : α) :
    ({a, b, c, x, y, z} : Finset α) = {a, b, c, y, z, x} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype α] in
private lemma finset6_swap23 [DecidableEq α] (a b c x y z : α) :
    ({a, b, c, x, y, z} : Finset α) = {a, c, b, x, y, z} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype α] in
private lemma finset6_swapTri [DecidableEq α] (a b c x y z : α) :
    ({a, b, c, x, y, z} : Finset α) = {x, y, z, a, b, c} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

omit [Fintype α] in
private lemma finset6_swap56 [DecidableEq α] (a b c x y z : α) :
    ({a, b, c, x, y, z} : Finset α) = {a, b, c, x, z, y} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Auxiliary lemma for `k3k3_forces_ge_six`: if neither triangle of `U = {p₁,p₂,p₃} ⊔ {q₁,q₂,q₃}`
is a cyclic 3-party, matching `{p₂,p₃}` and `{q₂,q₃}` on top of `μ₀` is `k`-stable. -/
private lemma k3k3_not_both_unblocked [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (hreg : ∀ v : α, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {p₁ p₂ p₃ q₁ q₂ q₃ : α}
    (hUpq : (Finset.univ.filter fun w ↦ μ₀.val w = w) = {p₁, p₂, p₃, q₁, q₂, q₃})
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hq12 : q₁ ≠ q₂) (hq13 : q₁ ≠ q₃)
    (hp23_a : G.Adj p₂ p₃) (hq23_a : G.Adj q₂ q₃)
    (hdisj_pq : ∀ s ∈ ({p₁, p₂, p₃} : Finset α), ∀ t ∈ ({q₁, q₂, q₃} : Finset α),
      s ≠ t ∧ ¬G.Adj s t)
    (hnp12 : ¬(p.rank p₁ p₂ ≤ k + 1 ∧ p.rank p₂ p₁ + k ≤ p.rank p₂ p₃))
    (hnp13 : ¬(p.rank p₁ p₃ ≤ k + 1 ∧ p.rank p₃ p₁ + k ≤ p.rank p₃ p₂))
    (hnq12 : ¬(p.rank q₁ q₂ ≤ k + 1 ∧ p.rank q₂ q₁ + k ≤ p.rank q₂ q₃))
    (hnq13 : ¬(p.rank q₁ q₃ ≤ k + 1 ∧ p.rank q₃ q₁ + k ≤ p.rank q₃ q₂)) : False := by
  let U : Finset α := Finset.univ.filter fun w ↦ μ₀.val w = w
  have hUpq' : U = {p₁, p₂, p₃, q₁, q₂, q₃} := hUpq
  have hfixU : ∀ w ∈ U, μ₀.val w = w := fun w hw ↦ (Finset.mem_filter.mp hw).2
  have hp1U : p₁ ∈ U := hUpq' ▸ by simp
  have hp2U : p₂ ∈ U := hUpq' ▸ by simp
  have hp3U : p₃ ∈ U := hUpq' ▸ by simp
  have hq1U : q₁ ∈ U := hUpq' ▸ by simp
  have hq2U : q₂ ∈ U := hUpq' ▸ by simp
  have hq3U : q₃ ∈ U := hUpq' ▸ by simp
  have hp2q2 : p₂ ≠ q₂ := (hdisj_pq p₂ (by simp) q₂ (by simp)).1
  have hp2q3 : p₂ ≠ q₃ := (hdisj_pq p₂ (by simp) q₃ (by simp)).1
  have hp3q2 : p₃ ≠ q₂ := (hdisj_pq p₃ (by simp) q₂ (by simp)).1
  have hp3q3 : p₃ ≠ q₃ := (hdisj_pq p₃ (by simp) q₃ (by simp)).1
  let S : Finset α := {p₂, p₃, q₂, q₃}
  have hS : ∀ t, t ∈ S ↔ μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (ht | ht | ht | ht) <;> rw [ht]
      · simp [hfixU p₂ hp2U]
      · simp [hfixU p₃ hp3U]
      · simp [hfixU q₂ hq2U]
      · simp [hfixU q₃ hq3U]
    · rintro (h | h | h | h)
      · have := μ₀.2 t; rw [h, hfixU p₂ hp2U] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfixU p₃ hp3U] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfixU q₂ hq2U] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfixU q₃ hq3U] at this; simp [this.symm]
  obtain ⟨hg1, hg2, hg3, hg4⟩ := swap2_eval hp2q2 hp2q3 hp3q2 hp3q3
  let μ := patchMatching μ₀ S hS (swap2 p₂ p₃ q₂ q₃)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht | ht <;> rw [ht]
      · rw [hg1, hg2]
      · rw [hg2, hg1]
      · rw [hg3, hg4]
      · rw [hg4, hg3])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with ht | ht | ht | ht <;> rw [ht]
      · rw [hg1]; simp
      · rw [hg2]; simp
      · rw [hg3]; simp
      · rw [hg4]; simp)
  have hfp2 : μ.val p₂ = p₃ := by rw [patchMatching_of_mem (hx := by simp [S]), hg1]
  have hfp3 : μ.val p₃ = p₂ := by rw [patchMatching_of_mem (hx := by simp [S]), hg2]
  have hfq2 : μ.val q₂ = q₃ := by rw [patchMatching_of_mem (hx := by simp [S]), hg3]
  have hfq3 : μ.val q₃ = q₂ := by rw [patchMatching_of_mem (hx := by simp [S]), hg4]
  have hfo : ∀ t, t ∉ S → μ.val t = μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hfp1 : μ.val p₁ = p₁ := by
    rw [hfo p₁ (by simp [S, hp12, hp13, (hdisj_pq p₁ (by simp) q₂ (by simp)).1,
      (hdisj_pq p₁ (by simp) q₃ (by simp)).1]), hfixU p₁ hp1U]
  have hfq1 : μ.val q₁ = q₁ := by
    rw [hfo q₁ (by simp [S, (hdisj_pq p₂ (by simp) q₁ (by simp)).1.symm,
      (hdisj_pq p₃ (by simp) q₁ (by simp)).1.symm, hq12, hq13]), hfixU q₁ hq1U]
  have hacc : IsAcceptable G μ := by
    intro t
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht <;> rw [ht]
      · right; rw [hfp2]; exact hp23_a
      · right; rw [hfp3]; exact hp23_a.symm
      · right; rw [hfq2]; exact hq23_a
      · right; rw [hfq3]; exact hq23_a.symm
    · rw [hfo t htS]; exact hmax.1 t
  apply hno μ
  refine ⟨hacc, fun s₁ s₂ ⟨hadj, hne_m, hs1, hs2⟩ ↦ ?_⟩
  have hs_in_U : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) → t ∈ U := by
    intro t s hts hg
    by_contra htU
    have ht_mv : μ₀.val t ≠ t := fun hf ↦ htU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    have htS : t ∉ S := fun ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h | h <;> rw [h] at htU <;> exact htU (by assumption)
    rw [hfo t htS] at hg
    have := hmax.2.1 t ht_mv
    have := p.rank_pos t s hts
    omega
  have hs1U := hs_in_U s₁ s₂ hadj hs1
  have hs2U := hs_in_U s₂ s₁ hadj.symm hs2
  rw [hUpq'] at hs1U hs2U
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs1U hs2U
  rcases hs1U with h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases hs2U with h2 | h2 | h2 | h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hne_m hs1 hs2
  · exact G.loopless _ hadj
  · rw [hfp1, p.rank_self, hreg p₁] at hs1; rw [hfp2] at hs2
    exact hnp12 ⟨by omega, hs2⟩
  · rw [hfp1, p.rank_self, hreg p₁] at hs1; rw [hfp3] at hs2
    exact hnp13 ⟨by omega, hs2⟩
  · exact (hdisj_pq p₁ (by simp) q₁ (by simp)).2 hadj
  · exact (hdisj_pq p₁ (by simp) q₂ (by simp)).2 hadj
  · exact (hdisj_pq p₁ (by simp) q₃ (by simp)).2 hadj
  · rw [hfp2] at hs1; rw [hfp1, p.rank_self, hreg p₁] at hs2
    exact hnp12 ⟨by omega, hs1⟩
  · exact G.loopless _ hadj
  · exact hne_m hfp2
  · exact (hdisj_pq p₂ (by simp) q₁ (by simp)).2 hadj
  · exact (hdisj_pq p₂ (by simp) q₂ (by simp)).2 hadj
  · exact (hdisj_pq p₂ (by simp) q₃ (by simp)).2 hadj
  · rw [hfp3] at hs1; rw [hfp1, p.rank_self, hreg p₁] at hs2
    exact hnp13 ⟨by omega, hs1⟩
  · exact hne_m hfp3
  · exact G.loopless _ hadj
  · exact (hdisj_pq p₃ (by simp) q₁ (by simp)).2 hadj
  · exact (hdisj_pq p₃ (by simp) q₂ (by simp)).2 hadj
  · exact (hdisj_pq p₃ (by simp) q₃ (by simp)).2 hadj
  · exact (hdisj_pq p₁ (by simp) q₁ (by simp)).2 hadj.symm
  · exact (hdisj_pq p₂ (by simp) q₁ (by simp)).2 hadj.symm
  · exact (hdisj_pq p₃ (by simp) q₁ (by simp)).2 hadj.symm
  · exact G.loopless _ hadj
  · rw [hfq1, p.rank_self, hreg q₁] at hs1; rw [hfq2] at hs2
    exact hnq12 ⟨by omega, hs2⟩
  · rw [hfq1, p.rank_self, hreg q₁] at hs1; rw [hfq3] at hs2
    exact hnq13 ⟨by omega, hs2⟩
  · exact (hdisj_pq p₁ (by simp) q₂ (by simp)).2 hadj.symm
  · exact (hdisj_pq p₂ (by simp) q₂ (by simp)).2 hadj.symm
  · exact (hdisj_pq p₃ (by simp) q₂ (by simp)).2 hadj.symm
  · rw [hfq2] at hs1; rw [hfq1, p.rank_self, hreg q₁] at hs2
    exact hnq12 ⟨by omega, hs1⟩
  · exact G.loopless _ hadj
  · exact hne_m hfq2
  · exact (hdisj_pq p₁ (by simp) q₃ (by simp)).2 hadj.symm
  · exact (hdisj_pq p₂ (by simp) q₃ (by simp)).2 hadj.symm
  · exact (hdisj_pq p₃ (by simp) q₃ (by simp)).2 hadj.symm
  · rw [hfq3] at hs1; rw [hfq1, p.rank_self, hreg q₁] at hs2
    exact hnq13 ⟨by omega, hs1⟩
  · exact hne_m hfq3
  · exact G.loopless _ hadj

/-- Oriented `K_3 ⊔ K_3` swap helper: given a cyclic triangle `{a, b, c}` (`a → b → c → a` at
rank 1), a safe orientation of `{x, y, z}`, `hno_top`, and `hall_adj`, matching `{a, b}, {c, u},
{v, x}, {y, z}` forces `rank_u(v) + k ≤ rank_u(c)` and `rank_v(u) + k ≤ rank_v(x)` for every
matched pair `{u, v}` in `M`. -/
private lemma k3k3_mate_gap [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 2 ≤ k)
    (hreg : ∀ v, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c x y z : α}
    (hU : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, b, c, x, y, z})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hab_a : G.Adj a b) (hbc_a : G.Adj b c) (hca_a : G.Adj c a)
    (hxy_a : G.Adj x y) (hyz_a : G.Adj y z) (hzx_a : G.Adj z x)
    (hn_ax : ¬G.Adj a x) (hn_ay : ¬G.Adj a y) (hn_az : ¬G.Adj a z)
    (hn_bx : ¬G.Adj b x) (hn_by : ¬G.Adj b y) (hn_bz : ¬G.Adj b z)
    (hn_cx : ¬G.Adj c x) (hn_cy : ¬G.Adj c y) (hn_cz : ¬G.Adj c z)
    (hr_ab : p.rank a b = 1) (hr_bc : p.rank b c = 1) (hr_ca : p.rank c a = 1)
    (hr_ac : p.rank a c = k + 1) (hr_ba : p.rank b a = k + 1) (hr_cb : p.rank c b = k + 1)
    (hxyz_safe : (p.rank y z = 1 ∧ p.rank z x = 1 ∧ p.rank z y = k + 1 ∧ p.rank x z = k + 1) ∨
      (¬(p.rank x y ≤ k + 1 ∧ p.rank y x + k ≤ p.rank y z) ∧
       ¬(p.rank x z ≤ k + 1 ∧ p.rank z x + k ≤ p.rank z y)))
    (hall_adj : ∀ w, μ₀.val w = w → ∀ u, μ₀.val u ≠ u → G.Adj w u)
    (hno_top : ∀ u, μ₀.val u ≠ u → ∀ w, μ₀.val w = w → k < p.rank u w)
    {u : α} (hu : μ₀.val u ≠ u) :
    p.rank u (μ₀.val u) + k ≤ p.rank u c ∧ p.rank (μ₀.val u) u + k ≤ p.rank (μ₀.val u) x := by
  let v := μ₀.val u
  have hmv : μ₀.val v = u := μ₀.2 u
  have hv : μ₀.val v ≠ v := fun h ↦ hu (h.symm.trans hmv)
  have huv : u ≠ v := hu.symm
  have hU_mem : ∀ w, μ₀.val w = w ↔ w = a ∨ w = b ∨ w = c ∨ w = x ∨ w = y ∨ w = z := by
    intro w
    have h := Finset.ext_iff.mp hU w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h
    exact h
  have hfa : μ₀.val a = a := (hU_mem a).2 (by simp)
  have hfb : μ₀.val b = b := (hU_mem b).2 (by simp)
  have hfc : μ₀.val c = c := (hU_mem c).2 (by simp)
  have hfx : μ₀.val x = x := (hU_mem x).2 (by simp)
  have hfy : μ₀.val y = y := (hU_mem y).2 (by simp)
  have hfz : μ₀.val z = z := (hU_mem z).2 (by simp)
  have hne_u : ∀ w, μ₀.val w = w → w ≠ u ∧ w ≠ v := fun w hw ↦
    ⟨fun h ↦ hu (h ▸ hw), fun h ↦ hv (h ▸ hw)⟩
  have hau := (hne_u a hfa).1; have hav := (hne_u a hfa).2
  have hbu := (hne_u b hfb).1; have hbv := (hne_u b hfb).2
  have hcu := (hne_u c hfc).1; have hcv := (hne_u c hfc).2
  have hxu := (hne_u x hfx).1; have hxv := (hne_u x hfx).2
  have hyu := (hne_u y hfy).1; have hyv := (hne_u y hfy).2
  have hzu := (hne_u z hfz).1; have hzv := (hne_u z hfz).2
  let S : Finset α := {a, b, c, u, v, x, y, z}
  have hS : ∀ t, t ∈ S ↔ μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [hfa]
      · simp [hfb]
      · simp [hfc]
      · simp [v]
      · simp [hmv]
      · simp [hfx]
      · simp [hfy]
      · simp [hfz]
    · rintro (h | h | h | h | h | h | h | h)
      · have := μ₀.2 t; rw [h, hfa] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfb] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfc] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h] at this; simp [this.symm, v]
      · have := μ₀.2 t; rw [h, hmv] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfx] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfy] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfz] at this; simp [this.symm]
  obtain ⟨hga, hgb, hgc, hgu, hgv, hgx, hgy, hgz⟩ := swap4_eval
    hac hau hav hax hay haz
    hbc hbu hbv hbx hby hbz
    hcv hcx hcy hcz huv hxu.symm hyu.symm hzu.symm
    hyv.symm hzv.symm hxy hxz
  let μ := patchMatching μ₀ S hS (swap4 a b c u v x y z)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hga, hgb]
      · rw [hgb, hga]
      · rw [hgc, hgu]
      · rw [hgu, hgc]
      · rw [hgv, hgx]
      · rw [hgx, hgv]
      · rw [hgy, hgz]
      · rw [hgz, hgy])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hga]; simp
      · rw [hgb]; simp
      · rw [hgc]; simp
      · rw [hgu]; simp
      · rw [hgv]; simp
      · rw [hgx]; simp [v]
      · rw [hgy]; simp
      · rw [hgz]; simp)
  have hma : μ.val a = b := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hmb : μ.val b = a := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hmc : μ.val c = u := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hmu : μ.val u = c := by rw [patchMatching_of_mem (hx := by simp [S]), hgu]
  have hmv' : μ.val v = x := by rw [patchMatching_of_mem (hx := by simp [S]), hgv]
  have hmx : μ.val x = v := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hmy : μ.val y = z := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hmz : μ.val z = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgz]
  have hmo : ∀ t, t ∉ S → μ.val t = μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → μ₀.val t ≠ t := fun t ht hf ↦ by
    rcases (hU_mem t).1 hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hma]; exact hab.symm
      · rw [hmb]; exact hab
      · rw [hmc]; exact hcu.symm
      · rw [hmu]; exact hcu
      · rw [hmv']; exact hxv
      · rw [hmx]; exact hxv.symm
      · rw [hmy]; exact hyz.symm
      · rw [hmz]; exact hyz
    · rw [hmo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · right; rw [hma]; exact hab_a
      · right; rw [hmb]; exact hab_a.symm
      · right; rw [hmc]; exact hall_adj c hfc u hu
      · right; rw [hmu]; exact (hall_adj c hfc u hu).symm
      · right; rw [hmv']; exact (hall_adj x hfx v hv).symm
      · right; rw [hmx]; exact hall_adj x hfx v hv
      · right; rw [hmy]; exact hyz_a
      · right; rw [hmz]; exact hyz_a.symm
    · rw [hmo t htS]; exact hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall; exact hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  -- Eliminate every vertex outside `{u, v}` from participating in a `k`-blocking pair.
  have hnot_other : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = u ∨ t = v := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hpos_s := p.rank_pos s t hts.symm
    have hdeg_s : p.rank s (μ.val s) ≤ 2 * k :=
      (p.rank_le s (μ.val s) ((hacc s).resolve_left (hpm s))).trans (hreg s).le
    have hdeg_t : p.rank t (μ.val t) ≤ 2 * k :=
      (p.rank_le t (μ.val t) ((hacc t).resolve_left (hpm t))).trans (hreg t).le
    have hs_in_S : s ∈ S := by
      by_contra hsS
      rw [hmo s hsS] at hgs
      have := hmax.2.1 s (hnotS_mv s hsS); omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht
      · rw [ht, hma, hr_ab] at hgt; rw [ht] at hpos; omega
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        rw [hmb, hr_ba] at hgt
        have hsc : s = c := p.rank_inj b s c hts hbc_a (by rw [hr_bc]; omega)
        rw [hsc, hmc, hr_cb] at hgs; rw [hsc, hmc] at hdeg_s; omega
      · -- `t = c`
        rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · rw [hma, hr_ab] at hgs; omega
        · rw [hmc] at hdeg_t; rw [hmc, hr_cb] at hgt; omega
        · exact absurd hts (G.loopless _)
        · rw [hmc] at hgt; omega
        · have := hno_top v hv c hfc; omega
        · exact absurd hts hn_cx
        · exact absurd hts hn_cy
        · exact absurd hts hn_cz
      · exact Or.inl ht
      · exact Or.inr ht
      · -- `t = x`
        rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · exact absurd hts.symm hn_ax
        · exact absurd hts.symm hn_bx
        · exact absurd hts.symm hn_cx
        · have := hno_top u hu x hfx; omega
        · rw [hmx] at hgt; omega
        · exact absurd hts (G.loopless _)
        · rcases hxyz_safe with ⟨hyz1, _, _, _⟩ | ⟨hny, _⟩
          · rw [hmy, hyz1] at hgs; omega
          · rw [hmy] at hgs; exact absurd ⟨by omega, hgs⟩ hny
        · rcases hxyz_safe with ⟨_, _, _, hxz1⟩ | ⟨_, hnz⟩
          · rw [hxz1] at hgt; omega
          · rw [hmz] at hgs; exact absurd ⟨by omega, hgs⟩ hnz
      · -- `t = y`
        rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · exact absurd hts.symm hn_ay
        · exact absurd hts.symm hn_by
        · exact absurd hts.symm hn_cy
        · have := hno_top u hu y hfy; omega
        · have := hno_top v hv y hfy; omega
        · rcases hxyz_safe with ⟨hyz1, _, _, _⟩ | ⟨hny, _⟩
          · rw [hmy, hyz1] at hgt; omega
          · rw [hmy] at hgt; exact absurd ⟨by omega, hgt⟩ hny
        · exact absurd hts (G.loopless _)
        · rw [hmy] at hgt; omega
      · -- `t = z`
        rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · exact absurd hts.symm hn_az
        · exact absurd hts.symm hn_bz
        · exact absurd hts.symm hn_cz
        · have := hno_top u hu z hfz; omega
        · have := hno_top v hv z hfz; omega
        · rcases hxyz_safe with ⟨_, _, _, hxz1⟩ | ⟨_, hnz⟩
          · rw [hxz1] at hgs; omega
          · rw [hmz] at hgt; exact absurd ⟨by omega, hgt⟩ hnz
        · rw [hmz] at hgt; omega
        · exact absurd hts (G.loopless _)
    · rw [hmo t htS] at hgt
      have := hmax.2.1 t (hnotS_mv t htS); omega
  have h1 := hnot_other s₁ s₂ hadj hs1 hs2
  have h2 := hnot_other s₂ s₁ hadj.symm hs2 hs1
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd hadj (G.loopless _)
  · rw [hmu] at hs1; rw [hmv'] at hs2; exact ⟨hs1, hs2⟩
  · rw [hmv'] at hs1; rw [hmu] at hs2; exact ⟨hs2, hs1⟩
  · exact absurd hadj (G.loopless _)

/-- Oriented `K_3 ⊔ K_3` `Q`-mate swap helper: for any non-mate `M_k`-edge `{y', z'}` in `M` with
mates `x' = μ₀(y')`, `w' = μ₀(z')`, matching `{a, b}, {c, x'}, {y', z'}, {w', x}, {y, z}` forces
`{x', w'}` to be a non-mate `M_k`-edge with `rank_{x'}(w') + k ≤ rank_{x'}(c)` and
`rank_{w'}(x') + k ≤ rank_{w'}(x)`. -/
private lemma k3k3_Q_mate [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 2 ≤ k)
    (hreg : ∀ v, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c x y z : α}
    (hU : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, b, c, x, y, z})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hab_a : G.Adj a b) (hbc_a : G.Adj b c) (hca_a : G.Adj c a)
    (hxy_a : G.Adj x y) (hyz_a : G.Adj y z) (hzx_a : G.Adj z x)
    (hn_ax : ¬G.Adj a x) (hn_ay : ¬G.Adj a y) (hn_az : ¬G.Adj a z)
    (hn_bx : ¬G.Adj b x) (hn_by : ¬G.Adj b y) (hn_bz : ¬G.Adj b z)
    (hn_cx : ¬G.Adj c x) (hn_cy : ¬G.Adj c y) (hn_cz : ¬G.Adj c z)
    (hr_ab : p.rank a b = 1) (hr_bc : p.rank b c = 1) (hr_ca : p.rank c a = 1)
    (hr_ac : p.rank a c = k + 1) (hr_ba : p.rank b a = k + 1) (hr_cb : p.rank c b = k + 1)
    (hxyz_safe : (p.rank y z = 1 ∧ p.rank z x = 1 ∧ p.rank z y = k + 1 ∧ p.rank x z = k + 1) ∨
      (¬(p.rank x y ≤ k + 1 ∧ p.rank y x + k ≤ p.rank y z) ∧
       ¬(p.rank x z ≤ k + 1 ∧ p.rank z x + k ≤ p.rank z y)))
    (hall_adj : ∀ w, μ₀.val w = w → ∀ u, μ₀.val u ≠ u → G.Adj w u)
    (hno_top : ∀ u, μ₀.val u ≠ u → ∀ w, μ₀.val w = w → k < p.rank u w)
    {y' z' : α} (hy' : μ₀.val y' ≠ y') (hz' : μ₀.val z' ≠ z') (hnm : μ₀.val y' ≠ z')
    (hyz'_a : G.Adj y' z') (hryz' : p.rank y' z' ≤ k) (hrzy' : p.rank z' y' ≤ k) :
    G.Adj (μ₀.val y') (μ₀.val z') ∧
    p.rank (μ₀.val y') (μ₀.val z') ≤ k ∧ p.rank (μ₀.val z') (μ₀.val y') ≤ k ∧
    p.rank (μ₀.val y') (μ₀.val z') + k ≤ p.rank (μ₀.val y') c ∧
    p.rank (μ₀.val z') (μ₀.val y') + k ≤ p.rank (μ₀.val z') x := by
  let x' := μ₀.val y'
  let w' := μ₀.val z'
  have hmx' : μ₀.val x' = y' := μ₀.2 y'
  have hmw' : μ₀.val w' = z' := μ₀.2 z'
  have hx' : μ₀.val x' ≠ x' := fun h ↦ hy' (h.symm.trans hmx')
  have hw' : μ₀.val w' ≠ w' := fun h ↦ hz' (h.symm.trans hmw')
  have hyz'_ne : y' ≠ z' := G.ne_of_adj hyz'_a
  have hx'y' : x' ≠ y' := hy'
  have hz'w' : z' ≠ w' := hz'.symm
  have hx'z' : x' ≠ z' := hnm
  have hy'w' : y' ≠ w' := fun h ↦ hnm (by rw [h, hmw'])
  have hx'w' : x' ≠ w' := fun h ↦ hyz'_ne (by rw [← hmx', ← hmw', h])
  have hU_mem : ∀ w, μ₀.val w = w ↔ w = a ∨ w = b ∨ w = c ∨ w = x ∨ w = y ∨ w = z := by
    intro w
    have h := Finset.ext_iff.mp hU w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h
    exact h
  have hfa : μ₀.val a = a := (hU_mem a).2 (by simp)
  have hfb : μ₀.val b = b := (hU_mem b).2 (by simp)
  have hfc : μ₀.val c = c := (hU_mem c).2 (by simp)
  have hfx : μ₀.val x = x := (hU_mem x).2 (by simp)
  have hfy : μ₀.val y = y := (hU_mem y).2 (by simp)
  have hfz : μ₀.val z = z := (hU_mem z).2 (by simp)
  have hne_M : ∀ w, μ₀.val w = w → w ≠ x' ∧ w ≠ y' ∧ w ≠ z' ∧ w ≠ w' := fun w hw ↦
    ⟨fun h ↦ hx' (h ▸ hw), fun h ↦ hy' (h ▸ hw), fun h ↦ hz' (h ▸ hw), fun h ↦ hw' (h ▸ hw)⟩
  obtain ⟨hax', hay', haz', haw'⟩ := hne_M a hfa
  obtain ⟨hbx', hby', hbz', hbw'⟩ := hne_M b hfb
  obtain ⟨hcx', hcy', hcz', hcw'⟩ := hne_M c hfc
  obtain ⟨hxx', hxy', hxz', hxw'⟩ := hne_M x hfx
  obtain ⟨hyx', hyy', hyz'', hyw'⟩ := hne_M y hfy
  obtain ⟨hzx', hzy', hzz', hzw'⟩ := hne_M z hfz
  let S : Finset α := {a, b, c, x', y', z', w', x, y, z}
  have hS : ∀ t, t ∈ S ↔ μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [hfa]
      · simp [hfb]
      · simp [hfc]
      · simp [hmx']
      · simp [x']
      · simp [w']
      · simp [hmw']
      · simp [hfx]
      · simp [hfy]
      · simp [hfz]
    · rintro (h | h | h | h | h | h | h | h | h | h)
      · have := μ₀.2 t; rw [h, hfa] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfb] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfc] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hmx'] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h] at this; simp [this.symm, x']
      · have := μ₀.2 t; rw [h] at this; simp [this.symm, w']
      · have := μ₀.2 t; rw [h, hmw'] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfx] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfy] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfz] at this; simp [this.symm]
  obtain ⟨hga, hgb, hgc, hgx', hgy', hgz', hgw', hgx, hgy, hgz⟩ := swap5_eval
    hac hax' hay' haz' haw' hax hay haz
    hbc hbx' hby' hbz' hbw' hbx hby hbz
    hcy' hcz' hcw' hcx hcy hcz
    hx'y' hx'z' hx'w' hxx'.symm hyx'.symm hzx'.symm
    hy'w' hxy'.symm hyy'.symm hzy'.symm
    hz'w' hxz'.symm hyz''.symm hzz'.symm
    hyw'.symm hzw'.symm hxy hxz
  let μ := patchMatching μ₀ S hS (swap5 a b c x' y' z' w' x y z)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hga, hgb]
      · rw [hgb, hga]
      · rw [hgc, hgx']
      · rw [hgx', hgc]
      · rw [hgy', hgz']
      · rw [hgz', hgy']
      · rw [hgw', hgx]
      · rw [hgx, hgw']
      · rw [hgy, hgz]
      · rw [hgz, hgy])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hga]; simp
      · rw [hgb]; simp
      · rw [hgc]; simp [x']
      · rw [hgx']; simp
      · rw [hgy']; simp
      · rw [hgz']; simp
      · rw [hgw']; simp
      · rw [hgx]; simp [w']
      · rw [hgy]; simp
      · rw [hgz]; simp)
  have hma : μ.val a = b := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hmb : μ.val b = a := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hmc : μ.val c = x' := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hmx'_m : μ.val x' = c := by rw [patchMatching_of_mem (hx := by simp [S]), hgx']
  have hmy'_m : μ.val y' = z' := by rw [patchMatching_of_mem (hx := by simp [S]), hgy']
  have hmz'_m : μ.val z' = y' := by rw [patchMatching_of_mem (hx := by simp [S]), hgz']
  have hmw'_m : μ.val w' = x := by rw [patchMatching_of_mem (hx := by simp [S]), hgw']
  have hmx_m : μ.val x = w' := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hmy_m : μ.val y = z := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hmz_m : μ.val z = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgz]
  have hmo : ∀ t, t ∉ S → μ.val t = μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → μ₀.val t ≠ t := fun t ht hf ↦ by
    rcases (hU_mem t).1 hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hma]; exact hab.symm
      · rw [hmb]; exact hab
      · rw [hmc]; exact hcx'.symm
      · rw [hmx'_m]; exact hcx'
      · rw [hmy'_m]; exact hyz'_ne.symm
      · rw [hmz'_m]; exact hyz'_ne
      · rw [hmw'_m]; exact hxw'
      · rw [hmx_m]; exact hxw'.symm
      · rw [hmy_m]; exact hyz.symm
      · rw [hmz_m]; exact hyz
    · rw [hmo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · right; rw [hma]; exact hab_a
      · right; rw [hmb]; exact hab_a.symm
      · right; rw [hmc]; exact hall_adj c hfc x' hx'
      · right; rw [hmx'_m]; exact (hall_adj c hfc x' hx').symm
      · right; rw [hmy'_m]; exact hyz'_a
      · right; rw [hmz'_m]; exact hyz'_a.symm
      · right; rw [hmw'_m]; exact (hall_adj x hfx w' hw').symm
      · right; rw [hmx_m]; exact hall_adj x hfx w' hw'
      · right; rw [hmy_m]; exact hyz_a
      · right; rw [hmz_m]; exact hyz_a.symm
    · rw [hmo t htS]; exact hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall; exact hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  have hmk := perfect_matching_blocker_is_mk p (fun v ↦ (hreg v).le) hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hnot_other : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = x' ∨ t = w' := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hpos_s := p.rank_pos s t hts.symm
    have hdeg_s : p.rank s (μ.val s) ≤ 2 * k :=
      (p.rank_le s (μ.val s) ((hacc s).resolve_left (hpm s))).trans (hreg s).le
    have hdeg_t : p.rank t (μ.val t) ≤ 2 * k :=
      (p.rank_le t (μ.val t) ((hacc t).resolve_left (hpm t))).trans (hreg t).le
    have hs_in_S : s ∈ S := by
      by_contra hsS
      rw [hmo s hsS] at hgs
      have := hmax.2.1 s (hnotS_mv s hsS); omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
      · rw [ht, hma, hr_ab] at hgt; rw [ht] at hpos; omega
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        rw [hmb, hr_ba] at hgt
        have hsc : s = c := p.rank_inj b s c hts hbc_a (by rw [hr_bc]; omega)
        rw [hsc, hmc, hr_cb] at hgs; rw [hsc, hmc] at hdeg_s; omega
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · rw [hma, hr_ab] at hgs; omega
        · rw [hmc] at hdeg_t; rw [hmc, hr_cb] at hgt; omega
        · exact absurd hts (G.loopless _)
        · rw [hmc] at hgt; omega
        · rw [hmy'_m] at hgs; omega
        · rw [hmz'_m] at hgs; omega
        · have := hno_top w' hw' c hfc; omega
        · exact absurd hts hn_cx
        · exact absurd hts hn_cy
        · exact absurd hts hn_cz
      · exact Or.inl ht
      · rw [ht, hmy'_m] at hgt; rw [ht] at hpos; omega
      · rw [ht, hmz'_m] at hgt; rw [ht] at hpos; omega
      · exact Or.inr ht
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · exact absurd hts.symm hn_ax
        · exact absurd hts.symm hn_bx
        · exact absurd hts.symm hn_cx
        · have := hno_top x' hx' x hfx; omega
        · rw [hmy'_m] at hgs; omega
        · rw [hmz'_m] at hgs; omega
        · rw [hmx_m] at hgt; omega
        · exact absurd hts (G.loopless _)
        · rcases hxyz_safe with ⟨hyz1, _, _, _⟩ | ⟨hny, _⟩
          · rw [hmy_m, hyz1] at hgs; omega
          · rw [hmy_m] at hgs; exact absurd ⟨by omega, hgs⟩ hny
        · rcases hxyz_safe with ⟨_, _, _, hxz1⟩ | ⟨_, hnz⟩
          · rw [hxz1] at hgt; omega
          · rw [hmz_m] at hgs; exact absurd ⟨by omega, hgs⟩ hnz
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · exact absurd hts.symm hn_ay
        · exact absurd hts.symm hn_by
        · exact absurd hts.symm hn_cy
        · have := hno_top x' hx' y hfy; omega
        · rw [hmy'_m] at hgs; omega
        · rw [hmz'_m] at hgs; omega
        · have := hno_top w' hw' y hfy; omega
        · rcases hxyz_safe with ⟨hyz1, _, _, _⟩ | ⟨hny, _⟩
          · rw [hmy_m, hyz1] at hgt; omega
          · rw [hmy_m] at hgt; exact absurd ⟨by omega, hgt⟩ hny
        · exact absurd hts (G.loopless _)
        · rw [hmy_m] at hgt; omega
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · exact absurd hts.symm hn_az
        · exact absurd hts.symm hn_bz
        · exact absurd hts.symm hn_cz
        · have := hno_top x' hx' z hfz; omega
        · rw [hmy'_m] at hgs; omega
        · rw [hmz'_m] at hgs; omega
        · have := hno_top w' hw' z hfz; omega
        · rcases hxyz_safe with ⟨_, _, _, hxz1⟩ | ⟨_, hnz⟩
          · rw [hxz1] at hgs; omega
          · rw [hmz_m] at hgt; exact absurd ⟨by omega, hgt⟩ hnz
        · rw [hmz_m] at hgt; omega
        · exact absurd hts (G.loopless _)
    · rw [hmo t htS] at hgt
      have := hmax.2.1 t (hnotS_mv t htS); omega
  have h1 := hnot_other s₁ s₂ hadj hs1 hs2
  have h2 := hnot_other s₂ s₁ hadj.symm hs2 hs1
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd hadj (G.loopless _)
  · rw [hmx'_m] at hs1; rw [hmw'_m] at hs2; exact ⟨hadj, hmk.1, hmk.2, hs1, hs2⟩
  · rw [hmw'_m] at hs1; rw [hmx'_m] at hs2; exact ⟨hadj.symm, hmk.2, hmk.1, hs2, hs1⟩
  · exact absurd hadj (G.loopless _)

/-- Oriented `K_3 ⊔ K_3` one-way arc killer: for distinct mate pairs `{v, w}` and `{y', x'}` in `M`
with one-way arc `y' → v` (`rank_{y'}(v) ≤ k < rank_v(y')`), matching
`{a, b}, {c, x'}, {y', v}, {w, x}, {y, z}` forces either `rank_v(w) + k ≤ rank_v(y')` or
(`{v, x'}` is a non-mate `M_k`-edge with `rank_v(x') + k ≤ rank_v(y')`). -/
private lemma k3k3_oneWay_kill [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 2 ≤ k)
    (hreg : ∀ v, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c x y z : α}
    (hU : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, b, c, x, y, z})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hab_a : G.Adj a b) (hbc_a : G.Adj b c) (hca_a : G.Adj c a)
    (hxy_a : G.Adj x y) (hyz_a : G.Adj y z) (hzx_a : G.Adj z x)
    (hn_ax : ¬G.Adj a x) (hn_ay : ¬G.Adj a y) (hn_az : ¬G.Adj a z)
    (hn_bx : ¬G.Adj b x) (hn_by : ¬G.Adj b y) (hn_bz : ¬G.Adj b z)
    (hn_cx : ¬G.Adj c x) (hn_cy : ¬G.Adj c y) (hn_cz : ¬G.Adj c z)
    (hr_ab : p.rank a b = 1) (hr_bc : p.rank b c = 1) (hr_ca : p.rank c a = 1)
    (hr_ac : p.rank a c = k + 1) (hr_ba : p.rank b a = k + 1) (hr_cb : p.rank c b = k + 1)
    (hxyz_safe : (p.rank y z = 1 ∧ p.rank z x = 1 ∧ p.rank z y = k + 1 ∧ p.rank x z = k + 1) ∨
      (¬(p.rank x y ≤ k + 1 ∧ p.rank y x + k ≤ p.rank y z) ∧
       ¬(p.rank x z ≤ k + 1 ∧ p.rank z x + k ≤ p.rank z y)))
    (hall_adj : ∀ w, μ₀.val w = w → ∀ u, μ₀.val u ≠ u → G.Adj w u)
    (hno_top : ∀ u, μ₀.val u ≠ u → ∀ w, μ₀.val w = w → k < p.rank u w)
    {v y' : α} (hv : μ₀.val v ≠ v) (hy' : μ₀.val y' ≠ y') (hnm : μ₀.val y' ≠ v)
    (hvy'_a : G.Adj v y') (hry'v : p.rank y' v ≤ k) (hrvy' : k < p.rank v y') :
    p.rank v (μ₀.val v) + k ≤ p.rank v y' ∨
    (G.Adj v (μ₀.val y') ∧ p.rank v (μ₀.val y') ≤ k ∧ p.rank (μ₀.val y') v ≤ k ∧
     p.rank v (μ₀.val y') + k ≤ p.rank v y') := by
  let x' := μ₀.val y'
  let w' := μ₀.val v
  have hmx' : μ₀.val x' = y' := μ₀.2 y'
  have hmw' : μ₀.val w' = v := μ₀.2 v
  have hx' : μ₀.val x' ≠ x' := fun h ↦ hy' (h.symm.trans hmx')
  have hw' : μ₀.val w' ≠ w' := fun h ↦ hv (h.symm.trans hmw')
  have hy'v_ne : y' ≠ v := (G.ne_of_adj hvy'_a).symm
  have hx'y' : x' ≠ y' := hy'
  have hvw' : v ≠ w' := hv.symm
  have hx'v : x' ≠ v := hnm
  have hy'w' : y' ≠ w' := fun h ↦ hnm (by rw [h, hmw'])
  have hx'w' : x' ≠ w' := fun h ↦ hy'v_ne (by rw [← hmx', ← hmw', h])
  have hU_mem : ∀ w, μ₀.val w = w ↔ w = a ∨ w = b ∨ w = c ∨ w = x ∨ w = y ∨ w = z := by
    intro w
    have h := Finset.ext_iff.mp hU w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h
    exact h
  have hfa : μ₀.val a = a := (hU_mem a).2 (by simp)
  have hfb : μ₀.val b = b := (hU_mem b).2 (by simp)
  have hfc : μ₀.val c = c := (hU_mem c).2 (by simp)
  have hfx : μ₀.val x = x := (hU_mem x).2 (by simp)
  have hfy : μ₀.val y = y := (hU_mem y).2 (by simp)
  have hfz : μ₀.val z = z := (hU_mem z).2 (by simp)
  have hne_M : ∀ w, μ₀.val w = w → w ≠ x' ∧ w ≠ y' ∧ w ≠ v ∧ w ≠ w' := fun w hw ↦
    ⟨fun h ↦ hx' (h ▸ hw), fun h ↦ hy' (h ▸ hw), fun h ↦ hv (h ▸ hw), fun h ↦ hw' (h ▸ hw)⟩
  obtain ⟨hax', hay', hav, haw'⟩ := hne_M a hfa
  obtain ⟨hbx', hby', hbv, hbw'⟩ := hne_M b hfb
  obtain ⟨hcx', hcy', hcv, hcw'⟩ := hne_M c hfc
  obtain ⟨hxx', hxy', hxv, hxw'⟩ := hne_M x hfx
  obtain ⟨hyx', hyy', hyv, hyw'⟩ := hne_M y hfy
  obtain ⟨hzx', hzy', hzv, hzw'⟩ := hne_M z hfz
  let S : Finset α := {a, b, c, x', y', v, w', x, y, z}
  have hS : ∀ t, t ∈ S ↔ μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [hfa]
      · simp [hfb]
      · simp [hfc]
      · simp [hmx']
      · simp [x']
      · simp [w']
      · simp [hmw']
      · simp [hfx]
      · simp [hfy]
      · simp [hfz]
    · rintro (h | h | h | h | h | h | h | h | h | h)
      · have := μ₀.2 t; rw [h, hfa] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfb] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfc] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hmx'] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h] at this; simp [this.symm, x']
      · have := μ₀.2 t; rw [h] at this; simp [this.symm, w']
      · have := μ₀.2 t; rw [h, hmw'] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfx] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfy] at this; simp [this.symm]
      · have := μ₀.2 t; rw [h, hfz] at this; simp [this.symm]
  obtain ⟨hga, hgb, hgc, hgx', hgy', hgv, hgw', hgx, hgy, hgz⟩ := swap5_eval
    hac hax' hay' hav haw' hax hay haz
    hbc hbx' hby' hbv hbw' hbx hby hbz
    hcy' hcv hcw' hcx hcy hcz
    hx'y' hx'v hx'w' hxx'.symm hyx'.symm hzx'.symm
    hy'w' hxy'.symm hyy'.symm hzy'.symm
    hvw' hxv.symm hyv.symm hzv.symm
    hyw'.symm hzw'.symm hxy hxz
  let μ := patchMatching μ₀ S hS (swap5 a b c x' y' v w' x y z)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hga, hgb]
      · rw [hgb, hga]
      · rw [hgc, hgx']
      · rw [hgx', hgc]
      · rw [hgy', hgv]
      · rw [hgv, hgy']
      · rw [hgw', hgx]
      · rw [hgx, hgw']
      · rw [hgy, hgz]
      · rw [hgz, hgy])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hga]; simp
      · rw [hgb]; simp
      · rw [hgc]; simp [x']
      · rw [hgx']; simp
      · rw [hgy']; simp
      · rw [hgv]; simp
      · rw [hgw']; simp
      · rw [hgx]; simp [w']
      · rw [hgy]; simp
      · rw [hgz]; simp)
  have hma : μ.val a = b := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hmb : μ.val b = a := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hmc : μ.val c = x' := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hmx'_m : μ.val x' = c := by rw [patchMatching_of_mem (hx := by simp [S]), hgx']
  have hmy'_m : μ.val y' = v := by rw [patchMatching_of_mem (hx := by simp [S]), hgy']
  have hmv_m : μ.val v = y' := by rw [patchMatching_of_mem (hx := by simp [S]), hgv]
  have hmw'_m : μ.val w' = x := by rw [patchMatching_of_mem (hx := by simp [S]), hgw']
  have hmx_m : μ.val x = w' := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hmy_m : μ.val y = z := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hmz_m : μ.val z = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgz]
  have hmo : ∀ t, t ∉ S → μ.val t = μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → μ₀.val t ≠ t := fun t ht hf ↦ by
    rcases (hU_mem t).1 hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hma]; exact hab.symm
      · rw [hmb]; exact hab
      · rw [hmc]; exact hcx'.symm
      · rw [hmx'_m]; exact hcx'
      · rw [hmy'_m]; exact hy'v_ne.symm
      · rw [hmv_m]; exact hy'v_ne
      · rw [hmw'_m]; exact hxw'
      · rw [hmx_m]; exact hxw'.symm
      · rw [hmy_m]; exact hyz.symm
      · rw [hmz_m]; exact hyz
    · rw [hmo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · right; rw [hma]; exact hab_a
      · right; rw [hmb]; exact hab_a.symm
      · right; rw [hmc]; exact hall_adj c hfc x' hx'
      · right; rw [hmx'_m]; exact (hall_adj c hfc x' hx').symm
      · right; rw [hmy'_m]; exact hvy'_a.symm
      · right; rw [hmv_m]; exact hvy'_a
      · right; rw [hmw'_m]; exact (hall_adj x hfx w' hw').symm
      · right; rw [hmx_m]; exact hall_adj x hfx w' hw'
      · right; rw [hmy_m]; exact hyz_a
      · right; rw [hmz_m]; exact hyz_a.symm
    · rw [hmo t htS]; exact hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall; exact hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  have hmk := perfect_matching_blocker_is_mk p (fun v ↦ (hreg v).le) hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hnot_other : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = x' ∨ t = v ∨ t = w' := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hpos_s := p.rank_pos s t hts.symm
    have hdeg_s : p.rank s (μ.val s) ≤ 2 * k :=
      (p.rank_le s (μ.val s) ((hacc s).resolve_left (hpm s))).trans (hreg s).le
    have hdeg_t : p.rank t (μ.val t) ≤ 2 * k :=
      (p.rank_le t (μ.val t) ((hacc t).resolve_left (hpm t))).trans (hreg t).le
    have hs_in_S : s ∈ S := by
      by_contra hsS
      rw [hmo s hsS] at hgs
      have := hmax.2.1 s (hnotS_mv s hsS); omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
      · rw [ht, hma, hr_ab] at hgt; rw [ht] at hpos; omega
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        rw [hmb, hr_ba] at hgt
        have hsc : s = c := p.rank_inj b s c hts hbc_a (by rw [hr_bc]; omega)
        rw [hsc, hmc, hr_cb] at hgs; rw [hsc, hmc] at hdeg_s; omega
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · rw [hma, hr_ab] at hgs; omega
        · rw [hmc] at hdeg_t; rw [hmc, hr_cb] at hgt; omega
        · exact absurd hts (G.loopless _)
        · rw [hmc] at hgt; omega
        · rw [hmy'_m] at hgs; omega
        · have := hno_top v hv c hfc; omega
        · have := hno_top w' hw' c hfc; omega
        · exact absurd hts hn_cx
        · exact absurd hts hn_cy
        · exact absurd hts hn_cz
      · exact Or.inl ht
      · rw [ht, hmy'_m] at hgt; rw [ht] at hpos; omega
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ht)
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · exact absurd hts.symm hn_ax
        · exact absurd hts.symm hn_bx
        · exact absurd hts.symm hn_cx
        · have := hno_top x' hx' x hfx; omega
        · rw [hmy'_m] at hgs; omega
        · have := hno_top v hv x hfx; omega
        · rw [hmx_m] at hgt; omega
        · exact absurd hts (G.loopless _)
        · rcases hxyz_safe with ⟨hyz1, _, _, _⟩ | ⟨hny, _⟩
          · rw [hmy_m, hyz1] at hgs; omega
          · rw [hmy_m] at hgs; exact absurd ⟨by omega, hgs⟩ hny
        · rcases hxyz_safe with ⟨_, _, _, hxz1⟩ | ⟨_, hnz⟩
          · rw [hxz1] at hgt; omega
          · rw [hmz_m] at hgs; exact absurd ⟨by omega, hgs⟩ hnz
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · exact absurd hts.symm hn_ay
        · exact absurd hts.symm hn_by
        · exact absurd hts.symm hn_cy
        · have := hno_top x' hx' y hfy; omega
        · rw [hmy'_m] at hgs; omega
        · have := hno_top v hv y hfy; omega
        · have := hno_top w' hw' y hfy; omega
        · rcases hxyz_safe with ⟨hyz1, _, _, _⟩ | ⟨hny, _⟩
          · rw [hmy_m, hyz1] at hgt; omega
          · rw [hmy_m] at hgt; exact absurd ⟨by omega, hgt⟩ hny
        · exact absurd hts (G.loopless _)
        · rw [hmy_m] at hgt; omega
      · rw [ht] at hts hgt hgs hpos hpos_s hdeg_t
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs_in_S
        rcases hs_in_S with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hts hgt hgs hpos hpos_s hdeg_s
        · exact absurd hts.symm hn_az
        · exact absurd hts.symm hn_bz
        · exact absurd hts.symm hn_cz
        · have := hno_top x' hx' z hfz; omega
        · rw [hmy'_m] at hgs; omega
        · have := hno_top v hv z hfz; omega
        · have := hno_top w' hw' z hfz; omega
        · rcases hxyz_safe with ⟨_, _, _, hxz1⟩ | ⟨_, hnz⟩
          · rw [hxz1] at hgs; omega
          · rw [hmz_m] at hgt; exact absurd ⟨by omega, hgt⟩ hnz
        · rw [hmz_m] at hgt; omega
        · exact absurd hts (G.loopless _)
    · rw [hmo t htS] at hgt
      have := hmax.2.1 t (hnotS_mv t htS); omega
  have h1 := hnot_other s₁ s₂ hadj hs1 hs2
  have h2 := hnot_other s₂ s₁ hadj.symm hs2 hs1
  have hcontra_xw : G.Adj x' w' → p.rank x' w' ≤ k → p.rank w' x' ≤ k → False := by
    intro hxw_a hrxw hrwx
    have hnm_xw : μ₀.val x' ≠ w' := by rw [hmx']; exact hy'w'
    have hq := k3k3_Q_mate p hk hreg hno hmax hU hab hac hbc hxy hxz hyz
      hax hay haz hbx hby hbz hcx hcy hcz hab_a hbc_a hca_a hxy_a hyz_a hzx_a
      hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
      hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top
      hx' hw' hnm_xw hxw_a hrxw hrwx
    rw [hmx', hmw'] at hq
    omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · exact absurd hadj (G.loopless _)
  · rw [hmv_m] at hs2; exact Or.inr ⟨hadj.symm, hmk.2, hmk.1, hs2⟩
  · exact absurd (hcontra_xw hadj hmk.1 hmk.2) id
  · rw [hmv_m] at hs1; exact Or.inr ⟨hadj, hmk.1, hmk.2, hs1⟩
  · exact absurd hadj (G.loopless _)
  · rw [hmv_m] at hs1; exact Or.inl hs1
  · exact absurd (hcontra_xw hadj.symm hmk.2 hmk.1) id
  · rw [hmv_m] at hs2; exact Or.inl hs2
  · exact absurd hadj (G.loopless _)

/-- Oriented `K_3 ⊔ K_3` one-way killer after a single `Q`-swap on `{v, μ₀ v}` and `{q, μ₀ q}`. -/
private lemma k3k3_oneWay_kill_qswap [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 2 ≤ k)
    (hreg : ∀ v, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c x y z : α}
    (hU : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, b, c, x, y, z})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hab_a : G.Adj a b) (hbc_a : G.Adj b c) (hca_a : G.Adj c a)
    (hxy_a : G.Adj x y) (hyz_a : G.Adj y z) (hzx_a : G.Adj z x)
    (hn_ax : ¬G.Adj a x) (hn_ay : ¬G.Adj a y) (hn_az : ¬G.Adj a z)
    (hn_bx : ¬G.Adj b x) (hn_by : ¬G.Adj b y) (hn_bz : ¬G.Adj b z)
    (hn_cx : ¬G.Adj c x) (hn_cy : ¬G.Adj c y) (hn_cz : ¬G.Adj c z)
    (hr_ab : p.rank a b = 1) (hr_bc : p.rank b c = 1) (hr_ca : p.rank c a = 1)
    (hr_ac : p.rank a c = k + 1) (hr_ba : p.rank b a = k + 1) (hr_cb : p.rank c b = k + 1)
    (hxyz_safe : (p.rank y z = 1 ∧ p.rank z x = 1 ∧ p.rank z y = k + 1 ∧ p.rank x z = k + 1) ∨
      (¬(p.rank x y ≤ k + 1 ∧ p.rank y x + k ≤ p.rank y z) ∧
       ¬(p.rank x z ≤ k + 1 ∧ p.rank z x + k ≤ p.rank z y)))
    (hall_adj : ∀ w, μ₀.val w = w → ∀ u, μ₀.val u ≠ u → G.Adj w u)
    (hno_top : ∀ u, μ₀.val u ≠ u → ∀ w, μ₀.val w = w → k < p.rank u w)
    {v q y' : α} (hv : μ₀.val v ≠ v) (hq : μ₀.val q ≠ q) (hnm_vq : μ₀.val v ≠ q)
    (hvq_a : G.Adj v q) (hrvq : p.rank v q ≤ k) (hrqv : p.rank q v ≤ k)
    (hy' : μ₀.val y' ≠ y') (hnm_vy' : μ₀.val y' ≠ v)
    (hvy'_a : G.Adj v y') (hry'v : p.rank y' v ≤ k) (hrvy' : k < p.rank v y') :
    p.rank v q + k ≤ p.rank v y' ∨
    (G.Adj v (μ₀.val y') ∧ p.rank v (μ₀.val y') ≤ k ∧ p.rank (μ₀.val y') v ≤ k) := by
  by_cases hqx : q = μ₀.val y'
  · right; rw [← hqx]; exact ⟨hvq_a, hrvq, hrqv⟩
  · let v' := μ₀.val v
    let q' := μ₀.val q
    have hmv' : μ₀.val v' = v := μ₀.2 v
    have hmq' : μ₀.val q' = q := μ₀.2 q
    obtain ⟨hv'q'_a, hrv'q', hrq'v', _, _⟩ := k3k3_Q_mate p hk hreg hno hmax hU
      hab hac hbc hxy hxz hyz hax hay haz hbx hby hbz hcx hcy hcz
      hab_a hbc_a hca_a hxy_a hyz_a hzx_a
      hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
      hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top
      hv hq hnm_vq hvq_a hrvq hrqv
    have hvq_ne : v ≠ q := G.ne_of_adj hvq_a
    have hvv' : v ≠ v' := hv.symm
    have hqq' : q ≠ q' := hq.symm
    have hqv' : q ≠ v' := hnm_vq.symm
    have hvq' : v ≠ q' := fun h ↦ hnm_vq (by rw [h, hmq'])
    have hv'q' : v' ≠ q' := G.ne_of_adj hv'q'_a
    obtain ⟨μ₀', hmax', _, _, hvq'_, _, hrest, hfix'⟩ := swapTwo_maxGood hmax
      (x := v') (y := v) (z := q) (w := q') hmv' rfl
      hvv'.symm hqv'.symm hv'q' hvq_ne hvq' hqq'
      hvq_a hrvq hrqv hv'q'_a hrv'q' hrq'v'
    have hU' : Finset.univ.filter (fun w ↦ μ₀'.val w = w) = {a, b, c, x, y, z} := by
      rw [← hU]; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hfix' w
    have hall_adj' : ∀ w, μ₀'.val w = w → ∀ u, μ₀'.val u ≠ u → G.Adj w u :=
      fun w hw u hu ↦ hall_adj w ((hfix' w).1 hw) u (fun h ↦ hu ((hfix' u).2 h))
    have hno_top' : ∀ u, μ₀'.val u ≠ u → ∀ w, μ₀'.val w = w → k < p.rank u w :=
      fun u hu w hw ↦ hno_top u (fun h ↦ hu ((hfix' u).2 h)) w ((hfix' w).1 hw)
    have hqy' : q ≠ y' := fun h ↦ by rw [h] at hrvq; omega
    have hq'y' : q' ≠ y' := fun h ↦ hqx (by rw [← hmq', h])
    have hv'y' : v' ≠ y' := fun h ↦ hnm_vy' (by rw [← h, hmv'])
    have hvy'_ne : v ≠ y' := G.ne_of_adj hvy'_a
    have hy'_unch : μ₀'.val y' = μ₀.val y' := hrest y' hv'y'.symm hvy'_ne.symm hqy'.symm hq'y'.symm
    have hv' : μ₀'.val v ≠ v := fun h ↦ hv ((hfix' v).1 h)
    have hy'' : μ₀'.val y' ≠ y' := fun h ↦ hy' ((hfix' y').1 h)
    have hnm' : μ₀'.val y' ≠ v := by rw [hy'_unch]; exact hnm_vy'
    have hres := k3k3_oneWay_kill p hk hreg hno hmax' hU'
      hab hac hbc hxy hxz hyz hax hay haz hbx hby hbz hcx hcy hcz
      hab_a hbc_a hca_a hxy_a hyz_a hzx_a
      hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
      hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj' hno_top'
      hv' hy'' hnm' hvy'_a hry'v hrvy'
    rw [hvq'_, hy'_unch] at hres
    rcases hres with hle | ⟨ha, h1, h2, _⟩
    · exact Or.inl hle
    · exact Or.inr ⟨ha, h1, h2⟩

/-- Oriented `K_3 ⊔ K_3` elimination up to `k ≤ 9`: combining `k3k3_mate_gap`, `k3k3_Q_mate`,
`k3k3_oneWay_kill`, per-vertex `BotNbrs` counting, involution bound on `IP`, and exact
double-counting on `M` forces `10 ≤ k`. -/
private lemma k3k3_oriented_forces_ge_ten [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c x y z : α}
    (hU : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, b, c, x, y, z})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hab_a : G.Adj a b) (hbc_a : G.Adj b c) (hca_a : G.Adj c a)
    (hxy_a : G.Adj x y) (hyz_a : G.Adj y z) (hzx_a : G.Adj z x)
    (hn_ax : ¬G.Adj a x) (hn_ay : ¬G.Adj a y) (hn_az : ¬G.Adj a z)
    (hn_bx : ¬G.Adj b x) (hn_by : ¬G.Adj b y) (hn_bz : ¬G.Adj b z)
    (hn_cx : ¬G.Adj c x) (hn_cy : ¬G.Adj c y) (hn_cz : ¬G.Adj c z)
    (hr_ab : p.rank a b = 1) (hr_bc : p.rank b c = 1) (hr_ca : p.rank c a = 1)
    (hr_ac : p.rank a c = k + 1) (hr_ba : p.rank b a = k + 1) (hr_cb : p.rank c b = k + 1)
    (hxyz_safe : (p.rank y z = 1 ∧ p.rank z x = 1 ∧ p.rank z y = k + 1 ∧ p.rank x z = k + 1) ∨
      (¬(p.rank x y ≤ k + 1 ∧ p.rank y x + k ≤ p.rank y z) ∧
       ¬(p.rank x z ≤ k + 1 ∧ p.rank z x + k ≤ p.rank z y)))
    (hall_adj : ∀ w, μ₀.val w = w → ∀ u, μ₀.val u ≠ u → G.Adj w u)
    (hno_top : ∀ u, μ₀.val u ≠ u → ∀ w, μ₀.val w = w → k < p.rank u w) :
    10 ≤ k := by
  let U : Finset α := Finset.univ.filter fun w ↦ μ₀.val w = w
  let M : Finset α := Finset.univ.filter fun w ↦ μ₀.val w ≠ w
  have hU_card : U.card = 6 := by
    show (Finset.univ.filter fun w ↦ μ₀.val w = w).card = 6
    rw [hU, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
    · simp [hcx, hcy, hcz]
    · simp [hbc, hbx, hby, hbz]
    · simp [hab, hac, hax, hay, haz]
  have hM_card : M.card = 2 * k - 2 := by
    have hdisj : Disjoint U M := Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
    have hunion : U ∪ M = Finset.univ := by
      ext w; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hcard, hU_card] at hsum; omega
  have hU_mem : ∀ w, w ∈ U ↔ w = a ∨ w = b ∨ w = c ∨ w = x ∨ w = y ∨ w = z := by
    intro w; show w ∈ Finset.univ.filter (fun w ↦ μ₀.val w = w) ↔ _
    rw [hU]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hfa : μ₀.val a = a := (Finset.mem_filter.mp ((hU_mem a).2 (by simp))).2
  have hfb : μ₀.val b = b := (Finset.mem_filter.mp ((hU_mem b).2 (by simp))).2
  have hfc : μ₀.val c = c := (Finset.mem_filter.mp ((hU_mem c).2 (by simp))).2
  have hfx : μ₀.val x = x := (Finset.mem_filter.mp ((hU_mem x).2 (by simp))).2
  -- First note `6 ≤ k` (all `k` top-`k` neighbors of any `u ∈ M` avoid the 6 vertices of `U`).
  have hk6 : 6 ≤ k := by
    obtain ⟨u, huM⟩ := Finset.card_pos.mp (by rw [hM_card]; omega : 0 < M.card)
    have hu : μ₀.val u ≠ u := (Finset.mem_filter.mp huM).2
    have htop_sub : ((G.neighborFinset u).filter fun w ↦ p.rank u w ≤ k) ⊆ G.neighborFinset u \ U := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hnb, hrk⟩
      exact Finset.mem_sdiff.mpr ⟨hnb, fun hwU ↦ absurd hrk (not_le.mpr (hno_top u hu w (Finset.mem_filter.mp hwU).2))⟩
    have hU_sub : U ⊆ G.neighborFinset u := fun w hw ↦
      (SimpleGraph.mem_neighborFinset G u w).mpr (hall_adj w (Finset.mem_filter.mp hw).2 u hu).symm
    have h1 : ((G.neighborFinset u).filter fun w ↦ p.rank u w ≤ k).card = k :=
      card_rank_le_k p u (by rw [hreg u]; omega)
    have h2 := Finset.card_le_card htop_sub
    rw [h1, Finset.card_sdiff_of_subset hU_sub, SimpleGraph.card_neighborFinset_eq_degree, hreg u, hU_card] at h2
    omega
  -- Define non-mate `M_k`-neighbors inside `M`.
  let Qnbrs (u : α) : Finset α :=
    M.filter fun v ↦ v ≠ μ₀.val u ∧ G.Adj u v ∧ p.rank u v ≤ k ∧ p.rank v u ≤ k
  -- Every `q ∈ insert (μ₀ u) (Qnbrs u)` satisfies `rank_u(q) + k ≤ rank_u(t)` for all `t ∈ {a, b, c, x}`.
  have hU_rot1 : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {b, c, a, x, y, z} :=
    hU.trans (finset6_rotL a b c x y z)
  have hU_rot2 : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {c, a, b, x, y, z} :=
    hU_rot1.trans (finset6_rotL b c a x y z)
  have hgap4 : ∀ u ∈ M, ∀ q ∈ insert (μ₀.val u) (Qnbrs u),
      ∀ t ∈ ({a, b, c, x} : Finset α), p.rank u q + k ≤ p.rank u t := by
    intro u huM q hq t ht
    have hu : μ₀.val u ≠ u := (Finset.mem_filter.mp huM).2
    have hmu_mv : μ₀.val (μ₀.val u) ≠ μ₀.val u := fun h ↦ hu (h.symm.trans (μ₀.2 u))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ht
    rcases hq with rfl | hqM
    · rcases ht with rfl | rfl | rfl | rfl
      · exact (k3k3_mate_gap p hk hreg hno hmax hU_rot1 hbc hab.symm hac.symm hxy hxz hyz
          hbx hby hbz hcx hcy hcz hax hay haz hbc_a hca_a hab_a hxy_a hyz_a hzx_a
          hn_bx hn_by hn_bz hn_cx hn_cy hn_cz hn_ax hn_ay hn_az
          hr_bc hr_ca hr_ab hr_ba hr_cb hr_ac hxyz_safe hall_adj hno_top hu).1
      · exact (k3k3_mate_gap p hk hreg hno hmax hU_rot2 hac.symm hbc.symm hab hxy hxz hyz
          hcx hcy hcz hax hay haz hbx hby hbz hca_a hab_a hbc_a hxy_a hyz_a hzx_a
          hn_cx hn_cy hn_cz hn_ax hn_ay hn_az hn_bx hn_by hn_bz
          hr_ca hr_ab hr_bc hr_cb hr_ac hr_ba hxyz_safe hall_adj hno_top hu).1
      · exact (k3k3_mate_gap p hk hreg hno hmax hU hab hac hbc hxy hxz hyz
          hax hay haz hbx hby hbz hcx hcy hcz hab_a hbc_a hca_a hxy_a hyz_a hzx_a
          hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
          hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top hu).1
      · have := (k3k3_mate_gap p hk hreg hno hmax hU hab hac hbc hxy hxz hyz
          hax hay haz hbx hby hbz hcx hcy hcz hab_a hbc_a hca_a hxy_a hyz_a hzx_a
          hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
          hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top hmu_mv).2
        rwa [μ₀.2 u] at this
    · rcases Finset.mem_filter.mp hqM with ⟨hqM', hq_ne, huq_a, hruq, hrqu⟩
      have hq_mv : μ₀.val q ≠ q := (Finset.mem_filter.mp hqM').2
      have hmq_mv : μ₀.val (μ₀.val q) ≠ μ₀.val q := fun h ↦ hq_mv (h.symm.trans (μ₀.2 q))
      have hnm1 : μ₀.val u ≠ q := hq_ne.symm
      obtain ⟨hmu_mq_a, hr1, hr2, _, _⟩ := k3k3_Q_mate p hk hreg hno hmax hU hab hac hbc hxy hxz hyz
        hax hay haz hbx hby hbz hcx hcy hcz hab_a hbc_a hca_a hxy_a hyz_a hzx_a
        hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
        hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top hu hq_mv hnm1 huq_a hruq hrqu
      have hnm2 : μ₀.val (μ₀.val u) ≠ μ₀.val q := by
        rw [μ₀.2 u]; intro h; exact hnm1 (by rw [h, μ₀.2 q])
      have hnm3 : μ₀.val (μ₀.val q) ≠ μ₀.val u := by
        rw [μ₀.2 q]; intro h; exact hq_ne h
      rcases ht with rfl | rfl | rfl | rfl
      · have h := (k3k3_Q_mate p hk hreg hno hmax hU_rot1 hbc hab.symm hac.symm hxy hxz hyz
          hbx hby hbz hcx hcy hcz hax hay haz hbc_a hca_a hab_a hxy_a hyz_a hzx_a
          hn_bx hn_by hn_bz hn_cx hn_cy hn_cz hn_ax hn_ay hn_az
          hr_bc hr_ca hr_ab hr_ba hr_cb hr_ac hxyz_safe hall_adj hno_top hmu_mv hmq_mv hnm2 hmu_mq_a hr1 hr2).2.2.2.1
        rwa [μ₀.2 u, μ₀.2 q] at h
      · have h := (k3k3_Q_mate p hk hreg hno hmax hU_rot2 hac.symm hbc.symm hab hxy hxz hyz
          hcx hcy hcz hax hay haz hbx hby hbz hca_a hab_a hbc_a hxy_a hyz_a hzx_a
          hn_cx hn_cy hn_cz hn_ax hn_ay hn_az hn_bx hn_by hn_bz
          hr_ca hr_ab hr_bc hr_cb hr_ac hr_ba hxyz_safe hall_adj hno_top hmu_mv hmq_mv hnm2 hmu_mq_a hr1 hr2).2.2.2.1
        rwa [μ₀.2 u, μ₀.2 q] at h
      · have h := (k3k3_Q_mate p hk hreg hno hmax hU hab hac hbc hxy hxz hyz
          hax hay haz hbx hby hbz hcx hcy hcz hab_a hbc_a hca_a hxy_a hyz_a hzx_a
          hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
          hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top hmu_mv hmq_mv hnm2 hmu_mq_a hr1 hr2).2.2.2.1
        rwa [μ₀.2 u, μ₀.2 q] at h
      · have h := (k3k3_Q_mate p hk hreg hno hmax hU hab hac hbc hxy hxz hyz
          hax hay haz hbx hby hbz hcx hcy hcz hab_a hbc_a hca_a hxy_a hyz_a hzx_a
          hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
          hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top hmq_mv hmu_mv hnm3 hmu_mq_a.symm hr2 hr1).2.2.2.2
        rwa [μ₀.2 u, μ₀.2 q] at h
  -- Hence `(Qnbrs u).card ≤ k - 4` for every `u ∈ M`.
  have hdegQ_le : ∀ u ∈ M, (Qnbrs u).card ≤ k - 4 := by
    intro u huM
    have hu : μ₀.val u ≠ u := (Finset.mem_filter.mp huM).2
    let T4 : Finset α := {a, b, c, x}
    have hT4_card : T4.card = 4 := by simp [T4, Finset.card_insert_of_notMem, hab, hac, hax, hbc, hbx, hcx]
    have hT4_sub : T4 ⊆ G.neighborFinset u := by
      intro t ht
      simp only [T4, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht | ht <;> rw [ht]
      · exact (SimpleGraph.mem_neighborFinset G u a).mpr (hall_adj a hfa u hu).symm
      · exact (SimpleGraph.mem_neighborFinset G u b).mpr (hall_adj b hfb u hu).symm
      · exact (SimpleGraph.mem_neighborFinset G u c).mpr (hall_adj c hfc u hu).symm
      · exact (SimpleGraph.mem_neighborFinset G u x).mpr (hall_adj x hfx u hu).symm
    have hmu_notQ : μ₀.val u ∉ Qnbrs u := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    let S_u := insert (μ₀.val u) (Qnbrs u)
    have hSu_card : S_u.card = (Qnbrs u).card + 1 := Finset.card_insert_of_notMem hmu_notQ
    have hSu_adj : ∀ q ∈ S_u, G.Adj u q := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqQ
      · exact (hmax.1 u).resolve_left hu
      · exact (Finset.mem_filter.mp hqQ).2.2.1
    have hinj : Set.InjOn (p.rank u) (S_u : Set α) := fun w₁ hw₁ w₂ hw₂ heq ↦
      p.rank_inj u w₁ w₂ (hSu_adj w₁ hw₁) (hSu_adj w₂ hw₂) heq
    have hmaps : Set.MapsTo (p.rank u) (S_u : Set α) (Finset.Icc 1 (k - 3) : Set ℕ) := by
      intro q hq
      have hle := rank_add_card_le_of_le_all p u q hT4_sub ⟨a, by simp [T4]⟩ (hgap4 u huM q hq)
      rw [hT4_card, hreg u] at hle
      exact Finset.mem_Icc.mpr ⟨p.rank_pos u q (hSu_adj q hq), by omega⟩
    have hle := Finset.card_le_card_of_injOn (p.rank u) hmaps hinj
    rw [hSu_card, Nat.card_Icc] at hle; omega
  -- Exact double-counting on `M` with `BotNbrs`:
  -- `5 * (2k - 2) + ∑ u ∈ M, (BotNbrs u).card = ∑ u ∈ M, (Qnbrs u).card`.
  let nmSet (u : α) : Finset α := M.filter fun v ↦ G.Adj u v ∧ v ≠ μ₀.val u
  let outSet (u : α) : Finset α := M.filter fun v ↦ G.Adj u v ∧ v ≠ μ₀.val u ∧ p.rank u v ≤ k
  let BotNbrs (u : α) : Finset α :=
    M.filter fun v ↦ v ≠ μ₀.val u ∧ G.Adj u v ∧ k < p.rank u v ∧ k < p.rank v u
  have hnm_card : ∀ u ∈ M, (nmSet u).card = 2 * k - 7 := by
    intro u huM
    have hu : μ₀.val u ≠ u := (Finset.mem_filter.mp huM).2
    have hU_sub : U ⊆ G.neighborFinset u := fun w hw ↦
      (SimpleGraph.mem_neighborFinset G u w).mpr (hall_adj w (Finset.mem_filter.mp hw).2 u hu).symm
    have hdisj : Disjoint (G.neighborFinset u ∩ U) (G.neighborFinset u ∩ M) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 ↦
        (Finset.mem_filter.mp (Finset.mem_inter.mp ht2).2).2 (Finset.mem_filter.mp (Finset.mem_inter.mp ht1).2).2
    have hun : U ∪ M = Finset.univ := by
      ext w; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hsplit : (G.neighborFinset u ∩ U).card + (G.neighborFinset u ∩ M).card = G.degree u := by
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left, hun,
        Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    rw [Finset.inter_eq_right.mpr hU_sub, hU_card, hreg u] at hsplit
    have heqM : G.neighborFinset u ∩ M = insert (μ₀.val u) (nmSet u) := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        nmSet, Finset.mem_filter]
      constructor
      · rintro ⟨hadj, hwM⟩
        by_cases h1 : w = μ₀.val u; · exact Or.inl h1
        exact Or.inr ⟨hwM, hadj, h1⟩
      · rintro (rfl | ⟨hwM, hadj, _⟩)
        · exact ⟨(hmax.1 u).resolve_left hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hu (h.symm.trans (μ₀.2 u))⟩⟩
        · exact ⟨hadj, hwM⟩
    have hnot : μ₀.val u ∉ nmSet u := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
    rw [heqM, Finset.card_insert_of_notMem hnot] at hsplit; omega
  have hout_card : ∀ u ∈ M, (outSet u).card = k - 1 := by
    intro u huM
    have hu : μ₀.val u ≠ u := (Finset.mem_filter.mp huM).2
    let topU := (G.neighborFinset u).filter fun w ↦ p.rank u w ≤ k
    have htop_card : topU.card = k := card_rank_le_k p u (by rw [hreg u]; omega)
    have heq : topU = insert (μ₀.val u) (outSet u) := by
      ext w; simp only [topU, outSet, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, M, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hrk⟩
        by_cases h1 : w = μ₀.val u; · exact Or.inl h1
        exact Or.inr ⟨fun hfix ↦ absurd hrk (not_le.mpr (hno_top u hu w hfix)), hadj, h1, hrk⟩
      · rintro (rfl | ⟨_, hadj, _, hrk⟩)
        · exact ⟨(hmax.1 u).resolve_left hu, hmax.2.1 u hu⟩
        · exact ⟨hadj, hrk⟩
    have hnot : μ₀.val u ∉ outSet u := fun h ↦ (Finset.mem_filter.mp h).2.2.1 rfl
    rw [heq, Finset.card_insert_of_notMem hnot] at htop_card; omega
  have hsum_eq : 2 * (∑ u ∈ M, (outSet u).card) + (∑ u ∈ M, (BotNbrs u).card) =
      (∑ u ∈ M, (nmSet u).card) + ∑ u ∈ M, (Qnbrs u).card := by
    have hL : ∀ u ∈ M,
        (∑ v ∈ nmSet u, ((if p.rank u v ≤ k then 1 else 0) + (if p.rank v u ≤ k then 1 else 0))) +
        (BotNbrs u).card = (nmSet u).card + (Qnbrs u).card := by
      intro u _
      have hBot : (BotNbrs u).card =
          ∑ v ∈ nmSet u, if (k < p.rank u v ∧ k < p.rank v u) then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext v
        simp only [nmSet, BotNbrs, Finset.mem_filter]
        exact ⟨fun ⟨h1, h3, h2, h4, h5⟩ ↦ ⟨⟨h1, h2, h3⟩, h4, h5⟩,
          fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ ↦ ⟨h1, h3, h2, h4, h5⟩⟩
      have hQ : (Qnbrs u).card =
          ∑ v ∈ nmSet u, if (p.rank u v ≤ k ∧ p.rank v u ≤ k) then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext v
        simp only [nmSet, Qnbrs, Finset.mem_filter]
        exact ⟨fun ⟨h1, h3, h2, h4, h5⟩ ↦ ⟨⟨h1, h2, h3⟩, h4, h5⟩,
          fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ ↦ ⟨h1, h3, h2, h4, h5⟩⟩
      rw [hBot, hQ, ← Finset.sum_add_distrib]
      calc (∑ v ∈ nmSet u, ((if p.rank u v ≤ k then 1 else 0) + (if p.rank v u ≤ k then 1 else 0) +
              if (k < p.rank u v ∧ k < p.rank v u) then 1 else 0))
          = ∑ v ∈ nmSet u, (1 + if (p.rank u v ≤ k ∧ p.rank v u ≤ k) then 1 else 0) :=
            Finset.sum_congr rfl fun v _ ↦ by
              by_cases h1 : p.rank u v ≤ k <;> by_cases h2 : p.rank v u ≤ k
              · simp [h1, h2, not_lt.mpr h1]
              · simp [h1, h2, not_lt.mpr h1]
              · simp [h1, h2, not_lt.mpr h2]
              · have h1' : k < p.rank u v := by omega
                have h2' : k < p.rank v u := by omega
                simp [h1, h2, h1', h2']
        _ = (nmSet u).card + ∑ v ∈ nmSet u, if (p.rank u v ≤ k ∧ p.rank v u ≤ k) then 1 else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hS := Finset.sum_congr rfl hL
    simp_rw [Finset.sum_add_distrib] at hS
    have h1 : (∑ u ∈ M, ∑ v ∈ nmSet u, if p.rank u v ≤ k then 1 else 0) = ∑ u ∈ M, (outSet u).card := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter]; congr 1; ext v; simp only [nmSet, outSet, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩
    have hsym : ∀ u ∈ M, ∀ v ∈ M, v ∈ nmSet u ↔ u ∈ nmSet v := by
      intro u hu v hv
      simp only [nmSet, Finset.mem_filter, hu, hv, true_and, SimpleGraph.adj_comm]
      constructor
      · rintro ⟨hadj, hne⟩; exact ⟨hadj, fun h ↦ hne (by have := μ₀.2 v; rw [← h] at this; exact this.symm)⟩
      · rintro ⟨hadj, hne⟩; exact ⟨hadj, fun h ↦ hne (by have := μ₀.2 u; rw [← h] at this; exact this.symm)⟩
    have h2 : (∑ u ∈ M, ∑ v ∈ nmSet u, if p.rank v u ≤ k then 1 else 0) = ∑ u ∈ M, (outSet u).card := by
      have ha : (∑ u ∈ M, ∑ v ∈ nmSet u, if p.rank v u ≤ k then 1 else 0) =
          ∑ u ∈ M, ∑ v ∈ M, if (v ∈ nmSet u ∧ p.rank v u ≤ k) then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        calc (∑ v ∈ nmSet u, if p.rank v u ≤ k then 1 else 0)
            = ∑ v ∈ nmSet u, if (v ∈ nmSet u ∧ p.rank v u ≤ k) then 1 else 0 :=
              Finset.sum_congr rfl fun v hv ↦ by simp [hv]
          _ = ∑ v ∈ M, if (v ∈ nmSet u ∧ p.rank v u ≤ k) then 1 else 0 :=
              Finset.sum_subset (Finset.filter_subset _ _) fun v _ hvn ↦ by simp [hvn]
      rw [ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← Finset.card_filter]; congr 1; ext u
      simp only [outSet, Finset.mem_filter]
      constructor
      · rintro ⟨huM, hvn, hrk⟩
        rcases Finset.mem_filter.mp ((hsym u huM v hv).1 hvn) with ⟨_, hadj, hne⟩
        exact ⟨huM, hadj, hne, hrk⟩
      · rintro ⟨huM, hadj, hne, hrk⟩
        exact ⟨huM, (hsym u huM v hv).2 (Finset.mem_filter.mpr ⟨huM, hadj, hne⟩), hrk⟩
    rw [h1, h2] at hS; omega
  -- Per-vertex `degBot` lower bound on `M`:
  -- `(Qnbrs u).card ≤ 2 + (BotNbrs u).card + (IP u).card`.
  let IP (u : α) : Finset α :=
    (Qnbrs u).filter fun q ↦ G.Adj u (μ₀.val q) ∧ p.rank (μ₀.val q) u ≤ k ∧ k < p.rank u (μ₀.val q)
  have hdegBot_lb : ∀ u ∈ M, (Qnbrs u).card ≤ 2 + (BotNbrs u).card + (IP u).card := by
    intro u huM
    have hu : μ₀.val u ≠ u := (Finset.mem_filter.mp huM).2
    let T_u := insert (μ₀.val u) (Qnbrs u)
    have hmu_notQ : μ₀.val u ∉ Qnbrs u := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    have hTu_card : T_u.card = (Qnbrs u).card + 1 := Finset.card_insert_of_notMem hmu_notQ
    have hTu_ne : T_u.Nonempty := ⟨μ₀.val u, Finset.mem_insert_self _ _⟩
    obtain ⟨q_max, hqm_mem, hqm_max⟩ := Finset.exists_max_image T_u (p.rank u) hTu_ne
    let r := p.rank u q_max
    have hTu_adj : ∀ q ∈ T_u, G.Adj u q := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hqQ
      · exact (hmax.1 u).resolve_left hu
      · exact (Finset.mem_filter.mp hqQ).2.2.1
    have hTu_card_le_r : (Qnbrs u).card + 1 ≤ r := by
      have hinj : Set.InjOn (p.rank u) (T_u : Set α) := fun w₁ hw₁ w₂ hw₂ heq ↦
        p.rank_inj u w₁ w₂ (hTu_adj w₁ hw₁) (hTu_adj w₂ hw₂) heq
      have hmaps : Set.MapsTo (p.rank u) (T_u : Set α) (Finset.Icc 1 r : Set ℕ) := fun w hw ↦
        Finset.mem_Icc.mpr ⟨p.rank_pos u w (hTu_adj w hw), hqm_max w hw⟩
      have hle := Finset.card_le_card_of_injOn (p.rank u) hmaps hinj
      rw [hTu_card, Nat.card_Icc] at hle; omega
    have hr_add_le : r + k ≤ 2 * k := by
      have ha_gap := hgap4 u huM q_max hqm_mem a (by simp)
      have ha_le := p.rank_le u a (hall_adj a hfa u hu).symm
      rw [hreg u] at ha_le; omega
    let W : Finset α := (G.neighborFinset u).filter fun v ↦ k < p.rank u v ∧ p.rank u v ≤ r + k - 1
    have hW_card : W.card = r - 1 := by
      have h : W.card = (r + k - 1) - k := card_rank_Ioc p u (a := k) (b := r + k - 1) (by rw [hreg u]; omega)
      omega
    let W_yz : Finset α := {y, z}
    let W_bot : Finset α := W.filter fun v ↦ v ∈ M ∧ k < p.rank v u
    let W_ow : Finset α := W.filter fun v ↦ v ∈ M ∧ p.rank v u ≤ k
    have hW_sub : W ⊆ (W_yz ∪ W_bot) ∪ W_ow := by
      intro v hvW
      rcases Finset.mem_filter.mp hvW with ⟨hnb, hgt, hle⟩
      by_cases hvM : v ∈ M
      · by_cases hrvu : p.rank v u ≤ k
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, hvM, hrvu⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, hvM, by omega⟩))
      · have hvU : v ∈ U := by
          simp only [M, U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hvM ⊢
          exact hvM
        rcases (hU_mem v).1 hvU with rfl | rfl | rfl | rfl | rfl | rfl
        · have := hgap4 u huM q_max hqm_mem v (by simp); omega
        · have := hgap4 u huM q_max hqm_mem v (by simp); omega
        · have := hgap4 u huM q_max hqm_mem v (by simp); omega
        · have := hgap4 u huM q_max hqm_mem v (by simp); omega
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [W_yz]))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [W_yz]))
    have hWbot_le : W_bot.card ≤ (BotNbrs u).card := by
      apply Finset.card_le_card; intro v hvB
      rcases Finset.mem_filter.mp hvB with ⟨hvW, hvM, hrvu⟩
      rcases Finset.mem_filter.mp hvW with ⟨hnb, hgt, _⟩
      have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hnb
      have hv_ne_mu : v ≠ μ₀.val u := fun h ↦ by have := hmax.2.1 u hu; rw [← h] at this; omega
      exact Finset.mem_filter.mpr ⟨hvM, hv_ne_mu, huv, hgt, hrvu⟩
    have hWow_le : W_ow.card ≤ (IP u).card := by
      have hsub : W_ow.image μ₀.val ⊆ IP u := by
        intro q' hq'
        rcases Finset.mem_image.mp hq' with ⟨v, hvOW, rfl⟩
        rcases Finset.mem_filter.mp hvOW with ⟨hvW, hvM, hrvu⟩
        rcases Finset.mem_filter.mp hvW with ⟨hnb, hgt, hle⟩
        have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hnb
        have hv_mv : μ₀.val v ≠ v := (Finset.mem_filter.mp hvM).2
        have hnm_uv : μ₀.val v ≠ u := fun h ↦ by
          have hv_eq : v = μ₀.val u := by have := μ₀.2 v; rw [h] at this; exact this.symm
          have := hmax.2.1 u hu; rw [← hv_eq] at this; omega
        have hq_mv : μ₀.val (μ₀.val v) ≠ μ₀.val v := fun h ↦ hv_mv (h.symm.trans (μ₀.2 v))
        have hq_memM : μ₀.val v ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_mv⟩
        have hq_ne_mu : μ₀.val v ≠ μ₀.val u := fun h ↦ (G.ne_of_adj huv) (by
          have h1 := μ₀.2 v; have h2 := μ₀.2 u; rw [h] at h1; exact h2.symm.trans h1)
        have hIsQ : G.Adj u (μ₀.val v) ∧ p.rank u (μ₀.val v) ≤ k ∧ p.rank (μ₀.val v) u ≤ k := by
          rcases Finset.mem_insert.mp hqm_mem with hqeq | hqQ
          · have hres := k3k3_oneWay_kill p hk hreg hno hmax hU
              hab hac hbc hxy hxz hyz hax hay haz hbx hby hbz hcx hcy hcz
              hab_a hbc_a hca_a hxy_a hyz_a hzx_a
              hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
              hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top
              hu hv_mv hnm_uv huv hrvu hgt
            rcases hres with hgap | ⟨ha, h1, h2, _⟩
            · have : r + k ≤ p.rank u v := by change p.rank u q_max + k ≤ p.rank u v; rw [hqeq]; exact hgap
              omega
            · exact ⟨ha, h1, h2⟩
          · rcases Finset.mem_filter.mp hqQ with ⟨hqM', hq_ne, huq_a, hruq, hrqu⟩
            have hq_mv' : μ₀.val q_max ≠ q_max := (Finset.mem_filter.mp hqM').2
            have hres := k3k3_oneWay_kill_qswap p hk hreg hno hmax hU
              hab hac hbc hxy hxz hyz hax hay haz hbx hby hbz hcx hcy hcz
              hab_a hbc_a hca_a hxy_a hyz_a hzx_a
              hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
              hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top
              hu hq_mv' hq_ne.symm huq_a hruq hrqu hv_mv hnm_uv huv hrvu hgt
            rcases hres with hgap | ⟨ha, h1, h2⟩
            · omega
            · exact ⟨ha, h1, h2⟩
        have hmv : μ₀.val (μ₀.val v) = v := μ₀.2 v
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hq_memM, hq_ne_mu, hIsQ.1, hIsQ.2.1, hIsQ.2.2⟩,
           hmv.symm ▸ huv, hmv.symm ▸ hrvu, hmv.symm ▸ hgt⟩
      calc W_ow.card = (W_ow.image μ₀.val).card := (Finset.card_image_of_injective _ μ₀.1.injective).symm
        _ ≤ (IP u).card := Finset.card_le_card hsub
    have hWyz_le : W_yz.card ≤ 2 := by rw [Finset.card_pair hyz]
    have hW_un : W.card ≤ W_yz.card + W_bot.card + W_ow.card := by
      calc W.card ≤ ((W_yz ∪ W_bot) ∪ W_ow).card := Finset.card_le_card hW_sub
        _ ≤ (W_yz ∪ W_bot).card + W_ow.card := Finset.card_union_le _ _
        _ ≤ W_yz.card + W_bot.card + W_ow.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    omega
  -- Involution `(u, q) ↦ (μ₀ q, μ₀ u)` on `{(u, q) ∈ M × M : q ∈ Qnbrs u}` gives
  -- `2 * ∑ u ∈ M, (IP u).card ≤ ∑ u ∈ M, (Qnbrs u).card`.
  have htwo_IP : 2 * (∑ u ∈ M, (IP u).card) ≤ ∑ u ∈ M, (Qnbrs u).card := by
    let E : Finset (α × α) := M.biUnion fun u ↦ (Qnbrs u).image fun q ↦ (u, q)
    let E_fwd : Finset (α × α) := E.filter fun e ↦
      G.Adj e.1 (μ₀.val e.2) ∧ p.rank (μ₀.val e.2) e.1 ≤ k ∧ k < p.rank e.1 (μ₀.val e.2)
    let E_bwd : Finset (α × α) := E.filter fun e ↦
      G.Adj e.1 (μ₀.val e.2) ∧ p.rank e.1 (μ₀.val e.2) ≤ k ∧ k < p.rank (μ₀.val e.2) e.1
    have hE_mem : ∀ u q, (u, q) ∈ E ↔ u ∈ M ∧ q ∈ Qnbrs u := by
      intro u q; simp only [E, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨u', hu', q', hq', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hu', hq'⟩
      · rintro ⟨hu, hq⟩; exact ⟨u, hu, q, hq, rfl⟩
    have hE_card : E.card = ∑ u ∈ M, (Qnbrs u).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      · intro u₁ _ u₂ _ hne
        exact Finset.disjoint_left.mpr fun e h1 h2 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj h).1.symm
    have hEfwd_card : E_fwd.card = ∑ u ∈ M, (IP u).card := by
      have heq : E_fwd = M.biUnion fun u ↦ (IP u).image fun q ↦ (u, q) := by
        ext ⟨u, q⟩; simp only [E_fwd, Finset.mem_filter, hE_mem, Finset.mem_biUnion, Finset.mem_image, IP]
        constructor
        · rintro ⟨⟨hu, hq⟩, h1, h2, h3⟩; exact ⟨u, hu, q, ⟨hq, h1, h2, h3⟩, rfl⟩
        · rintro ⟨u', hu', q', ⟨hq', h1, h2, h3⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨⟨hu', hq'⟩, h1, h2, h3⟩
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      · intro u₁ _ u₂ _ hne
        exact Finset.disjoint_left.mpr fun e h1 h2 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj h).1.symm
    let f : α × α → α × α := fun e ↦ (μ₀.val e.2, μ₀.val e.1)
    have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (μ₀.1.injective h2) (μ₀.1.injective h1)
    have hf_maps : E_fwd.image f ⊆ E_bwd := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, q⟩, heF, rfl⟩
      rcases Finset.mem_filter.mp heF with ⟨hE, hadj, hr1, hr2⟩
      rcases (hE_mem u q).1 hE with ⟨huM, hqQ⟩
      rcases Finset.mem_filter.mp hqQ with ⟨hqM, hq_ne, huq_a, hruq, hrqu⟩
      have hu : μ₀.val u ≠ u := (Finset.mem_filter.mp huM).2
      have hq : μ₀.val q ≠ q := (Finset.mem_filter.mp hqM).2
      have hmu_mv : μ₀.val (μ₀.val u) ≠ μ₀.val u := fun h ↦ hu (h.symm.trans (μ₀.2 u))
      have hmq_mv : μ₀.val (μ₀.val q) ≠ μ₀.val q := fun h ↦ hq (h.symm.trans (μ₀.2 q))
      obtain ⟨hmuq_a, hr1', hr2', _, _⟩ := k3k3_Q_mate p hk hreg hno hmax hU
        hab hac hbc hxy hxz hyz hax hay haz hbx hby hbz hcx hcy hcz
        hab_a hbc_a hca_a hxy_a hyz_a hzx_a
        hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
        hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb hxyz_safe hall_adj hno_top
        hu hq hq_ne.symm huq_a hruq hrqu
      have hmu_ne_q : μ₀.val u ≠ μ₀.val (μ₀.val q) := by rw [μ₀.2 q]; exact hq_ne.symm
      refine Finset.mem_filter.mpr ⟨(hE_mem _ _).2 ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmq_mv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu_mv⟩,
          hmu_ne_q, hmuq_a.symm, hr2', hr1'⟩⟩, ?_, ?_, ?_⟩
      · dsimp only [f]; rw [μ₀.2 u]; exact hadj.symm
      · dsimp only [f]; rw [μ₀.2 u]; exact hr1
      · dsimp only [f]; rw [μ₀.2 u]; exact hr2
    have hdisj : Disjoint E_fwd E_bwd := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      have ha := (Finset.mem_filter.mp h1).2.2.1
      have hb := (Finset.mem_filter.mp h2).2.2.2
      omega
    have hun : E_fwd ∪ E_bwd ⊆ E := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_le := Finset.card_le_card hun
    rw [Finset.card_union_of_disjoint hdisj, hE_card] at hcard_le
    have hfb : E_fwd.card ≤ E_bwd.card := by
      calc E_fwd.card = (E_fwd.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ E_bwd.card := Finset.card_le_card hf_maps
    rw [hEfwd_card] at hcard_le hfb; omega
  have hsum_out : ∑ u ∈ M, (outSet u).card = (2 * k - 2) * (k - 1) := by
    rw [Finset.sum_congr rfl hout_card, Finset.sum_const, hM_card, smul_eq_mul]
  have hsum_nm : ∑ u ∈ M, (nmSet u).card = (2 * k - 2) * (2 * k - 7) := by
    rw [Finset.sum_congr rfl hnm_card, Finset.sum_const, hM_card, smul_eq_mul]
  have hsum_Q : ∑ u ∈ M, (Qnbrs u).card ≤ (2 * k - 2) * (k - 4) := by
    calc ∑ u ∈ M, (Qnbrs u).card ≤ ∑ _u ∈ M, (k - 4) := Finset.sum_le_sum hdegQ_le
      _ = (2 * k - 2) * (k - 4) := by rw [Finset.sum_const, hM_card, smul_eq_mul]
  have hsum_bot_lb : (∑ u ∈ M, (Qnbrs u).card) ≤
      (2 * k - 2) * 2 + (∑ u ∈ M, (BotNbrs u).card) + ∑ u ∈ M, (IP u).card := by
    have h := Finset.sum_le_sum hdegBot_lb
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, hM_card, smul_eq_mul] at h
    exact h
  rw [hsum_out, hsum_nm] at hsum_eq
  have h5_eq : (2 * k - 2) * 5 + (∑ u ∈ M, (BotNbrs u).card) = ∑ u ∈ M, (Qnbrs u).card := by
    have h1 : 2 * ((2 * k - 2) * (k - 1)) = (2 * k - 2) * (2 * (k - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * k - 2), Nat.mul_assoc]
    have h2 : (2 * k - 2) * (2 * k - 7) + (2 * k - 2) * 5 = (2 * k - 2) * (2 * (k - 1)) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  have hfactor : (2 * k - 2) * 6 ≤ (2 * k - 2) * (k - 4) := by
    have h6 : (2 * k - 2) * 6 + 2 * ((2 * k - 2) * 2) = 2 * ((2 * k - 2) * 5) := by omega
    omega
  have hpos : 0 < 2 * k - 2 := by omega
  have h6 : 6 ≤ k - 4 := Nat.le_of_mul_le_mul_left hfactor hpos
  omega

/-- **Elimination of `K_3 ⊔ K_3` for `2 ≤ k ≤ 9` (`k3k3_forces_ge_ten`).**
If `G` is `2k`-regular on `2k + 4` vertices (`2 ≤ k`), `p` has no `k`-stable matching, and a
maximum-size `M_k`-matching `μ₀` leaves an unmatched set `U` inducing `K_3 ⊔ K_3`, then
necessarily `10 ≤ k`. -/
theorem k3k3_forces_ge_ten [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmaxCard : IsMaxCardGoodMatching G p k μ₀)
    {a b c x y z : α}
    (hU : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, b, c, x, y, z})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hab_a : G.Adj a b) (hbc_a : G.Adj b c) (hca_a : G.Adj c a)
    (hxy_a : G.Adj x y) (hyz_a : G.Adj y z) (hzx_a : G.Adj z x)
    (hn_ax : ¬G.Adj a x) (hn_ay : ¬G.Adj a y) (hn_az : ¬G.Adj a z)
    (hn_bx : ¬G.Adj b x) (hn_by : ¬G.Adj b y) (hn_bz : ¬G.Adj b z)
    (hn_cx : ¬G.Adj c x) (hn_cy : ¬G.Adj c y) (hn_cz : ¬G.Adj c z) :
    10 ≤ k := by
  have hmax : IsMaxGoodMatching G p k μ₀ := isMaxGoodMatching_of_maxCard hmaxCard
  have hdeg_le : ∀ v, G.degree v ≤ 2 * k := fun v ↦ (hreg v).le
  have heven : 2 ∣ Fintype.card α := ⟨k + 2, by omega⟩
  have hmin : ∀ v, Fintype.card α - 4 ≤ G.degree v := fun v ↦ by rw [hcard, hreg v]; omega
  let U : Finset α := Finset.univ.filter fun w ↦ μ₀.val w = w
  let M : Finset α := Finset.univ.filter fun w ↦ μ₀.val w ≠ w
  have hU_mem : ∀ w, w ∈ U ↔ w = a ∨ w = b ∨ w = c ∨ w = x ∨ w = y ∨ w = z := by
    intro w; show w ∈ Finset.univ.filter (fun w ↦ μ₀.val w = w) ↔ _
    rw [hU]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hU_card : U.card = 6 := by
    show (Finset.univ.filter fun w ↦ μ₀.val w = w).card = 6
    rw [hU, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
    · simp [hcx, hcy, hcz]
    · simp [hbc, hbx, hby, hbz]
    · simp [hab, hac, hax, hay, haz]
  have hM_card : M.card = 2 * k - 2 := by
    have hdisj : Disjoint U M := Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
    have hunion : U ∪ M = Finset.univ := by
      ext w; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hcard, hU_card] at hsum; omega
  have hfixU : ∀ w ∈ U, μ₀.val w = w := fun w hw ↦ (Finset.mem_filter.mp hw).2
  -- Step 1: Every `w ∈ U` is adjacent to every `u ∈ M`.
  have hall_adj : ∀ w ∈ U, ∀ u ∈ M, G.Adj w u := by
    intro w hw u hu
    have hnbU_card : (G.neighborFinset w ∩ U).card ≤ 2 := by
      rcases (hU_mem w).mp hw with hw_eq | hw_eq | hw_eq | hw_eq | hw_eq | hw_eq <;> rw [hw_eq]
      · have hsub : G.neighborFinset a ∩ U ⊆ {b, c} := by
          intro t ht
          have hadj := (SimpleGraph.mem_neighborFinset G a t).mp (Finset.mem_inter.mp ht).1
          rcases (hU_mem t).mp (Finset.mem_inter.mp ht).2 with ht_eq | ht_eq | ht_eq | ht_eq | ht_eq | ht_eq <;> rw [ht_eq] at hadj ⊢
          · exact absurd hadj (G.loopless _)
          · simp
          · simp
          · exact absurd hadj hn_ax
          · exact absurd hadj hn_ay
          · exact absurd hadj hn_az
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hbc])
      · have hsub : G.neighborFinset b ∩ U ⊆ {a, c} := by
          intro t ht
          have hadj := (SimpleGraph.mem_neighborFinset G b t).mp (Finset.mem_inter.mp ht).1
          rcases (hU_mem t).mp (Finset.mem_inter.mp ht).2 with ht_eq | ht_eq | ht_eq | ht_eq | ht_eq | ht_eq <;> rw [ht_eq] at hadj ⊢
          · simp
          · exact absurd hadj (G.loopless _)
          · simp
          · exact absurd hadj hn_bx
          · exact absurd hadj hn_by
          · exact absurd hadj hn_bz
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hac])
      · have hsub : G.neighborFinset c ∩ U ⊆ {a, b} := by
          intro t ht
          have hadj := (SimpleGraph.mem_neighborFinset G c t).mp (Finset.mem_inter.mp ht).1
          rcases (hU_mem t).mp (Finset.mem_inter.mp ht).2 with ht_eq | ht_eq | ht_eq | ht_eq | ht_eq | ht_eq <;> rw [ht_eq] at hadj ⊢
          · simp
          · simp
          · exact absurd hadj (G.loopless _)
          · exact absurd hadj hn_cx
          · exact absurd hadj hn_cy
          · exact absurd hadj hn_cz
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hab])
      · have hsub : G.neighborFinset x ∩ U ⊆ {y, z} := by
          intro t ht
          have hadj := (SimpleGraph.mem_neighborFinset G x t).mp (Finset.mem_inter.mp ht).1
          rcases (hU_mem t).mp (Finset.mem_inter.mp ht).2 with ht_eq | ht_eq | ht_eq | ht_eq | ht_eq | ht_eq <;> rw [ht_eq] at hadj ⊢
          · exact absurd hadj.symm hn_ax
          · exact absurd hadj.symm hn_bx
          · exact absurd hadj.symm hn_cx
          · exact absurd hadj (G.loopless _)
          · simp
          · simp
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hyz])
      · have hsub : G.neighborFinset y ∩ U ⊆ {x, z} := by
          intro t ht
          have hadj := (SimpleGraph.mem_neighborFinset G y t).mp (Finset.mem_inter.mp ht).1
          rcases (hU_mem t).mp (Finset.mem_inter.mp ht).2 with ht_eq | ht_eq | ht_eq | ht_eq | ht_eq | ht_eq <;> rw [ht_eq] at hadj ⊢
          · exact absurd hadj.symm hn_ay
          · exact absurd hadj.symm hn_by
          · exact absurd hadj.symm hn_cy
          · simp
          · exact absurd hadj (G.loopless _)
          · simp
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hxz])
      · have hsub : G.neighborFinset z ∩ U ⊆ {x, y} := by
          intro t ht
          have hadj := (SimpleGraph.mem_neighborFinset G z t).mp (Finset.mem_inter.mp ht).1
          rcases (hU_mem t).mp (Finset.mem_inter.mp ht).2 with ht_eq | ht_eq | ht_eq | ht_eq | ht_eq | ht_eq <;> rw [ht_eq] at hadj ⊢
          · exact absurd hadj.symm hn_az
          · exact absurd hadj.symm hn_bz
          · exact absurd hadj.symm hn_cz
          · simp
          · simp
          · exact absurd hadj (G.loopless _)
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair hxy])
    have hsplit : (G.neighborFinset w ∩ U).card + (G.neighborFinset w ∩ M).card = G.degree w := by
      have hdisj : Disjoint (G.neighborFinset w ∩ U) (G.neighborFinset w ∩ M) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 ↦
          (Finset.mem_filter.mp (Finset.mem_inter.mp ht2).2).2
            (Finset.mem_filter.mp (Finset.mem_inter.mp ht1).2).2
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left]
      have hunion : U ∪ M = Finset.univ := by
        ext t; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hunion, Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    have hEqM : G.neighborFinset w ∩ M = M :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hM_card]; have := hreg w; omega)
    exact (SimpleGraph.mem_neighborFinset G w u).mp (Finset.mem_inter.mp (hEqM.symm ▸ hu)).1
  have hall_adj' : ∀ w, μ₀.val w = w → ∀ z, μ₀.val z ≠ z → G.Adj w z := fun w hw z hz ↦
    hall_adj w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  -- Step 2: Zero cross-`M_k` edges between `U` and `M`.
  have hno_cross : ∀ w, μ₀.val w = w → ∀ v, μ₀.val v ≠ v → ¬(p.rank w v ≤ k ∧ p.rank v w ≤ k) := by
    intro w hfw v hv_mv ⟨hrw, hrv⟩
    have hwU : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfw⟩
    obtain ⟨μ₀', hmaxCard', hfix'⟩ :=
      swapOne_maxCard_good hmaxCard hfw hv_mv (hall_adj' w hfw v hv_mv) hrw hrv
    have hmax' : IsMaxGoodMatching G p k μ₀' := isMaxGoodMatching_of_maxCard hmaxCard'
    let U' : Finset α := Finset.univ.filter fun t ↦ μ₀'.val t = t
    let u := μ₀.val v
    have hmu : μ₀.val u = v := μ₀.2 v
    have hu_mv : μ₀.val u ≠ u := fun h ↦ hv_mv (h.symm.trans hmu)
    have huM : u ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_mv⟩
    have hU'_eq : U' = insert u (U.erase w) := by
      ext t
      simp only [U', U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, hfix' t]
      tauto
    have hu_notU : u ∉ U := fun h ↦ hu_mv (hfixU u h)
    have hU'_card : U'.card = 6 := by
      rw [hU'_eq, Finset.card_insert_of_notMem (fun h ↦ hu_notU (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem hwU, hU_card]
    have hdic := even_minDeg_sub_four_unmatched_dichotomy p heven hmin hdeg_le hno hmax'
    rcases hdic with ⟨h4, _⟩ | ⟨_, a', b', c', x', y', z', hU'6,
        _, _, _, _, _, _, ha'x', ha'y', ha'z', hb'x', hb'y', hb'z', hc'x', hc'y', hc'z',
        _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · change U'.card = 4 at h4; omega
    · have hU'6' : U' = {a', b', c', x', y', z'} := hU'6
      have hu_in_set : u ∈ ({a', b', c', x', y', z'} : Finset α) :=
        hU'6' ▸ (hU'_eq ▸ Finset.mem_insert_self u _)
      have hall_u : ∀ t ∈ U', t ≠ u → G.Adj u t := by
        intro t ht htu
        rw [hU'_eq, Finset.mem_insert] at ht
        rcases ht with ht | ht'
        · exact absurd ht htu
        · exact (hall_adj t (Finset.mem_erase.mp ht').2 u huM).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_set
      rcases hu_in_set with h_eq | h_eq | h_eq | h_eq | h_eq | h_eq
      · exact h1 (h_eq ▸ hall_u x' (hU'6' ▸ by simp) (h_eq ▸ ha'x'.symm))
      · exact h4 (h_eq ▸ hall_u x' (hU'6' ▸ by simp) (h_eq ▸ hb'x'.symm))
      · exact h7 (h_eq ▸ hall_u x' (hU'6' ▸ by simp) (h_eq ▸ hc'x'.symm))
      · exact h1 (h_eq ▸ hall_u a' (hU'6' ▸ by simp) (h_eq ▸ ha'x')).symm
      · exact h2 (h_eq ▸ hall_u a' (hU'6' ▸ by simp) (h_eq ▸ ha'y')).symm
      · exact h3 (h_eq ▸ hall_u a' (hU'6' ▸ by simp) (h_eq ▸ ha'z')).symm
  -- Step 3: Helper applying `k3k3_no_top_core` to all 6 vertices of `U` once one triangle is cyclic.
  have hk1 : 1 ≤ k := by omega
  have hcyc_kills : ∀ {a₁ b₁ c₁ x₁ y₁ z₁ : α},
      U = {a₁, b₁, c₁, x₁, y₁, z₁} →
      a₁ ≠ b₁ → a₁ ≠ c₁ → b₁ ≠ c₁ → x₁ ≠ y₁ → x₁ ≠ z₁ → y₁ ≠ z₁ →
      a₁ ≠ x₁ → a₁ ≠ y₁ → a₁ ≠ z₁ → b₁ ≠ x₁ → b₁ ≠ y₁ → b₁ ≠ z₁ →
      c₁ ≠ x₁ → c₁ ≠ y₁ → c₁ ≠ z₁ →
      G.Adj a₁ b₁ → G.Adj b₁ c₁ → G.Adj c₁ a₁ →
      G.Adj x₁ y₁ → G.Adj y₁ z₁ → G.Adj z₁ x₁ →
      ¬G.Adj a₁ x₁ → ¬G.Adj a₁ y₁ → ¬G.Adj a₁ z₁ →
      ¬G.Adj b₁ x₁ → ¬G.Adj b₁ y₁ → ¬G.Adj b₁ z₁ →
      ¬G.Adj c₁ x₁ → ¬G.Adj c₁ y₁ → ¬G.Adj c₁ z₁ →
      p.rank a₁ b₁ = 1 → p.rank b₁ c₁ = 1 → p.rank c₁ a₁ = 1 →
      p.rank a₁ c₁ = k + 1 → p.rank b₁ a₁ = k + 1 → p.rank c₁ b₁ = k + 1 →
      ∀ u ∈ M, ∀ w ∈ U, k < p.rank u w := by
    intro a₁ b₁ c₁ x₁ y₁ z₁ hU₁ ha₁b₁ ha₁c₁ hb₁c₁ hx₁y₁ hx₁z₁ hy₁z₁
      ha₁x₁ ha₁y₁ ha₁z₁ hb₁x₁ hb₁y₁ hb₁z₁ hc₁x₁ hc₁y₁ hc₁z₁
      ha₁b₁_a hb₁c₁_a hc₁a₁_a hx₁y₁_a hy₁z₁_a hz₁x₁_a
      hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9
      hr_ab hr_bc hr_ca hr_ac hr_ba hr_cb u huM w hwU
    have hu_mv : μ₀.val u ≠ u := (Finset.mem_filter.mp huM).2
    by_contra hle; push_neg at hle
    rw [hU₁] at hwU; simp only [Finset.mem_insert, Finset.mem_singleton] at hwU
    rcases hwU with hw | hw | hw | hw | hw | hw <;> rw [hw] at hle
    · exact k3k3_no_top_core p hreg hno hmax hU₁ ha₁b₁ ha₁c₁ hb₁c₁ hx₁y₁ hx₁z₁ hy₁z₁
        ha₁x₁ ha₁y₁ ha₁z₁ hb₁x₁ hb₁y₁ hb₁z₁ hc₁x₁ hc₁y₁ hc₁z₁
        hb₁c₁_a hy₁z₁_a hc₁a₁_a hn1 hn2 hn3 hr_bc hr_ca hr_cb hr_ac hall_adj' hno_cross hk1 hu_mv (Or.inl hle)
    · have hUr := hU₁.trans (finset6_rotL a₁ b₁ c₁ x₁ y₁ z₁)
      exact k3k3_no_top_core p hreg hno hmax hUr hb₁c₁ ha₁b₁.symm ha₁c₁.symm hx₁y₁ hx₁z₁ hy₁z₁
        hb₁x₁ hb₁y₁ hb₁z₁ hc₁x₁ hc₁y₁ hc₁z₁ ha₁x₁ ha₁y₁ ha₁z₁
        hc₁a₁_a hy₁z₁_a ha₁b₁_a hn4 hn5 hn6 hr_ca hr_ab hr_ac hr_ba hall_adj' hno_cross hk1 hu_mv (Or.inl hle)
    · have hUr := (hU₁.trans (finset6_rotL a₁ b₁ c₁ x₁ y₁ z₁)).trans (finset6_rotL b₁ c₁ a₁ x₁ y₁ z₁)
      exact k3k3_no_top_core p hreg hno hmax hUr ha₁c₁.symm hb₁c₁.symm ha₁b₁ hx₁y₁ hx₁z₁ hy₁z₁
        hc₁x₁ hc₁y₁ hc₁z₁ ha₁x₁ ha₁y₁ ha₁z₁ hb₁x₁ hb₁y₁ hb₁z₁
        ha₁b₁_a hy₁z₁_a hb₁c₁_a hn7 hn8 hn9 hr_ab hr_bc hr_ba hr_cb hall_adj' hno_cross hk1 hu_mv (Or.inl hle)
    · exact k3k3_no_top_core p hreg hno hmax hU₁ ha₁b₁ ha₁c₁ hb₁c₁ hx₁y₁ hx₁z₁ hy₁z₁
        ha₁x₁ ha₁y₁ ha₁z₁ hb₁x₁ hb₁y₁ hb₁z₁ hc₁x₁ hc₁y₁ hc₁z₁
        hb₁c₁_a hy₁z₁_a hc₁a₁_a hn1 hn2 hn3 hr_bc hr_ca hr_cb hr_ac hall_adj' hno_cross hk1 hu_mv (Or.inr hle)
    · have hUr := hU₁.trans (finset6_rotR a₁ b₁ c₁ x₁ y₁ z₁)
      exact k3k3_no_top_core p hreg hno hmax hUr ha₁b₁ ha₁c₁ hb₁c₁ hy₁z₁ hx₁y₁.symm hx₁z₁.symm
        ha₁y₁ ha₁z₁ ha₁x₁ hb₁y₁ hb₁z₁ hb₁x₁ hc₁y₁ hc₁z₁ hc₁x₁
        hb₁c₁_a hz₁x₁_a hc₁a₁_a hn2 hn3 hn1 hr_bc hr_ca hr_cb hr_ac hall_adj' hno_cross hk1 hu_mv (Or.inr hle)
    · have hUr := (hU₁.trans (finset6_rotR a₁ b₁ c₁ x₁ y₁ z₁)).trans (finset6_rotR a₁ b₁ c₁ y₁ z₁ x₁)
      exact k3k3_no_top_core p hreg hno hmax hUr ha₁b₁ ha₁c₁ hb₁c₁ hx₁z₁.symm hy₁z₁.symm hx₁y₁
        ha₁z₁ ha₁x₁ ha₁y₁ hb₁z₁ hb₁x₁ hb₁y₁ hc₁z₁ hc₁x₁ hc₁y₁
        hb₁c₁_a hx₁y₁_a hc₁a₁_a hn3 hn1 hn2 hr_bc hr_ca hr_cb hr_ac hall_adj' hno_cross hk1 hu_mv (Or.inr hle)
  -- Step 4: At least one of `{a, b, c}` or `{x, y, z}` is a cyclic 3-party.
  have hno_top : ∀ u ∈ M, ∀ w ∈ U, k < p.rank u w := by
    rcases triangle_cyclic_or_unblocked p hk1 hab_a hbc_a hca_a with
      ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨p₁, p₂, p₃, hp_or, hnp12, hnp13⟩
    · exact hcyc_kills hU hab hac hbc hxy hxz hyz hax hay haz hbx hby hbz hcx hcy hcz
        hab_a hbc_a hca_a hxy_a hyz_a hzx_a hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
        h1 h2 h3 h4 h5 h6
    · exact hcyc_kills (hU.trans (finset6_swap23 a b c x y z)) hac hab hbc.symm hxy hxz hyz hax hay haz hcx hcy hcz hbx hby hbz
        hca_a.symm hbc_a.symm hab_a.symm hxy_a hyz_a hzx_a
        hn_ax hn_ay hn_az hn_cx hn_cy hn_cz hn_bx hn_by hn_bz h1 h2 h3 h4 h5 h6
    · rcases triangle_cyclic_or_unblocked p hk1 hxy_a hyz_a hzx_a with
        ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨q₁, q₂, q₃, hq_or, hnq12, hnq13⟩
      · exact hcyc_kills (hU.trans (finset6_swapTri a b c x y z)) hxy hxz hyz hab hac hbc
          hax.symm hbx.symm hcx.symm hay.symm hby.symm hcy.symm haz.symm hbz.symm hcz.symm
          hxy_a hyz_a hzx_a hab_a hbc_a hca_a
          (fun h ↦ hn_ax h.symm) (fun h ↦ hn_bx h.symm) (fun h ↦ hn_cx h.symm)
          (fun h ↦ hn_ay h.symm) (fun h ↦ hn_by h.symm) (fun h ↦ hn_cy h.symm)
          (fun h ↦ hn_az h.symm) (fun h ↦ hn_bz h.symm) (fun h ↦ hn_cz h.symm)
          h1 h2 h3 h4 h5 h6
      · exact hcyc_kills ((hU.trans (finset6_swapTri a b c x y z)).trans (finset6_swap23 x y z a b c))
          hxz hxy hyz.symm hab hac hbc
          hax.symm hbx.symm hcx.symm haz.symm hbz.symm hcz.symm hay.symm hby.symm hcy.symm
          hzx_a.symm hyz_a.symm hxy_a.symm hab_a hbc_a hca_a
          (fun h ↦ hn_ax h.symm) (fun h ↦ hn_bx h.symm) (fun h ↦ hn_cx h.symm)
          (fun h ↦ hn_az h.symm) (fun h ↦ hn_bz h.symm) (fun h ↦ hn_cz h.symm)
          (fun h ↦ hn_ay h.symm) (fun h ↦ hn_by h.symm) (fun h ↦ hn_cy h.symm)
          h1 h2 h3 h4 h5 h6
      · exfalso
        have hp_props : p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ G.Adj p₂ p₃ ∧
            U = {p₁, p₂, p₃, x, y, z} ∧
            (∀ t, (t = x ∨ t = y ∨ t = z) → ¬G.Adj p₁ t ∧ ¬G.Adj p₂ t ∧ ¬G.Adj p₃ t) := by
          rcases hp_or with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨hab, hac, hbc, hbc_a, hU,
              fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩⟩
          · exact ⟨hbc, hab.symm, hac.symm, hca_a, hU.trans (finset6_rotL _ _ _ _ _ _),
              fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩⟩
          · exact ⟨hac.symm, hbc.symm, hab, hab_a,
              (hU.trans (finset6_rotL _ _ _ _ _ _)).trans (finset6_rotL _ _ _ _ _ _),
              fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩⟩
        obtain ⟨hp12, hp13, hp23, hp23_a, hUp_xyz, hno_pq⟩ := hp_props
        have hq_props : q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧ G.Adj q₂ q₃ ∧
            (q₁ = x ∨ q₁ = y ∨ q₁ = z) ∧ (q₂ = x ∨ q₂ = y ∨ q₂ = z) ∧ (q₃ = x ∨ q₃ = y ∨ q₃ = z) ∧
            U = {p₁, p₂, p₃, q₁, q₂, q₃} := by
          rcases hq_or with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨hxy, hxz, hyz, hyz_a, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hUp_xyz⟩
          · exact ⟨hyz, hxy.symm, hxz.symm, hzx_a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl,
              hUp_xyz.trans (finset6_rotR _ _ _ _ _ _)⟩
          · exact ⟨hxz.symm, hyz.symm, hxy, hxy_a, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl),
              (hUp_xyz.trans (finset6_rotR _ _ _ _ _ _)).trans (finset6_rotR _ _ _ _ _ _)⟩
        obtain ⟨hq12, hq13, hq23, hq23_a, hq1T, hq2T, hq3T, hUpq⟩ := hq_props
        have hdisj_pq : ∀ s ∈ ({p₁, p₂, p₃} : Finset α), ∀ t ∈ ({q₁, q₂, q₃} : Finset α), s ≠ t ∧ ¬G.Adj s t := by
          intro s hs t ht
          have htT : t = x ∨ t = y ∨ t = z := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          have hne_st : s ≠ t := by
            rcases hs with rfl | rfl | rfl <;>
            rcases hp_or with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            rcases htT with rfl | rfl | rfl <;> assumption
          have hnadj_st : ¬G.Adj s t := by
            rcases hs with rfl | rfl | rfl
            · exact (hno_pq t htT).1
            · exact (hno_pq t htT).2.1
            · exact (hno_pq t htT).2.2
          exact ⟨hne_st, hnadj_st⟩
        exact k3k3_not_both_unblocked p hreg hno hmax hUpq hp12 hp13 hq12 hq13 hp23_a hq23_a
          hdisj_pq hnp12 hnp13 hnq12 hnq13
  -- Step 5: Pick a cyclic triangle and a safe orientation of the opposite triangle, then apply
  -- `k3k3_oriented_forces_ge_ten`.
  have hno_top' : ∀ u, μ₀.val u ≠ u → ∀ w, μ₀.val w = w → k < p.rank u w := fun u hu w hw ↦
    hno_top u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
  have horient_safe : ∀ {a₁ b₁ c₁ x₁ y₁ z₁ : α},
      (Finset.univ.filter fun w ↦ μ₀.val w = w) = {a₁, b₁, c₁, x₁, y₁, z₁} →
      a₁ ≠ b₁ → a₁ ≠ c₁ → b₁ ≠ c₁ → x₁ ≠ y₁ → x₁ ≠ z₁ → y₁ ≠ z₁ →
      a₁ ≠ x₁ → a₁ ≠ y₁ → a₁ ≠ z₁ → b₁ ≠ x₁ → b₁ ≠ y₁ → b₁ ≠ z₁ →
      c₁ ≠ x₁ → c₁ ≠ y₁ → c₁ ≠ z₁ →
      G.Adj a₁ b₁ → G.Adj b₁ c₁ → G.Adj c₁ a₁ →
      G.Adj x₁ y₁ → G.Adj y₁ z₁ → G.Adj z₁ x₁ →
      ¬G.Adj a₁ x₁ → ¬G.Adj a₁ y₁ → ¬G.Adj a₁ z₁ →
      ¬G.Adj b₁ x₁ → ¬G.Adj b₁ y₁ → ¬G.Adj b₁ z₁ →
      ¬G.Adj c₁ x₁ → ¬G.Adj c₁ y₁ → ¬G.Adj c₁ z₁ →
      p.rank a₁ b₁ = 1 → p.rank b₁ c₁ = 1 → p.rank c₁ a₁ = 1 →
      p.rank a₁ c₁ = k + 1 → p.rank b₁ a₁ = k + 1 → p.rank c₁ b₁ = k + 1 → 10 ≤ k := by
    intro a₁ b₁ c₁ x₁ y₁ z₁ hU₁ ha₁b₁ ha₁c₁ hb₁c₁ hx₁y₁ hx₁z₁ hy₁z₁
      ha₁x₁ ha₁y₁ ha₁z₁ hb₁x₁ hb₁y₁ hb₁z₁ hc₁x₁ hc₁y₁ hc₁z₁
      ha₁b₁_a hb₁c₁_a hc₁a₁_a hx₁y₁_a hy₁z₁_a hz₁x₁_a
      hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9
      hr1 hr2 hr3 hr4 hr5 hr6
    rcases triangle_cyclic_or_unblocked p hk1 hx₁y₁_a hy₁z₁_a hz₁x₁_a with
      ⟨_, hyz1, hzx1, hxz1, _, hzy1⟩ | ⟨_, hzy1, hyx1, hxy1, _, hyz1⟩ | ⟨q₁, q₂, q₃, hq_or, hnq12, hnq13⟩
    · exact k3k3_oriented_forces_ge_ten p hk hcard hreg hno hmax hU₁ ha₁b₁ ha₁c₁ hb₁c₁ hx₁y₁ hx₁z₁ hy₁z₁
        ha₁x₁ ha₁y₁ ha₁z₁ hb₁x₁ hb₁y₁ hb₁z₁ hc₁x₁ hc₁y₁ hc₁z₁
        ha₁b₁_a hb₁c₁_a hc₁a₁_a hx₁y₁_a hy₁z₁_a hz₁x₁_a
        hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hr1 hr2 hr3 hr4 hr5 hr6
        (Or.inl ⟨hyz1, hzx1, hzy1, hxz1⟩) hall_adj' hno_top'
    · exact k3k3_oriented_forces_ge_ten p hk hcard hreg hno hmax
        (hU₁.trans (finset6_swap56 a₁ b₁ c₁ x₁ y₁ z₁))
        ha₁b₁ ha₁c₁ hb₁c₁ hx₁z₁ hx₁y₁ hy₁z₁.symm
        ha₁x₁ ha₁z₁ ha₁y₁ hb₁x₁ hb₁z₁ hb₁y₁ hc₁x₁ hc₁z₁ hc₁y₁
        ha₁b₁_a hb₁c₁_a hc₁a₁_a hz₁x₁_a.symm hy₁z₁_a.symm hx₁y₁_a.symm
        hn1 hn3 hn2 hn4 hn6 hn5 hn7 hn9 hn8 hr1 hr2 hr3 hr4 hr5 hr6
        (Or.inl ⟨hzy1, hyx1, hyz1, hxy1⟩) hall_adj' hno_top'
    · rcases hq_or with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact k3k3_oriented_forces_ge_ten p hk hcard hreg hno hmax hU₁ ha₁b₁ ha₁c₁ hb₁c₁ hx₁y₁ hx₁z₁ hy₁z₁
          ha₁x₁ ha₁y₁ ha₁z₁ hb₁x₁ hb₁y₁ hb₁z₁ hc₁x₁ hc₁y₁ hc₁z₁
          ha₁b₁_a hb₁c₁_a hc₁a₁_a hx₁y₁_a hy₁z₁_a hz₁x₁_a
          hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hr1 hr2 hr3 hr4 hr5 hr6
          (Or.inr ⟨hnq12, hnq13⟩) hall_adj' hno_top'
      · exact k3k3_oriented_forces_ge_ten p hk hcard hreg hno hmax
          (hU₁.trans (finset6_rotR _ _ _ _ _ _)) ha₁b₁ ha₁c₁ hb₁c₁ hy₁z₁ hx₁y₁.symm hx₁z₁.symm
          ha₁y₁ ha₁z₁ ha₁x₁ hb₁y₁ hb₁z₁ hb₁x₁ hc₁y₁ hc₁z₁ hc₁x₁
          ha₁b₁_a hb₁c₁_a hc₁a₁_a hy₁z₁_a hz₁x₁_a hx₁y₁_a
          hn2 hn3 hn1 hn5 hn6 hn4 hn8 hn9 hn7 hr1 hr2 hr3 hr4 hr5 hr6
          (Or.inr ⟨hnq12, hnq13⟩) hall_adj' hno_top'
      · exact k3k3_oriented_forces_ge_ten p hk hcard hreg hno hmax
          ((hU₁.trans (finset6_rotR _ _ _ _ _ _)).trans (finset6_rotR _ _ _ _ _ _))
          ha₁b₁ ha₁c₁ hb₁c₁ hx₁z₁.symm hy₁z₁.symm hx₁y₁
          ha₁z₁ ha₁x₁ ha₁y₁ hb₁z₁ hb₁x₁ hb₁y₁ hc₁z₁ hc₁x₁ hc₁y₁
          ha₁b₁_a hb₁c₁_a hc₁a₁_a hz₁x₁_a hx₁y₁_a hy₁z₁_a
          hn3 hn1 hn2 hn6 hn4 hn5 hn9 hn7 hn8 hr1 hr2 hr3 hr4 hr5 hr6
          (Or.inr ⟨hnq12, hnq13⟩) hall_adj' hno_top'
  rcases triangle_cyclic_or_unblocked p hk1 hab_a hbc_a hca_a with
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨p₁, p₂, p₃, hp_or, hnp12, hnp13⟩
  · exact horient_safe hU hab hac hbc hxy hxz hyz hax hay haz hbx hby hbz hcx hcy hcz
      hab_a hbc_a hca_a hxy_a hyz_a hzx_a hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
      h1 h2 h3 h4 h5 h6
  · exact horient_safe (hU.trans (finset6_swap23 a b c x y z)) hac hab hbc.symm hxy hxz hyz
      hax hay haz hcx hcy hcz hbx hby hbz hca_a.symm hbc_a.symm hab_a.symm hxy_a hyz_a hzx_a
      hn_ax hn_ay hn_az hn_cx hn_cy hn_cz hn_bx hn_by hn_bz h1 h2 h3 h4 h5 h6
  · rcases triangle_cyclic_or_unblocked p hk1 hxy_a hyz_a hzx_a with
      ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨q₁, q₂, q₃, hq_or, hnq12, hnq13⟩
    · exact horient_safe (hU.trans (finset6_swapTri a b c x y z)) hxy hxz hyz hab hac hbc
        hax.symm hbx.symm hcx.symm hay.symm hby.symm hcy.symm haz.symm hbz.symm hcz.symm
        hxy_a hyz_a hzx_a hab_a hbc_a hca_a
        (fun h ↦ hn_ax h.symm) (fun h ↦ hn_bx h.symm) (fun h ↦ hn_cx h.symm)
        (fun h ↦ hn_ay h.symm) (fun h ↦ hn_by h.symm) (fun h ↦ hn_cy h.symm)
        (fun h ↦ hn_az h.symm) (fun h ↦ hn_bz h.symm) (fun h ↦ hn_cz h.symm)
        h1 h2 h3 h4 h5 h6
    · exact horient_safe ((hU.trans (finset6_swapTri a b c x y z)).trans (finset6_swap23 x y z a b c))
        hxz hxy hyz.symm hab hac hbc
        hax.symm hbx.symm hcx.symm haz.symm hbz.symm hcz.symm hay.symm hby.symm hcy.symm
        hzx_a.symm hyz_a.symm hxy_a.symm hab_a hbc_a hca_a
        (fun h ↦ hn_ax h.symm) (fun h ↦ hn_bx h.symm) (fun h ↦ hn_cx h.symm)
        (fun h ↦ hn_az h.symm) (fun h ↦ hn_bz h.symm) (fun h ↦ hn_cz h.symm)
        (fun h ↦ hn_ay h.symm) (fun h ↦ hn_by h.symm) (fun h ↦ hn_cy h.symm)
        h1 h2 h3 h4 h5 h6
    · exfalso
      have hp_props : p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ G.Adj p₂ p₃ ∧
          U = {p₁, p₂, p₃, x, y, z} ∧
          (∀ t, (t = x ∨ t = y ∨ t = z) → ¬G.Adj p₁ t ∧ ¬G.Adj p₂ t ∧ ¬G.Adj p₃ t) := by
        rcases hp_or with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨hab, hac, hbc, hbc_a, hU,
            fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩⟩
        · exact ⟨hbc, hab.symm, hac.symm, hca_a, hU.trans (finset6_rotL _ _ _ _ _ _),
            fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩⟩
        · exact ⟨hac.symm, hbc.symm, hab, hab_a,
            (hU.trans (finset6_rotL _ _ _ _ _ _)).trans (finset6_rotL _ _ _ _ _ _),
            fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩⟩
      obtain ⟨hp12, hp13, hp23, hp23_a, hUp_xyz, hno_pq⟩ := hp_props
      have hq_props : q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧ G.Adj q₂ q₃ ∧
          (q₁ = x ∨ q₁ = y ∨ q₁ = z) ∧ (q₂ = x ∨ q₂ = y ∨ q₂ = z) ∧ (q₃ = x ∨ q₃ = y ∨ q₃ = z) ∧
          U = {p₁, p₂, p₃, q₁, q₂, q₃} := by
        rcases hq_or with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨hxy, hxz, hyz, hyz_a, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hUp_xyz⟩
        · exact ⟨hyz, hxy.symm, hxz.symm, hzx_a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl,
            hUp_xyz.trans (finset6_rotR _ _ _ _ _ _)⟩
        · exact ⟨hxz.symm, hyz.symm, hxy, hxy_a, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl),
            (hUp_xyz.trans (finset6_rotR _ _ _ _ _ _)).trans (finset6_rotR _ _ _ _ _ _)⟩
      obtain ⟨hq12, hq13, hq23, hq23_a, hq1T, hq2T, hq3T, hUpq⟩ := hq_props
      have hdisj_pq : ∀ s ∈ ({p₁, p₂, p₃} : Finset α), ∀ t ∈ ({q₁, q₂, q₃} : Finset α), s ≠ t ∧ ¬G.Adj s t := by
        intro s hs t ht
        have htT : t = x ∨ t = y ∨ t = z := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        have hne_st : s ≠ t := by
          rcases hs with rfl | rfl | rfl <;>
          rcases hp_or with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases htT with rfl | rfl | rfl <;> assumption
        have hnadj_st : ¬G.Adj s t := by
          rcases hs with rfl | rfl | rfl
          · exact (hno_pq t htT).1
          · exact (hno_pq t htT).2.1
          · exact (hno_pq t htT).2.2
        exact ⟨hne_st, hnadj_st⟩
      exact k3k3_not_both_unblocked p hreg hno hmax hUpq hp12 hp13 hq12 hq13 hp23_a hq23_a
        hdisj_pq hnp12 hnp13 hnq12 hnq13

/-- **Elimination of `K_3 ⊔ K_3` for `2 ≤ k ≤ 8` (`k3k3_forces_ge_nine`, corollary of `k3k3_forces_ge_ten`).** -/
theorem k3k3_forces_ge_nine [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmaxCard : IsMaxCardGoodMatching G p k μ₀)
    {a b c x y z : α}
    (hU : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, b, c, x, y, z})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hab_a : G.Adj a b) (hbc_a : G.Adj b c) (hca_a : G.Adj c a)
    (hxy_a : G.Adj x y) (hyz_a : G.Adj y z) (hzx_a : G.Adj z x)
    (hn_ax : ¬G.Adj a x) (hn_ay : ¬G.Adj a y) (hn_az : ¬G.Adj a z)
    (hn_bx : ¬G.Adj b x) (hn_by : ¬G.Adj b y) (hn_bz : ¬G.Adj b z)
    (hn_cx : ¬G.Adj c x) (hn_cy : ¬G.Adj c y) (hn_cz : ¬G.Adj c z) :
    9 ≤ k := by
  have := k3k3_forces_ge_ten p hk hcard hreg hno hmaxCard hU
    hab hac hbc hxy hxz hyz hax hay haz hbx hby hbz hcx hcy hcz
    hab_a hbc_a hca_a hxy_a hyz_a hzx_a hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
  omega

/-- **Elimination of `K_3 ⊔ K_3` for `2 ≤ k ≤ 5` (`k3k3_forces_ge_six`, corollary of `k3k3_forces_ge_ten`).** -/
theorem k3k3_forces_ge_six [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmaxCard : IsMaxCardGoodMatching G p k μ₀)
    {a b c x y z : α}
    (hU : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, b, c, x, y, z})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z)
    (hab_a : G.Adj a b) (hbc_a : G.Adj b c) (hca_a : G.Adj c a)
    (hxy_a : G.Adj x y) (hyz_a : G.Adj y z) (hzx_a : G.Adj z x)
    (hn_ax : ¬G.Adj a x) (hn_ay : ¬G.Adj a y) (hn_az : ¬G.Adj a z)
    (hn_bx : ¬G.Adj b x) (hn_by : ¬G.Adj b y) (hn_bz : ¬G.Adj b z)
    (hn_cx : ¬G.Adj c x) (hn_cy : ¬G.Adj c y) (hn_cz : ¬G.Adj c z) :
    6 ≤ k := by
  have := k3k3_forces_ge_nine p hk hcard hreg hno hmaxCard hU
    hab hac hbc hxy hxz hyz hax hay haz hbx hby hbz hcx hcy hcz
    hab_a hbc_a hca_a hxy_a hyz_a hzx_a hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
  omega


/-! ### Part 3: `K_3 ⊔ K_1` structural laws (valid for all `k ≥ 2`) -/

/-- Bundled `K_3 ⊔ K_1` configuration for a maximal `M_k`-matching `μ₀` in a `2k`-regular
`(2k + 4)`-vertex graph with no `k`-stable matching (oriented so `a → b → c → a` is rank 1). -/
private structure K3K1Ctx [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) where
  hk : 2 ≤ k
  hcard : Fintype.card α = 2 * k + 4
  hreg : ∀ v, G.degree v = 2 * k
  hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ
  μ₀ : Matching α
  hmax : IsMaxGoodMatching G p k μ₀
  a : α
  b : α
  c : α
  d : α
  hab : a ≠ b
  hac : a ≠ c
  had : a ≠ d
  hbc : b ≠ c
  hbd : b ≠ d
  hcd : c ≠ d
  hU : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, b, c, d}
  hab_a : G.Adj a b
  hbc_a : G.Adj b c
  hca_a : G.Adj c a
  hda : ¬G.Adj d a
  hdb : ¬G.Adj d b
  hdc : ¬G.Adj d c
  hr_ab : p.rank a b = 1
  hr_bc : p.rank b c = 1
  hr_ca : p.rank c a = 1
  hr_ac : p.rank a c = k + 1
  hr_ba : p.rank b a = k + 1
  hr_cb : p.rank c b = k + 1
  hno_cross_B : ∀ u, (u = a ∨ u = b ∨ u = c) → ∀ y, μ₀.val y ≠ y → G.Adj u y →
    ¬(p.rank u y ≤ k ∧ p.rank y u ≤ k)

namespace K3K1Ctx

variable [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {k : ℕ}

/-- Cyclically rotate `(a, b, c) ↦ (b, c, a)` preserving all `K_3 ⊔ K_1` invariants. -/
private def rot (ctx : K3K1Ctx G p k) : K3K1Ctx G p k where
  hk := ctx.hk
  hcard := ctx.hcard
  hreg := ctx.hreg
  hno := ctx.hno
  μ₀ := ctx.μ₀
  hmax := ctx.hmax
  a := ctx.b; b := ctx.c; c := ctx.a; d := ctx.d
  hab := ctx.hbc; hac := ctx.hab.symm; had := ctx.hbd
  hbc := ctx.hac.symm; hbd := ctx.hcd; hcd := ctx.had
  hU := ctx.hU.trans (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  hab_a := ctx.hbc_a; hbc_a := ctx.hca_a; hca_a := ctx.hab_a
  hda := ctx.hdb; hdb := ctx.hdc; hdc := ctx.hda
  hr_ab := ctx.hr_bc; hr_bc := ctx.hr_ca; hr_ca := ctx.hr_ab
  hr_ac := ctx.hr_ba; hr_ba := ctx.hr_cb; hr_cb := ctx.hr_ac
  hno_cross_B := fun u hu y hy huy ↦ ctx.hno_cross_B u (by rcases hu with h | h | h <;> simp [h]) y hy huy

/-- Replace `μ₀` by another maximal `M_k`-matching with the same fixed-point set. -/
private def withMatching (ctx : K3K1Ctx G p k) (μ₀' : Matching α)
    (hmax' : IsMaxGoodMatching G p k μ₀')
    (hfix : ∀ v, μ₀'.val v = v ↔ ctx.μ₀.val v = v) : K3K1Ctx G p k where
  hk := ctx.hk
  hcard := ctx.hcard
  hreg := ctx.hreg
  hno := ctx.hno
  μ₀ := μ₀'
  hmax := hmax'
  a := ctx.a; b := ctx.b; c := ctx.c; d := ctx.d
  hab := ctx.hab; hac := ctx.hac; had := ctx.had
  hbc := ctx.hbc; hbd := ctx.hbd; hcd := ctx.hcd
  hU := by
    have : (Finset.univ.filter fun w ↦ μ₀'.val w = w) =
        Finset.univ.filter fun w ↦ ctx.μ₀.val w = w := by
      ext w; simp [hfix w]
    exact this.trans ctx.hU
  hab_a := ctx.hab_a; hbc_a := ctx.hbc_a; hca_a := ctx.hca_a
  hda := ctx.hda; hdb := ctx.hdb; hdc := ctx.hdc
  hr_ab := ctx.hr_ab; hr_bc := ctx.hr_bc; hr_ca := ctx.hr_ca
  hr_ac := ctx.hr_ac; hr_ba := ctx.hr_ba; hr_cb := ctx.hr_cb
  hno_cross_B := fun u hu y hy huy ↦ ctx.hno_cross_B u hu y (fun h ↦ hy ((hfix y).mpr h)) huy

private def U (ctx : K3K1Ctx G p k) : Finset α :=
  Finset.univ.filter fun w ↦ ctx.μ₀.val w = w

private def M (ctx : K3K1Ctx G p k) : Finset α :=
  Finset.univ.filter fun w ↦ ctx.μ₀.val w ≠ w

private def B (ctx : K3K1Ctx G p k) : Finset α := {ctx.a, ctx.b, ctx.c}

private def IsQ (ctx : K3K1Ctx G p k) (y z : α) : Prop :=
  ctx.μ₀.val y ≠ y ∧ ctx.μ₀.val z ≠ z ∧ ctx.μ₀.val y ≠ z ∧
  G.Adj y z ∧ p.rank y z ≤ k ∧ p.rank z y ≤ k

private instance (ctx : K3K1Ctx G p k) (y z : α) : Decidable (ctx.IsQ y z) := by
  unfold IsQ; infer_instance

private def Qnbrs (ctx : K3K1Ctx G p k) (v : α) : Finset α :=
  ctx.M.filter fun w ↦ ctx.IsQ v w

private def degQ (ctx : K3K1Ctx G p k) (v : α) : ℕ := (ctx.Qnbrs v).card

private def IsBot (ctx : K3K1Ctx G p k) (v w : α) : Prop :=
  ctx.μ₀.val v ≠ v ∧ ctx.μ₀.val w ≠ w ∧ ctx.μ₀.val v ≠ w ∧
  G.Adj v w ∧ k < p.rank v w ∧ k < p.rank w v

private instance (ctx : K3K1Ctx G p k) (v w : α) : Decidable (ctx.IsBot v w) := by
  unfold IsBot; infer_instance

private def BotNbrs (ctx : K3K1Ctx G p k) (v : α) : Finset α :=
  ctx.M.filter fun w ↦ ctx.IsBot v w

private def degBot (ctx : K3K1Ctx G p k) (v : α) : ℕ := (ctx.BotNbrs v).card

private def eB (ctx : K3K1Ctx G p k) (v : α) : ℕ := (G.neighborFinset v ∩ ctx.B).card

private def eU (ctx : K3K1Ctx G p k) (v : α) : ℕ := (G.neighborFinset v ∩ ctx.U).card

private def adjB (ctx : K3K1Ctx G p k) (v : α) : Prop :=
  G.Adj v ctx.a ∨ G.Adj v ctx.b ∨ G.Adj v ctx.c

private instance (ctx : K3K1Ctx G p k) (v : α) : Decidable (ctx.adjB v) := by
  unfold adjB; infer_instance

private def Z (ctx : K3K1Ctx G p k) : Finset α := ctx.M.filter fun v ↦ ¬ctx.adjB v

private def Rd (ctx : K3K1Ctx G p k) : Finset α := ctx.M.filter fun v ↦ p.rank v ctx.d ≤ k

private lemma mem_U_iff (ctx : K3K1Ctx G p k) (w : α) :
    w ∈ ctx.U ↔ w = ctx.a ∨ w = ctx.b ∨ w = ctx.c ∨ w = ctx.d := by
  change w ∈ Finset.univ.filter (fun w ↦ ctx.μ₀.val w = w) ↔ _
  rw [ctx.hU]; simp [Finset.mem_insert, Finset.mem_singleton]

private lemma fix_a (ctx : K3K1Ctx G p k) : ctx.μ₀.val ctx.a = ctx.a :=
  (Finset.mem_filter.mp ((ctx.mem_U_iff ctx.a).2 (Or.inl rfl))).2

private lemma fix_b (ctx : K3K1Ctx G p k) : ctx.μ₀.val ctx.b = ctx.b :=
  (Finset.mem_filter.mp ((ctx.mem_U_iff ctx.b).2 (Or.inr (Or.inl rfl)))).2

private lemma fix_c (ctx : K3K1Ctx G p k) : ctx.μ₀.val ctx.c = ctx.c :=
  (Finset.mem_filter.mp ((ctx.mem_U_iff ctx.c).2 (Or.inr (Or.inr (Or.inl rfl))))).2

private lemma fix_d (ctx : K3K1Ctx G p k) : ctx.μ₀.val ctx.d = ctx.d :=
  (Finset.mem_filter.mp ((ctx.mem_U_iff ctx.d).2 (Or.inr (Or.inr (Or.inr rfl))))).2

private lemma card_U (ctx : K3K1Ctx G p k) : ctx.U.card = 4 := by
  change (Finset.univ.filter fun w ↦ ctx.μ₀.val w = w).card = 4
  rw [ctx.hU]
  simp [Finset.card_insert_of_notMem, ctx.hab, ctx.hac, ctx.had, ctx.hbc, ctx.hbd, ctx.hcd]

private lemma card_M (ctx : K3K1Ctx G p k) : ctx.M.card = 2 * k := by
  have hdisj : Disjoint ctx.U ctx.M := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : ctx.U ∪ ctx.M = Finset.univ := by
    ext w; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hsum : ctx.U.card + ctx.M.card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have := ctx.card_U; have := ctx.hcard; omega

private lemma ne_U_of_mem_M (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M) :
    v ≠ ctx.a ∧ v ≠ ctx.b ∧ v ≠ ctx.c ∧ v ≠ ctx.d := by
  have hmv : ctx.μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
  exact ⟨fun h ↦ hmv (h ▸ ctx.fix_a), fun h ↦ hmv (h ▸ ctx.fix_b),
    fun h ↦ hmv (h ▸ ctx.fix_c), fun h ↦ hmv (h ▸ ctx.fix_d)⟩

private lemma mate_mem_M (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M) :
    ctx.μ₀.val v ∈ ctx.M := by
  have hmv : ctx.μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hmv (h.symm.trans (ctx.μ₀.2 v))⟩

private lemma mate_adj (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M) :
    G.Adj v (ctx.μ₀.val v) := by
  have hmv : ctx.μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
  rcases ctx.hmax.1 v with h | h
  · exact absurd h hmv
  · exact h

private lemma mate_rank_le (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M) :
    p.rank v (ctx.μ₀.val v) ≤ k :=
  ctx.hmax.2.1 v (Finset.mem_filter.mp hv).2

private lemma adj_d_of_mem_M (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M) :
    G.Adj ctx.d v := by
  have hsub : G.neighborFinset ctx.d ⊆ ctx.M := by
    intro w hw
    have hadj : G.Adj ctx.d w := (SimpleGraph.mem_neighborFinset G ctx.d w).mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix ↦ ?_⟩
    have hwU : w ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
    rcases (ctx.mem_U_iff w).1 hwU with rfl | rfl | rfl | rfl
    · exact ctx.hda hadj
    · exact ctx.hdb hadj
    · exact ctx.hdc hadj
    · exact G.loopless _ hadj
  have heq : G.neighborFinset ctx.d = ctx.M :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, ctx.hreg ctx.d, ctx.card_M])
  exact (SimpleGraph.mem_neighborFinset G ctx.d v).mp (heq.symm ▸ hv)

private lemma eU_eq_eB_add_one (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M) :
    ctx.eU v = ctx.eB v + 1 := by
  have hU_eq : ctx.U = insert ctx.d ctx.B := by
    ext w; rw [ctx.mem_U_iff]; simp only [B, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hd_notB : ctx.d ∉ ctx.B := by
    simp [B, ctx.had.symm, ctx.hbd.symm, ctx.hcd.symm]
  have hd_nb : ctx.d ∈ G.neighborFinset v :=
    (SimpleGraph.mem_neighborFinset G v ctx.d).mpr (ctx.adj_d_of_mem_M hv).symm
  have hinter : G.neighborFinset v ∩ ctx.U = insert ctx.d (G.neighborFinset v ∩ ctx.B) := by
    rw [hU_eq]; ext w; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, rfl | h2⟩
      · left; rfl
      · right; exact ⟨h1, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hd_nb, Or.inl rfl⟩
      · exact ⟨h1, Or.inr h2⟩
  unfold eU eB
  rw [hinter, Finset.card_insert_of_notMem (fun h ↦ hd_notB (Finset.mem_inter.mp h).2)]

private lemma eB_le_three (ctx : K3K1Ctx G p k) (v : α) : ctx.eB v ≤ 3 := by
  have hB3 : ctx.B.card = 3 := by
    simp [B, Finset.card_insert_of_notMem, ctx.hab, ctx.hac, ctx.hbc]
  exact (Finset.card_le_card Finset.inter_subset_right).trans hB3.le

private lemma eB_pos_iff_adjB (ctx : K3K1Ctx G p k) (v : α) : 0 < ctx.eB v ↔ ctx.adjB v := by
  unfold eB adjB B
  rw [Finset.card_pos]
  constructor
  · rintro ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨hnb, huB⟩
    have hadj := (SimpleGraph.mem_neighborFinset G v u).mp hnb
    simp only [Finset.mem_insert, Finset.mem_singleton] at huB
    rcases huB with rfl | rfl | rfl
    · exact Or.inl hadj
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr hadj)
  · rintro (h | h | h)
    · exact ⟨ctx.a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v ctx.a).mpr h, by simp⟩⟩
    · exact ⟨ctx.b, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v ctx.b).mpr h, by simp⟩⟩
    · exact ⟨ctx.c, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v ctx.c).mpr h, by simp⟩⟩

private lemma IsQ_symm (ctx : K3K1Ctx G p k) {y z : α} (h : ctx.IsQ y z) : ctx.IsQ z y := by
  refine ⟨h.2.1, h.1, fun heq ↦ h.2.2.1 (by rw [← heq, ctx.μ₀.2 z]), h.2.2.2.1.symm,
    h.2.2.2.2.2, h.2.2.2.2.1⟩

private lemma IsQ_ne_mate (ctx : K3K1Ctx G p k) {y z : α} (h : ctx.IsQ y z) :
    y ≠ z ∧ y ≠ ctx.μ₀.val y ∧ z ≠ ctx.μ₀.val z ∧ y ≠ ctx.μ₀.val z ∧
    z ≠ ctx.μ₀.val y ∧ ctx.μ₀.val y ≠ ctx.μ₀.val z := by
  have hyz : y ≠ z := G.ne_of_adj h.2.2.2.1
  have hym : ctx.μ₀.val y ≠ y := h.1
  have hzm : ctx.μ₀.val z ≠ z := h.2.1
  have hmyz : ctx.μ₀.val y ≠ z := h.2.2.1
  have hmzy : ctx.μ₀.val z ≠ y := fun heq ↦ hmyz (by rw [← heq, ctx.μ₀.2 z])
  have hmxw : ctx.μ₀.val y ≠ ctx.μ₀.val z := fun heq ↦ hyz (by
    have h1 := ctx.μ₀.2 y; have h2 := ctx.μ₀.2 z; rw [heq] at h1; exact h1.symm.trans h2)
  exact ⟨hyz, hym.symm, hzm.symm, hmzy.symm, hmyz.symm, hmxw⟩

/-- **Law 1 (`k3k1_no_top_a`)**: No `y ∈ M` adjacent to `a` ranks `a` in its top `k`. -/
private lemma no_top_a (ctx : K3K1Ctx G p k) {y : α} (hy : y ∈ ctx.M)
    (hya : G.Adj y ctx.a) : k < p.rank y ctx.a := by
  by_contra hle; push_neg at hle
  let x := ctx.μ₀.val y
  have hx : x ∈ ctx.M := ctx.mate_mem_M hy
  have hmx : ctx.μ₀.val x = y := ctx.μ₀.2 y
  have hxy : x ≠ y := (Finset.mem_filter.mp hy).2
  have ⟨hya_ne, hyb_ne, hyc_ne, hyd_ne⟩ := ctx.ne_U_of_mem_M hy
  have ⟨hxa_ne, hxb_ne, hxc_ne, hxd_ne⟩ := ctx.ne_U_of_mem_M hx
  let S : Finset α := {y, ctx.a, ctx.b, ctx.c, ctx.d, x}
  have hS : ∀ t, t ∈ S ↔ ctx.μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [x]
      · simp [ctx.fix_a]
      · simp [ctx.fix_b]
      · simp [ctx.fix_c]
      · simp [ctx.fix_d]
      · simp [hmx]
    · rintro (h | h | h | h | h | h)
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, x]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_a] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_b] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_c] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_d] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, hmx] at this; simp [this.symm]
  obtain ⟨hgy, hga, hgb, hgc, hgd, hgx⟩ := swap3_eval
    hyb_ne hyc_ne hyd_ne hxy.symm ctx.hab ctx.hac ctx.had hxa_ne.symm
    ctx.hbd hxb_ne.symm ctx.hcd hxc_ne.symm
  let μ := patchMatching ctx.μ₀ S hS (swap3 y ctx.a ctx.b ctx.c ctx.d x)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hgy, hga]
      · rw [hga, hgy]
      · rw [hgb, hgc]
      · rw [hgc, hgb]
      · rw [hgd, hgx]
      · rw [hgx, hgd])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hgy]; simp
      · rw [hga]; simp
      · rw [hgb]; simp
      · rw [hgc]; simp
      · rw [hgd]; simp
      · rw [hgx]; simp)
  have hfy : μ.val y = ctx.a := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hfa : μ.val ctx.a = y := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hfb : μ.val ctx.b = ctx.c := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hfc : μ.val ctx.c = ctx.b := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hfd : μ.val ctx.d = x := by rw [patchMatching_of_mem (hx := by simp [S]), hgd]
  have hfx : μ.val x = ctx.d := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hfo : ∀ t, t ∉ S → μ.val t = ctx.μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → ctx.μ₀.val t ≠ t := fun t ht hf ↦ by
    have htU : t ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    rcases (ctx.mem_U_iff t).1 htU with rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfy]; exact hya_ne.symm
      · rw [hfa]; exact hya_ne
      · rw [hfb]; exact ctx.hbc.symm
      · rw [hfc]; exact ctx.hbc
      · rw [hfd]; exact hxd_ne
      · rw [hfx]; exact hxd_ne.symm
    · rw [hfo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl
      · right; rw [hfy]; exact hya
      · right; rw [hfa]; exact hya.symm
      · right; rw [hfb]; exact ctx.hbc_a
      · right; rw [hfc]; exact ctx.hbc_a.symm
      · right; rw [hfd]; exact ctx.adj_d_of_mem_M hx
      · right; rw [hfx]; exact (ctx.adj_d_of_mem_M hx).symm
    · rw [hfo t htS]; exact ctx.hmax.1 t
  apply ctx.hno μ
  refine ⟨hacc, fun s₁ s₂ ⟨hadj, hne_m, hs1, hs2⟩ ↦ ?_⟩
  have hdeg_le : ∀ v, G.degree v ≤ 2 * k := fun v ↦ (ctx.hreg v).le
  have hmk := perfect_matching_blocker_is_mk p hdeg_le hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hin : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = ctx.a ∨ t = ctx.d ∨ t = x := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hklt : k < p.rank t (μ.val t) := by omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfy] at hklt; omega
      · exact Or.inl rfl
      · rw [hfb, ctx.hr_bc] at hklt; have := ctx.hk; omega
      · rw [hfc, ctx.hr_cb] at hgt
        have hteq : s = ctx.a := p.rank_inj ctx.c s ctx.a hts ctx.hca_a (by rw [ctx.hr_ca]; omega)
        rw [hteq, hfa, ctx.hr_ac] at hgs
        have := p.rank_le ctx.a y hya.symm; have := ctx.hreg ctx.a; omega
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rw [hfo t htS] at hklt
      have := ctx.hmax.2.1 t (hnotS_mv t htS); omega
  have hin1 := hin s₁ s₂ hadj hs1 hs2
  have hin2 := hin s₂ s₁ hadj.symm hs2 hs1
  rcases hin1 with h1 | h1 | h1 <;> rcases hin2 with h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hne_m hs1 hs2 hmk
  · exact G.loopless _ hadj
  · exact ctx.hda hadj.symm
  · exact ctx.hno_cross_B ctx.a (Or.inl rfl) x (Finset.mem_filter.mp hx).2 hadj hmk
  · exact ctx.hda hadj
  · exact G.loopless _ hadj
  · exact hne_m hfd
  · exact ctx.hno_cross_B ctx.a (Or.inl rfl) x (Finset.mem_filter.mp hx).2 hadj.symm ⟨hmk.2, hmk.1⟩
  · exact hne_m hfx
  · exact G.loopless _ hadj

/-- **Law 1 (`k3k1_no_top_B`)**: No `y ∈ M` ranks any `u ∈ B = {a, b, c}` in its top `k`. -/
private lemma no_top_B (ctx : K3K1Ctx G p k) {y u : α} (hy : y ∈ ctx.M) (hu : u ∈ ctx.B)
    (hyu : G.Adj y u) : k < p.rank y u := by
  simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ctx.no_top_a hy hyu
  · exact ctx.rot.no_top_a hy hyu
  · exact ctx.rot.rot.no_top_a hy hyu

/-- **Law 2 (`Rd_mate_a`, matching `μ₅`)**: If `y ∈ R_d` and `x = μ₀(y)` is adjacent to `a`, then
`x ∈ R_d` and `rank_d(x) + k ≤ rank_d(y)`. -/
private lemma Rd_mate_a (ctx : K3K1Ctx G p k) {y : α} (hy : y ∈ ctx.M)
    (hryd : p.rank y ctx.d ≤ k) (hxa : G.Adj (ctx.μ₀.val y) ctx.a) :
    p.rank (ctx.μ₀.val y) ctx.d ≤ k ∧ p.rank ctx.d (ctx.μ₀.val y) + k ≤ p.rank ctx.d y := by
  let x := ctx.μ₀.val y
  have hx : x ∈ ctx.M := ctx.mate_mem_M hy
  have hmx : ctx.μ₀.val x = y := ctx.μ₀.2 y
  have hxy : x ≠ y := (Finset.mem_filter.mp hy).2
  have ⟨hya_ne, hyb_ne, hyc_ne, hyd_ne⟩ := ctx.ne_U_of_mem_M hy
  have ⟨hxa_ne, hxb_ne, hxc_ne, hxd_ne⟩ := ctx.ne_U_of_mem_M hx
  let S : Finset α := {x, ctx.a, ctx.b, ctx.c, y, ctx.d}
  have hS : ∀ t, t ∈ S ↔ ctx.μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [hmx]
      · simp [ctx.fix_a]
      · simp [ctx.fix_b]
      · simp [ctx.fix_c]
      · simp [x]
      · simp [ctx.fix_d]
    · rintro (h | h | h | h | h | h)
      · have := ctx.μ₀.2 t; rw [h, hmx] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_a] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_b] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_c] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, x]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_d] at this; simp [this.symm]
  obtain ⟨hgx, hga, hgb, hgc, hgy, hgd⟩ := swap3_eval
    hxb_ne hxc_ne hxy hxd_ne ctx.hab ctx.hac hya_ne.symm ctx.had
    hyb_ne.symm ctx.hbd hyc_ne.symm ctx.hcd
  let μ := patchMatching ctx.μ₀ S hS (swap3 x ctx.a ctx.b ctx.c y ctx.d)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hgx, hga]
      · rw [hga, hgx]
      · rw [hgb, hgc]
      · rw [hgc, hgb]
      · rw [hgy, hgd]
      · rw [hgd, hgy])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hgx]; simp
      · rw [hga]; simp
      · rw [hgb]; simp
      · rw [hgc]; simp
      · rw [hgy]; simp
      · rw [hgd]; simp)
  have hfx : μ.val x = ctx.a := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hfa : μ.val ctx.a = x := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hfb : μ.val ctx.b = ctx.c := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hfc : μ.val ctx.c = ctx.b := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hfy : μ.val y = ctx.d := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hfd : μ.val ctx.d = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgd]
  have hfo : ∀ t, t ∉ S → μ.val t = ctx.μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → ctx.μ₀.val t ≠ t := fun t ht hf ↦ by
    have htU : t ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    rcases (ctx.mem_U_iff t).1 htU with rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfx]; exact hxa_ne.symm
      · rw [hfa]; exact hxa_ne
      · rw [hfb]; exact ctx.hbc.symm
      · rw [hfc]; exact ctx.hbc
      · rw [hfy]; exact hyd_ne.symm
      · rw [hfd]; exact hyd_ne
    · rw [hfo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl
      · right; rw [hfx]; exact hxa
      · right; rw [hfa]; exact hxa.symm
      · right; rw [hfb]; exact ctx.hbc_a
      · right; rw [hfc]; exact ctx.hbc_a.symm
      · right; rw [hfy]; exact (ctx.adj_d_of_mem_M hy).symm
      · right; rw [hfd]; exact ctx.adj_d_of_mem_M hy
    · rw [hfo t htS]; exact ctx.hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall
    exact ctx.hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  have hdeg_le : ∀ v, G.degree v ≤ 2 * k := fun v ↦ (ctx.hreg v).le
  have hmk := perfect_matching_blocker_is_mk p hdeg_le hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hin : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = ctx.a ∨ t = ctx.d ∨ t = x := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hklt : k < p.rank t (μ.val t) := by omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · rw [hfb, ctx.hr_bc] at hklt; have := ctx.hk; omega
      · rw [hfc, ctx.hr_cb] at hgt
        have hteq : s = ctx.a := p.rank_inj ctx.c s ctx.a hts ctx.hca_a (by rw [ctx.hr_ca]; omega)
        rw [hteq, hfa, ctx.hr_ac] at hgs
        have := p.rank_le ctx.a x hxa.symm; have := ctx.hreg ctx.a; omega
      · rw [hfy] at hklt; omega
      · exact Or.inr (Or.inl rfl)
    · rw [hfo t htS] at hklt
      have := ctx.hmax.2.1 t (hnotS_mv t htS); omega
  have hin1 := hin s₁ s₂ hadj hs1 hs2
  have hin2 := hin s₂ s₁ hadj.symm hs2 hs1
  rcases hin1 with h1 | h1 | h1 <;> rcases hin2 with h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hne_m hs1 hs2 hmk
  · exact absurd hadj (G.loopless _)
  · exact absurd hadj.symm ctx.hda
  · exact absurd hfa hne_m
  · exact absurd hadj ctx.hda
  · exact absurd hadj (G.loopless _)
  · rw [hfd] at hs1; exact ⟨hmk.2, hs1⟩
  · exact absurd hfx hne_m
  · rw [hfd] at hs2; exact ⟨hmk.1, hs2⟩
  · exact absurd hadj (G.loopless _)

/-- **Law 2 (`Rd_mate`)**: If `y ∈ R_d` and `x = μ₀(y) ∉ Z`, then `x ∈ R_d` and
`rank_d(x) + k ≤ rank_d(y)`. -/
private lemma Rd_mate (ctx : K3K1Ctx G p k) {y : α} (hy : y ∈ ctx.M)
    (hryd : p.rank y ctx.d ≤ k) (hxB : ctx.adjB (ctx.μ₀.val y)) :
    p.rank (ctx.μ₀.val y) ctx.d ≤ k ∧ p.rank ctx.d (ctx.μ₀.val y) + k ≤ p.rank ctx.d y := by
  rcases hxB with h | h | h
  · exact ctx.Rd_mate_a hy hryd h
  · exact ctx.rot.Rd_mate_a hy hryd h
  · exact ctx.rot.rot.Rd_mate_a hy hryd h

/-- Matching `{x, a}, {b, c}, {z, d}` for `x = μ₀(z)` with `G.Adj x a` and `k < rank_x(d)` forces
`rank_z(x) + k ≤ rank_z(d)`. -/
private lemma mate_d_gap_a (ctx : K3K1Ctx G p k) {z : α} (hz : z ∈ ctx.M)
    (hxa : G.Adj (ctx.μ₀.val z) ctx.a) (hxnRd : k < p.rank (ctx.μ₀.val z) ctx.d) :
    p.rank z (ctx.μ₀.val z) + k ≤ p.rank z ctx.d := by
  let x := ctx.μ₀.val z
  have hx : x ∈ ctx.M := ctx.mate_mem_M hz
  have hmx : ctx.μ₀.val x = z := ctx.μ₀.2 z
  have hxz : x ≠ z := (Finset.mem_filter.mp hz).2
  have hz_mv : ctx.μ₀.val z ≠ z := (Finset.mem_filter.mp hz).2
  have ⟨hza_ne, hzb_ne, hzc_ne, hzd_ne⟩ := ctx.ne_U_of_mem_M hz
  have ⟨hxa_ne, hxb_ne, hxc_ne, hxd_ne⟩ := ctx.ne_U_of_mem_M hx
  let S : Finset α := {x, ctx.a, ctx.b, ctx.c, z, ctx.d}
  have hS : ∀ t, t ∈ S ↔ ctx.μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [hmx]
      · simp [ctx.fix_a]
      · simp [ctx.fix_b]
      · simp [ctx.fix_c]
      · simp [x]
      · simp [ctx.fix_d]
    · rintro (h | h | h | h | h | h)
      · have := ctx.μ₀.2 t; rw [h, hmx] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_a] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_b] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_c] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, x]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_d] at this; simp [this.symm]
  obtain ⟨hgx, hga, hgb, hgc, hgz, hgd⟩ := swap3_eval
    hxb_ne hxc_ne hxz hxd_ne ctx.hab ctx.hac hza_ne.symm ctx.had
    hzb_ne.symm ctx.hbd hzc_ne.symm ctx.hcd
  let μ := patchMatching ctx.μ₀ S hS (swap3 x ctx.a ctx.b ctx.c z ctx.d)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hgx, hga]
      · rw [hga, hgx]
      · rw [hgb, hgc]
      · rw [hgc, hgb]
      · rw [hgz, hgd]
      · rw [hgd, hgz])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hgx]; simp
      · rw [hga]; simp
      · rw [hgb]; simp
      · rw [hgc]; simp
      · rw [hgz]; simp
      · rw [hgd]; simp)
  have hfx : μ.val x = ctx.a := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hfa : μ.val ctx.a = x := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hfb : μ.val ctx.b = ctx.c := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hfc : μ.val ctx.c = ctx.b := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hfz : μ.val z = ctx.d := by rw [patchMatching_of_mem (hx := by simp [S]), hgz]
  have hfd : μ.val ctx.d = z := by rw [patchMatching_of_mem (hx := by simp [S]), hgd]
  have hfo : ∀ t, t ∉ S → μ.val t = ctx.μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → ctx.μ₀.val t ≠ t := fun t ht hf ↦ by
    have htU : t ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    rcases (ctx.mem_U_iff t).1 htU with rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfx]; exact hxa_ne.symm
      · rw [hfa]; exact hxa_ne
      · rw [hfb]; exact ctx.hbc.symm
      · rw [hfc]; exact ctx.hbc
      · rw [hfz]; exact hzd_ne.symm
      · rw [hfd]; exact hzd_ne
    · rw [hfo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl
      · right; rw [hfx]; exact hxa
      · right; rw [hfa]; exact hxa.symm
      · right; rw [hfb]; exact ctx.hbc_a
      · right; rw [hfc]; exact ctx.hbc_a.symm
      · right; rw [hfz]; exact (ctx.adj_d_of_mem_M hz).symm
      · right; rw [hfd]; exact ctx.adj_d_of_mem_M hz
    · rw [hfo t htS]; exact ctx.hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall; exact ctx.hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  have hmk := perfect_matching_blocker_is_mk p (fun t ↦ (ctx.hreg t).le) hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hin : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = x ∨ t = ctx.a ∨ t = z ∨ t = ctx.d := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hklt : k < p.rank t (μ.val t) := by omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hfb, ctx.hr_bc] at hklt; have := ctx.hk; omega
      · rw [hfc, ctx.hr_cb] at hgt
        have hteq : s = ctx.a := p.rank_inj ctx.c s ctx.a hts ctx.hca_a (by rw [ctx.hr_ca]; omega)
        rw [hteq, hfa, ctx.hr_ac] at hgs
        have := p.rank_le ctx.a x hxa.symm; have := ctx.hreg ctx.a; omega
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hfo t htS] at hklt
      have := ctx.hmax.2.1 t (hnotS_mv t htS); omega
  have hin1 := hin s₁ s₂ hadj hs1 hs2
  have hin2 := hin s₂ s₁ hadj.symm hs2 hs1
  have hxnRd' : k < p.rank x ctx.d := hxnRd
  rcases hin1 with h1 | h1 | h1 | h1 <;> rcases hin2 with h2 | h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hne_m hs1 hs2 hmk
  · exact absurd hadj (G.loopless _)
  · exact absurd hfx hne_m
  · rw [hfz] at hs2; exact hs2
  · omega
  · exact absurd hfa hne_m
  · exact absurd hadj (G.loopless _)
  · exact absurd hmk (ctx.hno_cross_B ctx.a (Or.inl rfl) z hz_mv hadj)
  · exact absurd hadj.symm ctx.hda
  · rw [hfz] at hs1; exact hs1
  · exact absurd ⟨hmk.2, hmk.1⟩ (ctx.hno_cross_B ctx.a (Or.inl rfl) z hz_mv hadj.symm)
  · exact absurd hadj (G.loopless _)
  · exact absurd hfz hne_m
  · omega
  · exact absurd hadj ctx.hda
  · exact absurd hfd hne_m
  · exact absurd hadj (G.loopless _)

/-- For any `z ∈ M` whose mate `x = μ₀(z)` has `adjB x` and `x ∉ R_d`,
`rank_z(x) + k ≤ rank_z(d)`. -/
private lemma mate_d_gap (ctx : K3K1Ctx G p k) {z : α} (hz : z ∈ ctx.M)
    (hxB : ctx.adjB (ctx.μ₀.val z)) (hxnRd : k < p.rank (ctx.μ₀.val z) ctx.d) :
    p.rank z (ctx.μ₀.val z) + k ≤ p.rank z ctx.d := by
  rcases hxB with h | h | h
  · exact ctx.mate_d_gap_a hz h hxnRd
  · exact ctx.rot.mate_d_gap_a hz h hxnRd
  · exact ctx.rot.rot.mate_d_gap_a hz h hxnRd

/-- Corollary of Law 2: No `μ₀`-mate pair with both endpoints outside `Z` can intersect `R_d`. -/
private lemma not_Rd_of_adjB_pair (ctx : K3K1Ctx G p k) {y : α} (hy : y ∈ ctx.M)
    (hyB : ctx.adjB y) (hxB : ctx.adjB (ctx.μ₀.val y)) : k < p.rank y ctx.d := by
  by_contra hle; push_neg at hle
  obtain ⟨hrxd, hdx⟩ := ctx.Rd_mate hy hle hxB
  have hx : ctx.μ₀.val y ∈ ctx.M := ctx.mate_mem_M hy
  have hmy : ctx.μ₀.val (ctx.μ₀.val y) = y := ctx.μ₀.2 y
  have hyB' : ctx.adjB (ctx.μ₀.val (ctx.μ₀.val y)) := hmy.symm ▸ hyB
  obtain ⟨_, hdy⟩ := ctx.Rd_mate hx hrxd hyB'
  rw [hmy] at hdy
  have := ctx.hk; omega

/-- **Law 3 (`Q_mate_a`, matching `μ₆`)**: If `{y, z} ∈ Q` with mates `x = μ₀(y)`, `w = μ₀(z)`,
`G.Adj x a`, and `x ∉ R_d`, then `{x, w} ∈ Q`, `rank_x(w) + k ≤ rank_x(a)`, and
`rank_w(x) + k ≤ rank_w(d)`. -/
private lemma Q_mate_a (ctx : K3K1Ctx G p k) {y z : α} (hq : ctx.IsQ y z)
    (hxa : G.Adj (ctx.μ₀.val y) ctx.a) (hxnRd : k < p.rank (ctx.μ₀.val y) ctx.d) :
    ctx.IsQ (ctx.μ₀.val y) (ctx.μ₀.val z) ∧
    p.rank (ctx.μ₀.val y) (ctx.μ₀.val z) + k ≤ p.rank (ctx.μ₀.val y) ctx.a ∧
    p.rank (ctx.μ₀.val z) (ctx.μ₀.val y) + k ≤ p.rank (ctx.μ₀.val z) ctx.d := by
  let x := ctx.μ₀.val y
  let w := ctx.μ₀.val z
  have hy : y ∈ ctx.M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩
  have hz : z ∈ ctx.M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1⟩
  have hx : x ∈ ctx.M := ctx.mate_mem_M hy
  have hw : w ∈ ctx.M := ctx.mate_mem_M hz
  have hmx : ctx.μ₀.val x = y := ctx.μ₀.2 y
  have hmw : ctx.μ₀.val w = z := ctx.μ₀.2 z
  obtain ⟨hyz, hyx, hzw, hyw, hzx, hxw⟩ := ctx.IsQ_ne_mate hq
  have ⟨hya_ne, hyb_ne, hyc_ne, hyd_ne⟩ := ctx.ne_U_of_mem_M hy
  have ⟨hza_ne, hzb_ne, hzc_ne, hzd_ne⟩ := ctx.ne_U_of_mem_M hz
  have ⟨hxa_ne, hxb_ne, hxc_ne, hxd_ne⟩ := ctx.ne_U_of_mem_M hx
  have ⟨hwa_ne, hwb_ne, hwc_ne, hwd_ne⟩ := ctx.ne_U_of_mem_M hw
  let S : Finset α := {x, ctx.a, ctx.b, ctx.c, y, z, w, ctx.d}
  have hS : ∀ t, t ∈ S ↔ ctx.μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [hmx]
      · simp [ctx.fix_a]
      · simp [ctx.fix_b]
      · simp [ctx.fix_c]
      · simp [x]
      · simp [w]
      · simp [hmw]
      · simp [ctx.fix_d]
    · rintro (h | h | h | h | h | h | h | h)
      · have := ctx.μ₀.2 t; rw [h, hmx] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_a] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_b] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_c] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, x]
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, w]
      · have := ctx.μ₀.2 t; rw [h, hmw] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_d] at this; simp [this.symm]
  obtain ⟨hgx, hga, hgb, hgc, hgy, hgz, hgw, hgd⟩ := swap4_eval
    hxb_ne hxc_ne hyx.symm hzx.symm hxw hxd_ne
    ctx.hab ctx.hac hya_ne.symm hza_ne.symm hwa_ne.symm ctx.had
    hyb_ne.symm hzb_ne.symm hwb_ne.symm ctx.hbd
    hyc_ne.symm hzc_ne.symm hwc_ne.symm ctx.hcd
    hyw hyd_ne hzw hzd_ne
  let μ := patchMatching ctx.μ₀ S hS (swap4 x ctx.a ctx.b ctx.c y z w ctx.d)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgx, hga]
      · rw [hga, hgx]
      · rw [hgb, hgc]
      · rw [hgc, hgb]
      · rw [hgy, hgz]
      · rw [hgz, hgy]
      · rw [hgw, hgd]
      · rw [hgd, hgw])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgx]; simp
      · rw [hga]; simp
      · rw [hgb]; simp
      · rw [hgc]; simp
      · rw [hgy]; simp
      · rw [hgz]; simp
      · rw [hgw]; simp [w]
      · rw [hgd]; simp [w])
  have hfx : μ.val x = ctx.a := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hfa : μ.val ctx.a = x := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hfb : μ.val ctx.b = ctx.c := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hfc : μ.val ctx.c = ctx.b := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hfy : μ.val y = z := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hfz : μ.val z = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgz]
  have hfw : μ.val w = ctx.d := by rw [patchMatching_of_mem (hx := by simp [S]), hgw]
  have hfd : μ.val ctx.d = w := by rw [patchMatching_of_mem (hx := by simp [S]), hgd]
  have hfo : ∀ t, t ∉ S → μ.val t = ctx.μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → ctx.μ₀.val t ≠ t := fun t ht hf ↦ by
    have htU : t ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    rcases (ctx.mem_U_iff t).1 htU with rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfx]; exact hxa_ne.symm
      · rw [hfa]; exact hxa_ne
      · rw [hfb]; exact ctx.hbc.symm
      · rw [hfc]; exact ctx.hbc
      · rw [hfy]; exact hyz.symm
      · rw [hfz]; exact hyz
      · rw [hfw]; exact hwd_ne.symm
      · rw [hfd]; exact hwd_ne
    · rw [hfo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; rw [hfx]; exact hxa
      · right; rw [hfa]; exact hxa.symm
      · right; rw [hfb]; exact ctx.hbc_a
      · right; rw [hfc]; exact ctx.hbc_a.symm
      · right; rw [hfy]; exact hq.2.2.2.1
      · right; rw [hfz]; exact hq.2.2.2.1.symm
      · right; rw [hfw]; exact (ctx.adj_d_of_mem_M hw).symm
      · right; rw [hfd]; exact ctx.adj_d_of_mem_M hw
    · rw [hfo t htS]; exact ctx.hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall
    exact ctx.hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  have hdeg_le : ∀ v, G.degree v ≤ 2 * k := fun v ↦ (ctx.hreg v).le
  have hmk := perfect_matching_blocker_is_mk p hdeg_le hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hin : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = ctx.a ∨ t = ctx.d ∨ t = x ∨ t = w := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hklt : k < p.rank t (μ.val t) := by omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · rw [hfb, ctx.hr_bc] at hklt; have := ctx.hk; omega
      · rw [hfc, ctx.hr_cb] at hgt
        have hteq : s = ctx.a := p.rank_inj ctx.c s ctx.a hts ctx.hca_a (by rw [ctx.hr_ca]; omega)
        rw [hteq, hfa, ctx.hr_ac] at hgs
        have := p.rank_le ctx.a x hxa.symm; have := ctx.hreg ctx.a; omega
      · rw [hfy] at hklt; have := hq.2.2.2.2.1; omega
      · rw [hfz] at hklt; have := hq.2.2.2.2.2; omega
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
    · rw [hfo t htS] at hklt
      have := ctx.hmax.2.1 t (hnotS_mv t htS); omega
  have hin1 := hin s₁ s₂ hadj hs1 hs2
  have hin2 := hin s₂ s₁ hadj.symm hs2 hs1
  have hxnRd' : k < p.rank x ctx.d := hxnRd
  rcases hin1 with h1 | h1 | h1 | h1 <;> rcases hin2 with h2 | h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hne_m hs1 hs2 hmk
  · exact absurd hadj (G.loopless _)
  · exact absurd hadj.symm ctx.hda
  · exact absurd hfa hne_m
  · exact absurd hmk (ctx.hno_cross_B ctx.a (Or.inl rfl) w (Finset.mem_filter.mp hw).2 hadj)
  · exact absurd hadj ctx.hda
  · exact absurd hadj (G.loopless _)
  · omega
  · exact absurd hfd hne_m
  · exact absurd hfx hne_m
  · omega
  · exact absurd hadj (G.loopless _)
  · rw [hfx] at hs1; rw [hfw] at hs2
    exact ⟨⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hw).2, by rw [hmx]; exact hyw,
      hadj, hmk.1, hmk.2⟩, hs1, hs2⟩
  · exact absurd ⟨hmk.2, hmk.1⟩ (ctx.hno_cross_B ctx.a (Or.inl rfl) w (Finset.mem_filter.mp hw).2 hadj.symm)
  · exact absurd hfw hne_m
  · rw [hfw] at hs1; rw [hfx] at hs2
    exact ⟨⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hw).2, by rw [hmx]; exact hyw,
      hadj.symm, hmk.2, hmk.1⟩, hs2, hs1⟩
  · exact absurd hadj (G.loopless _)

/-- **Law 3 (`Q_mate`)**: If `{y, z} ∈ Q`, `x = μ₀(y) ∉ Z ∪ R_d`, and `w = μ₀(z)`, then
`{x, w} ∈ Q`, `rank_x(w) + k ≤ rank_x(u)` for every `u ∈ N(x) ∩ B`, and `rank_w(x) + k ≤ rank_w(d)`
(in particular `w ∉ R_d`). -/
private lemma Q_mate (ctx : K3K1Ctx G p k) {y z : α} (hq : ctx.IsQ y z)
    (hxB : ctx.adjB (ctx.μ₀.val y)) (hxnRd : k < p.rank (ctx.μ₀.val y) ctx.d) :
    ctx.IsQ (ctx.μ₀.val y) (ctx.μ₀.val z) ∧
    (∀ u ∈ ctx.B, G.Adj (ctx.μ₀.val y) u → p.rank (ctx.μ₀.val y) (ctx.μ₀.val z) + k ≤ p.rank (ctx.μ₀.val y) u) ∧
    p.rank (ctx.μ₀.val z) (ctx.μ₀.val y) + k ≤ p.rank (ctx.μ₀.val z) ctx.d := by
  have h13 : ctx.IsQ (ctx.μ₀.val y) (ctx.μ₀.val z) ∧
      p.rank (ctx.μ₀.val z) (ctx.μ₀.val y) + k ≤ p.rank (ctx.μ₀.val z) ctx.d := by
    rcases hxB with h | h | h
    · have r := ctx.Q_mate_a hq h hxnRd; exact ⟨r.1, r.2.2⟩
    · have r := ctx.rot.Q_mate_a hq h hxnRd; exact ⟨r.1, r.2.2⟩
    · have r := ctx.rot.rot.Q_mate_a hq h hxnRd; exact ⟨r.1, r.2.2⟩
  refine ⟨h13.1, fun u hu hxu ↦ ?_, h13.2⟩
  simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact (ctx.Q_mate_a hq hxu hxnRd).2.1
  · exact (ctx.rot.Q_mate_a hq hxu hxnRd).2.1
  · exact (ctx.rot.rot.Q_mate_a hq hxu hxnRd).2.1

/-- Cardinality helper: if `r + k ≤ rank_x(u)` for every `u ∈ N(x) ∩ B` (and optionally also for `d`),
then `r + e_B(x) ≤ k + 1` (respectively `r + e_U(x) ≤ k + 1`). -/
private lemma rank_add_eB_le (ctx : K3K1Ctx G p k) {x w : α}
    (hrle : p.rank x w ≤ k)
    (hB : ∀ u ∈ ctx.B, G.Adj x u → p.rank x w + k ≤ p.rank x u) :
    p.rank x w + ctx.eB x ≤ k + 1 := by
  let S : Finset α := G.neighborFinset x ∩ ctx.B
  have hinj : Set.InjOn (p.rank x) (S : Set α) := by
    intro u₁ hu₁ u₂ hu₂ heq
    exact p.rank_inj x u₁ u₂
      ((SimpleGraph.mem_neighborFinset G x u₁).mp (Finset.mem_inter.mp hu₁).1)
      ((SimpleGraph.mem_neighborFinset G x u₂).mp (Finset.mem_inter.mp hu₂).1) heq
  have hmaps : Set.MapsTo (p.rank x) (S : Set α)
      (Finset.Icc (p.rank x w + k) (2 * k) : Set ℕ) := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨hnb, huB⟩
    have hxu := (SimpleGraph.mem_neighborFinset G x u).mp hnb
    exact Finset.mem_Icc.mpr ⟨hB u huB hxu, by have := p.rank_le x u hxu; have := ctx.hreg x; omega⟩
  have hle := Finset.card_le_card_of_injOn (p.rank x) hmaps hinj
  rw [Nat.card_Icc] at hle
  change ctx.eB x ≤ 2 * k + 1 - (p.rank x w + k) at hle
  omega

private lemma rank_add_eU_le (ctx : K3K1Ctx G p k) {x w : α} (_hx : x ∈ ctx.M)
    (hrle : p.rank x w ≤ k)
    (hB : ∀ u ∈ ctx.B, G.Adj x u → p.rank x w + k ≤ p.rank x u)
    (hd : p.rank x w + k ≤ p.rank x ctx.d) :
    p.rank x w + ctx.eU x ≤ k + 1 := by
  let S : Finset α := G.neighborFinset x ∩ ctx.U
  have hinj : Set.InjOn (p.rank x) (S : Set α) := by
    intro u₁ hu₁ u₂ hu₂ heq
    exact p.rank_inj x u₁ u₂
      ((SimpleGraph.mem_neighborFinset G x u₁).mp (Finset.mem_inter.mp hu₁).1)
      ((SimpleGraph.mem_neighborFinset G x u₂).mp (Finset.mem_inter.mp hu₂).1) heq
  have hmaps : Set.MapsTo (p.rank x) (S : Set α)
      (Finset.Icc (p.rank x w + k) (2 * k) : Set ℕ) := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨hnb, huU⟩
    have hxu := (SimpleGraph.mem_neighborFinset G x u).mp hnb
    refine Finset.mem_Icc.mpr ⟨?_, by have := p.rank_le x u hxu; have := ctx.hreg x; omega⟩
    rcases (ctx.mem_U_iff u).1 huU with rfl | rfl | rfl | rfl
    · exact hB ctx.a (by simp [B]) hxu
    · exact hB ctx.b (by simp [B]) hxu
    · exact hB ctx.c (by simp [B]) hxu
    · exact hd
  have hle := Finset.card_le_card_of_injOn (p.rank x) hmaps hinj
  rw [Nat.card_Icc] at hle
  change ctx.eU x ≤ 2 * k + 1 - (p.rank x w + k) at hle
  omega

/-- **Law 4 (`Rd_Q_killer_a`, matching `μ_NEW`)**: If `y ∈ R_d`, `x = μ₀(y)`, `{x, z} ∈ Q`, and
`w = μ₀(z)` is adjacent to `a`, then `w ∈ R_d` and `rank_d(w) + k ≤ rank_d(y)`. -/
private lemma Rd_Q_killer_a (ctx : K3K1Ctx G p k) {y z : α} (hy : y ∈ ctx.M)
    (hryd : p.rank y ctx.d ≤ k) (hq : ctx.IsQ (ctx.μ₀.val y) z)
    (hwa : G.Adj (ctx.μ₀.val z) ctx.a) :
    p.rank (ctx.μ₀.val z) ctx.d ≤ k ∧ p.rank ctx.d (ctx.μ₀.val z) + k ≤ p.rank ctx.d y := by
  let x := ctx.μ₀.val y
  let w := ctx.μ₀.val z
  have hx : x ∈ ctx.M := ctx.mate_mem_M hy
  have hz : z ∈ ctx.M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1⟩
  have hw : w ∈ ctx.M := ctx.mate_mem_M hz
  have hmx : ctx.μ₀.val x = y := ctx.μ₀.2 y
  have hmw : ctx.μ₀.val w = z := ctx.μ₀.2 z
  obtain ⟨hxz, hxy', hzw, hxw, hzy, hyw⟩ := ctx.IsQ_ne_mate hq
  rw [hmx] at hxy' hzy hyw
  have ⟨hya_ne, hyb_ne, hyc_ne, hyd_ne⟩ := ctx.ne_U_of_mem_M hy
  have ⟨hza_ne, hzb_ne, hzc_ne, hzd_ne⟩ := ctx.ne_U_of_mem_M hz
  have ⟨hxa_ne, hxb_ne, hxc_ne, hxd_ne⟩ := ctx.ne_U_of_mem_M hx
  have ⟨hwa_ne, hwb_ne, hwc_ne, hwd_ne⟩ := ctx.ne_U_of_mem_M hw
  let S : Finset α := {w, ctx.a, ctx.b, ctx.c, x, z, y, ctx.d}
  have hS : ∀ t, t ∈ S ↔ ctx.μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [hmw]
      · simp [ctx.fix_a]
      · simp [ctx.fix_b]
      · simp [ctx.fix_c]
      · simp [hmx]
      · simp [w]
      · simp [x]
      · simp [ctx.fix_d]
    · rintro (h | h | h | h | h | h | h | h)
      · have := ctx.μ₀.2 t; rw [h, hmw] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_a] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_b] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_c] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, hmx] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, w]
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, x]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_d] at this; simp [this.symm]
  obtain ⟨hgw, hga, hgb, hgc, hgx, hgz, hgy, hgd⟩ := swap4_eval
    hwb_ne hwc_ne hxw.symm hzw.symm hyw.symm hwd_ne
    ctx.hab ctx.hac hxa_ne.symm hza_ne.symm hya_ne.symm ctx.had
    hxb_ne.symm hzb_ne.symm hyb_ne.symm ctx.hbd
    hxc_ne.symm hzc_ne.symm hyc_ne.symm ctx.hcd
    hxy' hxd_ne hzy hzd_ne
  let μ := patchMatching ctx.μ₀ S hS (swap4 w ctx.a ctx.b ctx.c x z y ctx.d)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgw, hga]
      · rw [hga, hgw]
      · rw [hgb, hgc]
      · rw [hgc, hgb]
      · rw [hgx, hgz]
      · rw [hgz, hgx]
      · rw [hgy, hgd]
      · rw [hgd, hgy])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgw]; simp
      · rw [hga]; simp
      · rw [hgb]; simp
      · rw [hgc]; simp
      · rw [hgx]; simp [x]
      · rw [hgz]; simp [x]
      · rw [hgy]; simp
      · rw [hgd]; simp)
  have hfw : μ.val w = ctx.a := by rw [patchMatching_of_mem (hx := by simp [S]), hgw]
  have hfa : μ.val ctx.a = w := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hfb : μ.val ctx.b = ctx.c := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hfc : μ.val ctx.c = ctx.b := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hfx : μ.val x = z := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hfz : μ.val z = x := by rw [patchMatching_of_mem (hx := by simp [S]), hgz]
  have hfy : μ.val y = ctx.d := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hfd : μ.val ctx.d = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgd]
  have hfo : ∀ t, t ∉ S → μ.val t = ctx.μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → ctx.μ₀.val t ≠ t := fun t ht hf ↦ by
    have htU : t ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    rcases (ctx.mem_U_iff t).1 htU with rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfw]; exact hwa_ne.symm
      · rw [hfa]; exact hwa_ne
      · rw [hfb]; exact ctx.hbc.symm
      · rw [hfc]; exact ctx.hbc
      · rw [hfx]; exact hxz.symm
      · rw [hfz]; exact hxz
      · rw [hfy]; exact hyd_ne.symm
      · rw [hfd]; exact hyd_ne
    · rw [hfo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; rw [hfw]; exact hwa
      · right; rw [hfa]; exact hwa.symm
      · right; rw [hfb]; exact ctx.hbc_a
      · right; rw [hfc]; exact ctx.hbc_a.symm
      · right; rw [hfx]; exact hq.2.2.2.1
      · right; rw [hfz]; exact hq.2.2.2.1.symm
      · right; rw [hfy]; exact (ctx.adj_d_of_mem_M hy).symm
      · right; rw [hfd]; exact ctx.adj_d_of_mem_M hy
    · rw [hfo t htS]; exact ctx.hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall
    exact ctx.hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  have hdeg_le : ∀ v, G.degree v ≤ 2 * k := fun v ↦ (ctx.hreg v).le
  have hmk := perfect_matching_blocker_is_mk p hdeg_le hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hin : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = ctx.a ∨ t = ctx.d ∨ t = w := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hklt : k < p.rank t (μ.val t) := by omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht
      · exact Or.inr (Or.inr ht)
      · exact Or.inl ht
      · rw [ht, hfb, ctx.hr_bc] at hklt; have := ctx.hk; omega
      · rw [ht, hfc, ctx.hr_cb] at hgt
        rw [ht] at hts hgs hpos
        have hteq : s = ctx.a := p.rank_inj ctx.c s ctx.a hts ctx.hca_a (by rw [ctx.hr_ca]; omega)
        rw [hteq, hfa, ctx.hr_ac] at hgs
        have := p.rank_le ctx.a w hwa.symm; have := ctx.hreg ctx.a; omega
      · rw [ht, hfx] at hklt; have : p.rank x z ≤ k := hq.2.2.2.2.1; omega
      · rw [ht, hfz] at hklt; have : p.rank z x ≤ k := hq.2.2.2.2.2; omega
      · rw [ht, hfy] at hklt; omega
      · exact Or.inr (Or.inl ht)
    · rw [hfo t htS] at hklt
      have := ctx.hmax.2.1 t (hnotS_mv t htS); omega
  have hin1 := hin s₁ s₂ hadj hs1 hs2
  have hin2 := hin s₂ s₁ hadj.symm hs2 hs1
  rcases hin1 with h1 | h1 | h1 <;> rcases hin2 with h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hne_m hs1 hs2 hmk
  · exact absurd hadj (G.loopless _)
  · exact absurd hadj.symm ctx.hda
  · exact absurd hfa hne_m
  · exact absurd hadj ctx.hda
  · exact absurd hadj (G.loopless _)
  · rw [hfd] at hs1; exact ⟨hmk.2, hs1⟩
  · exact absurd hfw hne_m
  · rw [hfd] at hs2; exact ⟨hmk.1, hs2⟩
  · exact absurd hadj (G.loopless _)

/-- **Law 4 (`Rd_Q_killer`)**: If `y ∈ R_d`, `{μ₀(y), z} ∈ Q`, and `w = μ₀(z) ∉ Z`, then
`w ∈ R_d` and `rank_d(w) + k ≤ rank_d(y)`. -/
private lemma Rd_Q_killer (ctx : K3K1Ctx G p k) {y z : α} (hy : y ∈ ctx.M)
    (hryd : p.rank y ctx.d ≤ k) (hq : ctx.IsQ (ctx.μ₀.val y) z)
    (hwB : ctx.adjB (ctx.μ₀.val z)) :
    p.rank (ctx.μ₀.val z) ctx.d ≤ k ∧ p.rank ctx.d (ctx.μ₀.val z) + k ≤ p.rank ctx.d y := by
  rcases hwB with h | h | h
  · exact ctx.Rd_Q_killer_a hy hryd hq h
  · exact ctx.rot.Rd_Q_killer_a hy hryd hq h
  · exact ctx.rot.rot.Rd_Q_killer_a hy hryd hq h

/-- Sum of `e_B(v)` over `M` is `6k - 6`, hence `∑_{v ∈ M} e_U(v) = 8k - 6`,
`∑_{v ∈ M} (4 - e_U(v)) = 6`, and `|Z| ≤ 2`. -/
private lemma sum_eB_and_Z (ctx : K3K1Ctx G p k) :
    (∑ v ∈ ctx.M, ctx.eB v) = 6 * k - 6 ∧
    (∑ v ∈ ctx.M, ctx.eU v) = 8 * k - 6 ∧
    (∑ v ∈ ctx.M, (4 - ctx.eU v)) = 6 ∧
    ctx.Z.card ≤ 2 := by
  have hB_card : ctx.B.card = 3 := by
    simp [B, Finset.card_insert_of_notMem, ctx.hab, ctx.hac, ctx.hbc]
  have hdegM : ∀ u ∈ ctx.B, (G.neighborFinset u ∩ ctx.M).card = 2 * k - 2 := by
    intro u hu
    have hU_nb : (G.neighborFinset u ∩ ctx.U).card = 2 := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · have : G.neighborFinset ctx.a ∩ ctx.U = {ctx.b, ctx.c} := by
          ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, ctx.mem_U_iff,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hadj, rfl | rfl | rfl | rfl⟩
            · exact absurd hadj (G.loopless _)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hadj.symm ctx.hda
          · rintro (rfl | rfl)
            · exact ⟨ctx.hab_a, Or.inr (Or.inl rfl)⟩
            · exact ⟨ctx.hca_a.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        rw [this, Finset.card_pair ctx.hbc]
      · have : G.neighborFinset ctx.b ∩ ctx.U = {ctx.a, ctx.c} := by
          ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, ctx.mem_U_iff,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hadj, rfl | rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact absurd hadj (G.loopless _)
            · exact Or.inr rfl
            · exact absurd hadj.symm ctx.hdb
          · rintro (rfl | rfl)
            · exact ⟨ctx.hab_a.symm, Or.inl rfl⟩
            · exact ⟨ctx.hbc_a, Or.inr (Or.inr (Or.inl rfl))⟩
        rw [this, Finset.card_pair ctx.hac]
      · have : G.neighborFinset ctx.c ∩ ctx.U = {ctx.a, ctx.b} := by
          ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, ctx.mem_U_iff,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hadj, rfl | rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hadj (G.loopless _)
            · exact absurd hadj.symm ctx.hdc
          · rintro (rfl | rfl)
            · exact ⟨ctx.hca_a, Or.inl rfl⟩
            · exact ⟨ctx.hbc_a.symm, Or.inr (Or.inl rfl)⟩
        rw [this, Finset.card_pair ctx.hab]
    have hsplit : (G.neighborFinset u ∩ ctx.U).card + (G.neighborFinset u ∩ ctx.M).card = G.degree u := by
      have hdisj : Disjoint (G.neighborFinset u ∩ ctx.U) (G.neighborFinset u ∩ ctx.M) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 ↦
          (Finset.mem_filter.mp (Finset.mem_inter.mp ht2).2).2
            (Finset.mem_filter.mp (Finset.mem_inter.mp ht1).2).2
      have hunion : ctx.U ∪ ctx.M = Finset.univ := by
        ext w; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left, hunion,
        Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    have := ctx.hreg u; omega
  have hsum_eB : (∑ v ∈ ctx.M, ctx.eB v) = 6 * k - 6 := by
    have hswap : (∑ v ∈ ctx.M, ctx.eB v) = ∑ u ∈ ctx.B, (G.neighborFinset u ∩ ctx.M).card := by
      simp only [eB]
      have h1 : ∀ v, (G.neighborFinset v ∩ ctx.B).card = ∑ u ∈ ctx.B, if G.Adj v u then 1 else 0 := by
        intro v
        rw [← Finset.card_filter]
        congr 1; ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        tauto
      have h2 : ∀ u, (G.neighborFinset u ∩ ctx.M).card = ∑ v ∈ ctx.M, if G.Adj v u then 1 else 0 := by
        intro u
        rw [← Finset.card_filter]
        congr 1; ext v
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, SimpleGraph.adj_comm]
        tauto
      simp_rw [h1, h2]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl hdegM, Finset.sum_const, hB_card, smul_eq_mul]
    have := ctx.hk; omega
  have hsum_eU : (∑ v ∈ ctx.M, ctx.eU v) = 8 * k - 6 := by
    rw [Finset.sum_congr rfl (fun v hv ↦ ctx.eU_eq_eB_add_one hv), Finset.sum_add_distrib,
      hsum_eB, Finset.sum_const, ctx.card_M, smul_eq_mul, mul_one]
    have := ctx.hk; omega
  have hsum_def : (∑ v ∈ ctx.M, (4 - ctx.eU v)) = 6 := by
    have hle4 : ∀ v ∈ ctx.M, ctx.eU v ≤ 4 := fun v hv ↦ by
      rw [ctx.eU_eq_eB_add_one hv]; have := ctx.eB_le_three v; omega
    have hadd : (∑ v ∈ ctx.M, (4 - ctx.eU v)) + (∑ v ∈ ctx.M, ctx.eU v) = 8 * k := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun v hv ↦ Nat.sub_add_cancel (hle4 v hv)),
        Finset.sum_const, ctx.card_M, smul_eq_mul]; omega
    have := ctx.hk; omega
  have hZ_le : ctx.Z.card ≤ 2 := by
    have hsub : ctx.Z ⊆ ctx.M := Finset.filter_subset _ _
    have h3 : ∀ v ∈ ctx.Z, 4 - ctx.eU v = 3 := by
      intro v hv
      have hvM : v ∈ ctx.M := hsub hv
      have hna : ¬ctx.adjB v := (Finset.mem_filter.mp hv).2
      have h0 : ctx.eB v = 0 := by
        by_contra hpos; exact hna ((ctx.eB_pos_iff_adjB v).1 (Nat.pos_of_ne_zero hpos))
      rw [ctx.eU_eq_eB_add_one hvM, h0]
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun v ↦ 4 - ctx.eU v)
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, hsum_def] at hle
    omega
  exact ⟨hsum_eB, hsum_eU, hsum_def, hZ_le⟩

/-- **Law 5 (exact, `double_count_bot`)**: Exact global double-count of non-mate top-`k` arcs in `M`:
`6k - 6 + ∑ v ∈ M, degBot v = (∑ v ∈ M, degQ v) + 2 * |R_d|`. -/
private lemma double_count_bot (ctx : K3K1Ctx G p k) :
    6 * k - 6 + (∑ v ∈ ctx.M, ctx.degBot v) = (∑ v ∈ ctx.M, ctx.degQ v) + 2 * ctx.Rd.card := by
  -- For each `v ∈ M`, count non-mate neighbors `w ∈ M` with `rank_v(w) ≤ k`.
  let outSet (v : α) : Finset α :=
    ctx.M.filter fun w ↦ G.Adj v w ∧ w ≠ ctx.μ₀.val v ∧ p.rank v w ≤ k
  let nmSet (v : α) : Finset α :=
    ctx.M.filter fun w ↦ G.Adj v w ∧ w ≠ ctx.μ₀.val v
  have hout_card : ∀ v ∈ ctx.M, (outSet v).card + (if p.rank v ctx.d ≤ k then 1 else 0) = k - 1 := by
    intro v hv
    let topV := (G.neighborFinset v).filter fun w ↦ p.rank v w ≤ k
    have htop_card : topV.card = k := card_rank_le_k p v (by rw [ctx.hreg v]; have := ctx.hk; omega)
    have htop_noB : ∀ w ∈ topV, w ∉ ctx.B := by
      intro w hw hwB
      rcases Finset.mem_filter.mp hw with ⟨hnb, hrk⟩
      have := ctx.no_top_B hv hwB ((SimpleGraph.mem_neighborFinset G v w).mp hnb)
      omega
    have hmv_in : ctx.μ₀.val v ∈ topV :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr (ctx.mate_adj hv),
        ctx.mate_rank_le hv⟩
    have hmv_notOut : ctx.μ₀.val v ∉ outSet v := fun h ↦ (Finset.mem_filter.mp h).2.2.1 rfl
    have hd_notOut : ctx.d ∉ outSet v := fun h ↦
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2 ctx.fix_d
    have hd_ne_mv : ctx.d ≠ ctx.μ₀.val v := (ctx.ne_U_of_mem_M (ctx.mate_mem_M hv)).2.2.2.symm
    by_cases hrd : p.rank v ctx.d ≤ k
    · have hd_in : ctx.d ∈ topV :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr (ctx.adj_d_of_mem_M hv).symm, hrd⟩
      have heq : topV = insert (ctx.μ₀.val v) (insert ctx.d (outSet v)) := by
        ext w; simp only [topV, outSet, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, M, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hadj, hrk⟩
          by_cases h1 : w = ctx.μ₀.val v; · exact Or.inl h1
          by_cases h2 : w = ctx.d; · exact Or.inr (Or.inl h2)
          right; right
          refine ⟨fun hfix ↦ ?_, hadj, h1, hrk⟩
          have hwU : w ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
          rcases (ctx.mem_U_iff w).1 hwU with rfl | rfl | rfl | rfl
          · exact htop_noB ctx.a (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hadj, hrk⟩) (by simp [B])
          · exact htop_noB ctx.b (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hadj, hrk⟩) (by simp [B])
          · exact htop_noB ctx.c (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hadj, hrk⟩) (by simp [B])
          · exact h2 rfl
        · rintro (rfl | rfl | ⟨_, hadj, _, hrk⟩)
          · exact ⟨ctx.mate_adj hv, ctx.mate_rank_le hv⟩
          · exact ⟨(ctx.adj_d_of_mem_M hv).symm, hrd⟩
          · exact ⟨hadj, hrk⟩
      have hcard_eq : topV.card = (outSet v).card + 2 := by
        rw [heq, Finset.card_insert_of_notMem (by simp [hd_ne_mv.symm, hmv_notOut]),
          Finset.card_insert_of_notMem hd_notOut]
      rw [if_pos hrd]; omega
    · have heq : topV = insert (ctx.μ₀.val v) (outSet v) := by
        ext w; simp only [topV, outSet, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, M, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hadj, hrk⟩
          by_cases h1 : w = ctx.μ₀.val v; · exact Or.inl h1
          right
          refine ⟨fun hfix ↦ ?_, hadj, h1, hrk⟩
          have hwU : w ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
          rcases (ctx.mem_U_iff w).1 hwU with rfl | rfl | rfl | rfl
          · exact htop_noB ctx.a (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hadj, hrk⟩) (by simp [B])
          · exact htop_noB ctx.b (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hadj, hrk⟩) (by simp [B])
          · exact htop_noB ctx.c (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hadj, hrk⟩) (by simp [B])
          · exact hrd hrk
        · rintro (rfl | ⟨_, hadj, _, hrk⟩)
          · exact ⟨ctx.mate_adj hv, ctx.mate_rank_le hv⟩
          · exact ⟨hadj, hrk⟩
      have hcard_eq : topV.card = (outSet v).card + 1 := by
        rw [heq, Finset.card_insert_of_notMem hmv_notOut]
      rw [if_neg hrd]; omega
  -- Compute `∑ v ∈ M, (nmSet v).card = 4k^2 - 10k + 6`.
  have hnm_card : ∀ v ∈ ctx.M, (nmSet v).card + ctx.eU v + 1 = 2 * k := by
    intro v hv
    have hsplit : (G.neighborFinset v ∩ ctx.U).card + (G.neighborFinset v ∩ ctx.M).card = G.degree v := by
      have hdisj : Disjoint (G.neighborFinset v ∩ ctx.U) (G.neighborFinset v ∩ ctx.M) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 ↦
          (Finset.mem_filter.mp (Finset.mem_inter.mp ht2).2).2
            (Finset.mem_filter.mp (Finset.mem_inter.mp ht1).2).2
      have hunion : ctx.U ∪ ctx.M = Finset.univ := by
        ext w; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left, hunion,
        Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    have heqM : G.neighborFinset v ∩ ctx.M = insert (ctx.μ₀.val v) (nmSet v) := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        nmSet, Finset.mem_filter]
      constructor
      · rintro ⟨hadj, hwM⟩
        by_cases h1 : w = ctx.μ₀.val v; · exact Or.inl h1
        exact Or.inr ⟨hwM, hadj, h1⟩
      · rintro (rfl | ⟨hwM, hadj, _⟩)
        · exact ⟨ctx.mate_adj hv, ctx.mate_mem_M hv⟩
        · exact ⟨hadj, hwM⟩
    have hnotNm : ctx.μ₀.val v ∉ nmSet v := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
    rw [heqM, Finset.card_insert_of_notMem hnotNm, ctx.hreg v] at hsplit
    change ctx.eU v + ((nmSet v).card + 1) = 2 * k at hsplit
    omega
  -- Exact identity for every ordered pair `(v, w)` with `w ∈ nmSet v`:
  -- `1_{w ∈ outSet v} + 1_{v ∈ outSet w} + 1_{w ∈ BotNbrs v} = 1 + 1_{w ∈ Qnbrs v}`.
  have hpair : ∀ v ∈ ctx.M, ∀ w ∈ nmSet v,
      (if p.rank v w ≤ k then 1 else 0) + (if p.rank w v ≤ k then 1 else 0) +
      (if ctx.IsBot v w then 1 else 0) =
      1 + (if ctx.IsQ v w then 1 else 0) := by
    intro v hv w hw
    rcases Finset.mem_filter.mp hw with ⟨hwM, hadj, hne⟩
    have hvm : ctx.μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
    have hwm : ctx.μ₀.val w ≠ w := (Finset.mem_filter.mp hwM).2
    by_cases h1 : p.rank v w ≤ k <;> by_cases h2 : p.rank w v ≤ k
    · have hq : ctx.IsQ v w := ⟨hvm, hwm, hne.symm, hadj, h1, h2⟩
      have hnb : ¬ctx.IsBot v w := fun h ↦ by have := h.2.2.2.2.1; omega
      simp [h1, h2, hq, hnb]
    · have hnq : ¬ctx.IsQ v w := fun h ↦ h2 h.2.2.2.2.2
      have hnb : ¬ctx.IsBot v w := fun h ↦ by have := h.2.2.2.2.1; omega
      simp [h1, h2, hnq, hnb]
    · have hnq : ¬ctx.IsQ v w := fun h ↦ h1 h.2.2.2.2.1
      have hnb : ¬ctx.IsBot v w := fun h ↦ by have := h.2.2.2.2.2; omega
      simp [h1, h2, hnq, hnb]
    · have hnq : ¬ctx.IsQ v w := fun h ↦ h1 h.2.2.2.2.1
      have hb : ctx.IsBot v w := ⟨hvm, hwm, hne.symm, hadj, by omega, by omega⟩
      simp [h1, h2, hnq, hb]
  -- Sum `hpair` over all `v ∈ M, w ∈ nmSet v`.
  have hsum_ineq :
      (∑ v ∈ ctx.M, ∑ w ∈ nmSet v, if p.rank v w ≤ k then 1 else 0) +
      (∑ v ∈ ctx.M, ∑ w ∈ nmSet v, if p.rank w v ≤ k then 1 else 0) +
      (∑ v ∈ ctx.M, ctx.degBot v) =
      (∑ v ∈ ctx.M, (nmSet v).card) + (∑ v ∈ ctx.M, ctx.degQ v) := by
    have hL : ∀ v ∈ ctx.M,
        (∑ w ∈ nmSet v, ((if p.rank v w ≤ k then 1 else 0) + (if p.rank w v ≤ k then 1 else 0))) +
        ctx.degBot v =
        (nmSet v).card + ctx.degQ v := by
      intro v hv
      have hbot : (∑ w ∈ nmSet v, if ctx.IsBot v w then 1 else 0) = ctx.degBot v := by
        rw [← Finset.card_filter]; unfold degBot BotNbrs; congr 1; ext w
        simp only [nmSet, Finset.mem_filter]
        exact ⟨fun ⟨⟨hwM, _, _⟩, hb⟩ ↦ ⟨hwM, hb⟩,
          fun ⟨hwM, hb⟩ ↦ ⟨⟨hwM, hb.2.2.2.1, hb.2.2.1.symm⟩, hb⟩⟩
      calc (∑ w ∈ nmSet v, ((if p.rank v w ≤ k then 1 else 0) + (if p.rank w v ≤ k then 1 else 0))) +
            ctx.degBot v
          = ∑ w ∈ nmSet v, ((if p.rank v w ≤ k then 1 else 0) + (if p.rank w v ≤ k then 1 else 0) +
              (if ctx.IsBot v w then 1 else 0)) := by rw [← hbot, ← Finset.sum_add_distrib]
        _ = ∑ w ∈ nmSet v, (1 + if ctx.IsQ v w then 1 else 0) :=
            Finset.sum_congr rfl fun w hw ↦ hpair v hv w hw
        _ = (nmSet v).card + ∑ w ∈ nmSet v, (if ctx.IsQ v w then 1 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = (nmSet v).card + ctx.degQ v := by
            congr 1; rw [← Finset.card_filter]; unfold degQ Qnbrs; congr 1; ext w
            simp only [nmSet, Finset.mem_filter]
            exact ⟨fun ⟨⟨hwM, _, _⟩, hq⟩ ↦ ⟨hwM, hq⟩,
              fun ⟨hwM, hq⟩ ↦ ⟨⟨hwM, hq.2.2.2.1, hq.2.2.1.symm⟩, hq⟩⟩
    have hS := Finset.sum_congr rfl hL
    simp_rw [Finset.sum_add_distrib] at hS
    exact hS
  -- Identify the two left sums with `∑ v ∈ M, (outSet v).card`.
  have hleft1 : ∀ v ∈ ctx.M,
      (∑ w ∈ nmSet v, if p.rank v w ≤ k then 1 else 0) = (outSet v).card := by
    intro v _; rw [← Finset.card_filter]; congr 1; ext w
    simp only [nmSet, outSet, Finset.mem_filter]; tauto
  have hleft2 : (∑ v ∈ ctx.M, ∑ w ∈ nmSet v, if p.rank w v ≤ k then 1 else 0) =
      ∑ v ∈ ctx.M, (outSet v).card := by
    have hsym : ∀ v ∈ ctx.M, ∀ w ∈ ctx.M, w ∈ nmSet v ↔ v ∈ nmSet w := by
      intro v hv w hw
      simp only [nmSet, Finset.mem_filter, hv, hw, true_and, SimpleGraph.adj_comm]
      constructor
      · rintro ⟨hadj, hne⟩; exact ⟨hadj, fun heq ↦ hne (by have := ctx.μ₀.2 w; rw [← heq] at this; exact this.symm)⟩
      · rintro ⟨hadj, hne⟩; exact ⟨hadj, fun heq ↦ hne (by have := ctx.μ₀.2 v; rw [← heq] at this; exact this.symm)⟩
    have h1 : (∑ v ∈ ctx.M, ∑ w ∈ nmSet v, if p.rank w v ≤ k then 1 else 0) =
        ∑ v ∈ ctx.M, ∑ w ∈ ctx.M, if (w ∈ nmSet v ∧ p.rank w v ≤ k) then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hsub : nmSet v ⊆ ctx.M := Finset.filter_subset _ _
      calc (∑ w ∈ nmSet v, if p.rank w v ≤ k then 1 else 0)
          = ∑ w ∈ nmSet v, if (w ∈ nmSet v ∧ p.rank w v ≤ k) then 1 else 0 :=
            Finset.sum_congr rfl fun w hw ↦ by simp [hw]
        _ = ∑ w ∈ ctx.M, if (w ∈ nmSet v ∧ p.rank w v ≤ k) then 1 else 0 :=
            Finset.sum_subset hsub fun w _ hwn ↦ by simp [hwn]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [← Finset.card_filter]; congr 1; ext v
    simp only [outSet, Finset.mem_filter]
    constructor
    · rintro ⟨hvM, hwn, hrk⟩
      have hvn := (hsym v hvM w hw).1 hwn
      rcases Finset.mem_filter.mp hvn with ⟨_, hadj, hne⟩
      exact ⟨hvM, hadj, hne, hrk⟩
    · rintro ⟨hvM, hadj, hne, hrk⟩
      have hvn : v ∈ nmSet w := Finset.mem_filter.mpr ⟨hvM, hadj, hne⟩
      exact ⟨hvM, (hsym v hvM w hw).2 hvn, hrk⟩
  rw [Finset.sum_congr rfl hleft1, hleft2] at hsum_ineq
  -- Evaluate `∑ v ∈ M, (outSet v).card` and `∑ v ∈ M, (nmSet v).card`.
  have hsum_out : (∑ v ∈ ctx.M, (outSet v).card) + ctx.Rd.card = 2 * k * (k - 1) := by
    have hR : ctx.Rd.card = ∑ v ∈ ctx.M, if p.rank v ctx.d ≤ k then 1 else 0 := by
      unfold Rd; rw [Finset.card_filter]
    rw [hR, ← Finset.sum_add_distrib, Finset.sum_congr rfl hout_card, Finset.sum_const,
      ctx.card_M, smul_eq_mul]
  have hsum_nm : (∑ v ∈ ctx.M, (nmSet v).card) + (8 * k - 6) + 2 * k = 4 * k * k := by
    have hsum_eU := ctx.sum_eB_and_Z.2.1
    have h1 := Finset.sum_congr rfl hnm_card
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, ctx.card_M, smul_eq_mul, mul_one] at h1
    rw [hsum_eU] at h1
    have h4k : 2 * k * (2 * k) = 4 * k * k := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm 2 k 2]
    omega
  have hk2 := ctx.hk
  have h2k : 2 * k * (k - 1) = 2 * k * k - 2 * k := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  have h4eq : 4 * k * k = 2 * (2 * k * k) := by
    have : 4 * k = 2 * (2 * k) := by omega
    rw [this, Nat.mul_assoc]
  omega

/-- **Law 5 (`double_count`)**: Global double-count of non-mate top-`k` arcs in `M`:
`(∑ v ∈ M, degQ v) + 2 * |R_d| ≥ 6k - 6`. -/
private lemma double_count (ctx : K3K1Ctx G p k) :
    6 * k - 6 ≤ (∑ v ∈ ctx.M, ctx.degQ v) + 2 * ctx.Rd.card := by
  have := ctx.double_count_bot; omega

/-- If `v ∈ M \ R_d`, all `k` top-`k` neighbors of `v` lie in `N(v) \ U`, forcing `e_U(v) ≤ k`. -/
private lemma eU_le_k_of_not_Rd (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M)
    (hnRd : k < p.rank v ctx.d) : ctx.eU v ≤ k := by
  have hsub : ((G.neighborFinset v).filter fun w ↦ p.rank v w ≤ k) ⊆
      G.neighborFinset v \ ctx.U := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hnb, hrk⟩
    refine Finset.mem_sdiff.mpr ⟨hnb, fun hwU ↦ ?_⟩
    have hadj := (SimpleGraph.mem_neighborFinset G v w).mp hnb
    rcases (ctx.mem_U_iff w).1 hwU with rfl | rfl | rfl | rfl
    · have := ctx.no_top_B hv (by simp [B]) hadj; omega
    · have := ctx.no_top_B hv (by simp [B]) hadj; omega
    · have := ctx.no_top_B hv (by simp [B]) hadj; omega
    · omega
  have h1 := card_rank_le_k p v (by rw [ctx.hreg v]; omega : k ≤ G.degree v)
  have h2 := Finset.card_le_card hsub
  rw [h1] at h2
  have hsdiff : (G.neighborFinset v \ ctx.U).card + ctx.eU v = 2 * k := by
    unfold eU
    rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree, ctx.hreg v]
  omega

/-- For any `v ∈ M`, `e_U(v) ≤ 2k - 1` (since `μ₀(v) ∈ N(v) \ U`). -/
private lemma eU_le_twoK_sub_one (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M) :
    ctx.eU v ≤ 2 * k - 1 := by
  have hmv_nb : ctx.μ₀.val v ∈ G.neighborFinset v \ ctx.U :=
    Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr (ctx.mate_adj hv),
      fun h ↦ (Finset.mem_filter.mp (ctx.mate_mem_M hv)).2 (Finset.mem_filter.mp h).2⟩
  have hpos : 0 < (G.neighborFinset v \ ctx.U).card := Finset.card_pos.mpr ⟨_, hmv_nb⟩
  have hsdiff : (G.neighborFinset v \ ctx.U).card + ctx.eU v = 2 * k := by
    unfold eU
    rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree, ctx.hreg v]
  omega

/-- **Pure-Good vertex `degQ` and rank bounds**: For a vertex `v ∈ M` in a Pure-Good mate pair
(`adjB v` and `adjB (μ₀ v)`), every `Q`-neighbor `q` satisfies `q ∉ R_d`, `μ₀(q) ∉ R_d`, and
`rank_v(q) + e_B(v) ≤ k + 1` (even `rank_v(q) + e_U(v) ≤ k + 1` when `adjB q`); if `degQ v ≥ 1`,
then also `rank_v(μ₀ v) + e_U(v) ≤ k + 1`. Consequently:
- `degQ v = 0 ∨ degQ v + e_U(v) ≤ k + 1`;
- if `∀ q ∈ Qnbrs v, adjB q`, then `degQ v = 0 ∨ degQ v + e_U(v) ≤ k`. -/
private lemma pureGood_props (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M)
    (hvB : ctx.adjB v) (hv'B : ctx.adjB (ctx.μ₀.val v)) :
    (∀ q ∈ ctx.Qnbrs v, k < p.rank q ctx.d ∧ k < p.rank (ctx.μ₀.val q) ctx.d ∧
      p.rank v q + ctx.eB v ≤ k + 1 ∧
      (ctx.adjB q → p.rank v q + ctx.eU v ≤ k + 1)) ∧
    ((ctx.Qnbrs v).Nonempty → p.rank v (ctx.μ₀.val v) + ctx.eU v ≤ k + 1) ∧
    (ctx.degQ v = 0 ∨ ctx.degQ v + ctx.eU v ≤ k + 1) ∧
    ((∀ q ∈ ctx.Qnbrs v, ctx.adjB q) → ctx.degQ v = 0 ∨ ctx.degQ v + ctx.eU v ≤ k) := by
  let v' := ctx.μ₀.val v
  have hv' : v' ∈ ctx.M := ctx.mate_mem_M hv
  have hmv' : ctx.μ₀.val v' = v := ctx.μ₀.2 v
  have hvnRd : k < p.rank v ctx.d := ctx.not_Rd_of_adjB_pair hv hvB hv'B
  have hv'nRd : k < p.rank v' ctx.d := ctx.not_Rd_of_adjB_pair hv' hv'B (hmv'.symm ▸ hvB)
  have hq_prop : ∀ q ∈ ctx.Qnbrs v, k < p.rank q ctx.d ∧ k < p.rank (ctx.μ₀.val q) ctx.d ∧
      p.rank v q + ctx.eB v ≤ k + 1 ∧ (ctx.adjB q → p.rank v q + ctx.eU v ≤ k + 1) := by
    intro q hqM
    have hq : ctx.IsQ v q := (Finset.mem_filter.mp hqM).2
    have hmq : ctx.μ₀.val (ctx.μ₀.val q) = q := ctx.μ₀.2 q
    obtain ⟨hq', _, hq'_d⟩ := ctx.Q_mate hq hv'B hv'nRd
    have hq'nRd : k < p.rank (ctx.μ₀.val q) ctx.d := by
      have : 1 ≤ p.rank (ctx.μ₀.val q) (ctx.μ₀.val v) := p.rank_pos _ _ hq'.2.2.2.1.symm; omega
    obtain ⟨_, hv_B, hq_d⟩ := ctx.Q_mate hq' (hmv'.symm ▸ hvB) (hmv'.symm ▸ hvnRd)
    rw [hmv', hmq] at hv_B hq_d
    have hqnRd : k < p.rank q ctx.d := by
      have := p.rank_pos q v hq.2.2.2.1.symm; omega
    have hB_le := ctx.rank_add_eB_le hq.2.2.2.2.1 hv_B
    refine ⟨hqnRd, hq'nRd, hB_le, fun hqB ↦ ?_⟩
    obtain ⟨_, _, hv_d⟩ := ctx.Q_mate (ctx.IsQ_symm hq') (hmq.symm ▸ hqB) (hmq.symm ▸ hqnRd)
    rw [hmv', hmq] at hv_d
    exact ctx.rank_add_eU_le hv hq.2.2.2.2.1 hv_B hv_d
  have hmate_le : (ctx.Qnbrs v).Nonempty → p.rank v v' + ctx.eU v ≤ k + 1 := by
    rintro ⟨q, hqM⟩
    have hq : ctx.IsQ v q := (Finset.mem_filter.mp hqM).2
    let q' := ctx.μ₀.val q
    have hmq : ctx.μ₀.val q' = q := ctx.μ₀.2 q
    obtain ⟨hq', _, _⟩ := ctx.Q_mate hq hv'B hv'nRd
    obtain ⟨hvq, hvv', hqq', hvq', hqv', hv'q'⟩ := ctx.IsQ_ne_mate hq
    obtain ⟨μ₀', hmax', hxv', hv'x, hvy', hqz', _, hfix'⟩ := swapTwo_maxGood ctx.hmax
      (x := v') (y := v) (z := q) (w := q') hmv' rfl
      hvv'.symm hqv'.symm hv'q' hvq hvq' hqq'
      hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2 hq'.2.2.2.1 hq'.2.2.2.2.1 hq'.2.2.2.2.2
    let ctx' := ctx.withMatching μ₀' hmax' hfix'
    have hq_qq' : ctx'.IsQ q q' := by
      have hqM' : ctx'.μ₀.val q ≠ q := fun h ↦ hq.2.1 ((hfix' q).1 h)
      have hq'M' : ctx'.μ₀.val q' ≠ q' := fun h ↦ hq'.2.1 ((hfix' q').1 h)
      have hq_mem : q ∈ ctx.M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1⟩
      have hq'_mem : q' ∈ ctx.M := ctx.mate_mem_M hq_mem
      refine ⟨hqM', hq'M', ?_, ctx.mate_adj hq_mem, ctx.mate_rank_le hq_mem, ?_⟩
      · change μ₀'.val q ≠ q'; rw [hqz']; exact hvq'
      · have := ctx.mate_rank_le hq'_mem; rwa [hmq] at this
    have hv_ctx' : ctx'.μ₀.val q = v := hqz'
    have hv'_ctx' : ctx'.μ₀.val q' = v' := hv'x
    obtain ⟨_, hv_B, _⟩ := ctx'.Q_mate hq_qq' (hv_ctx'.symm ▸ hvB) (hv_ctx'.symm ▸ hvnRd)
    obtain ⟨_, _, hv_d⟩ := ctx'.Q_mate (ctx'.IsQ_symm hq_qq') (hv'_ctx'.symm ▸ hv'B) (hv'_ctx'.symm ▸ hv'nRd)
    rw [hv_ctx', hv'_ctx'] at hv_B hv_d
    exact ctx.rank_add_eU_le hv (ctx.mate_rank_le hv) hv_B hv_d
  have hdeg_gen : ctx.degQ v = 0 ∨ ctx.degQ v + ctx.eU v ≤ k + 1 := by
    by_cases hne : (ctx.Qnbrs v).Nonempty
    · right
      have hmv_le := hmate_le hne
      have hmv_notQ : v' ∉ ctx.Qnbrs v := fun h ↦ (Finset.mem_filter.mp h).2.2.2.1 rfl
      let T := insert v' (ctx.Qnbrs v)
      have hT_card : T.card = ctx.degQ v + 1 := Finset.card_insert_of_notMem hmv_notQ
      have hinj : Set.InjOn (p.rank v) (T : Set α) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hadj1 : G.Adj v w₁ := by
          rcases Finset.mem_insert.mp hw₁ with rfl | h1
          · exact ctx.mate_adj hv
          · exact (Finset.mem_filter.mp h1).2.2.2.2.1
        have hadj2 : G.Adj v w₂ := by
          rcases Finset.mem_insert.mp hw₂ with rfl | h2
          · exact ctx.mate_adj hv
          · exact (Finset.mem_filter.mp h2).2.2.2.2.1
        exact p.rank_inj v w₁ w₂ hadj1 hadj2 heq
      have hmaps : Set.MapsTo (p.rank v) (T : Set α)
          (Finset.Icc 1 (k + 2 - ctx.eU v) : Set ℕ) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwQ
        · exact Finset.mem_Icc.mpr ⟨p.rank_pos v v' (ctx.mate_adj hv), by omega⟩
        · have hqp := hq_prop w hwQ
          have heU := ctx.eU_eq_eB_add_one hv
          exact Finset.mem_Icc.mpr
            ⟨p.rank_pos v w (Finset.mem_filter.mp hwQ).2.2.2.2.1, by omega⟩
      have hle := Finset.card_le_card_of_injOn (p.rank v) hmaps hinj
      rw [hT_card, Nat.card_Icc] at hle
      have : ctx.eU v ≤ k + 1 := by
        have := p.rank_pos v v' (ctx.mate_adj hv); omega
      omega
    · left; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [degQ, hne]
  have hdeg_noZ : (∀ q ∈ ctx.Qnbrs v, ctx.adjB q) → ctx.degQ v = 0 ∨ ctx.degQ v + ctx.eU v ≤ k := by
    intro hallB
    by_cases hne : (ctx.Qnbrs v).Nonempty
    · right
      have hmv_le := hmate_le hne
      have hmv_notQ : v' ∉ ctx.Qnbrs v := fun h ↦ (Finset.mem_filter.mp h).2.2.2.1 rfl
      let T := insert v' (ctx.Qnbrs v)
      have hT_card : T.card = ctx.degQ v + 1 := Finset.card_insert_of_notMem hmv_notQ
      have hinj : Set.InjOn (p.rank v) (T : Set α) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hadj1 : G.Adj v w₁ := by
          rcases Finset.mem_insert.mp hw₁ with rfl | h1
          · exact ctx.mate_adj hv
          · exact (Finset.mem_filter.mp h1).2.2.2.2.1
        have hadj2 : G.Adj v w₂ := by
          rcases Finset.mem_insert.mp hw₂ with rfl | h2
          · exact ctx.mate_adj hv
          · exact (Finset.mem_filter.mp h2).2.2.2.2.1
        exact p.rank_inj v w₁ w₂ hadj1 hadj2 heq
      have hmaps : Set.MapsTo (p.rank v) (T : Set α)
          (Finset.Icc 1 (k + 1 - ctx.eU v) : Set ℕ) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwQ
        · exact Finset.mem_Icc.mpr ⟨p.rank_pos v v' (ctx.mate_adj hv), by omega⟩
        · have hqp := (hq_prop w hwQ).2.2.2 (hallB w hwQ)
          exact Finset.mem_Icc.mpr
            ⟨p.rank_pos v w (Finset.mem_filter.mp hwQ).2.2.2.2.1, by omega⟩
      have hle := Finset.card_le_card_of_injOn (p.rank v) hmaps hinj
      rw [hT_card, Nat.card_Icc] at hle
      have : ctx.eU v ≤ k := by
        have := p.rank_pos v v' (ctx.mate_adj hv); omega
      omega
    · left; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [degQ, hne]
  exact ⟨hq_prop, hmate_le, hdeg_gen, hdeg_noZ⟩

/-- **`Z`-vertex `degQ` bound when its mate `x = μ₀(z)` is in `Good = M \ (Z ∪ R_d)`**:
Every `q ∈ Qnbrs z` maps to `μ₀(q) ∈ Qnbrs x` with `rank_x(μ₀(q)) + e_B(x) ≤ k + 1`; if
`degQ z ≥ 1`, then via `swapTwo_maxGood` also `rank_x(z) + e_B(x) ≤ k + 1`, forcing
`degQ z + e_U(x) ≤ k + 1`! -/
private lemma Z_mateGood_degQ_bound (ctx : K3K1Ctx G p k) {z : α} (hz : z ∈ ctx.M)
    (hxB : ctx.adjB (ctx.μ₀.val z)) (hxnRd : k < p.rank (ctx.μ₀.val z) ctx.d) :
    (∀ q ∈ ctx.Qnbrs z, ctx.μ₀.val q ∈ ctx.Qnbrs (ctx.μ₀.val z)) ∧
    (ctx.degQ z = 0 ∨ ctx.degQ z + ctx.eU (ctx.μ₀.val z) ≤ k + 1) := by
  let x := ctx.μ₀.val z
  have hx : x ∈ ctx.M := ctx.mate_mem_M hz
  have hmx : ctx.μ₀.val x = z := ctx.μ₀.2 z
  have hmap : ∀ q ∈ ctx.Qnbrs z, ctx.μ₀.val q ∈ ctx.Qnbrs x ∧
      p.rank x (ctx.μ₀.val q) + ctx.eB x ≤ k + 1 := by
    intro q hqM
    have hq : ctx.IsQ z q := (Finset.mem_filter.mp hqM).2
    obtain ⟨hq', hx_B, _⟩ := ctx.Q_mate hq hxB hxnRd
    exact ⟨Finset.mem_filter.mpr ⟨ctx.mate_mem_M (Finset.mem_filter.mp hqM).1, hq'⟩,
      ctx.rank_add_eB_le hq'.2.2.2.2.1 hx_B⟩
  refine ⟨fun q hq ↦ (hmap q hq).1, ?_⟩
  by_cases hne : (ctx.Qnbrs z).Nonempty
  · right
    obtain ⟨q₀, hq₀M⟩ := hne
    have hq₀ : ctx.IsQ z q₀ := (Finset.mem_filter.mp hq₀M).2
    let q₀' := ctx.μ₀.val q₀
    have hmq₀ : ctx.μ₀.val q₀' = q₀ := ctx.μ₀.2 q₀
    obtain ⟨hq₀', _, _⟩ := ctx.Q_mate hq₀ hxB hxnRd
    obtain ⟨hzq, hzx, hqq', hzq', hqx, hxq'⟩ := ctx.IsQ_ne_mate hq₀
    obtain ⟨μ₀', hmax', hxq'_, hq'x, hzq_, hqz_, _, hfix'⟩ := swapTwo_maxGood ctx.hmax
      (x := x) (y := z) (z := q₀) (w := q₀') hmx rfl
      hzx.symm hqx.symm hxq' hzq hzq' hqq'
      hq₀.2.2.2.1 hq₀.2.2.2.2.1 hq₀.2.2.2.2.2 hq₀'.2.2.2.1 hq₀'.2.2.2.2.1 hq₀'.2.2.2.2.2
    let ctx' := ctx.withMatching μ₀' hmax' hfix'
    have hq_q'q : ctx'.IsQ q₀' q₀ := by
      have hq₀_mem : q₀ ∈ ctx.M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀.2.1⟩
      have hq₀'_mem : q₀' ∈ ctx.M := ctx.mate_mem_M hq₀_mem
      refine ⟨fun h ↦ hq₀'.2.1 ((hfix' q₀').1 h), fun h ↦ hq₀.2.1 ((hfix' q₀).1 h), ?_,
        (ctx.mate_adj hq₀_mem).symm, ?_, ctx.mate_rank_le hq₀_mem⟩
      · change μ₀'.val q₀' ≠ q₀; rw [hq'x]; exact hqx.symm
      · have := ctx.mate_rank_le hq₀'_mem; rwa [hmq₀] at this
    have hx_ctx' : ctx'.μ₀.val q₀' = x := hq'x
    have hz_ctx' : ctx'.μ₀.val q₀ = z := hqz_
    obtain ⟨_, hx_B_z, _⟩ := ctx'.Q_mate hq_q'q (hx_ctx'.symm ▸ hxB) (hx_ctx'.symm ▸ hxnRd)
    rw [hx_ctx', hz_ctx'] at hx_B_z
    have hxz_le : p.rank x z + ctx.eB x ≤ k + 1 :=
      ctx.rank_add_eB_le (by have := ctx.mate_rank_le hx; rwa [hmx] at this) hx_B_z
    -- Image of `insert x (Qnbrs z)` under `ctx.μ₀.val` has `degQ z + 1` distinct vertices
    -- `{z} ∪ μ₀(Qnbrs z)`, all with `p.rank x · ∈ Icc 1 (k + 1 - eB x)`.
    let T := (ctx.Qnbrs z).image ctx.μ₀.val
    have hT_card : T.card = ctx.degQ z :=
      Finset.card_image_of_injective _ ctx.μ₀.1.injective
    have hz_notT : z ∉ T := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨q, hqM, hqz⟩
      have hqx_eq : q = x := by have := ctx.μ₀.2 q; rw [hqz] at this; exact this.symm
      exact (Finset.mem_filter.mp hqM).2.2.2.1 hqx_eq.symm
    let T' := insert z T
    have hT'_card : T'.card = ctx.degQ z + 1 := by rw [Finset.card_insert_of_notMem hz_notT, hT_card]
    have hinj : Set.InjOn (p.rank x) (T' : Set α) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hadj1 : G.Adj x w₁ := by
        rcases Finset.mem_insert.mp hw₁ with h1 | h1
        · rw [h1]; exact (ctx.mate_adj hz).symm
        · rcases Finset.mem_image.mp h1 with ⟨q, hqM, rfl⟩
          exact (Finset.mem_filter.mp (hmap q hqM).1).2.2.2.2.1
      have hadj2 : G.Adj x w₂ := by
        rcases Finset.mem_insert.mp hw₂ with h2 | h2
        · rw [h2]; exact (ctx.mate_adj hz).symm
        · rcases Finset.mem_image.mp h2 with ⟨q, hqM, rfl⟩
          exact (Finset.mem_filter.mp (hmap q hqM).1).2.2.2.2.1
      exact p.rank_inj x w₁ w₂ hadj1 hadj2 heq
    have hmaps : Set.MapsTo (p.rank x) (T' : Set α)
        (Finset.Icc 1 (k + 1 - ctx.eB x) : Set ℕ) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwz | hwT
      · rw [hwz]; exact Finset.mem_Icc.mpr ⟨p.rank_pos x z (ctx.mate_adj hz).symm, by omega⟩
      · rcases Finset.mem_image.mp hwT with ⟨q, hqM, rfl⟩
        have hq' := hmap q hqM
        exact Finset.mem_Icc.mpr
          ⟨p.rank_pos x (ctx.μ₀.val q) (Finset.mem_filter.mp hq'.1).2.2.2.2.1, by omega⟩
    have hle := Finset.card_le_card_of_injOn (p.rank x) hmaps hinj
    rw [hT'_card, Nat.card_Icc] at hle
    have heU : ctx.eU (ctx.μ₀.val z) = ctx.eB x + 1 := ctx.eU_eq_eB_add_one hx
    have hpos_xz := p.rank_pos x z (ctx.mate_adj hz).symm
    omega
  · left; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [degQ, hne]


/-- Every `z ∈ Z` has `e_U(z) = 1` (only `d` in `U`) and `deg(z) = 2k`, so `z` is adjacent to every
other vertex in `M`. -/
private lemma adj_of_mem_Z (ctx : K3K1Ctx G p k) {z : α} (hz : z ∈ ctx.Z)
    {w : α} (hw : w ∈ ctx.M) (hwz : w ≠ z) : G.Adj z w := by
  have hzM : z ∈ ctx.M := (Finset.mem_filter.mp hz).1
  have hna : ¬ctx.adjB z := (Finset.mem_filter.mp hz).2
  have heB0 : ctx.eB z = 0 := by
    by_contra hpos; exact hna ((ctx.eB_pos_iff_adjB z).1 (Nat.pos_of_ne_zero hpos))
  have heU1 : ctx.eU z = 1 := by rw [ctx.eU_eq_eB_add_one hzM, heB0]
  have hsplit : (G.neighborFinset z ∩ ctx.U).card + (G.neighborFinset z ∩ ctx.M).card = G.degree z := by
    have hdisj : Disjoint (G.neighborFinset z ∩ ctx.U) (G.neighborFinset z ∩ ctx.M) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 ↦
        (Finset.mem_filter.mp (Finset.mem_inter.mp ht2).2).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp ht1).2).2
    have hun : ctx.U ∪ ctx.M = Finset.univ := by
      ext t; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left, hun,
      Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset z ∩ ctx.M ⊆ ctx.M.erase z := fun t ht ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G z t).mp
      (Finset.mem_inter.mp ht).1)).symm, (Finset.mem_inter.mp ht).2⟩
  have heq : G.neighborFinset z ∩ ctx.M = ctx.M.erase z :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem hzM, ctx.card_M]
      change ctx.eU z + (G.neighborFinset z ∩ ctx.M).card = G.degree z at hsplit
      rw [heU1, ctx.hreg z] at hsplit; omega)
  have hmem : w ∈ G.neighborFinset z ∩ ctx.M := heq.symm ▸ Finset.mem_erase.mpr ⟨hwz, hw⟩
  exact (SimpleGraph.mem_neighborFinset G z w).mp (Finset.mem_inter.mp hmem).1

/-- **Law 6 (`oneWay_kill_a`)**: For distinct mate pairs `{v, w}` and `{y, x}` in `M` with one-way
arc `y → v` (`rank_y(v) ≤ k < rank_v(y)`), `adjB v`, `v ∉ R_d`, `G.Adj x a`, and `x ∉ R_d`,
matching `{y, v}, {x, a}, {b, c}, {w, d}` forces either `rank_v(w) + k ≤ rank_v(y)` or
(`IsQ v x` and `rank_v(x) + k ≤ rank_v(y)`). -/
private lemma oneWay_kill_a (ctx : K3K1Ctx G p k) {v y : α}
    (hv : v ∈ ctx.M) (hy : y ∈ ctx.M) (hyv : y ≠ v) (hyw : y ≠ ctx.μ₀.val v)
    (hvy : G.Adj v y) (hryv : p.rank y v ≤ k) (hrvy : k < p.rank v y)
    (hvB : ctx.adjB v) (hvnRd : k < p.rank v ctx.d)
    (hxa : G.Adj (ctx.μ₀.val y) ctx.a) (hxnRd : k < p.rank (ctx.μ₀.val y) ctx.d) :
    p.rank v (ctx.μ₀.val v) + k ≤ p.rank v y ∨
    (ctx.IsQ v (ctx.μ₀.val y) ∧ p.rank v (ctx.μ₀.val y) + k ≤ p.rank v y) := by
  let w := ctx.μ₀.val v
  let x := ctx.μ₀.val y
  have hw : w ∈ ctx.M := ctx.mate_mem_M hv
  have hx : x ∈ ctx.M := ctx.mate_mem_M hy
  have hmw : ctx.μ₀.val w = v := ctx.μ₀.2 v
  have hmx : ctx.μ₀.val x = y := ctx.μ₀.2 y
  have hv_mv : ctx.μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
  have hw_mv : ctx.μ₀.val w ≠ w := (Finset.mem_filter.mp hw).2
  have hy_mv : ctx.μ₀.val y ≠ y := (Finset.mem_filter.mp hy).2
  have hx_mv : ctx.μ₀.val x ≠ x := (Finset.mem_filter.mp hx).2
  have hvw : v ≠ w := hv_mv.symm
  have hyx : y ≠ x := hy_mv.symm
  have hvx : v ≠ x := fun h ↦ hyw (by rw [← hmx, ← h])
  have hxw : x ≠ w := fun h ↦ hyv (by rw [← hmx, h, hmw])
  have ⟨hva_ne, hvb_ne, hvc_ne, hvd_ne⟩ := ctx.ne_U_of_mem_M hv
  have ⟨hwa_ne, hwb_ne, hwc_ne, hwd_ne⟩ := ctx.ne_U_of_mem_M hw
  have ⟨hya_ne, hyb_ne, hyc_ne, hyd_ne⟩ := ctx.ne_U_of_mem_M hy
  have ⟨hxa_ne, hxb_ne, hxc_ne, hxd_ne⟩ := ctx.ne_U_of_mem_M hx
  let S : Finset α := {y, v, x, ctx.a, ctx.b, ctx.c, w, ctx.d}
  have hS : ∀ t, t ∈ S ↔ ctx.μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [x]
      · simp [w]
      · simp [hmx]
      · simp [ctx.fix_a]
      · simp [ctx.fix_b]
      · simp [ctx.fix_c]
      · simp [hmw]
      · simp [ctx.fix_d]
    · rintro (h | h | h | h | h | h | h | h)
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, x]
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, w]
      · have := ctx.μ₀.2 t; rw [h, hmx] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_a] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_b] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_c] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, hmw] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_d] at this; simp [this.symm]
  obtain ⟨hgy, hgv, hgx, hga, hgb, hgc, hgw, hgd⟩ := swap4_eval
    hyx hya_ne hyb_ne hyc_ne hyw hyd_ne
    hvx hva_ne hvb_ne hvc_ne hvw hvd_ne
    hxb_ne hxc_ne hxw hxd_ne
    ctx.hab ctx.hac hwa_ne.symm ctx.had
    hwb_ne.symm ctx.hbd hwc_ne.symm ctx.hcd
  let μ := patchMatching ctx.μ₀ S hS (swap4 y v x ctx.a ctx.b ctx.c w ctx.d)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgy, hgv]
      · rw [hgv, hgy]
      · rw [hgx, hga]
      · rw [hga, hgx]
      · rw [hgb, hgc]
      · rw [hgc, hgb]
      · rw [hgw, hgd]
      · rw [hgd, hgw])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgy]; simp
      · rw [hgv]; simp
      · rw [hgx]; simp
      · rw [hga]; simp [x]
      · rw [hgb]; simp
      · rw [hgc]; simp
      · rw [hgw]; simp
      · rw [hgd]; simp [w])
  have hfy : μ.val y = v := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hfv : μ.val v = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgv]
  have hfx : μ.val x = ctx.a := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hfa : μ.val ctx.a = x := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hfb : μ.val ctx.b = ctx.c := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hfc : μ.val ctx.c = ctx.b := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hfw : μ.val w = ctx.d := by rw [patchMatching_of_mem (hx := by simp [S]), hgw]
  have hfd : μ.val ctx.d = w := by rw [patchMatching_of_mem (hx := by simp [S]), hgd]
  have hfo : ∀ t, t ∉ S → μ.val t = ctx.μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → ctx.μ₀.val t ≠ t := fun t ht hf ↦ by
    have htU : t ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    rcases (ctx.mem_U_iff t).1 htU with rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hfy]; exact hyv.symm
      · rw [hfv]; exact hyv
      · rw [hfx]; exact hxa_ne.symm
      · rw [hfa]; exact hxa_ne
      · rw [hfb]; exact ctx.hbc.symm
      · rw [hfc]; exact ctx.hbc
      · rw [hfw]; exact hwd_ne.symm
      · rw [hfd]; exact hwd_ne
    · rw [hfo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · right; rw [hfy]; exact hvy.symm
      · right; rw [hfv]; exact hvy
      · right; rw [hfx]; exact hxa
      · right; rw [hfa]; exact hxa.symm
      · right; rw [hfb]; exact ctx.hbc_a
      · right; rw [hfc]; exact ctx.hbc_a.symm
      · right; rw [hfw]; exact (ctx.adj_d_of_mem_M hw).symm
      · right; rw [hfd]; exact ctx.adj_d_of_mem_M hw
    · rw [hfo t htS]; exact ctx.hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall; exact ctx.hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  have hmk := perfect_matching_blocker_is_mk p (fun t ↦ (ctx.hreg t).le) hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hin : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = v ∨ t = x ∨ t = ctx.a ∨ t = w ∨ t = ctx.d := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hklt : k < p.rank t (μ.val t) := by omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht
      · rw [ht, hfy] at hklt; omega
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr (Or.inl ht))
      · rw [ht, hfb, ctx.hr_bc] at hklt; have := ctx.hk; omega
      · rw [ht] at hts hgt hgs hpos
        rw [hfc, ctx.hr_cb] at hgt
        have hteq : s = ctx.a := p.rank_inj ctx.c s ctx.a hts ctx.hca_a (by rw [ctx.hr_ca]; omega)
        rw [hteq, hfa, ctx.hr_ac] at hgs
        have := p.rank_le ctx.a x hxa.symm; have := ctx.hreg ctx.a; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ht)))
    · rw [hfo t htS] at hklt
      have := ctx.hmax.2.1 t (hnotS_mv t htS); omega
  have hin1 := hin s₁ s₂ hadj hs1 hs2
  have hin2 := hin s₂ s₁ hadj.symm hs2 hs1
  have hwx_kill : ∀ (h1 : G.Adj w x), p.rank w x ≤ k → p.rank x w ≤ k → False := by
    intro hwx_a hrwx hrxw
    have hq_wx : ctx.IsQ w x := ⟨hw_mv, hx_mv, by rw [hmw]; exact hvx, hwx_a, hrwx, hrxw⟩
    obtain ⟨hq_vy, _, _⟩ := ctx.Q_mate hq_wx (hmw.symm ▸ hvB) (hmw.symm ▸ hvnRd)
    rw [hmw, hmx] at hq_vy
    have := hq_vy.2.2.2.2.1; omega
  have hxnRd' : k < p.rank x ctx.d := hxnRd
  rcases hin1 with h1 | h1 | h1 | h1 | h1 <;> rcases hin2 with h2 | h2 | h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hne_m hs1 hs2 hmk
  · exact absurd hadj (G.loopless _)
  · rw [hfv] at hs1; exact Or.inr ⟨⟨hv_mv, hx_mv, hxw.symm, hadj, hmk.1, hmk.2⟩, hs1⟩
  · exact absurd ⟨hmk.2, hmk.1⟩ (ctx.hno_cross_B ctx.a (Or.inl rfl) v hv_mv hadj.symm)
  · rw [hfv] at hs1; exact Or.inl hs1
  · omega
  · rw [hfv] at hs2; exact Or.inr ⟨⟨hv_mv, hx_mv, hxw.symm, hadj.symm, hmk.2, hmk.1⟩, hs2⟩
  · exact absurd hadj (G.loopless _)
  · exact absurd hfx hne_m
  · exact False.elim (hwx_kill hadj.symm hmk.2 hmk.1)
  · omega
  · exact absurd hmk (ctx.hno_cross_B ctx.a (Or.inl rfl) v hv_mv hadj)
  · exact absurd hfa hne_m
  · exact absurd hadj (G.loopless _)
  · exact absurd hmk (ctx.hno_cross_B ctx.a (Or.inl rfl) w hw_mv hadj)
  · exact absurd hadj.symm ctx.hda
  · rw [hfv] at hs2; exact Or.inl hs2
  · exact False.elim (hwx_kill hadj hmk.1 hmk.2)
  · exact absurd ⟨hmk.2, hmk.1⟩ (ctx.hno_cross_B ctx.a (Or.inl rfl) w hw_mv hadj.symm)
  · exact absurd hadj (G.loopless _)
  · exact absurd hfw hne_m
  · omega
  · omega
  · exact absurd hadj ctx.hda
  · exact absurd hfd hne_m
  · exact absurd hadj (G.loopless _)

/-- **Law 6 (`oneWay_kill`, direct)**: Same as `oneWay_kill_a` for any `x = μ₀(y)` with `adjB x`. -/
private lemma oneWay_kill (ctx : K3K1Ctx G p k) {v y : α}
    (hv : v ∈ ctx.M) (hy : y ∈ ctx.M) (hyv : y ≠ v) (hyw : y ≠ ctx.μ₀.val v)
    (hvy : G.Adj v y) (hryv : p.rank y v ≤ k) (hrvy : k < p.rank v y)
    (hvB : ctx.adjB v) (hvnRd : k < p.rank v ctx.d)
    (hxB : ctx.adjB (ctx.μ₀.val y)) (hxnRd : k < p.rank (ctx.μ₀.val y) ctx.d) :
    p.rank v (ctx.μ₀.val v) + k ≤ p.rank v y ∨
    (ctx.IsQ v (ctx.μ₀.val y) ∧ p.rank v (ctx.μ₀.val y) + k ≤ p.rank v y) := by
  rcases hxB with h | h | h
  · exact ctx.oneWay_kill_a hv hy hyv hyw hvy hryv hrvy hvB hvnRd h hxnRd
  · exact ctx.rot.oneWay_kill_a hv hy hyv hyw hvy hryv hrvy
      (by rcases hvB with h1 | h1 | h1 <;> [exact Or.inr (Or.inr h1); exact Or.inl h1; exact Or.inr (Or.inl h1)])
      hvnRd h hxnRd
  · exact ctx.rot.rot.oneWay_kill_a hv hy hyv hyw hvy hryv hrvy
      (by rcases hvB with h1 | h1 | h1 <;> [exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h1); exact Or.inl h1])
      hvnRd h hxnRd

/-- **Law 6 (`oneWay_kill_qswap`)**: Applying `oneWay_kill` after a single `Q`-swap of a Pure-Good
pair `{v, μ₀ v}` with `{q, μ₀ q}` (`q ∈ Qnbrs v`). -/
private lemma oneWay_kill_qswap (ctx : K3K1Ctx G p k) {v q y : α}
    (hv : v ∈ ctx.M) (hvB : ctx.adjB v) (hv'B : ctx.adjB (ctx.μ₀.val v))
    (hqM : q ∈ ctx.Qnbrs v)
    (hy : y ∈ ctx.M) (hyv : y ≠ v) (hyw : y ≠ ctx.μ₀.val v)
    (hvy : G.Adj v y) (hryv : p.rank y v ≤ k) (hrvy : k < p.rank v y)
    (hxB : ctx.adjB (ctx.μ₀.val y)) (hxnRd : k < p.rank (ctx.μ₀.val y) ctx.d) :
    p.rank v q + k ≤ p.rank v y ∨ ctx.IsQ v (ctx.μ₀.val y) := by
  have hq : ctx.IsQ v q := (Finset.mem_filter.mp hqM).2
  by_cases hqx : q = ctx.μ₀.val y
  · right; rwa [← hqx]
  · let v' := ctx.μ₀.val v
    let q' := ctx.μ₀.val q
    have hv' : v' ∈ ctx.M := ctx.mate_mem_M hv
    have hmv' : ctx.μ₀.val v' = v := ctx.μ₀.2 v
    have hvnRd : k < p.rank v ctx.d := ctx.not_Rd_of_adjB_pair hv hvB hv'B
    have hv'nRd : k < p.rank v' ctx.d := ctx.not_Rd_of_adjB_pair hv' hv'B (hmv'.symm ▸ hvB)
    obtain ⟨hq', _, _⟩ := ctx.Q_mate hq hv'B hv'nRd
    obtain ⟨hvq, hvv', hqq', hvq', hqv', hv'q'⟩ := ctx.IsQ_ne_mate hq
    obtain ⟨μ₀', hmax', _, _, hvy', _, hrest, hfix'⟩ := swapTwo_maxGood ctx.hmax
      (x := v') (y := v) (z := q) (w := q') hmv' rfl
      hvv'.symm hqv'.symm hv'q' hvq hvq' hqq'
      hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2 hq'.2.2.2.1 hq'.2.2.2.2.1 hq'.2.2.2.2.2
    let ctx' := ctx.withMatching μ₀' hmax' hfix'
    have hqy : q ≠ y := fun h ↦ by have := hq.2.2.2.2.1; rw [h] at this; omega
    have hq'y : q' ≠ y := fun h ↦ hqx (by rw [← ctx.μ₀.2 q]; exact congrArg ctx.μ₀.val h)
    have hy_unch : ctx'.μ₀.val y = ctx.μ₀.val y :=
      hrest y hyw hyv hqy.symm hq'y.symm
    have hvM' : v ∈ ctx'.M := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hv).2 ((hfix' v).1 h)⟩
    have hyM' : y ∈ ctx'.M := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hy).2 ((hfix' y).1 h)⟩
    have hv_ctx' : ctx'.μ₀.val v = q := hvy'
    have hres := ctx'.oneWay_kill hvM' hyM' hyv (by rw [hv_ctx']; exact hqy.symm)
      hvy hryv hrvy hvB hvnRd (hy_unch.symm ▸ hxB) (hy_unch.symm ▸ hxnRd)
    rw [hv_ctx', hy_unch] at hres
    rcases hres with hle | ⟨hq_vx', _⟩
    · exact Or.inl hle
    · right
      have hv_mv : ctx.μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
      have hx_mv : ctx.μ₀.val (ctx.μ₀.val y) ≠ ctx.μ₀.val y :=
        (Finset.mem_filter.mp (ctx.mate_mem_M hy)).2
      have hvw_ne_x : ctx.μ₀.val v ≠ ctx.μ₀.val y := fun h ↦ hyv (by
        have h1 := ctx.μ₀.2 v; have h2 := ctx.μ₀.2 y; rw [h] at h1; exact h2.symm.trans h1)
      exact ⟨hv_mv, hx_mv, hvw_ne_x, hq_vx'.2.2.2.1, hq_vx'.2.2.2.2.1, hq_vx'.2.2.2.2.2⟩

/-- **Law 6b (`oneWay_kill_wB_a`)**: For distinct mate pairs `{v, w}` and `{y, x}` in `M` with
one-way arc `y → v` (`rank_y(v) ≤ k < rank_v(y)`), `v ∉ R_d`, `w ∉ R_d`, `G.Adj w a`, and
`adjB v ∨ (adjB y ∧ y ∉ R_d)`, matching `{y, v}, {w, a}, {b, c}, {x, d}` forces either
`rank_v(w) + k ≤ rank_v(y)` or `IsQ v x ∧ rank_v(x) + k ≤ rank_v(y)`. Notice no `adjB x`
or `x ∉ R_d` is required! -/
private lemma oneWay_kill_wB_a (ctx : K3K1Ctx G p k) {v y : α}
    (hv : v ∈ ctx.M) (hy : y ∈ ctx.M) (hyv : y ≠ v) (hyw : y ≠ ctx.μ₀.val v)
    (hvy : G.Adj v y) (hryv : p.rank y v ≤ k) (hrvy : k < p.rank v y)
    (hvnRd : k < p.rank v ctx.d) (hwa : G.Adj (ctx.μ₀.val v) ctx.a)
    (hwnRd : k < p.rank (ctx.μ₀.val v) ctx.d)
    (hvB_or_hyB : ctx.adjB v ∨ (ctx.adjB y ∧ k < p.rank y ctx.d)) :
    p.rank v (ctx.μ₀.val v) + k ≤ p.rank v y ∨
    (ctx.IsQ v (ctx.μ₀.val y) ∧ p.rank v (ctx.μ₀.val y) + k ≤ p.rank v y) := by
  let w := ctx.μ₀.val v
  let x := ctx.μ₀.val y
  have hw : w ∈ ctx.M := ctx.mate_mem_M hv
  have hx : x ∈ ctx.M := ctx.mate_mem_M hy
  have hmw : ctx.μ₀.val w = v := ctx.μ₀.2 v
  have hmx : ctx.μ₀.val x = y := ctx.μ₀.2 y
  have hv_mv : ctx.μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
  have hw_mv : ctx.μ₀.val w ≠ w := (Finset.mem_filter.mp hw).2
  have hy_mv : ctx.μ₀.val y ≠ y := (Finset.mem_filter.mp hy).2
  have hx_mv : ctx.μ₀.val x ≠ x := (Finset.mem_filter.mp hx).2
  have hvw : v ≠ w := hv_mv.symm
  have hyx : y ≠ x := hy_mv.symm
  have hvx : v ≠ x := fun h ↦ hyw (by rw [← hmx, ← h])
  have hxw : x ≠ w := fun h ↦ hyv (by rw [← hmx, h, hmw])
  have ⟨hva_ne, hvb_ne, hvc_ne, hvd_ne⟩ := ctx.ne_U_of_mem_M hv
  have ⟨hwa_ne, hwb_ne, hwc_ne, hwd_ne⟩ := ctx.ne_U_of_mem_M hw
  have ⟨hya_ne, hyb_ne, hyc_ne, hyd_ne⟩ := ctx.ne_U_of_mem_M hy
  have ⟨hxa_ne, hxb_ne, hxc_ne, hxd_ne⟩ := ctx.ne_U_of_mem_M hx
  let S : Finset α := {y, v, w, ctx.a, ctx.b, ctx.c, x, ctx.d}
  have hS : ∀ t, t ∈ S ↔ ctx.μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [x]
      · simp [w]
      · simp [hmw]
      · simp [ctx.fix_a]
      · simp [ctx.fix_b]
      · simp [ctx.fix_c]
      · simp [hmx]
      · simp [ctx.fix_d]
    · rintro (h | h | h | h | h | h | h | h)
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, x]
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, w]
      · have := ctx.μ₀.2 t; rw [h, hmw] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_a] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_b] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_c] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, hmx] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_d] at this; simp [this.symm]
  obtain ⟨hgy, hgv, hgw, hga, hgb, hgc, hgx, hgd⟩ := swap4_eval
    hyw hya_ne hyb_ne hyc_ne hyx hyd_ne
    hvw hva_ne hvb_ne hvc_ne hvx hvd_ne
    hwb_ne hwc_ne hxw.symm hwd_ne
    ctx.hab ctx.hac hxa_ne.symm ctx.had
    hxb_ne.symm ctx.hbd hxc_ne.symm ctx.hcd
  let μ := patchMatching ctx.μ₀ S hS (swap4 y v w ctx.a ctx.b ctx.c x ctx.d)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgy, hgv]
      · rw [hgv, hgy]
      · rw [hgw, hga]
      · rw [hga, hgw]
      · rw [hgb, hgc]
      · rw [hgc, hgb]
      · rw [hgx, hgd]
      · rw [hgd, hgx])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgy]; simp
      · rw [hgv]; simp
      · rw [hgw]; simp
      · rw [hga]; simp [w]
      · rw [hgb]; simp
      · rw [hgc]; simp
      · rw [hgx]; simp
      · rw [hgd]; simp [x])
  have hfy : μ.val y = v := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hfv : μ.val v = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgv]
  have hfw : μ.val w = ctx.a := by rw [patchMatching_of_mem (hx := by simp [S]), hgw]
  have hfa : μ.val ctx.a = w := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hfb : μ.val ctx.b = ctx.c := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hfc : μ.val ctx.c = ctx.b := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hfx : μ.val x = ctx.d := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hfd : μ.val ctx.d = x := by rw [patchMatching_of_mem (hx := by simp [S]), hgd]
  have hfo : ∀ t, t ∉ S → μ.val t = ctx.μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → ctx.μ₀.val t ≠ t := fun t ht hf ↦ by
    have htU : t ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    rcases (ctx.mem_U_iff t).1 htU with rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hfy]; exact hyv.symm
      · rw [hfv]; exact hyv
      · rw [hfw]; exact hwa_ne.symm
      · rw [hfa]; exact hwa_ne
      · rw [hfb]; exact ctx.hbc.symm
      · rw [hfc]; exact ctx.hbc
      · rw [hfx]; exact hxd_ne.symm
      · rw [hfd]; exact hxd_ne
    · rw [hfo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · right; rw [hfy]; exact hvy.symm
      · right; rw [hfv]; exact hvy
      · right; rw [hfw]; exact hwa
      · right; rw [hfa]; exact hwa.symm
      · right; rw [hfb]; exact ctx.hbc_a
      · right; rw [hfc]; exact ctx.hbc_a.symm
      · right; rw [hfx]; exact (ctx.adj_d_of_mem_M hx).symm
      · right; rw [hfd]; exact ctx.adj_d_of_mem_M hx
    · rw [hfo t htS]; exact ctx.hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall; exact ctx.hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  have hmk := perfect_matching_blocker_is_mk p (fun t ↦ (ctx.hreg t).le) hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hin : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = v ∨ t = w ∨ t = ctx.a ∨ t = x ∨ t = ctx.d := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hklt : k < p.rank t (μ.val t) := by omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht
      · rw [ht, hfy] at hklt; omega
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr (Or.inl ht))
      · rw [ht, hfb, ctx.hr_bc] at hklt; have := ctx.hk; omega
      · rw [ht] at hts hgt hgs hpos
        rw [hfc, ctx.hr_cb] at hgt
        have hteq : s = ctx.a := p.rank_inj ctx.c s ctx.a hts ctx.hca_a (by rw [ctx.hr_ca]; omega)
        rw [hteq, hfa, ctx.hr_ac] at hgs
        have := p.rank_le ctx.a w hwa.symm; have := ctx.hreg ctx.a; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ht)))
    · rw [hfo t htS] at hklt
      have := ctx.hmax.2.1 t (hnotS_mv t htS); omega
  have hin1 := hin s₁ s₂ hadj hs1 hs2
  have hin2 := hin s₂ s₁ hadj.symm hs2 hs1
  have hwx_kill : ∀ (h1 : G.Adj w x), p.rank w x ≤ k → p.rank x w ≤ k → False := by
    intro hwx_a hrwx hrxw
    have hq_wx : ctx.IsQ w x := ⟨hw_mv, hx_mv, by rw [hmw]; exact hvx, hwx_a, hrwx, hrxw⟩
    rcases hvB_or_hyB with hvB | ⟨hyB, hynRd⟩
    · obtain ⟨hq_vy, _, _⟩ := ctx.Q_mate hq_wx (hmw.symm ▸ hvB) (hmw.symm ▸ hvnRd)
      rw [hmw, hmx] at hq_vy
      have := hq_vy.2.2.2.2.1; omega
    · obtain ⟨hq_yv, _, _⟩ := ctx.Q_mate (ctx.IsQ_symm hq_wx) (hmx.symm ▸ hyB) (hmx.symm ▸ hynRd)
      rw [hmw, hmx] at hq_yv
      have := hq_yv.2.2.2.2.2; omega
  have hwnRd' : k < p.rank w ctx.d := hwnRd
  rcases hin1 with h1 | h1 | h1 | h1 | h1 <;> rcases hin2 with h2 | h2 | h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hne_m hs1 hs2 hmk
  · exact absurd hadj (G.loopless _)
  · rw [hfv] at hs1; exact Or.inl hs1
  · exact absurd ⟨hmk.2, hmk.1⟩ (ctx.hno_cross_B ctx.a (Or.inl rfl) v hv_mv hadj.symm)
  · rw [hfv] at hs1; exact Or.inr ⟨⟨hv_mv, hx_mv, hxw.symm, hadj, hmk.1, hmk.2⟩, hs1⟩
  · omega
  · rw [hfv] at hs2; exact Or.inl hs2
  · exact absurd hadj (G.loopless _)
  · exact absurd hfw hne_m
  · exact False.elim (hwx_kill hadj hmk.1 hmk.2)
  · omega
  · exact absurd hmk (ctx.hno_cross_B ctx.a (Or.inl rfl) v hv_mv hadj)
  · exact absurd hfa hne_m
  · exact absurd hadj (G.loopless _)
  · exact absurd hmk (ctx.hno_cross_B ctx.a (Or.inl rfl) x hx_mv hadj)
  · exact absurd hadj.symm ctx.hda
  · rw [hfv] at hs2; exact Or.inr ⟨⟨hv_mv, hx_mv, hxw.symm, hadj.symm, hmk.2, hmk.1⟩, hs2⟩
  · exact False.elim (hwx_kill hadj.symm hmk.2 hmk.1)
  · exact absurd ⟨hmk.2, hmk.1⟩ (ctx.hno_cross_B ctx.a (Or.inl rfl) x hx_mv hadj.symm)
  · exact absurd hadj (G.loopless _)
  · exact absurd hfx hne_m
  · omega
  · omega
  · exact absurd hadj ctx.hda
  · exact absurd hfd hne_m
  · exact absurd hadj (G.loopless _)

/-- **Law 6b (`oneWay_kill_wB`, direct)**: Same as `oneWay_kill_wB_a` for any `w = μ₀(v)` with
`adjB w`. -/
private lemma oneWay_kill_wB (ctx : K3K1Ctx G p k) {v y : α}
    (hv : v ∈ ctx.M) (hy : y ∈ ctx.M) (hyv : y ≠ v) (hyw : y ≠ ctx.μ₀.val v)
    (hvy : G.Adj v y) (hryv : p.rank y v ≤ k) (hrvy : k < p.rank v y)
    (hvnRd : k < p.rank v ctx.d) (hwB : ctx.adjB (ctx.μ₀.val v))
    (hwnRd : k < p.rank (ctx.μ₀.val v) ctx.d)
    (hvB_or_hyB : ctx.adjB v ∨ (ctx.adjB y ∧ k < p.rank y ctx.d)) :
    p.rank v (ctx.μ₀.val v) + k ≤ p.rank v y ∨
    (ctx.IsQ v (ctx.μ₀.val y) ∧ p.rank v (ctx.μ₀.val y) + k ≤ p.rank v y) := by
  have hrot : ∀ (t : α), ctx.adjB t → ctx.rot.adjB t := fun t ht ↦ by
    rcases ht with h | h | h <;> [exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)]
  have hrot2 : ∀ (t : α), ctx.adjB t → ctx.rot.rot.adjB t := fun t ht ↦ by
    rcases ht with h | h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h]
  rcases hwB with h | h | h
  · exact ctx.oneWay_kill_wB_a hv hy hyv hyw hvy hryv hrvy hvnRd h hwnRd hvB_or_hyB
  · exact ctx.rot.oneWay_kill_wB_a hv hy hyv hyw hvy hryv hrvy hvnRd h hwnRd
      (hvB_or_hyB.imp (hrot v) fun ⟨hyB, hyn⟩ ↦ ⟨hrot y hyB, hyn⟩)
  · exact ctx.rot.rot.oneWay_kill_wB_a hv hy hyv hyw hvy hryv hrvy hvnRd h hwnRd
      (hvB_or_hyB.imp (hrot2 v) fun ⟨hyB, hyn⟩ ↦ ⟨hrot2 y hyB, hyn⟩)

/-- **Law 6b (`oneWay_kill_wB_qswap`)**: Applying `oneWay_kill_wB` after a single `Q`-swap of
`{v, μ₀ v}` with `{q, μ₀ q}` (`q ∈ Qnbrs v`, `adjB q`, `q ∉ R_d`, `q ≠ μ₀ y`). Works for BOTH
Pure-Good `v` and `v ∈ Z` (with `adjB y ∧ y ∉ R_d`)! -/
private lemma oneWay_kill_wB_qswap (ctx : K3K1Ctx G p k) {v q y : α}
    (hv : v ∈ ctx.M) (hvnRd : k < p.rank v ctx.d)
    (hwB : ctx.adjB (ctx.μ₀.val v)) (hwnRd : k < p.rank (ctx.μ₀.val v) ctx.d)
    (hqM : q ∈ ctx.Qnbrs v) (hqB : ctx.adjB q) (hqnRd : k < p.rank q ctx.d)
    (hy : y ∈ ctx.M) (hyv : y ≠ v) (hyw : y ≠ ctx.μ₀.val v) (hqx : q ≠ ctx.μ₀.val y)
    (hvy : G.Adj v y) (hryv : p.rank y v ≤ k) (hrvy : k < p.rank v y)
    (hvB_or_hyB : ctx.adjB v ∨ (ctx.adjB y ∧ k < p.rank y ctx.d)) :
    p.rank v q + k ≤ p.rank v y ∨
    (ctx.IsQ v (ctx.μ₀.val y) ∧ p.rank v (ctx.μ₀.val y) + k ≤ p.rank v y) := by
  have hq : ctx.IsQ v q := (Finset.mem_filter.mp hqM).2
  let v' := ctx.μ₀.val v
  let q' := ctx.μ₀.val q
  have hmv' : ctx.μ₀.val v' = v := ctx.μ₀.2 v
  obtain ⟨hq', _, _⟩ := ctx.Q_mate hq hwB hwnRd
  obtain ⟨hvq, hvv', hqq', hvq', hqv', hv'q'⟩ := ctx.IsQ_ne_mate hq
  obtain ⟨μ₀', hmax', _, _, hvy', _, hrest, hfix'⟩ := swapTwo_maxGood ctx.hmax
    (x := v') (y := v) (z := q) (w := q') hmv' rfl
    hvv'.symm hqv'.symm hv'q' hvq hvq' hqq'
    hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2 hq'.2.2.2.1 hq'.2.2.2.2.1 hq'.2.2.2.2.2
  let ctx' := ctx.withMatching μ₀' hmax' hfix'
  have hqy : q ≠ y := fun h ↦ by have := hq.2.2.2.2.1; rw [h] at this; omega
  have hq'y : q' ≠ y := fun h ↦ hqx (by rw [← ctx.μ₀.2 q]; exact congrArg ctx.μ₀.val h)
  have hy_unch : ctx'.μ₀.val y = ctx.μ₀.val y :=
    hrest y hyw hyv hqy.symm hq'y.symm
  have hvM' : v ∈ ctx'.M := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hv).2 ((hfix' v).1 h)⟩
  have hyM' : y ∈ ctx'.M := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hy).2 ((hfix' y).1 h)⟩
  have hv_ctx' : ctx'.μ₀.val v = q := hvy'
  have hres := ctx'.oneWay_kill_wB hvM' hyM' hyv (by rw [hv_ctx']; exact hqy.symm)
    hvy hryv hrvy hvnRd (hv_ctx'.symm ▸ hqB) (hv_ctx'.symm ▸ hqnRd) hvB_or_hyB
  rw [hv_ctx', hy_unch] at hres
  rcases hres with hle | ⟨hq_vx', hgap⟩
  · exact Or.inl hle
  · right
    have hv_mv : ctx.μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
    have hx_mv : ctx.μ₀.val (ctx.μ₀.val y) ≠ ctx.μ₀.val y :=
      (Finset.mem_filter.mp (ctx.mate_mem_M hy)).2
    have hvw_ne_x : ctx.μ₀.val v ≠ ctx.μ₀.val y := fun h ↦ hyv (by
      have h1 := ctx.μ₀.2 v; have h2 := ctx.μ₀.2 y; rw [h] at h1; exact h2.symm.trans h1)
    exact ⟨⟨hv_mv, hx_mv, hvw_ne_x, hq_vx'.2.2.2.1, hq_vx'.2.2.2.2.1, hq_vx'.2.2.2.2.2⟩, hgap⟩

/-- **Law 7 (`oneWay_Rd_kill_a`)**: For distinct mate pairs `{v, w}` and `{y, x}` in `M` with
one-way arc `y → v` (`rank_y(v) ≤ k < rank_v(y)`), `v ∉ R_d`, `w ∉ R_d`, `G.Adj w a`, and
`x ∈ R_d`, matching `{y, v}, {w, a}, {b, c}, {x, d}` forces `rank_v(w) + k ≤ rank_v(y)`. -/
private lemma oneWay_Rd_kill_a (ctx : K3K1Ctx G p k) {v y : α}
    (hv : v ∈ ctx.M) (hy : y ∈ ctx.M) (hyv : y ≠ v) (hyw : y ≠ ctx.μ₀.val v)
    (hvy : G.Adj v y) (hryv : p.rank y v ≤ k) (hrvy : k < p.rank v y)
    (hvnRd : k < p.rank v ctx.d) (hwa : G.Adj (ctx.μ₀.val v) ctx.a)
    (hwnRd : k < p.rank (ctx.μ₀.val v) ctx.d) (hxRd : p.rank (ctx.μ₀.val y) ctx.d ≤ k) :
    p.rank v (ctx.μ₀.val v) + k ≤ p.rank v y := by
  let w := ctx.μ₀.val v
  let x := ctx.μ₀.val y
  have hw : w ∈ ctx.M := ctx.mate_mem_M hv
  have hx : x ∈ ctx.M := ctx.mate_mem_M hy
  have hmw : ctx.μ₀.val w = v := ctx.μ₀.2 v
  have hmx : ctx.μ₀.val x = y := ctx.μ₀.2 y
  have hv_mv : ctx.μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
  have hw_mv : ctx.μ₀.val w ≠ w := (Finset.mem_filter.mp hw).2
  have hy_mv : ctx.μ₀.val y ≠ y := (Finset.mem_filter.mp hy).2
  have hvw : v ≠ w := hv_mv.symm
  have hyx : y ≠ x := hy_mv.symm
  have hvx : v ≠ x := fun h ↦ hyw (by rw [← hmx, ← h])
  have hwx : w ≠ x := fun h ↦ hyv (by rw [← hmx, ← h, hmw])
  have ⟨hva_ne, hvb_ne, hvc_ne, hvd_ne⟩ := ctx.ne_U_of_mem_M hv
  have ⟨hwa_ne, hwb_ne, hwc_ne, hwd_ne⟩ := ctx.ne_U_of_mem_M hw
  have ⟨hya_ne, hyb_ne, hyc_ne, hyd_ne⟩ := ctx.ne_U_of_mem_M hy
  have ⟨hxa_ne, hxb_ne, hxc_ne, hxd_ne⟩ := ctx.ne_U_of_mem_M hx
  let S : Finset α := {y, v, w, ctx.a, ctx.b, ctx.c, x, ctx.d}
  have hS : ∀ t, t ∈ S ↔ ctx.μ₀.val t ∈ S := by
    intro t; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp [x]
      · simp [w]
      · simp [hmw]
      · simp [ctx.fix_a]
      · simp [ctx.fix_b]
      · simp [ctx.fix_c]
      · simp [hmx]
      · simp [ctx.fix_d]
    · rintro (h | h | h | h | h | h | h | h)
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, x]
      · have := ctx.μ₀.2 t; rw [h] at this; simp [this.symm, w]
      · have := ctx.μ₀.2 t; rw [h, hmw] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_a] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_b] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_c] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, hmx] at this; simp [this.symm]
      · have := ctx.μ₀.2 t; rw [h, ctx.fix_d] at this; simp [this.symm]
  obtain ⟨hgy, hgv, hgw, hga, hgb, hgc, hgx, hgd⟩ := swap4_eval
    hyw hya_ne hyb_ne hyc_ne hyx hyd_ne
    hvw hva_ne hvb_ne hvc_ne hvx hvd_ne
    hwb_ne hwc_ne hwx hwd_ne
    ctx.hab ctx.hac hxa_ne.symm ctx.had
    hxb_ne.symm ctx.hbd hxc_ne.symm ctx.hcd
  let μ := patchMatching ctx.μ₀ S hS (swap4 y v w ctx.a ctx.b ctx.c x ctx.d)
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgy, hgv]
      · rw [hgv, hgy]
      · rw [hgw, hga]
      · rw [hga, hgw]
      · rw [hgb, hgc]
      · rw [hgc, hgb]
      · rw [hgx, hgd]
      · rw [hgd, hgx])
    (fun t ht ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hgy]; simp
      · rw [hgv]; simp
      · rw [hgw]; simp
      · rw [hga]; simp [w]
      · rw [hgb]; simp
      · rw [hgc]; simp
      · rw [hgx]; simp
      · rw [hgd]; simp [x])
  have hfy : μ.val y = v := by rw [patchMatching_of_mem (hx := by simp [S]), hgy]
  have hfv : μ.val v = y := by rw [patchMatching_of_mem (hx := by simp [S]), hgv]
  have hfw : μ.val w = ctx.a := by rw [patchMatching_of_mem (hx := by simp [S]), hgw]
  have hfa : μ.val ctx.a = w := by rw [patchMatching_of_mem (hx := by simp [S]), hga]
  have hfb : μ.val ctx.b = ctx.c := by rw [patchMatching_of_mem (hx := by simp [S]), hgb]
  have hfc : μ.val ctx.c = ctx.b := by rw [patchMatching_of_mem (hx := by simp [S]), hgc]
  have hfx : μ.val x = ctx.d := by rw [patchMatching_of_mem (hx := by simp [S]), hgx]
  have hfd : μ.val ctx.d = x := by rw [patchMatching_of_mem (hx := by simp [S]), hgd]
  have hfo : ∀ t, t ∉ S → μ.val t = ctx.μ₀.val t := fun t ht ↦ patchMatching_of_notMem _ _ _ _ _ _ ht
  have hnotS_mv : ∀ t, t ∉ S → ctx.μ₀.val t ≠ t := fun t ht hf ↦ by
    have htU : t ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    rcases (ctx.mem_U_iff t).1 htU with rfl | rfl | rfl | rfl <;> exact ht (by simp [S])
  have hpm : ∀ t, μ.val t ≠ t := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · rw [hfy]; exact hyv.symm
      · rw [hfv]; exact hyv
      · rw [hfw]; exact hwa_ne.symm
      · rw [hfa]; exact hwa_ne
      · rw [hfb]; exact ctx.hbc.symm
      · rw [hfc]; exact ctx.hbc
      · rw [hfx]; exact hxd_ne.symm
      · rw [hfd]; exact hxd_ne
    · rw [hfo t htS]; exact hnotS_mv t htS
  have hacc : IsAcceptable G μ := fun t ↦ by
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht <;> rw [ht]
      · right; rw [hfy]; exact hvy.symm
      · right; rw [hfv]; exact hvy
      · right; rw [hfw]; exact hwa
      · right; rw [hfa]; exact hwa.symm
      · right; rw [hfb]; exact ctx.hbc_a
      · right; rw [hfc]; exact ctx.hbc_a.symm
      · right; rw [hfx]; exact (ctx.adj_d_of_mem_M hx).symm
      · right; rw [hfd]; exact ctx.adj_d_of_mem_M hx
    · rw [hfo t htS]; exact ctx.hmax.1 t
  have hblk : ∃ s₁ s₂, IsKBlockingPair G p.rank k μ s₁ s₂ := by
    by_contra hall; push_neg at hall; exact ctx.hno μ ⟨hacc, hall⟩
  obtain ⟨s₁, s₂, hadj, hne_m, hs1, hs2⟩ := hblk
  have hmk := perfect_matching_blocker_is_mk p (fun t ↦ (ctx.hreg t).le) hacc hpm ⟨hadj, hne_m, hs1, hs2⟩
  have hin : ∀ t s, G.Adj t s → p.rank t s + k ≤ p.rank t (μ.val t) →
      p.rank s t + k ≤ p.rank s (μ.val s) → t = v ∨ t = w ∨ t = ctx.a ∨ t = ctx.d := by
    intro t s hts hgt hgs
    have hpos := p.rank_pos t s hts
    have hklt : k < p.rank t (μ.val t) := by omega
    by_cases htS : t ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with ht | ht | ht | ht | ht | ht | ht | ht
      · rw [ht, hfy] at hklt; omega
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr (Or.inl ht))
      · rw [ht, hfb, ctx.hr_bc] at hklt; have := ctx.hk; omega
      · rw [ht] at hts hgt hgs hpos
        rw [hfc, ctx.hr_cb] at hgt
        have hteq : s = ctx.a := p.rank_inj ctx.c s ctx.a hts ctx.hca_a (by rw [ctx.hr_ca]; omega)
        rw [hteq, hfa, ctx.hr_ac] at hgs
        have := p.rank_le ctx.a w hwa.symm; have := ctx.hreg ctx.a; omega
      · rw [ht, hfx] at hklt; change k < p.rank (ctx.μ₀.val y) ctx.d at hklt; omega
      · exact Or.inr (Or.inr (Or.inr ht))
    · rw [hfo t htS] at hklt
      have := ctx.hmax.2.1 t (hnotS_mv t htS); omega
  have hin1 := hin s₁ s₂ hadj hs1 hs2
  have hin2 := hin s₂ s₁ hadj.symm hs2 hs1
  have hwnRd' : k < p.rank w ctx.d := hwnRd
  rcases hin1 with h1 | h1 | h1 | h1 <;> rcases hin2 with h2 | h2 | h2 | h2 <;>
  rw [h1, h2] at hadj hne_m hs1 hs2 hmk
  · exact absurd hadj (G.loopless _)
  · rw [hfv] at hs1; exact hs1
  · exact absurd ⟨hmk.2, hmk.1⟩ (ctx.hno_cross_B ctx.a (Or.inl rfl) v hv_mv hadj.symm)
  · omega
  · rw [hfv] at hs2; exact hs2
  · exact absurd hadj (G.loopless _)
  · exact absurd hfw hne_m
  · omega
  · exact absurd hmk (ctx.hno_cross_B ctx.a (Or.inl rfl) v hv_mv hadj)
  · exact absurd hfa hne_m
  · exact absurd hadj (G.loopless _)
  · exact absurd hadj.symm ctx.hda
  · omega
  · omega
  · exact absurd hadj ctx.hda
  · exact absurd hadj (G.loopless _)

/-- **Law 7 (`oneWay_Rd_kill`, direct)**: Same as `oneWay_Rd_kill_a` for any `w = μ₀(v)` with `adjB w`. -/
private lemma oneWay_Rd_kill (ctx : K3K1Ctx G p k) {v y : α}
    (hv : v ∈ ctx.M) (hy : y ∈ ctx.M) (hyv : y ≠ v) (hyw : y ≠ ctx.μ₀.val v)
    (hvy : G.Adj v y) (hryv : p.rank y v ≤ k) (hrvy : k < p.rank v y)
    (hvnRd : k < p.rank v ctx.d) (hwB : ctx.adjB (ctx.μ₀.val v))
    (hwnRd : k < p.rank (ctx.μ₀.val v) ctx.d) (hxRd : p.rank (ctx.μ₀.val y) ctx.d ≤ k) :
    p.rank v (ctx.μ₀.val v) + k ≤ p.rank v y := by
  rcases hwB with h | h | h
  · exact ctx.oneWay_Rd_kill_a hv hy hyv hyw hvy hryv hrvy hvnRd h hwnRd hxRd
  · exact ctx.rot.oneWay_Rd_kill_a hv hy hyv hyw hvy hryv hrvy hvnRd h hwnRd hxRd
  · exact ctx.rot.rot.oneWay_Rd_kill_a hv hy hyv hyw hvy hryv hrvy hvnRd h hwnRd hxRd

/-- **Law 7 (`oneWay_Rd_kill_qswap`)**: Applying `oneWay_Rd_kill` after a single `Q`-swap of a
Pure-Good pair `{v, μ₀ v}` with `{q, μ₀ q}` (`q ∈ Qnbrs v`, `adjB q`). -/
private lemma oneWay_Rd_kill_qswap (ctx : K3K1Ctx G p k) {v q y : α}
    (hv : v ∈ ctx.M) (hvB : ctx.adjB v) (hv'B : ctx.adjB (ctx.μ₀.val v))
    (hqM : q ∈ ctx.Qnbrs v) (hqB : ctx.adjB q)
    (hy : y ∈ ctx.M) (hyv : y ≠ v) (hyw : y ≠ ctx.μ₀.val v)
    (hvy : G.Adj v y) (hryv : p.rank y v ≤ k) (hrvy : k < p.rank v y)
    (hxRd : p.rank (ctx.μ₀.val y) ctx.d ≤ k) :
    p.rank v q + k ≤ p.rank v y := by
  have hq : ctx.IsQ v q := (Finset.mem_filter.mp hqM).2
  have hqnRd : k < p.rank q ctx.d := ((ctx.pureGood_props hv hvB hv'B).1 q hqM).1
  have hqx : q ≠ ctx.μ₀.val y := fun h ↦ by rw [h] at hqnRd; omega
  let v' := ctx.μ₀.val v
  let q' := ctx.μ₀.val q
  have hv' : v' ∈ ctx.M := ctx.mate_mem_M hv
  have hmv' : ctx.μ₀.val v' = v := ctx.μ₀.2 v
  have hvnRd : k < p.rank v ctx.d := ctx.not_Rd_of_adjB_pair hv hvB hv'B
  have hv'nRd : k < p.rank v' ctx.d := ctx.not_Rd_of_adjB_pair hv' hv'B (hmv'.symm ▸ hvB)
  obtain ⟨hq', _, _⟩ := ctx.Q_mate hq hv'B hv'nRd
  obtain ⟨hvq, hvv', hqq', hvq', hqv', hv'q'⟩ := ctx.IsQ_ne_mate hq
  obtain ⟨μ₀', hmax', _, _, hvy', _, hrest, hfix'⟩ := swapTwo_maxGood ctx.hmax
    (x := v') (y := v) (z := q) (w := q') hmv' rfl
    hvv'.symm hqv'.symm hv'q' hvq hvq' hqq'
    hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2 hq'.2.2.2.1 hq'.2.2.2.2.1 hq'.2.2.2.2.2
  let ctx' := ctx.withMatching μ₀' hmax' hfix'
  have hqy : q ≠ y := fun h ↦ by have := hq.2.2.2.2.1; rw [h] at this; omega
  have hq'y : q' ≠ y := fun h ↦ hqx (by rw [← ctx.μ₀.2 q]; exact congrArg ctx.μ₀.val h)
  have hy_unch : ctx'.μ₀.val y = ctx.μ₀.val y := hrest y hyw hyv hqy.symm hq'y.symm
  have hvM' : v ∈ ctx'.M := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hv).2 ((hfix' v).1 h)⟩
  have hyM' : y ∈ ctx'.M := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hy).2 ((hfix' y).1 h)⟩
  have hv_ctx' : ctx'.μ₀.val v = q := hvy'
  have hres := ctx'.oneWay_Rd_kill hvM' hyM' hyv (by rw [hv_ctx']; exact hqy.symm)
    hvy hryv hrvy hvnRd (hv_ctx'.symm ▸ hqB) (hv_ctx'.symm ▸ hqnRd) (hy_unch.symm ▸ hxRd)
  rwa [hv_ctx'] at hres

/-- Gap to all of `U` for a Pure-Good vertex `v` with `(Qnbrs v).Nonempty`: for `q = μ₀(v)` and
every `q ∈ Qnbrs v` with `adjB q`, `rank_v(q) + k ≤ rank_v(u)` for all `u ∈ N(v) ∩ U`. -/
private lemma pureGood_U_gap (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M)
    (hvB : ctx.adjB v) (hv'B : ctx.adjB (ctx.μ₀.val v))
    (hne : (ctx.Qnbrs v).Nonempty) {q : α}
    (hq : q = ctx.μ₀.val v ∨ (q ∈ ctx.Qnbrs v ∧ ctx.adjB q)) :
    ∀ u ∈ ctx.U, G.Adj v u → p.rank v q + k ≤ p.rank v u := by
  let v' := ctx.μ₀.val v
  have hv' : v' ∈ ctx.M := ctx.mate_mem_M hv
  have hmv' : ctx.μ₀.val v' = v := ctx.μ₀.2 v
  have hvnRd : k < p.rank v ctx.d := ctx.not_Rd_of_adjB_pair hv hvB hv'B
  have hv'nRd : k < p.rank v' ctx.d := ctx.not_Rd_of_adjB_pair hv' hv'B (hmv'.symm ▸ hvB)
  have hBd : (∀ u ∈ ctx.B, G.Adj v u → p.rank v q + k ≤ p.rank v u) ∧
      p.rank v q + k ≤ p.rank v ctx.d := by
    rcases hq with rfl | ⟨hqM, hqB⟩
    · obtain ⟨q₀, hq₀M⟩ := hne
      have hq₀ : ctx.IsQ v q₀ := (Finset.mem_filter.mp hq₀M).2
      let q₀' := ctx.μ₀.val q₀
      have hmq₀ : ctx.μ₀.val q₀' = q₀ := ctx.μ₀.2 q₀
      obtain ⟨hq₀', _, _⟩ := ctx.Q_mate hq₀ hv'B hv'nRd
      obtain ⟨hvq, hvv', hqq', hvq', hqv', hv'q'⟩ := ctx.IsQ_ne_mate hq₀
      obtain ⟨μ₀', hmax', _, hv'x, _, hqz', _, hfix'⟩ := swapTwo_maxGood ctx.hmax
        (x := v') (y := v) (z := q₀) (w := q₀') hmv' rfl
        hvv'.symm hqv'.symm hv'q' hvq hvq' hqq'
        hq₀.2.2.2.1 hq₀.2.2.2.2.1 hq₀.2.2.2.2.2 hq₀'.2.2.2.1 hq₀'.2.2.2.2.1 hq₀'.2.2.2.2.2
      let ctx' := ctx.withMatching μ₀' hmax' hfix'
      have hq_qq' : ctx'.IsQ q₀ q₀' := by
        have hq₀_mem : q₀ ∈ ctx.M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀.2.1⟩
        have hq₀'_mem : q₀' ∈ ctx.M := ctx.mate_mem_M hq₀_mem
        refine ⟨fun h ↦ hq₀.2.1 ((hfix' q₀).1 h), fun h ↦ hq₀'.2.1 ((hfix' q₀').1 h), ?_,
          ctx.mate_adj hq₀_mem, ctx.mate_rank_le hq₀_mem, ?_⟩
        · change μ₀'.val q₀ ≠ q₀'; rw [hqz']; exact hvq'
        · have := ctx.mate_rank_le hq₀'_mem; rwa [hmq₀] at this
      have hv_ctx' : ctx'.μ₀.val q₀ = v := hqz'
      have hv'_ctx' : ctx'.μ₀.val q₀' = v' := hv'x
      obtain ⟨_, hv_B, _⟩ := ctx'.Q_mate hq_qq' (hv_ctx'.symm ▸ hvB) (hv_ctx'.symm ▸ hvnRd)
      obtain ⟨_, _, hv_d⟩ := ctx'.Q_mate (ctx'.IsQ_symm hq_qq') (hv'_ctx'.symm ▸ hv'B) (hv'_ctx'.symm ▸ hv'nRd)
      rw [hv_ctx', hv'_ctx'] at hv_B hv_d
      exact ⟨hv_B, hv_d⟩
    · have hq_isQ : ctx.IsQ v q := (Finset.mem_filter.mp hqM).2
      have hmq : ctx.μ₀.val (ctx.μ₀.val q) = q := ctx.μ₀.2 q
      have hqnRd : k < p.rank q ctx.d := ((ctx.pureGood_props hv hvB hv'B).1 q hqM).1
      obtain ⟨hq', _, _⟩ := ctx.Q_mate hq_isQ hv'B hv'nRd
      obtain ⟨_, hv_B, _⟩ := ctx.Q_mate hq' (hmv'.symm ▸ hvB) (hmv'.symm ▸ hvnRd)
      obtain ⟨_, _, hv_d⟩ := ctx.Q_mate (ctx.IsQ_symm hq') (hmq.symm ▸ hqB) (hmq.symm ▸ hqnRd)
      rw [hmv', hmq] at hv_B hv_d
      exact ⟨hv_B, hv_d⟩
  intro u hu hvu
  rcases (ctx.mem_U_iff u).1 hu with rfl | rfl | rfl | rfl
  · exact hBd.1 ctx.a (by simp [B]) hvu
  · exact hBd.1 ctx.b (by simp [B]) hvu
  · exact hBd.1 ctx.c (by simp [B]) hvu
  · exact hBd.2

/-- **Unified `degBot` lower bound (`degBot_of_Sgood`)**: For any Pure-Good `v ∈ M` and any
`S ⊆ Qnbrs v` with `∀ q ∈ S, adjB q`, every rank slot in `(k, k + r_max)` contains a `Bot`-neighbor
of `v`, a one-way arc `μ₀(x) → v` with `x ∈ S`, or a one-way arc `y → v` with `μ₀(y) ∈ Qnbrs v \ S`
and `rank_v(μ₀ y) < r_max` (which forces an extra rank slot below `r_max` and cancels out!). -/
private lemma degBot_of_Sgood (ctx : K3K1Ctx G p k) {v : α} (hv : v ∈ ctx.M)
    (hvB : ctx.adjB v) (hv'B : ctx.adjB (ctx.μ₀.val v))
    (S : Finset α) (hS_sub : S ⊆ ctx.Qnbrs v) (hS_adjB : ∀ q ∈ S, ctx.adjB q) :
    S.card ≤ ctx.degBot v +
      (S.filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
        p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card := by
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.card_empty]; exact Nat.zero_le _
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  have hQ_ne : (ctx.Qnbrs v).Nonempty := hS_ne.mono hS_sub
  let T : Finset α := insert (ctx.μ₀.val v) S
  have hmv_notS : ctx.μ₀.val v ∉ S := fun h ↦ (Finset.mem_filter.mp (hS_sub h)).2.2.2.1 rfl
  have hT_card : T.card = S.card + 1 := Finset.card_insert_of_notMem hmv_notS
  have hT_ne : T.Nonempty := ⟨ctx.μ₀.val v, Finset.mem_insert_self _ _⟩
  obtain ⟨q_max, hqm_mem, hqm_max⟩ := Finset.exists_max_image T (p.rank v) hT_ne
  let r := p.rank v q_max
  have hT_adj : ∀ q ∈ T, G.Adj v q := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact ctx.mate_adj hv
    · exact (Finset.mem_filter.mp (hS_sub hqS)).2.2.2.2.1
  have hqm_gap : ∀ u ∈ ctx.U, G.Adj v u → r + k ≤ p.rank v u := by
    apply ctx.pureGood_U_gap hv hvB hv'B hQ_ne
    rcases Finset.mem_insert.mp hqm_mem with rfl | hqS
    · exact Or.inl rfl
    · exact Or.inr ⟨hS_sub hqS, hS_adjB q_max hqS⟩
  have hr_add_le : r + k ≤ 2 * k := by
    have hd_gap := hqm_gap ctx.d ((ctx.mem_U_iff ctx.d).2 (Or.inr (Or.inr (Or.inr rfl))))
      (ctx.adj_d_of_mem_M hv).symm
    have hd_le := p.rank_le v ctx.d (ctx.adj_d_of_mem_M hv).symm
    have := ctx.hreg v; omega
  let W : Finset α := (G.neighborFinset v).filter fun y ↦ k < p.rank v y ∧ p.rank v y ≤ r + k - 1
  have hW_card : W.card = r - 1 := by
    have h : W.card = (r + k - 1) - k := card_rank_Ioc p v (a := k) (b := r + k - 1) (by rw [ctx.hreg v]; omega)
    omega
  have hW_props : ∀ y ∈ W, y ∈ ctx.M ∧ y ≠ v ∧ y ≠ ctx.μ₀.val v ∧ G.Adj v y ∧
      k < p.rank v y ∧ p.rank v y ≤ r + k - 1 := by
    intro y hyW
    rcases Finset.mem_filter.mp hyW with ⟨hnb, hgt, hle⟩
    have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp hnb
    have hyM : y ∈ ctx.M := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix ↦ ?_⟩
      have hyU : y ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
      have := hqm_gap y hyU hvy
      omega
    have hyv : y ≠ v := (G.ne_of_adj hvy).symm
    have hyw : y ≠ ctx.μ₀.val v := fun h ↦ by have := ctx.mate_rank_le hv; rw [← h] at this; omega
    exact ⟨hyM, hyv, hyw, hvy, hgt, hle⟩
  have hvnRd : k < p.rank v ctx.d := ctx.not_Rd_of_adjB_pair hv hvB hv'B
  have hv'nRd : k < p.rank (ctx.μ₀.val v) ctx.d :=
    ctx.not_Rd_of_adjB_pair (ctx.mate_mem_M hv) hv'B (by rw [ctx.μ₀.2 v]; exact hvB)
  let W1 : Finset α := W.filter fun y ↦ k < p.rank y v
  let W2_in : Finset α := W.filter fun y ↦ p.rank y v ≤ k ∧ ctx.μ₀.val y ∈ S
  let W2_out : Finset α := W.filter fun y ↦ p.rank y v ≤ k ∧ ctx.μ₀.val y ∉ S
  have hW_sub : W ⊆ W1 ∪ W2_in ∪ W2_out := by
    intro y hyW
    simp only [Finset.mem_union, W1, W2_in, W2_out, Finset.mem_filter]
    by_cases h1 : p.rank y v ≤ k
    · by_cases h2 : ctx.μ₀.val y ∈ S
      · exact Or.inl (Or.inr ⟨hyW, h1, h2⟩)
      · exact Or.inr ⟨hyW, h1, h2⟩
    · exact Or.inl (Or.inl ⟨hyW, by omega⟩)
  have hW1_le : W1.card ≤ ctx.degBot v := by
    apply Finset.card_le_card
    intro y hy1
    rcases Finset.mem_filter.mp hy1 with ⟨hyW, hryv⟩
    obtain ⟨hyM, _, hyw, hvy, hrvy, _⟩ := hW_props y hyW
    exact Finset.mem_filter.mpr ⟨hyM, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hyM).2,
      hyw.symm, hvy, hrvy, hryv⟩
  have hW2_in_le : W2_in.card ≤ (S.filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
      p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card := by
    have hsub : W2_in.image ctx.μ₀.val ⊆ S.filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
        p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy2, rfl⟩
      rcases Finset.mem_filter.mp hy2 with ⟨hyW, hryv, hmyS⟩
      obtain ⟨_, _, _, hvy, hrvy, _⟩ := hW_props y hyW
      have hmy : ctx.μ₀.val (ctx.μ₀.val y) = y := ctx.μ₀.2 y
      exact Finset.mem_filter.mpr ⟨hmyS, hmy.symm ▸ hvy, hmy.symm ▸ hryv, hmy.symm ▸ hrvy⟩
    calc W2_in.card = (W2_in.image ctx.μ₀.val).card := (Finset.card_image_of_injective _ ctx.μ₀.1.injective).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hW2_out_props : ∀ y ∈ W2_out, G.Adj v (ctx.μ₀.val y) ∧ p.rank v (ctx.μ₀.val y) ≤ r ∧
      ctx.μ₀.val y ∉ T := by
    intro y hy2
    rcases Finset.mem_filter.mp hy2 with ⟨hyW, hryv, hmy_notS⟩
    obtain ⟨hyM, hyv, hyw, hvy, hrvy, hle⟩ := hW_props y hyW
    have hres : ctx.IsQ v (ctx.μ₀.val y) ∧ p.rank v (ctx.μ₀.val y) + k ≤ p.rank v y := by
      rcases Finset.mem_insert.mp hqm_mem with hqeq | hqS
      · rcases ctx.oneWay_kill_wB hv hyM hyv hyw hvy hryv hrvy hvnRd hv'B hv'nRd (Or.inl hvB) with
          hgap | hok
        · have : r + k ≤ p.rank v y := by change p.rank v q_max + k ≤ p.rank v y; rw [hqeq]; exact hgap
          omega
        · exact hok
      · have hqx : q_max ≠ ctx.μ₀.val y := fun h ↦ hmy_notS (h ▸ hqS)
        have hqnRd : k < p.rank q_max ctx.d :=
          ((ctx.pureGood_props hv hvB hv'B).1 q_max (hS_sub hqS)).1
        rcases ctx.oneWay_kill_wB_qswap hv hvnRd hv'B hv'nRd
            (hS_sub hqS) (hS_adjB q_max hqS) hqnRd hyM hyv hyw hqx hvy hryv hrvy (Or.inl hvB) with
          hgap | hok
        · omega
        · exact hok
    refine ⟨hres.1.2.2.2.1, by omega, ?_⟩
    simp only [T, Finset.mem_insert]
    rintro (heq | hS)
    · exact hyv (ctx.μ₀.1.injective heq)
    · exact hmy_notS hS
  let T' : Finset α := T ∪ W2_out.image ctx.μ₀.val
  have hT'_disj : Disjoint T (W2_out.image ctx.μ₀.val) :=
    Finset.disjoint_right.mpr fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨y, hy2, rfl⟩
      exact (hW2_out_props y hy2).2.2
  have hT'_card : T'.card = S.card + 1 + W2_out.card := by
    rw [Finset.card_union_of_disjoint hT'_disj, hT_card,
      Finset.card_image_of_injective _ ctx.μ₀.1.injective]
  have hT'_adj : ∀ w ∈ T', G.Adj v w := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hwT | hwO
    · exact hT_adj w hwT
    · rcases Finset.mem_image.mp hwO with ⟨y, hy2, rfl⟩; exact (hW2_out_props y hy2).1
  have hT'_le_r : T'.card ≤ r := by
    have hinj : Set.InjOn (p.rank v) (T' : Set α) := fun w₁ hw₁ w₂ hw₂ heq ↦
      p.rank_inj v w₁ w₂ (hT'_adj w₁ hw₁) (hT'_adj w₂ hw₂) heq
    have hmaps : Set.MapsTo (p.rank v) (T' : Set α) (Finset.Icc 1 r : Set ℕ) := fun w hw ↦ by
      refine Finset.mem_Icc.mpr ⟨p.rank_pos v w (hT'_adj w hw), ?_⟩
      rcases Finset.mem_union.mp hw with hwT | hwO
      · exact hqm_max w hwT
      · rcases Finset.mem_image.mp hwO with ⟨y, hy2, rfl⟩; exact (hW2_out_props y hy2).2.1
    have hle := Finset.card_le_card_of_injOn (p.rank v) hmaps hinj
    rw [Nat.card_Icc] at hle; omega
  have hW_union : W.card ≤ W1.card + W2_in.card + W2_out.card :=
    (Finset.card_le_card hW_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-- **Unified `degBot` lower bound at `z ∈ Z` (`degBot_at_Z`)**: For `z ∈ Z` whose mate `μ₀(z)`
has `adjB (μ₀ z)` and `μ₀(z) ∉ R_d`, and any `S ⊆ Qnbrs z` with `∀ q ∈ S, adjB q ∧ q ∉ R_d`,
every rank slot in `(k, k + r_max)` contains a `Bot`-neighbor of `z`, a one-way arc `μ₀(w) → z`
with `w ∈ S` and `adjB (μ₀ w) ∧ μ₀(w) ∉ R_d`, a one-way arc `y → z` with `y ∈ Z ∪ R_d`, or a
one-way arc `y → z` with `adjB y ∧ y ∉ R_d ∧ μ₀(y) ∉ S` (which cancels out via `T'`). -/
private lemma degBot_at_Z (ctx : K3K1Ctx G p k) {z : α} (hz : z ∈ ctx.M)
    (hzZ : ¬ctx.adjB z) (hxB : ctx.adjB (ctx.μ₀.val z))
    (hxnRd : k < p.rank (ctx.μ₀.val z) ctx.d)
    (S : Finset α) (hS_sub : S ⊆ ctx.Qnbrs z)
    (hS_good : ∀ q ∈ S, ctx.adjB q ∧ k < p.rank q ctx.d) :
    S.card ≤ ctx.degBot z +
      (S.filter fun w ↦ ctx.adjB (ctx.μ₀.val w) ∧ k < p.rank (ctx.μ₀.val w) ctx.d ∧
        G.Adj z (ctx.μ₀.val w) ∧ p.rank (ctx.μ₀.val w) z ≤ k ∧ k < p.rank z (ctx.μ₀.val w)).card +
      (ctx.M.filter fun y ↦ y ≠ z ∧ y ≠ ctx.μ₀.val z ∧ G.Adj z y ∧
        p.rank y z ≤ k ∧ k < p.rank z y ∧ (¬ctx.adjB y ∨ p.rank y ctx.d ≤ k)).card := by
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.card_empty]; exact Nat.zero_le _
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  have hznRd : k < p.rank z ctx.d := by
    by_contra hle; push_neg at hle
    have := (ctx.Rd_mate hz hle hxB).1; omega
  let T : Finset α := insert (ctx.μ₀.val z) S
  have hmz_notS : ctx.μ₀.val z ∉ S := fun h ↦ (Finset.mem_filter.mp (hS_sub h)).2.2.2.1 rfl
  have hT_card : T.card = S.card + 1 := Finset.card_insert_of_notMem hmz_notS
  have hT_ne : T.Nonempty := ⟨ctx.μ₀.val z, Finset.mem_insert_self _ _⟩
  obtain ⟨q_max, hqm_mem, hqm_max⟩ := Finset.exists_max_image T (p.rank z) hT_ne
  let r := p.rank z q_max
  have hT_adj : ∀ q ∈ T, G.Adj z q := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact ctx.mate_adj hz
    · exact (Finset.mem_filter.mp (hS_sub hqS)).2.2.2.2.1
  have hqm_gap : r + k ≤ p.rank z ctx.d := by
    rcases Finset.mem_insert.mp hqm_mem with hqeq | hqS
    · change p.rank z q_max + k ≤ p.rank z ctx.d
      rw [hqeq]; exact ctx.mate_d_gap hz hxB hxnRd
    · have hqM := hS_sub hqS
      have hq : ctx.IsQ z q_max := (Finset.mem_filter.mp hqM).2
      have ⟨hqB, hqnRd⟩ := hS_good q_max hqS
      let z' := ctx.μ₀.val z
      let q' := ctx.μ₀.val q_max
      have hmz' : ctx.μ₀.val z' = z := ctx.μ₀.2 z
      obtain ⟨hq', _, _⟩ := ctx.Q_mate hq hxB hxnRd
      obtain ⟨hzq, hzz', hqq', hzq', hqz', hz'q'⟩ := ctx.IsQ_ne_mate hq
      obtain ⟨μ₀', hmax', _, _, hzy', _, _, hfix'⟩ := swapTwo_maxGood ctx.hmax
        (x := z') (y := z) (z := q_max) (w := q') hmz' rfl
        hzz'.symm hqz'.symm hz'q' hzq hzq' hqq'
        hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2 hq'.2.2.2.1 hq'.2.2.2.2.1 hq'.2.2.2.2.2
      let ctx' := ctx.withMatching μ₀' hmax' hfix'
      have hzM' : z ∈ ctx'.M := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hz).2 ((hfix' z).1 h)⟩
      have hz_ctx' : ctx'.μ₀.val z = q_max := hzy'
      have hgap := ctx'.mate_d_gap hzM' (hz_ctx'.symm ▸ hqB) (hz_ctx'.symm ▸ hqnRd)
      rwa [hz_ctx'] at hgap
  have hr_add_le : r + k ≤ 2 * k := by
    have hd_le := p.rank_le z ctx.d (ctx.adj_d_of_mem_M hz).symm
    have := ctx.hreg z; omega
  let W : Finset α := (G.neighborFinset z).filter fun y ↦ k < p.rank z y ∧ p.rank z y ≤ r + k - 1
  have hW_card : W.card = r - 1 := by
    have h : W.card = (r + k - 1) - k := card_rank_Ioc p z (a := k) (b := r + k - 1) (by rw [ctx.hreg z]; omega)
    omega
  have hW_props : ∀ y ∈ W, y ∈ ctx.M ∧ y ≠ z ∧ y ≠ ctx.μ₀.val z ∧ G.Adj z y ∧
      k < p.rank z y ∧ p.rank z y ≤ r + k - 1 := by
    intro y hyW
    rcases Finset.mem_filter.mp hyW with ⟨hnb, hgt, hle⟩
    have hzy : G.Adj z y := (SimpleGraph.mem_neighborFinset G z y).mp hnb
    have hyM : y ∈ ctx.M := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix ↦ ?_⟩
      have hyU : y ∈ ctx.U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
      rcases (ctx.mem_U_iff y).1 hyU with rfl | rfl | rfl | rfl
      · exact hzZ (Or.inl hzy)
      · exact hzZ (Or.inr (Or.inl hzy))
      · exact hzZ (Or.inr (Or.inr hzy))
      · omega
    have hyz : y ≠ z := (G.ne_of_adj hzy).symm
    have hyw : y ≠ ctx.μ₀.val z := fun h ↦ by have := ctx.mate_rank_le hz; rw [← h] at this; omega
    exact ⟨hyM, hyz, hyw, hzy, hgt, hle⟩
  let W1 : Finset α := W.filter fun y ↦ k < p.rank y z
  let W_bad : Finset α := W.filter fun y ↦ p.rank y z ≤ k ∧ (¬ctx.adjB y ∨ p.rank y ctx.d ≤ k)
  let W2_in : Finset α := W.filter fun y ↦ p.rank y z ≤ k ∧ ctx.adjB y ∧ k < p.rank y ctx.d ∧ ctx.μ₀.val y ∈ S
  let W2_out : Finset α := W.filter fun y ↦ p.rank y z ≤ k ∧ ctx.adjB y ∧ k < p.rank y ctx.d ∧ ctx.μ₀.val y ∉ S
  have hW_sub : W ⊆ W1 ∪ W_bad ∪ W2_in ∪ W2_out := by
    intro y hyW
    simp only [Finset.mem_union, W1, W_bad, W2_in, W2_out, Finset.mem_filter]
    by_cases h1 : p.rank y z ≤ k
    · by_cases h2 : ctx.adjB y ∧ k < p.rank y ctx.d
      · by_cases h3 : ctx.μ₀.val y ∈ S
        · exact Or.inl (Or.inr ⟨hyW, h1, h2.1, h2.2, h3⟩)
        · exact Or.inr ⟨hyW, h1, h2.1, h2.2, h3⟩
      · have hbad : ¬ctx.adjB y ∨ p.rank y ctx.d ≤ k := by
          by_cases hB : ctx.adjB y
          · right; have : ¬(k < p.rank y ctx.d) := fun h ↦ h2 ⟨hB, h⟩; omega
          · exact Or.inl hB
        exact Or.inl (Or.inl (Or.inr ⟨hyW, h1, hbad⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hyW, by omega⟩))
  have hW1_le : W1.card ≤ ctx.degBot z := by
    apply Finset.card_le_card
    intro y hy1
    rcases Finset.mem_filter.mp hy1 with ⟨hyW, hryz⟩
    obtain ⟨hyM, _, hyw, hzy, hrzy, _⟩ := hW_props y hyW
    exact Finset.mem_filter.mpr ⟨hyM, (Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hyM).2,
      hyw.symm, hzy, hrzy, hryz⟩
  have hW_bad_le : W_bad.card ≤ (ctx.M.filter fun y ↦ y ≠ z ∧ y ≠ ctx.μ₀.val z ∧ G.Adj z y ∧
      p.rank y z ≤ k ∧ k < p.rank z y ∧ (¬ctx.adjB y ∨ p.rank y ctx.d ≤ k)).card := by
    apply Finset.card_le_card
    intro y hyb
    rcases Finset.mem_filter.mp hyb with ⟨hyW, hryz, hbad⟩
    obtain ⟨hyM, hyz, hyw, hzy, hrzy, _⟩ := hW_props y hyW
    exact Finset.mem_filter.mpr ⟨hyM, hyz, hyw, hzy, hryz, hrzy, hbad⟩
  have hW2_in_le : W2_in.card ≤ (S.filter fun w ↦ ctx.adjB (ctx.μ₀.val w) ∧
      k < p.rank (ctx.μ₀.val w) ctx.d ∧ G.Adj z (ctx.μ₀.val w) ∧
      p.rank (ctx.μ₀.val w) z ≤ k ∧ k < p.rank z (ctx.μ₀.val w)).card := by
    have hsub : W2_in.image ctx.μ₀.val ⊆ S.filter fun w ↦ ctx.adjB (ctx.μ₀.val w) ∧
        k < p.rank (ctx.μ₀.val w) ctx.d ∧ G.Adj z (ctx.μ₀.val w) ∧
        p.rank (ctx.μ₀.val w) z ≤ k ∧ k < p.rank z (ctx.μ₀.val w) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy2, rfl⟩
      rcases Finset.mem_filter.mp hy2 with ⟨hyW, hryz, hyB, hynRd, hmyS⟩
      obtain ⟨_, _, _, hzy, hrzy, _⟩ := hW_props y hyW
      have hmy : ctx.μ₀.val (ctx.μ₀.val y) = y := ctx.μ₀.2 y
      exact Finset.mem_filter.mpr ⟨hmyS, hmy.symm ▸ hyB, hmy.symm ▸ hynRd,
        hmy.symm ▸ hzy, hmy.symm ▸ hryz, hmy.symm ▸ hrzy⟩
    calc W2_in.card = (W2_in.image ctx.μ₀.val).card := (Finset.card_image_of_injective _ ctx.μ₀.1.injective).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hW2_out_props : ∀ y ∈ W2_out, G.Adj z (ctx.μ₀.val y) ∧ p.rank z (ctx.μ₀.val y) ≤ r ∧
      ctx.μ₀.val y ∉ T := by
    intro y hy2
    rcases Finset.mem_filter.mp hy2 with ⟨hyW, hryz, hyB, hynRd, hmy_notS⟩
    obtain ⟨hyM, hyz, hyw, hzy, hrzy, hle⟩ := hW_props y hyW
    have hres : ctx.IsQ z (ctx.μ₀.val y) ∧ p.rank z (ctx.μ₀.val y) + k ≤ p.rank z y := by
      rcases Finset.mem_insert.mp hqm_mem with hqeq | hqS
      · rcases ctx.oneWay_kill_wB hz hyM hyz hyw hzy hryz hrzy hznRd hxB hxnRd (Or.inr ⟨hyB, hynRd⟩) with
          hgap | hok
        · have : r + k ≤ p.rank z y := by change p.rank z q_max + k ≤ p.rank z y; rw [hqeq]; exact hgap
          omega
        · exact hok
      · have hqx : q_max ≠ ctx.μ₀.val y := fun h ↦ hmy_notS (h ▸ hqS)
        have ⟨hqB, hqnRd⟩ := hS_good q_max hqS
        rcases ctx.oneWay_kill_wB_qswap hz hznRd hxB hxnRd
            (hS_sub hqS) hqB hqnRd hyM hyz hyw hqx hzy hryz hrzy (Or.inr ⟨hyB, hynRd⟩) with
          hgap | hok
        · omega
        · exact hok
    refine ⟨hres.1.2.2.2.1, by omega, ?_⟩
    simp only [T, Finset.mem_insert]
    rintro (heq | hS)
    · exact hyz (ctx.μ₀.1.injective heq)
    · exact hmy_notS hS
  let T' : Finset α := T ∪ W2_out.image ctx.μ₀.val
  have hT'_disj : Disjoint T (W2_out.image ctx.μ₀.val) :=
    Finset.disjoint_right.mpr fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨y, hy2, rfl⟩
      exact (hW2_out_props y hy2).2.2
  have hT'_card : T'.card = S.card + 1 + W2_out.card := by
    rw [Finset.card_union_of_disjoint hT'_disj, hT_card,
      Finset.card_image_of_injective _ ctx.μ₀.1.injective]
  have hT'_adj : ∀ w ∈ T', G.Adj z w := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hwT | hwO
    · exact hT_adj w hwT
    · rcases Finset.mem_image.mp hwO with ⟨y, hy2, rfl⟩; exact (hW2_out_props y hy2).1
  have hT'_le_r : T'.card ≤ r := by
    have hinj : Set.InjOn (p.rank z) (T' : Set α) := fun w₁ hw₁ w₂ hw₂ heq ↦
      p.rank_inj z w₁ w₂ (hT'_adj w₁ hw₁) (hT'_adj w₂ hw₂) heq
    have hmaps : Set.MapsTo (p.rank z) (T' : Set α) (Finset.Icc 1 r : Set ℕ) := fun w hw ↦ by
      refine Finset.mem_Icc.mpr ⟨p.rank_pos z w (hT'_adj w hw), ?_⟩
      rcases Finset.mem_union.mp hw with hwT | hwO
      · exact hqm_max w hwT
      · rcases Finset.mem_image.mp hwO with ⟨y, hy2, rfl⟩; exact (hW2_out_props y hy2).2.1
    have hle := Finset.card_le_card_of_injOn (p.rank z) hmaps hinj
    rw [Nat.card_Icc] at hle; omega
  have hW_union : W.card ≤ W1.card + W_bad.card + W2_in.card + W2_out.card :=
    (Finset.card_le_card hW_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  omega

/-- **Involution bound on internal `Q`-edges (`two_mul_sum_IP_le`)**: For any `μ₀`-invariant subset
`P ⊆ M` of Pure-Good vertices, the involution `(v, x) ↦ (μ₀ x, μ₀ v)` on `{(v, x) ∈ P × P : IsQ v x}`
shows `2 * ∑ v ∈ P, #{x ∈ Qnbrs v ∩ P : μ₀ x → v} ≤ ∑ v ∈ P, (Qnbrs v ∩ P).card`. -/
private lemma two_mul_sum_IP_le (ctx : K3K1Ctx G p k) (P : Finset α)
    (hP_sub : P ⊆ ctx.M)
    (hP_mate : ∀ v ∈ P, ctx.μ₀.val v ∈ P)
    (hP_pg : ∀ v ∈ P, ctx.adjB v ∧ ctx.adjB (ctx.μ₀.val v)) :
    2 * (∑ v ∈ P, ((ctx.Qnbrs v ∩ P).filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
        p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card) ≤
      ∑ v ∈ P, (ctx.Qnbrs v ∩ P).card := by
  let E : Finset (α × α) := (P ×ˢ P).filter fun q ↦ ctx.IsQ q.1 q.2
  let pred : α × α → Prop := fun q ↦
    G.Adj q.1 (ctx.μ₀.val q.2) ∧ p.rank (ctx.μ₀.val q.2) q.1 ≤ k ∧ k < p.rank q.1 (ctx.μ₀.val q.2)
  letI : DecidablePred pred := fun q ↦ by unfold pred; infer_instance
  let φ : α × α → α × α := fun q ↦ (ctx.μ₀.val q.2, ctx.μ₀.val q.1)
  have hφ_mem : ∀ q ∈ E, φ q ∈ E := by
    rintro ⟨v, x⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hvxP, hIsQ⟩
    rcases Finset.mem_product.mp hvxP with ⟨hvP, hxP⟩
    have hv'M : ctx.μ₀.val v ∈ ctx.M := hP_sub (hP_mate v hvP)
    have hv'nRd : k < p.rank (ctx.μ₀.val v) ctx.d :=
      ctx.not_Rd_of_adjB_pair hv'M (hP_pg v hvP).2 (by rw [ctx.μ₀.2 v]; exact (hP_pg v hvP).1)
    obtain ⟨hq', _, _⟩ := ctx.Q_mate hIsQ (hP_pg v hvP).2 hv'nRd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hP_mate x hxP, hP_mate v hvP⟩, ctx.IsQ_symm hq'⟩
  have hφ_inv : ∀ q, φ (φ q) = q := fun ⟨v, x⟩ ↦ by
    simp only [φ, ctx.μ₀.2 v, ctx.μ₀.2 x]
  have hsum_eq : (∑ q ∈ E, if pred (φ q) then 1 else 0) = ∑ q ∈ E, if pred q then 1 else 0 := by
    refine Finset.sum_bij (fun q _ ↦ φ q) hφ_mem ?_ ?_ (fun _ _ ↦ rfl)
    · intro q₁ _ q₂ _ heq; dsimp only at heq; rw [← hφ_inv q₁, ← hφ_inv q₂, heq]
    · intro q hq; exact ⟨φ q, hφ_mem q hq, hφ_inv q⟩
  have hpair_le : ∀ q ∈ E, (if pred q then 1 else 0) + (if pred (φ q) then 1 else 0) ≤ 1 := by
    rintro ⟨v, x⟩ _
    by_cases h1 : pred (v, x)
    · have h2 : ¬pred (φ (v, x)) := by
        intro h
        have ha : p.rank (ctx.μ₀.val x) v ≤ k := h1.2.1
        have hb : k < p.rank v (ctx.μ₀.val x) := h1.2.2
        have hc : p.rank (ctx.μ₀.val (ctx.μ₀.val v)) (ctx.μ₀.val x) ≤ k := h.2.1
        rw [ctx.μ₀.2 v] at hc
        omega
      simp [h1, h2]
    · by_cases h2 : pred (φ (v, x)) <;> simp [h1, h2]
  have hE_bound : 2 * (∑ q ∈ E, if pred q then 1 else 0) ≤ E.card := by
    have hS := Finset.sum_le_sum hpair_le
    rw [Finset.sum_add_distrib, hsum_eq, Finset.sum_const, smul_eq_mul, mul_one] at hS
    omega
  have hE_card : E.card = ∑ v ∈ P, (ctx.Qnbrs v ∩ P).card := by
    have h1 : E.card = ∑ q ∈ P ×ˢ P, if ctx.IsQ q.1 q.2 then 1 else 0 := Finset.card_filter _ _
    rw [h1, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.card_filter]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_inter, Qnbrs]
    exact ⟨fun ⟨hxP, hq⟩ ↦ ⟨⟨hP_sub hxP, hq⟩, hxP⟩, fun ⟨⟨_, hq⟩, hxP⟩ ↦ ⟨hxP, hq⟩⟩
  have hE_pred : (∑ q ∈ E, if pred q then 1 else 0) =
      ∑ v ∈ P, ((ctx.Qnbrs v ∩ P).filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
        p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card := by
    have h1 : (∑ q ∈ E, if pred q then 1 else 0) =
        ∑ q ∈ P ×ˢ P, if (ctx.IsQ q.1 q.2 ∧ pred q) then 1 else 0 := by
      rw [← Finset.card_filter, ← Finset.card_filter]; congr 1; ext q
      simp only [E, Finset.mem_filter]; tauto
    rw [h1, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.card_filter]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_inter, Qnbrs, pred]
    exact ⟨fun ⟨hxP, hq, hp⟩ ↦ ⟨⟨⟨hP_sub hxP, hq⟩, hxP⟩, hp⟩,
      fun ⟨⟨⟨_, hq⟩, hxP⟩, hp⟩ ↦ ⟨hxP, hq, hp⟩⟩
  rw [hE_card, hE_pred] at hE_bound
  exact hE_bound


/-- Exact partition of the `k` top-`k` neighbors of a vertex `u ∈ M` relative to a disjoint
partition `M = P₁ ∪ P₂` with `μ₀(u) ∈ P₂`:
`1 + 1_{u ∈ R_d} + |Qnbrs(u) ∩ P₁| + |owOut(u, P₁)| + |out(u, P₂ \ {μ₀ u})| = k`. -/
private lemma top_partition_card (ctx : K3K1Ctx G p k) {u : α} (hu : u ∈ ctx.M)
    (P₁ P₂ : Finset α) (hdisj : Disjoint P₁ P₂) (hun : P₁ ∪ P₂ = ctx.M) (hmuB : ctx.μ₀.val u ∈ P₂) :
    1 + (if p.rank u ctx.d ≤ k then 1 else 0) +
      (ctx.Qnbrs u ∩ P₁).card +
      (P₁.filter fun w ↦ G.Adj u w ∧ p.rank u w ≤ k ∧ k < p.rank w u).card +
      (P₂.filter fun w ↦ G.Adj u w ∧ w ≠ ctx.μ₀.val u ∧ p.rank u w ≤ k).card = k := by
  let topU := (G.neighborFinset u).filter fun w ↦ p.rank u w ≤ k
  have htop_card : topU.card = k := card_rank_le_k p u (by rw [ctx.hreg u]; have := ctx.hk; omega)
  let S1 := ctx.Qnbrs u ∩ P₁
  let S2 := P₁.filter fun w ↦ G.Adj u w ∧ p.rank u w ≤ k ∧ k < p.rank w u
  let S3 := P₂.filter fun w ↦ G.Adj u w ∧ w ≠ ctx.μ₀.val u ∧ p.rank u w ≤ k
  have hS1_eq : S1 = P₁.filter fun w ↦ G.Adj u w ∧ p.rank u w ≤ k ∧ p.rank w u ≤ k := by
    ext w; simp only [S1, Qnbrs, IsQ, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, _, _, _, hadj, h1, h2⟩, hwA⟩; exact ⟨hwA, hadj, h1, h2⟩
    · rintro ⟨hwA, hadj, h1, h2⟩
      have hwM : w ∈ ctx.M := hun ▸ Finset.mem_union_left P₂ hwA
      have hne : ctx.μ₀.val u ≠ w := fun h ↦ Finset.disjoint_left.mp hdisj hwA (h ▸ hmuB)
      exact ⟨⟨hwM, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hwM).2, hne, hadj, h1, h2⟩, hwA⟩
  have hdisj12 : Disjoint S1 S2 := by
    rw [hS1_eq]
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := by
    refine Finset.disjoint_left.mpr fun w hw12 hw3 ↦ ?_
    have hwB : w ∈ P₂ := (Finset.mem_filter.mp hw3).1
    rcases Finset.mem_union.mp hw12 with hw1 | hw2
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hw1).2 hwB
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hw2).1 hwB
  have hS123_card : ((S1 ∪ S2) ∪ S3).card = S1.card + S2.card + S3.card := by
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
  have hmu_not123 : ctx.μ₀.val u ∉ (S1 ∪ S2) ∪ S3 := by
    intro h
    rcases Finset.mem_union.mp h with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 hmuB
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h2).1 hmuB
    · exact (Finset.mem_filter.mp h3).2.2.1 rfl
  have hd_not123 : ctx.d ∉ (S1 ∪ S2) ∪ S3 := by
    intro h
    have hdM : ctx.d ∈ ctx.M := by
      rcases Finset.mem_union.mp h with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hun ▸ Finset.mem_union_left P₂ (Finset.mem_inter.mp h1).2
        · exact hun ▸ Finset.mem_union_left P₂ (Finset.mem_filter.mp h2).1
      · exact hun ▸ Finset.mem_union_right P₁ (Finset.mem_filter.mp h3).1
    exact (Finset.mem_filter.mp hdM).2 ctx.fix_d
  have hd_ne_mu : ctx.d ≠ ctx.μ₀.val u := (ctx.ne_U_of_mem_M (ctx.mate_mem_M hu)).2.2.2.symm
  have hmem123 : ∀ w, w ∈ (S1 ∪ S2) ∪ S3 ↔ w ∈ ctx.M ∧ G.Adj u w ∧ w ≠ ctx.μ₀.val u ∧ p.rank u w ≤ k := by
    intro w
    simp only [Finset.mem_union, hS1_eq, S2, S3, Finset.mem_filter]
    constructor
    · rintro ((⟨hwA, hadj, h1, _⟩ | ⟨hwA, hadj, h1, _⟩) | ⟨hwB, hadj, hne, h1⟩)
      · exact ⟨hun ▸ Finset.mem_union_left P₂ hwA, hadj,
          fun h ↦ Finset.disjoint_left.mp hdisj hwA (h.symm ▸ hmuB), h1⟩
      · exact ⟨hun ▸ Finset.mem_union_left P₂ hwA, hadj,
          fun h ↦ Finset.disjoint_left.mp hdisj hwA (h.symm ▸ hmuB), h1⟩
      · exact ⟨hun ▸ Finset.mem_union_right P₁ hwB, hadj, hne, h1⟩
    · rintro ⟨hwM, hadj, hne, h1⟩
      rw [← hun, Finset.mem_union] at hwM
      rcases hwM with hwA | hwB
      · by_cases h2 : p.rank w u ≤ k
        · exact Or.inl (Or.inl ⟨hwA, hadj, h1, h2⟩)
        · exact Or.inl (Or.inr ⟨hwA, hadj, h1, by omega⟩)
      · exact Or.inr ⟨hwB, hadj, hne, h1⟩
  by_cases hrd : p.rank u ctx.d ≤ k
  · have heq : topU = insert (ctx.μ₀.val u) (insert ctx.d ((S1 ∪ S2) ∪ S3)) := by
      ext w
      simp only [topU, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, hmem123]
      constructor
      · rintro ⟨hadj, hrk⟩
        by_cases h1 : w = ctx.μ₀.val u; · exact Or.inl h1
        by_cases h2 : w = ctx.d; · exact Or.inr (Or.inl h2)
        right; right
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix ↦ ?_⟩, hadj, h1, hrk⟩
        rcases (ctx.mem_U_iff w).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩) with rfl | rfl | rfl | rfl
        · have := ctx.no_top_B hu (by simp [B]) hadj; omega
        · have := ctx.no_top_B hu (by simp [B]) hadj; omega
        · have := ctx.no_top_B hu (by simp [B]) hadj; omega
        · exact h2 rfl
      · rintro (rfl | rfl | ⟨_, hadj, _, hrk⟩)
        · exact ⟨ctx.mate_adj hu, ctx.mate_rank_le hu⟩
        · exact ⟨(ctx.adj_d_of_mem_M hu).symm, hrd⟩
        · exact ⟨hadj, hrk⟩
    have hnot_ins : ctx.μ₀.val u ∉ insert ctx.d ((S1 ∪ S2) ∪ S3) :=
      fun h ↦ (Finset.mem_insert.mp h).elim hd_ne_mu.symm hmu_not123
    have hcard : topU.card = 2 + ((S1 ∪ S2) ∪ S3).card := by
      rw [heq, Finset.card_insert_of_notMem hnot_ins, Finset.card_insert_of_notMem hd_not123]; omega
    rw [if_pos hrd]
    change 1 + 1 + S1.card + S2.card + S3.card = k
    omega
  · have heq : topU = insert (ctx.μ₀.val u) ((S1 ∪ S2) ∪ S3) := by
      ext w
      simp only [topU, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, hmem123]
      constructor
      · rintro ⟨hadj, hrk⟩
        by_cases h1 : w = ctx.μ₀.val u; · exact Or.inl h1
        right
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix ↦ ?_⟩, hadj, h1, hrk⟩
        rcases (ctx.mem_U_iff w).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩) with rfl | rfl | rfl | rfl
        · have := ctx.no_top_B hu (by simp [B]) hadj; omega
        · have := ctx.no_top_B hu (by simp [B]) hadj; omega
        · have := ctx.no_top_B hu (by simp [B]) hadj; omega
        · exact hrd hrk
      · rintro (rfl | ⟨_, hadj, _, hrk⟩)
        · exact ⟨ctx.mate_adj hu, ctx.mate_rank_le hu⟩
        · exact ⟨hadj, hrk⟩
    have hcard : topU.card = 1 + ((S1 ∪ S2) ∪ S3).card := by
      rw [heq, Finset.card_insert_of_notMem hmu_not123]; omega
    rw [if_neg hrd]
    change 1 + 0 + S1.card + S2.card + S3.card = k
    omega


/-! ### Part 4: Elimination of `K_3 ⊔ K_1` for `2 ≤ k ≤ 6` -/

/-- Case `|Z| = 0`: every vertex of `M` is in a Pure-Good mate pair and `R_d = ∅`. -/
private lemma elim_Z0 (ctx : K3K1Ctx G p k) (hk7 : k ≤ 7) (hZ : ctx.Z.card = 0) : False := by
  have hallB : ∀ v ∈ ctx.M, ctx.adjB v := by
    intro v hv
    by_contra hna
    have hmem : v ∈ ctx.Z := Finset.mem_filter.mpr ⟨hv, hna⟩
    have hpos : 0 < ctx.Z.card := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  have hRd0 : ctx.Rd.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvM, hrvd⟩
    have := ctx.not_Rd_of_adjB_pair hvM (hallB v hvM) (hallB _ (ctx.mate_mem_M hvM))
    omega
  have hdeg_disj : ∀ v ∈ ctx.M, ctx.degQ v = 0 ∨ ctx.degQ v + ctx.eU v ≤ k := by
    intro v hv
    exact (ctx.pureGood_props hv (hallB v hv) (hallB _ (ctx.mate_mem_M hv))).2.2.2
      fun q hq ↦ hallB q (Finset.mem_filter.mp hq).1
  have hdc := ctx.double_count
  have hdc_bot := ctx.double_count_bot
  rw [hRd0] at hdc hdc_bot
  have hsum_eU := ctx.sum_eB_and_Z.2.1
  have hsum_def := ctx.sum_eB_and_Z.2.2.1
  have hk2 := ctx.hk
  have heU_ge2 : ∀ v ∈ ctx.M, 2 ≤ ctx.eU v := fun v hv ↦ by
    rw [ctx.eU_eq_eB_add_one hv]
    have := (ctx.eB_pos_iff_adjB v).2 (hallB v hv)
    omega
  have heU_le4 : ∀ v ∈ ctx.M, ctx.eU v ≤ 4 := fun v hv ↦ by
    rw [ctx.eU_eq_eB_add_one hv]; have := ctx.eB_le_three v; omega
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 7)) with
    rfl | rfl | rfl | rfl | ⟨hk_ge6, hk_le7⟩
  · have h0 : ∀ v ∈ ctx.M, ctx.degQ v = 0 := fun v hv ↦ by
      rcases hdeg_disj v hv with h | h
      · exact h
      · have := heU_ge2 v hv; omega
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero] at hdc; omega
  · have hle : ∀ v ∈ ctx.M, ctx.degQ v ≤ 4 - ctx.eU v := fun v hv ↦ by
      rcases hdeg_disj v hv with h | h <;> have := heU_ge2 v hv <;> have := heU_le4 v hv <;> omega
    have hsum := Finset.sum_le_sum hle
    rw [hsum_def] at hsum; omega
  · have hle : ∀ v ∈ ctx.M, ctx.degQ v + ctx.eU v ≤ 4 := fun v hv ↦ by
      rcases hdeg_disj v hv with h | h <;> have := heU_le4 v hv <;> omega
    have hsum := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib, Finset.sum_const, ctx.card_M, smul_eq_mul, hsum_eU] at hsum
    omega
  · have hle : ∀ v ∈ ctx.M, ctx.degQ v + ctx.eU v ≤ 5 := fun v hv ↦ by
      rcases hdeg_disj v hv with h | h <;> have := heU_le4 v hv <;> omega
    have hsum := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib, Finset.sum_const, ctx.card_M, smul_eq_mul, hsum_eU] at hsum
    omega
  · -- `k ∈ {6, 7}`: `degBot_of_Sgood` + `two_mul_sum_IP_le` on `P = M` gives `60 ≤ 30` (`k = 6`)
    -- and `72 ≤ 48` (`k = 7`).
    have hle : ∀ v ∈ ctx.M, ctx.degQ v + ctx.eU v ≤ k := fun v hv ↦ by
      rcases hdeg_disj v hv with h | h <;> have := heU_le4 v hv <;> omega
    have hsum_degQ : (∑ v ∈ ctx.M, ctx.degQ v) ≤ if k = 6 then 30 else 48 := by
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_add_distrib, Finset.sum_const, ctx.card_M, smul_eq_mul, hsum_eU] at hsum
      have hmul : 2 * k * k = if k = 6 then 72 else 98 := by
        rcases (by omega : k = 6 ∨ k = 7) with rfl | rfl <;> rfl
      split_ifs at hmul ⊢ <;> omega
    have hbot_le : ∀ v ∈ ctx.M, ctx.degQ v ≤ ctx.degBot v +
        ((ctx.Qnbrs v ∩ ctx.M).filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
          p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card := by
      intro v hv
      have h := ctx.degBot_of_Sgood hv (hallB v hv) (hallB _ (ctx.mate_mem_M hv))
        (ctx.Qnbrs v) (Finset.Subset.refl _) (fun q hq ↦ hallB q (Finset.mem_filter.mp hq).1)
      have h2_eq : ((ctx.Qnbrs v).filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
          p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card =
          ((ctx.Qnbrs v ∩ ctx.M).filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
          p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card := by
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨hxQ, hrest⟩; exact ⟨⟨hxQ, (Finset.mem_filter.mp hxQ).1⟩, hrest⟩
        · rintro ⟨⟨hxQ, _⟩, hrest⟩; exact ⟨hxQ, hrest⟩
      rw [h2_eq] at h; exact h
    have hsum_bot := Finset.sum_le_sum hbot_le
    rw [Finset.sum_add_distrib] at hsum_bot
    have hinv := ctx.two_mul_sum_IP_le ctx.M (Finset.Subset.refl _)
      (fun v hv ↦ ctx.mate_mem_M hv) (fun v hv ↦ ⟨hallB v hv, hallB _ (ctx.mate_mem_M hv)⟩)
    have hQM : (∑ v ∈ ctx.M, (ctx.Qnbrs v ∩ ctx.M).card) = ∑ v ∈ ctx.M, ctx.degQ v :=
      Finset.sum_congr rfl fun v _ ↦ by
        unfold degQ Qnbrs; rw [Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    rw [hQM] at hinv
    split_ifs at hsum_degQ <;> omega

/-- Case `|Z| = 1`: `Z = {z₀}`, mate `x₀ = μ₀(z₀) ∉ Z`, `M' = M \ {z₀, x₀}` is all Pure-Good. -/
private lemma elim_Z1 (ctx : K3K1Ctx G p k) (hk7 : k ≤ 7) (hZ : ctx.Z.card = 1) : False := by
  obtain ⟨z₀, hZeq⟩ := Finset.card_eq_one.mp hZ
  have hz₀Z : z₀ ∈ ctx.Z := hZeq ▸ Finset.mem_singleton_self z₀
  have hz₀M : z₀ ∈ ctx.M := (Finset.mem_filter.mp hz₀Z).1
  have hz₀nB : ¬ctx.adjB z₀ := (Finset.mem_filter.mp hz₀Z).2
  have hz₀_eU : ctx.eU z₀ = 1 := by
    rw [ctx.eU_eq_eB_add_one hz₀M]
    have : ctx.eB z₀ = 0 := by
      by_contra hpos; exact hz₀nB ((ctx.eB_pos_iff_adjB z₀).1 (Nat.pos_of_ne_zero hpos))
    omega
  have hallB_ne : ∀ v ∈ ctx.M, v ≠ z₀ → ctx.adjB v := by
    intro v hv hne
    by_contra hna
    have hmem : v ∈ ctx.Z := Finset.mem_filter.mpr ⟨hv, hna⟩
    rw [hZeq, Finset.mem_singleton] at hmem
    exact hne hmem
  let x₀ := ctx.μ₀.val z₀
  have hx₀M : x₀ ∈ ctx.M := ctx.mate_mem_M hz₀M
  have hmx₀ : ctx.μ₀.val x₀ = z₀ := ctx.μ₀.2 z₀
  have hzx : z₀ ≠ x₀ := (Finset.mem_filter.mp hz₀M).2.symm
  have hx₀B : ctx.adjB x₀ := hallB_ne x₀ hx₀M hzx.symm
  let M' : Finset α := (ctx.M.erase z₀).erase x₀
  have hM'_mem : ∀ v, v ∈ M' ↔ v ∈ ctx.M ∧ v ≠ z₀ ∧ v ≠ x₀ := by
    intro v; simp only [M', Finset.mem_erase]; tauto
  have hM'_sub : M' ⊆ ctx.M := fun v hv ↦ ((hM'_mem v).1 hv).1
  have hM'_mate : ∀ v ∈ M', ctx.μ₀.val v ∈ M' := by
    intro v hv
    rcases (hM'_mem v).1 hv with ⟨hvM, hvz, hvx⟩
    refine (hM'_mem _).2 ⟨ctx.mate_mem_M hvM, ?_, ?_⟩
    · intro h; exact hvx (by have := ctx.μ₀.2 v; rw [h] at this; exact this.symm)
    · intro h; exact hvz (by have := ctx.μ₀.2 v; rw [h, hmx₀] at this; exact this.symm)
  have hM'_card : M'.card = 2 * k - 2 := by
    have hx₀_in : x₀ ∈ ctx.M.erase z₀ := Finset.mem_erase.mpr ⟨hzx.symm, hx₀M⟩
    rw [Finset.card_erase_of_mem hx₀_in, Finset.card_erase_of_mem hz₀M, ctx.card_M]
    omega
  have hM'_pg : ∀ v ∈ M', ctx.adjB v ∧ ctx.adjB (ctx.μ₀.val v) := fun v hv ↦
    ⟨hallB_ne v ((hM'_mem v).1 hv).1 ((hM'_mem v).1 hv).2.1,
     hallB_ne _ ((hM'_mem _).1 (hM'_mate v hv)).1 ((hM'_mem _).1 (hM'_mate v hv)).2.1⟩
  have hdisj_M' : Disjoint M' ({z₀, x₀} : Finset α) :=
    Finset.disjoint_left.mpr fun v hv h2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact ((hM'_mem v).1 hv).2.1 h2
      · exact ((hM'_mem v).1 hv).2.2 h2
  have hun_M' : M' ∪ ({z₀, x₀} : Finset α) = ctx.M := by
    ext v; simp only [Finset.mem_union, hM'_mem, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, _, _⟩ | rfl | rfl) <;> assumption
    · intro hvM; by_cases h1 : v = z₀; · exact Or.inr (Or.inl h1)
      by_cases h2 : v = x₀; · exact Or.inr (Or.inr h2)
      exact Or.inl ⟨hvM, h1, h2⟩
  have hRd_sub : ctx.Rd ⊆ {z₀, x₀} := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvM, hrvd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot; push_neg at hnot
    have hvM' : v ∈ M' := (hM'_mem v).2 ⟨hvM, hnot.1, hnot.2⟩
    have := ctx.not_Rd_of_adjB_pair hvM (hM'_pg v hvM').1 (hM'_pg v hvM').2
    omega
  have hRd_le2 : ctx.Rd.card ≤ 2 :=
    (Finset.card_le_card hRd_sub).trans (by rw [Finset.card_pair hzx])
  have hsplit_sum : ∀ f : α → ℕ, (∑ v ∈ ctx.M, f v) = f z₀ + f x₀ + ∑ v ∈ M', f v := by
    intro f
    have hx₀_in : x₀ ∈ ctx.M.erase z₀ := Finset.mem_erase.mpr ⟨hzx.symm, hx₀M⟩
    have h1 := Finset.add_sum_erase ctx.M f hz₀M
    have h2 := Finset.add_sum_erase (ctx.M.erase z₀) f hx₀_in
    change f x₀ + ∑ v ∈ M', f v = ∑ v ∈ ctx.M.erase z₀, f v at h2
    omega
  have hsum_eU := ctx.sum_eB_and_Z.2.1
  have hsum_def := ctx.sum_eB_and_Z.2.2.1
  have hdc := ctx.double_count
  have hdc_bot := ctx.double_count_bot
  have hk2 := ctx.hk
  have heU_ge2 : ∀ v ∈ ctx.M, v ≠ z₀ → 2 ≤ ctx.eU v := fun v hv hne ↦ by
    rw [ctx.eU_eq_eB_add_one hv]
    have := (ctx.eB_pos_iff_adjB v).2 (hallB_ne v hv hne); omega
  have heU_le4 : ∀ v ∈ ctx.M, ctx.eU v ≤ 4 := fun v hv ↦ by
    rw [ctx.eU_eq_eB_add_one hv]; have := ctx.eB_le_three v; omega
  have hM'_eU_sum : ctx.eU x₀ + (∑ v ∈ M', ctx.eU v) = 8 * k - 7 := by
    have := hsplit_sum ctx.eU; rw [hsum_eU, hz₀_eU] at this; omega
  have hM'_def_sum : (4 - ctx.eU x₀) + (∑ v ∈ M', (4 - ctx.eU v)) = 3 := by
    have := hsplit_sum (fun v ↦ 4 - ctx.eU v); rw [hsum_def, hz₀_eU] at this; omega
  by_cases hRd_ne : ctx.Rd.Nonempty
  · -- Subcase 2a: `R_d ≠ ∅` ⇒ `x₀ ∈ R_d` ⇒ `degQ z₀ = degQ x₀ = 0`.
    have hx₀Rd : p.rank x₀ ctx.d ≤ k := by
      obtain ⟨r, hr⟩ := hRd_ne
      have hrS := hRd_sub hr
      have hrrd : p.rank r ctx.d ≤ k := (Finset.mem_filter.mp hr).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
      rcases hrS with rfl | rfl
      · exact (ctx.Rd_mate hz₀M hrrd hx₀B).1
      · exact hrrd
    have hdegQ_z₀ : ctx.degQ z₀ = 0 := by
      rw [degQ, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hqM
      have hq : ctx.IsQ z₀ q := (Finset.mem_filter.mp hqM).2
      have hqM_mem : q ∈ ctx.M := (Finset.mem_filter.mp hqM).1
      have ⟨hzq, _, _, _, hqx, _⟩ := ctx.IsQ_ne_mate hq
      have hqM' : q ∈ M' := (hM'_mem q).2 ⟨hqM_mem, hzq.symm, hqx⟩
      have hq'M' : ctx.μ₀.val q ∈ M' := hM'_mate q hqM'
      have hq'B : ctx.adjB (ctx.μ₀.val q) := (hM'_pg _ hq'M').1
      have hq'nRd : k < p.rank (ctx.μ₀.val q) ctx.d :=
        ctx.not_Rd_of_adjB_pair ((hM'_mem _).1 hq'M').1 hq'B (hM'_pg _ hq'M').2
      have hq_from_mx₀ : ctx.IsQ (ctx.μ₀.val x₀) q := hmx₀.symm ▸ hq
      have hkill := (ctx.Rd_Q_killer hx₀M hx₀Rd hq_from_mx₀ hq'B).1
      omega
    have hdegQ_x₀ : ctx.degQ x₀ = 0 := by
      rw [degQ, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hqM
      have hq : ctx.IsQ x₀ q := (Finset.mem_filter.mp hqM).2
      have hqM_mem : q ∈ ctx.M := (Finset.mem_filter.mp hqM).1
      have ⟨hxq, _, _, _, hqz, _⟩ := ctx.IsQ_ne_mate hq
      rw [hmx₀] at hqz
      have hqM' : q ∈ M' := (hM'_mem q).2 ⟨hqM_mem, hqz, hxq.symm⟩
      have hqx₀ : x₀ ∈ ctx.Qnbrs q := Finset.mem_filter.mpr ⟨hx₀M, ctx.IsQ_symm hq⟩
      have := ((ctx.pureGood_props hqM_mem (hM'_pg q hqM').1 (hM'_pg q hqM').2).1 x₀ hqx₀).1
      omega
    have hM'_noZ : ∀ v ∈ M', ctx.degQ v = 0 ∨ ctx.degQ v + ctx.eU v ≤ k := by
      intro v hv
      refine (ctx.pureGood_props ((hM'_mem v).1 hv).1 (hM'_pg v hv).1 (hM'_pg v hv).2).2.2.2 ?_
      intro q hq
      refine hallB_ne q (Finset.mem_filter.mp hq).1 fun hqz ↦ ?_
      have hvQ : v ∈ ctx.Qnbrs z₀ :=
        Finset.mem_filter.mpr ⟨((hM'_mem v).1 hv).1, ctx.IsQ_symm (hqz ▸ (Finset.mem_filter.mp hq).2)⟩
      have hpos : 0 < ctx.degQ z₀ := Finset.card_pos.mpr ⟨v, hvQ⟩
      omega
    have hsumQ : (∑ v ∈ ctx.M, ctx.degQ v) = ∑ v ∈ M', ctx.degQ v := by
      have := hsplit_sum ctx.degQ; rw [hdegQ_z₀, hdegQ_x₀] at this; omega
    rw [hsumQ] at hdc hdc_bot
    have hx₀_le4 := heU_le4 x₀ hx₀M
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 7)) with
      hk | hk | hk | hk | ⟨hk_ge6, hk_le7⟩
    · have h0 : ∀ v ∈ M', ctx.degQ v = 0 := fun v hv ↦ by
        rcases hM'_noZ v hv with h | h
        · exact h
        · have := heU_ge2 v ((hM'_mem v).1 hv).1 ((hM'_mem v).1 hv).2.1; omega
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero] at hdc; omega
    · have hle : ∀ v ∈ M', ctx.degQ v ≤ 4 - ctx.eU v := fun v hv ↦ by
        rcases hM'_noZ v hv with h | h <;>
        have := heU_ge2 v ((hM'_mem v).1 hv).1 ((hM'_mem v).1 hv).2.1 <;>
        have := heU_le4 v ((hM'_mem v).1 hv).1 <;> omega
      have hsum := Finset.sum_le_sum hle; omega
    · have hle : ∀ v ∈ M', ctx.degQ v + ctx.eU v ≤ 4 := fun v hv ↦ by
        rcases hM'_noZ v hv with h | h <;> have := heU_le4 v ((hM'_mem v).1 hv).1 <;> omega
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_add_distrib, Finset.sum_const, hM'_card, smul_eq_mul] at hsum
      omega
    · have hle : ∀ v ∈ M', ctx.degQ v + ctx.eU v ≤ 5 := fun v hv ↦ by
        rcases hM'_noZ v hv with h | h <;> have := heU_le4 v ((hM'_mem v).1 hv).1 <;> omega
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_add_distrib, Finset.sum_const, hM'_card, smul_eq_mul] at hsum
      omega
    · -- `k ∈ {6, 7}`: `degBot_of_Sgood` + `two_mul_sum_IP_le` on `P = M'` gives `52 ≤ 23` (`k = 6`)
      -- and `64 ≤ 39` (`k = 7`).
      have hle : ∀ v ∈ M', ctx.degQ v + ctx.eU v ≤ k := fun v hv ↦ by
        rcases hM'_noZ v hv with h | h <;> have := heU_le4 v ((hM'_mem v).1 hv).1 <;> omega
      have hsum_degQ : (∑ v ∈ M', ctx.degQ v) ≤ if k = 6 then 23 else 39 := by
        have hsum := Finset.sum_le_sum hle
        rw [Finset.sum_add_distrib, Finset.sum_const, hM'_card, smul_eq_mul] at hsum
        have hmul : (2 * k - 2) * k = if k = 6 then 60 else 84 := by
          rcases (by omega : k = 6 ∨ k = 7) with rfl | rfl <;> rfl
        split_ifs at hmul ⊢ <;> omega
      have hQ_sub_M' : ∀ v ∈ M', ctx.Qnbrs v ⊆ M' := by
        intro v hv q hq
        have hqM := (Finset.mem_filter.mp hq).1
        refine (hM'_mem q).2 ⟨hqM, ?_, ?_⟩
        · intro hqz; rw [hqz] at hq
          have hpos : 0 < ctx.degQ z₀ := Finset.card_pos.mpr
            ⟨v, Finset.mem_filter.mpr ⟨((hM'_mem v).1 hv).1, ctx.IsQ_symm (Finset.mem_filter.mp hq).2⟩⟩
          omega
        · intro hqx; rw [hqx] at hq
          have hpos : 0 < ctx.degQ x₀ := Finset.card_pos.mpr
            ⟨v, Finset.mem_filter.mpr ⟨((hM'_mem v).1 hv).1, ctx.IsQ_symm (Finset.mem_filter.mp hq).2⟩⟩
          omega
      have hbot_v : ∀ v ∈ M', ctx.degQ v ≤ ctx.degBot v +
          ((ctx.Qnbrs v ∩ M').filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card := by
        intro v hv
        have h := ctx.degBot_of_Sgood ((hM'_mem v).1 hv).1 (hM'_pg v hv).1 (hM'_pg v hv).2
          (ctx.Qnbrs v) (Finset.Subset.refl _) (fun q hq ↦ (hM'_pg q (hQ_sub_M' v hv hq)).1)
        have h2_le : ((ctx.Qnbrs v).filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card ≤
            ((ctx.Qnbrs v ∩ M').filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card := by
          apply Finset.card_le_card; intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxQ, hrest⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxQ, hQ_sub_M' v hv hxQ⟩, hrest⟩
        change (ctx.Qnbrs v).card ≤ _
        omega
      have hsum_bot := Finset.sum_le_sum hbot_v
      rw [Finset.sum_add_distrib] at hsum_bot
      have hinv := ctx.two_mul_sum_IP_le M' hM'_sub hM'_mate hM'_pg
      have hQM' : (∑ v ∈ M', (ctx.Qnbrs v ∩ M').card) = ∑ v ∈ M', ctx.degQ v :=
        Finset.sum_congr rfl fun v hv ↦ by
          rw [Finset.inter_eq_left.mpr (hQ_sub_M' v hv)]; rfl
      rw [hQM'] at hinv
      have hbot_split := hsplit_sum ctx.degBot
      split_ifs at hsum_degQ <;> omega
  · -- Subcase 2b: `R_d = ∅` ⇒ `x₀ ∈ Good`, `degQ x₀ = degQ z₀ = t`, `t + eU x₀ ≤ k + 1`.
    have hRd0 : ctx.Rd.card = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hRd_ne, Finset.card_empty]
    rw [hRd0] at hdc hdc_bot
    have hx₀nRd : k < p.rank x₀ ctx.d := by
      by_contra hle; push_neg at hle
      exact hRd_ne ⟨x₀, Finset.mem_filter.mpr ⟨hx₀M, hle⟩⟩
    have hz₀nRd : k < p.rank z₀ ctx.d := by
      by_contra hle; push_neg at hle
      exact hRd_ne ⟨z₀, Finset.mem_filter.mpr ⟨hz₀M, hle⟩⟩
    obtain ⟨hz_to_x, ht_bound⟩ := ctx.Z_mateGood_degQ_bound hz₀M hx₀B hx₀nRd
    have hx_to_z : ∀ q ∈ ctx.Qnbrs x₀, ctx.μ₀.val q ∈ ctx.Qnbrs z₀ := by
      intro q hqM
      have hq : ctx.IsQ x₀ q := (Finset.mem_filter.mp hqM).2
      have hqM_mem : q ∈ ctx.M := (Finset.mem_filter.mp hqM).1
      have ⟨hxq, _, _, _, hqz, _⟩ := ctx.IsQ_ne_mate hq
      rw [hmx₀] at hqz
      have hqM' : q ∈ M' := (hM'_mem q).2 ⟨hqM_mem, hqz, hxq.symm⟩
      have hq'M' : ctx.μ₀.val q ∈ M' := hM'_mate q hqM'
      have hq'nRd : k < p.rank (ctx.μ₀.val q) ctx.d :=
        ctx.not_Rd_of_adjB_pair ((hM'_mem _).1 hq'M').1 (hM'_pg _ hq'M').1 (hM'_pg _ hq'M').2
      obtain ⟨hq', _, _⟩ := ctx.Q_mate (ctx.IsQ_symm hq) (hM'_pg _ hq'M').1 hq'nRd
      rw [hmx₀] at hq'
      exact Finset.mem_filter.mpr ⟨ctx.mate_mem_M hqM_mem, ctx.IsQ_symm hq'⟩
    have hdeg_eq : ctx.degQ x₀ = ctx.degQ z₀ := by
      apply le_antisymm
      · have hsub : (ctx.Qnbrs x₀).image ctx.μ₀.val ⊆ ctx.Qnbrs z₀ := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨q, hq, rfl⟩; exact hx_to_z q hq
        calc ctx.degQ x₀ = ((ctx.Qnbrs x₀).image ctx.μ₀.val).card :=
              (Finset.card_image_of_injective _ ctx.μ₀.1.injective).symm
          _ ≤ ctx.degQ z₀ := Finset.card_le_card hsub
      · have hsub : (ctx.Qnbrs z₀).image ctx.μ₀.val ⊆ ctx.Qnbrs x₀ := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨q, hq, rfl⟩; exact hz_to_x q hq
        calc ctx.degQ z₀ = ((ctx.Qnbrs z₀).image ctx.μ₀.val).card :=
              (Finset.card_image_of_injective _ ctx.μ₀.1.injective).symm
          _ ≤ ctx.degQ x₀ := Finset.card_le_card hsub
    have ht_le : ctx.degQ z₀ + ctx.eU x₀ ≤ k + 1 := by
      rcases ht_bound with h | h
      · have h1 := ctx.eU_le_twoK_sub_one hx₀M
        have h2 := heU_le4 x₀ hx₀M
        omega
      · exact h
    have hQz₀_sub : ctx.Qnbrs z₀ ⊆ M' := by
      intro q hqM
      have hq : ctx.IsQ z₀ q := (Finset.mem_filter.mp hqM).2
      have ⟨hzq, _, _, _, hqx, _⟩ := ctx.IsQ_ne_mate hq
      exact (hM'_mem q).2 ⟨(Finset.mem_filter.mp hqM).1, hzq.symm, hqx⟩
    have hQx₀_sub : ctx.Qnbrs x₀ ⊆ M' := by
      intro q hqM
      have hq : ctx.IsQ x₀ q := (Finset.mem_filter.mp hqM).2
      have ⟨hxq, _, _, _, hqz, _⟩ := ctx.IsQ_ne_mate hq
      rw [hmx₀] at hqz
      exact (hM'_mem q).2 ⟨(Finset.mem_filter.mp hqM).1, hqz, hxq.symm⟩
    have hM'_bound : ∀ v ∈ M',
        (v ∈ ctx.Qnbrs z₀ → ctx.degQ v = 0 ∨ ctx.degQ v + ctx.eU v ≤ k + 1) ∧
        (v ∉ ctx.Qnbrs z₀ → ctx.degQ v = 0 ∨ ctx.degQ v + ctx.eU v ≤ k) := by
      intro v hv
      have hpg := ctx.pureGood_props ((hM'_mem v).1 hv).1 (hM'_pg v hv).1 (hM'_pg v hv).2
      refine ⟨fun _ ↦ hpg.2.2.1, fun hvnot ↦ hpg.2.2.2 fun q hq ↦ hallB_ne q (Finset.mem_filter.mp hq).1 ?_⟩
      rintro rfl
      exact hvnot (Finset.mem_filter.mpr ⟨((hM'_mem v).1 hv).1, ctx.IsQ_symm (Finset.mem_filter.mp hq).2⟩)
    have hsumQ := hsplit_sum ctx.degQ
    rw [hdeg_eq] at hsumQ
    have hx₀_ge2 := heU_ge2 x₀ hx₀M hzx.symm
    have hx₀_le4 := heU_le4 x₀ hx₀M
    have hcard_ind : (∑ v ∈ M', if v ∈ ctx.Qnbrs z₀ then 1 else 0) = ctx.degQ z₀ := by
      rw [← Finset.card_filter]; unfold degQ; congr 1; ext v
      simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQz₀_sub h, h⟩⟩
    have hcard_ind_x : (∑ v ∈ M', if v ∈ ctx.Qnbrs x₀ then 1 else 0) = ctx.degQ z₀ := by
      rw [← hdeg_eq, ← Finset.card_filter]; unfold degQ; congr 1; ext v
      simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQx₀_sub h, h⟩⟩
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 7)) with
      hk | hk | hk | hk | ⟨hk_ge6, hk_le7⟩
    · have hle : ∀ v ∈ M', ctx.degQ v ≤ if v ∈ ctx.Qnbrs z₀ then 1 else 0 := by
        intro v hv
        have hv2 := heU_ge2 v ((hM'_mem v).1 hv).1 ((hM'_mem v).1 hv).2.1
        by_cases hmem : v ∈ ctx.Qnbrs z₀
        · rw [if_pos hmem]; rcases (hM'_bound v hv).1 hmem with h | h <;> omega
        · rw [if_neg hmem]; rcases (hM'_bound v hv).2 hmem with h | h <;> omega
      have hsum := Finset.sum_le_sum hle; rw [hcard_ind] at hsum; omega
    · have hle : ∀ v ∈ M', ctx.degQ v ≤ 4 - ctx.eU v := by
        intro v hv
        have hv4 := heU_le4 v ((hM'_mem v).1 hv).1
        by_cases hmem : v ∈ ctx.Qnbrs z₀
        · rcases (hM'_bound v hv).1 hmem with h | h <;> omega
        · rcases (hM'_bound v hv).2 hmem with h | h <;> omega
      have hsum := Finset.sum_le_sum hle; omega
    · have hle : ∀ v ∈ M', ctx.degQ v + ctx.eU v ≤ 4 + if v ∈ ctx.Qnbrs z₀ then 1 else 0 := by
        intro v hv
        have hv4 := heU_le4 v ((hM'_mem v).1 hv).1
        by_cases hmem : v ∈ ctx.Qnbrs z₀
        · rw [if_pos hmem]; rcases (hM'_bound v hv).1 hmem with h | h <;> omega
        · rw [if_neg hmem]; rcases (hM'_bound v hv).2 hmem with h | h <;> omega
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hM'_card,
        smul_eq_mul, hcard_ind] at hsum
      omega
    · have hle : ∀ v ∈ M', ctx.degQ v + ctx.eU v ≤ 5 + if v ∈ ctx.Qnbrs z₀ then 1 else 0 := by
        intro v hv
        have hv4 := heU_le4 v ((hM'_mem v).1 hv).1
        by_cases hmem : v ∈ ctx.Qnbrs z₀
        · rw [if_pos hmem]; rcases (hM'_bound v hv).1 hmem with h | h <;> omega
        · rw [if_neg hmem]; rcases (hM'_bound v hv).2 hmem with h | h <;> omega
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hM'_card,
        smul_eq_mul, hcard_ind] at hsum
      omega
    · -- `k ∈ {6, 7}`: `degBot_of_Sgood` + `two_mul_sum_IP_le` on `M'` gives `60 ≤ 46` (`k = 6`)
      -- and `72 ≤ 67` (`k = 7`).
      have hle : ∀ v ∈ M', ctx.degQ v + ctx.eU v ≤ k + if v ∈ ctx.Qnbrs z₀ then 1 else 0 := by
        intro v hv
        have hv4 := heU_le4 v ((hM'_mem v).1 hv).1
        by_cases hmem : v ∈ ctx.Qnbrs z₀
        · rw [if_pos hmem]; rcases (hM'_bound v hv).1 hmem with h | h <;> omega
        · rw [if_neg hmem]; rcases (hM'_bound v hv).2 hmem with h | h <;> omega
      have hsum_degQ_M' : (∑ v ∈ M', ctx.degQ v) ≤ if k = 6 then 26 else 43 := by
        have hsum := Finset.sum_le_sum hle
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hM'_card,
          smul_eq_mul, hcard_ind] at hsum
        have hmul : (2 * k - 2) * k = if k = 6 then 60 else 84 := by
          rcases (by omega : k = 6 ∨ k = 7) with rfl | rfl <;> rfl
        split_ifs at hmul ⊢ <;> omega
      let ow_z0 := M'.filter fun v ↦ G.Adj z₀ v ∧ p.rank z₀ v ≤ k ∧ k < p.rank v z₀
      let ow_x0 := M'.filter fun v ↦ G.Adj x₀ v ∧ p.rank x₀ v ≤ k ∧ k < p.rank v x₀
      have how_z0 : ctx.degQ z₀ + ow_z0.card ≤ k - 1 := by
        have hp := ctx.top_partition_card hz₀M M' {z₀, x₀} hdisj_M' hun_M' (by simp [x₀])
        rw [if_neg (not_le.mpr hz₀nRd), Finset.inter_eq_left.mpr hQz₀_sub] at hp
        change 1 + 0 + ctx.degQ z₀ + ow_z0.card + _ = k at hp; omega
      have how_x0 : ctx.degQ z₀ + ow_x0.card ≤ k - 1 := by
        have hp := ctx.top_partition_card hx₀M M' {z₀, x₀} hdisj_M' hun_M' (by rw [hmx₀]; simp)
        rw [if_neg (not_le.mpr hx₀nRd), Finset.inter_eq_left.mpr hQx₀_sub] at hp
        change 1 + 0 + ctx.degQ x₀ + ow_x0.card + _ = k at hp; omega
      have hQ_split : ∀ v ∈ M', ctx.degQ v = (ctx.Qnbrs v ∩ M').card +
          (if v ∈ ctx.Qnbrs z₀ then 1 else 0) + (if v ∈ ctx.Qnbrs x₀ then 1 else 0) := by
        intro v hv
        have hvM := ((hM'_mem v).1 hv).1
        have hdisj_q : Disjoint (ctx.Qnbrs v ∩ M') (ctx.Qnbrs v ∩ {z₀, x₀}) :=
          Finset.disjoint_left.mpr fun w hw1 hw2 ↦
            Finset.disjoint_left.mp hdisj_M' (Finset.mem_inter.mp hw1).2 (Finset.mem_inter.mp hw2).2
        have hQ_sub_M : ctx.Qnbrs v ⊆ ctx.M := Finset.filter_subset _ _
        have hun_q : (ctx.Qnbrs v ∩ M') ∪ (ctx.Qnbrs v ∩ {z₀, x₀}) = ctx.Qnbrs v := by
          rw [← Finset.inter_union_distrib_left, hun_M', Finset.inter_eq_left.mpr hQ_sub_M]
        have hcard_pair : (ctx.Qnbrs v ∩ {z₀, x₀}).card =
            (if v ∈ ctx.Qnbrs z₀ then 1 else 0) + (if v ∈ ctx.Qnbrs x₀ then 1 else 0) := by
          have heq : ctx.Qnbrs v ∩ ({z₀, x₀} : Finset α) = ({z₀, x₀} : Finset α).filter fun w ↦ v ∈ ctx.Qnbrs w := by
            ext w; simp only [Finset.mem_inter, Finset.mem_filter, Qnbrs, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hq⟩, hw⟩; exact ⟨hw, hvM, ctx.IsQ_symm hq⟩
            · rintro ⟨hw, _, hq⟩; exact ⟨⟨by rcases hw with rfl | rfl <;> assumption, ctx.IsQ_symm hq⟩, hw⟩
          rw [heq, Finset.card_filter, Finset.sum_pair hzx]
        have hcard := Finset.card_union_of_disjoint hdisj_q
        rw [hun_q, hcard_pair] at hcard; unfold degQ; omega
      have hsum_QM' : (∑ v ∈ M', (ctx.Qnbrs v ∩ M').card) + 2 * ctx.degQ z₀ = ∑ v ∈ M', ctx.degQ v := by
        have h : (∑ v ∈ M', ctx.degQ v) =
            (∑ v ∈ M', (ctx.Qnbrs v ∩ M').card) +
            (∑ v ∈ M', if v ∈ ctx.Qnbrs z₀ then 1 else 0) +
            (∑ v ∈ M', if v ∈ ctx.Qnbrs x₀ then 1 else 0) := by
          rw [Finset.sum_congr rfl hQ_split]; simp_rw [Finset.sum_add_distrib]
        rw [hcard_ind, hcard_ind_x] at h; omega
      have hbot_v : ∀ v ∈ M', ctx.degQ v ≤ ctx.degBot v +
          (if v ∈ ctx.Qnbrs z₀ then 1 else 0) +
          ((ctx.Qnbrs v ∩ M').filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card +
          (if v ∈ ow_z0 then 1 else 0) + (if v ∈ ow_x0 then 1 else 0) := by
        intro v hv
        have hvM := ((hM'_mem v).1 hv).1
        let Sv := (ctx.Qnbrs v).erase z₀
        have hSv_sub : Sv ⊆ ctx.Qnbrs v := Finset.erase_subset _ _
        have hSv_adj : ∀ q ∈ Sv, ctx.adjB q := fun q hq ↦
          hallB_ne q (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1 (Finset.mem_erase.mp hq).1
        have hSv_card : ctx.degQ v ≤ Sv.card + if v ∈ ctx.Qnbrs z₀ then 1 else 0 := by
          by_cases hmem : v ∈ ctx.Qnbrs z₀
          · have hz_in : z₀ ∈ ctx.Qnbrs v :=
              Finset.mem_filter.mpr ⟨hz₀M, ctx.IsQ_symm (Finset.mem_filter.mp hmem).2⟩
            rw [if_pos hmem]; unfold Sv degQ; have := Finset.card_erase_add_one hz_in; omega
          · have hz_not : z₀ ∉ ctx.Qnbrs v := fun h ↦ hmem
              (Finset.mem_filter.mpr ⟨hvM, ctx.IsQ_symm (Finset.mem_filter.mp h).2⟩)
            rw [if_neg hmem]; unfold Sv degQ; rw [Finset.erase_eq_of_notMem hz_not]; omega
        have h := ctx.degBot_of_Sgood hvM (hM'_pg v hv).1 (hM'_pg v hv).2 Sv hSv_sub hSv_adj
        have hSv_filt_le : (Sv.filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card ≤
            ((ctx.Qnbrs v).filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hSv_sub)
        have h2_le : ((ctx.Qnbrs v).filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card ≤
            ((ctx.Qnbrs v ∩ M').filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card +
            (if v ∈ ow_z0 then 1 else 0) + (if v ∈ ow_x0 then 1 else 0) := by
          let F := (ctx.Qnbrs v).filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)
          let G1 := (ctx.Qnbrs v ∩ M').filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
            p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)
          let E1 : Finset α := if v ∈ ow_z0 then {x₀} else ∅
          let E2 : Finset α := if v ∈ ow_x0 then {z₀} else ∅
          have hsub : F ⊆ G1 ∪ E1 ∪ E2 := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxQ, hvy, hryv, hrvy⟩
            have hxM := (Finset.mem_filter.mp hxQ).1
            by_cases hxx : x = x₀
            · rw [hxx, hmx₀] at hvy hryv hrvy
              have hmem : v ∈ ow_z0 := Finset.mem_filter.mpr ⟨hv, hvy.symm, hryv, hrvy⟩
              exact Finset.mem_union_left E2 (Finset.mem_union_right G1 (by simp [E1, hmem, hxx]))
            · by_cases hxz : x = z₀
              · rw [hxz] at hvy hryv hrvy
                have hmem : v ∈ ow_x0 := Finset.mem_filter.mpr ⟨hv, hvy.symm, hryv, hrvy⟩
                exact Finset.mem_union_right (G1 ∪ E1) (by simp [E2, hmem, hxz])
              · exact Finset.mem_union_left E2 (Finset.mem_union_left E1
                  (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
                    ⟨hxQ, (hM'_mem x).2 ⟨hxM, hxz, hxx⟩⟩, hvy, hryv, hrvy⟩))
          have hE1 : E1.card = if v ∈ ow_z0 then 1 else 0 := by dsimp only [E1]; split_ifs <;> simp
          have hE2 : E2.card = if v ∈ ow_x0 then 1 else 0 := by dsimp only [E2]; split_ifs <;> simp
          have hle := (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          change F.card ≤ G1.card + _ + _
          omega
        omega
      have hsum_bot := Finset.sum_le_sum hbot_v
      simp_rw [Finset.sum_add_distrib] at hsum_bot
      have hsum_owz : (∑ v ∈ M', if v ∈ ow_z0 then 1 else 0) = ow_z0.card := by
        rw [← Finset.card_filter]; congr 1; ext v
        simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      have hsum_owx : (∑ v ∈ M', if v ∈ ow_x0 then 1 else 0) = ow_x0.card := by
        rw [← Finset.card_filter]; congr 1; ext v
        simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      rw [hcard_ind, hsum_owz, hsum_owx] at hsum_bot
      have hinv := ctx.two_mul_sum_IP_le M' hM'_sub hM'_mate hM'_pg
      have hbot_split := hsplit_sum ctx.degBot
      split_ifs at hsum_degQ_M' <;> omega

/-- Helper for `|Z| = 2`: when `Z = {z₁, z₂}` (`z₁ ≠ z₂`), every `v ∈ M \ {z₁, z₂}` has
`adjB v` and `eU v = 4`. -/
private lemma eU_eq_four_of_Z2 (ctx : K3K1Ctx G p k) {z₁ z₂ : α}
    (hZ : ctx.Z = {z₁, z₂}) (hz12 : z₁ ≠ z₂) :
    z₁ ∈ ctx.M ∧ z₂ ∈ ctx.M ∧
    (∀ v ∈ ctx.M, v ≠ z₁ → v ≠ z₂ → ctx.adjB v ∧ ctx.eU v = 4) := by
  have hz1Z : z₁ ∈ ctx.Z := hZ ▸ by simp
  have hz2Z : z₂ ∈ ctx.Z := hZ ▸ by simp
  have hz1M : z₁ ∈ ctx.M := (Finset.mem_filter.mp hz1Z).1
  have hz2M : z₂ ∈ ctx.M := (Finset.mem_filter.mp hz2Z).1
  have hdefZ : ∀ z ∈ ctx.Z, 4 - ctx.eU z = 3 := by
    intro z hz
    have hzM := (Finset.mem_filter.mp hz).1
    have hna := (Finset.mem_filter.mp hz).2
    have h0 : ctx.eB z = 0 := by
      by_contra hpos; exact hna ((ctx.eB_pos_iff_adjB z).1 (Nat.pos_of_ne_zero hpos))
    rw [ctx.eU_eq_eB_add_one hzM, h0]
  have hsum_def := ctx.sum_eB_and_Z.2.2.1
  have hsub : ctx.Z ⊆ ctx.M := Finset.filter_subset _ _
  have hsplit : (∑ v ∈ ctx.M \ ctx.Z, (4 - ctx.eU v)) + (∑ v ∈ ctx.Z, (4 - ctx.eU v)) = 6 := by
    rw [Finset.sum_sdiff hsub, hsum_def]
  have hsumZ : (∑ v ∈ ctx.Z, (4 - ctx.eU v)) = 6 := by
    rw [Finset.sum_congr rfl hdefZ, Finset.sum_const, hZ, Finset.card_pair hz12, smul_eq_mul]
  have hzero : (∑ v ∈ ctx.M \ ctx.Z, (4 - ctx.eU v)) = 0 := by omega
  refine ⟨hz1M, hz2M, fun v hv h1 h2 ↦ ?_⟩
  have hv_notZ : v ∉ ctx.Z := by rw [hZ]; simp [h1, h2]
  have hvB : ctx.adjB v := by
    by_contra hna; exact hv_notZ (Finset.mem_filter.mpr ⟨hv, hna⟩)
  have hv_in : v ∈ ctx.M \ ctx.Z := Finset.mem_sdiff.mpr ⟨hv, hv_notZ⟩
  have h4sub : 4 - ctx.eU v = 0 := (Finset.sum_eq_zero_iff.mp hzero) v hv_in
  have hle4 : ctx.eU v ≤ 4 := by rw [ctx.eU_eq_eB_add_one hv]; have := ctx.eB_le_three v; omega
  exact ⟨hvB, by omega⟩

/-- **Swap-to-Pure-Good `degQ` bound (`degQ_add_eU_le_of_Qnbr_pg`)**: If `x ∈ M` has `adjB x` and
at least one `Q`-neighbor `q₀' ∈ Qnbrs x` whose mate pair `{q₀', μ₀ q₀'}` is Pure-Good, then a
single `Q`-swap of `{μ₀ x, x}` with `{q₀', μ₀ q₀'}` makes `x` Pure-Good without changing `degQ x`
or `eU x`, forcing `degQ x + eU x ≤ k + 1`. -/
private lemma degQ_add_eU_le_of_Qnbr_pg (ctx : K3K1Ctx G p k) {x q₀' : α}
    (hx : x ∈ ctx.M) (hxB : ctx.adjB x)
    (hq₀'M : q₀' ∈ ctx.Qnbrs x) (hq₀'B : ctx.adjB q₀') (hq₀B : ctx.adjB (ctx.μ₀.val q₀')) :
    ctx.degQ x + ctx.eU x ≤ k + 1 := by
  let z := ctx.μ₀.val x
  let q₀ := ctx.μ₀.val q₀'
  have hzM : z ∈ ctx.M := ctx.mate_mem_M hx
  have hmz : ctx.μ₀.val z = x := ctx.μ₀.2 x
  have hq₀' : ctx.IsQ x q₀' := (Finset.mem_filter.mp hq₀'M).2
  have hq₀'mem : q₀' ∈ ctx.M := (Finset.mem_filter.mp hq₀'M).1
  have hq₀mem : q₀ ∈ ctx.M := ctx.mate_mem_M hq₀'mem
  have hq₀nRd : k < p.rank q₀ ctx.d :=
    ctx.not_Rd_of_adjB_pair hq₀mem hq₀B (by rw [ctx.μ₀.2 q₀']; exact hq₀'B)
  obtain ⟨hq₀, _, _⟩ := ctx.Q_mate (ctx.IsQ_symm hq₀') hq₀B hq₀nRd
  obtain ⟨hxq₀', hxz, hq₀'q₀, hxq₀, hq₀'z, hzq₀⟩ := ctx.IsQ_ne_mate hq₀'
  obtain ⟨μ₀', hmax', _, _, hxq₀'_, _, _, hfix'⟩ := swapTwo_maxGood ctx.hmax
    (x := z) (y := x) (z := q₀') (w := q₀) hmz rfl
    hxz.symm hq₀'z.symm hzq₀ hxq₀' hxq₀ hq₀'q₀
    hq₀'.2.2.2.1 hq₀'.2.2.2.2.1 hq₀'.2.2.2.2.2 hq₀.2.2.2.1.symm hq₀.2.2.2.2.2 hq₀.2.2.2.2.1
  let ctx' := ctx.withMatching μ₀' hmax' hfix'
  have hmem' : ∀ v ∈ ctx.M, v ∈ ctx'.M := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp hv).2 ((hfix' v).1 h)⟩
  have hxM' : x ∈ ctx'.M := hmem' x hx
  have hx_mate' : ctx'.μ₀.val x = q₀' := hxq₀'_
  have hpg' := ctx'.pureGood_props hxM' hxB (hx_mate'.symm ▸ hq₀'B)
  have hQ_sub : insert z ((ctx.Qnbrs x).erase q₀') ⊆ ctx'.Qnbrs x := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwE
    · refine Finset.mem_filter.mpr ⟨hmem' z hzM,
        fun h ↦ (Finset.mem_filter.mp hx).2 ((hfix' x).1 h),
        fun h ↦ (Finset.mem_filter.mp hzM).2 ((hfix' z).1 h),
        by rw [hx_mate']; exact hq₀'z,
        ctx.mate_adj hx, ctx.mate_rank_le hx, by have := ctx.mate_rank_le hzM; rwa [hmz] at this⟩
    · rcases Finset.mem_erase.mp hwE with ⟨hne, hqM⟩
      have hq0 := (Finset.mem_filter.mp hqM).2
      exact Finset.mem_filter.mpr ⟨hmem' w (Finset.mem_filter.mp hqM).1,
        fun h ↦ (Finset.mem_filter.mp hx).2 ((hfix' x).1 h),
        fun h ↦ hq0.2.1 ((hfix' w).1 h),
        by rw [hx_mate']; exact hne.symm, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2⟩
  have hz_not_Q : z ∉ (ctx.Qnbrs x).erase q₀' := fun h ↦
    (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.2.2.1 rfl
  have hcard_le := Finset.card_le_card hQ_sub
  rw [Finset.card_insert_of_notMem hz_not_Q, Finset.card_erase_of_mem hq₀'M] at hcard_le
  have hpos : 0 < ctx.degQ x := Finset.card_pos.mpr ⟨q₀', hq₀'M⟩
  have hU_eq : ctx'.U = ctx.U := by
    ext v; simp only [U, ctx', withMatching, Finset.mem_filter, Finset.mem_univ, true_and]; exact hfix' v
  have heU_eq : ctx'.eU x = ctx.eU x := by unfold eU; rw [hU_eq]
  change (ctx.Qnbrs x).card - 1 + 1 ≤ ctx'.degQ x at hcard_le
  change 0 < (ctx.Qnbrs x).card at hpos
  rcases hpg'.2.2.1 with h0 | hle
  · omega
  · unfold degQ; omega

/-- Helper for `elim_Z2_nonmates`: applies `degBot_at_Z` at a `Z`-vertex `zi` whose mate `xi ∉ R_d`
to bound `|S| + |A_i ∩ B_i| + |B_i ∩ ow_{M''}(zi)| ≤ |B_i| + degBot(zi) + [zj → zi] + [xj ∈ R_d ∧ xj → zi]`. -/
private lemma z2_bot_bound (ctx : K3K1Ctx G p k)
    (S4 M'' : Finset α) (hM''_def : M'' = ctx.M \ S4)
    (hM''_mate : ∀ v ∈ M'', ctx.μ₀.val v ∈ M'')
    (hM''_pg : ∀ v ∈ M'', ctx.adjB v ∧ ctx.adjB (ctx.μ₀.val v) ∧ ctx.eU v = 4)
    {zi xi zj xj : α} (hziM : zi ∈ ctx.M) (hziZ : ¬ctx.adjB zi)
    (hxi : xi = ctx.μ₀.val zi) (hxiB : ctx.adjB xi) (hxinRd : k < p.rank xi ctx.d)
    (hzjZ : ¬ctx.adjB zj) (hxj : xj = ctx.μ₀.val zj) (hxjB : ctx.adjB xj)
    (hS4_all : ∀ w ∈ S4, w = zi ∨ w = xi ∨ w = zj ∨ w = xj)
    (S : Finset α) (hS_Q : S ⊆ ctx.Qnbrs zi)
    (hS_loc : ∀ q ∈ S, q ∈ M'' ∨ q = xj)
    (hS_good : ∀ q ∈ S, ctx.adjB q ∧ k < p.rank q ctx.d) :
    S.card + ((ctx.Qnbrs zi ∩ M'') ∩ (ctx.Qnbrs xi ∩ M'')).card +
      (ctx.Qnbrs xi ∩ M''.filter fun v ↦ G.Adj zi v ∧ p.rank zi v ≤ k ∧ k < p.rank v zi).card ≤
    (ctx.Qnbrs xi ∩ M'').card + ctx.degBot zi +
      (if G.Adj zi zj ∧ p.rank zj zi ≤ k ∧ k < p.rank zi zj then 1 else 0) +
      (if p.rank xj ctx.d ≤ k ∧ G.Adj zi xj ∧ p.rank xj zi ≤ k ∧ k < p.rank zi xj then 1 else 0) := by
  have hdb := ctx.degBot_at_Z hziM hziZ (hxi ▸ hxiB) (hxi ▸ hxinRd) S hS_Q hS_good
  let B_i := ctx.Qnbrs xi ∩ M''
  let C_i := (ctx.Qnbrs zi ∩ M'') ∩ B_i
  let O_i := ctx.Qnbrs xi ∩ M''.filter fun v ↦ G.Adj zi v ∧ p.rank zi v ≤ k ∧ k < p.rank v zi
  let R_i := B_i.filter fun y ↦ G.Adj zi y ∧ p.rank y zi ≤ k ∧ k < p.rank zi y
  have hdisj_CO : Disjoint C_i O_i := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    have hq := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).1).2
    have ho := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
    have := hq.2.2.2.2.2; have := ho.2.2; omega
  have hdisj_CR : Disjoint C_i R_i := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    have hq := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).1).2
    have hr := (Finset.mem_filter.mp h2).2
    have := hq.2.2.2.2.1; have := hr.2.2; omega
  have hdisj_OR : Disjoint O_i R_i := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    have ho := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    have hr := (Finset.mem_filter.mp h2).2
    have := ho.2.1; have := hr.2.2; omega
  have hCOR_sub : C_i ∪ O_i ∪ R_i ⊆ B_i := by
    intro y hy
    rcases Finset.mem_union.mp hy with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact (Finset.mem_inter.mp h1).2
      · rcases Finset.mem_inter.mp h2 with ⟨hyQx, hyow⟩
        exact Finset.mem_inter.mpr ⟨hyQx, (Finset.mem_filter.mp hyow).1⟩
    · exact (Finset.mem_filter.mp h3).1
  have hCOR_le : C_i.card + O_i.card + R_i.card ≤ B_i.card := by
    have hle := Finset.card_le_card hCOR_sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_CR, hdisj_OR⟩),
      Finset.card_union_of_disjoint hdisj_CO] at hle
    exact hle
  have hW2_le_R : (S.filter fun w ↦ ctx.adjB (ctx.μ₀.val w) ∧ k < p.rank (ctx.μ₀.val w) ctx.d ∧
      G.Adj zi (ctx.μ₀.val w) ∧ p.rank (ctx.μ₀.val w) zi ≤ k ∧ k < p.rank zi (ctx.μ₀.val w)).card ≤ R_i.card := by
    let F2 := S.filter fun w ↦ ctx.adjB (ctx.μ₀.val w) ∧ k < p.rank (ctx.μ₀.val w) ctx.d ∧
      G.Adj zi (ctx.μ₀.val w) ∧ p.rank (ctx.μ₀.val w) zi ≤ k ∧ k < p.rank zi (ctx.μ₀.val w)
    have hsub : F2.image ctx.μ₀.val ⊆ R_i := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hwS, hmwB, _, hzy, hryz, hrzy⟩
      have hwM'' : w ∈ M'' := by
        rcases hS_loc w hwS with h | rfl
        · exact h
        · rw [hxj, ctx.μ₀.2 zj] at hmwB; exact absurd hmwB hzjZ
      have hq : ctx.IsQ zi w := (Finset.mem_filter.mp (hS_Q hwS)).2
      obtain ⟨hq', _, _⟩ := ctx.Q_mate hq (hxi ▸ hxiB) (hxi ▸ hxinRd)
      rw [← hxi] at hq'
      have hmwM'' : ctx.μ₀.val w ∈ M'' := hM''_mate w hwM''
      have hmwM : ctx.μ₀.val w ∈ ctx.M := (Finset.mem_sdiff.mp (hM''_def ▸ hmwM'')).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hmwM, hq'⟩, hmwM''⟩,
        hzy, hryz, hrzy⟩
    calc F2.card = (F2.image ctx.μ₀.val).card := (Finset.card_image_of_injective _ ctx.μ₀.1.injective).symm
      _ ≤ R_i.card := Finset.card_le_card hsub
  have hbad_le : (ctx.M.filter fun y ↦ y ≠ zi ∧ y ≠ ctx.μ₀.val zi ∧ G.Adj zi y ∧
      p.rank y zi ≤ k ∧ k < p.rank zi y ∧ (¬ctx.adjB y ∨ p.rank y ctx.d ≤ k)).card ≤
      (if G.Adj zi zj ∧ p.rank zj zi ≤ k ∧ k < p.rank zi zj then 1 else 0) +
      (if p.rank xj ctx.d ≤ k ∧ G.Adj zi xj ∧ p.rank xj zi ≤ k ∧ k < p.rank zi xj then 1 else 0) := by
    let Fb := ctx.M.filter fun y ↦ y ≠ zi ∧ y ≠ ctx.μ₀.val zi ∧ G.Adj zi y ∧
      p.rank y zi ≤ k ∧ k < p.rank zi y ∧ (¬ctx.adjB y ∨ p.rank y ctx.d ≤ k)
    let E1 : Finset α := if G.Adj zi zj ∧ p.rank zj zi ≤ k ∧ k < p.rank zi zj then {zj} else ∅
    let E2 : Finset α := if p.rank xj ctx.d ≤ k ∧ G.Adj zi xj ∧ p.rank xj zi ≤ k ∧ k < p.rank zi xj then {xj} else ∅
    have hsub : Fb ⊆ E1 ∪ E2 := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyM, hyzi, hyxi, hzy, hryz, hrzy, hbad⟩
      have hyS4 : y ∈ S4 := by
        by_contra hnot
        have hyM'' : y ∈ M'' := hM''_def.symm ▸ Finset.mem_sdiff.mpr ⟨hyM, hnot⟩
        have hpg := hM''_pg y hyM''
        have hynRd := ctx.not_Rd_of_adjB_pair hyM hpg.1 hpg.2.1
        rcases hbad with hnb | hrd
        · exact hnb hpg.1
        · omega
      rcases hS4_all y hyS4 with rfl | h | rfl | rfl
      · exact absurd rfl hyzi
      · exact absurd (h.trans hxi) hyxi
      · exact Finset.mem_union_left E2 (by simp [E1, hzy, hryz, hrzy])
      · have hxRd : p.rank y ctx.d ≤ k := by
          rcases hbad with hnb | hrd
          · exact absurd hxjB hnb
          · exact hrd
        exact Finset.mem_union_right E1 (by simp [E2, hxRd, hzy, hryz, hrzy])
    have hE1 : E1.card = if G.Adj zi zj ∧ p.rank zj zi ≤ k ∧ k < p.rank zi zj then 1 else 0 := by
      dsimp only [E1]; split_ifs <;> simp
    have hE2 : E2.card = if p.rank xj ctx.d ≤ k ∧ G.Adj zi xj ∧ p.rank xj zi ≤ k ∧ k < p.rank zi xj then 1 else 0 := by
      dsimp only [E2]; split_ifs <;> simp
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change Fb.card ≤ _
    omega
  change S.card + C_i.card + O_i.card ≤ B_i.card + _ + _ + _
  omega

/-- Helper for `elim_Z2_nonmates` (`g = 2`, `¬IsQ x₁ x₂ ∧ ¬IsQ z₁ x₂`): the `M''`-`Q`-neighborhoods
`A₁ ∪ B₁` and `A₂ ∪ B₂` are disjoint (otherwise one `Q`-swap creates `IsQ z₁ x₂` or `IsQ x₁ x₂`). -/
private lemma z2_disj_AB (ctx : K3K1Ctx G p k)
    {z₁ z₂ x₁ x₂ : α} (M'' : Finset α)
    (hz1M : z₁ ∈ ctx.M) (hx1M : x₁ ∈ ctx.M) (hx2M : x₂ ∈ ctx.M)
    (hx1 : x₁ = ctx.μ₀.val z₁) (hx2 : x₂ = ctx.μ₀.val z₂)
    (hz12 : z₁ ≠ z₂) (hx1z2 : x₁ ≠ z₂) (hz1x2 : z₁ ≠ x₂) (hx1x2 : x₁ ≠ x₂)
    (hM''_mem : ∀ v, v ∈ M'' ↔ v ∈ ctx.M ∧ v ≠ z₁ ∧ v ≠ x₁ ∧ v ≠ z₂ ∧ v ≠ x₂)
    (hM''_mate : ∀ v ∈ M'', ctx.μ₀.val v ∈ M'')
    (hM''_pg : ∀ v ∈ M'', ctx.adjB v ∧ ctx.adjB (ctx.μ₀.val v) ∧ ctx.eU v = 4)
    (hx1B : ctx.adjB x₁) (hx2B : ctx.adjB x₂)
    (h1 : k < p.rank x₁ ctx.d) (h2 : k < p.rank x₂ ctx.d)
    (hn_xx : ¬ctx.IsQ x₁ x₂) (hn_z1x2 : ¬ctx.IsQ z₁ x₂) :
    Disjoint ((ctx.Qnbrs z₁ ∩ M'') ∪ (ctx.Qnbrs x₁ ∩ M''))
      ((ctx.Qnbrs z₂ ∩ M'') ∪ (ctx.Qnbrs x₂ ∩ M'')) := by
  have hmx1 : ctx.μ₀.val x₁ = z₁ := by rw [hx1, ctx.μ₀.2 z₁]
  have hmx2 : ctx.μ₀.val x₂ = z₂ := by rw [hx2, ctx.μ₀.2 z₂]
  refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
  have hmem_A1B1 : ∀ u ∈ M'', (u ∈ ctx.Qnbrs z₁ ∩ M'' ↔ ctx.μ₀.val u ∈ ctx.Qnbrs x₁ ∩ M'') ∧
      (u ∈ ctx.Qnbrs x₁ ∩ M'' ↔ ctx.μ₀.val u ∈ ctx.Qnbrs z₁ ∩ M'') ∧
      (u ∈ ctx.Qnbrs z₂ ∩ M'' ↔ ctx.μ₀.val u ∈ ctx.Qnbrs x₂ ∩ M'') ∧
      (u ∈ ctx.Qnbrs x₂ ∩ M'' ↔ ctx.μ₀.val u ∈ ctx.Qnbrs z₂ ∩ M'') := by
    intro u huM''
    have hu'M'' := hM''_mate u huM''
    have hu'nRd := ctx.not_Rd_of_adjB_pair ((hM''_mem _).1 hu'M'').1
      (hM''_pg _ hu'M'').1 (hM''_pg _ hu'M'').2.1
    have hunRd := ctx.not_Rd_of_adjB_pair ((hM''_mem u).1 huM'').1
      (hM''_pg u huM'').1 (hM''_pg u huM'').2.1
    have hstep : ∀ (zi xi : α), xi = ctx.μ₀.val zi → ctx.adjB xi → k < p.rank xi ctx.d →
        (u ∈ ctx.Qnbrs zi ∩ M'' ↔ ctx.μ₀.val u ∈ ctx.Qnbrs xi ∩ M'') ∧
        (u ∈ ctx.Qnbrs xi ∩ M'' ↔ ctx.μ₀.val u ∈ ctx.Qnbrs zi ∩ M'') := by
      intro zi xi hxi hxiB hxinRd
      have hmxi : ctx.μ₀.val xi = zi := by rw [hxi, ctx.μ₀.2 zi]
      refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · obtain ⟨hq', _, _⟩ := ctx.Q_mate (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
          (hxi ▸ hxiB) (hxi ▸ hxinRd)
        rw [← hxi] at hq'
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨((hM''_mem _).1 hu'M'').1, hq'⟩, hu'M''⟩
      · obtain ⟨hq', _, _⟩ := ctx.Q_mate (ctx.IsQ_symm (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
          (by rw [ctx.μ₀.2 u]; exact (hM''_pg u huM'').1) (by rw [ctx.μ₀.2 u]; exact hunRd)
        rw [ctx.μ₀.2 u, hmxi] at hq'
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨((hM''_mem u).1 huM'').1, ctx.IsQ_symm hq'⟩, huM''⟩
      · obtain ⟨hq', _, _⟩ := ctx.Q_mate (ctx.IsQ_symm (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
          (hM''_pg _ hu'M'').1 hu'nRd
        rw [hmxi] at hq'
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨((hM''_mem _).1 hu'M'').1, ctx.IsQ_symm hq'⟩, hu'M''⟩
      · obtain ⟨hq', _, _⟩ := ctx.Q_mate (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
          (hxi ▸ hxiB) (hxi ▸ hxinRd)
        rw [← hxi, ctx.μ₀.2 u] at hq'
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨((hM''_mem u).1 huM'').1, hq'⟩, huM''⟩
    exact ⟨(hstep z₁ x₁ hx1 hx1B h1).1, (hstep z₁ x₁ hx1 hx1B h1).2,
      (hstep z₂ x₂ hx2 hx2B h2).1, (hstep z₂ x₂ hx2 hx2B h2).2⟩
  have hwM'' : w ∈ M'' := by
    rcases Finset.mem_union.mp hw1 with h | h <;> exact (Finset.mem_inter.mp h).2
  have hkill_A1 : ∀ u ∈ M'', u ∈ ctx.Qnbrs z₁ ∩ M'' →
      (u ∈ ctx.Qnbrs z₂ ∩ M'' ∨ u ∈ ctx.Qnbrs x₂ ∩ M'') → False := by
    intro u huM'' huA1 hu2
    let u' := ctx.μ₀.val u
    have hu'M'' : u' ∈ M'' := hM''_mate u huM''
    have hmu' : ctx.μ₀.val u' = u := ctx.μ₀.2 u
    have huB1 : u' ∈ ctx.Qnbrs x₁ ∩ M'' := (hmem_A1B1 u huM'').1.1 huA1
    rcases hu2 with huA2 | huB2
    · have hq2 : ctx.IsQ z₂ u := (Finset.mem_filter.mp (Finset.mem_inter.mp huA2).1).2
      obtain ⟨hq2', _, _⟩ := ctx.Q_mate hq2 (hx2 ▸ hx2B) (hx2 ▸ h2)
      rw [← hx2] at hq2'
      obtain ⟨hz2u, hz2x2_, huu', hz2u', hux2, hx2u'⟩ := ctx.IsQ_ne_mate hq2
      rw [← hx2] at hz2x2_ hux2 hx2u'
      obtain ⟨μ₀', hmax', _, hu'x2_, _, _, hrest, hfix'⟩ := swapTwo_maxGood ctx.hmax
        (x := x₂) (y := z₂) (z := u) (w := u') hmx2 rfl
        hz2x2_.symm hux2.symm hx2u' hz2u hz2u' huu'
        hq2.2.2.2.1 hq2.2.2.2.2.1 hq2.2.2.2.2.2 hq2'.2.2.2.1 hq2'.2.2.2.2.1 hq2'.2.2.2.2.2
      let ctx' := ctx.withMatching μ₀' hmax' hfix'
      have hu'x1 : ctx.IsQ u' x₁ := ctx.IsQ_symm (Finset.mem_filter.mp (Finset.mem_inter.mp huB1).1).2
      have hx1_unch : ctx'.μ₀.val x₁ = z₁ :=
        (hrest x₁ hx1x2 hx1z2 ((hM''_mem u).1 huM'').2.2.1.symm ((hM''_mem u').1 hu'M'').2.2.1.symm).trans hmx1
      have hu'_mate : ctx'.μ₀.val u' = x₂ := hu'x2_
      have hq'_u'x1 : ctx'.IsQ u' x₁ :=
        ⟨fun h ↦ hu'x1.1 ((hfix' u').1 h), fun h ↦ hu'x1.2.1 ((hfix' x₁).1 h),
         by rw [hu'_mate]; exact hx1x2.symm, hu'x1.2.2.2.1, hu'x1.2.2.2.2.1, hu'x1.2.2.2.2.2⟩
      obtain ⟨hq_x2z1, _, _⟩ := ctx'.Q_mate hq'_u'x1 (hu'_mate.symm ▸ hx2B) (hu'_mate.symm ▸ h2)
      rw [hu'_mate, hx1_unch] at hq_x2z1
      exact hn_z1x2 ⟨(Finset.mem_filter.mp hz1M).2, (Finset.mem_filter.mp hx2M).2,
        by rw [← hx1]; exact hx1x2, hq_x2z1.2.2.2.1.symm, hq_x2z1.2.2.2.2.2, hq_x2z1.2.2.2.2.1⟩
    · have hq2 : ctx.IsQ x₂ u := (Finset.mem_filter.mp (Finset.mem_inter.mp huB2).1).2
      have hu'nRd := ctx.not_Rd_of_adjB_pair ((hM''_mem u').1 hu'M'').1
        (hM''_pg u' hu'M'').1 (hM''_pg u' hu'M'').2.1
      obtain ⟨hq2', _, _⟩ := ctx.Q_mate (ctx.IsQ_symm hq2) (hM''_pg u' hu'M'').1 hu'nRd
      rw [hmx2] at hq2'
      obtain ⟨hx2u, hx2z2_, huu', hx2u', huz2, hz2u'⟩ := ctx.IsQ_ne_mate hq2
      rw [hmx2] at hx2z2_ huz2 hz2u'
      obtain ⟨μ₀', hmax', _, hux2_, _, _, hrest, hfix'⟩ := swapTwo_maxGood ctx.hmax
        (x := x₂) (y := z₂) (z := u') (w := u) hmx2 hmu'
        hx2z2_ hx2u' hx2u hz2u' huz2.symm huu'.symm
        hq2'.2.2.2.1.symm hq2'.2.2.2.2.2 hq2'.2.2.2.2.1 hq2.2.2.2.1 hq2.2.2.2.2.1 hq2.2.2.2.2.2
      let ctx' := ctx.withMatching μ₀' hmax' hfix'
      have huz1 : ctx.IsQ u z₁ := ctx.IsQ_symm (Finset.mem_filter.mp (Finset.mem_inter.mp huA1).1).2
      have hz1_unch : ctx'.μ₀.val z₁ = x₁ :=
        (hrest z₁ hz1x2 hz12 ((hM''_mem u').1 hu'M'').2.1.symm ((hM''_mem u).1 huM'').2.1.symm).trans hx1.symm
      have hu_mate : ctx'.μ₀.val u = x₂ := hux2_
      have hq'_uz1 : ctx'.IsQ u z₁ :=
        ⟨fun h ↦ huz1.1 ((hfix' u).1 h), fun h ↦ huz1.2.1 ((hfix' z₁).1 h),
         by rw [hu_mate]; exact hz1x2.symm, huz1.2.2.2.1, huz1.2.2.2.2.1, huz1.2.2.2.2.2⟩
      obtain ⟨hq_x2x1, _, _⟩ := ctx'.Q_mate hq'_uz1 (hu_mate.symm ▸ hx2B) (hu_mate.symm ▸ h2)
      rw [hu_mate, hz1_unch] at hq_x2x1
      exact hn_xx ⟨(Finset.mem_filter.mp hx1M).2, (Finset.mem_filter.mp hx2M).2,
        by rw [hmx1]; exact hz1x2, hq_x2x1.2.2.2.1.symm, hq_x2x1.2.2.2.2.2, hq_x2x1.2.2.2.2.1⟩
  rcases Finset.mem_union.mp hw1 with hwA1 | hwB1
  · exact hkill_A1 w hwM'' hwA1 (Finset.mem_union.mp hw2)
  · have hw'M'' : ctx.μ₀.val w ∈ M'' := hM''_mate w hwM''
    have hw'A1 : ctx.μ₀.val w ∈ ctx.Qnbrs z₁ ∩ M'' := (hmem_A1B1 w hwM'').2.1.1 hwB1
    have hw'2 : ctx.μ₀.val w ∈ ctx.Qnbrs z₂ ∩ M'' ∨ ctx.μ₀.val w ∈ ctx.Qnbrs x₂ ∩ M'' := by
      rcases Finset.mem_union.mp hw2 with h | h
      · exact Or.inr ((hmem_A1B1 w hwM'').2.2.1.1 h)
      · exact Or.inl ((hmem_A1B1 w hwM'').2.2.2.1 h)
    exact hkill_A1 (ctx.μ₀.val w) hw'M'' hw'A1 hw'2

/-- Helper for `elim_Z2_nonmates`: sums the `W2_out`-sharpened `degBot_of_Sgood` inequality over
all `v ∈ M''` and pairs it with `two_mul_sum_IP_le` on `M''`. -/
private lemma z2_M''_two_bot (ctx : K3K1Ctx G p k)
    {z₁ z₂ x₁ x₂ : α} (S4 M'' : Finset α)
    (hz1M : z₁ ∈ ctx.M) (hz2M : z₂ ∈ ctx.M) (hz12 : z₁ ≠ z₂)
    (hmx1 : ctx.μ₀.val x₁ = z₁) (hmx2 : ctx.μ₀.val x₂ = z₂)
    (hall4 : ∀ v ∈ ctx.M, v ≠ z₁ → v ≠ z₂ → ctx.adjB v ∧ ctx.eU v = 4)
    (hS4_sub : S4 ⊆ ctx.M) (hS4_disj : Disjoint M'' S4) (hS4_un : M'' ∪ S4 = ctx.M)
    (hM''_sub : M'' ⊆ ctx.M)
    (hM''_mem : ∀ v, v ∈ M'' ↔ v ∈ ctx.M ∧ v ≠ z₁ ∧ v ≠ x₁ ∧ v ≠ z₂ ∧ v ≠ x₂)
    (hM''_mate : ∀ v ∈ M'', ctx.μ₀.val v ∈ M'')
    (hM''_pg : ∀ v ∈ M'', ctx.adjB v ∧ ctx.adjB (ctx.μ₀.val v) ∧ ctx.eU v = 4)
    (hS4_sum : ∀ f : α → ℕ, (∑ v ∈ S4, f v) = f z₁ + f x₁ + f z₂ + f x₂) :
    (∑ v ∈ M'', ctx.degQ v) + (ctx.Qnbrs x₁ ∩ M'').card + (ctx.Qnbrs x₂ ∩ M'').card ≤
    2 * (∑ v ∈ M'', ctx.degBot v) + (ctx.Qnbrs z₁ ∩ M'').card + (ctx.Qnbrs z₂ ∩ M'').card +
    2 * ((ctx.Qnbrs x₁ ∩ M''.filter fun v ↦ G.Adj z₁ v ∧ p.rank z₁ v ≤ k ∧ k < p.rank v z₁).card +
         (ctx.Qnbrs x₂ ∩ M''.filter fun v ↦ G.Adj z₂ v ∧ p.rank z₂ v ≤ k ∧ k < p.rank v z₂).card) := by
  let ow_M'' (u : α) : Finset α := M''.filter fun v ↦ G.Adj u v ∧ p.rank u v ≤ k ∧ k < p.rank v u
  have hM''_pg2 : ∀ v ∈ M'', ctx.adjB v ∧ ctx.adjB (ctx.μ₀.val v) := fun v hv ↦
    ⟨(hM''_pg v hv).1, (hM''_pg v hv).2.1⟩
  have hQ_split_v : ∀ v ∈ M'', ctx.degQ v = (ctx.Qnbrs v ∩ M'').card +
      (if v ∈ ctx.Qnbrs z₁ then 1 else 0) + (if v ∈ ctx.Qnbrs x₁ then 1 else 0) +
      (if v ∈ ctx.Qnbrs z₂ then 1 else 0) + (if v ∈ ctx.Qnbrs x₂ then 1 else 0) := by
    intro v hv
    have hvM := ((hM''_mem v).1 hv).1
    have hdisj_q : Disjoint (ctx.Qnbrs v ∩ M'') (ctx.Qnbrs v ∩ S4) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        Finset.disjoint_left.mp hS4_disj (Finset.mem_inter.mp hw1).2 (Finset.mem_inter.mp hw2).2
    have hQ_sub_M : ctx.Qnbrs v ⊆ ctx.M := Finset.filter_subset _ _
    have hun_q : (ctx.Qnbrs v ∩ M'') ∪ (ctx.Qnbrs v ∩ S4) = ctx.Qnbrs v := by
      rw [← Finset.inter_union_distrib_left, hS4_un, Finset.inter_eq_left.mpr hQ_sub_M]
    have hS4_q : (ctx.Qnbrs v ∩ S4).card =
        (if v ∈ ctx.Qnbrs z₁ then 1 else 0) + (if v ∈ ctx.Qnbrs x₁ then 1 else 0) +
        (if v ∈ ctx.Qnbrs z₂ then 1 else 0) + (if v ∈ ctx.Qnbrs x₂ then 1 else 0) := by
      have heq : ctx.Qnbrs v ∩ S4 = S4.filter fun w ↦ v ∈ ctx.Qnbrs w := by
        ext w; simp only [Finset.mem_inter, Finset.mem_filter, Qnbrs]
        constructor
        · rintro ⟨⟨_, hq⟩, hwS4⟩; exact ⟨hwS4, hvM, ctx.IsQ_symm hq⟩
        · rintro ⟨hwS4, _, hq⟩; exact ⟨⟨hS4_sub hwS4, ctx.IsQ_symm hq⟩, hwS4⟩
      rw [heq, Finset.card_filter, hS4_sum]
    have hcard := Finset.card_union_of_disjoint hdisj_q
    rw [hun_q, hS4_q] at hcard; unfold degQ; omega
  have hsum_ind : ∀ u : α, (∑ v ∈ M'', if v ∈ ctx.Qnbrs u then 1 else 0) = (ctx.Qnbrs u ∩ M'').card := by
    intro u; rw [← Finset.card_filter]; congr 1; ext v
    simp [Finset.mem_filter, Finset.mem_inter, and_comm]
  have hsum_QM'' : (∑ v ∈ M'', (ctx.Qnbrs v ∩ M'').card) +
      (ctx.Qnbrs z₁ ∩ M'').card + (ctx.Qnbrs x₁ ∩ M'').card +
      (ctx.Qnbrs z₂ ∩ M'').card + (ctx.Qnbrs x₂ ∩ M'').card = ∑ v ∈ M'', ctx.degQ v := by
    have h : (∑ v ∈ M'', ctx.degQ v) =
        (∑ v ∈ M'', (ctx.Qnbrs v ∩ M'').card) +
        (∑ v ∈ M'', if v ∈ ctx.Qnbrs z₁ then 1 else 0) +
        (∑ v ∈ M'', if v ∈ ctx.Qnbrs x₁ then 1 else 0) +
        (∑ v ∈ M'', if v ∈ ctx.Qnbrs z₂ then 1 else 0) +
        (∑ v ∈ M'', if v ∈ ctx.Qnbrs x₂ then 1 else 0) := by
      rw [Finset.sum_congr rfl hQ_split_v]; simp_rw [Finset.sum_add_distrib]
    rw [hsum_ind z₁, hsum_ind x₁, hsum_ind z₂, hsum_ind x₂] at h; omega
  have hbot_v : ∀ v ∈ M'', ctx.degQ v ≤ ctx.degBot v +
      (if v ∈ ctx.Qnbrs z₁ then 1 else 0) + (if v ∈ ctx.Qnbrs z₂ then 1 else 0) +
      ((ctx.Qnbrs v ∩ M'').filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
        p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card +
      (if v ∈ ctx.Qnbrs x₁ ∩ ow_M'' z₁ then 1 else 0) +
      (if v ∈ ctx.Qnbrs x₂ ∩ ow_M'' z₂ then 1 else 0) := by
    intro v hv
    have hvM := ((hM''_mem v).1 hv).1
    let Sv := ((ctx.Qnbrs v).erase z₁).erase z₂
    have hSv_sub : Sv ⊆ ctx.Qnbrs v := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hSv_adj : ∀ q ∈ Sv, ctx.adjB q := fun q hq ↦ by
      have hq1 := Finset.mem_erase.mp hq
      have hq2 := Finset.mem_erase.mp hq1.2
      exact (hall4 q (Finset.mem_filter.mp hq2.2).1 hq2.1 hq1.1).1
    have hSv_card : ctx.degQ v ≤ Sv.card +
        (if v ∈ ctx.Qnbrs z₁ then 1 else 0) + (if v ∈ ctx.Qnbrs z₂ then 1 else 0) := by
      have h1 : (ctx.Qnbrs v).card ≤ ((ctx.Qnbrs v).erase z₁).card + if v ∈ ctx.Qnbrs z₁ then 1 else 0 := by
        by_cases hm1 : v ∈ ctx.Qnbrs z₁
        · have hz_in : z₁ ∈ ctx.Qnbrs v :=
            Finset.mem_filter.mpr ⟨hz1M, ctx.IsQ_symm (Finset.mem_filter.mp hm1).2⟩
          rw [if_pos hm1]; have := Finset.card_erase_add_one hz_in; omega
        · have hz_not : z₁ ∉ ctx.Qnbrs v := fun h ↦ hm1
            (Finset.mem_filter.mpr ⟨hvM, ctx.IsQ_symm (Finset.mem_filter.mp h).2⟩)
          rw [if_neg hm1, Finset.erase_eq_of_notMem hz_not]; omega
      have h2 : ((ctx.Qnbrs v).erase z₁).card ≤ Sv.card + if v ∈ ctx.Qnbrs z₂ then 1 else 0 := by
        by_cases hm2 : v ∈ ctx.Qnbrs z₂
        · have hz_in : z₂ ∈ (ctx.Qnbrs v).erase z₁ := Finset.mem_erase.mpr
            ⟨hz12.symm, Finset.mem_filter.mpr ⟨hz2M, ctx.IsQ_symm (Finset.mem_filter.mp hm2).2⟩⟩
          rw [if_pos hm2]; unfold Sv; have := Finset.card_erase_add_one hz_in; omega
        · have hz_not : z₂ ∉ (ctx.Qnbrs v).erase z₁ := fun h ↦ hm2
            (Finset.mem_filter.mpr ⟨hvM, ctx.IsQ_symm (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2⟩)
          rw [if_neg hm2]; unfold Sv; rw [Finset.erase_eq_of_notMem hz_not]; omega
      unfold degQ; omega
    have h := ctx.degBot_of_Sgood hvM (hM''_pg v hv).1 (hM''_pg v hv).2.1 Sv hSv_sub hSv_adj
    have h2_le : (Sv.filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
        p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card ≤
        ((ctx.Qnbrs v ∩ M'').filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
        p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card +
        (if v ∈ ctx.Qnbrs x₁ ∩ ow_M'' z₁ then 1 else 0) +
        (if v ∈ ctx.Qnbrs x₂ ∩ ow_M'' z₂ then 1 else 0) := by
      let F := Sv.filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
        p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)
      let G1 := (ctx.Qnbrs v ∩ M'').filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
        p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)
      let E1 : Finset α := if v ∈ ctx.Qnbrs x₁ ∩ ow_M'' z₁ then {x₁} else ∅
      let E2 : Finset α := if v ∈ ctx.Qnbrs x₂ ∩ ow_M'' z₂ then {x₂} else ∅
      have hsub : F ⊆ G1 ∪ E1 ∪ E2 := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxSv, hvy, hryv, hrvy⟩
        have hx1 := Finset.mem_erase.mp hxSv
        have hx2 := Finset.mem_erase.mp hx1.2
        have hxQ := hx2.2
        have hxM := (Finset.mem_filter.mp hxQ).1
        by_cases hxx1 : x = x₁
        · rw [hxx1, hmx1] at hvy hryv hrvy
          rw [hxx1] at hxQ
          have hmem1 : v ∈ ctx.Qnbrs x₁ ∩ ow_M'' z₁ := Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨hvM, ctx.IsQ_symm (Finset.mem_filter.mp hxQ).2⟩,
             Finset.mem_filter.mpr ⟨hv, hvy.symm, hryv, hrvy⟩⟩
          exact Finset.mem_union_left E2 (Finset.mem_union_right G1 (by simp [E1, hmem1, hxx1]))
        · by_cases hxx2 : x = x₂
          · rw [hxx2, hmx2] at hvy hryv hrvy
            rw [hxx2] at hxQ
            have hmem2 : v ∈ ctx.Qnbrs x₂ ∩ ow_M'' z₂ := Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨hvM, ctx.IsQ_symm (Finset.mem_filter.mp hxQ).2⟩,
               Finset.mem_filter.mpr ⟨hv, hvy.symm, hryv, hrvy⟩⟩
            exact Finset.mem_union_right (G1 ∪ E1) (by simp [E2, hmem2, hxx2])
          · exact Finset.mem_union_left E2 (Finset.mem_union_left E1
              (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
                ⟨hxQ, (hM''_mem x).2 ⟨hxM, hx2.1, hxx1, hx1.1, hxx2⟩⟩, hvy, hryv, hrvy⟩))
      have hE1 : E1.card = if v ∈ ctx.Qnbrs x₁ ∩ ow_M'' z₁ then 1 else 0 := by dsimp only [E1]; split_ifs <;> simp
      have hE2 : E2.card = if v ∈ ctx.Qnbrs x₂ ∩ ow_M'' z₂ then 1 else 0 := by dsimp only [E2]; split_ifs <;> simp
      have hle := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      change F.card ≤ G1.card + _ + _
      omega
    omega
  have hsum_bot := Finset.sum_le_sum hbot_v
  simp_rw [Finset.sum_add_distrib] at hsum_bot
  have hsum_sub : ∀ T : Finset α, T ⊆ M'' → (∑ v ∈ M'', if v ∈ T then 1 else 0) = T.card := by
    intro T hT; rw [← Finset.card_filter]; congr 1; ext v
    simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT h, h⟩⟩
  have hsub_qow : ∀ u w : α, ctx.Qnbrs u ∩ ow_M'' w ⊆ M'' := fun _ _ ↦
    Finset.inter_subset_right.trans (Finset.filter_subset _ _)
  rw [hsum_ind z₁, hsum_ind z₂,
    hsum_sub _ (hsub_qow x₁ z₁), hsum_sub _ (hsub_qow x₂ z₂)] at hsum_bot
  dsimp only [ow_M''] at hsum_bot
  have hinv := ctx.two_mul_sum_IP_le M'' hM''_sub hM''_mate hM''_pg2
  omega

private lemma two_mul_add_two_mul_le {u1 u2 c1 c2 t1 t2 m : ℕ}
    (h : u1 + u2 ≤ m) (h1 : u1 + c1 = t1 + t1) (h2 : u2 + c2 = t2 + t2) :
    2 * t1 + 2 * t2 ≤ m + c1 + c2 := by omega

/-- Pure arithmetic closure for `elim_Z2_nonmates` (`g = 0`, `4 ≤ k ≤ 7`). -/
private lemma z2_g0_arith {k sumM botM botS4 qS4 rd : ℕ}
    (hk4 : 4 ≤ k) (hk7 : k ≤ 7)
    (hdc : 6 * k - 6 + (botM + botS4) = sumM + 0 + qS4 + 2 * rd)
    (hsum : sumM ≤ (if k = 7 then 30 else if k = 6 then 16 else if k = 5 then 6 else 0) + 0 + 0)
    (htwo : sumM + 0 + 0 ≤ 2 * botM + 0 + 0 + 2 * (0 + 0))
    (hqS4 : qS4 ≤ 8) (hrd : rd ≤ 4) : False := by
  rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl <;>
    split_ifs at hsum <;> omega

/-- Pure arithmetic closure for `elim_Z2_nonmates` (`g = 1`, `4 ≤ k ≤ 7`). -/
private lemma z2_g1_arith
    {k t2 q12 q21 qxx sumM botM botS4 bz1 bx1 bz2 bx2 o2 w1 w2 c2 dz2 rd : ℕ}
    (hk4 : 4 ≤ k) (hk7 : k ≤ 7)
    (hdc : 6 * k - 6 + (botM + botS4) =
      sumM + 2 * t2 + ((0 + q12) + (q21 + qxx) + (0 + q21) + (q12 + qxx)) + 2 * rd)
    (hsum : sumM ≤ (if k = 7 then 30 else if k = 6 then 16 else if k = 5 then 6 else 0) + 0 + t2)
    (htwo : sumM + 0 + t2 ≤ 2 * botM + 0 + t2 + 2 * (0 + o2))
    (hzb2 : t2 + c2 + o2 ≤ t2 + bz2 + w1 + w2)
    (hbz : botS4 = bz1 + bx1 + bz2 + bx2)
    (htz2 : t2 + (0 + q21) = dz2) (hdz2 : dz2 ≤ k - 3)
    (hq_excl : q21 + w2 ≤ 1) (hw1 : w1 ≤ 1) (hqxx : qxx ≤ 1) (hq12 : q12 ≤ 1)
    (hrd : rd ≤ 2) : False := by
  rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl <;>
    split_ifs at hsum <;> omega

/-- Pure arithmetic closure for `elim_Z2_nonmates` (`g = 2`, `k ∈ {4, 5}`). -/
private lemma z2_g2_low_arith {k t1 t2 qzz q12 qxx sumM botM botS4 dz1 dz2 : ℕ}
    (hk4 : 4 ≤ k) (hk5 : k ≤ 5)
    (hdc : 6 * k - 6 + (botM + botS4) =
      sumM + 2 * (t1 + t2) + ((qzz + q12) + (q12 + qxx) + (qzz + q12) + (q12 + qxx)) + 2 * 0)
    (hsum : sumM ≤ (if k = 7 then 30 else if k = 6 then 16 else if k = 5 then 6 else 0) + t1 + t2)
    (htz1 : t1 + (qzz + q12) = dz1) (hdz1 : dz1 ≤ k - 3)
    (htz2 : t2 + (qzz + q12) = dz2) (hdz2 : dz2 ≤ k - 3)
    (hqxx : qxx ≤ 1) : False := by
  rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl <;> split_ifs at hsum <;> omega

/-- Pure arithmetic closure for `elim_Z2_nonmates` (`g = 2`, `k ∈ {6, 7}`):
- `qxx + q12 ≥ 1`: `72 ≤ 68` (`k = 7`) and `60 ≤ 44` (`k = 6`);
- `qxx = q12 = qzz = 0` with disjoint `A₁ ∪ B₁`, `A₂ ∪ B₂`: `72 ≤ 60` (`k = 7`) and `60 ≤ 40` (`k = 6`). -/
private lemma z2_g2_arith
    {k t1 t2 qzz q12 qxx sumM botM botS4 bz1 bx1 bz2 bx2 o1 o2 w1 w2 c1 c2 dz1 dz2 : ℕ}
    (hk : k = 6 ∨ k = 7)
    (hdc : 6 * k - 6 + (botM + botS4) =
      sumM + 2 * (t1 + t2) + ((qzz + q12) + (q12 + qxx) + (qzz + q12) + (q12 + qxx)) + 2 * 0)
    (hsum : sumM ≤ (if k = 7 then 30 else 16) + t1 + t2)
    (htwo : sumM + t1 + t2 ≤ 2 * botM + t1 + t2 + 2 * (o1 + o2))
    (hzb1 : t1 + q12 + c1 + o1 ≤ t1 + bz1 + w1 + 0)
    (hzb2 : t2 + q12 + c2 + o2 ≤ t2 + bz2 + w2 + 0)
    (hbz : botS4 = bz1 + bx1 + bz2 + bx2)
    (hzz : w1 + w2 + qzz ≤ 1)
    (htz1 : t1 + (qzz + q12) = dz1) (hdz1 : dz1 ≤ k - 3)
    (htz2 : t2 + (qzz + q12) = dz2) (hdz2 : dz2 ≤ k - 3)
    (htx1 : t1 + (q12 + qxx) ≤ k - 3) (htx2 : t2 + (q12 + qxx) ≤ k - 3)
    (hqzz : qzz ≤ qxx) (hqxx : qxx ≤ 1) (hq12 : q12 ≤ 1)
    (hcase : 1 ≤ qxx + q12 ∨ (qzz = 0 ∧ q12 = 0 ∧ qxx = 0 ∧ 2 * t1 + 2 * t2 ≤ 2 * k - 4 + c1 + c2)) :
    False := by
  rcases hk with rfl | rfl <;> split_ifs at hsum <;>
    rcases hcase with h | ⟨rfl, rfl, rfl, hdisj⟩ <;> omega

/-- Case `|Z| = 2`, non-mates (`z₁, z₂ ∈ Z`, `μ₀(z₁) ≠ z₂`). -/
private lemma elim_Z2_nonmates (ctx : K3K1Ctx G p k) (hk7 : k ≤ 7) {z₁ z₂ : α}
    (hZ : ctx.Z = {z₁, z₂}) (hz12 : z₁ ≠ z₂) (hnm : ctx.μ₀.val z₁ ≠ z₂) : False := by
  wlog hsym : p.rank (ctx.μ₀.val z₂) ctx.d ≤ k → p.rank (ctx.μ₀.val z₁) ctx.d ≤ k generalizing z₁ z₂
  · push_neg at hsym
    exact this (hZ.trans (Finset.pair_comm z₁ z₂)) hz12.symm
      (fun h ↦ hnm (by rw [← h, ctx.μ₀.2 z₂])) (fun _ ↦ hsym.1)
  obtain ⟨hz1M, hz2M, hall4⟩ := ctx.eU_eq_four_of_Z2 hZ hz12
  let x₁ := ctx.μ₀.val z₁
  let x₂ := ctx.μ₀.val z₂
  have hx1M : x₁ ∈ ctx.M := ctx.mate_mem_M hz1M
  have hx2M : x₂ ∈ ctx.M := ctx.mate_mem_M hz2M
  have hmx1 : ctx.μ₀.val x₁ = z₁ := ctx.μ₀.2 z₁
  have hmx2 : ctx.μ₀.val x₂ = z₂ := ctx.μ₀.2 z₂
  have hz1x1 : z₁ ≠ x₁ := (Finset.mem_filter.mp hz1M).2.symm
  have hz2x2 : z₂ ≠ x₂ := (Finset.mem_filter.mp hz2M).2.symm
  have hx1z2 : x₁ ≠ z₂ := hnm
  have hz1x2 : z₁ ≠ x₂ := fun h ↦ hx1z2 (by dsimp only [x₁]; rw [h, hmx2])
  have hx1x2 : x₁ ≠ x₂ := fun h ↦ hz12 (by have := ctx.μ₀.2 z₁; change ctx.μ₀.val x₁ = z₁ at this; rw [h, hmx2] at this; exact this.symm)
  have hx1_4 := hall4 x₁ hx1M hz1x1.symm hx1z2
  have hx2_4 := hall4 x₂ hx2M hz1x2.symm hz2x2.symm
  -- Immediate kill for `k = 2`: `eU x₁ = 4 ≤ 2k - 1 = 3` is impossible!
  have hk2 := ctx.hk
  have hk_ge3 : 3 ≤ k := by have := ctx.eU_le_twoK_sub_one hx1M; omega
  let S4 : Finset α := {z₁, x₁, z₂, x₂}
  have hS4_sub : S4 ⊆ ctx.M := by
    intro v hv; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hS4_card : S4.card = 4 := by
    simp [S4, Finset.card_insert_of_notMem, hz1x1, hz12, hz1x2, hx1z2, hx1x2, hz2x2]
  let M'' : Finset α := ctx.M \ S4
  have hM''_card : M''.card = 2 * k - 4 := by
    rw [Finset.card_sdiff_of_subset hS4_sub, ctx.card_M, hS4_card]
  have hM''_mem : ∀ v, v ∈ M'' ↔ v ∈ ctx.M ∧ v ≠ z₁ ∧ v ≠ x₁ ∧ v ≠ z₂ ∧ v ≠ x₂ := by
    intro v; simp only [M'', S4, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hM''_mate : ∀ v ∈ M'', ctx.μ₀.val v ∈ M'' := by
    intro v hv
    rcases (hM''_mem v).1 hv with ⟨hvM, h1, h2, h3, h4⟩
    refine (hM''_mem _).2 ⟨ctx.mate_mem_M hvM, ?_, ?_, ?_, ?_⟩
    · intro h; exact h2 (by have := ctx.μ₀.2 v; rw [h] at this; exact this.symm)
    · intro h; exact h1 (by have := ctx.μ₀.2 v; rw [h, hmx1] at this; exact this.symm)
    · intro h; exact h4 (by have := ctx.μ₀.2 v; rw [h] at this; exact this.symm)
    · intro h; exact h3 (by have := ctx.μ₀.2 v; rw [h, hmx2] at this; exact this.symm)
  have hM''_pg : ∀ v ∈ M'', ctx.adjB v ∧ ctx.adjB (ctx.μ₀.val v) ∧ ctx.eU v = 4 := by
    intro v hv
    have hv1 := (hM''_mem v).1 hv
    have hv' := (hM''_mem _).1 (hM''_mate v hv)
    exact ⟨(hall4 v hv1.1 hv1.2.1 hv1.2.2.2.1).1, (hall4 _ hv'.1 hv'.2.1 hv'.2.2.2.1).1,
      (hall4 v hv1.1 hv1.2.1 hv1.2.2.2.1).2⟩
  -- Immediate kill for `k = 3`: `M''` is nonempty (`|M''| = 2`), so any `v ∈ M''` gives `4 = eU v ≤ 3`!
  have hk_ge4 : 4 ≤ k := by
    by_contra hlt
    have hk3 : k = 3 := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hM''_card]; omega : 0 < M''.card)
    have hvM := ((hM''_mem v).1 hv).1
    have hpg := hM''_pg v hv
    have hnRd := ctx.not_Rd_of_adjB_pair hvM hpg.1 hpg.2.1
    have := ctx.eU_le_k_of_not_Rd hvM hnRd
    omega
  -- Now `k ∈ {4, 5}`!
  have hRd_sub : ctx.Rd ⊆ S4 := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvM, hrvd⟩
    by_contra hvS4
    have hvM'' : v ∈ M'' := Finset.mem_sdiff.mpr ⟨hvM, hvS4⟩
    have := ctx.not_Rd_of_adjB_pair hvM (hM''_pg v hvM'').1 (hM''_pg v hvM'').2.1
    omega
  have hsum_split : (∑ v ∈ ctx.M, ctx.degQ v) =
      (∑ v ∈ M'', ctx.degQ v) + (∑ v ∈ S4, (ctx.Qnbrs v ∩ M'').card) +
      (∑ v ∈ S4, (ctx.Qnbrs v ∩ S4).card) := by
    have h1 : (∑ v ∈ ctx.M, ctx.degQ v) = (∑ v ∈ M'', ctx.degQ v) + (∑ v ∈ S4, ctx.degQ v) := by
      rw [Finset.sum_sdiff hS4_sub]
    have h2 : ∀ v ∈ S4, ctx.degQ v = (ctx.Qnbrs v ∩ M'').card + (ctx.Qnbrs v ∩ S4).card := by
      intro v _
      have hdisj : Disjoint (ctx.Qnbrs v ∩ M'') (ctx.Qnbrs v ∩ S4) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).2 (Finset.mem_inter.mp hw2).2
      have hun : (ctx.Qnbrs v ∩ M'') ∪ (ctx.Qnbrs v ∩ S4) = ctx.Qnbrs v := by
        rw [← Finset.inter_union_distrib_left, Finset.sdiff_union_of_subset hS4_sub]
        exact Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
      rw [← Finset.card_union_of_disjoint hdisj, hun]; rfl
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, add_assoc]
  have hS4_sum : ∀ f : α → ℕ, (∑ v ∈ S4, f v) = f z₁ + f x₁ + f z₂ + f x₂ := by
    intro f
    simp [S4, Finset.sum_insert, hz1x1, hz12, hz1x2, hx1z2, hx1x2, hz2x2, add_assoc]
  -- Helper properties for each pair `(zi, xi)`:
  have hpair_good : ∀ (zi xi : α), zi ∈ ctx.M → xi = ctx.μ₀.val zi → ctx.adjB xi → ctx.eU xi = 4 →
      k < p.rank xi ctx.d →
      k < p.rank zi ctx.d ∧ ctx.degQ zi ≤ k - 3 ∧
      (ctx.Qnbrs xi ∩ M'').card = (ctx.Qnbrs zi ∩ M'').card := by
    intro zi xi hziM hxi hxiB hxi4 hxinRd
    have hznRd : k < p.rank zi ctx.d := by
      by_contra hle; push_neg at hle
      have := (ctx.Rd_mate hziM hle (hxi ▸ hxiB)).1; rw [← hxi] at this; omega
    obtain ⟨hz_to_x, hdeg_le⟩ := ctx.Z_mateGood_degQ_bound hziM (hxi ▸ hxiB) (hxi ▸ hxinRd)
    rw [← hxi] at hz_to_x hdeg_le
    have hdeg_k3 : ctx.degQ zi ≤ k - 3 := by rcases hdeg_le with h | h <;> omega
    have hcard_eq : (ctx.Qnbrs xi ∩ M'').card = (ctx.Qnbrs zi ∩ M'').card := by
      apply le_antisymm
      · have hsub : (ctx.Qnbrs xi ∩ M'').image ctx.μ₀.val ⊆ ctx.Qnbrs zi ∩ M'' := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨q, hq, rfl⟩
          rcases Finset.mem_inter.mp hq with ⟨hqQ, hqM''⟩
          have hq_isQ : ctx.IsQ xi q := (Finset.mem_filter.mp hqQ).2
          have hq'M'' := hM''_mate q hqM''
          have hq'nRd := ctx.not_Rd_of_adjB_pair ((hM''_mem _).1 hq'M'').1
            (hM''_pg _ hq'M'').1 (hM''_pg _ hq'M'').2.1
          obtain ⟨hq', _, _⟩ := ctx.Q_mate (ctx.IsQ_symm hq_isQ) (hM''_pg _ hq'M'').1 hq'nRd
          have hmxi : ctx.μ₀.val xi = zi := by rw [hxi, ctx.μ₀.2 zi]
          rw [hmxi] at hq'
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
            ⟨((hM''_mem _).1 hq'M'').1, ctx.IsQ_symm hq'⟩, hq'M''⟩
        calc (ctx.Qnbrs xi ∩ M'').card = ((ctx.Qnbrs xi ∩ M'').image ctx.μ₀.val).card :=
              (Finset.card_image_of_injective _ ctx.μ₀.1.injective).symm
          _ ≤ (ctx.Qnbrs zi ∩ M'').card := Finset.card_le_card hsub
      · have hsub : (ctx.Qnbrs zi ∩ M'').image ctx.μ₀.val ⊆ ctx.Qnbrs xi ∩ M'' := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨q, hq, rfl⟩
          rcases Finset.mem_inter.mp hq with ⟨hqQ, hqM''⟩
          exact Finset.mem_inter.mpr ⟨hz_to_x q hqQ, hM''_mate q hqM''⟩
        calc (ctx.Qnbrs zi ∩ M'').card = ((ctx.Qnbrs zi ∩ M'').image ctx.μ₀.val).card :=
              (Finset.card_image_of_injective _ ctx.μ₀.1.injective).symm
          _ ≤ (ctx.Qnbrs xi ∩ M'').card := Finset.card_le_card hsub
    exact ⟨hznRd, hdeg_k3, hcard_eq⟩
  have hpair_bad_zero : ∀ (zi xi : α), zi ∈ ctx.M → xi = ctx.μ₀.val zi → p.rank xi ctx.d ≤ k →
      (ctx.Qnbrs zi ∩ M'').card = 0 ∧ (ctx.Qnbrs xi ∩ M'').card = 0 := by
    intro zi xi hziM hxi hxiRd
    have hxiM : xi ∈ ctx.M := hxi ▸ ctx.mate_mem_M hziM
    have hmxi : ctx.μ₀.val xi = zi := by rw [hxi, ctx.μ₀.2 zi]
    constructor
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvQ, hvM''⟩
      have hzi_in : zi ∈ ctx.Qnbrs v :=
        Finset.mem_filter.mpr ⟨hziM, ctx.IsQ_symm (Finset.mem_filter.mp hvQ).2⟩
      have := ((ctx.pureGood_props ((hM''_mem v).1 hvM'').1
        (hM''_pg v hvM'').1 (hM''_pg v hvM'').2.1).1 zi hzi_in).2.1
      rw [← hxi] at this; omega
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvQ, hvM''⟩
      have hxi_in : xi ∈ ctx.Qnbrs v :=
        Finset.mem_filter.mpr ⟨hxiM, ctx.IsQ_symm (Finset.mem_filter.mp hvQ).2⟩
      have := ((ctx.pureGood_props ((hM''_mem v).1 hvM'').1
        (hM''_pg v hvM'').1 (hM''_pg v hvM'').2.1).1 xi hxi_in).1
      omega
  -- For any `v ∈ M''`: `degQ v ≤ (k - 4) + 1_{v ∈ Qnbrs z₁} + 1_{v ∈ Qnbrs z₂}`.
  have hM''_sum_bound : (∑ v ∈ M'', ctx.degQ v) ≤
      (2 * k - 4) * (k - 4) + (ctx.Qnbrs z₁ ∩ M'').card + (ctx.Qnbrs z₂ ∩ M'').card := by
    have hle : ∀ v ∈ M'', ctx.degQ v ≤ (k - 4) +
        (if v ∈ ctx.Qnbrs z₁ then 1 else 0) + (if v ∈ ctx.Qnbrs z₂ then 1 else 0) := by
      intro v hv
      have hpg := ctx.pureGood_props ((hM''_mem v).1 hv).1 (hM''_pg v hv).1 (hM''_pg v hv).2.1
      have heU4 := (hM''_pg v hv).2.2
      by_cases h1 : v ∈ ctx.Qnbrs z₁
      · rw [if_pos h1]; rcases hpg.2.2.1 with h | h <;> omega
      · by_cases h2 : v ∈ ctx.Qnbrs z₂
        · rw [if_neg h1, if_pos h2]; rcases hpg.2.2.1 with h | h <;> omega
        · rw [if_neg h1, if_neg h2]
          have hallq : ∀ q ∈ ctx.Qnbrs v, ctx.adjB q := by
            intro q hq
            have hqM := (Finset.mem_filter.mp hq).1
            refine (hall4 q hqM ?_ ?_).1
            · rintro rfl; exact h1 (Finset.mem_filter.mpr
                ⟨((hM''_mem v).1 hv).1, ctx.IsQ_symm (Finset.mem_filter.mp hq).2⟩)
            · rintro rfl; exact h2 (Finset.mem_filter.mpr
                ⟨((hM''_mem v).1 hv).1, ctx.IsQ_symm (Finset.mem_filter.mp hq).2⟩)
          rcases hpg.2.2.2 hallq with h | h <;> omega
    have hsum := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hM''_card, smul_eq_mul] at hsum
    have hc1 : (∑ v ∈ M'', if v ∈ ctx.Qnbrs z₁ then 1 else 0) = (ctx.Qnbrs z₁ ∩ M'').card := by
      rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
    have hc2 : (∑ v ∈ M'', if v ∈ ctx.Qnbrs z₂ then 1 else 0) = (ctx.Qnbrs z₂ ∩ M'').card := by
      rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hc1, hc2] at hsum; exact hsum
  -- Partition and `degBot` bookkeeping on `M''` vs `S4`.
  have hS4_disj : Disjoint M'' S4 :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 h2
  have hS4_un : M'' ∪ S4 = ctx.M := Finset.sdiff_union_of_subset hS4_sub
  have hM''_sub : M'' ⊆ ctx.M := Finset.sdiff_subset
  let ow_M'' (u : α) : Finset α := M''.filter fun v ↦ G.Adj u v ∧ p.rank u v ≤ k ∧ k < p.rank v u
  have hM''_two_bot :
      (∑ v ∈ M'', ctx.degQ v) + (ctx.Qnbrs x₁ ∩ M'').card + (ctx.Qnbrs x₂ ∩ M'').card ≤
      2 * (∑ v ∈ M'', ctx.degBot v) + (ctx.Qnbrs z₁ ∩ M'').card + (ctx.Qnbrs z₂ ∩ M'').card +
      2 * ((ctx.Qnbrs x₁ ∩ ow_M'' z₁).card + (ctx.Qnbrs x₂ ∩ ow_M'' z₂).card) :=
    ctx.z2_M''_two_bot S4 M'' hz1M hz2M hz12 hmx1 hmx2 hall4
      hS4_sub hS4_disj hS4_un hM''_sub hM''_mem hM''_mate hM''_pg hS4_sum
  have hdc := ctx.double_count
  have hdc_bot := ctx.double_count_bot
  have hbot_split : (∑ v ∈ ctx.M, ctx.degBot v) =
      (∑ v ∈ M'', ctx.degBot v) + ∑ v ∈ S4, ctx.degBot v := (Finset.sum_sdiff hS4_sub).symm
  rw [hsum_split] at hdc hdc_bot
  rw [hbot_split] at hdc_bot
  have hz1Z : z₁ ∈ ctx.Z := hZ ▸ by simp
  have hz2Z : z₂ ∈ ctx.Z := hZ ▸ by simp
  have hz1_notB : ¬ctx.adjB z₁ := (Finset.mem_filter.mp hz1Z).2
  have hz2_notB : ¬ctx.adjB z₂ := (Finset.mem_filter.mp hz2Z).2
  have hS4_mem : ∀ w ∈ S4, w = z₁ ∨ w = x₁ ∨ w = z₂ ∨ w = x₂ := fun w hw ↦ by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hw; exact hw
  have hS4_Q_card : ∀ u w₁ w₂ : α, u ∈ S4 → w₁ ∈ S4 → w₂ ∈ S4 → w₁ ≠ w₂ →
      ctx.μ₀.val u ≠ w₁ → ctx.μ₀.val u ≠ w₂ →
      (∀ w ∈ S4, w = u ∨ w = ctx.μ₀.val u ∨ w = w₁ ∨ w = w₂) →
      (ctx.Qnbrs u ∩ S4).card = (if ctx.IsQ u w₁ then 1 else 0) + (if ctx.IsQ u w₂ then 1 else 0) := by
    intro u w₁ w₂ _ hw1S hw2S hw12 _ _ hall
    have heq : ctx.Qnbrs u ∩ S4 = ({w₁, w₂} : Finset α).filter (ctx.IsQ u) := by
      ext w; simp only [Finset.mem_inter, Finset.mem_filter, Qnbrs, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hq⟩, hwS⟩
        rcases hall w hwS with rfl | hmu | rfl | rfl
        · exact absurd hq.2.2.2.1 (G.loopless _)
        · exact absurd hmu.symm hq.2.2.1
        · exact ⟨Or.inl rfl, hq⟩
        · exact ⟨Or.inr rfl, hq⟩
      · rintro ⟨rfl | rfl, hq⟩
        · exact ⟨⟨hS4_sub hw1S, hq⟩, hw1S⟩
        · exact ⟨⟨hS4_sub hw2S, hq⟩, hw2S⟩
    rw [heq, Finset.card_filter, Finset.sum_pair hw12]
  have hIsQ_iff : ∀ u v : α, ctx.IsQ v u ↔ ctx.IsQ u v := fun u v ↦ ⟨ctx.IsQ_symm, ctx.IsQ_symm⟩
  -- Shared `degBot_at_Z` consequence for a `Z`-vertex `zi` whose mate `xi ∉ R_d`.
  have hZ_bot_bound : ∀ (zi xi zj xj : α), zi ∈ ctx.M → ¬ctx.adjB zi →
      xi = ctx.μ₀.val zi → ctx.adjB xi → k < p.rank xi ctx.d →
      zj ∈ ctx.M → ¬ctx.adjB zj → xj = ctx.μ₀.val zj → ctx.adjB xj →
      zj ≠ xj → (∀ w ∈ S4, w = zi ∨ w = xi ∨ w = zj ∨ w = xj) →
      ∀ (S : Finset α), ctx.Qnbrs zi ∩ M'' ⊆ S → S ⊆ ctx.Qnbrs zi →
      (∀ q ∈ S, q ∈ M'' ∨ q = xj) →
      (∀ q ∈ S, ctx.adjB q ∧ k < p.rank q ctx.d) →
      S.card + ((ctx.Qnbrs zi ∩ M'') ∩ (ctx.Qnbrs xi ∩ M'')).card +
        (ctx.Qnbrs xi ∩ ow_M'' zi).card ≤
      (ctx.Qnbrs xi ∩ M'').card + ctx.degBot zi +
        (if G.Adj zi zj ∧ p.rank zj zi ≤ k ∧ k < p.rank zi zj then 1 else 0) +
        (if p.rank xj ctx.d ≤ k ∧ G.Adj zi xj ∧ p.rank xj zi ≤ k ∧ k < p.rank zi xj then 1 else 0) :=
    fun _ _ _ _ hziM hziZ hxi hxiB hxinRd _ hzjZ hxj hxjB _ hS4_all S _ hS_Q hS_loc hS_good ↦
      ctx.z2_bot_bound S4 M'' rfl hM''_mate hM''_pg hziM hziZ hxi hxiB hxinRd hzjZ hxj hxjB
        hS4_all S hS_Q hS_loc hS_good
  have hz1S4 : z₁ ∈ S4 := Finset.mem_insert_self _ _
  have hx1S4 : x₁ ∈ S4 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hz2S4 : z₂ ∈ S4 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx2S4 : x₂ ∈ S4 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hmul_val : (2 * k - 4) * (k - 4) =
      if k = 7 then 30 else if k = 6 then 16 else if k = 5 then 6 else 0 := by
    rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with hk | hk | hk | hk <;> rw [hk] <;> rfl
  have hc_z1 := hS4_Q_card z₁ z₂ x₂ hz1S4 hz2S4 hx2S4 hz2x2 hx1z2 hx1x2 (fun w hw ↦ hS4_mem w hw)
  have hc_x1 := hS4_Q_card x₁ z₂ x₂ hx1S4 hz2S4 hx2S4 hz2x2
    (by rw [hmx1]; exact hz12) (by rw [hmx1]; exact hz1x2)
    (fun w hw ↦ by
      rcases hS4_mem w hw with h | h | h | h
      · exact Or.inr (Or.inl (h.trans hmx1.symm))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
  have hc_z2 := hS4_Q_card z₂ z₁ x₁ hz2S4 hz1S4 hx1S4 hz1x1 hz1x2.symm hx1x2.symm
    (fun w hw ↦ by
      rcases hS4_mem w hw with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
  have hc_x2 := hS4_Q_card x₂ z₁ x₁ hx2S4 hz1S4 hx1S4 hz1x1
    (by rw [hmx2]; exact hz12.symm) (by rw [hmx2]; exact hx1z2.symm)
    (fun w hw ↦ by
      rcases hS4_mem w hw with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl (h.trans hmx2.symm))
      · exact Or.inl h)
  simp only [hIsQ_iff z₁ z₂, hIsQ_iff z₁ x₂, hIsQ_iff x₁ z₂, hIsQ_iff x₁ x₂] at hc_z2 hc_x2
  have hqS_sum := hS4_sum (fun v ↦ (ctx.Qnbrs v ∩ S4).card)
  have hbot_S4_sum := hS4_sum ctx.degBot
  have hsplit_z : ∀ z ∈ S4, (ctx.Qnbrs z ∩ M'').card + (ctx.Qnbrs z ∩ S4).card = ctx.degQ z := by
    intro z _
    have hdisj : Disjoint (ctx.Qnbrs z ∩ M'') (ctx.Qnbrs z ∩ S4) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).2 (Finset.mem_inter.mp hw2).2
    have hQ_sub_M : ctx.Qnbrs z ⊆ ctx.M := Finset.filter_subset _ _
    have hun : (ctx.Qnbrs z ∩ M'') ∪ (ctx.Qnbrs z ∩ S4) = ctx.Qnbrs z := by
      rw [← Finset.inter_union_distrib_left, Finset.sdiff_union_of_subset hS4_sub]
      exact Finset.inter_eq_left.mpr hQ_sub_M
    rw [← Finset.card_union_of_disjoint hdisj, hun]; rfl
  by_cases h1 : p.rank x₁ ctx.d ≤ k <;> by_cases h2 : p.rank x₂ ctx.d ≤ k
  · -- `g = 0`: both `x₁, x₂ ∈ R_d`.
    have hRd_le4 : ctx.Rd.card ≤ 4 := (Finset.card_le_card hRd_sub).trans hS4_card.le
    obtain ⟨hb1z, hb1x⟩ := hpair_bad_zero z₁ x₁ hz1M rfl h1
    obtain ⟨hb2z, hb2x⟩ := hpair_bad_zero z₂ x₂ hz2M rfl h2
    have hS4_M'' : (∑ v ∈ S4, (ctx.Qnbrs v ∩ M'').card) = 0 := by
      rw [hS4_sum, hb1z, hb1x, hb2z, hb2x]
    have hS4_int : (∑ v ∈ S4, (ctx.Qnbrs v ∩ S4).card) ≤ 8 := by
      have h1_le : ∀ P : Prop, [Decidable P] → (if P then 1 else 0) ≤ 1 := fun P _ ↦ by split_ifs <;> omega
      rw [hqS_sum, hc_z1, hc_x1, hc_z2, hc_x2]
      have := h1_le (ctx.IsQ z₁ z₂); have := h1_le (ctx.IsQ z₁ x₂)
      have := h1_le (ctx.IsQ x₁ z₂); have := h1_le (ctx.IsQ x₁ x₂); omega
    rw [hS4_M''] at hdc_bot
    rw [hb1z, hb2z, hmul_val] at hM''_sum_bound
    have hqow1 : (ctx.Qnbrs x₁ ∩ ow_M'' z₁).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.inter_subset_inter_left (Finset.filter_subset _ _))).trans hb1x.le)
    have hqow2 : (ctx.Qnbrs x₂ ∩ ow_M'' z₂).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.inter_subset_inter_left (Finset.filter_subset _ _))).trans hb2x.le)
    rw [hb1z, hb1x, hb2z, hb2x, hqow1, hqow2] at hM''_two_bot
    exact z2_g0_arith hk_ge4 hk7 hdc_bot hM''_sum_bound hM''_two_bot hS4_int hRd_le4
  · -- `g = 1`: `x₁ ∈ R_d`, `x₂ ∉ R_d`.
    push_neg at h2
    obtain ⟨hz2nRd, hdeg_z2, hcard_x2⟩ := hpair_good z₂ x₂ hz2M rfl hx2_4.1 hx2_4.2 h2
    obtain ⟨hb1z, hb1x⟩ := hpair_bad_zero z₁ x₁ hz1M rfl h1
    have hRd_le2 : ctx.Rd.card ≤ 2 := by
      have hsub : ctx.Rd ⊆ {z₁, x₁} := by
        intro v hv
        have hvS := hRd_sub hv
        have hrvd := (Finset.mem_filter.mp hv).2
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hvS ⊢
        rcases hvS with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
        · omega
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hz1x1])
    have hsplit_z2 := hsplit_z z₂ hz2S4
    have hS4_M'' : (∑ v ∈ S4, (ctx.Qnbrs v ∩ M'').card) = 2 * (ctx.Qnbrs z₂ ∩ M'').card := by
      rw [hS4_sum, hb1z, hb1x, hcard_x2]; omega
    rw [hS4_M''] at hdc_bot
    rw [hb1z, hmul_val] at hM''_sum_bound
    have hqow1 : (ctx.Qnbrs x₁ ∩ ow_M'' z₁).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.card_le_card (Finset.inter_subset_inter_left (Finset.filter_subset _ _))).trans hb1x.le)
    have hzb2 := hZ_bot_bound z₂ x₂ z₁ x₁ hz2M hz2_notB rfl hx2_4.1 h2 hz1M hz1_notB rfl hx1_4.1 hz1x1
      (fun w hw ↦ by rcases hS4_mem w hw with h | h | h | h <;> simp [h])
      (ctx.Qnbrs z₂ ∩ M'') (Finset.Subset.refl _) Finset.inter_subset_left
      (fun q hq ↦ Or.inl (Finset.mem_inter.mp hq).2)
      (fun q hq ↦ by
        have hqM'' := (Finset.mem_inter.mp hq).2
        exact ⟨(hM''_pg q hqM'').1,
          ctx.not_Rd_of_adjB_pair ((hM''_mem q).1 hqM'').1 (hM''_pg q hqM'').1 (hM''_pg q hqM'').2.1⟩)
    have hnot_z1z2 : ¬ctx.IsQ z₁ z₂ := by
      intro hq12
      have hq1 : ctx.IsQ (ctx.μ₀.val x₁) z₂ := hmx1.symm ▸ hq12
      have hx2Rd : p.rank x₂ ctx.d ≤ k := (ctx.Rd_Q_killer hx1M h1 hq1 hx2_4.1).1
      omega
    have hq_excl : (if ctx.IsQ x₁ z₂ then 1 else 0) +
        (if p.rank x₁ ctx.d ≤ k ∧ G.Adj z₂ x₁ ∧ p.rank x₁ z₂ ≤ k ∧ k < p.rank z₂ x₁ then 1 else 0) ≤ 1 := by
      by_cases hq : ctx.IsQ x₁ z₂
      · rw [if_pos hq, if_neg (fun h ↦ by have := hq.2.2.2.2.2; omega)]
      · rw [if_neg hq]; split_ifs <;> omega
    have ho_le1 : (if G.Adj z₂ z₁ ∧ p.rank z₁ z₂ ≤ k ∧ k < p.rank z₂ z₁ then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have hqxx_le1 : (if ctx.IsQ x₁ x₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hq12_le1 : (if ctx.IsQ z₁ x₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    rw [hb1z, hb1x, hcard_x2, hqow1] at hM''_two_bot
    rw [hcard_x2] at hzb2
    rw [if_neg hnot_z1z2] at hc_z1 hc_z2
    rw [hqS_sum, hc_z1, hc_x1, hc_z2, hc_x2] at hdc_bot
    rw [hc_z2] at hsplit_z2
    exact z2_g1_arith hk_ge4 hk7 hdc_bot hM''_sum_bound hM''_two_bot hzb2 hbot_S4_sum
      hsplit_z2 hdeg_z2 hq_excl ho_le1 hqxx_le1 hq12_le1 hRd_le2
  · -- `g = 1`: `x₁ ∉ R_d`, `x₂ ∈ R_d` — ruled out by `hsym`.
    exact absurd (hsym h2) h1
  · -- `g = 2`: both `x₁, x₂ ∉ R_d` (`R_d = ∅`).
    push_neg at h1 h2
    obtain ⟨hz1nRd, hdeg_z1, hcard_x1⟩ := hpair_good z₁ x₁ hz1M rfl hx1_4.1 hx1_4.2 h1
    obtain ⟨hz2nRd, hdeg_z2, hcard_x2⟩ := hpair_good z₂ x₂ hz2M rfl hx2_4.1 hx2_4.2 h2
    have hRd0 : ctx.Rd.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hvS := hRd_sub hv
      have hrvd := (Finset.mem_filter.mp hv).2
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with rfl | rfl | rfl | rfl <;> omega
    have htz1 := hsplit_z z₁ hz1S4
    have htz2 := hsplit_z z₂ hz2S4
    have hS4_M'' : (∑ v ∈ S4, (ctx.Qnbrs v ∩ M'').card) =
        2 * ((ctx.Qnbrs z₁ ∩ M'').card + (ctx.Qnbrs z₂ ∩ M'').card) := by
      rw [hS4_sum, hcard_x1, hcard_x2]; omega
    rw [hRd0, hS4_M''] at hdc hdc_bot
    rw [hmul_val] at hM''_sum_bound
    have hq_12_iff : ctx.IsQ z₁ x₂ ↔ ctx.IsQ x₁ z₂ := by
      constructor
      · intro hq
        obtain ⟨hq', _, _⟩ := ctx.Q_mate hq hx1_4.1 h1
        rwa [hmx2] at hq'
      · intro hq
        obtain ⟨hq', _, _⟩ := ctx.Q_mate (ctx.IsQ_symm hq) hx2_4.1 h2
        rw [hmx1] at hq'; exact ctx.IsQ_symm hq'
    have hq_zz_imp_xx : ctx.IsQ z₁ z₂ → ctx.IsQ x₁ x₂ := fun hq ↦ (ctx.Q_mate hq hx1_4.1 h1).1
    have hq_12_eq : (if ctx.IsQ x₁ z₂ then 1 else 0) = (if ctx.IsQ z₁ x₂ then 1 else 0) := by
      by_cases hq : ctx.IsQ z₁ x₂
      · rw [if_pos hq, if_pos (hq_12_iff.1 hq)]
      · rw [if_neg hq, if_neg (fun h ↦ hq (hq_12_iff.2 h))]
    have hq_zz_le_xx : (if ctx.IsQ z₁ z₂ then 1 else 0) ≤ (if ctx.IsQ x₁ x₂ then 1 else 0) := by
      by_cases hq : ctx.IsQ z₁ z₂
      · rw [if_pos hq, if_pos (hq_zz_imp_xx hq)]
      · rw [if_neg hq]; exact Nat.zero_le _
    by_cases hk_hi : k = 6 ∨ k = 7
    · have htx1 := hsplit_z x₁ hx1S4
      have htx2 := hsplit_z x₂ hx2S4
      have hle_k3 : ∀ (a b c d : ℕ), a + b = d → d + 4 ≤ k + 1 → a + b ≤ k - 3 := by omega
      have hle_zero : ∀ (a b c : ℕ), a = 0 → b ≤ 1 → c ≤ 1 → a + (b + c) ≤ k - 3 := by
        intro a b c ha hb hc; rcases hk_hi with hk6 | hk7 <;> omega
      have h1_le : ∀ (P : Prop) [Decidable P], (if P then 1 else 0) ≤ 1 := fun P _ ↦ by
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le 1
      have hx1_deg : (ctx.Qnbrs x₁ ∩ M'').card + (ctx.Qnbrs x₁ ∩ S4).card ≤ k - 3 := by
        by_cases ht0 : (ctx.Qnbrs x₁ ∩ M'').card = 0
        · rw [hc_x1]; exact hle_zero _ _ _ ht0 (h1_le _) (h1_le _)
        · obtain ⟨q₀', hq₀'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ht0)
          rcases Finset.mem_inter.mp hq₀' with ⟨hq₀'Q, hq₀'M''⟩
          have hle := ctx.degQ_add_eU_le_of_Qnbr_pg hx1M hx1_4.1 hq₀'Q
            (hM''_pg q₀' hq₀'M'').1 (hM''_pg q₀' hq₀'M'').2.1
          rw [hx1_4.2] at hle
          exact hle_k3 _ _ 0 _ htx1 hle
      have hx2_deg : (ctx.Qnbrs x₂ ∩ M'').card + (ctx.Qnbrs x₂ ∩ S4).card ≤ k - 3 := by
        by_cases ht0 : (ctx.Qnbrs x₂ ∩ M'').card = 0
        · rw [hc_x2]; exact hle_zero _ _ _ ht0 (h1_le _) (h1_le _)
        · obtain ⟨q₀', hq₀'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ht0)
          rcases Finset.mem_inter.mp hq₀' with ⟨hq₀'Q, hq₀'M''⟩
          have hle := ctx.degQ_add_eU_le_of_Qnbr_pg hx2M hx2_4.1 hq₀'Q
            (hM''_pg q₀' hq₀'M'').1 (hM''_pg q₀' hq₀'M'').2.1
          rw [hx2_4.2] at hle
          exact hle_k3 _ _ 0 _ htx2 hle
      let S₁ : Finset α := (ctx.Qnbrs z₁ ∩ M'') ∪ (if ctx.IsQ z₁ x₂ then {x₂} else ∅)
      have hS₁_card : S₁.card = (ctx.Qnbrs z₁ ∩ M'').card + if ctx.IsQ z₁ x₂ then 1 else 0 := by
        dsimp only [S₁]; split_ifs with hq
        · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr fun h ↦
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (by simp [S4])), Finset.card_singleton]
        · rw [Finset.union_empty, add_zero]
      have hzb1 := hZ_bot_bound z₁ x₁ z₂ x₂ hz1M hz1_notB rfl hx1_4.1 h1 hz2M hz2_notB rfl hx2_4.1 hz2x2
        (fun w hw ↦ hS4_mem w hw) S₁ Finset.subset_union_left
        (fun q hq ↦ by
          rcases Finset.mem_union.mp hq with h | h
          · exact (Finset.mem_inter.mp h).1
          · split_ifs at h with hq12
            · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨hx2M, hq12⟩
            · exact absurd h (Finset.notMem_empty _))
        (fun q hq ↦ by
          rcases Finset.mem_union.mp hq with h | h
          · exact Or.inl (Finset.mem_inter.mp h).2
          · split_ifs at h with hq12
            · exact Or.inr (Finset.mem_singleton.mp h)
            · exact absurd h (Finset.notMem_empty _))
        (fun q hq ↦ by
          rcases Finset.mem_union.mp hq with h | h
          · have hqM'' := (Finset.mem_inter.mp h).2
            exact ⟨(hM''_pg q hqM'').1,
              ctx.not_Rd_of_adjB_pair ((hM''_mem q).1 hqM'').1 (hM''_pg q hqM'').1 (hM''_pg q hqM'').2.1⟩
          · split_ifs at h with hq12
            · rw [Finset.mem_singleton.mp h]; exact ⟨hx2_4.1, h2⟩
            · exact absurd h (Finset.notMem_empty _))
      let S₂ : Finset α := (ctx.Qnbrs z₂ ∩ M'') ∪ (if ctx.IsQ z₂ x₁ then {x₁} else ∅)
      have hS₂_card : S₂.card = (ctx.Qnbrs z₂ ∩ M'').card + if ctx.IsQ z₂ x₁ then 1 else 0 := by
        dsimp only [S₂]; split_ifs with hq
        · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr fun h ↦
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (by simp [S4])), Finset.card_singleton]
        · rw [Finset.union_empty, add_zero]
      have hzb2 := hZ_bot_bound z₂ x₂ z₁ x₁ hz2M hz2_notB rfl hx2_4.1 h2 hz1M hz1_notB rfl hx1_4.1 hz1x1
        (fun w hw ↦ by rcases hS4_mem w hw with h | h | h | h <;> simp [h]) S₂ Finset.subset_union_left
        (fun q hq ↦ by
          rcases Finset.mem_union.mp hq with h | h
          · exact (Finset.mem_inter.mp h).1
          · split_ifs at h with hq21
            · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨hx1M, hq21⟩
            · exact absurd h (Finset.notMem_empty _))
        (fun q hq ↦ by
          rcases Finset.mem_union.mp hq with h | h
          · exact Or.inl (Finset.mem_inter.mp h).2
          · split_ifs at h with hq21
            · exact Or.inr (Finset.mem_singleton.mp h)
            · exact absurd h (Finset.notMem_empty _))
        (fun q hq ↦ by
          rcases Finset.mem_union.mp hq with h | h
          · have hqM'' := (Finset.mem_inter.mp h).2
            exact ⟨(hM''_pg q hqM'').1,
              ctx.not_Rd_of_adjB_pair ((hM''_mem q).1 hqM'').1 (hM''_pg q hqM'').1 (hM''_pg q hqM'').2.1⟩
          · split_ifs at h with hq21
            · rw [Finset.mem_singleton.mp h]; exact ⟨hx1_4.1, h1⟩
            · exact absurd h (Finset.notMem_empty _))
      have hnr2 : ¬(p.rank x₂ ctx.d ≤ k ∧ G.Adj z₁ x₂ ∧ p.rank x₂ z₁ ≤ k ∧ k < p.rank z₁ x₂) :=
        fun h ↦ by omega
      have hnr1 : ¬(p.rank x₁ ctx.d ≤ k ∧ G.Adj z₂ x₁ ∧ p.rank x₁ z₂ ≤ k ∧ k < p.rank z₂ x₁) :=
        fun h ↦ by omega
      have hq21_eq : (if ctx.IsQ z₂ x₁ then 1 else 0) = if ctx.IsQ z₁ x₂ then 1 else 0 := by
        by_cases h : ctx.IsQ z₁ x₂
        · rw [if_pos h, if_pos (ctx.IsQ_symm (hq_12_iff.mp h))]
        · rw [if_neg h, if_neg (fun h2 ↦ h (hq_12_iff.mpr (ctx.IsQ_symm h2)))]
      rw [hS₁_card, hcard_x1, if_neg hnr2] at hzb1
      rw [hS₂_card, hcard_x2, hq21_eq, if_neg hnr1] at hzb2
      have hzz_ow : (if G.Adj z₁ z₂ ∧ p.rank z₂ z₁ ≤ k ∧ k < p.rank z₁ z₂ then 1 else 0) +
          (if G.Adj z₂ z₁ ∧ p.rank z₁ z₂ ≤ k ∧ k < p.rank z₂ z₁ then 1 else 0) +
          (if ctx.IsQ z₁ z₂ then 1 else 0) ≤ 1 := by
        by_cases hq : ctx.IsQ z₁ z₂
        · rw [if_pos hq, if_neg (fun h ↦ by have := hq.2.2.2.2.1; omega),
            if_neg (fun h ↦ by have := hq.2.2.2.2.2; omega)]
        · rw [if_neg hq]; split_ifs <;> omega
      have hqxx_le1 : (if ctx.IsQ x₁ x₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hq12_le1 : (if ctx.IsQ z₁ x₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
      rw [hcard_x1, hcard_x2] at hM''_two_bot
      rw [hcard_x1] at hx1_deg
      rw [hcard_x2] at hx2_deg
      have hsum_hi : ∑ v ∈ M'', ctx.degQ v ≤
          (if k = 7 then 30 else 16) + (ctx.Qnbrs z₁ ∩ M'').card + (ctx.Qnbrs z₂ ∩ M'').card := by
        rcases hk_hi with hk6_eq | hk7_eq
        · rw [if_neg (by omega : k ≠ 7), if_pos hk6_eq] at hM''_sum_bound
          rw [if_neg (by omega : k ≠ 7)]; exact hM''_sum_bound
        · rw [if_pos hk7_eq] at hM''_sum_bound ⊢; exact hM''_sum_bound
      have hcase : 1 ≤ (if ctx.IsQ x₁ x₂ then 1 else 0) + (if ctx.IsQ z₁ x₂ then 1 else 0) ∨
          ((if ctx.IsQ z₁ z₂ then 1 else 0) = 0 ∧ (if ctx.IsQ z₁ x₂ then 1 else 0) = 0 ∧
           (if ctx.IsQ x₁ x₂ then 1 else 0) = 0 ∧
           2 * (ctx.Qnbrs z₁ ∩ M'').card + 2 * (ctx.Qnbrs z₂ ∩ M'').card ≤
             2 * k - 4 + ((ctx.Qnbrs z₁ ∩ M'') ∩ (ctx.Qnbrs x₁ ∩ M'')).card +
               ((ctx.Qnbrs z₂ ∩ M'') ∩ (ctx.Qnbrs x₂ ∩ M'')).card) := by
        by_cases hq_any : ctx.IsQ x₁ x₂ ∨ ctx.IsQ z₁ x₂
        · left
          rcases hq_any with h | h
          · rw [if_pos h]; exact Nat.le_add_right 1 _
          · rw [if_pos h]; exact Nat.le_add_left 1 _
        · right
          push_neg at hq_any
          obtain ⟨hn_xx, hn_z1x2⟩ := hq_any
          have hdisj_AB := ctx.z2_disj_AB M'' hz1M hx1M hx2M rfl rfl hz12 hx1z2 hz1x2 hx1x2
            hM''_mem hM''_mate hM''_pg hx1_4.1 hx2_4.1 h1 h2 hn_xx hn_z1x2
          have hsub_M'' : ((ctx.Qnbrs z₁ ∩ M'') ∪ (ctx.Qnbrs x₁ ∩ M'')) ∪
              ((ctx.Qnbrs z₂ ∩ M'') ∪ (ctx.Qnbrs x₂ ∩ M'')) ⊆ M'' :=
            Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
              (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          have hle_M'' := Finset.card_le_card hsub_M''
          rw [Finset.card_union_of_disjoint hdisj_AB, hM''_card] at hle_M''
          have hu1 := Finset.card_union_add_card_inter (ctx.Qnbrs z₁ ∩ M'') (ctx.Qnbrs x₁ ∩ M'')
          have hu2 := Finset.card_union_add_card_inter (ctx.Qnbrs z₂ ∩ M'') (ctx.Qnbrs x₂ ∩ M'')
          rw [hcard_x1] at hu1
          rw [hcard_x2] at hu2
          have hnot_zz : ¬ctx.IsQ z₁ z₂ := fun h ↦ hn_xx (hq_zz_imp_xx h)
          have hdisj_ineq := two_mul_add_two_mul_le hle_M'' hu1 hu2
          exact ⟨if_neg hnot_zz, if_neg hn_z1x2, if_neg hn_xx, hdisj_ineq⟩
      rw [hqS_sum, hc_z1, hc_x1, hc_z2, hc_x2, hq_12_eq] at hdc_bot
      rw [hc_z1] at htz1
      rw [hc_z2, hq_12_eq] at htz2
      rw [hc_x1, hq_12_eq] at hx1_deg
      rw [hc_x2] at hx2_deg
      exact z2_g2_arith hk_hi hdc_bot hsum_hi hM''_two_bot hzb1 hzb2 hbot_S4_sum hzz_ow
        htz1 hdeg_z1 htz2 hdeg_z2 hx1_deg hx2_deg hq_zz_le_xx hqxx_le1 hq12_le1 hcase
    · -- `k ∈ {4, 5}`: direct sum bound (`k = 4`: `36 ≤ 32`, `k = 5`: `48 ≤ 46`).
      have hk5 : k ≤ 5 := by push_neg at hk_hi; omega
      have hqxx_le1 : (if ctx.IsQ x₁ x₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
      rw [hqS_sum, hc_z1, hc_x1, hc_z2, hc_x2, hq_12_eq] at hdc_bot
      rw [hc_z1] at htz1
      rw [hc_z2, hq_12_eq] at htz2
      exact z2_g2_low_arith hk_ge4 hk5 hdc_bot hM''_sum_bound htz1 hdeg_z1 htz2 hdeg_z2 hqxx_le1

/-- Case `|Z| = 2`, mates (`Z = {z₁, z₂}`, `μ₀(z₁) = z₂`).
If `R_d = ∅` and `Qnbrs z₁ ≠ ∅`, a single 2-mate-pair swap (`swapTwo_maxGood`) reduces directly to
`elim_Z2_nonmates`! -/
private lemma elim_Z2_mates (ctx : K3K1Ctx G p k) (hk7 : k ≤ 7) {z₁ z₂ : α}
    (hZ : ctx.Z = {z₁, z₂}) (hz12 : z₁ ≠ z₂) (hm : ctx.μ₀.val z₁ = z₂) : False := by
  obtain ⟨hz1M, hz2M, hall4⟩ := ctx.eU_eq_four_of_Z2 hZ hz12
  have hm2 : ctx.μ₀.val z₂ = z₁ := by rw [← hm, ctx.μ₀.2 z₁]
  let M' : Finset α := (ctx.M.erase z₁).erase z₂
  have hM'_mem : ∀ v, v ∈ M' ↔ v ∈ ctx.M ∧ v ≠ z₁ ∧ v ≠ z₂ := by
    intro v; simp only [M', Finset.mem_erase]; tauto
  have hM'_card : M'.card = 2 * k - 2 := by
    have hz2_in : z₂ ∈ ctx.M.erase z₁ := Finset.mem_erase.mpr ⟨hz12.symm, hz2M⟩
    rw [Finset.card_erase_of_mem hz2_in, Finset.card_erase_of_mem hz1M, ctx.card_M]
    omega
  have hM'_mate : ∀ v ∈ M', ctx.μ₀.val v ∈ M' := by
    intro v hv
    rcases (hM'_mem v).1 hv with ⟨hvM, h1, h2⟩
    refine (hM'_mem _).2 ⟨ctx.mate_mem_M hvM, ?_, ?_⟩
    · intro h; exact h2 (by have := ctx.μ₀.2 v; rw [h, hm] at this; exact this.symm)
    · intro h; exact h1 (by have := ctx.μ₀.2 v; rw [h, hm2] at this; exact this.symm)
  have hM'_pg' : ∀ v ∈ M', ctx.adjB v ∧ ctx.adjB (ctx.μ₀.val v) ∧ ctx.eU v = 4 := by
    intro v hv
    have hv1 := (hM'_mem v).1 hv
    have hv' := (hM'_mem _).1 (hM'_mate v hv)
    exact ⟨(hall4 v hv1.1 hv1.2.1 hv1.2.2).1, (hall4 _ hv'.1 hv'.2.1 hv'.2.2).1,
      (hall4 v hv1.1 hv1.2.1 hv1.2.2).2⟩
  -- Immediate kill for `k ≤ 3`: `M'` is nonempty, any `v ∈ M'` has `4 = eU v ≤ k`.
  have hk2 := ctx.hk
  have hk_ge4 : 4 ≤ k := by
    by_contra hlt
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hM'_card]; omega : 0 < M'.card)
    have hvM := ((hM'_mem v).1 hv).1
    have hpg := hM'_pg' v hv
    have hnRd := ctx.not_Rd_of_adjB_pair hvM hpg.1 hpg.2.1
    have := ctx.eU_le_k_of_not_Rd hvM hnRd
    omega
  have hRd_sub : ctx.Rd ⊆ {z₁, z₂} := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvM, hrvd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot; push_neg at hnot
    have hvM' : v ∈ M' := (hM'_mem v).2 ⟨hvM, hnot.1, hnot.2⟩
    have := ctx.not_Rd_of_adjB_pair hvM (hM'_pg' v hvM').1 (hM'_pg' v hvM').2.1
    omega
  have hRd_le2 : ctx.Rd.card ≤ 2 :=
    (Finset.card_le_card hRd_sub).trans (by rw [Finset.card_pair hz12])
  have hsplit_sum : (∑ v ∈ ctx.M, ctx.degQ v) =
      ctx.degQ z₁ + ctx.degQ z₂ + ∑ v ∈ M', ctx.degQ v := by
    have hz2_in : z₂ ∈ ctx.M.erase z₁ := Finset.mem_erase.mpr ⟨hz12.symm, hz2M⟩
    have h1 := Finset.add_sum_erase ctx.M ctx.degQ hz1M
    have h2 := Finset.add_sum_erase (ctx.M.erase z₁) ctx.degQ hz2_in
    change ctx.degQ z₂ + ∑ v ∈ M', ctx.degQ v = ∑ v ∈ ctx.M.erase z₁, ctx.degQ v at h2
    omega
  -- Helper: if `degQ z₁ = 0 ∧ degQ z₂ = 0`, `degBot_of_Sgood` + `two_mul_sum_IP_le` on `M'`
  -- gives `∑_{v ∈ M'} degQ v ≤ 2 ∑_{v ∈ M'} degBot v`, hence `12k - 12 ≤ (2k-2)(k-4) + 4|R_d|`,
  -- contradicting `4 ≤ k ≤ 7` (`k = 7`: `72 ≤ 44`; `k = 6`: `60 ≤ 28`).
  have hkill_zero : ctx.degQ z₁ = 0 → ctx.degQ z₂ = 0 → False := by
    intro hd1 hd2
    have hQ_sub_M' : ∀ v ∈ M', ctx.Qnbrs v ⊆ M' := by
      intro v hv q hq
      have hqM := (Finset.mem_filter.mp hq).1
      refine (hM'_mem q).2 ⟨hqM, ?_, ?_⟩
      · intro hq1; rw [hq1] at hq
        have : 0 < ctx.degQ z₁ := Finset.card_pos.mpr
          ⟨v, Finset.mem_filter.mpr ⟨((hM'_mem v).1 hv).1, ctx.IsQ_symm (Finset.mem_filter.mp hq).2⟩⟩
        omega
      · intro hq2; rw [hq2] at hq
        have : 0 < ctx.degQ z₂ := Finset.card_pos.mpr
          ⟨v, Finset.mem_filter.mpr ⟨((hM'_mem v).1 hv).1, ctx.IsQ_symm (Finset.mem_filter.mp hq).2⟩⟩
        omega
    have hle : ∀ v ∈ M', ctx.degQ v ≤ k - 4 := by
      intro v hv
      have hpg := ctx.pureGood_props ((hM'_mem v).1 hv).1 (hM'_pg' v hv).1 (hM'_pg' v hv).2.1
      have heU4 := (hM'_pg' v hv).2.2
      have hallB : ∀ q ∈ ctx.Qnbrs v, ctx.adjB q := fun q hq ↦ (hM'_pg' q (hQ_sub_M' v hv hq)).1
      rcases hpg.2.2.2 hallB with h | h <;> omega
    have hsum := Finset.sum_le_sum hle
    rw [Finset.sum_const, hM'_card, smul_eq_mul] at hsum
    have hbot_v : ∀ v ∈ M', ctx.degQ v ≤ ctx.degBot v +
        ((ctx.Qnbrs v ∩ M').filter fun x ↦ G.Adj v (ctx.μ₀.val x) ∧
          p.rank (ctx.μ₀.val x) v ≤ k ∧ k < p.rank v (ctx.μ₀.val x)).card := by
      intro v hv
      have h := ctx.degBot_of_Sgood ((hM'_mem v).1 hv).1 (hM'_pg' v hv).1 (hM'_pg' v hv).2.1
        (ctx.Qnbrs v) (Finset.Subset.refl _) (fun q hq ↦ (hM'_pg' q (hQ_sub_M' v hv hq)).1)
      rw [Finset.inter_eq_left.mpr (hQ_sub_M' v hv)]
      exact h
    have hsum_bot := Finset.sum_le_sum hbot_v
    rw [Finset.sum_add_distrib] at hsum_bot
    have hM'_sub : M' ⊆ ctx.M := fun v hv ↦ ((hM'_mem v).1 hv).1
    have hinv := ctx.two_mul_sum_IP_le M' hM'_sub hM'_mate
      (fun v hv ↦ ⟨(hM'_pg' v hv).1, (hM'_pg' v hv).2.1⟩)
    have hsum_Q_eq : (∑ v ∈ M', (ctx.Qnbrs v ∩ M').card) = ∑ v ∈ M', ctx.degQ v :=
      Finset.sum_congr rfl fun v hv ↦ by rw [Finset.inter_eq_left.mpr (hQ_sub_M' v hv)]; rfl
    rw [hsum_Q_eq] at hinv
    have hbot_le : (∑ v ∈ M', ctx.degBot v) ≤ ∑ v ∈ ctx.M, ctx.degBot v :=
      Finset.sum_le_sum_of_subset hM'_sub
    have hdc_bot := ctx.double_count_bot
    rw [hsplit_sum, hd1, hd2] at hdc_bot
    have hmul : (2 * k - 2) * (k - 4) =
        if k = 7 then 36 else if k = 6 then 20 else if k = 5 then 8 else 0 := by
      rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with hk | hk | hk | hk <;> rw [hk] <;> rfl
    split_ifs at hmul <;> omega
  by_cases hRd_ne : ctx.Rd.Nonempty
  · -- Subcase A: `R_d ≠ ∅` ⇒ `degQ z₁ = degQ z₂ = 0`.
    have hkill_pair : ∀ (z_bad z_other : α), z_bad ∈ ctx.M → ctx.μ₀.val z_bad = z_other →
        (∀ v ∈ ctx.M, v ≠ z_bad → v ≠ z_other → v ∈ M') →
        p.rank z_bad ctx.d ≤ k → ctx.degQ z_bad = 0 ∧ ctx.degQ z_other = 0 := by
      intro zb zo hzbM hmbo htoM' hzbRd
      have hzo_deg0 : ctx.degQ zo = 0 := by
        rw [degQ, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hqM
        have hq : ctx.IsQ zo q := (Finset.mem_filter.mp hqM).2
        have ⟨hzoq, _, _, _, hqzb, _⟩ := ctx.IsQ_ne_mate hq
        have hmob : ctx.μ₀.val zo = zb := by rw [← hmbo, ctx.μ₀.2 zb]
        rw [hmob] at hqzb
        have hqM' : q ∈ M' := htoM' q (Finset.mem_filter.mp hqM).1 hqzb hzoq.symm
        have hq'M' : ctx.μ₀.val q ∈ M' := hM'_mate q hqM'
        have hq'nRd := ctx.not_Rd_of_adjB_pair ((hM'_mem _).1 hq'M').1
          (hM'_pg' _ hq'M').1 (hM'_pg' _ hq'M').2.1
        have hkill := (ctx.Rd_Q_killer hzbM hzbRd (hmbo.symm ▸ hq) (hM'_pg' _ hq'M').1).1
        omega
      have hzb_deg0 : ctx.degQ zb = 0 := by
        rw [degQ, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hqM
        have hq : ctx.IsQ zb q := (Finset.mem_filter.mp hqM).2
        have ⟨hzbq, _, _, _, hqzo, _⟩ := ctx.IsQ_ne_mate hq
        rw [hmbo] at hqzo
        have hqM' : q ∈ M' := htoM' q (Finset.mem_filter.mp hqM).1 hzbq.symm hqzo
        have hq'M' : ctx.μ₀.val q ∈ M' := hM'_mate q hqM'
        have hq'nRd := ctx.not_Rd_of_adjB_pair ((hM'_mem _).1 hq'M').1
          (hM'_pg' _ hq'M').1 (hM'_pg' _ hq'M').2.1
        obtain ⟨hq', _, _⟩ := ctx.Q_mate (ctx.IsQ_symm hq) (hM'_pg' _ hq'M').1 hq'nRd
        rw [hmbo] at hq'
        have hpos : 0 < ctx.degQ zo := Finset.card_pos.mpr
          ⟨ctx.μ₀.val q, Finset.mem_filter.mpr ⟨((hM'_mem _).1 hq'M').1, ctx.IsQ_symm hq'⟩⟩
        omega
      exact ⟨hzb_deg0, hzo_deg0⟩
    obtain ⟨r, hr⟩ := hRd_ne
    have hrS := hRd_sub hr
    have hrrd := (Finset.mem_filter.mp hr).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrS
    rcases hrS with hr1 | hr2
    · rw [hr1] at hrrd
      obtain ⟨hd1, hd2⟩ := hkill_pair z₁ z₂ hz1M hm (fun v hv h1 h2 ↦ (hM'_mem v).2 ⟨hv, h1, h2⟩) hrrd
      exact hkill_zero hd1 hd2
    · rw [hr2] at hrrd
      obtain ⟨hd2, hd1⟩ := hkill_pair z₂ z₁ hz2M hm2 (fun v hv h1 h2 ↦ (hM'_mem v).2 ⟨hv, h2, h1⟩) hrrd
      exact hkill_zero hd1 hd2
  · -- Subcase B: `R_d = ∅`. Either `Qnbrs z₁ = ∅` (so `Qnbrs z₂ = ∅`, kill) or swap to `elim_Z2_nonmates`!
    by_cases hne1 : (ctx.Qnbrs z₁).Nonempty
    · obtain ⟨q, hqM⟩ := hne1
      have hq : ctx.IsQ z₁ q := (Finset.mem_filter.mp hqM).2
      have ⟨hz1q, _, hqq', hz1q', hqz2, hz2q'⟩ := ctx.IsQ_ne_mate hq
      rw [hm] at hqz2 hz2q'
      have hqM' : q ∈ M' := (hM'_mem q).2 ⟨(Finset.mem_filter.mp hqM).1, hz1q.symm, hqz2⟩
      let q' := ctx.μ₀.val q
      have hq'M' : q' ∈ M' := hM'_mate q hqM'
      have hq'nRd := ctx.not_Rd_of_adjB_pair ((hM'_mem q').1 hq'M').1
        (hM'_pg' q' hq'M').1 (hM'_pg' q' hq'M').2.1
      obtain ⟨hq', _, _⟩ := ctx.Q_mate (ctx.IsQ_symm hq) (hM'_pg' q' hq'M').1 hq'nRd
      rw [hm] at hq'
      -- Swap `{{z₁, z₂}, {q, q'}}` → `{{z₁, q}, {z₂, q'}}`!
      obtain ⟨μ₀', hmax', hz2q'_, hq'z2_, hz1q_, hqz1_, _, hfix'⟩ := swapTwo_maxGood ctx.hmax
        (x := z₂) (y := z₁) (z := q) (w := q') hm2 rfl
        hz12.symm hqz2.symm hz2q' hz1q hz1q' hqq'
        hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2 hq'.2.2.2.1.symm hq'.2.2.2.2.2 hq'.2.2.2.2.1
      let ctx' := ctx.withMatching μ₀' hmax' hfix'
      have hZ' : ctx'.Z = {z₁, z₂} := by
        have hM_eq : ctx'.M = ctx.M := by
          ext v; simp only [M, ctx', withMatching, Finset.mem_filter, Finset.mem_univ, true_and]
          exact not_congr (hfix' v)
        have hZ_eq : ctx'.Z = ctx.Z := by
          ext v; simp only [Z, Finset.mem_filter, hM_eq]; rfl
        exact hZ_eq.trans hZ
      have hnm' : ctx'.μ₀.val z₁ ≠ z₂ := by
        change μ₀'.val z₁ ≠ z₂; rw [hz1q_]; exact hqz2
      exact ctx'.elim_Z2_nonmates (by omega) hZ' hz12 hnm'
    · have hd1 : ctx.degQ z₁ = 0 := by rw [degQ, Finset.not_nonempty_iff_eq_empty.mp hne1, Finset.card_empty]
      have hd2 : ctx.degQ z₂ = 0 := by
        rw [degQ, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p_v hpM
        have hp : ctx.IsQ z₂ p_v := (Finset.mem_filter.mp hpM).2
        have ⟨hz2p, _, _, _, hpz1, _⟩ := ctx.IsQ_ne_mate hp
        rw [hm2] at hpz1
        have hpM' : p_v ∈ M' := (hM'_mem p_v).2 ⟨(Finset.mem_filter.mp hpM).1, hpz1, hz2p.symm⟩
        have hp'M' : ctx.μ₀.val p_v ∈ M' := hM'_mate p_v hpM'
        have hp'nRd := ctx.not_Rd_of_adjB_pair ((hM'_mem _).1 hp'M').1
          (hM'_pg' _ hp'M').1 (hM'_pg' _ hp'M').2.1
        obtain ⟨hp', _, _⟩ := ctx.Q_mate (ctx.IsQ_symm hp) (hM'_pg' _ hp'M').1 hp'nRd
        rw [hm2] at hp'
        exact hne1 ⟨ctx.μ₀.val p_v, Finset.mem_filter.mpr ⟨((hM'_mem _).1 hp'M').1, ctx.IsQ_symm hp'⟩⟩
      exact hkill_zero hd1 hd2

/-- **Elimination of `K_3 ⊔ K_1` for `2 ≤ k ≤ 7` (`elim_le_seven`).** -/
private lemma elim_le_seven (ctx : K3K1Ctx G p k) (hk7 : k ≤ 7) : False := by
  have hZle := ctx.sum_eB_and_Z.2.2.2
  interval_cases hZc : ctx.Z.card
  · exact ctx.elim_Z0 hk7 hZc
  · exact ctx.elim_Z1 hk7 hZc
  · obtain ⟨z₁, z₂, hz12, hZeq⟩ := Finset.card_eq_two.mp hZc
    by_cases hm : ctx.μ₀.val z₁ = z₂
    · exact ctx.elim_Z2_mates hk7 hZeq hz12 hm
    · exact ctx.elim_Z2_nonmates hk7 hZeq hz12 hm

/-- **Elimination of `K_3 ⊔ K_1` for `2 ≤ k ≤ 6` (`elim_le_six`).** -/
private lemma elim_le_six (ctx : K3K1Ctx G p k) (hk6 : k ≤ 6) : False :=
  ctx.elim_le_seven (by omega)

end K3K1Ctx

/-! ### Part 5: Main theorems (Theorem 63 extended to `2 ≤ k ≤ 7`) -/

/-- **Theorem 63 extended (`graphBound_of_twoK_regular_order_add_four_le_seven`, pure Lean)**:
Every `2k`-regular simple graph `G` on `2k + 4` vertices (equivalently, every complement of a
`3`-regular graph on `2k + 4` vertices) with `2 ≤ k ≤ 7` satisfies `GraphBound G k` (`K(G) ≤ k`).
Sharp at `k = 1` (`K_3 ⊔ K_3`, `|V| = 6`, `2`-regular, `K(K_3 ⊔ K_3) = 2`).
Combines `k3k3_forces_ge_ten` (which rules out `K_3 ⊔ K_3` unmatched sets for all `k ≤ 9`) with
`K3K1Ctx.elim_le_seven` (which rules out `K_3 ⊔ K_1` unmatched sets for all `2 ≤ k ≤ 7`). -/
theorem graphBound_of_twoK_regular_order_add_four_le_seven [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : GraphBound G k := by
  intro p
  by_contra hno
  push_neg at hno
  obtain ⟨μ₀, hmaxCard⟩ := exists_maxCard_good_matching G p k
  have hmax : IsMaxGoodMatching G p k μ₀ := isMaxGoodMatching_of_maxCard hmaxCard
  have heven : 2 ∣ Fintype.card α := ⟨k + 2, by omega⟩
  have hmin : ∀ v, Fintype.card α - 4 ≤ G.degree v := fun v ↦ by rw [hreg v, hcard]; omega
  have hdeg_le : ∀ v, G.degree v ≤ 2 * k := fun v ↦ (hreg v).le
  rcases even_minDeg_sub_four_unmatched_dichotomy p heven hmin hdeg_le hno hmax with
    ⟨_, a, b, c, d, hU, hab, hac, had, hbc, hbd, hcd, hab_a, hbc_a, hca_a, hda, hdb, hdc⟩ |
    ⟨_, a, b, c, x, y, z, hU, hab, hac, hbc, hxy, hxz, hyz, hax, hay, haz, hbx, hby, hbz,
      hcx, hcy, hcz, hab_a, hbc_a, hca_a, hxy_a, hyz_a, hzx_a,
      hn_ax, hn_ay, hn_az, hn_bx, hn_by, hn_bz, hn_cx, hn_cy, hn_cz⟩
  · have hfix_mem : ∀ w, μ₀.val w = w ↔ w = a ∨ w = b ∨ w = c ∨ w = d := by
      intro w
      have h := Finset.ext_iff.mp hU w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at h
      exact h
    obtain ⟨_, hcyc, hno_cross⟩ := no_isKStable_card_unmatched_k3_k1 p hdeg_le hno hmax
      hab hbc hac.symm had hbd hcd
      ((hfix_mem a).2 (Or.inl rfl)) ((hfix_mem b).2 (Or.inr (Or.inl rfl)))
      ((hfix_mem c).2 (Or.inr (Or.inr (Or.inl rfl))))
      ((hfix_mem d).2 (Or.inr (Or.inr (Or.inr rfl))))
      (fun w hw ↦ (hfix_mem w).1 hw) hda hdb hdc hab_a hbc_a hca_a
    rcases hcyc with ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ | ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩
    · let ctx : K3K1Ctx G p k :=
        { hk := hk2, hcard := hcard, hreg := hreg, hno := hno, μ₀ := μ₀, hmax := hmax,
          a := a, b := b, c := c, d := d,
          hab := hab, hac := hac, had := had, hbc := hbc, hbd := hbd, hcd := hcd,
          hU := hU, hab_a := hab_a, hbc_a := hbc_a, hca_a := hca_a,
          hda := hda, hdb := hdb, hdc := hdc,
          hr_ab := hr1, hr_bc := hr2, hr_ca := hr3, hr_ac := hr4, hr_ba := hr5, hr_cb := hr6,
          hno_cross_B := hno_cross }
      exact ctx.elim_le_seven hk7
    · have hU_sw : Finset.univ.filter (fun w ↦ μ₀.val w = w) = {a, c, b, d} :=
        hU.trans (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      let ctx : K3K1Ctx G p k :=
        { hk := hk2, hcard := hcard, hreg := hreg, hno := hno, μ₀ := μ₀, hmax := hmax,
          a := a, b := c, c := b, d := d,
          hab := hac, hac := hab, had := had, hbc := hbc.symm, hbd := hcd, hcd := hbd,
          hU := hU_sw, hab_a := hca_a.symm, hbc_a := hbc_a.symm, hca_a := hab_a.symm,
          hda := hda, hdb := hdc, hdc := hdb,
          hr_ab := hr1, hr_bc := hr2, hr_ca := hr3, hr_ac := hr4, hr_ba := hr5, hr_cb := hr6,
          hno_cross_B := fun u hu y hy huy ↦
            hno_cross u (by rcases hu with h | h | h <;> simp [h]) y hy huy }
      exact ctx.elim_le_seven hk7
  · have h10 := k3k3_forces_ge_ten p hk2 hcard hreg hno hmaxCard hU hab hac hbc hxy hxz hyz
      hax hay haz hbx hby hbz hcx hcy hcz hab_a hbc_a hca_a hxy_a hyz_a hzx_a
      hn_ax hn_ay hn_az hn_bx hn_by hn_bz hn_cx hn_cy hn_cz
    omega

/-- `graphThreshold` form of `graphBound_of_twoK_regular_order_add_four_le_seven`. -/
theorem graphThreshold_le_of_twoK_regular_order_add_four_le_seven [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : graphThreshold G ≤ k :=
  graphThreshold_le (by omega)
    (graphBound_of_twoK_regular_order_add_four_le_seven hk2 hk7 hcard hreg)

/-- **Corollary**: Every even-order `2k`-regular simple graph `G` with `|V(G)| ≤ 2k + 4` and
`2 ≤ k ≤ 7` satisfies `GraphBound G k` (`K(G) ≤ k`). -/
theorem graphBound_of_twoK_regular_even_card_le_add_four_le_seven [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (heven : 2 ∣ Fintype.card α)
    (hcard : Fintype.card α ≤ 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : GraphBound G k := by
  by_cases hempty : IsEmpty α
  · intro p; exact ⟨emptyMatching α, isAcceptable_emptyMatching G, fun u _ _ ↦ hempty.false u⟩
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨v₀⟩ := hempty
    have hlt : 2 * k < Fintype.card α := by
      have := G.degree_lt_card_verts v₀; rw [hreg v₀] at this; exact this
    rcases heven with ⟨m, hm⟩
    have hcases : Fintype.card α = 2 * k + 2 ∨ Fintype.card α = 2 * k + 4 := by omega
    rcases hcases with h2 | h4
    · -- `|V| = 2k + 2`: `Gᶜ` is `1`-regular, so `G` has no induced `K_3 ⊔ K_1`; apply Theorem 20.
      apply graphBound_of_even_minDeg_sub_four_clawFree (k := k)
        ⟨m, hm⟩ (fun v ↦ by rw [hreg v, h2]; omega) (fun v ↦ (hreg v).le)
      rintro ⟨a, b, c, d, hab, hbc, hca, hda, hdb, hdc⟩
      have hab_ne : a ≠ b := G.ne_of_adj hab
      have hbc_ne : b ≠ c := G.ne_of_adj hbc
      have hca_ne : c ≠ a := G.ne_of_adj hca
      have hda_ne : d ≠ a := fun h ↦ hdb (h ▸ hab)
      have hdb_ne : d ≠ b := fun h ↦ hdc (h ▸ hbc)
      have hdc_ne : d ≠ c := fun h ↦ hda (h ▸ hca)
      let S : Finset α := {d, a, b, c}
      have hS_card : S.card = 4 := by
        simp [S, Finset.card_insert_of_notMem, hda_ne, hdb_ne, hdc_ne,
          hab_ne, hca_ne.symm, hbc_ne]
      have hdisj : Disjoint (G.neighborFinset d) S := by
        refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
        have hadj := (SimpleGraph.mem_neighborFinset G d w).mp hw1
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with rfl | rfl | rfl | rfl
        · exact G.loopless _ hadj
        · exact hda hadj
        · exact hdb hadj
        · exact hdc hadj
      have hle : (G.neighborFinset d ∪ S).card ≤ Fintype.card α := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
        hreg d, hS_card, h2] at hle
      omega
    · exact graphBound_of_twoK_regular_order_add_four_le_seven hk2 hk7 h4 hreg

/-- `graphThreshold` form of `graphBound_of_twoK_regular_even_card_le_add_four_le_seven`. -/
theorem graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_seven [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (heven : 2 ∣ Fintype.card α)
    (hcard : Fintype.card α ≤ 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : graphThreshold G ≤ k :=
  graphThreshold_le (by omega)
    (graphBound_of_twoK_regular_even_card_le_add_four_le_seven hk2 hk7 heven hcard hreg)

/-- Corollary of `graphBound_of_twoK_regular_order_add_four_le_seven` for `2 ≤ k ≤ 6`. -/
theorem graphBound_of_twoK_regular_order_add_four_le_six [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : GraphBound G k :=
  graphBound_of_twoK_regular_order_add_four_le_seven hk2 (by omega) hcard hreg

/-- `graphThreshold` form of `graphBound_of_twoK_regular_order_add_four_le_six`. -/
theorem graphThreshold_le_of_twoK_regular_order_add_four_le_six [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : graphThreshold G ≤ k :=
  graphThreshold_le_of_twoK_regular_order_add_four_le_seven hk2 (by omega) hcard hreg

/-- Corollary of `graphBound_of_twoK_regular_even_card_le_add_four_le_seven` for `2 ≤ k ≤ 6`. -/
theorem graphBound_of_twoK_regular_even_card_le_add_four_le_six [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (heven : 2 ∣ Fintype.card α)
    (hcard : Fintype.card α ≤ 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : GraphBound G k :=
  graphBound_of_twoK_regular_even_card_le_add_four_le_seven hk2 (by omega) heven hcard hreg

/-- `graphThreshold` form of `graphBound_of_twoK_regular_even_card_le_add_four_le_six`. -/
theorem graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_six [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (heven : 2 ∣ Fintype.card α)
    (hcard : Fintype.card α ≤ 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : graphThreshold G ≤ k :=
  graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_seven hk2 (by omega) heven hcard hreg

/-- Corollary of `graphBound_of_twoK_regular_order_add_four_le_six` for `2 ≤ k ≤ 5`. -/
theorem graphBound_of_twoK_regular_order_add_four_le_five [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : GraphBound G k :=
  graphBound_of_twoK_regular_order_add_four_le_six hk2 (by omega) hcard hreg

/-- `graphThreshold` form of `graphBound_of_twoK_regular_order_add_four_le_five`. -/
theorem graphThreshold_le_of_twoK_regular_order_add_four_le_five [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : graphThreshold G ≤ k :=
  graphThreshold_le_of_twoK_regular_order_add_four_le_six hk2 (by omega) hcard hreg

/-- Corollary of `graphBound_of_twoK_regular_even_card_le_add_four_le_six` for `2 ≤ k ≤ 5`. -/
theorem graphBound_of_twoK_regular_even_card_le_add_four_le_five [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    (heven : 2 ∣ Fintype.card α)
    (hcard : Fintype.card α ≤ 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : GraphBound G k :=
  graphBound_of_twoK_regular_even_card_le_add_four_le_six hk2 (by omega) heven hcard hreg

/-- `graphThreshold` form of `graphBound_of_twoK_regular_even_card_le_add_four_le_five`. -/
theorem graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_five [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    (heven : 2 ∣ Fintype.card α)
    (hcard : Fintype.card α ≤ 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k) : graphThreshold G ≤ k :=
  graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_six hk2 (by omega) heven hcard hreg

end CubicComplementBound

end Roommates
