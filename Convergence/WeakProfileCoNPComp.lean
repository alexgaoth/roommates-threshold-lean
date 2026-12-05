import Convergence.Defs
import Convergence.WeakProfileCoNP
import Complexity.NPComplete

/-!
# Master-List Completion Lifting and Complete-List Reduction for `WeakConverges` to UNSAT

This module has two parts:
1. **General Master-List Completion Lifting (`Section 1`)**: given any finite incomplete-list
   preference profile `pref` on `α` (graph `G = listGraph pref ...`) and any nodup exhaustive
   master list `master : List α`, completing each preference list `pref x` by appending all
   remaining vertices in `master` order produces a strict complete-list profile
   `masterCompleteProfile` on `⊤ : SimpleGraph α`. We prove:
   - `isKStable_restrG_of_top`: restricting any `k`-stable matching on `⊤` to `G`-edges is
     `k`-stable in `G`.
   - `weakConverges_masterComplete_of_inc` / `weakConvergesFromEmpty_masterComplete_of_inc`:
     if every `G`-`k`-stable matching `ν` satisfies the single-rejection and single-independence
     conditions (`hno_single` and `hindep`),
     then `WeakConverges G → WeakConverges ⊤` and `WeakConvergesFromEmpty G → WeakConvergesFromEmpty ⊤`.
2. **Complete-List Unsatisfiability Reduction (`Sections 2–4`)**: applying master-list completion
   to `WeakProfileCoNP.conpPref` on `CoNPV (normFormula φ) k` (vertex count
   `3 * φ.numVars + 8 * φ.clauses.length + 4 * k + 5` when `φ.clauses ≠ []`, bounded by
   `+ 16` via `card_CoNPV_norm_le`) yields `conpCompleteProfile φ hk1 : CompleteProfile N`
   (strict complete preference profile on `Fin N`) such that:
   - `WeakConvergesFromEmpty` and `∃ μ, IsKStable` hold unconditionally for all `k ≥ 1`, and
   - `WeakConverges ⊤ (conpCompleteProfile φ hk1).partnerRank k ↔ ¬ φ.Satisfiable` for all `k ≥ 2`
     (`weakConverges_conpCompleteProfile_iff`, and `k = 2` via `weakConverges_conpCompleteProfile_2_iff`).

**Complexity note (external facts outside Lean):** Lean has no built-in computational cost model.
coNP-hardness of deciding `WeakConverges` on complete strict preference profiles (`CompleteProfile`)
for each fixed `k ≥ 2` (or unary `k`) follows by combining `weakConverges_conpCompleteProfile_iff`
with two standard facts outside Lean:
(1) UNSAT (`¬ Formula.Satisfiable`) is coNP-complete, and
(2) the explicit linear-size construction runs in polynomial time in `|φ|` for each fixed `k ≥ 2`
    (or unary `k`).

**Scope and caveats:**
- The reduction uses complete strict preference profiles (`CompleteProfile`, so `Δ = N - 1`) and
  gives no complexity upper bound for `WeakConverges`.
- Every constructed instance carries the promise that `WeakConvergesFromEmpty` and `∃ μ, IsKStable`
  hold unconditionally (even for `k ≥ 1`).
-/
namespace Roommates.Convergence.WeakProfileCoNPComp

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.WeakProfileCoNP

/-! ## Section 1: General Master-List Completion Lemma -/

section MasterComplete

variable {α : Type*} [DecidableEq α]

/-- Master-list completion of an incomplete preference list `pref`: append all remaining
distinct vertices in the order of `master`. -/
def masterCompletePref (pref : α → List α) (master : List α) (x : α) : List α :=
  pref x ++ master.filter (fun z => decide (z ≠ x ∧ z ∉ pref x))

private theorem mem_masterTail_iff (pref : α → List α) {master : List α}
    (hmem : ∀ z, z ∈ master) (x y : α) :
    y ∈ master.filter (fun z => decide (z ≠ x ∧ z ∉ pref x)) ↔
      y ≠ x ∧ y ∉ pref x := by
  simp [List.mem_filter, hmem y]

theorem masterCompletePref_nodup (pref : α → List α) (master : List α)
    (hnodup_p : ∀ x, (pref x).Nodup) (hnodup_m : master.Nodup) (x : α) :
    (masterCompletePref pref master x).Nodup := by
  unfold masterCompletePref
  rw [List.nodup_append]
  refine ⟨hnodup_p x, hnodup_m.filter _, fun a ha b hb heq => ?_⟩
  subst heq
  simp [List.mem_filter] at hb
  exact hb.2.2 ha

theorem masterCompletePref_irrefl (pref : α → List α) (master : List α)
    (hirrefl : ∀ x, x ∉ pref x) (x : α) :
    x ∉ masterCompletePref pref master x := by
  unfold masterCompletePref
  rw [List.mem_append]
  rintro (h | h)
  · exact hirrefl x h
  · simp [List.mem_filter] at h

theorem masterCompletePref_complete (pref : α → List α) {master : List α}
    (hmem : ∀ z, z ∈ master) (x y : α) (hne : y ≠ x) :
    y ∈ masterCompletePref pref master x := by
  unfold masterCompletePref
  rw [List.mem_append]
  by_cases h : y ∈ pref x
  · exact Or.inl h
  · exact Or.inr ((mem_masterTail_iff pref hmem x y).mpr ⟨hne, h⟩)

/-- Complete strict profile on `⊤ : SimpleGraph α` built by master-list completion. -/
def masterCompleteProfile [Fintype α] (pref : α → List α) (master : List α)
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master) :
    GraphProfile (⊤ : SimpleGraph α) :=
  completeListProfile (masterCompletePref pref master)
    (masterCompletePref_nodup pref master hnodup_p hnodup_m)
    (masterCompletePref_irrefl pref master hirrefl)
    (masterCompletePref_complete pref hmem)

private theorem listRank_masterComplete_of_mem {pref : α → List α} {master : List α}
    (hirrefl : ∀ x, x ∉ pref x) {x y : α} (hy : y ∈ pref x) :
    listRank (masterCompletePref pref master) x y = listRank pref x y := by
  have hmem : y ∈ masterCompletePref pref master x := List.mem_append_left _ hy
  rw [listRank_of_mem _ (masterCompletePref_irrefl pref master hirrefl) hmem,
      listRank_of_mem _ hirrefl hy]
  unfold masterCompletePref
  rw [idxOf_append_left hy]

private theorem listRank_inc_self_le_masterComplete {pref : α → List α} {master : List α}
    (hirrefl : ∀ x, x ∉ pref x) (hmem : ∀ z, z ∈ master) {x y : α} (hnot : y ∉ pref x) :
    listRank pref x x ≤ listRank (masterCompletePref pref master) x y := by
  rw [listRank_self]
  by_cases hyx : y = x
  · subst hyx
    rw [listRank_self]
    unfold masterCompletePref
    rw [List.length_append]
    omega
  · have hm : y ∈ masterCompletePref pref master x :=
      masterCompletePref_complete pref hmem x y hyx
    rw [listRank_of_mem _ (masterCompletePref_irrefl pref master hirrefl) hm]
    unfold masterCompletePref
    rw [idxOf_append_right hnot]
    omega

private theorem idxOf_filter_lt_iff {l : List α} (p : α → Bool) {a b : α}
    (ha : a ∈ l.filter p) (hb : b ∈ l.filter p) :
    (l.filter p).idxOf a < (l.filter p).idxOf b ↔ l.idxOf a < l.idxOf b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.filter_cons] at ha hb ⊢
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte] at ha hb ⊢
      by_cases hxa : x = a <;> by_cases hxb : x = b
      · subst hxa; subst hxb; simp
      · subst hxa
        have hne : (x == b) = false := beq_false_of_ne hxb
        simp [List.idxOf_cons, hne]
      · subst hxb
        have hne : (x == a) = false := beq_false_of_ne hxa
        simp [List.idxOf_cons, hne]
      · have hnea : (x == a) = false := beq_false_of_ne hxa
        have hneb : (x == b) = false := beq_false_of_ne hxb
        simp only [List.idxOf_cons, hnea, hneb, cond_false, Nat.add_lt_add_iff_right]
        have ha' : a ∈ xs.filter p := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hb' : b ∈ xs.filter p := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        exact ih ha' hb'
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
      have hxa : x ≠ a := fun h => by
        subst h; have := (List.mem_filter.mp ha).2; rw [hpf] at this; exact Bool.false_ne_true this
      have hxb : x ≠ b := fun h => by
        subst h; have := (List.mem_filter.mp hb).2; rw [hpf] at this; exact Bool.false_ne_true this
      have hnea : (x == a) = false := beq_false_of_ne hxa
      have hneb : (x == b) = false := beq_false_of_ne hxb
      simp only [List.idxOf_cons, hnea, hneb, cond_false, Nat.add_lt_add_iff_right]
      exact ih ha hb

private theorem listRank_masterComplete_tail_lt_iff {pref : α → List α} {master : List α}
    (hirrefl : ∀ x, x ∉ pref x) (hmem : ∀ z, z ∈ master)
    {x y z : α} (hyx : y ≠ x) (hzx : z ≠ x) (hny : y ∉ pref x) (hnz : z ∉ pref x) :
    listRank (masterCompletePref pref master) x y < listRank (masterCompletePref pref master) x z ↔
      master.idxOf y < master.idxOf z := by
  have hmy : y ∈ masterCompletePref pref master x := masterCompletePref_complete pref hmem x y hyx
  have hmz : z ∈ masterCompletePref pref master x := masterCompletePref_complete pref hmem x z hzx
  rw [listRank_of_mem _ (masterCompletePref_irrefl pref master hirrefl) hmy,
      listRank_of_mem _ (masterCompletePref_irrefl pref master hirrefl) hmz]
  unfold masterCompletePref
  rw [idxOf_append_right hny, idxOf_append_right hnz]
  have hty := (mem_masterTail_iff pref hmem x y).mpr ⟨hyx, hny⟩
  have htz := (mem_masterTail_iff pref hmem x z).mpr ⟨hzx, hnz⟩
  have hlt := idxOf_filter_lt_iff (fun w => decide (w ≠ x ∧ w ∉ pref x)) hty htz
  omega

omit [DecidableEq α] in
private theorem restrG_invol {G : SimpleGraph α} [DecidableRel G.Adj] (μ : Matching α) :
    Function.Involutive (fun x => if G.Adj x (μ.val x) then μ.val x else x) := by
  intro x; dsimp only
  by_cases h : G.Adj x (μ.val x)
  · rw [if_pos h]
    have h' : G.Adj (μ.val x) (μ.val (μ.val x)) := by rw [μ.property]; exact h.symm
    rw [if_pos h', μ.property]
  · rw [if_neg h, if_neg h]

/-- Restrict any matching `μ` to edges present in `G`, leaving endpoints of non-`G`-edges single. -/
def restrG (G : SimpleGraph α) [DecidableRel G.Adj] (μ : Matching α) : Matching α :=
  ⟨(restrG_invol (G := G) μ).toPerm _, fun x => restrG_invol (G := G) μ x⟩

omit [DecidableEq α] in
private theorem restrG_apply (G : SimpleGraph α) [DecidableRel G.Adj] (μ : Matching α) (x : α) :
    (restrG G μ).val x = if G.Adj x (μ.val x) then μ.val x else x := rfl

omit [DecidableEq α] in
private theorem restrG_isAcceptable (G : SimpleGraph α) [DecidableRel G.Adj] (μ : Matching α) :
    IsAcceptable G (restrG G μ) := by
  intro x; rw [restrG_apply]
  by_cases h : G.Adj x (μ.val x)
  · rw [if_pos h]; exact Or.inr h
  · rw [if_neg h]; exact Or.inl rfl

omit [DecidableEq α] in
private theorem restrG_empty (G : SimpleGraph α) [DecidableRel G.Adj] :
    restrG G (emptyMatching α) = emptyMatching α := by
  apply Subtype.ext; apply Equiv.ext; intro x
  simp [restrG_apply, emptyMatching]

private theorem listRank_restrG_le {pref : α → List α} {master : List α}
    (hirrefl : ∀ x, x ∉ pref x) (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmem : ∀ z, z ∈ master) (μ : Matching α) (x : α) :
    listRank pref x ((restrG (listGraph pref hirrefl hsymm) μ).val x) ≤
      listRank (masterCompletePref pref master) x (μ.val x) := by
  rw [restrG_apply]
  by_cases h : (listGraph pref hirrefl hsymm).Adj x (μ.val x)
  · rw [if_pos h, listRank_masterComplete_of_mem hirrefl h]
  · rw [if_neg h]
    exact listRank_inc_self_le_masterComplete hirrefl hmem h

private theorem isKBlockingPair_top_of_restrG {pref : α → List α} {master : List α}
    (hirrefl : ∀ x, x ∉ pref x) (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmem : ∀ z, z ∈ master) {k : ℕ} {μ : Matching α} {a b : α}
    (hbp : IsKBlockingPair (listGraph pref hirrefl hsymm) (listRank pref) k
      (restrG (listGraph pref hirrefl hsymm) μ) a b) :
    IsKBlockingPair (⊤ : SimpleGraph α) (listRank (masterCompletePref pref master)) k μ a b := by
  rcases hbp with ⟨hab, hne, h1, h2⟩
  have hne_ab : a ≠ b := (listGraph pref hirrefl hsymm).ne_of_adj hab
  refine ⟨hne_ab, fun hμ => hne (by rw [restrG_apply, if_pos (hμ ▸ hab), hμ]), ?_, ?_⟩
  · rw [listRank_masterComplete_of_mem hirrefl hab]
    exact le_trans h1 (listRank_restrG_le hirrefl hsymm hmem μ a)
  · rw [listRank_masterComplete_of_mem hirrefl hab.symm]
    exact le_trans h2 (listRank_restrG_le hirrefl hsymm hmem μ b)

/-- Soundness of restriction: any `k`-stable matching on `⊤` restricts to a `k`-stable matching
in the incomplete acceptability graph `listGraph pref ...`. -/
theorem isKStable_restrG_of_top {pref : α → List α} {master : List α}
    (hirrefl : ∀ x, x ∉ pref x) (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmem : ∀ z, z ∈ master) {k : ℕ} {μ : Matching α}
    (hst : IsKStable (⊤ : SimpleGraph α) (listRank (masterCompletePref pref master)) k μ) :
    IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k
      (restrG (listGraph pref hirrefl hsymm) μ) :=
  ⟨restrG_isAcceptable _ μ, fun a b hbp => hst.2 a b (isKBlockingPair_top_of_restrG hirrefl hsymm hmem hbp)⟩

private theorem restrG_blockingMove_of_adj (G : SimpleGraph α) [DecidableRel G.Adj]
    (μ : Matching α) {a b : α} (hab : G.Adj a b) (hne : μ.val a ≠ b)
    (hne' : (restrG G μ).val a ≠ b) :
    restrG G (blockingMove μ (G.ne_of_adj hab) hne) =
      blockingMove (restrG G μ) (G.ne_of_adj hab) hne' := by
  apply Subtype.ext; apply Equiv.ext; intro x
  have hne_ab : a ≠ b := G.ne_of_adj hab
  rw [restrG_apply]
  change (if G.Adj x (blockingMoveFun μ a b x) then blockingMoveFun μ a b x else x) =
    blockingMoveFun (restrG G μ) a b x
  unfold blockingMoveFun
  by_cases hxa : x = a
  · subst hxa; rw [if_pos rfl, if_pos rfl, if_pos hab]
  · by_cases hxb : x = b
    · subst hxb; rw [if_neg hxa, if_pos rfl, if_neg hxa, if_pos rfl, if_pos hab.symm]
    · by_cases hxma : x = μ.val a
      · subst hxma
        have hxmb : μ.val a ≠ μ.val b := fun h => hne_ab (μ.val.injective h)
        rw [if_neg hxa, if_neg hxb, if_pos (Or.inl rfl), if_neg (G.loopless _)]
        rw [if_neg hxa, if_neg hxb]
        by_cases hadj_a : G.Adj a (μ.val a)
        · have heq : μ.val a = (restrG G μ).val a := by rw [restrG_apply, if_pos hadj_a]
          rw [if_pos (Or.inl heq)]
        · have hna : μ.val a ≠ (restrG G μ).val a := by rw [restrG_apply, if_neg hadj_a]; exact hxa
          have hnb : μ.val a ≠ (restrG G μ).val b := by
            rw [restrG_apply]; split_ifs
            · exact hxmb
            · exact hxb
          rw [if_neg (not_or.mpr ⟨hna, hnb⟩), restrG_apply, μ.property, if_neg (fun h => hadj_a h.symm)]
      · by_cases hxmb : x = μ.val b
        · subst hxmb
          rw [if_neg hxa, if_neg hxb, if_pos (Or.inr rfl), if_neg (G.loopless _)]
          rw [if_neg hxa, if_neg hxb]
          have hna : μ.val b ≠ (restrG G μ).val a := by
            rw [restrG_apply]; split_ifs
            · exact hxma
            · exact hxa
          by_cases hadj_b : G.Adj b (μ.val b)
          · have heq : μ.val b = (restrG G μ).val b := by rw [restrG_apply, if_pos hadj_b]
            rw [if_pos (Or.inr heq)]
          · have hnb : μ.val b ≠ (restrG G μ).val b := by rw [restrG_apply, if_neg hadj_b]; exact hxb
            rw [if_neg (not_or.mpr ⟨hna, hnb⟩), restrG_apply, μ.property, if_neg (fun h => hadj_b h.symm)]
        · have hna : x ≠ (restrG G μ).val a := by
            rw [restrG_apply]; split_ifs
            · exact hxma
            · exact hxa
          have hnb : x ≠ (restrG G μ).val b := by
            rw [restrG_apply]; split_ifs
            · exact hxmb
            · exact hxb
          rw [if_neg hxa, if_neg hxb, if_neg (not_or.mpr ⟨hxma, hxmb⟩),
              if_neg hxa, if_neg hxb, if_neg (not_or.mpr ⟨hna, hnb⟩), restrG_apply]

private theorem kReachable_top_of_restrG {pref : α → List α} {master : List α}
    (hirrefl : ∀ x, x ∉ pref x) (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmem : ∀ z, z ∈ master) {k : ℕ} {μ₀ ν : Matching α}
    (hr : KReachable (listGraph pref hirrefl hsymm) (listRank pref) k
      (restrG (listGraph pref hirrefl hsymm) μ₀) ν) :
    ∃ μ₁ : Matching α,
      KReachable (⊤ : SimpleGraph α) (listRank (masterCompletePref pref master)) k μ₀ μ₁ ∧
      restrG (listGraph pref hirrefl hsymm) μ₁ = ν := by
  let G := listGraph pref hirrefl hsymm
  have hgen : ∀ ν₁ ν₂, KReachable G (listRank pref) k ν₁ ν₂ →
      ∀ μ, restrG G μ = ν₁ →
      ∃ μ', KReachable (⊤ : SimpleGraph α) (listRank (masterCompletePref pref master)) k μ μ' ∧
        restrG G μ' = ν₂ := by
    intro ν₁ ν₂ hreach
    induction hreach with
    | refl => intro μ hμ; exact ⟨μ, .refl, hμ⟩
    | tail _ hstep ih =>
      intro μ hμ
      obtain ⟨μ₁, hr₁, hμ₁⟩ := ih μ hμ
      subst hμ₁
      rcases hstep with ⟨_, a, b, hbp, hnext⟩
      have hbp_top := isKBlockingPair_top_of_restrG hirrefl hsymm hmem hbp
      have hne_top : μ₁.val a ≠ b := hbp_top.2.1
      let μ₂ := blockingMove μ₁ (G.ne_of_adj hbp.1) hne_top
      have hstep_top : KBlockingStep (⊤ : SimpleGraph α)
          (listRank (masterCompletePref pref master)) k μ₁ μ₂ :=
        ⟨fun x => by by_cases h : μ₁.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h),
          a, b, hbp_top, rfl⟩
      exact ⟨μ₂, hr₁.tail hstep_top, by rw [hnext]; exact restrG_blockingMove_of_adj G μ₁ hbp.1 hne_top hbp.2.1⟩
  exact hgen _ _ hr μ₀ rfl

private theorem geom_sum_lt (B : ℕ) : ∀ d : ℕ,
    ∑ j ∈ Finset.range d, B * (B + 1) ^ j < (B + 1) ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := geom_sum_lt B d
    have hmul : (B + 1) ^ d * (B + 1) = (B + 1) ^ d + B * (B + 1) ^ d := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ((B + 1) ^ d) B, Nat.add_comm]
    omega

/-- General master-list completion lifting lemma: if `μ₁` satisfies `restrG G μ₁ = ν` where `ν` is
`k`-stable in `G` (`k ≥ 1`), every `G`-edge touching a `ν`-single vertex `b` is rejected by its
other endpoint `a`, and no two `ν`-single vertices are `G`-adjacent, then `μ₁` reaches a `k`-stable
matching on `⊤` using only non-`G`-edges inside the set of `ν`-single vertices. -/
private theorem reach_kStable_top_of_restrG_kStable [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} (hk : 1 ≤ k) {μ₁ ν : Matching α}
    (hrestr : restrG (listGraph pref hirrefl hsymm) μ₁ = ν)
    (hν : IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν)
    (hno_single : ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val b = b →
      listRank pref a (ν.val a) < listRank pref a b + k)
    (hindep : ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val a = a → ν.val b = b → False) :
    ∃ μ₂ : Matching α,
      KReachable (⊤ : SimpleGraph α) (listRank (masterCompletePref pref master)) k μ₁ μ₂ ∧
      IsKStable (⊤ : SimpleGraph α) (listRank (masterCompletePref pref master)) k μ₂ := by
  let G := listGraph pref hirrefl hsymm
  let rkC := listRank (masterCompletePref pref master)
  let N := master.length
  let B := N + 1
  let U : Finset α := Finset.univ.filter (fun x => ν.val x = x)
  let phi : Matching α → ℕ := fun μ =>
    ∑ x ∈ U, (B + 1) ^ (N - 1 - master.idxOf x) * rkC x (μ.val x)
  have hlen_c : ∀ x : α, (masterCompletePref pref master x).length ≤ N := fun x => by
    have hnd := masterCompletePref_nodup pref master hnodup_p hnodup_m x
    have h2 : Fintype.card α ≤ master.length := by
      rw [← Finset.card_univ]
      calc (Finset.univ : Finset α).card ≤ master.toFinset.card :=
            Finset.card_le_card (fun y _ => List.mem_toFinset.mpr (hmem y))
        _ = master.length := List.toFinset_card_of_nodup hnodup_m
    have hcard : (masterCompletePref pref master x).toFinset.card ≤ Fintype.card α :=
      Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hnd] at hcard
    exact le_trans hcard h2
  have hrk_le : ∀ (μ : Matching α) (x : α), rkC x (μ.val x) ≤ B := fun μ x => by
    change listRank (masterCompletePref pref master) x (μ.val x) ≤ N + 1
    by_cases h : μ.val x = x
    · rw [h, listRank_self]; have := hlen_c x; omega
    · have hm := masterCompletePref_complete pref hmem x (μ.val x) h
      rw [listRank_of_mem _ (masterCompletePref_irrefl pref master hirrefl) hm]
      have hlt : (masterCompletePref pref master x).idxOf (μ.val x) <
          (masterCompletePref pref master x).length := List.idxOf_lt_length_iff.mpr hm
      have := hlen_c x; omega
  have hdesc : ∀ (m : ℕ) (μ : Matching α), phi μ = m → restrG G μ = ν →
      ∃ μ₂ : Matching α, KReachable (⊤ : SimpleGraph α) rkC k μ μ₂ ∧
        restrG G μ₂ = ν ∧ ∀ a ∈ U, ∀ b ∈ U, ¬ IsKBlockingPair (⊤ : SimpleGraph α) rkC k μ₂ a b := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro μ hphi hres
      by_cases hex : ∃ a ∈ U, ∃ b ∈ U, IsKBlockingPair (⊤ : SimpleGraph α) rkC k μ a b
      · rcases hex with ⟨a₀, ha₀, b₀, hb₀, hbp₀⟩
        have hpos_ne : master.idxOf a₀ ≠ master.idxOf b₀ := fun heq => by
          have ha' : master.idxOf a₀ < master.length := List.idxOf_lt_length_iff.mpr (hmem a₀)
          have hb' : master.idxOf b₀ < master.length := List.idxOf_lt_length_iff.mpr (hmem b₀)
          have := (List.getElem_idxOf ha').symm.trans ((by simp [heq]) : master[master.idxOf a₀]'ha' = master[master.idxOf b₀]'hb')
          exact hbp₀.1 (this.trans (List.getElem_idxOf hb'))
        have hord : ∃ a ∈ U, ∃ b ∈ U, master.idxOf a < master.idxOf b ∧
            IsKBlockingPair (⊤ : SimpleGraph α) rkC k μ a b := by
          rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
          · exact ⟨a₀, ha₀, b₀, hb₀, hlt, hbp₀⟩
          · exact ⟨b₀, hb₀, a₀, ha₀, hgt,
              ⟨hbp₀.1.symm, fun h => hbp₀.2.1 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm),
                hbp₀.2.2.2, hbp₀.2.2.1⟩⟩
        rcases hord with ⟨a, ha, b, hb, hidx_lt, hbp⟩
        let μ' := blockingMove μ hbp.1 hbp.2.1
        have hstep : KBlockingStep (⊤ : SimpleGraph α) rkC k μ μ' :=
          ⟨fun x => by by_cases h : μ.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h),
            a, b, hbp, rfl⟩
        have hmemU : ∀ x ∈ U, ν.val x = x := fun x hx => (Finset.mem_filter.mp hx).2
        have hnotadjU : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y := fun x hx y hy hadj =>
          hindep x y hadj (hmemU x hx) (hmemU y hy)
        have hres' : restrG G μ' = ν := by
          apply Subtype.ext; apply Equiv.ext; intro x
          rw [← hres, restrG_apply, restrG_apply]
          change (if G.Adj x (blockingMoveFun μ a b x) then blockingMoveFun μ a b x else x) =
            if G.Adj x (μ.val x) then μ.val x else x
          have hmaU : μ.val a ∈ U := by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            rw [← hres, restrG_apply]
            have hn : ¬ G.Adj a (μ.val a) := fun hadj => by
              have h1 : (restrG G μ).val a = μ.val a := by rw [restrG_apply, if_pos hadj]
              rw [hres, hmemU a ha] at h1; exact G.ne_of_adj hadj h1
            rw [μ.property, if_neg (fun h => hn h.symm)]
          have hmbU : μ.val b ∈ U := by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            rw [← hres, restrG_apply]
            have hn : ¬ G.Adj b (μ.val b) := fun hadj => by
              have h1 : (restrG G μ).val b = μ.val b := by rw [restrG_apply, if_pos hadj]
              rw [hres, hmemU b hb] at h1; exact G.ne_of_adj hadj h1
            rw [μ.property, if_neg (fun h => hn h.symm)]
          unfold blockingMoveFun
          by_cases hxa : x = a
          · subst hxa; rw [if_pos rfl, if_neg (hnotadjU x ha b hb), if_neg (hnotadjU x ha (μ.val x) hmaU)]
          · by_cases hxb : x = b
            · subst hxb; rw [if_neg hxa, if_pos rfl, if_neg (hnotadjU x hb a ha), if_neg (hnotadjU x hb (μ.val x) hmbU)]
            · by_cases hxab : x = μ.val a ∨ x = μ.val b
              · rw [if_neg hxa, if_neg hxb, if_pos hxab, if_neg (G.loopless x)]
                rcases hxab with h1 | h2
                · rw [h1, μ.property, if_neg (hnotadjU _ hmaU a ha)]
                · rw [h2, μ.property, if_neg (hnotadjU _ hmbU b hb)]
              · rw [if_neg hxa, if_neg hxb, if_neg hxab]
        have hlt_phi : phi μ' < phi μ := by
          have hlt_x : ∀ x ∈ U, master.idxOf x < master.idxOf a → μ'.val x = μ.val x := by
            intro x hx hxa_lt
            have hxa : x ≠ a := fun h => by subst h; omega
            have hxb : x ≠ b := fun h => by subst h; omega
            have hxma : x ≠ μ.val a := fun h => by
              have hlt := (listRank_masterComplete_tail_lt_iff hirrefl hmem hxa hbp.1.symm
                (hnotadjU a ha x hx) (hnotadjU a ha b hb)).mpr (lt_trans hxa_lt hidx_lt)
              have h1 := hbp.2.2.1; rw [← h] at h1; change rkC a x < rkC a b at hlt; omega
            have hxmb : x ≠ μ.val b := fun h => by
              have hlt := (listRank_masterComplete_tail_lt_iff hirrefl hmem hxb hbp.1
                (hnotadjU b hb x hx) (hnotadjU b hb a ha)).mpr hxa_lt
              have h2 := hbp.2.2.2; rw [← h] at h2; change rkC b x < rkC b a at hlt; omega
            show blockingMoveFun μ a b x = μ.val x
            unfold blockingMoveFun
            rw [if_neg hxa, if_neg hxb, if_neg (not_or.mpr ⟨hxma, hxmb⟩)]
          have ha_drop : rkC a (μ'.val a) + 1 ≤ rkC a (μ.val a) := by
            have hμ'a : μ'.val a = b := by show blockingMoveFun μ a b a = b; simp [blockingMoveFun]
            rw [hμ'a]; have h1 := hbp.2.2.1; omega
          let d := N - 1 - master.idxOf a
          let Ulo := U.filter (fun x => master.idxOf x < master.idxOf a)
          let Uhi := U.filter (fun x => master.idxOf a < master.idxOf x)
          have hpart : ∀ f : α → ℕ, ∑ x ∈ U, f x = (∑ x ∈ Ulo, f x) + f a + ∑ x ∈ Uhi, f x := by
            intro f
            have hsplit : U = Ulo ∪ ({a} ∪ Uhi) := by
              ext x; simp only [Ulo, Uhi, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · intro hx
                rcases lt_trichotomy (master.idxOf x) (master.idxOf a) with h1 | h2 | h3
                · exact Or.inl ⟨hx, h1⟩
                · right; left
                  have hx' := List.idxOf_lt_length_iff.mpr (hmem x)
                  have ha' := List.idxOf_lt_length_iff.mpr (hmem a)
                  exact ((List.getElem_idxOf hx').symm.trans (by simp [h2])).trans (List.getElem_idxOf ha')
                · exact Or.inr (Or.inr ⟨hx, h3⟩)
              · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩) <;> assumption
            have hdisj1 : Disjoint Ulo ({a} ∪ Uhi) := by
              rw [Finset.disjoint_left]; intro x hx hy
              simp only [Ulo, Uhi, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hx hy
              rcases hy with rfl | ⟨_, hgt⟩ <;> omega
            have hdisj2 : Disjoint ({a} : Finset α) Uhi := by
              rw [Finset.disjoint_singleton_left]; simp [Uhi]
            rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]; omega
          have hlo_eq : ∑ x ∈ Ulo, (B + 1) ^ (N - 1 - master.idxOf x) * rkC x (μ'.val x) =
              ∑ x ∈ Ulo, (B + 1) ^ (N - 1 - master.idxOf x) * rkC x (μ.val x) :=
            Finset.sum_congr rfl (fun x hx => by
              have hxf := Finset.mem_filter.mp hx; rw [hlt_x x hxf.1 hxf.2])
          have hhi_bound : ∑ x ∈ Uhi, (B + 1) ^ (N - 1 - master.idxOf x) * rkC x (μ'.val x) <
              (B + 1) ^ d := by
            have hstep1 : ∑ x ∈ Uhi, (B + 1) ^ (N - 1 - master.idxOf x) * rkC x (μ'.val x) ≤
                ∑ x ∈ Uhi, B * (B + 1) ^ (N - 1 - master.idxOf x) :=
              Finset.sum_le_sum fun x _ => by
                rw [mul_comm]; exact Nat.mul_le_mul_right _ (hrk_le μ' x)
            let g : α → ℕ := fun x => N - 1 - master.idxOf x
            have hinj : Set.InjOn g ↑Uhi := by
              intro x hx y hy hxy
              have hx' := List.idxOf_lt_length_iff.mpr (hmem x)
              have hy' := List.idxOf_lt_length_iff.mpr (hmem y)
              have hidx_eq : master.idxOf x = master.idxOf y := by dsimp [g] at hxy; omega
              exact ((List.getElem_idxOf hx').symm.trans (by simp [hidx_eq])).trans (List.getElem_idxOf hy')
            have himg : Uhi.image g ⊆ Finset.range d := by
              intro j hj
              rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
              have hxf := (Finset.mem_filter.mp hx).2
              have hx' := List.idxOf_lt_length_iff.mpr (hmem x)
              rw [Finset.mem_range]; dsimp [g, d]; omega
            have hstep2 : ∑ x ∈ Uhi, B * (B + 1) ^ g x = ∑ j ∈ Uhi.image g, B * (B + 1) ^ j :=
              (Finset.sum_image (f := fun j => B * (B + 1) ^ j) (fun x hx y hy hxy => hinj hx hy hxy)).symm
            have hstep3 : ∑ j ∈ Uhi.image g, B * (B + 1) ^ j ≤
                ∑ j ∈ Finset.range d, B * (B + 1) ^ j :=
              Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Nat.zero_le _)
            exact lt_of_le_of_lt (le_trans hstep1 (hstep2 ▸ hstep3)) (geom_sum_lt B d)
          have ha_term : (B + 1) ^ d * rkC a (μ'.val a) + (B + 1) ^ d ≤
              (B + 1) ^ d * rkC a (μ.val a) := by
            calc (B + 1) ^ d * rkC a (μ'.val a) + (B + 1) ^ d
                = (B + 1) ^ d * (rkC a (μ'.val a) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ ≤ (B + 1) ^ d * rkC a (μ.val a) := Nat.mul_le_mul_left _ ha_drop
          dsimp only [phi]
          rw [hpart (fun x => (B + 1) ^ (N - 1 - master.idxOf x) * rkC x (μ'.val x)),
              hpart (fun x => (B + 1) ^ (N - 1 - master.idxOf x) * rkC x (μ.val x)),
              hlo_eq]
          change _ + (B + 1) ^ d * rkC a (μ'.val a) + _ < _ + (B + 1) ^ d * rkC a (μ.val a) + _
          omega
        obtain ⟨μ₂, hr₂, hres₂, hno₂⟩ := ih (phi μ') (hphi ▸ hlt_phi) μ' rfl hres'
        exact ⟨μ₂, Relation.ReflTransGen.head hstep hr₂, hres₂, hno₂⟩
      · push_neg at hex
        exact ⟨μ, .refl, hres, hex⟩
  obtain ⟨μ₂, hr₂, hres₂, hno₂⟩ := hdesc (phi μ₁) μ₁ rfl hrestr
  refine ⟨μ₂, hr₂, fun x => by by_cases h : μ₂.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
  intro a b hbp
  have hmemU_iff : ∀ x, x ∈ U ↔ ν.val x = x := fun x => by simp [U]
  by_cases hadj : G.Adj a b
  · by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · exact hindep a b hadj ((hmemU_iff a).mp ha) ((hmemU_iff b).mp hb)
    · have hvb : G.Adj b (μ₂.val b) := by
        by_contra hnot; exact hb ((hmemU_iff b).mpr (by rw [← hres₂, restrG_apply, if_neg hnot]))
      have hμ2b : μ₂.val b = ν.val b := by rw [← hres₂, restrG_apply, if_pos hvb]
      have hlt := hno_single b a hadj.symm ((hmemU_iff a).mp ha)
      have h2 := hbp.2.2.2
      rw [listRank_masterComplete_of_mem hirrefl hadj.symm, hμ2b,
          listRank_masterComplete_of_mem hirrefl (hμ2b ▸ hvb)] at h2
      omega
    · have hva : G.Adj a (μ₂.val a) := by
        by_contra hnot; exact ha ((hmemU_iff a).mpr (by rw [← hres₂, restrG_apply, if_neg hnot]))
      have hμ2a : μ₂.val a = ν.val a := by rw [← hres₂, restrG_apply, if_pos hva]
      have hlt := hno_single a b hadj ((hmemU_iff b).mp hb)
      have h1 := hbp.2.2.1
      rw [listRank_masterComplete_of_mem hirrefl hadj, hμ2a,
          listRank_masterComplete_of_mem hirrefl (hμ2a ▸ hva)] at h1
      omega
    · have hva : G.Adj a (μ₂.val a) := by
        by_contra hnot; exact ha ((hmemU_iff a).mpr (by rw [← hres₂, restrG_apply, if_neg hnot]))
      have hvb : G.Adj b (μ₂.val b) := by
        by_contra hnot; exact hb ((hmemU_iff b).mpr (by rw [← hres₂, restrG_apply, if_neg hnot]))
      have hμ2a : μ₂.val a = ν.val a := by rw [← hres₂, restrG_apply, if_pos hva]
      have hμ2b : μ₂.val b = ν.val b := by rw [← hres₂, restrG_apply, if_pos hvb]
      apply hν.2 a b
      refine ⟨hadj, fun h => hbp.2.1 (by rw [hμ2a, h]), ?_, ?_⟩
      · have h1 := hbp.2.2.1
        rw [listRank_masterComplete_of_mem hirrefl hadj,
            listRank_masterComplete_of_mem hirrefl hva, hμ2a] at h1; exact h1
      · have h2 := hbp.2.2.2
        rw [listRank_masterComplete_of_mem hirrefl hadj.symm,
            listRank_masterComplete_of_mem hirrefl hvb, hμ2b] at h2; exact h2
  · by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · exact hno₂ a ha b hb hbp
      · have hvb : G.Adj b (μ₂.val b) := by
          by_contra hnot; exact hb ((hmemU_iff b).mpr (by rw [← hres₂, restrG_apply, if_neg hnot]))
        have h2 := hbp.2.2.2
        have hlt_b : listRank (masterCompletePref pref master) b (μ₂.val b) < listRank pref b b := by
          rw [listRank_masterComplete_of_mem hirrefl hvb, listRank_of_mem _ hirrefl hvb, listRank_self]
          have := List.idxOf_lt_length_iff.mpr hvb; omega
        have hge_a : listRank pref b b ≤ listRank (masterCompletePref pref master) b a :=
          listRank_inc_self_le_masterComplete hirrefl hmem (fun h => hadj (hsymm b a h))
        omega
    · have hva : G.Adj a (μ₂.val a) := by
        by_contra hnot; exact ha ((hmemU_iff a).mpr (by rw [← hres₂, restrG_apply, if_neg hnot]))
      have h1 := hbp.2.2.1
      have hlt_a : listRank (masterCompletePref pref master) a (μ₂.val a) < listRank pref a a := by
        rw [listRank_masterComplete_of_mem hirrefl hva, listRank_of_mem _ hirrefl hva, listRank_self]
        have := List.idxOf_lt_length_iff.mpr hva; omega
      have hge_b : listRank pref a a ≤ listRank (masterCompletePref pref master) a b :=
        listRank_inc_self_le_masterComplete hirrefl hmem hadj
      omega

/-- **General Master-List Completion Lifting (`WeakConverges`)**: if `(listGraph pref, listRank pref)`
weakly `k`-converges (`k ≥ 1`) and every `k`-stable matching `ν` of `listGraph pref` satisfies the
single-rejection and single-independence conditions, then `masterCompleteProfile pref master` on `⊤`
also weakly `k`-converges. -/
theorem weakConverges_masterComplete_of_inc [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} (hk : 1 ≤ k)
    (hwc : WeakConverges (listGraph pref hirrefl hsymm) (listRank pref) k)
    (hno_single : ∀ ν : Matching α, IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν →
      ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val b = b →
        listRank pref a (ν.val a) < listRank pref a b + k)
    (hindep : ∀ ν : Matching α, IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν →
      ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val a = a → ν.val b = b → False) :
    WeakConverges (⊤ : SimpleGraph α)
      (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k := by
  intro μ₀ _
  obtain ⟨ν, hr_inc, hν⟩ := hwc (restrG (listGraph pref hirrefl hsymm) μ₀) (restrG_isAcceptable _ μ₀)
  obtain ⟨μ₁, hr₁, hres₁⟩ := kReachable_top_of_restrG hirrefl hsymm hmem hr_inc
  obtain ⟨μ₂, hr₂, hst₂⟩ := reach_kStable_top_of_restrG_kStable hnodup_p hirrefl hsymm hnodup_m hmem
    hk hres₁ hν (hno_single ν hν) (hindep ν hν)
  exact ⟨μ₂, hr₁.trans hr₂, hst₂⟩

/-- **General Master-List Completion Lifting (`WeakConvergesFromEmpty`)**. -/
theorem weakConvergesFromEmpty_masterComplete_of_inc [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} (hk : 1 ≤ k)
    (hwc : WeakConvergesFromEmpty (listGraph pref hirrefl hsymm) (listRank pref) k)
    (hno_single : ∀ ν : Matching α, IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν →
      ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val b = b →
        listRank pref a (ν.val a) < listRank pref a b + k)
    (hindep : ∀ ν : Matching α, IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν →
      ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val a = a → ν.val b = b → False) :
    WeakConvergesFromEmpty (⊤ : SimpleGraph α)
      (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k := by
  obtain ⟨ν, hr_inc, hν⟩ := hwc
  rw [← restrG_empty (listGraph pref hirrefl hsymm)] at hr_inc
  obtain ⟨μ₁, hr₁, hres₁⟩ := kReachable_top_of_restrG hirrefl hsymm hmem hr_inc
  obtain ⟨μ₂, hr₂, hst₂⟩ := reach_kStable_top_of_restrG_kStable hnodup_p hirrefl hsymm hnodup_m hmem
    hk hres₁ hν (hno_single ν hν) (hindep ν hν)
  exact ⟨μ₂, hr₁.trans hr₂, hst₂⟩

/-- **General Master-List Completion Equivalence for Existence of a `k`-Stable Matching**. -/
theorem exists_isKStable_masterComplete_iff_inc [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} (hk : 1 ≤ k)
    (hno_single : ∀ ν : Matching α, IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν →
      ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val b = b →
        listRank pref a (ν.val a) < listRank pref a b + k)
    (hindep : ∀ ν : Matching α, IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν →
      ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val a = a → ν.val b = b → False) :
    (∃ μ : Matching α, IsKStable (⊤ : SimpleGraph α)
      (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k μ) ↔
    (∃ ν : Matching α, IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν) := by
  constructor
  · rintro ⟨μ, hst⟩
    exact ⟨restrG (listGraph pref hirrefl hsymm) μ, isKStable_restrG_of_top hirrefl hsymm hmem hst⟩
  · rintro ⟨ν, hν⟩
    have hres : restrG (listGraph pref hirrefl hsymm) ν = ν := by
      apply Subtype.ext; apply Equiv.ext; intro x
      rw [restrG_apply]
      rcases hν.1 x with h | h
      · rw [h, if_neg ((listGraph pref hirrefl hsymm).loopless x)]
      · rw [if_pos h]
    obtain ⟨μ₂, _, hst₂⟩ := reach_kStable_top_of_restrG_kStable hnodup_p hirrefl hsymm hnodup_m hmem
      hk hres hν (hno_single ν hν) (hindep ν hν)
    exact ⟨μ₂, hst₂⟩


/-- Every matching is acceptable on the complete graph `⊤`. -/
private theorem isAcc_top {γ : Type*} (μ : Matching γ) : IsAcceptable (⊤ : SimpleGraph γ) μ :=
  fun x => by by_cases h : μ.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h)

/-- Conjugation of a matching by a vertex equivalence `e : β ≃ α`. -/
private def conjMatching {α β : Type*} (e : β ≃ α) (μ : Matching α) : Matching β :=
  ⟨e.trans (μ.val.trans e.symm), fun x => by simp only [Equiv.trans_apply, Equiv.apply_symm_apply]; rw [μ.property, Equiv.symm_apply_apply]⟩

private theorem conjMatching_blockingMove {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (μ : Matching α) {a b : α} (hne : a ≠ b) (hnm : μ.val a ≠ b) :
    conjMatching e (blockingMove μ hne hnm) =
      blockingMove (conjMatching e μ) (fun h => hne (e.symm.injective h))
        (fun h => hnm (by have := congrArg e h; simp [conjMatching] at this; exact this)) := by
  apply Subtype.ext; apply Equiv.ext; intro x
  change e.symm (blockingMoveFun μ a b (e x)) =
    blockingMoveFun (conjMatching e μ) (e.symm a) (e.symm b) x
  unfold blockingMoveFun
  by_cases hxa : e x = a
  · have hxa' : x = e.symm a := by rw [← hxa, e.symm_apply_apply]
    rw [if_pos hxa, if_pos hxa']
  · have hxa' : x ≠ e.symm a := fun h => hxa (by rw [h, e.apply_symm_apply])
    rw [if_neg hxa, if_neg hxa']
    by_cases hxb : e x = b
    · have hxb' : x = e.symm b := by rw [← hxb, e.symm_apply_apply]
      rw [if_pos hxb, if_pos hxb']
    · have hxb' : x ≠ e.symm b := fun h => hxb (by rw [h, e.apply_symm_apply])
      rw [if_neg hxb, if_neg hxb']
      have hcond : (e x = μ.val a ∨ e x = μ.val b) ↔
          (x = (conjMatching e μ).val (e.symm a) ∨ x = (conjMatching e μ).val (e.symm b)) := by
        simp only [conjMatching, Equiv.trans_apply, Equiv.apply_symm_apply]
        constructor
        · rintro (h | h)
          · exact Or.inl (e.injective (by simpa using h))
          · exact Or.inr (e.injective (by simpa using h))
        · rintro (h | h)
          · exact Or.inl (by simpa using congrArg e h)
          · exact Or.inr (by simpa using congrArg e h)
      by_cases h : e x = μ.val a ∨ e x = μ.val b
      · rw [if_pos h, if_pos (hcond.mp h), e.symm_apply_apply]
      · rw [if_neg h, if_neg (mt hcond.mpr h)]; rfl

private theorem kReachable_conj_complete {α : Type*} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α) {k : ℕ}
    {μ₁ μ₂ : Matching α}
    (hr : KReachable (⊤ : SimpleGraph α) p.rank k μ₁ μ₂) :
    KReachable (⊤ : SimpleGraph (Fin (Fintype.card α)))
      (graphProfileTopToComplete p e).partnerRank k
      (conjMatching e μ₁) (conjMatching e μ₂) := by
  induction hr with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases hstep with ⟨_, a, b, hbp, rfl⟩
    refine ih.tail ⟨isAcc_top _,
      e.symm a, e.symm b, ?_, conjMatching_blockingMove e _ hbp.1 hbp.2.1⟩
    refine ⟨fun h => hbp.1 (e.symm.injective h),
      fun h => hbp.2.1 (by have := congrArg e h; simp [conjMatching] at this; exact this), ?_, ?_⟩
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank]
      simp [conjMatching, hbp.2.2.1]
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank]
      simp [conjMatching, hbp.2.2.2]

private theorem isKStable_conj_complete_iff {α : Type*} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α) {k : ℕ}
    (μ : Matching α) :
    IsKStable (⊤ : SimpleGraph (Fin (Fintype.card α)))
      (graphProfileTopToComplete p e).partnerRank k (conjMatching e μ) ↔
    IsKStable (⊤ : SimpleGraph α) p.rank k μ := by
  constructor
  · intro hst
    refine ⟨fun x => by by_cases h : μ.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
    intro a b hbp
    apply hst.2 (e.symm a) (e.symm b)
    refine ⟨fun h => hbp.1 (e.symm.injective h),
      fun h => hbp.2.1 (by have := congrArg e h; simp [conjMatching] at this; exact this), ?_, ?_⟩
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank]
      simp [conjMatching, hbp.2.2.1]
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank]
      simp [conjMatching, hbp.2.2.2]
  · intro hst
    refine ⟨fun x => by by_cases h : (conjMatching e μ).val x = x; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
    intro i j hbp
    apply hst.2 (e i) (e j)
    refine ⟨fun h => hbp.1 (e.injective h),
      fun h => hbp.2.1 (by apply e.injective; simpa [conjMatching] using h), ?_, ?_⟩
    · have h1 := hbp.2.2.1
      rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h1
      simpa [conjMatching] using h1
    · have h2 := hbp.2.2.2
      rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h2
      simpa [conjMatching] using h2

/-- Transport `WeakConverges` between `GraphProfile ⊤` on `α` and `CompleteProfile (Fintype.card α)`. -/
theorem weakConverges_graphProfileTopToComplete_iff {α : Type*} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α) (k : ℕ) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card α)))
      (graphProfileTopToComplete p e).partnerRank k ↔
    WeakConverges (⊤ : SimpleGraph α) p.rank k := by
  constructor
  · intro hwc μ₀ _
    obtain ⟨ν, hr, hst⟩ := hwc (conjMatching e μ₀) (fun x => by
      by_cases h : (conjMatching e μ₀).val x = x; exact Or.inl h; exact Or.inr (Ne.symm h))
    have hconj_back : ∀ μ₁ μ₂ : Matching (Fin (Fintype.card α)),
        KReachable (⊤ : SimpleGraph (Fin (Fintype.card α)))
          (graphProfileTopToComplete p e).partnerRank k μ₁ μ₂ →
        KReachable (⊤ : SimpleGraph α) p.rank k (conjMatching e.symm μ₁) (conjMatching e.symm μ₂) := by
      intro μ₁ μ₂ h; induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        rcases hs with ⟨_, i, j, hbp, rfl⟩
        refine ih.tail ⟨isAcc_top _,
          e i, e j, ?_, conjMatching_blockingMove e.symm _ hbp.1 hbp.2.1⟩
        refine ⟨fun h => hbp.1 (e.injective h),
          fun h => hbp.2.1 (by apply e.injective; simpa [conjMatching] using h), ?_, ?_⟩
        · have h1 := hbp.2.2.1
          rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h1
          simpa [conjMatching] using h1
        · have h2 := hbp.2.2.2
          rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h2
          simpa [conjMatching] using h2
    have hμ0 : conjMatching e.symm (conjMatching e μ₀) = μ₀ := by
      apply Subtype.ext; apply Equiv.ext; intro x; simp [conjMatching]
    have hν : conjMatching e (conjMatching e.symm ν) = ν := by
      apply Subtype.ext; apply Equiv.ext; intro x; simp [conjMatching]
    exact ⟨conjMatching e.symm ν, hμ0 ▸ hconj_back _ _ hr,
      (isKStable_conj_complete_iff p e (conjMatching e.symm ν)).mp (hν.symm ▸ hst)⟩
  · intro hwc μ₀ _
    obtain ⟨ν, hr, hst⟩ := hwc (conjMatching e.symm μ₀) (fun x => by
      by_cases h : (conjMatching e.symm μ₀).val x = x; exact Or.inl h; exact Or.inr (Ne.symm h))
    have hμ0 : conjMatching e (conjMatching e.symm μ₀) = μ₀ := by
      apply Subtype.ext; apply Equiv.ext; intro x; simp [conjMatching]
    exact ⟨conjMatching e ν, hμ0 ▸ kReachable_conj_complete p e hr,
      (isKStable_conj_complete_iff p e ν).mpr hst⟩

/-- Transport `WeakConvergesFromEmpty` between `GraphProfile ⊤` and `CompleteProfile`. -/
theorem weakConvergesFromEmpty_graphProfileTopToComplete_iff {α : Type*} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α) (k : ℕ) :
    WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin (Fintype.card α)))
      (graphProfileTopToComplete p e).partnerRank k ↔
    WeakConvergesFromEmpty (⊤ : SimpleGraph α) p.rank k := by
  have hemp : conjMatching e (emptyMatching α) = emptyMatching (Fin (Fintype.card α)) := by
    apply Subtype.ext; apply Equiv.ext; intro x; simp [conjMatching, emptyMatching]
  constructor
  · rintro ⟨ν, hr, hst⟩
    have hback : ∀ μ₁ μ₂ : Matching (Fin (Fintype.card α)),
        KReachable (⊤ : SimpleGraph (Fin (Fintype.card α)))
          (graphProfileTopToComplete p e).partnerRank k μ₁ μ₂ →
        KReachable (⊤ : SimpleGraph α) p.rank k (conjMatching e.symm μ₁) (conjMatching e.symm μ₂) := by
      intro μ₁ μ₂ h; induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        rcases hs with ⟨_, i, j, hbp, rfl⟩
        refine ih.tail ⟨isAcc_top _,
          e i, e j, ?_, conjMatching_blockingMove e.symm _ hbp.1 hbp.2.1⟩
        refine ⟨fun h => hbp.1 (e.injective h),
          fun h => hbp.2.1 (by apply e.injective; simpa [conjMatching] using h), ?_, ?_⟩
        · have h1 := hbp.2.2.1
          rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h1
          simpa [conjMatching] using h1
        · have h2 := hbp.2.2.2
          rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h2
          simpa [conjMatching] using h2
    have hemp' : conjMatching e.symm (emptyMatching (Fin (Fintype.card α))) = emptyMatching α := by
      apply Subtype.ext; apply Equiv.ext; intro x; simp [conjMatching, emptyMatching]
    have hν : conjMatching e (conjMatching e.symm ν) = ν := by
      apply Subtype.ext; apply Equiv.ext; intro x; simp [conjMatching]
    exact ⟨conjMatching e.symm ν, hemp' ▸ hback _ _ hr,
      (isKStable_conj_complete_iff p e (conjMatching e.symm ν)).mp (hν.symm ▸ hst)⟩
  · rintro ⟨ν, hr, hst⟩
    exact ⟨conjMatching e ν, hemp ▸ kReachable_conj_complete p e hr,
      (isKStable_conj_complete_iff p e ν).mpr hst⟩

end MasterComplete

/-! ## Section 2: Complete-List coNP Profile and Pad-Matching Lemma -/

section CoNPComplete

open Roommates.Convergence.WeakProfileCoNP

private theorem conpPref_irrefl' (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : CoNPV φ k) :
    x ∉ conpPref φ hk x :=
  (conpGraph φ hk).loopless x

private theorem conpPref_symm' (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {x y : CoNPV φ k}
    (h : y ∈ conpPref φ hk x) : x ∈ conpPref φ hk y :=
  (conpGraph φ hk).symm h

private theorem conpPref_nodup' (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : CoNPV φ k) :
    (conpPref φ hk x).Nodup := by
  have h1 : (conpPref φ hk x).length + 1 = (conpGraph φ hk).degree x + 1 := by
    have hself := (conpProfile φ hk).rank_self x
    rw [conpProfile_rank, listRank_self] at hself
    exact hself
  have h2 : (conpGraph φ hk).degree x = (conpPref φ hk x).toFinset.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y
    simp only [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
    rfl
  have hlen : (conpPref φ hk x).dedup.length = (conpPref φ hk x).length := by
    rw [← List.card_toFinset]; omega
  have heq : (conpPref φ hk x).dedup = conpPref φ hk x :=
    (List.dedup_sublist _).eq_of_length hlen
  rw [← heq]; exact List.nodup_dedup _

/-- Master list enumerating all vertices of `CoNPV φ k` without duplicates:
reset-4-cycle, 3-cycle, pads, variable gadgets, then clause gadgets. -/
def allCoNPV (φ : Formula) (k : ℕ) : List (CoNPV φ k) :=
  [vR 0, vR 1, vR 2, vR 3, vC 0, vC 1, vC 2] ++
  cpPads φ k ++
  (List.finRange φ.numVars).flatMap (fun v => [vX v, vT v, vF v]) ++
  (List.finRange φ.clauses.length).flatMap (fun c =>
    [vE c, vD c, vD1 c, vD2 c, vD3 c, vL c 0, vL c 1, vL c 2])

private theorem allCoNPV_nodup (φ : Formula) (k : ℕ) : (allCoNPV φ k).Nodup := by
  unfold allCoNPV
  have h1 : ([vR 0, vR 1, vR 2, vR 3, vC 0, vC 1, vC 2] : List (CoNPV φ k)).Nodup := by
    simp [List.nodup_cons, vR, vC]
  have h2 : (cpPads φ k).Nodup :=
    (allPads_nodup k).map fun _ _ h => CoNPV.pad.inj h
  have h3 : ((List.finRange φ.numVars).flatMap fun v => [vX v, vT v, vF v] : List (CoNPV φ k)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => by simp [vX, vT, vF], (List.nodup_finRange _).pairwise_of_forall_ne ?_⟩
    intro u _ v _ hne x hu hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with h | h | h <;> simp [vX, vT, vF] at h
    all_goals exact hne h
  have h4 : ((List.finRange φ.clauses.length).flatMap fun c =>
      [vE c, vD c, vD1 c, vD2 c, vD3 c, vL c 0, vL c 1, vL c 2] : List (CoNPV φ k)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => by simp [vE, vD, vD1, vD2, vD3, vL], (List.nodup_finRange _).pairwise_of_forall_ne ?_⟩
    intro a _ b _ hne x ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with h | h | h | h | h | h | h | h <;>
      simp [vE, vD, vD1, vD2, vD3, vL] at h
    all_goals exact hne h
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
  · intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, cpPads, List.mem_map] at hx hy
    rcases hy with ⟨p, _, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [vR, vC]
  · intro x hx y hy; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      cpPads, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hx hy
    rcases hy with ⟨v, hv⟩
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨p, _, rfl⟩ <;>
      rcases hv with rfl | rfl | rfl <;> simp [vR, vC, vX, vT, vF]
  · intro x hx y hy; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      cpPads, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hx hy
    rcases hy with ⟨c, hc⟩
    rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨p, _, rfl⟩) | ⟨v, hv⟩
    all_goals try rcases hv with rfl | rfl | rfl
    all_goals rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [vR, vC, vX, vT, vF, vE, vD, vD1, vD2, vD3, vL]

private theorem mem_allCoNPV (φ : Formula) (k : ℕ) (x : CoNPV φ k) : x ∈ allCoNPV φ k := by
  unfold allCoNPV; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    cpPads, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  cases x with
  | cln i => fin_cases i <;> simp [vR]
  | cyc i => fin_cases i <;> simp [vC]
  | pad p => left; left; right; exact ⟨p, mem_allPads k p, rfl⟩
  | var v t => left; right; exact ⟨v, by fin_cases t <;> simp [vX, vT, vF]⟩
  | cls c t => right; exact ⟨c, by fin_cases t <;> simp [vE, vD, vD1, vD2, vD3, vL]⟩

/-- Complete strict preference list on `CoNPV φ k` via master-list completion of `conpPref`. -/
def conpCompPref (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : CoNPV φ k → List (CoNPV φ k) :=
  masterCompletePref (conpPref φ hk) (allCoNPV φ k)

/-- Complete strict graph profile on `⊤ : SimpleGraph (CoNPV φ k)`. -/
def conpCompProfile (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (⊤ : SimpleGraph (CoNPV φ k)) :=
  masterCompleteProfile (conpPref φ hk) (allCoNPV φ k)
    (conpPref_nodup' φ hk) (conpPref_irrefl' φ hk) (allCoNPV_nodup φ k) (mem_allCoNPV φ k)

/-- Normalized complete strict graph profile on `⊤ : SimpleGraph (CoNPV (normFormula φ) k)`. -/
abbrev conpNormCompProfile (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (⊤ : SimpleGraph (CoNPV (normFormula φ) k)) :=
  conpCompProfile (normFormula φ) hk

/-- Normalized `CompleteProfile (Fintype.card (CoNPV (normFormula φ) k))` on `Fin N`. -/
noncomputable def conpCompleteProfile (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    CompleteProfile (Fintype.card (CoNPV (normFormula φ) k)) :=
  graphProfileTopToComplete (conpNormCompProfile φ hk)
    (Fintype.equivFin (CoNPV (normFormula φ) k)).symm


private theorem cpPadOnly_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (cpPadOnly φ hk p).Nodup := by
  have h := conpPref_nodup' φ hk (.pad p)
  simp only [conpPref] at h
  exact (List.nodup_append.mp h).1

private theorem mem_cpPadOnly_iff (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) (z : CoNPV φ k) :
    z ∈ cpPadOnly φ hk p ↔ ∃ q : PadV k, z = .pad q ∧ q.2 = !p.2 := by
  unfold cpPadOnly cpPadWin cpPads
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.mem_filter]
  constructor
  · rintro ((rfl | ⟨t, _, rfl⟩) | ⟨⟨q, _, rfl⟩, hq⟩)
    · exact ⟨padMate p, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · simp only [decide_eq_true_eq] at hq
      exact ⟨q, rfl, hq.1⟩
  · rintro ⟨q, rfl, hq2⟩
    by_cases h1 : q = padMate p
    · exact Or.inl (Or.inl (by rw [h1]))
    · by_cases h2 : ∃ a < k - 1,
        (CoNPV.pad (⟨(p.1.val + a + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩, !p.2) : CoNPV φ k) = .pad q
      · exact Or.inl (Or.inr h2)
      · refine Or.inr ⟨⟨q, mem_allPads k q, rfl⟩, ?_⟩
        simp only [decide_eq_true_eq]
        exact ⟨hq2, h1, h2⟩

private theorem cpPadOnly_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (cpPadOnly φ hk p).length = 2 * k - 1 := by
  rw [← List.toFinset_card_of_nodup (cpPadOnly_nodup φ hk p)]
  have heq : (cpPadOnly φ hk p).toFinset =
      Finset.univ.image (fun i : Fin (2 * k - 1) => (CoNPV.pad (i, !p.2) : CoNPV φ k)) := by
    ext z; simp only [List.mem_toFinset, mem_cpPadOnly_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, b⟩, rfl, hb⟩; dsimp at hb; subst hb; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(i, !p.2), rfl, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst (CoNPV.pad.inj h))]
  simp

private theorem rk_pad_mate' (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    listRank (conpPref φ hk) (.pad p) (.pad (padMate p)) = 1 := by
  have hm : (CoNPV.pad (padMate p) : CoNPV φ k) ∈ conpPref φ hk (.pad p) := by
    simp [conpPref, cpPadOnly]
  rw [listRank_of_mem _ (conpPref_irrefl' φ hk) hm]
  simp [conpPref, cpPadOnly]

private theorem rk_pad_ge_of_not_pad (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k)
    {y : CoNPV φ k} (hacc : y = .pad p ∨ y ∈ conpPref φ hk (.pad p))
    (hnp : ∀ q : PadV k, y ≠ .pad q) :
    2 * k ≤ listRank (conpPref φ hk) (.pad p) y := by
  rcases hacc with rfl | hm
  · exact absurd rfl (hnp p)
  · have hnot : y ∉ cpPadOnly φ hk p := fun h => by
      rcases (mem_cpPadOnly_iff φ hk p y).mp h with ⟨q, rfl, _⟩; exact hnp q rfl
    rw [listRank_of_mem _ (conpPref_irrefl' φ hk) hm]
    simp only [conpPref] at hm ⊢
    have hlt := List.idxOf_lt_length_iff.mpr hm
    have hidx : (cpPadOnly φ hk p).length ≤ (cpPadOnly φ hk p ++ cpNonPads φ k).idxOf y := by
      by_contra hlt'
      push_neg at hlt'
      have hget := List.getElem_idxOf hlt
      rw [List.getElem_append_left hlt'] at hget
      exact hnot (hget ▸ List.getElem_mem hlt')
    rw [cpPadOnly_length φ hk p] at hidx; omega

private theorem rk_pad_self_ge (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    2 * k ≤ listRank (conpPref φ hk) (.pad p) (.pad p) := by
  rw [listRank_self, conpPref, List.length_append, cpPadOnly_length φ hk p]
  omega

private theorem rk_pad_le_of_pad (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p q : PadV k)
    (hq : q.2 = !p.2) :
    listRank (conpPref φ hk) (.pad p) (.pad q) ≤ 2 * k - 1 := by
  have hm_only : (CoNPV.pad q : CoNPV φ k) ∈ cpPadOnly φ hk p :=
    (mem_cpPadOnly_iff φ hk p _).mpr ⟨q, rfl, hq⟩
  have hm : (CoNPV.pad q : CoNPV φ k) ∈ conpPref φ hk (.pad p) := by
    simp only [conpPref, List.mem_append]; exact Or.inl hm_only
  rw [listRank_of_mem _ (conpPref_irrefl' φ hk) hm]
  simp only [conpPref]
  rw [List.idxOf_append_of_mem hm_only]
  have hlt := List.idxOf_lt_length_iff.mpr hm_only
  rw [cpPadOnly_length φ hk p] at hlt; omega

private theorem pad_low_mem_win (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p q : PadV k)
    (hm : (CoNPV.pad q : CoNPV φ k) ∈ conpPref φ hk (.pad p))
    (hne : q ≠ padMate p) (hrk : listRank (conpPref φ hk) (.pad p) (.pad q) ≤ k) :
    ∃ t < k - 1, q.1.val = (p.1.val + t + 1) % (2 * k - 1) := by
  rw [listRank_of_mem _ (conpPref_irrefl' φ hk) hm] at hrk
  let head := (CoNPV.pad (padMate p) :: cpPadWin φ hk p : List (CoNPV φ k))
  let tail := (cpPads φ k).filter (fun z => match z with
    | .pad q => decide (q.2 = !p.2 ∧ q ≠ padMate p ∧ .pad q ∉ cpPadWin φ hk p)
    | _ => false) ++ cpNonPads φ k
  have hpref : conpPref φ hk (.pad p) = head ++ tail := by
    simp only [head, tail, conpPref, cpPadOnly, List.cons_append, List.append_assoc]; rfl
  have hlen : head.length = k := by
    simp only [head, List.length_cons, cpPadWin, List.length_map, List.length_range]; omega
  rw [hpref] at hm hrk
  have hlt_len : (head ++ tail).idxOf (.pad q) < head.length := by omega
  have hlt_all := List.idxOf_lt_length_iff.mpr hm
  have hget := List.getElem_idxOf hlt_all
  rw [List.getElem_append_left hlt_len] at hget
  have hmem_head : (CoNPV.pad q : CoNPV φ k) ∈ head := hget ▸ List.getElem_mem hlt_len
  dsimp only [head] at hmem_head
  simp only [List.mem_cons, cpPadWin, List.mem_map, List.mem_range] at hmem_head
  rcases hmem_head with h | ⟨t, ht, hq⟩
  · exact absurd (CoNPV.pad.inj h) hne
  · exact ⟨t, ht, (congrArg (fun x : PadV k => x.1.val) (CoNPV.pad.inj hq)).symm⟩

private theorem not_both_pad_low (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {p q : PadV k}
    (hm1 : (CoNPV.pad q : CoNPV φ k) ∈ conpPref φ hk (.pad p))
    (hm2 : (CoNPV.pad p : CoNPV φ k) ∈ conpPref φ hk (.pad q))
    (hne : q ≠ padMate p)
    (h1 : listRank (conpPref φ hk) (.pad p) (.pad q) ≤ k)
    (h2 : listRank (conpPref φ hk) (.pad q) (.pad p) ≤ k) : False := by
  have hne' : p ≠ padMate q := fun h => hne (by rw [h, padMate_padMate])
  obtain ⟨t, ht, hqt⟩ := pad_low_mem_win φ hk p q hm1 hne h1
  obtain ⟨s, hs, hps⟩ := pad_low_mem_win φ hk q p hm2 hne' h2
  have hmod : (p.1.val + (t + s + 2)) % (2 * k - 1) = p.1.val := by
    calc (p.1.val + (t + s + 2)) % (2 * k - 1)
        = ((p.1.val + t + 1) + s + 1) % (2 * k - 1) := congrArg (· % (2 * k - 1)) (by omega)
      _ = ((p.1.val + t + 1) % (2 * k - 1) + s + 1) % (2 * k - 1) := by
          rw [Nat.add_assoc _ s 1, Nat.add_assoc _ s 1, Nat.mod_add_mod]
      _ = (q.1.val + s + 1) % (2 * k - 1) := by rw [← hqt]
      _ = p.1.val := hps.symm
  have hp := p.1.isLt
  by_cases hlt : p.1.val + (t + s + 2) < 2 * k - 1
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega


/-- Counting lemma: in every `k`-stable matching `ν` of `conpGraph φ hk` (`k ≥ 1`),
every pad vertex is matched to an opposite-side pad vertex. -/
private theorem kStable_conp_pad_matched_pad (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {ν : Matching (CoNPV φ k)}
    (hν : IsKStable (conpGraph φ hk) (listRank (conpPref φ hk)) k ν) :
    ∀ p : PadV k, ∃ q : PadV k, q.2 = !p.2 ∧ ν.val (.pad p) = .pad q := by
  let isLow : PadV k → Prop := fun p => listRank (conpPref φ hk) (.pad p) (ν.val (.pad p)) ≤ k
  letI : DecidablePred isLow := fun _ => inferInstanceAs (Decidable (_ ≤ _))
  let w : PadV k → ℕ := fun p => if isLow p then 1 else 0
  let Mmate : Finset (Fin (2 * k - 1)) :=
    Finset.univ.filter fun i => ν.val (.pad (i, false)) = .pad (i, true)
  let Mbad : Finset (Fin (2 * k - 1)) :=
    Finset.univ.filter fun i => ν.val (.pad (i, false)) ≠ .pad (i, true)
  have hlow_pair : ∀ i : Fin (2 * k - 1),
      (if i ∈ Mmate then 2 else 1) ≤ w (i, false) + w (i, true) := by
    intro i
    by_cases hm : ν.val (.pad (i, false)) = .pad (i, true)
    · have him : i ∈ Mmate := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      have hm2 : ν.val (.pad (i, true)) = .pad (i, false) := by rw [← hm, ν.property]
      have h1 : isLow (i, false) := by
        show listRank (conpPref φ hk) (.pad (i, false)) (ν.val (.pad (i, false))) ≤ k
        rw [hm]; change listRank (conpPref φ hk) (.pad (i, false)) (.pad (padMate (i, false))) ≤ k
        rw [rk_pad_mate' φ hk]; omega
      have h2 : isLow (i, true) := by
        show listRank (conpPref φ hk) (.pad (i, true)) (ν.val (.pad (i, true))) ≤ k
        rw [hm2]; change listRank (conpPref φ hk) (.pad (i, true)) (.pad (padMate (i, true))) ≤ k
        rw [rk_pad_mate' φ hk]; omega
      simp [him, w, h1, h2]
    · have him : i ∉ Mmate := fun h => hm (Finset.mem_filter.mp h).2
      rw [if_neg him]
      by_contra hlt
      have hnf : ¬ isLow (i, false) := by dsimp [w] at hlt; split_ifs at hlt <;> omega
      have hnt : ¬ isLow (i, true) := by dsimp [w] at hlt; split_ifs at hlt <;> omega
      apply hν.2 (.pad (i, false)) (.pad (i, true))
      refine ⟨(by change _ ∈ conpPref φ hk _; simp only [conpPref, List.mem_append]; exact Or.inl ((mem_cpPadOnly_iff φ hk (i, false) _).mpr ⟨(i, true), rfl, rfl⟩)), hm, ?_, ?_⟩
      · change listRank (conpPref φ hk) (.pad (i, false)) (.pad (padMate (i, false))) + k ≤ _
        rw [rk_pad_mate' φ hk]; dsimp [isLow] at hnf; omega
      · change listRank (conpPref φ hk) (.pad (i, true)) (.pad (padMate (i, true))) + k ≤ _
        rw [rk_pad_mate' φ hk]; dsimp [isLow] at hnt; omega
  have hsum_lower : 2 * Mmate.card + Mbad.card ≤ ∑ p : PadV k, w p := by
    have h1 : ∑ i : Fin (2 * k - 1), (if i ∈ Mmate then 2 else 1) ≤
        ∑ i : Fin (2 * k - 1), (w (i, false) + w (i, true)) :=
      Finset.sum_le_sum fun i _ => hlow_pair i
    have h2 : ∑ i : Fin (2 * k - 1), (w (i, false) + w (i, true)) = ∑ p : PadV k, w p := by
      rw [Fintype.sum_prod_type]; simp [Nat.add_comm]
    have h3 : ∑ i : Fin (2 * k - 1), (if i ∈ Mmate then 2 else 1) = 2 * Mmate.card + Mbad.card := by
      have hsplit : (Finset.univ : Finset (Fin (2 * k - 1))) = Mmate ∪ Mbad := by
        ext i; simp only [Mmate, Mbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => em _, fun _ => trivial⟩
      have hdisj : Disjoint Mmate Mbad := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj]
      have ha : ∑ i ∈ Mmate, (if i ∈ Mmate then 2 else 1) = 2 * Mmate.card := by
        rw [Finset.sum_congr rfl (fun i hi => if_pos hi), Finset.sum_const, smul_eq_mul, mul_comm]
      have hb : ∑ i ∈ Mbad, (if i ∈ Mmate then 2 else 1) = Mbad.card := by
        rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.disjoint_right.mp hdisj hi)),
          Finset.sum_const, smul_eq_mul, mul_one]
      rw [ha, hb]
    omega
  let Pmate : Finset (PadV k) := Finset.univ.filter fun p => ν.val (.pad p) = .pad (padMate p)
  let Pother : Finset (PadV k) := Finset.univ.filter fun p =>
    ∃ q : PadV k, q.2 = !p.2 ∧ q ≠ padMate p ∧ ν.val (.pad p) = .pad q
  let Pbad : Finset (PadV k) := Finset.univ.filter fun p =>
    ∀ q : PadV k, q.2 = !p.2 → ν.val (.pad p) ≠ .pad q
  have hPpart : (Finset.univ : Finset (PadV k)) = Pmate ∪ (Pother ∪ Pbad) ∧
      Disjoint Pmate (Pother ∪ Pbad) ∧ Disjoint Pother Pbad := by
    refine ⟨?_, ?_, ?_⟩
    · ext p; simp only [Pmate, Pother, Pbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [true_iff]
      by_cases h : ∃ q : PadV k, q.2 = !p.2 ∧ ν.val (.pad p) = .pad q
      · rcases h with ⟨q, hq2, hq⟩
        by_cases hqm : q = padMate p
        · exact Or.inl (hqm ▸ hq)
        · exact Or.inr (Or.inl ⟨q, hq2, hqm, hq⟩)
      · push_neg at h; exact Or.inr (Or.inr h)
    · rw [Finset.disjoint_left]; intro p hp h2
      have h1 := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_union.mp h2 with ho | hb
      · rcases (Finset.mem_filter.mp ho).2 with ⟨q, _, hne, hq⟩
        exact hne (CoNPV.pad.inj (hq.symm.trans h1))
      · exact (Finset.mem_filter.mp hb).2 (padMate p) rfl h1
    · rw [Finset.disjoint_left]; intro p ho hb
      rcases (Finset.mem_filter.mp ho).2 with ⟨q, hq2, _, hq⟩
      exact (Finset.mem_filter.mp hb).2 q hq2 hq
  have hPmate_card : Pmate.card = 2 * Mmate.card := by
    have heq : Pmate = Mmate.image (fun i => (i, false)) ∪ Mmate.image (fun i => (i, true)) := by
      ext ⟨i, b⟩
      simp only [Pmate, Mmate, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      cases b
      · constructor
        · intro h; exact Or.inl ⟨i, h, rfl, rfl⟩
        · rintro (⟨j, hj, rfl, _⟩ | ⟨j, _, _, hf⟩); exact hj; cases hf
      · constructor
        · intro h; refine Or.inr ⟨i, ?_, rfl, rfl⟩
          have := congrArg ν.val h; rw [ν.property] at this; exact this.symm
        · rintro (⟨j, _, _, hf⟩ | ⟨j, hj, rfl, _⟩); cases hf
          have := congrArg ν.val hj; rw [ν.property] at this; exact this.symm
    have hdisj : Disjoint (Mmate.image fun i => (i, false)) (Mmate.image fun i => (i, true)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩; cases h
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    omega
  have hPsum : Pmate.card + Pother.card + Pbad.card = 2 * (Mmate.card + Mbad.card) := by
    have hcard_u : (Finset.univ : Finset (PadV k)).card = 2 * (2 * k - 1) := by simp [PadV, mul_comm]
    have hcard_m : Mmate.card + Mbad.card = 2 * k - 1 := by
      have hu : (Finset.univ : Finset (Fin (2 * k - 1))) = Mmate ∪ Mbad := by
        ext i; simp only [Mmate, Mbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => em _, fun _ => trivial⟩
      have hd : Disjoint Mmate Mbad := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd] at this; simpa using this.symm
    have htot := congrArg Finset.card hPpart.1
    rw [Finset.card_union_of_disjoint hPpart.2.1, Finset.card_union_of_disjoint hPpart.2.2, hcard_u] at htot
    omega
  have hPother_upper : 2 * ∑ p ∈ Pother, w p ≤ Pother.card := by
    let mateOf : PadV k → PadV k := fun p =>
      match ν.val (.pad p) with | .pad q => q | _ => p
    have hmate_spec : ∀ p ∈ Pother, mateOf p ∈ Pother ∧ ν.val (.pad p) = .pad (mateOf p) ∧
        mateOf (mateOf p) = p ∧ mateOf p ≠ padMate p ∧ (mateOf p).2 = !p.2 := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨q, hq2, hne, hq⟩
      have hmo : mateOf p = q := by simp [mateOf, hq]
      have hqν : ν.val (.pad q) = .pad p := by rw [← hq, ν.property]
      have hqne : p ≠ padMate q := fun h => hne (by rw [h, padMate_padMate])
      have hp2 : p.2 = !q.2 := by rw [hq2, Bool.not_not]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hmo ▸ hp2, hmo ▸ hqne, hmo ▸ hqν⟩, hmo ▸ hq,
        by simp [mateOf, hmo, hqν], hmo ▸ hne, hmo ▸ hq2⟩
    have hbij : ∑ p ∈ Pother, w (mateOf p) = ∑ p ∈ Pother, w p :=
      Finset.sum_bij (fun p _ => mateOf p) (fun p hp => (hmate_spec p hp).1)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have := congrArg mateOf heq
          rw [(hmate_spec p₁ hp₁).2.2.1, (hmate_spec p₂ hp₂).2.2.1] at this; exact this)
        (fun q hq => ⟨mateOf q, (hmate_spec q hq).1, (hmate_spec q hq).2.2.1⟩)
        (fun _ _ => rfl)
    have hpair_le : ∀ p ∈ Pother, w p + w (mateOf p) ≤ 1 := by
      intro p hp
      obtain ⟨_, hνp, _, hne, hq2⟩ := hmate_spec p hp
      have hνq : ν.val (.pad (mateOf p)) = .pad p := by rw [← hνp, ν.property]
      by_contra hgt
      have hlp : isLow p := by dsimp [w] at hgt; split_ifs at hgt <;> omega
      have hlq : isLow (mateOf p) := by dsimp [w] at hgt; split_ifs at hgt <;> omega
      have hacc_p : (CoNPV.pad (mateOf p) : CoNPV φ k) ∈ conpPref φ hk (.pad p) := by
        simp only [conpPref, List.mem_append]
        exact Or.inl ((mem_cpPadOnly_iff φ hk p _).mpr ⟨mateOf p, rfl, hq2⟩)
      have hacc_q : (CoNPV.pad p : CoNPV φ k) ∈ conpPref φ hk (.pad (mateOf p)) :=
        conpPref_symm' φ hk hacc_p
      dsimp [isLow] at hlp hlq; rw [hνp] at hlp; rw [hνq] at hlq
      exact not_both_pad_low φ hk hacc_p hacc_q hne hlp hlq
    have hsum_le : ∑ p ∈ Pother, (w p + w (mateOf p)) ≤ ∑ _p ∈ Pother, 1 :=
      Finset.sum_le_sum hpair_le
    rw [Finset.sum_add_distrib, hbij, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    omega
  have hPbad_zero : ∑ p ∈ Pbad, w p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hnp := (Finset.mem_filter.mp hp).2
    have hge : 2 * k ≤ listRank (conpPref φ hk) (.pad p) (ν.val (.pad p)) := by
      rcases hν.1 (.pad p) with h | h
      · rw [h]; exact rk_pad_self_ge φ hk p
      · have hnot_only : ν.val (.pad p) ∉ cpPadOnly φ hk p := fun hm => by
          rcases (mem_cpPadOnly_iff φ hk p _).mp hm with ⟨q, hq, hq2⟩
          exact hnp q hq2 hq
        rw [listRank_of_mem _ (conpPref_irrefl' φ hk) h]
        change ν.val (.pad p) ∈ cpPadOnly φ hk p ++ cpNonPads φ k at h
        have hlt := List.idxOf_lt_length_iff.mpr h
        have hidx : (cpPadOnly φ hk p).length ≤ (cpPadOnly φ hk p ++ cpNonPads φ k).idxOf (ν.val (.pad p)) := by
          by_contra hlt'; push_neg at hlt'
          have hget := List.getElem_idxOf hlt
          rw [List.getElem_append_left hlt'] at hget
          exact hnot_only (hget ▸ List.getElem_mem hlt')
        rw [cpPadOnly_length φ hk p] at hidx; change 2 * k ≤ (cpPadOnly φ hk p ++ cpNonPads φ k).idxOf (ν.val (.pad p)) + 1; omega
    have : ¬ isLow p := by dsimp [isLow]; omega
    simp [w, this]
  have hPmate_le : ∑ p ∈ Pmate, w p ≤ Pmate.card := by
    calc ∑ p ∈ Pmate, w p ≤ ∑ _p ∈ Pmate, 1 := Finset.sum_le_sum fun p _ => by dsimp [w]; split_ifs <;> omega
      _ = Pmate.card := by simp
  have hsum_upper : ∑ p : PadV k, w p = (∑ p ∈ Pmate, w p) + (∑ p ∈ Pother, w p) + ∑ p ∈ Pbad, w p := by
    rw [hPpart.1, Finset.sum_union hPpart.2.1, Finset.sum_union hPpart.2.2, Nat.add_assoc]
  have hbad_empty : Pbad.card = 0 := by omega
  intro p
  by_contra hno
  push_neg at hno
  have hp_in : p ∈ Pbad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩
  have hpos : 0 < Pbad.card := Finset.card_pos.mpr ⟨p, hp_in⟩
  omega


private theorem cpP2_length' (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (cpP2 φ k).length = 2 * k := by
  simp [cpP2, cpPads, allPads_length]; omega

private theorem cpPads_length' (φ : Formula) (k : ℕ) : (cpPads φ k).length = 4 * k - 2 := by
  simp [cpPads, allPads_length]

private theorem mem_cpP2_isPad (φ : Formula) (k : ℕ) {z : CoNPV φ k} (h : z ∈ cpP2 φ k) :
    ∃ p : PadV k, z = .pad p := by
  have hm : z ∈ cpPads φ k := List.mem_of_mem_drop h
  simp only [cpPads, List.mem_map] at hm
  rcases hm with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩

private theorem mem_cpPads_isPad (φ : Formula) (k : ℕ) {z : CoNPV φ k} (h : z ∈ cpPads φ k) :
    ∃ p : PadV k, z = .pad p := by
  simp only [cpPads, List.mem_map] at h
  rcases h with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩

/-- Every non-pad `a` places at least `k` pad vertices strictly after every non-pad neighbor `b`. -/
private theorem rk_nonpad_add_k_le_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {a b : CoNPV φ k} (ha : ∀ p : PadV k, a ≠ .pad p) (hb : ∀ p : PadV k, b ≠ .pad p)
    (hadj : b ∈ conpPref φ hk a) :
    listRank (conpPref φ hk) a b + k ≤ listRank (conpPref φ hk) a a := by
  have hsplit : ∃ pre suf : List (CoNPV φ k),
      conpPref φ hk a = pre ++ suf ∧ k ≤ suf.length ∧ ∀ z ∈ suf, ∃ p : PadV k, z = .pad p := by
    cases a with
    | pad p => exact absurd rfl (ha p)
    | cln i =>
      fin_cases i
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
    | cyc i =>
      fin_cases i
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
    | var v t =>
      fin_cases t
      · exact ⟨_, cpPads φ k, rfl, by rw [cpPads_length']; omega, fun _ hz => mem_cpPads_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
    | cls c t =>
      fin_cases t
      · exact ⟨_, cpPads φ k, rfl, by rw [cpPads_length']; omega, fun _ hz => mem_cpPads_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
      · exact ⟨_, cpP2 φ k, rfl, by rw [cpP2_length' φ hk]; omega, fun _ hz => mem_cpP2_isPad φ k hz⟩
  rcases hsplit with ⟨pre, suf, heq, hsuf_len, hsuf_pad⟩
  rw [listRank_of_mem _ (conpPref_irrefl' φ hk) hadj, listRank_self, heq]
  rw [heq] at hadj
  have hb_pre : b ∈ pre := by
    rcases List.mem_append.mp hadj with h1 | h2
    · exact h1
    · rcases hsuf_pad b h2 with ⟨p, hp⟩; exact absurd hp (hb p)
  rw [List.idxOf_append_of_mem hb_pre, List.length_append]
  have hlt := List.idxOf_lt_length_iff.mpr hb_pre
  omega

private theorem kStable_conp_hno_single (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (ν : Matching (CoNPV φ k))
    (hν : IsKStable (listGraph (conpPref φ hk) (conpPref_irrefl' φ hk) (fun _ _ => conpPref_symm' φ hk))
      (listRank (conpPref φ hk)) k ν) :
    ∀ a b, (listGraph (conpPref φ hk) (conpPref_irrefl' φ hk) (fun _ _ => conpPref_symm' φ hk)).Adj a b →
      ν.val b = b → listRank (conpPref φ hk) a (ν.val a) < listRank (conpPref φ hk) a b + k := by
  intro a b hadj hb_single
  have hpad_m := kStable_conp_pad_matched_pad φ hk hν
  have hb_np : ∀ p : PadV k, b ≠ .pad p := fun p hp => by
    subst hp; rcases hpad_m p with ⟨q, hq2, hq⟩
    rw [hb_single] at hq
    have := congrArg Prod.snd (CoNPV.pad.inj hq); cases p.2 <;> simp_all
  by_cases ha : ∃ p : PadV k, a = .pad p
  · rcases ha with ⟨p, rfl⟩
    rcases hpad_m p with ⟨q, hq2, hq⟩
    rw [hq]
    have h1 := rk_pad_le_of_pad φ hk p q hq2
    have h2 := rk_pad_ge_of_not_pad φ hk p (Or.inr hadj) hb_np
    omega
  · push_neg at ha
    have hba : listRank (conpPref φ hk) b a + k ≤ listRank (conpPref φ hk) b (ν.val b) := by
      rw [hb_single]; exact rk_nonpad_add_k_le_self φ hk hb_np ha (conpPref_symm' φ hk hadj)
    by_contra hge; push_neg at hge
    apply hν.2 a b
    refine ⟨hadj, fun h => by
      have := congrArg ν.val h; rw [ν.property, hb_single] at this
      exact (conpGraph φ hk).ne_of_adj hadj this, hge, hba⟩

private theorem kStable_conp_hindep (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (ν : Matching (CoNPV φ k))
    (hν : IsKStable (listGraph (conpPref φ hk) (conpPref_irrefl' φ hk) (fun _ _ => conpPref_symm' φ hk))
      (listRank (conpPref φ hk)) k ν) :
    ∀ a b, (listGraph (conpPref φ hk) (conpPref_irrefl' φ hk) (fun _ _ => conpPref_symm' φ hk)).Adj a b →
      ν.val a = a → ν.val b = b → False := by
  intro a b hadj ha_s hb_s
  have hpad_m := kStable_conp_pad_matched_pad φ hk hν
  have ha_np : ∀ p : PadV k, a ≠ .pad p := fun p hp => by
    subst hp; rcases hpad_m p with ⟨q, hq2, hq⟩
    rw [ha_s] at hq; have := congrArg Prod.snd (CoNPV.pad.inj hq); cases p.2 <;> simp_all
  have hb_np : ∀ p : PadV k, b ≠ .pad p := fun p hp => by
    subst hp; rcases hpad_m p with ⟨q, hq2, hq⟩
    rw [hb_s] at hq; have := congrArg Prod.snd (CoNPV.pad.inj hq); cases p.2 <;> simp_all
  apply hν.2 a b
  refine ⟨hadj, fun h => (conpGraph φ hk).ne_of_adj hadj (ha_s.symm.trans h), ?_, ?_⟩
  · rw [ha_s]; exact rk_nonpad_add_k_le_self φ hk ha_np hb_np hadj
  · rw [hb_s]; exact rk_nonpad_add_k_le_self φ hk hb_np ha_np (conpPref_symm' φ hk hadj)

/-- Direction 2 (complete lists): if `φ` is unsatisfiable, `conpCompProfile φ hk` weakly `k`-converges
from every matching on `⊤` (`k ≥ 1`). -/
theorem weakConverges_conpComp_of_not_sat {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    (hunsat : ¬ φ.Satisfiable) :
    WeakConverges (⊤ : SimpleGraph (CoNPV φ k)) (conpCompProfile φ hk).rank k :=
  weakConverges_masterComplete_of_inc (conpPref_nodup' φ hk) (conpPref_irrefl' φ hk)
    (fun _ _ => conpPref_symm' φ hk) (allCoNPV_nodup φ k) (mem_allCoNPV φ k) hk
    (weakConverges_of_not_sat hk hunsat)
    (kStable_conp_hno_single φ hk) (kStable_conp_hindep φ hk)

/-- Unconditional empty-start weak `k`-convergence on `⊤` for `conpNormCompProfile φ hk` (`k ≥ 1`). -/
theorem weakConvergesFromEmpty_conpNormComp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    WeakConvergesFromEmpty (⊤ : SimpleGraph (CoNPV (normFormula φ) k))
      (conpNormCompProfile φ hk).rank k :=
  weakConvergesFromEmpty_masterComplete_of_inc (conpPref_nodup' (normFormula φ) hk)
    (conpPref_irrefl' (normFormula φ) hk) (fun _ _ => conpPref_symm' (normFormula φ) hk)
    (allCoNPV_nodup (normFormula φ) k) (mem_allCoNPV (normFormula φ) k) hk
    (weakConvergesFromEmpty_conp φ hk)
    (kStable_conp_hno_single (normFormula φ) hk) (kStable_conp_hindep (normFormula φ) hk)

/-- Unconditional empty-start weak `k`-convergence for `conpCompleteProfile φ hk` (`k ≥ 1`). -/
theorem weakConvergesFromEmpty_conpCompleteProfile (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin (Fintype.card (CoNPV (normFormula φ) k))))
      (conpCompleteProfile φ hk).partnerRank k :=
  (weakConvergesFromEmpty_graphProfileTopToComplete_iff
    (conpNormCompProfile φ hk) (Fintype.equivFin (CoNPV (normFormula φ) k)).symm k).mpr
    (weakConvergesFromEmpty_conpNormComp φ hk)

/-- Unconditional existence of a `k`-stable matching for `conpCompleteProfile φ hk` (`k ≥ 1`). -/
theorem exists_isKStable_conpCompleteProfile (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    ∃ μ : Matching (Fin (Fintype.card (CoNPV (normFormula φ) k))),
      IsKStable (⊤ : SimpleGraph (Fin (Fintype.card (CoNPV (normFormula φ) k))))
        (conpCompleteProfile φ hk).partnerRank k μ := by
  obtain ⟨ν, _, hst⟩ := weakConvergesFromEmpty_conpCompleteProfile φ hk
  exact ⟨ν, hst⟩

end CoNPComplete


/-! ## Section 3: Complete-List `TrapInv` Invariance and Non-Convergence for Satisfiable Formulas -/

section CoNPTrapComplete

open Roommates.Convergence.WeakProfileCoNP

private theorem not_kBlocks_top_of_rank_le_k {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} {u v : CoNPV φ k}
    (hrk : (conpCompProfile φ hk).rank u (μ.val u) ≤ k)
    (hb : IsKBlockingPair (⊤ : SimpleGraph (CoNPV φ k)) (conpCompProfile φ hk).rank k μ u v) :
    False := by
  have hpos := (conpCompProfile φ hk).rank_pos u v hb.1
  have h1 := hb.2.2.1
  omega

private theorem not_kBlocks_top_right_of_rank_le_k {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} {u v : CoNPV φ k}
    (hrk : (conpCompProfile φ hk).rank v (μ.val v) ≤ k)
    (hb : IsKBlockingPair (⊤ : SimpleGraph (CoNPV φ k)) (conpCompProfile φ hk).rank k μ u v) :
    False := by
  have hpos := (conpCompProfile φ hk).rank_pos v u hb.1.symm
  have h2 := hb.2.2.2
  omega

private theorem not_kBlocks_top_of_head_locked {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} {u v h : CoNPV φ k}
    (hrk : (conpCompProfile φ hk).rank u (μ.val u) = k + 1)
    (hhead : (conpPref φ hk u).head? = some h)
    (hlock : (conpCompProfile φ hk).rank h (μ.val h) ≤ k)
    (hb : IsKBlockingPair (⊤ : SimpleGraph (CoNPV φ k)) (conpCompProfile φ hk).rank k μ u v) :
    False := by
  have hpos := (conpCompProfile φ hk).rank_pos u v hb.1
  have h1 := hb.2.2.1
  have hrv : (conpCompProfile φ hk).rank u v = 1 := by omega
  have hne : u ≠ v := hb.1
  have hmem_v : v ∈ conpCompPref φ hk u :=
    masterCompletePref_complete (conpPref φ hk) (mem_allCoNPV φ k) u v hne.symm
  have hr_eq : (conpCompProfile φ hk).rank u v = (conpCompPref φ hk u).idxOf v + 1 :=
    listRank_of_mem _ (masterCompletePref_irrefl _ _ (conpPref_irrefl' φ hk)) hmem_v
  have hidx0 : (conpCompPref φ hk u).idxOf v = 0 := by omega
  have hlt0 : 0 < (conpCompPref φ hk u).length := hidx0 ▸ List.idxOf_lt_length_iff.mpr hmem_v
  have hv_eq : (conpCompPref φ hk u)[0]'hlt0 = v := by
    have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem_v)
    simp only [hidx0] at h; exact h
  have hhead_c : (conpCompPref φ hk u).head? = some h := by
    unfold conpCompPref masterCompletePref
    cases hp : conpPref φ hk u with
    | nil => simp [hp] at hhead
    | cons x xs => simp [hp] at hhead ⊢; exact hhead
  have hh_eq : (conpCompPref φ hk u)[0]'hlt0 = h := by
    rw [List.head?_eq_getElem?] at hhead_c
    rw [List.getElem?_eq_getElem hlt0] at hhead_c
    exact Option.some.inj hhead_c
  have hvh : v = h := hv_eq.symm.trans hh_eq
  exact not_kBlocks_top_right_of_rank_le_k hk (hvh ▸ hlock) hb

private theorem rkC_eq_inc {φ : Formula} {k : ℕ} (hk : 1 ≤ k) {u v : CoNPV φ k}
    (hm : v ∈ conpPref φ hk u) :
    (conpCompProfile φ hk).rank u v = listRank (conpPref φ hk) u v :=
  listRank_masterComplete_of_mem (conpPref_irrefl' φ hk) hm

private theorem cpP0_length' (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (cpP0 φ k).length = k - 1 := by
  simp [cpP0, cpPads, allPads_length]; omega

private theorem rk_after_cpP0 {φ : Formula} {k : ℕ} (hk : 1 ≤ k) {a b : CoNPV φ k}
    {rest : List (CoNPV φ k)} (hab : a ≠ b) (hbn : ∀ p : PadV k, b ≠ .pad p) :
    ([a] ++ cpP0 φ k ++ [b] ++ rest).idxOf b = k := by
  have hb0 : b ∉ cpP0 φ k := fun hm => by
    have hp : b ∈ cpPads φ k := List.mem_of_mem_take hm
    rcases mem_cpPads_isPad φ k hp with ⟨p, rfl⟩; exact hbn p rfl
  have hnot : b ∉ ([a] ++ cpP0 φ k) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; push_neg
    exact ⟨hab.symm, hb0⟩
  have hassoc : [a] ++ cpP0 φ k ++ [b] ++ rest = ([a] ++ cpP0 φ k) ++ (b :: rest) := by simp
  rw [hassoc, List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, List.length_append,
    List.length_singleton, cpP0_length' φ hk]
  omega

private theorem blockingMove_preserves_pair' {α : Type*} [DecidableEq α]
    {μ : Matching α} {u v x y : α} (hne : u ≠ v) (hnm : μ.val u ≠ v)
    (hxy : μ.val x = y) (hux : u ≠ x) (hvx : v ≠ x) (huy : u ≠ y) (hvy : v ≠ y) :
    (blockingMove μ hne hnm).val x = y := by
  have hmx : x ≠ μ.val u := fun h => huy (by rw [← hxy, h, μ.property])
  have hmy : x ≠ μ.val v := fun h => hvy (by rw [← hxy, h, μ.property])
  rw [blockingMove_apply_other μ hne hnm hux.symm hvx.symm hmx hmy, hxy]

/-- Every complete-list `k`-blocking step preserves `TrapInv` (`k ≥ 2`) when `(α, w)` satisfies `φ`. -/
private theorem trapInv_step_top {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {α : Fin φ.numVars → Bool} {w : Fin φ.clauses.length → Fin 3}
    (hsat : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (w c)).1 = (φ.clauses[c] (w c)).2)
    {μ μ' : Matching (CoNPV φ k)}
    (hinv : TrapInv φ k α w μ)
    (hstep : KBlockingStep (⊤ : SimpleGraph (CoNPV φ k))
      (conpCompProfile φ (by omega : 1 ≤ k)).rank k μ μ') :
    TrapInv φ k α w μ' := by
  have hk1 : 1 ≤ k := by omega
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  have hb_symm : IsKBlockingPair (⊤ : SimpleGraph (CoNPV φ k))
      (conpCompProfile φ hk1).rank k μ v u :=
    ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.property]), hb.2.2.2, hb.2.2.1⟩
  have hpad_rk : ∀ p : PadV k, (conpCompProfile φ hk1).rank (.pad p) (μ.val (.pad p)) ≤ k := fun p => by
    rw [hinv.1 p, rkC_eq_inc hk1 (by simp [conpPref, cpPadOnly]), rk_pad_mate' φ hk1]; omega
  have hx_rk : ∀ x : Fin φ.numVars, (conpCompProfile φ hk1).rank (vX x) (μ.val (vX x)) ≤ k := fun x => by
    rw [hinv.2.1 x]; cases α x
    · simp only [varLit, Bool.false_eq_true, ↓reduceIte]
      have hm : vF x ∈ conpPref φ hk1 (vX x) := by simp [conpPref, vF]
      rw [rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      simp [conpPref, vT, vF]; omega
    · simp only [varLit, ↓reduceIte]
      have hm : vT x ∈ conpPref φ hk1 (vX x) := by simp [conpPref, vT]
      rw [rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      simp [conpPref, vT]; omega
  have hlit_rk : ∀ x : Fin φ.numVars,
      (conpCompProfile φ hk1).rank (varLit x (α x)) (μ.val (varLit x (α x))) ≤ k := fun x => by
    have hmv : μ.val (varLit x (α x)) = vX x := by rw [← hinv.2.1 x, μ.property]
    rw [hmv]; cases α x
    · simp only [varLit, Bool.false_eq_true, ↓reduceIte]
      have hm : vX x ∈ conpPref φ hk1 (vF x) := by simp [conpPref, vX]
      rw [rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      simp [conpPref, vR, vX]; omega
    · simp only [varLit, ↓reduceIte]
      have hm : vX x ∈ conpPref φ hk1 (vT x) := by simp [conpPref, vX]
      rw [rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      simp [conpPref, vR, vX]; omega
  have hd1_rk : ∀ c : Fin φ.clauses.length,
      (conpCompProfile φ hk1).rank (vD1 c) (μ.val (vD1 c)) ≤ k := fun c => by
    have hc := hinv.2.2.2 c; by_cases hw : w c = 2
    · simp [hw] at hc; rw [hc]
      have hm : vL c 2 ∈ conpPref φ hk1 (vD1 c) := by simp [conpPref]
      rw [rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      simp [conpPref]; omega
    · simp [hw] at hc; rw [hc.1]
      have hm : vD2 c ∈ conpPref φ hk1 (vD1 c) := by simp [conpPref, vD2]
      rw [rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      simp [conpPref, vD2, vL]; omega
  have hd3_rk : ∀ c : Fin φ.clauses.length, w c ≠ 2 →
      (conpCompProfile φ hk1).rank (vD3 c) (μ.val (vD3 c)) ≤ k := fun c hw => by
    have hc := hinv.2.2.2 c; simp [hw] at hc; rw [hc.2]
    rcases hwc : w c with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ =>
      have hm : vL c 0 ∈ conpPref φ hk1 (vD3 c) := by simp [conpPref]
      change (conpCompProfile φ hk1).rank (vD3 c) (vL c 0) ≤ k
      rw [rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      simp [conpPref]; omega
    | 1, _ =>
      have hm : vL c 1 ∈ conpPref φ hk1 (vD3 c) := by simp [conpPref]
      change (conpCompProfile φ hk1).rank (vD3 c) (vL c 1) ≤ k
      rw [rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      simp [conpPref]; omega
    | 2, _ => exact absurd (Fin.ext (by simp [hwc])) hw
  have he_rk : ∀ c : Fin φ.clauses.length,
      (conpCompProfile φ hk1).rank (vE c) (μ.val (vE c)) ≤ k := fun c => by
    rw [hinv.2.2.1 c]
    have hm : vD c ∈ conpPref φ hk1 (vE c) := by simp [conpPref, vD]
    rw [rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
    simp [conpPref, vC, vD]; omega
  have hno_u_pad : ∀ p, u ≠ .pad p := fun p h => not_kBlocks_top_of_rank_le_k hk1 (h ▸ hpad_rk p) hb
  have hno_v_pad : ∀ p, v ≠ .pad p := fun p h => not_kBlocks_top_right_of_rank_le_k hk1 (h ▸ hpad_rk p) hb
  have hno_u_x : ∀ x, u ≠ vX x := fun x h => not_kBlocks_top_of_rank_le_k hk1 (h ▸ hx_rk x) hb
  have hno_v_x : ∀ x, v ≠ vX x := fun x h => not_kBlocks_top_right_of_rank_le_k hk1 (h ▸ hx_rk x) hb
  have hno_u_lit : ∀ x, u ≠ varLit x (α x) := fun x h => not_kBlocks_top_of_rank_le_k hk1 (h ▸ hlit_rk x) hb
  have hno_v_lit : ∀ x, v ≠ varLit x (α x) := fun x h => not_kBlocks_top_right_of_rank_le_k hk1 (h ▸ hlit_rk x) hb
  have hno_u_d1 : ∀ c, u ≠ vD1 c := fun c h => not_kBlocks_top_of_rank_le_k hk1 (h ▸ hd1_rk c) hb
  have hno_v_d1 : ∀ c, v ≠ vD1 c := fun c h => not_kBlocks_top_right_of_rank_le_k hk1 (h ▸ hd1_rk c) hb
  have hno_u_e : ∀ c, u ≠ vE c := fun c h => not_kBlocks_top_of_rank_le_k hk1 (h ▸ he_rk c) hb
  have hno_v_e : ∀ c, v ≠ vE c := fun c h => not_kBlocks_top_right_of_rank_le_k hk1 (h ▸ he_rk c) hb
  have hno_d : ∀ c, u ≠ vD c ∧ v ≠ vD c := fun c => by
    have hmv : μ.val (vD c) = vE c := by rw [← hinv.2.2.1 c, μ.property]
    have hm : vE c ∈ conpPref φ hk1 (vD c) := by simp [conpPref, vE]
    have hrk : (conpCompProfile φ hk1).rank (vD c) (μ.val (vD c)) = k + 1 := by
      rw [hmv, rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      have hidx := rk_after_cpP0 hk1 (a := vD1 c) (b := vE c) (rest := cpP1 φ k ++ cpP2 φ k)
        (by simp [vD1, vE]) (by intro p; simp [vE])
      have hlist : conpPref φ hk1 (vD c) = [vD1 c] ++ cpP0 φ k ++ [vE c] ++ (cpP1 φ k ++ cpP2 φ k) := by
        simp [conpPref, List.append_assoc]
      rw [hlist, hidx]
    exact ⟨fun h => not_kBlocks_top_of_head_locked hk1 (h ▸ hrk) (by simp [h, conpPref, vD]) (hd1_rk c) hb,
      fun h => not_kBlocks_top_of_head_locked hk1 (h ▸ hrk) (by simp [h, conpPref, vD]) (hd1_rk c) hb_symm⟩
  have hno_L : ∀ c, u ≠ vL c (w c) ∧ v ≠ vL c (w c) := fun c => by
    have hmv : μ.val (vL c (w c)) = clParV c (w c) := by
      have hc := hinv.2.2.2 c; by_cases hw : w c = 2
      · simp [hw] at hc; rw [hw, ← hc, μ.property]; rfl
      · simp [hw] at hc; rw [← hc.2, μ.property]; unfold clParV
        simp [show (w c).val ≠ 2 from fun hv => hw (Fin.ext hv)]
    have hm : clParV c (w c) ∈ conpPref φ hk1 (vL c (w c)) := by
      rcases hwc : w c with ⟨val, hlt⟩; match val, hlt with | 0, _ | 1, _ | 2, _ => simp [conpPref]
    have hrk : (conpCompProfile φ hk1).rank (vL c (w c)) (μ.val (vL c (w c))) = k + 1 := by
      rw [hmv, rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      have hne_lp : (clLitV c (w c) : CoNPV φ k) ≠ clParV c (w c) := by
        unfold clLitV varLit clParV; split_ifs <;> simp [vT, vF, vD1, vD3]
      have hnp_par : ∀ p : PadV k, clParV c (w c) ≠ .pad p := fun p => by
        unfold clParV; split_ifs <;> simp [vD1, vD3]
      have hidx := rk_after_cpP0 hk1 (a := clLitV c (w c)) (b := clParV c (w c))
        (rest := cpP1 φ k ++ cpP2 φ k) hne_lp hnp_par
      have hlist : conpPref φ hk1 (vL c (w c)) =
          [clLitV c (w c)] ++ cpP0 φ k ++ [clParV c (w c)] ++ (cpP1 φ k ++ cpP2 φ k) := by
        have h3 : w c = 0 ∨ w c = 1 ∨ w c = 2 := by
          rcases w c with ⟨val, hlt⟩; match val, hlt with
          | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl) | 2, _ => exact Or.inr (Or.inr rfl)
        rcases h3 with hw | hw | hw <;> rw [hw] <;> simp [conpPref, List.append_assoc]
      rw [hlist, hidx]
    have hhead : (conpPref φ hk1 (vL c (w c))).head? = some (clLitV c (w c)) := by
      rcases hwc : w c with ⟨val, hlt⟩; match val, hlt with | 0, _ | 1, _ | 2, _ => simp [conpPref]
    have hlit_eq : (clLitV c (w c) : CoNPV φ k) = varLit (φ.clauses[c] (w c)).1 (α (φ.clauses[c] (w c)).1) := by
      unfold clLitV; rw [hsat c]
    have hlock : (conpCompProfile φ hk1).rank (clLitV c (w c)) (μ.val (clLitV c (w c))) ≤ k := by
      rw [hlit_eq]; exact hlit_rk _
    exact ⟨fun h => not_kBlocks_top_of_head_locked hk1 (h ▸ hrk) (h ▸ hhead) hlock hb,
      fun h => not_kBlocks_top_of_head_locked hk1 (h ▸ hrk) (h ▸ hhead) hlock hb_symm⟩
  refine ⟨fun p => blockingMove_preserves_pair' hb.1 hb.2.1 (hinv.1 p) (hno_u_pad p) (hno_v_pad p)
      (hno_u_pad (padMate p)) (hno_v_pad (padMate p)),
    fun x => blockingMove_preserves_pair' hb.1 hb.2.1 (hinv.2.1 x) (hno_u_x x) (hno_v_x x)
      (hno_u_lit x) (hno_v_lit x),
    fun c => blockingMove_preserves_pair' hb.1 hb.2.1 (hinv.2.2.1 c) (hno_u_e c) (hno_v_e c)
      (hno_d c).1 (hno_d c).2,
    fun c => ?_⟩
  have hc := hinv.2.2.2 c
  by_cases hw : w c = 2
  · simp only [hw, ↓reduceIte] at hc ⊢
    exact blockingMove_preserves_pair' hb.1 hb.2.1 hc (hno_u_d1 c) (hno_v_d1 c)
      (hw ▸ (hno_L c).1) (hw ▸ (hno_L c).2)
  · simp only [hw, ↓reduceIte] at hc ⊢
    have hno_u_d3 : u ≠ vD3 c := fun h => not_kBlocks_top_of_rank_le_k hk1 (h ▸ hd3_rk c hw) hb
    have hno_v_d3 : v ≠ vD3 c := fun h => not_kBlocks_top_right_of_rank_le_k hk1 (h ▸ hd3_rk c hw) hb
    have hno_d2 : u ≠ vD2 c ∧ v ≠ vD2 c := by
      have hmv : μ.val (vD2 c) = vD1 c := by rw [← hc.1, μ.property]
      have hm : vD1 c ∈ conpPref φ hk1 (vD2 c) := by simp [conpPref, vD1]
      have hrk : (conpCompProfile φ hk1).rank (vD2 c) (μ.val (vD2 c)) = k + 1 := by
        rw [hmv, rkC_eq_inc hk1 hm, listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
        have hidx := rk_after_cpP0 hk1 (a := vD3 c) (b := vD1 c) (rest := cpP1 φ k ++ cpP2 φ k)
          (by simp [vD3, vD1]) (by intro p; simp [vD1])
        have hlist : conpPref φ hk1 (vD2 c) = [vD3 c] ++ cpP0 φ k ++ [vD1 c] ++ (cpP1 φ k ++ cpP2 φ k) := by
          simp [conpPref, List.append_assoc]
        rw [hlist, hidx]
      exact ⟨fun h => not_kBlocks_top_of_head_locked hk1 (h ▸ hrk) (by simp [h, conpPref, vD2]) (hd3_rk c hw) hb,
        fun h => not_kBlocks_top_of_head_locked hk1 (h ▸ hrk) (by simp [h, conpPref, vD2]) (hd3_rk c hw) hb_symm⟩
    exact ⟨blockingMove_preserves_pair' hb.1 hb.2.1 hc.1 (hno_u_d1 c) (hno_v_d1 c) hno_d2.1 hno_d2.2,
      blockingMove_preserves_pair' hb.1 hb.2.1 hc.2 hno_u_d3 hno_v_d3 (hno_L c).1 (hno_L c).2⟩


private theorem trapInv_reachable_top {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {α : Fin φ.numVars → Bool} {w : Fin φ.clauses.length → Fin 3}
    (hsat : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (w c)).1 = (φ.clauses[c] (w c)).2)
    {μ : Matching (CoNPV φ k)}
    (hreach : KReachable (⊤ : SimpleGraph (CoNPV φ k))
      (conpCompProfile φ (by omega : 1 ≤ k)).rank k (conpTrapStart φ k α w) μ) :
    TrapInv φ k α w μ := by
  induction hreach with
  | refl =>
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun c => ?_⟩
    by_cases hw : w c = 2
    · simp only [hw, ↓reduceIte]
      change (if w c = 2 then vL c 2 else vD2 c) = vL c 2; simp [hw]
    · simp only [hw, ↓reduceIte]
      exact ⟨by change (if w c = 2 then vL c 2 else vD2 c) = vD2 c; simp [hw],
        by change (if w c = 2 then vD3 c else vL c (w c)) = vL c (w c); simp [hw]⟩
  | tail _ hstep ih => exact trapInv_step_top hk hsat ih hstep

private theorem odd_cycle3_not_kStable {α : Type*} {G : SimpleGraph α} {rk : α → α → ℕ} {k : ℕ}
    {ν : Matching α} (hst : IsKStable G rk k ν)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (e_ab : G.Adj a b) (e_bc : G.Adj b c) (e_ca : G.Adj c a)
    (ha_c : rk a b + k ≤ rk a c) (ha_sb : rk a b + k ≤ rk a a) (ha_sc : rk a c + k ≤ rk a a)
    (hb_a : rk b c + k ≤ rk b a) (hb_sa : rk b a + k ≤ rk b b)
    (hc_b : rk c a + k ≤ rk c b) (hc_sb : rk c b + k ≤ rk c c)
    (ha_in : ν.val a = a ∨ ν.val a = b ∨ ν.val a = c)
    (hb_in : ν.val b = a ∨ ν.val b = b ∨ ν.val b = c)
    (hc_in : ν.val c = a ∨ ν.val c = b ∨ ν.val c = c) : False := by
  rcases ha_in with ha | ha | ha
  · rcases hb_in with hb | hb | hb
    · have := congrArg ν.val hb; rw [ν.property, ha] at this; exact hab this.symm
    · exact hst.2 a b ⟨e_ab, by rw [ha]; exact hab, by rw [ha]; exact ha_sb, by rw [hb]; exact hb_sa⟩
    · have hc : ν.val c = b := by rw [← hb, ν.property]
      exact hst.2 c a ⟨e_ca, by rw [hc]; exact hab.symm,
        by rw [hc]; exact hc_b, by rw [ha]; exact ha_sc⟩
  · have hb : ν.val b = a := by rw [← ha, ν.property]
    rcases hc_in with hc | hc | hc
    · have := congrArg ν.val hc; rw [ν.property, ha] at this; exact hbc this.symm
    · have := congrArg ν.val hc; rw [ν.property, hb] at this; exact hca this
    · exact hst.2 b c ⟨e_bc, by rw [hb]; exact hca.symm, by rw [hb]; exact hb_a, by rw [hc]; exact hc_sb⟩
  · have hc : ν.val c = a := by rw [← ha, ν.property]
    rcases hb_in with hb | hb | hb
    · have := congrArg ν.val hb; rw [ν.property, ha] at this; exact hbc this
    · exact hst.2 a b ⟨e_ab, by rw [ha]; exact hbc.symm, by rw [ha]; exact ha_c, by rw [hb]; exact hb_sa⟩
    · have := congrArg ν.val hb; rw [ν.property, hc] at this; exact hab this.symm

/-- No matching satisfying `TrapInv` is `k`-stable on `⊤` (`k ≥ 2`). -/
private theorem trapInv_not_kStable_top {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {α : Fin φ.numVars → Bool} {w : Fin φ.clauses.length → Fin 3}
    {μ : Matching (CoNPV φ k)} (hinv : TrapInv φ k α w μ)
    (hst : IsKStable (⊤ : SimpleGraph (CoNPV φ k))
      (conpCompProfile φ (by omega : 1 ≤ k)).rank k μ) : False := by
  have hk1 : 1 ≤ k := by omega
  let G := listGraph (conpPref φ hk1) (conpPref_irrefl' φ hk1) (fun _ _ => conpPref_symm' φ hk1)
  let ν := restrG G μ
  have hν : IsKStable G (listRank (conpPref φ hk1)) k ν :=
    isKStable_restrG_of_top (conpPref_irrefl' φ hk1) (fun _ _ => conpPref_symm' φ hk1)
      (mem_allCoNPV φ k) hst
  have hν_pad : ∀ p : PadV k, ν.val (.pad p) = .pad (padMate p) := fun p => by
    rw [restrG_apply, hinv.1 p, if_pos (by change _ ∈ conpPref φ hk1 _; simp [conpPref, cpPadOnly])]
  have hν_e : ∀ c : Fin φ.clauses.length, ν.val (vE c) = vD c := fun c => by
    rw [restrG_apply, hinv.2.2.1 c, if_pos (by change _ ∈ conpPref φ hk1 _; simp [conpPref, vD])]
  have hno_pad : ∀ u, (∀ p, u ≠ .pad p) → ∀ p, ν.val u ≠ .pad p := fun u hnp p h => by
    have := congrArg ν.val h; rw [ν.property, hν_pad p] at this; exact hnp (padMate p) this
  have hno_e : ∀ u, (∀ c, u ≠ vD c) → ∀ c, ν.val u ≠ vE c := fun u hnd c h => by
    have := congrArg ν.val h; rw [ν.property, hν_e c] at this; exact hnd c this
  have hmem_p_pad : ∀ z, (z ∈ cpP0 φ k ∨ z ∈ cpP1 φ k ∨ z ∈ cpP2 φ k) → ∃ p : PadV k, z = .pad p := by
    rintro z (h | h | h)
    · exact mem_cpPads_isPad φ k (List.mem_of_mem_take h)
    · exact mem_cpPads_isPad φ k (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact mem_cpP2_isPad φ k h
  have hcyc_in : ∀ i : Fin 3, ν.val (vC i) = vC 0 ∨ ν.val (vC i) = vC 1 ∨
      ν.val (vC i) = vC 2 ∨ ν.val (vC i) = vR 1 := by
    intro i; rcases hν.1 (vC i) with heq | hadj
    · rw [heq]; fin_cases i <;> simp
    · fin_cases i
      · change ν.val (vC 0) ∈ conpPref φ hk1 (vC 0) at hadj
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
        rcases hadj with (((((h | h) | h) | h) | h) | h) | h
        · exact Or.inr (Or.inl h)
        · unfold cpAllE at h; simp only [List.mem_map, List.mem_finRange, true_and] at h
          rcases h with ⟨c, hc⟩; exact absurd hc.symm (hno_e _ (by simp [vC, vD]) c)
        · rcases hmem_p_pad _ (Or.inl h) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vC]) p)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases hmem_p_pad _ (Or.inr (Or.inl h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vC]) p)
        · exact Or.inr (Or.inr (Or.inr h))
        · rcases hmem_p_pad _ (Or.inr (Or.inr h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vC]) p)
      · change ν.val (vC 1) ∈ conpPref φ hk1 (vC 1) at hadj
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
        rcases hadj with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases hmem_p_pad _ (Or.inl h) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vC]) p)
        · exact Or.inl h
        · rcases hmem_p_pad _ (Or.inr (Or.inl h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vC]) p)
        · exact Or.inr (Or.inr (Or.inr h))
        · rcases hmem_p_pad _ (Or.inr (Or.inr h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vC]) p)
      · change ν.val (vC 2) ∈ conpPref φ hk1 (vC 2) at hadj
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
        rcases hadj with ((((h | h) | h) | h) | h) | h
        · exact Or.inl h
        · rcases hmem_p_pad _ (Or.inl h) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vC]) p)
        · exact Or.inr (Or.inl h)
        · rcases hmem_p_pad _ (Or.inr (Or.inl h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vC]) p)
        · exact Or.inr (Or.inr (Or.inr h))
        · rcases hmem_p_pad _ (Or.inr (Or.inr h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vC]) p)
  have hr3_in : ν.val (vR 3) = vR 3 ∨ ν.val (vR 3) = vR 0 ∨ ν.val (vR 3) = vR 2 := by
    rcases hν.1 (vR 3) with heq | hadj
    · exact Or.inl heq
    · change ν.val (vR 3) ∈ conpPref φ hk1 (vR 3) at hadj
      simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with (((h | h) | h) | h) | h
      · exact Or.inr (Or.inl h)
      · rcases hmem_p_pad _ (Or.inl h) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vR]) p)
      · exact Or.inr (Or.inr h)
      · rcases hmem_p_pad _ (Or.inr (Or.inl h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vR]) p)
      · rcases hmem_p_pad _ (Or.inr (Or.inr h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vR]) p)
  have hcpP1_len : (cpP1 φ k).length = k - 1 := by simp [cpP1, cpPads, allPads_length]; omega
  have hr3_r0 : listRank (conpPref φ hk1) (vR 3) (vR 0) = 1 := by
    have hm : vR 0 ∈ conpPref φ hk1 (vR 3) := by simp [conpPref]
    rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]; simp [conpPref]
  have hr3_r2 : listRank (conpPref φ hk1) (vR 3) (vR 2) = k + 1 := by
    have hm : vR 2 ∈ conpPref φ hk1 (vR 3) := by simp [conpPref]
    rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
    have hidx := rk_after_cpP0 hk1 (a := vR 0) (b := vR 2) (rest := cpP1 φ k ++ cpP2 φ k)
      (by simp [vR]) (by intro p; simp [vR])
    have hl : conpPref φ hk1 (vR 3) = [vR 0] ++ cpP0 φ k ++ [vR 2] ++ (cpP1 φ k ++ cpP2 φ k) := by
      simp [conpPref, List.append_assoc]
    rw [hl, hidx]
  have hr0_r3 : listRank (conpPref φ hk1) (vR 0) (vR 3) = k + 2 := by
    have hm : vR 3 ∈ conpPref φ hk1 (vR 0) := by simp [conpPref]
    rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
    have hnot : vR 3 ∉ ([vR 1, vR 2] ++ cpP0 φ k : List (CoNPV φ k)) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; rintro ((h | h) | h)
      · simp [vR] at h
      · simp [vR] at h
      · rcases hmem_p_pad _ (Or.inl h) with ⟨p, hp⟩; simp [vR] at hp
    have hl : conpPref φ hk1 (vR 0) = ([vR 1, vR 2] ++ cpP0 φ k) ++ (vR 3 :: (cpP1 φ k ++ cpAllTF φ k ++ cpP2 φ k)) := by
      simp [conpPref, List.append_assoc]
    rw [hl, List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, List.length_append, cpP0_length' φ hk1]
    simp; omega
  have hr0_not_tf : ∀ z ∈ cpAllTF φ k, ν.val (vR 0) ≠ z := by
    intro z hz heq
    have hpre : z ∉ ([vR 1, vR 2] ++ cpP0 φ k ++ [vR 3] ++ cpP1 φ k : List (CoNPV φ k)) := by
      unfold cpAllTF at hz; simp only [List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with ⟨v, rfl | rfl⟩ <;>
        (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; rintro ((((h | h) | h) | h) | h)
         · simp [vR, vT, vF] at h
         · simp [vR, vT, vF] at h
         · rcases hmem_p_pad _ (Or.inl h) with ⟨p, hp⟩; simp [vT, vF] at hp
         · simp [vR, vT, vF] at h
         · rcases hmem_p_pad _ (Or.inr (Or.inl h)) with ⟨p, hp⟩; simp [vT, vF] at hp)
    have hmz : z ∈ conpPref φ hk1 (vR 0) := by simp [conpPref, hz]
    have hr0_ge : 2 * k + 2 ≤ listRank (conpPref φ hk1) (vR 0) (ν.val (vR 0)) := by
      rw [heq, listRank_of_mem _ (conpPref_irrefl' φ hk1) hmz]
      have hl : conpPref φ hk1 (vR 0) = ([vR 1, vR 2] ++ cpP0 φ k ++ [vR 3] ++ cpP1 φ k) ++ (cpAllTF φ k ++ cpP2 φ k) := by
        simp [conpPref, List.append_assoc]
      rw [hl, List.idxOf_append_of_notMem hpre, List.length_append, List.length_append,
        List.length_append, cpP0_length' φ hk1, hcpP1_len]
      simp; omega
    have hz_ne_r3 : z ≠ vR 3 := fun h => by
      subst h; unfold cpAllTF at hz; simp only [List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with ⟨v, h1 | h1⟩ <;> simp [vR, vT, vF] at h1
    have hr3_ge : k + 1 ≤ listRank (conpPref φ hk1) (vR 3) (ν.val (vR 3)) := by
      rcases hr3_in with h | h | h
      · rw [h]
        have := rk_nonpad_add_k_le_self φ hk1 (a := vR 3) (b := vR 0) (by simp [vR]) (by simp [vR]) (by simp [conpPref])
        rw [hr3_r0] at this; omega
      · have := congrArg ν.val h; rw [ν.property, heq] at this; exact absurd this.symm hz_ne_r3
      · rw [h, hr3_r2]
    exact hν.2 (vR 3) (vR 0) ⟨by change vR 0 ∈ conpPref φ hk1 (vR 3); simp [conpPref],
      fun h => by have := congrArg ν.val h; rw [ν.property, heq] at this; exact hz_ne_r3 this.symm,
      by rw [hr3_r0]; omega, by rw [hr0_r3]; omega⟩
  have hr0_in : ν.val (vR 0) = vR 0 ∨ ν.val (vR 0) = vR 1 ∨ ν.val (vR 0) = vR 2 ∨ ν.val (vR 0) = vR 3 := by
    rcases hν.1 (vR 0) with heq | hadj
    · exact Or.inl heq
    · change ν.val (vR 0) ∈ conpPref φ hk1 (vR 0) at hadj
      simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with (((((h | h) | h) | h) | h) | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases hmem_p_pad _ (Or.inl h) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vR]) p)
      · exact Or.inr (Or.inr (Or.inr h))
      · rcases hmem_p_pad _ (Or.inr (Or.inl h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vR]) p)
      · exact absurd rfl (hr0_not_tf _ h)
      · rcases hmem_p_pad _ (Or.inr (Or.inr h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vR]) p)
  have hr2_in : ν.val (vR 2) = vR 2 ∨ ν.val (vR 2) = vR 3 ∨ ν.val (vR 2) = vR 0 ∨ ν.val (vR 2) = vR 1 := by
    rcases hν.1 (vR 2) with heq | hadj
    · exact Or.inl heq
    · change ν.val (vR 2) ∈ conpPref φ hk1 (vR 2) at hadj
      simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with ((((h | h) | h) | h) | h) | h
      · exact Or.inr (Or.inl h)
      · rcases hmem_p_pad _ (Or.inl h) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vR]) p)
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases hmem_p_pad _ (Or.inr (Or.inl h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vR]) p)
      · exact Or.inr (Or.inr (Or.inr h))
      · rcases hmem_p_pad _ (Or.inr (Or.inr h)) with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp [vR]) p)
  by_cases hr1c : ν.val (vR 1) = vC 0 ∨ ν.val (vR 1) = vC 1 ∨ ν.val (vR 1) = vC 2
  · have hr0_ne1 : ν.val (vR 0) ≠ vR 1 := fun h => by
      have := congrArg ν.val h; rw [ν.property] at this
      rcases hr1c with hc | hc | hc <;> rw [hc] at this <;> simp [vR, vC] at this
    have hr2_ne1 : ν.val (vR 2) ≠ vR 1 := fun h => by
      have := congrArg ν.val h; rw [ν.property] at this
      rcases hr1c with hc | hc | hc <;> rw [hc] at this <;> simp [vR, vC] at this
    have hr0_r2 : listRank (conpPref φ hk1) (vR 0) (vR 2) = 2 := by
      have hm : vR 2 ∈ conpPref φ hk1 (vR 0) := by simp [conpPref]
      rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]; simp [conpPref, vR]
    have hr2_r3 : listRank (conpPref φ hk1) (vR 2) (vR 3) = 1 := by
      have hm : vR 3 ∈ conpPref φ hk1 (vR 2) := by simp [conpPref]
      rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]; simp [conpPref]
    have hr2_r0 : listRank (conpPref φ hk1) (vR 2) (vR 0) = k + 1 := by
      have hm : vR 0 ∈ conpPref φ hk1 (vR 2) := by simp [conpPref]
      rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      have hidx := rk_after_cpP0 hk1 (a := vR 3) (b := vR 0) (rest := cpP1 φ k ++ [vR 1] ++ cpP2 φ k)
        (by simp [vR]) (by intro p; simp [vR])
      have hl : conpPref φ hk1 (vR 2) = [vR 3] ++ cpP0 φ k ++ [vR 0] ++ (cpP1 φ k ++ [vR 1] ++ cpP2 φ k) := by
        simp [conpPref, List.append_assoc]
      rw [hl, hidx]
    exact odd_cycle3_not_kStable hν (a := vR 0) (b := vR 2) (c := vR 3)
      (by simp [vR]) (by simp [vR]) (by simp [vR])
      (by change _ ∈ conpPref φ hk1 _; simp [conpPref])
      (by change _ ∈ conpPref φ hk1 _; simp [conpPref])
      (by change _ ∈ conpPref φ hk1 _; simp [conpPref])
      (by rw [hr0_r2, hr0_r3]; omega)
      (rk_nonpad_add_k_le_self φ hk1 (by simp [vR]) (by simp [vR]) (by simp [conpPref]))
      (rk_nonpad_add_k_le_self φ hk1 (by simp [vR]) (by simp [vR]) (by simp [conpPref]))
      (by rw [hr2_r3, hr2_r0]; omega)
      (rk_nonpad_add_k_le_self φ hk1 (by simp [vR]) (by simp [vR]) (by simp [conpPref]))
      (by rw [hr3_r0, hr3_r2]; omega)
      (rk_nonpad_add_k_le_self φ hk1 (by simp [vR]) (by simp [vR]) (by simp [conpPref]))
      (by rcases hr0_in with h | h | h | h; exact Or.inl h; exact absurd h hr0_ne1; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
      (by rcases hr2_in with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h; exact absurd h hr2_ne1)
      (by rcases hr3_in with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
  · push_neg at hr1c
    have hc_ne1 : ∀ i : Fin 3, ν.val (vC i) ≠ vR 1 := fun i h => by
      have := congrArg ν.val h; rw [ν.property] at this
      fin_cases i
      · exact hr1c.1 this.symm
      · exact hr1c.2.1 this.symm
      · exact hr1c.2.2 this.symm
    have hc0_c1 : listRank (conpPref φ hk1) (vC 0) (vC 1) = 1 := by
      have hm : vC 1 ∈ conpPref φ hk1 (vC 0) := by simp [conpPref]
      rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]; simp [conpPref]
    have hc0_c2 : k + 1 ≤ listRank (conpPref φ hk1) (vC 0) (vC 2) := by
      have hm : vC 2 ∈ conpPref φ hk1 (vC 0) := by simp [conpPref]
      rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      have hnot : vC 2 ∉ ([vC 1] ++ cpAllE φ k ++ cpP0 φ k : List (CoNPV φ k)) := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; rintro ((h | h) | h)
        · simp [vC] at h
        · unfold cpAllE at h; simp only [List.mem_map, List.mem_finRange, true_and] at h
          rcases h with ⟨c, hc⟩; simp [vC, vE] at hc
        · rcases hmem_p_pad _ (Or.inl h) with ⟨p, hp⟩; simp [vC] at hp
      have hl : conpPref φ hk1 (vC 0) = ([vC 1] ++ cpAllE φ k ++ cpP0 φ k) ++ (vC 2 :: (cpP1 φ k ++ [vR 1] ++ cpP2 φ k)) := by
        simp [conpPref, List.append_assoc]
      rw [hl, List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, List.length_append,
        List.length_append, cpP0_length' φ hk1]
      simp; omega
    have hc1_c2 : listRank (conpPref φ hk1) (vC 1) (vC 2) = 1 := by
      have hm : vC 2 ∈ conpPref φ hk1 (vC 1) := by simp [conpPref]
      rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]; simp [conpPref]
    have hc1_c0 : listRank (conpPref φ hk1) (vC 1) (vC 0) = k + 1 := by
      have hm : vC 0 ∈ conpPref φ hk1 (vC 1) := by simp [conpPref]
      rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      have hidx := rk_after_cpP0 hk1 (a := vC 2) (b := vC 0) (rest := cpP1 φ k ++ [vR 1] ++ cpP2 φ k)
        (by simp [vC]) (by intro p; simp [vC])
      have hl : conpPref φ hk1 (vC 1) = [vC 2] ++ cpP0 φ k ++ [vC 0] ++ (cpP1 φ k ++ [vR 1] ++ cpP2 φ k) := by
        simp [conpPref, List.append_assoc]
      rw [hl, hidx]
    have hc2_c0 : listRank (conpPref φ hk1) (vC 2) (vC 0) = 1 := by
      have hm : vC 0 ∈ conpPref φ hk1 (vC 2) := by simp [conpPref]
      rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]; simp [conpPref]
    have hc2_c1 : listRank (conpPref φ hk1) (vC 2) (vC 1) = k + 1 := by
      have hm : vC 1 ∈ conpPref φ hk1 (vC 2) := by simp [conpPref]
      rw [listRank_of_mem _ (conpPref_irrefl' φ hk1) hm]
      have hidx := rk_after_cpP0 hk1 (a := vC 0) (b := vC 1) (rest := cpP1 φ k ++ [vR 1] ++ cpP2 φ k)
        (by simp [vC]) (by intro p; simp [vC])
      have hl : conpPref φ hk1 (vC 2) = [vC 0] ++ cpP0 φ k ++ [vC 1] ++ (cpP1 φ k ++ [vR 1] ++ cpP2 φ k) := by
        simp [conpPref, List.append_assoc]
      rw [hl, hidx]
    exact odd_cycle3_not_kStable hν (a := vC 0) (b := vC 1) (c := vC 2)
      (by simp [vC]) (by simp [vC]) (by simp [vC])
      (by change _ ∈ conpPref φ hk1 _; simp [conpPref])
      (by change _ ∈ conpPref φ hk1 _; simp [conpPref])
      (by change _ ∈ conpPref φ hk1 _; simp [conpPref])
      (by rw [hc0_c1]; omega)
      (rk_nonpad_add_k_le_self φ hk1 (by simp [vC]) (by simp [vC]) (by simp [conpPref]))
      (rk_nonpad_add_k_le_self φ hk1 (by simp [vC]) (by simp [vC]) (by simp [conpPref]))
      (by rw [hc1_c2, hc1_c0]; omega)
      (rk_nonpad_add_k_le_self φ hk1 (by simp [vC]) (by simp [vC]) (by simp [conpPref]))
      (by rw [hc2_c0, hc2_c1]; omega)
      (rk_nonpad_add_k_le_self φ hk1 (by simp [vC]) (by simp [vC]) (by simp [conpPref]))
      (by rcases hcyc_in 0 with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact absurd h (hc_ne1 0))
      (by rcases hcyc_in 1 with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact absurd h (hc_ne1 1))
      (by rcases hcyc_in 2 with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact absurd h (hc_ne1 2))

/-- Direction 1 (complete lists): if `φ` is satisfiable, `conpCompProfile φ hk` does NOT weakly
`k`-converge on `⊤` (`k ≥ 2`). -/
theorem not_weakConverges_conpComp_of_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hsat : φ.Satisfiable) :
    ¬ WeakConverges (⊤ : SimpleGraph (CoNPV φ k))
        (conpCompProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k := by
  intro hwc
  rcases hsat with ⟨α, hα⟩
  let w : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hα c)
  have hw : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (w c)).1 = (φ.clauses[c] (w c)).2 :=
    fun c => Classical.choose_spec (hα c)
  obtain ⟨μ, hr, hst⟩ := hwc (conpTrapStart φ k α w) (isAcc_top _)
  exact trapInv_not_kStable_top hk (trapInv_reachable_top hk hw hr) hst

/-! ## Section 4: Complete-List Unsatisfiability Reduction Theorems -/

/-- Complete-list all-start weak `k`-convergence equivalence on `⊤` (`k ≥ 2`):
`conpNormCompProfile φ` weakly `k`-converges iff `φ` is unsatisfiable
(empty-start convergence and existence of a `k`-stable matching are proved separately above). -/
theorem weakConverges_conpNormComp_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (CoNPV (normFormula φ) k))
      (conpNormCompProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      ¬ φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  constructor
  · intro hwc hsat
    exact not_weakConverges_conpComp_of_sat (normFormula φ) hk
      ((normFormula_satisfiable φ).mpr hsat) hwc
  · intro hunsat
    exact weakConverges_conpComp_of_not_sat hk1
      (fun hs => hunsat ((normFormula_satisfiable φ).mp hs))

/-- Complete-list all-start weak `k`-convergence equivalence on `CompleteProfile N` (`k ≥ 2`). -/
theorem weakConverges_conpCompleteProfile_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (CoNPV (normFormula φ) k))))
      (conpCompleteProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).partnerRank k ↔
      ¬ φ.Satisfiable := by
  rw [conpCompleteProfile, weakConverges_graphProfileTopToComplete_iff]
  exact weakConverges_conpNormComp_iff φ hk

/-- Complete-list specialization to `k = 2` on `CompleteProfile N`. -/
theorem weakConverges_conpCompleteProfile_2_iff (φ : Formula) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (CoNPV (normFormula φ) 2))))
      (conpCompleteProfile φ (by decide : 1 ≤ 2)).partnerRank 2 ↔
      ¬ φ.Satisfiable :=
  weakConverges_conpCompleteProfile_iff φ (le_refl 2)

/-- Existential complete-list unsatisfiability reduction statement (`k ≥ 2`) with linear agent count bound
and unconditional empty-start convergence (coNP-hardness follows via the external complexity facts in the module header). -/
theorem exists_completeProfile_weakConverges_iff_not_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (N : ℕ) (p : CompleteProfile N),
      N ≤ 3 * φ.numVars + 8 * φ.clauses.length + (4 * k + 16) ∧
      WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin N)) p.partnerRank k ∧
      (WeakConverges (⊤ : SimpleGraph (Fin N)) p.partnerRank k ↔ ¬ φ.Satisfiable) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  exact ⟨Fintype.card (CoNPV (normFormula φ) k), conpCompleteProfile φ hk1,
    card_CoNPV_norm_le φ hk1,
    weakConvergesFromEmpty_conpCompleteProfile φ hk1,
    weakConverges_conpCompleteProfile_iff φ hk⟩

end CoNPTrapComplete

end Roommates.Convergence.WeakProfileCoNPComp
