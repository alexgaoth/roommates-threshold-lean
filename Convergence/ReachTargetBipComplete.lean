import Convergence.ReachTargetBip
import Convergence.ReachTargetBipCompleteCore

/-
QBF Equivalence for Target Reachability to a Given `k`-Stable Matching on
Balanced Complete Bipartite Graphs with Complete Strict Preferences (`k ≥ 2`)

What is proved in Lean:
For every quantified Boolean formula `Φ : QBF` in prenex CNF and every integer `k ≥ 2`
(with explicit specialization to `k = 2`), this module constructs two finite sides
`A = BipQBFLeft Φ k` and `B = BipQBFRight Φ k` of equal cardinality
`|A| = |B| ≤ (4 * k - 3) * (21 * Φ.size)` (`|A| = |B| ≤ 105 * Φ.size` for `k = 2`),
the complete bipartite graph `completeBipSumGraph A B` between `A` and `B`,
one complete strict preference profile `bipQBFCompSumProfile Φ k` (every agent in `A`
strictly ranks all agents in `B`, and every agent in `B` strictly ranks all agents in `A`),
one acceptable start matching `bipQBFStartSum Φ k`, and one acceptable target matching
`bipQBFTargetSum Φ k` that is `k`-stable for each formula `Φ` and every `k ≥ 2`, and proves
`KReachable (completeBipSumGraph A B) (bipQBFCompSumProfile Φ k).rank k
  (bipQBFStartSum Φ k) (bipQBFTargetSum Φ k) ↔ Φ.eval = true`
(`reach_target_bipCompSum_iff`, `reach_target_bipCompSum_2_iff`, plus the non-sum forms
`reach_target_bipComp_iff`, `reach_target_bipComp_2_iff` and the existential wrappers
`exists_completeBip_balanced_reach_target_kStable_iff_qbf` and
`exists_completeBip_balanced_reach_target_2Stable_iff_qbf`; the uniform definitions do not
depend on `Φ.eval`).

Step from `Convergence.ReachTargetBip` (`ReachTargetBip.lean`):
This module is a completion step on top of `Convergence.ReachTargetBip`, using the general
bridged-state master-list completion framework in `Convergence.ReachTargetBipCompleteCore`
(`kReachable_bipComplete_iff_of_inv`, `isKStable_bipComplete_of_last`). It adds zero vertices
and keeps `bipQBFStart Φ k` and `bipQBFTarget Φ k` unchanged, completing each agent's
incomplete list `liftList (qBipCore Φ) k` to all opposite-side vertices in the fixed master
order `allBipQBFV Φ k` with `Sum.inl (.top .finB)` placed last. Any non-adjacent `k`-blocking
pair from a clean reachable state joins the unique pair of opposite-side singles, producing a
bridged state whose only outgoing `k`-blocking moves return to clean states, while placing
`.finB` last keeps `bipQBFTarget Φ k` `k`-stable for each formula `Φ` and every `k ≥ 2`.

PSPACE-completeness (requires facts not formalized in Lean):
1. Deciding truth of a quantified Boolean formula in prenex CNF (`Φ.eval = true`) is
   PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the balanced complete bipartite instance, complete
   strict preference profile, start matching, and target matching are computable in
   polynomial time in `Φ.size`.
3. Membership of `k`-blocking target reachability in PSPACE follows from polynomial-space
   graph reachability (Savitch 1970).
Together with Facts 1–3 and `reach_target_bipCompSum_iff`, deciding target reachability to a
given `k`-stable matching on balanced complete bipartite graphs with complete strict
preferences is PSPACE-complete for each fixed (or unary) `k ≥ 2`.

Scope and limits:
- One given `k`-stable target from one given acceptable start (`KReachable`), not existential
  reachability to some `k`-stable matching: on any bipartite graph (`k ≥ 1`), some `k`-stable
  matching is reachable in at most `n^2 / 2` moves (`Convergence.BipartiteShort`), and in
  every tested instance of this construction, another `k`-stable matching is 1 move away from
  `bipQBFStart Φ k`, by matching its two single vertices `(wire (.ent 0) true, wire (.ent 0) false)`
  (computed, not proved in Lean).
- Applies to each fixed (or unary) `k ≥ 2`; it does not cover `k` encoded in binary or `k = 1`.
- These files do not show that `k ≥ 2` is harder than `k = 1`: for `k = 1` on bipartite graphs
  with incomplete strict preferences, target reachability to a given `1`-stable matching from
  an arbitrary initial matching is already known to be NP-hard (Hoefer and Wagner,
  arXiv:1409.4304, Theorem 3 of Section 2.2, case 5, numbered 2.3 in the arXiv HTML form;
  Hoefer, Vaz and Wagner, "Dynamics in matching and coalition formation games with structural
  constraints", Theorem 3, case 6; both texts state it as NP-complete, and the bound on the
  length of sequences in the second text, its Theorem 2, is for correlated preferences). For
  `k = 1`, Rudov (arXiv:2403.12183, Theorem 1) proved, in the two-sided model of that paper,
  that each unstable matching reaches each stable matching exactly when there is no
  non-trivial fragment (`Convergence.BipartiteK1Target` has a bound `3 n^2 / 4 + n` under the
  hypothesis `NoLockedFragment`), whereas some `1`-stable matching is reached by at most
  `n^2 / 2` moves (`Convergence.BipartiteShort`; a polynomial bound for `k = 1` is Theorem 4
  of Ackermann, Goldberg, Mirrokni, Röglin and Vöcking, SIAM J. Comput. 40, 2011). On tested instances
  of this construction (`bipQBFCompProfile Φ 1`, and `k_move = 1` on `k = 2, 3`),
  `bipQBFTarget` fails `1`-stability because `(top.finA, top.finB)` and `(top.goA, top.goB)`
  are `1`-blocking pairs (computed, not proved in Lean).
- Complete bipartite graph (degree `|A|`, no constant degree bound), and does not address
  non-bipartite complete graphs (see `Convergence.ReachQBFComplete` for reaching some
  `k`-stable matching on non-bipartite complete lists).
-/

namespace Roommates.Convergence.ReachTargetBipComplete

open Roommates
open Roommates.Convergence
open Roommates.Convergence.ReachQBF
open Roommates.Convergence.ReachTargetBip

/-- Canonical list of all 18 `BitV` internal vertices. -/
def allBitVList : List BitV :=
  [.goB, .goA, .retB, .retA, .bsw, .a0, .a1, .b0, .b1, .e0, .e1,
   .bm0, .bm1, .am, .bo0, .bo1, .ao0, .ao1]

/-- Canonical list of the 5 `TopV` vertices other than `.finB`. -/
def allTopVRestList : List TopV :=
  [.goB, .goA, .midA, .midB, .finA]

/-- Canonical list of all `WireId Φ` identifiers. -/
def allWireIdList (Φ : QBF) : List (WireId Φ) :=
  (List.finRange (Φ.qprefix.length + 1)).map .ent ++
  (List.finRange (Φ.qprefix.length + 1)).map .pas ++
  (List.finRange (Φ.clauses.length + 1)).map .cl ++
  (allLitIds Φ).map .sp ++
  (allLitIds Φ).map .mg

/-- Canonical list of all `BitId Φ` identifiers. -/
def allBitIdList (Φ : QBF) : List (BitId Φ) :=
  (List.finRange Φ.qprefix.length).map .var ++
  (List.finRange Φ.qprefix.length).map .lkE ++
  (allLitIds Φ).map .lkC ++ [.bar]

/-- Canonical list of all `LockId Φ` identifiers. -/
def allLockIdList (Φ : QBF) : List (LockId Φ) :=
  (List.finRange Φ.qprefix.length).map .inl ++ (allLitIds Φ).map .inr

/-- Canonical list of all `QCore Φ` vertices except `.top .finB`. -/
def allQCoreRest (Φ : QBF) : List (QCore Φ) :=
  ((allWireIdList Φ).flatMap fun w => [.wire w false, .wire w true]) ++
  ((allBitIdList Φ).flatMap fun b => allBitVList.map (.bit b)) ++
  ((allLockIdList Φ).flatMap fun l => [.slot l false, .slot l true]) ++
  allTopVRestList.map .top

/-- Canonical list of all `QCore Φ` vertices, ending with `.top .finB`. -/
def allQCoreList (Φ : QBF) : List (QCore Φ) :=
  allQCoreRest Φ ++ [.top .finB]

/-- Canonical list of all padding vertices in `BipQBFV Φ k`. -/
def allPadVList (Φ : QBF) (k : ℕ) : List (BipQBFV Φ k) :=
  (allQCoreList Φ).flatMap fun c =>
    (List.finRange (k - 1)).flatMap fun j =>
      [false, true].flatMap fun b =>
        [false, true].map fun fl => Sum.inr (c, j, b, fl)

/-- Canonical list of all `BipQBFV Φ k` vertices except `Sum.inl (.top .finB)`. -/
def allBipQBFVRest (Φ : QBF) (k : ℕ) : List (BipQBFV Φ k) :=
  (allQCoreRest Φ).map Sum.inl ++ allPadVList Φ k

/-- Canonical master list covering `BipQBFV Φ k` with `Sum.inl (.top .finB)` last. -/
def allBipQBFV (Φ : QBF) (k : ℕ) : List (BipQBFV Φ k) :=
  allBipQBFVRest Φ k ++ [Sum.inl (.top .finB)]

private theorem nodup_flatMap_of_inj {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a, (f a).Nodup)
    (hdisj : ∀ a₁ a₂ x, x ∈ f a₁ → x ∈ f a₂ → a₁ = a₂) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => hf a, hl.imp_of_mem ?_⟩
  intro a₁ a₂ _ _ hne
  exact List.disjoint_left.mpr fun x h1 h2 => hne (hdisj a₁ a₂ x h1 h2)

private theorem nodup_append_of_pred {α : Type*} {l₁ l₂ : List α} (P : α → Prop)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hP1 : ∀ x ∈ l₁, P x) (hP2 : ∀ x ∈ l₂, ¬ P x) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun x hx y hy hxy => hP2 y hy (hxy ▸ hP1 x hx)⟩

private theorem allBitVList_nodup : allBitVList.Nodup := by decide
private theorem mem_allBitVList (x : BitV) : x ∈ allBitVList := by cases x <;> decide
private theorem allTopVRestList_nodup : allTopVRestList.Nodup := by decide
private theorem mem_allTopVRestList_of_ne {t : TopV} (h : t ≠ .finB) : t ∈ allTopVRestList := by
  cases t <;> simp_all [allTopVRestList]

private theorem allWireIdList_nodup (Φ : QBF) : (allWireIdList Φ).Nodup := by
  unfold allWireIdList
  have h1 : ((List.finRange (Φ.qprefix.length + 1)).map WireId.ent).Nodup :=
    (List.nodup_finRange _).map (fun _ _ h => by injection h)
  have h2 : ((List.finRange (Φ.qprefix.length + 1)).map WireId.pas).Nodup :=
    (List.nodup_finRange _).map (fun _ _ h => by injection h)
  have h3 : ((List.finRange (Φ.clauses.length + 1)).map WireId.cl).Nodup :=
    (List.nodup_finRange _).map (fun _ _ h => by injection h)
  have h4 : ((allLitIds Φ).map WireId.sp).Nodup :=
    (allLitIds_nodup Φ).map (fun _ _ h => by injection h)
  have h5 : ((allLitIds Φ).map WireId.mg).Nodup :=
    (allLitIds_nodup Φ).map (fun _ _ h => by injection h)
  have h12 := nodup_append_of_pred (fun w => match w with | .ent _ => True | _ => False) h1 h2
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)
  have h123 := nodup_append_of_pred (fun w => match w with | .cl _ => False | _ => True) h12 h3
    (by intro _ hx; rcases List.mem_append.mp hx with hx | hx <;>
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩ <;> trivial)
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)
  have h1234 := nodup_append_of_pred (fun w => match w with | .sp _ => False | _ => True) h123 h4
    (by intro _ hx; rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx <;>
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩ <;> trivial
        · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)
  exact nodup_append_of_pred (fun w => match w with | .mg _ => False | _ => True) h1234 h5
    (by intro _ hx; rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx <;>
            rcases List.mem_map.mp hx with ⟨_, _, rfl⟩ <;> trivial
          · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial
        · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)

private theorem mem_allWireIdList (Φ : QBF) (w : WireId Φ) : w ∈ allWireIdList Φ := by
  unfold allWireIdList; cases w <;> simp [mem_allLitIds]

private theorem allBitIdList_nodup (Φ : QBF) : (allBitIdList Φ).Nodup := by
  unfold allBitIdList
  have h1 : ((List.finRange Φ.qprefix.length).map BitId.var).Nodup :=
    (List.nodup_finRange _).map (fun _ _ h => by injection h)
  have h2 : ((List.finRange Φ.qprefix.length).map BitId.lkE).Nodup :=
    (List.nodup_finRange _).map (fun _ _ h => by injection h)
  have h3 : ((allLitIds Φ).map BitId.lkC).Nodup :=
    (allLitIds_nodup Φ).map (fun _ _ h => by injection h)
  have h12 := nodup_append_of_pred (fun b => match b with | .var _ => True | _ => False) h1 h2
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)
  have h123 := nodup_append_of_pred (fun b => match b with | .lkC _ => False | _ => True) h12 h3
    (by intro _ hx; rcases List.mem_append.mp hx with hx | hx <;>
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩ <;> trivial)
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)
  exact nodup_append_of_pred (fun b => match b with | .bar => False | _ => True) h123
    (List.nodup_singleton _)
    (by intro _ hx; rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx <;>
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩ <;> trivial
        · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)
    (by intro _ hx; rcases List.mem_singleton.mp hx with rfl; exact id)

private theorem mem_allBitIdList (Φ : QBF) (b : BitId Φ) : b ∈ allBitIdList Φ := by
  unfold allBitIdList; cases b <;> simp [mem_allLitIds]

private theorem allLockIdList_nodup (Φ : QBF) : (allLockIdList Φ).Nodup := by
  unfold allLockIdList
  exact nodup_append_of_pred (fun l => match l with | .inl _ => True | .inr _ => False)
    ((List.nodup_finRange _).map Sum.inl_injective)
    ((allLitIds_nodup Φ).map Sum.inr_injective)
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)

private theorem mem_allLockIdList (Φ : QBF) (l : LockId Φ) : l ∈ allLockIdList Φ := by
  unfold allLockIdList; cases l <;> simp [mem_allLitIds]

private theorem allQCoreRest_nodup (Φ : QBF) : (allQCoreRest Φ).Nodup := by
  unfold allQCoreRest
  have h1 : ((allWireIdList Φ).flatMap fun w => [QCore.wire w false, QCore.wire w true]).Nodup :=
    nodup_flatMap_of_inj (allWireIdList_nodup Φ) (fun _ => by simp) (fun _ _ x hx1 hx2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> injection h)
  have h2 : ((allBitIdList Φ).flatMap fun b => allBitVList.map (QCore.bit b)).Nodup :=
    nodup_flatMap_of_inj (allBitIdList_nodup Φ)
      (fun _ => allBitVList_nodup.map (fun _ _ h => by injection h))
      (fun _ _ _ hx1 hx2 => by
        rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
        injection h with hb; exact hb.symm)
  have h3 : ((allLockIdList Φ).flatMap fun l => [QCore.slot l false, QCore.slot l true]).Nodup :=
    nodup_flatMap_of_inj (allLockIdList_nodup Φ) (fun _ => by simp) (fun _ _ x hx1 hx2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> injection h)
  have h4 : (allTopVRestList.map (QCore.top (Φ := Φ))).Nodup :=
    allTopVRestList_nodup.map (fun _ _ h => by injection h)
  have h12 := nodup_append_of_pred (fun c => match c with | .wire _ _ => True | _ => False) h1 h2
    (by intro _ hx; rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩; simp at hx; rcases hx with rfl | rfl <;> trivial)
    (by intro _ hx; rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)
  have h123 := nodup_append_of_pred (fun c => match c with | .slot _ _ => False | _ => True) h12 h3
    (by intro _ hx; rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩; simp at hx; rcases hx with rfl | rfl <;> trivial
        · rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)
    (by intro _ hx; rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩; simp at hx; rcases hx with rfl | rfl <;> exact id)
  exact nodup_append_of_pred (fun c => match c with | .top _ => False | _ => True) h123 h4
    (by intro _ hx; rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩; simp at hx; rcases hx with rfl | rfl <;> trivial
          · rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial
        · rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩; simp at hx; rcases hx with rfl | rfl <;> trivial)
    (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)

private theorem finB_not_mem_allQCoreRest (Φ : QBF) : QCore.top .finB ∉ allQCoreRest Φ := by
  unfold allQCoreRest
  intro h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_flatMap.mp h with ⟨_, _, hx⟩; simp at hx
      · rcases List.mem_flatMap.mp h with ⟨_, _, hx⟩; rcases List.mem_map.mp hx with ⟨_, _, heq⟩; cases heq
    · rcases List.mem_flatMap.mp h with ⟨_, _, hx⟩; simp at hx
  · rcases List.mem_map.mp h with ⟨t, ht, heq⟩; injection heq with ht'; subst ht'; exact absurd ht (by decide)

private theorem allQCoreList_nodup (Φ : QBF) : (allQCoreList Φ).Nodup :=
  nodup_append_of_pred (fun c => c ≠ QCore.top .finB)
    (allQCoreRest_nodup Φ) (List.nodup_singleton _)
    (fun _ hx hEq => finB_not_mem_allQCoreRest Φ (hEq ▸ hx))
    (fun _ hx hne => hne (List.mem_singleton.mp hx))

private theorem mem_allQCoreList (Φ : QBF) (c : QCore Φ) : c ∈ allQCoreList Φ := by
  unfold allQCoreList allQCoreRest
  cases c with
  | wire w s => cases s <;> simp [mem_allWireIdList]
  | bit b x => simp [mem_allBitIdList, mem_allBitVList]
  | slot l s => cases s <;> simp [mem_allLockIdList]
  | top t =>
    by_cases ht : t = .finB
    · subst ht; simp
    · simp [mem_allTopVRestList_of_ne ht]

private theorem allPadVList_nodup (Φ : QBF) (k : ℕ) : (allPadVList Φ k).Nodup := by
  unfold allPadVList
  refine nodup_flatMap_of_inj (allQCoreList_nodup Φ) (fun c => ?_) (fun c₁ c₂ x hx1 hx2 => ?_)
  · refine nodup_flatMap_of_inj (List.nodup_finRange _) (fun j => ?_) (fun j₁ j₂ _ hx1 hx2 => ?_)
    · refine nodup_flatMap_of_inj (by decide) (fun b => ?_) (fun b₁ b₂ _ hx1 hx2 => ?_)
      · exact (by decide : ([false, true] : List Bool).Nodup).map (fun _ _ h => by injection h with h; cases h; rfl)
      · rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
        injection h with h; cases h; rfl
    · rcases List.mem_flatMap.mp hx1 with ⟨_, _, hx1⟩
      rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hx2 with ⟨_, _, hx2⟩
      rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
      injection h with h; cases h; rfl
  · rcases List.mem_flatMap.mp hx1 with ⟨_, _, hx1⟩
    rcases List.mem_flatMap.mp hx1 with ⟨_, _, hx1⟩
    rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp hx2 with ⟨_, _, hx2⟩
    rcases List.mem_flatMap.mp hx2 with ⟨_, _, hx2⟩
    rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
    injection h with h; cases h; rfl

theorem allBipQBFV_nodup (Φ : QBF) (k : ℕ) : (allBipQBFV Φ k).Nodup := by
  unfold allBipQBFV allBipQBFVRest
  have hrest : ((allQCoreRest Φ).map Sum.inl ++ allPadVList Φ k).Nodup :=
    nodup_append_of_pred (fun x => match x with | .inl _ => True | .inr _ => False)
      ((allQCoreRest_nodup Φ).map Sum.inl_injective)
      (allPadVList_nodup Φ k)
      (by intro _ hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)
      (by intro _ hx; unfold allPadVList at hx
          rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩
          rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩
          rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact id)
  refine nodup_append_of_pred (fun x => x ≠ Sum.inl (.top .finB)) hrest (List.nodup_singleton _)
    (fun x hx hEq => ?_) (fun x hx hne => hne (List.mem_singleton.mp hx))
  subst hEq
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_map.mp hx with ⟨c, hc, heq⟩
    injection heq with hc'; subst hc'; exact finB_not_mem_allQCoreRest Φ hc
  · unfold allPadVList at hx
    rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩
    rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩
    rcases List.mem_flatMap.mp hx with ⟨_, _, hx⟩
    rcases List.mem_map.mp hx with ⟨_, _, heq⟩; cases heq

theorem mem_allBipQBFV (Φ : QBF) (k : ℕ) (x : BipQBFV Φ k) : x ∈ allBipQBFV Φ k := by
  unfold allBipQBFV allBipQBFVRest
  rcases x with c | ⟨c, j, b, fl⟩
  · by_cases hc : c = .top .finB
    · subst hc; simp
    · have hmc : c ∈ allQCoreRest Φ := by
        have hm := mem_allQCoreList Φ c
        unfold allQCoreList at hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact h1
        · exact absurd (List.mem_singleton.mp h2) hc
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hmc))
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    unfold allPadVList
    refine List.mem_flatMap.mpr ⟨c, mem_allQCoreList Φ c, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
    refine List.mem_flatMap.mpr ⟨b, by cases b <;> simp, List.mem_map.mpr ⟨fl, by cases fl <;> simp, rfl⟩⟩

/-- Complete bipartite acceptability graph on `BipQBFV Φ k`. -/
def bipQBFCompGraph (Φ : QBF) (k : ℕ) : SimpleGraph (BipQBFV Φ k) :=
  completeBipGraph (bipQBFColor Φ k)

instance bipQBFCompGraph_decidableRel (Φ : QBF) (k : ℕ) :
    DecidableRel (bipQBFCompGraph Φ k).Adj :=
  completeBipGraph_decidableRel (bipQBFColor Φ k)

/-- Complete strict preference list of every vertex in `BipQBFV Φ k`. -/
def bipQBFCompPref (Φ : QBF) (k : ℕ) : BipQBFV Φ k → List (BipQBFV Φ k) :=
  bipCompletePref (liftList (qBipCore Φ) k) (bipQBFColor Φ k) (allBipQBFV Φ k)

/-- Complete strict preference profile on `bipQBFCompGraph Φ k`. -/
def bipQBFCompProfile (Φ : QBF) (k : ℕ) : GraphProfile (bipQBFCompGraph Φ k) :=
  bipCompleteProfile (liftList (qBipCore Φ) k) (bipQBFColor Φ k) (allBipQBFV Φ k)
    (liftList_nodup (qBipCore Φ) k)
    (fun _ _ h => liftList_side_ne (qBipCore Φ) k h)
    (allBipQBFV_nodup Φ k) (mem_allBipQBFV Φ k)

private theorem bipQBFListGraph_eq (Φ : QBF) (k : ℕ) :
    bipListGraph (liftList (qBipCore Φ) k) (bipQBFColor Φ k)
      (fun _ _ h => liftList_side_ne (qBipCore Φ) k h)
      (fun u v h => (liftList_symm (qBipCore Φ) k u v).1 h) = bipQBFGraph Φ k := rfl

private theorem bipQBFListProfile_rank_eq (Φ : QBF) (k : ℕ) :
    (bipListProfile (liftList (qBipCore Φ) k) (bipQBFColor Φ k)
      (liftList_nodup (qBipCore Φ) k)
      (fun _ _ h => liftList_side_ne (qBipCore Φ) k h)
      (fun u v h => (liftList_symm (qBipCore Φ) k u v).1 h)).rank =
    (bipQBFProfile Φ k).rank := rfl

/-- Invariant on `BipQBFV Φ k`: all pads matched and at most one single per color. -/
private def bipInv (Φ : QBF) (k : ℕ) (μ : Matching (BipQBFV Φ k)) : Prop :=
  PadsMatched μ ∧
    ∀ x y : BipQBFV Φ k, μ.val x = x → μ.val y = y →
      bipQBFColor Φ k x = bipQBFColor Φ k y → x = y

private theorem bitS0_ne_self (Φ : QBF) (b : BitId Φ) (x : BitV) :
    bitS0 Φ b x ≠ QCore.bit b x := by
  intro hc
  cases x <;> simp only [bitS0] at hc
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · cases b with
    | var v =>
      simp only [chainHead] at hc
      cases h : (slotList Φ v true).head? <;> rw [h] at hc <;> cases hc
    | lkE _ => cases hc
    | lkC _ => cases hc
    | bar => cases hc
  · cases hc
  · cases b with
    | var v =>
      simp only [chainTail] at hc
      cases h : (slotList Φ v true).getLast? <;> rw [h] at hc <;> cases hc
    | lkE _ => cases hc
    | lkC _ => cases hc
    | bar => cases hc
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · cases hc

private theorem slotS0_ne_self (Φ : QBF) (lk : LockId Φ) (s : Bool) :
    slotS0 Φ lk s ≠ QCore.slot lk s := by
  intro hc
  unfold slotS0 at hc
  split_ifs at hc with h1 hs
  · subst hs; unfold slotNext at hc
    cases h : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) <;> rw [h] at hc <;> cases hc
  · have hsf : s = false := Bool.eq_false_iff.mpr hs
    subst hsf; unfold slotPrev at hc
    cases h : prevIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) <;> rw [h] at hc <;> cases hc
  · cases s <;> cases hc

private theorem bipInv_start (Φ : QBF) (k : ℕ) : bipInv Φ k (bipQBFStart Φ k) := by
  refine ⟨mkCoreMatching_padsMatched _ _, fun x y hx hy hcol => ?_⟩
  have hsingle : ∀ z : BipQBFV Φ k, (bipQBFStart Φ k).val z = z →
      z = Sum.inl (.wire (.ent 0) false) ∨ z = Sum.inl (.wire (.ent 0) true) := by
    intro z hz
    rcases z with c | ⟨c, j, b, fl⟩
    · have hc : startCore Φ c = c := Sum.inl.inj hz
      cases c with
      | wire w s =>
        simp only [startCore] at hc
        split_ifs at hc with hw
        · subst hw; cases s <;> [left; right] <;> rfl
        · cases s <;> simp at hc
      | bit b x => exact absurd hc (bitS0_ne_self Φ b x)
      | slot lk s => exact absurd hc (slotS0_ne_self Φ lk s)
      | top t => cases t <;> simp [startCore] at hc
    · exfalso; cases fl <;> simp [bipQBFStart, mkCoreMatching] at hz
  rcases hsingle x hx with rfl | rfl <;> rcases hsingle y hy with rfl | rfl
  · rfl
  · simp [bipQBFColor, liftSide, qBipCore, qSide] at hcol
  · simp [bipQBFColor, liftSide, qBipCore, qSide] at hcol
  · rfl

private theorem bipInv_step (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    {μ ν : Matching (BipQBFV Φ k)} (hP : bipInv Φ k μ)
    (hstep : KBlockingStep (bipQBFGraph Φ k) (bipQBFProfile Φ k).rank k μ ν) :
    bipInv Φ k ν := by
  have hpν : PadsMatched ν := padsMatched_preserved (qBipCore Φ) hk hP.1 hstep
  refine ⟨hpν, ?_⟩
  rcases hstep with ⟨hacc, u, v, hb, rfl⟩
  have hsingle_pair : μ.val u = u ∨ μ.val v = v := by
    rcases (isKBlockingPair_iff_coreCanFire (qBipCore Φ) hk hacc hP.1 u v).1 hb with
      ⟨cu, cv, rfl, rfl, hf | hf⟩
    · left; rw [coreOf_eq hP.1, hf.2.1]
    · right; rw [coreOf_eq hP.1, hf.2.1]
  have hmove_sing : ∀ (a b : BipQBFV Φ k) (ha : μ.val a = a)
      (hadj : (bipQBFGraph Φ k).Adj a b) (hnm : μ.val a ≠ b),
      ∀ x y : BipQBFV Φ k,
        (blockingMove μ ((bipQBFGraph Φ k).ne_of_adj hadj) hnm).val x = x →
        (blockingMove μ ((bipQBFGraph Φ k).ne_of_adj hadj) hnm).val y = y →
        bipQBFColor Φ k x = bipQBFColor Φ k y → x = y := by
    intro a b ha hadj hnm x y hx hy hxy
    have hcab : bipQBFColor Φ k a ≠ bipQBFColor Φ k b := bipQBFGraph_bipartite Φ k a b hadj
    have hmb_col : μ.val b ≠ b → bipQBFColor Φ k (μ.val b) = bipQBFColor Φ k a := by
      intro hmb
      have hmb_adj : (bipQBFGraph Φ k).Adj b (μ.val b) := (hacc b).resolve_left hmb
      have hc1 : bipQBFColor Φ k b ≠ bipQBFColor Φ k (μ.val b) :=
        bipQBFGraph_bipartite Φ k b (μ.val b) hmb_adj
      cases h1 : bipQBFColor Φ k a <;> cases h2 : bipQBFColor Φ k b <;>
        cases h3 : bipQBFColor Φ k (μ.val b) <;> simp_all
    have hsing_cls : ∀ z : BipQBFV Φ k,
        (blockingMove μ ((bipQBFGraph Φ k).ne_of_adj hadj) hnm).val z = z →
        (z = μ.val b ∧ μ.val b ≠ b) ∨ (z ≠ a ∧ z ≠ b ∧ μ.val z = z) := by
      intro z hz
      change blockingMoveFun μ a b z = z at hz
      unfold blockingMoveFun at hz
      have hab : a ≠ b := (bipQBFGraph Φ k).ne_of_adj hadj
      by_cases hza : z = a
      · subst hza; simp only [if_true] at hz; exact absurd hz.symm hab
      by_cases hzb : z = b
      · subst hzb; simp only [if_neg hza, if_true] at hz; exact absurd hz hab
      by_cases hzp : z = μ.val a ∨ z = μ.val b
      · rcases hzp with h1 | h2
        · rw [ha] at h1; exact absurd h1 hza
        · left; exact ⟨h2, fun hb' => hzb (h2.trans hb')⟩
      · right; rw [if_neg hza, if_neg hzb, if_neg hzp] at hz; exact ⟨hza, hzb, hz⟩
    rcases hsing_cls x hx with ⟨rfl, hmb⟩ | ⟨hxa, _, hxs⟩ <;>
      rcases hsing_cls y hy with ⟨rfl, hmb'⟩ | ⟨hya, _, hys⟩
    · rfl
    · exfalso; exact hya (hP.2 y a hys ha (by rw [← hxy, hmb_col hmb]))
    · exfalso; exact hxa (hP.2 x a hxs ha (by rw [hxy, hmb_col hmb']))
    · exact hP.2 x y hxs hys hxy
  rcases hsingle_pair with hu | hv
  · exact hmove_sing u v hu hb.1 hb.2.1
  · have hsymm : blockingMove μ ((bipQBFGraph Φ k).ne_of_adj hb.1) hb.2.1 =
        blockingMove μ ((bipQBFGraph Φ k).ne_of_adj hb.1.symm)
          (fun h => hb.2.1 (by rw [← h, μ.2])) := by
      ext z; change blockingMoveFun μ u v z = blockingMoveFun μ v u z
      unfold blockingMoveFun
      have huv := (bipQBFGraph Φ k).ne_of_adj hb.1
      by_cases h1 : z = u; · subst h1; simp [huv]
      by_cases h2 : z = v; · subst h2; simp [huv.symm]
      simp [h1, h2, or_comm]
    intro x y hx hy hxy
    rw [hsymm] at hx hy
    exact hmove_sing v u hv hb.1.symm (fun h => hb.2.1 (by rw [← h, μ.2])) x y hx hy hxy

private theorem padsMatched_tail (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipQBFV Φ k)} (hp : PadsMatched μ)
    (x y : BipQBFV Φ k) (hx : μ.val x = x) (hy : y ∈ liftList (qBipCore Φ) k x)
    (hlt : (liftList (qBipCore Φ) k x).length + 1 <
      bipListRank (liftList (qBipCore Φ) k) x y + k) :
    μ.val y ≠ y ∧ bipListRank (liftList (qBipCore Φ) k) y (μ.val y) ≤ k := by
  have hx_core : ∃ c : QCore Φ, x = Sum.inl c := by
    rcases x with c | ⟨c, j, b, fl⟩
    · exact ⟨c, rfl⟩
    · exfalso; cases fl
      · have h := hp c j b; rw [hx] at h; cases h
      · have h := hp.apply_padB c j b; rw [hx] at h; cases h
  rcases hx_core with ⟨c, rfl⟩
  have hpad : ∃ (j : Fin (k - 1)) (b : Bool), y = Sum.inr (c, j, b, false) := by
    have hidx : (liftList (qBipCore Φ) k (Sum.inl c)).length <
        idxOfDec y (liftList (qBipCore Φ) k (Sum.inl c)) + k := by
      unfold bipListRank at hlt; rw [if_pos hy] at hlt; omega
    simp only [liftList] at hy hidx
    split_ifs at hy hidx with hL
    · rcases List.mem_append.mp hy with h1 | h2
      · exfalso
        rw [idxOfDec_append_of_mem h1, List.length_append, padAList_length k c false le_rfl] at hidx
        have := idxOfDec_lt_length_of_mem h1; omega
      · rcases (mem_padAList k c false (k - 1) y).1 h2 with ⟨j, _, rfl⟩
        exact ⟨j, false, rfl⟩
    · rcases List.mem_append.mp hy with h1 | h2
      · exfalso
        rw [idxOfDec_append_of_mem h1, List.length_append, padAList_length k c true le_rfl] at hidx
        have := idxOfDec_lt_length_of_mem h1; omega
      · rcases (mem_padAList k c true (k - 1) y).1 h2 with ⟨j, _, rfl⟩
        exact ⟨j, true, rfl⟩
  rcases hpad with ⟨j, b, rfl⟩
  have hmy : μ.val (Sum.inr (c, j, b, false)) = Sum.inr (c, j, b, true) := hp c j b
  refine ⟨by rw [hmy]; simp, ?_⟩
  rw [hmy]
  have hr1 : (liftProfile (qBipCore Φ) k).rank (Sum.inr (c, j, b, false)) (Sum.inr (c, j, b, true)) = 1 :=
    rank_padA_padB (qBipCore Φ) k c j b
  change (liftProfile (qBipCore Φ) k).rank _ _ ≤ k
  omega

/-- Acceptability of `bipQBFStart Φ k` on the complete bipartite graph `bipQBFCompGraph Φ k`. -/
theorem bipQBFStart_isAcceptable_comp (Φ : QBF) (k : ℕ) :
    IsAcceptable (bipQBFCompGraph Φ k) (bipQBFStart Φ k) := by
  intro x
  rcases bipQBFStart_isAcceptable Φ k x with hs | hadj
  · exact Or.inl hs
  · exact Or.inr (bipQBFGraph_bipartite Φ k x _ hadj)

/-- Acceptability of `bipQBFTarget Φ k` on the complete bipartite graph `bipQBFCompGraph Φ k`. -/
theorem bipQBFTarget_isAcceptable_comp (Φ : QBF) (k : ℕ) :
    IsAcceptable (bipQBFCompGraph Φ k) (bipQBFTarget Φ k) := by
  intro x
  rcases bipQBFTarget_isAcceptable Φ k x with hs | hadj
  · exact Or.inl hs
  · exact Or.inr (bipQBFGraph_bipartite Φ k x _ hadj)

/-- `k`-stability of `bipQBFTarget Φ k` in the complete bipartite profile
for each formula `Φ` and every `k ≥ 2`. -/
theorem bipQBFTarget_isKStable_comp (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (bipQBFCompGraph Φ k) (bipQBFCompProfile Φ k).rank k (bipQBFTarget Φ k) := by
  have hsing : ∀ x : BipQBFV Φ k, (bipQBFTarget Φ k).val x = x →
      x = Sum.inl (.top .finA) ∨ x = Sum.inl (.top .finB) := by
    intro x hx
    rcases x with c | ⟨c, j, b, fl⟩
    · have hc : targetCore Φ c = c := Sum.inl.inj hx
      cases c with
      | wire w s => cases s <;> simp [targetCore] at hc
      | bit b v => exact absurd hc (bitS0_ne_self Φ b v)
      | slot lk s => exact absurd hc (slotS0_ne_self Φ lk s)
      | top t => cases t <;> simp [targetCore] at hc <;> [left; right] <;> rfl
    · exfalso; cases fl <;> simp [bipQBFTarget, mkCoreMatching] at hx
  have hnab : (Sum.inl (.top .finB) : BipQBFV Φ k) ∉
      liftList (qBipCore Φ) k (Sum.inl (.top .finA)) := by
    simp [liftList, qBipCore, qH, qL, mem_padAList]
  have hcab : bipQBFColor Φ k (Sum.inl (.top .finA)) ≠ bipQBFColor Φ k (Sum.inl (.top .finB)) := by
    simp [bipQBFColor, liftSide, qBipCore, qSide, topSide]
  exact isKStable_bipComplete_of_last
    (liftList_nodup (qBipCore Φ) k)
    (fun _ _ h => liftList_side_ne (qBipCore Φ) k h)
    (fun u v h => (liftList_symm (qBipCore Φ) k u v).1 h)
    (allBipQBFV_nodup Φ k) (mem_allBipQBFV Φ k) hk
    (bipQBFTarget_isKStable Φ hk)
    (padsMatched_tail Φ hk (mkCoreMatching_padsMatched _ _))
    hcab hnab hsing

/-- Target reachability in the complete bipartite profile equals incomplete reachability. -/
theorem kReachable_bipQBFComp_target_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (bipQBFCompGraph Φ k) (bipQBFCompProfile Φ k).rank k
      (bipQBFStart Φ k) (bipQBFTarget Φ k) ↔
    KReachable (bipQBFGraph Φ k) (bipQBFProfile Φ k).rank k
      (bipQBFStart Φ k) (bipQBFTarget Φ k) := by
  exact kReachable_bipComplete_iff_of_inv
    (P := fun μ => IsAcceptable (bipQBFGraph Φ k) μ ∧ bipInv Φ k μ)
    (liftList_nodup (qBipCore Φ) k)
    (fun _ _ h => liftList_side_ne (qBipCore Φ) k h)
    (fun u v h => (liftList_symm (qBipCore Φ) k u v).1 h)
    (allBipQBFV_nodup Φ k) (mem_allBipQBFV Φ k)
    ⟨bipQBFStart_isAcceptable Φ k, bipInv_start Φ k⟩
    (bipQBFStart_isAcceptable Φ k) (bipQBFTarget_isAcceptable Φ k)
    (fun _ hP => hP.2.2)
    (fun _ hP => padsMatched_tail Φ hk hP.2.1)
    (fun μ hP u v hb => by
      rcases (isKBlockingPair_iff_coreCanFire (qBipCore Φ) hk hP.1 hP.2.1 u v).1 hb with
        ⟨_, _, rfl, rfl, hf | hf⟩
      · left; rw [coreOf_eq hP.2.1, hf.2.1]
      · right; rw [coreOf_eq hP.2.1, hf.2.1])
    (fun _ _ hP hst => ⟨hst.isAcceptable_right, bipInv_step Φ hk hP.2 hst⟩)

/-- Target reachability on the complete bipartite graph equals `Φ.eval = true` for `k ≥ 2`. -/
theorem reach_target_bipComp_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (bipQBFCompGraph Φ k) (bipQBFCompProfile Φ k).rank k
      (bipQBFStart Φ k) (bipQBFTarget Φ k) ↔ Φ.eval = true :=
  (kReachable_bipQBFComp_target_iff Φ hk).trans (reach_target_bip_iff Φ hk)

/-- Specialization of `reach_target_bipComp_iff` to `k = 2`. -/
theorem reach_target_bipComp_2_iff (Φ : QBF) :
    KReachable (bipQBFCompGraph Φ 2) (bipQBFCompProfile Φ 2).rank 2
      (bipQBFStart Φ 2) (bipQBFTarget Φ 2) ↔ Φ.eval = true :=
  reach_target_bipComp_iff Φ (le_refl 2)

/-- Left side (`color = true`) of the complete bipartite graph `bipQBFCompGraph Φ k`. -/
abbrev BipQBFLeft (Φ : QBF) (k : ℕ) := {x : BipQBFV Φ k // bipQBFColor Φ k x = true}

/-- Right side (`color = false`) of the complete bipartite graph `bipQBFCompGraph Φ k`. -/
abbrev BipQBFRight (Φ : QBF) (k : ℕ) := {x : BipQBFV Φ k // bipQBFColor Φ k x = false}

instance (Φ : QBF) (k : ℕ) : DecidableEq (BipQBFLeft Φ k) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance (Φ : QBF) (k : ℕ) : DecidableEq (BipQBFRight Φ k) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

private def flipBitV : BitV → BitV
  | .goB => .goA | .goA => .goB | .retB => .retA | .retA => .retB
  | .bsw => .a0  | .a0  => .bsw | .b0   => .a1   | .a1   => .b0
  | .b1  => .e0  | .e0  => .b1  | .bm0  => .e1   | .e1   => .bm0
  | .bm1 => .am  | .am  => .bm1 | .bo0  => .ao0  | .ao0  => .bo0
  | .bo1 => .ao1 | .ao1 => .bo1

private def flipTopV : TopV → TopV
  | .goB => .goA | .goA => .goB | .midB => .midA | .midA => .midB
  | .finB => .finA | .finA => .finB

private def flipColorV (Φ : QBF) (k : ℕ) : BipQBFV Φ k → BipQBFV Φ k
  | .inl (.wire w s) => .inl (.wire w (!s))
  | .inl (.bit b x) => .inl (.bit b (flipBitV x))
  | .inl (.slot l s) => .inl (.slot l (!s))
  | .inl (.top t) => .inl (.top (flipTopV t))
  | .inr (c, j, b, fl) => .inr (c, j, b, !fl)

private theorem flipColorV_involutive (Φ : QBF) (k : ℕ) :
    Function.Involutive (flipColorV Φ k) := by
  intro x
  rcases x with c | ⟨c, j, b, fl⟩
  · cases c with
    | wire w s => cases s <;> rfl
    | bit b v => cases v <;> rfl
    | slot l s => cases s <;> rfl
    | top t => cases t <;> rfl
  · cases fl <;> rfl

private theorem flipColorV_color (Φ : QBF) (k : ℕ) (x : BipQBFV Φ k) :
    bipQBFColor Φ k (flipColorV Φ k x) = !(bipQBFColor Φ k x) := by
  rcases x with c | ⟨c, j, b, fl⟩
  · cases c with
    | wire w s => cases s <;> rfl
    | bit b v => cases v <;> rfl
    | slot l s => cases s <;> rfl
    | top t => cases t <;> rfl
  · cases fl <;> simp [flipColorV, bipQBFColor, liftSide]

/-- Explicit bijection between the two sides `BipQBFLeft Φ k` and `BipQBFRight Φ k`. -/
def bipQBFLeftEquivRight (Φ : QBF) (k : ℕ) : BipQBFLeft Φ k ≃ BipQBFRight Φ k where
  toFun x := ⟨flipColorV Φ k x.1, by rw [flipColorV_color, x.2]; rfl⟩
  invFun y := ⟨flipColorV Φ k y.1, by rw [flipColorV_color, y.2]; rfl⟩
  left_inv x := Subtype.ext (flipColorV_involutive Φ k x.1)
  right_inv y := Subtype.ext (flipColorV_involutive Φ k y.1)

/-- The two sides of `bipQBFCompGraph Φ k` have the exact same cardinality (balanced). -/
theorem card_bipQBFLeft_eq_right (Φ : QBF) (k : ℕ) :
    Fintype.card (BipQBFLeft Φ k) = Fintype.card (BipQBFRight Φ k) :=
  Fintype.card_congr (bipQBFLeftEquivRight Φ k)

/-- Explicit graph isomorphism between `completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k)`
and `bipQBFCompGraph Φ k`. -/
def bipQBFCompIso (Φ : QBF) (k : ℕ) :
    completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k) ≃g bipQBFCompGraph Φ k where
  toFun
    | .inl x => x.1
    | .inr y => y.1
  invFun x :=
    if h : bipQBFColor Φ k x = true then .inl ⟨x, h⟩
    else .inr ⟨x, Bool.eq_false_iff.mpr h⟩
  left_inv u := by cases u with | inl x => simp [x.2] | inr y => simp [y.2]
  right_inv x := by by_cases h : bipQBFColor Φ k x = true <;> simp [h]
  map_rel_iff' {u v} := by
    cases u with
    | inl x => cases v with
      | inl x' => simp [completeBipSumGraph, bipQBFCompGraph, completeBipGraph, x.2, x'.2]
      | inr y => simp [completeBipSumGraph, bipQBFCompGraph, completeBipGraph, x.2, y.2]
    | inr y => cases v with
      | inl x => simp [completeBipSumGraph, bipQBFCompGraph, completeBipGraph, y.2, x.2]
      | inr y' => simp [completeBipSumGraph, bipQBFCompGraph, completeBipGraph, y.2, y'.2]

/-- Cardinality bound on each side: at most `(4 * k - 3) * (21 * Φ.size)`. -/
theorem card_bipQBFLeft_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (BipQBFLeft Φ k) ≤ (4 * k - 3) * (21 * Φ.size) := by
  have hsum : Fintype.card (BipQBFLeft Φ k) + Fintype.card (BipQBFRight Φ k) =
      Fintype.card (BipQBFV Φ k) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (bipQBFCompIso Φ k).toEquiv
  have heq := card_bipQBFLeft_eq_right Φ k
  have htot := card_BipQBFV_le Φ hk
  have hmul : (4 * k - 3) * (42 * Φ.size) = 2 * ((4 * k - 3) * (21 * Φ.size)) := by ring
  omega

/-- Strict complete bipartite profile on `BipQBFLeft Φ k ⊕ BipQBFRight Φ k`. -/
def bipQBFCompSumProfile (Φ : QBF) (k : ℕ) :
    GraphProfile (completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k)) :=
  conjGraphProfile (bipQBFCompIso Φ k) (bipQBFCompProfile Φ k)

/-- Start matching on `BipQBFLeft Φ k ⊕ BipQBFRight Φ k`. -/
def bipQBFStartSum (Φ : QBF) (k : ℕ) : Matching (BipQBFLeft Φ k ⊕ BipQBFRight Φ k) :=
  conjMatching (bipQBFCompIso Φ k).toEquiv (bipQBFStart Φ k)

/-- Target matching on `BipQBFLeft Φ k ⊕ BipQBFRight Φ k`. -/
def bipQBFTargetSum (Φ : QBF) (k : ℕ) : Matching (BipQBFLeft Φ k ⊕ BipQBFRight Φ k) :=
  conjMatching (bipQBFCompIso Φ k).toEquiv (bipQBFTarget Φ k)

/-- Acceptability of `bipQBFStartSum Φ k` on `completeBipSumGraph`. -/
theorem bipQBFStartSum_isAcceptable (Φ : QBF) (k : ℕ) :
    IsAcceptable (completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k)) (bipQBFStartSum Φ k) :=
  (isAcceptable_conj_iff (bipQBFCompIso Φ k) (bipQBFStart Φ k)).2 (bipQBFStart_isAcceptable_comp Φ k)

/-- Acceptability of `bipQBFTargetSum Φ k` on `completeBipSumGraph`. -/
theorem bipQBFTargetSum_isAcceptable (Φ : QBF) (k : ℕ) :
    IsAcceptable (completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k)) (bipQBFTargetSum Φ k) :=
  (isAcceptable_conj_iff (bipQBFCompIso Φ k) (bipQBFTarget Φ k)).2 (bipQBFTarget_isAcceptable_comp Φ k)

/-- `k`-stability of `bipQBFTargetSum Φ k` on `completeBipSumGraph` for each formula `Φ` and every `k ≥ 2`. -/
theorem bipQBFTargetSum_isKStable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k))
      (bipQBFCompSumProfile Φ k).rank k (bipQBFTargetSum Φ k) :=
  (isKStable_conj_iff (bipQBFCompIso Φ k) (bipQBFCompProfile Φ k) k (bipQBFTarget Φ k)).2
    (bipQBFTarget_isKStable_comp Φ hk)

/-- Target reachability on `completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k)` equals
`Φ.eval = true` for every `k ≥ 2`. -/
theorem reach_target_bipCompSum_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k))
      (bipQBFCompSumProfile Φ k).rank k (bipQBFStartSum Φ k) (bipQBFTargetSum Φ k) ↔
    Φ.eval = true :=
  (kReachable_conj_iff (bipQBFCompIso Φ k) (bipQBFCompProfile Φ k) k
    (bipQBFStart Φ k) (bipQBFTarget Φ k)).trans (reach_target_bipComp_iff Φ hk)

/-- Specialization of `reach_target_bipCompSum_iff` to `k = 2`. -/
theorem reach_target_bipCompSum_2_iff (Φ : QBF) :
    KReachable (completeBipSumGraph (BipQBFLeft Φ 2) (BipQBFRight Φ 2))
      (bipQBFCompSumProfile Φ 2).rank 2 (bipQBFStartSum Φ 2) (bipQBFTargetSum Φ 2) ↔
    Φ.eval = true :=
  reach_target_bipCompSum_iff Φ (le_refl 2)

/-- Existential summary on two finite types `A` and `B` of equal size (`|A| = |B| ≤ (4k - 3) * 21 * Φ.size`)
for every `k ≥ 2`: complete bipartite graph `completeBipSumGraph A B`, strict complete profile `p`,
acceptable start `μ₀`, acceptable and `k`-stable target `μ` (for each formula `Φ`), and `KReachable ↔ Φ.eval = true`. -/
theorem exists_completeBip_balanced_reach_target_kStable_iff_qbf (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
      (p : GraphProfile (completeBipSumGraph A B)) (μ₀ μ : Matching (A ⊕ B)),
      Fintype.card A = Fintype.card B ∧
      Fintype.card A ≤ (4 * k - 3) * (21 * Φ.size) ∧
      IsAcceptable (completeBipSumGraph A B) μ₀ ∧
      IsAcceptable (completeBipSumGraph A B) μ ∧
      IsKStable (completeBipSumGraph A B) p.rank k μ ∧
      (KReachable (completeBipSumGraph A B) p.rank k μ₀ μ ↔ Φ.eval = true) :=
  ⟨BipQBFLeft Φ k, BipQBFRight Φ k, inferInstance, inferInstance, inferInstance, inferInstance,
    bipQBFCompSumProfile Φ k, bipQBFStartSum Φ k, bipQBFTargetSum Φ k,
    card_bipQBFLeft_eq_right Φ k, card_bipQBFLeft_le Φ hk,
    bipQBFStartSum_isAcceptable Φ k, bipQBFTargetSum_isAcceptable Φ k,
    bipQBFTargetSum_isKStable Φ hk, reach_target_bipCompSum_iff Φ hk⟩

/-- Specialization of `exists_completeBip_balanced_reach_target_kStable_iff_qbf` to `k = 2`. -/
theorem exists_completeBip_balanced_reach_target_2Stable_iff_qbf (Φ : QBF) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
      (p : GraphProfile (completeBipSumGraph A B)) (μ₀ μ : Matching (A ⊕ B)),
      Fintype.card A = Fintype.card B ∧
      Fintype.card A ≤ 105 * Φ.size ∧
      IsAcceptable (completeBipSumGraph A B) μ₀ ∧
      IsAcceptable (completeBipSumGraph A B) μ ∧
      IsKStable (completeBipSumGraph A B) p.rank 2 μ ∧
      (KReachable (completeBipSumGraph A B) p.rank 2 μ₀ μ ↔ Φ.eval = true) := by
  obtain ⟨A, B, hFA, hFB, hDA, hDB, p, μ₀, μ, heq, hle, hacc0, hacc1, hstab, hiff⟩ :=
    exists_completeBip_balanced_reach_target_kStable_iff_qbf Φ (le_refl 2)
  exact ⟨A, B, hFA, hFB, hDA, hDB, p, μ₀, μ, heq, by omega, hacc0, hacc1, hstab, hiff⟩

end Roommates.Convergence.ReachTargetBipComplete
