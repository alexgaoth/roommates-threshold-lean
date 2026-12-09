import Convergence.WeakProfileDeg3kNP
import Convergence.WeakProfilePi2

/-
# Degree-3k Quantified 3-CNF (`ForallExists`) Reduction for Weak k-Convergence (fixed k >= 2)

For every quantified 3-CNF formula `φ : QFormula` (universal variables `x : Fin φ.numX`,
existential variables `y : Fin φ.numY`) and each fixed `k ≥ 2` (with `hk : 2 ≤ k` and
`hk1 : 1 ≤ k := Nat.le_of_succ_le hk`), this file constructs ONE incomplete-list graph
`deg3kPi2Graph φ hk1` and ONE strict preference profile `deg3kPi2Profile φ hk1` of maximum
degree at most `3 * k` (`≤ 6` at `k = 2`) such that weak `k`-convergence from EACH acceptable
initial matching holds if and only if for each assignment of `x` some assignment of `y`
satisfies every clause of `φ` (`φ.ForallExists`):

* `weakConverges_deg3kPi2_iff`: `WeakConverges ↔ φ.ForallExists` (for every `k ≥ 2`),
* `weakConverges_deg3kPi2_k2_iff`: specialization to `k = 2` (`Δ ≤ 6`),
* `deg3kPi2Graph_degree_le` and `deg3kPi2Graph_k2_degree_le`: every vertex has degree at most
  `3 * k` (`≤ 6` at `k = 2`),
* `card_Deg3kPi2V_eq`: exact vertex count
  `(4 * k - 1) * (121 * (2 * φ.numX + φ.clauses.length + 1) + 4 + 3 * φ.numX) + (4 * k - 2)`
  (linear in `φ.numX + φ.clauses.length` for each fixed `k`),
* `exists_isKStable_deg3kPi2_iff`: `(∃ μ, IsKStable) ↔ φ.Satisfiable`,
* `weakConverges_deg3kPi2_packed` and `exists_deg3k_profile_weakConverges_iff_forallExists`:
  combined statements bundling degree bound, exact vertex count, and `WeakConverges` equivalence.

## Construction and Relation to Public Modules

1. **Formula normalization (`qToDR`)**: introduce `φ.numX` existential copies `z_v`, keep the
   `φ.numY` existential variables `y_w`, add one dummy variable `d`, prepend two clauses
   `(d ∨ z_v ∨ z_v)` and `(d ∨ ¬z_v ∨ ¬z_v)` per universal variable `v`, lift every original
   clause of `φ`, and append `(d ∨ d ∨ d)`.
2. **Bounded-degree graph (`deg3kPi2Graph`)**: extend the degree-`3 * k` construction of
   `Convergence.WeakProfileDeg3kNP` (which gave `WeakConverges ↔ φ.Satisfiable` and the DP pair
   statement at maximum degree `3 * k`) applied to `qToDR φ` by adding one universal pin gadget
   `(p_v, t_v, f_v)` with private `K_{2k-1, 2k-1}` pad pools per universal variable `v`, and
   redirecting slot 0 of clause `2 * v` (resp. `2 * v + 1`) from `q1` to `t_v` (resp. `f_v`).
   This lowers the maximum degree for `WeakConverges ↔ φ.ForallExists` from `4 * k + 3` in
   `Convergence.WeakProfileDegPi2` down to `3 * k`.

## Scope, External Complexity Facts, and Open Questions (outside Lean)

* **`Π₂ᵖ`-hardness (outside Lean)**: deciding whether for each `x` some `y` satisfies a 3-CNF
  formula (`φ.ForallExists`) is `Π₂ᵖ`-complete (Stockmeyer 1976; Wrathall 1976). For each fixed
  `k ≥ 2` (or unary `k`), the explicit lists of `deg3kPi2Profile φ hk1` are computable in
  polynomial time, yielding `Π₂ᵖ`-hardness of deciding `WeakConverges` on incomplete-list
  strict-preference profiles of maximum degree at most `3 * k`.
* **Upper bound**: only membership in `PSPACE` is known for deciding `WeakConverges`; no upper
  bound better than `PSPACE` is proved here, so `WeakConverges` is not shown to be in `Π₂ᵖ`.
* **Case `k = 1`**: on general incomplete-list graphs at `k = 1`, `WeakConverges` is equivalent
  to existence of a stable matching (Diamantoudi, Miyagawa, and Xue 2004) and is decidable in
  polynomial time (Irving 1985; Gusfield and Irving 1989 §4.5.2); this reduction requires `k ≥ 2`.
* **What this file does not give**: incomplete strict preference lists only (not complete graphs
  `⊤`); no complexity upper bound better than `PSPACE`; does not prove `WeakConvergesFromEmpty`
  equivalences; and leaves open `Π₂ᵖ`-hardness (as well as NP- and DP-hardness) at maximum degree
  `2 * k .. 3 * k - 1` (`4 .. 5` at `k = 2`), as well as the exact complexity class between
  `Π₂ᵖ` and `PSPACE`.
-/

namespace Roommates.Convergence.WeakProfileDeg3kPi2

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.WeakProfileDegNP
open Roommates.Convergence.WeakProfileDegCoNP
open Roommates.Convergence.WeakProfileEachDeg
open Roommates.Convergence.WeakProfileDeg3kNP
open Roommates.Convergence.WeakProfilePi2

/- ==========================================================================
   Section 1: Formula normalization, vertex types, preferences, graph, and degree bound
   ========================================================================== -/

/- ## Subsection 1.1: Quantified Formula Normalization `qToDR` -/

private def dummyVar (φ : QFormula) : Fin (φ.numX + φ.numY + 1) :=
  ⟨φ.numX + φ.numY, by omega⟩

private def liftQVar (φ : QFormula) : Fin φ.numX ⊕ Fin φ.numY → Fin (φ.numX + φ.numY + 1)
  | Sum.inl v => ⟨v.val, by omega⟩
  | Sum.inr w => ⟨φ.numX + w.val, by omega⟩

private def liftQClause (φ : QFormula) (cl : Fin 3 → (Fin φ.numX ⊕ Fin φ.numY) × Bool) :
    Fin 3 → Fin (φ.numX + φ.numY + 1) × Bool :=
  fun j => (liftQVar φ (cl j).1, (cl j).2)

private def pinPosClause (φ : QFormula) (v : Fin φ.numX) :
    Fin 3 → Fin (φ.numX + φ.numY + 1) × Bool
  | ⟨0, _⟩ => (dummyVar φ, true)
  | _ => (⟨v.val, by omega⟩, true)

private def pinNegClause (φ : QFormula) (v : Fin φ.numX) :
    Fin 3 → Fin (φ.numX + φ.numY + 1) × Bool
  | ⟨0, _⟩ => (dummyVar φ, true)
  | _ => (⟨v.val, by omega⟩, false)

private def dummyClause (φ : QFormula) : Fin 3 → Fin (φ.numX + φ.numY + 1) × Bool :=
  fun _ => (dummyVar φ, true)

private def pinClauses (φ : QFormula) : List (Fin 3 → Fin (φ.numX + φ.numY + 1) × Bool) :=
  List.ofFn fun (i : Fin (2 * φ.numX)) =>
    if i.val % 2 = 0 then pinPosClause φ ⟨i.val / 2, by omega⟩
    else pinNegClause φ ⟨i.val / 2, by omega⟩

def qToDR (φ : QFormula) : DRFormula where
  numVars := φ.numX + φ.numY + 1
  clauses := pinClauses φ ++ φ.clauses.map (liftQClause φ) ++ [dummyClause φ]

private theorem pinClauses_length (φ : QFormula) : (pinClauses φ).length = 2 * φ.numX := by
  simp [pinClauses]

private theorem qToDR_clauses_length (φ : QFormula) :
    (qToDR φ).clauses.length = 2 * φ.numX + φ.clauses.length + 1 := by
  simp [qToDR, pinClauses_length]; omega

private theorem qToDR_clauses_pos (φ : QFormula) : 0 < (qToDR φ).clauses.length := by
  rw [qToDR_clauses_length]; omega

private def isPinOcc (φ : QFormula) (y : DROcc (qToDR φ)) : Prop :=
  y.1.val < 2 * φ.numX ∧ y.2 = 0

private instance instDecidableIsPinOcc (φ : QFormula) (y : DROcc (qToDR φ)) :
    Decidable (isPinOcc φ y) :=
  inferInstanceAs (Decidable (y.1.val < 2 * φ.numX ∧ y.2 = 0))

private def pinPosCl (φ : QFormula) (v : Fin φ.numX) : Fin (qToDR φ).clauses.length :=
  ⟨2 * v.val, by rw [qToDR_clauses_length]; omega⟩

private def pinNegCl (φ : QFormula) (v : Fin φ.numX) : Fin (qToDR φ).clauses.length :=
  ⟨2 * v.val + 1, by rw [qToDR_clauses_length]; omega⟩

private def origCl (φ : QFormula) (c : Fin φ.clauses.length) : Fin (qToDR φ).clauses.length :=
  ⟨2 * φ.numX + c.val, by rw [qToDR_clauses_length]; omega⟩

/- ## Subsection 1.2: Vertex Types and Exact Cardinality -/

inductive PinNode where
  | p | t | f
  deriving DecidableEq, Repr

instance instFintypePinNode : Fintype PinNode :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | ⟨0, _⟩ => .p | ⟨1, _⟩ => .t | ⟨2, _⟩ => .f
      invFun := fun | .p => 0 | .t => 1 | .f => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun nd => by cases nd <;> rfl }

abbrev PinV (φ : QFormula) : Type := Fin φ.numX × PinNode
abbrev NonPad3kPi2 (φ : QFormula) : Type := NonPad3k (qToDR φ) ⊕ PinV φ
abbrev PadOwner3kPi2 (φ : QFormula) : Type := Option (NonPad3kPi2 φ)
abbrev Deg3kPi2V (φ : QFormula) (k : ℕ) : Type :=
  NonPad3kPi2 φ ⊕ (PadOwner3kPi2 φ × LocalPad k)

private abbrev mkBase {φ : QFormula} {k : ℕ} (u : NonPad3k (qToDR φ)) : Deg3kPi2V φ k :=
  Sum.inl (Sum.inl u)
private abbrev mkPin {φ : QFormula} {k : ℕ} (v : Fin φ.numX) (nd : PinNode) : Deg3kPi2V φ k :=
  Sum.inl (Sum.inr (v, nd))
private abbrev mkPadP {φ : QFormula} {k : ℕ} (o : PadOwner3kPi2 φ) (p : LocalPad k) : Deg3kPi2V φ k :=
  Sum.inr (o, p)

private def embedBase {φ : QFormula} {k : ℕ} : Deg3kV (qToDR φ) k → Deg3kPi2V φ k
  | Sum.inl u => mkBase u
  | Sum.inr (none, p) => mkPadP none p
  | Sum.inr (some u, p) => mkPadP (some (Sum.inl u)) p

private theorem embedBase_injective {φ : QFormula} {k : ℕ} :
    Function.Injective (@embedBase φ k) := by
  intro a b h
  rcases a with u | ⟨o, p⟩ <;> rcases b with u' | ⟨o', p'⟩
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
  · cases o' <;> cases h
  · cases o <;> cases h
  · rcases o with _ | u <;> rcases o' with _ | u' <;> simp [embedBase] at h
    · exact congrArg (fun p => Sum.inr (none, p)) h
    · rcases h with ⟨rfl, rfl⟩; rfl

theorem card_Deg3kPi2V_eq (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Deg3kPi2V φ k) =
      (4 * k - 1) * (121 * (2 * φ.numX + φ.clauses.length + 1) + 4 + 3 * φ.numX) +
      (4 * k - 2) := by
  have hm := qToDR_clauses_pos φ
  simp only [Deg3kPi2V, PadOwner3kPi2, NonPad3kPi2, PinV, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_option, Fintype.card_fin, Fintype.card_bool, card_NonPad3k_eq (qToDR φ) hm,
    qToDR_clauses_length]
  have hpin : Fintype.card PinNode = 3 := by
    change Fintype.card PinNode = Fintype.card (Fin 3)
    exact Fintype.card_congr (Equiv.symm
      { toFun := fun | ⟨0, _⟩ => .p | ⟨1, _⟩ => .t | ⟨2, _⟩ => .f
        invFun := fun | .p => 0 | .t => 1 | .f => 2
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun nd => by cases nd <;> rfl })
  rw [hpin]
  have h1 : 4 * k - 2 = (2 * k - 1) * 2 := by omega
  have h2 : 4 * k - 1 = 1 + (2 * k - 1) * 2 := by omega
  rw [h1, h2]; ring

/- ## Subsection 1.3: Preference Lists, Graph, Profile, and Degree Bound (`≤ 3 * k`) -/

private theorem deg3kPref_not_mem_self_pub (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (v : Deg3kV ψ k) : v ∉ deg3kPref ψ hm k hk v :=
  (deg3kGraph ψ hm hk).loopless v

private theorem deg3kPref_symm_pub (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {u v : Deg3kV ψ k}
    (h : v ∈ deg3kPref ψ hm k hk u) : u ∈ deg3kPref ψ hm k hk v :=
  (deg3kGraph ψ hm hk).symm h

private theorem deg3kPref_nodup_pub (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (v : Deg3kV ψ k) : (deg3kPref ψ hm k hk v).Nodup := by
  have hself := (deg3kProfile ψ hm hk).rank_self v
  have hlen : (deg3kProfile ψ hm hk).rank v v = (deg3kPref ψ hm k hk v).length + 1 := by
    simp [deg3kProfile, listProfile, GraphProfile.ofSurj, listRank_self]
  have hdeg : (deg3kGraph ψ hm hk).degree v = (deg3kPref ψ hm k hk v).toFinset.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp [SimpleGraph.mem_neighborFinset, deg3kGraph, listGraph]
  have hcard : (deg3kPref ψ hm k hk v).dedup.length = (deg3kPref ψ hm k hk v).length := by
    rw [← List.card_toFinset]; omega
  rw [← (List.dedup_sublist (deg3kPref ψ hm k hk v)).eq_of_length hcard]
  exact List.nodup_dedup _

private def privP {φ : QFormula} {k : ℕ} (o : PadOwner3kPi2 φ) (ls : List (LocalPad k)) :
    List (Deg3kPi2V φ k) :=
  ls.map (mkPadP o)

private def pinPadBlocks (k : ℕ) : PinNode → List (LocalPad k)
  | .p => q1Idx k
  | .t => q1Idx k ++ q2Idx k
  | .f => q1Idx k ++ q2Idx k

def deg3kPi2Pref (φ : QFormula) (k : ℕ) (hk : 1 ≤ k) :
    Deg3kPi2V φ k → List (Deg3kPi2V φ k)
  | Sum.inl (Sum.inl (.q1 y)) =>
      if isPinOcc φ y then
        [mkBase (.p1 y)] ++ privP (some (Sum.inl (.q1 y))) (q1Idx k) ++
        privP (some (Sum.inl (.q1 y))) (q2Idx k)
      else
        (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 (.q1 y))).map embedBase
  | Sum.inl (Sum.inl (.s0 (Sum.inl c))) =>
      if h : c.val < 2 * φ.numX then
        [mkPin ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then .t else .f),
         mkBase (.mA (Sum.inl c))] ++
        privP (some (Sum.inl (.s0 (Sum.inl c)))) (q1Idx k) ++
        [mkBase (.gA (Sum.inl c))] ++
        privP (some (Sum.inl (.s0 (Sum.inl c)))) (q2Idx k)
      else
        (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 (.s0 (Sum.inl c)))).map embedBase
  | Sum.inl (Sum.inl u) =>
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)).map embedBase
  | Sum.inl (Sum.inr (v, .p)) =>
      [mkPin v .t, mkPin v .f] ++ privP (some (Sum.inr (v, .p))) (q1Idx k)
  | Sum.inl (Sum.inr (v, .t)) =>
      [mkPin v .p] ++ privP (some (Sum.inr (v, .t))) (q1Idx k) ++
      [mkBase (.s0 (Sum.inl (pinPosCl φ v)))] ++ privP (some (Sum.inr (v, .t))) (q2Idx k)
  | Sum.inl (Sum.inr (v, .f)) =>
      [mkPin v .p] ++ privP (some (Sum.inr (v, .f))) (q1Idx k) ++
      [mkBase (.s0 (Sum.inl (pinNegCl φ v)))] ++ privP (some (Sum.inr (v, .f))) (q2Idx k)
  | Sum.inr (none, p) =>
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkP3 none p)).map embedBase
  | Sum.inr (some (Sum.inl u), p) =>
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkP3 (some u) p)).map embedBase
  | Sum.inr (some (Sum.inr (v, nd)), p) =>
      (padNeigh k hk p).map (mkPadP (some (Sum.inr (v, nd)))) ++
      if p ∈ pinPadBlocks k nd then [mkPin v nd] else []

private theorem deg3kPi2Pref_length_le (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) (v : Deg3kPi2V φ k) :
    (deg3kPi2Pref φ k (by omega) v).length ≤ 3 * k := by
  have hm := qToDR_clauses_pos φ
  have hbase := fun x => deg3kPref_length_le (qToDR φ) hm hk x
  rcases v with (u | ⟨v, nd⟩) | ⟨o, p⟩
  · cases u with
    | q1 y =>
      simp only [deg3kPi2Pref]; split_ifs
      · simp [privP, length_q1Idx hk, length_q2Idx hk]; omega
      · simpa using hbase (mkN3 (.q1 y))
    | s0 cl =>
      cases cl with
      | inl c =>
        simp only [deg3kPi2Pref]
        by_cases hc : c.val < 2 * φ.numX
        · simp [dif_pos hc, privP, length_q1Idx hk, length_q2Idx hk]; omega
        · simp only [dif_neg hc]; simpa using hbase (mkN3 (.s0 (Sum.inl c)))
      | inr y => simpa [deg3kPi2Pref] using hbase (mkN3 (.s0 (Sum.inr y)))
    | _ => simpa [deg3kPi2Pref] using hbase (mkN3 _)
  · cases nd <;> simp [deg3kPi2Pref, privP, length_q1Idx hk, length_q2Idx hk] <;> omega
  · rcases o with _ | (u | ⟨v, nd⟩)
    · simpa [deg3kPi2Pref] using hbase (mkP3 none p)
    · simpa [deg3kPi2Pref] using hbase (mkP3 (some u) p)
    · simp only [deg3kPi2Pref, List.length_append, List.length_map, length_padNeigh]
      split_ifs <;> simp <;> omega

private theorem nodup_q1_q2_p (k : ℕ) : (q1Idx k ++ q2Idx k).Nodup := by
  have h1 : q1Idx k ++ q2Idx k = (sideFalse k).take (k - 1 + (k - 1)) := by
    unfold q1Idx q2Idx
    have hs := List.take_append_drop (k - 1) ((sideFalse k).take (k - 1 + (k - 1)))
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at hs
    have hsub : k - 1 + (k - 1) - (k - 1) = k - 1 := by omega
    rwa [hsub] at hs
  rw [h1]; exact (nodup_sideFalse k).take

private theorem nodup_privP {φ : QFormula} {k : ℕ} (o : PadOwner3kPi2 φ) {ls : List (LocalPad k)}
    (h : ls.Nodup) : (privP o ls).Nodup :=
  h.map fun _ _ heq => (Prod.mk.inj (Sum.inr.inj heq)).2

private theorem disj_privP {φ : QFormula} {k : ℕ} (o : PadOwner3kPi2 φ) {l1 l2 : List (LocalPad k)}
    (h : List.Disjoint l1 l2) : List.Disjoint (privP o l1) (privP o l2) := by
  intro x hx1 hx2
  rcases List.mem_map.mp hx1 with ⟨p1, hp1, rfl⟩
  rcases List.mem_map.mp hx2 with ⟨p2, hp2, heq⟩
  have hp : p2 = p1 := (Prod.mk.inj (Sum.inr.inj heq)).2
  subst hp; exact h hp1 hp2

private theorem deg3kPi2Pref_nodup (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (v : Deg3kPi2V φ k) :
    (deg3kPi2Pref φ k hk v).Nodup := by
  have hm := qToDR_clauses_pos φ
  have hmap := fun x => (deg3kPref_nodup_pub (qToDR φ) hm hk x).map embedBase_injective
  have hq12 := nodup_q1_q2_p k
  have hq1 : (q1Idx k).Nodup := (List.nodup_append.mp hq12).1
  have hq2 : (q2Idx k).Nodup := (List.nodup_append.mp hq12).2.1
  have hdisj : List.Disjoint (q1Idx k) (q2Idx k) := fun a ha hb =>
    (List.nodup_append.mp hq12).2.2 a ha a hb rfl
  rcases v with (u | ⟨v, nd⟩) | ⟨o, p⟩
  · cases u with
    | q1 y =>
      simp only [deg3kPi2Pref]; split_ifs
      · rw [List.append_assoc, List.cons_append, List.nil_append, List.nodup_cons, List.nodup_append]
        refine ⟨by simp [privP], nodup_privP _ hq1, nodup_privP _ hq2,
          fun a ha b hb hab => by subst hab; exact disj_privP _ hdisj ha hb⟩
      · exact hmap _
    | s0 cl =>
      cases cl with
      | inl c =>
        simp only [deg3kPi2Pref]
        by_cases hc : c.val < 2 * φ.numX
        · simp only [dif_pos hc]
          rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
            List.nodup_cons, List.nodup_cons, List.nodup_append]
          refine ⟨by simp [privP], by simp [privP], nodup_privP _ hq1, ?_, ?_⟩
          · rw [List.cons_append, List.nil_append, List.nodup_cons]
            exact ⟨by simp [privP], nodup_privP _ hq2⟩
          · intro a ha b hb hab; subst hab
            rcases List.mem_append.mp hb with hb1 | hb2
            · simp at hb1; subst hb1; simp [privP] at ha
            · exact disj_privP _ hdisj ha hb2
        · simp only [dif_neg hc]; exact hmap _
      | inr y => exact hmap _
    | _ => exact hmap _
  · cases nd
    · simp only [deg3kPi2Pref, List.cons_append, List.nil_append, List.nodup_cons]
      exact ⟨by simp [privP], by simp [privP], nodup_privP _ hq1⟩
    · simp only [deg3kPi2Pref]
      rw [List.append_assoc, List.append_assoc, List.cons_append, List.nil_append,
        List.nodup_cons, List.nodup_append]
      refine ⟨by simp [privP], nodup_privP _ hq1, ?_, ?_⟩
      · rw [List.cons_append, List.nil_append, List.nodup_cons]
        exact ⟨by simp [privP], nodup_privP _ hq2⟩
      · intro a ha b hb hab; subst hab
        rcases List.mem_append.mp hb with hb1 | hb2
        · simp at hb1; subst hb1; simp [privP] at ha
        · exact disj_privP _ hdisj ha hb2
    · simp only [deg3kPi2Pref]
      rw [List.append_assoc, List.append_assoc, List.cons_append, List.nil_append,
        List.nodup_cons, List.nodup_append]
      refine ⟨by simp [privP], nodup_privP _ hq1, ?_, ?_⟩
      · rw [List.cons_append, List.nil_append, List.nodup_cons]
        exact ⟨by simp [privP], nodup_privP _ hq2⟩
      · intro a ha b hb hab; subst hab
        rcases List.mem_append.mp hb with hb1 | hb2
        · simp at hb1; subst hb1; simp [privP] at ha
        · exact disj_privP _ hdisj ha hb2
  · rcases o with _ | (u | ⟨v, nd⟩)
    · exact hmap _
    · exact hmap _
    · simp only [deg3kPi2Pref, List.nodup_append]
      refine ⟨(nodup_padNeigh hk p).map (fun _ _ heq => (Prod.mk.inj (Sum.inr.inj heq)).2),
        by split_ifs <;> simp, ?_⟩
      intro a ha b hb hab; subst hab
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      split_ifs at hb <;> simp at hb

private theorem deg3kPi2Pref_not_mem_self (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (v : Deg3kPi2V φ k) :
    v ∉ deg3kPi2Pref φ k hk v := by
  have hm := qToDR_clauses_pos φ
  have hbase := fun x h => deg3kPref_not_mem_self_pub (qToDR φ) hm hk x
    ((List.mem_map_of_injective embedBase_injective).mp h)
  rcases v with (u | ⟨v, nd⟩) | ⟨o, p⟩
  · cases u with
    | q1 y =>
      simp only [deg3kPi2Pref]; split_ifs
      · simp [privP]
      · exact hbase (mkN3 (.q1 y))
    | s0 cl =>
      cases cl with
      | inl c =>
        simp only [deg3kPi2Pref]
        by_cases hc : c.val < 2 * φ.numX
        · simp [dif_pos hc, privP]
        · simp only [dif_neg hc]; exact hbase (mkN3 (.s0 (Sum.inl c)))
      | inr y => exact hbase (mkN3 (.s0 (Sum.inr y)))
    | _ => exact hbase (mkN3 _)
  · cases nd <;> simp [deg3kPi2Pref, privP]
  · rcases o with _ | (u | ⟨v, nd⟩)
    · exact hbase (mkP3 none p)
    · exact hbase (mkP3 (some u) p)
    · simp only [deg3kPi2Pref, List.mem_append, List.mem_map]
      rintro (⟨q, hq, heq⟩ | h2)
      · have hqp : q = p := (Prod.mk.inj (Sum.inr.inj heq)).2
        subst hqp
        simp only [padNeigh, List.mem_map] at hq
        rcases hq with ⟨_, _, hpair⟩
        have h2 := congrArg Prod.snd hpair
        cases hq2 : q.2 <;> simp [hq2] at h2
      · split_ifs at h2 <;> simp at h2

private theorem mem_deg3kPi2_of_base_symm (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {a b : Deg3kV (qToDR φ) k}
    (ha_unch : deg3kPi2Pref φ k hk (embedBase a) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk a).map embedBase)
    (hb : b ∈ deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk a) :
    embedBase a ∈ deg3kPi2Pref φ k hk (embedBase b) := by
  have hm := qToDR_clauses_pos φ
  have hba : a ∈ deg3kPref (qToDR φ) hm k hk b := deg3kPref_symm_pub (qToDR φ) hm hk hb
  rcases b with u | ⟨o, p⟩
  · cases u with
    | q1 y =>
      simp only [embedBase, deg3kPi2Pref]
      by_cases hy : isPinOcc φ y
      · rw [if_pos hy]
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          priv3, List.mem_map] at hba
        rcases hba with ((h1 | ⟨q, hq, rfl⟩) | h2) | ⟨q, hq, rfl⟩
        · subst h1; simp
        · simp [privP, hq]
        · subst h2
          have hslot : slotVert3k (posActSlot0 (qToDR φ) y) = .s0 (Sum.inl y.1) := by
            rcases y with ⟨c, j⟩; rcases hy with ⟨_, rfl⟩; rfl
          rw [hslot] at ha_unch
          have hc : y.1.val < 2 * φ.numX := hy.1
          simp only [embedBase, deg3kPi2Pref, dif_pos hc] at ha_unch
          have hpin := congrArg List.head? ha_unch
          simp [deg3kPref, port3k0, embedBase] at hpin
        · simp [privP, hq]
      · rw [if_neg hy]; exact List.mem_map_of_mem hba
    | s0 cl =>
      cases cl with
      | inl c =>
        simp only [embedBase, deg3kPi2Pref]
        by_cases hc : c.val < 2 * φ.numX
        · rw [dif_pos hc]
          simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            priv3, List.mem_map] at hba
          rcases hba with ((((h1 | h2) | ⟨q, hq, rfl⟩) | h3) | ⟨q, hq, rfl⟩)
          · subst h1
            have hlen := congrArg List.length ha_unch
            simp [embedBase, deg3kPi2Pref, port3k0, isPinOcc, hc, deg3kPref, privP, priv3] at hlen
          · subst h2; simp
          · simp [privP, hq]
          · subst h3; simp
          · simp [privP, hq]
        · rw [dif_neg hc]; exact List.mem_map_of_mem hba
      | inr y => exact List.mem_map_of_mem hba
    | _ => exact List.mem_map_of_mem hba
  · rcases o with _ | u <;> exact List.mem_map_of_mem hba

private theorem deg3kPi2Pref_symm (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {x y : Deg3kPi2V φ k}
    (h : y ∈ deg3kPi2Pref φ k hk x) : x ∈ deg3kPi2Pref φ k hk y := by
  have hm := qToDR_clauses_pos φ
  have hbase : ∀ (a : Deg3kV (qToDR φ) k),
      deg3kPi2Pref φ k hk (embedBase a) =
        (deg3kPref (qToDR φ) hm k hk a).map embedBase →
      y ∈ deg3kPi2Pref φ k hk (embedBase a) →
      embedBase a ∈ deg3kPi2Pref φ k hk y := by
    intro a ha hy
    rw [ha] at hy
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact mem_deg3kPi2_of_base_symm φ hk ha hb
  rcases x with (u | ⟨v, nd⟩) | ⟨o, p⟩
  · cases u with
    | q1 z =>
      by_cases hz : isPinOcc φ z
      · simp only [deg3kPi2Pref, if_pos hz, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, privP, List.mem_map] at h
        rcases h with (rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
        · simp [deg3kPi2Pref, deg3kPref, embedBase]
        · simp [deg3kPi2Pref, deg3kPref, padBlocks3k, embedBase, ownerHost, hq]
        · simp [deg3kPi2Pref, deg3kPref, padBlocks3k, embedBase, ownerHost, hq]
      · exact hbase (mkN3 (.q1 z)) (by simp [embedBase, deg3kPi2Pref, hz]) h
    | s0 cl =>
      cases cl with
      | inl c =>
        by_cases hc : c.val < 2 * φ.numX
        · simp only [deg3kPi2Pref, dif_pos hc, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, privP, List.mem_map] at h
          rcases h with ((((rfl | rfl) | ⟨q, hq, rfl⟩) | rfl) | ⟨q, hq, rfl⟩)
          · split_ifs with hev
            · simp only [deg3kPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              left; right; congr 1; congr 1; congr 1; congr 1; ext; simp [pinPosCl]; omega
            · simp only [deg3kPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              left; right; congr 1; congr 1; congr 1; congr 1; ext; simp [pinNegCl]; omega
          · simp [deg3kPi2Pref, deg3kPref, embedBase]
          · simp [deg3kPi2Pref, deg3kPref, padBlocks3k, embedBase, ownerHost, hq]
          · simp [deg3kPi2Pref, deg3kPref, embedBase]
          · simp [deg3kPi2Pref, deg3kPref, padBlocks3k, embedBase, ownerHost, hq]
        · exact hbase (mkN3 (.s0 (Sum.inl c))) (by simp [embedBase, deg3kPi2Pref, hc]) h
      | inr z => exact hbase (mkN3 (.s0 (Sum.inr z))) rfl h
    | _ => exact hbase (mkN3 _) rfl h
  · cases nd
    · simp only [deg3kPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        privP, List.mem_map] at h
      rcases h with (rfl | rfl) | ⟨q, hq, rfl⟩
      · simp [deg3kPi2Pref]
      · simp [deg3kPi2Pref]
      · simp [deg3kPi2Pref, pinPadBlocks, hq]
    · simp only [deg3kPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        privP, List.mem_map] at h
      rcases h with ((rfl | ⟨q, hq, rfl⟩) | rfl) | ⟨q, hq, rfl⟩
      · simp [deg3kPi2Pref]
      · simp [deg3kPi2Pref, pinPadBlocks, hq]
      · have hlt : (pinPosCl φ v).val < 2 * φ.numX := by simp [pinPosCl]
        have hev : (pinPosCl φ v).val % 2 = 0 := by simp [pinPosCl]
        have hdiv : (⟨(pinPosCl φ v).val / 2, by omega⟩ : Fin φ.numX) = v := by
          ext; simp [pinPosCl]
        simp [deg3kPi2Pref, dif_pos hlt, hev, hdiv]
      · simp [deg3kPi2Pref, pinPadBlocks, hq]
    · simp only [deg3kPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        privP, List.mem_map] at h
      rcases h with ((rfl | ⟨q, hq, rfl⟩) | rfl) | ⟨q, hq, rfl⟩
      · simp [deg3kPi2Pref]
      · simp [deg3kPi2Pref, pinPadBlocks, hq]
      · have hlt : (pinNegCl φ v).val < 2 * φ.numX := by simp [pinNegCl]; omega
        have hodd : ¬ (pinNegCl φ v).val % 2 = 0 := by simp [pinNegCl]
        have hdiv : (⟨(pinNegCl φ v).val / 2, by omega⟩ : Fin φ.numX) = v := by
          ext; simp [pinNegCl]; omega
        simp [deg3kPi2Pref, dif_pos hlt, hodd, hdiv]
      · simp [deg3kPi2Pref, pinPadBlocks, hq]
  · rcases o with _ | (u | ⟨v, nd⟩)
    · exact hbase (mkP3 none p) rfl h
    · exact hbase (mkP3 (some u) p) rfl h
    · simp only [deg3kPi2Pref, List.mem_append, List.mem_map] at h
      rcases h with ⟨q, hq, rfl⟩ | h2
      · simp only [deg3kPi2Pref, List.mem_append, List.mem_map]
        left; exact ⟨p, padNeigh_symm hk hq, rfl⟩
      · split_ifs at h2 with hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; subst h2
          cases nd <;> simp [deg3kPi2Pref, privP, pinPadBlocks] at hp ⊢ <;> tauto
        · simp at h2

/-- Incomplete-list graph of the degree-`3k` quantified 3-CNF (`ForallExists`) reduction. -/
def deg3kPi2Graph (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (Deg3kPi2V φ k) :=
  Roommates.Complexity.listGraph (deg3kPi2Pref φ k hk)
    (deg3kPi2Pref_not_mem_self φ hk)
    (fun _ _ h => deg3kPi2Pref_symm φ hk h)

instance instDecidableAdjDeg3kPi2 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    DecidableRel (deg3kPi2Graph φ hk).Adj :=
  Roommates.Complexity.listGraphDecidable (deg3kPi2Pref φ k hk)
    (deg3kPi2Pref_not_mem_self φ hk)
    (fun _ _ h => deg3kPi2Pref_symm φ hk h)

/-- Strict preference profile of the degree-`3k` quantified 3-CNF (`ForallExists`) reduction. -/
def deg3kPi2Profile (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (deg3kPi2Graph φ hk) :=
  Roommates.Complexity.listProfile (deg3kPi2Pref φ k hk)
    (deg3kPi2Pref_nodup φ hk)
    (deg3kPi2Pref_not_mem_self φ hk)
    (fun _ _ h => deg3kPi2Pref_symm φ hk h)

/-- Every vertex of `deg3kPi2Graph` has degree at most `3 * k`. -/
theorem deg3kPi2Graph_degree_le (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) (v : Deg3kPi2V φ k) :
    ((deg3kPi2Graph φ (by omega)).neighborFinset v).card ≤ 3 * k := by
  have hsub : (deg3kPi2Graph φ (by omega)).neighborFinset v ⊆
      (deg3kPi2Pref φ k (by omega) v).toFinset := by
    intro w hw; exact List.mem_toFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
  calc ((deg3kPi2Graph φ (by omega)).neighborFinset v).card
      ≤ (deg3kPi2Pref φ k (by omega) v).toFinset.card := Finset.card_le_card hsub
    _ ≤ (deg3kPi2Pref φ k (by omega) v).length := List.toFinset_card_le _
    _ ≤ 3 * k := deg3kPi2Pref_length_le φ hk v

/-- Specialization of `deg3kPi2Graph_degree_le` to `k = 2`: every vertex has degree `≤ 6`. -/
theorem deg3kPi2Graph_k2_degree_le (φ : QFormula) (v : Deg3kPi2V φ 2) :
    ((deg3kPi2Graph φ (by decide : 1 ≤ 2)).neighborFinset v).card ≤ 6 :=
  deg3kPi2Graph_degree_le φ (k := 2) (by decide : 2 ≤ 2) v

/- ==========================================================================
   Section 2: Rank helpers, pad locking (Stage 1), and pin locking (Stage 1b)
   ========================================================================== -/

private theorem idxOf_append_cons_p {α : Type*} [BEq α] [LawfulBEq α]
    {pre post : List α} {x : α} (hnd : (pre ++ x :: post).Nodup) :
    (pre ++ x :: post).idxOf x = pre.length := by
  induction pre with
  | nil => simp
  | cons a as ih =>
    have hnd' : (a :: (as ++ x :: post)).Nodup := by simpa using hnd
    rcases List.nodup_cons.mp hnd' with ⟨ha, hrest⟩
    have hax : (a == x) = false := by
      rw [beq_eq_false_iff_ne]; intro h; subst h; exact ha (by simp)
    simp only [List.cons_append, List.idxOf_cons, hax, cond_false, List.length_cons]
    exact congrArg (· + 1) (ih hrest)

private theorem rank_of_split (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {u v : Deg3kPi2V φ k}
    {pre post : List (Deg3kPi2V φ k)}
    (hsp : deg3kPi2Pref φ k hk u = pre ++ v :: post) :
    (deg3kPi2Profile φ hk).rank u v = pre.length + 1 := by
  have hmem : v ∈ deg3kPi2Pref φ k hk u := by rw [hsp]; simp
  have hne : v ≠ u := fun h => deg3kPi2Pref_not_mem_self φ hk u (h ▸ hmem)
  change Roommates.Complexity.listRank (deg3kPi2Pref φ k hk) u v = _
  unfold Roommates.Complexity.listRank
  rw [if_neg hne, if_pos hmem]
  letI : BEq (Deg3kPi2V φ k) := instBEqOfDecidableEq
  have hnd : (pre ++ v :: post).Nodup := hsp ▸ deg3kPi2Pref_nodup φ hk u
  simpa [hsp] using idxOf_append_cons_p hnd

private theorem rank_self_p (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (u : Deg3kPi2V φ k) :
    (deg3kPi2Profile φ hk).rank u u = (deg3kPi2Pref φ k hk u).length + 1 := by
  change Roommates.Complexity.listRank (deg3kPi2Pref φ k hk) u u = _
  simp [Roommates.Complexity.listRank]

private theorem rank_pos_p (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {u v : Deg3kPi2V φ k}
    (h : (deg3kPi2Graph φ hk).Adj u v) : 1 ≤ (deg3kPi2Profile φ hk).rank u v :=
  (deg3kPi2Profile φ hk).rank_pos u v h

private theorem mkPadP_inj {φ : QFormula} {k : ℕ} (o : PadOwner3kPi2 φ) :
    Function.Injective (@mkPadP φ k o) := fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2

private theorem pad_pref_eq (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (o : PadOwner3kPi2 φ) (p : LocalPad k) :
    ∃ ext : List (Deg3kPi2V φ k),
      deg3kPi2Pref φ k hk (mkPadP o p) = (padNeigh k hk p).map (mkPadP o) ++ ext ∧
      ext.length ≤ 1 ∧ (∀ x ∈ ext, ∃ u : NonPad3kPi2 φ, x = Sum.inl u) := by
  rcases o with _ | (u | ⟨v, nd⟩)
  · refine ⟨(if p ∈ padBlocks3k k (none : PadOwner3k (qToDR φ)) then [mkN3 (ownerHost none)] else []).map embedBase, ?_, ?_, ?_⟩
    · simp [deg3kPi2Pref, deg3kPref, List.map_append, List.map_map, Function.comp_def, embedBase]
    · split_ifs <;> simp
    · intro x hx; split_ifs at hx <;> simp [embedBase] at hx; subst hx; exact ⟨Sum.inl _, rfl⟩
  · refine ⟨(if p ∈ padBlocks3k k (some u) then [mkN3 (ownerHost (some u))] else []).map embedBase, ?_, ?_, ?_⟩
    · simp [deg3kPi2Pref, deg3kPref, List.map_append, List.map_map, Function.comp_def, embedBase]
    · split_ifs <;> simp
    · intro x hx; split_ifs at hx <;> simp [embedBase] at hx; subst hx; exact ⟨Sum.inl _, rfl⟩
  · refine ⟨if p ∈ pinPadBlocks k nd then [mkPin v nd] else [], rfl, ?_, ?_⟩
    · split_ifs <;> simp
    · intro x hx; split_ifs at hx <;> simp at hx; subst hx; exact ⟨Sum.inr (v, nd), rfl⟩

private theorem rank_pad_int (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (o : PadOwner3kPi2 φ) (i j : Fin (2 * k - 1)) (b : Bool) :
    (deg3kPi2Profile φ hk).rank (mkPadP o (i, b)) (mkPadP o (j, !b)) = padPos k hk i j + 1 := by
  obtain ⟨ext, hpref, _, _⟩ := pad_pref_eq φ hk o (i, b)
  have hmem : (j, !b) ∈ padNeigh k hk (i, b) := (mem_padNeigh_iff hk (i, b) (j, !b)).mpr rfl
  have hmem' : mkPadP o (j, !b) ∈ deg3kPi2Pref φ k hk (mkPadP o (i, b)) := by
    rw [hpref]; exact List.mem_append_left _ (List.mem_map.mpr ⟨(j, !b), hmem, rfl⟩)
  have hne : mkPadP o (j, !b) ≠ mkPadP o (i, b) := fun h => by
    have := congrArg Prod.snd (Prod.mk.inj (Sum.inr.inj h)).2; cases b <;> simp at this
  change Roommates.Complexity.listRank (deg3kPi2Pref φ k hk) _ _ = _
  unfold Roommates.Complexity.listRank
  rw [if_neg hne, if_pos hmem', hpref]
  letI : BEq (Deg3kPi2V φ k) := instBEqOfDecidableEq
  have hidx_pre : List.idxOf (mkPadP o (j, !b)) ((padNeigh k hk (i, b)).map (mkPadP o) ++ ext) =
      List.idxOf (mkPadP o (j, !b)) ((padNeigh k hk (i, b)).map (mkPadP o)) :=
    List.idxOf_append_of_mem (List.mem_map.mpr ⟨(j, !b), hmem, rfl⟩)
  have hmap : List.idxOf (mkPadP o (j, !b)) ((padNeigh k hk (i, b)).map (mkPadP o)) =
      List.idxOf (j, !b) (padNeigh k hk (i, b)) := by
    have hnd := nodup_padNeigh hk (i, b)
    rcases List.append_of_mem hmem with ⟨l1, l2, hl⟩
    rw [hl, List.map_append, List.map_cons]
    have h1 := idxOf_append_cons_p (pre := l1.map (mkPadP o)) (post := l2.map (mkPadP o))
      (x := mkPadP o (j, !b)) (by rw [← List.map_cons, ← List.map_append, ← hl]; exact hnd.map (mkPadP_inj o))
    have h2 := idxOf_append_cons_p (pre := l1) (post := l2) (x := (j, !b)) (by rw [← hl]; exact hnd)
    rw [h1, h2, List.length_map]
  exact congrArg (· + 1) (hidx_pre.trans (hmap.trans (idxOf_padNeigh hk (i := i) (j := j) (b := b))))

private theorem rank_pad_self (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (o : PadOwner3kPi2 φ) (p : LocalPad k) :
    2 * k ≤ (deg3kPi2Profile φ hk).rank (mkPadP o p) (mkPadP o p) := by
  obtain ⟨ext, hpref, _, _⟩ := pad_pref_eq φ hk o p
  rw [rank_self_p, hpref, List.length_append, List.length_map, length_padNeigh hk]; omega

private theorem rank_pad_ext (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (o : PadOwner3kPi2 φ) (p : LocalPad k)
    (x : Deg3kPi2V φ k) (hadj : (deg3kPi2Graph φ hk).Adj (mkPadP o p) x)
    (hnp : ∀ q : LocalPad k, x ≠ mkPadP o q) :
    (deg3kPi2Profile φ hk).rank (mkPadP o p) x = 2 * k := by
  obtain ⟨ext, hpref, hlen, _⟩ := pad_pref_eq φ hk o p
  change x ∈ deg3kPi2Pref φ k hk (mkPadP o p) at hadj
  rw [hpref, List.mem_append, List.mem_map] at hadj
  rcases hadj with ⟨q, _, rfl⟩ | hx
  · exact absurd rfl (hnp q)
  · cases ext with
    | nil => simp at hx
    | cons a as =>
      cases as with
      | nil =>
        simp at hx; subst hx
        rw [rank_of_split φ hk hpref, List.length_map, length_padNeigh hk]; omega
      | cons _ _ => simp at hlen

private theorem adj_pad_pad (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (o1 o2 : PadOwner3kPi2 φ) (p q : LocalPad k) :
    (deg3kPi2Graph φ hk).Adj (mkPadP o1 p) (mkPadP o2 q) ↔ o2 = o1 ∧ q.2 = !p.2 := by
  obtain ⟨ext, hpref, _, hnonpad⟩ := pad_pref_eq φ hk o1 p
  change mkPadP o2 q ∈ deg3kPi2Pref φ k hk (mkPadP o1 p) ↔ _
  rw [hpref, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨r, hr, hEq⟩ | hx)
    · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
      exact ⟨rfl, (mem_padNeigh_iff hk p r).mp hr⟩
    · rcases hnonpad _ hx with ⟨u, hu⟩; cases hu
  · rintro ⟨rfl, hopp⟩
    exact Or.inl ⟨q, (mem_padNeigh_iff hk p q).mpr hopp, rfl⟩

/-- All local pad pools are internally matched and internally `k`-stable. -/
private def PadsLockedP {φ : QFormula} {k : ℕ} (hk : 1 ≤ k) (μ : Matching (Deg3kPi2V φ k)) : Prop :=
  (∀ o : PadOwner3kPi2 φ, ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkPadP o p) = mkPadP o q) ∧
  (∀ o : PadOwner3kPi2 φ, ∀ p q : LocalPad k,
    ¬ IsKBlockingPair (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ (mkPadP o p) (mkPadP o q))

private theorem padsLockedP_of_isKStable {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ) :
    PadsLockedP hk μ := by
  refine ⟨fun o p => ?_, fun o p q hbp => hst.2 (mkPadP o p) (mkPadP o q) hbp⟩
  exact padPool_internal_of_no_internal_bp hk (mkPadP o) (mkPadP_inj o)
    (fun i j b => (adj_pad_pad φ hk o o (i, b) (j, !b)).mpr ⟨rfl, rfl⟩)
    (fun i j b => rank_pad_int φ hk o i j b)
    (fun p hnot => by
      rcases hst.1 (mkPadP o p) with hself | hadj
      · rw [hself]; exact rank_pad_self φ hk o p
      · have hnp : ∀ q : LocalPad k, μ.val (mkPadP o p) ≠ mkPadP o q := fun q hq =>
          hnot q ((adj_pad_pad φ hk o o p q).mp (hq ▸ hadj)).2 hq
        rw [rank_pad_ext φ hk o p _ hadj hnp])
    (fun p q hbp => hst.2 (mkPadP o p) (mkPadP o q) hbp) p

private theorem no_bp_touching_pad {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)} (hpad : PadsLockedP hk μ)
    (o : PadOwner3kPi2 φ) (p : LocalPad k) (x : Deg3kPi2V φ k) :
    ¬ IsKBlockingPair (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ (mkPadP o p) x := by
  intro hbp
  rcases x with v | ⟨o', q⟩
  · rcases hpad.1 o p with ⟨q, hq2, hmu⟩
    have hrext := rank_pad_ext φ hk o p (Sum.inl v) hbp.1 (fun _ h => by cases h)
    have hrint : (deg3kPi2Profile φ hk).rank (mkPadP o p) (mkPadP o q) = padPos k hk p.1 q.1 + 1 := by
      have h1 := rank_pad_int φ hk o p.1 q.1 p.2
      have hq : (q.1, !p.2) = q := Prod.ext rfl hq2.symm
      rw [Prod.eta p, hq] at h1; exact h1
    have hlt := padPos_lt hk p.1 q.1
    have hge := hbp.2.2.1; rw [hrext, hmu, hrint] at hge; omega
  · have ho : o' = o := ((adj_pad_pad φ hk o o' p q).mp hbp.1).1
    subst ho; exact hpad.2 o' p q hbp

private theorem partner_nonpad {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)} (hpad : PadsLockedP hk μ) (u : NonPad3kPi2 φ) :
    ∃ w : NonPad3kPi2 φ, μ.val (Sum.inl u) = Sum.inl w := by
  cases hm_u : μ.val (Sum.inl u) with
  | inl w => exact ⟨w, rfl⟩
  | inr op =>
    rcases op with ⟨o, p⟩
    rcases hpad.1 o p with ⟨q, _, hq⟩
    have hinv := congrArg μ.val hm_u
    rw [μ.property, hq] at hinv; cases hinv

private theorem kReachable_isAcceptable_p {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {rank : α → α → ℕ} {k : ℕ} {μ μ' : Matching α}
    (hacc : IsAcceptable G μ) (hr : KReachable G rank k μ μ') : IsAcceptable G μ' := by
  induction hr with
  | refl => exact hacc
  | tail _ hst ih =>
    rcases hst with ⟨ha, _, _, hbp, rfl⟩
    exact blockingMove_isAcceptable ha hbp.1 hbp.2.1

private theorem stage1_lock_all_pads {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ₀ : Matching (Deg3kPi2V φ k)} (hacc : IsAcceptable (deg3kPi2Graph φ hk) μ₀) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ₀ μ₁ ∧
      PadsLockedP hk μ₁ := by
  classical
  have hind : ∀ (S : Finset (PadOwner3kPi2 φ)),
      ∃ μ : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ₀ μ ∧
        (∀ o ∈ S, ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkPadP o p) = mkPadP o q) ∧
        (∀ o ∈ S, ∀ p q : LocalPad k,
          ¬ IsKBlockingPair (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ (mkPadP o p) (mkPadP o q)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨μ₀, .refl, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | @insert w S hw ih =>
      obtain ⟨μ, hr, hmatch, hnobp⟩ := ih
      have hacc_μ := kReachable_isAcceptable_p hacc hr
      obtain ⟨μ', hr', hm_w, hnb_w, hkeep, _⟩ :=
        padPool_stage1_lock hk (mkPadP w) (mkPadP_inj w) hacc_μ
          (fun i j b => (adj_pad_pad φ hk w w (i, b) (j, !b)).mpr ⟨rfl, rfl⟩)
          (fun i j b => rank_pad_int φ hk w i j b)
          (fun p q h => ((adj_pad_pad φ hk w w p q).mp h).2)
          (fun p => rank_pad_self φ hk w p)
          (fun p x hadj hnp => by rw [rank_pad_ext φ hk w p x hadj hnp])
      refine ⟨μ', hr.trans hr', ?_, ?_⟩
      · intro o ho p
        rcases Finset.mem_insert.mp ho with rfl | hoS
        · exact hm_w p
        · have how : o ≠ w := fun h => hw (h ▸ hoS)
          rcases hmatch o hoS p with ⟨q, hq2, hmu⟩
          have hk1 := hkeep (mkPadP o p) (fun _ h => how (Prod.mk.inj (Sum.inr.inj h)).1)
            (fun _ h => by rw [hmu] at h; exact how (Prod.mk.inj (Sum.inr.inj h)).1)
          exact ⟨q, hq2, hk1.trans hmu⟩
      · intro o ho p q hbp
        rcases Finset.mem_insert.mp ho with rfl | hoS
        · exact hnb_w p q hbp
        · have how : o ≠ w := fun h => hw (h ▸ hoS)
          rcases hmatch o hoS p with ⟨qp, _, hqp⟩
          rcases hmatch o hoS q with ⟨qq, _, hqq⟩
          have hkp := hkeep (mkPadP o p) (fun _ h => how (Prod.mk.inj (Sum.inr.inj h)).1)
            (fun _ h => by rw [hqp] at h; exact how (Prod.mk.inj (Sum.inr.inj h)).1)
          have hkq := hkeep (mkPadP o q) (fun _ h => how (Prod.mk.inj (Sum.inr.inj h)).1)
            (fun _ h => by rw [hqq] at h; exact how (Prod.mk.inj (Sum.inr.inj h)).1)
          exact hnobp o hoS p q ⟨hbp.1, by rw [← hkp]; exact hbp.2.1,
            by rw [← hkp]; exact hbp.2.2.1, by rw [← hkq]; exact hbp.2.2.2⟩
  obtain ⟨μ₁, hr, hm1, hnb1⟩ := hind Finset.univ
  exact ⟨μ₁, hr, ⟨fun o => hm1 o (Finset.mem_univ o), fun o => hnb1 o (Finset.mem_univ o)⟩⟩

private theorem padsLockedP_of_bm_nonpad {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)} (hpad : PadsLockedP hk μ) (u v : NonPad3kPi2 φ)
    (hbp : IsKBlockingPair (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ (Sum.inl u) (Sum.inl v)) :
    PadsLockedP hk (blockingMove μ ((deg3kPi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1) := by
  have hkeep : ∀ (o : PadOwner3kPi2 φ) (p : LocalPad k),
      (blockingMove μ ((deg3kPi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1).val (mkPadP o p) =
      μ.val (mkPadP o p) := by
    intro o p
    rcases partner_nonpad hk hpad u with ⟨wu, hwu⟩
    rcases partner_nonpad hk hpad v with ⟨wv, hwv⟩
    change blockingMoveFun μ (Sum.inl u) (Sum.inl v) (mkPadP o p) = μ.val (mkPadP o p)
    unfold blockingMoveFun
    have h1 : mkPadP o p ≠ Sum.inl u := by intro h; cases h
    have h2 : mkPadP o p ≠ Sum.inl v := by intro h; cases h
    have h3 : ¬ (mkPadP o p = μ.val (Sum.inl u) ∨ mkPadP o p = μ.val (Sum.inl v)) := by
      rw [hwu, hwv]; rintro (h | h) <;> cases h
    rw [if_neg h1, if_neg h2, if_neg h3]
  refine ⟨fun o p => ?_, fun o p q hb => ?_⟩
  · rw [hkeep o p]; exact hpad.1 o p
  · have hp := hkeep o p; have hq := hkeep o q
    exact hpad.2 o p q ⟨hb.1, by rw [← hp]; exact hb.2.1, by rw [← hp]; exact hb.2.2.1,
      by rw [← hq]; exact hb.2.2.2⟩

private theorem bm_val_left {α : Type*} [DecidableEq α] {μ : Matching α} {u v : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v) : (blockingMove μ huv hmu).val u = v := by
  change blockingMoveFun μ u v u = v; simp [blockingMoveFun]

private theorem bm_val_right {α : Type*} [DecidableEq α] {μ : Matching α} {u v : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v) : (blockingMove μ huv hmu).val v = u := by
  change blockingMoveFun μ u v v = u; simp [blockingMoveFun, huv.symm]

private theorem bm_val_old_left {α : Type*} [DecidableEq α] {μ : Matching α} {u v : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v) (hnu : μ.val u ≠ u) :
    (blockingMove μ huv hmu).val (μ.val u) = μ.val u := by
  change blockingMoveFun μ u v (μ.val u) = μ.val u; simp [blockingMoveFun, hnu, hmu]

private theorem bm_val_old_right {α : Type*} [DecidableEq α] {μ : Matching α} {u v : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v) (hnv : μ.val v ≠ v) :
    (blockingMove μ huv hmu).val (μ.val v) = μ.val v := by
  have h1 : μ.val v ≠ u := fun h => hmu (by rw [← h, μ.property])
  change blockingMoveFun μ u v (μ.val v) = μ.val v; simp [blockingMoveFun, h1, hnv]

private theorem bm_val_other {α : Type*} [DecidableEq α] {μ : Matching α} {u v w : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v)
    (hw1 : w ≠ u) (hw2 : w ≠ v) (hw3 : w ≠ μ.val u) (hw4 : w ≠ μ.val v) :
    (blockingMove μ huv hmu).val w = μ.val w := by
  change blockingMoveFun μ u v w = μ.val w; simp [blockingMoveFun, hw1, hw2, hw3, hw4]

private def pinLockNode (b : Bool) : PinNode := if b then .t else .f
private def pinFreeNode (b : Bool) : PinNode := if b then .f else .t

private def PinLocked {φ : QFormula} {k : ℕ} (x : Fin φ.numX → Bool)
    (μ : Matching (Deg3kPi2V φ k)) : Prop :=
  ∀ v : Fin φ.numX, μ.val (mkPin v .p) = mkPin v (pinLockNode (x v))

private theorem pin_ranks (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) (v : Fin φ.numX) :
    let hk1 : 1 ≤ k := by omega
    let P := deg3kPi2Profile φ hk1
    P.rank (mkPin v .p) (mkPin v .t) = 1 ∧
    P.rank (mkPin v .p) (mkPin v .f) = 2 ∧
    P.rank (mkPin v .p) (mkPin v .p) = k + 2 ∧
    P.rank (mkPin v .t) (mkPin v .p) = 1 ∧
    P.rank (mkPin v .t) (mkBase (.s0 (Sum.inl (pinPosCl φ v)))) = k + 1 ∧
    P.rank (mkPin v .t) (mkPin v .t) = 2 * k + 1 ∧
    P.rank (mkPin v .f) (mkPin v .p) = 1 ∧
    P.rank (mkPin v .f) (mkBase (.s0 (Sum.inl (pinNegCl φ v)))) = k + 1 ∧
    P.rank (mkPin v .f) (mkPin v .f) = 2 * k + 1 := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rank_of_split φ hk1 (pre := []) rfl
  · exact rank_of_split φ hk1 (pre := [mkPin v .t]) rfl
  · rw [rank_self_p]; simp [deg3kPi2Pref, privP, length_q1Idx hk]; omega
  · exact rank_of_split φ hk1 (pre := []) rfl
  · have hsp : deg3kPi2Pref φ k hk1 (mkPin v .t) =
        ([mkPin v .p] ++ privP (some (Sum.inr (v, .t))) (q1Idx k)) ++
        mkBase (.s0 (Sum.inl (pinPosCl φ v))) :: privP (some (Sum.inr (v, .t))) (q2Idx k) := by
      simp [deg3kPi2Pref, List.append_assoc]
    rw [rank_of_split φ hk1 hsp]; simp [privP, length_q1Idx hk]; omega
  · rw [rank_self_p]; simp [deg3kPi2Pref, privP, length_q1Idx hk, length_q2Idx hk]; omega
  · exact rank_of_split φ hk1 (pre := []) rfl
  · have hsp : deg3kPi2Pref φ k hk1 (mkPin v .f) =
        ([mkPin v .p] ++ privP (some (Sum.inr (v, .f))) (q1Idx k)) ++
        mkBase (.s0 (Sum.inl (pinNegCl φ v))) :: privP (some (Sum.inr (v, .f))) (q2Idx k) := by
      simp [deg3kPi2Pref, List.append_assoc]
    rw [rank_of_split φ hk1 hsp]; simp [privP, length_q1Idx hk]; omega
  · rw [rank_self_p]; simp [deg3kPi2Pref, privP, length_q1Idx hk, length_q2Idx hk]; omega

private theorem deg3kPi2_pin_locked {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {μ ν : Matching (Deg3kPi2V φ k)}
    (hpin : PinLocked x μ)
    (hr : KReachable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ ν) :
    PinLocked x ν := by
  have hk1 : 1 ≤ k := by omega
  intro v
  have hpr := pin_ranks φ hk v
  cases hxv : x v
  · have hmu : μ.val (mkPin v .p) = mkPin v .f := by simpa [PinLocked, pinLockNode, hxv] using hpin v
    simpa [pinLockNode, hxv] using kReachable_preserves_top_k_edge
      (fun a b hab => (deg3kPi2Profile φ hk1).rank_pos a b hab)
      (by omega : (deg3kPi2Profile φ hk1).rank (mkPin v .p) (mkPin v .f) ≤ k)
      (by omega : (deg3kPi2Profile φ hk1).rank (mkPin v .f) (mkPin v .p) ≤ k) hr hmu
  · have hmu : μ.val (mkPin v .p) = mkPin v .t := by simpa [PinLocked, pinLockNode, hxv] using hpin v
    simpa [pinLockNode, hxv] using kReachable_preserves_top_k_edge
      (fun a b hab => (deg3kPi2Profile φ hk1).rank_pos a b hab)
      (by omega : (deg3kPi2Profile φ hk1).rank (mkPin v .p) (mkPin v .t) ≤ k)
      (by omega : (deg3kPi2Profile φ hk1).rank (mkPin v .t) (mkPin v .p) ≤ k) hr hmu

private theorem pin_partner_cases {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)} (hacc : IsAcceptable (deg3kPi2Graph φ hk) μ)
    (hpad : PadsLockedP hk μ) (v : Fin φ.numX) :
    (μ.val (mkPin v .p) = mkPin v .p ∨ μ.val (mkPin v .p) = mkPin v .t ∨ μ.val (mkPin v .p) = mkPin v .f) ∧
    (μ.val (mkPin v .t) = mkPin v .t ∨ μ.val (mkPin v .t) = mkPin v .p ∨
      μ.val (mkPin v .t) = mkBase (.s0 (Sum.inl (pinPosCl φ v)))) ∧
    (μ.val (mkPin v .f) = mkPin v .f ∨ μ.val (mkPin v .f) = mkPin v .p ∨
      μ.val (mkPin v .f) = mkBase (.s0 (Sum.inl (pinNegCl φ v)))) := by
  have hmem : ∀ nd, μ.val (mkPin v nd) = mkPin v nd ∨ μ.val (mkPin v nd) ∈ deg3kPi2Pref φ k hk (mkPin v nd) :=
    fun nd => hacc (mkPin v nd)
  have hnp : ∀ nd, ∃ w : NonPad3kPi2 φ, μ.val (mkPin v nd) = Sum.inl w := fun nd =>
    partner_nonpad hk hpad (Sum.inr (v, nd))
  refine ⟨?_, ?_, ?_⟩
  · rcases hmem .p with h | h
    · exact Or.inl h
    · rcases hnp .p with ⟨w, hw⟩; rw [hw] at h ⊢
      simp [deg3kPi2Pref, privP] at h; tauto
  · rcases hmem .t with h | h
    · exact Or.inl h
    · rcases hnp .t with ⟨w, hw⟩; rw [hw] at h ⊢
      simp [deg3kPi2Pref, privP] at h; tauto
  · rcases hmem .f with h | h
    · exact Or.inl h
    · rcases hnp .f with ⟨w, hw⟩; rw [hw] at h ⊢
      simp [deg3kPi2Pref, privP] at h; tauto

private theorem pin_bp_when_single {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)} (hacc : IsAcceptable (deg3kPi2Graph φ (by omega)) μ)
    (hpad : PadsLockedP (by omega : 1 ≤ k) μ) {v : Fin φ.numX}
    (hs : μ.val (mkPin v .p) = mkPin v .p) :
    IsKBlockingPair (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ
      (mkPin v .p) (mkPin v .t) := by
  have hk1 : 1 ≤ k := by omega
  have hpr := pin_ranks φ hk v
  have htc := (pin_partner_cases hk1 hacc hpad v).2.1
  have hne : μ.val (mkPin v .p) ≠ mkPin v .t := by rw [hs]; intro h; cases h
  have hrt : (deg3kPi2Profile φ hk1).rank (mkPin v .t) (mkPin v .p) + k ≤
      (deg3kPi2Profile φ hk1).rank (mkPin v .t) (μ.val (mkPin v .t)) := by
    rcases htc with ht | ht | ht
    · rw [ht]; omega
    · have hinv := congrArg μ.val ht; rw [μ.property, hs] at hinv; cases hinv
    · rw [ht]; omega
  refine ⟨by simp [deg3kPi2Graph, listGraph, deg3kPi2Pref], hne, ?_, hrt⟩
  rw [hs]; omega

private theorem pinLocked_of_isKStable {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ) :
    PinLocked (fun v => decide (μ.val (mkPin v .p) = mkPin v .t)) μ := by
  have hk1 : 1 ≤ k := by omega
  have hpad := padsLockedP_of_isKStable hk1 hst
  intro v
  rcases (pin_partner_cases hk1 hst.1 hpad v).1 with hs | ht | hf
  · exact absurd (pin_bp_when_single hk hst.1 hpad hs) (hst.2 _ _)
  · simp [pinLockNode, ht]
  · have hne : (mkPin v .f : Deg3kPi2V φ k) ≠ mkPin v .t := by intro h; cases h
    simp [pinLockNode, hf, hne]

private theorem stage1b_lock_pins {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ₁ : Matching (Deg3kPi2V φ k)} (hacc : IsAcceptable (deg3kPi2Graph φ (by omega)) μ₁)
    (hpad : PadsLockedP (by omega : 1 ≤ k) μ₁) :
    ∃ (μ₂ : Matching (Deg3kPi2V φ k)) (x : Fin φ.numX → Bool),
      KReachable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ₁ μ₂ ∧
      PadsLockedP (by omega : 1 ≤ k) μ₂ ∧ PinLocked x μ₂ := by
  have hk1 : 1 ≤ k := by omega
  have hind : ∀ (S : Finset (Fin φ.numX)),
      ∃ μ : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₁ μ ∧
        PadsLockedP hk1 μ ∧
        (∀ v ∈ S, μ.val (mkPin v .p) = mkPin v .t ∨ μ.val (mkPin v .p) = mkPin v .f) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨μ₁, .refl, hpad, fun _ h => by simp at h⟩
    | @insert w S hw ih =>
      obtain ⟨μ, hr, hpad', hS⟩ := ih
      have hacc' := kReachable_isAcceptable_p hacc hr
      rcases (pin_partner_cases hk1 hacc' hpad' w).1 with hs | ht | hf
      · have hbp := pin_bp_when_single hk hacc' hpad' hs
        have hstep : KBlockingStep (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ
            (blockingMove μ ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1) := ⟨hacc', _, _, hbp, rfl⟩
        refine ⟨_, hr.tail hstep, padsLockedP_of_bm_nonpad hk1 hpad' (Sum.inr (w, .p)) (Sum.inr (w, .t)) hbp, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact Or.inl (bm_val_left _ _)
        · have hpr := pin_ranks φ hk v
          rcases hS v hvS with hvt | hvf
          · exact Or.inl (kReachable_preserves_top_k_edge
              (fun a b hab => (deg3kPi2Profile φ hk1).rank_pos a b hab)
              (by omega) (by omega) (.tail .refl hstep) hvt)
          · exact Or.inr (kReachable_preserves_top_k_edge
              (fun a b hab => (deg3kPi2Profile φ hk1).rank_pos a b hab)
              (by omega) (by omega) (.tail .refl hstep) hvf)
      · exact ⟨μ, hr, hpad', fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hvS; exact Or.inl ht; exact hS v hvS⟩
      · exact ⟨μ, hr, hpad', fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hvS; exact Or.inr hf; exact hS v hvS⟩
  obtain ⟨μ₂, hr, hpad₂, hall⟩ := hind Finset.univ
  refine ⟨μ₂, fun v => decide (μ₂.val (mkPin v .p) = mkPin v .t), hr, hpad₂, fun v => ?_⟩
  rcases hall v (Finset.mem_univ v) with ht | hf
  · simp [pinLockNode, ht]
  · have hne : (mkPin v .f : Deg3kPi2V φ k) ≠ mkPin v .t := by intro h; cases h
    simp [pinLockNode, hf, hne]

/- ==========================================================================
   Section 3: Soundness and non-convergence when not ForallExists
   ========================================================================== -/

private def s0Port0 (φ : QFormula) {k : ℕ} : DRClauseId (qToDR φ) → Deg3kPi2V φ k
  | Sum.inl c =>
      if h : c.val < 2 * φ.numX then
        mkPin ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then .t else .f)
      else mkBase (port3k0 (qToDR φ) (Sum.inl c))
  | Sum.inr y => mkBase (port3k0 (qToDR φ) (Sum.inr y))

private theorem s0_pref_eq (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (cl : DRClauseId (qToDR φ)) :
    deg3kPi2Pref φ k hk (mkBase (.s0 cl)) =
      [s0Port0 φ cl, mkBase (.mA cl)] ++
      privP (some (Sum.inl (.s0 cl))) (q1Idx k) ++
      [mkBase (.gA cl)] ++
      privP (some (Sum.inl (.s0 cl))) (q2Idx k) := by
  cases cl with
  | inl c =>
    simp only [s0Port0, deg3kPi2Pref]
    by_cases hc : c.val < 2 * φ.numX
    · simp [dif_pos hc]
    · simp [dif_neg hc, deg3kPref, priv3, privP, embedBase, List.map_append, List.map_map,
        Function.comp_def]
  | inr y =>
    simp [s0Port0, deg3kPi2Pref, deg3kPref, priv3, privP, embedBase, List.map_append, List.map_map,
      Function.comp_def]

private theorem partner_base_mem {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)} (hacc : IsAcceptable (deg3kPi2Graph φ hk) μ)
    (hpad : PadsLockedP hk μ) {u : NonPad3k (qToDR φ)}
    (hunch : deg3kPi2Pref φ k hk (mkBase u) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)).map embedBase) :
    μ.val (mkBase u) = mkBase u ∨
      ∃ w : NonPad3k (qToDR φ), μ.val (mkBase u) = mkBase w ∧
        mkN3 w ∈ deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u) := by
  rcases hacc (mkBase u) with hs | hadj
  · exact Or.inl hs
  · right
    change μ.val (mkBase u) ∈ deg3kPi2Pref φ k hk (mkBase u) at hadj
    rw [hunch, List.mem_map] at hadj
    rcases hadj with ⟨b, hb, hbeq⟩
    rcases b with w | ⟨o, p⟩
    · exact ⟨w, hbeq.symm, hb⟩
    · rcases partner_nonpad hk hpad (Sum.inl u) with ⟨w', hw'⟩
      rw [hw'] at hbeq
      cases o <;> simp [embedBase] at hbeq

private theorem rank_base_split (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {u w : NonPad3k (qToDR φ)}
    {pre post : List (Deg3kV (qToDR φ) k)}
    (hunch : deg3kPi2Pref φ k hk (mkBase u) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)).map embedBase)
    (hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u) = pre ++ mkN3 w :: post) :
    (deg3kPi2Profile φ hk).rank (mkBase u) (mkBase w) = pre.length + 1 := by
  have hsp' : deg3kPi2Pref φ k hk (mkBase u) =
      pre.map embedBase ++ mkBase w :: post.map embedBase := by
    rw [hunch, hsp, List.map_append, List.map_cons]; rfl
  rw [rank_of_split φ hk hsp', List.length_map]

private theorem rank_base_self (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {u : NonPad3k (qToDR φ)}
    (hunch : deg3kPi2Pref φ k hk (mkBase u) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)).map embedBase) :
    (deg3kPi2Profile φ hk).rank (mkBase u) (mkBase u) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)).length + 1 := by
  rw [rank_self_p, hunch, List.length_map]

private theorem adj_base_of_mem (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {u w : NonPad3k (qToDR φ)}
    (hunch : deg3kPi2Pref φ k hk (mkBase u) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)).map embedBase)
    (hmem : mkN3 w ∈ deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)) :
    (deg3kPi2Graph φ hk).Adj (mkBase u) (mkBase w) := by
  change mkBase w ∈ deg3kPi2Pref φ k hk (mkBase u)
  rw [hunch]; exact List.mem_map.mpr ⟨mkN3 w, hmem, rfl⟩

private def ChainClosedP {φ : QFormula} {k : ℕ} (μ : Matching (Deg3kPi2V φ k)) : Prop :=
  ∀ j : Fin (numTargets (qToDR φ)), μ.val (mkBase (.cy j)) = mkBase (.cx j)

private theorem numTargets_pos_p (φ : QFormula) : 0 < numTargets (qToDR φ) := by
  have := qToDR_clauses_pos φ; simp [numTargets]; omega

private theorem sound_r0_ne_y0 {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ) :
    μ.val (mkBase (.trig 0)) ≠ mkBase (.cy ⟨0, numTargets_pos_p φ⟩) := by
  have hk1 : 1 ≤ k := by omega
  have hpad := padsLockedP_of_isKStable hk1 hst
  intro heq
  set r0 : NonPad3k (qToDR φ) := .trig 0
  set r3 : NonPad3k (qToDR φ) := .trig 3
  set y0 : NonPad3k (qToDR φ) := .cy ⟨0, numTargets_pos_p φ⟩
  have hr0_r3 : (deg3kPi2Profile φ hk1).rank (mkBase r0) (mkBase r3) = k + 1 := by
    have hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 r0) =
        ([mkN3 (.trig 1)] ++ priv3 (some r0) (q1Idx k)) ++
        mkN3 r3 :: (priv3 (some r0) (q2Idx k) ++ [mkN3 y0] ++ priv3 none (q1Idx k)) := by
      simp [r0, r3, y0, deg3kPref, List.append_assoc]
    rw [rank_base_split φ hk1 rfl hsp]; simp [priv3, length_q1Idx hk]; omega
  have hr0_y0 : (deg3kPi2Profile φ hk1).rank (mkBase r0) (mkBase y0) = 2 * k + 1 := by
    have hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 r0) =
        ([mkN3 (.trig 1)] ++ priv3 (some r0) (q1Idx k) ++ [mkN3 r3] ++ priv3 (some r0) (q2Idx k)) ++
        mkN3 y0 :: priv3 none (q1Idx k) := by
      simp [r0, r3, y0, deg3kPref, List.append_assoc]
    rw [rank_base_split φ hk1 rfl hsp]; simp [priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have hr3_r0 : (deg3kPi2Profile φ hk1).rank (mkBase r3) (mkBase r0) = 1 :=
    rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [r3, r0, deg3kPref]; rfl)
  have hr3_r2 : (deg3kPi2Profile φ hk1).rank (mkBase r3) (mkBase (.trig 2)) = k + 1 := by
    have hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 r3) =
        ([mkN3 r0] ++ priv3 (some r3) (q1Idx k)) ++ mkN3 (.trig 2) :: priv3 (some r3) (q2Idx k) := by
      simp [r3, r0, deg3kPref, List.append_assoc]
    rw [rank_base_split φ hk1 rfl hsp]; simp [priv3, length_q1Idx hk]; omega
  have hr3_self : (deg3kPi2Profile φ hk1).rank (mkBase r3) (mkBase r3) = 2 * k + 1 := by
    rw [rank_base_self φ hk1 rfl]; simp [r3, deg3kPref, priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have hge3 : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase r3) (μ.val (mkBase r3)) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := r3) rfl with hs | ⟨w, hw, hmem⟩
    · rw [hs, hr3_self]; omega
    · simp only [r3, deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        priv3, List.mem_map] at hmem
      rcases hmem with ((h1 | ⟨_, _, h1⟩) | h2) | ⟨_, _, h2⟩
      · have hw0 : w = r0 := Sum.inl.inj h1; subst hw0
        have hinv := congrArg μ.val hw; rw [μ.property, heq] at hinv; dsimp [y0, r3] at hinv; cases hinv
      · cases h1
      · have hw2 : w = .trig 2 := Sum.inl.inj h2; subst hw2; rw [hw, hr3_r2]
      · cases h2
  have hadj : (deg3kPi2Graph φ hk1).Adj (mkBase r0) (mkBase r3) :=
    adj_base_of_mem φ hk1 rfl (by simp [r0, r3, deg3kPref])
  exact hst.2 (mkBase r0) (mkBase r3) ⟨hadj, (by rw [heq]; intro h; dsimp [y0, r3] at h; cases h), (by rw [heq, hr0_r3, hr0_y0]; omega), (by omega)⟩

private theorem cy_cx_ranks (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) (j : Fin (numTargets (qToDR φ))) :
    let hk1 : 1 ≤ k := by omega
    let P := deg3kPi2Profile φ hk1
    let prev : NonPad3k (qToDR φ) :=
      if j.val = 0 then .trig 0 else .cx ⟨j.val - 1, by omega⟩
    P.rank (mkBase (.cy j)) (mkBase prev) = 1 ∧
    P.rank (mkBase (.cy j)) (mkBase (.cx j)) = k + 1 ∧
    P.rank (mkBase (.cy j)) (mkBase (.cy j)) = 2 * k + 1 ∧
    P.rank (mkBase (.cx j)) (mkBase (.cy j)) = 1 ∧
    P.rank (mkBase (.cx j)) (mkBase (targetToNonPad (finToTarget (qToDR φ) j))) = k + 1 ∧
    (∀ h : j.val + 1 < numTargets (qToDR φ),
      P.rank (mkBase (.cx j)) (mkBase (.cy ⟨j.val + 1, h⟩)) = k + 2) ∧
    2 * k + 1 ≤ P.rank (mkBase (.cx j)) (mkBase (.cx j)) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · have hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 (.cy j)) =
        ([mkN3 (if j.val = 0 then .trig 0 else .cx ⟨j.val - 1, by omega⟩)] ++
          priv3 (some (.cy j)) (q1Idx k)) ++
        mkN3 (.cx j) :: priv3 (some (.cy j)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [rank_base_split φ hk1 rfl hsp]; simp [priv3, length_q1Idx hk]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3, length_q1Idx hk, length_q2Idx hk]; omega
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · by_cases hlt : j.val + 1 < numTargets (qToDR φ)
    · have hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 (.cx j)) =
          ([mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k)) ++
          mkN3 (targetToNonPad (finToTarget (qToDR φ) j)) ::
            (mkN3 (.cy ⟨j.val + 1, hlt⟩) :: priv3 (some (.cx j)) (q2Idx k)) := by
        simp [deg3kPref, hlt, List.append_assoc]
      rw [rank_base_split φ hk1 rfl hsp]; simp [priv3, length_q1Idx hk]; omega
    · have hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 (.cx j)) =
          ([mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k)) ++
          mkN3 (targetToNonPad (finToTarget (qToDR φ) j)) :: priv3 (some (.cx j)) (q2Idx k) := by
        simp [deg3kPref, hlt, List.append_assoc]
      rw [rank_base_split φ hk1 rfl hsp]; simp [priv3, length_q1Idx hk]; omega
  · intro hlt
    have hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 (.cx j)) =
        ([mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k) ++
          [mkN3 (targetToNonPad (finToTarget (qToDR φ) j))]) ++
        mkN3 (.cy ⟨j.val + 1, hlt⟩) :: priv3 (some (.cx j)) (q2Idx k) := by
      simp [deg3kPref, hlt, List.append_assoc]
    rw [rank_base_split φ hk1 rfl hsp]; simp [priv3, length_q1Idx hk]; omega
  · rw [rank_base_self φ hk1 rfl]
    by_cases hlt : j.val + 1 < numTargets (qToDR φ) <;>
      simp [deg3kPref, hlt, priv3, length_q1Idx hk, length_q2Idx hk] <;> omega

private theorem sound_chain_closed {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ) :
    ChainClosedP μ := by
  have hk1 : 1 ≤ k := by omega
  have hpad := padsLockedP_of_isKStable hk1 hst
  have hrec : ∀ n : ℕ, ∀ hn : n < numTargets (qToDR φ),
      μ.val (mkBase (.cy ⟨n, hn⟩)) = mkBase (.cx ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      set j : Fin (numTargets (qToDR φ)) := ⟨0, hn⟩
      have hr := cy_cx_ranks φ hk j
      have hne0 := sound_r0_ne_y0 hk hst
      rcases partner_base_mem hk1 hst.1 hpad (u := .cy j) rfl with hs | ⟨w, hw, hmem⟩
      · have hge_cx : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (.cx j)) (μ.val (mkBase (.cx j))) := by
          rcases partner_base_mem hk1 hst.1 hpad (u := .cx j) rfl with hsc | ⟨w, hw, hmemc⟩
          · rw [hsc]; omega
          · by_cases hlt : j.val + 1 < numTargets (qToDR φ)
            · simp only [deg3kPref, hlt, dite_true, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false, priv3, List.mem_map] at hmemc
              rcases hmemc with (((h1 | ⟨_, _, h1⟩) | (h2 | h3)) | ⟨_, _, h4⟩)
              · have hwj : w = .cy j := Sum.inl.inj h1; subst hwj
                have hinv := congrArg μ.val hw; rw [μ.property, hs] at hinv; cases hinv
              · cases h1
              · have hwt := Sum.inl.inj h2; subst hwt; rw [hw]; omega
              · have hwy := Sum.inl.inj h3; subst hwy; rw [hw, hr.2.2.2.2.2.1 hlt]; omega
              · cases h4
            · simp only [deg3kPref, hlt, dite_false, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false, priv3, List.mem_map] at hmemc
              rcases hmemc with (((h1 | ⟨_, _, h1⟩) | h2) | ⟨_, _, h4⟩)
              · have hwj : w = .cy j := Sum.inl.inj h1; subst hwj
                have hinv := congrArg μ.val hw; rw [μ.property, hs] at hinv; cases hinv
              · cases h1
              · have hwt := Sum.inl.inj h2; subst hwt; rw [hw]; omega
              · cases h4
        have hadj : (deg3kPi2Graph φ hk1).Adj (mkBase (.cy j)) (mkBase (.cx j)) :=
          adj_base_of_mem φ hk1 rfl (by simp [deg3kPref])
        exact False.elim (hst.2 (mkBase (.cy j)) (mkBase (.cx j)) ⟨hadj, (by rw [hs]; intro h; cases h), (by rw [hs]; omega), (by omega)⟩)
      · simp only [deg3kPref, j, ite_true, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, priv3, List.mem_map] at hmem
        rcases hmem with ((h1 | ⟨_, _, h1⟩) | h2) | ⟨_, _, h2⟩
        · have hw0 : w = .trig 0 := Sum.inl.inj h1; subst hw0
          have hinv := congrArg μ.val hw; rw [μ.property] at hinv; exact absurd hinv.symm hne0
        · cases h1
        · have hwx : w = .cx j := Sum.inl.inj h2; subst hwx; exact hw
        · cases h2
    | succ m ih =>
      intro hn
      set j : Fin (numTargets (qToDR φ)) := ⟨m + 1, hn⟩
      have hm_lt : m < numTargets (qToDR φ) := by omega
      have hprev : μ.val (mkBase (.cx ⟨m, hm_lt⟩)) = mkBase (.cy ⟨m, hm_lt⟩) := by
        have := congrArg μ.val (ih hm_lt); rw [μ.property] at this; exact this.symm
      have hr := cy_cx_ranks φ hk j
      rcases partner_base_mem hk1 hst.1 hpad (u := .cy j) rfl with hs | ⟨w, hw, hmem⟩
      · have hge_cx : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (.cx j)) (μ.val (mkBase (.cx j))) := by
          rcases partner_base_mem hk1 hst.1 hpad (u := .cx j) rfl with hsc | ⟨w, hw, hmemc⟩
          · rw [hsc]; omega
          · by_cases hlt : j.val + 1 < numTargets (qToDR φ)
            · simp only [deg3kPref, hlt, dite_true, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false, priv3, List.mem_map] at hmemc
              rcases hmemc with (((h1 | ⟨_, _, h1⟩) | (h2 | h3)) | ⟨_, _, h4⟩)
              · have hwj : w = .cy j := Sum.inl.inj h1; subst hwj
                have hinv := congrArg μ.val hw; rw [μ.property, hs] at hinv; cases hinv
              · cases h1
              · have hwt := Sum.inl.inj h2; subst hwt; rw [hw]; omega
              · have hwy := Sum.inl.inj h3; subst hwy; rw [hw, hr.2.2.2.2.2.1 hlt]; omega
              · cases h4
            · simp only [deg3kPref, hlt, dite_false, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false, priv3, List.mem_map] at hmemc
              rcases hmemc with (((h1 | ⟨_, _, h1⟩) | h2) | ⟨_, _, h4⟩)
              · have hwj : w = .cy j := Sum.inl.inj h1; subst hwj
                have hinv := congrArg μ.val hw; rw [μ.property, hs] at hinv; cases hinv
              · cases h1
              · have hwt := Sum.inl.inj h2; subst hwt; rw [hw]; omega
              · cases h4
        have hadj : (deg3kPi2Graph φ hk1).Adj (mkBase (.cy j)) (mkBase (.cx j)) :=
          adj_base_of_mem φ hk1 rfl (by simp [deg3kPref])
        exact False.elim (hst.2 (mkBase (.cy j)) (mkBase (.cx j)) ⟨hadj, (by rw [hs]; intro h; cases h), (by rw [hs]; omega), (by omega)⟩)
      · simp only [deg3kPref, j, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
        rcases hmem with ((h1 | ⟨_, _, h1⟩) | h2) | ⟨_, _, h2⟩
        · have hw0 : w = .cx ⟨m, hm_lt⟩ := Sum.inl.inj h1; subst hw0
          have hinv := congrArg μ.val hw; rw [μ.property, hprev] at hinv
          have : m + 1 = m := congrArg Fin.val (NonPad3k.cy.inj (Sum.inl.inj (Sum.inl.inj hinv)))
          omega
        · cases h1
        · have hwx : w = .cx j := Sum.inl.inj h2; subst hwx; exact hw
        · cases h2
  intro j; exact hrec j.val j.isLt

private theorem sound_cln_ne_target {φ : QFormula} {k : ℕ}
    {μ : Matching (Deg3kPi2V φ k)} (hcc : ChainClosedP μ) (t : Target3k (qToDR φ)) :
    μ.val (mkBase (targetToNonPad t)) ≠ mkBase (clnOf t) := by
  intro heq
  have h1 := hcc (targetToFin (qToDR φ) t)
  have h2 := congrArg μ.val heq
  rw [μ.property] at h2
  have h3 := congrArg μ.val h1
  rw [μ.property] at h3
  have h2' : μ.val (mkBase (.cx (targetToFin (qToDR φ) t))) = mkBase (targetToNonPad t) := h2.symm
  rw [← h3] at h2'; cases t <;> cases h2'

private theorem c3r_ranks (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    let hk1 : 1 ≤ k := by omega
    let P := deg3kPi2Profile φ hk1
    let c0 : Deg3kPi2V φ k := mkBase (.cyc 0)
    let c1 : Deg3kPi2V φ k := mkBase (.cyc 1)
    let c2 : Deg3kPi2V φ k := mkBase (.cyc 2)
    let r0 : Deg3kPi2V φ k := mkBase (.trig 0)
    let r1 : Deg3kPi2V φ k := mkBase (.trig 1)
    let r2 : Deg3kPi2V φ k := mkBase (.trig 2)
    let r3 : Deg3kPi2V φ k := mkBase (.trig 3)
    let inv : Deg3kPi2V φ k := mkBase .inv
    let tl : Deg3kPi2V φ k := mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))
    (P.rank c0 r2 = 1 ∧ P.rank c0 c1 = 2 ∧ P.rank c0 inv = 3 ∧ P.rank c0 c2 = k + 2 ∧ P.rank c0 c0 = 2 * k + 2) ∧
    (P.rank c1 c2 = 1 ∧ P.rank c1 c0 = k + 1 ∧ P.rank c1 r1 = k + 2 ∧ P.rank c1 c1 = 2 * k + 2) ∧
    (P.rank c2 c0 = 1 ∧ P.rank c2 c1 = k + 1 ∧ P.rank c2 c2 = 2 * k + 1) ∧
    (P.rank inv tl = 1 ∧ P.rank inv c0 = k + 1 ∧ P.rank inv inv = 2 * k + 1) ∧
    (P.rank r0 r1 = 1 ∧ P.rank r0 r3 = k + 1 ∧ P.rank r0 (mkBase (.cy ⟨0, numTargets_pos_p φ⟩)) = 2 * k + 1 ∧ P.rank r0 r0 = 3 * k + 1) ∧
    (P.rank r1 c1 = 1 ∧ P.rank r1 r0 = k + 1 ∧ P.rank r1 r1 = 2 * k + 1) ∧
    (P.rank r2 r3 = 1 ∧ P.rank r2 c0 = k + 1 ∧ P.rank r2 r2 = 2 * k + 1) ∧
    (P.rank r3 r0 = 1 ∧ P.rank r3 r2 = k + 1 ∧ P.rank r3 r3 = 2 * k + 1) := by
  have hk1 : 1 ≤ k := by omega
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk; have hq1s := length_q1sIdx hk
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · exact rank_base_split φ hk1 rfl (pre := [mkN3 (.trig 2)]) (post := _) (by simp [deg3kPref]; rfl)
  · exact rank_base_split φ hk1 rfl (pre := [mkN3 (.trig 2), mkN3 (.cyc 1)]) (post := _) (by simp [deg3kPref]; rfl)
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.trig 2), mkN3 (.cyc 1), mkN3 .inv] ++ priv3 (some (.cyc 0)) (q1sIdx k))
      (post := priv3 (some (.cyc 0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.cyc 2)] ++ priv3 (some (.cyc 1)) (q1Idx k))
      (post := mkN3 (.trig 1) :: priv3 (some (.cyc 1)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.cyc 2)] ++ priv3 (some (.cyc 1)) (q1Idx k) ++ [mkN3 (.cyc 0)])
      (post := priv3 (some (.cyc 1)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.cyc 0)] ++ priv3 (some (.cyc 2)) (q1Idx k))
      (post := priv3 (some (.cyc 2)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))] ++ priv3 (some .inv) (q1Idx k))
      (post := priv3 (some .inv) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.trig 1)] ++ priv3 (some (.trig 0)) (q1Idx k))
      (post := priv3 (some (.trig 0)) (q2Idx k) ++ [mkN3 (.cy ⟨0, numTargets_pos_p φ⟩)] ++ priv3 none (q1Idx k))
      (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.trig 1)] ++ priv3 (some (.trig 0)) (q1Idx k) ++ [mkN3 (.trig 3)] ++ priv3 (some (.trig 0)) (q2Idx k))
      (post := priv3 none (q1Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.cyc 1)] ++ priv3 (some (.trig 1)) (q1Idx k))
      (post := priv3 (some (.trig 1)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.trig 3)] ++ priv3 (some (.trig 2)) (q1Idx k))
      (post := priv3 (some (.trig 2)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.trig 0)] ++ priv3 (some (.trig 3)) (q1Idx k))
      (post := priv3 (some (.trig 3)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega

private theorem sound_cyc0_inv {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ) :
    μ.val (mkBase (.cyc 0)) = mkBase .inv := by
  have hk1 : 1 ≤ k := by omega
  have hpad := padsLockedP_of_isKStable hk1 hst
  have hne0 := sound_r0_ne_y0 hk hst
  obtain ⟨hc0, hc1, hc2, hinv, hr0, hr1, hr2, hr3⟩ := c3r_ranks φ hk
  have hp_c0 : μ.val (mkBase (.cyc 0)) = mkBase (.cyc 0) ∨ μ.val (mkBase (.cyc 0)) = mkBase (.trig 2) ∨
      μ.val (mkBase (.cyc 0)) = mkBase (.cyc 1) ∨ μ.val (mkBase (.cyc 0)) = mkBase .inv ∨
      μ.val (mkBase (.cyc 0)) = mkBase (.cyc 2) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := .cyc 0) rfl with h | ⟨w, hw, hmem⟩
    · exact Or.inl h
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with ((((h | h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · exact Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · exact Or.inr (Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h))))))
      · cases h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hw.trans (congrArg mkBase (Sum.inl.inj h))))))
      · cases h
  have hp_c1 : μ.val (mkBase (.cyc 1)) = mkBase (.cyc 1) ∨ μ.val (mkBase (.cyc 1)) = mkBase (.cyc 2) ∨
      μ.val (mkBase (.cyc 1)) = mkBase (.cyc 0) ∨ μ.val (mkBase (.cyc 1)) = mkBase (.trig 1) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := .cyc 1) rfl with h | ⟨w, hw, hmem⟩
    · exact Or.inl h
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with (((h | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
      · exact Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
      · exact Or.inr (Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h)))))
      · exact Or.inr (Or.inr (Or.inr (hw.trans (congrArg mkBase (Sum.inl.inj h)))))
      · cases h
  have hp_c2 : μ.val (mkBase (.cyc 2)) = mkBase (.cyc 2) ∨ μ.val (mkBase (.cyc 2)) = mkBase (.cyc 0) ∨
      μ.val (mkBase (.cyc 2)) = mkBase (.cyc 1) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := .cyc 2) rfl with h | ⟨w, hw, hmem⟩
    · exact Or.inl h
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · exact Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
      · exact Or.inr (Or.inr (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
  have hp_r0 : μ.val (mkBase (.trig 0)) = mkBase (.trig 0) ∨ μ.val (mkBase (.trig 0)) = mkBase (.trig 1) ∨
      μ.val (mkBase (.trig 0)) = mkBase (.trig 3) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := .trig 0) rfl with h | ⟨w, hw, hmem⟩
    · exact Or.inl h
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with (((((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · exact Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
      · exact Or.inr (Or.inr (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
      · exact absurd (hw.trans (congrArg mkBase (Sum.inl.inj h))) hne0
      · cases h
  have hp_r1 : μ.val (mkBase (.trig 1)) = mkBase (.trig 1) ∨ μ.val (mkBase (.trig 1)) = mkBase (.cyc 1) ∨
      μ.val (mkBase (.trig 1)) = mkBase (.trig 0) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := .trig 1) rfl with h | ⟨w, hw, hmem⟩
    · exact Or.inl h
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · exact Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
      · exact Or.inr (Or.inr (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
  have hp_r2 : μ.val (mkBase (.trig 2)) = mkBase (.trig 2) ∨ μ.val (mkBase (.trig 2)) = mkBase (.trig 3) ∨
      μ.val (mkBase (.trig 2)) = mkBase (.cyc 0) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := .trig 2) rfl with h | ⟨w, hw, hmem⟩
    · exact Or.inl h
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · exact Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
      · exact Or.inr (Or.inr (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
  have hp_r3 : μ.val (mkBase (.trig 3)) = mkBase (.trig 3) ∨ μ.val (mkBase (.trig 3)) = mkBase (.trig 0) ∨
      μ.val (mkBase (.trig 3)) = mkBase (.trig 2) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := .trig 3) rfl with h | ⟨w, hw, hmem⟩
    · exact Or.inl h
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · exact Or.inr (Or.inl (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
      · exact Or.inr (Or.inr (hw.trans (congrArg mkBase (Sum.inl.inj h))))
      · cases h
  have sym : ∀ {a b : Deg3kPi2V φ k}, μ.val a = b → μ.val b = a := fun h => by rw [← h, μ.property]
  -- Step 1: μ(c1) ≠ r1
  have hc1_ne_r1 : μ.val (mkBase (.cyc 1)) ≠ mkBase (.trig 1) := by
    intro h1
    rcases hp_c2 with h2 | h2 | h2
    · exact hst.2 (mkBase (.cyc 1)) (mkBase (.cyc 2))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h1]; intro h; cases h),
         (by rw [h1]; omega), (by rw [h2]; omega)⟩
    · have h0 := sym h2
      rcases hp_r0 with h0r | h0r | h0r
      · rcases hp_r3 with h3 | h3 | h3
        · exact hst.2 (mkBase (.trig 0)) (mkBase (.trig 3))
            ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h0r]; intro h; cases h),
             (by rw [h0r]; omega), (by rw [h3]; omega)⟩
        · have := sym h3; rw [h0r] at this; cases this
        · exact hst.2 (mkBase (.trig 0)) (mkBase (.trig 3))
            ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h0r]; intro h; cases h),
             (by rw [h0r]; omega), (by rw [h3]; omega)⟩
      · have := sym h0r; rw [sym h1] at this; cases this
      · rcases hp_r2 with h2r | h2r | h2r
        · exact hst.2 (mkBase (.trig 2)) (mkBase (.cyc 0))
            ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h2r]; intro h; cases h),
             (by rw [h2r]; omega), (by rw [h0]; omega)⟩
        · have := sym h2r; rw [sym h0r] at this; cases this
        · have := sym h2r; rw [h0] at this; cases this
    · have := sym h2; rw [h1] at this; cases this
  have hc0_ne_r2 : μ.val (mkBase (.cyc 0)) ≠ mkBase (.trig 2) := by
    intro h0
    have h2 := sym h0
    rcases hp_r3 with h3 | h3 | h3
    · exact hst.2 (mkBase (.trig 2)) (mkBase (.trig 3))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h2]; intro h; cases h),
         (by rw [h2]; omega), (by rw [h3]; omega)⟩
    · have h0r := sym h3
      rcases hp_r1 with h1r | h1r | h1r
      · exact hst.2 (mkBase (.trig 0)) (mkBase (.trig 1))
          ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h0r]; intro h; cases h),
           (by rw [h0r]; omega), (by rw [h1r]; omega)⟩
      · exact hc1_ne_r1 (sym h1r)
      · have := sym h1r; rw [h0r] at this; cases this
    · have := sym h3; rw [h2] at this; cases this
  rcases hp_c0 with h0 | h0 | h0 | h0 | h0
  · rcases hp_c2 with h2 | h2 | h2
    · exact False.elim (hst.2 (mkBase (.cyc 2)) (mkBase (.cyc 0))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h2]; intro h; cases h),
         (by rw [h2]; omega), (by rw [h0]; omega)⟩)
    · have := sym h2; rw [h0] at this; cases this
    · exact False.elim (hst.2 (mkBase (.cyc 2)) (mkBase (.cyc 0))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h2]; intro h; cases h),
         (by rw [h2]; omega), (by rw [h0]; omega)⟩)
  · exact absurd h0 hc0_ne_r2
  · have h1 := sym h0
    rcases hp_c2 with h2 | h2 | h2
    · exact False.elim (hst.2 (mkBase (.cyc 1)) (mkBase (.cyc 2))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h1]; intro h; cases h),
         (by rw [h1]; omega), (by rw [h2]; omega)⟩)
    · have := sym h2; rw [h0] at this; cases this
    · have := sym h2; rw [h1] at this; cases this
  · exact h0
  · have h2 := sym h0
    rcases hp_c1 with h1 | h1 | h1 | h1
    · exact False.elim (hst.2 (mkBase (.cyc 0)) (mkBase (.cyc 1))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [h0]; intro h; cases h),
         (by rw [h0]; omega), (by rw [h1]; omega)⟩)
    · have := sym h1; rw [h2] at this; cases this
    · have := sym h1; rw [h0] at this; cases this
    · exact absurd h1 hc1_ne_r1

private theorem sound_toutLast {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ) :
    μ.val (mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))) =
      mkBase (tgLast3k (qToDR φ) (qToDR_clauses_pos φ)) := by
  have hk1 : 1 ≤ k := by omega
  have hm := qToDR_clauses_pos φ
  have hpad := padsLockedP_of_isKStable hk1 hst
  have hcc := sound_chain_closed hk hst
  have hinv_c0 : μ.val (mkBase .inv) = mkBase (.cyc 0) := by
    have := congrArg μ.val (sound_cyc0_inv hk hst); rw [μ.property] at this; exact this.symm
  obtain ⟨_, _, _, hinv, _, _, _, _⟩ := c3r_ranks φ hk
  set tlast : Fin (numGates (qToDR φ)) := ⟨numGates (qToDR φ) - 1, by simp [numGates, numCl]; omega⟩
  have hnot_lt : ¬ (tlast.val + 1 < numGates (qToDR φ)) := by simp [tlast, numGates, numCl]; omega
  have hr_tl_inv : (deg3kPi2Profile φ hk1).rank (mkBase (.tout tlast)) (mkBase .inv) = k + 2 := by
    have hsp : deg3kPref (qToDR φ) hm k hk1 (mkN3 (.tout tlast)) =
        ([mkN3 (clnOf (.tout tlast))] ++ priv3 (some (.tout tlast)) (q1Idx k) ++ [mkN3 (.tg tlast)]) ++
        mkN3 .inv :: priv3 (some (.tout tlast)) (q2Idx k) := by
      simp [deg3kPref, hnot_lt, List.append_assoc]
    rw [rank_base_split φ hk1 rfl hsp]; simp [priv3, length_q1Idx hk]; omega
  have hr_tl_self : (deg3kPi2Profile φ hk1).rank (mkBase (.tout tlast)) (mkBase (.tout tlast)) = 2 * k + 2 := by
    rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, hnot_lt, priv3, length_q1Idx hk, length_q2Idx hk]; omega
  rcases partner_base_mem hk1 hst.1 hpad (u := .tout tlast) rfl with hs | ⟨w, hw, hmem⟩
  · have hadj : (deg3kPi2Graph φ hk1).Adj (mkBase .inv) (mkBase (.tout tlast)) :=
      adj_base_of_mem φ hk1 rfl (by simp [deg3kPref, toutLast3k, tlast])
    exact False.elim (hst.2 (mkBase .inv) (mkBase (.tout tlast))
      ⟨hadj, (by rw [hinv_c0]; intro h; cases h),
       (by rw [hinv_c0]; change (deg3kPi2Profile φ hk1).rank (mkBase .inv) (mkBase (toutLast3k (qToDR φ) hm)) + k ≤ _; omega),
       (by rw [hs, hr_tl_inv, hr_tl_self]; omega)⟩)
  · simp only [deg3kPref, hnot_lt, dite_false, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, priv3, List.mem_map] at hmem
    rcases hmem with (((h | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
    · have hwc : w = clnOf (.tout tlast) := Sum.inl.inj h; subst hwc
      exact absurd hw (sound_cln_ne_target hcc (.tout tlast))
    · cases h
    · have hwt : w = .tg tlast := Sum.inl.inj h; subst hwt; exact hw
    · have hwi : w = .inv := Sum.inl.inj h; subst hwi
      have := congrArg μ.val hw; rw [μ.property, hinv_c0] at this; cases this
    · cases h

private theorem andChain_sound {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ) :
    ∀ cl : DRClauseId (qToDR φ), μ.val (mkBase (.e cl)) = mkBase (gOut3k cl) := by
  have hk1 : 1 ≤ k := by omega
  have hm := qToDR_clauses_pos φ
  have hpad := padsLockedP_of_isKStable hk1 hst
  have hcc := sound_chain_closed hk hst
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  have hr_tg : ∀ t : Fin (numGates (qToDR φ)),
      (deg3kPi2Profile φ hk1).rank (mkBase (.tg t)) (mkBase (chainOut3k (qToDR φ) hm t)) = 1 ∧
      (deg3kPi2Profile φ hk1).rank (mkBase (.tg t)) (mkBase (.e (finToCl (qToDR φ) ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩))) = 2 ∧
      (deg3kPi2Profile φ hk1).rank (mkBase (.tg t)) (mkBase (.tout t)) = k + 2 := by
    intro t; refine ⟨?_, ?_, ?_⟩
    · exact rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
    · exact rank_base_split φ hk1 rfl (pre := [mkN3 (chainOut3k (qToDR φ) hm t)]) (post := _) (by simp [deg3kPref]; rfl)
    · rw [rank_base_split φ hk1 rfl
        (pre := [mkN3 (chainOut3k (qToDR φ) hm t),
                 mkN3 (.e (finToCl (qToDR φ) ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩))] ++
                priv3 (some (.tg t)) (q1Idx k))
        (post := priv3 (some (.tg t)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp [priv3]; omega
  have he_of_parent : ∀ (cl : DRClauseId (qToDR φ)) (t : Fin (numGates (qToDR φ))),
      parentE3k (qToDR φ) hm cl = .tg t →
      μ.val (mkBase (.tg t)) = mkBase (.tout t) →
      (deg3kPi2Profile φ hk1).rank (mkBase (.tg t)) (mkBase (.e cl)) ≤ 2 →
      μ.val (mkBase (.e cl)) = mkBase (gOut3k cl) := by
    intro cl t hpar htg hrtg
    have hre_p : (deg3kPi2Profile φ hk1).rank (mkBase (.e cl)) (mkBase (.tg t)) = k + 1 := by
      rw [← hpar, rank_base_split φ hk1 rfl
        (pre := [mkN3 (clnOf (.e cl))] ++ priv3 (some (.e cl)) (q1Idx k))
        (post := mkN3 (gOut3k cl) :: priv3 (some (.e cl)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp [priv3]; omega
    have hre_s : (deg3kPi2Profile φ hk1).rank (mkBase (.e cl)) (mkBase (.e cl)) = 2 * k + 2 := by
      rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
    rcases partner_base_mem hk1 hst.1 hpad (u := .e cl) rfl with hs | ⟨w, hw, hmem⟩
    · have hadj : (deg3kPi2Graph φ hk1).Adj (mkBase (.tg t)) (mkBase (.e cl)) :=
        (deg3kPi2Graph φ hk1).symm (adj_base_of_mem φ hk1 rfl (by rw [← hpar]; simp [deg3kPref]))
      exact False.elim (hst.2 (mkBase (.tg t)) (mkBase (.e cl))
        ⟨hadj, (by rw [htg]; intro h; cases h), (by rw [htg, (hr_tg t).2.2]; omega),
         (by rw [hs, hre_p, hre_s]; omega)⟩)
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with (((h | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
      · exact absurd (hw.trans (congrArg mkBase (Sum.inl.inj h))) (sound_cln_ne_target hcc (.e cl))
      · cases h
      · have hw' : μ.val (mkBase (.e cl)) = mkBase (.tg t) := by
          rw [hw, Sum.inl.inj h, hpar]
        have := congrArg μ.val hw'; rw [μ.property, htg] at this; cases this
      · exact hw.trans (congrArg mkBase (Sum.inl.inj h))
      · cases h
  -- Downward induction on `d`: `t = numGates - 1 - d` satisfies `μ(tout t) = tg t`.
  have htout : ∀ d : ℕ, ∀ hd : d < numGates (qToDR φ),
      μ.val (mkBase (.tout ⟨numGates (qToDR φ) - 1 - d, by omega⟩)) =
        mkBase (.tg ⟨numGates (qToDR φ) - 1 - d, by omega⟩) := by
    intro d
    induction d with
    | zero =>
      intro hd; simpa [toutLast3k, tgLast3k] using sound_toutLast hk hst
    | succ d ih =>
      intro hd
      set s : Fin (numGates (qToDR φ)) := ⟨numGates (qToDR φ) - 1 - (d + 1), by omega⟩
      set s1 : Fin (numGates (qToDR φ)) := ⟨numGates (qToDR φ) - 1 - d, by omega⟩
      have hlt : s.val + 1 < numGates (qToDR φ) := by simp [s]; omega
      have hs1_eq : (⟨s.val + 1, hlt⟩ : Fin (numGates (qToDR φ))) = s1 := by ext; simp [s, s1]; omega
      have htg1 : μ.val (mkBase (.tg s1)) = mkBase (.tout s1) := by
        have := congrArg μ.val (ih (by omega)); rw [μ.property] at this; exact this.symm
      have hco : chainOut3k (qToDR φ) hm s1 = .tout s := by
        have hpos : s1.val ≠ 0 := by simp [s1]; omega
        simp [chainOut3k, hpos]; ext; simp [s, s1]; omega
      have hr_ts_tg1 : (deg3kPi2Profile φ hk1).rank (mkBase (.tout s)) (mkBase (.tg s1)) = k + 1 := by
        rw [← hs1_eq, rank_base_split φ hk1 rfl
          (pre := [mkN3 (clnOf (.tout s))] ++ priv3 (some (.tout s)) (q1Idx k))
          (post := mkN3 (.tg s) :: priv3 (some (.tout s)) (q2Idx k)) (by simp [deg3kPref, hlt, List.append_assoc])]
        simp [priv3]; omega
      have hr_ts_self : (deg3kPi2Profile φ hk1).rank (mkBase (.tout s)) (mkBase (.tout s)) = 2 * k + 2 := by
        rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, hlt, priv3]; omega
      rcases partner_base_mem hk1 hst.1 hpad (u := .tout s) rfl with hs | ⟨w, hw, hmem⟩
      · have hadj : (deg3kPi2Graph φ hk1).Adj (mkBase (.tg s1)) (mkBase (.tout s)) :=
          adj_base_of_mem φ hk1 rfl (by rw [← hco]; simp [deg3kPref])
        exact False.elim (hst.2 (mkBase (.tg s1)) (mkBase (.tout s))
          ⟨hadj, (by rw [htg1]; intro h; have := NonPad3k.tout.inj (Sum.inl.inj (Sum.inl.inj h)); simp [s, s1] at this; omega),
           (by rw [htg1, ← hco, (hr_tg s1).1, (hr_tg s1).2.2]; omega),
           (by rw [hs, hr_ts_tg1, hr_ts_self]; omega)⟩)
      · simp only [deg3kPref, hlt, dite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          priv3, List.mem_map] at hmem
        rcases hmem with (((h | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
        · exact absurd (hw.trans (congrArg mkBase (Sum.inl.inj h))) (sound_cln_ne_target hcc (.tout s))
        · cases h
        · have hw' : μ.val (mkBase (.tout s)) = mkBase (.tg s1) := by
            rw [hw, Sum.inl.inj h, hs1_eq]
          have := congrArg μ.val hw'; rw [μ.property, htg1] at this
          have := NonPad3k.tout.inj (Sum.inl.inj (Sum.inl.inj this)); simp [s, s1] at this; omega
        · exact hw.trans (congrArg mkBase (Sum.inl.inj h))
        · cases h
  have hall_tg : ∀ t : Fin (numGates (qToDR φ)), μ.val (mkBase (.tg t)) = mkBase (.tout t) := by
    intro t
    have h1 := htout (numGates (qToDR φ) - 1 - t.val) (by omega)
    have hidx : (⟨numGates (qToDR φ) - 1 - (numGates (qToDR φ) - 1 - t.val), by omega⟩ : Fin (numGates (qToDR φ))) = t := by
      ext; dsimp; omega
    rw [hidx] at h1
    have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
  intro cl
  have hcl_eq : finToCl (qToDR φ) (clToFin (qToDR φ) cl) = cl := by
    rcases cl with c | ⟨c, j⟩
    · simp [clToFin, finToCl, c.isLt]
    · simp only [clToFin, finToCl, occToFin]
      have hnot : ¬ ((qToDR φ).clauses.length + (3 * c.val + j.val) < (qToDR φ).clauses.length) := by omega
      rw [dif_neg hnot]; congr 1
      apply Prod.ext <;> (ext; simp [finToOcc]; try omega)
  set idx := clToFin (qToDR φ) cl
  by_cases h0 : idx.val = 0
  · set t0 : Fin (numGates (qToDR φ)) := ⟨0, by simp [numGates, numCl]; omega⟩
    have hpar : parentE3k (qToDR φ) hm cl = .tg t0 := by simp [parentE3k, idx, h0, t0]
    have hco : chainOut3k (qToDR φ) hm t0 = .e cl := by
      simp only [chainOut3k, t0, ↓reduceIte]; congr 1
      have : (⟨0, by simp [numCl]; omega⟩ : Fin (numCl (qToDR φ))) = idx := by ext; exact h0.symm
      rw [this]; exact hcl_eq
    exact he_of_parent cl t0 hpar (hall_tg t0) (by rw [← hco, (hr_tg t0).1]; omega)
  · set t : Fin (numGates (qToDR φ)) := ⟨idx.val - 1, by have := idx.isLt; simp [numGates, numCl] at this ⊢; omega⟩
    have hpar : parentE3k (qToDR φ) hm cl = .tg t := by simp [parentE3k, idx, h0, t]
    have he_eq : finToCl (qToDR φ) ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩ = cl := by
      have : (⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩ : Fin (numCl (qToDR φ))) = idx := by
        ext; simp [t]; omega
      rw [this]; exact hcl_eq
    exact he_of_parent cl t hpar (hall_tg t) (by rw [← he_eq, (hr_tg t).2.1])

private theorem twoOr_sound {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ)
    (cl : DRClauseId (qToDR φ))
    (hg : μ.val (mkBase (.gA cl)) =
      mkBase (match cl with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y))) :
    μ.val (mkBase (.s0 cl)) = s0Port0 φ cl ∨
      μ.val (mkBase (.s1 cl)) = mkBase (port3k1 (qToDR φ) cl) := by
  have hk1 : 1 ≤ k := by omega
  have hpad := padsLockedP_of_isKStable hk1 hst
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  by_contra hnot; push_neg at hnot; rcases hnot with ⟨hn0, hn1⟩
  have hrg_0 : (deg3kPi2Profile φ hk1).rank (mkBase (.gA cl)) (mkBase (.s0 cl)) = 1 :=
    rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  have hrg_1 : (deg3kPi2Profile φ hk1).rank (mkBase (.gA cl)) (mkBase (.s1 cl)) = 2 :=
    rank_base_split φ hk1 rfl (pre := [mkN3 (.s0 cl)]) (post := _) (by simp [deg3kPref]; rfl)
  have hrg_o : (deg3kPi2Profile φ hk1).rank (mkBase (.gA cl))
      (mkBase (match (generalizing := false) cl with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y))) = k + 2 := by
    rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.s0 cl), mkN3 (.s1 cl)] ++ priv3 (some (.gA cl)) (q1Idx k))
      (post := priv3 (some (.gA cl)) (q2Idx k)) (by cases cl <;> simp [deg3kPref, List.append_assoc])]
    simp [priv3]; omega
  have hrs0_g : (deg3kPi2Profile φ hk1).rank (mkBase (.s0 cl)) (mkBase (.gA cl)) = k + 2 := by
    rw [rank_of_split φ hk1 (pre := [s0Port0 φ cl, mkBase (.mA cl)] ++ privP (some (Sum.inl (.s0 cl))) (q1Idx k))
      (post := privP (some (Sum.inl (.s0 cl))) (q2Idx k)) (by rw [s0_pref_eq]; simp [List.append_assoc])]
    simp [privP]; omega
  have hrs0_s : (deg3kPi2Profile φ hk1).rank (mkBase (.s0 cl)) (mkBase (.s0 cl)) = 2 * k + 2 := by
    rw [rank_self_p, s0_pref_eq]; simp [privP]; omega
  have hrs1_g : (deg3kPi2Profile φ hk1).rank (mkBase (.s1 cl)) (mkBase (.gA cl)) = k + 2 := by
    rw [rank_base_split φ hk1 rfl (pre := [mkN3 (port3k1 (qToDR φ) cl), mkN3 (.mA cl)] ++ priv3 (some (.s1 cl)) (q1Idx k))
      (post := priv3 (some (.s1 cl)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
    simp [priv3]; omega
  have hrs1_s : (deg3kPi2Profile φ hk1).rank (mkBase (.s1 cl)) (mkBase (.s1 cl)) = 2 * k + 2 := by
    rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  -- s0 must be matched to mA cl
  have hs0_mA : μ.val (mkBase (.s0 cl)) = mkBase (.mA cl) := by
    rcases hst.1 (mkBase (.s0 cl)) with hs | hadj
    · exact False.elim (hst.2 (mkBase (.gA cl)) (mkBase (.s0 cl))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
         (by rw [hg]; cases cl <;> intro h <;> cases h),
         (by rw [hg, hrg_0, hrg_o]; omega), (by rw [hs, hrs0_g, hrs0_s]; omega)⟩)
    · change μ.val (mkBase (.s0 cl)) ∈ deg3kPi2Pref φ k hk1 (mkBase (.s0 cl)) at hadj
      rw [s0_pref_eq] at hadj
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, privP, List.mem_map] at hadj
      rcases hadj with ((((h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · exact absurd h hn0
      · exact h
      · rcases partner_nonpad hk1 hpad (Sum.inl (.s0 cl)) with ⟨w, hw⟩; rw [hw] at h; cases h
      · have := congrArg μ.val h; rw [μ.property, hg] at this; cases cl <;> cases this
      · rcases partner_nonpad hk1 hpad (Sum.inl (.s0 cl)) with ⟨w, hw⟩; rw [hw] at h; cases h
  -- Now s1 cannot be matched to port1, mA, or gA, so s1 is single -> {gA, s1} blocks.
  rcases partner_base_mem hk1 hst.1 hpad (u := .s1 cl) rfl with hs | ⟨w, hw, hmem⟩
  · exact hst.2 (mkBase (.gA cl)) (mkBase (.s1 cl))
      ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
       (by rw [hg]; cases cl <;> intro h <;> cases h),
       (by rw [hg, hrg_1, hrg_o]; omega), (by rw [hs, hrs1_g, hrs1_s]; omega)⟩
  · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
    rcases hmem with ((((h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
    · exact hn1 (hw.trans (congrArg mkBase (Sum.inl.inj h)))
    · have hw' : μ.val (mkBase (.s1 cl)) = mkBase (.mA cl) := hw.trans (congrArg mkBase (Sum.inl.inj h))
      have h1 := congrArg μ.val hw'; have h2 := congrArg μ.val hs0_mA
      rw [μ.property] at h1 h2; rw [← h2] at h1; cases h1
    · cases h
    · have hw' : μ.val (mkBase (.s1 cl)) = mkBase (.gA cl) := hw.trans (congrArg mkBase (Sum.inl.inj h))
      have := congrArg μ.val hw'; rw [μ.property, hg] at this; cases cl <;> cases this
    · cases h

private theorem clause_sound {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ)
    (c : Fin (qToDR φ).clauses.length) :
    μ.val (mkBase (.s0 (Sum.inl c))) = s0Port0 φ (Sum.inl c) ∨
      μ.val (mkBase (.s1 (Sum.inl c))) = mkBase (port3k1 (qToDR φ) (Sum.inl c)) ∨
      μ.val (mkBase (.s2 c)) = mkBase (port3k2 (qToDR φ) c) := by
  have hk1 : 1 ≤ k := by omega
  have hpad := padsLockedP_of_isKStable hk1 hst
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  have hgB : μ.val (mkBase (.gB c)) = mkBase (.e (Sum.inl c)) := by
    have := congrArg μ.val (andChain_sound hk hst (Sum.inl c)); rw [μ.property] at this; exact this.symm
  have hsA_or_s2 : μ.val (mkBase (.sA c)) = mkBase (.gA (Sum.inl c)) ∨
      μ.val (mkBase (.s2 c)) = mkBase (port3k2 (qToDR φ) c) := by
    by_contra hnot; push_neg at hnot; rcases hnot with ⟨hnA, hn2⟩
    have hrg_A : (deg3kPi2Profile φ hk1).rank (mkBase (.gB c)) (mkBase (.sA c)) = 1 :=
      rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
    have hrg_2 : (deg3kPi2Profile φ hk1).rank (mkBase (.gB c)) (mkBase (.s2 c)) = 2 :=
      rank_base_split φ hk1 rfl (pre := [mkN3 (.sA c)]) (post := _) (by simp [deg3kPref]; rfl)
    have hrg_e : (deg3kPi2Profile φ hk1).rank (mkBase (.gB c)) (mkBase (.e (Sum.inl c))) = k + 2 := by
      rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.sA c), mkN3 (.s2 c)] ++ priv3 (some (.gB c)) (q1Idx k))
        (post := priv3 (some (.gB c)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp [priv3]; omega
    have hrA_g : (deg3kPi2Profile φ hk1).rank (mkBase (.sA c)) (mkBase (.gB c)) = k + 2 := by
      rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.gA (Sum.inl c)), mkN3 (.mB c)] ++ priv3 (some (.sA c)) (q1Idx k))
        (post := priv3 (some (.sA c)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp [priv3]; omega
    have hrA_s : (deg3kPi2Profile φ hk1).rank (mkBase (.sA c)) (mkBase (.sA c)) = 2 * k + 2 := by
      rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
    have hr2_g : (deg3kPi2Profile φ hk1).rank (mkBase (.s2 c)) (mkBase (.gB c)) = k + 2 := by
      rw [rank_base_split φ hk1 rfl (pre := [mkN3 (port3k2 (qToDR φ) c), mkN3 (.mB c)] ++ priv3 (some (.s2 c)) (q1Idx k))
        (post := priv3 (some (.s2 c)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp [priv3]; omega
    have hr2_s : (deg3kPi2Profile φ hk1).rank (mkBase (.s2 c)) (mkBase (.s2 c)) = 2 * k + 2 := by
      rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
    have hsA_mB : μ.val (mkBase (.sA c)) = mkBase (.mB c) := by
      rcases partner_base_mem hk1 hst.1 hpad (u := .sA c) rfl with hs | ⟨w, hw, hmem⟩
      · exact False.elim (hst.2 (mkBase (.gB c)) (mkBase (.sA c))
          ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [hgB]; intro h; cases h),
           (by rw [hgB, hrg_A, hrg_e]; omega), (by rw [hs, hrA_g, hrA_s]; omega)⟩)
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
        rcases hmem with ((((h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
        · exact absurd (hw.trans (congrArg mkBase (Sum.inl.inj h))) hnA
        · exact hw.trans (congrArg mkBase (Sum.inl.inj h))
        · cases h
        · have hw' : μ.val (mkBase (.sA c)) = mkBase (.gB c) := hw.trans (congrArg mkBase (Sum.inl.inj h))
          have := congrArg μ.val hw'; rw [μ.property, hgB] at this; cases this
        · cases h
    rcases partner_base_mem hk1 hst.1 hpad (u := .s2 c) rfl with hs | ⟨w, hw, hmem⟩
    · exact hst.2 (mkBase (.gB c)) (mkBase (.s2 c))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [hgB]; intro h; cases h),
         (by rw [hgB, hrg_2, hrg_e]; omega), (by rw [hs, hr2_g, hr2_s]; omega)⟩
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with ((((h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · exact hn2 (hw.trans (congrArg mkBase (Sum.inl.inj h)))
      · have hw' : μ.val (mkBase (.s2 c)) = mkBase (.mB c) := hw.trans (congrArg mkBase (Sum.inl.inj h))
        have h1 := congrArg μ.val hw'; have h2 := congrArg μ.val hsA_mB
        rw [μ.property] at h1 h2; rw [← h2] at h1; cases h1
      · cases h
      · have hw' : μ.val (mkBase (.s2 c)) = mkBase (.gB c) := hw.trans (congrArg mkBase (Sum.inl.inj h))
        have := congrArg μ.val hw'; rw [μ.property, hgB] at this; cases this
      · cases h
  rcases hsA_or_s2 with hsA | hs2
  · have hgA : μ.val (mkBase (.gA (Sum.inl c))) = mkBase (.sA c) := by
      have := congrArg μ.val hsA; rw [μ.property] at this; exact this.symm
    rcases twoOr_sound hk hst (Sum.inl c) hgA with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr hs2)

private theorem wire_q1_sound {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ)
    (y : DROcc (qToDR φ)) (hnp : ¬ isPinOcc φ y)
    (hq1 : μ.val (mkBase (.q1 y)) = mkBase (slotVert3k (posActSlot0 (qToDR φ) y))) :
    μ.val (mkBase (.p1 y)) = mkBase (.a1 y) := by
  have hk1 : 1 ≤ k := by omega
  have hpad := padsLockedP_of_isKStable hk1 hst
  have hcc := sound_chain_closed hk hst
  have hq1_len := length_q1Idx hk; have hq2_len := length_q2Idx hk
  have hunch_q1 : deg3kPi2Pref φ k hk1 (mkBase (.q1 y)) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 (.q1 y))).map embedBase := by
    simp [deg3kPi2Pref, hnp]
  rcases partner_base_mem hk1 hst.1 hpad (u := .p1 y) rfl with hs | ⟨w, hw, hmem⟩
  · have rq_p : (deg3kPi2Profile φ hk1).rank (mkBase (.q1 y)) (mkBase (.p1 y)) = 1 :=
      rank_base_split φ hk1 hunch_q1 (pre := []) (post := _) (by simp [deg3kPref]; rfl)
    have rq_s : (deg3kPi2Profile φ hk1).rank (mkBase (.q1 y)) (mkBase (slotVert3k (posActSlot0 (qToDR φ) y))) = k + 1 := by
      rw [rank_base_split φ hk1 hunch_q1 (pre := [mkN3 (.p1 y)] ++ priv3 (some (.q1 y)) (q1Idx k))
        (post := priv3 (some (.q1 y)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp [priv3]; omega
    have rp_q : (deg3kPi2Profile φ hk1).rank (mkBase (.p1 y)) (mkBase (.q1 y)) = k + 2 := by
      rw [rank_base_split φ hk1 rfl (pre := [mkN3 (clnOf (.p1 y))] ++ priv3 (some (.p1 y)) (q1Idx k) ++ [mkN3 (.a1 y)])
        (post := priv3 (some (.p1 y)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp [priv3]; omega
    have rp_s : (deg3kPi2Profile φ hk1).rank (mkBase (.p1 y)) (mkBase (.p1 y)) = 2 * k + 2 := by
      rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
    exact False.elim (hst.2 (mkBase (.q1 y)) (mkBase (.p1 y))
      ⟨adj_base_of_mem φ hk1 hunch_q1 (by simp [deg3kPref]),
       (by rw [hq1]; rcases y with ⟨cy, jy⟩; fin_cases jy <;> intro h <;> cases h),
       (by rw [hq1, rq_p, rq_s]; omega), (by rw [hs, rp_q, rp_s]; omega)⟩)
  · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
    rcases hmem with (((h | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
    · exact absurd (hw.trans (congrArg mkBase (Sum.inl.inj h))) (sound_cln_ne_target hcc (.p1 y))
    · cases h
    · exact hw.trans (congrArg mkBase (Sum.inl.inj h))
    · have hw' : μ.val (mkBase (.p1 y)) = mkBase (.q1 y) := hw.trans (congrArg mkBase (Sum.inl.inj h))
      have := congrArg μ.val hw'; rw [μ.property, hq1] at this
      rcases y with ⟨cy, jy⟩; fin_cases jy <;> cases this
    · cases h

private theorem wire_q2_sound {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ)
    (y : DROcc (qToDR φ))
    (hq2 : μ.val (mkBase (.q2 y)) = mkBase (slotVert3k (posActSlot1 (qToDR φ) y))) :
    μ.val (mkBase (.p2 y)) = mkBase (.a2 y) := by
  have hk1 : 1 ≤ k := by omega
  have hpad := padsLockedP_of_isKStable hk1 hst
  have hcc := sound_chain_closed hk hst
  have hq1_len := length_q1Idx hk; have hq2_len := length_q2Idx hk
  rcases partner_base_mem hk1 hst.1 hpad (u := .p2 y) rfl with hs | ⟨w, hw, hmem⟩
  · have rq_p : (deg3kPi2Profile φ hk1).rank (mkBase (.q2 y)) (mkBase (.p2 y)) = 1 :=
      rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
    have rq_s : (deg3kPi2Profile φ hk1).rank (mkBase (.q2 y)) (mkBase (slotVert3k (posActSlot1 (qToDR φ) y))) = k + 1 := by
      rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.p2 y)] ++ priv3 (some (.q2 y)) (q1Idx k))
        (post := priv3 (some (.q2 y)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp [priv3]; omega
    have rp_q : (deg3kPi2Profile φ hk1).rank (mkBase (.p2 y)) (mkBase (.q2 y)) = k + 2 := by
      rw [rank_base_split φ hk1 rfl (pre := [mkN3 (clnOf (.p2 y))] ++ priv3 (some (.p2 y)) (q1Idx k) ++ [mkN3 (.a2 y)])
        (post := priv3 (some (.p2 y)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp [priv3]; omega
    have rp_s : (deg3kPi2Profile φ hk1).rank (mkBase (.p2 y)) (mkBase (.p2 y)) = 2 * k + 2 := by
      rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
    exact False.elim (hst.2 (mkBase (.q2 y)) (mkBase (.p2 y))
      ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
       (by rw [hq2]; unfold slotVert3k posActSlot1; split_ifs <;> intro h <;> cases h),
       (by rw [hq2, rq_p, rq_s]; omega), (by rw [hs, rp_q, rp_s]; omega)⟩)
  · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
    rcases hmem with (((h | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
    · exact absurd (hw.trans (congrArg mkBase (Sum.inl.inj h))) (sound_cln_ne_target hcc (.p2 y))
    · cases h
    · exact hw.trans (congrArg mkBase (Sum.inl.inj h))
    · have hw' : μ.val (mkBase (.p2 y)) = mkBase (.q2 y) := hw.trans (congrArg mkBase (Sum.inl.inj h))
      have := congrArg μ.val hw'; rw [μ.property, hq2] at this
      unfold slotVert3k posActSlot1 at this; split_ifs at this <;> cases this
    · cases h

private theorem sevenPath_consistent {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (by omega)) (deg3kPi2Profile φ (by omega)).rank k μ)
    (y : DROcc (qToDR φ))
    (ha0 : μ.val (mkBase (.a0 y)) = mkBase (slotVert3k (negActSlot (qToDR φ) y))) :
    μ.val (mkBase (.a1 y)) ≠ mkBase (.p1 y) ∧ μ.val (mkBase (.a2 y)) ≠ mkBase (.p2 y) := by
  have hk1 : 1 ≤ k := by omega
  have hpad := padsLockedP_of_isKStable hk1 hst
  have hcc := sound_chain_closed hk hst
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk; have hq1s := length_q1sIdx hk
  have ha0_b0 : (deg3kPi2Profile φ hk1).rank (mkBase (.a0 y)) (mkBase (.b0 y)) = 1 :=
    rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
  have ha0_neg : (deg3kPi2Profile φ hk1).rank (mkBase (.a0 y)) (mkBase (slotVert3k (negActSlot (qToDR φ) y))) = k + 1 := by
    rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.b0 y)] ++ priv3 (some (.a0 y)) (q1Idx k))
      (post := priv3 (some (.a0 y)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
    simp [priv3]; omega
  have hb0_a1 : μ.val (mkBase (.b0 y)) = mkBase (.a1 y) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := .b0 y) rfl with hs | ⟨w, hw, hmem⟩
    · have rb0_a0 : (deg3kPi2Profile φ hk1).rank (mkBase (.b0 y)) (mkBase (.a0 y)) = k + 1 := by
        rw [rank_base_split φ hk1 rfl (pre := [mkN3 (clnOf (.b0 y))] ++ priv3 (some (.b0 y)) (q1Idx k))
          (post := mkN3 (.a1 y) :: priv3 (some (.b0 y)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
        simp [priv3]; omega
      have rb0_s : (deg3kPi2Profile φ hk1).rank (mkBase (.b0 y)) (mkBase (.b0 y)) = 2 * k + 2 := by
        rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
      exact False.elim (hst.2 (mkBase (.a0 y)) (mkBase (.b0 y))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
         (by rw [ha0]; unfold slotVert3k negActSlot; split_ifs <;> intro h <;> cases h),
         (by rw [ha0, ha0_b0, ha0_neg]; omega), (by rw [hs, rb0_a0, rb0_s]; omega)⟩)
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with (((h | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
      · exact absurd (hw.trans (congrArg mkBase (Sum.inl.inj h))) (sound_cln_ne_target hcc (.b0 y))
      · cases h
      · have hw' : μ.val (mkBase (.b0 y)) = mkBase (.a0 y) := hw.trans (congrArg mkBase (Sum.inl.inj h))
        have := congrArg μ.val hw'; rw [μ.property, ha0] at this
        unfold slotVert3k negActSlot at this; split_ifs at this <;> cases this
      · exact hw.trans (congrArg mkBase (Sum.inl.inj h))
      · cases h
  have ha1_b0 : μ.val (mkBase (.a1 y)) = mkBase (.b0 y) := by
    have := congrArg μ.val hb0_a1; rw [μ.property] at this; exact this.symm
  have hb1_a2 : μ.val (mkBase (.b1 y)) = mkBase (.a2 y) := by
    rcases partner_base_mem hk1 hst.1 hpad (u := .b1 y) rfl with hs | ⟨w, hw, hmem⟩
    · have ra1_b1 : (deg3kPi2Profile φ hk1).rank (mkBase (.a1 y)) (mkBase (.b1 y)) = 1 :=
        rank_base_split φ hk1 rfl (pre := []) (post := _) (by simp [deg3kPref]; rfl)
      have ra1_b0 : (deg3kPi2Profile φ hk1).rank (mkBase (.a1 y)) (mkBase (.b0 y)) = k + 1 := by
        rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.b1 y), mkN3 (.p1 y)] ++ priv3 (some (.a1 y)) (q1sIdx k))
          (post := priv3 (some (.a1 y)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
        simp [priv3]; omega
      have rb1_a1 : (deg3kPi2Profile φ hk1).rank (mkBase (.b1 y)) (mkBase (.a1 y)) = k + 1 := by
        rw [rank_base_split φ hk1 rfl (pre := [mkN3 (clnOf (.b1 y))] ++ priv3 (some (.b1 y)) (q1Idx k))
          (post := mkN3 (.a2 y) :: priv3 (some (.b1 y)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
        simp [priv3]; omega
      have rb1_s : (deg3kPi2Profile φ hk1).rank (mkBase (.b1 y)) (mkBase (.b1 y)) = 2 * k + 2 := by
        rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
      exact False.elim (hst.2 (mkBase (.a1 y)) (mkBase (.b1 y))
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]), (by rw [ha1_b0]; intro h; cases h),
         (by rw [ha1_b0, ra1_b1, ra1_b0]; omega), (by rw [hs, rb1_a1, rb1_s]; omega)⟩)
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, priv3, List.mem_map] at hmem
      rcases hmem with (((h | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
      · exact absurd (hw.trans (congrArg mkBase (Sum.inl.inj h))) (sound_cln_ne_target hcc (.b1 y))
      · cases h
      · have hw' : μ.val (mkBase (.b1 y)) = mkBase (.a1 y) := hw.trans (congrArg mkBase (Sum.inl.inj h))
        have := congrArg μ.val hw'; rw [μ.property, ha1_b0] at this; cases this
      · exact hw.trans (congrArg mkBase (Sum.inl.inj h))
      · cases h
  have ha2_b1 : μ.val (mkBase (.a2 y)) = mkBase (.b1 y) := by
    have := congrArg μ.val hb1_a2; rw [μ.property] at this; exact this.symm
  exact ⟨(by rw [ha1_b0]; intro h; cases h), (by rw [ha2_b1]; intro h; cases h)⟩

private theorem getElem_idxOf_beq' {α : Type*} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (h : l.idxOf a < l.length) : l[l.idxOf a]'h = a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbeq : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
      have hidx : (x :: xs).idxOf a = xs.idxOf a + 1 := by simp [List.idxOf_cons, hbeq]
      have hlt : xs.idxOf a < xs.length := by simp [hidx] at h; omega
      simpa [hidx] using ih hlt

private theorem nodup_idxOf_getElem' {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hl : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      have hne : (x == xs[i]'(by simpa using hi)) = false := by
        rw [beq_eq_false_iff_ne]
        intro h; exact hx (h ▸ List.getElem_mem (by simpa using hi))
      simp [hne, ih hxs i (by simpa using hi)]

private theorem imp_chain_all_eq {ψ : DRFormula} {β : DROcc ψ → Bool}
    (himp : ∀ y : DROcc ψ,
      β y = !Roommates.Complexity.DegreeRestrictions.signOf ψ y ∨
      β (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) =
        Roommates.Complexity.DegreeRestrictions.signOf ψ
          (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y))
    (v : Fin ψ.numVars) {y₁ y₂ : DROcc ψ}
    (h₁ : Roommates.Complexity.DegreeRestrictions.varOf ψ y₁ = v)
    (h₂ : Roommates.Complexity.DegreeRestrictions.varOf ψ y₂ = v) :
    (β y₁ == Roommates.Complexity.DegreeRestrictions.signOf ψ y₁) =
    (β y₂ == Roommates.Complexity.DegreeRestrictions.signOf ψ y₂) := by
  open Roommates.Complexity.DegreeRestrictions in
  have hstep : ∀ z : DROcc ψ, (β z == signOf ψ z) = true →
      (β (nextOcc ψ z) == signOf ψ (nextOcc ψ z)) = true := by
    intro z hz
    rcases himp z with hbad | hgood
    · have hz' : β z = signOf ψ z := beq_iff_eq.mp hz
      rw [hz'] at hbad; cases hsz : signOf ψ z <;> simp [hsz] at hbad
    · exact beq_iff_eq.mpr hgood
  have hwrap : ∀ z : DROcc ψ, varOf ψ z = v → (β z == signOf ψ z) = true →
      ∀ w : DROcc ψ, varOf ψ w = v → (β w == signOf ψ w) = true := by
    intro z hzv hz
    set L := occList ψ v
    have hmemz : z ∈ L := (mem_occList_iff ψ v z).mpr hzv
    have hlen : 0 < L.length := List.length_pos_of_mem hmemz
    have hltz : L.idxOf z < L.length := List.idxOf_lt_length_iff.mpr hmemz
    have hiter : ∀ d : ℕ,
        (β (L[(L.idxOf z + d) % L.length]'(Nat.mod_lt _ hlen)) ==
         signOf ψ (L[(L.idxOf z + d) % L.length]'(Nat.mod_lt _ hlen))) = true := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hltz]
        have hget : L[L.idxOf z]'hltz = z := getElem_idxOf_beq' hltz
        simpa [hget] using hz
      | succ d ihd =>
        set idx := (L.idxOf z + d) % L.length
        have hidx_lt : idx < L.length := Nat.mod_lt _ hlen
        set u := L[idx]'hidx_lt
        have hvu : varOf ψ u = v := (mem_occList_iff ψ v u).mp (List.getElem_mem hidx_lt)
        have hnu : nextOcc ψ u = L[(L.idxOf z + (d + 1)) % L.length]'(Nat.mod_lt _ hlen) := by
          dsimp only [nextOcc]; simp only [hvu]
          have hi : (occList ψ v).idxOf u = idx := nodup_idxOf_getElem' (nodup_occList ψ v) idx hidx_lt
          have hmod : (idx + 1) % L.length = (L.idxOf z + (d + 1)) % L.length := by
            simp only [idx, Nat.add_mod, Nat.mod_mod, ← Nat.add_assoc]
          change L[((occList ψ v).idxOf u + 1) % L.length]'(Nat.mod_lt _ hlen) = _
          simp only [hi, hmod]
        rw [← hnu]; exact hstep u ihd
    intro w hwv
    have hmemw : w ∈ L := (mem_occList_iff ψ v w).mpr hwv
    have hltw : L.idxOf w < L.length := List.idxOf_lt_length_iff.mpr hmemw
    have hgetw : L[L.idxOf w]'hltw = w := getElem_idxOf_beq' hltw
    set d := (L.length - L.idxOf z) + L.idxOf w
    have hmod : (L.idxOf z + d) % L.length = L.idxOf w := by
      have heq : L.idxOf z + d = L.length + L.idxOf w := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hltw]
    have hres := hiter d
    have hge : L[(L.idxOf z + d) % L.length]'(Nat.mod_lt _ hlen) = w := by
      simp only [hmod]; exact hgetw
    simpa [hge] using hres
  cases hb1 : (β y₁ == signOf ψ y₁) <;> cases hb2 : (β y₂ == signOf ψ y₂)
  · rfl
  · exact absurd (hwrap y₂ h₂ hb2 y₁ h₁) (by simp [hb1])
  · exact absurd (hwrap y₁ h₁ hb1 y₂ h₂) (by simp [hb2])
  · rfl
private theorem qToDR_getElem_pinPos (φ : QFormula) (v : Fin φ.numX) :
    (qToDR φ).clauses[(pinPosCl φ v).val]'(pinPosCl φ v).isLt = pinPosClause φ v := by
  have h1 : 2 * v.val < (pinClauses φ).length := by rw [pinClauses_length]; omega
  have h2 : 2 * v.val < (pinClauses φ ++ φ.clauses.map (liftQClause φ)).length := by
    simp [pinClauses_length]; omega
  simp only [qToDR, pinPosCl]
  rw [List.getElem_append_left h2, List.getElem_append_left h1]
  simp only [pinClauses, List.getElem_ofFn]
  have hmod : (2 * v.val) % 2 = 0 := by omega
  simp [hmod]

private theorem qToDR_getElem_pinNeg (φ : QFormula) (v : Fin φ.numX) :
    (qToDR φ).clauses[(pinNegCl φ v).val]'(pinNegCl φ v).isLt = pinNegClause φ v := by
  have h1 : 2 * v.val + 1 < (pinClauses φ).length := by rw [pinClauses_length]; omega
  have h2 : 2 * v.val + 1 < (pinClauses φ ++ φ.clauses.map (liftQClause φ)).length := by
    simp [pinClauses_length]; omega
  simp only [qToDR, pinNegCl]
  rw [List.getElem_append_left h2, List.getElem_append_left h1]
  simp only [pinClauses, List.getElem_ofFn]
  have hdiv : (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin φ.numX) = v := by ext; dsimp; omega
  simp [hdiv]

private theorem qToDR_getElem_orig (φ : QFormula) (c : Fin φ.clauses.length) :
    (qToDR φ).clauses[origCl φ c] = liftQClause φ (φ.clauses[c]) := by
  have h1 : (pinClauses φ).length ≤ 2 * φ.numX + c.val := by rw [pinClauses_length]; omega
  have h2 : 2 * φ.numX + c.val < (pinClauses φ ++ φ.clauses.map (liftQClause φ)).length := by
    simp [pinClauses_length]
  change (qToDR φ).clauses[(origCl φ c).val]'(origCl φ c).isLt = liftQClause φ (φ.clauses[c.val]'c.isLt)
  simp only [qToDR, origCl]
  rw [List.getElem_append_left h2, List.getElem_append_right h1]
  simp [pinClauses_length]

private theorem sound_holds_of_isKStable {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {μ : Matching (Deg3kPi2V φ k)}
    (hst : IsKStable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
      (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ)
    (hpin : PinLocked x μ) :
    ∃ y : Fin φ.numY → Bool, φ.Holds x y := by
  classical
  open Roommates.Complexity.DegreeRestrictions in
  have hall_e := andChain_sound hk hst
  let β : DROcc (qToDR φ) → Bool := fun o =>
    !(decide (μ.val (mkBase (.a0 o)) = mkBase (slotVert3k (negActSlot (qToDR φ) o))))
  have hβ_q1 : ∀ o : DROcc (qToDR φ), ¬ isPinOcc φ o →
      μ.val (mkBase (.q1 o)) = mkBase (slotVert3k (posActSlot0 (qToDR φ) o)) → β o = true := by
    intro o hnp hq1; dsimp only [β]
    by_cases h0 : μ.val (mkBase (.a0 o)) = mkBase (slotVert3k (negActSlot (qToDR φ) o))
    · have hp1 := wire_q1_sound hk hst o hnp hq1
      have ha1 : μ.val (mkBase (.a1 o)) = mkBase (.p1 o) := by
        have := congrArg μ.val hp1; rw [μ.property] at this; exact this.symm
      exact False.elim ((sevenPath_consistent hk hst o h0).1 ha1)
    · simp [h0]
  have hβ_q2 : ∀ o : DROcc (qToDR φ),
      μ.val (mkBase (.q2 o)) = mkBase (slotVert3k (posActSlot1 (qToDR φ) o)) → β o = true := by
    intro o hq2; dsimp only [β]
    by_cases h0 : μ.val (mkBase (.a0 o)) = mkBase (slotVert3k (negActSlot (qToDR φ) o))
    · have hp2 := wire_q2_sound hk hst o hq2
      have ha2 : μ.val (mkBase (.a2 o)) = mkBase (.p2 o) := by
        have := congrArg μ.val hp2; rw [μ.property] at this; exact this.symm
      exact False.elim ((sevenPath_consistent hk hst o h0).2 ha2)
    · simp [h0]
  have hβ_a0 : ∀ o : DROcc (qToDR φ),
      μ.val (mkBase (.a0 o)) = mkBase (slotVert3k (negActSlot (qToDR φ) o)) → β o = false := by
    intro o h0; simp [β, h0]
  have himp : ∀ o : DROcc (qToDR φ),
      β o = !signOf (qToDR φ) o ∨ β (nextOcc (qToDR φ) o) = signOf (qToDR φ) (nextOcc (qToDR φ) o) := by
    intro o
    have hgA : μ.val (mkBase (.gA (Sum.inr o))) = mkBase (.e (Sum.inr o)) := by
      have := congrArg μ.val (hall_e (Sum.inr o)); rw [μ.property] at this; exact this.symm
    rcases twoOr_sound hk hst (Sum.inr o) hgA with h0 | h1
    · left
      have hsym : μ.val (mkBase (port3k0 (qToDR φ) (Sum.inr o))) = mkBase (.s0 (Sum.inr o)) := by
        have := congrArg μ.val h0; rw [μ.property] at this; exact this.symm
      cases hs : signOf (qToDR φ) o
      · simp only [Bool.not_false]; apply hβ_q2; simpa [port3k0, posActSlot1, slotVert3k, hs] using hsym
      · simp only [Bool.not_true]; apply hβ_a0; simpa [port3k0, negActSlot, slotVert3k, hs] using hsym
    · right
      let no := nextOcc (qToDR φ) o
      have hsym : μ.val (mkBase (port3k1 (qToDR φ) (Sum.inr o))) = mkBase (.s1 (Sum.inr o)) := by
        have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
      cases hs : signOf (qToDR φ) no
      · apply hβ_a0; simpa [port3k1, no, negActSlot, slotVert3k, hs, prevOcc_nextOcc] using hsym
      · apply hβ_q2; simpa [port3k1, no, posActSlot1, slotVert3k, hs, prevOcc_nextOcc] using hsym
  let α : Fin (qToDR φ).numVars → Bool := fun v =>
    if h : 0 < (occList (qToDR φ) v).length then
      β ((occList (qToDR φ) v)[0]'h) == signOf (qToDR φ) ((occList (qToDR φ) v)[0]'h)
    else false
  have hα_of_true : ∀ o : DROcc (qToDR φ), β o = true → α (varOf (qToDR φ) o) = signOf (qToDR φ) o := by
    intro o hbo
    set v := varOf (qToDR φ) o
    have hmem : o ∈ occList (qToDR φ) v := (mem_occList_iff (qToDR φ) v o).mpr rfl
    have hpos : 0 < (occList (qToDR φ) v).length := List.length_pos_of_mem hmem
    have h0v : varOf (qToDR φ) ((occList (qToDR φ) v)[0]'hpos) = v :=
      (mem_occList_iff (qToDR φ) v _).mp (List.getElem_mem hpos)
    have heq := imp_chain_all_eq himp v h0v rfl
    dsimp only [α]; rw [dif_pos hpos, heq, hbo]; cases signOf (qToDR φ) o <;> rfl
  have hα_x : ∀ v : Fin φ.numX, α ⟨v.val, by simp [qToDR]; omega⟩ = x v := by
    intro v
    cases hxv : x v
    · have hlock : μ.val (mkPin v .p) = mkPin v .f := by simpa [PinLocked, pinLockNode, hxv] using hpin v
      have hne0 : μ.val (mkBase (.s0 (Sum.inl (pinNegCl φ v)))) ≠ s0Port0 φ (Sum.inl (pinNegCl φ v)) := by
        intro h
        have hport : (s0Port0 (k := k) φ (Sum.inl (pinNegCl φ v))) = mkPin v .f := by
          have hlt : (pinNegCl φ v).val < 2 * φ.numX := by simp [pinNegCl]; omega
          have hmod : ¬ (pinNegCl φ v).val % 2 = 0 := by simp [pinNegCl]
          have hdiv : (⟨(pinNegCl φ v).val / 2, by omega⟩ : Fin φ.numX) = v := by ext; simp [pinNegCl]; omega
          simp [s0Port0, hlt, hmod, hdiv]
        rw [hport] at h
        have := congrArg μ.val h; rw [μ.property] at this
        have h2 := congrArg μ.val hlock; rw [μ.property] at h2
        rw [← h2] at this; cases this
      rcases clause_sound hk hst (pinNegCl φ v) with h0 | h1 | h2
      · exact False.elim (hne0 h0)
      · have hq1 : μ.val (mkBase (.q1 (pinNegCl φ v, ⟨1, by decide⟩))) =
            mkBase (slotVert3k (posActSlot0 (qToDR φ) (pinNegCl φ v, ⟨1, by decide⟩))) := by
          have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
        have hb := hβ_q1 (pinNegCl φ v, ⟨1, by decide⟩) (by simp [isPinOcc]) hq1
        have ha := hα_of_true (pinNegCl φ v, ⟨1, by decide⟩) hb
        simpa [varOf, signOf, qToDR_getElem_pinNeg, pinNegClause] using ha
      · have hq1 : μ.val (mkBase (.q1 (pinNegCl φ v, ⟨2, by decide⟩))) =
            mkBase (slotVert3k (posActSlot0 (qToDR φ) (pinNegCl φ v, ⟨2, by decide⟩))) := by
          have := congrArg μ.val h2; rw [μ.property] at this; exact this.symm
        have hb := hβ_q1 (pinNegCl φ v, ⟨2, by decide⟩) (by simp [isPinOcc]) hq1
        have ha := hα_of_true (pinNegCl φ v, ⟨2, by decide⟩) hb
        simpa [varOf, signOf, qToDR_getElem_pinNeg, pinNegClause] using ha
    · have hlock : μ.val (mkPin v .p) = mkPin v .t := by simpa [PinLocked, pinLockNode, hxv] using hpin v
      have hne0 : μ.val (mkBase (.s0 (Sum.inl (pinPosCl φ v)))) ≠ s0Port0 φ (Sum.inl (pinPosCl φ v)) := by
        intro h
        have hport : (s0Port0 (k := k) φ (Sum.inl (pinPosCl φ v))) = mkPin v .t := by
          have hlt : (pinPosCl φ v).val < 2 * φ.numX := by simp [pinPosCl]
          have hmod : (pinPosCl φ v).val % 2 = 0 := by simp [pinPosCl]
          have hdiv : (⟨(pinPosCl φ v).val / 2, by omega⟩ : Fin φ.numX) = v := by ext; simp [pinPosCl]
          simp [s0Port0, hlt, hmod, hdiv]
        rw [hport] at h
        have := congrArg μ.val h; rw [μ.property] at this
        have h2 := congrArg μ.val hlock; rw [μ.property] at h2
        rw [← h2] at this; cases this
      rcases clause_sound hk hst (pinPosCl φ v) with h0 | h1 | h2
      · exact False.elim (hne0 h0)
      · have hq1 : μ.val (mkBase (.q1 (pinPosCl φ v, ⟨1, by decide⟩))) =
            mkBase (slotVert3k (posActSlot0 (qToDR φ) (pinPosCl φ v, ⟨1, by decide⟩))) := by
          have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
        have hb := hβ_q1 (pinPosCl φ v, ⟨1, by decide⟩) (by simp [isPinOcc]) hq1
        have ha := hα_of_true (pinPosCl φ v, ⟨1, by decide⟩) hb
        simpa [varOf, signOf, qToDR_getElem_pinPos, pinPosClause] using ha
      · have hq1 : μ.val (mkBase (.q1 (pinPosCl φ v, ⟨2, by decide⟩))) =
            mkBase (slotVert3k (posActSlot0 (qToDR φ) (pinPosCl φ v, ⟨2, by decide⟩))) := by
          have := congrArg μ.val h2; rw [μ.property] at this; exact this.symm
        have hb := hβ_q1 (pinPosCl φ v, ⟨2, by decide⟩) (by simp [isPinOcc]) hq1
        have ha := hα_of_true (pinPosCl φ v, ⟨2, by decide⟩) hb
        simpa [varOf, signOf, qToDR_getElem_pinPos, pinPosClause] using ha
  refine ⟨fun w => α ⟨φ.numX + w.val, by simp [qToDR]; omega⟩, fun c => ?_⟩
  have hge : ¬ (origCl φ c).val < 2 * φ.numX := by simp [origCl]
  have hex : ∃ j : Fin 3, β (origCl φ c, j) = true := by
    rcases clause_sound hk hst (origCl φ c) with h0 | h1 | h2
    · refine ⟨⟨0, by decide⟩, hβ_q1 _ (by simp [isPinOcc, origCl]) ?_⟩
      have hport : (s0Port0 (k := k) φ (Sum.inl (origCl φ c))) = mkBase (.q1 (origCl φ c, ⟨0, by decide⟩)) := by
        simp [s0Port0, hge, port3k0]
      rw [hport] at h0
      have := congrArg μ.val h0; rw [μ.property] at this; exact this.symm
    · refine ⟨⟨1, by decide⟩, hβ_q1 _ (by simp [isPinOcc]) ?_⟩
      have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
    · refine ⟨⟨2, by decide⟩, hβ_q1 _ (by simp [isPinOcc]) ?_⟩
      have := congrArg μ.val h2; rw [μ.property] at this; exact this.symm
  rcases hex with ⟨j, hbj⟩
  refine ⟨j, ?_⟩
  have ha := hα_of_true (origCl φ c, j) hbj
  simp only [varOf, signOf, qToDR_getElem_orig, liftQClause] at ha
  cases hu : (φ.clauses[c] j).1 with
  | inl v =>
    rw [hu] at ha; simpa [liftQVar, hα_x v] using ha
  | inr w =>
    rw [hu] at ha; simpa [liftQVar] using ha

private theorem not_weakConverges_of_not_forallExists {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    (hnot : ¬ φ.ForallExists) :
    ¬ WeakConverges (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
      (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  unfold QFormula.ForallExists at hnot
  push_neg at hnot
  rcases hnot with ⟨x, hx⟩
  let f : Deg3kPi2V φ k → Deg3kPi2V φ k := fun
    | Sum.inl (Sum.inr (v, .p)) => mkPin v (pinLockNode (x v))
    | Sum.inl (Sum.inr (v, .t)) => if x v then mkPin v .p else mkPin v .t
    | Sum.inl (Sum.inr (v, .f)) => if x v then mkPin v .f else mkPin v .p
    | z => z
  have hf_inv : Function.Involutive f := by
    intro z
    rcases z with (u | ⟨v, nd⟩) | ⟨o, p⟩
    · rfl
    · cases nd <;> cases hxv : x v <;> simp [f, mkPin, pinLockNode, hxv]
    · rfl
  let μ₀ : Matching (Deg3kPi2V φ k) := ⟨⟨f, f, hf_inv, hf_inv⟩, hf_inv⟩
  have hacc₀ : IsAcceptable (deg3kPi2Graph φ hk1) μ₀ := by
    intro z
    rcases z with (u | ⟨v, nd⟩) | ⟨o, p⟩
    · left; rfl
    · cases nd with
      | p =>
        right
        cases hxv : x v
        · show mkPin v (pinLockNode (x v)) ∈ deg3kPi2Pref φ k hk1 (mkPin v .p)
          simp [pinLockNode, hxv, deg3kPi2Pref]
        · show mkPin v (pinLockNode (x v)) ∈ deg3kPi2Pref φ k hk1 (mkPin v .p)
          simp [pinLockNode, hxv, deg3kPi2Pref]
      | t =>
        cases hxv : x v
        · left; change (if x v then mkPin v .p else mkPin v .t) = mkPin v .t; simp [hxv]
        · right; show (if x v then mkPin v .p else mkPin v .t) ∈ deg3kPi2Pref φ k hk1 (mkPin v .t)
          simp [hxv, deg3kPi2Pref]
      | f =>
        cases hxv : x v
        · right; show (if x v then mkPin v .f else mkPin v .p) ∈ deg3kPi2Pref φ k hk1 (mkPin v .f)
          simp [hxv, deg3kPi2Pref]
        · left; change (if x v then mkPin v .f else mkPin v .p) = mkPin v .f; simp [hxv]
    · left; rfl
  have hpin₀ : PinLocked x μ₀ := fun v => rfl
  intro hwc
  rcases hwc μ₀ hacc₀ with ⟨μ, hreach, hst⟩
  have hpin : PinLocked x μ := deg3kPi2_pin_locked hk hpin₀ hreach
  rcases sound_holds_of_isKStable hk hst hpin with ⟨y, hy⟩
  exact hx y hy

/- ==========================================================================
   Section 4: Chain closure (Stage 2a) and auxiliary cycle stabilization (Stage 2b)
   ========================================================================== -/

private def ActiveStateP {φ : QFormula} {k : ℕ} (μ : Matching (Deg3kPi2V φ k)) : Prop :=
  μ.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
  μ.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) ∧
  μ.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) ∧
  μ.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩)

private def QuietStateP {φ : QFormula} {k : ℕ} (μ : Matching (Deg3kPi2V φ k)) : Prop :=
  μ.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
  μ.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) ∧
  μ.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase .inv ∧
  μ.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩)

private def inC3R {φ : QFormula} : NonPad3k (qToDR φ) → Prop
  | .cyc _ => True
  | .trig _ => True
  | _ => False

private theorem hnp_priv3 {φ : QFormula} {k : ℕ} (o : PadOwner3k (qToDR φ))
    (l : List (LocalPad k)) (w : NonPad3k (qToDR φ)) :
    mkN3 w ∉ priv3 o l := by
  simp [priv3]

private theorem bp_symm_p {φ : QFormula} {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg3kPi2V φ k)}
    {a b : Deg3kPi2V φ k}
    (h : IsKBlockingPair (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ a b) :
    IsKBlockingPair (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ b a :=
  ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, μ.property]), h.2.2.2, h.2.2.1⟩

private theorem no_bp_of_rank_le_k {φ : QFormula} {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg3kPi2V φ k)}
    {u v : Deg3kPi2V φ k} (hru : (deg3kPi2Profile φ hk).rank u (μ.val u) ≤ k) :
    ¬ IsKBlockingPair (deg3kPi2Graph φ hk) (deg3kPi2Profile φ hk).rank k μ u v := by
  intro hbp
  have hpos : 1 ≤ (deg3kPi2Profile φ hk).rank u v :=
    (deg3kPi2Profile φ hk).rank_pos u v hbp.1
  have := hbp.2.2.1; omega

private theorem rk_base_eq_1 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {u v : NonPad3k (qToDR φ)}
    {post : List (Deg3kV (qToDR φ) k)}
    (hunch : deg3kPi2Pref φ k hk (mkBase u) = (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)).map embedBase)
    (h : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u) = mkN3 v :: post) :
    (deg3kPi2Profile φ hk).rank (mkBase u) (mkBase v) = 1 :=
  rank_base_split φ hk hunch (pre := []) (post := post) (by simpa using h)

private theorem rk_base_eq_2 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {u v0 v1 : NonPad3k (qToDR φ)}
    {post : List (Deg3kV (qToDR φ) k)}
    (hunch : deg3kPi2Pref φ k hk (mkBase u) = (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)).map embedBase)
    (h : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u) = mkN3 v0 :: mkN3 v1 :: post) :
    (deg3kPi2Profile φ hk).rank (mkBase u) (mkBase v1) = 2 :=
  rank_base_split φ hk hunch (pre := [mkN3 v0]) (post := post) (by simpa using h)

private theorem c3r_ranks_p (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    let hk1 : 1 ≤ k := Nat.le_of_succ_le hk
    let rk := (deg3kPi2Profile φ hk1).rank
    rk (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.trig ⟨1, by decide⟩)) = 1 ∧
    rk (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.trig ⟨3, by decide⟩)) = k + 1 ∧
    rk (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.trig ⟨0, by decide⟩)) = 3 * k + 1 ∧
    rk (mkBase (.trig ⟨1, by decide⟩)) (mkBase (.cyc ⟨1, by decide⟩)) = 1 ∧
    rk (mkBase (.trig ⟨1, by decide⟩)) (mkBase (.trig ⟨0, by decide⟩)) = k + 1 ∧
    rk (mkBase (.trig ⟨1, by decide⟩)) (mkBase (.trig ⟨1, by decide⟩)) = 2 * k + 1 ∧
    rk (mkBase (.trig ⟨2, by decide⟩)) (mkBase (.trig ⟨3, by decide⟩)) = 1 ∧
    rk (mkBase (.trig ⟨2, by decide⟩)) (mkBase (.cyc ⟨0, by decide⟩)) = k + 1 ∧
    rk (mkBase (.trig ⟨2, by decide⟩)) (mkBase (.trig ⟨2, by decide⟩)) = 2 * k + 1 ∧
    rk (mkBase (.trig ⟨3, by decide⟩)) (mkBase (.trig ⟨0, by decide⟩)) = 1 ∧
    rk (mkBase (.trig ⟨3, by decide⟩)) (mkBase (.trig ⟨2, by decide⟩)) = k + 1 ∧
    rk (mkBase (.trig ⟨3, by decide⟩)) (mkBase (.trig ⟨3, by decide⟩)) = 2 * k + 1 ∧
    rk (mkBase (.cyc ⟨0, by decide⟩)) (mkBase (.trig ⟨2, by decide⟩)) = 1 ∧
    rk (mkBase (.cyc ⟨0, by decide⟩)) (mkBase (.cyc ⟨1, by decide⟩)) = 2 ∧
    rk (mkBase (.cyc ⟨0, by decide⟩)) (mkBase .inv) = 3 ∧
    rk (mkBase (.cyc ⟨0, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) = k + 2 ∧
    rk (mkBase (.cyc ⟨0, by decide⟩)) (mkBase (.cyc ⟨0, by decide⟩)) = 2 * k + 2 ∧
    rk (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) = 1 ∧
    rk (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.cyc ⟨0, by decide⟩)) = k + 1 ∧
    rk (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.trig ⟨1, by decide⟩)) = k + 2 ∧
    rk (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.cyc ⟨1, by decide⟩)) = 2 * k + 2 ∧
    rk (mkBase (.cyc ⟨2, by decide⟩)) (mkBase (.cyc ⟨0, by decide⟩)) = 1 ∧
    rk (mkBase (.cyc ⟨2, by decide⟩)) (mkBase (.cyc ⟨1, by decide⟩)) = k + 1 ∧
    rk (mkBase (.cyc ⟨2, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) = 2 * k + 1 ∧
    rk (mkBase .inv) (mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))) = 1 ∧
    rk (mkBase .inv) (mkBase (.cyc ⟨0, by decide⟩)) = k + 1 ∧
    rk (mkBase .inv) (mkBase .inv) = 2 * k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk; have hq1s := length_q1sIdx hk
  dsimp only
  refine ⟨rk_base_eq_1 φ hk1 rfl rfl, ?_, ?_, rk_base_eq_1 φ hk1 rfl rfl, ?_, ?_,
    rk_base_eq_1 φ hk1 rfl rfl, ?_, ?_, rk_base_eq_1 φ hk1 rfl rfl, ?_, ?_,
    rk_base_eq_1 φ hk1 rfl rfl, rk_base_eq_2 φ hk1 rfl rfl, ?_, ?_, ?_,
    rk_base_eq_1 φ hk1 rfl rfl, ?_, ?_, ?_, rk_base_eq_1 φ hk1 rfl rfl, ?_, ?_,
    rk_base_eq_1 φ hk1 rfl rfl, ?_, ?_⟩
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k))
      (post := priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k) ++ [mkN3 (.cy ⟨0, by dsimp [numTargets]; have := qToDR_clauses_pos φ; omega⟩)] ++ priv3 none (q1Idx k))
      (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.cyc ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨1, by decide⟩)) (q1Idx k))
      (post := priv3 (some (.trig ⟨1, by decide⟩)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨2, by decide⟩)) (q1Idx k))
      (post := priv3 (some (.trig ⟨2, by decide⟩)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some (.trig ⟨3, by decide⟩)) (q1Idx k))
      (post := priv3 (some (.trig ⟨3, by decide⟩)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · exact rank_base_split φ hk1 rfl (pre := [mkN3 (.trig ⟨2, by decide⟩), mkN3 (.cyc ⟨1, by decide⟩)])
      (post := priv3 (some (.cyc ⟨0, by decide⟩)) (q1sIdx k) ++ [mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some (.cyc ⟨0, by decide⟩)) (q2Idx k))
      (by simp [deg3kPref, List.append_assoc])
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.trig ⟨2, by decide⟩), mkN3 (.cyc ⟨1, by decide⟩), mkN3 .inv] ++ priv3 (some (.cyc ⟨0, by decide⟩)) (q1sIdx k))
      (post := priv3 (some (.cyc ⟨0, by decide⟩)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some (.cyc ⟨1, by decide⟩)) (q1Idx k))
      (post := mkN3 (.trig ⟨1, by decide⟩) :: priv3 (some (.cyc ⟨1, by decide⟩)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some (.cyc ⟨1, by decide⟩)) (q1Idx k) ++ [mkN3 (.cyc ⟨0, by decide⟩)])
      (post := priv3 (some (.cyc ⟨1, by decide⟩)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (.cyc ⟨0, by decide⟩)] ++ priv3 (some (.cyc ⟨2, by decide⟩)) (q1Idx k))
      (post := priv3 (some (.cyc ⟨2, by decide⟩)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
  · rw [rank_base_split φ hk1 rfl (pre := [mkN3 (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))] ++ priv3 (some .inv) (q1Idx k))
      (post := priv3 (some .inv) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]; simp [priv3]; omega
  · rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega

private theorem stage2a_close_chain_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosedP μ₁ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  have hstep0 : ∃ μa : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μa ∧
      PadsLockedP hk1 μa ∧
      μa.val (mkBase (.trig ⟨0, by decide⟩)) ≠ mkBase (.cy ⟨0, by dsimp [numTargets]; omega⟩) := by
    by_cases hr0 : μ₀.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.cy ⟨0, by dsimp [numTargets]; omega⟩)
    · have hr0_y0 : (deg3kPi2Profile φ hk1).rank (mkBase (.trig ⟨0, by decide⟩))
          (mkBase (.cy ⟨0, by dsimp [numTargets]; omega⟩)) = 2 * k + 1 := by
        rw [rank_base_split φ hk1 rfl
          (pre := [mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k) ++
                  [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k))
          (post := priv3 none (q1Idx k)) (by simp [deg3kPref, List.append_assoc])]
        simp [priv3]; omega
      have hr0_r3 := (c3r_ranks_p φ hk).2.1
      have hr3_ge : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (.trig ⟨3, by decide⟩))
          (μ₀.val (mkBase (.trig ⟨3, by decide⟩))) := by
        rcases partner_base_mem hk1 hacc₀ hpad₀ (u := .trig ⟨3, by decide⟩) rfl with hself | ⟨w, hw, hmem⟩
        · rw [hself, (c3r_ranks_p φ hk).2.2.2.2.2.2.2.2.2.2.2.1]; omega
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
          rcases hmem with h | h <;> cases h
          · have := congrArg μ₀.val hw; rw [μ₀.property, hr0] at this; cases this
          · rw [hw, (c3r_ranks_p φ hk).2.2.2.2.2.2.2.2.2.2.1]
      have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀
          (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.trig ⟨3, by decide⟩)) :=
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
         (by rw [hr0]; intro h; cases h),
         (by rw [hr0, hr0_r3, hr0_y0]; omega),
         (by rw [(c3r_ranks_p φ hk).2.2.2.2.2.2.2.2.2.1]; omega)⟩
      let μa := blockingMove μ₀ ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
      refine ⟨μa, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
        padsLockedP_of_bm_nonpad hk1 hpad₀ _ _ hbp, ?_⟩
      rw [bm_val_left]; intro h; cases h
    · exact ⟨μ₀, .refl, hpad₀, hr0⟩
  rcases hstep0 with ⟨μa, hra, hpada, hr0_ne⟩
  have hind : ∀ n : ℕ, n ≤ numTargets (qToDR φ) →
      ∃ μ : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa μ ∧
        PadsLockedP hk1 μ ∧
        (∀ i : Fin (numTargets (qToDR φ)), i.val < n → μ.val (mkBase (.cy i)) = mkBase (.cx i)) ∧
        (n = 0 → μ.val (mkBase (.trig ⟨0, by decide⟩)) ≠ mkBase (.cy ⟨0, by dsimp [numTargets]; omega⟩)) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨μa, .refl, hpada, fun i hi => by omega, fun _ => hr0_ne⟩
    | succ m ih =>
      intro hle
      obtain ⟨μ, hr, hpad, hcl, hr0'⟩ := ih (by omega)
      have hacc := kReachable_isAcceptable_p (kReachable_isAcceptable_p hacc₀ hra) hr
      let j : Fin (numTargets (qToDR φ)) := ⟨m, by omega⟩
      by_cases hjm : μ.val (mkBase (.cy j)) = mkBase (.cx j)
      · refine ⟨μ, hr, hpad, fun i hi => ?_, fun h => by omega⟩
        by_cases him : i.val < m
        · exact hcl i him
        · have hij : i = j := Fin.ext (by dsimp [j]; omega)
          rw [hij]; exact hjm
      · have hj_self : μ.val (mkBase (.cy j)) = mkBase (.cy j) := by
          rcases partner_base_mem hk1 hacc hpad (u := .cy j) rfl with hs | ⟨w, hw, hmem⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
            rcases hmem with h | h
            · cases h; split_ifs at hw with hm0
              · have := congrArg μ.val hw; rw [μ.property] at this
                have hj0 : j = ⟨0, by dsimp [numTargets]; omega⟩ := Fin.ext hm0
                rw [hj0] at this; exact False.elim (hr0' hm0 this.symm)
              · dsimp [j] at hm0
                have hprev := hcl ⟨m - 1, by omega⟩ (by dsimp; omega)
                have hcx : μ.val (mkBase (.cx ⟨m - 1, by omega⟩)) = mkBase (.cy ⟨m - 1, by omega⟩) := by
                  have := congrArg μ.val hprev; rw [μ.property] at this; exact this.symm
                have := congrArg μ.val hw; rw [μ.property, hcx] at this
                have := congrArg Fin.val (NonPad3k.cy.inj (Sum.inl.inj (Sum.inl.inj this)))
                dsimp [j] at this; omega
            · cases h; exact False.elim (hjm hw)
        have hx_ge : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (.cx j)) (μ.val (mkBase (.cx j))) := by
          rcases partner_base_mem hk1 hacc hpad (u := .cx j) rfl with hxs | ⟨u, hu, hum⟩
          · rw [hxs, rank_base_self φ hk1 rfl]
            simp only [deg3kPref, List.length_append, priv3, List.length_map, hq1, hq2]
            split_ifs <;> simp <;> omega
          · rw [hu]
            simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hum
            rcases hum with hum | hum
            · cases hum
              have := congrArg μ.val hu; rw [μ.property, hj_self] at this; cases this
            · split_ifs at hum with hlt
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hum
                rcases hum with hum | hum <;> cases hum
                · rw [rank_base_split φ hk1 rfl
                    (pre := [mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k))
                    (post := mkN3 (.cy ⟨j.val + 1, hlt⟩) :: priv3 (some (.cx j)) (q2Idx k))
                    (by simp [deg3kPref, hlt, List.append_assoc])]
                  simp [priv3]; omega
                · rw [rank_base_split φ hk1 rfl
                    (pre := [mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k) ++
                            [mkN3 (targetToNonPad (finToTarget (qToDR φ) j))])
                    (post := priv3 (some (.cx j)) (q2Idx k))
                    (by simp [deg3kPref, hlt, List.append_assoc])]
                  simp [priv3]; omega
              · simp only [List.mem_singleton] at hum; cases hum
                rw [rank_base_split φ hk1 rfl
                  (pre := [mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k))
                  (post := priv3 (some (.cx j)) (q2Idx k))
                  (by simp [deg3kPref, hlt, List.append_assoc])]
                simp [priv3]; omega
        have hy_x : (deg3kPi2Profile φ hk1).rank (mkBase (.cy j)) (mkBase (.cx j)) = k + 1 := by
          rw [rank_base_split φ hk1 rfl
            (pre := [mkN3 (if j.val = 0 then .trig ⟨0, by decide⟩ else .cx ⟨j.val - 1, by omega⟩)] ++
                    priv3 (some (.cy j)) (q1Idx k))
            (post := priv3 (some (.cy j)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
          simp [priv3]; omega
        have hy_s : (deg3kPi2Profile φ hk1).rank (mkBase (.cy j)) (mkBase (.cy j)) = 2 * k + 1 := by
          rw [rank_base_self φ hk1 rfl]; simp [deg3kPref, priv3]; omega
        have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ
            (mkBase (.cy j)) (mkBase (.cx j)) :=
          ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
           (by rw [hj_self]; intro h; cases h),
           (by rw [hj_self, hy_x, hy_s]; omega),
           (by rw [rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref]; rfl)]; omega)⟩
        let μ' := blockingMove μ ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
        refine ⟨μ', hr.tail ⟨hacc, _, _, hbp, rfl⟩,
          padsLockedP_of_bm_nonpad hk1 hpad _ _ hbp, ?_, fun h => by omega⟩
        intro i hi
        by_cases him : i.val < m
        · have hne_j : i ≠ j := fun h => by subst h; dsimp [j] at him; omega
          have hci := hcl i him
          have hne_mx : mkBase (.cy i) ≠ μ.val (mkBase (.cx j)) := by
            intro h
            have h1 := congrArg μ.val h; rw [μ.property, hci] at h1
            exact hne_j (NonPad3k.cx.inj (Sum.inl.inj (Sum.inl.inj h1)))
          rw [bm_val_other _ _ (fun h => hne_j (NonPad3k.cy.inj (Sum.inl.inj (Sum.inl.inj h))))
              (by intro h; cases h)
              (by rw [hj_self]; exact fun h => hne_j (NonPad3k.cy.inj (Sum.inl.inj (Sum.inl.inj h)))) hne_mx]
          exact hci
        · have hij : i = j := Fin.ext (by dsimp [j]; omega)
          rw [hij]; exact bm_val_left _ _
  obtain ⟨μ1, hr1, hpad1, hcl1, _⟩ := hind (numTargets (qToDR φ)) le_rfl
  exact ⟨μ1, hra.trans hr1, hpad1, fun j => hcl1 j j.isLt⟩

private theorem stage2b_lock_R_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosedP μ₁ ∧
      μ₁.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
      μ₁.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) ∧
      (∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ₁.val (mkBase w) = μ₀.val (mkBase w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have ⟨rr01, rr03, rr0s, _, rr10, rr1s, rr23, rr2c0, rr2s, rr30, rr32, rr3s,
        rc0r2, _, _, rc0c2, _, rc1c2, _, rc1r1, _, _, rc2c1, rc2s, _, _, _⟩ :=
    c3r_ranks_p φ hk
  have hr0_ne_y0 : ∀ {μ : Matching (Deg3kPi2V φ k)}, ChainClosedP μ →
      μ.val (mkBase (.trig ⟨0, by decide⟩)) ≠ mkBase (.cy ⟨0, by dsimp [numTargets]; omega⟩) := by
    intro μ hch h
    have := congrArg μ.val h; rw [μ.property, hch] at this; cases this
  have hstep1 : ∃ μ1 : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μ1 ∧
      PadsLockedP hk1 μ1 ∧ ChainClosedP μ1 ∧
      μ1.val (mkBase (.trig ⟨1, by decide⟩)) ≠ mkBase (.cyc ⟨1, by decide⟩) ∧
      (∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ1.val (mkBase w) = μ₀.val (mkBase w)) := by
    by_cases hr1c1 : μ₀.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩)
    · have hc1r1 : μ₀.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) := by
        have := congrArg μ₀.val hr1c1; rw [μ₀.property] at this; exact this.symm
      have hsub : ∃ μb : Matching (Deg3kPi2V φ k),
          KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μb ∧
          PadsLockedP hk1 μb ∧ ChainClosedP μb ∧
          μb.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
          μb.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) ∧
          (∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μb.val (mkBase w) = μ₀.val (mkBase w)) := by
        by_cases hc2c0 : μ₀.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩)
        · have hc0c2 : μ₀.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) := by
            have := congrArg μ₀.val hc2c0; rw [μ₀.property] at this; exact this.symm
          have hsub_r2 : ∃ μa : Matching (Deg3kPi2V φ k),
              KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μa ∧
              PadsLockedP hk1 μa ∧ ChainClosedP μa ∧
              μa.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
              μa.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) ∧
              μa.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) ∧
              (∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μa.val (mkBase w) = μ₀.val (mkBase w)) := by
            by_cases hr2r3 : μ₀.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩)
            · have hr3r2 : μ₀.val (mkBase (.trig ⟨3, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) := by
                have := congrArg μ₀.val hr2r3; rw [μ₀.property] at this; exact this.symm
              have hr0s : μ₀.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨0, by decide⟩) := by
                rcases partner_base_mem hk1 hacc₀ hpad₀ (u := .trig ⟨0, by decide⟩) rfl with hs | ⟨w, hw, hm0⟩
                · exact hs
                · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
                  rcases hm0 with (h | h) | h <;> cases h
                  · have := congrArg μ₀.val hw; rw [μ₀.property, hr1c1] at this; cases this
                  · have := congrArg μ₀.val hw; rw [μ₀.property, hr3r2] at this; cases this
                  · exact False.elim (hr0_ne_y0 hch₀ hw)
              have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀
                  (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.trig ⟨3, by decide⟩)) :=
                ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
                 (by rw [hr0s]; intro h; cases h),
                 (by rw [hr0s, rr03, rr0s]; omega), (by rw [hr3r2, rr30, rr32]; omega)⟩
              let μa := blockingMove μ₀ ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
              have hkeep : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μa.val (mkBase w) = μ₀.val (mkBase w) := by
                intro w hw
                exact bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
                  (by rw [hr0s]; exact fun h => hw (by cases h; trivial))
                  (by rw [hr3r2]; exact fun h => hw (by cases h; trivial))
              refine ⟨μa, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
                padsLockedP_of_bm_nonpad hk1 hpad₀ _ _ hbp,
                fun j => (hkeep (.cy j) (by simp [inC3R])).trans (hch₀ j), ?_, ?_, ?_, hkeep⟩
              · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                    (by rw [hr0s]; intro h; cases h) (by rw [hr3r2]; intro h; cases h)]; exact hc1r1
              · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                    (by rw [hr0s]; intro h; cases h) (by rw [hr3r2]; intro h; cases h)]; exact hc0c2
              · rw [← hr3r2]; exact bm_val_old_right _ _ (by rw [hr3r2]; intro h; cases h)
            · have hr2s : μ₀.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) := by
                rcases partner_base_mem hk1 hacc₀ hpad₀ (u := .trig ⟨2, by decide⟩) rfl with hs | ⟨w, hw, hm2⟩
                · exact hs
                · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
                  rcases hm2 with h | h <;> cases h
                  · exact False.elim (hr2r3 hw)
                  · have := congrArg μ₀.val hw; rw [μ₀.property, hc0c2] at this; cases this
              exact ⟨μ₀, .refl, hpad₀, hch₀, hc1r1, hc0c2, hr2s, fun _ _ => rfl⟩
          rcases hsub_r2 with ⟨μa, hra, hpada, hcha, hc1a, hc0a, hr2a, hkeepa⟩
          have hacca := kReachable_isAcceptable_p hacc₀ hra
          have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa
              (mkBase (.cyc ⟨0, by decide⟩)) (mkBase (.trig ⟨2, by decide⟩)) :=
            ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
             (by rw [hc0a]; intro h; cases h),
             (by rw [hc0a, rc0r2, rc0c2]; omega), (by rw [hr2a, rr2c0, rr2s]; omega)⟩
          let μb := blockingMove μa ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
          have hkeepb : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μb.val (mkBase w) = μa.val (mkBase w) := by
            intro w hw
            exact bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
              (by rw [hc0a]; exact fun h => hw (by cases h; trivial))
              (by rw [hr2a]; exact fun h => hw (by cases h; trivial))
          refine ⟨μb, hra.tail ⟨hacca, _, _, hbp, rfl⟩,
            padsLockedP_of_bm_nonpad hk1 hpada _ _ hbp,
            fun j => (hkeepb (.cy j) (by simp [inC3R])).trans (hcha j), ?_, ?_,
            fun w hw => (hkeepb w hw).trans (hkeepa w hw)⟩
          · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                (by rw [hc0a]; intro h; cases h) (by rw [hr2a]; intro h; cases h)]; exact hc1a
          · rw [← hc0a]; exact bm_val_old_left _ _ (by rw [hc0a]; intro h; cases h)
        · have hc2s : μ₀.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) := by
            rcases partner_base_mem hk1 hacc₀ hpad₀ (u := .cyc ⟨2, by decide⟩) rfl with hs | ⟨w, hw, hm2⟩
            · exact hs
            · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
              rcases hm2 with h | h <;> cases h
              · exact False.elim (hc2c0 hw)
              · have := congrArg μ₀.val hw; rw [μ₀.property, hc1r1] at this; cases this
          exact ⟨μ₀, .refl, hpad₀, hch₀, hc1r1, hc2s, fun _ _ => rfl⟩
      rcases hsub with ⟨μb, hrb, hpadb, hchb, hc1b, hc2b, hkeepb⟩
      have haccb := kReachable_isAcceptable_p hacc₀ hrb
      have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μb
          (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) :=
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
         (by rw [hc1b]; intro h; cases h),
         (by rw [hc1b, rc1c2, rc1r1]; omega), (by rw [hc2b, rc2c1, rc2s]; omega)⟩
      let μ1 := blockingMove μb ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep1 : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ1.val (mkBase w) = μb.val (mkBase w) := by
        intro w hw
        exact bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
          (by rw [hc1b]; exact fun h => hw (by cases h; trivial))
          (by rw [hc2b]; exact fun h => hw (by cases h; trivial))
      refine ⟨μ1, hrb.tail ⟨haccb, _, _, hbp, rfl⟩,
        padsLockedP_of_bm_nonpad hk1 hpadb _ _ hbp,
        fun j => (hkeep1 (.cy j) (by simp [inC3R])).trans (hchb j), ?_,
        fun w hw => (hkeep1 w hw).trans (hkeepb w hw)⟩
      · have hr1s : μ1.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) := by
          rw [← hc1b]; exact bm_val_old_left _ _ (by rw [hc1b]; intro h; cases h)
        rw [hr1s]; intro h; cases h
    · exact ⟨μ₀, .refl, hpad₀, hch₀, hr1c1, fun _ _ => rfl⟩
  rcases hstep1 with ⟨μ1, hr1, hpad1, hch1, hr1_ne_c1, hkeep1⟩
  have hacc1 := kReachable_isAcceptable_p hacc₀ hr1
  have hstep2 : ∃ μ2 : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ1 μ2 ∧
      PadsLockedP hk1 μ2 ∧ ChainClosedP μ2 ∧
      μ2.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
      (∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ2.val (mkBase w) = μ1.val (mkBase w)) := by
    by_cases hr01 : μ1.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩)
    · exact ⟨μ1, .refl, hpad1, hch1, hr01, fun _ _ => rfl⟩
    · have hr1s : μ1.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) := by
        rcases partner_base_mem hk1 hacc1 hpad1 (u := .trig ⟨1, by decide⟩) rfl with hs | ⟨w, hw, hm1⟩
        · exact hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
          rcases hm1 with h | h <;> cases h
          · exact False.elim (hr1_ne_c1 hw)
          · have := congrArg μ1.val hw; rw [μ1.property] at this; exact False.elim (hr01 this.symm)
      have hr0_cases : μ1.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨0, by decide⟩) ∨
          μ1.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) := by
        rcases partner_base_mem hk1 hacc1 hpad1 (u := .trig ⟨0, by decide⟩) rfl with hs | ⟨w, hw, hm0⟩
        · exact Or.inl hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
          rcases hm0 with (h | h) | h <;> cases h
          · exact False.elim (hr01 hw)
          · exact Or.inr hw
          · exact False.elim (hr0_ne_y0 hch1 hw)
      have hr0_ge : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (.trig ⟨0, by decide⟩))
          (μ1.val (mkBase (.trig ⟨0, by decide⟩))) := by
        rcases hr0_cases with h | h <;> rw [h]
        · rw [rr0s]; omega
        · rw [rr03]
      have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ1
          (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.trig ⟨1, by decide⟩)) :=
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
         hr01, (by rw [rr01]; omega), (by rw [hr1s, rr10, rr1s]; omega)⟩
      let μ2 := blockingMove μ1 ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep2 : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ2.val (mkBase w) = μ1.val (mkBase w) := by
        intro w hw
        refine bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial)) ?_
          (by rw [hr1s]; exact fun h => hw (by cases h; trivial))
        rcases hr0_cases with h | h <;> (rw [h]; exact fun h' => hw (by cases h'; trivial))
      exact ⟨μ2, Relation.ReflTransGen.single ⟨hacc1, _, _, hbp, rfl⟩,
        padsLockedP_of_bm_nonpad hk1 hpad1 _ _ hbp,
        fun j => (hkeep2 (.cy j) (by simp [inC3R])).trans (hch1 j), bm_val_left _ _, hkeep2⟩
  rcases hstep2 with ⟨μ2, hr2, hpad2, hch2, hr01_2, hkeep2⟩
  have hacc2 := kReachable_isAcceptable_p hacc1 hr2
  by_cases hr23 : μ2.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩)
  · exact ⟨μ2, hr1.trans hr2, hpad2, hch2, hr01_2, hr23, fun w hw => (hkeep2 w hw).trans (hkeep1 w hw)⟩
  · have hr3s : μ2.val (mkBase (.trig ⟨3, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) := by
      rcases partner_base_mem hk1 hacc2 hpad2 (u := .trig ⟨3, by decide⟩) rfl with hs | ⟨w, hw, hm3⟩
      · exact hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm3
        rcases hm3 with h | h <;> cases h
        · have := congrArg μ2.val hw; rw [μ2.property, hr01_2] at this; cases this
        · have := congrArg μ2.val hw; rw [μ2.property] at this; exact False.elim (hr23 this.symm)
    have hr2_cases : μ2.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) ∨
        μ2.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
      rcases partner_base_mem hk1 hacc2 hpad2 (u := .trig ⟨2, by decide⟩) rfl with hs | ⟨w, hw, hm2⟩
      · exact Or.inl hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
        rcases hm2 with h | h <;> cases h
        · exact False.elim (hr23 hw)
        · exact Or.inr hw
    have hr2_ge : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (.trig ⟨2, by decide⟩))
        (μ2.val (mkBase (.trig ⟨2, by decide⟩))) := by
      rcases hr2_cases with h | h <;> rw [h]
      · rw [rr2s]; omega
      · rw [rr2c0]
    have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ2
        (mkBase (.trig ⟨2, by decide⟩)) (mkBase (.trig ⟨3, by decide⟩)) :=
      ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
       hr23, (by rw [rr23]; omega), (by rw [hr3s, rr32, rr3s]; omega)⟩
    let μ3 := blockingMove μ2 ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
    have hkeep3 : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ3.val (mkBase w) = μ2.val (mkBase w) := by
      intro w hw
      refine bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial)) ?_
        (by rw [hr3s]; exact fun h => hw (by cases h; trivial))
      rcases hr2_cases with h | h <;> (rw [h]; exact fun h' => hw (by cases h'; trivial))
    refine ⟨μ3, (hr1.trans hr2).tail ⟨hacc2, _, _, hbp, rfl⟩,
      padsLockedP_of_bm_nonpad hk1 hpad2 _ _ hbp,
      fun j => (hkeep3 (.cy j) (by simp [inC3R])).trans (hch2 j), ?_, bm_val_left _ _,
      fun w hw => (hkeep3 w hw).trans ((hkeep2 w hw).trans (hkeep1 w hw))⟩
    · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
          (by rcases hr2_cases with h | h <;> (rw [h]; intro h'; cases h'))
          (by rw [hr3s]; intro h; cases h)]
      exact hr01_2

private theorem stage2b_finish_busy_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀)
    (hr01 : μ₀.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩))
    (hr23 : μ₀.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩))
    (hinv : μ₀.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosedP μ₁ ∧
      ActiveStateP μ₁ ∧
      μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, rc0c2, rc0s, rc1c2, rc1c0, _, _, rc2c0, rc2c1, rc2s, _, _, _⟩ :=
    c3r_ranks_p φ hk
  have hnot01 : ∃ μa : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μa ∧
      PadsLockedP hk1 μa ∧ ChainClosedP μa ∧
      μa.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
      μa.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) ∧
      μa.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) ∧
      μa.val (mkBase (.cyc ⟨0, by decide⟩)) ≠ mkBase (.cyc ⟨1, by decide⟩) := by
    by_cases h01 : μ₀.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩)
    · have h10 : μ₀.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
        have := congrArg μ₀.val h01; rw [μ₀.property] at this; exact this.symm
      have hc2s : μ₀.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) := by
        rcases partner_base_mem hk1 hacc₀ hpad₀ (u := .cyc ⟨2, by decide⟩) rfl with hs | ⟨w, hw, hm2⟩
        · exact hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
          rcases hm2 with h | h <;> cases h
          · have := congrArg μ₀.val hw; rw [μ₀.property, h01] at this; cases this
          · have := congrArg μ₀.val hw; rw [μ₀.property, h10] at this; cases this
      have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀
          (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) :=
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
         (by rw [h10]; intro h; cases h),
         (by rw [h10, rc1c2, rc1c0]; omega), (by rw [hc2s, rc2c1, rc2s]; omega)⟩
      let μa := blockingMove μ₀ ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep : ∀ w : NonPad3k (qToDR φ), (∀ i, w ≠ .cyc i) → μa.val (mkBase w) = μ₀.val (mkBase w) := by
        intro w hw
        exact bm_val_other _ _ (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
          (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [h10]; exact fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [hc2s]; exact fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
      refine ⟨μa, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
        padsLockedP_of_bm_nonpad hk1 hpad₀ _ _ hbp,
        fun j => (hkeep _ (by intro _ h; cases h)).trans (hch₀ j),
        (hkeep _ (by intro _ h; cases h)).trans hr01,
        (hkeep _ (by intro _ h; cases h)).trans hr23,
        (hkeep _ (by intro _ h; cases h)).trans hinv, ?_⟩
      have hc0s : μa.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
        rw [← h10]; exact bm_val_old_left _ _ (by rw [h10]; intro h; cases h)
      rw [hc0s]; intro h; cases h
    · exact ⟨μ₀, .refl, hpad₀, hch₀, hr01, hr23, hinv, h01⟩
  rcases hnot01 with ⟨μa, hra, hpada, hcha, hr01a, hr23a, hinva, hne01⟩
  have hacca := kReachable_isAcceptable_p hacc₀ hra
  have hr10a : μa.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.trig ⟨0, by decide⟩) := by
    have := congrArg μa.val hr01a; rw [μa.property] at this; exact this.symm
  by_cases h02 : μa.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩)
  · have hc20 : μa.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
      have := congrArg μa.val h02; rw [μa.property] at this; exact this.symm
    have hc1s : μa.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
      rcases partner_base_mem hk1 hacca hpada (u := .cyc ⟨1, by decide⟩) rfl with hs | ⟨w, hw, hm1⟩
      · exact hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
        rcases hm1 with h | h | h <;> cases h
        · have := congrArg μa.val hw; rw [μa.property, hc20] at this; cases this
        · have := congrArg μa.val hw; rw [μa.property, h02] at this; cases this
        · have := congrArg μa.val hw; rw [μa.property, hr10a] at this; cases this
    exact ⟨μa, hra, hpada, hcha, ⟨hr01a, hr23a, h02, hc1s⟩, hinva⟩
  · have hc0s : μa.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
      rcases partner_base_mem hk1 hacca hpada (u := .cyc ⟨0, by decide⟩) rfl with hs | ⟨w, hw, hm0⟩
      · exact hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
        rcases hm0 with (h | h | h) | h <;> cases h
        · have := congrArg μa.val hw; rw [μa.property, hr23a] at this; cases this
        · exact False.elim (hne01 hw)
        · have := congrArg μa.val hw; rw [μa.property, hinva] at this; cases this
        · exact False.elim (h02 hw)
    have hc2_cases : μa.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) ∨
        μa.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
      rcases partner_base_mem hk1 hacca hpada (u := .cyc ⟨2, by decide⟩) rfl with hs | ⟨w, hw, hm2⟩
      · exact Or.inl hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
        rcases hm2 with h | h <;> cases h
        · have := congrArg μa.val hw; rw [μa.property, hc0s] at this; cases this
        · exact Or.inr hw
    have hc2_ge : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (.cyc ⟨2, by decide⟩))
        (μa.val (mkBase (.cyc ⟨2, by decide⟩))) := by
      rcases hc2_cases with h | h <;> rw [h]
      · rw [rc2s]; omega
      · rw [rc2c1]
    have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa
        (mkBase (.cyc ⟨0, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) :=
      ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
       h02, (by rw [hc0s, rc0c2, rc0s]; omega), (by rw [rc2c0]; omega)⟩
    let μ1 := blockingMove μa ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
    have hkeep : ∀ w : NonPad3k (qToDR φ), (∀ i, w ≠ .cyc i) → μ1.val (mkBase w) = μa.val (mkBase w) := by
      intro w hw
      refine bm_val_other _ _ (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
        (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
        (by rw [hc0s]; exact fun h => hw _ (Sum.inl.inj (Sum.inl.inj h))) ?_
      rcases hc2_cases with h | h <;> (rw [h]; exact fun h' => hw _ (Sum.inl.inj (Sum.inl.inj h')))
    have hc1s : μ1.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
      rcases hc2_cases with hc2s | hc21
      · have h1s : μa.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
          rcases partner_base_mem hk1 hacca hpada (u := .cyc ⟨1, by decide⟩) rfl with hs | ⟨w, hw, hm1⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
            rcases hm1 with h | h | h <;> cases h
            · have := congrArg μa.val hw; rw [μa.property, hc2s] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, hc0s] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, hr10a] at this; cases this
        rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
            (by rw [hc0s]; intro h; cases h) (by rw [hc2s]; intro h; cases h)]; exact h1s
      · rw [← hc21]; exact bm_val_old_right _ _ (by rw [hc21]; intro h; cases h)
    exact ⟨μ1, hra.tail ⟨hacca, _, _, hbp, rfl⟩,
      padsLockedP_of_bm_nonpad hk1 hpada _ _ hbp,
      fun j => (hkeep _ (by intro _ h; cases h)).trans (hcha j),
      ⟨(hkeep _ (by intro _ h; cases h)).trans hr01a,
       (hkeep _ (by intro _ h; cases h)).trans hr23a, bm_val_left _ _, hc1s⟩,
      (hkeep _ (by intro _ h; cases h)).trans hinva⟩

private theorem stage2b_finish_free_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀)
    (hr01 : μ₀.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩))
    (hr23 : μ₀.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩))
    (hinv_ne : μ₀.val (mkBase .inv) ≠ mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosedP μ₁ ∧
      QuietStateP μ₁ ∧
      (∀ w : NonPad3k (qToDR φ), (∀ i, w ≠ .cyc i) → w ≠ .inv → μ₁.val (mkBase w) = μ₀.val (mkBase w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        _, rc0c1, rc0inv, rc0c2, rc0s, rc1c2, rc1c0, _, rc1s, _, rc2c1, rc2s, _, rinv_c0, rinv_s⟩ :=
    c3r_ranks_p φ hk
  have hr10 : μ₀.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.trig ⟨0, by decide⟩) := by
    have := congrArg μ₀.val hr01; rw [μ₀.property] at this; exact this.symm
  by_cases hc0inv : μ₀.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase .inv
  · by_cases h12 : μ₀.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩)
    · exact ⟨μ₀, .refl, hpad₀, hch₀, ⟨hr01, hr23, hc0inv, h12⟩, fun _ _ _ => rfl⟩
    · have hc1s : μ₀.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
        rcases partner_base_mem hk1 hacc₀ hpad₀ (u := .cyc ⟨1, by decide⟩) rfl with hs | ⟨w, hw, hm1⟩
        · exact hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
          rcases hm1 with h | h | h <;> cases h
          · exact False.elim (h12 hw)
          · have := congrArg μ₀.val hw; rw [μ₀.property, hc0inv] at this; cases this
          · have := congrArg μ₀.val hw; rw [μ₀.property, hr10] at this; cases this
      have hc2s : μ₀.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) := by
        rcases partner_base_mem hk1 hacc₀ hpad₀ (u := .cyc ⟨2, by decide⟩) rfl with hs | ⟨w, hw, hm2⟩
        · exact hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
          rcases hm2 with h | h <;> cases h
          · have := congrArg μ₀.val hw; rw [μ₀.property, hc0inv] at this; cases this
          · have := congrArg μ₀.val hw; rw [μ₀.property, hc1s] at this; cases this
      have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀
          (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) :=
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
         h12, (by rw [hc1s, rc1c2, rc1s]; omega), (by rw [hc2s, rc2c1, rc2s]; omega)⟩
      let μ1 := blockingMove μ₀ ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep : ∀ w : NonPad3k (qToDR φ), w ≠ .cyc ⟨1, by decide⟩ → w ≠ .cyc ⟨2, by decide⟩ →
          μ1.val (mkBase w) = μ₀.val (mkBase w) := by
        intro w h1 h2
        exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj (Sum.inl.inj h)))
          (fun h => h2 (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [hc1s]; exact fun h => h1 (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [hc2s]; exact fun h => h2 (Sum.inl.inj (Sum.inl.inj h)))
      exact ⟨μ1, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
        padsLockedP_of_bm_nonpad hk1 hpad₀ _ _ hbp,
        fun j => (hkeep _ (by intro h; cases h) (by intro h; cases h)).trans (hch₀ j),
        ⟨(hkeep _ (by intro h; cases h) (by intro h; cases h)).trans hr01,
         (hkeep _ (by intro h; cases h) (by intro h; cases h)).trans hr23,
         (hkeep _ (by intro h; cases h) (by intro h; cases h)).trans hc0inv, bm_val_left _ _⟩,
        fun w hw _ => hkeep w (hw _) (hw _)⟩
  · have hinvs : μ₀.val (mkBase .inv) = mkBase .inv := by
      rcases partner_base_mem hk1 hacc₀ hpad₀ (u := .inv) rfl with hs | ⟨w, hw, hmi⟩
      · exact hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmi
        rcases hmi with h | h <;> cases h
        · exact False.elim (hinv_ne hw)
        · have := congrArg μ₀.val hw; rw [μ₀.property] at this; exact False.elim (hc0inv this.symm)
    have hnot02 : ∃ μa : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μa ∧
        PadsLockedP hk1 μa ∧ ChainClosedP μa ∧
        μa.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
        μa.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) ∧
        μa.val (mkBase .inv) = mkBase .inv ∧
        μa.val (mkBase (.cyc ⟨0, by decide⟩)) ≠ mkBase (.cyc ⟨2, by decide⟩) ∧
        (∀ w : NonPad3k (qToDR φ), (∀ i, w ≠ .cyc i) → w ≠ .inv → μa.val (mkBase w) = μ₀.val (mkBase w)) := by
      by_cases h02 : μ₀.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩)
      · have h20 : μ₀.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
          have := congrArg μ₀.val h02; rw [μ₀.property] at this; exact this.symm
        have hc1s : μ₀.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
          rcases partner_base_mem hk1 hacc₀ hpad₀ (u := .cyc ⟨1, by decide⟩) rfl with hs | ⟨w, hw, hm1⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
            rcases hm1 with h | h | h <;> cases h
            · have := congrArg μ₀.val hw; rw [μ₀.property, h20] at this; cases this
            · have := congrArg μ₀.val hw; rw [μ₀.property, h02] at this; cases this
            · have := congrArg μ₀.val hw; rw [μ₀.property, hr10] at this; cases this
        have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀
            (mkBase (.cyc ⟨0, by decide⟩)) (mkBase (.cyc ⟨1, by decide⟩)) :=
          ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
           (by rw [h02]; intro h; cases h),
           (by rw [h02, rc0c1, rc0c2]; omega), (by rw [hc1s, rc1c0, rc1s]; omega)⟩
        let μa := blockingMove μ₀ ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
        have hkeep : ∀ w : NonPad3k (qToDR φ), (∀ i, w ≠ .cyc i) → μa.val (mkBase w) = μ₀.val (mkBase w) := by
          intro w hw
          exact bm_val_other _ _ (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
            (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
            (by rw [h02]; exact fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
            (by rw [hc1s]; exact fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
        refine ⟨μa, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
          padsLockedP_of_bm_nonpad hk1 hpad₀ _ _ hbp,
          fun j => (hkeep _ (by intro _ h; cases h)).trans (hch₀ j),
          (hkeep _ (by intro _ h; cases h)).trans hr01,
          (hkeep _ (by intro _ h; cases h)).trans hr23,
          (hkeep _ (by intro _ h; cases h)).trans hinvs, ?_, fun w hw _ => hkeep w hw⟩
        rw [bm_val_left]; intro h; cases h
      · exact ⟨μ₀, .refl, hpad₀, hch₀, hr01, hr23, hinvs, h02, fun _ _ _ => rfl⟩
    rcases hnot02 with ⟨μa, hra, hpada, hcha, hr01a, hr23a, hinvsa, hne02, hkeepa⟩
    have hacca := kReachable_isAcceptable_p hacc₀ hra
    have hr10a : μa.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.trig ⟨0, by decide⟩) := by
      have := congrArg μa.val hr01a; rw [μa.property] at this; exact this.symm
    have h12_res : ∃ μb : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa μb ∧
        PadsLockedP hk1 μb ∧ ChainClosedP μb ∧
        μb.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
        μb.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) ∧
        μb.val (mkBase .inv) = mkBase .inv ∧
        μb.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) ∧
        μb.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) ∧
        (∀ w : NonPad3k (qToDR φ), (∀ i, w ≠ .cyc i) → w ≠ .inv → μb.val (mkBase w) = μa.val (mkBase w)) := by
      by_cases h12 : μa.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩)
      · have h21 : μa.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
          have := congrArg μa.val h12; rw [μa.property] at this; exact this.symm
        have hc0s : μa.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
          rcases partner_base_mem hk1 hacca hpada (u := .cyc ⟨0, by decide⟩) rfl with hs | ⟨w, hw, hm0⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
            rcases hm0 with (h | h | h) | h <;> cases h
            · have := congrArg μa.val hw; rw [μa.property, hr23a] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, h12] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, hinvsa] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, h21] at this; cases this
        exact ⟨μa, .refl, hpada, hcha, hr01a, hr23a, hinvsa, h12, hc0s, fun _ _ _ => rfl⟩
      · have hc2s : μa.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) := by
          rcases partner_base_mem hk1 hacca hpada (u := .cyc ⟨2, by decide⟩) rfl with hs | ⟨w, hw, hm2⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
            rcases hm2 with h | h <;> cases h
            · have := congrArg μa.val hw; rw [μa.property] at this; exact False.elim (hne02 this.symm)
            · have := congrArg μa.val hw; rw [μa.property] at this; exact False.elim (h12 this.symm)
        have hc1_cases : μa.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) ∨
            μa.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
          rcases partner_base_mem hk1 hacca hpada (u := .cyc ⟨1, by decide⟩) rfl with hs | ⟨w, hw, hm1⟩
          · exact Or.inl hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
            rcases hm1 with h | h | h <;> cases h
            · exact False.elim (h12 hw)
            · exact Or.inr hw
            · have := congrArg μa.val hw; rw [μa.property, hr10a] at this; cases this
        have hc1_ge : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (.cyc ⟨1, by decide⟩))
            (μa.val (mkBase (.cyc ⟨1, by decide⟩))) := by
          rcases hc1_cases with h | h <;> rw [h]
          · rw [rc1s]; omega
          · rw [rc1c0]
        have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa
            (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) :=
          ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
           h12, (by rw [rc1c2]; omega), (by rw [hc2s, rc2c1, rc2s]; omega)⟩
        let μb := blockingMove μa ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
        have hkeep : ∀ w : NonPad3k (qToDR φ), (∀ i, w ≠ .cyc i) → μb.val (mkBase w) = μa.val (mkBase w) := by
          intro w hw
          refine bm_val_other _ _ (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
            (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h))) ?_
            (by rw [hc2s]; exact fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
          rcases hc1_cases with h | h <;> (rw [h]; exact fun h' => hw _ (Sum.inl.inj (Sum.inl.inj h')))
        have hc0s : μb.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
          rcases hc1_cases with h1s | h10
          · have h0s : μa.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
              rcases partner_base_mem hk1 hacca hpada (u := .cyc ⟨0, by decide⟩) rfl with hs | ⟨w, hw, hm0⟩
              · exact hs
              · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
                rcases hm0 with (h | h | h) | h <;> cases h
                · have := congrArg μa.val hw; rw [μa.property, hr23a] at this; cases this
                · have := congrArg μa.val hw; rw [μa.property, h1s] at this; cases this
                · have := congrArg μa.val hw; rw [μa.property, hinvsa] at this; cases this
                · exact False.elim (hne02 hw)
            rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                (by rw [h1s]; intro h; cases h) (by rw [hc2s]; intro h; cases h)]; exact h0s
          · rw [← h10]; exact bm_val_old_left _ _ (by rw [h10]; intro h; cases h)
        exact ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
          padsLockedP_of_bm_nonpad hk1 hpada _ _ hbp,
          fun j => (hkeep _ (by intro _ h; cases h)).trans (hcha j),
          (hkeep _ (by intro _ h; cases h)).trans hr01a,
          (hkeep _ (by intro _ h; cases h)).trans hr23a,
          (hkeep _ (by intro _ h; cases h)).trans hinvsa, bm_val_left _ _, hc0s,
          fun w hw _ => hkeep w hw⟩
    rcases h12_res with ⟨μb, hrb, hpadb, hchb, hr01b, hr23b, hinvsb, h12b, hc0sb, hkeepb⟩
    have haccb := kReachable_isAcceptable_p hacca hrb
    have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μb
        (mkBase (.cyc ⟨0, by decide⟩)) (mkBase .inv) :=
      ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
       (by rw [hc0sb]; intro h; cases h),
       (by rw [hc0sb, rc0inv, rc0s]; omega), (by rw [hinvsb, rinv_c0, rinv_s]; omega)⟩
    let μ1 := blockingMove μb ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
    have hkeep1 : ∀ w : NonPad3k (qToDR φ), w ≠ .cyc ⟨0, by decide⟩ → w ≠ .inv → μ1.val (mkBase w) = μb.val (mkBase w) := by
      intro w h0 hi
      exact bm_val_other _ _ (fun h => h0 (Sum.inl.inj (Sum.inl.inj h)))
        (fun h => hi (Sum.inl.inj (Sum.inl.inj h)))
        (by rw [hc0sb]; exact fun h => h0 (Sum.inl.inj (Sum.inl.inj h)))
        (by rw [hinvsb]; exact fun h => hi (Sum.inl.inj (Sum.inl.inj h)))
    exact ⟨μ1, (hra.trans hrb).tail ⟨haccb, _, _, hbp, rfl⟩,
      padsLockedP_of_bm_nonpad hk1 hpadb _ _ hbp,
      fun j => (hkeep1 _ (by intro h; cases h) (by intro h; cases h)).trans (hchb j),
      ⟨(hkeep1 _ (by intro h; cases h) (by intro h; cases h)).trans hr01b,
       (hkeep1 _ (by intro h; cases h) (by intro h; cases h)).trans hr23b,
       bm_val_left _ _,
       (hkeep1 _ (by intro h; cases h) (by intro h; cases h)).trans h12b⟩,
      fun w hw hwi => (hkeep1 w (hw _) hwi).trans ((hkeepb w hw hwi).trans (hkeepa w hw hwi))⟩

private def isBVert3kP {φ : QFormula} : NonPad3k (qToDR φ) → Bool
  | .inv | .cyc _ | .trig _ | .cy _ | .cx _ => false
  | _ => true

private def isActiveBVert {φ : QFormula} (x : Fin φ.numX → Bool) : NonPad3kPi2 φ → Bool
  | Sum.inl u => isBVert3kP u
  | Sum.inr (v, nd) => decide (nd = pinFreeNode (x v))

private def bColor3kP {φ : QFormula} : NonPad3k (qToDR φ) → Bool
  | .b0 _ | .b1 _ | .b2 _ | .p1 _ | .p2 _ | .s0 _ | .s1 _ | .sA _ | .s2 _ | .e _ | .tout _ => true
  | _ => false

private def bColorP {φ : QFormula} : NonPad3kPi2 φ → Bool
  | Sum.inl u => bColor3kP u
  | Sum.inr _ => false

private theorem bColor3kP_slotVert {φ : QFormula} (s : ActiveSlot (qToDR φ)) :
    bColor3kP (slotVert3k s) = true := by
  rcases s with ⟨c, j⟩ | ⟨y, j⟩ <;> fin_cases j <;> rfl

private theorem bColor3kP_port0 {φ : QFormula} (cl : DRClauseId (qToDR φ)) :
    bColor3kP (port3k0 (qToDR φ) cl) = false := by
  rcases cl with c | y
  · rfl
  · dsimp [port3k0]; split_ifs <;> rfl

private theorem bColor3kP_port1 {φ : QFormula} (cl : DRClauseId (qToDR φ)) :
    bColor3kP (port3k1 (qToDR φ) cl) = false := by
  rcases cl with c | y
  · rfl
  · dsimp [port3k1]; split_ifs <;> rfl

private theorem hnp_privP {φ : QFormula} {k : ℕ} (o : PadOwner3kPi2 φ)
    (l : List (LocalPad k)) (w : NonPad3kPi2 φ) :
    Sum.inl w ∉ privP o l := by
  simp [privP]

private theorem mem_deg3kPref_of_embed {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {u v : NonPad3k (qToDR φ)}
    (hunch : deg3kPi2Pref φ k hk (mkBase u) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u)).map embedBase)
    (h : mkBase v ∈ deg3kPi2Pref φ k hk (mkBase u)) :
    mkN3 v ∈ deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u) := by
  rw [hunch, List.mem_map] at h
  rcases h with ⟨z, hz, hze⟩
  rcases z with w | ⟨o, p⟩
  · cases Sum.inl.inj (Sum.inl.inj hze); exact hz
  · rcases o with _ | _ <;> cases hze

private theorem bColorP_adj_ne {φ : QFormula} {k : ℕ} (hk : 1 ≤ k) (x : Fin φ.numX → Bool)
    {u v : NonPad3kPi2 φ}
    (hu : isActiveBVert x u = true) (hv : isActiveBVert x v = true)
    (hadj : (deg3kPi2Graph φ hk).Adj (Sum.inl u) (Sum.inl v)) :
    bColorP u ≠ bColorP v := by
  have hpin_to_s0 : ∀ (pv : Fin φ.numX) (pnd : PinNode) (w : NonPad3kPi2 φ),
      pnd = pinFreeNode (x pv) →
      (deg3kPi2Graph φ hk).Adj (mkPin pv pnd) (Sum.inl w) →
      isActiveBVert x w = true →
      ∃ c, w = Sum.inl (.s0 (Sum.inl c)) := by
    intro pv pnd w hpnd hadjw hwa
    change Sum.inl w ∈ deg3kPi2Pref φ k hk (mkPin pv pnd) at hadjw
    have hnep : pnd ≠ .p := by rw [hpnd]; cases x pv <;> decide
    cases pnd with
    | p => exact absurd rfl hnep
    | t =>
      simp only [deg3kPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_privP] at hadjw
      rcases hadjw with h | h
      · cases Sum.inl.inj h; simp [isActiveBVert, pinFreeNode] at hwa; cases hxv : x pv <;> simp [hxv] at hwa
      · exact ⟨pinPosCl φ pv, Sum.inl.inj h⟩
    | f =>
      simp only [deg3kPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_privP] at hadjw
      rcases hadjw with h | h
      · cases Sum.inl.inj h; simp [isActiveBVert, pinFreeNode] at hwa; cases hxv : x pv <;> simp [hxv] at hwa
      · exact ⟨pinNegCl φ pv, Sum.inl.inj h⟩
  rcases u with u1 | ⟨pv, pnd⟩
  · rcases v with v1 | ⟨pv, pnd⟩
    · simp only [isActiveBVert] at hu hv
      simp only [bColorP]
      have hmem : mkBase v1 ∈ deg3kPi2Pref φ k hk (mkBase u1) := hadj
      cases u1 with
      | inv | cyc _ | trig _ | cy _ | cx _ => simp [isBVert3kP] at hu
      | a0 y =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with h | h <;> cases h
        · simp [bColor3kP]
        · rw [bColor3kP_slotVert]; simp [bColor3kP]
      | b0 y | b1 y | b2 y | p1 y | p2 y | mA _ | mB _ =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with h | h | h <;> cases h
        · simp [clnOf, isBVert3kP] at hv
        · simp [bColor3kP]
        · simp [bColor3kP]
      | a1 y | a2 y =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with (h | h) | h <;> cases h <;> simp [bColor3kP]
      | c2 y =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        cases h; simp [bColor3kP]
      | q1 y =>
        by_cases hp : isPinOcc φ y
        · simp only [deg3kPi2Pref, hp, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_privP] at hmem
          cases Sum.inl.inj (Sum.inl.inj hmem); simp [bColor3kP]
        · have h := mem_deg3kPref_of_embed hk (by simp [deg3kPi2Pref, hp]) hmem
          simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
          rcases h with h | h <;> cases h
          · simp [bColor3kP]
          · rw [bColor3kP_slotVert]; simp [bColor3kP]
      | q2 y =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with h | h <;> cases h
        · simp [bColor3kP]
        · rw [bColor3kP_slotVert]; simp [bColor3kP]
      | s0 cl =>
        rcases cl with c | y
        · by_cases hc : c.val < 2 * φ.numX
          · simp only [deg3kPi2Pref, hc, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_privP] at hmem
            rcases hmem with (h | h) | h
            · split_ifs at h <;> cases h
            · cases Sum.inl.inj (Sum.inl.inj h); simp [bColor3kP]
            · cases Sum.inl.inj (Sum.inl.inj h); simp [bColor3kP]
          · have h := mem_deg3kPref_of_embed hk (by simp [deg3kPi2Pref, hc]) hmem
            simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
            rcases h with (h | h) | h <;> cases h
            · rw [bColor3kP_port0]; simp [bColor3kP]
            · simp [bColor3kP]
            · simp [bColor3kP]
        · have h := mem_deg3kPref_of_embed hk rfl hmem
          simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
          rcases h with (h | h) | h <;> cases h
          · rw [bColor3kP_port0]; simp [bColor3kP]
          · simp [bColor3kP]
          · simp [bColor3kP]
      | s1 cl =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with (h | h) | h <;> cases h
        · rw [bColor3kP_port1]; simp [bColor3kP]
        · simp [bColor3kP]
        · simp [bColor3kP]
      | gA cl =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with (h | h) | h <;> cases h
        · simp [bColor3kP]
        · simp [bColor3kP]
        · cases cl <;> simp [bColor3kP]
      | sA _ | s2 _ | gB _ =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with (h | h) | h <;> cases h <;> simp [bColor3kP, port3k2]
      | e cl =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with h | h | h <;> cases h
        · simp [clnOf, isBVert3kP] at hv
        · unfold parentE3k; dsimp only; split_ifs <;> simp [bColor3kP]
        · unfold gOut3k; cases cl <;> simp [bColor3kP]
      | tg t =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with (h | h) | h <;> cases h
        · unfold chainOut3k; split_ifs <;> simp [bColor3kP]
        · simp [bColor3kP]
        · simp [bColor3kP]
      | tout t =>
        have h := mem_deg3kPref_of_embed hk rfl hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at h
        rcases h with h | h | h <;> cases h
        · simp [clnOf, isBVert3kP] at hv
        · split_ifs <;> simp [bColor3kP]
        · split_ifs at hv ⊢
          · simp [bColor3kP]
          · simp [isBVert3kP] at hv
    · have hpnd : pnd = pinFreeNode (x pv) := of_decide_eq_true hv
      rcases hpin_to_s0 pv pnd (Sum.inl u1) hpnd hadj.symm hu with ⟨c, hc⟩
      cases Sum.inl.inj hc; simp [bColorP, bColor3kP]
  · have hpnd : pnd = pinFreeNode (x pv) := of_decide_eq_true hu
    rcases hpin_to_s0 pv pnd v hpnd hadj hv with ⟨c, rfl⟩
    simp [bColorP, bColor3kP]

private theorem stabilize_closed_bipartite_p {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (P : α → Prop) [DecidablePred P]
    {μ₀ : Matching α} (hacc₀ : IsAcceptable G μ₀)
    (hclosed₀ : ∀ x, P x → P (μ₀.val x))
    (col : Subtype P → Bool)
    (hcol : ∀ a b : Subtype P, G.Adj a.val b.val → col a ≠ col b) :
    ∃ ν : Matching α,
      KReachable G rank k μ₀ ν ∧
      (∀ x, ¬ P x → ν.val x = μ₀.val x) ∧
      (∀ a b, P a → P b → ¬ IsKBlockingPair G rank k ν a b) := by
  let GS : SimpleGraph (Subtype P) :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := fun _ _ h => h.symm
      loopless := fun a h => G.loopless a.val h }
  let rkS : Subtype P → Subtype P → ℕ := fun a b => rank a.val b.val
  let restr : ∀ (ν : Matching α), (∀ x, P x → P (ν.val x)) → Matching (Subtype P) :=
    fun ν hcl =>
      ⟨{ toFun := fun a => ⟨ν.val a.val, hcl a.val a.property⟩
         invFun := fun a => ⟨ν.val a.val, hcl a.val a.property⟩
         left_inv := fun a => Subtype.ext (ν.property a.val)
         right_inv := fun a => Subtype.ext (ν.property a.val) },
       fun a => Subtype.ext (ν.property a.val)⟩
  have haccS₀ : IsAcceptable GS (restr μ₀ hclosed₀) := fun a =>
    match hacc₀ a.val with | Or.inl hs => Or.inl (Subtype.ext hs) | Or.inr hadj => Or.inr hadj
  have hlift : ∀ {σ : Matching (Subtype P)},
      KReachable GS rkS k (restr μ₀ hclosed₀) σ →
      ∃ (ν : Matching α) (hcl : ∀ x, P x → P (ν.val x)),
        KReachable G rank k μ₀ ν ∧ (∀ x, ¬ P x → ν.val x = μ₀.val x) ∧ restr ν hcl = σ := by
    intro σ hr
    induction hr with
    | refl => exact ⟨μ₀, hclosed₀, .refl, fun _ _ => rfl, rfl⟩
    | @tail σm σ' _ hstep ih =>
      rcases ih with ⟨νm, hclm, hrm, hkeepm, hEqm⟩
      rcases hstep with ⟨_, a, b, hbp, rfl⟩
      have hacc_m := kReachable_isAcceptable_p hacc₀ hrm
      have hbpG : IsKBlockingPair G rank k νm a.val b.val :=
        ⟨hbp.1, fun h => hbp.2.1 (by rw [← hEqm]; exact Subtype.ext h),
         by have h1 := hbp.2.2.1; rw [← hEqm] at h1; exact h1,
         by have h2 := hbp.2.2.2; rw [← hEqm] at h2; exact h2⟩
      let ν' := blockingMove νm (G.ne_of_adj hbpG.1) hbpG.2.1
      have hkeep_step : ∀ x, ¬ P x → ν'.val x = νm.val x := fun x hnx =>
        bm_val_other _ _ (fun h => hnx (h ▸ a.property)) (fun h => hnx (h ▸ b.property))
          (fun h => hnx (h ▸ hclm a.val a.property)) (fun h => hnx (h ▸ hclm b.val b.property))
      have hcl' : ∀ x, P x → P (ν'.val x) := by
        intro x hx; by_contra hnx
        have h1 : νm.val (ν'.val x) = x := by
          have := hkeep_step (ν'.val x) hnx; rw [ν'.property] at this; exact this.symm
        have h3 := hclm (νm.val (ν'.val x)) (h1.symm ▸ hx)
        rw [νm.property] at h3; exact hnx h3
      have hEq' : restr ν' hcl' = blockingMove (restr νm hclm) (GS.ne_of_adj hbp.1)
          (by rw [hEqm]; exact hbp.2.1) := by
        apply Subtype.ext; apply Equiv.ext; intro u; apply Subtype.ext
        change blockingMoveFun νm a.val b.val u.val = (blockingMoveFun (restr νm hclm) a b u).val
        unfold blockingMoveFun
        by_cases h1 : u = a
        · subst h1; simp
        · have h1' : u.val ≠ a.val := fun h => h1 (Subtype.ext h)
          by_cases h2 : u = b
          · subst h2; simp [h1, h1']
          · have h2' : u.val ≠ b.val := fun h => h2 (Subtype.ext h)
            by_cases h3 : u = (restr νm hclm).val a
            · have h3' : u.val = νm.val a.val := congrArg Subtype.val h3
              rw [if_neg h1', if_neg h2', if_pos (Or.inl h3'), if_neg h1, if_neg h2, if_pos (Or.inl h3)]
            · have h3' : u.val ≠ νm.val a.val := fun h => h3 (Subtype.ext h)
              by_cases h4 : u = (restr νm hclm).val b
              · have h4' : u.val = νm.val b.val := congrArg Subtype.val h4
                rw [if_neg h1', if_neg h2', if_pos (Or.inr h4'), if_neg h1, if_neg h2, if_pos (Or.inr h4)]
              · have h4' : u.val ≠ νm.val b.val := fun h => h4 (Subtype.ext h)
                rw [if_neg h1', if_neg h2', if_neg (not_or.mpr ⟨h3', h4'⟩),
                  if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h3, h4⟩)]; rfl
      refine ⟨ν', hcl', hrm.tail ⟨hacc_m, a.val, b.val, hbpG, rfl⟩,
        fun x hnx => (hkeep_step x hnx).trans (hkeepm x hnx), by simpa [hEqm] using hEq'⟩
  obtain ⟨σ, hrS, hstS⟩ :=
    Roommates.Convergence.BipartiteWeak.weakConverges_of_two_coloring GS rkS hk col hcol (restr μ₀ hclosed₀) haccS₀
  obtain ⟨ν, hclν, hrν, hkeepν, hEqν⟩ := hlift hrS
  refine ⟨ν, hrν, hkeepν, fun a b ha hb hbp => ?_⟩
  apply hstS.2 ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨hbp.1, fun h => hbp.2.1 (by rw [← hEqν] at h; exact congrArg Subtype.val h),
    by have h1 := hbp.2.2.1; rw [← hEqν]; exact h1,
    by have h2 := hbp.2.2.2; rw [← hEqν]; exact h2⟩

private theorem base_mem_of_adj {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {u1 : NonPad3k (qToDR φ)} {v : NonPad3kPi2 φ}
    (hunch : deg3kPi2Pref φ k hk (mkBase u1) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u1)).map embedBase)
    (hadj : (deg3kPi2Graph φ hk).Adj (mkBase u1) (Sum.inl v)) :
    ∃ v1 : NonPad3k (qToDR φ), v = Sum.inl v1 ∧
      mkN3 v1 ∈ deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 u1) := by
  have hmem : Sum.inl v ∈ deg3kPi2Pref φ k hk (mkBase u1) := hadj
  rw [hunch, List.mem_map] at hmem
  rcases hmem with ⟨z, hz, hze⟩
  rcases z with w | ⟨o, p⟩
  · exact ⟨w, Sum.inl.inj hze.symm, hz⟩
  · rcases o with _ | _ <;> cases hze

private theorem rtl_ranks_p (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    let hk1 : 1 ≤ k := Nat.le_of_succ_le hk
    let hm := qToDR_clauses_pos φ
    (deg3kPi2Profile φ hk1).rank (mkBase (toutLast3k (qToDR φ) hm)) (mkBase (tgLast3k (qToDR φ) hm)) = k + 1 ∧
    (deg3kPi2Profile φ hk1).rank (mkBase (toutLast3k (qToDR φ) hm)) (mkBase .inv) = k + 2 ∧
    (deg3kPi2Profile φ hk1).rank (mkBase (toutLast3k (qToDR φ) hm)) (mkBase (toutLast3k (qToDR φ) hm)) = 2 * k + 2 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  have hnot_last : ¬ (numGates (qToDR φ) - 1 + 1 < numGates (qToDR φ)) := by dsimp [numGates, numCl]; omega
  have hunch_tl : deg3kPi2Pref φ k hk1 (mkBase (toutLast3k (qToDR φ) hm)) =
      (deg3kPref (qToDR φ) hm k hk1 (mkN3 (toutLast3k (qToDR φ) hm))).map embedBase := by
    simp [toutLast3k, deg3kPi2Pref]
  refine ⟨?_, ?_, ?_⟩
  · rw [rank_base_split φ hk1 hunch_tl
      (pre := [mkN3 (clnOf (.tout ⟨numGates (qToDR φ) - 1, by dsimp [numGates, numCl]; omega⟩))] ++
              priv3 (some (toutLast3k (qToDR φ) hm)) (q1Idx k))
      (post := mkN3 .inv :: priv3 (some (toutLast3k (qToDR φ) hm)) (q2Idx k))
      (by simp [toutLast3k, tgLast3k, deg3kPref, hnot_last, List.append_assoc])]
    simp [priv3]; omega
  · rw [rank_base_split φ hk1 hunch_tl
      (pre := [mkN3 (clnOf (.tout ⟨numGates (qToDR φ) - 1, by dsimp [numGates, numCl]; omega⟩))] ++
              priv3 (some (toutLast3k (qToDR φ) hm)) (q1Idx k) ++ [mkN3 (tgLast3k (qToDR φ) hm)])
      (post := priv3 (some (toutLast3k (qToDR φ) hm)) (q2Idx k))
      (by simp [toutLast3k, tgLast3k, deg3kPref, hnot_last, List.append_assoc])]
    simp [priv3]; omega
  · rw [rank_base_self φ hk1 hunch_tl]
    simp [toutLast3k, deg3kPref, hnot_last, priv3]; omega

private theorem no_bp_of_cyc {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)} (hq : QuietStateP μ)
    (i : Fin 3) (v : NonPad3kPi2 φ) :
    ¬ IsKBlockingPair (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ (mkBase (.cyc i)) (Sum.inl v) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  rcases hq with ⟨_, hr23, hc0inv, hc1c2⟩
  have ⟨_, _, _, _, _, _, rr23, _, _, _, _, _,
        _, _, rc0inv, rc0c2, _, rc1c2, _, _, _, _, _, _, _, _, _⟩ := c3r_ranks_p φ hk
  intro hbp
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ =>
    rcases base_mem_of_adj hk1 rfl hbp.1 with ⟨v1, rfl, hmem⟩
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with (h | h | h) | h <;> cases h
    · exact no_bp_of_rank_le_k hk1 (by rw [hr23, rr23]; exact hk1) (bp_symm_p hk1 hbp)
    · exact no_bp_of_rank_le_k hk1 (by rw [hc1c2, rc1c2]; exact hk1) (bp_symm_p hk1 hbp)
    · exact hbp.2.1 hc0inv
    · have hlt := hbp.2.2.1; rw [hc0inv, rc0inv, rc0c2] at hlt; omega
  | 1, _ => exact no_bp_of_rank_le_k hk1 (by rw [hc1c2, rc1c2]; exact hk1) hbp
  | 2, _ =>
    have hc2c1 : μ.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
      have := congrArg μ.val hc1c2; rw [μ.property] at this; exact this.symm
    rcases base_mem_of_adj hk1 rfl hbp.1 with ⟨v1, rfl, hmem⟩
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with h | h <;> cases h
    · have hlt := hbp.2.2.2; rw [hc0inv, rc0inv, rc0c2] at hlt; omega
    · exact hbp.2.1 hc2c1
  | _ + 3, h => omega

private theorem no_bp_of_trig {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)} (hq : QuietStateP μ)
    (i : Fin 4) (v : NonPad3kPi2 φ) :
    ¬ IsKBlockingPair (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ (mkBase (.trig i)) (Sum.inl v) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  rcases hq with ⟨hr01, hr23, _, hc1c2⟩
  have ⟨rr01, _, _, _, _, _, rr23, _, _, _, _, _,
        _, _, _, _, _, rc1c2, _, _, _, _, _, _, _, _, _⟩ := c3r_ranks_p φ hk
  intro hbp
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ => exact no_bp_of_rank_le_k hk1 (by rw [hr01, rr01]; exact hk1) hbp
  | 1, _ =>
    have hr10 : μ.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.trig ⟨0, by decide⟩) := by
      have := congrArg μ.val hr01; rw [μ.property] at this; exact this.symm
    rcases base_mem_of_adj hk1 rfl hbp.1 with ⟨v1, rfl, hmem⟩
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with h | h <;> cases h
    · exact no_bp_of_rank_le_k hk1 (by rw [hc1c2, rc1c2]; exact hk1) (bp_symm_p hk1 hbp)
    · exact hbp.2.1 hr10
  | 2, _ => exact no_bp_of_rank_le_k hk1 (by rw [hr23, rr23]; exact hk1) hbp
  | 3, _ =>
    have hr32 : μ.val (mkBase (.trig ⟨3, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) := by
      have := congrArg μ.val hr23; rw [μ.property] at this; exact this.symm
    rcases base_mem_of_adj hk1 rfl hbp.1 with ⟨v1, rfl, hmem⟩
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with h | h <;> cases h
    · exact no_bp_of_rank_le_k hk1 (by rw [hr01, rr01]; exact hk1) (bp_symm_p hk1 hbp)
    · exact hbp.2.1 hr32
  | _ + 4, h => omega

private theorem no_bp_of_nonB_base {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hch : ChainClosedP μ)
    (hq : QuietStateP μ)
    (htl : μ.val (mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))) =
      mkBase (tgLast3k (qToDR φ) (qToDR_clauses_pos φ)))
    (u1 : NonPad3k (qToDR φ)) (v : NonPad3kPi2 φ) (hnu : isBVert3kP u1 = false) :
    ¬ IsKBlockingPair (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ (mkBase u1) (Sum.inl v) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have ⟨rtl_tg, rtl_inv, _⟩ := rtl_ranks_p φ hk
  have rr01 := (c3r_ranks_p φ hk).1
  intro hbp
  cases u1 with
  | inv =>
    have hinv_c0 : μ.val (mkBase .inv) = mkBase (.cyc ⟨0, by decide⟩) := by
      have := congrArg μ.val hq.2.2.1; rw [μ.property] at this; exact this.symm
    rcases base_mem_of_adj hk1 rfl hbp.1 with ⟨v1, rfl, hmem⟩
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with h | h <;> cases h
    · have hlt := hbp.2.2.2; rw [htl, rtl_tg, rtl_inv] at hlt; omega
    · exact hbp.2.1 hinv_c0
  | cx j =>
    have hcx : μ.val (mkBase (.cx j)) = mkBase (.cy j) := by
      have := congrArg μ.val (hch j); rw [μ.property] at this; exact this.symm
    exact no_bp_of_rank_le_k hk1 (by rw [hcx, rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref]; rfl)]; exact hk1) hbp
  | cy j =>
    rcases base_mem_of_adj hk1 rfl hbp.1 with ⟨v1, rfl, hmem⟩
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with h | h <;> cases h
    · split_ifs at hbp with hj0
      · exact no_bp_of_rank_le_k hk1 (by rw [hq.1, rr01]; exact hk1) (bp_symm_p hk1 hbp)
      · have hcx : μ.val (mkBase (.cx ⟨j.val - 1, by have := j.isLt; omega⟩)) =
            mkBase (.cy ⟨j.val - 1, by have := j.isLt; omega⟩) := by
          have := congrArg μ.val (hch ⟨j.val - 1, by have := j.isLt; omega⟩)
          rw [μ.property] at this; exact this.symm
        exact no_bp_of_rank_le_k hk1
          (by rw [hcx, rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref]; rfl)]; exact hk1) (bp_symm_p hk1 hbp)
    · exact hbp.2.1 (hch j)
  | cyc i => exact no_bp_of_cyc hk hq i v hbp
  | trig i => exact no_bp_of_trig hk hq i v hbp
  | _ => simp [isBVert3kP] at hnu

private theorem no_bp_of_locked_pin {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {μ : Matching (Deg3kPi2V φ k)}
    (hpin : PinLocked x μ) (pv : Fin φ.numX) (pnd : PinNode) (v : NonPad3kPi2 φ)
    (hnu : isActiveBVert x (Sum.inr (pv, pnd)) = false) :
    ¬ IsKBlockingPair (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ (mkPin pv pnd) (Sum.inl v) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have ⟨hp_t, hp_f, _, ht_p, _, _, hf_p, _, _⟩ := pin_ranks φ hk pv
  have hlock := hpin pv
  intro hbp
  cases pnd with
  | p =>
    cases hxv : x pv
    · simp [pinLockNode, hxv] at hlock
      exact no_bp_of_rank_le_k hk1 (by rw [hlock, hp_f]; omega) hbp
    · simp [pinLockNode, hxv] at hlock
      exact no_bp_of_rank_le_k hk1 (by rw [hlock, hp_t]; omega) hbp
  | t =>
    cases hxv : x pv
    · simp [isActiveBVert, pinFreeNode, hxv] at hnu
    · simp [pinLockNode, hxv] at hlock
      have htp : μ.val (mkPin pv .t) = mkPin pv .p := by
        have := congrArg μ.val hlock; rw [μ.property] at this; exact this.symm
      exact no_bp_of_rank_le_k hk1 (by rw [htp, ht_p]; omega) hbp
  | f =>
    cases hxv : x pv
    · simp [pinLockNode, hxv] at hlock
      have hfp : μ.val (mkPin pv .f) = mkPin pv .p := by
        have := congrArg μ.val hlock; rw [μ.property] at this; exact this.symm
      exact no_bp_of_rank_le_k hk1 (by rw [hfp, hf_p]; omega) hbp
    · simp [isActiveBVert, pinFreeNode, hxv] at hnu

private theorem isKStable_of_quiet_and_B_stable_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {μ : Matching (Deg3kPi2V φ k)}
    (hacc : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ)
    (hpad : PadsLockedP (Nat.le_of_succ_le hk) μ)
    (hpin : PinLocked x μ)
    (hch : ChainClosedP μ)
    (hq : QuietStateP μ)
    (htl : μ.val (mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))) =
      mkBase (tgLast3k (qToDR φ) (qToDR_clauses_pos φ)))
    (hB : ∀ u v : NonPad3kPi2 φ, isActiveBVert x u = true → isActiveBVert x v = true →
      ¬ IsKBlockingPair (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
          (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ (Sum.inl u) (Sum.inl v)) :
    IsKStable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
      (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hno_nonB : ∀ (u v : NonPad3kPi2 φ), isActiveBVert x u = false →
      ¬ IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ (Sum.inl u) (Sum.inl v) := by
    intro u v hnu
    rcases u with u1 | ⟨pv, pnd⟩
    · exact no_bp_of_nonB_base hk hch hq htl u1 v hnu
    · exact no_bp_of_locked_pin hk hpin pv pnd v hnu
  refine ⟨hacc, fun a b hbp => ?_⟩
  rcases a with u | ⟨o, p⟩
  · rcases b with v | ⟨o, p⟩
    · cases hbu : isActiveBVert x u
      · exact hno_nonB u v hbu hbp
      · cases hbv : isActiveBVert x v
        · exact hno_nonB v u hbv (bp_symm_p hk1 hbp)
        · exact hB u v hbu hbv hbp
    · exact no_bp_touching_pad hk1 hpad o p (Sum.inl u) (bp_symm_p hk1 hbp)
  · exact no_bp_touching_pad hk1 hpad o p b hbp

private theorem stage2b_to_active_or_stable_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hpin₀ : PinLocked x μ₀)
    (hch₀ : ChainClosedP μ₀) :
    (∃ ν : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ ν ∧
      IsKStable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k ν) ∨
    (∃ ν : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ ν ∧
      PadsLockedP (Nat.le_of_succ_le hk) ν ∧
      PinLocked x ν ∧
      ChainClosedP ν ∧
      ActiveStateP ν ∧
      ν.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))) := by
  classical
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  obtain ⟨μ1, hr1, hpad1, hch1, hr01, hr23, _⟩ := stage2b_lock_R_p hk hacc₀ hpad₀ hch₀
  have hacc1 := kReachable_isAcceptable_p hacc₀ hr1
  have hpin1 := deg3kPi2_pin_locked hk hpin₀ hr1
  by_cases hinv : μ1.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) hm)
  · obtain ⟨μ2, hr2, hpad2, hch2, hact2, hinv2⟩ :=
      stage2b_finish_busy_p hk hacc1 hpad1 hch1 hr01 hr23 hinv
    exact Or.inr ⟨μ2, hr1.trans hr2, hpad2, deg3kPi2_pin_locked hk hpin1 hr2, hch2, hact2, hinv2⟩
  · obtain ⟨μ2, hr2, hpad2, hch2, hq2, _⟩ :=
      stage2b_finish_free_p hk hacc1 hpad1 hch1 hr01 hr23 hinv
    have hacc2 := kReachable_isAcceptable_p hacc1 hr2
    have hpin2 := deg3kPi2_pin_locked hk hpin1 hr2
    let P : Deg3kPi2V φ k → Prop := fun z =>
      match z with | Sum.inl u => isActiveBVert x u = true | Sum.inr _ => False
    have hclosed2 : ∀ z, P z → P (μ2.val z) := by
      intro z hz
      rcases z with u | ⟨o, p⟩
      · dsimp [P] at hz
        rcases partner_nonpad hk1 hpad2 u with ⟨w, hw⟩
        rw [hw]; dsimp [P]
        by_contra hnw
        have hwf : isActiveBVert x w = false := by cases h : isActiveBVert x w <;> simp_all
        rcases w with w1 | ⟨pv, pnd⟩
        · simp only [isActiveBVert] at hwf
          cases w1 with
          | inv =>
            have hinv_c0 : μ2.val (mkBase .inv) = mkBase (.cyc ⟨0, by decide⟩) := by
              have := congrArg μ2.val hq2.2.2.1; rw [μ2.property] at this; exact this.symm
            have := congrArg μ2.val hw; rw [μ2.property, hinv_c0] at this
            rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
          | cx j =>
            have hcx : μ2.val (mkBase (.cx j)) = mkBase (.cy j) := by
              have := congrArg μ2.val (hch2 j); rw [μ2.property] at this; exact this.symm
            have := congrArg μ2.val hw; rw [μ2.property, hcx] at this
            rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
          | cy j =>
            have := congrArg μ2.val hw; rw [μ2.property, hch2 j] at this
            rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
          | cyc i =>
            fin_cases i
            · have := congrArg μ2.val hw; rw [μ2.property, hq2.2.2.1] at this
              rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
            · have := congrArg μ2.val hw; rw [μ2.property, hq2.2.2.2] at this
              rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
            · have hc2 : μ2.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
                have := congrArg μ2.val hq2.2.2.2; rw [μ2.property] at this; exact this.symm
              have := congrArg μ2.val hw; rw [μ2.property, hc2] at this
              rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
          | trig i =>
            fin_cases i
            · have := congrArg μ2.val hw; rw [μ2.property, hq2.1] at this
              rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
            · have hr10 : μ2.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.trig ⟨0, by decide⟩) := by
                have := congrArg μ2.val hq2.1; rw [μ2.property] at this; exact this.symm
              have := congrArg μ2.val hw; rw [μ2.property, hr10] at this
              rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
            · have := congrArg μ2.val hw; rw [μ2.property, hq2.2.1] at this
              rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
            · have hr32 : μ2.val (mkBase (.trig ⟨3, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) := by
                have := congrArg μ2.val hq2.2.1; rw [μ2.property] at this; exact this.symm
              have := congrArg μ2.val hw; rw [μ2.property, hr32] at this
              rw [Sum.inl.inj this] at hz; simp [isActiveBVert, isBVert3kP] at hz
          | _ => simp [isBVert3kP] at hwf
        · have hlock := hpin2 pv
          cases pnd with
          | p =>
            have := congrArg μ2.val hw; rw [μ2.property, hlock] at this
            rw [Sum.inl.inj this] at hz; cases hxv : x pv <;> simp [isActiveBVert, pinLockNode, pinFreeNode, hxv] at hz
          | t =>
            cases hxv : x pv
            · simp [isActiveBVert, pinFreeNode, hxv] at hwf
            · rw [pinLockNode, hxv] at hlock
              have htp : μ2.val (mkPin pv .t) = mkPin pv .p := by
                have := congrArg μ2.val hlock; rw [μ2.property] at this; exact this.symm
              have := congrArg μ2.val hw; rw [μ2.property, htp] at this
              rw [Sum.inl.inj this] at hz; simp [isActiveBVert, pinFreeNode, hxv] at hz
          | f =>
            cases hxv : x pv
            · rw [pinLockNode, hxv] at hlock
              have hfp : μ2.val (mkPin pv .f) = mkPin pv .p := by
                have := congrArg μ2.val hlock; rw [μ2.property] at this; exact this.symm
              have := congrArg μ2.val hw; rw [μ2.property, hfp] at this
              rw [Sum.inl.inj this] at hz; simp [isActiveBVert, pinFreeNode, hxv] at hz
            · simp [isActiveBVert, pinFreeNode, hxv] at hwf
      · cases hz
    let col : Subtype P → Bool := fun z => match z.val with | Sum.inl u => bColorP u | Sum.inr _ => false
    have hcol : ∀ a b : Subtype P, (deg3kPi2Graph φ hk1).Adj a.val b.val → col a ≠ col b := by
      intro a b hab
      rcases a with ⟨u | _, ha⟩; swap; cases ha
      rcases b with ⟨v | _, hb⟩; swap; cases hb
      exact bColorP_adj_ne hk1 x ha hb hab
    obtain ⟨μ3, hr3, hkeep3, hB3⟩ := stabilize_closed_bipartite_p hk1 P hacc2 hclosed2 col hcol
    have hacc3 := kReachable_isAcceptable_p hacc2 hr3
    have hpin3 := deg3kPi2_pin_locked hk hpin2 hr3
    have hpad3 : PadsLockedP hk1 μ3 := by
      refine ⟨fun o p => ?_, fun o p q hbp => ?_⟩
      · rw [hkeep3 (mkPadP o p) (by simp [P])]; exact hpad2.1 o p
      · have hp := hkeep3 (mkPadP o p) (by simp [P])
        have hq := hkeep3 (mkPadP o q) (by simp [P])
        exact hpad2.2 o p q ⟨hbp.1, by rw [← hp]; exact hbp.2.1, by rw [← hp]; exact hbp.2.2.1,
          by rw [← hq]; exact hbp.2.2.2⟩
    have hch3 : ChainClosedP μ3 := fun j =>
      (hkeep3 (mkBase (.cy j)) (by simp [P, isActiveBVert, isBVert3kP])).trans (hch2 j)
    have hq3 : QuietStateP μ3 :=
      ⟨(hkeep3 _ (by simp [P, isActiveBVert, isBVert3kP])).trans hq2.1,
       (hkeep3 _ (by simp [P, isActiveBVert, isBVert3kP])).trans hq2.2.1,
       (hkeep3 _ (by simp [P, isActiveBVert, isBVert3kP])).trans hq2.2.2.1,
       (hkeep3 _ (by simp [P, isActiveBVert, isBVert3kP])).trans hq2.2.2.2⟩
    by_cases htl : μ3.val (mkBase (toutLast3k (qToDR φ) hm)) = mkBase (tgLast3k (qToDR φ) hm)
    · exact Or.inl ⟨μ3, (hr1.trans hr2).trans hr3,
        isKStable_of_quiet_and_B_stable_p hk hacc3 hpad3 hpin3 hch3 hq3 htl (fun u v hu hv => hB3 _ _ hu hv)⟩
    · have hnot_last : ¬ (numGates (qToDR φ) - 1 + 1 < numGates (qToDR φ)) := by
        dsimp [numGates, numCl]; omega
      have hq1 := length_q1Idx hk; have hq2' := length_q2Idx hk
      have hinv3 : μ3.val (mkBase .inv) = mkBase (.cyc ⟨0, by decide⟩) := by
        have := congrArg μ3.val hq3.2.2.1; rw [μ3.property] at this; exact this.symm
      have hunch_tl : deg3kPi2Pref φ k hk1 (mkBase (toutLast3k (qToDR φ) hm)) =
          (deg3kPref (qToDR φ) hm k hk1 (mkN3 (toutLast3k (qToDR φ) hm))).map embedBase := by
        simp [toutLast3k, deg3kPi2Pref]
      have htls : μ3.val (mkBase (toutLast3k (qToDR φ) hm)) = mkBase (toutLast3k (qToDR φ) hm) := by
        rcases partner_base_mem hk1 hacc3 hpad3 (u := toutLast3k (qToDR φ) hm) hunch_tl with hs | ⟨w, hw, hmem⟩
        · exact hs
        · simp only [toutLast3k, deg3kPref, hnot_last, ↓reduceDIte, ↓reduceIte,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
          rcases hmem with h | h | h
          · cases h
            exact False.elim (sound_cln_ne_target hch3 (.tout ⟨numGates (qToDR φ) - 1, by dsimp [numGates, numCl]; omega⟩) hw)
          · cases h; exact False.elim (htl hw)
          · cases h; have := congrArg μ3.val hw; rw [μ3.property, hinv3] at this; cases this
      have rtl_inv : (deg3kPi2Profile φ hk1).rank (mkBase (toutLast3k (qToDR φ) hm)) (mkBase .inv) = k + 2 := by
        rw [rank_base_split φ hk1 hunch_tl
          (pre := [mkN3 (clnOf (.tout ⟨numGates (qToDR φ) - 1, by dsimp [numGates, numCl]; omega⟩))] ++
                  priv3 (some (toutLast3k (qToDR φ) hm)) (q1Idx k) ++ [mkN3 (tgLast3k (qToDR φ) hm)])
          (post := priv3 (some (toutLast3k (qToDR φ) hm)) (q2Idx k))
          (by simp [toutLast3k, tgLast3k, deg3kPref, hnot_last, List.append_assoc])]
        simp [priv3]; omega
      have rtl_s : (deg3kPi2Profile φ hk1).rank (mkBase (toutLast3k (qToDR φ) hm))
          (mkBase (toutLast3k (qToDR φ) hm)) = 2 * k + 2 := by
        rw [rank_base_self φ hk1 hunch_tl]
        simp [toutLast3k, deg3kPref, hnot_last, priv3]; omega
      have ⟨_, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, rc0c2, rc0s, _, _, _, _, rc2c0, rc2c1, _, rinv_tl, rinv_c0, _⟩ :=
        c3r_ranks_p φ hk
      have hbp1 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ3
          (mkBase (toutLast3k (qToDR φ) hm)) (mkBase .inv) :=
        ⟨adj_base_of_mem φ hk1 hunch_tl (by simp [toutLast3k, deg3kPref, hnot_last]),
         (by rw [htls]; intro h; cases h),
         (by rw [htls, rtl_inv, rtl_s]; omega), (by rw [hinv3, rinv_tl, rinv_c0]; omega)⟩
      let μ4 := blockingMove μ3 ((deg3kPi2Graph φ hk1).ne_of_adj hbp1.1) hbp1.2.1
      have hacc4 := blockingMove_isAcceptable hacc3 hbp1.1 hbp1.2.1
      have hpad4 := padsLockedP_of_bm_nonpad hk1 hpad3 _ _ hbp1
      have hkeep4 : ∀ w : NonPad3k (qToDR φ), w ≠ toutLast3k (qToDR φ) hm → w ≠ .inv → w ≠ .cyc ⟨0, by decide⟩ →
          μ4.val (mkBase w) = μ3.val (mkBase w) := by
        intro w h1 h2 h3
        exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj (Sum.inl.inj h)))
          (fun h => h2 (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [htls]; exact fun h => h1 (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [hinv3]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
      have hc0s4 : μ4.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
        rw [← hinv3]; exact bm_val_old_right _ _ (by rw [hinv3]; intro h; cases h)
      have hc21_4 : μ4.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
        rw [hkeep4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]
        have := congrArg μ3.val hq3.2.2.2; rw [μ3.property] at this; exact this.symm
      have hbp2 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ4
          (mkBase (.cyc ⟨0, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) :=
        ⟨adj_base_of_mem φ hk1 rfl (by simp [deg3kPref]),
         (by rw [hc0s4]; intro h; cases h),
         (by rw [hc0s4, rc0c2, rc0s]; omega), (by rw [hc21_4, rc2c0, rc2c1]; omega)⟩
      let μ5 := blockingMove μ4 ((deg3kPi2Graph φ hk1).ne_of_adj hbp2.1) hbp2.2.1
      have hkeep5 : ∀ w : NonPad3k (qToDR φ), (∀ i, w ≠ .cyc i) → μ5.val (mkBase w) = μ4.val (mkBase w) := by
        intro w hw
        exact bm_val_other _ _ (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
          (fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [hc0s4]; exact fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [hc21_4]; exact fun h => hw _ (Sum.inl.inj (Sum.inl.inj h)))
      have hreach5 : KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μ5 :=
        (((hr1.trans hr2).trans hr3).tail ⟨hacc3, _, _, hbp1, rfl⟩).tail ⟨hacc4, _, _, hbp2, rfl⟩
      refine Or.inr ⟨μ5, hreach5,
        padsLockedP_of_bm_nonpad hk1 hpad4 _ _ hbp2,
        deg3kPi2_pin_locked hk hpin₀ hreach5,
        fun j => (hkeep5 _ (by intro _ h; cases h)).trans
          ((hkeep4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans (hch3 j)),
        ⟨(hkeep5 _ (by intro _ h; cases h)).trans
            ((hkeep4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hq3.1),
         (hkeep5 _ (by intro _ h; cases h)).trans
            ((hkeep4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hq3.2.1),
         bm_val_left _ _,
         by rw [← hc21_4]; exact bm_val_old_right _ _ (by rw [hc21_4]; intro h; cases h)⟩,
        (hkeep5 _ (by intro _ h; cases h)).trans (bm_val_right _ _)⟩

/- ==========================================================================
   Section 5: Clearing the bipartite gadget core (Stage 3)
   ========================================================================== -/

private theorem length_priv3 {ψ : DRFormula} {k : ℕ} (o : Option (NonPad3k ψ)) (l : List (LocalPad k)) :
    (priv3 o l).length = l.length := by
  simp [priv3]

private theorem base_mem_of_adj_p {φ : QFormula} {k : ℕ} (hk1 : 1 ≤ k)
    {u1 : NonPad3k (qToDR φ)} {v : NonPad3kPi2 φ}
    (hunch : deg3kPi2Pref φ k hk1 (mkBase u1) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 u1)).map embedBase)
    (hadj : (deg3kPi2Graph φ hk1).Adj (mkBase u1) (Sum.inl v)) :
    ∃ v1 : NonPad3k (qToDR φ), v = Sum.inl v1 ∧
      mkN3 v1 ∈ deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 u1) := by
  have hmem : Sum.inl v ∈ deg3kPi2Pref φ k hk1 (mkBase u1) := hadj
  rw [hunch, List.mem_map] at hmem
  rcases hmem with ⟨x, hx, hxeq⟩
  cases x with
  | inl v1 => cases Sum.inl.inj hxeq; exact ⟨v1, rfl, hx⟩
  | inr p => rcases p with ⟨o, l⟩; cases o <;> cases hxeq
private theorem target_pref_unchanged (φ : QFormula) {k : ℕ} (hk1 : 1 ≤ k) (t : Target3k (qToDR φ)) :
    deg3kPi2Pref φ k hk1 (mkBase (targetToNonPad t)) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 (targetToNonPad t))).map embedBase := by
  cases t <;> rfl

private theorem free_pair0_half1 {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀) :
    let hk1 : 1 ≤ k := Nat.le_of_succ_le hk
    let hz : 0 < numTargets (qToDR φ) := by have := qToDR_clauses_pos φ; dsimp [numTargets]; omega
    ∃ μ4 : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μ4 ∧
      IsAcceptable (deg3kPi2Graph φ hk1) μ4 ∧
      PadsLockedP hk1 μ4 ∧
      μ4.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) ∧
      μ4.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) ∧
      μ4.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) ∧
      μ4.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) ∧
      μ4.val (mkBase (.cy ⟨0, hz⟩)) = mkBase (.cy ⟨0, hz⟩) ∧
      μ4.val (mkBase (.cx ⟨0, hz⟩)) = mkBase (.cx ⟨0, hz⟩) ∧
      (∀ w : NonPad3k (qToDR φ), ¬ inC3R w → w ≠ .cy ⟨0, hz⟩ → w ≠ .cx ⟨0, hz⟩ → μ4.val (mkBase w) = μ₀.val (mkBase w)) ∧
      (∀ z : PinV φ, μ4.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have hz : 0 < numTargets (qToDR φ) := by dsimp [numTargets]; omega
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  have hr0_y0 : (deg3kPi2Profile φ hk1).rank (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.cy ⟨0, hz⟩)) = 2 * k + 1 := by
    rw [rank_base_split φ hk1 rfl
      (pre := [mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k) ++
              [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k))
      (post := priv3 none (q1Idx k)) (by simp [deg3kPref, List.append_assoc])]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
  have hy0_r0 : (deg3kPi2Profile φ hk1).rank (mkBase (.cy ⟨0, hz⟩)) (mkBase (.trig ⟨0, by decide⟩)) = 1 :=
    rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref]; rfl)
  have hy0_x0 : (deg3kPi2Profile φ hk1).rank (mkBase (.cy ⟨0, hz⟩)) (mkBase (.cx ⟨0, hz⟩)) = k + 1 := by
    rw [rank_base_split φ hk1 rfl
      (pre := [mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some (.cy ⟨0, hz⟩)) (q1Idx k))
      (post := priv3 (some (.cy ⟨0, hz⟩)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
  have ⟨_, rr03, rr0s, rr1c1, rr10, _, _, rr2c0, rr2s, rr30, rr32, _,
        rc0r2, _, _, rc0c2, _, _, _, rc1r1, rc1s, _, _, _, _, _, _⟩ := c3r_ranks_p φ hk
  rcases hp₀ with ⟨hr01, hr23, hc02, hc1s⟩
  have hr10 : μ₀.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.trig ⟨0, by decide⟩) := by
    have := congrArg μ₀.val hr01; rw [μ₀.property] at this; exact this.symm
  have hr32 : μ₀.val (mkBase (.trig ⟨3, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) := by
    have := congrArg μ₀.val hr23; rw [μ₀.property] at this; exact this.symm
  have hy0x0 : μ₀.val (mkBase (.cy ⟨0, hz⟩)) = mkBase (.cx ⟨0, hz⟩) := hch₀ ⟨0, hz⟩
  -- Move 1: `(c1, r1)`
  have hbp1 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀
      (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.trig ⟨1, by decide⟩)) :=
    ⟨(by change mkBase (.trig ⟨1, by decide⟩) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
     (by rw [hc1s]; intro h; cases h), (by rw [hc1s, rc1r1, rc1s]; omega), (by rw [hr10, rr1c1, rr10]; omega)⟩
  let μ1 := blockingMove μ₀ ((deg3kPi2Graph φ hk1).ne_of_adj hbp1.1) hbp1.2.1
  have hacc1 := blockingMove_isAcceptable hacc₀ hbp1.1 hbp1.2.1
  have hpad1 := padsLockedP_of_bm_nonpad hk1 hpad₀ _ _ hbp1
  have hk1_out : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ1.val (mkBase w) = μ₀.val (mkBase w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [hc1s]; exact fun h => hw (by cases h; trivial)) (by rw [hr10]; exact fun h => hw (by cases h; trivial))
  have hk1_pin : ∀ z : PinV φ, μ1.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z)) := fun z =>
    bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [hc1s]; intro h; cases h) (by rw [hr10]; intro h; cases h)
  have m1_r0 : μ1.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨0, by decide⟩) := by
    rw [← hr10]; exact bm_val_old_right _ _ (by rw [hr10]; intro h; cases h)
  have m1_c1 : μ1.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) := bm_val_left _ _
  have m1_r3 : μ1.val (mkBase (.trig ⟨3, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [hc1s]; intro h; cases h) (by rw [hr10]; intro h; cases h)]; exact hr32
  have m1_c0 : μ1.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [hc1s]; intro h; cases h) (by rw [hr10]; intro h; cases h)]; exact hc02
  have m1_y0 : μ1.val (mkBase (.cy ⟨0, hz⟩)) = mkBase (.cx ⟨0, hz⟩) := (hk1_out _ (by simp [inC3R])).trans hy0x0
  -- Move 2: `(r0, y0)`
  have hbp2 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ1
      (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.cy ⟨0, hz⟩)) :=
    ⟨(by change mkBase (.cy ⟨0, hz⟩) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
     (by rw [m1_r0]; intro h; cases h), (by rw [m1_r0, hr0_y0, rr0s]; omega), (by rw [m1_y0, hy0_r0, hy0_x0]; omega)⟩
  let μ2 := blockingMove μ1 ((deg3kPi2Graph φ hk1).ne_of_adj hbp2.1) hbp2.2.1
  have hacc2 := blockingMove_isAcceptable hacc1 hbp2.1 hbp2.2.1
  have hpad2 := padsLockedP_of_bm_nonpad hk1 hpad1 _ _ hbp2
  have hk2_out : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → w ≠ .cy ⟨0, hz⟩ → w ≠ .cx ⟨0, hz⟩ →
      μ2.val (mkBase w) = μ1.val (mkBase w) := fun w hw hy hx =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hy (Sum.inl.inj (Sum.inl.inj h)))
      (by rw [m1_r0]; exact fun h => hw (by cases h; trivial)) (by rw [m1_y0]; exact fun h => hx (Sum.inl.inj (Sum.inl.inj h)))
  have hk2_pin : ∀ z : PinV φ, μ2.val (Sum.inl (Sum.inr z)) = μ1.val (Sum.inl (Sum.inr z)) := fun z =>
    bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [m1_r0]; intro h; cases h) (by rw [m1_y0]; intro h; cases h)
  have m2_r0 : μ2.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.cy ⟨0, hz⟩) := bm_val_left _ _
  have m2_x0 : μ2.val (mkBase (.cx ⟨0, hz⟩)) = mkBase (.cx ⟨0, hz⟩) := by
    rw [← m1_y0]; exact bm_val_old_right _ _ (by rw [m1_y0]; intro h; cases h)
  have m2_r3 : μ2.val (mkBase (.trig ⟨3, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m1_r0]; intro h; cases h) (by rw [m1_y0]; intro h; cases h)]; exact m1_r3
  have m2_c0 : μ2.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m1_r0]; intro h; cases h) (by rw [m1_y0]; intro h; cases h)]; exact m1_c0
  have m2_c1 : μ2.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m1_r0]; intro h; cases h) (by rw [m1_y0]; intro h; cases h)]; exact m1_c1
  -- Move 3: `(r0, r3)`
  have hbp3 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ2
      (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.trig ⟨3, by decide⟩)) :=
    ⟨(by change mkBase (.trig ⟨3, by decide⟩) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
     (by rw [m2_r0]; intro h; cases h), (by rw [m2_r0, rr03, hr0_y0]; omega), (by rw [m2_r3, rr30, rr32]; omega)⟩
  let μ3 := blockingMove μ2 ((deg3kPi2Graph φ hk1).ne_of_adj hbp3.1) hbp3.2.1
  have hacc3 := blockingMove_isAcceptable hacc2 hbp3.1 hbp3.2.1
  have hpad3 := padsLockedP_of_bm_nonpad hk1 hpad2 _ _ hbp3
  have hk3_out : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → w ≠ .cy ⟨0, hz⟩ → μ3.val (mkBase w) = μ2.val (mkBase w) := fun w hw hy =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m2_r0]; exact fun h => hy (Sum.inl.inj (Sum.inl.inj h))) (by rw [m2_r3]; exact fun h => hw (by cases h; trivial))
  have hk3_pin : ∀ z : PinV φ, μ3.val (Sum.inl (Sum.inr z)) = μ2.val (Sum.inl (Sum.inr z)) := fun z =>
    bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [m2_r0]; intro h; cases h) (by rw [m2_r3]; intro h; cases h)
  have m3_r0 : μ3.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) := bm_val_left _ _
  have m3_y0 : μ3.val (mkBase (.cy ⟨0, hz⟩)) = mkBase (.cy ⟨0, hz⟩) := by
    rw [← m2_r0]; exact bm_val_old_left _ _ (by rw [m2_r0]; intro h; cases h)
  have m3_x0 : μ3.val (mkBase (.cx ⟨0, hz⟩)) = mkBase (.cx ⟨0, hz⟩) := (hk3_out _ (by simp [inC3R]) (by intro h; cases h)).trans m2_x0
  have m3_r2 : μ3.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨2, by decide⟩) := by
    rw [← m2_r3]; exact bm_val_old_right _ _ (by rw [m2_r3]; intro h; cases h)
  have m3_c0 : μ3.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m2_r0]; intro h; cases h) (by rw [m2_r3]; intro h; cases h)]; exact m2_c0
  have m3_c1 : μ3.val (mkBase (.cyc ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m2_r0]; intro h; cases h) (by rw [m2_r3]; intro h; cases h)]; exact m2_c1
  -- Move 4: `(r2, c0)`
  have hbp4 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ3
      (mkBase (.trig ⟨2, by decide⟩)) (mkBase (.cyc ⟨0, by decide⟩)) :=
    ⟨(by change mkBase (.cyc ⟨0, by decide⟩) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
     (by rw [m3_r2]; intro h; cases h), (by rw [m3_r2, rr2c0, rr2s]; omega), (by rw [m3_c0, rc0r2, rc0c2]; omega)⟩
  let μ4 := blockingMove μ3 ((deg3kPi2Graph φ hk1).ne_of_adj hbp4.1) hbp4.2.1
  have hacc4 := blockingMove_isAcceptable hacc3 hbp4.1 hbp4.2.1
  have hpad4 := padsLockedP_of_bm_nonpad hk1 hpad3 _ _ hbp4
  have hk4_out : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ4.val (mkBase w) = μ3.val (mkBase w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m3_r2]; exact fun h => hw (by cases h; trivial)) (by rw [m3_c0]; exact fun h => hw (by cases h; trivial))
  have hk4_pin : ∀ z : PinV φ, μ4.val (Sum.inl (Sum.inr z)) = μ3.val (Sum.inl (Sum.inr z)) := fun z =>
    bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [m3_r2]; intro h; cases h) (by rw [m3_c0]; intro h; cases h)
  refine ⟨μ4, (((Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp1, rfl⟩).tail ⟨hacc1, _, _, hbp2, rfl⟩).tail
      ⟨hacc2, _, _, hbp3, rfl⟩).tail ⟨hacc3, _, _, hbp4, rfl⟩,
    hacc4, hpad4, bm_val_left _ _, ?_, ?_, ?_,
    (hk4_out _ (by simp [inC3R])).trans m3_y0, (hk4_out _ (by simp [inC3R])).trans m3_x0,
    fun w hw hy hx => by rw [hk4_out w hw, hk3_out w hw hy, hk2_out w hw hy hx, hk1_out w hw],
    fun z => by rw [hk4_pin, hk3_pin, hk2_pin, hk1_pin]⟩
  · rw [← m3_c0]; exact bm_val_old_right _ _ (by rw [m3_c0]; intro h; cases h)
  · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m3_r2]; intro h; cases h) (by rw [m3_c0]; intro h; cases h)]; exact m3_c1
  · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m3_r2]; intro h; cases h) (by rw [m3_c0]; intro h; cases h)]; exact m3_r0

private theorem free_pair0_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀) :
    ∃ μ₈ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₈ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₈ ∧
      ActiveStateP μ₈ ∧
      μ₈.val (mkBase (.cy ⟨0, by have := qToDR_clauses_pos φ; dsimp [numTargets]; omega⟩)) =
        mkBase (.cy ⟨0, by have := qToDR_clauses_pos φ; dsimp [numTargets]; omega⟩) ∧
      μ₈.val (mkBase (.cx ⟨0, by have := qToDR_clauses_pos φ; dsimp [numTargets]; omega⟩)) =
        mkBase (.cx ⟨0, by have := qToDR_clauses_pos φ; dsimp [numTargets]; omega⟩) ∧
      (∀ w : NonPad3k (qToDR φ), ¬ inC3R w →
        w ≠ .cy ⟨0, by have := qToDR_clauses_pos φ; dsimp [numTargets]; omega⟩ →
        w ≠ .cx ⟨0, by have := qToDR_clauses_pos φ; dsimp [numTargets]; omega⟩ →
        μ₈.val (mkBase w) = μ₀.val (mkBase w)) ∧
      (∀ z : PinV φ, μ₈.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have hz : 0 < numTargets (qToDR φ) := by dsimp [numTargets]; omega
  have ⟨rr01, rr03, _, _, rr10, rr1s, rr23, rr2c0, _, _, rr32, rr3s,
        _, _, _, rc0c2, rc0s, rc1c2, _, rc1r1, _, rc2c0, rc2c1, rc2s, _, _, _⟩ := c3r_ranks_p φ hk
  obtain ⟨μ4, hr04, hacc4, hpad4, m4_r2, m4_c2, m4_c1, m4_r0, m4_y0, m4_x0, hkeep04, hkeep04_pin⟩ :=
    free_pair0_half1 hk hacc₀ hpad₀ hch₀ hp₀
  have hbp5 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ4
      (mkBase (.cyc ⟨1, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) :=
    ⟨(by change mkBase (.cyc ⟨2, by decide⟩) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
     (by rw [m4_c1]; intro h; cases h), (by rw [m4_c1, rc1c2, rc1r1]; omega), (by rw [m4_c2, rc2c1, rc2s]; omega)⟩
  let μ5 := blockingMove μ4 ((deg3kPi2Graph φ hk1).ne_of_adj hbp5.1) hbp5.2.1
  have hacc5 := blockingMove_isAcceptable hacc4 hbp5.1 hbp5.2.1
  have hpad5 := padsLockedP_of_bm_nonpad hk1 hpad4 _ _ hbp5
  have hk5_out : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ5.val (mkBase w) = μ4.val (mkBase w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m4_c1]; exact fun h => hw (by cases h; trivial)) (by rw [m4_c2]; exact fun h => hw (by cases h; trivial))
  have hk5_pin : ∀ z : PinV φ, μ5.val (Sum.inl (Sum.inr z)) = μ4.val (Sum.inl (Sum.inr z)) := fun z =>
    bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [m4_c1]; intro h; cases h) (by rw [m4_c2]; intro h; cases h)
  have m5_c2 : μ5.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := bm_val_right _ _
  have m5_r1 : μ5.val (mkBase (.trig ⟨1, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) := by
    rw [← m4_c1]; exact bm_val_old_left _ _ (by rw [m4_c1]; intro h; cases h)
  have m5_r0 : μ5.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m4_c1]; intro h; cases h) (by rw [m4_c2]; intro h; cases h)]; exact m4_r0
  have m5_r2 : μ5.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m4_c1]; intro h; cases h) (by rw [m4_c2]; intro h; cases h)]; exact m4_r2
  -- Move 6: `(r0, r1)`
  have hbp6 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ5
      (mkBase (.trig ⟨0, by decide⟩)) (mkBase (.trig ⟨1, by decide⟩)) :=
    ⟨(by change mkBase (.trig ⟨1, by decide⟩) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
     (by rw [m5_r0]; intro h; cases h), (by rw [m5_r0, rr01, rr03]; omega), (by rw [m5_r1, rr10, rr1s]; omega)⟩
  let μ6 := blockingMove μ5 ((deg3kPi2Graph φ hk1).ne_of_adj hbp6.1) hbp6.2.1
  have hacc6 := blockingMove_isAcceptable hacc5 hbp6.1 hbp6.2.1
  have hpad6 := padsLockedP_of_bm_nonpad hk1 hpad5 _ _ hbp6
  have hk6_out : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ6.val (mkBase w) = μ5.val (mkBase w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m5_r0]; exact fun h => hw (by cases h; trivial)) (by rw [m5_r1]; exact fun h => hw (by cases h; trivial))
  have hk6_pin : ∀ z : PinV φ, μ6.val (Sum.inl (Sum.inr z)) = μ5.val (Sum.inl (Sum.inr z)) := fun z =>
    bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [m5_r0]; intro h; cases h) (by rw [m5_r1]; intro h; cases h)
  have m6_r0 : μ6.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) := bm_val_left _ _
  have m6_r3 : μ6.val (mkBase (.trig ⟨3, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) := by
    rw [← m5_r0]; exact bm_val_old_left _ _ (by rw [m5_r0]; intro h; cases h)
  have m6_r2 : μ6.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m5_r0]; intro h; cases h) (by rw [m5_r1]; intro h; cases h)]; exact m5_r2
  have m6_c2 : μ6.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m5_r0]; intro h; cases h) (by rw [m5_r1]; intro h; cases h)]; exact m5_c2
  -- Move 7: `(r2, r3)`
  have hbp7 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ6
      (mkBase (.trig ⟨2, by decide⟩)) (mkBase (.trig ⟨3, by decide⟩)) :=
    ⟨(by change mkBase (.trig ⟨3, by decide⟩) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
     (by rw [m6_r2]; intro h; cases h), (by rw [m6_r2, rr23, rr2c0]; omega), (by rw [m6_r3, rr32, rr3s]; omega)⟩
  let μ7 := blockingMove μ6 ((deg3kPi2Graph φ hk1).ne_of_adj hbp7.1) hbp7.2.1
  have hacc7 := blockingMove_isAcceptable hacc6 hbp7.1 hbp7.2.1
  have hpad7 := padsLockedP_of_bm_nonpad hk1 hpad6 _ _ hbp7
  have hk7_out : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ7.val (mkBase w) = μ6.val (mkBase w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m6_r2]; exact fun h => hw (by cases h; trivial)) (by rw [m6_r3]; exact fun h => hw (by cases h; trivial))
  have hk7_pin : ∀ z : PinV φ, μ7.val (Sum.inl (Sum.inr z)) = μ6.val (Sum.inl (Sum.inr z)) := fun z =>
    bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [m6_r2]; intro h; cases h) (by rw [m6_r3]; intro h; cases h)
  have m7_r2 : μ7.val (mkBase (.trig ⟨2, by decide⟩)) = mkBase (.trig ⟨3, by decide⟩) := bm_val_left _ _
  have m7_c0 : μ7.val (mkBase (.cyc ⟨0, by decide⟩)) = mkBase (.cyc ⟨0, by decide⟩) := by
    rw [← m6_r2]; exact bm_val_old_left _ _ (by rw [m6_r2]; intro h; cases h)
  have m7_r0 : μ7.val (mkBase (.trig ⟨0, by decide⟩)) = mkBase (.trig ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m6_r2]; intro h; cases h) (by rw [m6_r3]; intro h; cases h)]; exact m6_r0
  have m7_c2 : μ7.val (mkBase (.cyc ⟨2, by decide⟩)) = mkBase (.cyc ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m6_r2]; intro h; cases h) (by rw [m6_r3]; intro h; cases h)]; exact m6_c2
  -- Move 8: `(c0, c2)`
  have hbp8 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ7
      (mkBase (.cyc ⟨0, by decide⟩)) (mkBase (.cyc ⟨2, by decide⟩)) :=
    ⟨(by change mkBase (.cyc ⟨2, by decide⟩) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
     (by rw [m7_c0]; intro h; cases h), (by rw [m7_c0, rc0c2, rc0s]; omega), (by rw [m7_c2, rc2c0, rc2c1]; omega)⟩
  let μ8 := blockingMove μ7 ((deg3kPi2Graph φ hk1).ne_of_adj hbp8.1) hbp8.2.1
  have hk8_out : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → μ8.val (mkBase w) = μ7.val (mkBase w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m7_c0]; exact fun h => hw (by cases h; trivial)) (by rw [m7_c2]; exact fun h => hw (by cases h; trivial))
  have hk8_pin : ∀ z : PinV φ, μ8.val (Sum.inl (Sum.inr z)) = μ7.val (Sum.inl (Sum.inr z)) := fun z =>
    bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [m7_c0]; intro h; cases h) (by rw [m7_c2]; intro h; cases h)
  have hkeep : ∀ w : NonPad3k (qToDR φ), ¬ inC3R w → w ≠ .cy ⟨0, hz⟩ → w ≠ .cx ⟨0, hz⟩ →
      μ8.val (mkBase w) = μ₀.val (mkBase w) := fun w hw hy hx => by
    rw [hk8_out w hw, hk7_out w hw, hk6_out w hw, hk5_out w hw, hkeep04 w hw hy hx]
  have hkeep_pin : ∀ z : PinV φ, μ8.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z)) := fun z => by
    rw [hk8_pin, hk7_pin, hk6_pin, hk5_pin, hkeep04_pin]
  have hr : KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μ8 :=
    (((hr04.tail ⟨hacc4, _, _, hbp5, rfl⟩).tail ⟨hacc5, _, _, hbp6, rfl⟩).tail
      ⟨hacc6, _, _, hbp7, rfl⟩).tail ⟨hacc7, _, _, hbp8, rfl⟩
  refine ⟨μ8, hr, padsLockedP_of_bm_nonpad hk1 hpad7 _ _ hbp8, ?_, ?_, ?_, hkeep, hkeep_pin⟩
  · refine ⟨?_, ?_, bm_val_left _ _, ?_⟩
    · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m7_c0]; intro h; cases h) (by rw [m7_c2]; intro h; cases h)]; exact m7_r0
    · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m7_c0]; intro h; cases h) (by rw [m7_c2]; intro h; cases h)]; exact m7_r2
    · rw [← m7_c2]; exact bm_val_old_right _ _ (by rw [m7_c2]; intro h; cases h)
  · rw [hk8_out _ (by simp [inC3R]), hk7_out _ (by simp [inC3R]), hk6_out _ (by simp [inC3R]),
        hk5_out _ (by simp [inC3R])]; exact m4_y0
  · rw [hk8_out _ (by simp [inC3R]), hk7_out _ (by simp [inC3R]), hk6_out _ (by simp [inC3R]),
        hk5_out _ (by simp [inC3R])]; exact m4_x0

private theorem target_ranks_p (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) (t : Target3k (qToDR φ)) :
    let hk1 : 1 ≤ k := Nat.le_of_succ_le hk
    (deg3kPi2Profile φ hk1).rank (mkBase (targetToNonPad t)) (mkBase (clnOf t)) = 1 ∧
    (∀ w : NonPad3k (qToDR φ), w ≠ clnOf t →
      (w = targetToNonPad t ∨ (deg3kPi2Graph φ hk1).Adj (mkBase (targetToNonPad t)) (mkBase w)) →
      k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (targetToNonPad t)) (mkBase w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  have helper : ∀ (u c n1 n2 : NonPad3k (qToDR φ)),
      deg3kPi2Pref φ k hk1 (mkBase u) = (deg3kPref (qToDR φ) hm k hk1 (mkN3 u)).map embedBase →
      deg3kPref (qToDR φ) hm k hk1 (mkN3 u) =
        [mkN3 c] ++ priv3 (some u) (q1Idx k) ++ [mkN3 n1, mkN3 n2] ++ priv3 (some u) (q2Idx k) →
      (deg3kPi2Profile φ hk1).rank (mkBase u) (mkBase c) = 1 ∧
      (∀ w : NonPad3k (qToDR φ), w ≠ c →
        (w = u ∨ (deg3kPi2Graph φ hk1).Adj (mkBase u) (mkBase w)) →
        k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase u) (mkBase w)) := by
    intro u c n1 n2 hunch hpref
    refine ⟨rk_base_eq_1 φ hk1 hunch (by simpa [List.append_assoc] using hpref), ?_⟩
    intro w hwc hw
    rcases hw with rfl | hadj
    · rw [rank_base_self φ hk1 hunch, hpref]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
    · rcases base_mem_of_adj_p hk1 hunch hadj with ⟨w', hw', hmem⟩
      cases Sum.inl.inj hw'
      rw [hpref] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with h | h | h
      · exact absurd (Sum.inl.inj h) hwc
      · cases Sum.inl.inj h
        rw [rank_base_split φ hk1 hunch
          (pre := [mkN3 c] ++ priv3 (some u) (q1Idx k))
          (post := mkN3 n2 :: priv3 (some u) (q2Idx k)) (by simpa [List.append_assoc] using hpref)]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
      · cases Sum.inl.inj h
        rw [rank_base_split φ hk1 hunch
          (pre := [mkN3 c] ++ priv3 (some u) (q1Idx k) ++ [mkN3 n1])
          (post := priv3 (some u) (q2Idx k)) (by simpa [List.append_assoc] using hpref)]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
  cases t with
  | b0 y => exact helper _ _ _ _ rfl (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | b1 y => exact helper _ _ _ _ rfl (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | b2 y => exact helper _ _ _ _ rfl (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | p1 y => exact helper _ _ _ _ rfl (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | p2 y => exact helper _ _ _ _ rfl (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | mA cl => exact helper _ _ _ _ rfl (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | mB c => exact helper _ _ _ _ rfl (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | e cl => exact helper _ _ _ _ rfl (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | tout g => exact helper _ _ _ _ rfl (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)

private theorem shift_free_pair_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (i : Fin (numTargets (qToDR φ))) (hlt : i.val + 1 < numTargets (qToDR φ))
    (hyi : μ₀.val (mkBase (.cy i)) = mkBase (.cy i))
    (hxi : μ₀.val (mkBase (.cx i)) = mkBase (.cx i))
    (hnext : μ₀.val (mkBase (.cy ⟨i.val + 1, hlt⟩)) = mkBase (.cx ⟨i.val + 1, hlt⟩)) :
    ∃ μ₂ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₂ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₂ ∧
      μ₂.val (mkBase (.cy i)) = mkBase (.cx i) ∧
      μ₂.val (mkBase (.cy ⟨i.val + 1, hlt⟩)) = mkBase (.cy ⟨i.val + 1, hlt⟩) ∧
      μ₂.val (mkBase (.cx ⟨i.val + 1, hlt⟩)) = mkBase (.cx ⟨i.val + 1, hlt⟩) ∧
      (∀ w : NonPad3k (qToDR φ),
        w ≠ .cy i → w ≠ .cx i → w ≠ .cy ⟨i.val + 1, hlt⟩ → w ≠ .cx ⟨i.val + 1, hlt⟩ →
        μ₂.val (mkBase w) = μ₀.val (mkBase w)) ∧
      (∀ z : PinV φ, μ₂.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  let i' : Fin (numTargets (qToDR φ)) := ⟨i.val + 1, hlt⟩
  have hne_ii : i ≠ i' := fun h => by have := congrArg Fin.val h; dsimp [i'] at this; omega
  have hrx_y : (deg3kPi2Profile φ hk1).rank (mkBase (.cx i)) (mkBase (.cy i)) = 1 :=
    rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; rfl)
  have hrx_yn : (deg3kPi2Profile φ hk1).rank (mkBase (.cx i)) (mkBase (.cy i')) = k + 2 := by
    rw [rank_base_split φ hk1 rfl
      (pre := [mkN3 (.cy i)] ++ priv3 (some (.cx i)) (q1Idx k) ++ [mkN3 (targetToNonPad (finToTarget (qToDR φ) i))])
      (post := priv3 (some (.cx i)) (q2Idx k)) (by simp [deg3kPref, hlt, i', List.append_assoc])]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
  have hrx_s : (deg3kPi2Profile φ hk1).rank (mkBase (.cx i)) (mkBase (.cx i)) = 2 * k + 2 := by
    rw [rank_base_self φ hk1 rfl]
    simp only [deg3kPref, hlt, dite_true, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
  have hry_x : (deg3kPi2Profile φ hk1).rank (mkBase (.cy i)) (mkBase (.cx i)) = k + 1 := by
    rw [rank_base_split φ hk1 rfl
      (pre := [mkN3 (if i.val = 0 then .trig ⟨0, by decide⟩ else .cx ⟨i.val - 1, by have := i.isLt; omega⟩)] ++
              priv3 (some (.cy i)) (q1Idx k))
      (post := priv3 (some (.cy i)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
  have hry_s : (deg3kPi2Profile φ hk1).rank (mkBase (.cy i)) (mkBase (.cy i)) = 2 * k + 1 := by
    rw [rank_base_self φ hk1 rfl]
    simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
  have hryn_x : (deg3kPi2Profile φ hk1).rank (mkBase (.cy i')) (mkBase (.cx i)) = 1 := by
    have hnz : i'.val ≠ 0 := by dsimp [i']; omega
    have hsub : (⟨i'.val - 1, by have := i'.isLt; omega⟩ : Fin (numTargets (qToDR φ))) = i := by
      apply Fin.ext; dsimp [i']
    exact rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref, hnz, hsub, List.append_assoc]; rfl)
  have hryn_xn : (deg3kPi2Profile φ hk1).rank (mkBase (.cy i')) (mkBase (.cx i')) = k + 1 := by
    rw [rank_base_split φ hk1 rfl
      (pre := [mkN3 (if i'.val = 0 then .trig ⟨0, by decide⟩ else .cx ⟨i'.val - 1, by have := i'.isLt; omega⟩)] ++
              priv3 (some (.cy i')) (q1Idx k))
      (post := priv3 (some (.cy i')) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
  -- Move 1: `(cx i, cy i')`
  have hbp1 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀
      (mkBase (.cx i)) (mkBase (.cy i')) :=
    ⟨(by change mkBase (.cy i') ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, hlt, i', mkBase, embedBase, mkN3]),
     (by rw [hxi]; intro h; cases h), (by rw [hxi, hrx_yn, hrx_s]; omega), (by rw [hnext, hryn_x, hryn_xn]; omega)⟩
  let μ1 := blockingMove μ₀ ((deg3kPi2Graph φ hk1).ne_of_adj hbp1.1) hbp1.2.1
  have hacc1 := blockingMove_isAcceptable hacc₀ hbp1.1 hbp1.2.1
  have hpad1 := padsLockedP_of_bm_nonpad hk1 hpad₀ _ _ hbp1
  have m1_xi : μ1.val (mkBase (.cx i)) = mkBase (.cy i') := bm_val_left _ _
  have m1_yi : μ1.val (mkBase (.cy i)) = mkBase (.cy i) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; exact hne_ii (NonPad3k.cy.inj (Sum.inl.inj (Sum.inl.inj h))))
      (by rw [hxi]; intro h; cases h) (by rw [hnext]; intro h; cases h)]; exact hyi
  have m1_xn : μ1.val (mkBase (.cx i')) = mkBase (.cx i') := by
    rw [← hnext]; exact bm_val_old_right _ _ (by rw [hnext]; intro h; cases h)
  -- Move 2: `(cx i, cy i)`
  have hbp2 : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ1
      (mkBase (.cx i)) (mkBase (.cy i)) :=
    ⟨(by change mkBase (.cy i) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
     (by rw [m1_xi]; intro h; exact hne_ii (NonPad3k.cy.inj (Sum.inl.inj (Sum.inl.inj h))).symm),
     (by rw [m1_xi, hrx_y, hrx_yn]; omega), (by rw [m1_yi, hry_x, hry_s]; omega)⟩
  let μ2 := blockingMove μ1 ((deg3kPi2Graph φ hk1).ne_of_adj hbp2.1) hbp2.2.1
  refine ⟨μ2, (Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp1, rfl⟩).tail ⟨hacc1, _, _, hbp2, rfl⟩,
    padsLockedP_of_bm_nonpad hk1 hpad1 _ _ hbp2, bm_val_right _ _, ?_, ?_, ?_, ?_⟩
  · rw [← m1_xi]; exact bm_val_old_left _ _ (by rw [m1_xi]; intro h; cases h)
  · rw [bm_val_other _ _ (by intro h; exact hne_ii (NonPad3k.cx.inj (Sum.inl.inj (Sum.inl.inj h))).symm)
      (by intro h; cases h) (by rw [m1_xi]; intro h; cases h) (by rw [m1_yi]; intro h; cases h)]; exact m1_xn
  · intro w h1 h2 h3 h4
    rw [bm_val_other _ _ (fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h1 (Sum.inl.inj (Sum.inl.inj h)))
      (by rw [m1_xi]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h))) (by rw [m1_yi]; exact fun h => h1 (Sum.inl.inj (Sum.inl.inj h))),
      bm_val_other _ _ (fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
      (by rw [hxi]; exact fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hnext]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h)))]
  · intro z
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [m1_xi]; intro h; cases h) (by rw [m1_yi]; intro h; cases h),
      bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
      (by rw [hxi]; intro h; cases h) (by rw [hnext]; intro h; cases h)]

private theorem clear_target_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀)
    (j : Fin (numTargets (qToDR φ))) :
    let u := targetToNonPad (finToTarget (qToDR φ) j)
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosedP μ₁ ∧
      ActiveStateP μ₁ ∧
      μ₁.val (mkBase u) = mkBase u ∧
      μ₁.val (μ₀.val (mkBase u)) = μ₀.val (mkBase u) ∧
      (∀ w : NonPad3k (qToDR φ), w ≠ u → mkBase w ≠ μ₀.val (mkBase u) →
        μ₁.val (mkBase w) = μ₀.val (mkBase w)) ∧
      (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have hz : 0 < numTargets (qToDR φ) := by dsimp [numTargets]; omega
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  intro u
  have hu_nc3r : ¬ inC3R u := by
    dsimp [u]; cases finToTarget (qToDR φ) j <;> simp [targetToNonPad, inC3R]
  have hu_nch : ∀ i : Fin (numTargets (qToDR φ)), u ≠ .cy i ∧ u ≠ .cx i := by
    intro i; dsimp [u]; cases finToTarget (qToDR φ) j <;> simp [targetToNonPad]
  obtain ⟨μp, hrp, hpadp, hpp, hyp0, hxp0, hkeepp, hkeepp_pin⟩ := free_pair0_p hk hacc₀ hpad₀ hch₀ hp₀
  have haccp := kReachable_isAcceptable_p hacc₀ hrp
  have htele : ∀ n (hn : n < numTargets (qToDR φ)),
      ∃ μt : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μp μt ∧
        PadsLockedP hk1 μt ∧
        ActiveStateP μt ∧
        μt.val (mkBase (.cy ⟨n, hn⟩)) = mkBase (.cy ⟨n, hn⟩) ∧
        μt.val (mkBase (.cx ⟨n, hn⟩)) = mkBase (.cx ⟨n, hn⟩) ∧
        (∀ i : Fin (numTargets (qToDR φ)), i.val ≠ n → μt.val (mkBase (.cy i)) = mkBase (.cx i)) ∧
        (∀ w : NonPad3k (qToDR φ), ¬ inC3R w → (∀ i : Fin (numTargets (qToDR φ)), w ≠ .cy i ∧ w ≠ .cx i) →
          μt.val (mkBase w) = μ₀.val (mkBase w)) ∧
        (∀ z : PinV φ, μt.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨μp, Relation.ReflTransGen.refl, hpadp, hpp, hyp0, hxp0, ?_, ?_, hkeepp_pin⟩
      · intro i hi
        rw [hkeepp _ (by simp [inC3R]) (fun h => hi (congrArg Fin.val (NonPad3k.cy.inj h))) (by intro h; cases h)]
        exact hch₀ i
      · intro w hnc hno
        exact hkeepp w hnc (hno ⟨0, hz⟩).1 (hno ⟨0, hz⟩).2
    | succ n ih =>
      intro hn
      have hn' : n < numTargets (qToDR φ) := by omega
      obtain ⟨μt, hrt, hpadt, hpt, hyn, hxn, hrest, hkeep, hkeep_pin⟩ := ih hn'
      have hacct := kReachable_isAcceptable_p haccp hrt
      have hnext : μt.val (mkBase (.cy ⟨n + 1, hn⟩)) = mkBase (.cx ⟨n + 1, hn⟩) := hrest ⟨n + 1, hn⟩ (by dsimp; omega)
      obtain ⟨μt', hrt', hpadt', hcln, hyn', hxn', hkt', hkt_pin⟩ :=
        shift_free_pair_p hk hacct hpadt ⟨n, hn'⟩ hn hyn hxn hnext
      refine ⟨μt', hrt.trans hrt', hpadt', ?_, hyn', hxn', ?_, ?_, fun z => (hkt_pin z).trans (hkeep_pin z)⟩
      · rcases hpt with ⟨h1, h2, h3, h4⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hkt' _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact h1
        · rw [hkt' _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact h2
        · rw [hkt' _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact h3
        · rw [hkt' _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact h4
      · intro i hi
        by_cases hin : i.val = n
        · have heq : i = ⟨n, hn'⟩ := Fin.ext hin
          rw [heq]; exact hcln
        · rw [hkt' _ (fun h => hin (congrArg Fin.val (NonPad3k.cy.inj h))) (by intro h; cases h)
            (fun h => hi (congrArg Fin.val (NonPad3k.cy.inj h))) (by intro h; cases h)]
          exact hrest i hin
      · intro w hnc hno
        rw [hkt' w (hno ⟨n, hn'⟩).1 (hno ⟨n, hn'⟩).2 (hno ⟨n + 1, hn⟩).1 (hno ⟨n + 1, hn⟩).2]
        exact hkeep w hnc hno
  obtain ⟨μt, hrt, hpadt, hpt, hyj, hxj, hrest, hkeep, hkeep_pin⟩ := htele j.val j.isLt
  have hj_eq : (⟨j.val, j.isLt⟩ : Fin (numTargets (qToDR φ))) = j := Fin.eta j _
  rw [hj_eq] at hyj hxj
  have hacct := kReachable_isAcceptable_p haccp hrt
  have hkeep_u : μt.val (mkBase u) = μ₀.val (mkBase u) := hkeep u hu_nc3r hu_nch
  have hrx_y : (deg3kPi2Profile φ hk1).rank (mkBase (.cx j)) (mkBase (.cy j)) = 1 :=
    rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; rfl)
  have hrx_u : (deg3kPi2Profile φ hk1).rank (mkBase (.cx j)) (mkBase u) = k + 1 := by
    by_cases hlt : j.val + 1 < numTargets (qToDR φ)
    · rw [rank_base_split φ hk1 rfl
        (pre := [mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k))
        (post := mkN3 (.cy ⟨j.val + 1, hlt⟩) :: priv3 (some (.cx j)) (q2Idx k))
        (by simp [deg3kPref, hlt, u, List.append_assoc])]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
    · rw [rank_base_split φ hk1 rfl
        (pre := [mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k))
        (post := priv3 (some (.cx j)) (q2Idx k))
        (by simp [deg3kPref, hlt, u, List.append_assoc])]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
  have hrx_s : 2 * k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase (.cx j)) (mkBase (.cx j)) := by
    rw [rank_base_self φ hk1 rfl]
    by_cases hlt : j.val + 1 < numTargets (qToDR φ)
    · simp only [deg3kPref, hlt, dite_true, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
    · simp only [deg3kPref, hlt, dite_false, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
  have hry_x : (deg3kPi2Profile φ hk1).rank (mkBase (.cy j)) (mkBase (.cx j)) = k + 1 := by
    rw [rank_base_split φ hk1 rfl
      (pre := [mkN3 (if j.val = 0 then .trig ⟨0, by decide⟩ else .cx ⟨j.val - 1, by have := j.isLt; omega⟩)] ++
              priv3 (some (.cy j)) (q1Idx k))
      (post := priv3 (some (.cy j)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
  have hry_s : (deg3kPi2Profile φ hk1).rank (mkBase (.cy j)) (mkBase (.cy j)) = 2 * k + 1 := by
    rw [rank_base_self φ hk1 rfl]
    simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
  have hadj_xy : (deg3kPi2Graph φ hk1).Adj (mkBase (.cx j)) (mkBase (.cy j)) := by
    change mkBase (.cy j) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]
  have hadj_xu : (deg3kPi2Graph φ hk1).Adj (mkBase (.cx j)) (mkBase u) := by
    change mkBase u ∈ deg3kPi2Pref φ k hk1 _
    by_cases hlt : j.val + 1 < numTargets (qToDR φ) <;> simp [deg3kPi2Pref, deg3kPref, hlt, u, mkBase, embedBase, mkN3]
  by_cases hsingle : μ₀.val (mkBase u) = mkBase u
  · have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μt
        (mkBase (.cx j)) (mkBase (.cy j)) :=
      ⟨hadj_xy, (by rw [hxj]; intro h; cases h), (by rw [hxj, hrx_y]; omega), (by rw [hyj, hry_x, hry_s]; omega)⟩
    let μ1 := blockingMove μt ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
    have hkept_all : ∀ w : NonPad3k (qToDR φ), w ≠ .cx j → w ≠ .cy j → μ1.val (mkBase w) = μt.val (mkBase w) := fun w h1 h2 =>
      bm_val_other _ _ (fun h => h1 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h2 (Sum.inl.inj (Sum.inl.inj h)))
        (by rw [hxj]; exact fun h => h1 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hyj]; exact fun h => h2 (Sum.inl.inj (Sum.inl.inj h)))
    have hkept_pin : ∀ z : PinV φ, μ1.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z)) := fun z => by
      rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
        (by rw [hxj]; intro h; cases h) (by rw [hyj]; intro h; cases h)]; exact hkeep_pin z
    refine ⟨μ1, (hrp.trans hrt).tail ⟨hacct, _, _, hbp, rfl⟩,
      padsLockedP_of_bm_nonpad hk1 hpadt _ _ hbp, ?_, ?_, ?_, ?_, ?_, hkept_pin⟩
    · intro i
      by_cases hij : i = j
      · subst hij; exact bm_val_right _ _
      · rw [hkept_all _ (by intro h; cases h) (fun h => hij (NonPad3k.cy.inj h))]
        exact hrest i (fun h => hij (Fin.ext h))
    · rcases hpt with ⟨h1, h2, h3, h4⟩
      exact ⟨(hkept_all _ (by intro h; cases h) (by intro h; cases h)).trans h1,
             (hkept_all _ (by intro h; cases h) (by intro h; cases h)).trans h2,
             (hkept_all _ (by intro h; cases h) (by intro h; cases h)).trans h3,
             (hkept_all _ (by intro h; cases h) (by intro h; cases h)).trans h4⟩
    · rw [hkept_all u (hu_nch j).2 (hu_nch j).1, hkeep_u, hsingle]
    · rw [hsingle, hkept_all u (hu_nch j).2 (hu_nch j).1, hkeep_u, hsingle]
    · intro w _ _
      by_cases hc : inC3R w
      · rcases hpt with ⟨p1, p2, p3, p4⟩; rcases hp₀ with ⟨q1, q2, q3, q4⟩
        have ht0 : μt.val (mkBase w) = μ₀.val (mkBase w) := by
          cases w with
          | trig r =>
            fin_cases r
            · rw [p1, q1]
            · have := congrArg μt.val p1; rw [μt.property] at this
              have h0 := congrArg μ₀.val q1; rw [μ₀.property] at h0; rw [← this, ← h0]
            · rw [p2, q2]
            · have := congrArg μt.val p2; rw [μt.property] at this
              have h0 := congrArg μ₀.val q2; rw [μ₀.property] at h0; rw [← this, ← h0]
          | cyc r =>
            fin_cases r
            · rw [p3, q3]
            · rw [p4, q4]
            · have := congrArg μt.val p3; rw [μt.property] at this
              have h0 := congrArg μ₀.val q3; rw [μ₀.property] at h0; rw [← this, ← h0]
          | _ => simp [inC3R] at hc
        rw [hkept_all w (by intro h; subst h; simp [inC3R] at hc) (by intro h; subst h; simp [inC3R] at hc), ht0]
      · by_cases hch_w : ∃ i : Fin (numTargets (qToDR φ)), w = .cy i ∨ w = .cx i
        · rcases hch_w with ⟨i, rfl | rfl⟩
          · by_cases hij : i = j
            · rw [hij, bm_val_right _ _, hch₀ j]
            · rw [hkept_all _ (by intro h; cases h) (fun h => hij (NonPad3k.cy.inj h)),
                  hrest i (fun h => hij (Fin.ext h)), hch₀ i]
          · by_cases hij : i = j
            · rw [hij]
              have h0 := congrArg μ₀.val (hch₀ j); rw [μ₀.property] at h0
              rw [bm_val_left _ _, ← h0]
            · have h0 := congrArg μ₀.val (hch₀ i); rw [μ₀.property] at h0
              have ht := congrArg μt.val (hrest i (fun h => hij (Fin.ext h))); rw [μt.property] at ht
              rw [hkept_all _ (fun h => hij (NonPad3k.cx.inj h)) (by intro h; cases h), ← ht, ← h0]
        · push_neg at hch_w
          rw [hkept_all w (hch_w j).2 (hch_w j).1, hkeep w hc hch_w]
  · obtain ⟨v0, hv0_eq⟩ := partner_nonpad hk1 hpadt (Sum.inl u)
    have hvu0_ne : μt.val (mkBase u) ≠ mkBase u := by rw [hkeep_u]; exact hsingle
    have hadj_uv0 : (deg3kPi2Graph φ hk1).Adj (mkBase u) (Sum.inl v0) := by
      rcases hacct (mkBase u) with hs | hadj
      · exact absurd hs hvu0_ne
      · rwa [hv0_eq] at hadj
    obtain ⟨v, rfl, _⟩ := base_mem_of_adj_p hk1 (target_pref_unchanged φ hk1 (finToTarget (qToDR φ) j)) hadj_uv0
    have hv_eq : μt.val (mkBase u) = mkBase v := hv0_eq
    have hvu_ne : v ≠ u := fun h => hsingle (by rw [← hkeep_u, hv_eq, h])
    have hv_nc3r : ¬ inC3R v := by
      intro hvc
      have hback : μt.val (mkBase v) = mkBase u := by
        have := congrArg μt.val hv_eq; rw [μt.property] at this; exact this.symm
      rcases hpt with ⟨p1, p2, p3, p4⟩
      cases v with
      | trig r =>
        fin_cases r
        · rw [p1] at hback; exact hu_nc3r (by rw [← Sum.inl.inj (Sum.inl.inj hback)]; trivial)
        · have := congrArg μt.val p1; rw [μt.property] at this
          rw [← this] at hback; exact hu_nc3r (by rw [← Sum.inl.inj (Sum.inl.inj hback)]; trivial)
        · rw [p2] at hback; exact hu_nc3r (by rw [← Sum.inl.inj (Sum.inl.inj hback)]; trivial)
        · have := congrArg μt.val p2; rw [μt.property] at this
          rw [← this] at hback; exact hu_nc3r (by rw [← Sum.inl.inj (Sum.inl.inj hback)]; trivial)
      | cyc r =>
        fin_cases r
        · rw [p3] at hback; exact hu_nc3r (by rw [← Sum.inl.inj (Sum.inl.inj hback)]; trivial)
        · rw [p4] at hback; exact hu_nc3r (by rw [← Sum.inl.inj (Sum.inl.inj hback)]; trivial)
        · have := congrArg μt.val p3; rw [μt.property] at this
          rw [← this] at hback; exact hu_nc3r (by rw [← Sum.inl.inj (Sum.inl.inj hback)]; trivial)
      | _ => simp [inC3R] at hvc
    have hv_nch : ∀ i : Fin (numTargets (qToDR φ)), v ≠ .cy i ∧ v ≠ .cx i := by
      intro i
      have hback : μt.val (mkBase v) = mkBase u := by
        have := congrArg μt.val hv_eq; rw [μt.property] at this; exact this.symm
      constructor
      · intro h; subst h
        by_cases hij : i = j
        · rw [hij, hyj] at hback; exact (hu_nch j).1 (Sum.inl.inj (Sum.inl.inj hback)).symm
        · rw [hrest i (fun h => hij (Fin.ext h))] at hback; exact (hu_nch i).2 (Sum.inl.inj (Sum.inl.inj hback)).symm
      · intro h; subst h
        by_cases hij : i = j
        · rw [hij, hxj] at hback; exact (hu_nch j).2 (Sum.inl.inj (Sum.inl.inj hback)).symm
        · have ht := congrArg μt.val (hrest i (fun h => hij (Fin.ext h))); rw [μt.property] at ht
          rw [← ht] at hback; exact (hu_nch i).1 (Sum.inl.inj (Sum.inl.inj hback)).symm
    have hcln_eq : clnOf (finToTarget (qToDR φ) j) = .cx j := by
      unfold clnOf; rw [targetToFin_finToTarget]
    have htr := target_ranks_p φ hk (finToTarget (qToDR φ) j)
    have hru_x : (deg3kPi2Profile φ hk1).rank (mkBase u) (mkBase (.cx j)) = 1 := by
      rw [← hcln_eq]; exact htr.1
    have hru_v : k + 1 ≤ (deg3kPi2Profile φ hk1).rank (mkBase u) (mkBase v) :=
      htr.2 v (by rw [hcln_eq]; exact (hv_nch j).2) (Or.inr hadj_uv0)
    -- Move A: `(cx j, u)`
    have hbpA : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μt
        (mkBase (.cx j)) (mkBase u) :=
      ⟨hadj_xu, (by rw [hxj]; exact fun h => (hu_nch j).2 (Sum.inl.inj (Sum.inl.inj h)).symm),
       (by rw [hxj, hrx_u]; omega), (by rw [hv_eq, hru_x]; omega)⟩
    let μA := blockingMove μt ((deg3kPi2Graph φ hk1).ne_of_adj hbpA.1) hbpA.2.1
    have haccA := blockingMove_isAcceptable hacct hbpA.1 hbpA.2.1
    have hpadA := padsLockedP_of_bm_nonpad hk1 hpadt _ _ hbpA
    have mA_xj : μA.val (mkBase (.cx j)) = mkBase u := bm_val_left _ _
    have mA_yj : μA.val (mkBase (.cy j)) = mkBase (.cy j) := by
      rw [bm_val_other _ _ (by intro h; cases h) (fun h => (hu_nch j).1 (Sum.inl.inj (Sum.inl.inj h)).symm)
        (by rw [hxj]; intro h; cases h) (by rw [hv_eq]; exact fun h => (hv_nch j).1 (Sum.inl.inj (Sum.inl.inj h)).symm)]
      exact hyj
    have mA_v : μA.val (mkBase v) = mkBase v := by
      rw [← hv_eq]; exact bm_val_old_right _ _ (by rw [hv_eq]; exact fun h => hvu_ne (Sum.inl.inj (Sum.inl.inj h)))
    -- Move B: `(cx j, cy j)`
    have hbpB : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μA
        (mkBase (.cx j)) (mkBase (.cy j)) :=
      ⟨hadj_xy, (by rw [mA_xj]; exact fun h => (hu_nch j).1 (Sum.inl.inj (Sum.inl.inj h))),
       (by rw [mA_xj, hrx_y, hrx_u]; omega), (by rw [mA_yj, hry_x, hry_s]; omega)⟩
    let μ1 := blockingMove μA ((deg3kPi2Graph φ hk1).ne_of_adj hbpB.1) hbpB.2.1
    have hkept_AB : ∀ w : NonPad3k (qToDR φ), w ≠ .cx j → w ≠ .cy j → w ≠ u → w ≠ v →
        μ1.val (mkBase w) = μt.val (mkBase w) := fun w h1 h2 h3 h4 => by
      rw [bm_val_other _ _ (fun h => h1 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h2 (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [mA_xj]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h))) (by rw [mA_yj]; exact fun h => h2 (Sum.inl.inj (Sum.inl.inj h))),
        bm_val_other _ _ (fun h => h1 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
          (by rw [hxj]; exact fun h => h1 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hv_eq]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h)))]
    have hkept_AB_pin : ∀ z : PinV φ, μ1.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z)) := fun z => by
      rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
          (by rw [mA_xj]; intro h; cases h) (by rw [mA_yj]; intro h; cases h),
        bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
          (by rw [hxj]; intro h; cases h) (by rw [hv_eq]; intro h; cases h)]
      exact hkeep_pin z
    refine ⟨μ1, ((hrp.trans hrt).tail ⟨hacct, _, _, hbpA, rfl⟩).tail ⟨haccA, _, _, hbpB, rfl⟩,
      padsLockedP_of_bm_nonpad hk1 hpadA _ _ hbpB, ?_, ?_, ?_, ?_, ?_, hkept_AB_pin⟩
    · intro i
      by_cases hij : i = j
      · subst hij; exact bm_val_right _ _
      · rw [hkept_AB _ (by intro h; cases h) (fun h => hij (NonPad3k.cy.inj h))
            (fun h => (hu_nch i).1 h.symm) (fun h => (hv_nch i).1 h.symm)]
        exact hrest i (fun h => hij (Fin.ext h))
    · rcases hpt with ⟨h1, h2, h3, h4⟩
      have hne_c3r : ∀ x : NonPad3k (qToDR φ), inC3R x → x ≠ .cx j ∧ x ≠ .cy j ∧ x ≠ u ∧ x ≠ v := fun x hx =>
        ⟨fun h => by subst h; simp [inC3R] at hx, fun h => by subst h; simp [inC3R] at hx,
         fun h => hu_nc3r (h ▸ hx), fun h => hv_nc3r (h ▸ hx)⟩
      exact ⟨by have ⟨a, b, c, d⟩ := hne_c3r (.trig ⟨0, by decide⟩) trivial; exact (hkept_AB _ a b c d).trans h1,
             by have ⟨a, b, c, d⟩ := hne_c3r (.trig ⟨2, by decide⟩) trivial; exact (hkept_AB _ a b c d).trans h2,
             by have ⟨a, b, c, d⟩ := hne_c3r (.cyc ⟨0, by decide⟩) trivial; exact (hkept_AB _ a b c d).trans h3,
             by have ⟨a, b, c, d⟩ := hne_c3r (.cyc ⟨1, by decide⟩) trivial; exact (hkept_AB _ a b c d).trans h4⟩
    · rw [← mA_xj]; exact bm_val_old_left _ _ (by rw [mA_xj]; exact fun h => (hu_nch j).2 (Sum.inl.inj (Sum.inl.inj h)))
    · rw [← hkeep_u, hv_eq]
      rw [bm_val_other _ _ (fun h => (hv_nch j).2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => (hv_nch j).1 (Sum.inl.inj (Sum.inl.inj h)))
        (by rw [mA_xj]; exact fun h => hvu_ne (Sum.inl.inj (Sum.inl.inj h))) (by rw [mA_yj]; exact fun h => (hv_nch j).1 (Sum.inl.inj (Sum.inl.inj h)))]
      exact mA_v
    · intro w hw1 hw2
      have hwu : w ≠ u := hw1
      have hwv : w ≠ v := fun h => hw2 (by rw [← hkeep_u, hv_eq, h])
      by_cases hc : inC3R w
      · rcases hpt with ⟨p1, p2, p3, p4⟩; rcases hp₀ with ⟨q1, q2, q3, q4⟩
        have ht0 : μt.val (mkBase w) = μ₀.val (mkBase w) := by
          cases w with
          | trig r =>
            fin_cases r
            · rw [p1, q1]
            · have := congrArg μt.val p1; rw [μt.property] at this
              have h0 := congrArg μ₀.val q1; rw [μ₀.property] at h0; rw [← this, ← h0]
            · rw [p2, q2]
            · have := congrArg μt.val p2; rw [μt.property] at this
              have h0 := congrArg μ₀.val q2; rw [μ₀.property] at h0; rw [← this, ← h0]
          | cyc r =>
            fin_cases r
            · rw [p3, q3]
            · rw [p4, q4]
            · have := congrArg μt.val p3; rw [μt.property] at this
              have h0 := congrArg μ₀.val q3; rw [μ₀.property] at h0; rw [← this, ← h0]
          | _ => simp [inC3R] at hc
        rw [hkept_AB w (by intro h; subst h; simp [inC3R] at hc) (by intro h; subst h; simp [inC3R] at hc) hwu hwv, ht0]
      · by_cases hch_w : ∃ i : Fin (numTargets (qToDR φ)), w = .cy i ∨ w = .cx i
        · rcases hch_w with ⟨i, rfl | rfl⟩
          · by_cases hij : i = j
            · rw [hij, bm_val_right _ _, hch₀ j]
            · rw [hkept_AB _ (by intro h; cases h) (fun h => hij (NonPad3k.cy.inj h)) hwu hwv,
                  hrest i (fun h => hij (Fin.ext h)), hch₀ i]
          · by_cases hij : i = j
            · rw [hij]
              have h0 := congrArg μ₀.val (hch₀ j); rw [μ₀.property] at h0
              rw [bm_val_left _ _, ← h0]
            · have h0 := congrArg μ₀.val (hch₀ i); rw [μ₀.property] at h0
              have ht := congrArg μt.val (hrest i (fun h => hij (Fin.ext h))); rw [μt.property] at ht
              rw [hkept_AB _ (fun h => hij (NonPad3k.cx.inj h)) (by intro h; cases h) hwu hwv, ← ht, ← h0]
        · push_neg at hch_w
          rw [hkept_AB w (hch_w j).2 (hch_w j).1 hwu hwv, hkeep w hc hch_w]

private def isSBVert3kP {φ : QFormula} (u : NonPad3k (qToDR φ)) : Prop :=
  ∃ j : Fin (numTargets (qToDR φ)), j.val + 1 < numTargets (qToDR φ) ∧
    targetToNonPad (finToTarget (qToDR φ) j) = u

private theorem finToTarget_last_p (φ : QFormula) :
    targetToNonPad (finToTarget (qToDR φ) ⟨numTargets (qToDR φ) - 1,
      by have := qToDR_clauses_pos φ; dsimp [numTargets]; omega⟩) =
    toutLast3k (qToDR φ) (qToDR_clauses_pos φ) := by
  have hm := qToDR_clauses_pos φ
  have h1 : ¬ (numTargets (qToDR φ) - 1 < 15 * (qToDR φ).clauses.length) := by dsimp [numTargets]; omega
  have h2 : ¬ (numTargets (qToDR φ) - 1 < 19 * (qToDR φ).clauses.length) := by dsimp [numTargets]; omega
  have h3 : ¬ (numTargets (qToDR φ) - 1 < 20 * (qToDR φ).clauses.length) := by dsimp [numTargets]; omega
  have h4 : ¬ (numTargets (qToDR φ) - 1 < 24 * (qToDR φ).clauses.length) := by dsimp [numTargets]; omega
  simp only [finToTarget, h1, h2, h3, h4, dite_false, targetToNonPad, toutLast3k]
  congr 1; apply Fin.ext; dsimp [numTargets, numGates, numCl]; omega

private theorem targetToNonPad_ne_toutLast_p (φ : QFormula)
    (j : Fin (numTargets (qToDR φ))) (hj : j.val + 1 < numTargets (qToDR φ)) :
    targetToNonPad (finToTarget (qToDR φ) j) ≠ toutLast3k (qToDR φ) (qToDR_clauses_pos φ) := by
  have hm := qToDR_clauses_pos φ
  intro heq
  have ht : finToTarget (qToDR φ) j = .tout ⟨numGates (qToDR φ) - 1, by dsimp [numGates, numCl]; omega⟩ := by
    cases hft : finToTarget (qToDR φ) j with
    | tout g =>
      rw [hft] at heq
      simp only [targetToNonPad, toutLast3k, NonPad3k.tout.injEq] at heq
      rw [heq]
    | _ => rw [hft] at heq; simp [targetToNonPad, toutLast3k] at heq
  have hval := congrArg (fun x => (targetToFin (qToDR φ) x).val) ht
  dsimp only at hval
  rw [targetToFin_finToTarget] at hval
  simp only [targetToFin] at hval
  dsimp [numTargets, numGates, numCl] at hj hval; omega

private theorem targetToNonPad_ne_inv_p (φ : QFormula) (j : Fin (numTargets (qToDR φ))) :
    targetToNonPad (finToTarget (qToDR φ) j) ≠ .inv := by
  cases finToTarget (qToDR φ) j <;> simp [targetToNonPad]

private theorem wave_clear_SB_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀)
    (hinv₀ : μ₀.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosedP μ₁ ∧
      ActiveStateP μ₁ ∧
      μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) ∧
      (∀ u : NonPad3k (qToDR φ), isSBVert3kP u → μ₁.val (mkBase u) = mkBase u) ∧
      (∀ w : NonPad3k (qToDR φ), μ₁.val (mkBase w) = μ₀.val (mkBase w) ∨ μ₁.val (mkBase w) = mkBase w) ∧
      (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  suffices h : ∀ n (hn : n ≤ numTargets (qToDR φ) - 1),
      ∃ μ₁ : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μ₁ ∧
        PadsLockedP hk1 μ₁ ∧
        ChainClosedP μ₁ ∧
        ActiveStateP μ₁ ∧
        μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) hm) ∧
        (∀ j : Fin (numTargets (qToDR φ)), j.val < n →
          μ₁.val (mkBase (targetToNonPad (finToTarget (qToDR φ) j))) =
            mkBase (targetToNonPad (finToTarget (qToDR φ) j))) ∧
        (∀ w : NonPad3k (qToDR φ), μ₁.val (mkBase w) = μ₀.val (mkBase w) ∨ μ₁.val (mkBase w) = mkBase w) ∧
        (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) by
    obtain ⟨μ₁, hr, hpad, hch, hp, hinv, hsb, hkeep, hpin⟩ := h (numTargets (qToDR φ) - 1) (le_refl _)
    refine ⟨μ₁, hr, hpad, hch, hp, hinv, ?_, hkeep, hpin⟩
    intro u ⟨j, hj, hu⟩; rw [← hu]; exact hsb j (by omega)
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hch₀, hp₀, hinv₀, fun _ hj => by omega,
      fun _ => Or.inl rfl, fun _ => rfl⟩
  | succ n ih =>
    intro hn
    have hlt : n < numTargets (qToDR φ) := by dsimp [numTargets] at hn ⊢; omega
    obtain ⟨μn, hrn, hpadn, hchn, hpn, hinvn, hsbn, hkeepn, hkeep_pin⟩ := ih (by omega)
    have haccn := kReachable_isAcceptable_p hacc₀ hrn
    let jn : Fin (numTargets (qToDR φ)) := ⟨n, hlt⟩
    obtain ⟨μn', hrn', hpadn', hchn', hpn', hsingle_u, hsingle_v, hkeep_other, hpin'⟩ :=
      clear_target_p hk haccn hpadn hchn hpn jn
    have hun_ne_tl : targetToNonPad (finToTarget (qToDR φ) jn) ≠ toutLast3k (qToDR φ) hm :=
      targetToNonPad_ne_toutLast_p φ jn (by dsimp [jn]; omega)
    have hinv_ne_u : (.inv : NonPad3k (qToDR φ)) ≠ targetToNonPad (finToTarget (qToDR φ) jn) :=
      (targetToNonPad_ne_inv_p φ jn).symm
    have hinv_ne_mu : mkBase (.inv : NonPad3k (qToDR φ)) ≠ μn.val (mkBase (targetToNonPad (finToTarget (qToDR φ) jn))) := by
      intro heq
      have hback := congrArg μn.val heq
      rw [μn.property, hinvn] at hback
      exact hun_ne_tl (Sum.inl.inj (Sum.inl.inj hback)).symm
    have hor_step : ∀ w : NonPad3k (qToDR φ), μn'.val (mkBase w) = μn.val (mkBase w) ∨ μn'.val (mkBase w) = mkBase w := by
      intro w
      by_cases h1 : w = targetToNonPad (finToTarget (qToDR φ) jn)
      · right; rw [h1]; exact hsingle_u
      · by_cases h2 : mkBase w = μn.val (mkBase (targetToNonPad (finToTarget (qToDR φ) jn)))
        · right; rw [h2]; exact hsingle_v
        · left; exact hkeep_other w h1 h2
    refine ⟨μn', hrn.trans hrn', hpadn', hchn', hpn', ?_, ?_, ?_, fun z => (hpin' z).trans (hkeep_pin z)⟩
    · rw [hkeep_other .inv hinv_ne_u hinv_ne_mu, hinvn]
    · intro j hj
      by_cases hjn : j.val = n
      · have heq : j = jn := Fin.ext hjn; rw [heq]; exact hsingle_u
      · rcases hor_step (targetToNonPad (finToTarget (qToDR φ) j)) with h | h
        · rw [h]; exact hsbn j (by omega)
        · exact h
    · intro w
      rcases hor_step w with h | h
      · rw [h]; exact hkeepn w
      · exact Or.inr h
private theorem push_port_step_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (p b slot : NonPad3k (qToDR φ))
    (hunch : deg3kPi2Pref φ k (Nat.le_of_succ_le hk) (mkBase p) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k (Nat.le_of_succ_le hk) (mkN3 p)).map embedBase)
    (hpref_p : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k (Nat.le_of_succ_le hk) (mkN3 p) =
      [mkN3 b] ++ priv3 (some p) (q1Idx k) ++ [mkN3 slot] ++ priv3 (some p) (q2Idx k))
    (hr_bp : (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank (mkBase b) (mkBase p) ≤ k + 2)
    (hr_bs : (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank (mkBase b) (mkBase b) = 2 * k + 2)
    (hb_single : μ₀.val (mkBase b) = mkBase b) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      (μ₁.val (mkBase p) = mkBase p ∨ μ₁.val (mkBase p) = mkBase b) ∧
      (∀ w : NonPad3k (qToDR φ), w ≠ p → w ≠ b →
        μ₁.val (mkBase w) = μ₀.val (mkBase w) ∨ μ₁.val (mkBase w) = mkBase w) ∧
      (∀ w : NonPad3k (qToDR φ), w ≠ p → w ≠ b → μ₀.val (mkBase w) ≠ mkBase p →
        μ₁.val (mkBase w) = μ₀.val (mkBase w)) ∧
      (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hq1 := length_q1Idx hk
  by_cases hps : μ₀.val (mkBase p) = mkBase p
  · exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, Or.inl hps,
      fun _ _ _ => Or.inl rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
  · obtain ⟨v0, hv0⟩ := partner_nonpad hk1 hpad₀ (Sum.inl p)
    have hadj_pv0 : (deg3kPi2Graph φ hk1).Adj (mkBase p) (Sum.inl v0) := by
      rcases hacc₀ (mkBase p) with hs | hadj
      · exact absurd hs hps
      · rwa [hv0] at hadj
    obtain ⟨v, rfl, hmem⟩ := base_mem_of_adj_p hk1 hunch hadj_pv0
    have hv : μ₀.val (mkBase p) = mkBase v := hv0
    have hv_eq_slot : v = slot := by
      rw [hpref_p] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with h | h
      · exfalso
        have hvb : v = b := Sum.inl.inj h
        have hback := congrArg μ₀.val hv
        rw [μ₀.property, hvb, hb_single] at hback
        exact hps (by rw [hv, hvb, hback])
      · exact Sum.inl.inj h
    have hr_pb : (deg3kPi2Profile φ hk1).rank (mkBase p) (mkBase b) = 1 :=
      rk_base_eq_1 φ hk1 hunch (by simpa [List.append_assoc] using hpref_p)
    have hr_pslot : (deg3kPi2Profile φ hk1).rank (mkBase p) (mkBase slot) = k + 1 := by
      rw [rank_base_split φ hk1 hunch
        (pre := [mkN3 b] ++ priv3 (some p) (q1Idx k))
        (post := priv3 (some p) (q2Idx k)) (by simpa [List.append_assoc] using hpref_p)]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
    have hadj_pb : (deg3kPi2Graph φ hk1).Adj (mkBase p) (mkBase b) := by
      change mkBase b ∈ deg3kPi2Pref φ k hk1 (mkBase p)
      rw [hunch, hpref_p]; simp [mkBase, embedBase, mkN3]
    have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ (mkBase p) (mkBase b) :=
      ⟨hadj_pb, (by rw [hv, hv_eq_slot]; intro h; have hsb := Sum.inl.inj (Sum.inl.inj h); subst hsb
                    have hback := congrArg μ₀.val hv; rw [μ₀.property, hv_eq_slot, hb_single] at hback
                    exact hps (by rw [hv, hv_eq_slot, hback.symm])),
       (by rw [hv, hv_eq_slot, hr_pb, hr_pslot]; omega),
       (by rw [hb_single]; omega)⟩
    let μ1 := blockingMove μ₀ ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
    refine ⟨μ1, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
      padsLockedP_of_bm_nonpad hk1 hpad₀ _ _ hbp, Or.inr (bm_val_left _ _), ?_, ?_, ?_⟩
    · intro w hwp hwb
      by_cases hws : mkBase w = μ₀.val (mkBase p)
      · right; rw [hws]; exact bm_val_old_left _ _ hps
      · left
        exact bm_val_other _ _ (fun h => hwp (Sum.inl.inj (Sum.inl.inj h))) (fun h => hwb (Sum.inl.inj (Sum.inl.inj h)))
          hws (by rw [hb_single]; exact fun h => hwb (Sum.inl.inj (Sum.inl.inj h)))
    · intro w hwp hwb hwnp
      have hws : mkBase w ≠ μ₀.val (mkBase p) := by
        intro heq; have := congrArg μ₀.val heq; rw [μ₀.property] at this; exact hwnp this
      exact bm_val_other _ _ (fun h => hwp (Sum.inl.inj (Sum.inl.inj h))) (fun h => hwb (Sum.inl.inj (Sum.inl.inj h)))
        hws (by rw [hb_single]; exact fun h => hwb (Sum.inl.inj (Sum.inl.inj h)))
    · intro z
      exact bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
        (by rw [hv]; intro h; cases h) (by rw [hb_single]; intro h; cases h)

private theorem isSBVert3kP_b0 (φ : QFormula) (y : DROcc (qToDR φ)) : isSBVert3kP (.b0 y) :=
  ⟨targetToFin (qToDR φ) (.b0 y),
   by have := (occToFin (qToDR φ) y).isLt; have := qToDR_clauses_pos φ; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3kP_p1 (φ : QFormula) (y : DROcc (qToDR φ)) : isSBVert3kP (.p1 y) :=
  ⟨targetToFin (qToDR φ) (.p1 y),
   by have := (occToFin (qToDR φ) y).isLt; have := qToDR_clauses_pos φ; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3kP_p2 (φ : QFormula) (y : DROcc (qToDR φ)) : isSBVert3kP (.p2 y) :=
  ⟨targetToFin (qToDR φ) (.p2 y),
   by have := (occToFin (qToDR φ) y).isLt; have := qToDR_clauses_pos φ; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem occToFin_finToOcc_p (ψ : DRFormula) (i : Fin (3 * ψ.clauses.length)) :
    occToFin ψ (finToOcc ψ i) = i := by
  apply Fin.ext; simp [occToFin, finToOcc]; omega

private theorem finToOcc_occToFin_p (ψ : DRFormula) (y : DROcc ψ) :
    finToOcc ψ (occToFin ψ y) = y := by
  rcases y with ⟨⟨c, hc⟩, ⟨s, hs⟩⟩
  simp only [finToOcc, occToFin, Prod.mk.injEq, Fin.mk.injEq]
  omega

private theorem clToFin_finToCl_p (ψ : DRFormula) (i : Fin (numCl ψ)) :
    clToFin ψ (finToCl ψ i) = i := by
  apply Fin.ext; unfold finToCl; split_ifs with h
  · simp [clToFin]
  · simp only [clToFin]
    have h1 := congrArg Fin.val (occToFin_finToOcc_p ψ ⟨i.val - ψ.clauses.length, by have := i.isLt; dsimp [numCl] at this; omega⟩)
    dsimp at h1; omega

private theorem finToCl_clToFin_p (ψ : DRFormula) (cl : DRClauseId ψ) :
    finToCl ψ (clToFin ψ cl) = cl := by
  cases cl with
  | inl c => simp [clToFin, finToCl, c.isLt]
  | inr y =>
    have hge : ¬ (ψ.clauses.length + (occToFin ψ y).val < ψ.clauses.length) := by omega
    simp only [clToFin, finToCl, hge, dite_false, Sum.inr.injEq]
    have hsub : (⟨ψ.clauses.length + (occToFin ψ y).val - ψ.clauses.length,
        by have := (occToFin ψ y).isLt; omega⟩ : Fin (3 * ψ.clauses.length)) = occToFin ψ y := by
      apply Fin.ext; dsimp; omega
    rw [hsub, finToOcc_occToFin_p]
private theorem isSBVert3kP_mA (φ : QFormula) (cl : DRClauseId (qToDR φ)) : isSBVert3kP (.mA cl) :=
  ⟨targetToFin (qToDR φ) (.mA cl),
   by have h1 := (clToFin (qToDR φ) cl).isLt; dsimp [numCl] at h1; have := qToDR_clauses_pos φ; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3kP_mB (φ : QFormula) (c : Fin (qToDR φ).clauses.length) : isSBVert3kP (.mB c) :=
  ⟨targetToFin (qToDR φ) (.mB c),
   by have := qToDR_clauses_pos φ; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem push_phase1_ports_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀)
    (hinv₀ : μ₀.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)))
    (hsb₀ : ∀ u : NonPad3k (qToDR φ), isSBVert3kP u → μ₀.val (mkBase u) = mkBase u) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosedP μ₁ ∧
      ActiveStateP μ₁ ∧
      μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) ∧
      (∀ y : DROcc (qToDR φ),
        (μ₁.val (mkBase (.a0 y)) = mkBase (.a0 y) ∨ μ₁.val (mkBase (.a0 y)) = mkBase (.b0 y)) ∧
        (μ₁.val (mkBase (.q1 y)) = mkBase (.q1 y) ∨ μ₁.val (mkBase (.q1 y)) = mkBase (.p1 y)) ∧
        (μ₁.val (mkBase (.q2 y)) = mkBase (.q2 y) ∨ μ₁.val (mkBase (.q2 y)) = mkBase (.p2 y))) ∧
      (∀ cl : DRClauseId (qToDR φ), μ₁.val (mkBase (.mA cl)) = mkBase (.mA cl)) ∧
      (∀ c : Fin (qToDR φ).clauses.length, μ₁.val (mkBase (.mB c)) = mkBase (.mB c)) ∧
      (∀ w : NonPad3k (qToDR φ),
        (∀ y : DROcc (qToDR φ), w ≠ .a0 y ∧ w ≠ .b0 y ∧ w ≠ .q1 y ∧ w ≠ .p1 y ∧ w ≠ .q2 y ∧ w ≠ .p2 y) →
        μ₁.val (mkBase w) = μ₀.val (mkBase w) ∨ μ₁.val (mkBase w) = mkBase w) ∧
      (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  suffices h : ∀ n (hn : n ≤ 3 * (qToDR φ).clauses.length),
      ∃ μ₁ : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μ₁ ∧
        PadsLockedP hk1 μ₁ ∧
        ChainClosedP μ₁ ∧
        ActiveStateP μ₁ ∧
        μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) hm) ∧
        (∀ y : DROcc (qToDR φ), (occToFin (qToDR φ) y).val < n →
          (μ₁.val (mkBase (.a0 y)) = mkBase (.a0 y) ∨ μ₁.val (mkBase (.a0 y)) = mkBase (.b0 y)) ∧
          (μ₁.val (mkBase (.q1 y)) = mkBase (.q1 y) ∨ μ₁.val (mkBase (.q1 y)) = mkBase (.p1 y)) ∧
          (μ₁.val (mkBase (.q2 y)) = mkBase (.q2 y) ∨ μ₁.val (mkBase (.q2 y)) = mkBase (.p2 y))) ∧
        (∀ y : DROcc (qToDR φ), n ≤ (occToFin (qToDR φ) y).val →
          μ₁.val (mkBase (.b0 y)) = mkBase (.b0 y) ∧
          μ₁.val (mkBase (.p1 y)) = mkBase (.p1 y) ∧
          μ₁.val (mkBase (.p2 y)) = mkBase (.p2 y)) ∧
        (∀ cl : DRClauseId (qToDR φ), μ₁.val (mkBase (.mA cl)) = mkBase (.mA cl)) ∧
        (∀ c : Fin (qToDR φ).clauses.length, μ₁.val (mkBase (.mB c)) = mkBase (.mB c)) ∧
        (∀ w : NonPad3k (qToDR φ),
          (∀ y : DROcc (qToDR φ), w ≠ .a0 y ∧ w ≠ .b0 y ∧ w ≠ .q1 y ∧ w ≠ .p1 y ∧ w ≠ .q2 y ∧ w ≠ .p2 y) →
          μ₁.val (mkBase w) = μ₀.val (mkBase w) ∨ μ₁.val (mkBase w) = mkBase w) ∧
        (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) by
    obtain ⟨μ₁, hr, hpad, hch, hp, hinv, hdone, _, hmA, hmB, hkeep, hpin⟩ := h (3 * (qToDR φ).clauses.length) (le_refl _)
    exact ⟨μ₁, hr, hpad, hch, hp, hinv, fun y => hdone y (occToFin (qToDR φ) y).isLt, hmA, hmB, hkeep, hpin⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hch₀, hp₀, hinv₀,
      fun _ hlt => by omega,
      fun y _ => ⟨hsb₀ _ (isSBVert3kP_b0 φ y), hsb₀ _ (isSBVert3kP_p1 φ y), hsb₀ _ (isSBVert3kP_p2 φ y)⟩,
      fun cl => hsb₀ _ (isSBVert3kP_mA φ cl), fun c => hsb₀ _ (isSBVert3kP_mB φ c),
      fun _ _ => Or.inl rfl, fun _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨μa, hra, hpada, hcha, hpa, hinva, hdonea, hrema, hmAa, hmBa, hkeepa, hpina⟩ := ih (by omega)
    have hacca := kReachable_isAcceptable_p hacc₀ hra
    let y0 : DROcc (qToDR φ) := finToOcc (qToDR φ) ⟨n, by omega⟩
    have hy0_idx : (occToFin (qToDR φ) y0).val = n := by dsimp [y0]; rw [occToFin_finToOcc_p]
    have hrem0 := hrema y0 (by omega)
    -- Step 1: `(a0 y0, b0 y0)`
    have hrb0_a0 : (deg3kPi2Profile φ hk1).rank (mkBase (.b0 y0)) (mkBase (.a0 y0)) ≤ k + 2 := by
      rw [rank_base_split φ hk1 rfl
        (pre := [mkN3 (clnOf (.b0 y0))] ++ priv3 (some (.b0 y0)) (q1Idx k))
        (post := mkN3 (.a1 y0) :: priv3 (some (.b0 y0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
    have hrb0_s : (deg3kPi2Profile φ hk1).rank (mkBase (.b0 y0)) (mkBase (.b0 y0)) = 2 * k + 2 := by
      rw [rank_base_self φ hk1 rfl]
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
    obtain ⟨μb, hrb, hpadb, ha0b, hkb_or, hkb_eq, hpinb⟩ := push_port_step_p hk hacca hpada
      (.a0 y0) (.b0 y0) (slotVert3k (negActSlot (qToDR φ) y0)) rfl
      (by simp [deg3kPref, List.append_assoc]) hrb0_a0 hrb0_s hrem0.1
    have haccb := kReachable_isAcceptable_p hacca hrb
    -- Step 2: `(q1 y0, p1 y0)` (if `isPinOcc φ y0`, `q1 y0` is already single since `p1 y0` is single)
    have hp1_b : μb.val (mkBase (.p1 y0)) = mkBase (.p1 y0) := by
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by rw [hrem0.2.1]; intro h; cases h)]; exact hrem0.2.1
    have hstep_q1 : ∃ μc : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μb μc ∧
        PadsLockedP hk1 μc ∧
        (μc.val (mkBase (.q1 y0)) = mkBase (.q1 y0) ∨ μc.val (mkBase (.q1 y0)) = mkBase (.p1 y0)) ∧
        (∀ w : NonPad3k (qToDR φ), w ≠ .q1 y0 → w ≠ .p1 y0 →
          μc.val (mkBase w) = μb.val (mkBase w) ∨ μc.val (mkBase w) = mkBase w) ∧
        (∀ w : NonPad3k (qToDR φ), w ≠ .q1 y0 → w ≠ .p1 y0 → μb.val (mkBase w) ≠ mkBase (.q1 y0) →
          μc.val (mkBase w) = μb.val (mkBase w)) ∧
        (∀ z : PinV φ, μc.val (Sum.inl (Sum.inr z)) = μb.val (Sum.inl (Sum.inr z))) := by
      by_cases hpo : isPinOcc φ y0
      · have hq1_single : μb.val (mkBase (.q1 y0)) = mkBase (.q1 y0) := by
          by_contra hne
          obtain ⟨v0, hv0⟩ := partner_nonpad hk1 hpadb (Sum.inl (.q1 y0))
          have hadj : (deg3kPi2Graph φ hk1).Adj (mkBase (.q1 y0)) (Sum.inl v0) := by
            rcases haccb (mkBase (.q1 y0)) with hs | ha
            · exact absurd hs hne
            · rwa [hv0] at ha
          have hmem : Sum.inl v0 ∈ deg3kPi2Pref φ k hk1 (mkBase (.q1 y0)) := hadj
          have hnpP : ∀ (l : List (LocalPad k)), (Sum.inl v0 : Deg3kPi2V φ k) ∉ privP (some (Sum.inl (.q1 y0))) l := by
            intro l hm'; simp only [privP, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
          simp only [deg3kPi2Pref, mkBase, hpo, ite_true, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, hnpP] at hmem
          have hback := congrArg μb.val hv0
          rw [μb.property, hmem] at hback
          change mkBase (.q1 y0) = μb.val (mkBase (.p1 y0)) at hback
          rw [hp1_b] at hback; cases hback
        exact ⟨μb, Relation.ReflTransGen.refl, hpadb, Or.inl hq1_single,
          fun _ _ _ => Or.inl rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
      · have hrp1_q1 : (deg3kPi2Profile φ hk1).rank (mkBase (.p1 y0)) (mkBase (.q1 y0)) ≤ k + 2 := by
          rw [rank_base_split φ hk1 rfl
            (pre := [mkN3 (clnOf (.p1 y0))] ++ priv3 (some (.p1 y0)) (q1Idx k) ++ [mkN3 (.a1 y0)])
            (post := priv3 (some (.p1 y0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
        have hrp1_s : (deg3kPi2Profile φ hk1).rank (mkBase (.p1 y0)) (mkBase (.p1 y0)) = 2 * k + 2 := by
          rw [rank_base_self φ hk1 rfl]
          simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
        exact push_port_step_p hk haccb hpadb (.q1 y0) (.p1 y0) (slotVert3k (posActSlot0 (qToDR φ) y0))
          (by simp [deg3kPi2Pref, hpo])
          (by simp [deg3kPref, List.append_assoc]) hrp1_q1 hrp1_s hp1_b
    obtain ⟨μc, hrc, hpadc, hq1c, hkc_or, hkc_eq, hpinc⟩ := hstep_q1
    have haccc := kReachable_isAcceptable_p haccb hrc
    -- Step 3: `(q2 y0, p2 y0)`
    have hrp2_q2 : (deg3kPi2Profile φ hk1).rank (mkBase (.p2 y0)) (mkBase (.q2 y0)) ≤ k + 2 := by
      rw [rank_base_split φ hk1 rfl
        (pre := [mkN3 (clnOf (.p2 y0))] ++ priv3 (some (.p2 y0)) (q1Idx k) ++ [mkN3 (.a2 y0)])
        (post := priv3 (some (.p2 y0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
    have hrp2_s : (deg3kPi2Profile φ hk1).rank (mkBase (.p2 y0)) (mkBase (.p2 y0)) = 2 * k + 2 := by
      rw [rank_base_self φ hk1 rfl]
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
    have hp2_c : μc.val (mkBase (.p2 y0)) = mkBase (.p2 y0) := by
      have hp2_b : μb.val (mkBase (.p2 y0)) = mkBase (.p2 y0) := by
        rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by rw [hrem0.2.2]; intro h; cases h)]; exact hrem0.2.2
      rw [hkc_eq _ (by intro h; cases h) (by intro h; cases h) (by rw [hp2_b]; intro h; cases h)]; exact hp2_b
    obtain ⟨μd, hrd, hpadd, hq2d, hkd_or, hkd_eq, hpind⟩ := push_port_step_p hk haccc hpadc
      (.q2 y0) (.p2 y0) (slotVert3k (posActSlot1 (qToDR φ) y0)) rfl
      (by simp [deg3kPref, List.append_assoc]) hrp2_q2 hrp2_s hp2_c
    have hpres_eq : ∀ w : NonPad3k (qToDR φ),
        w ≠ .a0 y0 → w ≠ .b0 y0 → w ≠ .q1 y0 → w ≠ .p1 y0 → w ≠ .q2 y0 → w ≠ .p2 y0 →
        μa.val (mkBase w) ≠ mkBase (.a0 y0) → μa.val (mkBase w) ≠ mkBase (.q1 y0) → μa.val (mkBase w) ≠ mkBase (.q2 y0) →
        μd.val (mkBase w) = μa.val (mkBase w) := by
      intro w h1 h2 h3 h4 h5 h6 hp1 hp2 hp3
      have hb : μb.val (mkBase w) = μa.val (mkBase w) := hkb_eq w h1 h2 hp1
      have hc : μc.val (mkBase w) = μb.val (mkBase w) := hkc_eq w h3 h4 (by rw [hb]; exact hp2)
      have hd : μd.val (mkBase w) = μc.val (mkBase w) := hkd_eq w h5 h6 (by rw [hc, hb]; exact hp3)
      rw [hd, hc, hb]
    refine ⟨μd, (hra.trans hrb).trans (hrc.trans hrd), hpadd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun z => (hpind z).trans ((hpinc z).trans ((hpinb z).trans (hpina z)))⟩
    · intro i
      rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hcha i]; intro h; cases h) (by rw [hcha i]; intro h; cases h) (by rw [hcha i]; intro h; cases h)]
      exact hcha i
    · rcases hpa with ⟨p1, p2, p3, p4⟩
      exact ⟨(hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by rw [p1]; intro h; cases h) (by rw [p1]; intro h; cases h) (by rw [p1]; intro h; cases h)).trans p1,
             (hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by rw [p2]; intro h; cases h) (by rw [p2]; intro h; cases h) (by rw [p2]; intro h; cases h)).trans p2,
             (hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by rw [p3]; intro h; cases h) (by rw [p3]; intro h; cases h) (by rw [p3]; intro h; cases h)).trans p3,
             (hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by rw [p4]; intro h; cases h) (by rw [p4]; intro h; cases h) (by rw [p4]; intro h; cases h)).trans p4⟩
    · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hinva]; simp [toutLast3k, mkBase]) (by rw [hinva]; simp [toutLast3k, mkBase]) (by rw [hinva]; simp [toutLast3k, mkBase])]
      exact hinva
    · intro y hy
      by_cases hy_eq : y = y0
      · rw [hy_eq]
        refine ⟨?_, ?_, hq2d⟩
        · have h1 : μc.val (mkBase (.a0 y0)) = μb.val (mkBase (.a0 y0)) :=
            hkc_eq _ (by intro h; cases h) (by intro h; cases h) (by rcases ha0b with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj (Sum.inl.inj heq)))
          have h2 : μd.val (mkBase (.a0 y0)) = μc.val (mkBase (.a0 y0)) :=
            hkd_eq _ (by intro h; cases h) (by intro h; cases h) (by rw [h1]; rcases ha0b with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj (Sum.inl.inj heq)))
          rw [h2, h1]; exact ha0b
        · have h2 : μd.val (mkBase (.q1 y0)) = μc.val (mkBase (.q1 y0)) :=
            hkd_eq _ (by intro h; cases h) (by intro h; cases h) (by rcases hq1c with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj (Sum.inl.inj heq)))
          rw [h2]; exact hq1c
      · have hlt : (occToFin (qToDR φ) y).val < n := by
          have : (occToFin (qToDR φ) y).val ≠ n := fun h => hy_eq (by
            have hf : occToFin (qToDR φ) y = ⟨n, by omega⟩ := Fin.ext h
            have := congrArg (finToOcc (qToDR φ)) hf
            rwa [finToOcc_occToFin_p] at this)
          omega
        have hd0 := hdonea y hlt
        refine ⟨?_, ?_, ?_⟩
        · rw [hpres_eq _ (fun h => hy_eq (NonPad3k.a0.inj h)) (by intro h; cases h) (by intro h; cases h)
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (by rcases hd0.1 with h | h <;> (rw [h]; intro heq; first | exact hy_eq (NonPad3k.a0.inj (Sum.inl.inj (Sum.inl.inj heq))) | cases Sum.inl.inj (Sum.inl.inj heq)))
            (by rcases hd0.1 with h | h <;> (rw [h]; intro heq; cases heq))
            (by rcases hd0.1 with h | h <;> (rw [h]; intro heq; cases heq))]; exact hd0.1
        · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (fun h => hy_eq (NonPad3k.q1.inj h))
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (by rcases hd0.2.1 with h | h <;> (rw [h]; intro heq; cases heq))
            (by rcases hd0.2.1 with h | h <;> (rw [h]; intro heq; first | exact hy_eq (NonPad3k.q1.inj (Sum.inl.inj (Sum.inl.inj heq))) | cases Sum.inl.inj (Sum.inl.inj heq)))
            (by rcases hd0.2.1 with h | h <;> (rw [h]; intro heq; cases heq))]; exact hd0.2.1
        · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (by intro h; cases h) (fun h => hy_eq (NonPad3k.q2.inj h)) (by intro h; cases h)
            (by rcases hd0.2.2 with h | h <;> (rw [h]; intro heq; cases heq))
            (by rcases hd0.2.2 with h | h <;> (rw [h]; intro heq; cases heq))
            (by rcases hd0.2.2 with h | h <;> (rw [h]; intro heq; first | exact hy_eq (NonPad3k.q2.inj (Sum.inl.inj (Sum.inl.inj heq))) | cases Sum.inl.inj (Sum.inl.inj heq)))]; exact hd0.2.2
    · intro y hy
      have hy_ne : y ≠ y0 := fun h => by subst h; omega
      have hremy := hrema y (by omega)
      exact ⟨(hpres_eq _ (by intro h; cases h) (fun h => hy_ne (NonPad3k.b0.inj h)) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by rw [hremy.1]; intro h; cases h) (by rw [hremy.1]; intro h; cases h) (by rw [hremy.1]; intro h; cases h)).trans hremy.1,
             (hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (fun h => hy_ne (NonPad3k.p1.inj h)) (by intro h; cases h) (by intro h; cases h)
              (by rw [hremy.2.1]; intro h; cases h) (by rw [hremy.2.1]; intro h; cases h) (by rw [hremy.2.1]; intro h; cases h)).trans hremy.2.1,
             (hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (fun h => hy_ne (NonPad3k.p2.inj h))
              (by rw [hremy.2.2]; intro h; cases h) (by rw [hremy.2.2]; intro h; cases h) (by rw [hremy.2.2]; intro h; cases h)).trans hremy.2.2⟩
    · intro cl
      rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hmAa cl]; intro h; cases h) (by rw [hmAa cl]; intro h; cases h) (by rw [hmAa cl]; intro h; cases h)]
      exact hmAa cl
    · intro c
      rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hmBa c]; intro h; cases h) (by rw [hmBa c]; intro h; cases h) (by rw [hmBa c]; intro h; cases h)]
      exact hmBa c
    · intro w hw
      have hw0 := hw y0
      rcases hkd_or w hw0.2.2.2.2.1 hw0.2.2.2.2.2 with h1 | h1
      · rcases hkc_or w hw0.2.2.1 hw0.2.2.2.1 with h2 | h2
        · rcases hkb_or w hw0.1 hw0.2.1 with h3 | h3
          · rw [h1, h2, h3]; exact hkeepa w hw
          · exact Or.inr (by rw [h1, h2, h3])
        · exact Or.inr (by rw [h1, h2])
      · exact Or.inr h1

private theorem push_phase2_gA_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀)
    (hinv₀ : μ₀.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)))
    (hports₀ : ∀ y : DROcc (qToDR φ),
      (μ₀.val (mkBase (.a0 y)) = mkBase (.a0 y) ∨ μ₀.val (mkBase (.a0 y)) = mkBase (.b0 y)) ∧
      (μ₀.val (mkBase (.q1 y)) = mkBase (.q1 y) ∨ μ₀.val (mkBase (.q1 y)) = mkBase (.p1 y)) ∧
      (μ₀.val (mkBase (.q2 y)) = mkBase (.q2 y) ∨ μ₀.val (mkBase (.q2 y)) = mkBase (.p2 y)))
    (hmA₀ : ∀ cl : DRClauseId (qToDR φ), μ₀.val (mkBase (.mA cl)) = mkBase (.mA cl))
    (hmB₀ : ∀ c : Fin (qToDR φ).clauses.length, μ₀.val (mkBase (.mB c)) = mkBase (.mB c))
    (he₀ : ∀ cl : DRClauseId (qToDR φ), μ₀.val (mkBase (.e cl)) = mkBase (.e cl)) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosedP μ₁ ∧
      ActiveStateP μ₁ ∧
      μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) ∧
      (∀ cl : DRClauseId (qToDR φ), μ₁.val (mkBase (.gA cl)) = mkBase (.gA cl)) ∧
      (∀ c : Fin (qToDR φ).clauses.length, μ₁.val (mkBase (.mB c)) = mkBase (.mB c)) ∧
      (∀ w : NonPad3k (qToDR φ),
        (∀ cl : DRClauseId (qToDR φ), w ≠ .s0 cl ∧ w ≠ .s1 cl ∧ w ≠ .mA cl ∧ w ≠ .gA cl) →
        μ₁.val (mkBase w) = μ₀.val (mkBase w) ∨ μ₁.val (mkBase w) = mkBase w) ∧
      (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  suffices h : ∀ n (hn : n ≤ numCl (qToDR φ)),
      ∃ μ₁ : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μ₁ ∧
        PadsLockedP hk1 μ₁ ∧
        ChainClosedP μ₁ ∧
        ActiveStateP μ₁ ∧
        μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) hm) ∧
        (∀ cl : DRClauseId (qToDR φ), (clToFin (qToDR φ) cl).val < n → μ₁.val (mkBase (.gA cl)) = mkBase (.gA cl)) ∧
        (∀ cl : DRClauseId (qToDR φ), n ≤ (clToFin (qToDR φ) cl).val → μ₁.val (mkBase (.mA cl)) = mkBase (.mA cl)) ∧
        (∀ c : Fin (qToDR φ).clauses.length, μ₁.val (mkBase (.mB c)) = mkBase (.mB c)) ∧
        (∀ cl : DRClauseId (qToDR φ), μ₁.val (mkBase (.e cl)) = mkBase (.e cl)) ∧
        (∀ y : DROcc (qToDR φ),
          (μ₁.val (mkBase (.a0 y)) = mkBase (.a0 y) ∨ μ₁.val (mkBase (.a0 y)) = mkBase (.b0 y)) ∧
          (μ₁.val (mkBase (.q1 y)) = mkBase (.q1 y) ∨ μ₁.val (mkBase (.q1 y)) = mkBase (.p1 y)) ∧
          (μ₁.val (mkBase (.q2 y)) = mkBase (.q2 y) ∨ μ₁.val (mkBase (.q2 y)) = mkBase (.p2 y))) ∧
        (∀ w : NonPad3k (qToDR φ),
          (∀ cl : DRClauseId (qToDR φ), w ≠ .s0 cl ∧ w ≠ .s1 cl ∧ w ≠ .mA cl ∧ w ≠ .gA cl) →
          μ₁.val (mkBase w) = μ₀.val (mkBase w) ∨ μ₁.val (mkBase w) = mkBase w) ∧
        (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) by
    obtain ⟨μ₁, hr, hpad, hch, hp, hinv, hgA, _, hmB, _, _, hkeep, hpin⟩ := h (numCl (qToDR φ)) (le_refl _)
    exact ⟨μ₁, hr, hpad, hch, hp, hinv, fun cl => hgA cl (clToFin (qToDR φ) cl).isLt, hmB, hkeep, hpin⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hch₀, hp₀, hinv₀,
      fun _ hlt => by omega, fun cl _ => hmA₀ cl, hmB₀, he₀, hports₀, fun _ _ => Or.inl rfl, fun _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨μa, hra, hpada, hcha, hpa, hinva, hgAa, hmAa, hmBa, hea, hportsa, hkeepa, hpina⟩ := ih (by omega)
    have hacca := kReachable_isAcceptable_p hacc₀ hra
    let cl0 : DRClauseId (qToDR φ) := finToCl (qToDR φ) ⟨n, hn⟩
    have hcl0_idx : (clToFin (qToDR φ) cl0).val = n := by dsimp [cl0]; rw [clToFin_finToCl_p]
    have hmA0 : μa.val (mkBase (.mA cl0)) = mkBase (.mA cl0) := hmAa cl0 (by omega)
    have hstep : ∃ μb : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa μb ∧
        PadsLockedP hk1 μb ∧
        μb.val (mkBase (.gA cl0)) = mkBase (.gA cl0) ∧
        (∀ w : NonPad3k (qToDR φ), w ≠ .s0 cl0 → w ≠ .s1 cl0 → w ≠ .mA cl0 → w ≠ .gA cl0 →
          μb.val (mkBase w) = μa.val (mkBase w) ∨ μb.val (mkBase w) = mkBase w) ∧
        (∀ w : NonPad3k (qToDR φ), w ≠ .s0 cl0 → w ≠ .s1 cl0 → w ≠ .mA cl0 → w ≠ .gA cl0 →
          μa.val (mkBase w) ≠ mkBase (.gA cl0) → μb.val (mkBase w) = μa.val (mkBase w)) ∧
        (∀ z : PinV φ, μb.val (Sum.inl (Sum.inr z)) = μa.val (Sum.inl (Sum.inr z))) := by
      by_cases hgs : μa.val (mkBase (.gA cl0)) = mkBase (.gA cl0)
      · exact ⟨μa, Relation.ReflTransGen.refl, hpada, hgs, fun _ _ _ _ _ => Or.inl rfl,
          fun _ _ _ _ _ _ => rfl, fun _ => rfl⟩
      · obtain ⟨v0, hv0⟩ := partner_nonpad hk1 hpada (Sum.inl (.gA cl0))
        have hadj_gv0 : (deg3kPi2Graph φ hk1).Adj (mkBase (.gA cl0)) (Sum.inl v0) := by
          rcases hacca (mkBase (.gA cl0)) with hs | hadj
          · exact absurd hs hgs
          · rwa [hv0] at hadj
        obtain ⟨v, rfl, hv_mem⟩ := base_mem_of_adj_p hk1 rfl hadj_gv0
        have hv : μa.val (mkBase (.gA cl0)) = mkBase v := hv0
        have hrs0_mA : (deg3kPi2Profile φ hk1).rank (mkBase (.s0 cl0)) (mkBase (.mA cl0)) = 2 := by
          cases cl0 with
          | inr y => exact rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
          | inl c =>
            by_cases hc : c.val < 2 * φ.numX
            · rw [rank_of_split φ hk1 (u := mkBase (.s0 (Sum.inl c))) (v := mkBase (.mA (Sum.inl c)))
                (pre := [mkPin ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then .t else .f)])
                (post := privP (some (Sum.inl (.s0 (Sum.inl c)))) (q1Idx k) ++ [mkBase (.gA (Sum.inl c))] ++
                         privP (some (Sum.inl (.s0 (Sum.inl c)))) (q2Idx k))
                (by simp [deg3kPi2Pref, mkBase, hc, List.append_assoc])]; rfl
            · exact rk_base_eq_2 φ hk1 (by simp [deg3kPi2Pref, hc])
                (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
        have hrs0_gA : (deg3kPi2Profile φ hk1).rank (mkBase (.s0 cl0)) (mkBase (.gA cl0)) = k + 2 := by
          cases cl0 with
          | inr y =>
            rw [rank_base_split φ hk1 rfl
              (pre := [mkN3 (port3k0 (qToDR φ) (Sum.inr y)), mkN3 (.mA (Sum.inr y))] ++ priv3 (some (.s0 (Sum.inr y))) (q1Idx k))
              (post := priv3 (some (.s0 (Sum.inr y))) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
            simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
          | inl c =>
            by_cases hc : c.val < 2 * φ.numX
            · rw [rank_of_split φ hk1 (u := mkBase (.s0 (Sum.inl c))) (v := mkBase (.gA (Sum.inl c)))
                (pre := [mkPin ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then .t else .f),
                         mkBase (.mA (Sum.inl c))] ++ privP (some (Sum.inl (.s0 (Sum.inl c)))) (q1Idx k))
                (post := privP (some (Sum.inl (.s0 (Sum.inl c)))) (q2Idx k))
                (by simp [deg3kPi2Pref, mkBase, hc, List.append_assoc])]
              simp only [List.length_append, List.length_cons, List.length_nil, privP, List.length_map, hq1]; omega
            · rw [rank_base_split φ hk1 (by simp [deg3kPi2Pref, hc])
                (pre := [mkN3 (port3k0 (qToDR φ) (Sum.inl c)), mkN3 (.mA (Sum.inl c))] ++ priv3 (some (.s0 (Sum.inl c))) (q1Idx k))
                (post := priv3 (some (.s0 (Sum.inl c))) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
              simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
        have hrs1_mA : (deg3kPi2Profile φ hk1).rank (mkBase (.s1 cl0)) (mkBase (.mA cl0)) = 2 :=
          rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
        have hrs1_gA : (deg3kPi2Profile φ hk1).rank (mkBase (.s1 cl0)) (mkBase (.gA cl0)) = k + 2 := by
          rw [rank_base_split φ hk1 rfl
            (pre := [mkN3 (port3k1 (qToDR φ) cl0), mkN3 (.mA cl0)] ++ priv3 (some (.s1 cl0)) (q1Idx k))
            (post := priv3 (some (.s1 cl0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
        have hrs1_s : (deg3kPi2Profile φ hk1).rank (mkBase (.s1 cl0)) (mkBase (.s1 cl0)) = 2 * k + 2 := by
          rw [rank_base_self φ hk1 rfl]
          simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
        have hrmA_s0 : (deg3kPi2Profile φ hk1).rank (mkBase (.mA cl0)) (mkBase (.s0 cl0)) = k + 1 := by
          rw [rank_base_split φ hk1 rfl
            (pre := [mkN3 (clnOf (.mA cl0))] ++ priv3 (some (.mA cl0)) (q1Idx k))
            (post := mkN3 (.s1 cl0) :: priv3 (some (.mA cl0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
        have hrmA_s1 : (deg3kPi2Profile φ hk1).rank (mkBase (.mA cl0)) (mkBase (.s1 cl0)) = k + 2 := by
          rw [rank_base_split φ hk1 rfl
            (pre := [mkN3 (clnOf (.mA cl0))] ++ priv3 (some (.mA cl0)) (q1Idx k) ++ [mkN3 (.s0 cl0)])
            (post := priv3 (some (.mA cl0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
        have hrmA_s : (deg3kPi2Profile φ hk1).rank (mkBase (.mA cl0)) (mkBase (.mA cl0)) = 2 * k + 2 := by
          rw [rank_base_self φ hk1 rfl]
          simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hv_mem
        rcases hv_mem with (hv1 | hv2) | hv3
        · -- `v = s0 cl0`: fire `(s0 cl0, mA cl0)`
          have hv_eq : v = .s0 cl0 := Sum.inl.inj hv1
          have hs0_gA : μa.val (mkBase (.s0 cl0)) = mkBase (.gA cl0) := by
            have := congrArg μa.val hv; rw [μa.property, hv_eq] at this; exact this.symm
          have hadj_s0mA : (deg3kPi2Graph φ hk1).Adj (mkBase (.s0 cl0)) (mkBase (.mA cl0)) := by
            change mkBase (.mA cl0) ∈ deg3kPi2Pref φ k hk1 (mkBase (.s0 cl0))
            cases cl0 with
            | inr y => simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]
            | inl c => by_cases hc : c.val < 2 * φ.numX <;> simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3, hc]
          have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa
              (mkBase (.s0 cl0)) (mkBase (.mA cl0)) :=
            ⟨hadj_s0mA, (by rw [hs0_gA]; intro h; cases h), (by rw [hs0_gA, hrs0_mA, hrs0_gA]; omega),
             (by rw [hmA0, hrmA_s0, hrmA_s]; omega)⟩
          let μb := blockingMove μa ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
          refine ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
            padsLockedP_of_bm_nonpad hk1 hpada _ _ hbp, ?_, ?_, ?_, ?_⟩
          · rw [← hs0_gA]; exact bm_val_old_left _ _ (by rw [hs0_gA]; intro h; cases h)
          · intro w h1 _ h3 h4
            left; exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
              (by rw [hs0_gA]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hmA0]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
          · intro w h1 _ h3 h4 _
            exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
              (by rw [hs0_gA]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hmA0]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
          · intro z
            exact bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
              (by rw [hs0_gA]; intro h; cases h) (by rw [hmA0]; intro h; cases h)
        · -- `v = s1 cl0`: fire `(s1 cl0, mA cl0)`
          have hv_eq : v = .s1 cl0 := Sum.inl.inj hv2
          have hs1_gA : μa.val (mkBase (.s1 cl0)) = mkBase (.gA cl0) := by
            have := congrArg μa.val hv; rw [μa.property, hv_eq] at this; exact this.symm
          have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa
              (mkBase (.s1 cl0)) (mkBase (.mA cl0)) :=
            ⟨(by change mkBase (.mA cl0) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
             (by rw [hs1_gA]; intro h; cases h), (by rw [hs1_gA, hrs1_mA, hrs1_gA]; omega),
             (by rw [hmA0, hrmA_s1, hrmA_s]; omega)⟩
          let μb := blockingMove μa ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
          refine ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
            padsLockedP_of_bm_nonpad hk1 hpada _ _ hbp, ?_, ?_, ?_, ?_⟩
          · rw [← hs1_gA]; exact bm_val_old_left _ _ (by rw [hs1_gA]; intro h; cases h)
          · intro w _ h2 h3 h4
            left; exact bm_val_other _ _ (fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
              (by rw [hs1_gA]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hmA0]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
          · intro w _ h2 h3 h4 _
            exact bm_val_other _ _ (fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
              (by rw [hs1_gA]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hmA0]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
          · intro z
            exact bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
              (by rw [hs1_gA]; intro h; cases h) (by rw [hmA0]; intro h; cases h)
        · -- `v = out`: impossible for `Sum.inr y`; for `Sum.inl c`, `v = sA c`; use `s1 cl0` (uniformly single).
          cases hcl : cl0 with
          | inr y =>
            exfalso
            rw [hcl] at hv3 hv
            have hv_eq : v = .e (Sum.inr y) := Sum.inl.inj hv3
            have hback := congrArg μa.val hv
            rw [μa.property, hv_eq, hea (Sum.inr y)] at hback; cases hback
          | inl c =>
            rw [hcl] at hv3 hv
            have hv_eq : v = .sA c := Sum.inl.inj hv3
            have hgA_sA : μa.val (mkBase (.gA cl0)) = mkBase (.sA c) := by rw [hcl, hv, hv_eq]
            have hs1_single : μa.val (mkBase (.s1 cl0)) = mkBase (.s1 cl0) := by
              by_contra hne
              obtain ⟨z0, hz0⟩ := partner_nonpad hk1 hpada (Sum.inl (.s1 cl0))
              have hadj_sz0 : (deg3kPi2Graph φ hk1).Adj (mkBase (.s1 cl0)) (Sum.inl z0) := by
                rcases hacca (mkBase (.s1 cl0)) with hs | hadj
                · exact absurd hs hne
                · rwa [hz0] at hadj
              obtain ⟨z, rfl, hz_mem⟩ := base_mem_of_adj_p hk1 rfl hadj_sz0
              simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hz_mem
              have hback : μa.val (mkBase z) = mkBase (.s1 cl0) := by
                have := congrArg μa.val hz0; rw [μa.property] at this; exact this.symm
              rcases hz_mem with (hz1 | hz2) | hz3
              · have hz_eq : z = port3k1 (qToDR φ) cl0 := Sum.inl.inj hz1
                rw [hz_eq, hcl] at hback; dsimp [port3k1] at hback
                rcases (hportsa (c, 1)).2.1 with h | h <;> (rw [h] at hback; cases hback)
              · have hz_eq : z = .mA cl0 := Sum.inl.inj hz2
                rw [hz_eq, hmA0] at hback; cases hback
              · have hz_eq : z = .gA cl0 := Sum.inl.inj hz3
                rw [hz_eq, hgA_sA] at hback; cases hback
            have hrgA_s1 : (deg3kPi2Profile φ hk1).rank (mkBase (.gA cl0)) (mkBase (.s1 cl0)) = 2 :=
              rk_base_eq_2 φ hk1 rfl (by rw [hcl]; simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
            have hrgA_sA : (deg3kPi2Profile φ hk1).rank (mkBase (.gA cl0)) (mkBase (.sA c)) = k + 2 := by
              rw [rank_base_split φ hk1 rfl
                (pre := [mkN3 (.s0 cl0), mkN3 (.s1 cl0)] ++ priv3 (some (.gA cl0)) (q1Idx k))
                (post := priv3 (some (.gA cl0)) (q2Idx k)) (by rw [hcl]; simp [deg3kPref, List.append_assoc])]
              simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
            -- Move A: `(s1 cl0, gA cl0)`
            have hbpA : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa
                (mkBase (.s1 cl0)) (mkBase (.gA cl0)) :=
              ⟨(by change mkBase (.gA cl0) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
               (by rw [hs1_single]; intro h; cases h), (by rw [hs1_single, hrs1_gA, hrs1_s]; omega),
               (by rw [hgA_sA, hrgA_s1, hrgA_sA]; omega)⟩
            let μA := blockingMove μa ((deg3kPi2Graph φ hk1).ne_of_adj hbpA.1) hbpA.2.1
            have haccA := blockingMove_isAcceptable hacca hbpA.1 hbpA.2.1
            have hpadA := padsLockedP_of_bm_nonpad hk1 hpada _ _ hbpA
            have mA_s1 : μA.val (mkBase (.s1 cl0)) = mkBase (.gA cl0) := bm_val_left _ _
            have mA_mA : μA.val (mkBase (.mA cl0)) = mkBase (.mA cl0) := by
              rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                (by rw [hs1_single]; intro h; cases h) (by rw [hgA_sA]; intro h; cases h)]; exact hmA0
            -- Move B: `(s1 cl0, mA cl0)`
            have hbpB : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μA
                (mkBase (.s1 cl0)) (mkBase (.mA cl0)) :=
              ⟨(by change mkBase (.mA cl0) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
               (by rw [mA_s1]; intro h; cases h), (by rw [mA_s1, hrs1_mA, hrs1_gA]; omega),
               (by rw [mA_mA, hrmA_s1, hrmA_s]; omega)⟩
            let μb := blockingMove μA ((deg3kPi2Graph φ hk1).ne_of_adj hbpB.1) hbpB.2.1
            refine ⟨μb, (Relation.ReflTransGen.single ⟨hacca, _, _, hbpA, rfl⟩).tail ⟨haccA, _, _, hbpB, rfl⟩,
              padsLockedP_of_bm_nonpad hk1 hpadA _ _ hbpB, ?_, ?_, ?_, ?_⟩
            · rw [← hcl, ← mA_s1]; exact bm_val_old_left _ _ (by rw [mA_s1]; intro h; cases h)
            · intro w _ h2 h3 h4
              rw [← hcl] at h2 h3 h4
              by_cases hw_sA : w = .sA c
              · right; subst hw_sA
                rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                  (by rw [mA_s1]; intro h; cases h) (by rw [mA_mA]; intro h; cases h)]
                rw [← hgA_sA]; exact bm_val_old_right _ _ (by rw [hgA_sA]; intro h; cases h)
              · left
                rw [bm_val_other _ _ (fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
                    (by rw [mA_s1]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h))) (by rw [mA_mA]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h))),
                  bm_val_other _ _ (fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h4 (Sum.inl.inj (Sum.inl.inj h)))
                    (by rw [hs1_single]; exact fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hgA_sA]; exact fun h => hw_sA (Sum.inl.inj (Sum.inl.inj h)))]
            · intro w _ h2 h3 h4 hng
              rw [← hcl] at h2 h3 h4 hng
              have hw_nsA : w ≠ .sA c := fun h => hng (by
                subst h; have := congrArg μa.val hgA_sA; rw [μa.property] at this; exact this.symm)
              rw [bm_val_other _ _ (fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
                  (by rw [mA_s1]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h))) (by rw [mA_mA]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h))),
                bm_val_other _ _ (fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h4 (Sum.inl.inj (Sum.inl.inj h)))
                  (by rw [hs1_single]; exact fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hgA_sA]; exact fun h => hw_nsA (Sum.inl.inj (Sum.inl.inj h)))]
            · intro z
              rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                  (by rw [mA_s1]; intro h; cases h) (by rw [mA_mA]; intro h; cases h),
                bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                  (by rw [hs1_single]; intro h; cases h) (by rw [hgA_sA]; intro h; cases h)]
    obtain ⟨μb, hrb, hpadb, hgA0, hkb_or, hkb_eq, hpinb⟩ := hstep
    refine ⟨μb, hra.trans hrb, hpadb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z => (hpinb z).trans (hpina z)⟩
    · intro i
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hcha i]; intro h; cases h)]; exact hcha i
    · rcases hpa with ⟨p1, p2, p3, p4⟩
      exact ⟨(hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rw [p1]; intro h; cases h)).trans p1,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rw [p2]; intro h; cases h)).trans p2,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rw [p3]; intro h; cases h)).trans p3,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rw [p4]; intro h; cases h)).trans p4⟩
    · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hinva]; simp [toutLast3k, mkBase])]; exact hinva
    · intro cl hcl
      by_cases heq : cl = cl0
      · rw [heq]; exact hgA0
      · have hlt : (clToFin (qToDR φ) cl).val < n := by
          have : (clToFin (qToDR φ) cl).val ≠ n := fun h => heq (by
            have hf : clToFin (qToDR φ) cl = ⟨n, hn⟩ := Fin.ext h
            have := congrArg (finToCl (qToDR φ)) hf; rwa [finToCl_clToFin_p] at this)
          omega
        have hg := hgAa cl hlt
        rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (fun h => heq (NonPad3k.gA.inj h)) (by rw [hg]; exact fun h => heq (NonPad3k.gA.inj (Sum.inl.inj (Sum.inl.inj h))))]; exact hg
    · intro cl hcl
      have hne : cl ≠ cl0 := fun h => by subst h; omega
      have hmA := hmAa cl (by omega)
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (fun h => hne (NonPad3k.mA.inj h))
        (by intro h; cases h) (by rw [hmA]; intro h; cases h)]; exact hmA
    · intro c
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hmBa c]; intro h; cases h)]; exact hmBa c
    · intro cl
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hea cl]; intro h; cases h)]; exact hea cl
    · intro y
      have hp := hportsa y
      refine ⟨?_, ?_, ?_⟩
      · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rcases hp.1 with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj (Sum.inl.inj heq)))]; exact hp.1
      · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rcases hp.2.1 with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj (Sum.inl.inj heq)))]; exact hp.2.1
      · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rcases hp.2.2 with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj (Sum.inl.inj heq)))]; exact hp.2.2
    · intro w hw
      have hw0 := hw cl0
      rcases hkb_or w hw0.1 hw0.2.1 hw0.2.2.1 hw0.2.2.2 with h1 | h1
      · rw [h1]; exact hkeepa w hw
      · exact Or.inr h1
private theorem push_phase3_gB_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀)
    (hinv₀ : μ₀.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)))
    (hmB₀ : ∀ c : Fin (qToDR φ).clauses.length, μ₀.val (mkBase (.mB c)) = mkBase (.mB c))
    (he₀ : ∀ cl : DRClauseId (qToDR φ), μ₀.val (mkBase (.e cl)) = mkBase (.e cl)) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosedP μ₁ ∧
      ActiveStateP μ₁ ∧
      μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) ∧
      (∀ c : Fin (qToDR φ).clauses.length, μ₁.val (mkBase (.gB c)) = mkBase (.gB c)) ∧
      (∀ w : NonPad3k (qToDR φ),
        (∀ c : Fin (qToDR φ).clauses.length, w ≠ .sA c ∧ w ≠ .s2 c ∧ w ≠ .mB c ∧ w ≠ .gB c) →
        μ₁.val (mkBase w) = μ₀.val (mkBase w) ∨ μ₁.val (mkBase w) = mkBase w) ∧
      (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  have hq1 := length_q1Idx hk; have hq2 := length_q2Idx hk
  suffices h : ∀ n (hn : n ≤ (qToDR φ).clauses.length),
      ∃ μ₁ : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μ₁ ∧
        PadsLockedP hk1 μ₁ ∧
        ChainClosedP μ₁ ∧
        ActiveStateP μ₁ ∧
        μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) hm) ∧
        (∀ c : Fin (qToDR φ).clauses.length, c.val < n → μ₁.val (mkBase (.gB c)) = mkBase (.gB c)) ∧
        (∀ c : Fin (qToDR φ).clauses.length, n ≤ c.val → μ₁.val (mkBase (.mB c)) = mkBase (.mB c)) ∧
        (∀ cl : DRClauseId (qToDR φ), μ₁.val (mkBase (.e cl)) = mkBase (.e cl)) ∧
        (∀ w : NonPad3k (qToDR φ),
          (∀ c : Fin (qToDR φ).clauses.length, w ≠ .sA c ∧ w ≠ .s2 c ∧ w ≠ .mB c ∧ w ≠ .gB c) →
          μ₁.val (mkBase w) = μ₀.val (mkBase w) ∨ μ₁.val (mkBase w) = mkBase w) ∧
        (∀ z : PinV φ, μ₁.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z))) by
    obtain ⟨μ₁, hr, hpad, hch, hp, hinv, hgB, _, _, hkeep, hpin⟩ := h (qToDR φ).clauses.length (le_refl _)
    exact ⟨μ₁, hr, hpad, hch, hp, hinv, fun c => hgB c c.isLt, hkeep, hpin⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hch₀, hp₀, hinv₀,
      fun _ hlt => by omega, fun c _ => hmB₀ c, he₀, fun _ _ => Or.inl rfl, fun _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨μa, hra, hpada, hcha, hpa, hinva, hgBa, hmBa, hea, hkeepa, hpina⟩ := ih (by omega)
    have hacca := kReachable_isAcceptable_p hacc₀ hra
    let c0 : Fin (qToDR φ).clauses.length := ⟨n, hn⟩
    have hmB0 : μa.val (mkBase (.mB c0)) = mkBase (.mB c0) := hmBa c0 (by dsimp [c0]; omega)
    have hstep : ∃ μb : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa μb ∧
        PadsLockedP hk1 μb ∧
        μb.val (mkBase (.gB c0)) = mkBase (.gB c0) ∧
        (∀ w : NonPad3k (qToDR φ), w ≠ .sA c0 → w ≠ .s2 c0 → w ≠ .mB c0 → w ≠ .gB c0 →
          μb.val (mkBase w) = μa.val (mkBase w)) ∧
        (∀ z : PinV φ, μb.val (Sum.inl (Sum.inr z)) = μa.val (Sum.inl (Sum.inr z))) := by
      by_cases hgs : μa.val (mkBase (.gB c0)) = mkBase (.gB c0)
      · exact ⟨μa, Relation.ReflTransGen.refl, hpada, hgs, fun _ _ _ _ _ => rfl, fun _ => rfl⟩
      · obtain ⟨v0, hv0⟩ := partner_nonpad hk1 hpada (Sum.inl (.gB c0))
        have hadj_gv0 : (deg3kPi2Graph φ hk1).Adj (mkBase (.gB c0)) (Sum.inl v0) := by
          rcases hacca (mkBase (.gB c0)) with hs | hadj
          · exact absurd hs hgs
          · rwa [hv0] at hadj
        obtain ⟨v, rfl, hv_mem⟩ := base_mem_of_adj_p hk1 rfl hadj_gv0
        have hv : μa.val (mkBase (.gB c0)) = mkBase v := hv0
        have hrsA_mB : (deg3kPi2Profile φ hk1).rank (mkBase (.sA c0)) (mkBase (.mB c0)) = 2 :=
          rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
        have hrsA_gB : (deg3kPi2Profile φ hk1).rank (mkBase (.sA c0)) (mkBase (.gB c0)) = k + 2 := by
          rw [rank_base_split φ hk1 rfl
            (pre := [mkN3 (.gA (Sum.inl c0)), mkN3 (.mB c0)] ++ priv3 (some (.sA c0)) (q1Idx k))
            (post := priv3 (some (.sA c0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
        have hrs2_mB : (deg3kPi2Profile φ hk1).rank (mkBase (.s2 c0)) (mkBase (.mB c0)) = 2 :=
          rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
        have hrs2_gB : (deg3kPi2Profile φ hk1).rank (mkBase (.s2 c0)) (mkBase (.gB c0)) = k + 2 := by
          rw [rank_base_split φ hk1 rfl
            (pre := [mkN3 (port3k2 (qToDR φ) c0), mkN3 (.mB c0)] ++ priv3 (some (.s2 c0)) (q1Idx k))
            (post := priv3 (some (.s2 c0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
        have hrmB_sA : (deg3kPi2Profile φ hk1).rank (mkBase (.mB c0)) (mkBase (.sA c0)) = k + 1 := by
          rw [rank_base_split φ hk1 rfl
            (pre := [mkN3 (clnOf (.mB c0))] ++ priv3 (some (.mB c0)) (q1Idx k))
            (post := mkN3 (.s2 c0) :: priv3 (some (.mB c0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
        have hrmB_s2 : (deg3kPi2Profile φ hk1).rank (mkBase (.mB c0)) (mkBase (.s2 c0)) = k + 2 := by
          rw [rank_base_split φ hk1 rfl
            (pre := [mkN3 (clnOf (.mB c0))] ++ priv3 (some (.mB c0)) (q1Idx k) ++ [mkN3 (.sA c0)])
            (post := priv3 (some (.mB c0)) (q2Idx k)) (by simp [deg3kPref, List.append_assoc])]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, hq1]; omega
        have hrmB_s : (deg3kPi2Profile φ hk1).rank (mkBase (.mB c0)) (mkBase (.mB c0)) = 2 * k + 2 := by
          rw [rank_base_self φ hk1 rfl]
          simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3, hq1, hq2]; omega
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hv_mem
        rcases hv_mem with (hv1 | hv2) | hv3
        · have hv_eq : v = .sA c0 := Sum.inl.inj hv1
          have hsA_gB : μa.val (mkBase (.sA c0)) = mkBase (.gB c0) := by
            have := congrArg μa.val hv; rw [μa.property, hv_eq] at this; exact this.symm
          have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa
              (mkBase (.sA c0)) (mkBase (.mB c0)) :=
            ⟨(by change mkBase (.mB c0) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
             (by rw [hsA_gB]; intro h; cases h), (by rw [hsA_gB, hrsA_mB, hrsA_gB]; omega),
             (by rw [hmB0, hrmB_sA, hrmB_s]; omega)⟩
          let μb := blockingMove μa ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
          refine ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
            padsLockedP_of_bm_nonpad hk1 hpada _ _ hbp, ?_, ?_, ?_⟩
          · rw [← hsA_gB]; exact bm_val_old_left _ _ (by rw [hsA_gB]; intro h; cases h)
          · intro w h1 _ h3 h4
            exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
              (by rw [hsA_gB]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hmB0]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
          · intro z
            exact bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
              (by rw [hsA_gB]; intro h; cases h) (by rw [hmB0]; intro h; cases h)
        · have hv_eq : v = .s2 c0 := Sum.inl.inj hv2
          have hs2_gB : μa.val (mkBase (.s2 c0)) = mkBase (.gB c0) := by
            have := congrArg μa.val hv; rw [μa.property, hv_eq] at this; exact this.symm
          have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa
              (mkBase (.s2 c0)) (mkBase (.mB c0)) :=
            ⟨(by change mkBase (.mB c0) ∈ deg3kPi2Pref φ k hk1 _; simp [deg3kPi2Pref, deg3kPref, mkBase, embedBase, mkN3]),
             (by rw [hs2_gB]; intro h; cases h), (by rw [hs2_gB, hrs2_mB, hrs2_gB]; omega),
             (by rw [hmB0, hrmB_s2, hrmB_s]; omega)⟩
          let μb := blockingMove μa ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
          refine ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
            padsLockedP_of_bm_nonpad hk1 hpada _ _ hbp, ?_, ?_, ?_⟩
          · rw [← hs2_gB]; exact bm_val_old_left _ _ (by rw [hs2_gB]; intro h; cases h)
          · intro w _ h2 h3 h4
            exact bm_val_other _ _ (fun h => h2 (Sum.inl.inj (Sum.inl.inj h))) (fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
              (by rw [hs2_gB]; exact fun h => h4 (Sum.inl.inj (Sum.inl.inj h))) (by rw [hmB0]; exact fun h => h3 (Sum.inl.inj (Sum.inl.inj h)))
          · intro z
            exact bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
              (by rw [hs2_gB]; intro h; cases h) (by rw [hmB0]; intro h; cases h)
        · exfalso
          have hv_eq : v = .e (Sum.inl c0) := Sum.inl.inj hv3
          have hback := congrArg μa.val hv
          rw [μa.property, hv_eq, hea (Sum.inl c0)] at hback; cases hback
    obtain ⟨μb, hrb, hpadb, hgB0, hkb_eq, hpinb⟩ := hstep
    refine ⟨μb, hra.trans hrb, hpadb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z => (hpinb z).trans (hpina z)⟩
    · intro i
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hcha i
    · rcases hpa with ⟨p1, p2, p3, p4⟩
      exact ⟨(hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans p1,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans p2,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans p3,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans p4⟩
    · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hinva
    · intro c hc
      by_cases heq : c = c0
      · rw [heq]; exact hgB0
      · have hlt : c.val < n := by have : c.val ≠ n := fun h => heq (Fin.ext h); omega
        rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (fun h => heq (NonPad3k.gB.inj h))]
        exact hgBa c hlt
    · intro c hc
      have hne : c ≠ c0 := fun h => by subst h; dsimp [c0] at hc; omega
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (fun h => hne (NonPad3k.mB.inj h)) (by intro h; cases h)]
      exact hmBa c (by omega)
    · intro cl
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hea cl
    · intro w hw
      have hw0 := hw c0
      rw [hkb_eq w hw0.1 hw0.2.1 hw0.2.2.1 hw0.2.2.2]; exact hkeepa w hw

private theorem isSBVert3kP_b1 (φ : QFormula) (y : DROcc (qToDR φ)) : isSBVert3kP (.b1 y) :=
  ⟨targetToFin (qToDR φ) (.b1 y),
   by have := (occToFin (qToDR φ) y).isLt; have := qToDR_clauses_pos φ; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3kP_b2 (φ : QFormula) (y : DROcc (qToDR φ)) : isSBVert3kP (.b2 y) :=
  ⟨targetToFin (qToDR φ) (.b2 y),
   by have := (occToFin (qToDR φ) y).isLt; have := qToDR_clauses_pos φ; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3kP_e (φ : QFormula) (cl : DRClauseId (qToDR φ)) : isSBVert3kP (.e cl) :=
  ⟨targetToFin (qToDR φ) (.e cl),
   by have h1 := (clToFin (qToDR φ) cl).isLt; dsimp [numCl] at h1; have := qToDR_clauses_pos φ; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3kP_tout (φ : QFormula) (t : Fin (numGates (qToDR φ))) (ht : t.val + 1 < numGates (qToDR φ)) :
    isSBVert3kP (.tout t) :=
  ⟨targetToFin (qToDR φ) (.tout t),
   by have := qToDR_clauses_pos φ; simp [targetToFin, numTargets, numGates, numCl] at ht ⊢; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private def pinFreeCl (φ : QFormula) (x : Fin φ.numX → Bool) (v : Fin φ.numX) : Fin (qToDR φ).clauses.length :=
  if x v then pinNegCl φ v else pinPosCl φ v

private theorem single_base_of_no_partner {φ : QFormula} {k : ℕ} (hk1 : 1 ≤ k)
    {μ : Matching (Deg3kPi2V φ k)}
    (hacc : IsAcceptable (deg3kPi2Graph φ hk1) μ)
    (hpad : PadsLockedP hk1 μ) (u : NonPad3k (qToDR φ))
    (hunch : deg3kPi2Pref φ k hk1 (mkBase u) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 u)).map embedBase)
    (h : ∀ v : NonPad3k (qToDR φ),
      mkN3 v ∈ deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 u) → μ.val (mkBase v) ≠ mkBase u) :
    μ.val (mkBase u) = mkBase u := by
  by_contra hne
  obtain ⟨v0, hv0⟩ := partner_nonpad hk1 hpad (Sum.inl u)
  have hadj : (deg3kPi2Graph φ hk1).Adj (mkBase u) (Sum.inl v0) := by
    rcases hacc (mkBase u) with hs | ha
    · exact absurd hs hne
    · rwa [hv0] at ha
  obtain ⟨v, rfl, hmem⟩ := base_mem_of_adj_p hk1 hunch hadj
  have hback : μ.val (mkBase v) = mkBase u := by
    have := congrArg μ.val hv0; rw [μ.property] at this; exact this.symm
  exact h v hmem hback

/-- Stage 3: empties `B \ {toutLast}` except possibly pre-matched `(pinFreeNode (x v), s0 (inl (pinFreeCl φ x v)))` edges,
while preserving `PadsLockedP`, `PinLocked x`, `ChainClosedP`, `ActiveStateP`, and `(inv, toutLast)`. -/
private theorem stage3_empty_B_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kPi2V φ k)}
    {x : Fin φ.numX → Bool}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hpin₀ : PinLocked x μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀)
    (hinv₀ : μ₀.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ))) :
    ∃ μ₅ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₅ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₅ ∧
      PinLocked x μ₅ ∧
      ChainClosedP μ₅ ∧
      ActiveStateP μ₅ ∧
      μ₅.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) ∧
      (∀ u : NonPad3k (qToDR φ), isBVert3kP u = true → u ≠ toutLast3k (qToDR φ) (qToDR_clauses_pos φ) →
        μ₅.val (mkBase u) = mkBase u ∨
        (∃ v : Fin φ.numX, u = .s0 (Sum.inl (pinFreeCl φ x v)) ∧
          μ₅.val (mkBase u) = mkPin v (pinFreeNode (x v)))) ∧
      (∀ v : Fin φ.numX,
        μ₅.val (mkPin v (pinFreeNode (x v))) = mkPin v (pinFreeNode (x v)) ∨
        μ₅.val (mkPin v (pinFreeNode (x v))) = mkBase (.s0 (Sum.inl (pinFreeCl φ x v)))) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  -- Wave 1
  obtain ⟨μ1, hr1, hpad1, hch1, hp1, hinv1, hsb1, _, hpin1⟩ :=
    wave_clear_SB_p hk hacc₀ hpad₀ hch₀ hp₀ hinv₀
  have hacc1 := kReachable_isAcceptable_p hacc₀ hr1
  have htl1 : μ1.val (mkBase (toutLast3k (qToDR φ) hm)) = mkBase .inv := by
    have := congrArg μ1.val hinv1; rw [μ1.property] at this; exact this.symm
  have ha1_1 : ∀ y : DROcc (qToDR φ), μ1.val (mkBase (.a1 y)) = mkBase (.a1 y) := by
    intro y; apply single_base_of_no_partner hk1 hacc1 hpad1 (.a1 y) rfl
    intro v hmem
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3kP_b1 φ y)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3kP_p1 φ y)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3kP_b0 φ y)]; intro heq; cases heq
  have ha2_1 : ∀ y : DROcc (qToDR φ), μ1.val (mkBase (.a2 y)) = mkBase (.a2 y) := by
    intro y; apply single_base_of_no_partner hk1 hacc1 hpad1 (.a2 y) rfl
    intro v hmem
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3kP_b2 φ y)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3kP_p2 φ y)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3kP_b1 φ y)]; intro heq; cases heq
  have hc2_1 : ∀ y : DROcc (qToDR φ), μ1.val (mkBase (.c2 y)) = mkBase (.c2 y) := by
    intro y; apply single_base_of_no_partner hk1 hacc1 hpad1 (.c2 y) rfl
    intro v hmem
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rw [Sum.inl.inj hmem, hsb1 _ (isSBVert3kP_b2 φ y)]; intro heq; cases heq
  have htg_1 : ∀ t : Fin (numGates (qToDR φ)), μ1.val (mkBase (.tg t)) = mkBase (.tg t) := by
    intro t; apply single_base_of_no_partner hk1 hacc1 hpad1 (.tg t) rfl
    intro v hmem
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h]; unfold chainOut3k; split_ifs with ht0
      · rw [hsb1 _ (isSBVert3kP_e φ _)]; intro heq; cases heq
      · rw [hsb1 _ (isSBVert3kP_tout φ _ (by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega))]
        intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3kP_e φ _)]; intro heq; cases heq
    · rw [Sum.inl.inj h]
      by_cases hlast : t.val + 1 < numGates (qToDR φ)
      · rw [hsb1 _ (isSBVert3kP_tout φ t hlast)]; intro heq; cases heq
      · have ht_eq : NonPad3k.tout t = toutLast3k (qToDR φ) hm := by
          unfold toutLast3k; congr 1; apply Fin.ext; dsimp only; have := t.isLt; omega
        rw [ht_eq, htl1]; intro heq; cases heq
  -- Push Phase 1
  obtain ⟨μ2, hr2, hpad2, hch2, hp2, hinv2, hports2, hmA2, hmB2, hkeep2, hpin2⟩ :=
    push_phase1_ports_p hk hacc1 hpad1 hch1 hp1 hinv1 hsb1
  have hacc2 := kReachable_isAcceptable_p hacc1 hr2
  have hsingle2 : ∀ w : NonPad3k (qToDR φ),
      (∀ y : DROcc (qToDR φ), w ≠ .a0 y ∧ w ≠ .b0 y ∧ w ≠ .q1 y ∧ w ≠ .p1 y ∧ w ≠ .q2 y ∧ w ≠ .p2 y) →
      μ1.val (mkBase w) = mkBase w → μ2.val (mkBase w) = mkBase w := fun w hw hs => by
    rcases hkeep2 w hw with h | h <;> [exact h.trans hs; exact h]
  have he2 : ∀ cl : DRClauseId (qToDR φ), μ2.val (mkBase (.e cl)) = mkBase (.e cl) := fun cl =>
    hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (hsb1 _ (isSBVert3kP_e φ cl))
  -- Push Phase 2
  obtain ⟨μ3, hr3, hpad3, hch3, hp3, hinv3, hgA3, hmB3, hkeep3, hpin3⟩ :=
    push_phase2_gA_p hk hacc2 hpad2 hch2 hp2 hinv2 hports2 hmA2 hmB2 he2
  have hacc3 := kReachable_isAcceptable_p hacc2 hr3
  have hsingle3 : ∀ w : NonPad3k (qToDR φ),
      (∀ cl : DRClauseId (qToDR φ), w ≠ .s0 cl ∧ w ≠ .s1 cl ∧ w ≠ .mA cl ∧ w ≠ .gA cl) →
      μ2.val (mkBase w) = mkBase w → μ3.val (mkBase w) = mkBase w := fun w hw hs => by
    rcases hkeep3 w hw with h | h <;> [exact h.trans hs; exact h]
  have he3 : ∀ cl : DRClauseId (qToDR φ), μ3.val (mkBase (.e cl)) = mkBase (.e cl) := fun cl =>
    hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (he2 cl)
  -- Push Phase 3
  obtain ⟨μ4, hr4, hpad4, hch4, hp4, hinv4, hgB4, hkeep4, hpin4⟩ :=
    push_phase3_gB_p hk hacc3 hpad3 hch3 hp3 hinv3 hmB3 he3
  have hacc4 := kReachable_isAcceptable_p hacc3 hr4
  have hsingle4 : ∀ w : NonPad3k (qToDR φ),
      (∀ c : Fin (qToDR φ).clauses.length, w ≠ .sA c ∧ w ≠ .s2 c ∧ w ≠ .mB c ∧ w ≠ .gB c) →
      μ3.val (mkBase w) = mkBase w → μ4.val (mkBase w) = mkBase w := fun w hw hs => by
    rcases hkeep4 w hw with h | h <;> [exact h.trans hs; exact h]
  -- Wave 2
  obtain ⟨μ5, hr5, hpad5, hch5, hp5, hinv5, hsb5, hkeep5, hpin5⟩ :=
    wave_clear_SB_p hk hacc4 hpad4 hch4 hp4 hinv4
  have hacc5 := kReachable_isAcceptable_p hacc4 hr5
  have hpin_eq : ∀ z : PinV φ, μ5.val (Sum.inl (Sum.inr z)) = μ₀.val (Sum.inl (Sum.inr z)) := fun z =>
    (hpin5 z).trans ((hpin4 z).trans ((hpin3 z).trans ((hpin2 z).trans (hpin1 z))))
  have hpin_locked5 : PinLocked x μ5 := fun v => (hpin_eq (v, .p)).trans (hpin₀ v)
  have hsingle5 : ∀ w : NonPad3k (qToDR φ), μ4.val (mkBase w) = mkBase w → μ5.val (mkBase w) = mkBase w := fun w hs => by
    rcases hkeep5 w with h | h <;> [exact h.trans hs; exact h]
  have hgA5 : ∀ cl, μ5.val (mkBase (.gA cl)) = mkBase (.gA cl) := fun cl =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (hgA3 cl))
  have hgB5 : ∀ c, μ5.val (mkBase (.gB c)) = mkBase (.gB c) := fun c => hsingle5 _ (hgB4 c)
  have ha1_5 : ∀ y, μ5.val (mkBase (.a1 y)) = mkBase (.a1 y) := fun y =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
        (hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
          (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (ha1_1 y))))
  have ha2_5 : ∀ y, μ5.val (mkBase (.a2 y)) = mkBase (.a2 y) := fun y =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
        (hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
          (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (ha2_1 y))))
  have hc2_5 : ∀ y, μ5.val (mkBase (.c2 y)) = mkBase (.c2 y) := fun y =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
        (hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
          (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (hc2_1 y))))
  have htg_5 : ∀ t, μ5.val (mkBase (.tg t)) = mkBase (.tg t) := fun t =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
        (hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
          (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (htg_1 t))))
  have hport_pres : ∀ (p b : NonPad3k (qToDR φ)),
      (∀ cl, p ≠ .s0 cl ∧ p ≠ .s1 cl ∧ p ≠ .mA cl ∧ p ≠ .gA cl) →
      (∀ c, p ≠ .sA c ∧ p ≠ .s2 c ∧ p ≠ .mB c ∧ p ≠ .gB c) →
      (μ2.val (mkBase p) = mkBase p ∨ μ2.val (mkBase p) = mkBase b) →
      μ5.val (mkBase b) = mkBase b →
      p ≠ b →
      μ5.val (mkBase p) = mkBase p := by
    intro p b h3 h4 hp2 hb5 hne
    have hp5 : μ5.val (mkBase p) = mkBase p ∨ μ5.val (mkBase p) = mkBase b := by
      rcases hkeep5 p with h5 | h5
      · rcases hkeep4 p h4 with h4' | h4'
        · rcases hkeep3 p h3 with h3' | h3'
          · rw [h5, h4', h3']; exact hp2
          · exact Or.inl (by rw [h5, h4', h3'])
        · exact Or.inl (by rw [h5, h4'])
      · exact Or.inl h5
    rcases hp5 with h | h
    · exact h
    · exfalso; have hback := congrArg μ5.val h; rw [μ5.property, hb5] at hback
      exact hne (Sum.inl.inj (Sum.inl.inj hback))
  have ha0_5 : ∀ y, μ5.val (mkBase (.a0 y)) = mkBase (.a0 y) := fun y =>
    hport_pres (.a0 y) (.b0 y)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hports2 y).1 (hsb5 _ (isSBVert3kP_b0 φ y)) (fun h => nomatch h)
  have hq1_5 : ∀ y, μ5.val (mkBase (.q1 y)) = mkBase (.q1 y) := fun y =>
    hport_pres (.q1 y) (.p1 y)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hports2 y).2.1 (hsb5 _ (isSBVert3kP_p1 φ y)) (fun h => nomatch h)
  have hq2_5 : ∀ y, μ5.val (mkBase (.q2 y)) = mkBase (.q2 y) := fun y =>
    hport_pres (.q2 y) (.p2 y)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hports2 y).2.2 (hsb5 _ (isSBVert3kP_p2 φ y)) (fun h => nomatch h)
  have hnpP : ∀ (o : PadOwner3kPi2 φ) (l : List (LocalPad k)) (w : NonPad3kPi2 φ),
      (Sum.inl w : Deg3kPi2V φ k) ∉ privP o l := by
    intro o l w hm'; simp only [privP, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
  refine ⟨μ5, (((hr1.trans hr2).trans hr3).trans hr4).trans hr5, hpad5, hpin_locked5, hch5, hp5, hinv5, ?_, ?_⟩
  · intro u hu hne_tl
    cases u with
    | a0 y => exact Or.inl (ha0_5 y)
    | b0 y => exact Or.inl (hsb5 _ (isSBVert3kP_b0 φ y))
    | a1 y => exact Or.inl (ha1_5 y)
    | b1 y => exact Or.inl (hsb5 _ (isSBVert3kP_b1 φ y))
    | a2 y => exact Or.inl (ha2_5 y)
    | b2 y => exact Or.inl (hsb5 _ (isSBVert3kP_b2 φ y))
    | c2 y => exact Or.inl (hc2_5 y)
    | p1 y => exact Or.inl (hsb5 _ (isSBVert3kP_p1 φ y))
    | q1 y => exact Or.inl (hq1_5 y)
    | p2 y => exact Or.inl (hsb5 _ (isSBVert3kP_p2 φ y))
    | q2 y => exact Or.inl (hq2_5 y)
    | mA cl => exact Or.inl (hsb5 _ (isSBVert3kP_mA φ cl))
    | gA cl => exact Or.inl (hgA5 cl)
    | mB c => exact Or.inl (hsb5 _ (isSBVert3kP_mB φ c))
    | gB c => exact Or.inl (hgB5 c)
    | e cl => exact Or.inl (hsb5 _ (isSBVert3kP_e φ cl))
    | tg t => exact Or.inl (htg_5 t)
    | tout t =>
      by_cases hlt : t.val + 1 < numGates (qToDR φ)
      · exact Or.inl (hsb5 _ (isSBVert3kP_tout φ t hlt))
      · exfalso; apply hne_tl; unfold toutLast3k; congr 1; apply Fin.ext; dsimp only; have := t.isLt; omega
    | s0 cl =>
      cases cl with
      | inr y =>
        left; apply single_base_of_no_partner hk1 hacc5 hpad5 (.s0 (Sum.inr y)) rfl
        intro v hmem
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with (h | h) | h
        · rw [Sum.inl.inj h]; dsimp [port3k0]; split_ifs
          · rw [ha0_5 _]; intro heq; cases heq
          · rw [hq2_5 _]; intro heq; cases heq
        · rw [Sum.inl.inj h, hsb5 _ (isSBVert3kP_mA φ _)]; intro heq; cases heq
        · rw [Sum.inl.inj h, hgA5 _]; intro heq; cases heq
      | inl c =>
        by_cases hc : c.val < 2 * φ.numX
        · by_cases hs : μ5.val (mkBase (.s0 (Sum.inl c))) = mkBase (.s0 (Sum.inl c))
          · exact Or.inl hs
          · right
            obtain ⟨w0, hw0⟩ := partner_nonpad hk1 hpad5 (Sum.inl (.s0 (Sum.inl c)))
            have hadj : (deg3kPi2Graph φ hk1).Adj (mkBase (.s0 (Sum.inl c))) (Sum.inl w0) := by
              rcases hacc5 (mkBase (.s0 (Sum.inl c))) with h1 | h2
              · exact absurd h1 hs
              · rwa [hw0] at h2
            have hmem : Sum.inl w0 ∈ deg3kPi2Pref φ k hk1 (mkBase (.s0 (Sum.inl c))) := hadj
            simp only [deg3kPi2Pref, mkBase, hc, dite_true, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, hnpP] at hmem
            have hback : μ5.val (Sum.inl w0) = mkBase (.s0 (Sum.inl c)) := by
              have := congrArg μ5.val hw0; rw [μ5.property] at this; exact this.symm
            rcases hmem with (h1 | h2) | h3
            · let v : Fin φ.numX := ⟨c.val / 2, by omega⟩
              have hlock := congrArg μ5.val (hpin_locked5 v)
              rw [μ5.property] at hlock
              by_cases hpar : c.val % 2 = 0
              · simp only [hpar, ite_true] at h1
                have hxf : x v = false := by
                  cases hxv : x v with
                  | false => rfl
                  | true =>
                    rw [h1] at hback; simp [pinLockNode, hxv] at hlock
                    rw [← hlock] at hback; cases hback
                have hc_eq : c = pinFreeCl φ x v := by
                  apply Fin.ext; simp [pinFreeCl, hxf, pinPosCl, v]; omega
                refine ⟨v, by rw [hc_eq], ?_⟩
                rw [hw0, h1]; simp [pinFreeNode, hxf, v]
              · simp only [hpar, ite_false] at h1
                have hxt : x v = true := by
                  cases hxv : x v with
                  | true => rfl
                  | false =>
                    rw [h1] at hback; simp [pinLockNode, hxv] at hlock
                    rw [← hlock] at hback; cases hback
                have hc_eq : c = pinFreeCl φ x v := by
                  apply Fin.ext; simp [pinFreeCl, hxt, pinNegCl, v]; omega
                refine ⟨v, by rw [hc_eq], ?_⟩
                rw [hw0, h1]; simp [pinFreeNode, hxt, v]
            · exfalso; rw [h2] at hback; change μ5.val (mkBase (.mA (Sum.inl c))) = _ at hback
              rw [hsb5 _ (isSBVert3kP_mA φ _)] at hback; cases hback
            · exfalso; rw [h3] at hback; change μ5.val (mkBase (.gA (Sum.inl c))) = _ at hback
              rw [hgA5 _] at hback; cases hback
        · left; apply single_base_of_no_partner hk1 hacc5 hpad5 (.s0 (Sum.inl c)) (by simp [deg3kPi2Pref, hc])
          intro v hmem
          simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
          rcases hmem with (h | h) | h
          · rw [Sum.inl.inj h]; dsimp [port3k0]; rw [hq1_5 _]; intro heq; cases heq
          · rw [Sum.inl.inj h, hsb5 _ (isSBVert3kP_mA φ _)]; intro heq; cases heq
          · rw [Sum.inl.inj h, hgA5 _]; intro heq; cases heq
    | s1 cl =>
      left; apply single_base_of_no_partner hk1 hacc5 hpad5 (.s1 cl) rfl
      intro v hmem
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with (h | h) | h
      · rw [Sum.inl.inj h]
        cases cl with
        | inl c => dsimp [port3k1]; rw [hq1_5 _]; intro heq; cases heq
        | inr y =>
          dsimp [port3k1]; split_ifs
          · rw [hq2_5 _]; intro heq; cases heq
          · rw [ha0_5 _]; intro heq; cases heq
      · rw [Sum.inl.inj h, hsb5 _ (isSBVert3kP_mA φ cl)]; intro heq; cases heq
      · rw [Sum.inl.inj h, hgA5 cl]; intro heq; cases heq
    | sA c =>
      left; apply single_base_of_no_partner hk1 hacc5 hpad5 (.sA c) rfl
      intro v hmem
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with (h | h) | h
      · rw [Sum.inl.inj h, hgA5 _]; intro heq; cases heq
      · rw [Sum.inl.inj h, hsb5 _ (isSBVert3kP_mB φ c)]; intro heq; cases heq
      · rw [Sum.inl.inj h, hgB5 c]; intro heq; cases heq
    | s2 c =>
      left; apply single_base_of_no_partner hk1 hacc5 hpad5 (.s2 c) rfl
      intro v hmem
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with (h | h) | h
      · rw [Sum.inl.inj h]; dsimp [port3k2]; rw [hq1_5 _]; intro heq; cases heq
      · rw [Sum.inl.inj h, hsb5 _ (isSBVert3kP_mB φ c)]; intro heq; cases heq
      · rw [Sum.inl.inj h, hgB5 c]; intro heq; cases heq
    | inv | cyc _ | trig _ | cy _ | cx _ => simp [isBVert3kP] at hu
  · intro v
    by_cases hs : μ5.val (mkPin v (pinFreeNode (x v))) = mkPin v (pinFreeNode (x v))
    · exact Or.inl hs
    · right
      obtain ⟨w0, hw0⟩ := partner_nonpad hk1 hpad5 (Sum.inr (v, pinFreeNode (x v)))
      have hadj : (deg3kPi2Graph φ hk1).Adj (mkPin v (pinFreeNode (x v))) (Sum.inl w0) := by
        rcases hacc5 (mkPin v (pinFreeNode (x v))) with h1 | h2
        · exact absurd h1 hs
        · rwa [hw0] at h2
      have hmem : Sum.inl w0 ∈ deg3kPi2Pref φ k hk1 (mkPin v (pinFreeNode (x v))) := hadj
      have hback : μ5.val (Sum.inl w0) = mkPin v (pinFreeNode (x v)) := by
        have := congrArg μ5.val hw0; rw [μ5.property] at this; exact this.symm
      have hp := hpin_locked5 v
      cases hxv : x v with
      | true =>
        rw [hxv] at hw0 hmem hback hp
        simp only [pinFreeNode, pinLockNode, ite_true, deg3kPi2Pref, mkPin, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, hnpP] at hmem hp hback hw0 ⊢
        rcases hmem with h1 | h2
        · exfalso; rw [h1] at hback; rw [hp] at hback; cases hback
        · rw [hw0, h2]; simp [pinFreeCl, hxv, mkBase]
      | false =>
        rw [hxv] at hw0 hmem hback hp
        simp only [pinFreeNode, pinLockNode, Bool.false_eq_true, ite_false, deg3kPi2Pref, mkPin, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, hnpP] at hmem hp hback hw0 ⊢
        rcases hmem with h1 | h2
        · exfalso; rw [h1] at hback; rw [hp] at hback; cases hback
        · rw [hw0, h2]; simp [pinFreeCl, hxv, mkBase]

/- ==========================================================================
   Section 6: Satisfying matching assembly (Stage 4) and public theorems
   ========================================================================== -/

private def mkAlpha (φ : QFormula) (x : Fin φ.numX → Bool) (y : Fin φ.numY → Bool) :
    Fin (qToDR φ).numVars → Bool := fun idx =>
  if h1 : idx.val < φ.numX then x ⟨idx.val, h1⟩
  else if h2 : idx.val < φ.numX + φ.numY then y ⟨idx.val - φ.numX, by omega⟩
  else true

private def mkBeta (φ : QFormula) (x : Fin φ.numX → Bool) (y : Fin φ.numY → Bool) :
    DROcc (qToDR φ) → Bool := fun occ =>
  mkAlpha φ x y (Roommates.Complexity.DegreeRestrictions.varOf (qToDR φ) occ) ==
    Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ) occ

private def slotTrue0P (φ : QFormula) (x : Fin φ.numX → Bool) (β : DROcc (qToDR φ) → Bool) :
    DRClauseId (qToDR φ) → Bool
  | Sum.inl c =>
      if h : c.val < 2 * φ.numX then
        if c.val % 2 = 0 then !x ⟨c.val / 2, by omega⟩ else x ⟨c.val / 2, by omega⟩
      else β (c, ⟨0, by decide⟩)
  | Sum.inr y => β y == !Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ) y

private def slotTrue1P (φ : QFormula) (β : DROcc (qToDR φ) → Bool) :
    DRClauseId (qToDR φ) → Bool
  | Sum.inl c => β (c, ⟨1, by decide⟩)
  | Sum.inr y =>
      β (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) y) ==
        Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ)
          (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) y)

private def slotTrue2P (φ : QFormula) (β : DROcc (qToDR φ) → Bool)
    (c : Fin (qToDR φ).clauses.length) : Bool :=
  β (c, ⟨2, by decide⟩)

private theorem qToDR_getElem_pin (φ : QFormula) (c : Fin (qToDR φ).clauses.length)
    (hc : c.val < 2 * φ.numX) :
    (qToDR φ).clauses[c] =
      if c.val % 2 = 0 then pinPosClause φ ⟨c.val / 2, by omega⟩
      else pinNegClause φ ⟨c.val / 2, by omega⟩ := by
  have h1 : c.val < (pinClauses φ).length := by rw [pinClauses_length]; omega
  have h2 : c.val < (pinClauses φ ++ φ.clauses.map (liftQClause φ)).length := by
    simp [pinClauses_length]; omega
  change (qToDR φ).clauses[c.val]'c.isLt = _
  simp only [qToDR]
  rw [List.getElem_append_left h2, List.getElem_append_left h1]
  simp [pinClauses]

private theorem qToDR_getElem_orig' (φ : QFormula) (c : Fin (qToDR φ).clauses.length)
    (hlo : 2 * φ.numX ≤ c.val) (hhi : c.val < 2 * φ.numX + φ.clauses.length) :
    (qToDR φ).clauses[c] =
      liftQClause φ (φ.clauses[(⟨c.val - 2 * φ.numX, by omega⟩ : Fin φ.clauses.length)]) := by
  have h1 : (pinClauses φ).length ≤ c.val := by rw [pinClauses_length]; omega
  have h2 : c.val < (pinClauses φ ++ φ.clauses.map (liftQClause φ)).length := by
    simp [pinClauses_length]; omega
  change (qToDR φ).clauses[c.val]'c.isLt = liftQClause φ (φ.clauses[c.val - 2 * φ.numX]'(by omega))
  simp only [qToDR]
  rw [List.getElem_append_left h2, List.getElem_append_right h1]
  simp [pinClauses_length]

private theorem qToDR_getElem_dummy (φ : QFormula) (c : Fin (qToDR φ).clauses.length)
    (hge : 2 * φ.numX + φ.clauses.length ≤ c.val) :
    (qToDR φ).clauses[c] = dummyClause φ := by
  have hlen : (pinClauses φ ++ φ.clauses.map (liftQClause φ)).length = 2 * φ.numX + φ.clauses.length := by
    simp [pinClauses_length]
  have h2 : (pinClauses φ ++ φ.clauses.map (liftQClause φ)).length ≤ c.val := by omega
  change (qToDR φ).clauses[c.val]'c.isLt = dummyClause φ
  simp only [qToDR]
  rw [List.getElem_append_right h2]
  simp

private theorem mkBeta_pinOcc_true (φ : QFormula) (x : Fin φ.numX → Bool) (y : Fin φ.numY → Bool)
    (occ : DROcc (qToDR φ)) (hpo : isPinOcc φ occ) :
    mkBeta φ x y occ = true := by
  rcases occ with ⟨c, j⟩
  rcases hpo with ⟨hc, hj⟩
  subst hj
  have hcl := qToDR_getElem_pin φ c hc
  dsimp only [mkBeta, Roommates.Complexity.DegreeRestrictions.varOf,
    Roommates.Complexity.DegreeRestrictions.signOf]
  rw [hcl]
  split_ifs <;> simp [pinPosClause, pinNegClause, dummyVar, mkAlpha]

private theorem mkBeta_imp_sat (φ : QFormula) (x : Fin φ.numX → Bool) (y : Fin φ.numY → Bool)
    (occ : DROcc (qToDR φ)) :
    slotTrue0P φ x (mkBeta φ x y) (Sum.inr occ) = true ∨
    slotTrue1P φ (mkBeta φ x y) (Sum.inr occ) = true := by
  open Roommates.Complexity.DegreeRestrictions in
  simp only [slotTrue0P, slotTrue1P, mkBeta, varOf_nextOcc]
  cases mkAlpha φ x y (varOf (qToDR φ) occ) <;>
    cases signOf (qToDR φ) occ <;>
    cases signOf (qToDR φ) (nextOcc (qToDR φ) occ) <;>
    decide

private theorem mkBeta_clause_sat {φ : QFormula} {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool}
    (hholds : φ.Holds x y) (c : Fin (qToDR φ).clauses.length) :
    slotTrue0P φ x (mkBeta φ x y) (Sum.inl c) = true ∨
    slotTrue1P φ (mkBeta φ x y) (Sum.inl c) = true ∨
    slotTrue2P φ (mkBeta φ x y) c = true := by
  by_cases h1 : c.val < 2 * φ.numX
  · have hcl := qToDR_getElem_pin φ c h1
    simp only [slotTrue0P, slotTrue1P, h1, dite_true, mkBeta,
      Roommates.Complexity.DegreeRestrictions.varOf, Roommates.Complexity.DegreeRestrictions.signOf]
    rw [hcl]
    split_ifs with hm
    · simp only [pinPosClause, mkAlpha, show c.val / 2 < φ.numX by omega, dite_true]
      cases x ⟨c.val / 2, by omega⟩ <;> simp
    · simp only [pinNegClause, mkAlpha, show c.val / 2 < φ.numX by omega, dite_true]
      cases x ⟨c.val / 2, by omega⟩ <;> simp
  · by_cases h2 : c.val < 2 * φ.numX + φ.clauses.length
    · have hcl := qToDR_getElem_orig' φ c (by omega) h2
      let c0 : Fin φ.clauses.length := ⟨c.val - 2 * φ.numX, by omega⟩
      obtain ⟨j, hj⟩ := hholds c0
      have hβj : mkBeta φ x y (c, j) = true := by
        dsimp only [mkBeta, Roommates.Complexity.DegreeRestrictions.varOf,
          Roommates.Complexity.DegreeRestrictions.signOf]
        rw [hcl]
        simp only [liftQClause]
        cases hv : (φ.clauses[c0] j).1 with
        | inl vx =>
          simp only [hv, Sum.elim_inl] at hj
          simp [liftQVar, mkAlpha, vx.isLt, c0, hj]
        | inr vy =>
          simp only [hv, Sum.elim_inr] at hj
          have hnot : ¬ (φ.numX + vy.val < φ.numX) := by omega
          have hlt : φ.numX + vy.val < φ.numX + φ.numY := by omega
          simp [liftQVar, mkAlpha, hnot, hlt, c0, hj]
      fin_cases j
      · left; simpa [slotTrue0P, h1] using hβj
      · right; left; simpa [slotTrue1P] using hβj
      · right; right; simpa [slotTrue2P] using hβj
    · left
      have hcl := qToDR_getElem_dummy φ c (by omega)
      simp only [slotTrue0P, h1, dite_false, mkBeta,
        Roommates.Complexity.DegreeRestrictions.varOf, Roommates.Complexity.DegreeRestrictions.signOf]
      rw [hcl]
      simp [dummyClause, dummyVar, mkAlpha]

private def satPartnerP (φ : QFormula) (x : Fin φ.numX → Bool) (β : DROcc (qToDR φ) → Bool) :
    NonPad3kPi2 φ → NonPad3kPi2 φ
  | Sum.inl (.a0 y) => Sum.inl (if β y then .b0 y else slotVert3k (negActSlot (qToDR φ) y))
  | Sum.inl (.b0 y) => Sum.inl (if β y then .a0 y else .a1 y)
  | Sum.inl (.a1 y) => Sum.inl (if β y then .p1 y else .b0 y)
  | Sum.inl (.b1 y) => Sum.inl (if β y then .b1 y else .a2 y)
  | Sum.inl (.a2 y) => Sum.inl (if β y then .p2 y else .b1 y)
  | Sum.inl (.b2 y) => Sum.inl (.c2 y)
  | Sum.inl (.c2 y) => Sum.inl (.b2 y)
  | Sum.inl (.p1 y) => Sum.inl (if β y then .a1 y else .q1 y)
  | Sum.inl (.q1 y) =>
      if isPinOcc φ y then Sum.inl (.q1 y)
      else Sum.inl (if β y then slotVert3k (posActSlot0 (qToDR φ) y) else .p1 y)
  | Sum.inl (.p2 y) => Sum.inl (if β y then .a2 y else .q2 y)
  | Sum.inl (.q2 y) => Sum.inl (if β y then slotVert3k (posActSlot1 (qToDR φ) y) else .p2 y)
  | Sum.inl (.s0 cl) =>
      if slotTrue0P φ x β cl then
        match cl with
        | Sum.inl c =>
            if h : c.val < 2 * φ.numX then
              Sum.inr (⟨c.val / 2, by omega⟩, if c.val % 2 = 0 then .t else .f)
            else Sum.inl (port3k0 (qToDR φ) (Sum.inl c))
        | Sum.inr y => Sum.inl (port3k0 (qToDR φ) (Sum.inr y))
      else Sum.inl (.mA cl)
  | Sum.inl (.s1 cl) =>
      Sum.inl (if slotTrue1P φ β cl then port3k1 (qToDR φ) cl
               else if slotTrue0P φ x β cl then .mA cl else .gA cl)
  | Sum.inl (.mA cl) =>
      Sum.inl (if !slotTrue0P φ x β cl then .s0 cl
               else if !slotTrue1P φ β cl then .s1 cl else .mA cl)
  | Sum.inl (.gA cl) =>
      Sum.inl (if !slotTrue0P φ x β cl && !slotTrue1P φ β cl then .s1 cl
               else match cl with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y))
  | Sum.inl (.sA c) =>
      Sum.inl (if slotTrue0P φ x β (Sum.inl c) || slotTrue1P φ β (Sum.inl c) then .gA (Sum.inl c) else .mB c)
  | Sum.inl (.s2 c) =>
      Sum.inl (if slotTrue2P φ β c then port3k2 (qToDR φ) c else .mB c)
  | Sum.inl (.mB c) =>
      Sum.inl (if !(slotTrue0P φ x β (Sum.inl c) || slotTrue1P φ β (Sum.inl c)) then .sA c
               else if !slotTrue2P φ β c then .s2 c else .mB c)
  | Sum.inl (.gB c) => Sum.inl (.e (Sum.inl c))
  | Sum.inl (.e cl) => Sum.inl (gOut3k cl)
  | Sum.inl (.tg t) => Sum.inl (.tout t)
  | Sum.inl (.tout t) => Sum.inl (.tg t)
  | Sum.inr (v, .t) => if !x v then Sum.inl (.s0 (Sum.inl (pinPosCl φ v))) else Sum.inr (v, .t)
  | Sum.inr (v, .f) => if x v then Sum.inl (.s0 (Sum.inl (pinNegCl φ v))) else Sum.inr (v, .f)
  | u => u

private theorem satPartnerP_isActiveB {φ : QFormula} {x : Fin φ.numX → Bool}
    {β : DROcc (qToDR φ) → Bool} {u : NonPad3kPi2 φ}
    (hu : isActiveBVert x u = true) :
    isActiveBVert x (satPartnerP φ x β u) = true := by
  rcases u with u1 | ⟨v, nd⟩
  · cases u1 with
    | a0 y =>
      simp only [satPartnerP]; split_ifs
      · rfl
      · unfold negActSlot slotVert3k; split_ifs <;> rfl
    | q1 y =>
      simp only [satPartnerP]; split_ifs
      · rfl
      · rcases y with ⟨c, j⟩; fin_cases j <;> rfl
      · rfl
    | q2 y =>
      simp only [satPartnerP]; split_ifs
      · unfold posActSlot1 slotVert3k; split_ifs <;> rfl
      · rfl
    | s0 cl =>
      simp only [satPartnerP]; split_ifs with h0
      · cases cl with
        | inl c =>
          dsimp only
          simp only [slotTrue0P] at h0
          split_ifs with hc hm
          · simp only [hc, dite_true, hm, ite_true, Bool.not_eq_true'] at h0
            simp [isActiveBVert, pinFreeNode, h0]
          · simp only [hc, dite_true, hm, ite_false] at h0
            simp [isActiveBVert, pinFreeNode, h0]
          · rfl
        | inr y =>
          dsimp only [port3k0]; split_ifs <;> rfl
      · rfl
    | s1 cl =>
      simp only [satPartnerP]; split_ifs
      · cases cl with
        | inl c => rfl
        | inr y => dsimp only [port3k1]; split_ifs <;> rfl
      · rfl
      · rfl
    | gA cl =>
      simp only [satPartnerP]; split_ifs
      · rfl
      · cases cl <;> rfl
    | e cl =>
      simp only [satPartnerP]; cases cl <;> rfl
    | b2 _ | c2 _ | gB _ | tg _ | tout _ => rfl
    | b0 _ | a1 _ | b1 _ | a2 _ | p1 _ | p2 _ | mA _ | sA _ | s2 _ | mB _ =>
      simp only [satPartnerP]; repeat split_ifs <;> rfl
    | inv | cyc _ | trig _ | cy _ | cx _ => simp [isActiveBVert, isBVert3kP] at hu
  · cases nd with
    | p => cases hxv : x v <;> simp [isActiveBVert, pinFreeNode, hxv] at hu
    | t => simp only [satPartnerP]; split_ifs; rfl; exact hu
    | f => simp only [satPartnerP]; split_ifs; rfl; exact hu

private theorem satPartnerP_invol {φ : QFormula} {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool}
    (hholds : φ.Holds x y) (u : NonPad3kPi2 φ) :
    satPartnerP φ x (mkBeta φ x y) (satPartnerP φ x (mkBeta φ x y) u) = u := by
  let β := mkBeta φ x y
  change satPartnerP φ x β (satPartnerP φ x β u) = u
  have hpin_true : ∀ o : DROcc (qToDR φ), isPinOcc φ o → β o = true :=
    mkBeta_pinOcc_true φ x y
  have h2 : ∀ o : DROcc (qToDR φ),
      slotTrue0P φ x β (Sum.inr o) = true ∨ slotTrue1P φ β (Sum.inr o) = true :=
    mkBeta_imp_sat φ x y
  have h3 : ∀ c : Fin (qToDR φ).clauses.length,
      slotTrue0P φ x β (Sum.inl c) = true ∨ slotTrue1P φ β (Sum.inl c) = true ∨ slotTrue2P φ β c = true :=
    mkBeta_clause_sat hholds
  rcases u with u1 | ⟨pv, pnd⟩
  · cases u1 with
    | a0 o =>
      cases hb : β o
      · simp only [satPartnerP, hb, Bool.false_eq_true, ↓reduceIte]
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ) o
        · simp [negActSlot, hs, slotVert3k, slotTrue1P,
            Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hb, port3k1]
        · simp [negActSlot, hs, slotVert3k, slotTrue0P, hb, port3k0]
      · simp [satPartnerP, hb]
    | b0 o | a1 o | b1 o | a2 o | p2 o =>
      cases hb : β o <;> simp [satPartnerP, hb]
    | b2 o | c2 o | gB _ | tg _ | tout _ | inv | cyc _ | trig _ | cy _ | cx _ =>
      simp [satPartnerP, gOut3k]
    | p1 o =>
      cases hb : β o
      · have hnp : ¬ isPinOcc φ o := fun hp => by have := hpin_true o hp; rw [hb] at this; cases this
        simp [satPartnerP, hb, hnp]
      · simp [satPartnerP, hb]
    | q1 o =>
      by_cases hpo : isPinOcc φ o
      · simp [satPartnerP, hpo]
      · cases hb : β o
        · simp [satPartnerP, hpo, hb]
        · rcases o with ⟨c, j⟩
          fin_cases j
          · have hpo0 : ¬ isPinOcc φ (c, 0) := hpo
            have hnc : ¬ (c.val < 2 * φ.numX) := fun hc => hpo0 ⟨hc, rfl⟩
            have h0 : β (c, 0) = true := hb
            simp [satPartnerP, hpo0, h0, posActSlot0, slotVert3k, slotTrue0P, hnc, port3k0]
          · have hpo1 : ¬ isPinOcc φ (c, 1) := fun hp => by cases hp.2
            have h1 : β (c, 1) = true := hb
            simp [satPartnerP, hpo1, h1, posActSlot0, slotVert3k, slotTrue1P, port3k1]
          · have hpo2 : ¬ isPinOcc φ (c, 2) := fun hp => by cases hp.2
            have h2' : β (c, 2) = true := hb
            simp [satPartnerP, hpo2, h2', posActSlot0, slotVert3k, slotTrue2P, port3k2]
    | q2 o =>
      cases hb : β o
      · simp [satPartnerP, hb]
      · simp only [satPartnerP, hb, ↓reduceIte]
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ) o
        · simp [posActSlot1, hs, slotVert3k, slotTrue0P, hb, port3k0]
        · simp [posActSlot1, hs, slotVert3k, slotTrue1P,
            Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hb, port3k1]
    | s0 cl =>
      cases cl with
      | inl c =>
        by_cases hc : c.val < 2 * φ.numX
        · by_cases hm : c.val % 2 = 0
          · have hpin_eq : pinPosCl φ ⟨c.val / 2, by omega⟩ = c := by apply Fin.ext; simp [pinPosCl]; omega
            cases hxv : x ⟨c.val / 2, by omega⟩ <;>
              simp [satPartnerP, slotTrue0P, hc, hm, hxv, hpin_eq]
          · have hpin_eq : pinNegCl φ ⟨c.val / 2, by omega⟩ = c := by apply Fin.ext; simp [pinNegCl]; omega
            cases hxv : x ⟨c.val / 2, by omega⟩ <;>
              simp [satPartnerP, slotTrue0P, hc, hm, hxv, hpin_eq]
        · have hnp : ¬ isPinOcc φ (c, 0) := fun hp => hc hp.1
          cases h0 : β (c, 0) <;>
            simp [satPartnerP, slotTrue0P, hc, hnp, port3k0, posActSlot0, slotVert3k, h0]
      | inr o =>
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ) o <;> cases hb : β o <;>
          simp [satPartnerP, slotTrue0P, port3k0, negActSlot, posActSlot1, slotVert3k, hs, hb]
    | s1 cl =>
      cases cl with
      | inl c =>
        have hnp : ¬ isPinOcc φ (c, 1) := fun hp => by cases hp.2
        cases h0 : slotTrue0P φ x β (Sum.inl c) <;> cases h1 : β (c, 1) <;>
          simp [satPartnerP, h0, slotTrue1P, h1, port3k1, hnp, posActSlot0, slotVert3k]
      | inr o =>
        have hy := h2 o
        cases h0 : slotTrue0P φ x β (Sum.inr o) <;> cases h1 : slotTrue1P φ β (Sum.inr o)
        · rw [h0, h1] at hy; simp at hy
        · simp only [satPartnerP, h1, ↓reduceIte, port3k1]
          have hny : β (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) =
              Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ)
                (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) := by
            simpa [slotTrue1P] using h1
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ)
              (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o)
          · rw [hs] at hny
            simp [hny, negActSlot, hs, Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc, slotVert3k]
          · rw [hs] at hny
            simp [hny, posActSlot1, hs, Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc, slotVert3k]
        · simp [satPartnerP, h0, h1]
        · simp only [satPartnerP, h1, ↓reduceIte, port3k1]
          have hny : β (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) =
              Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ)
                (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) := by
            simpa [slotTrue1P] using h1
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ)
              (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o)
          · rw [hs] at hny
            simp [hny, negActSlot, hs, Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc, slotVert3k]
          · rw [hs] at hny
            simp [hny, posActSlot1, hs, Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc, slotVert3k]
    | mA cl =>
      cases h0 : slotTrue0P φ x β cl <;> cases h1 : slotTrue1P φ β cl <;> simp [satPartnerP, h0, h1]
    | gA cl =>
      cases cl with
      | inl c =>
        cases h0 : slotTrue0P φ x β (Sum.inl c) <;> cases h1 : slotTrue1P φ β (Sum.inl c) <;>
          simp [satPartnerP, h0, h1]
      | inr o =>
        have hy := h2 o
        cases h0 : slotTrue0P φ x β (Sum.inr o) <;> cases h1 : slotTrue1P φ β (Sum.inr o)
        · rw [h0, h1] at hy; simp at hy
        · simp [satPartnerP, h0, h1, gOut3k]
        · simp [satPartnerP, h0, h1, gOut3k]
        · simp [satPartnerP, h0, h1, gOut3k]
    | sA c =>
      cases h0 : slotTrue0P φ x β (Sum.inl c) <;> cases h1 : slotTrue1P φ β (Sum.inl c) <;>
        simp [satPartnerP, h0, h1]
    | s2 c =>
      have hc := h3 c
      have hnp : ¬ isPinOcc φ (c, 2) := fun hp => by cases hp.2
      cases h0 : slotTrue0P φ x β (Sum.inl c) <;> cases h1 : slotTrue1P φ β (Sum.inl c) <;>
        cases h2c : slotTrue2P φ β c
      · rw [h0, h1, h2c] at hc; simp at hc
      · simp [satPartnerP, slotTrue2P, port3k2, posActSlot0, slotVert3k] at h2c ⊢; simp [h2c, hnp]
      · simp [satPartnerP, h0, h1, h2c]
      · simp [satPartnerP, slotTrue2P, port3k2, posActSlot0, slotVert3k] at h2c ⊢; simp [h2c, hnp]
      · simp [satPartnerP, h0, h1, h2c]
      · simp [satPartnerP, slotTrue2P, port3k2, posActSlot0, slotVert3k] at h2c ⊢; simp [h2c, hnp]
      · simp [satPartnerP, h0, h1, h2c]
      · simp [satPartnerP, slotTrue2P, port3k2, posActSlot0, slotVert3k] at h2c ⊢; simp [h2c, hnp]
    | mB c =>
      have hc := h3 c
      cases h0 : slotTrue0P φ x β (Sum.inl c) <;> cases h1 : slotTrue1P φ β (Sum.inl c) <;>
        cases h2c : slotTrue2P φ β c
      · rw [h0, h1, h2c] at hc; simp at hc
      · simp [satPartnerP, h0, h1]
      · simp [satPartnerP, h0, h1, h2c]
      · simp [satPartnerP, h0, h1, h2c]
      · simp [satPartnerP, h0, h1, h2c]
      · simp [satPartnerP, h0, h1, h2c]
      · simp [satPartnerP, h0, h1, h2c]
      · simp [satPartnerP, h0, h1, h2c]
    | e cl =>
      cases cl with
      | inl c => simp [satPartnerP, gOut3k]
      | inr o =>
        have hy := h2 o
        cases h0 : slotTrue0P φ x β (Sum.inr o) <;> cases h1 : slotTrue1P φ β (Sum.inr o)
        · rw [h0, h1] at hy; simp at hy
        · simp [satPartnerP, gOut3k, h0, h1]
        · simp [satPartnerP, gOut3k, h0, h1]
        · simp [satPartnerP, gOut3k, h0, h1]
  · cases pnd with
    | p => rfl
    | t =>
      cases hxv : x pv
      · have hlt : (pinPosCl φ pv).val < 2 * φ.numX := by simp [pinPosCl]
        have hmod : (pinPosCl φ pv).val % 2 = 0 := by simp [pinPosCl]
        have hdiv : (⟨(pinPosCl φ pv).val / 2, by omega⟩ : Fin φ.numX) = pv := by ext; simp [pinPosCl]
        simp [satPartnerP, slotTrue0P, hxv, hlt, hmod, hdiv]
      · simp [satPartnerP, hxv]
    | f =>
      cases hxv : x pv
      · simp [satPartnerP, hxv]
      · have hlt : (pinNegCl φ pv).val < 2 * φ.numX := by simp [pinNegCl]; omega
        have hmod : (pinNegCl φ pv).val % 2 ≠ 0 := by simp [pinNegCl]
        have hdiv : (⟨(pinNegCl φ pv).val / 2, by omega⟩ : Fin φ.numX) = pv := by
          ext; simp [pinNegCl]; omega
        simp [satPartnerP, slotTrue0P, hxv, hlt, hmod, hdiv]

private theorem satPartnerP_adj {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {x : Fin φ.numX → Bool} {β : DROcc (qToDR φ) → Bool} {u : NonPad3kPi2 φ}
    (hne : satPartnerP φ x β u ≠ u) :
    (deg3kPi2Graph φ hk).Adj (Sum.inl u) (Sum.inl (satPartnerP φ x β u)) := by
  have hbase : ∀ (a b : NonPad3k (qToDR φ)),
      deg3kPi2Pref φ k hk (mkBase a) =
        (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 a)).map embedBase →
      mkN3 b ∈ deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk (mkN3 a) →
      (deg3kPi2Graph φ hk).Adj (mkBase a) (mkBase b) :=
    fun _ _ hu hm => adj_base_of_mem φ hk hu hm
  rcases u with u1 | ⟨pv, pnd⟩
  · cases u1 with
    | b2 _ | c2 _ | gB _ | e _ | tg _ =>
      exact hbase _ _ rfl (by simp [deg3kPref])
    | a0 y | b0 y | a1 y | a2 y | p1 y | p2 y | q2 y | s1 _ | sA _ | s2 _ =>
      simp only [satPartnerP]
      repeat split_ifs
      all_goals exact hbase _ _ rfl (by simp [deg3kPref])
    | gA cl =>
      simp only [satPartnerP]
      split_ifs
      · exact hbase _ _ rfl (by simp [deg3kPref])
      · cases cl <;> exact hbase _ _ rfl (by simp [deg3kPref])
    | b1 y =>
      simp only [satPartnerP] at hne ⊢
      split_ifs at hne ⊢
      · exact absurd rfl hne
      · exact hbase _ _ rfl (by simp [deg3kPref])
    | mA cl =>
      simp only [satPartnerP] at hne ⊢
      split_ifs at hne ⊢
      · exact hbase _ _ rfl (by simp [deg3kPref])
      · exact hbase _ _ rfl (by simp [deg3kPref])
      · exact absurd rfl hne
    | mB c =>
      simp only [satPartnerP] at hne ⊢
      split_ifs at hne ⊢
      · exact hbase _ _ rfl (by simp [deg3kPref])
      · exact hbase _ _ rfl (by simp [deg3kPref])
      · exact absurd rfl hne
    | q1 o =>
      by_cases hpo : isPinOcc φ o
      · simp [satPartnerP, hpo] at hne
      · simp only [satPartnerP, hpo, ite_false]
        split_ifs
        · exact hbase _ _ (by simp [deg3kPi2Pref, hpo]) (by simp [deg3kPref])
        · exact hbase _ _ (by simp [deg3kPi2Pref, hpo]) (by simp [deg3kPref])
    | s0 cl =>
      cases cl with
      | inl c =>
        by_cases hc : c.val < 2 * φ.numX
        · change Sum.inl (satPartnerP φ x β _) ∈ deg3kPi2Pref φ k hk _
          simp only [satPartnerP, deg3kPi2Pref, hc, dite_true]
          split_ifs <;> simp [mkPin, mkBase]
        · simp only [satPartnerP, hc, dite_false]
          split_ifs
          · exact hbase _ _ (by simp [deg3kPi2Pref, hc]) (by simp [deg3kPref])
          · exact hbase _ _ (by simp [deg3kPi2Pref, hc]) (by simp [deg3kPref])
      | inr o =>
        simp only [satPartnerP]
        split_ifs
        · exact hbase _ _ rfl (by simp [deg3kPref])
        · exact hbase _ _ rfl (by simp [deg3kPref])
    | tout t =>
      exact hbase _ _ rfl (by simp only [deg3kPref, List.mem_append, List.mem_cons]; split_ifs <;> simp)
    | inv | cyc _ | trig _ | cy _ | cx _ => exact absurd rfl hne
  · change Sum.inl (satPartnerP φ x β _) ∈ deg3kPi2Pref φ k hk _
    cases pnd with
    | p => exact absurd rfl hne
    | t =>
      simp only [satPartnerP] at hne ⊢
      split_ifs at hne ⊢
      · simp [deg3kPi2Pref, mkBase]
      · exact absurd rfl hne
    | f =>
      simp only [satPartnerP] at hne ⊢
      split_ifs at hne ⊢
      · simp [deg3kPi2Pref, mkBase]
      · exact absurd rfl hne

private theorem base_mem_of_adj_s4 {φ : QFormula} {k : ℕ} (hk1 : 1 ≤ k)
    {u1 : NonPad3k (qToDR φ)} {v : NonPad3kPi2 φ}
    (hunch : deg3kPi2Pref φ k hk1 (mkBase u1) =
      (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 u1)).map embedBase)
    (hadj : (deg3kPi2Graph φ hk1).Adj (mkBase u1) (Sum.inl v)) :
    ∃ v1 : NonPad3k (qToDR φ), v = Sum.inl v1 ∧
      mkN3 v1 ∈ deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 u1) := by
  have hmem : Sum.inl v ∈ deg3kPi2Pref φ k hk1 (mkBase u1) := hadj
  rw [hunch, List.mem_map] at hmem
  rcases hmem with ⟨x, hx, hxe⟩
  rcases x with v1 | ⟨o, p⟩
  · exact ⟨v1, (Sum.inl.inj hxe).symm, hx⟩
  · cases o <;> simp [embedBase, mkPadP] at hxe

private theorem rank_add_k_le_self_of_isActiveB {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {u v : NonPad3kPi2 φ} (hu : isActiveBVert x u = true)
    (hadj : (deg3kPi2Graph φ (Nat.le_of_succ_le hk)).Adj (Sum.inl u) (Sum.inl v)) :
    (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank (Sum.inl u) (Sum.inl v) + k ≤
      (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank (Sum.inl u) (Sum.inl u) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hmem : Sum.inl v ∈ deg3kPi2Pref φ k hk1 (Sum.inl u) := hadj
  have htailP : ∀ (pre : List (Deg3kPi2V φ k)),
      deg3kPi2Pref φ k hk1 (Sum.inl u) = pre ++ privP (some u) (q2Idx k) →
      (deg3kPi2Profile φ hk1).rank (Sum.inl u) (Sum.inl v) + k ≤
        (deg3kPi2Profile φ hk1).rank (Sum.inl u) (Sum.inl u) := by
    intro pre hsp
    have hnot : (Sum.inl v : Deg3kPi2V φ k) ∉ privP (some u) (q2Idx k) := by
      simp only [privP, List.mem_map]; rintro ⟨_, _, h⟩; cases h
    have hv_pre : Sum.inl v ∈ pre := by
      rw [hsp, List.mem_append] at hmem; exact hmem.resolve_right hnot
    obtain ⟨p1, p2, hp⟩ := List.append_of_mem hv_pre
    have hsp' : deg3kPi2Pref φ k hk1 (Sum.inl u) = p1 ++ Sum.inl v :: (p2 ++ privP (some u) (q2Idx k)) := by
      rw [hsp, hp]; simp [List.append_assoc]
    rw [rank_of_split φ hk1 hsp', rank_self_p, hsp']
    simp only [List.length_append, List.length_cons, privP, List.length_map, length_q2Idx hk]; omega
  have htailBase : ∀ (u1 : NonPad3k (qToDR φ)) (pre : List (Deg3kV (qToDR φ) k)),
      u = Sum.inl u1 →
      deg3kPi2Pref φ k hk1 (mkBase u1) =
        (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 u1)).map embedBase →
      deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 u1) = pre ++ priv3 (some u1) (q2Idx k) →
      (deg3kPi2Profile φ hk1).rank (Sum.inl u) (Sum.inl v) + k ≤
        (deg3kPi2Profile φ hk1).rank (Sum.inl u) (Sum.inl u) := by
    intro u1 pre hu_eq hunch hbase
    subst hu_eq
    apply htailP (pre.map embedBase)
    rw [hunch, hbase, List.map_append]
    simp [priv3, privP, embedBase, mkPadP]
  rcases u with u1 | ⟨pv, pnd⟩
  · cases u1 with
    | c2 y =>
      obtain ⟨v1, rfl, hmv⟩ := base_mem_of_adj_s4 hk1 rfl hadj
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmv
      rw [Sum.inl.inj hmv, rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref]; rfl), rank_base_self φ hk1 rfl]
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, priv3, List.length_map,
        length_q1Idx hk]; omega
    | q1 y =>
      by_cases hpo : isPinOcc φ y
      · exact htailP ([mkBase (.p1 y)] ++ privP (some (Sum.inl (.q1 y))) (q1Idx k))
          (by simp only [deg3kPi2Pref, hpo, ite_true])
      · exact htailBase (.q1 y) _ rfl (by simp [deg3kPi2Pref, hpo]) rfl
    | s0 cl =>
      cases cl with
      | inl c =>
        by_cases hc : c.val < 2 * φ.numX
        · exact htailP
            ([mkPin ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then .t else .f), mkBase (.mA (Sum.inl c))] ++
             privP (some (Sum.inl (.s0 (Sum.inl c)))) (q1Idx k) ++ [mkBase (.gA (Sum.inl c))])
            (by simp only [deg3kPi2Pref, hc, dite_true])
        · exact htailBase (.s0 (Sum.inl c)) _ rfl (by simp [deg3kPi2Pref, hc]) rfl
      | inr y => exact htailBase (.s0 (Sum.inr y)) _ rfl rfl rfl
    | a0 _ | b0 _ | a1 _ | b1 _ | a2 _ | b2 _ | p1 _ | p2 _ | q2 _
    | s1 _ | mA _ | gA _ | sA _ | s2 _ | mB _ | gB _ | e _ | tg _ | tout _ =>
      exact htailBase _ _ rfl rfl rfl
    | inv | cyc _ | trig _ | cy _ | cx _ => simp [isActiveBVert, isBVert3kP] at hu
  · cases pnd with
    | p => cases hxv : x pv <;> simp [isActiveBVert, pinFreeNode, hxv] at hu
    | t =>
      exact htailP
        ([mkPin pv .p] ++ privP (some (Sum.inr (pv, .t))) (q1Idx k) ++ [mkBase (.s0 (Sum.inl (pinPosCl φ pv)))])
        (by simp only [deg3kPi2Pref])
    | f =>
      exact htailP
        ([mkPin pv .p] ++ privP (some (Sum.inr (pv, .f))) (q1Idx k) ++ [mkBase (.s0 (Sum.inl (pinNegCl φ pv)))])
        (by simp only [deg3kPi2Pref])

private theorem build_satPartner_on_B_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool} (hholds : φ.Holds x y)
    {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hpin₀ : PinLocked x μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀)
    (hinv₀ : μ₀.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)))
    (hemptyB₀ : ∀ u : NonPad3k (qToDR φ), isBVert3kP u = true →
      u ≠ toutLast3k (qToDR φ) (qToDR_clauses_pos φ) →
      μ₀.val (mkBase u) = mkBase u ∨
      (∃ v : Fin φ.numX, u = .s0 (Sum.inl (pinFreeCl φ x v)) ∧
        μ₀.val (mkBase u) = mkPin v (pinFreeNode (x v))))
    (hemptyPin₀ : ∀ v : Fin φ.numX,
      μ₀.val (mkPin v (pinFreeNode (x v))) = mkPin v (pinFreeNode (x v)) ∨
      μ₀.val (mkPin v (pinFreeNode (x v))) = mkBase (.s0 (Sum.inl (pinFreeCl φ x v)))) :
    ∃ μ₁ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLockedP (Nat.le_of_succ_le hk) μ₁ ∧
      PinLocked x μ₁ ∧
      ChainClosedP μ₁ ∧
      ActiveStateP μ₁ ∧
      μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) ∧
      μ₁.val (mkBase (tgLast3k (qToDR φ) (qToDR_clauses_pos φ))) =
        mkBase (tgLast3k (qToDR φ) (qToDR_clauses_pos φ)) ∧
      (∀ u : NonPad3kPi2 φ, isActiveBVert x u = true →
        u ≠ Sum.inl (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) →
        u ≠ Sum.inl (tgLast3k (qToDR φ) (qToDR_clauses_pos φ)) →
        μ₁.val (Sum.inl u) = Sum.inl (satPartnerP φ x (mkBeta φ x y) u)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  let β := mkBeta φ x y
  let eNP := Fintype.equivFin (NonPad3kPi2 φ)
  have hpartner_ne_last : ∀ u : NonPad3kPi2 φ, isActiveBVert x u = true →
      u ≠ Sum.inl (toutLast3k (qToDR φ) hm) → u ≠ Sum.inl (tgLast3k (qToDR φ) hm) →
      satPartnerP φ x β u ≠ Sum.inl (toutLast3k (qToDR φ) hm) ∧
      satPartnerP φ x β u ≠ Sum.inl (tgLast3k (qToDR φ) hm) := by
    intro u _ hnt hng
    constructor
    · intro h
      have := congrArg (satPartnerP φ x β) h
      rw [satPartnerP_invol hholds] at this
      exact hng (by simpa [toutLast3k, tgLast3k, satPartnerP] using this)
    · intro h
      have := congrArg (satPartnerP φ x β) h
      rw [satPartnerP_invol hholds] at this
      exact hnt (by simpa [toutLast3k, tgLast3k, satPartnerP] using this)
  have hinit : ∀ u : NonPad3kPi2 φ, isActiveBVert x u = true →
      u ≠ Sum.inl (toutLast3k (qToDR φ) hm) →
      μ₀.val (Sum.inl u) = Sum.inl u ∨ μ₀.val (Sum.inl u) = Sum.inl (satPartnerP φ x β u) := by
    intro u hu hnt
    rcases u with u1 | ⟨pv, pnd⟩
    · rcases hemptyB₀ u1 hu (fun h => hnt (congrArg Sum.inl h)) with h | ⟨pv, rfl, h⟩
      · exact Or.inl h
      · right; rw [h]
        cases hxv : x pv
        · have hlt : (pinPosCl φ pv).val < 2 * φ.numX := by simp [pinPosCl]
          have hmod : (pinPosCl φ pv).val % 2 = 0 := by simp [pinPosCl]
          have hdiv : (⟨(pinPosCl φ pv).val / 2, by omega⟩ : Fin φ.numX) = pv := by ext; simp [pinPosCl]
          simp [pinFreeCl, pinFreeNode, satPartnerP, slotTrue0P, hxv, hlt, hmod, hdiv, mkPin]
        · have hlt : (pinNegCl φ pv).val < 2 * φ.numX := by simp [pinNegCl]; omega
          have hmod : (pinNegCl φ pv).val % 2 ≠ 0 := by simp [pinNegCl]
          have hdiv : (⟨(pinNegCl φ pv).val / 2, by omega⟩ : Fin φ.numX) = pv := by
            ext; simp [pinNegCl]; omega
          simp [pinFreeCl, pinFreeNode, satPartnerP, slotTrue0P, hxv, hlt, hmod, hdiv, mkPin]
    · have hpnd : pnd = pinFreeNode (x pv) := by simpa [isActiveBVert] using hu
      subst hpnd
      rcases hemptyPin₀ pv with h | h
      · exact Or.inl h
      · right; rw [h]
        cases hxv : x pv <;> simp [pinFreeNode, pinFreeCl, satPartnerP, hxv, mkBase]
  have htg_single₀ : μ₀.val (mkBase (tgLast3k (qToDR φ) hm)) = mkBase (tgLast3k (qToDR φ) hm) := by
    rcases hemptyB₀ (tgLast3k (qToDR φ) hm) (by simp [tgLast3k, isBVert3kP]) (by simp [tgLast3k, toutLast3k]) with
      h | ⟨_, h, _⟩
    · exact h
    · simp [tgLast3k] at h
  suffices h : ∀ n (hn : n ≤ Fintype.card (NonPad3kPi2 φ)),
      ∃ μ₁ : Matching (Deg3kPi2V φ k),
        KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ₀ μ₁ ∧
        PadsLockedP hk1 μ₁ ∧
        PinLocked x μ₁ ∧
        ChainClosedP μ₁ ∧
        ActiveStateP μ₁ ∧
        μ₁.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) hm) ∧
        μ₁.val (mkBase (tgLast3k (qToDR φ) hm)) = mkBase (tgLast3k (qToDR φ) hm) ∧
        (∀ u : NonPad3kPi2 φ, isActiveBVert x u = true →
          u ≠ Sum.inl (toutLast3k (qToDR φ) hm) → u ≠ Sum.inl (tgLast3k (qToDR φ) hm) →
          ((eNP u).val < n → μ₁.val (Sum.inl u) = Sum.inl (satPartnerP φ x β u)) ∧
          (μ₁.val (Sum.inl u) = Sum.inl u ∨ μ₁.val (Sum.inl u) = Sum.inl (satPartnerP φ x β u))) by
    obtain ⟨μ₁, hr, hpad, hpin, hch, hp, hinv, htg, hdone⟩ := h (Fintype.card (NonPad3kPi2 φ)) (le_refl _)
    exact ⟨μ₁, hr, hpad, hpin, hch, hp, hinv, htg, fun u hu h1 h2 => (hdone u hu h1 h2).1 (eNP u).isLt⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hpin₀, hch₀, hp₀, hinv₀, htg_single₀,
      fun u hu h1 _ => ⟨fun hlt => by omega, hinit u hu h1⟩⟩
  | succ n ih =>
    intro hn
    obtain ⟨μa, hra, hpada, hpina, hcha, hpa, hinva, htga, hdonea⟩ := ih (by omega)
    have hacca := kReachable_isAcceptable_p hacc₀ hra
    let u0 : NonPad3kPi2 φ := eNP.symm ⟨n, hn⟩
    have hu0_idx : (eNP u0).val = n := by dsimp [u0]; rw [eNP.apply_symm_apply]
    by_cases hfire : isActiveBVert x u0 = true ∧ u0 ≠ Sum.inl (toutLast3k (qToDR φ) hm) ∧
        u0 ≠ Sum.inl (tgLast3k (qToDR φ) hm) ∧ satPartnerP φ x β u0 ≠ u0 ∧ μa.val (Sum.inl u0) = Sum.inl u0
    · rcases hfire with ⟨huB, hnt, hng, hne_sp, hus⟩
      let v0 : NonPad3kPi2 φ := satPartnerP φ x β u0
      have hvB : isActiveBVert x v0 = true := satPartnerP_isActiveB huB
      have ⟨hv_nt, hv_ng⟩ := hpartner_ne_last u0 huB hnt hng
      have hv_sp : satPartnerP φ x β v0 = u0 := satPartnerP_invol hholds u0
      have hvs : μa.val (Sum.inl v0) = Sum.inl v0 := by
        rcases (hdonea v0 hvB hv_nt hv_ng).2 with h | h
        · exact h
        · exfalso
          rw [hv_sp] at h
          have hback := congrArg μa.val h
          rw [μa.property, hus] at hback
          exact hne_sp (Sum.inl.inj hback)
      have hadj : (deg3kPi2Graph φ hk1).Adj (Sum.inl u0) (Sum.inl v0) := satPartnerP_adj hk1 hne_sp
      have hru := rank_add_k_le_self_of_isActiveB hk huB hadj
      have hrv := rank_add_k_le_self_of_isActiveB hk hvB ((deg3kPi2Graph φ hk1).symm hadj)
      have hbp : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μa (Sum.inl u0) (Sum.inl v0) :=
        ⟨hadj, (by rw [hus]; exact fun h => hne_sp (Sum.inl.inj h).symm),
         (by rw [hus]; exact hru), (by rw [hvs]; exact hrv)⟩
      let μb := blockingMove μa ((deg3kPi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep : ∀ w : NonPad3kPi2 φ, w ≠ u0 → w ≠ v0 → μb.val (Sum.inl w) = μa.val (Sum.inl w) := fun w h1 h2 =>
        bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
          (by rw [hus]; exact fun h => h1 (Sum.inl.inj h)) (by rw [hvs]; exact fun h => h2 (Sum.inl.inj h))
      have hne_nonB : ∀ w : NonPad3kPi2 φ, isActiveBVert x w = false → w ≠ u0 ∧ w ≠ v0 := fun w hw =>
        ⟨(fun h => by rw [h, huB] at hw; cases hw), (fun h => by rw [h, hvB] at hw; cases hw)⟩
      refine ⟨μb, hra.tail ⟨hacca, _, _, hbp, rfl⟩,
        padsLockedP_of_bm_nonpad hk1 hpada _ _ hbp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro pv
        have hnp : isActiveBVert x (Sum.inr (pv, .p)) = false := by
          cases hxv : x pv <;> simp [isActiveBVert, pinFreeNode, hxv]
        exact (hkeep _ (hne_nonB _ hnp).1 (hne_nonB _ hnp).2).trans (hpina pv)
      · intro i
        exact (hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans (hcha i)
      · rcases hpa with ⟨p1, p2, p3, p4⟩
        exact ⟨(hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans p1,
               (hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans p2,
               (hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans p3,
               (hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans p4⟩
      · exact (hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans hinva
      · exact (hkeep _ hng.symm hv_ng.symm).trans htga
      · intro u hu h1 h2
        by_cases hu_u0 : u = u0
        · rw [hu_u0]; exact ⟨fun _ => bm_val_left _ _, Or.inr (bm_val_left _ _)⟩
        · by_cases hu_v0 : u = v0
          · rw [hu_v0, hv_sp]; exact ⟨fun _ => bm_val_right _ _, Or.inr (bm_val_right _ _)⟩
          · rw [hkeep u hu_u0 hu_v0]
            have hne_n : (eNP u).val ≠ n := fun h => hu_u0 (by
              have hf : eNP u = ⟨n, hn⟩ := Fin.ext h
              have := congrArg eNP.symm hf; rwa [eNP.symm_apply_apply] at this)
            exact ⟨fun hlt => (hdonea u hu h1 h2).1 (by omega), (hdonea u hu h1 h2).2⟩
    · refine ⟨μa, hra, hpada, hpina, hcha, hpa, hinva, htga, ?_⟩
      intro u hu h1 h2
      refine ⟨fun hlt => ?_, (hdonea u hu h1 h2).2⟩
      by_cases hu_u0 : u = u0
      · rw [hu_u0]
        by_cases hsp : satPartnerP φ x β u0 = u0
        · rw [hsp]; rcases (hdonea u0 (hu_u0 ▸ hu) (hu_u0 ▸ h1) (hu_u0 ▸ h2)).2 with h | h <;> simpa [hsp] using h
        · rcases (hdonea u0 (hu_u0 ▸ hu) (hu_u0 ▸ h1) (hu_u0 ▸ h2)).2 with h | h
          · exfalso; exact hfire ⟨hu_u0 ▸ hu, hu_u0 ▸ h1, hu_u0 ▸ h2, hsp, h⟩
          · exact h
      · have hne_n : (eNP u).val ≠ n := fun h => hu_u0 (by
          have hf : eNP u = ⟨n, hn⟩ := Fin.ext h
          have := congrArg eNP.symm hf; rwa [eNP.symm_apply_apply] at this)
        exact (hdonea u hu h1 h2).1 (by omega)

private def isSafeBP (φ : QFormula) (x : Fin φ.numX → Bool) (β : DROcc (qToDR φ) → Bool) :
    NonPad3kPi2 φ → Bool
  | Sum.inl (.a0 y) => β y
  | Sum.inl (.b0 _) => true
  | Sum.inl (.a1 y) => β y
  | Sum.inl (.b1 y) => !β y
  | Sum.inl (.a2 y) => β y
  | Sum.inl (.b2 _) => true
  | Sum.inl (.c2 _) => true
  | Sum.inl (.p1 _) => true
  | Sum.inl (.q1 y) => !β y
  | Sum.inl (.p2 _) => true
  | Sum.inl (.q2 y) => !β y
  | Sum.inl (.s0 _) => true
  | Sum.inl (.s1 cl) => slotTrue1P φ β cl || slotTrue0P φ x β cl
  | Sum.inl (.mA cl) => !(slotTrue0P φ x β cl && slotTrue1P φ β cl)
  | Sum.inl (.gA cl) => !(slotTrue0P φ x β cl || slotTrue1P φ β cl)
  | Sum.inl (.sA _) => true
  | Sum.inl (.s2 _) => true
  | Sum.inl (.mB c) => !(slotTrue2P φ β c && (slotTrue0P φ x β (Sum.inl c) || slotTrue1P φ β (Sum.inl c)))
  | Sum.inl (.gB _) => false
  | Sum.inl (.e _) => true
  | Sum.inl (.tg _) => false
  | Sum.inl (.tout _) => true
  | Sum.inr _ => true
  | _ => false

private theorem no_bp_of_isSafeBP {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool}
    {μ : Matching (Deg3kPi2V φ k)}
    (hμB : ∀ u : NonPad3kPi2 φ, isActiveBVert x u = true →
      μ.val (Sum.inl u) = Sum.inl (satPartnerP φ x (mkBeta φ x y) u))
    {u v : NonPad3kPi2 φ} (huB : isActiveBVert x u = true) (hvB : isActiveBVert x v = true)
    (hsafe : isSafeBP φ x (mkBeta φ x y) u = true) :
    ¬ IsKBlockingPair (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ (Sum.inl u) (Sum.inl v) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  set β := mkBeta φ x y
  have hpin_true : ∀ o : DROcc (qToDR φ), isPinOcc φ o → β o = true :=
    mkBeta_pinOcc_true φ x y
  intro hbp
  have hpos := rank_pos_p φ hk1 hbp.1
  have hge := hbp.2.2.1
  rw [hμB u huB] at hge
  have grp1 : (deg3kPi2Profile φ hk1).rank (Sum.inl u) (Sum.inl (satPartnerP φ x β u)) ≤ 2 → False :=
    fun hle => by omega
  have grp2 : ∀ (t : Target3k (qToDR φ)), u = Sum.inl (targetToNonPad t) →
      (deg3kPi2Profile φ hk1).rank (Sum.inl u) (Sum.inl (satPartnerP φ x β u)) ≤ k + 2 → False := by
    intro t ht hle
    subst ht
    obtain ⟨v1, rfl, _⟩ := base_mem_of_adj_s4 hk1 (target_pref_unchanged φ hk1 t) hbp.1
    have hv_ne_cln : v1 ≠ clnOf t := by
      intro heq; rw [heq, clnOf] at hvB; simp [isActiveBVert, isBVert3kP] at hvB
    have htr := (target_ranks_p φ hk t).2 v1 hv_ne_cln (Or.inr hbp.1)
    change k + 1 ≤ (deg3kPi2Profile φ hk1).rank (Sum.inl (Sum.inl (targetToNonPad t))) (Sum.inl (Sum.inl v1)) at htr
    omega
  have rk_t_n1 : ∀ (x1 c n1 n2 : NonPad3k (qToDR φ)),
      deg3kPi2Pref φ k hk1 (mkBase x1) =
        (deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 x1)).map embedBase →
      deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 x1) =
        [mkN3 c] ++ priv3 (some x1) (q1Idx k) ++ [mkN3 n1, mkN3 n2] ++ priv3 (some x1) (q2Idx k) →
      (deg3kPi2Profile φ hk1).rank (mkBase x1) (mkBase n1) ≤ k + 2 ∧
      (deg3kPi2Profile φ hk1).rank (mkBase x1) (mkBase n2) ≤ k + 2 := by
    intro x1 c n1 n2 hunch hp
    constructor
    · have hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 x1) =
          ([mkN3 c] ++ priv3 (some x1) (q1Idx k)) ++ mkN3 n1 :: (mkN3 n2 :: priv3 (some x1) (q2Idx k)) := by
        simpa [List.append_assoc] using hp
      rw [rank_base_split φ hk1 hunch hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, priv3, List.length_map,
        length_q1Idx hk]; omega
    · have hsp : deg3kPref (qToDR φ) (qToDR_clauses_pos φ) k hk1 (mkN3 x1) =
          ([mkN3 c] ++ priv3 (some x1) (q1Idx k) ++ [mkN3 n1]) ++ mkN3 n2 :: priv3 (some x1) (q2Idx k) := by
        simpa [List.append_assoc] using hp
      rw [rank_base_split φ hk1 hunch hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, priv3, List.length_map,
        length_q1Idx hk]; omega
  rcases u with u1 | ⟨pv, pnd⟩
  · cases u1 with
    | a0 o =>
      simp only [isSafeBP] at hsafe
      apply grp1; simp only [satPartnerP, hsafe, ↓reduceIte]
      rw [rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
    | b0 o =>
      apply grp2 (.b0 o) rfl
      have hr := rk_t_n1 (.b0 o) (clnOf (.b0 o)) (.a0 o) (.a1 o) rfl (by simp [deg3kPref, List.append_assoc])
      cases hb : β o <;> simp only [satPartnerP, hb, Bool.false_eq_true, ↓reduceIte]
      · exact hr.2
      · exact hr.1
    | a1 o =>
      simp only [isSafeBP] at hsafe
      apply grp1; simp only [satPartnerP, hsafe, ↓reduceIte]
      rw [rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
    | b1 o =>
      simp only [isSafeBP, Bool.not_eq_true'] at hsafe
      apply grp2 (.b1 o) rfl
      have hr := rk_t_n1 (.b1 o) (clnOf (.b1 o)) (.a1 o) (.a2 o) rfl (by simp [deg3kPref, List.append_assoc])
      simp only [satPartnerP, hsafe, Bool.false_eq_true, ↓reduceIte]; exact hr.2
    | a2 o =>
      simp only [isSafeBP] at hsafe
      apply grp1; simp only [satPartnerP, hsafe, ↓reduceIte]
      rw [rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
    | b2 o =>
      apply grp2 (.b2 o) rfl
      have hr := rk_t_n1 (.b2 o) (clnOf (.b2 o)) (.a2 o) (.c2 o) rfl (by simp [deg3kPref, List.append_assoc])
      exact hr.2
    | c2 o =>
      apply grp1; simp only [satPartnerP]
      rw [rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref]; rfl)]; omega
    | p1 o =>
      apply grp2 (.p1 o) rfl
      have hr := rk_t_n1 (.p1 o) (clnOf (.p1 o)) (.a1 o) (.q1 o) rfl (by simp [deg3kPref, List.append_assoc])
      cases hb : β o <;> simp only [satPartnerP, hb, Bool.false_eq_true, ↓reduceIte]
      · exact hr.2
      · exact hr.1
    | q1 o =>
      simp only [isSafeBP, Bool.not_eq_true'] at hsafe
      have hnp : ¬ isPinOcc φ o := fun hp => by have := hpin_true o hp; rw [hsafe] at this; cases this
      apply grp1; simp only [satPartnerP, hnp, hsafe, Bool.false_eq_true, ↓reduceIte]
      rw [rk_base_eq_1 φ hk1 (by simp [deg3kPi2Pref, hnp]) (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
    | p2 o =>
      apply grp2 (.p2 o) rfl
      have hr := rk_t_n1 (.p2 o) (clnOf (.p2 o)) (.a2 o) (.q2 o) rfl (by simp [deg3kPref, List.append_assoc])
      cases hb : β o <;> simp only [satPartnerP, hb, Bool.false_eq_true, ↓reduceIte]
      · exact hr.2
      · exact hr.1
    | q2 o =>
      simp only [isSafeBP, Bool.not_eq_true'] at hsafe
      apply grp1; simp only [satPartnerP, hsafe, Bool.false_eq_true, ↓reduceIte]
      rw [rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
    | s0 cl =>
      apply grp1
      cases cl with
      | inl c =>
        by_cases hc : c.val < 2 * φ.numX
        · cases h0 : slotTrue0P φ x β (Sum.inl c) <;>
            simp only [satPartnerP, h0, hc, dite_true, Bool.false_eq_true, ↓reduceIte]
          · rw [rank_of_split φ hk1 (pre := [mkPin ⟨c.val / 2, by omega⟩ (if c.val % 2 = 0 then .t else .f)])
              (post := privP (some (Sum.inl (.s0 (Sum.inl c)))) (q1Idx k) ++ [mkBase (.gA (Sum.inl c))] ++
                       privP (some (Sum.inl (.s0 (Sum.inl c)))) (q2Idx k))
              (by simp [deg3kPi2Pref, mkBase, hc, List.append_assoc])]; simp
          · rw [rank_of_split φ hk1 (pre := [])
              (post := mkBase (.mA (Sum.inl c)) ::
                (privP (some (Sum.inl (.s0 (Sum.inl c)))) (q1Idx k) ++
                 mkBase (.gA (Sum.inl c)) :: privP (some (Sum.inl (.s0 (Sum.inl c)))) (q2Idx k)))
              (by simp [deg3kPi2Pref, mkBase, hc, List.append_assoc])]; simp
        · cases h0 : slotTrue0P φ x β (Sum.inl c) <;>
            simp only [satPartnerP, h0, hc, dite_false, Bool.false_eq_true, ↓reduceIte]
          · rw [rk_base_eq_2 φ hk1 (by simp [deg3kPi2Pref, hc]) (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
          · rw [rk_base_eq_1 φ hk1 (by simp [deg3kPi2Pref, hc]) (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
      | inr o =>
        cases h0 : slotTrue0P φ x β (Sum.inr o) <;> simp only [satPartnerP, h0, Bool.false_eq_true, ↓reduceIte]
        · rw [rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
        · rw [rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
    | s1 cl =>
      apply grp1
      simp only [isSafeBP, Bool.or_eq_true] at hsafe
      cases h1 : slotTrue1P φ β cl
      · have h0 : slotTrue0P φ x β cl = true := by rcases hsafe with h | h; rw [h1] at h; cases h; exact h
        simp only [satPartnerP, h1, h0, Bool.false_eq_true, ↓reduceIte]
        rw [rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
      · simp only [satPartnerP, h1, ↓reduceIte]
        rw [rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
    | mA cl =>
      apply grp2 (.mA cl) rfl
      have hr := rk_t_n1 (.mA cl) (clnOf (.mA cl)) (.s0 cl) (.s1 cl) rfl (by simp [deg3kPref, List.append_assoc])
      cases h0 : slotTrue0P φ x β cl <;> cases h1 : slotTrue1P φ β cl
      · simp only [satPartnerP, h0, Bool.not_false, ↓reduceIte]; exact hr.1
      · simp only [satPartnerP, h0, Bool.not_false, ↓reduceIte]; exact hr.1
      · simp only [satPartnerP, h0, h1, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact hr.2
      · simp [isSafeBP, h0, h1] at hsafe
    | gA cl =>
      apply grp1
      simp only [isSafeBP, Bool.not_eq_true', Bool.or_eq_false_iff] at hsafe
      simp only [satPartnerP, hsafe.1, hsafe.2, Bool.not_false, Bool.and_self, ↓reduceIte]
      rw [rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
    | sA c =>
      apply grp1
      cases h01 : (slotTrue0P φ x β (Sum.inl c) || slotTrue1P φ β (Sum.inl c)) <;>
        simp only [satPartnerP, h01, Bool.false_eq_true, ↓reduceIte]
      · rw [rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
      · rw [rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
    | s2 c =>
      apply grp1
      cases h2c : slotTrue2P φ β c <;> simp only [satPartnerP, h2c, Bool.false_eq_true, ↓reduceIte]
      · rw [rk_base_eq_2 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
      · rw [rk_base_eq_1 φ hk1 rfl (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
    | mB c =>
      apply grp2 (.mB c) rfl
      have hr := rk_t_n1 (.mB c) (clnOf (.mB c)) (.sA c) (.s2 c) rfl (by simp [deg3kPref, List.append_assoc])
      cases h01 : (slotTrue0P φ x β (Sum.inl c) || slotTrue1P φ β (Sum.inl c)) <;> cases h2c : slotTrue2P φ β c
      · simp only [satPartnerP, h01, Bool.not_false, ↓reduceIte]; exact hr.1
      · simp only [satPartnerP, h01, Bool.not_false, ↓reduceIte]; exact hr.1
      · simp only [satPartnerP, h01, h2c, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact hr.2
      · simp [isSafeBP, h01, h2c] at hsafe
    | e cl =>
      apply grp2 (.e cl) rfl
      have hr := rk_t_n1 (.e cl) (clnOf (.e cl)) (parentE3k (qToDR φ) (qToDR_clauses_pos φ) cl) (gOut3k cl)
        rfl (by simp [deg3kPref, List.append_assoc])
      exact hr.2
    | tout t =>
      apply grp2 (.tout t) rfl
      by_cases hlt : t.val + 1 < numGates (qToDR φ)
      · have hr := rk_t_n1 (.tout t) (clnOf (.tout t)) (.tg ⟨t.val + 1, hlt⟩) (.tg t)
          rfl (by simp [deg3kPref, hlt, List.append_assoc])
        exact hr.2
      · have hr := rk_t_n1 (.tout t) (clnOf (.tout t)) (.tg t) .inv
          rfl (by simp [deg3kPref, hlt, List.append_assoc])
        exact hr.1
    | gB _ | tg _ | inv | cyc _ | trig _ | cy _ | cx _ => simp [isSafeBP] at hsafe
  · have hpnd : pnd = pinFreeNode (x pv) := by simpa [isActiveBVert] using huB
    subst hpnd
    have hmem : Sum.inl v ∈ deg3kPi2Pref φ k hk1 (mkPin pv (pinFreeNode (x pv))) := hbp.1
    cases hxv : x pv
    · simp only [pinFreeNode, hxv] at hmem
      simp [deg3kPi2Pref, privP, mkPin, mkBase] at hmem
      rcases hmem with rfl | rfl
      · simp [isActiveBVert, pinFreeNode, hxv] at hvB
      · have hmu := hμB (Sum.inr (pv, pinFreeNode (x pv))) huB
        simp [pinFreeNode, hxv, satPartnerP] at hmu
        have hbp_ne := hbp.2.1
        simp [pinFreeNode, hxv] at hbp_ne
        exact hbp_ne hmu
    · simp only [pinFreeNode, hxv] at hmem
      simp [deg3kPi2Pref, privP, mkPin, mkBase] at hmem
      rcases hmem with rfl | rfl
      · simp [isActiveBVert, pinFreeNode, hxv] at hvB
      · have hmu := hμB (Sum.inr (pv, pinFreeNode (x pv))) huB
        simp only [pinFreeNode, hxv, satPartnerP, ↓reduceIte] at hmu
        have hbp_ne := hbp.2.1
        simp only [pinFreeNode, hxv] at hbp_ne
        exact hbp_ne hmu

private theorem edge_B_has_safe_p {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {x : Fin φ.numX → Bool} {β : DROcc (qToDR φ) → Bool}
    {u v : NonPad3kPi2 φ} (huB : isActiveBVert x u = true) (hvB : isActiveBVert x v = true)
    (hadj : (deg3kPi2Graph φ hk).Adj (Sum.inl u) (Sum.inl v)) :
    isSafeBP φ x β u = true ∨ isSafeBP φ x β v = true := by
  by_cases hu : isSafeBP φ x β u = true
  · exact Or.inl hu
  · right
    have huF : isSafeBP φ x β u = false := Bool.eq_false_iff.mpr hu
    rcases u with u1 | ⟨pv, pnd⟩
    · cases u1 with
      | a0 o =>
        simp only [isSafeBP] at huF
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with h | h
        · rw [Sum.inl.inj h]; rfl
        · rw [Sum.inl.inj h]
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ) o
          · simp [negActSlot, hs, slotVert3k, isSafeBP, slotTrue1P,
              Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, huF]
          · simp [negActSlot, hs, slotVert3k, isSafeBP]
      | a1 o =>
        simp only [isSafeBP] at huF
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with (h | h) | h <;> (rw [Sum.inl.inj h]; simp [isSafeBP, huF])
      | b1 o =>
        simp only [isSafeBP, Bool.not_eq_false'] at huF
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with h | h | h
        · exfalso; rw [Sum.inl.inj h, clnOf] at hvB; simp [isActiveBVert, isBVert3kP] at hvB
        · rw [Sum.inl.inj h]; simp [isSafeBP, huF]
        · rw [Sum.inl.inj h]; simp [isSafeBP, huF]
      | a2 o =>
        simp only [isSafeBP] at huF
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with (h | h) | h <;> (rw [Sum.inl.inj h]; simp [isSafeBP, huF])
      | q1 o =>
        simp only [isSafeBP, Bool.not_eq_false'] at huF
        by_cases hpo : isPinOcc φ o
        · have hmem : Sum.inl v ∈ deg3kPi2Pref φ k hk (mkBase (.q1 o)) := hadj
          have hnpP : ∀ (l : List (LocalPad k)),
              (Sum.inl v : Deg3kPi2V φ k) ∉ privP (some (Sum.inl (.q1 o))) l := by
            intro l hm'; simp only [privP, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
          simp only [deg3kPi2Pref, mkBase, hpo, ite_true, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, hnpP] at hmem
          rw [Sum.inl.inj hmem]; rfl
        · obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk (by simp [deg3kPi2Pref, hpo]) hadj
          simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
          rcases hmem with h | h
          · rw [Sum.inl.inj h]; rfl
          · rw [Sum.inl.inj h]
            rcases o with ⟨c, j⟩
            fin_cases j
            · simp [posActSlot0, slotVert3k, isSafeBP]
            · simp [posActSlot0, slotVert3k, isSafeBP, slotTrue1P]; left; exact huF
            · simp [posActSlot0, slotVert3k, isSafeBP]
      | q2 o =>
        simp only [isSafeBP, Bool.not_eq_false'] at huF
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with h | h
        · rw [Sum.inl.inj h]; rfl
        · rw [Sum.inl.inj h]
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ) o
          · simp [posActSlot1, hs, slotVert3k, isSafeBP]
          · simp [posActSlot1, hs, slotVert3k, isSafeBP, slotTrue1P,
              Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, huF]
      | s1 cl =>
        simp only [isSafeBP, Bool.or_eq_false_iff] at huF
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with (h | h) | h
        · rw [Sum.inl.inj h]
          cases cl with
          | inl c => simp [port3k1, isSafeBP]; simpa [slotTrue1P] using huF.1
          | inr o =>
            dsimp [port3k1]
            have hny : β (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) ≠
                Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ)
                  (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) := by
              intro heq; have : slotTrue1P φ β (Sum.inr o) = true := by simp [slotTrue1P, heq]
              rw [huF.1] at this; cases this
            cases hs : Roommates.Complexity.DegreeRestrictions.signOf (qToDR φ)
                (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o)
            · rw [hs] at hny
              have hbt : β (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) = true := by
                cases hb : β (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) <;> simp_all
              simp [isSafeBP, hbt]
            · rw [hs] at hny
              have hbf : β (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) = false := by
                cases hb : β (Roommates.Complexity.DegreeRestrictions.nextOcc (qToDR φ) o) <;> simp_all
              simp [isSafeBP, hbf]
        · rw [Sum.inl.inj h]; simp [isSafeBP, huF.1, huF.2]
        · rw [Sum.inl.inj h]; simp [isSafeBP, huF.1, huF.2]
      | mA cl =>
        simp only [isSafeBP, Bool.not_eq_false', Bool.and_eq_true] at huF
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with h | h | h
        · exfalso; rw [Sum.inl.inj h, clnOf] at hvB; simp [isActiveBVert, isBVert3kP] at hvB
        · rw [Sum.inl.inj h]; rfl
        · rw [Sum.inl.inj h]; simp [isSafeBP, huF.1, huF.2]
      | gA cl =>
        simp only [isSafeBP, Bool.not_eq_false'] at huF
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with (h | h) | h
        · rw [Sum.inl.inj h]; rfl
        · rw [Sum.inl.inj h]; simp only [isSafeBP]; rcases Bool.or_eq_true _ _ |>.mp huF with h0 | h1
          · simp [h0]
          · simp [h1]
        · rw [Sum.inl.inj h]; cases cl <;> rfl
      | mB c =>
        simp only [isSafeBP, Bool.not_eq_false', Bool.and_eq_true] at huF
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with h | h | h
        · exfalso; rw [Sum.inl.inj h, clnOf] at hvB; simp [isActiveBVert, isBVert3kP] at hvB
        · rw [Sum.inl.inj h]; rfl
        · rw [Sum.inl.inj h]; rfl
      | gB c =>
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with (h | h) | h <;> (rw [Sum.inl.inj h]; rfl)
      | tg t =>
        obtain ⟨v1, rfl, hmem⟩ := base_mem_of_adj_s4 hk rfl hadj
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with (h | h) | h
        · rw [Sum.inl.inj h]; unfold chainOut3k; split_ifs <;> rfl
        · rw [Sum.inl.inj h]; rfl
        · rw [Sum.inl.inj h]; rfl
      | b0 _ | b2 _ | c2 _ | p1 _ | p2 _ | s0 _ | sA _ | s2 _ | e _ | tout _ =>
        simp [isSafeBP] at huF
      | inv | cyc _ | trig _ | cy _ | cx _ => simp [isActiveBVert, isBVert3kP] at huB
    · simp [isSafeBP] at huF

private theorem satPartnerP_no_bp_B {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool}
    {μ : Matching (Deg3kPi2V φ k)}
    (hμB : ∀ u : NonPad3kPi2 φ, isActiveBVert x u = true →
      μ.val (Sum.inl u) = Sum.inl (satPartnerP φ x (mkBeta φ x y) u))
    (u v : NonPad3kPi2 φ) (huB : isActiveBVert x u = true) (hvB : isActiveBVert x v = true) :
    ¬ IsKBlockingPair (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ (Sum.inl u) (Sum.inl v) := by
  intro hbp
  rcases edge_B_has_safe_p (Nat.le_of_succ_le hk) (x := x) (β := mkBeta φ x y) huB hvB hbp.1 with hu | hv
  · exact no_bp_of_isSafeBP hk hμB huB hvB hu hbp
  · exact no_bp_of_isSafeBP hk hμB hvB huB hv (bp_symm_p (Nat.le_of_succ_le hk) hbp)

private theorem stage4_close_and_verify_p {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool}
    {μ₀ : Matching (Deg3kPi2V φ k)}
    (hacc₀ : IsAcceptable (deg3kPi2Graph φ (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLockedP (Nat.le_of_succ_le hk) μ₀)
    (hpin₀ : PinLocked x μ₀)
    (hch₀ : ChainClosedP μ₀) (hp₀ : ActiveStateP μ₀)
    (hinv₀ : μ₀.val (mkBase .inv) = mkBase (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)))
    (htg₀ : μ₀.val (mkBase (tgLast3k (qToDR φ) (qToDR_clauses_pos φ))) =
      mkBase (tgLast3k (qToDR φ) (qToDR_clauses_pos φ)))
    (hB₀ : ∀ u : NonPad3kPi2 φ, isActiveBVert x u = true →
      u ≠ Sum.inl (toutLast3k (qToDR φ) (qToDR_clauses_pos φ)) →
      u ≠ Sum.inl (tgLast3k (qToDR φ) (qToDR_clauses_pos φ)) →
      μ₀.val (Sum.inl u) = Sum.inl (satPartnerP φ x (mkBeta φ x y) u)) :
    ∃ μ₄ : Matching (Deg3kPi2V φ k),
      KReachable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₀ μ₄ ∧
      IsKStable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ₄ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hm := qToDR_clauses_pos φ
  let β := mkBeta φ x y
  have htlast_inv : μ₀.val (mkBase (toutLast3k (qToDR φ) hm)) = mkBase .inv := by
    have := congrArg μ₀.val hinv₀; rw [μ₀.property] at this; exact this.symm
  -- Step 1: clear `toutLast3k` (and free `inv`) via the last reset-chain target.
  let jlast : Fin (numTargets (qToDR φ)) := ⟨numTargets (qToDR φ) - 1, by dsimp [numTargets]; omega⟩
  obtain ⟨μ2, hr2, hpad2, hch2, hp2, htl2', hinv2', hkeep2', hkeep2pin⟩ :=
    clear_target_p hk hacc₀ hpad₀ hch₀ hp₀ jlast
  have hlast : targetToNonPad (finToTarget (qToDR φ) jlast) = toutLast3k (qToDR φ) hm := finToTarget_last_p φ
  rw [hlast] at htl2' hinv2' hkeep2'
  rw [htlast_inv] at hinv2' hkeep2'
  have hacc2 := kReachable_isAcceptable_p hacc₀ hr2
  have htg2 : μ2.val (mkBase (tgLast3k (qToDR φ) hm)) = mkBase (tgLast3k (qToDR φ) hm) := by
    rw [hkeep2' (tgLast3k (qToDR φ) hm) (by simp [tgLast3k, toutLast3k]) (by simp [tgLast3k]), htg₀]
  -- Step 2: pair `(tgLast3k, toutLast3k)`.
  have hsat_tg : satPartnerP φ x β (Sum.inl (tgLast3k (qToDR φ) hm)) = Sum.inl (toutLast3k (qToDR φ) hm) := rfl
  have hsat_tl : satPartnerP φ x β (Sum.inl (toutLast3k (qToDR φ) hm)) = Sum.inl (tgLast3k (qToDR φ) hm) := by
    simp [satPartnerP, toutLast3k, tgLast3k]
  have hadj_last : (deg3kPi2Graph φ hk1).Adj (mkBase (tgLast3k (qToDR φ) hm)) (mkBase (toutLast3k (qToDR φ) hm)) := by
    simpa [hsat_tg] using satPartnerP_adj hk1 (x := x) (β := β) (u := Sum.inl (tgLast3k (qToDR φ) hm))
      (by simp [satPartnerP, tgLast3k])
  have hbp_last : IsKBlockingPair (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ2
      (mkBase (tgLast3k (qToDR φ) hm)) (mkBase (toutLast3k (qToDR φ) hm)) :=
    ⟨hadj_last, by rw [htg2]; simp [tgLast3k, toutLast3k],
     by rw [htg2]; exact rank_add_k_le_self_of_isActiveB hk (x := x) (u := Sum.inl (tgLast3k (qToDR φ) hm))
          (by simp [isActiveBVert, isBVert3kP, tgLast3k]) hadj_last,
     by rw [htl2']; exact rank_add_k_le_self_of_isActiveB hk (x := x) (u := Sum.inl (toutLast3k (qToDR φ) hm))
          (by simp [isActiveBVert, isBVert3kP, toutLast3k]) ((deg3kPi2Graph φ hk1).symm hadj_last)⟩
  let μ3 := blockingMove μ2 ((deg3kPi2Graph φ hk1).ne_of_adj hbp_last.1) hbp_last.2.1
  have hr3 : KReachable (deg3kPi2Graph φ hk1) (deg3kPi2Profile φ hk1).rank k μ2 μ3 :=
    Relation.ReflTransGen.single ⟨hacc2, _, _, hbp_last, rfl⟩
  have hacc3 := kReachable_isAcceptable_p hacc2 hr3
  have hpad3 := padsLockedP_of_bm_nonpad hk1 hpad2 _ _ hbp_last
  have hkeep3 : ∀ w : NonPad3kPi2 φ, w ≠ Sum.inl (tgLast3k (qToDR φ) hm) → w ≠ Sum.inl (toutLast3k (qToDR φ) hm) →
      μ3.val (Sum.inl w) = μ2.val (Sum.inl w) := fun w h1 h2 =>
    bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
      (by rw [htg2]; exact fun h => h1 (Sum.inl.inj h))
      (by rw [htl2']; exact fun h => h2 (Sum.inl.inj h))
  have hch3 : ChainClosedP μ3 := fun j => by
    rw [hkeep3 (Sum.inl (.cy j)) (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hch2 j
  have hp3 : ActiveStateP μ3 :=
    ⟨by rw [hkeep3 _ (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hp2.1,
     by rw [hkeep3 _ (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hp2.2.1,
     by rw [hkeep3 _ (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hp2.2.2.1,
     by rw [hkeep3 _ (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hp2.2.2.2⟩
  have hinv3_ne : μ3.val (mkBase .inv) ≠ mkBase (toutLast3k (qToDR φ) hm) := by
    rw [hkeep3 (Sum.inl .inv) (by simp [tgLast3k]) (by simp [toutLast3k]), hinv2']; simp [toutLast3k]
  have hB3 : ∀ u : NonPad3kPi2 φ, isActiveBVert x u = true → μ3.val (Sum.inl u) = Sum.inl (satPartnerP φ x β u) := by
    intro u huB
    by_cases h1 : u = Sum.inl (tgLast3k (qToDR φ) hm)
    · subst h1; rw [hsat_tg]; exact bm_val_left _ _
    · by_cases h2 : u = Sum.inl (toutLast3k (qToDR φ) hm)
      · subst h2; rw [hsat_tl]; exact bm_val_right _ _
      · rw [hkeep3 u h1 h2]
        rcases u with u1 | z
        · have hne_inv : (mkBase u1 : Deg3kPi2V φ k) ≠ mkBase .inv := by
            intro heq; rw [Sum.inl.inj (Sum.inl.inj heq)] at huB; simp [isActiveBVert, isBVert3kP] at huB
          rw [hkeep2' u1 (fun h => h2 (congrArg Sum.inl h)) hne_inv, hB₀ (Sum.inl u1) huB h2 h1]
        · rw [hkeep2pin z, hB₀ (Sum.inr z) huB h2 h1]
  -- Step 3: close 3-cycle and inverter into `QuietStateP` without touching `B`.
  obtain ⟨μ4, hr4, hpad4, hch4, hq4, hkeep4⟩ :=
    stage2b_finish_free_p hk hacc3 hpad3 hch3 hp3.1 hp3.2.1 hinv3_ne
  have hacc4 := kReachable_isAcceptable_p hacc3 hr4
  have hpin4 : PinLocked x μ4 := deg3kPi2_pin_locked hk hpin₀ (hr2.trans (hr3.trans hr4))
  have hB4 : ∀ u : NonPad3kPi2 φ, isActiveBVert x u = true → μ4.val (Sum.inl u) = Sum.inl (satPartnerP φ x β u) := by
    intro u huB
    rcases u with u1 | ⟨pv, pnd⟩
    · have hnc : ∀ i, u1 ≠ .cyc i := fun i heq => by rw [heq] at huB; simp [isActiveBVert, isBVert3kP] at huB
      have hni : u1 ≠ .inv := fun heq => by rw [heq] at huB; simp [isActiveBVert, isBVert3kP] at huB
      rw [hkeep4 u1 hnc hni, hB3 (Sum.inl u1) huB]
    · have hpnd : pnd = pinFreeNode (x pv) := by simpa [isActiveBVert] using huB
      subst hpnd
      have hs0_eq : μ4.val (mkBase (.s0 (Sum.inl (pinFreeCl φ x pv)))) = mkPin pv (pinFreeNode (x pv)) := by
        rw [hkeep4 _ (fun _ h => by cases h) (by intro h; cases h), hB3 _ rfl]
        cases hxv : x pv
        · have hlt : (pinPosCl φ pv).val < 2 * φ.numX := by simp [pinPosCl]
          have hmod : (pinPosCl φ pv).val % 2 = 0 := by simp [pinPosCl]
          have hdiv : (⟨(pinPosCl φ pv).val / 2, by omega⟩ : Fin φ.numX) = pv := by ext; simp [pinPosCl]
          simp [pinFreeCl, pinFreeNode, satPartnerP, slotTrue0P, hxv, hlt, hmod, hdiv, mkPin]
        · have hlt : (pinNegCl φ pv).val < 2 * φ.numX := by simp [pinNegCl]; omega
          have hmod : (pinNegCl φ pv).val % 2 ≠ 0 := by simp [pinNegCl]
          have hdiv : (⟨(pinNegCl φ pv).val / 2, by omega⟩ : Fin φ.numX) = pv := by
            ext; simp [pinNegCl]; omega
          simp [pinFreeCl, pinFreeNode, satPartnerP, slotTrue0P, hxv, hlt, hmod, hdiv, mkPin]
      have hback := congrArg μ4.val hs0_eq
      rw [μ4.property] at hback
      rw [← hback]
      cases hxv : x pv <;> simp [pinFreeNode, pinFreeCl, satPartnerP, hxv, mkBase]
  have htl4 : μ4.val (mkBase (toutLast3k (qToDR φ) hm)) = mkBase (tgLast3k (qToDR φ) hm) := by
    rw [hB4 (Sum.inl (toutLast3k (qToDR φ) hm)) (by simp [isActiveBVert, isBVert3kP, toutLast3k]), hsat_tl]
  exact ⟨μ4, hr2.trans (hr3.trans hr4),
    isKStable_of_quiet_and_B_stable_p hk hacc4 hpad4 hpin4 hch4 hq4 htl4
      (satPartnerP_no_bp_B hk hB4)⟩

private theorem weakConverges_deg3kPi2_of_forallExists {φ : QFormula} {k : ℕ} (hk : 2 ≤ k)
    (hfe : φ.ForallExists) :
    WeakConverges (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
      (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k := by
  intro μ₀ hacc₀
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  obtain ⟨μ1, hr1, hpad1⟩ := stage1_lock_all_pads hk1 hacc₀
  have hacc1 := kReachable_isAcceptable_p hacc₀ hr1
  obtain ⟨μ1b, x, hr1b, hpad1b, hpin1b⟩ := stage1b_lock_pins hk hacc1 hpad1
  have hacc1b := kReachable_isAcceptable_p hacc1 hr1b
  obtain ⟨y, hholds⟩ := hfe x
  obtain ⟨μ2, hr2, hpad2, hch2⟩ := stage2a_close_chain_p hk hacc1b hpad1b
  have hacc2 := kReachable_isAcceptable_p hacc1b hr2
  have hpin2 := deg3kPi2_pin_locked hk hpin1b hr2
  rcases stage2b_to_active_or_stable_p hk hacc2 hpad2 hpin2 hch2 with
    ⟨ν, hr3, hst⟩ | ⟨μ3, hr3, hpad3, hpin3, hch3, hp3, hinv3⟩
  · exact ⟨ν, hr1.trans (hr1b.trans (hr2.trans hr3)), hst⟩
  · have hacc3 := kReachable_isAcceptable_p hacc2 hr3
    obtain ⟨μ4, hr4, hpad4, hpin4, hch4, hp4, hinv4, hemptyB4, hemptyPin4⟩ :=
      stage3_empty_B_p hk hacc3 hpad3 hpin3 hch3 hp3 hinv3
    have hacc4 := kReachable_isAcceptable_p hacc3 hr4
    obtain ⟨μ5, hr5, hpad5, hpin5, hch5, hp5, hinv5, htg5, hB5⟩ :=
      build_satPartner_on_B_p hk hholds hacc4 hpad4 hpin4 hch4 hp4 hinv4 hemptyB4 hemptyPin4
    have hacc5 := kReachable_isAcceptable_p hacc4 hr5
    obtain ⟨μ6, hr6, hst6⟩ :=
      stage4_close_and_verify_p hk hacc5 hpad5 hpin5 hch5 hp5 hinv5 htg5 hB5
    exact ⟨μ6, hr1.trans (hr1b.trans (hr2.trans (hr3.trans (hr4.trans (hr5.trans hr6))))), hst6⟩

/-- Bounded-degree `WeakConverges` equivalence for quantified 3-CNF (all `k ≥ 2`):
`deg3kPi2Profile φ (Nat.le_of_succ_le hk)` satisfies `WeakConverges` if and only if
`φ.ForallExists` holds (maximum degree `≤ 3 * k` is proved in `deg3kPi2Graph_degree_le`). -/
theorem weakConverges_deg3kPi2_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
      (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k ↔
      φ.ForallExists := by
  constructor
  · intro hwc
    by_contra hnot
    exact not_weakConverges_of_not_forallExists hk hnot hwc
  · exact weakConverges_deg3kPi2_of_forallExists hk

/-- Concrete `k = 2` (`Δ ≤ 6`) specialization of `weakConverges_deg3kPi2_iff`. -/
theorem weakConverges_deg3kPi2_k2_iff (φ : QFormula) :
    WeakConverges (deg3kPi2Graph φ (by decide : 1 ≤ 2))
      (deg3kPi2Profile φ (by decide : 1 ≤ 2)).rank 2 ↔
      φ.ForallExists :=
  weakConverges_deg3kPi2_iff φ (by decide : 2 ≤ 2)

/-- Packed single-instance `ForallExists` theorem at maximum degree `3 * k` (`k ≥ 2`):
degree bound, exact vertex count, and `WeakConverges` equivalence. -/
theorem weakConverges_deg3kPi2_packed (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∀ v, ((deg3kPi2Graph φ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 3 * k) ∧
    Fintype.card (Deg3kPi2V φ k) =
      (4 * k - 1) * (121 * (2 * φ.numX + φ.clauses.length + 1) + 4 + 3 * φ.numX) + (4 * k - 2) ∧
    (WeakConverges (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
      (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k ↔ φ.ForallExists) :=
  ⟨deg3kPi2Graph_degree_le φ hk,
   card_Deg3kPi2V_eq φ (Nat.le_of_succ_le hk),
   weakConverges_deg3kPi2_iff φ hk⟩

/-- Existence of a `k`-stable matching on `deg3kPi2Profile` is equivalent to `φ.Satisfiable`. -/
theorem exists_isKStable_deg3kPi2_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Deg3kPi2V φ k),
      IsKStable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ) ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  constructor
  · rintro ⟨μ, hst⟩
    have hpin := pinLocked_of_isKStable hk hst
    obtain ⟨y, hy⟩ := sound_holds_of_isKStable hk hst hpin
    exact ⟨_, y, hy⟩
  · rintro ⟨x, y, hholds⟩
    let f : Deg3kPi2V φ k → Deg3kPi2V φ k := fun
      | Sum.inl (Sum.inr (v, .p)) => mkPin v (pinLockNode (x v))
      | Sum.inl (Sum.inr (v, .t)) => if x v then mkPin v .p else mkPin v .t
      | Sum.inl (Sum.inr (v, .f)) => if x v then mkPin v .f else mkPin v .p
      | z => z
    have hf_inv : Function.Involutive f := by
      intro z
      rcases z with (u | ⟨v, nd⟩) | ⟨o, p⟩
      · rfl
      · cases nd <;> cases hxv : x v <;> simp [f, mkPin, pinLockNode, hxv]
      · rfl
    let μ₀ : Matching (Deg3kPi2V φ k) := ⟨⟨f, f, hf_inv, hf_inv⟩, hf_inv⟩
    have hacc₀ : IsAcceptable (deg3kPi2Graph φ hk1) μ₀ := by
      intro z
      rcases z with (u | ⟨v, nd⟩) | ⟨o, p⟩
      · left; rfl
      · cases nd with
        | p =>
          right
          cases hxv : x v <;>
            · show mkPin v (pinLockNode (x v)) ∈ deg3kPi2Pref φ k hk1 (mkPin v .p)
              simp [pinLockNode, hxv, deg3kPi2Pref]
        | t =>
          cases hxv : x v
          · left; change (if x v then mkPin v .p else mkPin v .t) = mkPin v .t; simp [hxv]
          · right; show (if x v then mkPin v .p else mkPin v .t) ∈ deg3kPi2Pref φ k hk1 (mkPin v .t)
            simp [hxv, deg3kPi2Pref]
        | f =>
          cases hxv : x v
          · right; show (if x v then mkPin v .f else mkPin v .p) ∈ deg3kPi2Pref φ k hk1 (mkPin v .f)
            simp [hxv, deg3kPi2Pref]
          · left; change (if x v then mkPin v .f else mkPin v .p) = mkPin v .f; simp [hxv]
      · left; rfl
    have hpin₀ : PinLocked x μ₀ := fun _ => rfl
    obtain ⟨μ1, hr1, hpad1⟩ := stage1_lock_all_pads hk1 hacc₀
    have hacc1 := kReachable_isAcceptable_p hacc₀ hr1
    have hpin1 := deg3kPi2_pin_locked hk hpin₀ hr1
    obtain ⟨μ2, hr2, hpad2, hch2⟩ := stage2a_close_chain_p hk hacc1 hpad1
    have hacc2 := kReachable_isAcceptable_p hacc1 hr2
    have hpin2 := deg3kPi2_pin_locked hk hpin1 hr2
    rcases stage2b_to_active_or_stable_p hk hacc2 hpad2 hpin2 hch2 with
      ⟨ν, _, hst⟩ | ⟨μ3, hr3, hpad3, hpin3, hch3, hp3, hinv3⟩
    · exact ⟨ν, hst⟩
    · have hacc3 := kReachable_isAcceptable_p hacc2 hr3
      obtain ⟨μ4, hr4, hpad4, hpin4, hch4, hp4, hinv4, hemptyB4, hemptyPin4⟩ :=
        stage3_empty_B_p hk hacc3 hpad3 hpin3 hch3 hp3 hinv3
      have hacc4 := kReachable_isAcceptable_p hacc3 hr4
      obtain ⟨μ5, hr5, hpad5, hpin5, hch5, hp5, hinv5, htg5, hB5⟩ :=
        build_satPartner_on_B_p hk hholds hacc4 hpad4 hpin4 hch4 hp4 hinv4 hemptyB4 hemptyPin4
      have hacc5 := kReachable_isAcceptable_p hacc4 hr5
      obtain ⟨μ6, _, hst6⟩ :=
        stage4_close_and_verify_p hk hacc5 hpad5 hpin5 hch5 hp5 hinv5 htg5 hB5
      exact ⟨μ6, hst6⟩

/-- Existential summary: for every `φ : QFormula` and each fixed `k ≥ 2`, there is a finite
incomplete-list strict-preference graph profile of maximum degree at most `3 * k` and exact
vertex count `(4 * k - 1) * (121 * (2 * φ.numX + φ.clauses.length + 1) + 4 + 3 * φ.numX) + (4 * k - 2)`
(linear in `φ.numX + φ.clauses.length` for fixed `k`) whose weak `k`-convergence from every
acceptable matching is equivalent to `φ.ForallExists`. -/
theorem exists_deg3k_profile_weakConverges_iff_forallExists (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (P : GraphProfile G),
      Fintype.card V =
        (4 * k - 1) * (121 * (2 * φ.numX + φ.clauses.length + 1) + 4 + 3 * φ.numX) + (4 * k - 2) ∧
      (∀ v, (G.neighborFinset v).card ≤ 3 * k) ∧
      (WeakConverges G P.rank k ↔ φ.ForallExists) :=
  ⟨Deg3kPi2V φ k, inferInstance, inferInstance,
   deg3kPi2Graph φ (Nat.le_of_succ_le hk), inferInstance,
   deg3kPi2Profile φ (Nat.le_of_succ_le hk),
   card_Deg3kPi2V_eq φ (Nat.le_of_succ_le hk),
   deg3kPi2Graph_degree_le φ hk,
   weakConverges_deg3kPi2_iff φ hk⟩

end Roommates.Convergence.WeakProfileDeg3kPi2
