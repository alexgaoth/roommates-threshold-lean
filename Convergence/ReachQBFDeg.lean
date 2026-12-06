import Convergence.ReachQBFIff

/-
Reachability to a `k`-Stable Matching from a Given Start at Bounded Degree
(PSPACE-Hardness for Fixed `k ≥ 2`, Maximum Degree `4k + 2`)

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module constructs an incomplete-list instance `(qbfDegGraph Φ hk, qbfDegProfile Φ hk)`
on `QBFDegV Φ k = CoreV Φ ⊕ (CoreV Φ × PadV k)` (at most `(4 * k - 3) * 104 * Φ.size`
vertices) with maximum degree at most `4 * k + 2` (`10` for `k = 2`) and one acceptable
start matching `qbfDegStart Φ k`, and proves:

  `(∃ μ', KReachable (qbfDegGraph Φ hk) (qbfDegProfile Φ hk).rank k (qbfDegStart Φ k) μ' ∧
          IsKStable (qbfDegGraph Φ hk) (qbfDegProfile Φ hk).rank k μ') ↔ Φ.eval = true`

The result is proved as a corollary of the seven public `ReachQBF*` modules via a general
private-padding reduction (`reach_kStable_privPad_iff`) that replaces shared padding agents
by per-core private copies while preserving the reachable `k`-blocking dynamics on core
agents.

Facts not formalized in Lean:
1. Deciding truth of a quantified Boolean formula in prenex CNF (`QBF.eval Φ = true`) is
   PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the bounded-degree instance is constructed in
   polynomial time in the size of `Φ`.
3. Membership of reachability to a `k`-stable matching in PSPACE follows from a search using
   polynomial space (Savitch 1970); together with this upper bound, the problem is
   PSPACE-complete.
4. For `k = 1`, reachability to a `1`-stable matching is polynomial-time solvable
   (Irving 1985; Diamantoudi, Miyagawa and Xue 2004).

Scope and limits:
- One given start matching `qbfDegStart Φ k`; this does not address the each-start question
  (`WeakConverges`, reachability from every acceptable start).
- Maximum degree bound `4 * k + 2` (`10` at `k = 2`); no degree bound below `4 * k + 2` is
  established here.
- Applies to each fixed (or unary) `k ≥ 2`; `k` given in binary is not covered.
-/

namespace Roommates.Convergence.ReachQBFDeg

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.ReachQBF

section GeneralPrivatePadding

/-- Vertex type with private padding copies: each core agent `c : C` owns copies `(c, p)`. -/
abbrev PrivV (C P : Type*) := C ⊕ (C × P)

/-- Map a shared-padding preference entry of core agent `c` to its private-padding counterpart. -/
def privMap {C P : Type*} (c : C) : C ⊕ P → PrivV C P
  | .inl d => .inl d
  | .inr p => .inr (c, p)

/-- Private-padding preference lists derived from a shared-padding list system `pref` with
padding mate involution `mate`. -/
def privPref {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P) : PrivV C P → List (PrivV C P)
  | .inl c => (pref (.inl c)).map (privMap c)
  | .inr (c, p) =>
      if (pref (.inl c)).any (fun x => decide (x = .inr p)) then
        [.inr (c, mate p), .inl c]
      else
        [.inr (c, mate p)]

private theorem privMap_injective {C P : Type*} (c : C) :
    Function.Injective (privMap (P := P) c) := by
  intro x y h
  cases x <;> cases y <;> simp [privMap] at h <;> simp [h]

private theorem privPref_nodup {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (u : PrivV C P) :
    (privPref pref mate u).Nodup := by
  cases u with
  | inl c => exact (hnodup (.inl c)).map (privMap_injective c)
  | inr cp =>
    rcases cp with ⟨c, p⟩
    dsimp [privPref]
    split_ifs <;> simp

private theorem any_decide_mem_iff {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (l.any fun x => decide (x = a)) = true ↔ a ∈ l := by
  simp [List.any_eq_true]

private theorem privPref_irrefl {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hirrefl : ∀ x, x ∉ pref x) (hmate_ne : ∀ p, mate p ≠ p) (u : PrivV C P) :
    u ∉ privPref pref mate u := by
  cases u with
  | inl c =>
    simp only [privPref, List.mem_map]
    rintro ⟨x, hx, hEq⟩
    cases x with
    | inl d => simp [privMap] at hEq; exact hirrefl (.inl c) (hEq ▸ hx)
    | inr p => simp [privMap] at hEq
  | inr cp =>
    rcases cp with ⟨c, p⟩
    dsimp [privPref]
    split_ifs <;> simp [(hmate_ne p).symm]

private theorem privPref_symm {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y) (hmate_inv : Function.Involutive mate)
    (u v : PrivV C P) (h : v ∈ privPref pref mate u) :
    u ∈ privPref pref mate v := by
  cases u with
  | inl c1 =>
    simp only [privPref, List.mem_map] at h
    rcases h with ⟨x, hx, hEq⟩
    cases x with
    | inl d =>
      simp only [privMap] at hEq; subst hEq
      simp only [privPref, List.mem_map]
      exact ⟨.inl c1, hsymm (.inl c1) (.inl d) hx, rfl⟩
    | inr p =>
      simp only [privMap] at hEq; subst hEq
      have hm : ((pref (.inl c1)).any fun x => decide (x = .inr p)) = true :=
        (any_decide_mem_iff _ _).mpr hx
      simp [privPref, hm]
  | inr cp1 =>
    rcases cp1 with ⟨c1, p1⟩
    dsimp [privPref] at h
    split_ifs at h with hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · dsimp [privPref]; split_ifs <;> simp [hmate_inv p1]
      · simp only [privPref, List.mem_map]
        exact ⟨.inr p1, (any_decide_mem_iff _ _).mp hm, rfl⟩
    · simp only [List.mem_singleton] at h; subst h
      dsimp [privPref]; split_ifs <;> simp [hmate_inv p1]

/-- Acceptability graph for the private-padding instance. -/
def privGraph {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hirrefl : ∀ x, x ∉ pref x) (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p) :
    SimpleGraph (PrivV C P) :=
  listGraph (privPref pref mate)
    (privPref_irrefl pref mate hirrefl hmate_ne)
    (privPref_symm pref mate hsymm hmate_inv)

instance privGraphDecidable {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hirrefl : ∀ x, x ∉ pref x) (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p) :
    DecidableRel (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne).Adj :=
  listGraphDecidable (privPref pref mate)
    (privPref_irrefl pref mate hirrefl hmate_ne)
    (privPref_symm pref mate hsymm hmate_inv)

/-- Strict preference profile for the private-padding instance. -/
def privProfile {C P : Type*} [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p) :
    GraphProfile (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne) :=
  listProfile (privPref pref mate)
    (privPref_nodup pref mate hnodup)
    (privPref_irrefl pref mate hirrefl hmate_ne)
    (privPref_symm pref mate hsymm hmate_inv)

private theorem listGraph_degree_eq_length' {α : Type*} [Fintype α] [DecidableEq α]
    (pref : α → List α) (hnodup : ∀ x, (pref x).Nodup)
    (hirrefl : ∀ x, x ∉ pref x) (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y) (x : α) :
    (listGraph pref hirrefl hsymm).degree x = (pref x).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (listGraph pref hirrefl hsymm).neighborFinset x = (pref x).toFinset := by
    ext y
    simp [SimpleGraph.mem_neighborFinset, listGraph]
  rw [hnb, List.toFinset_card_of_nodup (hnodup x)]

private theorem privPref_length_inl {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P) (c : C) :
    (privPref pref mate (.inl c)).length = (pref (.inl c)).length := by
  simp [privPref]

private theorem privPref_length_inr_le {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P) (c : C) (p : P) :
    (privPref pref mate (.inr (c, p))).length ≤ 2 := by
  dsimp [privPref]; split_ifs <;> simp

private theorem idxOf_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · have hne : f x ≠ f a := fun he => h (hf he)
      have hb1 : (x == a) = false := beq_false_of_ne h
      have hb2 : (f x == f a) = false := beq_false_of_ne hne
      simp [hb1, hb2, ih]

private theorem listRank_privPref_inl {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P) (c d : C) :
    listRank (privPref pref mate) (.inl c) (.inl d) = listRank pref (.inl c) (.inl d) := by
  unfold listRank
  by_cases hcd : d = c
  · subst hcd; simp [privPref]
  · have hne : (Sum.inl d : PrivV C P) ≠ Sum.inl c := fun h => hcd (Sum.inl.inj h)
    have hne1 : (Sum.inl d : C ⊕ P) ≠ Sum.inl c := fun h => hcd (Sum.inl.inj h)
    have hmem : (Sum.inl d : PrivV C P) ∈ privPref pref mate (.inl c) ↔
        (Sum.inl d : C ⊕ P) ∈ pref (.inl c) := by
      simp only [privPref, List.mem_map]
      constructor
      · rintro ⟨x, hx, hEq⟩
        cases x with
        | inl e => simp [privMap] at hEq; exact hEq ▸ hx
        | inr p => simp [privMap] at hEq
      · intro hx; exact ⟨.inl d, hx, rfl⟩
    simp only [hne, hne1, ite_false]
    by_cases hm : (Sum.inl d : C ⊕ P) ∈ pref (.inl c)
    · have hm' : (Sum.inl d : PrivV C P) ∈ privPref pref mate (.inl c) := hmem.mpr hm
      rw [if_pos hm', if_pos hm]
      have hidx := idxOf_map_injective (privMap_injective (P := P) c) (pref (.inl c)) (.inl d)
      simpa [privPref, privMap] using hidx
    · have hm' : (Sum.inl d : PrivV C P) ∉ privPref pref mate (.inl c) := fun h => hm (hmem.mp h)
      simp [hm, hm']

private theorem listRank_head_eq_one {α : Type*} [DecidableEq α]
    (pref : α → List α) (hirrefl : ∀ x, x ∉ pref x) {x y : α} {rest : List α}
    (h : pref x = y :: rest) : listRank pref x y = 1 := by
  have hy : y ∈ pref x := by simp [h]
  rw [listRank_of_mem pref hirrefl hy, h]
  simp

/-- Underlying involution lifting a matching on `C ⊕ P` to `PrivV C P`. -/
def liftMatchingFun {C P : Type*} (mate : P → P) (μ : Matching (C ⊕ P)) :
    PrivV C P → PrivV C P
  | .inl c => match μ.val (.inl c) with
      | .inl d => .inl d
      | .inr _ => .inl c
  | .inr (c, p) => .inr (c, mate p)

private theorem liftMatchingFun_involutive {C P : Type*} (mate : P → P)
    (hmate_inv : Function.Involutive mate) (μ : Matching (C ⊕ P)) :
    Function.Involutive (liftMatchingFun mate μ) := by
  intro x
  cases x with
  | inl c =>
    dsimp [liftMatchingFun]
    cases h : μ.val (.inl c) with
    | inl d =>
      have h2 : μ.val (.inl d) = .inl c := by rw [← h]; exact μ.property (.inl c)
      simp [h2]
    | inr p => simp [h]
  | inr cp =>
    rcases cp with ⟨c, p⟩
    simp [liftMatchingFun, hmate_inv p]

/-- Lift a matching on `C ⊕ P` to a matching on `PrivV C P` with all private pads paired. -/
def liftMatching {C P : Type*} (mate : P → P) (hmate_inv : Function.Involutive mate)
    (μ : Matching (C ⊕ P)) : Matching (PrivV C P) :=
  ⟨(liftMatchingFun_involutive mate hmate_inv μ).toPerm _,
   liftMatchingFun_involutive mate hmate_inv μ⟩

private def projMatchingFun {C P : Type*} (mate : P → P) (ν : Matching (PrivV C P)) :
    C ⊕ P → C ⊕ P
  | .inl c => match ν.val (.inl c) with
      | .inl d => .inl d
      | .inr _ => .inl c
  | .inr p => .inr (mate p)

private theorem projMatchingFun_involutive {C P : Type*} (mate : P → P)
    (hmate_inv : Function.Involutive mate) (ν : Matching (PrivV C P)) :
    Function.Involutive (projMatchingFun mate ν) := by
  intro x
  cases x with
  | inl c =>
    dsimp [projMatchingFun]
    cases h : ν.val (.inl c) with
    | inl d =>
      have h2 : ν.val (.inl d) = .inl c := by rw [← h]; exact ν.property (.inl c)
      simp [h2]
    | inr cp => simp [h]
  | inr p => simp [projMatchingFun, hmate_inv p]

private def projMatching {C P : Type*} (mate : P → P) (hmate_inv : Function.Involutive mate)
    (ν : Matching (PrivV C P)) : Matching (C ⊕ P) :=
  ⟨(projMatchingFun_involutive mate hmate_inv ν).toPerm _,
   projMatchingFun_involutive mate hmate_inv ν⟩

private theorem mem_privPref_inl_inl_iff {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P) (c d : C) :
    (Sum.inl d : PrivV C P) ∈ privPref pref mate (.inl c) ↔
      (Sum.inl d : C ⊕ P) ∈ pref (.inl c) := by
  simp only [privPref, List.mem_map]
  constructor
  · rintro ⟨x, hx, hEq⟩
    cases x with
    | inl e => simp [privMap] at hEq; exact hEq ▸ hx
    | inr p => simp [privMap] at hEq
  · intro hx; exact ⟨.inl d, hx, rfl⟩

private theorem core_partner_of_pads₁ {C P : Type*} {mate : P → P} {μ : Matching (C ⊕ P)}
    (hpad : ∀ p, μ.val (.inr p) = .inr (mate p)) (c : C) :
    ∃ d : C, μ.val (.inl c) = .inl d := by
  cases h : μ.val (.inl c) with
  | inl d => exact ⟨d, rfl⟩
  | inr p =>
    exfalso
    have h2 := μ.property (.inl c)
    rw [h, hpad p] at h2
    cases h2

private theorem core_partner_of_pads₂ {C P : Type*} {mate : P → P} {ν : Matching (PrivV C P)}
    (hpad : ∀ c p, ν.val (.inr (c, p)) = .inr (c, mate p)) (c : C) :
    ∃ d : C, ν.val (.inl c) = .inl d := by
  cases h : ν.val (.inl c) with
  | inl d => exact ⟨d, rfl⟩
  | inr cp =>
    rcases cp with ⟨c', p⟩
    exfalso
    have h2 := ν.property (.inl c)
    rw [h, hpad c' p] at h2
    cases h2

private theorem projMatching_liftMatching {C P : Type*} (mate : P → P)
    (hmate_inv : Function.Involutive mate) {μ : Matching (C ⊕ P)}
    (hpad : ∀ p, μ.val (.inr p) = .inr (mate p)) :
    projMatching mate hmate_inv (liftMatching mate hmate_inv μ) = μ := by
  apply Subtype.ext; apply Equiv.ext; intro x
  cases x with
  | inl c =>
    rcases core_partner_of_pads₁ hpad c with ⟨d, hd⟩
    simp [projMatching, projMatchingFun, liftMatching, liftMatchingFun, hd]
  | inr p =>
    simp [projMatching, projMatchingFun, hpad p]

private theorem liftMatching_projMatching {C P : Type*} (mate : P → P)
    (hmate_inv : Function.Involutive mate) {ν : Matching (PrivV C P)}
    (hpad : ∀ c p, ν.val (.inr (c, p)) = .inr (c, mate p)) :
    liftMatching mate hmate_inv (projMatching mate hmate_inv ν) = ν := by
  apply Subtype.ext; apply Equiv.ext; intro x
  cases x with
  | inl c =>
    rcases core_partner_of_pads₂ hpad c with ⟨d, hd⟩
    simp [liftMatching, liftMatchingFun, projMatching, projMatchingFun, hd]
  | inr cp =>
    rcases cp with ⟨c, p⟩
    simp [liftMatching, liftMatchingFun, hpad c p]

private theorem liftMatching_apply {C P : Type*} (mate : P → P)
    (hmate_inv : Function.Involutive mate) (μ : Matching (C ⊕ P)) (x : PrivV C P) :
    (liftMatching mate hmate_inv μ).val x = liftMatchingFun mate μ x := rfl

private theorem projMatching_apply {C P : Type*} (mate : P → P)
    (hmate_inv : Function.Involutive mate) (ν : Matching (PrivV C P)) (x : C ⊕ P) :
    (projMatching mate hmate_inv ν).val x = projMatchingFun mate ν x := rfl

private theorem isAcceptable_liftMatching_iff {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hirrefl : ∀ x, x ∉ pref x) (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p)
    (hpad_head : ∀ p, ∃ rest, pref (.inr p) = .inr (mate p) :: rest)
    {μ : Matching (C ⊕ P)} (hpad : ∀ p, μ.val (.inr p) = .inr (mate p)) :
    IsAcceptable (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
      (liftMatching mate hmate_inv μ) ↔
    IsAcceptable (listGraph pref hirrefl hsymm) μ := by
  constructor
  · intro hacc x
    cases x with
    | inl c =>
      rcases core_partner_of_pads₁ hpad c with ⟨d, hd⟩
      have h1 := hacc (.inl c)
      rw [liftMatching_apply] at h1
      simp only [liftMatchingFun, hd] at h1
      rw [hd]
      rcases h1 with heq | hadj
      · exact Or.inl (by cases heq; rfl)
      · exact Or.inr ((mem_privPref_inl_inl_iff pref mate c d).mp hadj)
    | inr p =>
      right
      rcases hpad_head p with ⟨rest, hr⟩
      change μ.val (.inr p) ∈ pref (.inr p)
      rw [hpad p, hr]; simp
  · intro hacc x
    cases x with
    | inl c =>
      rcases core_partner_of_pads₁ hpad c with ⟨d, hd⟩
      have h1 := hacc (.inl c)
      rw [hd] at h1
      rw [liftMatching_apply]
      simp only [liftMatchingFun, hd]
      rcases h1 with heq | hadj
      · exact Or.inl (by cases heq; rfl)
      · exact Or.inr ((mem_privPref_inl_inl_iff pref mate c d).mpr hadj)
    | inr cp =>
      rcases cp with ⟨c, p⟩
      right
      change (liftMatching mate hmate_inv μ).val (.inr (c, p)) ∈ privPref pref mate (.inr (c, p))
      rw [liftMatching_apply]
      dsimp [liftMatchingFun, privPref]; split_ifs <;> simp

private theorem no_blocking_pad₁ {C P : Type*} [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hpad_head : ∀ p, ∃ rest, pref (.inr p) = .inr (mate p) :: rest)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (C ⊕ P)}
    (hpad : ∀ p, μ.val (.inr p) = .inr (mate p)) {u v : C ⊕ P}
    (hbp : IsKBlockingPair (listGraph pref hirrefl hsymm)
      (listProfile pref hnodup hirrefl hsymm).rank k μ u v) :
    ∃ c1 c2 : C, u = .inl c1 ∧ v = .inl c2 := by
  cases u with
  | inr p =>
    exfalso
    rcases hpad_head p with ⟨rest, hr⟩
    have h1 : listRank pref (.inr p) (μ.val (.inr p)) = 1 := by
      rw [hpad p]; exact listRank_head_eq_one pref hirrefl hr
    have h2 : 1 ≤ listRank pref (.inr p) v := by
      rw [listRank_of_mem pref hirrefl hbp.1]; omega
    have hle : listRank pref (.inr p) v + k ≤ listRank pref (.inr p) (μ.val (.inr p)) := hbp.2.2.1
    omega
  | inl c1 =>
    cases v with
    | inl c2 => exact ⟨c1, c2, rfl, rfl⟩
    | inr p =>
      exfalso
      rcases hpad_head p with ⟨rest, hr⟩
      have h1 : listRank pref (.inr p) (μ.val (.inr p)) = 1 := by
        rw [hpad p]; exact listRank_head_eq_one pref hirrefl hr
      have h2 : 1 ≤ listRank pref (.inr p) (.inl c1) := by
        rw [listRank_of_mem pref hirrefl (hsymm _ _ hbp.1)]; omega
      have hle : listRank pref (.inr p) (.inl c1) + k ≤
          listRank pref (.inr p) (μ.val (.inr p)) := hbp.2.2.2
      omega

private theorem privPref_inr_head {C P : Type*} [DecidableEq C] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P) (c : C) (p : P) :
    ∃ rest, privPref pref mate (.inr (c, p)) = .inr (c, mate p) :: rest := by
  dsimp [privPref]; split_ifs <;> exact ⟨_, rfl⟩

private theorem no_blocking_pad₂ {C P : Type*} [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p)
    {k : ℕ} (hk : 1 ≤ k) {ν : Matching (PrivV C P)}
    (hpad : ∀ c p, ν.val (.inr (c, p)) = .inr (c, mate p)) {u v : PrivV C P}
    (hbp : IsKBlockingPair (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
      (privProfile pref mate hnodup hirrefl hsymm hmate_inv hmate_ne).rank k ν u v) :
    ∃ c1 c2 : C, u = .inl c1 ∧ v = .inl c2 := by
  have hirr := privPref_irrefl pref mate hirrefl hmate_ne
  have hsym := privPref_symm pref mate hsymm hmate_inv
  cases u with
  | inr cp =>
    rcases cp with ⟨c, p⟩
    exfalso
    rcases privPref_inr_head pref mate c p with ⟨rest, hr⟩
    have h1 : listRank (privPref pref mate) (.inr (c, p)) (ν.val (.inr (c, p))) = 1 := by
      rw [hpad c p]; exact listRank_head_eq_one _ hirr hr
    have h2 : 1 ≤ listRank (privPref pref mate) (.inr (c, p)) v := by
      rw [listRank_of_mem _ hirr hbp.1]; omega
    have hle : listRank (privPref pref mate) (.inr (c, p)) v + k ≤
        listRank (privPref pref mate) (.inr (c, p)) (ν.val (.inr (c, p))) := hbp.2.2.1
    omega
  | inl c1 =>
    cases v with
    | inl c2 => exact ⟨c1, c2, rfl, rfl⟩
    | inr cp =>
      rcases cp with ⟨c, p⟩
      exfalso
      rcases privPref_inr_head pref mate c p with ⟨rest, hr⟩
      have h1 : listRank (privPref pref mate) (.inr (c, p)) (ν.val (.inr (c, p))) = 1 := by
        rw [hpad c p]; exact listRank_head_eq_one _ hirr hr
      have h2 : 1 ≤ listRank (privPref pref mate) (.inr (c, p)) (.inl c1) := by
        rw [listRank_of_mem _ hirr (hsym _ _ hbp.1)]; omega
      have hle : listRank (privPref pref mate) (.inr (c, p)) (.inl c1) + k ≤
          listRank (privPref pref mate) (.inr (c, p)) (ν.val (.inr (c, p))) := hbp.2.2.2
      omega

private theorem isKBlockingPair_privPref_inl_iff
    {C P : Type*} [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p)
    {k : ℕ} {μ : Matching (C ⊕ P)}
    (hpad : ∀ p, μ.val (.inr p) = .inr (mate p)) (c1 c2 : C) :
    IsKBlockingPair (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
      (privProfile pref mate hnodup hirrefl hsymm hmate_inv hmate_ne).rank k
      (liftMatching mate hmate_inv μ) (.inl c1) (.inl c2) ↔
    IsKBlockingPair (listGraph pref hirrefl hsymm)
      (listProfile pref hnodup hirrefl hsymm).rank k μ (.inl c1) (.inl c2) := by
  rcases core_partner_of_pads₁ hpad c1 with ⟨d1, hd1⟩
  rcases core_partner_of_pads₁ hpad c2 with ⟨d2, hd2⟩
  have hl1 : (liftMatching mate hmate_inv μ).val (.inl c1) = .inl d1 := by
    rw [liftMatching_apply]; simp [liftMatchingFun, hd1]
  have hl2 : (liftMatching mate hmate_inv μ).val (.inl c2) = .inl d2 := by
    rw [liftMatching_apply]; simp [liftMatchingFun, hd2]
  have hr2 : (privProfile pref mate hnodup hirrefl hsymm hmate_inv hmate_ne).rank =
      listRank (privPref pref mate) := rfl
  have hr1 : (listProfile pref hnodup hirrefl hsymm).rank = listRank pref := rfl
  unfold IsKBlockingPair
  rw [hr2, hr1, hl1, hl2, hd1, hd2,
      listRank_privPref_inl, listRank_privPref_inl, listRank_privPref_inl, listRank_privPref_inl]
  change ((Sum.inl c2 : PrivV C P) ∈ privPref pref mate (.inl c1) ∧ _) ↔
      ((Sum.inl c2 : C ⊕ P) ∈ pref (.inl c1) ∧ _)
  rw [mem_privPref_inl_inl_iff]
  simp

private theorem blockingMove_pads₁ {C P : Type*} [DecidableEq C] [DecidableEq P]
    {mate : P → P} {μ : Matching (C ⊕ P)}
    (hpad : ∀ p, μ.val (.inr p) = .inr (mate p)) {c1 c2 : C}
    (hij : (Sum.inl c1 : C ⊕ P) ≠ .inl c2) (hneq : μ.val (.inl c1) ≠ .inl c2) (p : P) :
    (blockingMove μ hij hneq).val (.inr p) = .inr (mate p) := by
  rcases core_partner_of_pads₁ hpad c1 with ⟨d1, hd1⟩
  rcases core_partner_of_pads₁ hpad c2 with ⟨d2, hd2⟩
  rw [blockingMove_apply_other μ hij hneq (by simp) (by simp) (by rw [hd1]; simp) (by rw [hd2]; simp)]
  exact hpad p

private theorem blockingMove_liftMatching {C P : Type*} [DecidableEq C] [DecidableEq P]
    (mate : P → P) (hmate_inv : Function.Involutive mate) {μ : Matching (C ⊕ P)}
    (hpad : ∀ p, μ.val (.inr p) = .inr (mate p)) {c1 c2 : C}
    (hij₁ : (Sum.inl c1 : C ⊕ P) ≠ .inl c2) (hneq₁ : μ.val (.inl c1) ≠ .inl c2)
    (hij₂ : (Sum.inl c1 : PrivV C P) ≠ .inl c2)
    (hneq₂ : (liftMatching mate hmate_inv μ).val (.inl c1) ≠ .inl c2) :
    blockingMove (liftMatching mate hmate_inv μ) hij₂ hneq₂ =
      liftMatching mate hmate_inv (blockingMove μ hij₁ hneq₁) := by
  rcases core_partner_of_pads₁ hpad c1 with ⟨d1, hd1⟩
  rcases core_partner_of_pads₁ hpad c2 with ⟨d2, hd2⟩
  have hl1 : (liftMatching mate hmate_inv μ).val (.inl c1) = .inl d1 := by
    rw [liftMatching_apply]; simp [liftMatchingFun, hd1]
  have hl2 : (liftMatching mate hmate_inv μ).val (.inl c2) = .inl d2 := by
    rw [liftMatching_apply]; simp [liftMatchingFun, hd2]
  apply Subtype.ext; apply Equiv.ext; intro x
  cases x with
  | inl c =>
    rcases core_partner_of_pads₁ hpad c with ⟨d, hd⟩
    have hl : (liftMatching mate hmate_inv μ).val (.inl c) = .inl d := by
      rw [liftMatching_apply]; simp [liftMatchingFun, hd]
    change blockingMoveFun (liftMatching mate hmate_inv μ) (.inl c1) (.inl c2) (.inl c) =
      liftMatchingFun mate (blockingMove μ hij₁ hneq₁) (.inl c)
    unfold blockingMoveFun liftMatchingFun
    change (if _ then _ else _) = match blockingMoveFun μ (.inl c1) (.inl c2) (.inl c) with
      | Sum.inl e => Sum.inl e | Sum.inr _ => Sum.inl c
    unfold blockingMoveFun
    rw [hl1, hl2, hl, hd1, hd2, hd]
    by_cases h1 : c = c1
    · subst h1; simp
    · by_cases h2 : c = c2
      · subst h2; simp [h1]
      · by_cases h3 : c = d1 ∨ c = d2
        · rcases h3 with rfl | rfl <;> simp [h1, h2]
        · push_neg at h3; simp [h1, h2, h3.1, h3.2]
  | inr cp =>
    rcases cp with ⟨c, p⟩
    rw [blockingMove_apply_other _ hij₂ hneq₂ (by simp) (by simp) (by rw [hl1]; simp) (by rw [hl2]; simp)]
    rfl

private theorem isKStable_liftMatching_iff
    {C P : Type*} [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p)
    (hpad_head : ∀ p, ∃ rest, pref (.inr p) = .inr (mate p) :: rest)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (C ⊕ P)}
    (hpad : ∀ p, μ.val (.inr p) = .inr (mate p)) :
    IsKStable (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
      (privProfile pref mate hnodup hirrefl hsymm hmate_inv hmate_ne).rank k
      (liftMatching mate hmate_inv μ) ↔
    IsKStable (listGraph pref hirrefl hsymm)
      (listProfile pref hnodup hirrefl hsymm).rank k μ := by
  have hpad₂ : ∀ c p, (liftMatching mate hmate_inv μ).val (.inr (c, p)) = .inr (c, mate p) :=
    fun _ _ => rfl
  constructor
  · rintro ⟨hacc, hno⟩
    refine ⟨(isAcceptable_liftMatching_iff pref mate hirrefl hsymm hmate_inv hmate_ne hpad_head hpad).mp hacc,
      fun u v hbp => ?_⟩
    rcases no_blocking_pad₁ pref mate hnodup hirrefl hsymm hpad_head hk hpad hbp with ⟨c1, c2, rfl, rfl⟩
    exact hno (.inl c1) (.inl c2)
      ((isKBlockingPair_privPref_inl_iff pref mate hnodup hirrefl hsymm hmate_inv hmate_ne hpad c1 c2).mpr hbp)
  · rintro ⟨hacc, hno⟩
    refine ⟨(isAcceptable_liftMatching_iff pref mate hirrefl hsymm hmate_inv hmate_ne hpad_head hpad).mpr hacc,
      fun u v hbp => ?_⟩
    rcases no_blocking_pad₂ pref mate hnodup hirrefl hsymm hmate_inv hmate_ne hk hpad₂ hbp with ⟨c1, c2, rfl, rfl⟩
    exact hno (.inl c1) (.inl c2)
      ((isKBlockingPair_privPref_inl_iff pref mate hnodup hirrefl hsymm hmate_inv hmate_ne hpad c1 c2).mp hbp)

private theorem kReachable_privPad_to
    {C P : Type*} [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p)
    (hpad_head : ∀ p, ∃ rest, pref (.inr p) = .inr (mate p) :: rest)
    {k : ℕ} (hk : 1 ≤ k) {μ₀ μ' : Matching (C ⊕ P)}
    (hμ₀_pad : ∀ p, μ₀.val (.inr p) = .inr (mate p))
    (hr : KReachable (listGraph pref hirrefl hsymm)
      (listProfile pref hnodup hirrefl hsymm).rank k μ₀ μ') :
    (∀ p, μ'.val (.inr p) = .inr (mate p)) ∧
    KReachable (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
      (privProfile pref mate hnodup hirrefl hsymm hmate_inv hmate_ne).rank k
      (liftMatching mate hmate_inv μ₀) (liftMatching mate hmate_inv μ') := by
  induction hr with
  | refl => exact ⟨hμ₀_pad, .refl⟩
  | tail _ hs ih =>
    rcases hs with ⟨hacc, u, v, hbp, rfl⟩
    rcases no_blocking_pad₁ pref mate hnodup hirrefl hsymm hpad_head hk ih.1 hbp with ⟨c1, c2, rfl, rfl⟩
    have hbp' := (isKBlockingPair_privPref_inl_iff pref mate hnodup hirrefl hsymm hmate_inv hmate_ne
      ih.1 c1 c2).mpr hbp
    have hacc' := (isAcceptable_liftMatching_iff pref mate hirrefl hsymm hmate_inv hmate_ne
      hpad_head ih.1).mpr hacc
    exact ⟨blockingMove_pads₁ ih.1 (hbp.1.ne) hbp.2.1,
      ih.2.tail ⟨hacc', .inl c1, .inl c2, hbp',
        (blockingMove_liftMatching mate hmate_inv ih.1 hbp.1.ne hbp.2.1 hbp'.1.ne hbp'.2.1).symm⟩⟩

private theorem kReachable_privPad_from
    {C P : Type*} [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p)
    (hpad_head : ∀ p, ∃ rest, pref (.inr p) = .inr (mate p) :: rest)
    {k : ℕ} (hk : 1 ≤ k) {μ₀ : Matching (C ⊕ P)} {ν : Matching (PrivV C P)}
    (hμ₀_pad : ∀ p, μ₀.val (.inr p) = .inr (mate p))
    (hr : KReachable (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
      (privProfile pref mate hnodup hirrefl hsymm hmate_inv hmate_ne).rank k
      (liftMatching mate hmate_inv μ₀) ν) :
    (∀ c p, ν.val (.inr (c, p)) = .inr (c, mate p)) ∧
    KReachable (listGraph pref hirrefl hsymm)
      (listProfile pref hnodup hirrefl hsymm).rank k μ₀ (projMatching mate hmate_inv ν) := by
  induction hr with
  | refl =>
    exact ⟨fun _ _ => rfl, by rw [projMatching_liftMatching mate hmate_inv hμ₀_pad]; exact .refl⟩
  | @tail ν₁ ν₂ _ hs ih =>
    rcases hs with ⟨hacc, u, v, hbp, rfl⟩
    rcases no_blocking_pad₂ pref mate hnodup hirrefl hsymm hmate_inv hmate_ne hk ih.1 hbp with ⟨c1, c2, rfl, rfl⟩
    let μ₁ := projMatching mate hmate_inv ν₁
    have hpad₁ : ∀ p, μ₁.val (.inr p) = .inr (mate p) := fun _ => rfl
    have hν₁ : liftMatching mate hmate_inv μ₁ = ν₁ := liftMatching_projMatching mate hmate_inv ih.1
    have hbpL : IsKBlockingPair (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
        (privProfile pref mate hnodup hirrefl hsymm hmate_inv hmate_ne).rank k
        (liftMatching mate hmate_inv μ₁) (.inl c1) (.inl c2) := hν₁.symm ▸ hbp
    have haccL : IsAcceptable (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
        (liftMatching mate hmate_inv μ₁) := hν₁.symm ▸ hacc
    have hbp1 := (isKBlockingPair_privPref_inl_iff pref mate hnodup hirrefl hsymm hmate_inv hmate_ne
      hpad₁ c1 c2).mp hbpL
    have hacc1 := (isAcceptable_liftMatching_iff pref mate hirrefl hsymm hmate_inv hmate_ne
      hpad_head hpad₁).mp haccL
    have hbm : blockingMove ν₁ hbp.1.ne hbp.2.1 =
        liftMatching mate hmate_inv (blockingMove μ₁ hbp1.1.ne hbp1.2.1) := by
      have htmp := blockingMove_liftMatching mate hmate_inv hpad₁ hbp1.1.ne hbp1.2.1 hbpL.1.ne hbpL.2.1
      have hEq : blockingMove ν₁ hbp.1.ne hbp.2.1 =
          blockingMove (liftMatching mate hmate_inv μ₁) hbpL.1.ne hbpL.2.1 := by
        apply Subtype.ext; apply Equiv.ext; intro x
        change blockingMoveFun ν₁ (.inl c1) (.inl c2) x =
          blockingMoveFun (liftMatching mate hmate_inv μ₁) (.inl c1) (.inl c2) x
        rw [hν₁]
      exact hEq.trans htmp
    rw [hbm, projMatching_liftMatching mate hmate_inv (blockingMove_pads₁ hpad₁ hbp1.1.ne hbp1.2.1)]
    exact ⟨fun _ _ => rfl, ih.2.tail ⟨hacc1, .inl c1, .inl c2, hbp1, rfl⟩⟩

/-- General private-padding reduction: for any `k ≥ 1`, reachability to a `k`-stable matching
from `liftMatching mate _ μ₀` in the private-padding instance is equivalent to reachability from
`μ₀` in the shared-padding instance. -/
theorem reach_kStable_privPad_iff
    {C P : Type*} [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P)
    (hnodup : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hmate_inv : Function.Involutive mate) (hmate_ne : ∀ p, mate p ≠ p)
    (hpad_head : ∀ p, ∃ rest, pref (.inr p) = .inr (mate p) :: rest)
    {k : ℕ} (hk : 1 ≤ k) {μ₀ : Matching (C ⊕ P)}
    (hμ₀_pad : ∀ p, μ₀.val (.inr p) = .inr (mate p)) :
    (∃ ν, KReachable (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
            (privProfile pref mate hnodup hirrefl hsymm hmate_inv hmate_ne).rank
            k (liftMatching mate hmate_inv μ₀) ν ∧
          IsKStable (privGraph pref mate hirrefl hsymm hmate_inv hmate_ne)
            (privProfile pref mate hnodup hirrefl hsymm hmate_inv hmate_ne).rank k ν) ↔
    (∃ μ', KReachable (listGraph pref hirrefl hsymm)
            (listProfile pref hnodup hirrefl hsymm).rank k μ₀ μ' ∧
          IsKStable (listGraph pref hirrefl hsymm)
            (listProfile pref hnodup hirrefl hsymm).rank k μ') := by
  constructor
  · rintro ⟨ν, hr, hst⟩
    rcases kReachable_privPad_from pref mate hnodup hirrefl hsymm hmate_inv hmate_ne hpad_head
      hk hμ₀_pad hr with ⟨hpad₂, hr1⟩
    have hν : liftMatching mate hmate_inv (projMatching mate hmate_inv ν) = ν :=
      liftMatching_projMatching mate hmate_inv hpad₂
    have hst1 := (isKStable_liftMatching_iff pref mate hnodup hirrefl hsymm hmate_inv hmate_ne
      hpad_head hk (fun _ => rfl)).mp (hν.symm ▸ hst)
    exact ⟨projMatching mate hmate_inv ν, hr1, hst1⟩
  · rintro ⟨μ', hr, hst⟩
    rcases kReachable_privPad_to pref mate hnodup hirrefl hsymm hmate_inv hmate_ne hpad_head
      hk hμ₀_pad hr with ⟨hpad₁, hr2⟩
    have hst2 := (isKStable_liftMatching_iff pref mate hnodup hirrefl hsymm hmate_inv hmate_ne
      hpad_head hk hpad₁).mpr hst
    exact ⟨liftMatching mate hmate_inv μ', hr2, hst2⟩

end GeneralPrivatePadding

section QBFBoundedDegree

/-- Vertex type of the bounded-degree QBF instance: core vertices plus per-core private pads. -/
abbrev QBFDegV (Φ : QBF) (k : ℕ) := PrivV (CoreV Φ) (ReachQBF.PadV k)

/-- Preference lists of the bounded-degree QBF instance. -/
def qbfDegPref (Φ : QBF) (k : ℕ) : QBFDegV Φ k → List (QBFDegV Φ k) :=
  privPref (qbfPref Φ k) ReachQBF.padMate

/-- Acceptability graph of the bounded-degree QBF instance. -/
def qbfDegGraph (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : SimpleGraph (QBFDegV Φ k) :=
  privGraph (qbfPref Φ k) ReachQBF.padMate (qbfPref_irrefl Φ hk) (qbfPref_symm Φ hk)
    padMate_involutive padMate_ne

instance qbfDegGraphDecidable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    DecidableRel (qbfDegGraph Φ hk).Adj :=
  privGraphDecidable (qbfPref Φ k) ReachQBF.padMate (qbfPref_irrefl Φ hk) (qbfPref_symm Φ hk)
    padMate_involutive padMate_ne

/-- Strict preference profile of the bounded-degree QBF instance. -/
def qbfDegProfile (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (qbfDegGraph Φ hk) :=
  privProfile (qbfPref Φ k) ReachQBF.padMate (qbfPref_nodup Φ hk) (qbfPref_irrefl Φ hk)
    (qbfPref_symm Φ hk) padMate_involutive padMate_ne

/-- Acceptable starting matching of the bounded-degree QBF instance. -/
def qbfDegStart (Φ : QBF) (k : ℕ) : Matching (QBFDegV Φ k) :=
  liftMatching ReachQBF.padMate padMate_involutive (qbfStart Φ k)

private theorem qbfPref_pad_head (Φ : QBF) (k : ℕ) (p : ReachQBF.PadV k) :
    ∃ rest, qbfPref Φ k (.inr p) = .inr (ReachQBF.padMate p) :: rest :=
  ⟨_, rfl⟩

private theorem qbfStart_pad (Φ : QBF) (k : ℕ) (p : ReachQBF.PadV k) :
    (qbfStart Φ k).val (.inr p) = .inr (ReachQBF.padMate p) :=
  rfl

/-- The start matching `qbfDegStart Φ k` is acceptable in `qbfDegGraph Φ hk`. -/
theorem qbfDegStart_isAcceptable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (qbfDegGraph Φ hk) (qbfDegStart Φ k) :=
  (isAcceptable_liftMatching_iff (qbfPref Φ k) ReachQBF.padMate
    (qbfPref_irrefl Φ hk) (qbfPref_symm Φ hk) padMate_involutive padMate_ne
    (qbfPref_pad_head Φ k) (qbfStart_pad Φ k)).mpr (qbfStart_isAcceptable Φ hk)

private theorem portVertList_length_le (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length)
    (kind : PortKind) (slot : ℕ) (pv : PortV) :
    (portVertList Φ k v kind slot pv).length ≤ 1 := by
  unfold portVertList
  cases findPort (compileProg Φ) v kind slot <;> simp

private theorem sinkPref_length_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    (entry : QBFV Φ k) (lift : SinkV → QBFV Φ k) (s : SinkV) :
    (sinkPref Φ k entry lift s).length ≤ 2 * k + 1 := by
  cases s <;> simp [sinkPref, padBlock_length] <;> omega

private theorem portPref_length_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    (caller ret tv tu : QBFV Φ k) (lift : PortV → QBFV Φ k) (pv : PortV) :
    (portPref Φ k caller ret tv tu lift pv).length ≤ 3 * k := by
  cases pv with
  | tin t => dsimp [portPref]; exact le_trans (sinkPref_length_le Φ hk _ _ t) (by omega)
  | tq t => dsimp [portPref]; exact le_trans (sinkPref_length_le Φ hk _ _ t) (by omega)
  | s => simp [portPref, padBlock_length, padBlock0m1_length Φ hk]; omega
  | _ => simp [portPref, padBlock_length]; omega

private theorem modPref_length_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length) (caller ret : QBFV Φ k)
    (lift : ModV M → QBFV Φ k) (u : ModV M) :
    (modPref Φ k M caller ret lift u).length ≤ 4 * k + 2 := by
  induction M generalizing caller ret with
  | noop => cases u <;> simp [modPref, padBlock_length] <;> omega
  | fail =>
    cases u with
    | sink t => dsimp [modPref]; exact le_trans (sinkPref_length_le Φ hk _ _ t) (by omega)
    | _ => simp [modPref, padBlock_length]; omega
  | port v kind slot =>
    dsimp [modPref]; exact le_trans (portPref_length_le Φ hk _ _ _ _ lift u) (by omega)
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | z
    · cases s <;> simp [modPref, padBlock_length] <;> omega
    · rcases z with z | z
      · exact ih0 _ _ _ z
      · exact ih1 _ _ _ z
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | z
    · cases c <;> simp [modPref, padBlock_length] <;> omega
    · rcases z with z | z
      · exact ih0 _ _ _ z
      · exact ih1 _ _ _ z
  | forallVar v s0 s1 body ih =>
    rcases u with f | z
    · cases f with
      | p j =>
        rcases j with ⟨j, hj⟩
        interval_cases j <;> (dsimp [modPref]; simp [padBlock_length]; omega)
      | _ => dsimp [modPref]; simp [padBlock_length]; omega
    · rcases z with z | ⟨i, pv⟩
      · exact ih _ _ _ z
      · rcases i with ⟨i, hi⟩
        interval_cases i <;>
          (dsimp [modPref]; exact le_trans (portPref_length_le Φ hk _ _ _ _ _ pv) (by omega))

private theorem rootPref_length_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (r : RootV) :
    (rootPref Φ k r).length ≤ 3 * k := by
  cases r <;> simp [rootPref, padBlock_length] <;> omega

private theorem bitPref_length_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (b : BitV Φ) :
    (bitPref Φ k b).length ≤ 3 * k + 1 := by
  unfold bitPref
  dsimp only
  have h1 := portVertList_length_le Φ k b.1 .f01 0 .inp
  have h2 := portVertList_length_le Φ k b.1 .f10 0 .c_
  have h3 := portVertList_length_le Φ k b.1 .f01 0 .c_
  have h4 := portVertList_length_le Φ k b.1 .f10 0 .inp
  have h5 := portVertList_length_le Φ k b.1 .r0 ((b.2.val - 3) / 4) .c_
  have h6 := portVertList_length_le Φ k b.1 .r1 ((b.2.val - 3) / 4) .c_
  have h7 := portVertList_length_le Φ k b.1 .r0 ((b.2.val - 3) / 4) .inp
  have h8 := portVertList_length_le Φ k b.1 .r1 ((b.2.val - 3) / 4) .inp
  split_ifs <;>
    simp only [List.length_append, List.length_cons, List.length_nil, padBlock_length] <;>
    omega

private theorem corePref_length_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : CoreV Φ) :
    (corePref Φ k u).length ≤ 4 * k + 2 := by
  cases u with
  | root r => exact le_trans (rootPref_length_le Φ hk r) (by omega)
  | mod m => exact modPref_length_le Φ hk _ _ _ _ m
  | bit b => exact le_trans (bitPref_length_le Φ hk b) (by omega)

/-- Maximum degree bound: every vertex of `qbfDegGraph Φ hk` has degree at most `4 * k + 2`. -/
theorem qbfDegGraph_degree_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : QBFDegV Φ k) :
    (qbfDegGraph Φ hk).degree u ≤ 4 * k + 2 := by
  have hdeg : (qbfDegGraph Φ hk).degree u = (qbfDegPref Φ k u).length :=
    listGraph_degree_eq_length' (qbfDegPref Φ k)
      (privPref_nodup (qbfPref Φ k) ReachQBF.padMate (qbfPref_nodup Φ hk))
      (privPref_irrefl (qbfPref Φ k) ReachQBF.padMate (qbfPref_irrefl Φ hk) padMate_ne)
      (privPref_symm (qbfPref Φ k) ReachQBF.padMate (qbfPref_symm Φ hk) padMate_involutive) u
  rw [hdeg]
  cases u with
  | inl c =>
    rw [qbfDegPref, privPref_length_inl]
    exact corePref_length_le Φ hk c
  | inr cp =>
    rcases cp with ⟨c, p⟩
    exact le_trans (privPref_length_inr_le (qbfPref Φ k) ReachQBF.padMate c p) (by omega)

/-- Specialization of `qbfDegGraph_degree_le` to `k = 2`: every vertex has degree at most `10`. -/
theorem qbfDegGraph_2_degree_le (Φ : QBF) (u : QBFDegV Φ 2) :
    (qbfDegGraph Φ (by omega : 2 ≤ 2)).degree u ≤ 10 :=
  qbfDegGraph_degree_le Φ (by omega) u

/-- Vertex count bound: `|QBFDegV Φ k| ≤ (4 * k - 3) * 104 * Φ.size` for every `k ≥ 1`. -/
theorem card_QBFDegV_le (Φ : QBF) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (QBFDegV Φ k) ≤ (4 * k - 3) * 104 * Φ.size := by
  have hcore : Fintype.card (CoreV Φ) ≤ 104 * Φ.size := by
    have h0 := card_QBFV_le Φ 0
    have hsum : Fintype.card (QBFV Φ 0) =
        Fintype.card (CoreV Φ) + Fintype.card (ReachQBF.PadV 0) := Fintype.card_sum
    have hpad0 : Fintype.card (ReachQBF.PadV 0) = 0 := by
      simp [ReachQBF.PadV]
    omega
  have hdeg : Fintype.card (QBFDegV Φ k) = (4 * k - 3) * Fintype.card (CoreV Φ) := by
    have h1 : Fintype.card (QBFDegV Φ k) =
        Fintype.card (CoreV Φ) + Fintype.card (CoreV Φ) * Fintype.card (ReachQBF.PadV k) := by
      simp [QBFDegV, PrivV, Fintype.card_sum, Fintype.card_prod]
    have hpad : Fintype.card (ReachQBF.PadV k) = 4 * (k - 1) := by
      simp [ReachQBF.PadV, Fintype.card_prod]
    rw [h1, hpad]
    have h4 : 1 + 4 * (k - 1) = 4 * k - 3 := by omega
    rw [← h4, Nat.add_mul, Nat.one_mul, Nat.mul_comm (4 * (k - 1))]
  rw [hdeg, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hcore

/-- Bounded-degree equivalence for every `k ≥ 2`: a `k`-stable matching is reachable from
`qbfDegStart Φ k` in `(qbfDegGraph Φ hk, (qbfDegProfile Φ hk).rank)` iff `Φ.eval = true`. -/
theorem reach_qbfDeg_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (qbfDegGraph Φ hk) (qbfDegProfile Φ hk).rank k (qbfDegStart Φ k) μ' ∧
           IsKStable (qbfDegGraph Φ hk) (qbfDegProfile Φ hk).rank k μ') ↔ Φ.eval = true := by
  have hpriv := reach_kStable_privPad_iff (qbfPref Φ k) ReachQBF.padMate
    (qbfPref_nodup Φ hk) (qbfPref_irrefl Φ hk) (qbfPref_symm Φ hk)
    padMate_involutive padMate_ne (qbfPref_pad_head Φ k) (by omega : 1 ≤ k) (qbfStart_pad Φ k)
  exact hpriv.trans (reach_qbf_iff Φ hk)

/-- Specialization of `reach_qbfDeg_iff` to `k = 2` (maximum degree at most `10`). -/
theorem reach_qbfDeg_2_iff (Φ : QBF) :
    (∃ μ', KReachable (qbfDegGraph Φ (by omega : 2 ≤ 2))
             (qbfDegProfile Φ (by omega : 2 ≤ 2)).rank 2 (qbfDegStart Φ 2) μ' ∧
           IsKStable (qbfDegGraph Φ (by omega : 2 ≤ 2))
             (qbfDegProfile Φ (by omega : 2 ≤ 2)).rank 2 μ') ↔ Φ.eval = true :=
  reach_qbfDeg_iff Φ (by omega)

/-- Existential summary for every `k ≥ 2`: there exist a finite graph `G` on at most
`(4 * k - 3) * 104 * Φ.size` vertices with maximum degree at most `4 * k + 2`, a strict preference
profile `p` on `G`, and an acceptable start matching `μ₀` such that reachability from `μ₀` to a
`k`-stable matching holds if and only if `Φ.eval = true`. -/
theorem exists_bounded_degree_profile_start_reach_kStable_iff_qbf (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching V),
      Fintype.card V ≤ (4 * k - 3) * 104 * Φ.size ∧
      (∀ u : V, G.degree u ≤ 4 * k + 2) ∧
      IsAcceptable G μ₀ ∧
      ((∃ μ', KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ') ↔ Φ.eval = true) :=
  ⟨QBFDegV Φ k, inferInstance, inferInstance, qbfDegGraph Φ hk, inferInstance, qbfDegProfile Φ hk,
    qbfDegStart Φ k, card_QBFDegV_le Φ (by omega), qbfDegGraph_degree_le Φ hk,
    qbfDegStart_isAcceptable Φ hk, reach_qbfDeg_iff Φ hk⟩

/-- Existential degree-10 summary for `k = 2`: there exist a finite graph `G` on at most
`520 * Φ.size` vertices with maximum degree at most `10`, a strict preference profile `p` on `G`,
and an acceptable start matching `μ₀` such that reachability from `μ₀` to a `2`-stable matching
holds if and only if `Φ.eval = true`. -/
theorem exists_deg10_profile_start_reach_2Stable_iff_qbf (Φ : QBF) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching V),
      Fintype.card V ≤ 520 * Φ.size ∧
      (∀ u : V, G.degree u ≤ 10) ∧
      IsAcceptable G μ₀ ∧
      ((∃ μ', KReachable G p.rank 2 μ₀ μ' ∧ IsKStable G p.rank 2 μ') ↔ Φ.eval = true) :=
  exists_bounded_degree_profile_start_reach_kStable_iff_qbf Φ (k := 2) (by omega)

end QBFBoundedDegree

end Roommates.Convergence.ReachQBFDeg
