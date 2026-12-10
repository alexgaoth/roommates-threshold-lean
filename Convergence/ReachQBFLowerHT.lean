import Convergence.ReachQBFDeg

/-!
Generic `HTGraph` framework for degree-`(2k + 1)` `k`-stable matching reductions (`k ≥ 2`).

Each core vertex `u : C` specifies four optional core neighbors `(si, wi, lo, hi)`
(strong-in, weak-in, low-out, high-out). Compiling `G : HTGraph C` with shared padding
`HTPad k = Bool × Fin (k - 1)` produces preference lists of length `≤ 2k + 1` on core
vertices, whose `k`-blocking dynamics for every `k ≥ 2` is governed by the `k`-independent
4-slot relation `HTWants`. Lifting through `Convergence.ReachQBFDeg.reach_kStable_privPad_iff`
yields a private-padding graph of maximum degree `≤ 2k + 1`.
-/

namespace Roommates.Convergence.ReachQBFLower

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.ReachQBF
open Roommates.Convergence.ReachQBFDeg

/-- Padding vertex type for `HTGraph`: two tiers (`false` = P0, `true` = P1) of `k - 1` pads. -/
abbrev HTPad (k : ℕ) := Bool × Fin (k - 1)

/-- Fixed-point-free involution pairing each `P0` pad with its matching `P1` pad. -/
def htPadMate {k : ℕ} : HTPad k → HTPad k := fun ⟨b, j⟩ => (!b, j)

theorem htPadMate_involutive {k : ℕ} : Function.Involutive (htPadMate (k := k)) := by
  intro ⟨b, j⟩; simp [htPadMate]

theorem htPadMate_ne {k : ℕ} (p : HTPad k) : htPadMate p ≠ p := by
  rcases p with ⟨b, j⟩
  intro h
  have hb := congrArg Prod.fst h
  cases b <;> simp [htPadMate] at hb

/-- Four-slot local neighborhood of a core vertex in an `HTGraph`. -/
structure HTNode (C : Type*) where
  si : Option C := none
  wi : Option C := none
  lo : Option C := none
  hi : Option C := none
  deriving DecidableEq

/-- Convert `Option α` to a 0- or 1-element list. -/
def optToList {α : Type*} : Option α → List α
  | none => []
  | some x => [x]

/-- Incoming core neighbors (`si`, `wi`) of an `HTNode`. -/
def HTNode.ins {C : Type*} (nd : HTNode C) : List C :=
  optToList nd.si ++ optToList nd.wi

/-- Outgoing core neighbors (`lo`, `hi`) of an `HTNode`. -/
def HTNode.outs {C : Type*} (nd : HTNode C) : List C :=
  optToList nd.lo ++ optToList nd.hi

/-- All core neighbors of an `HTNode` in `(si, wi, lo, hi)` order. -/
def HTNode.neighbors {C : Type*} (nd : HTNode C) : List C :=
  nd.ins ++ nd.outs

/-- `v` occupies an incoming slot (`si` or `wi`) of `nd`. -/
def HTNode.isIn {C : Type*} (nd : HTNode C) (v : C) : Prop :=
  nd.si = some v ∨ nd.wi = some v

/-- An `HTGraph` on finite core vertex set `C`: symmetric, irreflexive, duplicate-free 4-slot
neighborhoods with no mutual incoming edges. -/
structure HTGraph (C : Type*) [Fintype C] [DecidableEq C] where
  node : C → HTNode C
  nodup : ∀ u, (node u).neighbors.Nodup
  irrefl : ∀ u, u ∉ (node u).neighbors
  symm : ∀ u v, v ∈ (node u).neighbors → u ∈ (node v).neighbors
  noMutualIn : ∀ u v, (node u).isIn v → ¬ (node v).isIn u

/-- Tier-0 padding list of length `k - 1`. -/
def htPad0 (C : Type*) (k : ℕ) : List (C ⊕ HTPad k) :=
  (List.finRange (k - 1)).map fun j => Sum.inr (false, j)

/-- Shortened tier-0 padding list of length `k - 2` (for `k ≥ 2`). -/
def htPad0m1 (C : Type*) (k : ℕ) : List (C ⊕ HTPad k) :=
  (List.finRange (k - 2)).map fun j =>
    Sum.inr (false, ⟨j.val, by have := j.isLt; omega⟩)

/-- Tier-1 padding list of length `k - 1`. -/
def htPad1 (C : Type*) (k : ℕ) : List (C ⊕ HTPad k) :=
  (List.finRange (k - 1)).map fun j => Sum.inr (true, j)

/-- Whether core vertex `u` uses the shortened tier-0 pad `htPad0m1` before `outs`. -/
def HTNode.useShortPad0 {C : Type*} (nd : HTNode C) : Bool :=
  nd.lo.isSome && (nd.wi.isSome && (nd.si.isSome || !nd.si.isSome))
  -- Shorten the tier-0 pad whenever both `lo` and `wi` are present.

/-- Core preference list for `u : C` at parameter `k`. -/
def htCorePref {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) (u : C) : List (C ⊕ HTPad k) :=
  let nd := G.node u
  let ins := nd.ins.map Sum.inl
  let outs := nd.outs.map Sum.inl
  if outs.isEmpty then
    if ins.isEmpty then [] else ins ++ htPad0 C k
  else
    let mid := if nd.lo.isSome && nd.wi.isSome then htPad0m1 C k else htPad0 C k
    ins ++ mid ++ outs ++ htPad1 C k

/-- Shared-padding preference list on `C ⊕ HTPad k`. -/
noncomputable def htPref {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) : C ⊕ HTPad k → List (C ⊕ HTPad k)
  | .inl u => htCorePref G k u
  | .inr p =>
      Sum.inr (htPadMate p) ::
        ((Finset.univ : Finset C).toList.filter fun u =>
          (htCorePref G k u).any fun x => decide (x = Sum.inr p)).map Sum.inl

private theorem mem_optToList {α : Type*} {o : Option α} {x : α} :
    x ∈ optToList o ↔ o = some x := by
  cases o <;> simp [optToList, eq_comm]

private theorem length_optToList_le {α : Type*} (o : Option α) :
    (optToList o).length ≤ 1 := by
  cases o <;> simp [optToList]

private theorem htPad0_nodup (C : Type*) (k : ℕ) : (htPad0 C k).Nodup := by
  unfold htPad0
  exact (List.nodup_finRange _).map (by intro a b h; cases h; rfl)

private theorem htPad0m1_nodup (C : Type*) (k : ℕ) : (htPad0m1 C k).Nodup := by
  unfold htPad0m1
  exact (List.nodup_finRange _).map (by
    intro ⟨a, ha⟩ ⟨b, hb⟩ h; simp at h; subst h; rfl)

private theorem htPad1_nodup (C : Type*) (k : ℕ) : (htPad1 C k).Nodup := by
  unfold htPad1
  exact (List.nodup_finRange _).map (by intro a b h; cases h; rfl)

private theorem mem_htPad0 {C : Type*} {k : ℕ} {x : C ⊕ HTPad k} :
    x ∈ htPad0 C k → ∃ j, x = Sum.inr (false, j) := by
  simp only [htPad0, List.mem_map, List.mem_finRange, true_and]
  rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩

private theorem mem_htPad0m1 {C : Type*} {k : ℕ} {x : C ⊕ HTPad k} :
    x ∈ htPad0m1 C k → ∃ j, x = Sum.inr (false, j) := by
  simp only [htPad0m1, List.mem_map, List.mem_finRange, true_and]
  rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩

private theorem mem_htPad1 {C : Type*} {k : ℕ} {x : C ⊕ HTPad k} :
    x ∈ htPad1 C k → ∃ j, x = Sum.inr (true, j) := by
  simp only [htPad1, List.mem_map, List.mem_finRange, true_and]
  rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩

theorem mem_htCorePref_inl_iff {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) (u v : C) :
    Sum.inl v ∈ htCorePref G k u ↔ v ∈ (G.node u).neighbors := by
  unfold htCorePref HTNode.neighbors
  dsimp only
  split_ifs with h1 h2 h3
  · simp only [List.isEmpty_iff, List.map_eq_nil_iff] at h1 h2
    simp [h1, h2]
  · simp only [List.isEmpty_iff, List.map_eq_nil_iff] at h1
    simp only [h1, List.append_nil, List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right]
    constructor
    · rintro (hv | hpad)
      · exact hv
      · obtain ⟨_, h⟩ := mem_htPad0 hpad; cases h
    · exact Or.inl
  · simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right]
    constructor
    · rintro (((hv | h0) | hv) | h1)
      · exact Or.inl hv
      · obtain ⟨_, h⟩ := mem_htPad0m1 h0; cases h
      · exact Or.inr hv
      · obtain ⟨_, h⟩ := mem_htPad1 h1; cases h
    · rintro (hv | hv)
      · exact Or.inl (Or.inl (Or.inl hv))
      · exact Or.inl (Or.inr hv)
  · simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right]
    constructor
    · rintro (((hv | h0) | hv) | h1)
      · exact Or.inl hv
      · obtain ⟨_, h⟩ := mem_htPad0 h0; cases h
      · exact Or.inr hv
      · obtain ⟨_, h⟩ := mem_htPad1 h1; cases h
    · rintro (hv | hv)
      · exact Or.inl (Or.inl (Or.inl hv))
      · exact Or.inl (Or.inr hv)

theorem htCorePref_nodup {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) (u : C) : (htCorePref G k u).Nodup := by
  have hnb := G.nodup u
  unfold HTNode.neighbors at hnb
  rw [List.nodup_append] at hnb
  rcases hnb with ⟨hins, houts, hdisj⟩
  unfold htCorePref
  dsimp only
  split_ifs with h1 h2 h3
  · exact List.nodup_nil
  · rw [List.nodup_append]
    refine ⟨hins.map (fun _ _ h => Sum.inl.inj h), htPad0_nodup C k, ?_⟩
    intro a ha b hb hab; subst hab
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
    obtain ⟨_, h⟩ := mem_htPad0 hb; cases h
  · rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hins.map (fun _ _ h => Sum.inl.inj h), htPad0m1_nodup C k, ?_⟩,
      houts.map (fun _ _ h => Sum.inl.inj h), ?_⟩, htPad1_nodup C k, ?_⟩
    · intro a ha b hb hab; subst hab
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      obtain ⟨_, h⟩ := mem_htPad0m1 hb; cases h
    · intro a ha b hb hab; subst hab
      rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_map.mp ha with ⟨c', hc', heq⟩
        cases heq; exact hdisj c hc' c hc rfl
      · obtain ⟨_, h⟩ := mem_htPad0m1 ha; cases h
    · intro a ha b hb hab; subst hab
      obtain ⟨j, rfl⟩ := mem_htPad1 hb
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · rcases List.mem_map.mp ha with ⟨_, _, h⟩; cases h
        · obtain ⟨_, h⟩ := mem_htPad0m1 ha; cases h
      · rcases List.mem_map.mp ha with ⟨_, _, h⟩; cases h
  · rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hins.map (fun _ _ h => Sum.inl.inj h), htPad0_nodup C k, ?_⟩,
      houts.map (fun _ _ h => Sum.inl.inj h), ?_⟩, htPad1_nodup C k, ?_⟩
    · intro a ha b hb hab; subst hab
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      obtain ⟨_, h⟩ := mem_htPad0 hb; cases h
    · intro a ha b hb hab; subst hab
      rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_map.mp ha with ⟨c', hc', heq⟩
        cases heq; exact hdisj c hc' c hc rfl
      · obtain ⟨_, h⟩ := mem_htPad0 ha; cases h
    · intro a ha b hb hab; subst hab
      obtain ⟨j, rfl⟩ := mem_htPad1 hb
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · rcases List.mem_map.mp ha with ⟨_, _, h⟩; cases h
        · obtain ⟨_, h⟩ := mem_htPad0 ha; cases h
      · rcases List.mem_map.mp ha with ⟨_, _, h⟩; cases h

theorem htPref_nodup {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) (x : C ⊕ HTPad k) : (htPref G k x).Nodup := by
  cases x with
  | inl u => exact htCorePref_nodup G k u
  | inr p =>
    dsimp [htPref]
    rw [List.nodup_cons]
    refine ⟨?_, ((Finset.nodup_toList _).filter _).map (fun _ _ h => Sum.inl.inj h)⟩
    simp

theorem htPref_irrefl {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) (x : C ⊕ HTPad k) : x ∉ htPref G k x := by
  cases x with
  | inl u =>
    dsimp [htPref]
    rw [mem_htCorePref_inl_iff]
    exact G.irrefl u
  | inr p =>
    dsimp [htPref]
    simp [(htPadMate_ne p).symm]

theorem htPref_symm {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) (x y : C ⊕ HTPad k) (h : y ∈ htPref G k x) :
    x ∈ htPref G k y := by
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      dsimp [htPref] at h ⊢
      rw [mem_htCorePref_inl_iff] at h ⊢
      exact G.symm u v h
    | inr p =>
      dsimp [htPref] at h ⊢
      apply List.mem_cons_of_mem
      rw [List.mem_map]
      refine ⟨u, List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ u), ?_⟩, rfl⟩
      exact List.any_eq_true.mpr ⟨.inr p, h, by simp⟩
  | inr p =>
    cases y with
    | inl v =>
      dsimp [htPref] at h ⊢
      rcases List.mem_cons.mp h with heq | hmem
      · cases heq
      · rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
        cases heq
        rcases List.any_eq_true.mp (List.mem_filter.mp hu).2 with ⟨z, hz, hzEq⟩
        have hz' : z = .inr p := of_decide_eq_true hzEq
        exact hz' ▸ hz
    | inr q =>
      dsimp [htPref] at h ⊢
      rcases List.mem_cons.mp h with heq | hmem
      · have hq : q = htPadMate p := Sum.inr.inj heq
        subst hq
        simp [htPadMate_involutive p]
      · rcases List.mem_map.mp hmem with ⟨_, _, heq⟩; cases heq

theorem htPref_pad_head {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) (p : HTPad k) :
    ∃ rest, htPref G k (.inr p) = .inr (htPadMate p) :: rest :=
  ⟨_, rfl⟩

theorem htCorePref_length_le {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {k : ℕ} (hk : 2 ≤ k) (u : C) :
    (htCorePref G k u).length ≤ 2 * k + 1 := by
  unfold htCorePref
  dsimp only
  have hlen0 : (htPad0 C k).length = k - 1 := by simp [htPad0]
  have hlen0m : (htPad0m1 C k).length = k - 2 := by simp [htPad0m1]
  have hlen1 : (htPad1 C k).length = k - 1 := by simp [htPad1]
  cases hsi : (G.node u).si <;> cases hwi : (G.node u).wi <;>
    cases hlo : (G.node u).lo <;> cases hhi : (G.node u).hi <;>
    simp [HTNode.ins, HTNode.outs, optToList, hsi, hwi, hlo, hhi, hlen0, hlen0m, hlen1] <;>
    omega

/-! ### `k`-independent `HTGraph` dynamics -/

/-- Acceptable matching on the core vertex set `C`. -/
def HTAccept {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (μ : Matching C) : Prop :=
  ∀ u, μ.val u = u ∨ μ.val u ∈ (G.node u).neighbors

/-- `u` `k`-prefers core neighbor `v` over its current partner `cur` (`cur = u` means unmatched). -/
def HTWants {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (u cur v : C) : Prop :=
  v ∈ (G.node u).neighbors ∧
    (cur = u ∨
      ((G.node u).si = some v ∧ cur ∈ (G.node u).outs) ∨
      ((G.node u).wi = some v ∧ (G.node u).hi = some cur))

/-- Core `k`-blocking pair `(u, v)` in `G` at core matching `μ`. -/
def HTBlocking {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (μ : Matching C) (u v : C) : Prop :=
  v ∈ (G.node u).neighbors ∧ μ.val u ≠ v ∧ HTWants G u (μ.val u) v ∧ HTWants G v (μ.val v) u

/-- One core blocking step in `G`. -/
def HTStep {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (μ μ' : Matching C) : Prop :=
  HTAccept G μ ∧ ∃ (u v : C) (hb : HTBlocking G μ u v),
    μ' = blockingMove μ (fun (h : u = v) => G.irrefl u (h ▸ hb.1)) hb.2.1

/-- Zero or more core blocking steps in `G`. -/
def HTReachable {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) : Matching C → Matching C → Prop :=
  Relation.ReflTransGen (HTStep G)

/-- Core stability in `G`. -/
def HTStable {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (μ : Matching C) : Prop :=
  HTAccept G μ ∧ ∀ u v, ¬ HTBlocking G μ u v

/-- Every matched-matched pair cannot `HTBlocking` because `G.noMutualIn`. -/
theorem ht_no_double_divorce {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {μ : Matching C} {u v : C} (hb : HTBlocking G μ u v) :
    μ.val u = u ∨ μ.val v = v := by
  by_contra h
  push_neg at h
  rcases h with ⟨hu, hv⟩
  have h1 : (G.node u).isIn v := by
    rcases hb.2.2.1.2 with heq | ⟨hsi, _⟩ | ⟨hwi, _⟩
    · exact (hu heq).elim
    · exact Or.inl hsi
    · exact Or.inr hwi
  have h2 : (G.node v).isIn u := by
    rcases hb.2.2.2.2 with heq | ⟨hsi, _⟩ | ⟨hwi, _⟩
    · exact (hv heq).elim
    · exact Or.inl hsi
    · exact Or.inr hwi
  exact G.noMutualIn u v h1 h2

/-- Unique-single invariant: `μ` has a unique unmatched core vertex `s`. -/
def HTUniqueSingle {C : Type*} (μ : Matching C) : Prop :=
  ∃ s : C, ∀ x : C, μ.val x = x ↔ x = s

theorem ht_unique_single_step {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {μ μ' : Matching C}
    (hs : HTUniqueSingle μ) (hstep : HTStep G μ μ') : HTUniqueSingle μ' := by
  rcases hs with ⟨s, hs⟩
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hb.1)
  have hndd := ht_no_double_divorce G hb
  rcases hndd with hu | hv
  · have hus : u = s := (hs u).mp hu
    have hvs : v ≠ s := fun h => huv (hus.trans h.symm)
    have hmv : μ.val v ≠ v := fun h => hvs ((hs v).mp h)
    have hmv_ne_u : μ.val v ≠ u := fun h => hb.2.1 (by rw [← h, μ.prop v])
    refine ⟨μ.val v, fun x => ?_⟩
    change blockingMoveFun μ u v x = x ↔ x = μ.val v
    unfold blockingMoveFun
    split_ifs with h1 h2 h3
    · exact ⟨fun h => (huv (h1.symm.trans h.symm)).elim, fun h => (hmv_ne_u (h.symm.trans h1)).elim⟩
    · exact ⟨fun h => (huv (h.trans h2)).elim, fun h => (hmv (h.symm.trans h2)).elim⟩
    · rcases h3 with h3 | h3
      · exact (h1 (h3.trans hu)).elim
      · exact ⟨fun _ => h3, fun _ => rfl⟩
    · constructor
      · intro hx; exact (h1 (((hs x).mp hx).trans hus.symm)).elim
      · intro hx; exact (h3 (Or.inr hx)).elim
  · have hvs : v = s := (hs v).mp hv
    have hus : u ≠ s := fun h => huv (h.trans hvs.symm)
    have hmu : μ.val u ≠ u := fun h => hus ((hs u).mp h)
    refine ⟨μ.val u, fun x => ?_⟩
    change blockingMoveFun μ u v x = x ↔ x = μ.val u
    unfold blockingMoveFun
    split_ifs with h1 h2 h3
    · exact ⟨fun h => (huv (h1.symm.trans h.symm)).elim, fun h => (hmu (h1.symm.trans h).symm).elim⟩
    · exact ⟨fun h => (huv (h.trans h2)).elim, fun h => (hb.2.1 (h2.symm.trans h).symm).elim⟩
    · rcases h3 with h3 | h3
      · exact ⟨fun _ => h3, fun _ => rfl⟩
      · exact (h2 (h3.trans hv)).elim
    · constructor
      · intro hx; exact (h2 (((hs x).mp hx).trans hvs.symm)).elim
      · intro hx; exact (h3 (Or.inl hx)).elim

theorem ht_unique_single_reachable {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {μ μ' : Matching C}
    (hs : HTUniqueSingle μ) (hr : HTReachable G μ μ') : HTUniqueSingle μ' := by
  induction hr with
  | refl => exact hs
  | tail _ hstep ih => exact ht_unique_single_step G ih hstep

/-! ### Exact equivalence between `HTWants` and `listRank (htPref G k)` for `k ≥ 2` -/

private theorem not_mem_htPad0_inl {C : Type*} {k : ℕ} (v : C) :
    Sum.inl v ∉ htPad0 C k := by
  intro h; obtain ⟨_, h'⟩ := mem_htPad0 h; cases h'

private theorem not_mem_htPad0m1_inl {C : Type*} {k : ℕ} (v : C) :
    Sum.inl v ∉ htPad0m1 C k := by
  intro h; obtain ⟨_, h'⟩ := mem_htPad0m1 h; cases h'

private theorem idxOf_cons_head {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    (a :: l).idxOf a = 0 := by simp

private theorem idxOf_cons_tail {α : Type*} [DecidableEq α] {a b : α} (h : b ≠ a) (l : List α) :
    (b :: l).idxOf a = l.idxOf a + 1 := by
  simp [List.idxOf_cons, beq_false_of_ne h]

private theorem idxOf_append_right {α : Type*} [DecidableEq α] {a : α} {l₁ l₂ : List α}
    (h : a ∉ l₁) : (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a :=
  List.idxOf_append_of_notMem h

private theorem listRank_htCore_si {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) {u v : C} (hsi : (G.node u).si = some v) :
    listRank (htPref G k) (.inl u) (.inl v) = 1 := by
  have hv : v ∈ (G.node u).neighbors := by simp [HTNode.neighbors, HTNode.ins, optToList, hsi]
  rw [listRank_of_mem (htPref G k) (htPref_irrefl G k) ((mem_htCorePref_inl_iff G k u v).mpr hv)]
  dsimp [htPref]; unfold htCorePref; dsimp only
  split_ifs with h1 h2 h3
  · simp [HTNode.ins, optToList, hsi] at h2
  · simp only [HTNode.ins, optToList, hsi, List.cons_append, List.map_cons, idxOf_cons_head]
  · simp only [HTNode.ins, optToList, hsi, List.cons_append, List.map_cons, idxOf_cons_head]
  · simp only [HTNode.ins, optToList, hsi, List.cons_append, List.map_cons, idxOf_cons_head]

private theorem listRank_htCore_wi {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) {u v : C} (hwi : (G.node u).wi = some v) :
    listRank (htPref G k) (.inl u) (.inl v) = (optToList (G.node u).si).length + 1 := by
  have hv : v ∈ (G.node u).neighbors := by simp [HTNode.neighbors, HTNode.ins, optToList, hwi]
  rw [listRank_of_mem (htPref G k) (htPref_irrefl G k) ((mem_htCorePref_inl_iff G k u v).mpr hv)]
  have hnodup := G.nodup u
  unfold HTNode.neighbors HTNode.ins at hnodup
  dsimp [htPref]; unfold htCorePref; dsimp only
  cases hsi : (G.node u).si with
  | none =>
    split_ifs with h1 h2 h3
    · simp [HTNode.ins, optToList, hsi, hwi] at h2
    · simp only [HTNode.ins, optToList, hsi, hwi, List.nil_append, List.map_cons,
        List.cons_append, idxOf_cons_head, List.length_nil]
    · simp only [HTNode.ins, optToList, hsi, hwi, List.nil_append, List.map_cons,
        List.cons_append, idxOf_cons_head, List.length_nil]
    · simp only [HTNode.ins, optToList, hsi, hwi, List.nil_append, List.map_cons,
        List.cons_append, idxOf_cons_head, List.length_nil]
  | some s =>
    have hne : (Sum.inl s : C ⊕ HTPad k) ≠ Sum.inl v := by
      simp [optToList, hsi, hwi] at hnodup
      intro h; exact hnodup.1.1 (Sum.inl.inj h)
    split_ifs with h1 h2 h3
    · simp [HTNode.ins, optToList, hsi, hwi] at h2
    · simp only [HTNode.ins, optToList, hsi, hwi, List.cons_append, List.nil_append, List.map_cons,
        idxOf_cons_tail hne, idxOf_cons_head, List.length_singleton]
    · simp only [HTNode.ins, optToList, hsi, hwi, List.cons_append, List.nil_append, List.map_cons,
        idxOf_cons_tail hne, idxOf_cons_head, List.length_singleton]
    · simp only [HTNode.ins, optToList, hsi, hwi, List.cons_append, List.nil_append, List.map_cons,
        idxOf_cons_tail hne, idxOf_cons_head, List.length_singleton]

private theorem listRank_htCore_lo {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) {u v : C} (hlo : (G.node u).lo = some v) :
    listRank (htPref G k) (.inl u) (.inl v) =
      (G.node u).ins.length + (if (G.node u).wi.isSome then k - 2 else k - 1) + 1 := by
  have hv : v ∈ (G.node u).neighbors := by simp [HTNode.neighbors, HTNode.outs, optToList, hlo]
  rw [listRank_of_mem (htPref G k) (htPref_irrefl G k) ((mem_htCorePref_inl_iff G k u v).mpr hv)]
  have hnodup := G.nodup u
  unfold HTNode.neighbors at hnodup
  rw [List.nodup_append] at hnodup
  have hv_not_ins : v ∉ (G.node u).ins := fun hmem =>
    hnodup.2.2 v hmem v (by simp [HTNode.outs, optToList, hlo]) rfl
  have h_not_in_map : (Sum.inl v : C ⊕ HTPad k) ∉ (G.node u).ins.map Sum.inl := by simp [hv_not_ins]
  dsimp [htPref]; unfold htCorePref; dsimp only
  have houts_ne : ((G.node u).outs.map (Sum.inl (β := HTPad k))).isEmpty = false := by
    simp [HTNode.outs, optToList, hlo]
  rw [if_neg (by simp [houts_ne])]
  simp only [hlo, Option.isSome_some, Bool.true_and]
  split_ifs with hwi
  · rw [List.append_assoc, List.append_assoc, idxOf_append_right h_not_in_map,
      idxOf_append_right (not_mem_htPad0m1_inl v)]
    simp only [HTNode.outs, optToList, hlo, List.cons_append, List.map_cons, idxOf_cons_head,
      List.length_map, htPad0m1, List.length_finRange, Nat.add_zero]
  · rw [List.append_assoc, List.append_assoc, idxOf_append_right h_not_in_map,
      idxOf_append_right (not_mem_htPad0_inl v)]
    simp only [HTNode.outs, optToList, hlo, List.cons_append, List.map_cons, idxOf_cons_head,
      List.length_map, htPad0, List.length_finRange, Nat.add_zero]

private theorem listRank_htCore_hi {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) {u v : C} (hhi : (G.node u).hi = some v) :
    listRank (htPref G k) (.inl u) (.inl v) =
      (G.node u).ins.length +
      (if (G.node u).lo.isSome && (G.node u).wi.isSome then k - 2 else k - 1) +
      (optToList (G.node u).lo).length + 1 := by
  have hv : v ∈ (G.node u).neighbors := by simp [HTNode.neighbors, HTNode.outs, optToList, hhi]
  rw [listRank_of_mem (htPref G k) (htPref_irrefl G k) ((mem_htCorePref_inl_iff G k u v).mpr hv)]
  have hnodup := G.nodup u
  unfold HTNode.neighbors at hnodup
  rw [List.nodup_append] at hnodup
  have hv_not_ins : v ∉ (G.node u).ins := fun hmem =>
    hnodup.2.2 v hmem v (by simp [HTNode.outs, optToList, hhi]) rfl
  have h_not_in_map : (Sum.inl v : C ⊕ HTPad k) ∉ (G.node u).ins.map Sum.inl := by simp [hv_not_ins]
  dsimp [htPref]; unfold htCorePref; dsimp only
  have houts_ne : ((G.node u).outs.map (Sum.inl (β := HTPad k))).isEmpty = false := by
    simp [HTNode.outs, optToList, hhi]
  rw [if_neg (by simp [houts_ne])]
  cases hlo : (G.node u).lo with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [List.append_assoc, List.append_assoc, idxOf_append_right h_not_in_map,
      idxOf_append_right (not_mem_htPad0_inl v)]
    simp only [HTNode.outs, optToList, hlo, hhi, List.nil_append, List.cons_append, List.map_cons,
      idxOf_cons_head, List.length_map, htPad0, List.length_finRange, List.length_nil, Nat.add_zero]
  | some l =>
    have hne : (Sum.inl l : C ⊕ HTPad k) ≠ Sum.inl v := by
      have houts_nd := hnodup.2.1
      simp [HTNode.outs, optToList, hlo, hhi] at houts_nd
      intro h; exact houts_nd (Sum.inl.inj h)
    simp only [Option.isSome_some, Bool.true_and]
    split_ifs with hwi
    · rw [List.append_assoc, List.append_assoc, idxOf_append_right h_not_in_map,
        idxOf_append_right (not_mem_htPad0m1_inl v)]
      simp only [HTNode.outs, optToList, hlo, hhi, List.cons_append, List.nil_append, List.map_cons,
        idxOf_cons_tail hne, idxOf_cons_head, List.length_map, htPad0m1, List.length_finRange,
        List.length_singleton, Nat.zero_add]
      omega
    · rw [List.append_assoc, List.append_assoc, idxOf_append_right h_not_in_map,
        idxOf_append_right (not_mem_htPad0_inl v)]
      simp only [HTNode.outs, optToList, hlo, hhi, List.cons_append, List.nil_append, List.map_cons,
        idxOf_cons_tail hne, idxOf_cons_head, List.length_map, htPad0, List.length_finRange,
        List.length_singleton, Nat.zero_add]
      omega

private theorem listRank_htCore_add_k_le {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {k : ℕ} (hk : 2 ≤ k) {u v : C} (hv : v ∈ (G.node u).neighbors) :
    listRank (htPref G k) (.inl u) (.inl v) + k ≤ listRank (htPref G k) (.inl u) (.inl u) := by
  rw [listRank_self]; dsimp [htPref]
  have hmem : (G.node u).si = some v ∨ (G.node u).wi = some v ∨
      (G.node u).lo = some v ∨ (G.node u).hi = some v := by
    unfold HTNode.neighbors HTNode.ins HTNode.outs at hv
    simp only [List.mem_append, mem_optToList] at hv
    rcases hv with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hlen0 : (htPad0 C k).length = k - 1 := by simp [htPad0]
  have hlen0m : (htPad0m1 C k).length = k - 2 := by simp [htPad0m1]
  have hlen1 : (htPad1 C k).length = k - 1 := by simp [htPad1]
  rcases hmem with hsi | hwi | hlo | hhi
  · rw [listRank_htCore_si G k hsi]
    unfold htCorePref; dsimp only
    cases hwi : (G.node u).wi <;> cases hlo : (G.node u).lo <;> cases hhi : (G.node u).hi <;>
      simp [HTNode.ins, HTNode.outs, optToList, hsi, hwi, hlo, hhi, hlen0, hlen0m, hlen1] <;> omega
  · rw [listRank_htCore_wi G k hwi]
    unfold htCorePref; dsimp only
    cases hsi : (G.node u).si <;> cases hlo : (G.node u).lo <;> cases hhi : (G.node u).hi <;>
      simp [HTNode.ins, HTNode.outs, optToList, hsi, hwi, hlo, hhi, hlen0, hlen0m, hlen1] <;> omega
  · rw [listRank_htCore_lo G k hlo]
    unfold htCorePref; dsimp only
    cases hsi : (G.node u).si <;> cases hwi : (G.node u).wi <;> cases hhi : (G.node u).hi <;>
      simp [HTNode.ins, HTNode.outs, optToList, hsi, hwi, hlo, hhi, hlen0, hlen0m, hlen1] <;> omega
  · rw [listRank_htCore_hi G k hhi]
    unfold htCorePref; dsimp only
    cases hsi : (G.node u).si <;> cases hwi : (G.node u).wi <;> cases hlo : (G.node u).lo <;>
      simp [HTNode.ins, HTNode.outs, optToList, hsi, hwi, hlo, hhi, hlen0, hlen0m, hlen1] <;> omega

/-- For every `k ≥ 2`, `HTWants G u cur v` is exact for `listRank (htPref G k)` gain `≥ k`. -/
theorem htWants_iff_listRank {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {k : ℕ} (hk : 2 ≤ k) {u cur v : C}
    (hv : v ∈ (G.node u).neighbors)
    (hcur : cur = u ∨ cur ∈ (G.node u).neighbors) :
    HTWants G u cur v ↔
      listRank (htPref G k) (.inl u) (.inl v) + k ≤
        listRank (htPref G k) (.inl u) (.inl cur) := by
  rcases hcur with rfl | hcur_nb
  · simp only [HTWants, hv, true_or, and_self, true_iff]
    exact listRank_htCore_add_k_le G hk hv
  · have hcur_ne_u : cur ≠ u := fun h => G.irrefl u (h ▸ hcur_nb)
    have hsplit : ∀ w, w ∈ (G.node u).neighbors →
        (G.node u).si = some w ∨ (G.node u).wi = some w ∨
        (G.node u).lo = some w ∨ (G.node u).hi = some w := by
      intro w hw
      unfold HTNode.neighbors HTNode.ins HTNode.outs at hw
      simp only [List.mem_append, mem_optToList] at hw
      rcases hw with (h | h) | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hnd := G.nodup u
    have hsi_ne_wi : ∀ a b, (G.node u).si = some a → (G.node u).wi = some b → a ≠ b := by
      intro a b ha hb; unfold HTNode.neighbors HTNode.ins at hnd
      simp [optToList, ha, hb] at hnd; exact hnd.1.1
    have hsi_ne_lo : ∀ a b, (G.node u).si = some a → (G.node u).lo = some b → a ≠ b := by
      intro a b ha hb; unfold HTNode.neighbors HTNode.ins HTNode.outs at hnd
      rw [List.nodup_append] at hnd
      exact hnd.2.2 a (by simp [optToList, ha]) b (by simp [optToList, hb])
    have hsi_ne_hi : ∀ a b, (G.node u).si = some a → (G.node u).hi = some b → a ≠ b := by
      intro a b ha hb; unfold HTNode.neighbors HTNode.ins HTNode.outs at hnd
      rw [List.nodup_append] at hnd
      exact hnd.2.2 a (by simp [optToList, ha]) b (by simp [optToList, hb])
    have hwi_ne_lo : ∀ a b, (G.node u).wi = some a → (G.node u).lo = some b → a ≠ b := by
      intro a b ha hb; unfold HTNode.neighbors HTNode.ins HTNode.outs at hnd
      rw [List.nodup_append] at hnd
      exact hnd.2.2 a (by simp [optToList, ha]) b (by simp [optToList, hb])
    have hwi_ne_hi : ∀ a b, (G.node u).wi = some a → (G.node u).hi = some b → a ≠ b := by
      intro a b ha hb; unfold HTNode.neighbors HTNode.ins HTNode.outs at hnd
      rw [List.nodup_append] at hnd
      exact hnd.2.2 a (by simp [optToList, ha]) b (by simp [optToList, hb])
    have hlo_ne_hi : ∀ a b, (G.node u).lo = some a → (G.node u).hi = some b → a ≠ b := by
      intro a b ha hb; unfold HTNode.neighbors HTNode.outs at hnd
      rw [List.nodup_append] at hnd
      have ho := hnd.2.1; simp [optToList, ha, hb] at ho; exact ho
    rcases hsplit v hv with hv_si | hv_wi | hv_lo | hv_hi <;>
    rcases hsplit cur hcur_nb with hc_si | hc_wi | hc_lo | hc_hi
    · rw [listRank_htCore_si G k hv_si, listRank_htCore_si G k hc_si]
      have hne_wi : (G.node u).wi ≠ some v := fun hw => hsi_ne_wi v v hv_si hw rfl
      have hc_not_out : cur ∉ (G.node u).outs := by
        unfold HTNode.outs; simp only [List.mem_append, mem_optToList, not_or]
        exact ⟨fun h => hsi_ne_lo cur cur hc_si h rfl, fun h => hsi_ne_hi cur cur hc_si h rfl⟩
      simp [HTWants, hv, hcur_ne_u, hv_si, hne_wi, hc_not_out]; omega
    · rw [listRank_htCore_si G k hv_si, listRank_htCore_wi G k hc_wi]
      have hne_wi : (G.node u).wi ≠ some v := fun hw => hsi_ne_wi v v hv_si hw rfl
      have hc_not_out : cur ∉ (G.node u).outs := by
        unfold HTNode.outs; simp only [List.mem_append, mem_optToList, not_or]
        exact ⟨fun h => hwi_ne_lo cur cur hc_wi h rfl, fun h => hwi_ne_hi cur cur hc_wi h rfl⟩
      simp [HTWants, hv, hcur_ne_u, hv_si, hne_wi, hc_not_out, optToList]; omega
    · rw [listRank_htCore_si G k hv_si, listRank_htCore_lo G k hc_lo]
      have hc_out : cur ∈ (G.node u).outs := by simp [HTNode.outs, optToList, hc_lo]
      simp only [HTWants, hv, hcur_ne_u, false_or, hv_si, hc_out, and_self, true_or, true_iff]
      cases hwi : (G.node u).wi <;> simp [HTNode.ins, optToList, hv_si, hwi] <;> omega
    · rw [listRank_htCore_si G k hv_si, listRank_htCore_hi G k hc_hi]
      have hc_out : cur ∈ (G.node u).outs := by simp [HTNode.outs, optToList, hc_hi]
      simp only [HTWants, hv, hcur_ne_u, false_or, hv_si, hc_out, and_self, true_or, true_iff]
      cases hwi : (G.node u).wi <;> cases hlo : (G.node u).lo <;>
        simp [HTNode.ins, optToList, hv_si, hwi] <;> omega
    · rw [listRank_htCore_wi G k hv_wi, listRank_htCore_si G k hc_si]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_wi v v hs hv_wi rfl
      have hne_hi : (G.node u).hi ≠ some cur := fun hh => hsi_ne_hi cur cur hc_si hh rfl
      simp [HTWants, hv, hcur_ne_u, hne_si, hne_hi, optToList]; omega
    · rw [listRank_htCore_wi G k hv_wi, listRank_htCore_wi G k hc_wi]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_wi v v hs hv_wi rfl
      have hne_hi : (G.node u).hi ≠ some cur := fun hh => hwi_ne_hi cur cur hc_wi hh rfl
      simp [HTWants, hv, hcur_ne_u, hne_si, hne_hi]; omega
    · rw [listRank_htCore_wi G k hv_wi, listRank_htCore_lo G k hc_lo]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_wi v v hs hv_wi rfl
      have hne_hi : (G.node u).hi ≠ some cur := fun hh => hlo_ne_hi cur cur hc_lo hh rfl
      simp only [HTWants, hv, hcur_ne_u, hne_si, false_and, hne_hi, and_false, or_self,
        false_iff, not_le, hv_wi, Option.isSome_some, ite_true]
      cases hsi : (G.node u).si <;> simp [HTNode.ins, optToList, hsi, hv_wi] <;> omega
    · rw [listRank_htCore_wi G k hv_wi, listRank_htCore_hi G k hc_hi]
      simp only [HTWants, hv, hcur_ne_u, hv_wi, hc_hi, and_self, or_true, true_iff]
      cases hsi : (G.node u).si <;> cases hlo : (G.node u).lo <;>
        simp [HTNode.ins, optToList, hsi, hv_wi] <;> omega
    · rw [listRank_htCore_lo G k hv_lo, listRank_htCore_si G k hc_si]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_lo v v hs hv_lo rfl
      have hne_wi : (G.node u).wi ≠ some v := fun hw => hwi_ne_lo v v hw hv_lo rfl
      simp [HTWants, hv, hcur_ne_u, hne_si, hne_wi]; omega
    · rw [listRank_htCore_lo G k hv_lo, listRank_htCore_wi G k hc_wi]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_lo v v hs hv_lo rfl
      have hne_cv : cur ≠ v := hwi_ne_lo cur v hc_wi hv_lo
      simp [HTWants, hv, hcur_ne_u, hne_si, hc_wi, hne_cv]
      cases hsi : (G.node u).si <;> simp [HTNode.ins, optToList, hsi, hc_wi] <;> omega
    · rw [listRank_htCore_lo G k hv_lo, listRank_htCore_lo G k hc_lo]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_lo v v hs hv_lo rfl
      have hne_wi : (G.node u).wi ≠ some v := fun hw => hwi_ne_lo v v hw hv_lo rfl
      simp [HTWants, hv, hcur_ne_u, hne_si, hne_wi]; omega
    · rw [listRank_htCore_lo G k hv_lo, listRank_htCore_hi G k hc_hi]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_lo v v hs hv_lo rfl
      have hne_wi : (G.node u).wi ≠ some v := fun hw => hwi_ne_lo v v hw hv_lo rfl
      simp [HTWants, hv, hcur_ne_u, hne_si, hne_wi, hv_lo, optToList]
      omega
    · rw [listRank_htCore_hi G k hv_hi, listRank_htCore_si G k hc_si]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_hi v v hs hv_hi rfl
      have hne_wi : (G.node u).wi ≠ some v := fun hw => hwi_ne_hi v v hw hv_hi rfl
      simp [HTWants, hv, hcur_ne_u, hne_si, hne_wi]; omega
    · rw [listRank_htCore_hi G k hv_hi, listRank_htCore_wi G k hc_wi]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_hi v v hs hv_hi rfl
      have hne_wi : (G.node u).wi ≠ some v := fun hw => hwi_ne_hi v v hw hv_hi rfl
      simp [HTWants, hv, hcur_ne_u, hne_si, hne_wi]
      cases hsi : (G.node u).si <;> cases hlo : (G.node u).lo <;>
        simp [HTNode.ins, optToList, hsi, hc_wi] <;> omega
    · rw [listRank_htCore_hi G k hv_hi, listRank_htCore_lo G k hc_lo]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_hi v v hs hv_hi rfl
      have hne_wi : (G.node u).wi ≠ some v := fun hw => hwi_ne_hi v v hw hv_hi rfl
      simp [HTWants, hv, hcur_ne_u, hne_si, hne_wi, hc_lo, optToList]
      omega
    · rw [listRank_htCore_hi G k hv_hi, listRank_htCore_hi G k hc_hi]
      have hne_si : (G.node u).si ≠ some v := fun hs => hsi_ne_hi v v hs hv_hi rfl
      have hne_wi : (G.node u).wi ≠ some v := fun hw => hwi_ne_hi v v hw hv_hi rfl
      simp [HTWants, hv, hcur_ne_u, hne_si, hne_wi]; omega

/-! ### Equivalence between `HTGraph` core dynamics and private-padding `k`-dynamics -/

/-- Lift a core matching `μ : Matching C` to the shared-padding vertex set `C ⊕ HTPad k`. -/
def htLiftSharedFun {C : Type*} {k : ℕ} (μ : Matching C) : C ⊕ HTPad k → C ⊕ HTPad k
  | .inl u => .inl (μ.val u)
  | .inr p => .inr (htPadMate p)

private theorem htLiftSharedFun_involutive {C : Type*} {k : ℕ} (μ : Matching C) :
    Function.Involutive (htLiftSharedFun (k := k) μ) := by
  intro x; cases x with
  | inl u => simp [htLiftSharedFun, μ.prop u]
  | inr p => simp [htLiftSharedFun, htPadMate_involutive p]

def htLiftShared {C : Type*} (k : ℕ) (μ : Matching C) : Matching (C ⊕ HTPad k) :=
  ⟨⟨htLiftSharedFun μ, htLiftSharedFun μ,
    htLiftSharedFun_involutive μ, htLiftSharedFun_involutive μ⟩,
   htLiftSharedFun_involutive μ⟩

/-- Shared-padding graph of `G`. -/
noncomputable def htSharedGraph {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) : SimpleGraph (C ⊕ HTPad k) :=
  listGraph (htPref G k) (htPref_irrefl G k) (htPref_symm G k)

noncomputable instance htSharedGraphDecidable {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) : DecidableRel (htSharedGraph G k).Adj :=
  listGraphDecidable (htPref G k) (htPref_irrefl G k) (htPref_symm G k)

/-- Shared-padding profile of `G`. -/
noncomputable def htSharedProfile {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) : GraphProfile (htSharedGraph G k) :=
  listProfile (htPref G k) (htPref_nodup G k) (htPref_irrefl G k) (htPref_symm G k)

private theorem htAccept_iff_shared {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) (μ : Matching C) :
    HTAccept G μ ↔ IsAcceptable (htSharedGraph G k) (htLiftShared k μ) := by
  constructor
  · intro hacc x
    cases x with
    | inl u =>
      rcases hacc u with hu | hnb
      · exact Or.inl (by change Sum.inl (μ.val u) = Sum.inl u; rw [hu])
      · right; change Sum.inl (μ.val u) ∈ htPref G k (.inl u)
        exact (mem_htCorePref_inl_iff G k u (μ.val u)).mpr hnb
    | inr p =>
      right; change Sum.inr (htPadMate p) ∈ htPref G k (.inr p)
      simp [htPref]
  · intro hacc u
    rcases hacc (.inl u) with hu | hnb
    · exact Or.inl (Sum.inl.inj hu)
    · exact Or.inr ((mem_htCorePref_inl_iff G k u (μ.val u)).mp hnb)

private theorem ht_no_pad_blocking {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {k : ℕ} (hk : 2 ≤ k) {μ : Matching C}
    {x : C ⊕ HTPad k} {p : HTPad k} :
    ¬ IsKBlockingPair (htSharedGraph G k) (htSharedProfile G k).rank k
        (htLiftShared k μ) (.inr p) x := by
  intro hbp
  have hhead : listRank (htPref G k) (.inr p) (.inr (htPadMate p)) = 1 := by
    rw [listRank_of_mem (htPref G k) (htPref_irrefl G k) (by simp [htPref])]
    dsimp [htPref]; simp
  have h1 : listRank (htPref G k) (.inr p) x + k ≤ 1 := by
    have hle := hbp.2.2.1
    change listRank (htPref G k) (.inr p) x + k ≤
      listRank (htPref G k) (.inr p) (.inr (htPadMate p)) at hle
    omega
  have hpos : 1 ≤ listRank (htPref G k) (.inr p) x := by
    have hmem : x ∈ htPref G k (.inr p) := hbp.1
    rw [listRank_of_mem (htPref G k) (htPref_irrefl G k) hmem]; omega
  omega

theorem htBlocking_iff_shared {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {k : ℕ} (hk : 2 ≤ k) {μ : Matching C} (hacc : HTAccept G μ) {u v : C} :
    HTBlocking G μ u v ↔
      IsKBlockingPair (htSharedGraph G k) (htSharedProfile G k).rank k
        (htLiftShared k μ) (.inl u) (.inl v) := by
  constructor
  · intro hb
    have hu_nb : v ∈ (G.node u).neighbors := hb.1
    have hv_nb : u ∈ (G.node v).neighbors := G.symm u v hb.1
    refine ⟨(mem_htCorePref_inl_iff G k u v).mpr hu_nb,
      fun h => hb.2.1 (Sum.inl.inj h), ?_, ?_⟩
    · exact (htWants_iff_listRank G hk hu_nb (hacc u)).mp hb.2.2.1
    · exact (htWants_iff_listRank G hk hv_nb (hacc v)).mp hb.2.2.2
  · intro hb
    have hu_nb : v ∈ (G.node u).neighbors := (mem_htCorePref_inl_iff G k u v).mp hb.1
    have hv_nb : u ∈ (G.node v).neighbors := G.symm u v hu_nb
    refine ⟨hu_nb, fun h => hb.2.1 (by change Sum.inl (μ.val u) = Sum.inl v; rw [h]), ?_, ?_⟩
    · exact (htWants_iff_listRank G hk hu_nb (hacc u)).mpr hb.2.2.1
    · exact (htWants_iff_listRank G hk hv_nb (hacc v)).mpr hb.2.2.2

private theorem htStep_iff_shared {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {k : ℕ} (hk : 2 ≤ k) {μ : Matching C} {ν : Matching (C ⊕ HTPad k)} :
    KBlockingStep (htSharedGraph G k) (htSharedProfile G k).rank k (htLiftShared k μ) ν ↔
      ∃ μ', HTStep G μ μ' ∧ ν = htLiftShared k μ' := by
  constructor
  · rintro ⟨haccS, x, y, hbp, rfl⟩
    have hacc : HTAccept G μ := (htAccept_iff_shared G k μ).mpr haccS
    cases x with
    | inr p => exact (ht_no_pad_blocking G hk hbp).elim
    | inl u =>
      cases y with
      | inr q =>
        have hbp' : IsKBlockingPair (htSharedGraph G k) (htSharedProfile G k).rank k
            (htLiftShared k μ) (.inr q) (.inl u) :=
          ⟨(htSharedGraph G k).symm hbp.1,
           fun h => hbp.2.1 (by rw [← h, (htLiftShared k μ).prop]),
           hbp.2.2.2, hbp.2.2.1⟩
        exact (ht_no_pad_blocking G hk hbp').elim
      | inl v =>
        have hb : HTBlocking G μ u v := (htBlocking_iff_shared G hk hacc).mpr hbp
        refine ⟨blockingMove μ (fun (h : u = v) => G.irrefl u (h ▸ hb.1)) hb.2.1,
          ⟨hacc, u, v, hb, rfl⟩, ?_⟩
        apply Subtype.ext; apply Equiv.ext; intro z
        cases z with
        | inl w =>
          change blockingMoveFun (htLiftShared k μ) (.inl u) (.inl v) (.inl w) =
            Sum.inl (blockingMoveFun μ u v w)
          unfold blockingMoveFun
          change (if Sum.inl w = Sum.inl u then Sum.inl v
            else if Sum.inl w = Sum.inl v then Sum.inl u
            else if Sum.inl w = Sum.inl (μ.val u) ∨ Sum.inl w = Sum.inl (μ.val v) then Sum.inl w
            else Sum.inl (μ.val w)) = _
          simp only [Sum.inl.injEq]
          split_ifs <;> rfl
        | inr p =>
          change blockingMoveFun (htLiftShared k μ) (.inl u) (.inl v) (.inr p) =
            Sum.inr (htPadMate p)
          unfold blockingMoveFun
          simp [htLiftShared, htLiftSharedFun]
  · rintro ⟨μ', ⟨hacc, u, v, hb, rfl⟩, rfl⟩
    have haccS : IsAcceptable (htSharedGraph G k) (htLiftShared k μ) :=
      (htAccept_iff_shared G k μ).mp hacc
    have hbp : IsKBlockingPair (htSharedGraph G k) (htSharedProfile G k).rank k
        (htLiftShared k μ) (.inl u) (.inl v) := (htBlocking_iff_shared G hk hacc).mp hb
    refine ⟨haccS, .inl u, .inl v, hbp, ?_⟩
    apply Subtype.ext; apply Equiv.ext; intro z
    cases z with
    | inl w =>
      change Sum.inl (blockingMoveFun μ u v w) =
        blockingMoveFun (htLiftShared k μ) (.inl u) (.inl v) (.inl w)
      unfold blockingMoveFun
      change _ = (if Sum.inl w = Sum.inl u then Sum.inl v
        else if Sum.inl w = Sum.inl v then Sum.inl u
        else if Sum.inl w = Sum.inl (μ.val u) ∨ Sum.inl w = Sum.inl (μ.val v) then Sum.inl w
        else Sum.inl (μ.val w))
      simp only [Sum.inl.injEq]
      split_ifs <;> rfl
    | inr p =>
      change Sum.inr (htPadMate p) =
        blockingMoveFun (htLiftShared k μ) (.inl u) (.inl v) (.inr p)
      unfold blockingMoveFun
      simp [htLiftShared, htLiftSharedFun]

private theorem htStable_iff_shared {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {k : ℕ} (hk : 2 ≤ k) (μ : Matching C) :
    HTStable G μ ↔
      IsKStable (htSharedGraph G k) (htSharedProfile G k).rank k (htLiftShared k μ) := by
  constructor
  · rintro ⟨hacc, hnobp⟩
    refine ⟨(htAccept_iff_shared G k μ).mp hacc, fun x y hbp => ?_⟩
    cases x with
    | inr p => exact ht_no_pad_blocking G hk hbp
    | inl u =>
      cases y with
      | inr q =>
        exact ht_no_pad_blocking G hk
          ⟨(htSharedGraph G k).symm hbp.1,
           fun h => hbp.2.1 (by rw [← h, (htLiftShared k μ).prop]),
           hbp.2.2.2, hbp.2.2.1⟩
      | inl v => exact hnobp u v ((htBlocking_iff_shared G hk hacc).mpr hbp)
  · rintro ⟨haccS, hnobp⟩
    have hacc : HTAccept G μ := (htAccept_iff_shared G k μ).mpr haccS
    refine ⟨hacc, fun u v hb => hnobp (.inl u) (.inl v) ((htBlocking_iff_shared G hk hacc).mp hb)⟩

/-- Private-padding vertex type, graph, profile, and lifted matching for an `HTGraph`. -/
abbrev HTPrivV (C : Type*) (k : ℕ) := PrivV C (HTPad k)

noncomputable def htPrivGraph {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) : SimpleGraph (HTPrivV C k) :=
  privGraph (htPref G k) htPadMate (htPref_irrefl G k) (htPref_symm G k)
    htPadMate_involutive htPadMate_ne

noncomputable instance htPrivGraphDecidable {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) : DecidableRel (htPrivGraph G k).Adj :=
  privGraphDecidable (htPref G k) htPadMate (htPref_irrefl G k) (htPref_symm G k)
    htPadMate_involutive htPadMate_ne

noncomputable def htPrivProfile {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) : GraphProfile (htPrivGraph G k) :=
  privProfile (htPref G k) htPadMate (htPref_nodup G k) (htPref_irrefl G k) (htPref_symm G k)
    htPadMate_involutive htPadMate_ne

def htLiftPriv {C : Type*} (k : ℕ) (μ : Matching C) : Matching (HTPrivV C k) :=
  liftMatching htPadMate htPadMate_involutive (htLiftShared k μ)

theorem htLiftPriv_isAcceptable {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (k : ℕ) {μ : Matching C} (hacc : HTAccept G μ) :
    IsAcceptable (htPrivGraph G k) (htLiftPriv k μ) := by
  intro x
  cases x with
  | inl u =>
    rcases hacc u with hu | hnb
    · left; change Sum.inl (μ.val u) = Sum.inl u; rw [hu]
    · right
      change Sum.inl (μ.val u) ∈ (htPref G k (.inl u)).map (privMap u)
      exact List.mem_map.mpr ⟨.inl (μ.val u), (mem_htCorePref_inl_iff G k u (μ.val u)).mpr hnb, rfl⟩
  | inr cp =>
    rcases cp with ⟨u, p⟩
    right
    change Sum.inr (u, htPadMate p) ∈ privPref (htPref G k) htPadMate (.inr (u, p))
    dsimp [privPref]; split_ifs <;> simp

/-- Every vertex of `htPrivGraph G k` has degree `≤ 2k + 1` for all `k ≥ 2`. -/
theorem htPrivGraph_degree_le {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {k : ℕ} (hk : 2 ≤ k) [DecidableRel (htPrivGraph G k).Adj] (x : HTPrivV C k) :
    (htPrivGraph G k).degree x ≤ 2 * k + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (htPrivGraph G k).neighborFinset x = (privPref (htPref G k) htPadMate x).toFinset := by
    ext y; simp [SimpleGraph.mem_neighborFinset, htPrivGraph, privGraph, listGraph]
  rw [hnb]
  have hle : (privPref (htPref G k) htPadMate x).toFinset.card ≤
      (privPref (htPref G k) htPadMate x).length := List.toFinset_card_le _
  refine hle.trans ?_
  cases x with
  | inl u =>
    simpa [privPref, htPref] using htCorePref_length_le G hk u
  | inr cp =>
    rcases cp with ⟨u, p⟩
    dsimp [privPref]
    split_ifs <;> (dsimp; omega)

/-- Exact vertex count of `HTPrivV C k`: `|C| * (2k - 1)` for `k ≥ 1`. -/
theorem card_htPrivV {C : Type*} [Fintype C] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (HTPrivV C k) = Fintype.card C * (2 * k - 1) := by
  simp only [HTPrivV, PrivV, HTPad, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  have h : 1 + 2 * (k - 1) = 2 * k - 1 := by omega
  calc Fintype.card C + Fintype.card C * (2 * (k - 1))
      = Fintype.card C * (1 + 2 * (k - 1)) := by ring
    _ = Fintype.card C * (2 * k - 1) := by rw [h]

/-- Bridge theorem: private-padding `k`-stable reachability in `htPrivGraph G k`
is equivalent to `k`-independent `HTGraph` core reachability to an `HTStable` matching. -/
theorem ht_reach_kStable_priv_iff {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) {k : ℕ} (hk : 2 ≤ k) (μ₀ : Matching C) :
    (∃ ν, KReachable (htPrivGraph G k) (htPrivProfile G k).rank k (htLiftPriv k μ₀) ν ∧
          IsKStable (htPrivGraph G k) (htPrivProfile G k).rank k ν) ↔
    (∃ μ', HTReachable G μ₀ μ' ∧ HTStable G μ') := by
  have hpriv :=
    reach_kStable_privPad_iff (htPref G k) htPadMate (htPref_nodup G k)
      (htPref_irrefl G k) (htPref_symm G k) htPadMate_involutive htPadMate_ne
      (htPref_pad_head G k) (by omega : 1 ≤ k) (μ₀ := htLiftShared k μ₀) (fun _ => rfl)
  rw [show (∃ ν, KReachable (htPrivGraph G k) (htPrivProfile G k).rank k (htLiftPriv k μ₀) ν ∧
            IsKStable (htPrivGraph G k) (htPrivProfile G k).rank k ν) ↔
          (∃ ν, KReachable (htSharedGraph G k) (htSharedProfile G k).rank k (htLiftShared k μ₀) ν ∧
            IsKStable (htSharedGraph G k) (htSharedProfile G k).rank k ν) from hpriv]
  constructor
  · rintro ⟨ν, hr, hst⟩
    have hreach : ∀ ν', KReachable (htSharedGraph G k) (htSharedProfile G k).rank k
        (htLiftShared k μ₀) ν' → ∃ μ', HTReachable G μ₀ μ' ∧ ν' = htLiftShared k μ' := by
      intro ν' hr'
      induction hr' with
      | refl => exact ⟨μ₀, .refl, rfl⟩
      | tail _ hstep ih =>
        rcases ih with ⟨μ1, hr1, rfl⟩
        rcases (htStep_iff_shared G hk).mp hstep with ⟨μ2, hst12, rfl⟩
        exact ⟨μ2, hr1.tail hst12, rfl⟩
    rcases hreach ν hr with ⟨μ', hr', rfl⟩
    exact ⟨μ', hr', (htStable_iff_shared G hk μ').mpr hst⟩
  · rintro ⟨μ', hr, hst⟩
    have hreach : ∀ μ1, HTReachable G μ₀ μ1 →
        KReachable (htSharedGraph G k) (htSharedProfile G k).rank k
          (htLiftShared k μ₀) (htLiftShared k μ1) := by
      intro μ1 hr1
      induction hr1 with
      | refl => exact .refl
      | tail _ hstep ih =>
        exact ih.tail ((htStep_iff_shared G hk).mpr ⟨_, hstep, rfl⟩)
    exact ⟨htLiftShared k μ', hreach μ' hr, (htStable_iff_shared G hk μ').mp hst⟩

end Roommates.Convergence.ReachQBFLower
