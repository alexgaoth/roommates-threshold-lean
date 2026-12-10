import Convergence.ReachQBFLowerCallAuto

/-!
Degree-`(2k + 1)` PSPACE reduction soundness, Part 1:
Single-token `HTStep` characterization (`htStep_unique_dest`), generic 4-vertex sink trap,
and finite-state automaton soundness for the 42-vertex `CallV` gadget.
-/

namespace Roommates.Convergence.ReachQBFLower

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.ReachQBF

/-! ### Section 1: Single-token `HTStep` characterization -/

/-- `s` is the unique unmatched core vertex of `μ`. -/
def HTUniqueAt {C : Type*} (μ : Matching C) (s : C) : Prop :=
  ∀ x : C, μ.val x = x ↔ x = s

theorem htUniqueAt_self {C : Type*} {μ : Matching C} {s : C} (h : HTUniqueAt μ s) :
    μ.val s = s := (h s).mpr rfl

theorem htUniqueAt_ne {C : Type*} {μ : Matching C} {s x : C} (h : HTUniqueAt μ s) (hx : x ≠ s) :
    μ.val x ≠ x := fun heq => hx ((h x).mp heq)

theorem htUniqueAt_partner_ne {C : Type*} {μ : Matching C} {s x : C} (h : HTUniqueAt μ s)
    (hx : x ≠ s) : μ.val x ≠ s := by
  intro heq
  have h1 : μ.val s = x := by rw [← heq, μ.prop x]
  exact hx (h1.symm.trans (htUniqueAt_self h))

/-- Single-token wants condition for a matched vertex `w` toward the single vertex `s`. -/
def HTMatchedWants {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (w cur s : C) : Prop :=
  ((G.node w).si = some s ∧ cur ∈ (G.node w).outs) ∨
  ((G.node w).wi = some s ∧ (G.node w).hi = some cur)

theorem htMatchedWants_isIn {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {w cur s : C} (h : HTMatchedWants G w cur s) :
    (G.node w).isIn s := by
  rcases h with ⟨hsi, _⟩ | ⟨hwi, _⟩
  · exact Or.inl hsi
  · exact Or.inr hwi

theorem htMatchedWants_mem_outs {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {w cur s : C} (h : HTMatchedWants G w cur s) :
    w ∈ (G.node s).outs := by
  have hin : (G.node w).isIn s := htMatchedWants_isIn h
  have hmem_w : s ∈ (G.node w).neighbors := by
    simp only [HTNode.neighbors, List.mem_append]
    left
    rcases hin with hsi | hwi
    · simp [HTNode.ins, optToList, hsi]
    · simp [HTNode.ins, optToList, hwi]
  have hmem_s : w ∈ (G.node s).neighbors := G.symm w s hmem_w
  simp only [HTNode.neighbors, List.mem_append] at hmem_s
  rcases hmem_s with hins | houts
  · exfalso
    have hsin : (G.node s).isIn w := by
      simp only [HTNode.ins, List.mem_append] at hins
      rcases hins with h1 | h2
      · cases hsi : (G.node s).si <;> simp [optToList, hsi] at h1
        exact Or.inl (by rw [hsi, h1])
      · cases hwi : (G.node s).wi <;> simp [optToList, hwi] at h2
        exact Or.inr (by rw [hwi, h2])
    exact G.noMutualIn s w hsin hin
  · exact houts

/-- If `s` is the unique single and `HTMatchedWants G w (μ.val w) s`, then `(s, w)` blocks,
so `μ` is not `HTStable`. -/
theorem ht_not_stable_of_matchedWants {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {μ : Matching C} {s w : C}
    (hs : HTUniqueAt μ s) (hmw : HTMatchedWants G w (μ.val w) s) :
    ¬ HTStable G μ := by
  intro hst
  have hw_out : w ∈ (G.node s).outs := htMatchedWants_mem_outs hmw
  have hw_mem : w ∈ (G.node s).neighbors := by
    simp only [HTNode.neighbors, List.mem_append]; exact Or.inr hw_out
  have hs_mem : s ∈ (G.node w).neighbors := G.symm s w hw_mem
  have hne : s ≠ w := fun h => G.irrefl s (h ▸ hw_mem)
  have hne_p : μ.val s ≠ w := by rw [htUniqueAt_self hs]; exact hne
  have hb : HTBlocking G μ s w := by
    refine ⟨hw_mem, hne_p, ?_, ?_⟩
    · exact ⟨hw_mem, Or.inl (htUniqueAt_self hs)⟩
    · exact ⟨hs_mem, Or.inr hmw⟩
  exact hst.2 s w hb

/-- Helper: properties of `blockingMoveFun μ a b` when `a = s` is the unique single and `b ≠ s`. -/
private theorem blockingMoveFun_single_left {C : Type*} [DecidableEq C]
    (μ : Matching C) {s w : C} (hs : HTUniqueAt μ s) (hws : w ≠ s) :
    (∀ x, blockingMoveFun μ s w x = x ↔ x = μ.val w) ∧
    blockingMoveFun μ s w s = w ∧
    blockingMoveFun μ s w w = s ∧
    blockingMoveFun μ s w (μ.val w) = μ.val w ∧
    (∀ x, x ≠ s → x ≠ w → x ≠ μ.val w → blockingMoveFun μ s w x = μ.val x) := by
  have hms : μ.val s = s := htUniqueAt_self hs
  have hmw_ne_w : μ.val w ≠ w := htUniqueAt_ne hs hws
  have hmw_ne_s : μ.val w ≠ s := htUniqueAt_partner_ne hs hws
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold blockingMoveFun
    split_ifs with h1 h2 h3
    · exact ⟨fun h => (hws (h.trans h1)).elim, fun h => (hmw_ne_s (h.symm.trans h1)).elim⟩
    · exact ⟨fun h => (hws (h2.symm.trans h.symm)).elim, fun h => (hmw_ne_w (h.symm.trans h2)).elim⟩
    · rcases h3 with h3 | h3
      · exact (h1 (h3.trans hms)).elim
      · exact ⟨fun _ => h3, fun _ => rfl⟩
    · constructor
      · intro hx; exact (h1 ((hs x).mp hx)).elim
      · intro hx; exact (h3 (Or.inr hx)).elim
  · unfold blockingMoveFun; simp
  · unfold blockingMoveFun; simp [hws]
  · unfold blockingMoveFun; simp [hmw_ne_s, hmw_ne_w]
  · intro x hxs hxw hxmw
    unfold blockingMoveFun
    have hns : x ≠ μ.val s := by rw [hms]; exact hxs
    simp [hxs, hxw, hns, hxmw]

private theorem blockingMoveFun_single_right {C : Type*} [DecidableEq C]
    (μ : Matching C) {s w : C} (hs : HTUniqueAt μ s) (hws : w ≠ s) :
    (∀ x, blockingMoveFun μ w s x = x ↔ x = μ.val w) ∧
    blockingMoveFun μ w s s = w ∧
    blockingMoveFun μ w s w = s ∧
    blockingMoveFun μ w s (μ.val w) = μ.val w ∧
    (∀ x, x ≠ s → x ≠ w → x ≠ μ.val w → blockingMoveFun μ w s x = μ.val x) := by
  have hms : μ.val s = s := htUniqueAt_self hs
  have hmw_ne_w : μ.val w ≠ w := htUniqueAt_ne hs hws
  have hmw_ne_s : μ.val w ≠ s := htUniqueAt_partner_ne hs hws
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold blockingMoveFun
    split_ifs with h1 h2 h3
    · exact ⟨fun h => (hws (h1.symm.trans h.symm)).elim, fun h => (hmw_ne_w (h.symm.trans h1)).elim⟩
    · exact ⟨fun h => (hws (h.trans h2)).elim, fun h => (hmw_ne_s (h.symm.trans h2)).elim⟩
    · rcases h3 with h3 | h3
      · exact ⟨fun _ => h3, fun _ => rfl⟩
      · exact (h2 (h3.trans hms)).elim
    · constructor
      · intro hx; exact (h2 ((hs x).mp hx)).elim
      · intro hx; exact (h3 (Or.inl hx)).elim
  · unfold blockingMoveFun; simp [hws.symm]
  · unfold blockingMoveFun; simp
  · unfold blockingMoveFun; simp [hmw_ne_s, hmw_ne_w]
  · intro x hxs hxw hxmw
    unfold blockingMoveFun
    have hns : x ≠ μ.val s := by rw [hms]; exact hxs
    simp [hxs, hxw, hns, hxmw]

/-- Every `HTStep` from a unique-single matching `μ` at `s` moves `s` into some `w ∈ (G.node s).outs`
with `HTMatchedWants G w (μ.val w) s`, yielding the unique single `μ.val w`. -/
theorem htStep_unique_dest {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {μ μ' : Matching C} {s : C}
    (hs : HTUniqueAt μ s) (hstep : HTStep G μ μ') :
    ∃ w : C, w ∈ (G.node s).outs ∧ w ≠ s ∧ HTMatchedWants G w (μ.val w) s ∧
      HTUniqueAt μ' (μ.val w) ∧
      μ'.val s = w ∧ μ'.val w = s ∧ μ'.val (μ.val w) = μ.val w ∧
      (∀ x, x ≠ s → x ≠ w → x ≠ μ.val w → μ'.val x = μ.val x) := by
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hb.1)
  rcases ht_no_double_divorce G hb with hu | hv
  · rcases (hs u).mp hu with rfl
    have hvs : v ≠ u := huv.symm
    have hmw : HTMatchedWants G v (μ.val v) u := by
      rcases hb.2.2.2.2 with hself | h1 | h2
      · exact (htUniqueAt_ne hs hvs hself).elim
      · exact Or.inl h1
      · exact Or.inr h2
    have hbf := blockingMoveFun_single_left μ hs hvs
    exact ⟨v, htMatchedWants_mem_outs hmw, hvs, hmw, hbf.1, hbf.2.1, hbf.2.2.1, hbf.2.2.2.1,
      hbf.2.2.2.2⟩
  · rcases (hs v).mp hv with rfl
    have hus : u ≠ v := huv
    have hmw : HTMatchedWants G u (μ.val u) v := by
      rcases hb.2.2.1.2 with hself | h1 | h2
      · exact (htUniqueAt_ne hs hus hself).elim
      · exact Or.inl h1
      · exact Or.inr h2
    have hbf := blockingMoveFun_single_right μ hs hus
    exact ⟨u, htMatchedWants_mem_outs hmw, hus, hmw, hbf.1, hbf.2.1, hbf.2.2.1, hbf.2.2.2.1,
      hbf.2.2.2.2⟩

/-! ### Section 2: Generic 4-vertex deadlock sink trap -/

/-- A 4-vertex `SinkV` embedded in `G` via `emb` with entry vertex `entry`. -/
def SinkEmbedded {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (emb : SinkV → C) (entry : C) : Prop :=
  Function.Injective emb ∧ ∀ s : SinkV, G.node (emb s) = sinkHTNode emb entry s

/-- A `SinkV` at rest (`d ↔ a`, `b ↔ c`). -/
def SinkAtRest {C : Type*} (emb : SinkV → C) (μ : Matching C) : Prop :=
  μ.val (emb .d) = emb .a ∧ μ.val (emb .b) = emb .c

/-- A `SinkV` trapping the unique single token inside `{a, b, c}` (`d ↔ entry`). -/
def SinkTrapped {C : Type*} (emb : SinkV → C) (entry : C) (μ : Matching C) : Prop :=
  μ.val (emb .d) = entry ∧
  ((HTUniqueAt μ (emb .a) ∧ μ.val (emb .b) = emb .c) ∨
   (HTUniqueAt μ (emb .b) ∧ μ.val (emb .c) = emb .a) ∨
   (HTUniqueAt μ (emb .c) ∧ μ.val (emb .a) = emb .b))

theorem sinkTrapped_not_stable {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : SinkV → C} {entry : C} {μ : Matching C}
    (hemb : SinkEmbedded G emb entry) (htrap : SinkTrapped emb entry μ) :
    ¬ HTStable G μ := by
  rcases htrap with ⟨_, ⟨ha, hbc⟩ | ⟨hb, hca⟩ | ⟨hc, hab⟩⟩
  · refine ht_not_stable_of_matchedWants (w := emb .b) ha (Or.inl ?_)
    rw [hemb.2 .b, hbc]; simp [sinkHTNode, HTNode.outs, optToList]
  · refine ht_not_stable_of_matchedWants (w := emb .c) hb (Or.inl ?_)
    rw [hemb.2 .c, hca]; simp [sinkHTNode, HTNode.outs, optToList]
  · refine ht_not_stable_of_matchedWants (w := emb .a) hc (Or.inr ?_)
    rw [hemb.2 .a, hab]; simp [sinkHTNode]

theorem sinkTrapped_step {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : SinkV → C} {entry : C} {μ μ' : Matching C}
    (hemb : SinkEmbedded G emb entry) (htrap : SinkTrapped emb entry μ)
    (hstep : HTStep G μ μ') : SinkTrapped emb entry μ' := by
  rcases htrap with ⟨hd, ⟨ha, hbc⟩ | ⟨hb, hca⟩ | ⟨hc, hab⟩⟩
  · rcases htStep_unique_dest ha hstep with ⟨w, hw_out, _, _, hu', hsw, hws, _, hoth⟩
    rw [hemb.2 .a] at hw_out
    simp [sinkHTNode, HTNode.outs, optToList] at hw_out
    subst hw_out
    have hd' : μ'.val (emb .d) = entry := by
      rw [hoth (emb .d) (hemb.1.ne (by decide)) (hemb.1.ne (by decide))
        (by rw [hbc]; exact hemb.1.ne (by decide)), hd]
    rw [hbc] at hu'
    exact ⟨hd', Or.inr (Or.inr ⟨hu', hsw⟩)⟩
  · rcases htStep_unique_dest hb hstep with ⟨w, hw_out, _, _, hu', hsw, hws, _, hoth⟩
    rw [hemb.2 .b] at hw_out
    simp [sinkHTNode, HTNode.outs, optToList] at hw_out
    subst hw_out
    have hd' : μ'.val (emb .d) = entry := by
      rw [hoth (emb .d) (hemb.1.ne (by decide)) (hemb.1.ne (by decide))
        (by rw [hca]; exact hemb.1.ne (by decide)), hd]
    rw [hca] at hu'
    exact ⟨hd', Or.inl ⟨hu', hsw⟩⟩
  · rcases htStep_unique_dest hc hstep with ⟨w, hw_out, _, _, hu', hsw, hws, _, hoth⟩
    rw [hemb.2 .c] at hw_out
    simp [sinkHTNode, HTNode.outs, optToList] at hw_out
    subst hw_out
    have hd' : μ'.val (emb .d) = entry := by
      rw [hoth (emb .d) (hemb.1.ne (by decide)) (hemb.1.ne (by decide))
        (by rw [hab]; exact hemb.1.ne (by decide)), hd]
    rw [hab] at hu'
    exact ⟨hd', Or.inr (Or.inl ⟨hu', hsw⟩)⟩


/-! ### Section 3: Bridge from the 162-state `CallV` automaton to `HTGraph` -/

/-- Embedding of a 42-vertex `CallV` gadget into an `HTGraph C`. -/
def CallEmbedded {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (emb : CallV → C) (caller mEnt mOut ret : C) : Prop :=
  Function.Injective emb ∧
  (∀ u : CallV, emb u ≠ caller ∧ emb u ≠ mEnt ∧ emb u ≠ mOut ∧ emb u ≠ ret) ∧
  caller ≠ mEnt ∧ caller ≠ mOut ∧ caller ≠ ret ∧
  mEnt ≠ mOut ∧ mEnt ≠ ret ∧ mOut ≠ ret ∧
  (∀ u : CallV, G.node (emb u) = callHTNode emb caller mEnt mOut ret u)

/-- Map a `CallRef` to its core vertex in `C`. -/
def callRefVal {C : Type*} (emb : CallV → C) (caller mEnt mOut ret : C) : CallRef → C
  | .logic u => emb (.logic u)
  | .port .caller => caller
  | .port .mEnt => mEnt
  | .port .mOut => mOut
  | .port .ret => ret

theorem callRefVal_inj {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret) :
    Function.Injective (callRefVal emb caller mEnt mOut ret) := by
  rcases hemb with ⟨hinj, hdisj, h1, h2, h3, h4, h5, h6, _⟩
  intro a b hab
  cases a with
  | logic u =>
    cases b with
    | logic v =>
      have h := hinj hab
      cases h; rfl
    | port p =>
      cases p
      · exact ((hdisj (.logic u)).1 hab).elim
      · exact ((hdisj (.logic u)).2.1 hab).elim
      · exact ((hdisj (.logic u)).2.2.1 hab).elim
      · exact ((hdisj (.logic u)).2.2.2 hab).elim
  | port p =>
    cases b with
    | logic v =>
      cases p
      · exact ((hdisj (.logic v)).1 hab.symm).elim
      · exact ((hdisj (.logic v)).2.1 hab.symm).elim
      · exact ((hdisj (.logic v)).2.2.1 hab.symm).elim
      · exact ((hdisj (.logic v)).2.2.2 hab.symm).elim
    | port q =>
      cases p <;> cases q <;> simp [callRefVal] at hab <;> first
        | rfl | exact (h1 hab).elim | exact (h2 hab).elim | exact (h3 hab).elim
        | exact (h4 hab).elim | exact (h5 hab).elim | exact (h6 hab).elim
        | exact (h1 hab.symm).elim | exact (h2 hab.symm).elim | exact (h3 hab.symm).elim
        | exact (h4 hab.symm).elim | exact (h5 hab.symm).elim | exact (h6 hab.symm).elim

theorem callRefVal_ne_sink {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret) (r : CallRef) (s : SinkV) :
    callRefVal emb caller mEnt mOut ret r ≠ emb (.so s) ∧
    callRefVal emb caller mEnt mOut ret r ≠ emb (.sg s) ∧
    callRefVal emb caller mEnt mOut ret r ≠ emb (.sr s) := by
  rcases hemb with ⟨hinj, hdisj, _⟩
  cases r with
  | logic u =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact CallV.noConfusion (hinj h)
  | port p =>
    cases p
    · exact ⟨(hdisj (.so s)).1.symm, (hdisj (.sg s)).1.symm, (hdisj (.sr s)).1.symm⟩
    · exact ⟨(hdisj (.so s)).2.1.symm, (hdisj (.sg s)).2.1.symm, (hdisj (.sr s)).2.1.symm⟩
    · exact ⟨(hdisj (.so s)).2.2.1.symm, (hdisj (.sg s)).2.2.1.symm, (hdisj (.sr s)).2.2.1.symm⟩
    · exact ⟨(hdisj (.so s)).2.2.2.symm, (hdisj (.sg s)).2.2.2.symm, (hdisj (.sr s)).2.2.2.symm⟩

private theorem callRefVal_eq_logic {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret) (r : CallRef) (u : CallLogicV) :
    (callRefVal emb caller mEnt mOut ret r = emb (.logic u) ↔ r = .logic u) ∧
    (emb (.logic u) = callRefVal emb caller mEnt mOut ret r ↔ r = .logic u) := by
  have h := (callRefVal_inj hemb).eq_iff (a := r) (b := .logic u)
  exact ⟨h, eq_comm.trans h⟩

private theorem callRefVal_eq_port {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret) (r : CallRef) :
    (caller = callRefVal emb caller mEnt mOut ret r ↔ r = .port .caller) ∧
    (mEnt = callRefVal emb caller mEnt mOut ret r ↔ r = .port .mEnt) ∧
    (mOut = callRefVal emb caller mEnt mOut ret r ↔ r = .port .mOut) ∧
    (ret = callRefVal emb caller mEnt mOut ret r ↔ r = .port .ret) ∧
    (callRefVal emb caller mEnt mOut ret r = mEnt ↔ r = .port .mEnt) ∧
    (callRefVal emb caller mEnt mOut ret r = ret ↔ r = .port .ret) := by
  have hinj := callRefVal_inj hemb
  exact ⟨eq_comm.trans (hinj.eq_iff (a := r) (b := .port .caller)),
    eq_comm.trans (hinj.eq_iff (a := r) (b := .port .mEnt)),
    eq_comm.trans (hinj.eq_iff (a := r) (b := .port .mOut)),
    eq_comm.trans (hinj.eq_iff (a := r) (b := .port .ret)),
    hinj.eq_iff (a := r) (b := .port .mEnt),
    hinj.eq_iff (a := r) (b := .port .ret)⟩

/-- Equivalence between `HTMatchedWants` at a `CallLogicV` node and decidable `callLogicWants`. -/
theorem htMatchedWants_callLogic_iff {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret)
    (w : CallLogicV) (cur s : CallRef) :
    HTMatchedWants G (emb (.logic w))
      (callRefVal emb caller mEnt mOut ret cur)
      (callRefVal emb caller mEnt mOut ret s) ↔
    callLogicWants w cur s = true := by
  have hns := callRefVal_ne_sink hemb cur .d
  have hns' : emb (.so .d) ≠ callRefVal emb caller mEnt mOut ret cur ∧
      emb (.sg .d) ≠ callRefVal emb caller mEnt mOut ret cur ∧
      emb (.sr .d) ≠ callRefVal emb caller mEnt mOut ret cur :=
    ⟨hns.1.symm, hns.2.1.symm, hns.2.2.symm⟩
  have hLcur := fun u => callRefVal_eq_logic hemb cur u
  have hLs := fun u => callRefVal_eq_logic hemb s u
  have hPcur := callRefVal_eq_port hemb cur
  have hPs := callRefVal_eq_port hemb s
  rw [HTMatchedWants, hemb.2.2.2.2.2.2.2.2 (.logic w)]
  cases w <;>
    simp only [callHTNode, HTNode.outs, optToList, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, Option.some.injEq, reduceCtorEq, false_and,
      callLogicWants, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      hns.1, hns.2.1, hns.2.2, hns'.1,
      (hLcur _).1, (hLcur _).2, (hLs _).2,
      hPcur.2.2.2.2.1, hPcur.2.2.2.2.2,
      hPs.1, hPs.2.2.1]

/-- A `CallV` gadget is in automaton state `st < 162` at matching `μ`. -/
def CallAt {C : Type*} (emb : CallV → C) (caller mEnt mOut ret : C)
    (st : ℕ) (μ : Matching C) : Prop :=
  st < 162 ∧
  (∀ u : CallLogicV, μ.val (emb (.logic u)) = callRefVal emb caller mEnt mOut ret (callMate st u)) ∧
  SinkAtRest (fun s => emb (.so s)) μ ∧
  SinkAtRest (fun s => emb (.sg s)) μ ∧
  SinkAtRest (fun s => emb (.sr s)) μ ∧
  (match callTok st with
   | some r => HTUniqueAt μ (callRefVal emb caller mEnt mOut ret r)
   | none => True)

theorem callAt_init {C : Type*} (emb : CallV → C) (caller mEnt mOut ret : C) {μ : Matching C}
    (hinit : ∀ u : CallV, μ.val (emb u) = emb (callPartner u)) :
    CallAt emb caller mEnt mOut ret 0 μ := by
  refine ⟨by decide, fun u => ?_, ⟨hinit (.so .d), hinit (.so .b)⟩,
    ⟨hinit (.sg .d), hinit (.sg .b)⟩, ⟨hinit (.sr .d), hinit (.sr .b)⟩, trivial⟩
  have h0 : callMate 0 u = .logic (callLogicPartner u) := by
    cases u <;> decide
  rw [h0, hinit (.logic u)]; rfl

theorem callAt_congr {C : Type*} {emb : CallV → C} {caller mEnt mOut ret : C}
    {st : ℕ} {μ μ' : Matching C}
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (hnone : callTok st = none)
    (hag : ∀ u : CallV, μ'.val (emb u) = μ.val (emb u)) :
    CallAt emb caller mEnt mOut ret st μ' := by
  rcases hc with ⟨hst, hm, hso, hsg, hsr, _⟩
  refine ⟨hst, fun u => by rw [hag (.logic u), hm u],
    ⟨by rw [hag (.so .d), hso.1], by rw [hag (.so .b), hso.2]⟩,
    ⟨by rw [hag (.sg .d), hsg.1], by rw [hag (.sg .b), hsg.2]⟩,
    ⟨by rw [hag (.sr .d), hsr.1], by rw [hag (.sr .b), hsr.2]⟩, by rw [hnone]; trivial⟩

theorem callEmbedded_so {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret) :
    SinkEmbedded G (fun s => emb (.so s)) (emb (.logic .o0)) :=
  ⟨fun _ _ h => CallV.so.inj (hemb.1 h), fun s => hemb.2.2.2.2.2.2.2.2 (.so s)⟩

theorem callEmbedded_sg {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret) :
    SinkEmbedded G (fun s => emb (.sg s)) (emb (.logic .g_hi)) :=
  ⟨fun _ _ h => CallV.sg.inj (hemb.1 h), fun s => hemb.2.2.2.2.2.2.2.2 (.sg s)⟩

theorem callEmbedded_sr {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret) :
    SinkEmbedded G (fun s => emb (.sr s)) (emb (.logic .r1)) :=
  ⟨fun _ _ h => CallV.sr.inj (hemb.1 h), fun s => hemb.2.2.2.2.2.2.2.2 (.sr s)⟩

/-! ### Section 4: Public `CallAt` state-machine API -/

theorem callState_phase_basic {st : ℕ} (hst : st < 162) :
    match callPhase st with
    | .idleClean | .idleDirty =>
        callTok st = none ∧ callCalleeStat st = .quiet ∧
        callMate st .x0 ≠ .logic .g ∧ callMate st .O = .logic .o0 ∧
        callMate st .A = .logic .x0 ∧ callMate st .B ≠ .port .ret ∧
        callMate st .E ≠ .port .mEnt ∧ callMate st .O ≠ .port .mOut
    | .liveReturned =>
        callTok st = none ∧ callCalleeStat st = .quiet ∧
        callMate st .x0 ≠ .logic .g ∧ callMate st .O = .logic .o0 ∧
        callMate st .A = .port .caller ∧ callMate st .B = .port .ret ∧
        callMate st .E ≠ .port .mEnt ∧ callMate st .O ≠ .port .mOut
    | .liveWaitP1 | .deadWaitP1 =>
        callTok st = none ∧ callCalleeStat st = .inP1 ∧
        callMate st .E = .port .mEnt ∧ callMate st .O = .logic .o0
    | .liveWaitP2 | .deadWaitP2 =>
        callTok st = none ∧ callCalleeStat st = .inP2 ∧
        callMate st .O = .port .mOut ∧ callMate st .E ≠ .port .mEnt
    | .liveUnwind =>
        (callTok st).isSome = true ∧ callCalleeStat st = .quiet ∧
        (if callTok st = some (.port .ret) then callMate st .B ≠ .port .ret
         else callMate st .B = .port .ret) ∧
        callMate st .A ≠ .port .caller ∧
        callMate st .E ≠ .port .mEnt ∧ callMate st .O ≠ .port .mOut
    | .livePreP1 | .livePreP2 | .livePostP2 | .deadInside =>
        (callTok st).isSome = true := by
  have h := checkCallState_all st hst
  simp only [checkCallState, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  cases hph : callPhase st <;> simp only [hph, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2 ⊢
  · exact ⟨h2.1.1.1.1.1.1.1, h2.1.1.1.1.1.1.2, h2.1.1.1.1.1.2, h2.1.1.1.1.2,
      h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩
  · exact ⟨h2.1.1.1.1.1.1.1, h2.1.1.1.1.1.1.2, h2.1.1.1.1.1.2, h2.1.1.1.1.2,
      h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩
  · exact h2
  · exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
  · exact h2
  · exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
  · exact h2
  · exact ⟨h2.1.1.1.1.1.1.1, h2.1.1.1.1.1.1.2, h2.1.1.1.1.1.2, h2.1.1.1.1.2,
      h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩
  · refine ⟨h2.1.1.1.1.1, h2.1.1.1.1.2, ?_, h2.1.1.2, h2.1.2, h2.2⟩
    have hb := h2.1.1.1.2
    split_ifs at hb ⊢ <;> simp_all
  · exact h2
  · exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
  · exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

theorem callAt_safe_o0 {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ} {μ : Matching C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret)
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨ callPhase st = .liveReturned) :
    μ.val (emb (.logic .x0)) ≠ emb (.logic .g) ∧
    μ.val (emb (.logic .O)) = emb (.logic .o0) ∧
    SinkAtRest (fun s => emb (.so s)) μ := by
  have hb := callState_phase_basic hc.1
  have hinj := callRefVal_inj hemb
  rcases hph with h | h | h <;> rw [h] at hb
  · exact ⟨by rw [hc.2.1 .x0]; exact fun heq => hb.2.2.1 (hinj heq),
      by rw [hc.2.1 .O, hb.2.2.2.1]; rfl, hc.2.2.1⟩
  · exact ⟨by rw [hc.2.1 .x0]; exact fun heq => hb.2.2.1 (hinj heq),
      by rw [hc.2.1 .O, hb.2.2.2.1]; rfl, hc.2.2.1⟩
  · exact ⟨by rw [hc.2.1 .x0]; exact fun heq => hb.2.2.1 (hinj heq),
      by rw [hc.2.1 .O, hb.2.2.2.1]; rfl, hc.2.2.1⟩

theorem callAt_enter {C : Type*} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ}
    {μ : Matching C}
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty)
    (hu : HTUniqueAt μ caller) :
    let st' := callEnterHint st
    CallAt emb caller mEnt mOut ret st' μ ∧
    callTok st' = some (.port .caller) ∧
    callCalleeStat st' = .quiet ∧
    (callPhase st = .idleClean → callPhase st' = .livePreP1) ∧
    (callPhase st = .idleDirty → callPhase st' = .deadInside) := by
  have h := checkCallState_all st hc.1
  simp only [checkCallState, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hent⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases hph with h1 | h1 <;> rw [h1] at hent <;>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hent
  · refine ⟨⟨hent.1.1.1.1, fun u => ?_, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, ?_⟩,
      hent.1.2, hent.1.1.2, fun _ => hent.1.1.1.2, fun h => by rw [h1] at h; cases h⟩
    · rw [hc.2.1 u, hent.2 u (mem_allCallLogic u)]
    · rw [hent.1.2]; exact hu
  · refine ⟨⟨hent.1.1.1.1, fun u => ?_, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, ?_⟩,
      hent.1.2, hent.1.1.2, (fun h => by rw [h1] at h; cases h), fun _ => hent.1.1.1.2⟩
    · rw [hc.2.1 u, hent.2 u (mem_allCallLogic u)]
    · rw [hent.1.2]; exact hu

theorem callAt_retP1 {C : Type*} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ}
    {μ : Matching C}
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (hph : callPhase st = .liveWaitP1 ∨ callPhase st = .deadWaitP1)
    (hu : HTUniqueAt μ mOut) :
    let st' := callRetP1Hint st
    CallAt emb caller mEnt mOut ret st' μ ∧
    callTok st' = some (.port .mOut) ∧
    callCalleeStat st' = .returned ∧
    (callPhase st = .liveWaitP1 → callPhase st' = .livePreP2) ∧
    (callPhase st = .deadWaitP1 → callPhase st' = .deadInside) := by
  have h := checkCallState_all st hc.1
  simp only [checkCallState, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hret⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases hph with h1 | h1 <;> rw [h1] at hret <;>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hret
  · refine ⟨⟨hret.1.1.1.1, fun u => ?_, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, ?_⟩,
      hret.1.2, hret.1.1.2, fun _ => hret.1.1.1.2, fun h => by rw [h1] at h; cases h⟩
    · rw [hc.2.1 u, hret.2 u (mem_allCallLogic u)]
    · rw [hret.1.2]; exact hu
  · refine ⟨⟨hret.1.1.1.1, fun u => ?_, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, ?_⟩,
      hret.1.2, hret.1.1.2, (fun h => by rw [h1] at h; cases h), fun _ => hret.1.1.1.2⟩
    · rw [hc.2.1 u, hret.2 u (mem_allCallLogic u)]
    · rw [hret.1.2]; exact hu

theorem callAt_retP2 {C : Type*} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ}
    {μ μ' : Matching C}
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (hph : callPhase st = .liveWaitP2 ∨ callPhase st = .deadWaitP2)
    (hu : HTUniqueAt μ' (emb (.logic .O)))
    (hag : ∀ u : CallV, u ≠ .logic .O → μ'.val (emb u) = μ.val (emb u)) :
    let st' := callRetP2Hint st
    CallAt emb caller mEnt mOut ret st' μ' ∧
    callTok st' = some (.logic .O) ∧
    callCalleeStat st' = .quiet ∧
    (callPhase st = .liveWaitP2 → callPhase st' = .livePostP2) ∧
    (callPhase st = .deadWaitP2 → callPhase st' = .deadInside) := by
  have h := checkCallState_all st hc.1
  simp only [checkCallState, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hret⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hso' : SinkAtRest (fun s => emb (.so s)) μ' :=
    ⟨by rw [hag _ (by decide), hc.2.2.1.1], by rw [hag _ (by decide), hc.2.2.1.2]⟩
  have hsg' : SinkAtRest (fun s => emb (.sg s)) μ' :=
    ⟨by rw [hag _ (by decide), hc.2.2.2.1.1], by rw [hag _ (by decide), hc.2.2.2.1.2]⟩
  have hsr' : SinkAtRest (fun s => emb (.sr s)) μ' :=
    ⟨by rw [hag _ (by decide), hc.2.2.2.2.1.1], by rw [hag _ (by decide), hc.2.2.2.2.1.2]⟩
  rcases hph with h1 | h1 <;> rw [h1] at hret <;>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hret
  · refine ⟨⟨hret.1.1.1.1, fun u => ?_, hso', hsg', hsr', ?_⟩,
      hret.1.2, hret.1.1.2, fun _ => hret.1.1.1.2, fun h => by rw [h1] at h; cases h⟩
    · rw [hret.2 u (mem_allCallLogic u)]
      by_cases huO : u = .O
      · subst huO; simp [callRefVal, htUniqueAt_self hu]
      · simp [huO, hag (.logic u) (fun heq => huO (CallV.logic.inj heq)), hc.2.1 u]
    · rw [hret.1.2]; exact hu
  · refine ⟨⟨hret.1.1.1.1, fun u => ?_, hso', hsg', hsr', ?_⟩,
      hret.1.2, hret.1.1.2, (fun h => by rw [h1] at h; cases h), fun _ => hret.1.1.1.2⟩
    · rw [hret.2 u (mem_allCallLogic u)]
      by_cases huO : u = .O
      · subst huO; simp [callRefVal, htUniqueAt_self hu]
      · simp [huO, hag (.logic u) (fun heq => huO (CallV.logic.inj heq)), hc.2.1 u]
    · rw [hret.1.2]; exact hu

theorem callAt_unwind {C : Type*} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ}
    {μ μ' : Matching C}
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (hph : callPhase st = .liveReturned)
    (hu : HTUniqueAt μ' (emb (.logic .A)))
    (hag : ∀ u : CallV, u ≠ .logic .A → μ'.val (emb u) = μ.val (emb u)) :
    let st' := callUnwindHint st
    CallAt emb caller mEnt mOut ret st' μ' ∧
    callTok st' = some (.logic .A) ∧
    callCalleeStat st' = .quiet ∧
    callPhase st' = .liveUnwind := by
  have h := checkCallState_all st hc.1
  simp only [checkCallState, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hunw⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  simp only [hph, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true] at hunw
  have hso' : SinkAtRest (fun s => emb (.so s)) μ' :=
    ⟨by rw [hag _ (by decide), hc.2.2.1.1], by rw [hag _ (by decide), hc.2.2.1.2]⟩
  have hsg' : SinkAtRest (fun s => emb (.sg s)) μ' :=
    ⟨by rw [hag _ (by decide), hc.2.2.2.1.1], by rw [hag _ (by decide), hc.2.2.2.1.2]⟩
  have hsr' : SinkAtRest (fun s => emb (.sr s)) μ' :=
    ⟨by rw [hag _ (by decide), hc.2.2.2.2.1.1], by rw [hag _ (by decide), hc.2.2.2.2.1.2]⟩
  refine ⟨⟨hunw.1.1.1.1, fun u => ?_, hso', hsg', hsr', ?_⟩,
    hunw.1.2, hunw.1.1.2, hunw.1.1.1.2⟩
  · rw [hunw.2 u (mem_allCallLogic u)]
    by_cases huA : u = .A
    · subst huA; simp [callRefVal, htUniqueAt_self hu]
    · simp [huA, hag (.logic u) (fun heq => huA (CallV.logic.inj heq)), hc.2.1 u]
  · rw [hunw.1.2]; exact hu

theorem callAt_callP2 {C : Type*} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ}
    {μ : Matching C}
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (htok : callTok st = some (.port .mEnt)) :
    let st' := callCallP2Hint st
    callCalleeStat st = .returned ∧
    (callPhase st = .livePreP2 ∧ callPhase st' = .liveWaitP2 ∨
     callPhase st = .deadInside ∧ callPhase st' = .deadWaitP2) ∧
    CallAt emb caller mEnt mOut ret st' μ ∧
    callTok st' = none ∧ callCalleeStat st' = .inP2 := by
  have h := checkCallState_all st hc.1
  simp only [checkCallState, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hcp2⟩, _⟩, _⟩, _⟩, _⟩
  simp only [htok, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcp2
  refine ⟨hcp2.1.1.1.1.2, hcp2.1.1.1.2,
    ⟨hcp2.1.1.1.1.1, fun u => by rw [hc.2.1 u, hcp2.2 u (mem_allCallLogic u)],
      hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, by rw [hcp2.1.2]; trivial⟩,
    hcp2.1.2, hcp2.1.1.2⟩

theorem callAt_finishT4 {C : Type*} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ}
    {μ : Matching C}
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (htok : callTok st = some (.port .ret)) :
    let st' := callFinishT4Hint st
    callCalleeStat st = .quiet ∧ callPhase st = .liveUnwind ∧
    (callPhase st' = .idleClean ∨ callPhase st' = .idleDirty) ∧
    CallAt emb caller mEnt mOut ret st' μ ∧
    callTok st' = none ∧ callCalleeStat st' = .quiet := by
  have h := checkCallState_all st hc.1
  simp only [checkCallState, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hft4⟩, _⟩, _⟩
  simp only [htok, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hft4
  refine ⟨hft4.1.1.1.1.1.2, hft4.1.1.1.1.2, hft4.1.1.1.2,
    ⟨hft4.1.1.1.1.1.1, fun u => by rw [hc.2.1 u, hft4.2 u (mem_allCallLogic u)],
      hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, by rw [hft4.1.2]; trivial⟩,
    hft4.1.2, hft4.1.1.2⟩

theorem callAt_not_stable {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ} {μ : Matching C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret)
    (hc : CallAt emb caller mEnt mOut ret st μ)
    {s : CallRef} (htok : callTok st = some s)
    (hE : s ≠ .logic .E) (hB : s ≠ .logic .B)
    (hME : s ≠ .port .mEnt) (hR : s ≠ .port .ret) :
    ¬ HTStable G μ := by
  have h := checkCallState_all st hc.1
  simp only [checkCallState, Bool.and_eq_true] at h
  rcases h with ⟨_, hwit⟩
  rw [htok] at hwit
  have hu : HTUniqueAt μ (callRefVal emb caller mEnt mOut ret s) := by
    have h6 := hc.2.2.2.2.2; rw [htok] at h6; exact h6
  have hwit' : (match callMoveHint st with
      | .logic w => callLogicWants w (callMate st w) s
      | .so => s == .logic .o0
      | .sg => s == .logic .g_hi
      | .sr => s == .logic .r1) = true := by
    cases s with
    | logic u =>
      cases u <;> first | exact (hE rfl).elim | exact (hB rfl).elim | exact hwit
    | port p =>
      cases p <;> first | exact (hME rfl).elim | exact (hR rfl).elim | exact hwit
  cases hm : callMoveHint st with
  | logic w =>
    rw [hm] at hwit'
    have hmw := (htMatchedWants_callLogic_iff hemb w (callMate st w) s).mpr hwit'
    rw [← hc.2.1 w] at hmw
    exact ht_not_stable_of_matchedWants hu hmw
  | so =>
    rw [hm, beq_iff_eq] at hwit'; subst hwit'
    refine ht_not_stable_of_matchedWants (w := emb (.so .d)) hu (Or.inl ?_)
    rw [hemb.2.2.2.2.2.2.2.2 (.so .d), hc.2.2.1.1]
    simp [callHTNode, sinkHTNode, HTNode.outs, optToList, callRefVal]
  | sg =>
    rw [hm, beq_iff_eq] at hwit'; subst hwit'
    refine ht_not_stable_of_matchedWants (w := emb (.sg .d)) hu (Or.inl ?_)
    rw [hemb.2.2.2.2.2.2.2.2 (.sg .d), hc.2.2.2.1.1]
    simp [callHTNode, sinkHTNode, HTNode.outs, optToList, callRefVal]
  | sr =>
    rw [hm, beq_iff_eq] at hwit'; subst hwit'
    refine ht_not_stable_of_matchedWants (w := emb (.sr .d)) hu (Or.inl ?_)
    rw [hemb.2.2.2.2.2.2.2.2 (.sr .d), hc.2.2.2.2.1.1]
    simp [callHTNode, sinkHTNode, HTNode.outs, optToList, callRefVal]

private def checkPortFreeRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
      ((if callTok lo == some (.logic .E) then
          allCallLogic.all (fun y => callMate lo y != .port .mEnt) else true) &&
       (if callTok lo == some (.logic .B) then
          allCallLogic.all (fun y => callMate lo y != .port .ret) else true)) &&
      checkPortFreeRange (lo + 1) n

private theorem checkPortFreeRange_spec (lo n : ℕ) (h : checkPortFreeRange lo n = true) :
    ∀ k, lo ≤ k → k < lo + n →
      (callTok k = some (.logic .E) → ∀ y, callMate k y ≠ .port .mEnt) ∧
      (callTok k = some (.logic .B) → ∀ y, callMate k y ≠ .port .ret) := by
  induction n generalizing lo with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    simp only [checkPortFreeRange, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases hkeq : k = lo
    · subst hkeq
      constructor
      · intro hE y
        have h1' := h.1.1
        simp only [hE, beq_self_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at h1'
        exact h1' y (mem_allCallLogic y)
      · intro hB y
        have h2' := h.1.2
        simp only [hB, beq_self_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at h2'
        exact h2' y (mem_allCallLogic y)
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

private theorem portFree_c0 : checkPortFreeRange 0 81 = true := by decide
private theorem portFree_c1 : checkPortFreeRange 81 81 = true := by decide

theorem callMate_ne_mEnt_of_tok_E {st : ℕ} (hst : st < 162)
    (hE : callTok st = some (.logic .E)) (y : CallLogicV) :
    callMate st y ≠ .port .mEnt := by
  if h : st < 81 then exact (checkPortFreeRange_spec 0 81 portFree_c0 st (by omega) h).1 hE y
  else exact (checkPortFreeRange_spec 81 81 portFree_c1 st (by omega) (by omega)).1 hE y

theorem callMate_ne_ret_of_tok_B {st : ℕ} (hst : st < 162)
    (hB : callTok st = some (.logic .B)) (y : CallLogicV) :
    callMate st y ≠ .port .ret := by
  if h : st < 81 then exact (checkPortFreeRange_spec 0 81 portFree_c0 st (by omega) h).2 hB y
  else exact (checkPortFreeRange_spec 81 81 portFree_c1 st (by omega) (by omega)).2 hB y

/-- Execute one internal `CallLogicV` move `wL` from `CallAt ... st μ` when `callTok st = some s`
(`s ∉ {.port .mEnt, .port .ret}`). -/
theorem callAt_step_int {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ}
    {μ μ' : Matching C} {s : CallRef} {wL : CallLogicV}
    (hemb : CallEmbedded G emb caller mEnt mOut ret)
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (htok : callTok st = some s)
    (hME : s ≠ .port .mEnt) (hR : s ≠ .port .ret)
    (hmw : HTMatchedWants G (emb (.logic wL)) (μ.val (emb (.logic wL)))
      (callRefVal emb caller mEnt mOut ret s))
    (hu' : HTUniqueAt μ' (μ.val (emb (.logic wL))))
    (hsw : μ'.val (callRefVal emb caller mEnt mOut ret s) = emb (.logic wL))
    (hws : μ'.val (emb (.logic wL)) = callRefVal emb caller mEnt mOut ret s)
    (hmwu : μ'.val (μ.val (emb (.logic wL))) = μ.val (emb (.logic wL)))
    (hoth : ∀ x, x ≠ callRefVal emb caller mEnt mOut ret s →
      x ≠ emb (.logic wL) → x ≠ μ.val (emb (.logic wL)) → μ'.val x = μ.val x) :
    let st' := callIntHint st wL
    CallAt emb caller mEnt mOut ret st' μ' ∧
    callTok st' = some (callMate st wL) ∧
    callCalleeStat st' = callCalleeStat st ∧
    callIntPhaseOk (callPhase st) (callPhase st') = true := by
  have h := checkCallState_all st hc.1
  simp only [checkCallState, Bool.and_eq_true] at h
  rcases h with ⟨⟨_, hint⟩, _⟩
  rw [htok] at hint
  have hint' : ((callLogicTargets s).all fun w =>
      if callLogicWants w (callMate st w) s = true then
        decide (callIntHint st w < 162) && callMate st w != CallRef.logic w &&
            callTok (callIntHint st w) == some (callMate st w) &&
          callCalleeStat (callIntHint st w) == callCalleeStat st &&
        callIntPhaseOk (callPhase st) (callPhase (callIntHint st w)) &&
        allCallLogic.all fun u =>
          callMate (callIntHint st w) u ==
            if (u == w) = true then s
            else if (CallRef.logic u == s) = true then CallRef.logic w
            else if (CallRef.logic u == callMate st w) = true then CallRef.logic u else callMate st u
      else true) = true := by
    cases s with
    | logic _ => exact hint
    | port p => cases p <;> first | exact (hME rfl).elim | exact (hR rfl).elim | exact hint
  have hw_bool : callLogicWants wL (callMate st wL) s = true := by
    rw [← htMatchedWants_callLogic_iff hemb wL (callMate st wL) s, ← hc.2.1 wL]
    exact hmw
  have hmem : wL ∈ callLogicTargets s := callLogicTargets_complete wL (callMate st wL) s hw_bool
  rw [List.all_eq_true] at hint'
  have hw_spec := hint' wL hmem
  simp only [hw_bool, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq, List.all_eq_true] at hw_spec
  rcases hw_spec with ⟨⟨⟨⟨⟨hst', _⟩, htok'⟩, hcs'⟩, hph'⟩, hmates'⟩
  have hns_s := callRefVal_ne_sink hemb s
  have hns_mw := callRefVal_ne_sink hemb (callMate st wL)
  have hsink_eq : ∀ (x : CallV), (∀ v : CallLogicV, x ≠ .logic v) → μ'.val (emb x) = μ.val (emb x) := by
    intro x hx
    refine hoth (emb x) ?_ ?_ ?_
    · cases x with
      | logic v => exact (hx v rfl).elim
      | so t => exact (hns_s t).1.symm
      | sg t => exact (hns_s t).2.1.symm
      | sr t => exact (hns_s t).2.2.symm
    · exact fun heq => hx wL (hemb.1 heq)
    · rw [hc.2.1 wL]
      cases x with
      | logic v => exact (hx v rfl).elim
      | so t => exact (hns_mw t).1.symm
      | sg t => exact (hns_mw t).2.1.symm
      | sr t => exact (hns_mw t).2.2.symm
  have hso' : SinkAtRest (fun t => emb (.so t)) μ' :=
    ⟨by rw [hsink_eq (.so .d) (fun _ h => CallV.noConfusion h), hc.2.2.1.1],
     by rw [hsink_eq (.so .b) (fun _ h => CallV.noConfusion h), hc.2.2.1.2]⟩
  have hsg' : SinkAtRest (fun t => emb (.sg t)) μ' :=
    ⟨by rw [hsink_eq (.sg .d) (fun _ h => CallV.noConfusion h), hc.2.2.2.1.1],
     by rw [hsink_eq (.sg .b) (fun _ h => CallV.noConfusion h), hc.2.2.2.1.2]⟩
  have hsr' : SinkAtRest (fun t => emb (.sr t)) μ' :=
    ⟨by rw [hsink_eq (.sr .d) (fun _ h => CallV.noConfusion h), hc.2.2.2.2.1.1],
     by rw [hsink_eq (.sr .b) (fun _ h => CallV.noConfusion h), hc.2.2.2.2.1.2]⟩
  have hinj := callRefVal_inj hemb
  refine ⟨⟨hst', fun u => ?_, hso', hsg', hsr', ?_⟩, htok', hcs', hph'⟩
  · rw [hmates' u (mem_allCallLogic u)]
    by_cases huw : u = wL
    · subst huw; simp [hws]
    · by_cases hus : CallRef.logic u = s
      · simp only [huw, ↓reduceIte, hus]
        have heq : emb (.logic u) = callRefVal emb caller mEnt mOut ret s := by rw [← hus]; rfl
        rw [heq, hsw]; rfl
      · by_cases humw : CallRef.logic u = callMate st wL
        · have hne : callMate st wL ≠ s := by rw [← humw]; exact hus
          simp only [huw, ↓reduceIte, humw, hne]
          have heq : emb (.logic u) = μ.val (emb (.logic wL)) := by
            rw [hc.2.1 wL, ← humw]; rfl
          rw [heq, hmwu, ← heq, ← humw]; rfl
        · simp only [huw, ↓reduceIte, hus, humw]
          rw [hoth (emb (.logic u))
            (fun h => hus (hinj h))
            (fun h => huw (CallV.logic.inj (hemb.1 h)))
            (by rw [hc.2.1 wL]; exact fun h => humw (hinj h))]
          exact hc.2.1 u
  · rw [htok']; dsimp only; rw [← hc.2.1 wL]; exact hu'

private theorem sinkAtRest_ne_ext {C : Type*} {emb : SinkV → C} {μ : Matching C} {ext : C}
    (hsr : SinkAtRest emb μ) (hdisj : ∀ t : SinkV, emb t ≠ ext) (t : SinkV) :
    μ.val (emb t) ≠ ext := by
  cases t
  · rw [hsr.1]; exact hdisj .a
  · have : μ.val (emb .a) = emb .d := by rw [← hsr.1, μ.prop]
    rw [this]; exact hdisj .d
  · rw [hsr.2]; exact hdisj .c
  · have : μ.val (emb .c) = emb .b := by rw [← hsr.2, μ.prop]
    rw [this]; exact hdisj .b

/-- Every `HTStep` from `CallAt ... st μ` when `callTok st = some (.logic u)` either:
1. takes an internal `CallLogicV` step preserving `CallAt` and `callIntPhaseOk`,
2. enters one of the 3 sinks (`so / sg / sr`) into `SinkTrapped`,
3. (`u = .E`) executes `CALL_P1`, matching `E ↔ mEnt` and moving to `liveWaitP1 / deadWaitP1`, or
4. (`u = .B`) executes `EXIT_B` (only from `livePostP2`), matching `B ↔ ret` and moving to `liveReturned`. -/
theorem callAt_step_logic {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {st : ℕ}
    {μ μ' : Matching C} {u : CallLogicV}
    (hemb : CallEmbedded G emb caller mEnt mOut ret)
    (hc : CallAt emb caller mEnt mOut ret st μ)
    (htok : callTok st = some (.logic u))
    (hstep : HTStep G μ μ') :
    (∃ st', CallAt emb caller mEnt mOut ret st' μ' ∧
      callCalleeStat st' = callCalleeStat st ∧
      callIntPhaseOk (callPhase st) (callPhase st') = true ∧
      (∀ x, (∀ v : CallV, x ≠ emb v) → x ≠ caller → x ≠ mEnt → x ≠ mOut → x ≠ ret →
        μ'.val x = μ.val x) ∧
      (∀ p : CallPort,
        μ'.val (callRefVal emb caller mEnt mOut ret (.port p)) =
          μ.val (callRefVal emb caller mEnt mOut ret (.port p)) ∨
        callTok st' = some (.port p))) ∨
    SinkTrapped (fun s => emb (.so s)) (emb (.logic .o0)) μ' ∨
    SinkTrapped (fun s => emb (.sg s)) (emb (.logic .g_hi)) μ' ∨
    SinkTrapped (fun s => emb (.sr s)) (emb (.logic .r1)) μ' ∨
    (u = .E ∧ callCalleeStat st = .quiet ∧
      (callPhase st = .livePreP1 ∧ callPhase (callCallP1Hint st) = .liveWaitP1 ∨
       callPhase st = .deadInside ∧ callPhase (callCallP1Hint st) = .deadWaitP1) ∧
      CallAt emb caller mEnt mOut ret (callCallP1Hint st) μ' ∧
      HTUniqueAt μ' (μ.val mEnt) ∧
      μ'.val mEnt = emb (.logic .E) ∧
      HTMatchedWants G mEnt (μ.val mEnt) (emb (.logic .E)) ∧
      (∀ x, x ≠ emb (.logic .E) → x ≠ mEnt → x ≠ μ.val mEnt → μ'.val x = μ.val x)) ∨
    (u = .B ∧ callCalleeStat st = .quiet ∧ callPhase st = .livePostP2 ∧
      callPhase (callExitBHint st) = .liveReturned ∧
      CallAt emb caller mEnt mOut ret (callExitBHint st) μ' ∧
      HTUniqueAt μ' (μ.val ret) ∧
      μ'.val ret = emb (.logic .B) ∧
      HTMatchedWants G ret (μ.val ret) (emb (.logic .B)) ∧
      (∀ x, x ≠ emb (.logic .B) → x ≠ ret → x ≠ μ.val ret → μ'.val x = μ.val x)) := by
  have hu : HTUniqueAt μ (emb (.logic u)) := by
    have h6 := hc.2.2.2.2.2; rw [htok] at h6; exact h6
  rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, hmw, hu', hsw, hws, hmwu, hoth⟩
  rw [hemb.2.2.2.2.2.2.2.2 (.logic u)] at hw_out
  have hclass : (∃ wL : CallLogicV, w = emb (.logic wL)) ∨
      (u = .o0 ∧ w = emb (.so .d)) ∨
      (u = .g_hi ∧ w = emb (.sg .d)) ∨
      (u = .r1 ∧ w = emb (.sr .d)) ∨
      (u = .E ∧ w = mEnt) ∨
      (u = .B ∧ w = ret) := by
    cases u <;> simp only [callHTNode, HTNode.outs, optToList, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false, false_or] at hw_out <;>
    first
    | exact Or.inl ⟨_, hw_out⟩
    | (rcases hw_out with h1 | h2 <;> first
        | exact Or.inl ⟨_, h1⟩
        | exact Or.inl ⟨_, h2⟩
        | exact Or.inr (Or.inl ⟨rfl, h2⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw_out⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hw_out⟩))))
  rcases hclass with ⟨wL, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hw_eq⟩ | ⟨rfl, hw_eq⟩
  · -- Case 1: internal CallLogicV move
    have hint := callAt_step_int hemb hc htok (fun h => CallRef.noConfusion h)
      (fun h => CallRef.noConfusion h) hmw hu' hsw hws hmwu hoth
    refine Or.inl ⟨callIntHint st wL, hint.1, hint.2.2.1, hint.2.2.2, ?_, ?_⟩
    · intro x hxv hc1 hm1 ho1 hr1
      refine hoth x (hxv (.logic u)) (hxv (.logic wL)) ?_
      rw [hc.2.1 wL]
      cases callMate st wL with
      | logic v => exact hxv (.logic v)
      | port p => cases p <;> assumption
    · intro p
      by_cases hpm : callMate st wL = .port p
      · right; rw [hint.2.1, hpm]
      · left
        refine hoth _ ?_ ?_ ?_
        · cases p
          · exact (hemb.2.1 (.logic u)).1.symm
          · exact (hemb.2.1 (.logic u)).2.1.symm
          · exact (hemb.2.1 (.logic u)).2.2.1.symm
          · exact (hemb.2.1 (.logic u)).2.2.2.symm
        · cases p
          · exact (hemb.2.1 (.logic wL)).1.symm
          · exact (hemb.2.1 (.logic wL)).2.1.symm
          · exact (hemb.2.1 (.logic wL)).2.2.1.symm
          · exact (hemb.2.1 (.logic wL)).2.2.2.symm
        · rw [hc.2.1 wL]; exact fun heq => hpm (callRefVal_inj hemb heq.symm)
  · -- Case 2: sink so
    refine Or.inr (Or.inl ⟨hws, Or.inl ⟨?_, ?_⟩⟩)
    · rw [hc.2.2.1.1] at hu'; exact hu'
    · rw [hoth (emb (.so .b)) (fun h => CallV.noConfusion (hemb.1 h))
        (fun h => SinkV.noConfusion (CallV.so.inj (hemb.1 h)))
        (by rw [hc.2.2.1.1]; exact fun h => SinkV.noConfusion (CallV.so.inj (hemb.1 h))),
        hc.2.2.1.2]
  · -- Case 3: sink sg
    refine Or.inr (Or.inr (Or.inl ⟨hws, Or.inl ⟨?_, ?_⟩⟩))
    · rw [hc.2.2.2.1.1] at hu'; exact hu'
    · rw [hoth (emb (.sg .b)) (fun h => CallV.noConfusion (hemb.1 h))
        (fun h => SinkV.noConfusion (CallV.sg.inj (hemb.1 h)))
        (by rw [hc.2.2.2.1.1]; exact fun h => SinkV.noConfusion (CallV.sg.inj (hemb.1 h))),
        hc.2.2.2.1.2]
  · -- Case 4: sink sr
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hws, Or.inl ⟨?_, ?_⟩⟩)))
    · rw [hc.2.2.2.2.1.1] at hu'; exact hu'
    · rw [hoth (emb (.sr .b)) (fun h => CallV.noConfusion (hemb.1 h))
        (fun h => SinkV.noConfusion (CallV.sr.inj (hemb.1 h)))
        (by rw [hc.2.2.2.2.1.1]; exact fun h => SinkV.noConfusion (CallV.sr.inj (hemb.1 h))),
        hc.2.2.2.2.1.2]
  · -- Case 5: CALL_P1 (E -> mEnt)
    subst w
    have h := checkCallState_all st hc.1
    simp only [checkCallState, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨_, hcp1⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    simp only [htok, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hcp1
    rcases hcp1 with ⟨⟨⟨⟨⟨hst', hcs⟩, hph⟩, _⟩, htok'⟩, hmates'⟩
    have hme_ne_call : ∀ v : CallV, emb v ≠ μ.val mEnt := by
      intro v heq
      have h1 : μ.val (emb v) = mEnt := by rw [heq, μ.prop mEnt]
      cases v with
      | logic x =>
        rw [hc.2.1 x] at h1
        exact callMate_ne_mEnt_of_tok_E hc.1 htok x (callRefVal_inj hemb h1)
      | so t => exact sinkAtRest_ne_ext hc.2.2.1 (fun z => (hemb.2.1 (.so z)).2.1) t h1
      | sg t => exact sinkAtRest_ne_ext hc.2.2.2.1 (fun z => (hemb.2.1 (.sg z)).2.1) t h1
      | sr t => exact sinkAtRest_ne_ext hc.2.2.2.2.1 (fun z => (hemb.2.1 (.sr z)).2.1) t h1
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hcs, hph, ?_, hu', hws, hmw, hoth⟩))))
    have hother : ∀ v : CallV, v ≠ .logic .E → μ'.val (emb v) = μ.val (emb v) :=
      fun v hv => hoth (emb v) (fun h => hv (hemb.1 h)) (hemb.2.1 v).2.1 (hme_ne_call v)
    refine ⟨hst', fun x => ?_,
      ⟨by rw [hother _ (by decide), hc.2.2.1.1], by rw [hother _ (by decide), hc.2.2.1.2]⟩,
      ⟨by rw [hother _ (by decide), hc.2.2.2.1.1], by rw [hother _ (by decide), hc.2.2.2.1.2]⟩,
      ⟨by rw [hother _ (by decide), hc.2.2.2.2.1.1], by rw [hother _ (by decide), hc.2.2.2.2.1.2]⟩,
      by rw [htok']; trivial⟩
    rw [hmates' x (mem_allCallLogic x)]
    by_cases hxE : x = .E
    · subst hxE; simp [callRefVal, hsw]
    · simp [hxE, hother (.logic x) (fun h => hxE (CallV.logic.inj h)), hc.2.1 x]
  · -- Case 6: EXIT_B (B -> ret)
    subst w
    have h := checkCallState_all st hc.1
    simp only [checkCallState, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨_, hexb⟩, _⟩, _⟩, _⟩
    simp only [htok, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hexb
    rcases hexb with ⟨⟨⟨⟨⟨⟨⟨hst', hcs⟩, hph⟩, hph'⟩, _⟩, htok'⟩, _⟩, hmates'⟩
    have hret_ne_call : ∀ v : CallV, emb v ≠ μ.val ret := by
      intro v heq
      have h1 : μ.val (emb v) = ret := by rw [heq, μ.prop ret]
      cases v with
      | logic x =>
        rw [hc.2.1 x] at h1
        exact callMate_ne_ret_of_tok_B hc.1 htok x (callRefVal_inj hemb h1)
      | so t => exact sinkAtRest_ne_ext hc.2.2.1 (fun z => (hemb.2.1 (.so z)).2.2.2) t h1
      | sg t => exact sinkAtRest_ne_ext hc.2.2.2.1 (fun z => (hemb.2.1 (.sg z)).2.2.2) t h1
      | sr t => exact sinkAtRest_ne_ext hc.2.2.2.2.1 (fun z => (hemb.2.1 (.sr z)).2.2.2) t h1
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hcs, hph, hph', ?_, hu', hws, hmw, hoth⟩))))
    have hother : ∀ v : CallV, v ≠ .logic .B → μ'.val (emb v) = μ.val (emb v) :=
      fun v hv => hoth (emb v) (fun h => hv (hemb.1 h)) (hemb.2.1 v).2.2.2 (hret_ne_call v)
    refine ⟨hst', fun x => ?_,
      ⟨by rw [hother _ (by decide), hc.2.2.1.1], by rw [hother _ (by decide), hc.2.2.1.2]⟩,
      ⟨by rw [hother _ (by decide), hc.2.2.2.1.1], by rw [hother _ (by decide), hc.2.2.2.1.2]⟩,
      ⟨by rw [hother _ (by decide), hc.2.2.2.2.1.1], by rw [hother _ (by decide), hc.2.2.2.2.1.2]⟩,
      by rw [htok']; trivial⟩
    rw [hmates' x (mem_allCallLogic x)]
    by_cases hxB : x = .B
    · subst hxB; simp [callRefVal, hsw]
    · simp [hxB, hother (.logic x) (fun h => hxB (CallV.logic.inj h)), hc.2.1 x]
end Roommates.Convergence.ReachQBFLower
