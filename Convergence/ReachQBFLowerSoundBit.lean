import Convergence.ReachQBFLowerSoundCall

/-!
Degree-`(2k + 1)` PSPACE reduction soundness, Part 2:
Universal `CallV.O` sink trap (`CallO0Safe`, `CallO0Trapped`, `CallOutTrapped`, `Doomed`),
`Raw4V` + `BitV` soundness (all 4 port kinds `r0, r1, f01, f10`, Phase 1, Phase 2,
and dead bit walks).
-/

namespace Roommates.Convergence.ReachQBFLower

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.ReachQBF

/-! ### Section 1: Universal `CallV.O` sink trap (`CallO0Safe`, `CallO0Trapped`, `CallOutTrapped`, `Doomed`) -/

theorem callEmb_node {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (h : CallEmbedded G emb caller mEnt mOut ret) (u : CallV) :
    G.node (emb u) = callHTNode emb caller mEnt mOut ret u :=
  h.2.2.2.2.2.2.2.2 u

/-- A `CallV` gadget is safe to absorb any stray entry at `mOut` into its `so` sink. -/
def CallO0Safe {C : Type*} (emb : CallV → C) (μ : Matching C) : Prop :=
  μ.val (emb (.logic .O)) = emb (.logic .o0) ∧
  μ.val (emb (.logic .x0)) ≠ emb (.logic .g) ∧
  SinkAtRest (fun t => emb (.so t)) μ

theorem callAt_o0Safe {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C}
    (hemb : CallEmbedded G emb caller mEnt mOut ret)
    {st : ℕ} {μ : Matching C} (h : CallAt emb caller mEnt mOut ret st μ)
    (hph : callPhase st = .idleClean ∨ callPhase st = .idleDirty ∨
      callPhase st = .liveReturned) :
    CallO0Safe emb μ := by
  have ⟨hx, hO, hso⟩ := callAt_safe_o0 hemb h hph
  exact ⟨hO, hx, hso⟩

/-- Token is trapped at `o0` of a `CallV` with `x0 ≠ g` and `so` at rest: forced into `so`. -/
def CallO0Trapped {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (emb : CallV → C) (caller mEnt mOut ret : C) (μ : Matching C) : Prop :=
  CallEmbedded G emb caller mEnt mOut ret ∧
  HTUniqueAt μ (emb (.logic .o0)) ∧
  μ.val (emb (.logic .x0)) ≠ emb (.logic .g) ∧
  SinkAtRest (fun t => emb (.so t)) μ

theorem callO0Trapped_not_stable {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {μ : Matching C}
    (h : CallO0Trapped G emb caller mEnt mOut ret μ) :
    ¬ HTStable G μ := by
  have hmw : HTMatchedWants G (emb (.so .d)) (μ.val (emb (.so .d))) (emb (.logic .o0)) := by
    left
    refine ⟨?_, ?_⟩
    · rw [callEmb_node h.1 (.so .d)]; rfl
    · rw [h.2.2.2.1, callEmb_node h.1 (.so .d)]; simp [callHTNode, sinkHTNode, HTNode.outs, optToList]
  exact ht_not_stable_of_matchedWants h.2.1 hmw

theorem callO0Trapped_step {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {μ μ' : Matching C}
    (h : CallO0Trapped G emb caller mEnt mOut ret μ) (hstep : HTStep G μ μ') :
    SinkTrapped (fun t => emb (.so t)) (emb (.logic .o0)) μ' := by
  rcases htStep_unique_dest h.2.1 hstep with ⟨w, hw_out, _, hmw, hu', _, hws, _, hoth⟩
  rw [callEmb_node h.1 (.logic .o0)] at hw_out
  simp only [callHTNode, HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
  rcases hw_out with rfl | rfl
  · exfalso
    rcases hmw with ⟨hsi, _⟩ | ⟨_, hhi⟩
    · rw [callEmb_node h.1 (.logic .x0)] at hsi
      simp only [callHTNode, Option.some.injEq] at hsi
      exact CallLogicV.noConfusion (CallV.logic.inj (h.1.1 hsi))
    · rw [callEmb_node h.1 (.logic .x0)] at hhi
      simp only [callHTNode, Option.some.injEq] at hhi
      exact h.2.2.1 hhi.symm
  · refine ⟨hws, Or.inl ⟨?_, ?_⟩⟩
    · rw [h.2.2.2.1] at hu'; exact hu'
    · rw [hoth (emb (.so .b))
        (fun heq => CallV.noConfusion (h.1.1 heq))
        (fun heq => SinkV.noConfusion (CallV.so.inj (h.1.1 heq)))
        (by rw [h.2.2.2.1]; exact fun heq => SinkV.noConfusion (CallV.so.inj (h.1.1 heq))),
        h.2.2.2.2]

/-- Token is trapped at `mOut` of a `CallV` whose only out is `O`, with `CallO0Safe`. -/
def CallOutTrapped {C : Type*} [Fintype C] [DecidableEq C]
    (G : HTGraph C) (emb : CallV → C) (caller mEnt mOut ret : C) (μ : Matching C) : Prop :=
  CallEmbedded G emb caller mEnt mOut ret ∧
  HTUniqueAt μ mOut ∧
  (G.node mOut).outs = [emb (.logic .O)] ∧
  CallO0Safe emb μ

theorem callOutTrapped_not_stable {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {μ : Matching C}
    (h : CallOutTrapped G emb caller mEnt mOut ret μ) :
    ¬ HTStable G μ := by
  have hmw : HTMatchedWants G (emb (.logic .O)) (μ.val (emb (.logic .O))) mOut := by
    left
    refine ⟨?_, ?_⟩
    · rw [callEmb_node h.1 (.logic .O)]; rfl
    · rw [h.2.2.2.1, callEmb_node h.1 (.logic .O)]; simp [callHTNode, HTNode.outs, optToList]
  exact ht_not_stable_of_matchedWants h.2.1 hmw

theorem callOutTrapped_step {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {emb : CallV → C} {caller mEnt mOut ret : C} {μ μ' : Matching C}
    (h : CallOutTrapped G emb caller mEnt mOut ret μ) (hstep : HTStep G μ μ') :
    CallO0Trapped G emb caller mEnt mOut ret μ' := by
  rcases htStep_unique_dest h.2.1 hstep with ⟨w, hw_out, _, _, hu', _, _, _, hoth⟩
  rw [h.2.2.1, List.mem_singleton] at hw_out
  subst hw_out
  have hne_mOut : ∀ v : CallV, emb v ≠ mOut := fun v => (h.1.2.1 v).2.2.1
  have hother : ∀ v : CallV, v ≠ .logic .O → v ≠ .logic .o0 → μ'.val (emb v) = μ.val (emb v) :=
    fun v h1 h2 => hoth (emb v) (hne_mOut v) (fun heq => h1 (h.1.1 heq))
      (by rw [h.2.2.2.1]; exact fun heq => h2 (h.1.1 heq))
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · rw [h.2.2.2.1] at hu'; exact hu'
  · rw [hother (.logic .x0) (by decide) (by decide)]; exact h.2.2.2.2.1
  · rw [hother (.so .d) (by decide) (by decide)]; exact h.2.2.2.2.2.1
  · rw [hother (.so .b) (by decide) (by decide)]; exact h.2.2.2.2.2.2

/-- A matching is irreversibly trapped in a sink or `CallV.O → o0 → so` trap. -/
def Doomed {C : Type*} [Fintype C] [DecidableEq C] (G : HTGraph C) (μ : Matching C) : Prop :=
  (∃ emb entry, SinkEmbedded G emb entry ∧ SinkTrapped emb entry μ) ∨
  (∃ emb caller mEnt mOut ret, CallO0Trapped G emb caller mEnt mOut ret μ) ∨
  (∃ emb caller mEnt mOut ret, CallOutTrapped G emb caller mEnt mOut ret μ)

theorem doomed_not_stable {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {μ : Matching C} (h : Doomed G μ) : ¬ HTStable G μ := by
  rcases h with ⟨emb, entry, he, ht⟩ | ⟨emb, c, e, o, r, ht⟩ | ⟨emb, c, e, o, r, ht⟩
  · exact sinkTrapped_not_stable he ht
  · exact callO0Trapped_not_stable ht
  · exact callOutTrapped_not_stable ht

theorem doomed_step {C : Type*} [Fintype C] [DecidableEq C]
    {G : HTGraph C} {μ μ' : Matching C} (h : Doomed G μ) (hstep : HTStep G μ μ') :
    Doomed G μ' := by
  rcases h with ⟨emb, entry, he, ht⟩ | ⟨emb, c, e, o, r, ht⟩ | ⟨emb, c, e, o, r, ht⟩
  · exact Or.inl ⟨emb, entry, he, sinkTrapped_step he ht hstep⟩
  · exact Or.inl ⟨fun t => emb (.so t), emb (.logic .o0), callEmbedded_so ht.1,
      callO0Trapped_step ht hstep⟩
  · exact Or.inr (Or.inl ⟨emb, c, e, o, r, callOutTrapped_step ht hstep⟩)


/-! ### Section 2: `RawCTrapSafe`, `BitRest`, and `BitDead` -/

/-- Shorthand for bit `v`'s length `L = lowerBitLen Φ v`. -/
abbrev bitLen (Φ : QBF) (v : Fin Φ.qprefix.length) : ℕ := lowerBitLen Φ v

theorem bitLen_pos (Φ : QBF) (v : Fin Φ.qprefix.length) : 0 < bitLen Φ v := by
  unfold bitLen lowerBitLen; omega

/-- Bit-ring vertex `i mod L` of variable `v` in `LowerCoreV Φ`. -/
def bitRing (Φ : QBF) (v : Fin Φ.qprefix.length) (i : ℕ) : LowerCoreV Φ :=
  .inr (.inr ⟨v, .ring (ringFin (bitLen_pos Φ v) i)⟩)

def bitL0 (Φ : QBF) (v : Fin Φ.qprefix.length) : LowerCoreV Φ := .inr (.inr ⟨v, .l0⟩)
def bitL1 (Φ : QBF) (v : Fin Φ.qprefix.length) : LowerCoreV Φ := .inr (.inr ⟨v, .l1⟩)
def bitSl1 (Φ : QBF) (v : Fin Φ.qprefix.length) (s : SinkV) : LowerCoreV Φ :=
  .inr (.inr ⟨v, .sl1 s⟩)

theorem bitRing_inj {Φ : QBF} {v : Fin Φ.qprefix.length} {i j : ℕ}
    (hi : i < bitLen Φ v) (hj : j < bitLen Φ v)
    (heq : bitRing Φ v i = bitRing Φ v j) : i = j := by
  have h1 := Sum.inr.inj (Sum.inr.inj heq)
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  have h3 := BitV.ring.inj h2
  have h4 := congrArg Fin.val h3
  simp only [ringFin, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h4
  exact h4

theorem bitSl1_embedded (Φ : QBF) (v : Fin Φ.qprefix.length) :
    SinkEmbedded (lowerHT Φ) (bitSl1 Φ v) (bitL1 Φ v) := by
  refine ⟨fun s1 s2 h => ?_, fun s => rfl⟩
  have h1 := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2
  exact BitV.sl1.inj h1

/-- An idle `Raw4V.c` vertex `c` (inside `LowerModV`) whose capture traps `lowerHT Φ` in `Doomed`. -/
def RawCTrapSafe (Φ : QBF) (c : LowerCoreV Φ) (μ : Matching (LowerCoreV Φ)) : Prop :=
  ∃ (embC : CallV → LowerModV (lowerCompileProg Φ))
    (caller ret : LowerCoreV Φ)
    (mEnt mOut cMod : LowerModV (lowerCompileProg Φ)),
    c = .inr (.inl cMod) ∧
    CallEmbedded (lowerHT Φ) (fun u => .inr (.inl (embC u)))
      caller (.inr (.inl mEnt)) (.inr (.inl mOut)) ret ∧
    ((lowerHT Φ).node (.inr (.inl mOut))).outs = [.inr (.inl (embC (.logic .O)))] ∧
    μ.val (.inr (.inl cMod)) = .inr (.inl mOut) ∧
    cMod ≠ mOut ∧
    (∀ u : CallV, cMod ≠ embC u) ∧
    (∀ (v' : Fin Φ.qprefix.length) (k' : PortKind) (s' : ℕ)
      (f' : Raw4V → LowerModV (lowerCompileProg Φ)) (r : Raw4V) (u : CallV),
      lowerPortLookup (lowerCompileProg Φ) v' k' s' = some f' → embC u ≠ f' r) ∧
    CallO0Safe (fun u => .inr (.inl (embC u))) μ

theorem rawCTrapSafe_congr_mod {Φ : QBF} {c : LowerCoreV Φ} {μ μ' : Matching (LowerCoreV Φ)}
    (h : RawCTrapSafe Φ c μ)
    (heq : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m))) :
    RawCTrapSafe Φ c μ' := by
  rcases h with ⟨embC, caller, ret, mEnt, mOut, cMod, rfl, hemb, houts, hcm, hne, hcne, hdisj, hsafe⟩
  refine ⟨embC, caller, ret, mEnt, mOut, cMod, rfl, hemb, houts, ?_, hne, hcne, hdisj, ?_, ?_, ?_, ?_⟩
  · rw [heq]; exact hcm
  · rw [heq]; exact hsafe.1
  · rw [heq]; exact hsafe.2.1
  · rw [heq]; exact hsafe.2.2.1
  · rw [heq]; exact hsafe.2.2.2

/-- Capturing a `RawCTrapSafe` vertex `c` from any bit vertex `b` yields `Doomed`. -/
theorem rawCTrapSafe_capture_from_bit {Φ : QBF} {v : Fin Φ.qprefix.length} {b : BitV (bitLen Φ v)}
    {c : LowerCoreV Φ} {μ μ' : Matching (LowerCoreV Φ)}
    (htrap : RawCTrapSafe Φ c μ)
    (hu' : HTUniqueAt μ' (μ.val c))
    (hoth : ∀ x, x ≠ .inr (.inr ⟨v, b⟩) → x ≠ c → x ≠ μ.val c → μ'.val x = μ.val x) :
    Doomed (lowerHT Φ) μ' := by
  rcases htrap with ⟨embC, caller, ret, mEnt, mOut, cMod, rfl, hemb, houts, hcm, hne, hcne, _, hsafe⟩
  have hmod : ∀ u : CallV, μ'.val (.inr (.inl (embC u))) = μ.val (.inr (.inl (embC u))) := by
    intro u
    refine hoth _ (by simp) (fun h => hcne u (Sum.inl.inj (Sum.inr.inj h)).symm) ?_
    rw [hcm]; exact (hemb.2.1 u).2.2.1
  refine Or.inr (Or.inr ⟨fun u => .inr (.inl (embC u)), _, _, _, _, hemb, ?_, houts, ?_, ?_, ?_, ?_⟩)
  · rw [hcm] at hu'; exact hu'
  · rw [hmod]; exact hsafe.1
  · rw [hmod]; exact hsafe.2.1
  · rw [hmod]; exact hsafe.2.2.1
  · rw [hmod]; exact hsafe.2.2.2

/-- Bit `v` is at rest in canonical Boolean state `val`. -/
def BitRest (Φ : QBF) (v : Fin Φ.qprefix.length) (val : Bool)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  ∀ b : BitV (bitLen Φ v),
    μ.val (.inr (.inr ⟨v, b⟩)) =
      .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) val b⟩)

/-- Dead state at `l1` with `l0` refusing `l1`: forced into `sl1`. -/
def BitDeadL1 (Φ : QBF) (v : Fin Φ.qprefix.length) (μ : Matching (LowerCoreV Φ)) : Prop :=
  HTUniqueAt μ (bitL1 Φ v) ∧
  μ.val (bitL0 Φ v) ≠ bitL1 Φ v ∧
  μ.val (bitL0 Φ v) ≠ bitRing Φ v 1 ∧
  SinkAtRest (bitSl1 Φ v) μ

/-- Dead even walk down bit `v` toward `BitDeadL1`. -/
def BitDeadEvenWalk (Φ : QBF) (v : Fin Φ.qprefix.length) (k : ℕ)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  2 ≤ k ∧ k ≤ bitLen Φ v - 2 ∧ k % 2 = 0 ∧
  HTUniqueAt μ (bitRing Φ v k) ∧
  μ.val (bitRing Φ v 1) = bitL1 Φ v ∧
  (∀ j, 2 ≤ j → j < k → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1)) ∧
  μ.val (bitL0 Φ v) ≠ bitL1 Φ v ∧
  μ.val (bitL0 Φ v) ≠ bitRing Φ v 1 ∧
  SinkAtRest (bitSl1 Φ v) μ ∧
  (∀ s c, lowerPortCore Φ v .r1 s .c = some c → 4 * s + 4 ≤ k → RawCTrapSafe Φ c μ)

/-- Dead odd walk down bit `v` into the `{ring 1, l0, l1}` trap loop. -/
def BitDeadOddWalk (Φ : QBF) (v : Fin Φ.qprefix.length) (k : ℕ)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  1 ≤ k ∧ k ≤ bitLen Φ v - 3 ∧ k % 2 = 1 ∧
  HTUniqueAt μ (bitRing Φ v k) ∧
  μ.val (bitL0 Φ v) = bitL1 Φ v ∧
  (∀ j, 1 ≤ j → j < k → j % 2 = 1 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1)) ∧
  SinkAtRest (bitSl1 Φ v) μ ∧
  (∀ k' s c, lowerPortCore Φ v k' s .c = some c →
    (k' = .f01 ∨ k' = .f10 ∨ (k' = .r0 ∧ 4 * s + 3 ≤ k)) → RawCTrapSafe Φ c μ)

/-- Dead odd loop at `l0`. -/
def BitDeadOddL0 (Φ : QBF) (v : Fin Φ.qprefix.length) (μ : Matching (LowerCoreV Φ)) : Prop :=
  HTUniqueAt μ (bitL0 Φ v) ∧
  μ.val (bitRing Φ v 1) = bitL1 Φ v ∧
  SinkAtRest (bitSl1 Φ v) μ ∧
  (∀ k' s c, lowerPortCore Φ v k' s .c = some c → (k' = .f01 ∨ k' = .f10) → RawCTrapSafe Φ c μ)

/-- Dead odd loop at `l1`. -/
def BitDeadOddL1 (Φ : QBF) (v : Fin Φ.qprefix.length) (μ : Matching (LowerCoreV Φ)) : Prop :=
  HTUniqueAt μ (bitL1 Φ v) ∧
  μ.val (bitL0 Φ v) = bitRing Φ v 1 ∧
  SinkAtRest (bitSl1 Φ v) μ ∧
  (∀ k' s c, lowerPortCore Φ v k' s .c = some c → (k' = .f01 ∨ k' = .f10) → RawCTrapSafe Φ c μ)

/-- Global dead/trapped predicate on `lowerHT Φ`: never stable, closed under `HTStep`. -/
def BitDead (Φ : QBF) (μ : Matching (LowerCoreV Φ)) : Prop :=
  Doomed (lowerHT Φ) μ ∨
  (∃ v, BitDeadL1 Φ v μ) ∨
  (∃ v k, BitDeadEvenWalk Φ v k μ) ∨
  (∃ v k, BitDeadOddWalk Φ v k μ) ∨
  (∃ v, BitDeadOddL0 Φ v μ) ∨
  (∃ v, BitDeadOddL1 Φ v μ)


theorem bitRing_mod_sub_one {Φ : QBF} {v : Fin Φ.qprefix.length} {i : ℕ} (hi : 1 ≤ i) :
    bitRing Φ v (i + bitLen Φ v - 1) = bitRing Φ v (i - 1) := by
  have h1 : i + bitLen Φ v - 1 = (i - 1) + bitLen Φ v := by omega
  have hfin : ringFin (bitLen_pos Φ v) (i + bitLen Φ v - 1) =
      ringFin (bitLen_pos Φ v) (i - 1) := by
    apply Fin.ext
    change (i + bitLen Φ v - 1) % bitLen Φ v = (i - 1) % bitLen Φ v
    rw [h1, Nat.add_mod_right]
  unfold bitRing
  rw [hfin]

theorem bitRing_node_zero (Φ : QBF) (v : Fin Φ.qprefix.length) :
    (lowerHT Φ).node (bitRing Φ v 0) =
      ⟨lowerPortCore Φ v .f01 0 .a, lowerPortCore Φ v .f10 0 .a,
       some (bitRing Φ v (bitLen Φ v - 1)), some (bitL0 Φ v)⟩ := by
  change bitHTNode Φ v (.ring (ringFin (bitLen_pos Φ v) 0)) = _
  have hval : (ringFin (bitLen_pos Φ v) 0).val = 0 := by simp [ringFin]
  unfold bitHTNode; dsimp only
  simp only [hval, ↓reduceIte]; rfl

theorem bitRing_node_one (Φ : QBF) (v : Fin Φ.qprefix.length) :
    (lowerHT Φ).node (bitRing Φ v 1) =
      ⟨some (bitRing Φ v 2), some (bitL0 Φ v),
       lowerPortCore Φ v .f10 0 .c, some (bitL1 Φ v)⟩ := by
  change bitHTNode Φ v (.ring (ringFin (bitLen_pos Φ v) 1)) = _
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  have hval : (ringFin (bitLen_pos Φ v) 1).val = 1 := Nat.mod_eq_of_lt (by omega)
  unfold bitHTNode; dsimp only
  simp only [hval, Nat.one_ne_zero, ↓reduceIte]; rfl

theorem bitRing_si_succ {Φ : QBF} {v : Fin Φ.qprefix.length} {i : ℕ}
    (hi1 : 1 ≤ i) (hiL : i < bitLen Φ v) :
    ((lowerHT Φ).node (bitRing Φ v i)).si = some (bitRing Φ v (i + 1)) := by
  change (bitHTNode Φ v (.ring (ringFin (bitLen_pos Φ v) i))).si = _
  have hval : (ringFin (bitLen_pos Φ v) i).val = i := Nat.mod_eq_of_lt hiL
  unfold bitHTNode; dsimp only
  have h0 : (ringFin (bitLen_pos Φ v) i).val ≠ 0 := by omega
  by_cases h1 : (ringFin (bitLen_pos Φ v) i).val = 1
  · simp only [↓reduceIte, h1]
    have hi : i = 1 := by omega
    subst hi; rfl
  · simp only [h0, ↓reduceIte, h1]
    split_ifs <;> simp [hval, bitRing]

theorem bitL0_node (Φ : QBF) (v : Fin Φ.qprefix.length) :
    (lowerHT Φ).node (bitL0 Φ v) =
      ⟨some (bitRing Φ v 0), some (bitL1 Φ v),
       lowerPortCore Φ v .f01 0 .c, some (bitRing Φ v 1)⟩ := rfl

theorem bitL1_node (Φ : QBF) (v : Fin Φ.qprefix.length) :
    (lowerHT Φ).node (bitL1 Φ v) =
      ⟨some (bitRing Φ v 1), none, some (bitL0 Φ v), some (bitSl1 Φ v .d)⟩ := rfl

theorem bitRing_pred_mem_outs {Φ : QBF} {v : Fin Φ.qprefix.length} {i : ℕ}
    (hi2 : 2 ≤ i) (hiL : i < bitLen Φ v) :
    bitRing Φ v (i - 1) ∈ ((lowerHT Φ).node (bitRing Φ v i)).outs := by
  change _ ∈ (bitHTNode Φ v (.ring (ringFin (bitLen_pos Φ v) i))).outs
  have hval : (ringFin (bitLen_pos Φ v) i).val = i := Nat.mod_eq_of_lt hiL
  unfold bitHTNode; dsimp only
  have h0 : (ringFin (bitLen_pos Φ v) i).val ≠ 0 := by omega
  have h1 : (ringFin (bitLen_pos Φ v) i).val ≠ 1 := by omega
  simp only [h0, ↓reduceIte, h1]
  by_cases h3 : 3 ≤ (ringFin (bitLen_pos Φ v) i).val ∧
      ((ringFin (bitLen_pos Φ v) i).val - 3) / 4 < (lowerBitReads Φ v).length
  · rw [dif_pos h3]
    split_ifs <;> simp [hval, HTNode.outs, optToList, bitRing]
  · rw [dif_neg h3]
    simp only [HTNode.outs, optToList, List.append_nil, List.mem_singleton, hval]
    exact (bitRing_mod_sub_one (Φ := Φ) (v := v) (by omega)).symm

theorem bitRing_mem_outs {Φ : QBF} {v : Fin Φ.qprefix.length} {i : ℕ}
    (hi2 : 2 ≤ i) (hiL : i < bitLen Φ v) {w : LowerCoreV Φ}
    (hw : w ∈ ((lowerHT Φ).node (bitRing Φ v i)).outs) :
    w = bitRing Φ v (i - 1) ∨
    (i % 2 = 0 ∧ ∃ s, 4 * s + 4 = i ∧ lowerPortCore Φ v .r1 s .c = some w) ∨
    (i % 2 = 1 ∧ ∃ s, 4 * s + 3 = i ∧ lowerPortCore Φ v .r0 s .c = some w) := by
  change w ∈ (bitHTNode Φ v (.ring (ringFin (bitLen_pos Φ v) i))).outs at hw
  have hval : (ringFin (bitLen_pos Φ v) i).val = i := Nat.mod_eq_of_lt hiL
  unfold bitHTNode at hw; dsimp only at hw
  have h0 : (ringFin (bitLen_pos Φ v) i).val ≠ 0 := by omega
  have h1 : (ringFin (bitLen_pos Φ v) i).val ≠ 1 := by omega
  simp only [h0, ↓reduceIte, h1] at hw
  by_cases h3 : 3 ≤ (ringFin (bitLen_pos Φ v) i).val ∧
      ((ringFin (bitLen_pos Φ v) i).val - 3) / 4 < (lowerBitReads Φ v).length
  · rw [dif_pos h3] at hw
    revert hw
    cases hpol : ((lowerBitReads Φ v)[((ringFin (bitLen_pos Φ v) i).val - 3) / 4]'h3.2).pol <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> intro hw
    · split_ifs at hw with hEq hPr
      · simp only [HTNode.outs, optToList, List.nil_append, List.mem_singleton, hval] at hw
        exact Or.inl hw
      · simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton, hval] at hw
        rcases hw with rfl | hopt
        · exact Or.inl rfl
        · cases hpc : lowerPortCore Φ v .r0 ((i - 3) / 4) .c with
          | none => simp [hpc] at hopt
          | some c =>
            simp only [hpc, List.mem_singleton] at hopt
            subst hopt
            exact Or.inr (Or.inr ⟨by omega, (i - 3) / 4, by omega, hpc⟩)
      · simp only [HTNode.outs, optToList, List.append_nil, List.mem_singleton, hval] at hw
        exact Or.inl hw
    · split_ifs at hw with hEq hPr
      · simp only [HTNode.outs, optToList, List.nil_append, List.mem_singleton, hval] at hw
        exact Or.inl hw
      · simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton, hval] at hw
        rcases hw with rfl | hopt
        · exact Or.inl rfl
        · cases hpc : lowerPortCore Φ v .r1 ((i - 3) / 4) .c with
          | none => simp [hpc] at hopt
          | some c =>
            simp only [hpc, List.mem_singleton] at hopt
            subst hopt
            exact Or.inr (Or.inl ⟨by omega, (i - 3) / 4, by omega, hpc⟩)
      · simp only [HTNode.outs, optToList, List.append_nil, List.mem_singleton, hval] at hw
        exact Or.inl hw
  · rw [dif_neg h3] at hw
    simp only [HTNode.outs, optToList, List.append_nil, List.mem_singleton, hval] at hw
    exact Or.inl (hw.trans (bitRing_mod_sub_one (Φ := Φ) (v := v) (by omega)))

theorem bitDead_not_stable {Φ : QBF} {μ : Matching (LowerCoreV Φ)}
    (h : BitDead Φ μ) : ¬ HTStable (lowerHT Φ) μ := by
  rcases h with hd | ⟨v, hl1⟩ | ⟨v, k, hev⟩ | ⟨v, k, hod⟩ | ⟨v, hl0⟩ | ⟨v, hl1⟩
  · exact doomed_not_stable hd
  · refine ht_not_stable_of_matchedWants (w := bitSl1 Φ v .d) hl1.1 (Or.inl ?_)
    refine ⟨rfl, ?_⟩
    rw [hl1.2.2.2.1]; simp [lowerHT, htGraphOfOriented, lowerHTNode, bitHTNode, sinkHTNode,
      HTNode.outs, optToList, bitSl1]
  · rcases hev with ⟨hk2, hkL, _, hu, h1l1, hring, _, _, _, _⟩
    have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
    refine ht_not_stable_of_matchedWants (w := bitRing Φ v (k - 1)) hu (Or.inl ?_)
    have hsi : ((lowerHT Φ).node (bitRing Φ v (k - 1))).si = some (bitRing Φ v k) := by
      have := bitRing_si_succ (Φ := Φ) (v := v) (i := k - 1) (by omega) (by omega)
      have hkm : k - 1 + 1 = k := by omega
      rwa [hkm] at this
    refine ⟨hsi, ?_⟩
    by_cases hk2' : k = 2
    · subst hk2'; rw [h1l1, bitRing_node_one]
      simp [HTNode.outs, optToList]
    · have hprev : μ.val (bitRing Φ v (k - 1)) = bitRing Φ v (k - 2) := by
        have h1 := hring (k - 2) (by omega) (by omega) (by omega)
        have hkm : k - 2 + 1 = k - 1 := by omega
        rw [hkm] at h1
        rw [← h1, μ.prop]
      rw [hprev]
      have hkm2 : k - 1 - 1 = k - 2 := by omega
      rw [← hkm2]
      exact bitRing_pred_mem_outs (by omega) (by omega)
  · rcases hod with ⟨hk1, hkL, hkodd, hu, hl0l1, hring, _, _⟩
    have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
    by_cases hk1' : k = 1
    · subst hk1'
      refine ht_not_stable_of_matchedWants (w := bitL1 Φ v) hu (Or.inl ⟨rfl, ?_⟩)
      have hl10 : μ.val (bitL1 Φ v) = bitL0 Φ v := by rw [← hl0l1, μ.prop]
      rw [hl10]
      simp [lowerHT, htGraphOfOriented, lowerHTNode, bitHTNode, HTNode.outs, optToList, bitL0, bitL1]
    · refine ht_not_stable_of_matchedWants (w := bitRing Φ v (k - 1)) hu (Or.inl ?_)
      have hsi : ((lowerHT Φ).node (bitRing Φ v (k - 1))).si = some (bitRing Φ v k) := by
        have := bitRing_si_succ (Φ := Φ) (v := v) (i := k - 1) (by omega) (by omega)
        have hkm : k - 1 + 1 = k := by omega
        rwa [hkm] at this
      refine ⟨hsi, ?_⟩
      have hprev : μ.val (bitRing Φ v (k - 1)) = bitRing Φ v (k - 2) := by
        have h1 := hring (k - 2) (by omega) (by omega) (by omega)
        have hkm : k - 2 + 1 = k - 1 := by omega
        rw [hkm] at h1
        rw [← h1, μ.prop]
      rw [hprev]
      have hkm2 : k - 1 - 1 = k - 2 := by omega
      rw [← hkm2]
      exact bitRing_pred_mem_outs (by omega) (by omega)
  · refine ht_not_stable_of_matchedWants (w := bitRing Φ v 1) hl0.1 (Or.inr ?_)
    rw [bitRing_node_one, hl0.2.1]; simp
  · refine ht_not_stable_of_matchedWants (w := bitSl1 Φ v .d) hl1.1 (Or.inl ⟨rfl, ?_⟩)
    rw [hl1.2.2.1.1]
    simp [lowerHT, htGraphOfOriented, lowerHTNode, bitHTNode, sinkHTNode, HTNode.outs, optToList, bitSl1]


theorem bitDead_step {Φ : QBF} {μ μ' : Matching (LowerCoreV Φ)}
    (h : BitDead Φ μ) (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' := by
  rcases h with hd | ⟨v, hl1⟩ | ⟨v, k, hev⟩ | ⟨v, k, hod⟩ | ⟨v, hl0⟩ | ⟨v, hl1⟩
  · exact Or.inl (doomed_step hd hstep)
  · -- BitDeadL1 -> SinkTrapped sl1
    rcases htStep_unique_dest hl1.1 hstep with ⟨w, hw_out, _, hmw, hu', _, hws, _, hoth⟩
    rw [bitL1_node] at hw_out
    simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
    rcases hw_out with rfl | rfl
    · exfalso
      rcases hmw with ⟨hsi, _⟩ | ⟨_, hhi⟩
      · rw [bitL0_node] at hsi
        simp only [Option.some.injEq] at hsi
        have h1 := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hsi))).2
        exact BitV.noConfusion h1
      · rw [bitL0_node] at hhi
        simp only [Option.some.injEq] at hhi
        exact hl1.2.2.1 hhi.symm
    · refine Or.inl (Or.inl ⟨bitSl1 Φ v, bitL1 Φ v, bitSl1_embedded Φ v, hws, Or.inl ⟨?_, ?_⟩⟩)
      · rw [hl1.2.2.2.1] at hu'; exact hu'
      · rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitL1]) (by simp [bitSl1])
          (by rw [hl1.2.2.2.1]; simp [bitSl1]), hl1.2.2.2.2]
  · -- BitDeadEvenWalk -> Doomed | BitDeadL1 | BitDeadEvenWalk (k-2)
    rcases hev with ⟨hk2, hkL, hkeven, hu, h1l1, hring, hl01, hl0r1, hsl1, hsafe⟩
    have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, _, _, hoth⟩
    rcases bitRing_mem_outs (by omega) (by omega) hw_out with rfl | ⟨_, s, hs, hpc⟩ | ⟨hodd, _⟩
    · have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) := by
        intro m
        refine hoth _ (by simp [bitRing]) (by simp [bitRing]) ?_
        by_cases hk2' : k = 2
        · subst hk2'; rw [h1l1]; simp [bitL1]
        · have hp : μ.val (bitRing Φ v (k - 1)) = bitRing Φ v (k - 2) := by
            have h1 := hring (k - 2) (by omega) (by omega) (by omega)
            have hkm : k - 2 + 1 = k - 1 := by omega
            rw [hkm] at h1; rw [← h1, μ.prop]
          rw [hp]; simp [bitRing]
      by_cases hk2' : k = 2
      · subst hk2'
        refine Or.inr (Or.inl ⟨v, ?_, ?_, ?_, ?_, ?_⟩)
        · rw [h1l1] at hu'; exact hu'
        · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
            (by rw [h1l1]; simp [bitL0, bitL1])]; exact hl01
        · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
            (by rw [h1l1]; simp [bitL0, bitL1])]; exact hl0r1
        · rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
            (by rw [h1l1]; simp [bitSl1, bitL1])]; exact hsl1.1
        · rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
            (by rw [h1l1]; simp [bitSl1, bitL1])]; exact hsl1.2
      · have hp : μ.val (bitRing Φ v (k - 1)) = bitRing Φ v (k - 2) := by
          have h1 := hring (k - 2) (by omega) (by omega) (by omega)
          have hkm : k - 2 + 1 = k - 1 := by omega
          rw [hkm] at h1; rw [← h1, μ.prop]
        have hnot_eq : ∀ a, a < k - 2 → bitRing Φ v a ≠ bitRing Φ v k ∧
            bitRing Φ v a ≠ bitRing Φ v (k - 1) ∧ bitRing Φ v a ≠ bitRing Φ v (k - 2) :=
          fun a ha => ⟨fun h => by have := bitRing_inj (by omega) (by omega) h; omega,
            fun h => by have := bitRing_inj (by omega) (by omega) h; omega,
            fun h => by have := bitRing_inj (by omega) (by omega) h; omega⟩
        refine Or.inr (Or.inr (Or.inl ⟨v, k - 2, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
        · rw [hp] at hu'; exact hu'
        · have h1ne := hnot_eq 1 (by omega)
          rw [hoth (bitRing Φ v 1) h1ne.1 h1ne.2.1 (by rw [hp]; exact h1ne.2.2)]; exact h1l1
        · intro j hj2 hjk hje
          have hjne := hnot_eq j hjk
          rw [hoth (bitRing Φ v j) hjne.1 hjne.2.1 (by rw [hp]; exact hjne.2.2)]
          exact hring j hj2 (by omega) hje
        · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
            (by rw [hp]; simp [bitL0, bitRing])]; exact hl01
        · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
            (by rw [hp]; simp [bitL0, bitRing])]; exact hl0r1
        · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing])]; exact hsl1.1,
            by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing])]; exact hsl1.2⟩
        · intro s c hpc hs
          exact rawCTrapSafe_congr_mod (hsafe s c hpc (by omega)) hmod
    · exact Or.inl (rawCTrapSafe_capture_from_bit (hsafe s w hpc (by omega)) hu' hoth)
    · omega
  · -- BitDeadOddWalk -> Doomed | BitDeadOddL0 | BitDeadOddWalk (k-2)
    rcases hod with ⟨hk1, hkL, hkodd, hu, hl0l1, hring, hsl1, hsafe⟩
    have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, _, _, hoth⟩
    by_cases hk1' : k = 1
    · subst hk1'
      rw [bitRing_node_one] at hw_out
      simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
      rcases hw_out with hopt | rfl
      · cases hpc : lowerPortCore Φ v .f10 0 .c with
        | none => simp [hpc] at hopt
        | some c =>
          simp only [hpc, List.mem_singleton] at hopt
          subst hopt
          exact Or.inl (rawCTrapSafe_capture_from_bit
            (hsafe .f10 0 w hpc (Or.inr (Or.inl rfl))) hu' hoth)
      · have hl10 : μ.val (bitL1 Φ v) = bitL0 Φ v := by rw [← hl0l1, μ.prop]
        have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
          fun m => hoth _ (by simp [bitRing]) (by simp [bitL1]) (by rw [hl10]; simp [bitL0])
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, ?_, ?_, ?_, ?_⟩))))
        · rw [hl10] at hu'; exact hu'
        · exact hsw
        · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitL1])
              (by rw [hl10]; simp [bitSl1, bitL0])]; exact hsl1.1,
            by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitL1])
              (by rw [hl10]; simp [bitSl1, bitL0])]; exact hsl1.2⟩
        · intro k' s c hpc hk'
          exact rawCTrapSafe_congr_mod (hsafe k' s c hpc (by tauto)) hmod
    · rcases bitRing_mem_outs (by omega) (by omega) hw_out with rfl | ⟨hev, _⟩ | ⟨_, s, hs, hpc⟩
      · have hp : μ.val (bitRing Φ v (k - 1)) = bitRing Φ v (k - 2) := by
          have h1 := hring (k - 2) (by omega) (by omega) (by omega)
          have hkm : k - 2 + 1 = k - 1 := by omega
          rw [hkm] at h1; rw [← h1, μ.prop]
        have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
          fun m => hoth _ (by simp [bitRing]) (by simp [bitRing]) (by rw [hp]; simp [bitRing])
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨v, k - 2, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩)))
        · rw [hp] at hu'; exact hu'
        · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
            (by rw [hp]; simp [bitL0, bitRing])]; exact hl0l1
        · intro j hj1 hjk hjo
          have hne1 : bitRing Φ v j ≠ bitRing Φ v k :=
            fun h => by have := bitRing_inj (by omega) (by omega) h; omega
          have hne2 : bitRing Φ v j ≠ bitRing Φ v (k - 1) :=
            fun h => by have := bitRing_inj (by omega) (by omega) h; omega
          have hne3 : bitRing Φ v j ≠ bitRing Φ v (k - 2) :=
            fun h => by have := bitRing_inj (by omega) (by omega) h; omega
          rw [hoth (bitRing Φ v j) hne1 hne2 (by rw [hp]; exact hne3)]
          exact hring j hj1 (by omega) hjo
        · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing])]; exact hsl1.1,
            by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing])]; exact hsl1.2⟩
        · intro k' s c hpc hk'
          refine rawCTrapSafe_congr_mod (hsafe k' s c hpc ?_) hmod
          rcases hk' with rfl | rfl | ⟨rfl, hs⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
      · omega
      · exact Or.inl (rawCTrapSafe_capture_from_bit
          (hsafe .r0 s w hpc (Or.inr (Or.inr ⟨rfl, by omega⟩))) hu' hoth)
  · -- BitDeadOddL0 -> Doomed | BitDeadOddL1
    rcases hl0 with ⟨hu, h1l1, hsl1, hsafe⟩
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, _, _, hoth⟩
    rw [bitL0_node] at hw_out
    simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
    rcases hw_out with hopt | rfl
    · cases hpc : lowerPortCore Φ v .f01 0 .c with
      | none => simp [hpc] at hopt
      | some c =>
        simp only [hpc, List.mem_singleton] at hopt
        subst hopt
        exact Or.inl (rawCTrapSafe_capture_from_bit
          (hsafe .f01 0 w hpc (Or.inl rfl)) hu' hoth)
    · have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
        fun m => hoth _ (by simp [bitL0]) (by simp [bitRing]) (by rw [h1l1]; simp [bitL1])
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, ?_, hsw, ?_, ?_⟩))))
      · rw [h1l1] at hu'; exact hu'
      · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitL0]) (by simp [bitSl1, bitRing])
            (by rw [h1l1]; simp [bitSl1, bitL1])]; exact hsl1.1,
          by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitL0]) (by simp [bitSl1, bitRing])
            (by rw [h1l1]; simp [bitSl1, bitL1])]; exact hsl1.2⟩
      · intro k' s c hpc hk'; exact rawCTrapSafe_congr_mod (hsafe k' s c hpc hk') hmod
  · -- BitDeadOddL1 -> Doomed | BitDeadOddWalk 1
    rcases hl1 with ⟨hu, hl0r1, hsl1, hsafe⟩
    have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    rw [bitL1_node] at hw_out
    simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
    rcases hw_out with rfl | rfl
    · have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
        fun m => hoth _ (by simp [bitL1]) (by simp [bitL0]) (by rw [hl0r1]; simp [bitRing])
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨v, 1, le_rfl, by omega, rfl, ?_, hws, ?_, ?_, ?_⟩)))
      · rw [hl0r1] at hu'; exact hu'
      · intro j hj1 hj2; omega
      · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitL1]) (by simp [bitSl1, bitL0])
            (by rw [hl0r1]; simp [bitSl1, bitRing])]; exact hsl1.1,
          by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitL1]) (by simp [bitSl1, bitL0])
            (by rw [hl0r1]; simp [bitSl1, bitRing])]; exact hsl1.2⟩
      · intro k' s c hpc hk'
        rcases hk' with rfl | rfl | ⟨rfl, hs⟩
        · exact rawCTrapSafe_congr_mod (hsafe .f01 s c hpc (Or.inl rfl)) hmod
        · exact rawCTrapSafe_congr_mod (hsafe .f10 s c hpc (Or.inr rfl)) hmod
        · omega
    · refine Or.inl (Or.inl ⟨bitSl1 Φ v, bitL1 Φ v, bitSl1_embedded Φ v, hws, Or.inl ⟨?_, ?_⟩⟩)
      · rw [hsl1.1] at hu'; exact hu'
      · rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitL1]) (by simp [bitSl1])
          (by rw [hsl1.1]; simp [bitSl1]), hsl1.2]


/-! ### Section 3: Live `Raw4V` + `BitV` Phase 1 and Phase 2 soundness -/

/-- Target Boolean bit value after port `kind` succeeds. -/
def portOutVal : PortKind → Bool
  | .r0  => false
  | .r1  => true
  | .f01 => true
  | .f10 => false

/-- Relational specification of port `kind` on bit value `val → val'`. -/
def PortSpec : PortKind → Bool → Bool → Prop
  | .r0,  val, val' => val = false ∧ val' = false
  | .r1,  val, val' => val = true  ∧ val' = true
  | .f01, _,   val' => val' = true
  | .f10, val, val' => val = true  ∧ val' = false

theorem portSpec_outVal {k : PortKind} {val val' : Bool} (h : PortSpec k val val') :
    val' = portOutVal k := by
  cases k <;> simp [PortSpec, portOutVal] at h ⊢ <;> tauto

/-- `Raw4V` embedding for port `(v, kind, slot)` in `lowerHT Φ` with caller ports `(cE, cO)`. -/
def Raw4Embedded (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (embR : Raw4V → LowerModV (lowerCompileProg Φ))
    (cE cO : LowerModV (lowerCompileProg Φ)) : Prop :=
  lowerPortLookup (lowerCompileProg Φ) v kind slot = some embR ∧
  ∀ r : Raw4V,
    (lowerHT Φ).node (.inr (.inl (embR r))) =
      raw4HTNode (fun x => .inr (.inl (embR x))) (.inr (.inl cE)) (.inr (.inl cO))
        (.inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).1⟩))
        (.inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).2⟩)) r

theorem raw4Embedded_sr {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO) :
    SinkEmbedded (lowerHT Φ) (fun t => .inr (.inl (embR (.sr t)))) (.inr (.inl (embR .a))) := by
  refine ⟨fun s1 s2 h => ?_, fun s => ?_⟩
  · exact Raw4V.sr.inj (lowerPortLookup_injective _ _ _ _ embR hemb.1 (Sum.inl.inj (Sum.inr.inj h)))
  · rw [hemb.2 (.sr s)]; rfl

/-- `Raw4V` is at rest: `ent ↔ a`, `c ↔ out`, `sr` at rest. -/
def Raw4Rest {Φ : QBF} (embR : Raw4V → LowerModV (lowerCompileProg Φ))
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  μ.val (.inr (.inl (embR .ent))) = .inr (.inl (embR .a)) ∧
  μ.val (.inr (.inl (embR .c))) = .inr (.inl (embR .out)) ∧
  SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ

/-- Every port on bit `v` other than `(kind, slot)` has its `.c` vertex `RawCTrapSafe`. -/
def BitPortSafe (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  ∀ (k' : PortKind) (s' : ℕ) (c : LowerCoreV Φ),
    lowerPortCore Φ v k' s' .c = some c →
    (k' ≠ kind ∨ s' ≠ slot) →
    RawCTrapSafe Φ c μ

theorem bitPortSafe_congr_mod {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {μ μ' : Matching (LowerCoreV Φ)} (h : BitPortSafe Φ v kind slot μ)
    (heq : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m))) :
    BitPortSafe Φ v kind slot μ' :=
  fun k' s' c hpc hne => rawCTrapSafe_congr_mod (h k' s' c hpc hne) heq

/-- Bit `v` + `Raw4V` state after `P1` completes (split across `a ↔ tv`, `c ↔ tu`). -/
def BitSplit (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (embR : Raw4V → LowerModV (lowerCompileProg Φ))
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  μ.val (.inr (.inl (embR .a))) = .inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).1⟩) ∧
  μ.val (.inr (.inl (embR .c))) = .inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).2⟩) ∧
  SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ ∧
  SinkAtRest (bitSl1 Φ v) μ ∧
  match kind with
  | .f01 =>
      μ.val (bitRing Φ v 1) = bitL1 Φ v ∧
      (∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
  | .f10 =>
      μ.val (bitL0 Φ v) = bitL1 Φ v ∧
      (∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
  | .r0 =>
      ∀ b : BitV (bitLen Φ v),
        b ≠ (lowerPortTargets Φ v .r0 slot).1 → b ≠ (lowerPortTargets Φ v .r0 slot).2 →
        μ.val (.inr (.inr ⟨v, b⟩)) =
          .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) false b⟩)
  | .r1 =>
      ∀ b : BitV (bitLen Φ v),
        b ≠ (lowerPortTargets Φ v .r1 slot).1 → b ≠ (lowerPortTargets Φ v .r1 slot).2 →
        μ.val (.inr (.inr ⟨v, b⟩)) =
          .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) true b⟩)

/-- Sub-states of an active Phase-1 port execution on bit `v`. -/
def PortP1Sub (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (embR : Raw4V → LowerModV (lowerCompileProg Φ)) (val : Bool)
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  (HTUniqueAt μ (.inr (.inl (embR .a))) ∧ BitRest Φ v val μ) ∨
  (∃ k, ((kind = .f01 ∧ (val = false ∨ k = 1)) ∨ (kind = .f10 ∧ val = true ∧ k = 1)) ∧
    1 ≤ k ∧ k ≤ bitLen Φ v - 1 ∧ k % 2 = 1 ∧
    HTUniqueAt μ (bitRing Φ v k) ∧
    μ.val (.inr (.inl (embR .a))) = bitRing Φ v 0 ∧
    μ.val (bitL0 Φ v) = bitL1 Φ v ∧
    (∀ j, 1 ≤ j → j < k → j % 2 = 1 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1)) ∧
    (∀ j, k < j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))) ∨
  ((kind = .f01 ∨ (kind = .f10 ∧ val = true)) ∧
    HTUniqueAt μ (bitL0 Φ v) ∧
    μ.val (.inr (.inl (embR .a))) = bitRing Φ v 0 ∧
    μ.val (bitRing Φ v 1) = bitL1 Φ v ∧
    (∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))) ∨
  ((kind = .f01 ∨ (kind = .f10 ∧ val = true)) ∧
    HTUniqueAt μ (bitL1 Φ v) ∧
    μ.val (.inr (.inl (embR .a))) = bitRing Φ v 0 ∧
    μ.val (bitL0 Φ v) = bitRing Φ v 1 ∧
    (∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))) ∨
  (((kind = .r0 ∧ val = false) ∨ (kind = .r1 ∧ val = true)) ∧
    HTUniqueAt μ (.inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).2⟩)) ∧
    μ.val (.inr (.inl (embR .a))) = .inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).1⟩) ∧
    ∀ b : BitV (bitLen Φ v),
      b ≠ (lowerPortTargets Φ v kind slot).1 → b ≠ (lowerPortTargets Φ v kind slot).2 →
      μ.val (.inr (.inr ⟨v, b⟩)) =
        .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) val b⟩))

/-- Full Phase-1 active invariant for port `(v, kind, slot)` on bit `v`. -/
def PortP1Active (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (embR : Raw4V → LowerModV (lowerCompileProg Φ)) (cE : LowerModV (lowerCompileProg Φ))
    (val : Bool) (μ : Matching (LowerCoreV Φ)) : Prop :=
  μ.val (.inr (.inl (embR .ent))) = .inr (.inl cE) ∧
  μ.val (.inr (.inl (embR .c))) = .inr (.inl (embR .out)) ∧
  SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ ∧
  SinkAtRest (bitSl1 Φ v) μ ∧
  BitPortSafe Φ v kind slot μ ∧
  PortP1Sub Φ v kind slot embR val μ

/-- Full Phase-2 active invariant for port `(v, kind, slot)` on bit `v`. -/
def PortP2Active (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (embR : Raw4V → LowerModV (lowerCompileProg Φ)) (cO : LowerModV (lowerCompileProg Φ))
    (μ : Matching (LowerCoreV Φ)) : Prop :=
  μ.val (.inr (.inl (embR .out))) = .inr (.inl cO) ∧
  SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ ∧
  SinkAtRest (bitSl1 Φ v) μ ∧
  BitPortSafe Φ v kind slot μ ∧
  ((HTUniqueAt μ (.inr (.inl (embR .ent))) ∧ BitSplit Φ v kind slot embR μ) ∨
   (HTUniqueAt μ (.inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).1⟩)) ∧
    μ.val (.inr (.inl (embR .ent))) = .inr (.inl (embR .a)) ∧
    μ.val (.inr (.inl (embR .c))) = .inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).2⟩) ∧
    match kind with
    | .f01 =>
        μ.val (bitRing Φ v 1) = bitL1 Φ v ∧
        (∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
    | .f10 =>
        μ.val (bitL0 Φ v) = bitL1 Φ v ∧
        (∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
    | .r0 =>
        ∀ b : BitV (bitLen Φ v),
          b ≠ (lowerPortTargets Φ v .r0 slot).1 → b ≠ (lowerPortTargets Φ v .r0 slot).2 →
          μ.val (.inr (.inr ⟨v, b⟩)) =
            .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) false b⟩)
    | .r1 =>
        ∀ b : BitV (bitLen Φ v),
          b ≠ (lowerPortTargets Φ v .r1 slot).1 → b ≠ (lowerPortTargets Φ v .r1 slot).2 →
          μ.val (.inr (.inr ⟨v, b⟩)) =
            .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) true b⟩)) ∨
   (kind = .f10 ∧ ∃ k, 2 ≤ k ∧ k ≤ bitLen Φ v - 2 ∧ k % 2 = 0 ∧
    HTUniqueAt μ (bitRing Φ v k) ∧
    μ.val (.inr (.inl (embR .ent))) = .inr (.inl (embR .a)) ∧
    μ.val (.inr (.inl (embR .c))) = bitRing Φ v 1 ∧
    μ.val (bitL0 Φ v) = bitL1 Φ v ∧
    μ.val (bitRing Φ v 0) = bitRing Φ v (bitLen Φ v - 1) ∧
    (∀ j, 2 ≤ j → j < k → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1)) ∧
    (∀ j, k < j → j ≤ bitLen Φ v - 2 → j % 2 = 1 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))) ∨
   (HTUniqueAt μ (.inr (.inl (embR .c))) ∧
    μ.val (.inr (.inl (embR .ent))) = .inr (.inl (embR .a)) ∧
    BitRest Φ v (portOutVal kind) μ))


theorem raw4Embedded_core_eq {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO) (r : Raw4V) :
    lowerPortCore Φ v kind slot r = some (.inr (.inl (embR r))) := by
  simp [lowerPortCore, hemb.1]

theorem raw4Embedded_inj {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO) :
    Function.Injective embR :=
  lowerPortLookup_injective _ _ _ _ embR hemb.1

theorem raw4Embedded_slot_info {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO) :
    (kind = .f01 ∧ slot = 0) ∨ (kind = .f10 ∧ slot = 0) ∨
    (∃ hs : slot < (lowerBitReads Φ v).length,
      kind = if ((lowerBitReads Φ v)[slot]'hs).pol then .r1 else .r0) := by
  have hmem : (v, kind, slot) ∈ progPorts (lowerCompileProg Φ) :=
    (lowerPortLookup_isSome_iff _ _ _ _).mp (by rw [hemb.1]; rfl)
  exact (mem_progPorts_compileProg_iff Φ v kind slot).mp hmem

theorem bitRest_of_true_pairs {Φ : QBF} {v : Fin Φ.qprefix.length} {μ : Matching (LowerCoreV Φ)}
    (h0 : μ.val (bitRing Φ v 0) = bitL0 Φ v)
    (h1 : μ.val (bitRing Φ v 1) = bitL1 Φ v)
    (hsl1 : SinkAtRest (bitSl1 Φ v) μ)
    (hring : ∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1)) :
    BitRest Φ v true μ := by
  have hL : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hEv : lowerBitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  intro b
  cases b with
  | l0 =>
    change μ.val (bitL0 Φ v) = _
    rw [← h0, μ.prop]; rfl
  | l1 =>
    change μ.val (bitL1 Φ v) = _
    rw [← h1, μ.prop]; rfl
  | sl1 s =>
    cases s
    · exact hsl1.1
    · change μ.val (bitSl1 Φ v .a) = _; rw [← hsl1.1, μ.prop]; rfl
    · exact hsl1.2
    · change μ.val (bitSl1 Φ v .c) = _; rw [← hsl1.2, μ.prop]; rfl
  | ring i =>
    have hi : i.val < lowerBitLen Φ v := i.isLt
    have hri : (Sum.inr (Sum.inr ⟨v, BitV.ring i⟩) : LowerCoreV Φ) = bitRing Φ v i.val := by
      unfold bitRing ringFin
      congr 1; congr 1; congr 1; congr 1; ext; exact (Nat.mod_eq_of_lt hi).symm
    rw [hri]
    by_cases hi0 : i.val = 0
    · simp only [bitPartner, hi0, ↓reduceDIte]; exact h0
    · by_cases hi1 : i.val = 1
      · simp only [bitPartner, hi1, ↓reduceDIte]; exact h1
      · by_cases hie : i.val % 2 = 0
        · simp only [bitPartner, hi0, hi1, hie, ↓reduceDIte]
          rw [hring i.val (by omega) hi hie]
          unfold bitRing ringFin
          congr 1; congr 1; congr 1; congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
        · simp only [bitPartner, hi0, hi1, hie, ↓reduceDIte]
          have hprev := hring (i.val - 1) (by omega) (by omega) (by omega)
          have hsub : i.val - 1 + 1 = i.val := by omega
          rw [hsub] at hprev
          rw [← hprev, μ.prop]
          unfold bitRing ringFin
          congr 1; congr 1; congr 1; congr 1; ext; exact Nat.mod_eq_of_lt (by omega)

theorem bitRest_of_false_pairs {Φ : QBF} {v : Fin Φ.qprefix.length} {μ : Matching (LowerCoreV Φ)}
    (h0 : μ.val (bitRing Φ v 0) = bitRing Φ v (bitLen Φ v - 1))
    (hl0 : μ.val (bitL0 Φ v) = bitL1 Φ v)
    (hsl1 : SinkAtRest (bitSl1 Φ v) μ)
    (hring : ∀ j, 1 ≤ j → j ≤ bitLen Φ v - 2 → j % 2 = 1 →
      μ.val (bitRing Φ v j) = bitRing Φ v (j + 1)) :
    BitRest Φ v false μ := by
  have hL : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hEv : lowerBitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  intro b
  cases b with
  | l0 => exact hl0
  | l1 => change μ.val (bitL1 Φ v) = _; rw [← hl0, μ.prop]; rfl
  | sl1 s =>
    cases s
    · exact hsl1.1
    · change μ.val (bitSl1 Φ v .a) = _; rw [← hsl1.1, μ.prop]; rfl
    · exact hsl1.2
    · change μ.val (bitSl1 Φ v .c) = _; rw [← hsl1.2, μ.prop]; rfl
  | ring i =>
    have hi : i.val < lowerBitLen Φ v := i.isLt
    have hri : (Sum.inr (Sum.inr ⟨v, BitV.ring i⟩) : LowerCoreV Φ) = bitRing Φ v i.val := by
      unfold bitRing ringFin
      congr 1; congr 1; congr 1; congr 1; ext; exact (Nat.mod_eq_of_lt hi).symm
    rw [hri]
    unfold bitLen at h0 hring
    by_cases hi0 : i.val = 0
    · simp only [bitPartner, bitRingPartner, hi0, ↓reduceDIte]
      rw [h0]
      unfold bitRing ringFin
      congr 1; congr 1; congr 1; congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
    · by_cases hiL : i.val = lowerBitLen Φ v - 1
      · simp only [bitPartner, bitRingPartner, hiL, ↓reduceDIte]
        rw [← h0, μ.prop]; rfl
      · by_cases hio : i.val % 2 = 1
        · simp only [bitPartner, bitRingPartner, hi0, hiL, hio, ↓reduceDIte]
          rw [hring i.val (by omega) (by omega) hio]
          unfold bitRing ringFin
          congr 1; congr 1; congr 1; congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
        · simp only [bitPartner, bitRingPartner, hi0, hiL, hio, ↓reduceDIte]
          have hprev := hring (i.val - 1) (by omega) (by omega) (by omega)
          have hsub : i.val - 1 + 1 = i.val := by omega
          rw [hsub] at hprev
          rw [← hprev, μ.prop]
          unfold bitRing ringFin
          congr 1; congr 1; congr 1; congr 1; ext; exact Nat.mod_eq_of_lt (by omega)

theorem portP1Active_not_stable {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {val : Bool} {μ : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (h : PortP1Active Φ v kind slot embR cE val μ) :
    ¬ HTStable (lowerHT Φ) μ := by
  rcases h with ⟨_, hcOut, hsr, hsl1, _, hsub⟩
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  rcases hsub with ⟨hu, _⟩ | ⟨k, _, hk1, hkL, hkodd, hu, _, hl0l1, hlt, _⟩ |
      ⟨_, hu, _, h1l1, _⟩ | ⟨_, hu, _, _, _⟩ | ⟨hk, hu, _, _⟩
  · -- AtA: sr.d wants raw.a
    refine ht_not_stable_of_matchedWants (w := .inr (.inl (embR (.sr .d)))) hu (Or.inl ?_)
    rw [hemb.2 (.sr .d), hsr.1]
    simp [raw4HTNode, sinkHTNode, HTNode.outs, optToList]
  · -- OddWalk k: k=1 -> l1 wants ring 1; k≥3 -> ring (k-1) wants ring k
    by_cases hk1' : k = 1
    · subst hk1'
      refine ht_not_stable_of_matchedWants (w := bitL1 Φ v) hu (Or.inl ⟨rfl, ?_⟩)
      have hl10 : μ.val (bitL1 Φ v) = bitL0 Φ v := by rw [← hl0l1, μ.prop]
      rw [hl10, bitL1_node]; simp [HTNode.outs, optToList]
    · refine ht_not_stable_of_matchedWants (w := bitRing Φ v (k - 1)) hu (Or.inl ?_)
      have hsi : ((lowerHT Φ).node (bitRing Φ v (k - 1))).si = some (bitRing Φ v k) := by
        have := bitRing_si_succ (Φ := Φ) (v := v) (i := k - 1) (by omega) (by omega)
        have hkm : k - 1 + 1 = k := by omega
        rwa [hkm] at this
      refine ⟨hsi, ?_⟩
      have hprev : μ.val (bitRing Φ v (k - 1)) = bitRing Φ v (k - 2) := by
        have h1 := hlt (k - 2) (by omega) (by omega) (by omega)
        have hkm : k - 2 + 1 = k - 1 := by omega
        rw [hkm] at h1; rw [← h1, μ.prop]
      rw [hprev]
      have hkm2 : k - 1 - 1 = k - 2 := by omega
      rw [← hkm2]; exact bitRing_pred_mem_outs (by omega) (by omega)
  · -- FlipL0: ring 1 wants l0
    refine ht_not_stable_of_matchedWants (w := bitRing Φ v 1) hu (Or.inr ?_)
    rw [bitRing_node_one, h1l1]; simp
  · -- FlipL1: sl1.d wants l1
    refine ht_not_stable_of_matchedWants (w := bitSl1 Φ v .d) hu (Or.inl ⟨rfl, ?_⟩)
    rw [hsl1.1]; simp [lowerHT, htGraphOfOriented, lowerHTNode, bitHTNode, sinkHTNode,
      HTNode.outs, optToList, bitSl1]
  · -- ReadAtU: raw.c wants tu
    refine ht_not_stable_of_matchedWants (w := .inr (.inl (embR .c))) hu (Or.inl ?_)
    rw [hemb.2 .c, hcOut]; simp [raw4HTNode, HTNode.outs, optToList]

theorem portP2Active_not_stable {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {μ : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (h : PortP2Active Φ v kind slot embR cO μ) :
    ¬ HTStable (lowerHT Φ) μ := by
  rcases h with ⟨hOutO, _, _, _, hsub⟩
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  rcases hsub with ⟨hu, hsp⟩ | ⟨hu, _, hcTu, hrest⟩ |
      ⟨rfl, k, hk2, hkL, _, hu, _, hc1, _, _, hlt, _⟩ | ⟨hu, _, _⟩
  · -- P2Ent: raw.a wants raw.ent
    refine ht_not_stable_of_matchedWants (w := .inr (.inl (embR .a))) hu (Or.inl ?_)
    rw [hemb.2 .a, hsp.1]; simp [raw4HTNode, HTNode.outs, optToList]
  · -- P2Tv: tu wants tv (for f01: l0 wants 0; for f10: ring (L-1) wants 0; for r0/r1: ring (c-1) wants c)
    have hinfo := raw4Embedded_slot_info hemb
    cases kind with
    | f01 =>
      refine ht_not_stable_of_matchedWants (w := bitL0 Φ v) hu (Or.inl ?_)
      have htu : μ.val (bitL0 Φ v) = .inr (.inl (embR .c)) := by
        have h1 : μ.val (.inr (.inl (embR .c))) = bitL0 Φ v := hcTu
        rw [← h1, μ.prop]
      rw [bitL0_node, htu]; refine ⟨rfl, ?_⟩
      rcases hinfo with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
      · rw [raw4Embedded_core_eq hemb .c]; simp [HTNode.outs, optToList]
      · cases h1
      · split_ifs at h1
    | f10 =>
      refine ht_not_stable_of_matchedWants (w := bitRing Φ v (bitLen Φ v - 1)) hu (Or.inl ?_)
      have hsi : ((lowerHT Φ).node (bitRing Φ v (bitLen Φ v - 1))).si = some (bitRing Φ v 0) := by
        have := bitRing_si_succ (Φ := Φ) (v := v) (i := bitLen Φ v - 1) (by omega) (by omega)
        have hkm : bitLen Φ v - 1 + 1 = bitLen Φ v := by omega
        rw [hkm] at this
        have hwrap : bitRing Φ v (bitLen Φ v) = bitRing Φ v 0 := by
          unfold bitRing ringFin
          congr 1; congr 1; congr 1; congr 1; ext; simp
        rwa [hwrap] at this
      refine ⟨hsi, ?_⟩
      have hEv : bitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
      have hp : μ.val (bitRing Φ v (bitLen Φ v - 1)) = bitRing Φ v (bitLen Φ v - 2) := by
        have h1 := hrest.2 (bitLen Φ v - 2) (by omega) (by omega) (by omega)
        have hkm : bitLen Φ v - 2 + 1 = bitLen Φ v - 1 := by omega
        rw [hkm] at h1; rw [← h1, μ.prop]
      rw [hp]
      have hkm2 : bitLen Φ v - 1 - 1 = bitLen Φ v - 2 := by omega
      rw [← hkm2]; exact bitRing_pred_mem_outs (by omega) (by omega)
    | r0 =>
      rcases hinfo with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hs, _⟩
      · cases h1
      · cases h1
      · have h4L : 4 * slot + 5 < bitLen Φ v := by unfold bitLen lowerBitLen lowerNumReads; omega
        refine ht_not_stable_of_matchedWants (w := bitRing Φ v (4 * slot + 3)) hu (Or.inl ?_)
        have hsi : ((lowerHT Φ).node (bitRing Φ v (4 * slot + 3))).si = some (bitRing Φ v (4 * slot + 4)) :=
          bitRing_si_succ (by omega) (by omega)
        refine ⟨hsi, ?_⟩
        have htu : μ.val (bitRing Φ v (4 * slot + 3)) = .inr (.inl (embR .c)) := by
          have h1 : μ.val (.inr (.inl (embR .c))) = bitRing Φ v (4 * slot + 3) := hcTu
          rw [← h1, μ.prop]
        rw [htu]
        exact (HTNode.mem_outs_iff _ _).mpr (bitHTNode_target2_isOut Φ v .r0 slot embR hemb.1)
    | r1 =>
      rcases hinfo with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hs, _⟩
      · cases h1
      · cases h1
      · have h4L : 4 * slot + 5 < bitLen Φ v := by unfold bitLen lowerBitLen lowerNumReads; omega
        refine ht_not_stable_of_matchedWants (w := bitRing Φ v (4 * slot + 4)) hu (Or.inl ?_)
        have hsi : ((lowerHT Φ).node (bitRing Φ v (4 * slot + 4))).si = some (bitRing Φ v (4 * slot + 5)) :=
          bitRing_si_succ (by omega) (by omega)
        refine ⟨hsi, ?_⟩
        have htu : μ.val (bitRing Φ v (4 * slot + 4)) = .inr (.inl (embR .c)) := by
          have h1 : μ.val (.inr (.inl (embR .c))) = bitRing Φ v (4 * slot + 4) := hcTu
          rw [← h1, μ.prop]
        rw [htu]
        exact (HTNode.mem_outs_iff _ _).mpr (bitHTNode_target2_isOut Φ v .r1 slot embR hemb.1)
  · -- P2F10EvenWalk k: ring (k-1) wants ring k
    have hinfo := raw4Embedded_slot_info hemb
    refine ht_not_stable_of_matchedWants (w := bitRing Φ v (k - 1)) hu (Or.inl ?_)
    have hsi : ((lowerHT Φ).node (bitRing Φ v (k - 1))).si = some (bitRing Φ v k) := by
      have := bitRing_si_succ (Φ := Φ) (v := v) (i := k - 1) (by omega) (by omega)
      have hkm : k - 1 + 1 = k := by omega
      rwa [hkm] at this
    refine ⟨hsi, ?_⟩
    by_cases hk2' : k = 2
    · subst hk2'
      have h1c : μ.val (bitRing Φ v 1) = .inr (.inl (embR .c)) := by rw [← hc1, μ.prop]
      rw [h1c, bitRing_node_one]
      rcases hinfo with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, h1⟩
      · cases h1
      · rw [raw4Embedded_core_eq hemb .c]; simp [HTNode.outs, optToList]
      · split_ifs at h1
    · have hp : μ.val (bitRing Φ v (k - 1)) = bitRing Φ v (k - 2) := by
        have h1 := hlt (k - 2) (by omega) (by omega) (by omega)
        have hkm : k - 2 + 1 = k - 1 := by omega
        rw [hkm] at h1; rw [← h1, μ.prop]
      rw [hp]
      have hkm2 : k - 1 - 1 = k - 2 := by omega
      rw [← hkm2]; exact bitRing_pred_mem_outs (by omega) (by omega)
  · -- P2AtC: raw.out wants raw.c
    refine ht_not_stable_of_matchedWants (w := .inr (.inl (embR .out))) hu (Or.inl ?_)
    rw [hemb.2 .out, hOutO]; simp [raw4HTNode, HTNode.outs, optToList]


theorem bitPortSafe_congr_outside_raw {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (hsafe : BitPortSafe Φ v kind slot μ)
    (hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
      (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) :
    BitPortSafe Φ v kind slot μ' := by
  intro k' s' c hpc hne
  rcases hsafe k' s' c hpc hne with
    ⟨embC, caller, mEnt, mOut, ret, cMod, rfl, hembC, houts, hcm, hneC, hcne, hdisj, hco0⟩
  have hnotR : ∀ r : Raw4V, cMod ≠ embR r := by
    intro r heq
    unfold lowerPortCore at hpc
    rw [Option.map_eq_some_iff] at hpc
    rcases hpc with ⟨f', hf', hfeq⟩
    have h1 : f' .c = embR r := (Sum.inl.inj (Sum.inr.inj hfeq)).trans heq
    have hd := lowerPortLookup_disjoint _ _ _ _ _ _ _ _ _ hf' hemb.1 .c r h1
    rcases hne with hk | hs
    · exact hk hd.2.1
    · exact hs hd.2.2.1
  have hmodC : ∀ u : CallV, μ'.val (.inr (.inl (embC u))) = μ.val (.inr (.inl (embC u))) :=
    fun u => hframe _ (fun r h => hdisj v kind slot embR r u hemb.1 (Sum.inl.inj (Sum.inr.inj h)))
      (by intro b; simp)
  refine ⟨embC, caller, mEnt, mOut, ret, cMod, rfl, hembC, houts, ?_, hneC, hcne, hdisj,
    ?_, ?_, ?_, ?_⟩
  · rw [hframe _ (fun r h => hnotR r (Sum.inl.inj (Sum.inr.inj h))) (by intro b; simp)]; exact hcm
  · rw [hmodC]; exact hco0.1
  · rw [hmodC]; exact hco0.2.1
  · rw [hmodC]; exact hco0.2.2.1
  · rw [hmodC]; exact hco0.2.2.2

theorem bitRest_ring_val {Φ : QBF} {v : Fin Φ.qprefix.length} {val : Bool}
    {μ : Matching (LowerCoreV Φ)} (h : BitRest Φ v val μ) {i : ℕ} (hi : i < bitLen Φ v) :
    μ.val (bitRing Φ v i) =
      .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) val
        (.ring ⟨i, hi⟩)⟩) := by
  have h1 := h (.ring ⟨i, hi⟩)
  have hrf : ringFin (bitLen_pos Φ v) i = ⟨i, hi⟩ := by
    apply Fin.ext; exact Nat.mod_eq_of_lt hi
  unfold bitRing; rw [hrf]; exact h1

/-- Helper: `PortP1Active` step from `AtA` (`HTUniqueAt μ (embR .a) ∧ BitRest Φ v val μ`). -/
private theorem portP1_step_atA {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {val : Bool} {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (hEnt : μ.val (.inr (.inl (embR .ent))) = .inr (.inl cE))
    (hcOut : μ.val (.inr (.inl (embR .c))) = .inr (.inl (embR .out)))
    (hsr : SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ)
    (hsl1 : SinkAtRest (bitSl1 Φ v) μ)
    (hsafe : BitPortSafe Φ v kind slot μ)
    (hu : HTUniqueAt μ (.inr (.inl (embR .a))))
    (hbr : BitRest Φ v val μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (PortP1Active Φ v kind slot embR cE val μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) := by
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  have hEv : bitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  have hinjR := raw4Embedded_inj hemb
  rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, hmw, hu', hsw, hws, _, hoth⟩
  rw [hemb.2 .a] at hw_out
  simp only [raw4HTNode, HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
  rcases hw_out with rfl | rfl
  · -- raw.a -> sr.d : SinkTrapped
    refine Or.inl (Or.inl (Or.inl ⟨fun t => .inr (.inl (embR (.sr t))), .inr (.inl (embR .a)),
      raw4Embedded_sr hemb, hws, Or.inl ⟨?_, ?_⟩⟩))
    · rw [hsr.1] at hu'; exact hu'
    · rw [hoth (.inr (.inl (embR (.sr .b))))
        (fun h => Raw4V.noConfusion (hinjR (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => SinkV.noConfusion (Raw4V.sr.inj (hinjR (Sum.inl.inj (Sum.inr.inj h)))))
        (by rw [hsr.1]; exact fun h => SinkV.noConfusion (Raw4V.sr.inj (hinjR (Sum.inl.inj (Sum.inr.inj h))))),
        hsr.2]
  · -- raw.a -> tv
    have hbr_tv := hbr (lowerPortTargets Φ v kind slot).1
    have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x :=
      fun x hnr hnb => hoth x (hnr .a) (hnb _) (by rw [hbr_tv]; exact hnb _)
    have hraw_keep : ∀ r : Raw4V, r ≠ .a → μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) :=
      fun r hr => hoth _ (fun h => hr (hinjR (Sum.inl.inj (Sum.inr.inj h)))) (by simp) (by rw [hbr_tv]; simp)
    have hEnt' : μ'.val (.inr (.inl (embR .ent))) = .inr (.inl cE) := by rw [hraw_keep .ent (by decide), hEnt]
    have hcOut' : μ'.val (.inr (.inl (embR .c))) = .inr (.inl (embR .out)) := by rw [hraw_keep .c (by decide), hcOut]
    have hsr' : SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ' :=
      ⟨by rw [hraw_keep (.sr .d) (by decide), hsr.1], by rw [hraw_keep (.sr .b) (by decide), hsr.2]⟩
    have hsafe' := bitPortSafe_congr_outside_raw hemb hsafe hframe
    have hbit_keep : ∀ b : BitV (bitLen Φ v), b ≠ (lowerPortTargets Φ v kind slot).1 →
        b ≠ bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) val (lowerPortTargets Φ v kind slot).1 →
        μ'.val (.inr (.inr ⟨v, b⟩)) = μ.val (.inr (.inr ⟨v, b⟩)) := by
      intro b h1 h2
      refine hoth _ (by simp) (fun h => h1 (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2)) ?_
      rw [hbr_tv]; exact fun h => h2 (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2)
    have hmk : ∀ {i : ℕ} (hi : i < lowerBitLen Φ v),
        (Sum.inr (Sum.inr ⟨v, BitV.ring ⟨i, hi⟩⟩) : LowerCoreV Φ) = bitRing Φ v i := by
      intro i hi; unfold bitRing ringFin
      congr 1; congr 1; congr 1; congr 1; ext; exact (Nat.mod_eq_of_lt hi).symm
    have hsl1' : SinkAtRest (bitSl1 Φ v) μ' := by
      have hne1 : ∀ t : SinkV, BitV.sl1 t ≠ (lowerPortTargets Φ v kind slot).1 := by
        cases kind <;> intro t <;> simp [lowerPortTargets]
      have hne2 : ∀ t : SinkV, BitV.sl1 t ≠
          bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) val (lowerPortTargets Φ v kind slot).1 := by
        cases kind <;> cases val <;> intro t <;> simp [lowerPortTargets, bitPartner, bitRingPartner] <;>
          split_ifs <;> simp
      exact ⟨by change μ'.val (.inr (.inr ⟨v, .sl1 .d⟩)) = _; rw [hbit_keep (.sl1 .d) (hne1 .d) (hne2 .d)]; exact hsl1.1,
        by change μ'.val (.inr (.inr ⟨v, .sl1 .b⟩)) = _; rw [hbit_keep (.sl1 .b) (hne1 .b) (hne2 .b)]; exact hsl1.2⟩
    have hL' : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
    cases kind with
    | f01 =>
      cases val
      · -- f01 on false -> OddWalk (L - 1)
        have h0p : μ.val (bitRing Φ v 0) = bitRing Φ v (bitLen Φ v - 1) := by
          rw [bitRest_ring_val hbr (by omega)]; exact hmk (by omega)
        refine Or.inr ⟨⟨hEnt', hcOut', hsr', hsl1', hsafe',
          Or.inr (Or.inl ⟨bitLen Φ v - 1, Or.inl ⟨rfl, Or.inl rfl⟩,
            by omega, le_rfl, by omega, ?_, hsw, ?_, ?_, ?_⟩)⟩, hframe⟩
        · change HTUniqueAt μ' (μ.val (bitRing Φ v 0)) at hu'; rw [h0p] at hu'; exact hu'
        · rw [hoth (bitL0 Φ v) (by simp [bitL0]) (by simp [bitL0, lowerPortTargets])
            (by change _ ≠ μ.val (bitRing Φ v 0); rw [h0p]; simp [bitL0, bitRing])]
          exact hbr .l0
        · intro j hj1 hjk hjo
          rw [hoth (bitRing Φ v j) (by simp [bitRing])
            (by change bitRing Φ v j ≠ bitRing Φ v 0
                exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by change bitRing Φ v j ≠ μ.val (bitRing Φ v 0); rw [h0p]
                exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
          rw [bitRest_ring_val hbr (by omega)]
          unfold bitPartner bitRingPartner; dsimp only
          have hne0 : j ≠ 0 := by omega
          have hneL : j ≠ lowerBitLen Φ v - 1 := by unfold bitLen at hjk; omega
          simp only [hne0, hneL, hjo, ↓reduceDIte]
          exact hmk (by unfold bitLen at hjk; omega)
        · intro j hj1 hj2; omega
      · -- f01 on true -> FlipL0
        have h0p : μ.val (bitRing Φ v 0) = bitL0 Φ v := by
          rw [bitRest_ring_val hbr (by omega)]; rfl
        refine Or.inr ⟨⟨hEnt', hcOut', hsr', hsl1', hsafe',
          Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, ?_, hsw, ?_, ?_⟩))⟩, hframe⟩
        · change HTUniqueAt μ' (μ.val (bitRing Φ v 0)) at hu'; rw [h0p] at hu'; exact hu'
        · rw [hoth (bitRing Φ v 1) (by simp [bitRing])
            (by change bitRing Φ v 1 ≠ bitRing Φ v 0
                exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by change bitRing Φ v 1 ≠ μ.val (bitRing Φ v 0); rw [h0p]; simp [bitRing, bitL0])]
          rw [bitRest_ring_val hbr (by omega)]; rfl
        · intro j hj2 hjL hje
          rw [hoth (bitRing Φ v j) (by simp [bitRing])
            (by change bitRing Φ v j ≠ bitRing Φ v 0
                exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by change bitRing Φ v j ≠ μ.val (bitRing Φ v 0); rw [h0p]; simp [bitRing, bitL0])]
          rw [bitRest_ring_val hbr (by omega)]
          unfold bitPartner; dsimp only
          have hne0 : j ≠ 0 := by omega
          have hne1 : j ≠ 1 := by omega
          simp only [hne0, hne1, hje, ↓reduceDIte]
          exact hmk (by unfold bitLen at hjL hEv; omega)
    | f10 =>
      cases val
      · -- f10 on false: ring 0 is at lo = L-1 ≠ hi = l0, contradicts hmw.
        exfalso
        have h0p : μ.val (bitRing Φ v 0) = bitRing Φ v (bitLen Φ v - 1) := by
          rw [bitRest_ring_val hbr (by omega)]; exact hmk (by omega)
        change HTMatchedWants (lowerHT Φ) (bitRing Φ v 0) (μ.val (bitRing Φ v 0)) (.inr (.inl (embR .a))) at hmw
        unfold HTMatchedWants at hmw
        rw [h0p, bitRing_node_zero] at hmw
        rcases hmw with ⟨hsi, _⟩ | ⟨_, hhi⟩
        · unfold lowerPortCore at hsi
          rw [Option.map_eq_some_iff] at hsi
          rcases hsi with ⟨f', hf', hfeq⟩
          have hd := lowerPortLookup_disjoint _ _ _ _ _ _ _ _ _ hf' hemb.1 .a .a (Sum.inl.inj (Sum.inr.inj hfeq))
          exact PortKind.noConfusion hd.2.1
        · simp only [Option.some.injEq] at hhi
          have h1 := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hhi))).2
          exact BitV.noConfusion h1
      · -- f10 on true -> FlipL0
        have h0p : μ.val (bitRing Φ v 0) = bitL0 Φ v := by
          rw [bitRest_ring_val hbr (by omega)]; rfl
        refine Or.inr ⟨⟨hEnt', hcOut', hsr', hsl1', hsafe',
          Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, ?_, hsw, ?_, ?_⟩))⟩, hframe⟩
        · change HTUniqueAt μ' (μ.val (bitRing Φ v 0)) at hu'; rw [h0p] at hu'; exact hu'
        · rw [hoth (bitRing Φ v 1) (by simp [bitRing])
            (by change bitRing Φ v 1 ≠ bitRing Φ v 0
                exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by change bitRing Φ v 1 ≠ μ.val (bitRing Φ v 0); rw [h0p]; simp [bitRing, bitL0])]
          rw [bitRest_ring_val hbr (by omega)]; rfl
        · intro j hj2 hjL hje
          rw [hoth (bitRing Φ v j) (by simp [bitRing])
            (by change bitRing Φ v j ≠ bitRing Φ v 0
                exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by change bitRing Φ v j ≠ μ.val (bitRing Φ v 0); rw [h0p]; simp [bitRing, bitL0])]
          rw [bitRest_ring_val hbr (by omega)]
          unfold bitPartner; dsimp only
          have hne0 : j ≠ 0 := by omega
          have hne1 : j ≠ 1 := by omega
          simp only [hne0, hne1, hje, ↓reduceDIte]
          exact hmk (by unfold bitLen at hjL hEv; omega)
    | r0 =>
      have hinfo := raw4Embedded_slot_info hemb
      rcases hinfo with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hs, _⟩
      · cases h1
      · cases h1
      · have h4L : 4 * slot + 5 < lowerBitLen Φ v := by unfold lowerBitLen lowerNumReads; omega
        cases val
        · -- r0 on false -> ReadAtU
          have hcp : μ.val (bitRing Φ v (4 * slot + 4)) = bitRing Φ v (4 * slot + 3) := by
            rw [bitRest_ring_val hbr (by unfold bitLen; omega)]
            unfold bitPartner bitRingPartner; dsimp only
            have hne0 : 4 * slot + 4 ≠ 0 := by omega
            have hneL : 4 * slot + 4 ≠ lowerBitLen Φ v - 1 := by omega
            have hneO : (4 * slot + 4) % 2 ≠ 1 := by omega
            simp only [hne0, hneL, hneO, ↓reduceDIte]
            exact hmk (by omega)
          have hbp : bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) false
              (lowerPortTargets Φ v .r0 slot).1 = (lowerPortTargets Φ v .r0 slot).2 := by
            have h1 : (Sum.inr (Sum.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) false
                (lowerPortTargets Φ v .r0 slot).1⟩) : LowerCoreV Φ) =
                .inr (.inr ⟨v, (lowerPortTargets Φ v .r0 slot).2⟩) := by
              rw [← hbr_tv]; exact hcp
            exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h1))).2
          refine Or.inr ⟨⟨hEnt', hcOut', hsr', hsl1', hsafe',
            Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ?_, hsw, ?_⟩)))⟩, hframe⟩
          · change HTUniqueAt μ' (μ.val (bitRing Φ v (4 * slot + 4))) at hu'
            rw [hcp] at hu'; exact hu'
          · intro b hb1 hb2
            rw [hbit_keep b hb1 (by rw [hbp]; exact hb2)]; exact hbr b
        · -- r0 on true: ring (4s+4) is at si = 4s+5 ≠ hi = 4s+3, contradicts hmw.
          exfalso
          have hcp : μ.val (bitRing Φ v (4 * slot + 4)) = bitRing Φ v (4 * slot + 5) := by
            rw [bitRest_ring_val hbr (by unfold bitLen; omega)]
            unfold bitPartner; dsimp only
            have hne0 : 4 * slot + 4 ≠ 0 := by omega
            have hne1 : 4 * slot + 4 ≠ 1 := by omega
            have hev : (4 * slot + 4) % 2 = 0 := by omega
            simp only [hne0, hne1, hev, ↓reduceDIte]
            exact hmk (by omega)
          change HTMatchedWants (lowerHT Φ) (bitRing Φ v (4 * slot + 4))
            (μ.val (bitRing Φ v (4 * slot + 4))) (.inr (.inl (embR .a))) at hmw
          rw [hcp] at hmw
          rcases hmw with ⟨hsi, _⟩ | ⟨_, hhi⟩
          · rw [bitRing_si_succ (by omega) (by unfold bitLen; omega)] at hsi; simp [bitRing] at hsi
          · have hhi_mem : bitRing Φ v (4 * slot + 5) ∈ ((lowerHT Φ).node (bitRing Φ v (4 * slot + 4))).outs := by
              simp [HTNode.outs, optToList, hhi]
            rcases bitRing_mem_outs (by omega) (by unfold bitLen; omega) hhi_mem with heq | ⟨_, _, _, hpc⟩ | ⟨hodd, _⟩
            · have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) heq; omega
            · unfold lowerPortCore at hpc
              rw [Option.map_eq_some_iff] at hpc
              rcases hpc with ⟨_, _, h2⟩; simp [bitRing] at h2
            · omega
    | r1 =>
      have hinfo := raw4Embedded_slot_info hemb
      rcases hinfo with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hs, _⟩
      · cases h1
      · cases h1
      · have h4L : 4 * slot + 5 < lowerBitLen Φ v := by unfold lowerBitLen lowerNumReads; omega
        have h6L : 4 * slot + 6 < lowerBitLen Φ v := by unfold lowerBitLen lowerNumReads; omega
        cases val
        · -- r1 on false: ring (4s+5) is at si = 4s+6 ≠ hi = 4s+4, contradicts hmw.
          exfalso
          have hcp : μ.val (bitRing Φ v (4 * slot + 5)) = bitRing Φ v (4 * slot + 6) := by
            rw [bitRest_ring_val hbr (by unfold bitLen; omega)]
            unfold bitPartner bitRingPartner; dsimp only
            have hne0 : 4 * slot + 5 ≠ 0 := by omega
            have hneL : 4 * slot + 5 ≠ lowerBitLen Φ v - 1 := by omega
            have hodd : (4 * slot + 5) % 2 = 1 := by omega
            simp only [hne0, hneL, hodd, ↓reduceDIte]
            exact hmk h6L
          change HTMatchedWants (lowerHT Φ) (bitRing Φ v (4 * slot + 5))
            (μ.val (bitRing Φ v (4 * slot + 5))) (.inr (.inl (embR .a))) at hmw
          rw [hcp] at hmw
          rcases hmw with ⟨hsi, _⟩ | ⟨_, hhi⟩
          · rw [bitRing_si_succ (by omega) (by unfold bitLen; omega)] at hsi; simp [bitRing] at hsi
          · have hhi_mem : bitRing Φ v (4 * slot + 6) ∈ ((lowerHT Φ).node (bitRing Φ v (4 * slot + 5))).outs := by
              simp [HTNode.outs, optToList, hhi]
            rcases bitRing_mem_outs (by omega) (by unfold bitLen; omega) hhi_mem with heq | ⟨hev, _⟩ | ⟨_, _, _, hpc⟩
            · have := bitRing_inj h6L (by unfold bitLen; omega) heq; omega
            · omega
            · unfold lowerPortCore at hpc
              rw [Option.map_eq_some_iff] at hpc
              rcases hpc with ⟨_, _, h2⟩; simp [bitRing] at h2
        · -- r1 on true -> ReadAtU
          have hcp : μ.val (bitRing Φ v (4 * slot + 5)) = bitRing Φ v (4 * slot + 4) := by
            rw [bitRest_ring_val hbr (by unfold bitLen; omega)]
            unfold bitPartner; dsimp only
            have hne0 : 4 * slot + 5 ≠ 0 := by omega
            have hne1 : 4 * slot + 5 ≠ 1 := by omega
            have hneE : (4 * slot + 5) % 2 ≠ 0 := by omega
            simp only [hne0, hne1, hneE, ↓reduceDIte]
            exact hmk (by omega)
          have hbp : bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) true
              (lowerPortTargets Φ v .r1 slot).1 = (lowerPortTargets Φ v .r1 slot).2 := by
            have h1 : (Sum.inr (Sum.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) true
                (lowerPortTargets Φ v .r1 slot).1⟩) : LowerCoreV Φ) =
                .inr (.inr ⟨v, (lowerPortTargets Φ v .r1 slot).2⟩) := by
              rw [← hbr_tv]; exact hcp
            exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h1))).2
          refine Or.inr ⟨⟨hEnt', hcOut', hsr', hsl1', hsafe',
            Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, ?_, hsw, ?_⟩)))⟩, hframe⟩
          · change HTUniqueAt μ' (μ.val (bitRing Φ v (4 * slot + 5))) at hu'
            rw [hcp] at hu'; exact hu'
          · intro b hb1 hb2
            rw [hbit_keep b hb1 (by rw [hbp]; exact hb2)]; exact hbr b

/-- Helper: `PortP1Active` step from `OddWalk k`. -/
private theorem portP1_step_oddWalk {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {val : Bool} {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (hEnt : μ.val (.inr (.inl (embR .ent))) = .inr (.inl cE))
    (hcOut : μ.val (.inr (.inl (embR .c))) = .inr (.inl (embR .out)))
    (hsr : SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ)
    (hsl1 : SinkAtRest (bitSl1 Φ v) μ)
    (hsafe : BitPortSafe Φ v kind slot μ)
    {k : ℕ}
    (hkcond : (kind = .f01 ∧ (val = false ∨ k = 1)) ∨ (kind = .f10 ∧ val = true ∧ k = 1))
    (hk1 : 1 ≤ k) (hkL : k ≤ bitLen Φ v - 1) (hkodd : k % 2 = 1)
    (hu : HTUniqueAt μ (bitRing Φ v k))
    (ha0 : μ.val (.inr (.inl (embR .a))) = bitRing Φ v 0)
    (hl0l1 : μ.val (bitL0 Φ v) = bitL1 Φ v)
    (hlt : ∀ j, 1 ≤ j → j < k → j % 2 = 1 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
    (hgt : ∀ j, k < j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (PortP1Active Φ v kind slot embR cE val μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) ∨
    (PortSpec kind val (portOutVal kind) ∧
      μ'.val (.inr (.inl (embR .ent))) = .inr (.inl cE) ∧
      HTUniqueAt μ' (.inr (.inl (embR .out))) ∧
      BitSplit Φ v kind slot embR μ' ∧
      BitPortSafe Φ v kind slot μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) := by
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  have hEv : bitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, hws, _, hoth⟩
  by_cases hk1' : k = 1
  · subst hk1'
    rw [bitRing_node_one] at hw_out
    simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
    rcases hw_out with hopt | rfl
    · cases hpc : lowerPortCore Φ v .f10 0 .c with
      | none => simp [hpc] at hopt
      | some c =>
        simp only [hpc, List.mem_singleton] at hopt
        subst hopt
        by_cases hkf : kind = .f10
        · subst hkf
          have hsl0 : slot = 0 := by
            rcases raw4Embedded_slot_info hemb with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨hs, h3⟩
            · cases h1
            · exact h2
            · split_ifs at h3
          subst hsl0
          have hw_eq : w = .inr (.inl (embR .c)) :=
            Option.some.inj (hpc.symm.trans (raw4Embedded_core_eq hemb .c))
          subst hw_eq
          have hvalT : val = true := by rcases hkcond with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> [cases h1; exact h2]
          have hmod_ne : ∀ r : Raw4V, r ≠ .c → r ≠ .out →
              μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := by
            intro r hrc hro
            refine hoth _ (by simp [bitRing])
              (fun h => hrc (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))) ?_
            rw [hcOut]
            exact fun h => hro (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))
          have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
              (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
            intro x hxr hxb
            refine hoth x (hxb _) (hxr .c) ?_
            rw [hcOut]; exact hxr .out
          have hsafe' : BitPortSafe Φ v .f10 0 μ' :=
            bitPortSafe_congr_outside_raw hemb hsafe hframe
          refine Or.inr (Or.inr ⟨⟨hvalT, rfl⟩, ?_, ?_, ?_, hsafe', hframe⟩)
          · rw [hmod_ne .ent (by decide) (by decide), hEnt]
          · rw [hcOut] at hu'; exact hu'
          · refine ⟨?_, hws, ?_, ?_, ?_, ?_⟩
            · rw [hmod_ne .a (by decide) (by decide), ha0]; rfl
            · exact ⟨by rw [hmod_ne (.sr .d) (by decide) (by decide), hsr.1],
                by rw [hmod_ne (.sr .b) (by decide) (by decide), hsr.2]⟩
            · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1])
                    (by rw [hcOut]; simp [bitSl1]), hsl1.1],
                by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1])
                    (by rw [hcOut]; simp [bitSl1]), hsl1.2]⟩
            · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0])
                (by rw [hcOut]; simp [bitL0]), hl0l1]
            · intro j hj2 hjL hje
              rw [hoth (bitRing Φ v j)
                (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
                (by simp [bitRing]) (by rw [hcOut]; simp [bitRing])]
              exact hgt j (by omega) hjL hje
        · exact Or.inl (Or.inl (rawCTrapSafe_capture_from_bit
            (hsafe .f10 0 w hpc (Or.inl (Ne.symm hkf))) hu' hoth))
    · -- w = bitL1 Φ v -> FlipL0
      have hl10 : μ.val (bitL1 Φ v) = bitL0 Φ v := by rw [← hl0l1, μ.prop]
      have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
          (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
        intro x _ hxb
        refine hoth x (hxb _) (hxb _) ?_
        rw [hl10]; exact hxb _
      have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
        fun m => hoth _ (by simp [bitRing]) (by simp [bitL1]) (by rw [hl10]; simp [bitL0])
      refine Or.inr (Or.inl ⟨⟨by rw [hmod, hEnt], by rw [hmod, hcOut],
        ⟨by rw [hmod, hsr.1], by rw [hmod, hsr.2]⟩,
        ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitL1])
              (by rw [hl10]; simp [bitSl1, bitL0]), hsl1.1],
         by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitL1])
              (by rw [hl10]; simp [bitSl1, bitL0]), hsl1.2]⟩,
        bitPortSafe_congr_mod hsafe hmod,
        Or.inr (Or.inr (Or.inl ⟨?_, ?_, by rw [hmod, ha0], hsw, ?_⟩))⟩, hframe⟩)
      · rcases hkcond with ⟨h1, _⟩ | ⟨h1, h2, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rw [hl10] at hu'; exact hu'
      · intro j hj2 hjL hje
        rw [hoth (bitRing Φ v j)
          (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
          (by simp [bitRing, bitL1]) (by rw [hl10]; simp [bitRing, bitL0])]
        exact hgt j (by omega) hjL hje
  · -- k ≥ 3 (odd)
    have hkf01 : kind = .f01 ∧ val = false := by
      rcases hkcond with ⟨h1, h2 | h2⟩ | ⟨_, _, h2⟩
      · exact ⟨h1, h2⟩
      · omega
      · omega
    rcases bitRing_mem_outs (by omega) (by omega) hw_out with rfl | ⟨hev, _⟩ | ⟨_, s, hs, hpc⟩
    · -- w = bitRing Φ v (k - 1) -> OddWalk (k - 2)
      have hp : μ.val (bitRing Φ v (k - 1)) = bitRing Φ v (k - 2) := by
        have h1 := hlt (k - 2) (by omega) (by omega) (by omega)
        have hkm : k - 2 + 1 = k - 1 := by omega
        rw [hkm] at h1; rw [← h1, μ.prop]
      have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
          (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
        intro x _ hxb
        refine hoth x (hxb _) (hxb _) ?_
        rw [hp]; exact hxb _
      have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
        fun m => hoth _ (by simp [bitRing]) (by simp [bitRing]) (by rw [hp]; simp [bitRing])
      refine Or.inr (Or.inl ⟨⟨by rw [hmod, hEnt], by rw [hmod, hcOut],
        ⟨by rw [hmod, hsr.1], by rw [hmod, hsr.2]⟩,
        ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.1],
         by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.2]⟩,
        bitPortSafe_congr_mod hsafe hmod,
        Or.inr (Or.inl ⟨k - 2, Or.inl ⟨hkf01.1, Or.inl hkf01.2⟩,
          by omega, by omega, by omega, ?_, by rw [hmod, ha0], ?_, ?_, ?_⟩)⟩, hframe⟩)
      · rw [hp] at hu'; exact hu'
      · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
          (by rw [hp]; simp [bitL0, bitRing]), hl0l1]
      · intro j hj1 hjk hjo
        rw [hoth (bitRing Φ v j)
          (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
          (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
          (by rw [hp]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
        exact hlt j hj1 (by omega) hjo
      · intro j hjk hjL hje
        by_cases hjeq : j = k - 1
        · subst hjeq
          have hkm : k - 1 + 1 = k := by omega
          rw [hkm]; exact hws
        · rw [hoth (bitRing Φ v j)
            (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by rw [hp]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
          exact hgt j (by omega) hjL hje
    · omega
    · exact Or.inl (Or.inl (rawCTrapSafe_capture_from_bit
        (hsafe .r0 s w hpc (Or.inl (by rw [hkf01.1]; decide))) hu' hoth))

/-- Helper: `PortP1Active` step from `FlipL0`. -/
private theorem portP1_step_flipL0 {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {val : Bool} {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (hEnt : μ.val (.inr (.inl (embR .ent))) = .inr (.inl cE))
    (hcOut : μ.val (.inr (.inl (embR .c))) = .inr (.inl (embR .out)))
    (hsr : SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ)
    (hsl1 : SinkAtRest (bitSl1 Φ v) μ)
    (hsafe : BitPortSafe Φ v kind slot μ)
    (hkcond : kind = .f01 ∨ (kind = .f10 ∧ val = true))
    (hu : HTUniqueAt μ (bitL0 Φ v))
    (ha0 : μ.val (.inr (.inl (embR .a))) = bitRing Φ v 0)
    (h1l1 : μ.val (bitRing Φ v 1) = bitL1 Φ v)
    (hring : ∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (PortP1Active Φ v kind slot embR cE val μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) ∨
    (PortSpec kind val (portOutVal kind) ∧
      μ'.val (.inr (.inl (embR .ent))) = .inr (.inl cE) ∧
      HTUniqueAt μ' (.inr (.inl (embR .out))) ∧
      BitSplit Φ v kind slot embR μ' ∧
      BitPortSafe Φ v kind slot μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) := by
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, hws, _, hoth⟩
  rw [bitL0_node] at hw_out
  simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
  rcases hw_out with hopt | rfl
  · cases hpc : lowerPortCore Φ v .f01 0 .c with
    | none => simp [hpc] at hopt
    | some c =>
      simp only [hpc, List.mem_singleton] at hopt
      subst hopt
      by_cases hkf : kind = .f01
      · subst hkf
        have hsl0 : slot = 0 := by
          rcases raw4Embedded_slot_info hemb with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨hs, h3⟩
          · exact h2
          · cases h1
          · split_ifs at h3
        subst hsl0
        have hw_eq : w = .inr (.inl (embR .c)) :=
          Option.some.inj (hpc.symm.trans (raw4Embedded_core_eq hemb .c))
        subst hw_eq
        have hmod_ne : ∀ r : Raw4V, r ≠ .c → r ≠ .out →
            μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := by
          intro r hrc hro
          refine hoth _ (by simp [bitL0])
            (fun h => hrc (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))) ?_
          rw [hcOut]
          exact fun h => hro (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))
        have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
            (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
          intro x hxr hxb
          refine hoth x (hxb _) (hxr .c) ?_
          rw [hcOut]; exact hxr .out
        have hsafe' : BitPortSafe Φ v .f01 0 μ' :=
          bitPortSafe_congr_outside_raw hemb hsafe hframe
        refine Or.inr (Or.inr ⟨rfl, ?_, ?_, ?_, hsafe', hframe⟩)
        · rw [hmod_ne .ent (by decide) (by decide), hEnt]
        · rw [hcOut] at hu'; exact hu'
        · refine ⟨?_, hws, ?_, ?_, ?_, ?_⟩
          · rw [hmod_ne .a (by decide) (by decide), ha0]; rfl
          · exact ⟨by rw [hmod_ne (.sr .d) (by decide) (by decide), hsr.1],
              by rw [hmod_ne (.sr .b) (by decide) (by decide), hsr.2]⟩
          · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitL0]) (by simp [bitSl1])
                  (by rw [hcOut]; simp [bitSl1]), hsl1.1],
              by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitL0]) (by simp [bitSl1])
                  (by rw [hcOut]; simp [bitSl1]), hsl1.2]⟩
          · rw [hoth (bitRing Φ v 1) (by simp [bitRing, bitL0]) (by simp [bitRing])
              (by rw [hcOut]; simp [bitRing]), h1l1]
          · intro j hj2 hjL hje
            rw [hoth (bitRing Φ v j) (by simp [bitRing, bitL0]) (by simp [bitRing])
              (by rw [hcOut]; simp [bitRing])]
            exact hring j hj2 hjL hje
      · exact Or.inl (Or.inl (rawCTrapSafe_capture_from_bit
          (hsafe .f01 0 w hpc (Or.inl (Ne.symm hkf))) hu' hoth))
  · -- w = bitRing Φ v 1 -> FlipL1
    have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
      intro x _ hxb
      refine hoth x (hxb _) (hxb _) ?_
      rw [h1l1]; exact hxb _
    have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
      fun m => hoth _ (by simp [bitL0]) (by simp [bitRing]) (by rw [h1l1]; simp [bitL1])
    refine Or.inr (Or.inl ⟨⟨by rw [hmod, hEnt], by rw [hmod, hcOut],
      ⟨by rw [hmod, hsr.1], by rw [hmod, hsr.2]⟩,
      ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitL0]) (by simp [bitSl1, bitRing])
            (by rw [h1l1]; simp [bitSl1, bitL1]), hsl1.1],
       by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitL0]) (by simp [bitSl1, bitRing])
            (by rw [h1l1]; simp [bitSl1, bitL1]), hsl1.2]⟩,
      bitPortSafe_congr_mod hsafe hmod,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hkcond, ?_, by rw [hmod, ha0], hsw, ?_⟩)))⟩, hframe⟩)
    · rw [h1l1] at hu'; exact hu'
    · intro j hj2 hjL hje
      rw [hoth (bitRing Φ v j) (by simp [bitRing, bitL0])
        (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
        (by rw [h1l1]; simp [bitRing, bitL1])]
      exact hring j hj2 hjL hje

/-- Helper: `PortP1Active` step from `FlipL1`. -/
private theorem portP1_step_flipL1 {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE : LowerModV (lowerCompileProg Φ)}
    {val : Bool} {μ μ' : Matching (LowerCoreV Φ)}
    (hEnt : μ.val (.inr (.inl (embR .ent))) = .inr (.inl cE))
    (hcOut : μ.val (.inr (.inl (embR .c))) = .inr (.inl (embR .out)))
    (hsr : SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ)
    (hsl1 : SinkAtRest (bitSl1 Φ v) μ)
    (hsafe : BitPortSafe Φ v kind slot μ)
    (hkcond : kind = .f01 ∨ (kind = .f10 ∧ val = true))
    (hu : HTUniqueAt μ (bitL1 Φ v))
    (ha0 : μ.val (.inr (.inl (embR .a))) = bitRing Φ v 0)
    (hl0r1 : μ.val (bitL0 Φ v) = bitRing Φ v 1)
    (hring : ∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (PortP1Active Φ v kind slot embR cE val μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) := by
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
  rw [bitL1_node] at hw_out
  simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
  rcases hw_out with rfl | rfl
  · -- w = bitL0 -> OddWalk 1
    have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
      intro x _ hxb
      refine hoth x (hxb _) (hxb _) ?_
      rw [hl0r1]; exact hxb _
    have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
      fun m => hoth _ (by simp [bitL1]) (by simp [bitL0]) (by rw [hl0r1]; simp [bitRing])
    refine Or.inr ⟨⟨by rw [hmod, hEnt], by rw [hmod, hcOut],
      ⟨by rw [hmod, hsr.1], by rw [hmod, hsr.2]⟩,
      ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitL1]) (by simp [bitSl1, bitL0])
            (by rw [hl0r1]; simp [bitSl1, bitRing]), hsl1.1],
       by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitL1]) (by simp [bitSl1, bitL0])
            (by rw [hl0r1]; simp [bitSl1, bitRing]), hsl1.2]⟩,
      bitPortSafe_congr_mod hsafe hmod,
      Or.inr (Or.inl ⟨1, ?_, le_rfl, by omega, by omega, ?_, by rw [hmod, ha0], hws,
        fun _ _ h2 _ => by omega, ?_⟩)⟩, hframe⟩
    · rcases hkcond with h1 | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, Or.inr rfl⟩
      · exact Or.inr ⟨h1, h2, rfl⟩
    · rw [hl0r1] at hu'; exact hu'
    · intro j hj1 hjL hje
      rw [hoth (bitRing Φ v j) (by simp [bitRing, bitL1]) (by simp [bitRing, bitL0])
        (by rw [hl0r1]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
      exact hring j (by omega) hjL hje
  · -- w = bitSl1.d -> SinkTrapped
    refine Or.inl (Or.inl (Or.inl ⟨bitSl1 Φ v, bitL1 Φ v, bitSl1_embedded Φ v, hws, Or.inl ⟨?_, ?_⟩⟩))
    · rw [hsl1.1] at hu'; exact hu'
    · rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitL1]) (by simp [bitSl1])
        (by rw [hsl1.1]; simp [bitSl1]), hsl1.2]

/-- Helper: `PortP1Active` step from `ReadAtU`. -/
private theorem portP1_step_readAtU {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {val : Bool} {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (hEnt : μ.val (.inr (.inl (embR .ent))) = .inr (.inl cE))
    (hcOut : μ.val (.inr (.inl (embR .c))) = .inr (.inl (embR .out)))
    (hsr : SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ)
    (hsl1 : SinkAtRest (bitSl1 Φ v) μ)
    (hsafe : BitPortSafe Φ v kind slot μ)
    (hkcond : (kind = .r0 ∧ val = false) ∨ (kind = .r1 ∧ val = true))
    (hu : HTUniqueAt μ (.inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).2⟩)))
    (hatv : μ.val (.inr (.inl (embR .a))) = .inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).1⟩))
    (hrest : ∀ b : BitV (bitLen Φ v),
      b ≠ (lowerPortTargets Φ v kind slot).1 → b ≠ (lowerPortTargets Φ v kind slot).2 →
      μ.val (.inr (.inr ⟨v, b⟩)) =
        .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) val b⟩))
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (PortSpec kind val (portOutVal kind) ∧
      μ'.val (.inr (.inl (embR .ent))) = .inr (.inl cE) ∧
      HTUniqueAt μ' (.inr (.inl (embR .out))) ∧
      BitSplit Φ v kind slot embR μ' ∧
      BitPortSafe Φ v kind slot μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) := by
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  have hL' : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hEv : lowerBitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  have hmk : ∀ {i : ℕ} (hi : i < lowerBitLen Φ v),
      (Sum.inr (Sum.inr ⟨v, BitV.ring ⟨i, hi⟩⟩) : LowerCoreV Φ) = bitRing Φ v i := by
    intro i hi; unfold bitRing ringFin
    congr 1; congr 1; congr 1; congr 1; ext; exact (Nat.mod_eq_of_lt hi).symm
  have hinfo := raw4Embedded_slot_info hemb
  rcases hkcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- r0 on false: tu = ring (4*slot + 3), tv = ring (4*slot + 4)
    have hs : slot < (lowerBitReads Φ v).length := by
      rcases hinfo with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hs, _⟩
      · cases h1
      · cases h1
      · exact hs
    have h4L : 4 * slot + 5 < lowerBitLen Φ v := by unfold lowerBitLen lowerNumReads; omega
    have htu_eq : (Sum.inr (Sum.inr ⟨v, (lowerPortTargets Φ v .r0 slot).2⟩) : LowerCoreV Φ) =
        bitRing Φ v (4 * slot + 3) := rfl
    have hne_idx : ∀ (j : ℕ) (hj : j < lowerBitLen Φ v), j ≠ 4 * slot + 4 → j ≠ 4 * slot + 3 →
        (BitV.ring ⟨j, hj⟩ : BitV (bitLen Φ v)) ≠ (lowerPortTargets Φ v .r0 slot).1 ∧
        (BitV.ring ⟨j, hj⟩ : BitV (bitLen Φ v)) ≠ (lowerPortTargets Φ v .r0 slot).2 := by
      intro j hj hne4 hne3
      refine ⟨fun h => hne4 ?_, fun h => hne3 ?_⟩
      · have := congrArg (fun x : BitV (bitLen Φ v) => match x with | .ring f => f.val | _ => 0) h
        dsimp [lowerPortTargets, ringFin] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      · have := congrArg (fun x : BitV (bitLen Φ v) => match x with | .ring f => f.val | _ => 0) h
        dsimp [lowerPortTargets, ringFin] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hring_val : ∀ j, 1 ≤ j → j ≤ 4 * slot + 2 → j % 2 = 1 →
        μ.val (bitRing Φ v j) = bitRing Φ v (j + 1) := by
      intro j hj1 hj2 hjo
      have hne := hne_idx j (by omega) (by omega) (by omega)
      rw [← hmk (by omega), hrest _ hne.1 hne.2]
      unfold bitPartner bitRingPartner; dsimp only
      have hne0 : j ≠ 0 := by omega
      have hneL : j ≠ lowerBitLen Φ v - 1 := by omega
      simp only [hne0, hneL, hjo, ↓reduceDIte]
      exact hmk (by omega)
    rw [htu_eq] at hu
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    rcases bitRing_mem_outs (by omega) (by unfold bitLen; omega) hw_out with rfl | ⟨hev, _⟩ | ⟨_, s', hs', hpc⟩
    · -- w = ring (4*slot + 2) -> BitDeadOddWalk (4*slot + 1)
      have hkm : 4 * slot + 3 - 1 = 4 * slot + 2 := by omega
      have hp : μ.val (bitRing Φ v (4 * slot + 3 - 1)) = bitRing Φ v (4 * slot + 1) := by
        rw [hkm]
        have h1 := hring_val (4 * slot + 1) (by omega) (by omega) (by omega)
        have h2 : 4 * slot + 1 + 1 = 4 * slot + 2 := by omega
        rw [h2] at h1; rw [← h1, μ.prop]
      have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
        fun m => hoth _ (by simp [bitRing]) (by simp [bitRing]) (by rw [hp]; simp [bitRing])
      refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, 4 * slot + 1,
        by omega, by unfold bitLen; omega, by omega, ?_, ?_, ?_, ?_, ?_⟩))))
      · rw [hp] at hu'; exact hu'
      · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
          (by rw [hp]; simp [bitL0, bitRing])]
        exact hrest .l0 (by simp [lowerPortTargets]) (by simp [lowerPortTargets])
      · intro j hj1 hjk hjo
        rw [hoth (bitRing Φ v j)
          (fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega)
          (fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega)
          (by rw [hp]; exact fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega)]
        exact hring_val j hj1 (by omega) hjo
      · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.1],
          by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.2]⟩
      · intro k' s' c hpc' hk'
        refine rawCTrapSafe_congr_mod (hsafe k' s' c hpc' ?_) hmod
        rcases hk' with rfl | rfl | ⟨rfl, hle⟩
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inr (by omega)
    · omega
    · -- w = r0.c at slot s' (hence s' = slot) -> P1 return.
      have hs_eq : s' = slot := by omega
      subst s'
      have hw_eq : w = .inr (.inl (embR .c)) :=
        Option.some.inj (hpc.symm.trans (raw4Embedded_core_eq hemb .c))
      subst hw_eq
      have hmod_ne : ∀ r : Raw4V, r ≠ .c → r ≠ .out →
          μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := by
        intro r hrc hro
        refine hoth _ (by simp [bitRing])
          (fun h => hrc (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))) ?_
        rw [hcOut]
        exact fun h => hro (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))
      have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
          (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
        intro x hxr hxb
        refine hoth x (hxb _) (hxr .c) ?_
        rw [hcOut]; exact hxr .out
      have hsafe' : BitPortSafe Φ v .r0 slot μ' :=
        bitPortSafe_congr_outside_raw hemb hsafe hframe
      refine Or.inr ⟨⟨rfl, rfl⟩, by rw [hmod_ne .ent (by decide) (by decide), hEnt], ?_, ?_, hsafe', hframe⟩
      · rw [hcOut] at hu'; exact hu'
      · refine ⟨by rw [hmod_ne .a (by decide) (by decide), hatv], hws,
          ⟨by rw [hmod_ne (.sr .d) (by decide) (by decide), hsr.1],
           by rw [hmod_ne (.sr .b) (by decide) (by decide), hsr.2]⟩,
          ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1])
                (by rw [hcOut]; simp [bitSl1]), hsl1.1],
           by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1])
                (by rw [hcOut]; simp [bitSl1]), hsl1.2]⟩, ?_⟩
        intro b hb1 hb2
        rw [hoth (.inr (.inr ⟨v, b⟩))
          (fun h => hb2 (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2))
          (by simp) (by rw [hcOut]; simp)]
        exact hrest b hb1 hb2
  · -- r1 on true: tu = ring (4*slot + 4), tv = ring (4*slot + 5)
    have hs : slot < (lowerBitReads Φ v).length := by
      rcases hinfo with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hs, _⟩
      · cases h1
      · cases h1
      · exact hs
    have h4L : 4 * slot + 5 < lowerBitLen Φ v := by unfold lowerBitLen lowerNumReads; omega
    have htu_eq : (Sum.inr (Sum.inr ⟨v, (lowerPortTargets Φ v .r1 slot).2⟩) : LowerCoreV Φ) =
        bitRing Φ v (4 * slot + 4) := rfl
    have hne_idx : ∀ (j : ℕ) (hj : j < lowerBitLen Φ v), j ≠ 4 * slot + 5 → j ≠ 4 * slot + 4 →
        (BitV.ring ⟨j, hj⟩ : BitV (bitLen Φ v)) ≠ (lowerPortTargets Φ v .r1 slot).1 ∧
        (BitV.ring ⟨j, hj⟩ : BitV (bitLen Φ v)) ≠ (lowerPortTargets Φ v .r1 slot).2 := by
      intro j hj hne5 hne4
      refine ⟨fun h => hne5 ?_, fun h => hne4 ?_⟩
      · have := congrArg (fun x : BitV (bitLen Φ v) => match x with | .ring f => f.val | _ => 0) h
        dsimp [lowerPortTargets, ringFin] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
      · have := congrArg (fun x : BitV (bitLen Φ v) => match x with | .ring f => f.val | _ => 0) h
        dsimp [lowerPortTargets, ringFin] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hring_val : ∀ j, 2 ≤ j → j ≤ 4 * slot + 3 → j % 2 = 0 →
        μ.val (bitRing Φ v j) = bitRing Φ v (j + 1) := by
      intro j hj2 hj3 hje
      have hne := hne_idx j (by omega) (by omega) (by omega)
      rw [← hmk (by omega), hrest _ hne.1 hne.2]
      unfold bitPartner; dsimp only
      have hne0 : j ≠ 0 := by omega
      have hne1 : j ≠ 1 := by omega
      simp only [hne0, hne1, hje, ↓reduceDIte]
      exact hmk (by omega)
    rw [htu_eq] at hu
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    rcases bitRing_mem_outs (by omega) (by unfold bitLen; omega) hw_out with rfl | ⟨_, s', hs', hpc⟩ | ⟨hodd, _⟩
    · -- w = ring (4*slot + 3) -> BitDeadEvenWalk (4*slot + 2)
      have hkm : 4 * slot + 4 - 1 = 4 * slot + 3 := by omega
      have hp : μ.val (bitRing Φ v (4 * slot + 4 - 1)) = bitRing Φ v (4 * slot + 2) := by
        rw [hkm]
        have h1 := hring_val (4 * slot + 2) (by omega) (by omega) (by omega)
        have h2 : 4 * slot + 2 + 1 = 4 * slot + 3 := by omega
        rw [h2] at h1; rw [← h1, μ.prop]
      have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
        fun m => hoth _ (by simp [bitRing]) (by simp [bitRing]) (by rw [hp]; simp [bitRing])
      have hl0_eq : μ'.val (bitL0 Φ v) = bitRing Φ v 0 := by
        rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
          (by rw [hp]; simp [bitL0, bitRing])]
        exact hrest .l0 (by simp [lowerPortTargets]) (by simp [lowerPortTargets])
      refine Or.inl (Or.inr (Or.inr (Or.inl ⟨v, 4 * slot + 2,
        by omega, by unfold bitLen; omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))
      · rw [hp] at hu'; exact hu'
      · rw [hoth (bitRing Φ v 1)
          (fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega)
          (fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega)
          (by rw [hp]; exact fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega)]
        have hne1 := hne_idx 1 (by omega) (by omega) (by omega)
        rw [← hmk (by omega), hrest _ hne1.1 hne1.2]; rfl
      · intro j hj2 hjk hje
        rw [hoth (bitRing Φ v j)
          (fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega)
          (fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega)
          (by rw [hp]; exact fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega)]
        exact hring_val j hj2 (by omega) hje
      · rw [hl0_eq]; simp [bitRing, bitL1]
      · rw [hl0_eq]; exact fun h => by have := bitRing_inj (by unfold bitLen; omega) (by unfold bitLen; omega) h; omega
      · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.1],
          by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.2]⟩
      · intro s' c hpc' hle
        exact rawCTrapSafe_congr_mod (hsafe .r1 s' c hpc' (Or.inr (by omega))) hmod
    · -- w = r1.c at slot s' (= slot) -> P1 return.
      have hs_eq : s' = slot := by omega
      subst s'
      have hw_eq : w = .inr (.inl (embR .c)) :=
        Option.some.inj (hpc.symm.trans (raw4Embedded_core_eq hemb .c))
      subst hw_eq
      have hmod_ne : ∀ r : Raw4V, r ≠ .c → r ≠ .out →
          μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := by
        intro r hrc hro
        refine hoth _ (by simp [bitRing])
          (fun h => hrc (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))) ?_
        rw [hcOut]
        exact fun h => hro (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))
      have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
          (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
        intro x hxr hxb
        refine hoth x (hxb _) (hxr .c) ?_
        rw [hcOut]; exact hxr .out
      have hsafe' : BitPortSafe Φ v .r1 slot μ' :=
        bitPortSafe_congr_outside_raw hemb hsafe hframe
      refine Or.inr ⟨⟨rfl, rfl⟩, by rw [hmod_ne .ent (by decide) (by decide), hEnt], ?_, ?_, hsafe', hframe⟩
      · rw [hcOut] at hu'; exact hu'
      · refine ⟨by rw [hmod_ne .a (by decide) (by decide), hatv], hws,
          ⟨by rw [hmod_ne (.sr .d) (by decide) (by decide), hsr.1],
           by rw [hmod_ne (.sr .b) (by decide) (by decide), hsr.2]⟩,
          ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1])
                (by rw [hcOut]; simp [bitSl1]), hsl1.1],
           by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1])
                (by rw [hcOut]; simp [bitSl1]), hsl1.2]⟩, ?_⟩
        intro b hb1 hb2
        rw [hoth (.inr (.inr ⟨v, b⟩))
          (fun h => hb2 (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2))
          (by simp) (by rw [hcOut]; simp)]
        exact hrest b hb1 hb2
    · omega

/-- Full Phase-1 transition theorem for `Raw4V` + bit `v`. -/
theorem portP1Active_step {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {val : Bool} {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (h : PortP1Active Φ v kind slot embR cE val μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (PortP1Active Φ v kind slot embR cE val μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) ∨
    (PortSpec kind val (portOutVal kind) ∧
      μ'.val (.inr (.inl (embR .ent))) = .inr (.inl cE) ∧
      HTUniqueAt μ' (.inr (.inl (embR .out))) ∧
      BitSplit Φ v kind slot embR μ' ∧
      BitPortSafe Φ v kind slot μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) := by
  rcases h with ⟨hEnt, hcOut, hsr, hsl1, hsafe, hsub⟩
  rcases hsub with ⟨hu, hbr⟩ | ⟨k, hkcond, hk1, hkL, hkodd, hu, ha0, hl0l1, hlt, hgt⟩ |
      ⟨hkcond, hu, ha0, h1l1, hring⟩ | ⟨hkcond, hu, ha0, hl0r1, hring⟩ | ⟨hkcond, hu, hatv, hrest⟩
  · rcases portP1_step_atA hemb hEnt hcOut hsr hsl1 hsafe hu hbr hstep with hd | hact
    · exact Or.inl hd
    · exact Or.inr (Or.inl hact)
  · exact portP1_step_oddWalk hemb hEnt hcOut hsr hsl1 hsafe hkcond hk1 hkL hkodd hu ha0 hl0l1 hlt hgt hstep
  · exact portP1_step_flipL0 hemb hEnt hcOut hsr hsl1 hsafe hkcond hu ha0 h1l1 hring hstep
  · rcases portP1_step_flipL1 hEnt hcOut hsr hsl1 hsafe hkcond hu ha0 hl0r1 hring hstep with hd | hact
    · exact Or.inl hd
    · exact Or.inr (Or.inl hact)
  · rcases portP1_step_readAtU hemb hEnt hcOut hsr hsl1 hsafe hkcond hu hatv hrest hstep with hd | hret
    · exact Or.inl hd
    · exact Or.inr (Or.inr hret)

/-- Helper: `PortP2Active` step from `P2Tv` (single at `tv`). -/
private theorem portP2_step_tv {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (hOut : μ.val (.inr (.inl (embR .out))) = .inr (.inl cO))
    (hsr : SinkAtRest (fun t => .inr (.inl (embR (.sr t)))) μ)
    (hsl1 : SinkAtRest (bitSl1 Φ v) μ)
    (hsafe : BitPortSafe Φ v kind slot μ)
    (hu : HTUniqueAt μ (.inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).1⟩)))
    (hEntA : μ.val (.inr (.inl (embR .ent))) = .inr (.inl (embR .a)))
    (hCTu : μ.val (.inr (.inl (embR .c))) = .inr (.inr ⟨v, (lowerPortTargets Φ v kind slot).2⟩))
    (hkind : match kind with
      | .f01 =>
          μ.val (bitRing Φ v 1) = bitL1 Φ v ∧
          (∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
      | .f10 =>
          μ.val (bitL0 Φ v) = bitL1 Φ v ∧
          (∀ j, 2 ≤ j → j < bitLen Φ v → j % 2 = 0 → μ.val (bitRing Φ v j) = bitRing Φ v (j + 1))
      | .r0 =>
          ∀ b : BitV (bitLen Φ v),
            b ≠ (lowerPortTargets Φ v .r0 slot).1 → b ≠ (lowerPortTargets Φ v .r0 slot).2 →
            μ.val (.inr (.inr ⟨v, b⟩)) =
              .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) false b⟩)
      | .r1 =>
          ∀ b : BitV (bitLen Φ v),
            b ≠ (lowerPortTargets Φ v .r1 slot).1 → b ≠ (lowerPortTargets Φ v .r1 slot).2 →
            μ.val (.inr (.inr ⟨v, b⟩)) =
              .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) true b⟩))
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (PortP2Active Φ v kind slot embR cO μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) := by
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  have hL' : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hEv : bitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  have hmk : ∀ {i : ℕ} (hi : i < lowerBitLen Φ v),
      (Sum.inr (Sum.inr ⟨v, BitV.ring ⟨i, hi⟩⟩) : LowerCoreV Φ) = bitRing Φ v i := by
    intro i hi; unfold bitRing ringFin
    congr 1; congr 1; congr 1; congr 1; ext; exact (Nat.mod_eq_of_lt hi).symm
  cases kind with
  | f01 =>
    rcases hkind with ⟨h1l1, hring⟩
    change HTUniqueAt μ (bitRing Φ v 0) at hu
    change μ.val (.inr (.inl (embR .c))) = bitL0 Φ v at hCTu
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, _, _, hoth⟩
    rw [bitRing_node_zero] at hw_out
    simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
    rcases hw_out with rfl | rfl
    · -- w = ring (L - 1) -> BitDeadEvenWalk (L - 2)
      have hp : μ.val (bitRing Φ v (bitLen Φ v - 1)) = bitRing Φ v (bitLen Φ v - 2) := by
        have h1 := hring (bitLen Φ v - 2) (by omega) (by omega) (by omega)
        have h2 : bitLen Φ v - 2 + 1 = bitLen Φ v - 1 := by omega
        rw [h2] at h1; rw [← h1, μ.prop]
      have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
        fun m => hoth _ (by simp [bitRing]) (by simp [bitRing]) (by rw [hp]; simp [bitRing])
      have hl0c : μ'.val (bitL0 Φ v) = .inr (.inl (embR .c)) := by
        rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
          (by rw [hp]; simp [bitL0, bitRing]), ← hCTu, μ.prop]
      refine Or.inl (Or.inr (Or.inr (Or.inl ⟨v, bitLen Φ v - 2,
        by omega, le_rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))
      · rw [hp] at hu'; exact hu'
      · rw [hoth (bitRing Φ v 1)
          (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
          (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
          (by rw [hp]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega), h1l1]
      · intro j hj2 hjk hje
        rw [hoth (bitRing Φ v j)
          (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
          (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
          (by rw [hp]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
        exact hring j hj2 (by omega) hje
      · rw [hl0c]; simp [bitL1]
      · rw [hl0c]; simp [bitRing]
      · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.1],
          by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.2]⟩
      · intro s' c hpc' _
        exact rawCTrapSafe_congr_mod (hsafe .r1 s' c hpc' (Or.inl (by decide))) hmod
    · -- w = bitL0 -> P2AtC with BitRest true
      have hl0c : μ.val (bitL0 Φ v) = .inr (.inl (embR .c)) := by rw [← hCTu, μ.prop]
      have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
          (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
        intro x hxr hxb
        refine hoth x (hxb _) (hxb _) ?_
        rw [hl0c]; exact hxr .c
      have hmod_ne : ∀ r : Raw4V, r ≠ .c →
          μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := by
        intro r hrc
        refine hoth _ (by simp [bitRing]) (by simp [bitL0]) ?_
        rw [hl0c]
        exact fun h => hrc (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))
      have hsl1' : SinkAtRest (bitSl1 Φ v) μ' :=
        ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitL0])
              (by rw [hl0c]; simp [bitSl1]), hsl1.1],
         by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitL0])
              (by rw [hl0c]; simp [bitSl1]), hsl1.2]⟩
      refine Or.inr ⟨⟨by rw [hmod_ne .out (by decide), hOut],
        ⟨by rw [hmod_ne (.sr .d) (by decide), hsr.1], by rw [hmod_ne (.sr .b) (by decide), hsr.2]⟩,
        hsl1', bitPortSafe_congr_outside_raw hemb hsafe hframe,
        Or.inr (Or.inr (Or.inr ⟨?_, by rw [hmod_ne .ent (by decide), hEntA], ?_⟩))⟩, hframe⟩
      · rw [hl0c] at hu'; exact hu'
      · refine bitRest_of_true_pairs hsw ?_ hsl1' ?_
        · rw [hoth (bitRing Φ v 1)
            (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by simp [bitRing, bitL0]) (by rw [hl0c]; simp [bitRing]), h1l1]
        · intro j hj2 hjL hje
          rw [hoth (bitRing Φ v j)
            (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by simp [bitRing, bitL0]) (by rw [hl0c]; simp [bitRing])]
          exact hring j hj2 hjL hje
  | f10 =>
    rcases hkind with ⟨hl0l1, hring⟩
    change HTUniqueAt μ (bitRing Φ v 0) at hu
    change μ.val (.inr (.inl (embR .c))) = bitRing Φ v 1 at hCTu
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, _, _, hoth⟩
    rw [bitRing_node_zero] at hw_out
    simp only [HTNode.outs, optToList, List.mem_append, List.mem_singleton] at hw_out
    rcases hw_out with rfl | rfl
    · -- w = ring (L - 1) -> P2F10EvenWalk (L - 2)
      have hp : μ.val (bitRing Φ v (bitLen Φ v - 1)) = bitRing Φ v (bitLen Φ v - 2) := by
        have h1 := hring (bitLen Φ v - 2) (by omega) (by omega) (by omega)
        have h2 : bitLen Φ v - 2 + 1 = bitLen Φ v - 1 := by omega
        rw [h2] at h1; rw [← h1, μ.prop]
      have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
          (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
        intro x _ hxb
        refine hoth x (hxb _) (hxb _) ?_
        rw [hp]; exact hxb _
      have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
        fun m => hoth _ (by simp [bitRing]) (by simp [bitRing]) (by rw [hp]; simp [bitRing])
      refine Or.inr ⟨⟨by rw [hmod, hOut],
        ⟨by rw [hmod, hsr.1], by rw [hmod, hsr.2]⟩,
        ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.1],
         by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [hp]; simp [bitSl1, bitRing]), hsl1.2]⟩,
        bitPortSafe_congr_mod hsafe hmod,
        Or.inr (Or.inr (Or.inl ⟨rfl, bitLen Φ v - 2, by omega, le_rfl, by omega, ?_,
          by rw [hmod, hEntA], by rw [hmod, hCTu], ?_, hsw, ?_, fun _ h1 h2 _ => by omega⟩))⟩, hframe⟩
      · rw [hp] at hu'; exact hu'
      · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
          (by rw [hp]; simp [bitL0, bitRing]), hl0l1]
      · intro j hj2 hjk hje
        rw [hoth (bitRing Φ v j)
          (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
          (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
          (by rw [hp]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
        exact hring j hj2 (by omega) hje
    · -- w = bitL0 -> BitDeadL1
      refine Or.inl (Or.inr (Or.inl ⟨v, ?_, ?_, ?_, ?_⟩))
      · rw [hl0l1] at hu'; exact hu'
      · have hl0r0 : μ'.val (bitL0 Φ v) = bitRing Φ v 0 := by rw [← hsw, μ'.prop]
        rw [hl0r0]; simp [bitRing, bitL1]
      · have hl0r0 : μ'.val (bitL0 Φ v) = bitRing Φ v 0 := by rw [← hsw, μ'.prop]
        rw [hl0r0]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega
      · exact ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitL0])
              (by rw [hl0l1]; simp [bitSl1, bitL1]), hsl1.1],
          by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitL0])
              (by rw [hl0l1]; simp [bitSl1, bitL1]), hsl1.2]⟩
  | r0 =>
    have hs : slot < (lowerBitReads Φ v).length := by
      rcases raw4Embedded_slot_info hemb with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hs, _⟩
      · cases h1
      · cases h1
      · exact hs
    have h4L : 4 * slot + 5 < lowerBitLen Φ v := by unfold lowerBitLen lowerNumReads; omega
    change HTUniqueAt μ (bitRing Φ v (4 * slot + 4)) at hu
    change μ.val (.inr (.inl (embR .c))) = bitRing Φ v (4 * slot + 3) at hCTu
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, hws, _, hoth⟩
    rcases bitRing_mem_outs (by omega) (by unfold bitLen; omega) hw_out with rfl | ⟨_, s', _, hpc⟩ | ⟨hodd, _⟩
    · -- w = ring (4*slot + 3) -> P2AtC with BitRest false
      have hkm : 4 * slot + 4 - 1 = 4 * slot + 3 := by omega
      rw [hkm] at hu' hsw hws hoth
      have huc : μ.val (bitRing Φ v (4 * slot + 3)) = .inr (.inl (embR .c)) := by rw [← hCTu, μ.prop]
      have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
          (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
        intro x hxr hxb
        refine hoth x (hxb _) (hxb _) ?_
        rw [huc]; exact hxr .c
      have hmod_ne : ∀ r : Raw4V, r ≠ .c →
          μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := by
        intro r hrc
        refine hoth _ (by simp [bitRing]) (by simp [bitRing]) ?_
        rw [huc]
        exact fun h => hrc (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))
      refine Or.inr ⟨⟨by rw [hmod_ne .out (by decide), hOut],
        ⟨by rw [hmod_ne (.sr .d) (by decide), hsr.1], by rw [hmod_ne (.sr .b) (by decide), hsr.2]⟩,
        ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [huc]; simp [bitSl1]), hsl1.1],
         by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [huc]; simp [bitSl1]), hsl1.2]⟩,
        bitPortSafe_congr_outside_raw hemb hsafe hframe,
        Or.inr (Or.inr (Or.inr ⟨?_, by rw [hmod_ne .ent (by decide), hEntA], ?_⟩))⟩, hframe⟩
      · rw [huc] at hu'; exact hu'
      · intro b
        by_cases hb1 : b = (lowerPortTargets Φ v .r0 slot).1
        · subst hb1
          change μ'.val (bitRing Φ v (4 * slot + 4)) = _
          rw [hsw]
          unfold portOutVal lowerPortTargets bitPartner bitRingPartner ringFin; dsimp only
          have hm4 : (4 * slot + 4) % lowerBitLen Φ v = 4 * slot + 4 := Nat.mod_eq_of_lt (by omega)
          have hne0 : (4 * slot + 4) % lowerBitLen Φ v ≠ 0 := by omega
          have hneL : (4 * slot + 4) % lowerBitLen Φ v ≠ lowerBitLen Φ v - 1 := by omega
          have hneO : ((4 * slot + 4) % lowerBitLen Φ v) % 2 ≠ 1 := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, hne0, hneL, hneO, ↓reduceDIte]
          rw [hmk (by omega)]; congr 1; omega
        · by_cases hb2 : b = (lowerPortTargets Φ v .r0 slot).2
          · subst hb2
            change μ'.val (bitRing Φ v (4 * slot + 3)) = _
            rw [hws]
            unfold portOutVal lowerPortTargets bitPartner bitRingPartner ringFin; dsimp only
            have hm3 : (4 * slot + 3) % lowerBitLen Φ v = 4 * slot + 3 := Nat.mod_eq_of_lt (by omega)
            have hne0 : (4 * slot + 3) % lowerBitLen Φ v ≠ 0 := by omega
            have hneL : (4 * slot + 3) % lowerBitLen Φ v ≠ lowerBitLen Φ v - 1 := by omega
            have hodd : ((4 * slot + 3) % lowerBitLen Φ v) % 2 = 1 := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, hne0, hneL, hodd, ↓reduceDIte]
            rw [hmk (by omega)]; congr 1; omega
          · rw [hoth (.inr (.inr ⟨v, b⟩))
              (fun h => hb1 (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2))
              (fun h => hb2 (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2))
              (by rw [huc]; simp)]
            exact hkind b hb1 hb2
    · exact Or.inl (Or.inl (rawCTrapSafe_capture_from_bit
        (hsafe .r1 s' w hpc (Or.inl (by decide))) hu' hoth))
    · omega
  | r1 =>
    have hs : slot < (lowerBitReads Φ v).length := by
      rcases raw4Embedded_slot_info hemb with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hs, _⟩
      · cases h1
      · cases h1
      · exact hs
    have h4L : 4 * slot + 5 < lowerBitLen Φ v := by unfold lowerBitLen lowerNumReads; omega
    change HTUniqueAt μ (bitRing Φ v (4 * slot + 5)) at hu
    change μ.val (.inr (.inl (embR .c))) = bitRing Φ v (4 * slot + 4) at hCTu
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, hws, _, hoth⟩
    rcases bitRing_mem_outs (by omega) (by unfold bitLen; omega) hw_out with rfl | ⟨hev, _⟩ | ⟨_, s', _, hpc⟩
    · -- w = ring (4*slot + 4) -> P2AtC with BitRest true
      have hkm : 4 * slot + 5 - 1 = 4 * slot + 4 := by omega
      rw [hkm] at hu' hsw hws hoth
      have huc : μ.val (bitRing Φ v (4 * slot + 4)) = .inr (.inl (embR .c)) := by rw [← hCTu, μ.prop]
      have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
          (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
        intro x hxr hxb
        refine hoth x (hxb _) (hxb _) ?_
        rw [huc]; exact hxr .c
      have hmod_ne : ∀ r : Raw4V, r ≠ .c →
          μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := by
        intro r hrc
        refine hoth _ (by simp [bitRing]) (by simp [bitRing]) ?_
        rw [huc]
        exact fun h => hrc (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))
      refine Or.inr ⟨⟨by rw [hmod_ne .out (by decide), hOut],
        ⟨by rw [hmod_ne (.sr .d) (by decide), hsr.1], by rw [hmod_ne (.sr .b) (by decide), hsr.2]⟩,
        ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [huc]; simp [bitSl1]), hsl1.1],
         by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
              (by rw [huc]; simp [bitSl1]), hsl1.2]⟩,
        bitPortSafe_congr_outside_raw hemb hsafe hframe,
        Or.inr (Or.inr (Or.inr ⟨?_, by rw [hmod_ne .ent (by decide), hEntA], ?_⟩))⟩, hframe⟩
      · rw [huc] at hu'; exact hu'
      · intro b
        by_cases hb1 : b = (lowerPortTargets Φ v .r1 slot).1
        · subst hb1
          change μ'.val (bitRing Φ v (4 * slot + 5)) = _
          rw [hsw]
          unfold portOutVal lowerPortTargets bitPartner ringFin; dsimp only
          have hm5 : (4 * slot + 5) % lowerBitLen Φ v = 4 * slot + 5 := Nat.mod_eq_of_lt (by omega)
          have hne0 : (4 * slot + 5) % lowerBitLen Φ v ≠ 0 := by omega
          have hne1 : (4 * slot + 5) % lowerBitLen Φ v ≠ 1 := by omega
          have hneE : ((4 * slot + 5) % lowerBitLen Φ v) % 2 ≠ 0 := by omega
          simp only [↓reduceIte, hne0, hne1, hneE, ↓reduceDIte]
          rw [hmk (by omega)]; congr 1; omega
        · by_cases hb2 : b = (lowerPortTargets Φ v .r1 slot).2
          · subst hb2
            change μ'.val (bitRing Φ v (4 * slot + 4)) = _
            rw [hws]
            unfold portOutVal lowerPortTargets bitPartner ringFin; dsimp only
            have hm4 : (4 * slot + 4) % lowerBitLen Φ v = 4 * slot + 4 := Nat.mod_eq_of_lt (by omega)
            have hne0 : (4 * slot + 4) % lowerBitLen Φ v ≠ 0 := by omega
            have hne1 : (4 * slot + 4) % lowerBitLen Φ v ≠ 1 := by omega
            have hev4 : ((4 * slot + 4) % lowerBitLen Φ v) % 2 = 0 := by omega
            simp only [↓reduceIte, hne0, hne1, hev4, ↓reduceDIte]
            rw [hmk (by omega)]; congr 1; omega
          · rw [hoth (.inr (.inr ⟨v, b⟩))
              (fun h => hb1 (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2))
              (fun h => hb2 (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2))
              (by rw [huc]; simp)]
            exact hkind b hb1 hb2
    · omega
    · exact Or.inl (Or.inl (rawCTrapSafe_capture_from_bit
        (hsafe .r0 s' w hpc (Or.inl (by decide))) hu' hoth))

/-- Full Phase-2 transition theorem for `Raw4V` + bit `v`. -/
theorem portP2Active_step {Φ : QBF} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {embR : Raw4V → LowerModV (lowerCompileProg Φ)} {cE cO : LowerModV (lowerCompileProg Φ)}
    {μ μ' : Matching (LowerCoreV Φ)}
    (hemb : Raw4Embedded Φ v kind slot embR cE cO)
    (h : PortP2Active Φ v kind slot embR cO μ)
    (hstep : HTStep (lowerHT Φ) μ μ') :
    BitDead Φ μ' ∨
    (PortP2Active Φ v kind slot embR cO μ' ∧
      ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) ∨
    (HTUniqueAt μ' (.inr (.inl cO)) ∧
      Raw4Rest embR μ' ∧
      BitRest Φ v (portOutVal kind) μ' ∧
      ∀ x : LowerCoreV Φ, x ≠ .inr (.inl cO) →
        (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x) := by
  have hL : 6 ≤ bitLen Φ v := lowerBitLen_ge_six Φ v
  rcases h with ⟨hOut, hsr, hsl1, hsafe, hsub⟩
  rcases hsub with ⟨hu, hsplit⟩ | ⟨hu, hEntA, hCTu, hkind⟩ |
      ⟨hkf, k, hk2, hkL, hkeven, hu, hEntA, hC1, hl0l1, h0L, hlt, hgt⟩ | ⟨hu, hEntA, hbr⟩
  · -- P2Ent -> P2Tv
    rcases hsplit with ⟨hatv, hctu, _, _, hkind⟩
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, _, _, hoth⟩
    rw [hemb.2 .ent] at hw_out
    simp only [raw4HTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
    subst hw_out
    have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
      intro x hxr hxb
      refine hoth x (hxr .ent) (hxr .a) ?_
      rw [hatv]; exact hxb _
    have hmod_ne : ∀ r : Raw4V, r ≠ .ent → r ≠ .a →
        μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := by
      intro r hre hra
      refine hoth _
        (fun h => hre (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h))))
        (fun h => hra (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h))))
        (by rw [hatv]; simp)
    have hbit_ne : ∀ b : BitV (bitLen Φ v), b ≠ (lowerPortTargets Φ v kind slot).1 →
        μ'.val (.inr (.inr ⟨v, b⟩)) = μ.val (.inr (.inr ⟨v, b⟩)) := by
      intro b hb
      refine hoth _ (by simp) (by simp) ?_
      rw [hatv]
      exact fun h => hb (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2)
    refine Or.inr (Or.inl ⟨⟨by rw [hmod_ne .out (by decide) (by decide), hOut],
      ⟨by rw [hmod_ne (.sr .d) (by decide) (by decide), hsr.1],
       by rw [hmod_ne (.sr .b) (by decide) (by decide), hsr.2]⟩,
      ⟨by change μ'.val (.inr (.inr ⟨v, .sl1 .d⟩)) = _
          rw [hbit_ne (.sl1 .d) (by cases kind <;> simp [lowerPortTargets])]; exact hsl1.1,
       by change μ'.val (.inr (.inr ⟨v, .sl1 .b⟩)) = _
          rw [hbit_ne (.sl1 .b) (by cases kind <;> simp [lowerPortTargets])]; exact hsl1.2⟩,
      bitPortSafe_congr_outside_raw hemb hsafe hframe,
      Or.inr (Or.inl ⟨by rw [hatv] at hu'; exact hu', hsw,
        by rw [hmod_ne .c (by decide) (by decide), hctu], ?_⟩)⟩, hframe⟩)
    cases kind with
    | f01 =>
      refine ⟨by rw [hoth (bitRing Φ v 1) (by simp [bitRing]) (by simp [bitRing])
            (by rw [hatv]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega), hkind.1],
        fun j hj2 hjL hje => ?_⟩
      rw [hoth (bitRing Φ v j) (by simp [bitRing]) (by simp [bitRing])
        (by rw [hatv]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
      exact hkind.2 j hj2 hjL hje
    | f10 =>
      refine ⟨by rw [hoth (bitL0 Φ v) (by simp [bitL0]) (by simp [bitL0])
            (by rw [hatv]; simp [bitL0, lowerPortTargets]), hkind.1],
        fun j hj2 hjL hje => ?_⟩
      rw [hoth (bitRing Φ v j) (by simp [bitRing]) (by simp [bitRing])
        (by rw [hatv]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
      exact hkind.2 j hj2 hjL hje
    | r0 =>
      intro b hb1 hb2; rw [hbit_ne b hb1]; exact hkind b hb1 hb2
    | r1 =>
      intro b hb1 hb2; rw [hbit_ne b hb1]; exact hkind b hb1 hb2
  · -- P2Tv
    rcases portP2_step_tv hemb hOut hsr hsl1 hsafe hu hEntA hCTu hkind hstep with hd | hact
    · exact Or.inl hd
    · exact Or.inr (Or.inl hact)
  · -- P2F10EvenWalk k
    subst hkf
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', _, hws, _, hoth⟩
    rcases bitRing_mem_outs (by omega) (by omega) hw_out with rfl | ⟨_, s', _, hpc⟩ | ⟨hodd, _⟩
    · by_cases hk2' : k = 2
      · -- k = 2: w = ring 1, μ (ring 1) = embR .c -> P2AtC with BitRest false
        subst hk2'
        have h1c : μ.val (bitRing Φ v 1) = .inr (.inl (embR .c)) := by rw [← hC1, μ.prop]
        have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
            (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
          intro x hxr hxb
          refine hoth x (hxb _) (hxb _) ?_
          rw [h1c]; exact hxr .c
        have hmod_ne : ∀ r : Raw4V, r ≠ .c →
            μ'.val (.inr (.inl (embR r))) = μ.val (.inr (.inl (embR r))) := by
          intro r hrc
          refine hoth _ (by simp [bitRing]) (by simp [bitRing]) ?_
          rw [h1c]
          exact fun h => hrc (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h)))
        have hsl1' : SinkAtRest (bitSl1 Φ v) μ' :=
          ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
                (by rw [h1c]; simp [bitSl1]), hsl1.1],
           by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
                (by rw [h1c]; simp [bitSl1]), hsl1.2]⟩
        refine Or.inr (Or.inl ⟨⟨by rw [hmod_ne .out (by decide), hOut],
          ⟨by rw [hmod_ne (.sr .d) (by decide), hsr.1], by rw [hmod_ne (.sr .b) (by decide), hsr.2]⟩,
          hsl1', bitPortSafe_congr_outside_raw hemb hsafe hframe,
          Or.inr (Or.inr (Or.inr ⟨?_, by rw [hmod_ne .ent (by decide), hEntA], ?_⟩))⟩, hframe⟩)
        · rw [h1c] at hu'; exact hu'
        · refine bitRest_of_false_pairs ?_ ?_ hsl1' ?_
          · rw [hoth (bitRing Φ v 0)
              (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
              (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
              (by rw [h1c]; simp [bitRing]), h0L]
          · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
              (by rw [h1c]; simp [bitL0]), hl0l1]
          · intro j hj1 hj2 hjo
            by_cases hj1' : j = 1
            · subst hj1'; exact hws
            · rw [hoth (bitRing Φ v j)
                (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
                (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
                (by rw [h1c]; simp [bitRing])]
              exact hgt j (by omega) hj2 hjo
      · -- k ≥ 4: w = ring (k - 1), μ (ring (k - 1)) = ring (k - 2) -> P2F10EvenWalk (k - 2)
        have hp : μ.val (bitRing Φ v (k - 1)) = bitRing Φ v (k - 2) := by
          have h1 := hlt (k - 2) (by omega) (by omega) (by omega)
          have h2 : k - 2 + 1 = k - 1 := by omega
          rw [h2] at h1; rw [← h1, μ.prop]
        have hframe : ∀ x : LowerCoreV Φ, (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
            (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
          intro x _ hxb
          refine hoth x (hxb _) (hxb _) ?_
          rw [hp]; exact hxb _
        have hmod : ∀ m : LowerModV (lowerCompileProg Φ), μ'.val (.inr (.inl m)) = μ.val (.inr (.inl m)) :=
          fun m => hoth _ (by simp [bitRing]) (by simp [bitRing]) (by rw [hp]; simp [bitRing])
        refine Or.inr (Or.inl ⟨⟨by rw [hmod, hOut],
          ⟨by rw [hmod, hsr.1], by rw [hmod, hsr.2]⟩,
          ⟨by rw [hoth (bitSl1 Φ v .d) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
                (by rw [hp]; simp [bitSl1, bitRing]), hsl1.1],
           by rw [hoth (bitSl1 Φ v .b) (by simp [bitSl1, bitRing]) (by simp [bitSl1, bitRing])
                (by rw [hp]; simp [bitSl1, bitRing]), hsl1.2]⟩,
          bitPortSafe_congr_mod hsafe hmod,
          Or.inr (Or.inr (Or.inl ⟨rfl, k - 2, by omega, by omega, by omega, ?_,
            by rw [hmod, hEntA], by rw [hmod, hC1], ?_, ?_, ?_, ?_⟩))⟩, hframe⟩)
        · rw [hp] at hu'; exact hu'
        · rw [hoth (bitL0 Φ v) (by simp [bitL0, bitRing]) (by simp [bitL0, bitRing])
            (by rw [hp]; simp [bitL0, bitRing]), hl0l1]
        · rw [hoth (bitRing Φ v 0)
            (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by rw [hp]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega), h0L]
        · intro j hj2 hjk hje
          rw [hoth (bitRing Φ v j)
            (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
            (by rw [hp]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
          exact hlt j hj2 (by omega) hje
        · intro j hjk hjL hjo
          by_cases hjeq : j = k - 1
          · subst hjeq
            have hkm : k - 1 + 1 = k := by omega
            rw [hkm]; exact hws
          · rw [hoth (bitRing Φ v j)
              (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
              (fun h => by have := bitRing_inj (by omega) (by omega) h; omega)
              (by rw [hp]; exact fun h => by have := bitRing_inj (by omega) (by omega) h; omega)]
            exact hgt j (by omega) hjL hjo
    · exact Or.inl (Or.inl (rawCTrapSafe_capture_from_bit
        (hsafe .r1 s' w hpc (Or.inl (by decide))) hu' hoth))
    · omega
  · -- P2AtC -> return to cO with Raw4Rest and BitRest (portOutVal kind)
    rcases htStep_unique_dest hu hstep with ⟨w, hw_out, _, _, hu', hsw, _, _, hoth⟩
    rw [hemb.2 .c] at hw_out
    simp only [raw4HTNode, HTNode.outs, optToList, List.append_nil, List.mem_singleton] at hw_out
    subst hw_out
    have hcO_ent : (Sum.inr (Sum.inl (embR .ent)) : LowerCoreV Φ) ≠ .inr (.inl cO) := by
      intro h
      have h1 : μ.val (.inr (.inl (embR .ent))) = μ.val (.inr (.inl cO)) := congrArg μ.val h
      rw [hEntA, ← hOut, μ.prop] at h1
      exact Raw4V.noConfusion (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h1)))
    have hcO_srd : (Sum.inr (Sum.inl (embR (.sr .d))) : LowerCoreV Φ) ≠ .inr (.inl cO) := by
      intro h
      have h1 : μ.val (.inr (.inl (embR (.sr .d)))) = μ.val (.inr (.inl cO)) := congrArg μ.val h
      rw [hsr.1, ← hOut, μ.prop] at h1
      exact Raw4V.noConfusion (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h1)))
    have hcO_srb : (Sum.inr (Sum.inl (embR (.sr .b))) : LowerCoreV Φ) ≠ .inr (.inl cO) := by
      intro h
      have h1 : μ.val (.inr (.inl (embR (.sr .b)))) = μ.val (.inr (.inl cO)) := congrArg μ.val h
      rw [hsr.2, ← hOut, μ.prop] at h1
      exact Raw4V.noConfusion (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h1)))
    have hframe : ∀ x : LowerCoreV Φ, x ≠ .inr (.inl cO) →
        (∀ r : Raw4V, x ≠ .inr (.inl (embR r))) →
        (∀ b : BitV (bitLen Φ v), x ≠ .inr (.inr ⟨v, b⟩)) → μ'.val x = μ.val x := by
      intro x hxcO hxr _
      refine hoth x (hxr .c) (hxr .out) ?_
      rw [hOut]; exact hxcO
    refine Or.inr (Or.inr ⟨by rw [hOut] at hu'; exact hu', ?_, ?_, hframe⟩)
    · refine ⟨?_, hsw, ?_, ?_⟩
      · rw [hoth _ (fun h => Raw4V.noConfusion (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Raw4V.noConfusion (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h))))
          (by rw [hOut]; exact hcO_ent), hEntA]
      · rw [hoth _ (fun h => Raw4V.noConfusion (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Raw4V.noConfusion (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h))))
          (by rw [hOut]; exact hcO_srd), hsr.1]
      · rw [hoth _ (fun h => Raw4V.noConfusion (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h))))
          (fun h => Raw4V.noConfusion (raw4Embedded_inj hemb (Sum.inl.inj (Sum.inr.inj h))))
          (by rw [hOut]; exact hcO_srb), hsr.2]
    · intro b
      rw [hoth _ (by simp) (by simp) (by rw [hOut]; simp)]
      exact hbr b

end Roommates.Convergence.ReachQBFLower
