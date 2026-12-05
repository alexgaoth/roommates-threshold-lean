/-
Reachability to a `k`-Stable Matching from a Given Start (PSPACE-Hardness for Fixed `k ≥ 2`):
Soundness Invariant (`Inv`, `inv_start`, `inv_unique_single`)

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module defines the soundness invariant `Inv Φ k` on matchings of `QBFV Φ k` and proves
`inv_start` and `inv_unique_single`. Together with `Convergence.ReachQBFSound`,
`Convergence.ReachQBFSoundAct`, and `Convergence.ReachQBFSoundEnd`, this proves that
reachability of a `k`-stable matching from `qbfStart Φ k` implies `Φ.eval = true`.

Facts not formalized in Lean:
1. Deciding truth of a quantified Boolean formula with a CNF matrix (`QBF.eval Φ = true`)
   is PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the instance `(qbfGraph Φ hk, qbfProfile Φ hk, qbfStart Φ k)`
   is built in polynomial time in the size of `Φ`.
3. Membership of reachability to a `k`-stable matching in PSPACE follows from a search using
   polynomial space (Savitch 1970); together with this upper bound (not formalized in Lean),
   the problem is PSPACE-complete.

Scope and limits:
- One fixed start matching `qbfStart Φ k`; this does not address the each-start question
  (`WeakConverges`, reachability from every acceptable start).
- Applies to each fixed (or unary) `k ≥ 2`; `k` given in binary is not covered (`card_QBFV_le`
  is linear in `k`), and no statement is made for `k = 1`, where reachability to a `1`-stable
  matching is polynomial-time solvable (Irving 1985; Gusfield and Irving 1989 §4.5.2;
  Diamantoudi, Miyagawa and Xue 2004).
- Incomplete preference lists (`qbfGraph Φ hk` is not `⊤`); complete lists are not formalized here.
- No constant bound on the maximum degree of `qbfGraph Φ hk` is proved (the `4 * (k - 1)`
  padding vertices are shared across core vertices).

Closest earlier work:
- V. Mirrokni and A. Skopalik, EC 2009 (arXiv:0902.0382): PSPACE-completeness of weak
  acyclicity (absence of non-singleton sink equilibria) for classes of succinctly represented
  games (weighted/player-specific congestion, anonymous, and many-to-one cardinal-utility
  two-sided market games under unilateral Nash dynamics).
- A. Fabrikant, C. Papadimitriou and K. Talwar, STOC 2004: complexity of pure Nash equilibria
  and dynamics in congestion games.
- M. Hoefer and L. Wagner, "Locally stable marriage with strict preferences", ICALP 2013
  (arXiv:1207.1265): NP-hardness and exponential path lengths for locally stable matching in
  a model with a visibility rule.
-/

import Convergence.ReachQBF

namespace Roommates.Convergence.ReachQBF

open Roommates
open Roommates.Complexity
open Roommates.Convergence

-- Section 1: Relational Semantics (`ModSound`), `ProgWellFormed`, and `evalSuffix`

/-- Sound relational semantics of a compiled program `M` on Boolean assignments. -/
def ModSound {n : ℕ} : Prog n → (Fin n → Bool) → (Fin n → Bool) → Prop
  | .noop, a, a' => a' = a
  | .fail, _, _ => False
  | .port v .r0 _, a, a' => a v = false ∧ a' = a
  | .port v .r1 _, a, a' => a v = true ∧ a' = a
  | .port v .f01 _, a, a' => a' = Function.update a v true
  | .port v .f10 _, a, a' => a' = Function.update a v false
  | .seq2 m0 m1, a, a' => ∃ a1, ModSound m0 a a1 ∧ ModSound m1 a1 a'
  | .choice m0 m1, a, a' => ModSound m0 a a' ∨ ModSound m1 a a'
  | .forallVar v _ _ body, a, a' =>
      a v = false ∧
      ∃ a1 a3, ModSound body a a1 ∧
               ModSound body (Function.update a1 v true) a3 ∧
               a' = Function.update a3 v false

/-- `NoFlip M w` holds when `M` contains no flip port (`f01`/`f10`) or `forallVar` on `w`. -/
def NoFlip {n : ℕ} : Prog n → Fin n → Prop
  | .noop, _ => True
  | .fail, _ => True
  | .port _ .r0 _, _ => True
  | .port _ .r1 _, _ => True
  | .port v .f01 _, w => v ≠ w
  | .port v .f10 _, w => v ≠ w
  | .seq2 m0 m1, w => NoFlip m0 w ∧ NoFlip m1 w
  | .choice m0 m1, w => NoFlip m0 w ∧ NoFlip m1 w
  | .forallVar v _ _ body, w => v ≠ w ∧ NoFlip body w

/-- Predicate `InForallVars M w`: variable `w` is bound by some `forallVar` inside `M`. -/
def InForallVars {n : ℕ} : Prog n → Fin n → Prop
  | .noop, _ => False
  | .fail, _ => False
  | .port _ _ _, _ => False
  | .seq2 m0 m1, w => InForallVars m0 w ∨ InForallVars m1 w
  | .choice m0 m1, w => InForallVars m0 w ∨ InForallVars m1 w
  | .forallVar v _ _ body, w => v = w ∨ InForallVars body w

/-- Well-formedness of port slots and `forallVar` scopes in a compiled program `M`. -/
def ProgWellFormed (Φ : QBF) : Prog Φ.qprefix.length → Prop
  | .noop => True
  | .fail => True
  | .port _ .f01 s => s = 0
  | .port _ .f10 s => s = 0
  | .port v .r0 s => ∃ hs : s < numReads Φ v, ((bitReads Φ v)[s]'hs).pol = false
  | .port v .r1 s => ∃ hs : s < numReads Φ v, ((bitReads Φ v)[s]'hs).pol = true
  | .seq2 m0 m1 => ProgWellFormed Φ m0 ∧ ProgWellFormed Φ m1
  | .choice m0 m1 => ProgWellFormed Φ m0 ∧ ProgWellFormed Φ m1
  | .forallVar v s0 s1 body =>
      (∃ h0 : s0 < numReads Φ v, ((bitReads Φ v)[s0]'h0).pol = false) ∧
      (∃ h1 : s1 < numReads Φ v, ((bitReads Φ v)[s1]'h1).pol = true) ∧
      NoFlip body v ∧ ProgWellFormed Φ body

/-- Semantic evaluation of the last `rem` quantifier levels of `Φ` given outer assignment `a`. -/
def evalSuffix (Φ : QBF) : (rem : ℕ) → rem ≤ Φ.qprefix.length → (Fin Φ.qprefix.length → Bool) → Bool
  | 0, _, a => evalMatrix a Φ.clauses
  | r + 1, hr, a =>
      let v : Fin Φ.qprefix.length := ⟨Φ.qprefix.length - (r + 1), by omega⟩
      match Φ.qprefix[v.val] with
      | .all => evalSuffix Φ r (by omega) (Function.update a v false) &&
                evalSuffix Φ r (by omega) (Function.update a v true)
      | .ex => evalSuffix Φ r (by omega) (Function.update a v false) ||
               evalSuffix Φ r (by omega) (Function.update a v true)

-- Section 2: Bit-Split Geometry and Local Gadget State Predicates

/-- Identifier of a port instance inside `compileProg Φ`. -/
structure PortId (Φ : QBF) where
  v : Fin Φ.qprefix.length
  kind : PortKind
  slot : ℕ
  deriving DecidableEq

/-- Bit-edge mode of an active or unwinding `PortCore`. -/
inductive BitExtMode where
  | inOnly | cOnly | both
  deriving DecidableEq, Repr

/-- Bit request emitted by an active or unwinding `PortCore`. -/
structure BitReq (Φ : QBF) where
  pid : PortId Φ
  mode : BitExtMode
  deriving DecidableEq

/-- Expected internal partner index in `BitSplit(a, b)` on an even cycle of length `L`. -/
def bitSplitMate (L a b i : ℕ) : ℕ :=
  let d := (i + L - a) % L
  let db := (b + L - a) % L
  if (d < db ∧ d % 2 = 1) ∨ (db < d ∧ d % 2 = 0) then (i + 1) % L
  else (i + L - 1) % L

theorem bitSplitMate_lt {L a b i : ℕ} (hL : 0 < L) : bitSplitMate L a b i < L := by
  unfold bitSplitMate; dsimp only; split_ifs <;> exact Nat.mod_lt _ hL

/-- Internal pairing of bit `v` split at opposite-parity endpoints `a_i, b_i`. -/
def BitSplit (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length) (a_i b_i : ℕ)
    (μ : Matching (QBFV Φ k)) : Prop :=
  let L := bitLen Φ v
  a_i < L ∧ b_i < L ∧ a_i % 2 ≠ b_i % 2 ∧
  ∀ idx : Fin L, idx.val ≠ a_i → idx.val ≠ b_i →
    μ.val (.inl (.bit ⟨v, idx⟩)) =
      .inl (.bit ⟨v, ⟨bitSplitMate L a_i b_i idx.val,
        bitSplitMate_lt (by simp [L, bitLen])⟩⟩)

/-- Linear-order and bit-value constraint on an open bit `(v, kind, slot, mode, a_i, b_i)`. -/
def BitOpenOrder (Φ : QBF) (req : BitReq Φ) (a_i b_i : ℕ)
    (a : Fin Φ.qprefix.length → Bool) : Prop :=
  let v := req.pid.v
  let r := numReads Φ v
  let L := bitLen Φ v
  let tv := portTvNat r req.pid.kind req.pid.slot
  let tu := portTuNat req.pid.kind req.pid.slot
  match req.mode with
  | .both =>
      a_i = tv ∧ b_i = tu ∧
      (req.pid.kind = .r0 → a v = false) ∧ (req.pid.kind = .r1 → a v = true)
  | .inOnly =>
      a_i = tv ∧
      match req.pid.kind with
      | .r0 => b_i < tv ∧ a v = false
      | .r1 => b_i < tv ∧ a v = true
      | .f01 => a_i = 0 ∧ b_i % 2 = 1
      | .f10 => a_i = L - 1 ∧ b_i % 2 = 0
  | .cOnly =>
      a_i = tu ∧
      match req.pid.kind with
      | .r0 => b_i = tv ∧ a v = false
      | .r1 => b_i = tv ∧ a v = true
      | .f01 => a_i = 1 ∧ b_i = 0
      | .f10 => a_i = 0 ∧ b_i % 2 = 1

/-- Resting state `(d, a), (b, c)` of a 4-vertex cycle (`SinkV`). -/
def SinkRest {Φ : QBF} {k : ℕ} (lift : SinkV → QBFV Φ k) (μ : Matching (QBFV Φ k)) : Prop :=
  μ.val (lift .d) = lift .a ∧ μ.val (lift .b) = lift .c

/-- One of the 3 cycling states `(d, entry)` of a 4-vertex cycle (`SinkV`) with one of `{a, b, c}` single at `τ`. -/
def SinkCyc {Φ : QBF} {k : ℕ} (entry : QBFV Φ k) (lift : SinkV → QBFV Φ k)
    (τ : QBFV Φ k) (μ : Matching (QBFV Φ k)) : Prop :=
  μ.val (lift .d) = entry ∧
  ((τ = lift .a ∧ μ.val (lift .a) = lift .a ∧ μ.val (lift .b) = lift .c) ∨
   (τ = lift .b ∧ μ.val (lift .b) = lift .b ∧ μ.val (lift .a) = lift .c) ∨
   (τ = lift .c ∧ μ.val (lift .c) = lift .c ∧ μ.val (lift .a) = lift .b))

/-- `Port` in its resting state. -/
def PortRestState {Φ : QBF} {k : ℕ} (lift : PortV → QBFV Φ k) (μ : Matching (QBFV Φ k)) : Prop :=
  ∀ u : PortV, μ.val (lift u) = lift (portRest u)

/-- `Port` in one of its 5 diverted states (`(c_, tu)` matched, single `τ` inside `{h, q, tq}`). -/
def PortDiv {Φ : QBF} {k : ℕ} (lift : PortV → QBFV Φ k) (tu τ : QBFV Φ k)
    (μ : Matching (QBFV Φ k)) : Prop :=
  μ.val (lift .ent) = lift .s ∧ μ.val (lift .x) = lift .inp ∧
  μ.val (lift .d) = lift .out ∧ μ.val (lift .c_) = tu ∧
  SinkRest (fun t => lift (.tin t)) μ ∧
  ((τ = lift .h ∧ μ.val (lift .h) = lift .h ∧ μ.val (lift .e) = lift .q ∧
      SinkRest (fun t => lift (.tq t)) μ) ∨
   (τ = lift .q ∧ μ.val (lift .q) = lift .q ∧ μ.val (lift .h) = lift .e ∧
      SinkRest (fun t => lift (.tq t)) μ) ∨
   (μ.val (lift .h) = lift .e ∧ SinkCyc (lift .q) (fun t => lift (.tq t)) τ μ))

/-- The 11 inner `PortCore` local configurations (15 states counting two 3-state cycles with no way out). -/
inductive PortCoreKind where
  | sSing | inSing | tinCyc | inBit | hSing | qSing | tqCyc | xSing | cBit | cSing | eSing
  deriving DecidableEq, Repr

/-- Bit request emitted by a `PortCoreKind` for port `pid`. -/
def PortCoreKind.bitReq {Φ : QBF} (pid : PortId Φ) : PortCoreKind → Option (BitReq Φ)
  | .sSing | .inSing | .tinCyc | .cSing | .eSing => none
  | .inBit => some ⟨pid, .inOnly⟩
  | .hSing | .qSing | .tqCyc | .xSing => some ⟨pid, .both⟩
  | .cBit => some ⟨pid, .cOnly⟩

/-- Matching geometry of the inner 7 vertices + `Tin`/`Tq` of a `Port` module. -/
def PortCoreGeom {Φ : QBF} {k : ℕ} (tv tu : QBFV Φ k) (lift : PortV → QBFV Φ k)
    (pk : PortCoreKind) (τ : QBFV Φ k) (μ : Matching (QBFV Φ k)) : Prop :=
  let tin := fun t => lift (.tin t)
  let tq := fun t => lift (.tq t)
  match pk with
  | .sSing => τ = lift .s ∧ μ.val (lift .s) = lift .s ∧ μ.val (lift .x) = lift .inp ∧
      μ.val (lift .h) = lift .c_ ∧ μ.val (lift .e) = lift .q ∧ SinkRest tin μ ∧ SinkRest tq μ
  | .inSing => τ = lift .inp ∧ μ.val (lift .inp) = lift .inp ∧ μ.val (lift .s) = lift .x ∧
      μ.val (lift .h) = lift .c_ ∧ μ.val (lift .e) = lift .q ∧ SinkRest tin μ ∧ SinkRest tq μ
  | .tinCyc => SinkCyc (lift .inp) tin τ μ ∧ μ.val (lift .s) = lift .x ∧
      μ.val (lift .h) = lift .c_ ∧ μ.val (lift .e) = lift .q ∧ SinkRest tq μ
  | .inBit => μ.val (lift .s) = lift .x ∧ μ.val (lift .inp) = tv ∧
      μ.val (lift .h) = lift .c_ ∧ μ.val (lift .e) = lift .q ∧ SinkRest tin μ ∧ SinkRest tq μ
  | .hSing => τ = lift .h ∧ μ.val (lift .h) = lift .h ∧ μ.val (lift .s) = lift .x ∧
      μ.val (lift .inp) = tv ∧ μ.val (lift .c_) = tu ∧ μ.val (lift .e) = lift .q ∧
      SinkRest tin μ ∧ SinkRest tq μ
  | .qSing => τ = lift .q ∧ μ.val (lift .q) = lift .q ∧ μ.val (lift .s) = lift .x ∧
      μ.val (lift .inp) = tv ∧ μ.val (lift .c_) = tu ∧ μ.val (lift .h) = lift .e ∧
      SinkRest tin μ ∧ SinkRest tq μ
  | .tqCyc => SinkCyc (lift .q) tq τ μ ∧ μ.val (lift .s) = lift .x ∧
      μ.val (lift .inp) = tv ∧ μ.val (lift .c_) = tu ∧ μ.val (lift .h) = lift .e ∧ SinkRest tin μ
  | .xSing => τ = lift .x ∧ μ.val (lift .x) = lift .x ∧ μ.val (lift .q) = lift .s ∧
      μ.val (lift .inp) = tv ∧ μ.val (lift .c_) = tu ∧ μ.val (lift .h) = lift .e ∧
      SinkRest tin μ ∧ SinkRest tq μ
  | .cBit => μ.val (lift .q) = lift .s ∧ μ.val (lift .x) = lift .inp ∧
      μ.val (lift .c_) = tu ∧ μ.val (lift .h) = lift .e ∧ SinkRest tin μ ∧ SinkRest tq μ
  | .cSing => τ = lift .c_ ∧ μ.val (lift .c_) = lift .c_ ∧ μ.val (lift .q) = lift .s ∧
      μ.val (lift .x) = lift .inp ∧ μ.val (lift .h) = lift .e ∧ SinkRest tin μ ∧ SinkRest tq μ
  | .eSing => τ = lift .e ∧ μ.val (lift .e) = lift .e ∧ μ.val (lift .q) = lift .s ∧
      μ.val (lift .x) = lift .inp ∧ μ.val (lift .h) = lift .c_ ∧ SinkRest tin μ ∧ SinkRest tq μ

/-- Semantic relation between `(a_in, a)` for an active `Port` in inner state `pk`. -/
def PortCoreSem {n : ℕ} (v : Fin n) (kind : PortKind) (pk : PortCoreKind)
    (a_in a : Fin n → Bool) : Prop :=
  match pk with
  | .sSing | .inSing | .tinCyc =>
      match kind with
      | .r0 | .r1 => a = a_in
      | .f01 | .f10 => ∀ w, w ≠ v → a w = a_in w
  | .inBit | .hSing | .qSing | .tqCyc | .xSing | .cBit =>
      match kind with
      | .r0 => a_in v = false ∧ a = a_in
      | .r1 => a_in v = true ∧ a = a_in
      | .f01 | .f10 => ∀ w, w ≠ v → a w = a_in w
  | .cSing | .eSing => ModSound (.port v kind 0) a_in a

/-- Quiet predicate for a single `Port` allowing diversion when `div = some ⟨v, kind, slot⟩`. -/
def PortQuietDiv (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (lift : PortV → QBFV Φ k) (div : Option (PortId Φ)) (τ : QBFV Φ k)
    (μ : Matching (QBFV Φ k)) : Prop :=
  if div = some ⟨v, kind, slot⟩ then PortDiv lift (portTu Φ k v kind slot) τ μ
  else PortRestState lift μ

/-- Recursive quiet predicate allowing at most one diverted port `div`. -/
def ModQuietDiv (Φ : QBF) (k : ℕ) : (M : Prog Φ.qprefix.length) →
    (ModV M → QBFV Φ k) → Option (PortId Φ) → (Fin Φ.qprefix.length → Bool) →
    QBFV Φ k → Matching (QBFV Φ k) → Prop
  | .noop, lift, _, _, _, μ => μ.val (lift NoopV.ent) = lift NoopV.out
  | .fail, lift, _, _, _, μ =>
      μ.val (lift FailV.ent) = lift FailV.inp ∧ μ.val (lift FailV.om) = lift FailV.out ∧
      SinkRest (fun t => lift (FailV.sink t)) μ
  | .port v kind slot, lift, div, _, τ, μ => PortQuietDiv Φ k v kind slot lift div τ μ
  | .seq2 m0 m1, lift, div, a, τ, μ =>
      μ.val (lift (.inl SeqV.ent)) = lift (.inl SeqV.p0) ∧
      μ.val (lift (.inl SeqV.m0)) = lift (.inl SeqV.p1) ∧
      μ.val (lift (.inl SeqV.m1)) = lift (.inl SeqV.p2) ∧
      ModQuietDiv Φ k m0 (fun z => lift (.inr (.inl z))) div a τ μ ∧
      ModQuietDiv Φ k m1 (fun z => lift (.inr (.inr z))) div a τ μ
  | .choice m0 m1, lift, div, a, τ, μ =>
      μ.val (lift (.inl ChoiceV.ent)) = lift (.inl ChoiceV.inp) ∧
      μ.val (lift (.inl ChoiceV.m)) = lift (.inl ChoiceV.out) ∧
      ModQuietDiv Φ k m0 (fun z => lift (.inr (.inl z))) div a τ μ ∧
      ModQuietDiv Φ k m1 (fun z => lift (.inr (.inr z))) div a τ μ
  | .forallVar v s0 s1 body, lift, div, a, τ, μ =>
      a v = false ∧
      μ.val (lift (.inl ForallV.ent)) = lift (.inl (ForallV.p 0)) ∧
      μ.val (lift (.inl (ForallV.m 0))) = lift (.inl (ForallV.p 1)) ∧
      μ.val (lift (.inl (ForallV.m 1))) = lift (.inl (ForallV.p 2)) ∧
      μ.val (lift (.inl (ForallV.m 2))) = lift (.inl (ForallV.p 3)) ∧
      μ.val (lift (.inl (ForallV.m 3))) = lift (.inl (ForallV.p 4)) ∧
      μ.val (lift (.inl ForallV.de)) = lift (.inl ForallV.di) ∧
      μ.val (lift (.inl ForallV.mbt)) = lift (.inl ForallV.be) ∧
      μ.val (lift (.inl ForallV.mb0)) = lift (.inl ForallV.o0) ∧
      μ.val (lift (.inl ForallV.mb1)) = lift (.inl ForallV.o1) ∧
      ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) div a τ μ ∧
      PortQuietDiv Φ k v .r0 s0 (fun pv => lift (.inr (.inr (0, pv)))) div τ μ ∧
      PortQuietDiv Φ k v .r1 s1 (fun pv => lift (.inr (.inr (1, pv)))) div τ μ ∧
      PortQuietDiv Φ k v .f01 0 (fun pv => lift (.inr (.inr (2, pv)))) div τ μ ∧
      PortQuietDiv Φ k v .f10 0 (fun pv => lift (.inr (.inr (3, pv)))) div τ μ

/-- Single-port returned state (caller matched to `ent`, `out` matched to `ret`). -/
def PortReturned {Φ : QBF} {k : ℕ} (v : Fin Φ.qprefix.length) (kind : PortKind)
    (caller ret : QBFV Φ k) (lift : PortV → QBFV Φ k)
    (a_in a : Fin Φ.qprefix.length → Bool) (μ : Matching (QBFV Φ k)) : Prop :=
  ModSound (.port v kind 0) a_in a ∧
  μ.val (lift .ent) = caller ∧ μ.val (lift .out) = ret ∧
  μ.val (lift .d) = lift .e ∧ μ.val (lift .q) = lift .s ∧
  μ.val (lift .x) = lift .inp ∧ μ.val (lift .h) = lift .c_ ∧
  SinkRest (fun t => lift (.tin t)) μ ∧ SinkRest (fun t => lift (.tq t)) μ

/-- Module `M` in its unique returned state (`(ent, caller)`, `(out, ret)`, `ModSound M a_in a`). -/
def ModReturned (Φ : QBF) (k : ℕ) : (M : Prog Φ.qprefix.length) →
    QBFV Φ k → QBFV Φ k → (ModV M → QBFV Φ k) →
    (Fin Φ.qprefix.length → Bool) → (Fin Φ.qprefix.length → Bool) →
    Matching (QBFV Φ k) → Prop
  | .noop, caller, ret, lift, a_in, a, μ =>
      ModSound .noop a_in a ∧ μ.val (lift NoopV.ent) = caller ∧ μ.val (lift NoopV.out) = ret
  | .fail, _, _, _, _, _, _ => False
  | .port v kind _, caller, ret, lift, a_in, a, μ =>
      PortReturned v kind caller ret lift a_in a μ
  | .seq2 m0 m1, caller, ret, lift, a_in, a, μ =>
      ModSound (.seq2 m0 m1) a_in a ∧
      μ.val (lift (.inl SeqV.ent)) = caller ∧ μ.val (lift (.inl SeqV.p2)) = ret ∧
      μ.val (lift (.inl SeqV.m0)) = lift (.inl SeqV.p0) ∧
      μ.val (lift (.inl SeqV.m1)) = lift (.inl SeqV.p1) ∧
      ModQuietDiv Φ k m0 (fun z => lift (.inr (.inl z))) none a (.inl (.root .src)) μ ∧
      ModQuietDiv Φ k m1 (fun z => lift (.inr (.inr z))) none a (.inl (.root .src)) μ
  | .choice m0 m1, caller, ret, lift, a_in, a, μ =>
      ModSound (.choice m0 m1) a_in a ∧
      μ.val (lift (.inl ChoiceV.ent)) = caller ∧ μ.val (lift (.inl ChoiceV.out)) = ret ∧
      μ.val (lift (.inl ChoiceV.inp)) = lift (.inl ChoiceV.m) ∧
      ModQuietDiv Φ k m0 (fun z => lift (.inr (.inl z))) none a (.inl (.root .src)) μ ∧
      ModQuietDiv Φ k m1 (fun z => lift (.inr (.inr z))) none a (.inl (.root .src)) μ
  | .forallVar v s0 s1 body, caller, ret, lift, a_in, a, μ =>
      ModSound (.forallVar v s0 s1 body) a_in a ∧ a v = false ∧
      μ.val (lift (.inl ForallV.ent)) = caller ∧ μ.val (lift (.inl (ForallV.p 4))) = ret ∧
      μ.val (lift (.inl (ForallV.m 0))) = lift (.inl (ForallV.p 0)) ∧
      μ.val (lift (.inl (ForallV.m 1))) = lift (.inl (ForallV.p 1)) ∧
      μ.val (lift (.inl (ForallV.m 2))) = lift (.inl (ForallV.p 2)) ∧
      μ.val (lift (.inl (ForallV.m 3))) = lift (.inl (ForallV.p 3)) ∧
      μ.val (lift (.inl ForallV.de)) = lift (.inl ForallV.di) ∧
      μ.val (lift (.inl ForallV.mbt)) = lift (.inl ForallV.be) ∧
      μ.val (lift (.inl ForallV.mb0)) = lift (.inl ForallV.o0) ∧
      μ.val (lift (.inl ForallV.mb1)) = lift (.inl ForallV.o1) ∧
      ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) none a (.inl (.root .src)) μ ∧
      PortRestState (fun pv => lift (.inr (.inr (0, pv)))) μ ∧
      PortRestState (fun pv => lift (.inr (.inr (1, pv)))) μ ∧
      PortRestState (fun pv => lift (.inr (.inr (2, pv)))) μ ∧
      PortRestState (fun pv => lift (.inr (.inr (3, pv)))) μ

/-- `Forall` dispatcher `D` in its resting state. -/
def ForallDispRest {Φ : QBF} {k : ℕ} (lift : ForallV → QBFV Φ k) (μ : Matching (QBFV Φ k)) : Prop :=
  μ.val (lift .de) = lift .di ∧ μ.val (lift .mbt) = lift .be ∧
  μ.val (lift .mb0) = lift .o0 ∧ μ.val (lift .mb1) = lift .o1

/-- Single-port unwind state (`(out, ret)` matched). -/
def PortUnwind (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (ret : QBFV Φ k) (lift : PortV → QBFV Φ k) (div : Option (PortId Φ))
    (a_in a : Fin Φ.qprefix.length → Bool) (br : Option (BitReq Φ)) (τ : QBFV Φ k)
    (μ : Matching (QBFV Φ k)) : Prop :=
  ModSound (.port v kind slot) a_in a ∧ μ.val (lift .out) = ret ∧
  ((div = none ∧ br = none ∧ τ = lift .ent ∧ μ.val (lift .ent) = lift .ent ∧
      μ.val (lift .d) = lift .e ∧ μ.val (lift .q) = lift .s ∧
      μ.val (lift .x) = lift .inp ∧ μ.val (lift .h) = lift .c_ ∧
      SinkRest (fun t => lift (.tin t)) μ ∧ SinkRest (fun t => lift (.tq t)) μ) ∨
   (div = none ∧ br = none ∧ τ = lift .d ∧ μ.val (lift .d) = lift .d ∧
      μ.val (lift .ent) = lift .s ∧ μ.val (lift .x) = lift .inp ∧
      μ.val (lift .h) = lift .c_ ∧ μ.val (lift .e) = lift .q ∧
      SinkRest (fun t => lift (.tin t)) μ ∧ SinkRest (fun t => lift (.tq t)) μ) ∨
   (μ.val (lift .d) = lift .ent ∧ ∃ pk : PortCoreKind,
      PortCoreGeom (portTv Φ k v kind slot) (portTu Φ k v kind slot) lift pk τ μ ∧
      br = pk.bitReq ⟨v, kind, slot⟩ ∧ (br = none → div = none)))

/-- Module `M` in its unwinding state (`(out, ret)` matched). -/
def ModUnwind (Φ : QBF) (k : ℕ) : (M : Prog Φ.qprefix.length) →
    QBFV Φ k → (ModV M → QBFV Φ k) → Option (PortId Φ) →
    (Fin Φ.qprefix.length → Bool) → (Fin Φ.qprefix.length → Bool) →
    Option (BitReq Φ) → QBFV Φ k → Matching (QBFV Φ k) → Prop
  | .noop, ret, lift, div, a_in, a, br, τ, μ =>
      div = none ∧ br = none ∧ ModSound .noop a_in a ∧
      τ = lift NoopV.ent ∧ μ.val (lift NoopV.ent) = lift NoopV.ent ∧
      μ.val (lift NoopV.out) = ret
  | .fail, _, _, _, _, _, _, _, _ => False
  | .port v kind slot, ret, lift, div, a_in, a, br, τ, μ =>
      PortUnwind Φ k v kind slot ret lift div a_in a br τ μ
  | .seq2 m0 m1, ret, lift, div, a_in, a, br, τ, μ =>
      let L (s : SeqV) := lift (.inl s)
      div = none ∧ br = none ∧ ModSound (.seq2 m0 m1) a_in a ∧ μ.val (L .p2) = ret ∧
      ModQuietDiv Φ k m0 (fun z => lift (.inr (.inl z))) none a τ μ ∧
      ModQuietDiv Φ k m1 (fun z => lift (.inr (.inr z))) none a τ μ ∧
      ((τ = L .ent ∧ μ.val (L .ent) = L .ent ∧ μ.val (L .m0) = L .p0 ∧ μ.val (L .m1) = L .p1) ∨
       (τ = L .m0 ∧ μ.val (L .m0) = L .m0 ∧ μ.val (L .ent) = L .p0 ∧ μ.val (L .m1) = L .p1) ∨
       (τ = L .m1 ∧ μ.val (L .m1) = L .m1 ∧ μ.val (L .ent) = L .p0 ∧ μ.val (L .m0) = L .p1))
  | .choice m0 m1, ret, lift, div, a_in, a, br, τ, μ =>
      let L (c : ChoiceV) := lift (.inl c)
      div = none ∧ br = none ∧ ModSound (.choice m0 m1) a_in a ∧ μ.val (L .out) = ret ∧
      ModQuietDiv Φ k m0 (fun z => lift (.inr (.inl z))) none a τ μ ∧
      ModQuietDiv Φ k m1 (fun z => lift (.inr (.inr z))) none a τ μ ∧
      ((τ = L .ent ∧ μ.val (L .ent) = L .ent ∧ μ.val (L .inp) = L .m) ∨
       (τ = L .m ∧ μ.val (L .m) = L .m ∧ μ.val (L .ent) = L .inp))
  | .forallVar v s0 s1 body, ret, lift, div, a_in, a, br, τ, μ =>
      let L (f : ForallV) := lift (.inl f)
      div = none ∧ br = none ∧ ModSound (.forallVar v s0 s1 body) a_in a ∧ a v = false ∧
      μ.val (L (.p 4)) = ret ∧ ForallDispRest L μ ∧
      ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) none a τ μ ∧
      PortRestState (fun pv => lift (.inr (.inr (0, pv)))) μ ∧
      PortRestState (fun pv => lift (.inr (.inr (1, pv)))) μ ∧
      PortRestState (fun pv => lift (.inr (.inr (2, pv)))) μ ∧
      PortRestState (fun pv => lift (.inr (.inr (3, pv)))) μ ∧
      ((τ = L .ent ∧ μ.val (L .ent) = L .ent ∧ μ.val (L (.m 0)) = L (.p 0) ∧
          μ.val (L (.m 1)) = L (.p 1) ∧ μ.val (L (.m 2)) = L (.p 2) ∧ μ.val (L (.m 3)) = L (.p 3)) ∨
       (τ = L (.m 0) ∧ μ.val (L (.m 0)) = L (.m 0) ∧ μ.val (L .ent) = L (.p 0) ∧
          μ.val (L (.m 1)) = L (.p 1) ∧ μ.val (L (.m 2)) = L (.p 2) ∧ μ.val (L (.m 3)) = L (.p 3)) ∨
       (τ = L (.m 1) ∧ μ.val (L (.m 1)) = L (.m 1) ∧ μ.val (L .ent) = L (.p 0) ∧
          μ.val (L (.m 0)) = L (.p 1) ∧ μ.val (L (.m 2)) = L (.p 2) ∧ μ.val (L (.m 3)) = L (.p 3)) ∨
       (τ = L (.m 2) ∧ μ.val (L (.m 2)) = L (.m 2) ∧ μ.val (L .ent) = L (.p 0) ∧
          μ.val (L (.m 0)) = L (.p 1) ∧ μ.val (L (.m 1)) = L (.p 2) ∧ μ.val (L (.m 3)) = L (.p 3)) ∨
       (τ = L (.m 3) ∧ μ.val (L (.m 3)) = L (.m 3) ∧ μ.val (L .ent) = L (.p 0) ∧
          μ.val (L (.m 0)) = L (.p 1) ∧ μ.val (L (.m 1)) = L (.p 2) ∧ μ.val (L (.m 2)) = L (.p 3)))

/-- Single-port active state (`(ent, caller)` matched). -/
def PortActive (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (caller : QBFV Φ k) (lift : PortV → QBFV Φ k) (div : Option (PortId Φ))
    (a_in a : Fin Φ.qprefix.length → Bool) (br : Option (BitReq Φ)) (τ : QBFV Φ k)
    (μ : Matching (QBFV Φ k)) : Prop :=
  μ.val (lift .ent) = caller ∧
  ((div = none ∧ br = none ∧ ModSound (.port v kind slot) a_in a ∧
      τ = lift .out ∧ μ.val (lift .out) = lift .out ∧
      μ.val (lift .d) = lift .e ∧ μ.val (lift .q) = lift .s ∧
      μ.val (lift .x) = lift .inp ∧ μ.val (lift .h) = lift .c_ ∧
      SinkRest (fun t => lift (.tin t)) μ ∧ SinkRest (fun t => lift (.tq t)) μ) ∨
   (μ.val (lift .d) = lift .out ∧ ∃ pk : PortCoreKind,
      PortCoreGeom (portTv Φ k v kind slot) (portTu Φ k v kind slot) lift pk τ μ ∧
      PortCoreSem v kind pk a_in a ∧
      br = pk.bitReq ⟨v, kind, slot⟩ ∧ (br = none → div = none)))

/-- One dispatcher stage (Stage 0 with `val = false` or Stage 2 with `val = true`) of `Forall`. -/
def ForallDispStage (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length)
    (s0 s1 : ℕ) (body : Prog Φ.qprefix.length)
    (lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k)
    (val : Bool) (pc mc pr mbm om mbo oo : ForallV)
    (im io : Fin 4) (kmain kother : PortKind) (smain sother : ℕ)
    (div : Option (PortId Φ)) (a_stage a : Fin Φ.qprefix.length → Bool)
    (br : Option (BitReq Φ)) (τ : QBFV Φ k) (μ : Matching (QBFV Φ k))
    (bodyActive : Prop) : Prop :=
  let L (f : ForallV) := lift (.inl f)
  let B := fun z => lift (.inr (.inl z))
  let P (i : Fin 4) (pv : PortV) := lift (.inr (.inr (i, pv)))
  let be := B (ModV.ent body)
  let bo := B (ModV.out body)
  let qBody (d : Option (PortId Φ)) := ModQuietDiv Φ k body B d a τ μ
  let qP (i : Fin 4) (kd : PortKind) (sl : ℕ) (d : Option (PortId Φ)) :=
    PortQuietDiv Φ k v kd sl (P i) d τ μ
  let qF01 := qP 2 .f01 0 div
  let qF10 := qP 3 .f10 0 div
  let qAll (d : Option (PortId Φ)) :=
    qBody d ∧ qP 0 .r0 s0 d ∧ qP 1 .r1 s1 d ∧ qP 2 .f01 0 d ∧ qP 3 .f10 0 d
  a v = val ∧ qF01 ∧ qF10 ∧
  ((μ.val (L mc) = L pr ∧ μ.val (L .de) = L pc ∧
    ((div = none ∧ br = none ∧ a = a_stage ∧ τ = L .di ∧ μ.val (L .di) = L .di ∧
        μ.val (L .mbt) = L .be ∧ μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧ qAll none) ∨
     (μ.val (L .di) = be ∧ μ.val (L .mbt) = L .be ∧ μ.val (L .mb0) = L .o0 ∧
        μ.val (L .mb1) = L .o1 ∧ qP 0 .r0 s0 div ∧ qP 1 .r1 s1 div ∧ bodyActive) ∨
     (div = none ∧ br = none ∧ τ = L .mbt ∧ μ.val (L .mbt) = L .mbt ∧
        μ.val (L .di) = be ∧ μ.val (L .be) = bo ∧ μ.val (L .mb0) = L .o0 ∧
        μ.val (L .mb1) = L .o1 ∧ ModReturned Φ k body (L .di) (L .be) B a_stage a μ ∧
        qP 0 .r0 s0 none ∧ qP 1 .r1 s1 none) ∨
     (μ.val (L .di) = L .mbt ∧ μ.val (L .be) = bo ∧ μ.val (L .mb0) = L .o0 ∧
        μ.val (L .mb1) = L .o1 ∧ ModUnwind Φ k body (L .be) B div a_stage a br τ μ ∧
        qP 0 .r0 s0 div ∧ qP 1 .r1 s1 div) ∨
     (div = none ∧ br = none ∧ τ = L .be ∧ μ.val (L .be) = L .be ∧
        μ.val (L .di) = L .mbt ∧ μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧
        ModSound body a_stage a ∧ qAll none) ∨
     (μ.val (L .di) = L .mbt ∧ μ.val (L .be) = P im .ent ∧
        μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧ ModSound body a_stage a ∧
        qBody div ∧ qP io kother sother div ∧
        PortActive Φ k v kmain smain (L .be) (P im) div a a br τ μ) ∨
     (μ.val (L .di) = L .mbt ∧ μ.val (L .be) = P io .ent ∧
        μ.val (L .mb0) = L .o0 ∧ μ.val (L .mb1) = L .o1 ∧ ModSound body a_stage a ∧
        qBody div ∧ qP im kmain smain div ∧
        PortActive Φ k v kother sother (L .be) (P io) div a a br τ μ) ∨
     (div = none ∧ br = none ∧ τ = L mbm ∧ μ.val (L mbm) = L mbm ∧
        μ.val (L .di) = L .mbt ∧ μ.val (L .be) = P im .ent ∧ μ.val (L om) = P im .out ∧
        μ.val (L mbo) = L oo ∧ ModSound body a_stage a ∧
        PortReturned v kmain (L .be) (L om) (P im) a a μ ∧
        qBody none ∧ qP io kother sother none) ∨
     (μ.val (L .di) = L .mbt ∧ μ.val (L .be) = L mbm ∧ μ.val (L om) = P im .out ∧
        μ.val (L mbo) = L oo ∧ ModSound body a_stage a ∧
        PortUnwind Φ k v kmain smain (L om) (P im) div a a br τ μ ∧
        qBody div ∧ qP io kother sother div) ∨
     (div = none ∧ br = none ∧ τ = L om ∧ μ.val (L om) = L om ∧
        μ.val (L .di) = L .mbt ∧ μ.val (L .be) = L mbm ∧ μ.val (L mbo) = L oo ∧
        ModSound body a_stage a ∧ qAll none))) ∨
   (div = none ∧ br = none ∧ ModSound body a_stage a ∧
    μ.val (L om) = L pr ∧ μ.val (L mbo) = L oo ∧ qAll none ∧
    ((τ = L mc ∧ μ.val (L mc) = L mc ∧ μ.val (L .de) = L pc ∧
        μ.val (L .di) = L .mbt ∧ μ.val (L .be) = L mbm) ∨
     (τ = L .de ∧ μ.val (L .de) = L .de ∧ μ.val (L mc) = L pc ∧
        μ.val (L .di) = L .mbt ∧ μ.val (L .be) = L mbm) ∨
     (τ = L .mbt ∧ μ.val (L .mbt) = L .mbt ∧ μ.val (L mc) = L pc ∧
        μ.val (L .de) = L .di ∧ μ.val (L .be) = L mbm) ∨
     (τ = L mbm ∧ μ.val (L mbm) = L mbm ∧ μ.val (L mc) = L pc ∧
        μ.val (L .de) = L .di ∧ μ.val (L .mbt) = L .be))))

/-- Module `M` in its active state (`(ent, caller)` matched). -/
def ModActive (Φ : QBF) (k : ℕ) : (M : Prog Φ.qprefix.length) →
    QBFV Φ k → QBFV Φ k → (ModV M → QBFV Φ k) → Option (PortId Φ) →
    (Fin Φ.qprefix.length → Bool) → (Fin Φ.qprefix.length → Bool) →
    Option (BitReq Φ) → QBFV Φ k → Matching (QBFV Φ k) → Prop
  | .noop, caller, _, lift, div, a_in, a, br, τ, μ =>
      div = none ∧ br = none ∧ a = a_in ∧ μ.val (lift NoopV.ent) = caller ∧
      τ = lift NoopV.out ∧ μ.val (lift NoopV.out) = lift NoopV.out
  | .fail, caller, _, lift, div, _, _, br, τ, μ =>
      div = none ∧ br = none ∧ μ.val (lift FailV.ent) = caller ∧
      μ.val (lift FailV.om) = lift FailV.out ∧
      ((τ = lift FailV.inp ∧ μ.val (lift FailV.inp) = lift FailV.inp ∧
          SinkRest (fun t => lift (FailV.sink t)) μ) ∨
       SinkCyc (lift FailV.inp) (fun t => lift (FailV.sink t)) τ μ)
  | .port v kind slot, caller, _, lift, div, a_in, a, br, τ, μ =>
      PortActive Φ k v kind slot caller lift div a_in a br τ μ
  | .seq2 m0 m1, caller, _, lift, div, a_in, a, br, τ, μ =>
      let L (s : SeqV) := lift (.inl s)
      let L0 := fun z => lift (.inr (.inl z))
      let L1 := fun z => lift (.inr (.inr z))
      let e0 := L0 (ModV.ent m0); let o0 := L0 (ModV.out m0)
      let e1 := L1 (ModV.ent m1); let o1 := L1 (ModV.out m1)
      μ.val (L .ent) = caller ∧
      ((div = none ∧ br = none ∧ a = a_in ∧ τ = L .p0 ∧ μ.val (L .p0) = L .p0 ∧
          μ.val (L .m0) = L .p1 ∧ μ.val (L .m1) = L .p2 ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ) ∨
       (μ.val (L .p0) = e0 ∧ μ.val (L .m0) = L .p1 ∧ μ.val (L .m1) = L .p2 ∧
          ModActive Φ k m0 (L .p0) (L .p1) L0 div a_in a br τ μ ∧
          ModQuietDiv Φ k m1 L1 div a τ μ) ∨
       (div = none ∧ br = none ∧ τ = L .m0 ∧ μ.val (L .m0) = L .m0 ∧
          μ.val (L .p0) = e0 ∧ μ.val (L .p1) = o0 ∧ μ.val (L .m1) = L .p2 ∧
          ModReturned Φ k m0 (L .p0) (L .p1) L0 a_in a μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ) ∨
       (μ.val (L .m0) = L .p0 ∧ μ.val (L .p1) = o0 ∧ μ.val (L .m1) = L .p2 ∧
          ModUnwind Φ k m0 (L .p1) L0 div a_in a br τ μ ∧ ModQuietDiv Φ k m1 L1 div a τ μ) ∨
       (div = none ∧ br = none ∧ ModSound m0 a_in a ∧ τ = L .p1 ∧ μ.val (L .p1) = L .p1 ∧
          μ.val (L .m0) = L .p0 ∧ μ.val (L .m1) = L .p2 ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ) ∨
       (μ.val (L .m0) = L .p0 ∧ μ.val (L .p1) = e1 ∧ μ.val (L .m1) = L .p2 ∧
          ModQuietDiv Φ k m0 L0 div a τ μ ∧
          ∃ a1, ModSound m0 a_in a1 ∧ ModActive Φ k m1 (L .p1) (L .p2) L1 div a1 a br τ μ) ∨
       (div = none ∧ br = none ∧ τ = L .m1 ∧ μ.val (L .m1) = L .m1 ∧
          μ.val (L .m0) = L .p0 ∧ μ.val (L .p1) = e1 ∧ μ.val (L .p2) = o1 ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧
          ∃ a1, ModSound m0 a_in a1 ∧ ModReturned Φ k m1 (L .p1) (L .p2) L1 a1 a μ) ∨
       (μ.val (L .m0) = L .p0 ∧ μ.val (L .m1) = L .p1 ∧ μ.val (L .p2) = o1 ∧
          ModQuietDiv Φ k m0 L0 div a τ μ ∧
          ∃ a1, ModSound m0 a_in a1 ∧ ModUnwind Φ k m1 (L .p2) L1 div a1 a br τ μ) ∨
       (div = none ∧ br = none ∧ ModSound (.seq2 m0 m1) a_in a ∧ τ = L .p2 ∧
          μ.val (L .p2) = L .p2 ∧ μ.val (L .m0) = L .p0 ∧ μ.val (L .m1) = L .p1 ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ))
  | .choice m0 m1, caller, _, lift, div, a_in, a, br, τ, μ =>
      let L (c : ChoiceV) := lift (.inl c)
      let L0 := fun z => lift (.inr (.inl z))
      let L1 := fun z => lift (.inr (.inr z))
      let e0 := L0 (ModV.ent m0); let o0 := L0 (ModV.out m0)
      let e1 := L1 (ModV.ent m1); let o1 := L1 (ModV.out m1)
      μ.val (L .ent) = caller ∧
      ((div = none ∧ br = none ∧ a = a_in ∧ τ = L .inp ∧ μ.val (L .inp) = L .inp ∧
          μ.val (L .m) = L .out ∧ ModQuietDiv Φ k m0 L0 none a τ μ ∧
          ModQuietDiv Φ k m1 L1 none a τ μ) ∨
       (μ.val (L .inp) = e0 ∧ μ.val (L .m) = L .out ∧
          ModActive Φ k m0 (L .inp) (L .out) L0 div a_in a br τ μ ∧
          ModQuietDiv Φ k m1 L1 div a τ μ) ∨
       (div = none ∧ br = none ∧ τ = L .m ∧ μ.val (L .m) = L .m ∧
          μ.val (L .inp) = e0 ∧ μ.val (L .out) = o0 ∧
          ModReturned Φ k m0 (L .inp) (L .out) L0 a_in a μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ) ∨
       (μ.val (L .inp) = L .m ∧ μ.val (L .out) = o0 ∧
          ModUnwind Φ k m0 (L .out) L0 div a_in a br τ μ ∧ ModQuietDiv Φ k m1 L1 div a τ μ) ∨
       (μ.val (L .inp) = e1 ∧ μ.val (L .m) = L .out ∧
          ModActive Φ k m1 (L .inp) (L .out) L1 div a_in a br τ μ ∧
          ModQuietDiv Φ k m0 L0 div a τ μ) ∨
       (div = none ∧ br = none ∧ τ = L .m ∧ μ.val (L .m) = L .m ∧
          μ.val (L .inp) = e1 ∧ μ.val (L .out) = o1 ∧
          ModReturned Φ k m1 (L .inp) (L .out) L1 a_in a μ ∧ ModQuietDiv Φ k m0 L0 none a τ μ) ∨
       (μ.val (L .inp) = L .m ∧ μ.val (L .out) = o1 ∧
          ModUnwind Φ k m1 (L .out) L1 div a_in a br τ μ ∧ ModQuietDiv Φ k m0 L0 div a τ μ) ∨
       (div = none ∧ br = none ∧ ModSound (.choice m0 m1) a_in a ∧ τ = L .out ∧
          μ.val (L .out) = L .out ∧ μ.val (L .inp) = L .m ∧
          ModQuietDiv Φ k m0 L0 none a τ μ ∧ ModQuietDiv Φ k m1 L1 none a τ μ))
  | .forallVar v s0 s1 body, caller, _, lift, div, a_in, a, br, τ, μ =>
      let L (f : ForallV) := lift (.inl f)
      let B := fun z => lift (.inr (.inl z))
      let P (i : Fin 4) (pv : PortV) := lift (.inr (.inr (i, pv)))
      let qBody (d : Option (PortId Φ)) := ModQuietDiv Φ k body B d a τ μ
      let qP (i : Fin 4) (kd : PortKind) (sl : ℕ) (d : Option (PortId Φ)) :=
        PortQuietDiv Φ k v kd sl (P i) d τ μ
      let qAll (d : Option (PortId Φ)) :=
        qBody d ∧ qP 0 .r0 s0 d ∧ qP 1 .r1 s1 d ∧ qP 2 .f01 0 d ∧ qP 3 .f10 0 d
      μ.val (L .ent) = caller ∧ a_in v = false ∧
      ((div = none ∧ br = none ∧ a = a_in ∧ τ = L (.p 0) ∧ μ.val (L (.p 0)) = L (.p 0) ∧
          ForallDispRest L μ ∧ μ.val (L (.m 0)) = L (.p 1) ∧ μ.val (L (.m 1)) = L (.p 2) ∧
          μ.val (L (.m 2)) = L (.p 3) ∧ μ.val (L (.m 3)) = L (.p 4) ∧ qAll none) ∨
       (μ.val (L (.m 1)) = L (.p 2) ∧ μ.val (L (.m 2)) = L (.p 3) ∧ μ.val (L (.m 3)) = L (.p 4) ∧
          ForallDispStage Φ k v s0 s1 body lift false (.p 0) (.m 0) (.p 1) .mb0 .o0 .mb1 .o1
            0 1 .r0 .r1 s0 s1 div a_in a br τ μ
            (ModActive Φ k body (L .di) (L .be) B div a_in a br τ μ)) ∨
       (ForallDispRest L μ ∧ μ.val (L (.m 0)) = L (.p 0) ∧ μ.val (L (.m 2)) = L (.p 3) ∧
          μ.val (L (.m 3)) = L (.p 4) ∧
          ∃ a1, ModSound body a_in a1 ∧ a1 v = false ∧
          ((div = none ∧ br = none ∧ a = a1 ∧ τ = L (.p 1) ∧ μ.val (L (.p 1)) = L (.p 1) ∧
              μ.val (L (.m 1)) = L (.p 2) ∧ qAll none) ∨
           (μ.val (L (.p 1)) = P 2 .ent ∧ μ.val (L (.m 1)) = L (.p 2) ∧
              qBody div ∧ qP 0 .r0 s0 div ∧ qP 1 .r1 s1 div ∧ qP 3 .f10 0 div ∧
              PortActive Φ k v .f01 0 (L (.p 1)) (P 2) div a1 a br τ μ) ∨
           (div = none ∧ br = none ∧ τ = L (.m 1) ∧ μ.val (L (.m 1)) = L (.m 1) ∧
              μ.val (L (.p 1)) = P 2 .ent ∧ μ.val (L (.p 2)) = P 2 .out ∧
              qBody none ∧ qP 0 .r0 s0 none ∧ qP 1 .r1 s1 none ∧ qP 3 .f10 0 none ∧
              PortReturned v .f01 (L (.p 1)) (L (.p 2)) (P 2) a1 a μ) ∨
           (μ.val (L (.m 1)) = L (.p 1) ∧ μ.val (L (.p 2)) = P 2 .out ∧
              qBody div ∧ qP 0 .r0 s0 div ∧ qP 1 .r1 s1 div ∧ qP 3 .f10 0 div ∧
              PortUnwind Φ k v .f01 0 (L (.p 2)) (P 2) div a1 a br τ μ) ∨
           (div = none ∧ br = none ∧ a = Function.update a1 v true ∧ τ = L (.p 2) ∧
              μ.val (L (.p 2)) = L (.p 2) ∧ μ.val (L (.m 1)) = L (.p 1) ∧ qAll none))) ∨
       (μ.val (L (.m 0)) = L (.p 0) ∧ μ.val (L (.m 1)) = L (.p 1) ∧ μ.val (L (.m 3)) = L (.p 4) ∧
          ∃ a1, ModSound body a_in a1 ∧ a1 v = false ∧
          ForallDispStage Φ k v s0 s1 body lift true (.p 2) (.m 2) (.p 3) .mb1 .o1 .mb0 .o0
            1 0 .r1 .r0 s1 s0 div (Function.update a1 v true) a br τ μ
            (ModActive Φ k body (L .di) (L .be) B div (Function.update a1 v true) a br τ μ)) ∨
       (ForallDispRest L μ ∧ μ.val (L (.m 0)) = L (.p 0) ∧ μ.val (L (.m 1)) = L (.p 1) ∧
          μ.val (L (.m 2)) = L (.p 2) ∧
          ∃ a1 a3, ModSound body a_in a1 ∧ a1 v = false ∧
          ModSound body (Function.update a1 v true) a3 ∧ a3 v = true ∧
          ((div = none ∧ br = none ∧ a = a3 ∧ τ = L (.p 3) ∧ μ.val (L (.p 3)) = L (.p 3) ∧
              μ.val (L (.m 3)) = L (.p 4) ∧ qAll none) ∨
           (μ.val (L (.p 3)) = P 3 .ent ∧ μ.val (L (.m 3)) = L (.p 4) ∧
              qBody div ∧ qP 0 .r0 s0 div ∧ qP 1 .r1 s1 div ∧ qP 2 .f01 0 div ∧
              PortActive Φ k v .f10 0 (L (.p 3)) (P 3) div a3 a br τ μ) ∨
           (div = none ∧ br = none ∧ τ = L (.m 3) ∧ μ.val (L (.m 3)) = L (.m 3) ∧
              μ.val (L (.p 3)) = P 3 .ent ∧ μ.val (L (.p 4)) = P 3 .out ∧
              qBody none ∧ qP 0 .r0 s0 none ∧ qP 1 .r1 s1 none ∧ qP 2 .f01 0 none ∧
              PortReturned v .f10 (L (.p 3)) (L (.p 4)) (P 3) a3 a μ) ∨
           (μ.val (L (.m 3)) = L (.p 3) ∧ μ.val (L (.p 4)) = P 3 .out ∧
              qBody div ∧ qP 0 .r0 s0 div ∧ qP 1 .r1 s1 div ∧ qP 2 .f01 0 div ∧
              PortUnwind Φ k v .f10 0 (L (.p 4)) (P 3) div a3 a br τ μ) ∨
           (div = none ∧ br = none ∧ a = Function.update a3 v false ∧ τ = L (.p 4) ∧
              μ.val (L (.p 4)) = L (.p 4) ∧ μ.val (L (.m 3)) = L (.p 3) ∧ qAll none))))

-- Section 3: Global Invariant (`PadsPaired`, `BitInv`, `RootInv`, `InvAt`, `Inv`)

/-- All padding vertices are matched to their `padMate`. -/
def PadsPaired (Φ : QBF) (k : ℕ) (μ : Matching (QBFV Φ k)) : Prop :=
  ∀ p : PadV k, μ.val (.inr p) = .inr (padMate p)

/-- Global bit-register invariant matching `br`, `div`, `a`, and single vertex `τ`. -/
def BitInv (Φ : QBF) (k : ℕ) (a : Fin Φ.qprefix.length → Bool)
    (br : Option (BitReq Φ)) (div : Option (PortId Φ)) (τ : QBFV Φ k)
    (μ : Matching (QBFV Φ k)) : Prop :=
  (br = none → div = none) ∧
  ∀ v : Fin Φ.qprefix.length,
    match br with
    | some req =>
        if req.pid.v = v then
          ∃ (a_i b_i : ℕ) (hb : b_i < bitLen Φ v),
            BitSplit Φ k v a_i b_i μ ∧
            BitOpenOrder Φ req a_i b_i a ∧
            match req.mode with
            | .both =>
                div = none ∧
                ∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
                  μ.val (portTv Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .inp)) ∧
                  μ.val (portTu Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .c_))
            | .inOnly =>
                (∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
                  μ.val (portTv Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .inp))) ∧
                ((div = none ∧ τ = bitV Φ k v b_i hb ∧
                    μ.val (bitV Φ k v b_i hb) = bitV Φ k v b_i hb) ∨
                 (∃ dpid : PortId Φ, div = some dpid ∧ dpid.v = v ∧ dpid ≠ req.pid ∧
                    b_i = portTuNat dpid.kind dpid.slot ∧
                    ∃ g, findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g ∧
                      μ.val (bitV Φ k v b_i hb) = .inl (.mod (g .c_))))
            | .cOnly =>
                (∃ f, findPort (compileProg Φ) req.pid.v req.pid.kind req.pid.slot = some f ∧
                  μ.val (portTu Φ k req.pid.v req.pid.kind req.pid.slot) = .inl (.mod (f .c_))) ∧
                ((div = none ∧ τ = bitV Φ k v b_i hb ∧
                    μ.val (bitV Φ k v b_i hb) = bitV Φ k v b_i hb) ∨
                 (∃ dpid : PortId Φ, div = some dpid ∧ dpid.v = v ∧ dpid ≠ req.pid ∧
                    b_i = portTuNat dpid.kind dpid.slot ∧
                    ∃ g, findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g ∧
                      μ.val (bitV Φ k v b_i hb) = .inl (.mod (g .c_))))
        else BitClosed Φ k v (a v) μ
    | none => BitClosed Φ k v (a v) μ

/-- The 6 phases of the `Root` gadget together with `compileProg Φ`. -/
def RootInv (Φ : QBF) (k : ℕ) (a : Fin Φ.qprefix.length → Bool)
    (br : Option (BitReq Φ)) (div : Option (PortId Φ)) (τ : QBFV Φ k)
    (μ : Matching (QBFV Φ k)) : Prop :=
  let M := compileProg Φ
  let L : ModV M → QBFV Φ k := fun w => .inl (.mod w)
  let te : QBFV Φ k := L (ModV.ent M)
  let tout : QBFV Φ k := L (ModV.out M)
  let R (r : RootV) : QBFV Φ k := .inl (.root r)
  (div = none ∧ br = none ∧ τ = R .src ∧ μ.val (R .src) = R .src ∧
      μ.val (R .mr) = R .rr ∧ μ.val (R .fin) = R .fin0 ∧ ModQuietDiv Φ k M L none a τ μ) ∨
  (div = none ∧ br = none ∧ τ = R .fin0 ∧ μ.val (R .fin0) = R .fin0 ∧
      μ.val (R .mr) = R .src ∧ μ.val (R .rr) = R .fin ∧
      ModQuietDiv Φ k M L none a τ μ ∧ ∃ a0, ModSound M a0 a) ∨
  (div = none ∧ br = none ∧ τ = R .rr ∧ μ.val (R .rr) = R .rr ∧
      μ.val (R .mr) = R .src ∧ μ.val (R .fin) = R .fin0 ∧
      ModQuietDiv Φ k M L none a τ μ ∧ ∃ a0, ModSound M a0 a) ∨
  (div = none ∧ br = none ∧ τ = R .mr ∧ μ.val (R .mr) = R .mr ∧
      μ.val (R .src) = te ∧ μ.val (R .rr) = tout ∧ μ.val (R .fin) = R .fin0 ∧
      ∃ a0, ModReturned Φ k M (R .src) (R .rr) L a0 a μ) ∨
  (μ.val (R .src) = te ∧ μ.val (R .mr) = R .rr ∧ μ.val (R .fin) = R .fin0 ∧
      ∃ a0, ModActive Φ k M (R .src) (R .rr) L div a0 a br τ μ) ∨
  (μ.val (R .mr) = R .src ∧ μ.val (R .rr) = tout ∧ μ.val (R .fin) = R .fin0 ∧
      ∃ a0, ModUnwind Φ k M (R .rr) L div a0 a br τ μ)

/-- Full invariant at explicit `(a, br, div, τ)`. -/
def InvAt (Φ : QBF) (k : ℕ) (a : Fin Φ.qprefix.length → Bool)
    (br : Option (BitReq Φ)) (div : Option (PortId Φ)) (τ : QBFV Φ k)
    (μ : Matching (QBFV Φ k)) : Prop :=
  PadsPaired Φ k μ ∧ RootInv Φ k a br div τ μ ∧ BitInv Φ k a br div τ μ

/-- Existential soundness invariant on matchings `μ : Matching (QBFV Φ k)`. -/
def Inv (Φ : QBF) (k : ℕ) (μ : Matching (QBFV Φ k)) : Prop :=
  ∃ a br div τ, InvAt Φ k a br div τ μ

-- Section 4: Semantics (`modSound_compileProg_eval`) and Well-Formedness (`progWellFormed_compileProg`)

theorem modSound_compileClause (Φ : QBF) (c : ℕ) :
    ∀ (j : ℕ) (lits : List (Fin Φ.qprefix.length × Bool)) {a a' : Fin Φ.qprefix.length → Bool},
    ModSound (compileClause Φ c j lits) a a' → evalClause a lits = true ∧ a' = a
  | _, [], _, _, h => False.elim h
  | _, [(v, pol)], a, a', h => by
      cases pol <;> simp [compileClause, ModSound, evalClause] at h ⊢ <;> exact h
  | j, (v, pol) :: l2 :: rest, a, a', h => by
      simp only [compileClause, ModSound] at h
      rcases h with h1 | h2
      · cases pol <;> simp [ModSound, evalClause] at h1 ⊢
        · exact ⟨Or.inl h1.1, h1.2⟩
        · exact ⟨Or.inl h1.1, h1.2⟩
      · obtain ⟨he, ha⟩ := modSound_compileClause Φ c (j + 1) (l2 :: rest) h2
        refine ⟨?_, ha⟩
        simp only [evalClause, List.any_cons, Bool.or_eq_true] at he ⊢
        exact Or.inr he

theorem modSound_compileClauses (Φ : QBF) :
    ∀ (c : ℕ) (cls : List (List (Fin Φ.qprefix.length × Bool))) {a a' : Fin Φ.qprefix.length → Bool},
    ModSound (compileClauses Φ c cls) a a' → evalMatrix a cls = true ∧ a' = a
  | _, [], _, _, h => ⟨rfl, h⟩
  | c, [cl], _, _, h => by
      obtain ⟨he, ha⟩ := modSound_compileClause Φ c 0 cl h
      exact ⟨by simp [evalMatrix, he], ha⟩
  | c, cl :: cl2 :: rest, _, _, h => by
      rcases h with ⟨a1, h0, h1⟩
      obtain ⟨he0, ha1⟩ := modSound_compileClause Φ c 0 cl h0
      subst ha1
      obtain ⟨he1, ha'⟩ := modSound_compileClauses Φ (c + 1) (cl2 :: rest) h1
      simp only [evalMatrix, List.all_cons, Bool.and_eq_true] at he1 ⊢; exact ⟨⟨he0, he1⟩, ha'⟩

theorem modSound_noFlip_preserves {n : ℕ} :
    ∀ {M : Prog n} {w : Fin n} {a a' : Fin n → Bool},
    NoFlip M w → ModSound M a a' → a' w = a w
  | .noop, _, _, _, _, h => by rw [h]
  | .fail, _, _, _, _, h => False.elim h
  | .port _ .r0 _, _, _, _, _, h => by rw [h.2]
  | .port _ .r1 _, _, _, _, _, h => by rw [h.2]
  | .port v .f01 _, w, _, _, hnf, h => by rw [h, Function.update_of_ne (Ne.symm hnf)]
  | .port v .f10 _, w, _, _, hnf, h => by rw [h, Function.update_of_ne (Ne.symm hnf)]
  | .seq2 _ _, _, _, _, ⟨hn0, hn1⟩, ⟨_, h0, h1⟩ =>
      (modSound_noFlip_preserves hn1 h1).trans (modSound_noFlip_preserves hn0 h0)
  | .choice _ _, _, _, _, ⟨hn0, hn1⟩, h =>
      h.elim (modSound_noFlip_preserves hn0) (modSound_noFlip_preserves hn1)
  | .forallVar v _ _ _, w, _, _, ⟨hvw, hnb⟩, ⟨_, a1, a3, hb1, hb2, ha'⟩ => by
      rw [ha', Function.update_of_ne (Ne.symm hvw)]
      have h3 := modSound_noFlip_preserves hnb hb2
      rw [Function.update_of_ne (Ne.symm hvw)] at h3
      exact h3.trans (modSound_noFlip_preserves hnb hb1)

theorem noFlip_compileClause (Φ : QBF) (c : ℕ) (w : Fin Φ.qprefix.length) :
    ∀ (j : ℕ) (lits : List (Fin Φ.qprefix.length × Bool)), NoFlip (compileClause Φ c j lits) w
  | _, [] => trivial
  | _, [(_, pol)] => by cases pol <;> simp [compileClause, NoFlip]
  | j, (_, pol) :: l2 :: rest => by
      refine ⟨by cases pol <;> simp [NoFlip], noFlip_compileClause Φ c w (j + 1) (l2 :: rest)⟩

theorem noFlip_compileClauses (Φ : QBF) (w : Fin Φ.qprefix.length) :
    ∀ (c : ℕ) (cls : List (List (Fin Φ.qprefix.length × Bool))), NoFlip (compileClauses Φ c cls) w
  | _, [] => trivial
  | c, [cl] => noFlip_compileClause Φ c w 0 cl
  | c, cl :: cl2 :: rest => ⟨noFlip_compileClause Φ c w 0 cl, noFlip_compileClauses Φ w (c + 1) (cl2 :: rest)⟩

theorem noFlip_compileSuffix_lt (Φ : QBF) (w : Fin Φ.qprefix.length) :
    ∀ (r : ℕ) (hr : r ≤ Φ.qprefix.length), w.val < Φ.qprefix.length - r →
      NoFlip (compileSuffix Φ r hr) w
  | 0, _, _ => noFlip_compileClauses Φ w 0 Φ.clauses
  | r + 1, hr, hw => by
      simp only [compileSuffix]
      have hne : (⟨Φ.qprefix.length - (r + 1), by omega⟩ : Fin Φ.qprefix.length) ≠ w := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hsub := noFlip_compileSuffix_lt Φ w r (by omega) (by omega)
      cases Φ.qprefix[Φ.qprefix.length - (r + 1)] with
      | all => exact ⟨hne, hsub⟩
      | ex => exact ⟨⟨trivial, hne⟩, ⟨hsub, hne⟩⟩

theorem evalSuffix_congr (Φ : QBF) :
    ∀ (r : ℕ) (hr : r ≤ Φ.qprefix.length) {a b : Fin Φ.qprefix.length → Bool},
    (∀ w : Fin Φ.qprefix.length, w.val < Φ.qprefix.length - r → a w = b w) →
    evalSuffix Φ r hr a = evalSuffix Φ r hr b
  | 0, _, a, b, h => by
      have hab : a = b := funext fun w => h w (by omega)
      rw [hab]
  | r + 1, hr, a, b, h => by
      simp only [evalSuffix]
      have hupd (val : Bool) : ∀ w : Fin Φ.qprefix.length, w.val < Φ.qprefix.length - r →
          Function.update a ⟨Φ.qprefix.length - (r + 1), by omega⟩ val w =
          Function.update b ⟨Φ.qprefix.length - (r + 1), by omega⟩ val w := by
        intro w hw
        by_cases he : w = ⟨Φ.qprefix.length - (r + 1), by omega⟩
        · rw [he]; simp
        · simp only [Function.update_of_ne he]
          have hval : w.val ≠ Φ.qprefix.length - (r + 1) := fun e => he (Fin.ext e)
          exact h w (by omega)
      cases Φ.qprefix[Φ.qprefix.length - (r + 1)] with
      | all =>
          rw [evalSuffix_congr Φ r (by omega) (hupd false),
              evalSuffix_congr Φ r (by omega) (hupd true)]
      | ex =>
          rw [evalSuffix_congr Φ r (by omega) (hupd false),
              evalSuffix_congr Φ r (by omega) (hupd true)]

theorem modSound_compileSuffix_eval (Φ : QBF) :
    ∀ (r : ℕ) (hr : r ≤ Φ.qprefix.length) {a a' : Fin Φ.qprefix.length → Bool},
    ModSound (compileSuffix Φ r hr) a a' → evalSuffix Φ r hr a = true
  | 0, _, _, _, h => (modSound_compileClauses Φ 0 Φ.clauses h).1
  | r + 1, hr, a, a', h => by
      let v : Fin Φ.qprefix.length := ⟨Φ.qprefix.length - (r + 1), by omega⟩
      simp only [compileSuffix, evalSuffix] at h ⊢
      cases hq : Φ.qprefix[Φ.qprefix.length - (r + 1)] with
      | all =>
          rw [hq] at h
          rcases h with ⟨hav, a1, a3, hb1, hb2, _⟩
          have he1 := modSound_compileSuffix_eval Φ r (by omega) hb1
          have he2 := modSound_compileSuffix_eval Φ r (by omega) hb2
          have hcongr1 : evalSuffix Φ r (by omega) (Function.update a v false) =
              evalSuffix Φ r (by omega) a := by
            apply evalSuffix_congr; intro w _
            by_cases hw : w = v
            · rw [hw, Function.update_self]; exact hav.symm
            · rw [Function.update_of_ne hw]
          have hcongr2 : evalSuffix Φ r (by omega) (Function.update a v true) =
              evalSuffix Φ r (by omega) (Function.update a1 v true) := by
            apply evalSuffix_congr; intro w hw
            by_cases he : w = v
            · rw [he]; simp
            · rw [Function.update_of_ne he, Function.update_of_ne he]
              have hval : w.val ≠ v.val := fun e => he (Fin.ext e)
              have hlt : w.val < Φ.qprefix.length - (r + 1) := by simp only [v] at hval; omega
              exact (modSound_noFlip_preserves (noFlip_compileSuffix_lt Φ w r (by omega) (by omega)) hb1).symm
          rw [hcongr1, he1, hcongr2, he2]; rfl
      | ex =>
          rw [hq] at h
          rcases h with ⟨a1, hch, a2, hnxt, _⟩
          have he := modSound_compileSuffix_eval Φ r (by omega) hnxt
          have hcongr : evalSuffix Φ r (by omega) (Function.update a v (a1 v)) =
              evalSuffix Φ r (by omega) a1 := by
            apply evalSuffix_congr; intro w hw
            by_cases hew : w = v
            · rw [hew, Function.update_self]
            · rw [Function.update_of_ne hew]
              rcases hch with h0 | h1
              · rw [h0]
              · rw [h1, Function.update_of_ne hew]
          have hv_eval : evalSuffix Φ r (by omega) (Function.update a v (a1 v)) = true := by
            rw [hcongr]; exact he
          simp only [Bool.or_eq_true]
          cases hb : a1 v
          · rw [hb] at hv_eval; exact Or.inl hv_eval
          · rw [hb] at hv_eval; exact Or.inr hv_eval

theorem evalPrefix_congr {qs : List Quant} {f g : (Fin qs.length → Bool) → Bool}
    (h : ∀ a, f a = g a) : evalPrefix qs f = evalPrefix qs g := by
  induction qs with
  | nil => exact h _
  | cons q qs ih =>
      cases q <;> simp only [evalPrefix]
      · rw [ih (fun a => h _), ih (fun a => h _)]
      · rw [ih (fun a => h _), ih (fun a => h _)]

theorem evalPrefix_eq_of_eq {qs1 qs2 : List Quant} (hq : qs1 = qs2)
    {f : (Fin qs1.length → Bool) → Bool} {g : (Fin qs2.length → Bool) → Bool}
    (hf : ∀ b, f (fun i => b ⟨i.val, hq ▸ i.isLt⟩) = g b) :
    evalPrefix qs1 f = evalPrefix qs2 g := by
  subst hq; exact evalPrefix_congr hf

theorem evalSuffix_eq_evalPrefix (Φ : QBF) :
    ∀ (r : ℕ) (hr : r ≤ Φ.qprefix.length) (a : Fin Φ.qprefix.length → Bool),
    evalSuffix Φ r hr a =
      evalPrefix (Φ.qprefix.drop (Φ.qprefix.length - r))
        (fun b => evalMatrix (fun i =>
          if h : i.val < Φ.qprefix.length - r then a i
          else b ⟨i.val - (Φ.qprefix.length - r), by simp; omega⟩) Φ.clauses)
  | 0, _, a => by
      have hd : Φ.qprefix.drop (Φ.qprefix.length - 0) = [] :=
        List.drop_eq_nil_of_le (by simp)
      rw [evalPrefix_eq_of_eq hd (g := fun _ => evalMatrix a Φ.clauses)]
      · rfl
      · intro _; congr 1; funext i; simp [i.isLt]
  | r + 1, hr, a => by
      have hdrop : Φ.qprefix.drop (Φ.qprefix.length - (r + 1)) =
          Φ.qprefix[Φ.qprefix.length - (r + 1)] :: Φ.qprefix.drop (Φ.qprefix.length - r) := by
        have h1 : Φ.qprefix.length - (r + 1) + 1 = Φ.qprefix.length - r := by omega
        rw [← h1, List.drop_eq_getElem_cons]
      have hstep (val : Bool) :
          evalSuffix Φ r (by omega) (Function.update a ⟨Φ.qprefix.length - (r + 1), by omega⟩ val) =
          evalPrefix (Φ.qprefix.drop (Φ.qprefix.length - r))
            (fun b => evalMatrix (fun i =>
              if h : i.val < Φ.qprefix.length - (r + 1) then a i
              else Fin.cases val b ⟨i.val - (Φ.qprefix.length - (r + 1)), by simp; omega⟩) Φ.clauses) := by
        rw [evalSuffix_eq_evalPrefix Φ r (by omega)]
        apply evalPrefix_congr; intro b; congr 1; funext i
        by_cases h1 : i.val < Φ.qprefix.length - (r + 1)
        · have h2 : i.val < Φ.qprefix.length - r := by omega
          have hne : i ≠ ⟨Φ.qprefix.length - (r + 1), by omega⟩ := by
            intro e; have := congrArg Fin.val e; simp at this; omega
          simp [h1, h2, Function.update_of_ne hne]
        · by_cases heq : i.val = Φ.qprefix.length - (r + 1)
          · have h2 : i.val < Φ.qprefix.length - r := by omega
            have hi : i = ⟨Φ.qprefix.length - (r + 1), by omega⟩ := Fin.ext heq
            have h0 : (⟨i.val - (Φ.qprefix.length - (r + 1)), by simp; omega⟩ :
                Fin (Φ.qprefix.drop (Φ.qprefix.length - r)).length.succ) = 0 := by
              ext; simp; omega
            rw [dif_pos h2, dif_neg h1, h0, hi, Function.update_self]; rfl
          · have h2 : ¬(i.val < Φ.qprefix.length - r) := by omega
            have hsucc : (⟨i.val - (Φ.qprefix.length - (r + 1)), by simp; omega⟩ :
                Fin (Φ.qprefix.drop (Φ.qprefix.length - r)).length.succ) =
                Fin.succ ⟨i.val - (Φ.qprefix.length - r), by simp; omega⟩ := by
              ext; simp; omega
            simp only [h1, ↓reduceDIte, h2, hsucc, Fin.cases_succ]
      rw [evalPrefix_eq_of_eq hdrop (g := fun b => evalMatrix (fun i =>
            if h : i.val < Φ.qprefix.length - (r + 1) then a i
            else b ⟨i.val - (Φ.qprefix.length - (r + 1)), by simp; omega⟩) Φ.clauses)]
      · simp only [evalSuffix]
        cases hq : Φ.qprefix[Φ.qprefix.length - (r + 1)] with
        | all => simp only [evalPrefix]; rw [hstep false, hstep true]
        | ex => simp only [evalPrefix]; rw [hstep false, hstep true]
      · intro b; rfl

theorem modSound_compileProg_eval (Φ : QBF) {a0 a : Fin Φ.qprefix.length → Bool}
    (h : ModSound (compileProg Φ) a0 a) : Φ.eval = true := by
  have h1 := modSound_compileSuffix_eval Φ Φ.qprefix.length le_rfl h
  rw [evalSuffix_eq_evalPrefix Φ Φ.qprefix.length le_rfl a0] at h1
  have hd : Φ.qprefix.drop (Φ.qprefix.length - Φ.qprefix.length) = Φ.qprefix := by simp
  rw [evalPrefix_eq_of_eq hd (g := fun b => evalMatrix b Φ.clauses)] at h1
  · exact h1
  · intro b; congr 1; funext i; simp [Fin.eta]

theorem progWellFormed_compileClause (Φ : QBF) (c : Fin Φ.clauses.length) :
    ∀ (j : ℕ) (lits : List (Fin Φ.qprefix.length × Bool)),
    lits = (Φ.clauses[c.val]).drop j → ProgWellFormed Φ (compileClause Φ c.val j lits)
  | _, [], _ => trivial
  | j, (v, pol) :: rest, h => by
      have hj : j < (Φ.clauses[c.val]).length := by
        by_contra hge
        have hnil := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
        rw [hnil] at h; cases h
      have hget : (Φ.clauses[c.val])[j]'hj = (v, pol) := by
        have hd := List.drop_eq_getElem_cons hj
        rw [hd] at h; exact (List.cons.inj h).1.symm
      have hmem : ReadLoc.clauseLit c.val j pol ∈ bitReads Φ v := by
        have hm := mem_bitReads_clauseLit Φ v c ⟨j, hj⟩ (by simp [hget])
        simpa [hget] using hm
      have hlt : (bitReads Φ v).idxOf (.clauseLit c.val j pol) < numReads Φ v :=
        List.idxOf_lt_length_iff.mpr hmem
      have hpol : ((bitReads Φ v)[(bitReads Φ v).idxOf (.clauseLit c.val j pol)]'hlt).pol = pol := by
        rw [List.getElem_idxOf hlt]; rfl
      cases rest with
      | nil =>
          cases pol <;> simp [compileClause, ProgWellFormed] <;> exact ⟨hlt, rfl⟩
      | cons l2 rest' =>
          have hdrop2 : l2 :: rest' = (Φ.clauses[c.val]).drop (j + 1) := by
            have hd := List.drop_eq_getElem_cons hj
            rw [hd] at h; exact (List.cons.inj h).2
          refine ⟨?_, progWellFormed_compileClause Φ c (j + 1) (l2 :: rest') hdrop2⟩
          cases pol <;> simp [ProgWellFormed] <;> exact ⟨hlt, rfl⟩

theorem progWellFormed_compileClauses (Φ : QBF) :
    ∀ (c : ℕ) (cls : List (List (Fin Φ.qprefix.length × Bool))),
    cls = Φ.clauses.drop c → ProgWellFormed Φ (compileClauses Φ c cls)
  | _, [], _ => trivial
  | c, cl :: rest, h => by
      have hc : c < Φ.clauses.length := by
        by_contra hge
        have hnil := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
        rw [hnil] at h; cases h
      have hcl : cl = (Φ.clauses[c]'hc).drop 0 := by
        have hd := List.drop_eq_getElem_cons hc
        rw [hd] at h; simp [(List.cons.inj h).1]
      cases rest with
      | nil => exact progWellFormed_compileClause Φ ⟨c, hc⟩ 0 cl hcl
      | cons cl2 rest' =>
          have hrest : cl2 :: rest' = Φ.clauses.drop (c + 1) := by
            have hd := List.drop_eq_getElem_cons hc
            rw [hd] at h; exact (List.cons.inj h).2
          exact ⟨progWellFormed_compileClause Φ ⟨c, hc⟩ 0 cl hcl,
                 progWellFormed_compileClauses Φ (c + 1) (cl2 :: rest') hrest⟩

theorem progWellFormed_compileSuffix (Φ : QBF) :
    ∀ (r : ℕ) (hr : r ≤ Φ.qprefix.length), ProgWellFormed Φ (compileSuffix Φ r hr)
  | 0, _ => progWellFormed_compileClauses Φ 0 Φ.clauses (by simp)
  | r + 1, hr => by
      simp only [compileSuffix]
      let v : Fin Φ.qprefix.length := ⟨Φ.qprefix.length - (r + 1), by omega⟩
      cases hq : Φ.qprefix[Φ.qprefix.length - (r + 1)] with
      | all =>
          have hbr : ∃ tail, bitReads Φ ⟨Φ.qprefix.length - (r + 1), by omega⟩ =
              .forallR false :: .forallR true :: tail :=
            ⟨_, by simp only [bitReads, hq, beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]; rfl⟩
          rcases hbr with ⟨tail, htail⟩
          refine ⟨⟨by simp [numReads, htail], by simp [htail, ReadLoc.pol]⟩,
                  ⟨by simp [numReads, htail], by simp [htail, ReadLoc.pol]⟩,
                  noFlip_compileSuffix_lt Φ v r (by omega) (by simp [v]; omega),
                  progWellFormed_compileSuffix Φ r (by omega)⟩
      | ex =>
          exact ⟨⟨trivial, rfl⟩, ⟨progWellFormed_compileSuffix Φ r (by omega), rfl⟩⟩

theorem progWellFormed_compileProg (Φ : QBF) : ProgWellFormed Φ (compileProg Φ) :=
  progWellFormed_compileSuffix Φ Φ.qprefix.length le_rfl

theorem modQuietDiv_of_rest {Φ : QBF} {k : ℕ} {M : Prog Φ.qprefix.length}
    {lift : ModV M → QBFV Φ k} {a : Fin Φ.qprefix.length → Bool} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (hrest : ∀ u : ModV M, μ.val (lift u) = lift (modRest M u))
    (ha : ∀ w, a w = false) :
    ModQuietDiv Φ k M lift none a τ μ := by
  induction M with
  | noop => exact hrest NoopV.ent
  | fail =>
      refine ⟨hrest FailV.ent, hrest FailV.om, hrest (FailV.sink .d), hrest (FailV.sink .b)⟩
  | port v kind slot =>
      simp only [ModQuietDiv, PortQuietDiv, reduceCtorEq, ↓reduceIte]
      intro u; exact hrest u
  | seq2 m0 m1 ih0 ih1 =>
      refine ⟨hrest (.inl .ent), hrest (.inl .m0), hrest (.inl .m1),
              ih0 (fun z => hrest (.inr (.inl z))), ih1 (fun z => hrest (.inr (.inr z)))⟩
  | choice m0 m1 ih0 ih1 =>
      refine ⟨hrest (.inl .ent), hrest (.inl .m),
              ih0 (fun z => hrest (.inr (.inl z))), ih1 (fun z => hrest (.inr (.inr z)))⟩
  | forallVar v s0 s1 body ihb =>
      refine ⟨ha v, hrest (.inl .ent), hrest (.inl (.m 0)), hrest (.inl (.m 1)),
              hrest (.inl (.m 2)), hrest (.inl (.m 3)), hrest (.inl .de),
              hrest (.inl .mbt), hrest (.inl .mb0), hrest (.inl .mb1),
              ihb (fun z => hrest (.inr (.inl z))),
              ?_, ?_, ?_, ?_⟩ <;>
      · simp only [PortQuietDiv, reduceCtorEq, ↓reduceIte]
        intro pv; exact hrest (.inr (.inr (_, pv)))

theorem inv_start (Φ : QBF) (k : ℕ) : Inv Φ k (qbfStart Φ k) := by
  refine ⟨fun _ => false, none, none, .inl (.root .src), ?_, ?_, ?_⟩
  · intro p; rfl
  · left
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, modQuietDiv_of_rest (fun _ => rfl) (fun _ => rfl)⟩
  · refine ⟨fun _ => rfl, fun v idx => rfl⟩

-- Section 5: Bit-Split Arithmetic Lemmas

theorem cycDist_eq {L a x : ℕ} (ha : a < L) (hx : x < L) :
    (x + L - a) % L = if a ≤ x then x - a else x + L - a := by
  split_ifs with h
  · have : x + L - a = (x - a) + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cycNext_eq {L x : ℕ} (hx : x < L) :
    (x + 1) % L = if x + 1 < L then x + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : x + 1 = L := by omega
    rw [this, Nat.mod_self]

theorem cycPrev_eq {L x : ℕ} (hx : x < L) :
    (x + L - 1) % L = if 0 < x then x - 1 else L - 1 := by
  split_ifs with h
  · have : x + L - 1 = (x - 1) + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have : x + L - 1 = L - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

theorem bitSplitMate_ne_self {L a b i : ℕ} (hL : 2 ≤ L) (hi : i < L) :
    bitSplitMate L a b i ≠ i := by
  unfold bitSplitMate; dsimp only
  rw [cycNext_eq hi, cycPrev_eq hi]; split_ifs <;> omega

theorem bitSplitMate_ne_endpoints {L a b i : ℕ} (hLeven : L % 2 = 0) (hL : 2 ≤ L)
    (ha : a < L) (hb : b < L) (hpar : a % 2 ≠ b % 2)
    (hi : i < L) (hia : i ≠ a) (hib : i ≠ b) :
    bitSplitMate L a b i ≠ a ∧ bitSplitMate L a b i ≠ b := by
  unfold bitSplitMate; dsimp only
  rw [cycDist_eq ha hi, cycDist_eq ha hb, cycNext_eq hi, cycPrev_eq hi]
  split_ifs <;> constructor <;> omega

theorem cycNext_prev {L x : ℕ} (hL : 2 ≤ L) (hx : x < L) :
    ((x + 1) % L + L - 1) % L = x := by
  rw [cycNext_eq hx]; split_ifs
  · rw [cycPrev_eq (by omega)]; split_ifs <;> omega
  · rw [cycPrev_eq (by omega)]; split_ifs <;> omega

theorem cycPrev_next {L x : ℕ} (hL : 2 ≤ L) (hx : x < L) :
    ((x + L - 1) % L + 1) % L = x := by
  rw [cycPrev_eq hx]; split_ifs
  · rw [cycNext_eq (by omega)]; split_ifs <;> omega
  · rw [cycNext_eq (by omega)]; split_ifs <;> omega

theorem cycDist_next {L a x : ℕ} (hL : 2 ≤ L) (ha : a < L) (hx : x < L) :
    ((x + 1) % L + L - a) % L = ((x + L - a) % L + 1) % L := by
  rw [cycDist_eq ha hx, cycNext_eq hx]
  split_ifs with h1 h2
  · rw [cycDist_eq ha (by omega), cycNext_eq (by omega)]; split_ifs <;> omega
  · rw [cycDist_eq ha (by omega), cycNext_eq (by omega)]; split_ifs <;> omega
  · rw [cycDist_eq ha (by omega), cycNext_eq (by omega)]; split_ifs <;> omega
  · rw [cycDist_eq ha (by omega), cycNext_eq (by omega)]; split_ifs <;> omega

theorem cycDist_prev {L a x : ℕ} (hL : 2 ≤ L) (ha : a < L) (hx : x < L) :
    ((x + L - 1) % L + L - a) % L = ((x + L - a) % L + L - 1) % L := by
  rw [cycDist_eq ha hx, cycPrev_eq hx]
  split_ifs with h1 h2
  · rw [cycDist_eq ha (by omega), cycPrev_eq (by omega)]; split_ifs <;> omega
  · rw [cycDist_eq ha (by omega), cycPrev_eq (by omega)]; split_ifs <;> omega
  · rw [cycDist_eq ha (by omega), cycPrev_eq (by omega)]; split_ifs <;> omega
  · rw [cycDist_eq ha (by omega), cycPrev_eq (by omega)]; split_ifs <;> omega

theorem cycDist_props {L a x : ℕ} (hLeven : L % 2 = 0) (ha : a < L) (hx : x < L) :
    (x + L - a) % L < L ∧
    ((x + L - a) % L = 0 ↔ x = a) ∧
    ((x + L - a) % L % 2 = 1 ↔ a % 2 ≠ x % 2) := by
  rw [cycDist_eq ha hx]; split_ifs <;> omega

theorem bitSplitMate_involutive {L a b i : ℕ} (hLeven : L % 2 = 0) (hL : 2 ≤ L)
    (ha : a < L) (hb : b < L) (hpar : a % 2 ≠ b % 2)
    (hi : i < L) (hia : i ≠ a) (hib : i ≠ b) :
    bitSplitMate L a b (bitSplitMate L a b i) = i := by
  obtain ⟨hd_lt, hd_eq0, _⟩ := cycDist_props hLeven ha hi
  obtain ⟨hdb_lt, _, hdb_par⟩ := cycDist_props hLeven ha hb
  have hd_pos : 0 < (i + L - a) % L := by have := hd_eq0.not.mpr hia; omega
  have hdb_odd : (b + L - a) % L % 2 = 1 := hdb_par.mpr hpar
  have hd_ne_db : (i + L - a) % L ≠ (b + L - a) % L := by
    rw [cycDist_eq ha hi, cycDist_eq ha hb]; split_ifs <;> omega
  unfold bitSplitMate; dsimp only
  by_cases h1 : (i + L - a) % L < (b + L - a) % L ∧ (i + L - a) % L % 2 = 1 ∨
      (b + L - a) % L < (i + L - a) % L ∧ (i + L - a) % L % 2 = 0
  · rw [if_pos h1, cycDist_next hL ha hi, cycNext_eq hd_lt]
    have hlt1 : (i + L - a) % L + 1 < L := by omega
    rw [if_pos hlt1, if_neg (by omega)]
    exact cycNext_prev hL hi
  · rw [if_neg h1, cycDist_prev hL ha hi, cycPrev_eq hd_lt, if_pos hd_pos, if_pos (by omega)]
    exact cycPrev_next hL hi

theorem bitSplitMate_step_cascade {L a b : ℕ} (hLeven : L % 2 = 0) (hL : 6 ≤ L)
    (ha : a < L) (hb2 : 2 ≤ b) (hb : b < L) (hpar : a % 2 ≠ b % 2) (hne : b - 1 ≠ a) :
    bitSplitMate L a b (b - 1) = b - 2 ∧
    bitSplitMate L a b (b - 2) = b - 1 ∧
    bitSplitMate L a (b - 2) (b - 1) = b ∧
    bitSplitMate L a (b - 2) b = b - 1 ∧
    ∀ i, i < L → i ≠ a → i ≠ b → i ≠ b - 1 → i ≠ b - 2 →
      bitSplitMate L a (b - 2) i = bitSplitMate L a b i := by
  have hdb_odd : (b + L - a) % L % 2 = 1 := (cycDist_props hLeven ha hb).2.2.mpr hpar
  have hdb_lt : (b + L - a) % L < L := (cycDist_props hLeven ha hb).1
  have hdb_ge3 : 3 ≤ (b + L - a) % L := by
    rw [cycDist_eq ha hb] at hdb_odd ⊢; split_ifs at hdb_odd ⊢ <;> omega
  have hdb2 : (b - 2 + L - a) % L = (b + L - a) % L - 2 := by
    rw [cycDist_eq ha (by omega), cycDist_eq ha hb]; split_ifs <;> omega
  have hdb1 : (b - 1 + L - a) % L = (b + L - a) % L - 1 := by
    rw [cycDist_eq ha (by omega), cycDist_eq ha hb]; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold bitSplitMate; dsimp only; rw [hdb1, if_neg (by omega), cycPrev_eq (by omega)]; split_ifs <;> omega
  · unfold bitSplitMate; dsimp only; rw [hdb2, if_pos (by omega), cycNext_eq (by omega)]; split_ifs <;> omega
  · unfold bitSplitMate; dsimp only; rw [hdb1, hdb2, if_pos (by omega), cycNext_eq (by omega)]; split_ifs <;> omega
  · unfold bitSplitMate; dsimp only; rw [hdb2, if_neg (by omega), cycPrev_eq hb]; split_ifs <;> omega
  · intro i hi hia hib hib1 hib2
    have hdi_ne : (i + L - a) % L ≠ (b + L - a) % L ∧
        (i + L - a) % L ≠ (b + L - a) % L - 1 ∧ (i + L - a) % L ≠ (b + L - a) % L - 2 := by
      rw [cycDist_eq ha hi, cycDist_eq ha hb]; split_ifs <;> omega
    unfold bitSplitMate; dsimp only; rw [hdb2]
    have hiff : ((i + L - a) % L < (b + L - a) % L - 2 ∧ (i + L - a) % L % 2 = 1 ∨
                 (b + L - a) % L - 2 < (i + L - a) % L ∧ (i + L - a) % L % 2 = 0) ↔
                ((i + L - a) % L < (b + L - a) % L ∧ (i + L - a) % L % 2 = 1 ∨
                 (b + L - a) % L < (i + L - a) % L ∧ (i + L - a) % L % 2 = 0) := by omega
    simp only [hiff]

-- Section 6: Unique Single Vertex (`inv_unique_single`)

theorem match_symm {α : Type*} {μ : Matching α} {x y : α} (h : μ.val x = y) : μ.val y = x := by
  rw [← h]; exact μ.2 x

theorem match_ne_self {α : Type*} {μ : Matching α} {x y : α}
    (h : μ.val x = y) (hne : x ≠ y) : μ.val x ≠ x := by
  rw [h]; exact hne.symm

theorem match_ne_self_symm {α : Type*} {μ : Matching α} {x y : α}
    (h : μ.val x = y) (hne : x ≠ y) : μ.val y ≠ y := by
  rw [match_symm h]; exact hne

theorem sinkRest_no_single {Φ : QBF} {k : ℕ} {lift : SinkV → QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hinj : Function.Injective lift) (h : SinkRest lift μ) :
    ∀ t : SinkV, μ.val (lift t) ≠ lift t := by
  intro t; cases t
  · exact match_ne_self h.1 (fun e => by cases hinj e)
  · exact match_ne_self_symm h.1 (fun e => by cases hinj e)
  · exact match_ne_self h.2 (fun e => by cases hinj e)
  · exact match_ne_self_symm h.2 (fun e => by cases hinj e)

theorem sinkCyc_single {Φ : QBF} {k : ℕ} {entry : QBFV Φ k} {lift : SinkV → QBFV Φ k}
    {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hinj : Function.Injective lift) (hne : ∀ t, lift t ≠ entry) (h : SinkCyc entry lift τ μ) :
    μ.val τ = τ ∧ ∀ t : SinkV, lift t ≠ τ → μ.val (lift t) ≠ lift t := by
  rcases h with ⟨hd, ⟨rfl, ha, hbc⟩ | ⟨rfl, hb, hac⟩ | ⟨rfl, hc, hab⟩⟩
  · refine ⟨ha, fun t ht => ?_⟩; cases t
    · exact match_ne_self hd (hne .d)
    · exact absurd rfl ht
    · exact match_ne_self hbc (fun e => by cases hinj e)
    · exact match_ne_self_symm hbc (fun e => by cases hinj e)
  · refine ⟨hb, fun t ht => ?_⟩; cases t
    · exact match_ne_self hd (hne .d)
    · exact match_ne_self hac (fun e => by cases hinj e)
    · exact absurd rfl ht
    · exact match_ne_self_symm hac (fun e => by cases hinj e)
  · refine ⟨hc, fun t ht => ?_⟩; cases t
    · exact match_ne_self hd (hne .d)
    · exact match_ne_self hab (fun e => by cases hinj e)
    · exact match_ne_self_symm hab (fun e => by cases hinj e)
    · exact absurd rfl ht

theorem portRest_no_single {Φ : QBF} {k : ℕ} {lift : PortV → QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hinj : Function.Injective lift) (h : PortRestState lift μ) :
    ∀ pv : PortV, μ.val (lift pv) ≠ lift pv := by
  intro pv; rw [h pv]
  intro e; have := hinj e
  cases pv with
  | tin t => cases t <;> cases this
  | tq t => cases t <;> cases this
  | _ => cases this

theorem portDiv_single {Φ : QBF} {k : ℕ} {lift : PortV → QBFV Φ k} {tu τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (hinj : Function.Injective lift) (hntu : ∀ pv, lift pv ≠ tu) (h : PortDiv lift tu τ μ) :
    μ.val τ = τ ∧ ∀ pv : PortV, lift pv ≠ τ → μ.val (lift pv) ≠ lift pv := by
  rcases h with ⟨hent, hx, hd, hc, htin, hcase⟩
  have htin_ns := sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htin
  have hbase : ∀ pv : PortV, pv = .ent ∨ pv = .s ∨ pv = .x ∨ pv = .inp ∨
      pv = .d ∨ pv = .out ∨ pv = .c_ → μ.val (lift pv) ≠ lift pv := by
    intro pv hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact match_ne_self hent (fun e => by cases hinj e)
    · exact match_ne_self_symm hent (fun e => by cases hinj e)
    · exact match_ne_self hx (fun e => by cases hinj e)
    · exact match_ne_self_symm hx (fun e => by cases hinj e)
    · exact match_ne_self hd (fun e => by cases hinj e)
    · exact match_ne_self_symm hd (fun e => by cases hinj e)
    · exact match_ne_self hc (hntu .c_)
  rcases hcase with ⟨rfl, hh, heq, htq⟩ | ⟨rfl, hq, hhe, htq⟩ | ⟨hhe, htq⟩
  · have htq_ns := sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htq
    refine ⟨hh, fun pv hpv => ?_⟩
    cases pv with
    | h => exact absurd rfl hpv
    | e => exact match_ne_self heq (fun e => by cases hinj e)
    | q => exact match_ne_self_symm heq (fun e => by cases hinj e)
    | tin t => exact htin_ns t
    | tq t => exact htq_ns t
    | _ => exact hbase _ (by simp)
  · have htq_ns := sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htq
    refine ⟨hq, fun pv hpv => ?_⟩
    cases pv with
    | q => exact absurd rfl hpv
    | h => exact match_ne_self hhe (fun e => by cases hinj e)
    | e => exact match_ne_self_symm hhe (fun e => by cases hinj e)
    | tin t => exact htin_ns t
    | tq t => exact htq_ns t
    | _ => exact hbase _ (by simp)
  · obtain ⟨htau, htq_s⟩ := sinkCyc_single (fun _ _ e => by cases hinj e; rfl)
      (fun t e => by cases hinj e) htq
    refine ⟨htau, fun pv hpv => ?_⟩
    cases pv with
    | h => exact match_ne_self hhe (fun e => by cases hinj e)
    | e => exact match_ne_self_symm hhe (fun e => by cases hinj e)
    | q => exact match_ne_self_symm htq.1 (fun e => by cases hinj e)
    | tin t => exact htin_ns t
    | tq t => exact htq_s t hpv
    | _ => exact hbase _ (by simp)

theorem portCoreGeom_single {Φ : QBF} {k : ℕ} {tv tu : QBFV Φ k} {lift : PortV → QBFV Φ k}
    {pk : PortCoreKind} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hinj : Function.Injective lift) (hntv : ∀ pv, lift pv ≠ tv) (hntu : ∀ pv, lift pv ≠ tu)
    (h : PortCoreGeom tv tu lift pk τ μ) :
    (pk ≠ .inBit → pk ≠ .cBit → μ.val τ = τ) ∧
    ∀ pv : PortV, pv ≠ .ent → pv ≠ .d → pv ≠ .out → lift pv ≠ τ → μ.val (lift pv) ≠ lift pv := by
  have htinI : Function.Injective (fun t => lift (.tin t)) := fun _ _ e => by cases hinj e; rfl
  have htqI : Function.Injective (fun t => lift (.tq t)) := fun _ _ e => by cases hinj e; rfl
  cases pk with
  | sSing =>
    rcases h with ⟨rfl, hs, hx, hh, he, htin, htq⟩
    refine ⟨fun _ _ => hs, fun pv h1 h2 h3 hpv => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | s => exact absurd rfl hpv
    | x => exact match_ne_self hx (fun e => by cases hinj e)
    | inp => exact match_ne_self_symm hx (fun e => by cases hinj e)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | c_ => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | e => exact match_ne_self he (fun e => by cases hinj e)
    | q => exact match_ne_self_symm he (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact sinkRest_no_single htqI htq t
  | inSing =>
    rcases h with ⟨rfl, hin, hs, hh, he, htin, htq⟩
    refine ⟨fun _ _ => hin, fun pv h1 h2 h3 hpv => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | inp => exact absurd rfl hpv
    | s => exact match_ne_self hs (fun e => by cases hinj e)
    | x => exact match_ne_self_symm hs (fun e => by cases hinj e)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | c_ => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | e => exact match_ne_self he (fun e => by cases hinj e)
    | q => exact match_ne_self_symm he (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact sinkRest_no_single htqI htq t
  | tinCyc =>
    rcases h with ⟨htin, hs, hh, he, htq⟩
    obtain ⟨htau, hts⟩ := sinkCyc_single htinI (fun t e => by cases hinj e) htin
    refine ⟨fun _ _ => htau, fun pv h1 h2 h3 hpv => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | inp => exact match_ne_self_symm htin.1 (fun e => by cases hinj e)
    | s => exact match_ne_self hs (fun e => by cases hinj e)
    | x => exact match_ne_self_symm hs (fun e => by cases hinj e)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | c_ => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | e => exact match_ne_self he (fun e => by cases hinj e)
    | q => exact match_ne_self_symm he (fun e => by cases hinj e)
    | tin t => exact hts t hpv
    | tq t => exact sinkRest_no_single htqI htq t
  | inBit =>
    rcases h with ⟨hs, hin, hh, he, htin, htq⟩
    refine ⟨fun hne _ => absurd rfl hne, fun pv h1 h2 h3 _ => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | s => exact match_ne_self hs (fun e => by cases hinj e)
    | x => exact match_ne_self_symm hs (fun e => by cases hinj e)
    | inp => exact match_ne_self hin (hntv .inp)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | c_ => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | e => exact match_ne_self he (fun e => by cases hinj e)
    | q => exact match_ne_self_symm he (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact sinkRest_no_single htqI htq t
  | hSing =>
    rcases h with ⟨rfl, hh, hs, hin, hc, he, htin, htq⟩
    refine ⟨fun _ _ => hh, fun pv h1 h2 h3 hpv => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | h => exact absurd rfl hpv
    | s => exact match_ne_self hs (fun e => by cases hinj e)
    | x => exact match_ne_self_symm hs (fun e => by cases hinj e)
    | inp => exact match_ne_self hin (hntv .inp)
    | c_ => exact match_ne_self hc (hntu .c_)
    | e => exact match_ne_self he (fun e => by cases hinj e)
    | q => exact match_ne_self_symm he (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact sinkRest_no_single htqI htq t
  | qSing =>
    rcases h with ⟨rfl, hq, hs, hin, hc, hh, htin, htq⟩
    refine ⟨fun _ _ => hq, fun pv h1 h2 h3 hpv => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | q => exact absurd rfl hpv
    | s => exact match_ne_self hs (fun e => by cases hinj e)
    | x => exact match_ne_self_symm hs (fun e => by cases hinj e)
    | inp => exact match_ne_self hin (hntv .inp)
    | c_ => exact match_ne_self hc (hntu .c_)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | e => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact sinkRest_no_single htqI htq t
  | tqCyc =>
    rcases h with ⟨htq, hs, hin, hc, hh, htin⟩
    obtain ⟨htau, hts⟩ := sinkCyc_single htqI (fun t e => by cases hinj e) htq
    refine ⟨fun _ _ => htau, fun pv h1 h2 h3 hpv => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | q => exact match_ne_self_symm htq.1 (fun e => by cases hinj e)
    | s => exact match_ne_self hs (fun e => by cases hinj e)
    | x => exact match_ne_self_symm hs (fun e => by cases hinj e)
    | inp => exact match_ne_self hin (hntv .inp)
    | c_ => exact match_ne_self hc (hntu .c_)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | e => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact hts t hpv
  | xSing =>
    rcases h with ⟨rfl, hx, hq, hin, hc, hh, htin, htq⟩
    refine ⟨fun _ _ => hx, fun pv h1 h2 h3 hpv => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | x => exact absurd rfl hpv
    | q => exact match_ne_self hq (fun e => by cases hinj e)
    | s => exact match_ne_self_symm hq (fun e => by cases hinj e)
    | inp => exact match_ne_self hin (hntv .inp)
    | c_ => exact match_ne_self hc (hntu .c_)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | e => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact sinkRest_no_single htqI htq t
  | cBit =>
    rcases h with ⟨hq, hx, hc, hh, htin, htq⟩
    refine ⟨fun _ hne => absurd rfl hne, fun pv h1 h2 h3 _ => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | q => exact match_ne_self hq (fun e => by cases hinj e)
    | s => exact match_ne_self_symm hq (fun e => by cases hinj e)
    | x => exact match_ne_self hx (fun e => by cases hinj e)
    | inp => exact match_ne_self_symm hx (fun e => by cases hinj e)
    | c_ => exact match_ne_self hc (hntu .c_)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | e => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact sinkRest_no_single htqI htq t
  | cSing =>
    rcases h with ⟨rfl, hc, hq, hx, hh, htin, htq⟩
    refine ⟨fun _ _ => hc, fun pv h1 h2 h3 hpv => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | c_ => exact absurd rfl hpv
    | q => exact match_ne_self hq (fun e => by cases hinj e)
    | s => exact match_ne_self_symm hq (fun e => by cases hinj e)
    | x => exact match_ne_self hx (fun e => by cases hinj e)
    | inp => exact match_ne_self_symm hx (fun e => by cases hinj e)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | e => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact sinkRest_no_single htqI htq t
  | eSing =>
    rcases h with ⟨rfl, he, hq, hx, hh, htin, htq⟩
    refine ⟨fun _ _ => he, fun pv h1 h2 h3 hpv => ?_⟩
    cases pv with
    | ent | d | out => simp at h1 h2 h3
    | e => exact absurd rfl hpv
    | q => exact match_ne_self hq (fun e => by cases hinj e)
    | s => exact match_ne_self_symm hq (fun e => by cases hinj e)
    | x => exact match_ne_self hx (fun e => by cases hinj e)
    | inp => exact match_ne_self_symm hx (fun e => by cases hinj e)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | c_ => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single htinI htin t
    | tq t => exact sinkRest_no_single htqI htq t

theorem portQuietDiv_single {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hinj : Function.Injective lift) (hntu : ∀ pv, lift pv ≠ portTu Φ k v kind slot)
    (h : PortQuietDiv Φ k v kind slot lift div τ μ) :
    (div = some ⟨v, kind, slot⟩ → μ.val τ = τ) ∧
    ∀ pv : PortV, (div = none ∨ lift pv ≠ τ) → μ.val (lift pv) ≠ lift pv := by
  unfold PortQuietDiv at h
  split_ifs at h with hd
  · obtain ⟨h1, h2⟩ := portDiv_single hinj hntu h
    refine ⟨fun _ => h1, fun pv hp => ?_⟩
    rcases hp with rfl | hne
    · cases hd
    · exact h2 pv hne
  · exact ⟨fun e => absurd e hd, fun pv _ => portRest_no_single hinj h pv⟩

theorem portReturned_no_single {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind}
    {caller ret : QBFV Φ k} {lift : PortV → QBFV Φ k}
    {a_in a : Fin Φ.qprefix.length → Bool} {μ : Matching (QBFV Φ k)}
    (hinj : Function.Injective lift) (hnc : ∀ pv, lift pv ≠ caller) (hnr : ∀ pv, lift pv ≠ ret)
    (h : PortReturned v kind caller ret lift a_in a μ) :
    ∀ pv : PortV, μ.val (lift pv) ≠ lift pv := by
  rcases h with ⟨_, hent, hout, hd, hq, hx, hh, htin, htq⟩
  intro pv; cases pv with
  | ent => exact match_ne_self hent (hnc .ent)
  | out => exact match_ne_self hout (hnr .out)
  | d => exact match_ne_self hd (fun e => by cases hinj e)
  | e => exact match_ne_self_symm hd (fun e => by cases hinj e)
  | q => exact match_ne_self hq (fun e => by cases hinj e)
  | s => exact match_ne_self_symm hq (fun e => by cases hinj e)
  | x => exact match_ne_self hx (fun e => by cases hinj e)
  | inp => exact match_ne_self_symm hx (fun e => by cases hinj e)
  | h => exact match_ne_self hh (fun e => by cases hinj e)
  | c_ => exact match_ne_self_symm hh (fun e => by cases hinj e)
  | tin t => exact sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htin t
  | tq t => exact sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htq t

theorem portUnwind_single {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {ret : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (hinj : Function.Injective lift) (hnr : ∀ pv, lift pv ≠ ret)
    (hntv : ∀ pv, lift pv ≠ portTv Φ k v kind slot) (hntu : ∀ pv, lift pv ≠ portTu Φ k v kind slot)
    (h : PortUnwind Φ k v kind slot ret lift div a_in a br τ μ) :
    (∀ req, br = some req → req.pid = ⟨v, kind, slot⟩) ∧
    ((br = none ∨ ∀ req, br = some req → req.mode = .both) → μ.val τ = τ) ∧
    ∀ pv : PortV, lift pv ≠ τ → μ.val (lift pv) ≠ lift pv := by
  rcases h with ⟨_, hout, h1 | h2 | h3⟩
  · rcases h1 with ⟨_, rfl, rfl, hent, hd, hq, hx, hh, htin, htq⟩
    refine ⟨fun _ e => (by cases e), fun _ => hent, fun pv hpv => ?_⟩
    cases pv with
    | ent => exact absurd rfl hpv
    | out => exact match_ne_self hout (hnr .out)
    | d => exact match_ne_self hd (fun e => by cases hinj e)
    | e => exact match_ne_self_symm hd (fun e => by cases hinj e)
    | q => exact match_ne_self hq (fun e => by cases hinj e)
    | s => exact match_ne_self_symm hq (fun e => by cases hinj e)
    | x => exact match_ne_self hx (fun e => by cases hinj e)
    | inp => exact match_ne_self_symm hx (fun e => by cases hinj e)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | c_ => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htin t
    | tq t => exact sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htq t
  · rcases h2 with ⟨_, rfl, rfl, hd, hent, hx, hh, he, htin, htq⟩
    refine ⟨fun _ e => (by cases e), fun _ => hd, fun pv hpv => ?_⟩
    cases pv with
    | d => exact absurd rfl hpv
    | out => exact match_ne_self hout (hnr .out)
    | ent => exact match_ne_self hent (fun e => by cases hinj e)
    | s => exact match_ne_self_symm hent (fun e => by cases hinj e)
    | x => exact match_ne_self hx (fun e => by cases hinj e)
    | inp => exact match_ne_self_symm hx (fun e => by cases hinj e)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | c_ => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | e => exact match_ne_self he (fun e => by cases hinj e)
    | q => exact match_ne_self_symm he (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htin t
    | tq t => exact sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htq t
  · rcases h3 with ⟨hd, pk, hgeom, rfl, _⟩
    obtain ⟨htau, hns⟩ := portCoreGeom_single hinj hntv hntu hgeom
    refine ⟨fun req e => ?_, fun hcond => ?_, fun pv hpv => ?_⟩
    · cases pk <;> simp [PortCoreKind.bitReq] at e <;> rcases e with rfl <;> rfl
    · apply htau
      · intro e; subst e; rcases hcond with h0 | h1
        · cases h0
        · have := h1 _ rfl; cases this
      · intro e; subst e; rcases hcond with h0 | h1
        · cases h0
        · have := h1 _ rfl; cases this
    · cases pv with
      | ent => exact match_ne_self_symm hd (fun e => by cases hinj e)
      | d => exact match_ne_self hd (fun e => by cases hinj e)
      | out => exact match_ne_self hout (hnr .out)
      | _ => exact hns _ (by simp) (by simp) (by simp) hpv

theorem portActive_single {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {kind : PortKind} {slot : ℕ}
    {caller : QBFV Φ k} {lift : PortV → QBFV Φ k} {div : Option (PortId Φ)}
    {a_in a : Fin Φ.qprefix.length → Bool} {br : Option (BitReq Φ)} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)}
    (hinj : Function.Injective lift) (hnc : ∀ pv, lift pv ≠ caller)
    (hntv : ∀ pv, lift pv ≠ portTv Φ k v kind slot) (hntu : ∀ pv, lift pv ≠ portTu Φ k v kind slot)
    (h : PortActive Φ k v kind slot caller lift div a_in a br τ μ) :
    (∀ req, br = some req → req.pid = ⟨v, kind, slot⟩) ∧
    ((br = none ∨ ∀ req, br = some req → req.mode = .both) → μ.val τ = τ) ∧
    ∀ pv : PortV, lift pv ≠ τ → μ.val (lift pv) ≠ lift pv := by
  rcases h with ⟨hent, h1 | h2⟩
  · rcases h1 with ⟨_, rfl, _, rfl, hout, hd, hq, hx, hh, htin, htq⟩
    refine ⟨fun _ e => (by cases e), fun _ => hout, fun pv hpv => ?_⟩
    cases pv with
    | out => exact absurd rfl hpv
    | ent => exact match_ne_self hent (hnc .ent)
    | d => exact match_ne_self hd (fun e => by cases hinj e)
    | e => exact match_ne_self_symm hd (fun e => by cases hinj e)
    | q => exact match_ne_self hq (fun e => by cases hinj e)
    | s => exact match_ne_self_symm hq (fun e => by cases hinj e)
    | x => exact match_ne_self hx (fun e => by cases hinj e)
    | inp => exact match_ne_self_symm hx (fun e => by cases hinj e)
    | h => exact match_ne_self hh (fun e => by cases hinj e)
    | c_ => exact match_ne_self_symm hh (fun e => by cases hinj e)
    | tin t => exact sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htin t
    | tq t => exact sinkRest_no_single (fun _ _ e => by cases hinj e; rfl) htq t
  · rcases h2 with ⟨hd, pk, hgeom, _, rfl, _⟩
    obtain ⟨htau, hns⟩ := portCoreGeom_single hinj hntv hntu hgeom
    refine ⟨fun req e => ?_, fun hcond => ?_, fun pv hpv => ?_⟩
    · cases pk <;> simp [PortCoreKind.bitReq] at e <;> rcases e with rfl <;> rfl
    · apply htau
      · intro e; subst e; rcases hcond with h0 | h1
        · cases h0
        · have := h1 _ rfl; cases this
      · intro e; subst e; rcases hcond with h0 | h1
        · cases h0
        · have := h1 _ rfl; cases this
    · cases pv with
      | ent => exact match_ne_self hent (hnc .ent)
      | d => exact match_ne_self hd (fun e => by cases hinj e)
      | out => exact match_ne_self_symm hd (fun e => by cases hinj e)
      | _ => exact hns _ (by simp) (by simp) (by simp) hpv

theorem modQuietDiv_single {Φ : QBF} {k : ℕ} :
    ∀ (M : Prog Φ.qprefix.length) {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    {div : Option (PortId Φ)} {a : Fin Φ.qprefix.length → Bool} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)},
    ModCtx Φ k M caller ret lift →
    ModQuietDiv Φ k M lift div a τ μ →
    (∀ dpid f, div = some dpid → findPort M dpid.v dpid.kind dpid.slot = some f → μ.val τ = τ) ∧
    ∀ u : ModV M, (div = none ∨ lift u ≠ τ) → μ.val (lift u) ≠ lift u
  | .noop, _, _, lift, _, _, _, _, ctx, h => by
      refine ⟨fun _ _ _ hf => by simp [findPort] at hf, fun u _ => ?_⟩
      cases u
      · exact match_ne_self h (fun e => by cases ctx.inj e)
      · exact match_ne_self_symm h (fun e => by cases ctx.inj e)
  | .fail, _, _, lift, _, _, _, _, ctx, ⟨h1, h2, hs⟩ => by
      refine ⟨fun _ _ _ hf => by simp [findPort] at hf, fun u _ => ?_⟩
      cases u with
      | ent => exact match_ne_self h1 (fun e => by cases ctx.inj e)
      | inp => exact match_ne_self_symm h1 (fun e => by cases ctx.inj e)
      | om => exact match_ne_self h2 (fun e => by cases ctx.inj e)
      | out => exact match_ne_self_symm h2 (fun e => by cases ctx.inj e)
      | sink t => exact sinkRest_no_single (fun _ _ e => by cases ctx.inj e; rfl) hs t
  | .port v kind slot, _, _, lift, div, _, τ, μ, ctx, h => by
      obtain ⟨hdiv, hns⟩ := portQuietDiv_single ctx.inj (fun pv => ctx.ne_bit pv _) h
      refine ⟨fun ⟨dv, dk, ds⟩ f hd hf => ?_, hns⟩
      simp only [findPort] at hf
      split_ifs at hf with hcond
      · rcases hcond with ⟨rfl, rfl, rfl⟩; exact hdiv hd
  | .seq2 m0 m1, _, _, lift, div, _, τ, μ, ctx, ⟨h1, h2, h3, hq0, hq1⟩ => by
      obtain ⟨hd0, hn0⟩ := modQuietDiv_single m0 (modCtx_seq0 ctx) hq0
      obtain ⟨hd1, hn1⟩ := modQuietDiv_single m1 (modCtx_seq1 ctx) hq1
      refine ⟨fun dpid f hd hf => ?_, fun u hu => ?_⟩
      · simp only [findPort] at hf
        cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
        | some f0 => exact hd0 dpid f0 hd hf0
        | none =>
          simp only [hf0, Option.map_eq_some_iff] at hf
          rcases hf with ⟨f1, hf1, _⟩; exact hd1 dpid f1 hd hf1
      · rcases u with s | (z | z)
        · cases s
          · exact match_ne_self h1 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm h1 (fun e => by cases ctx.inj e)
          · exact match_ne_self h2 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm h2 (fun e => by cases ctx.inj e)
          · exact match_ne_self h3 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm h3 (fun e => by cases ctx.inj e)
        · exact hn0 z hu
        · exact hn1 z hu
  | .choice m0 m1, _, _, lift, div, _, τ, μ, ctx, ⟨h1, h2, hq0, hq1⟩ => by
      obtain ⟨hd0, hn0⟩ := modQuietDiv_single m0 (modCtx_choice0 ctx) hq0
      obtain ⟨hd1, hn1⟩ := modQuietDiv_single m1 (modCtx_choice1 ctx) hq1
      refine ⟨fun dpid f hd hf => ?_, fun u hu => ?_⟩
      · simp only [findPort] at hf
        cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
        | some f0 => exact hd0 dpid f0 hd hf0
        | none =>
          simp only [hf0, Option.map_eq_some_iff] at hf
          rcases hf with ⟨f1, hf1, _⟩; exact hd1 dpid f1 hd hf1
      · rcases u with c | (z | z)
        · cases c
          · exact match_ne_self h1 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm h1 (fun e => by cases ctx.inj e)
          · exact match_ne_self h2 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm h2 (fun e => by cases ctx.inj e)
        · exact hn0 z hu
        · exact hn1 z hu
  | .forallVar v s0 s1 body, _, _, lift, div, _, τ, μ, ctx,
      ⟨_, he, hm0, hm1, hm2, hm3, hde, hmbt, hmb0, hmb1, hqb, hp0, hp1, hp2, hp3⟩ => by
      obtain ⟨hdb, hnb⟩ := modQuietDiv_single body (modCtx_forall_body ctx) hqb
      have injP (i : Fin 4) : Function.Injective (fun pv => lift (.inr (.inr (i, pv)))) :=
        fun _ _ e => by cases ctx.inj e; rfl
      have ntuP (i : Fin 4) (kd : PortKind) (sl : ℕ) :
          ∀ pv, lift (.inr (.inr (i, pv))) ≠ portTu Φ k v kd sl := fun pv => ctx.ne_bit _ _
      obtain ⟨hd0, hn0⟩ := portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0
      obtain ⟨hd1, hn1⟩ := portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1
      obtain ⟨hd2, hn2⟩ := portQuietDiv_single (injP 2) (ntuP 2 .f01 0) hp2
      obtain ⟨hd3, hn3⟩ := portQuietDiv_single (injP 3) (ntuP 3 .f10 0) hp3
      refine ⟨fun ⟨dv, dk, ds⟩ f hd hf => ?_, fun u hu => ?_⟩
      · rcases findPort_forallVar_cases hf with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
            ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨fb, hfb, _⟩
        · exact hd0 hd
        · exact hd1 hd
        · exact hd2 hd
        · exact hd3 hd
        · exact hdb ⟨dv, dk, ds⟩ fb hd hfb
      · rcases u with f | (z | ⟨⟨i, hi⟩, pv⟩)
        · cases f with
          | ent => exact match_ne_self he (fun e => by cases ctx.inj e)
          | de => exact match_ne_self hde (fun e => by cases ctx.inj e)
          | di => exact match_ne_self_symm hde (fun e => by cases ctx.inj e)
          | mbt => exact match_ne_self hmbt (fun e => by cases ctx.inj e)
          | be => exact match_ne_self_symm hmbt (fun e => by cases ctx.inj e)
          | mb0 => exact match_ne_self hmb0 (fun e => by cases ctx.inj e)
          | o0 => exact match_ne_self_symm hmb0 (fun e => by cases ctx.inj e)
          | mb1 => exact match_ne_self hmb1 (fun e => by cases ctx.inj e)
          | o1 => exact match_ne_self_symm hmb1 (fun e => by cases ctx.inj e)
          | p j =>
            rcases j with ⟨j, hj⟩
            match j, hj with
            | 0, _ => exact match_ne_self_symm he (fun e => by cases ctx.inj e)
            | 1, _ => exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
            | 2, _ => exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
            | 3, _ => exact match_ne_self_symm hm2 (fun e => by cases ctx.inj e)
            | 4, _ => exact match_ne_self_symm hm3 (fun e => by cases ctx.inj e)
          | m j =>
            rcases j with ⟨j, hj⟩
            match j, hj with
            | 0, _ => exact match_ne_self hm0 (fun e => by cases ctx.inj e)
            | 1, _ => exact match_ne_self hm1 (fun e => by cases ctx.inj e)
            | 2, _ => exact match_ne_self hm2 (fun e => by cases ctx.inj e)
            | 3, _ => exact match_ne_self hm3 (fun e => by cases ctx.inj e)
        · exact hnb z hu
        · match i, hi with
          | 0, _ => exact hn0 pv hu
          | 1, _ => exact hn1 pv hu
          | 2, _ => exact hn2 pv hu
          | 3, _ => exact hn3 pv hu

theorem modReturned_no_single {Φ : QBF} {k : ℕ} :
    ∀ (M : Prog Φ.qprefix.length) {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    {a_in a : Fin Φ.qprefix.length → Bool} {μ : Matching (QBFV Φ k)},
    ModCtx Φ k M caller ret lift →
    ModReturned Φ k M caller ret lift a_in a μ →
    ∀ u : ModV M, μ.val (lift u) ≠ lift u
  | .noop, _, _, _, _, _, _, ctx, ⟨_, he, ho⟩ => fun u => by
      cases u
      · exact match_ne_self he (ctx.ne_caller _)
      · exact match_ne_self ho (ctx.ne_ret _)
  | .fail, _, _, _, _, _, _, _, h => False.elim h
  | .port _ _ _, _, _, _, _, _, _, ctx, h =>
      portReturned_no_single ctx.inj ctx.ne_caller ctx.ne_ret h
  | .seq2 m0 m1, _, _, lift, _, _, _, ctx, ⟨_, he, hp2, hm0, hm1, hq0, hq1⟩ => by
      have hn0 := (modQuietDiv_single m0 (modCtx_seq0 ctx) hq0).2
      have hn1 := (modQuietDiv_single m1 (modCtx_seq1 ctx) hq1).2
      intro u; rcases u with s | (z | z)
      · cases s
        · exact match_ne_self he (ctx.ne_caller _)
        · exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
        · exact match_ne_self hm0 (fun e => by cases ctx.inj e)
        · exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
        · exact match_ne_self hm1 (fun e => by cases ctx.inj e)
        · exact match_ne_self hp2 (ctx.ne_ret _)
      · exact hn0 z (Or.inl rfl)
      · exact hn1 z (Or.inl rfl)
  | .choice m0 m1, _, _, lift, _, _, _, ctx, ⟨_, he, ho, hi, hq0, hq1⟩ => by
      have hn0 := (modQuietDiv_single m0 (modCtx_choice0 ctx) hq0).2
      have hn1 := (modQuietDiv_single m1 (modCtx_choice1 ctx) hq1).2
      intro u; rcases u with c | (z | z)
      · cases c
        · exact match_ne_self he (ctx.ne_caller _)
        · exact match_ne_self hi (fun e => by cases ctx.inj e)
        · exact match_ne_self_symm hi (fun e => by cases ctx.inj e)
        · exact match_ne_self ho (ctx.ne_ret _)
      · exact hn0 z (Or.inl rfl)
      · exact hn1 z (Or.inl rfl)
  | .forallVar _ _ _ body, _, _, lift, _, _, _, ctx,
      ⟨_, _, he, hp4, hm0, hm1, hm2, hm3, hde, hmbt, hmb0, hmb1, hqb, hp0, hp1, hp2, hp3⟩ => by
      have hnb := (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2
      have injP (i : Fin 4) : Function.Injective (fun pv => lift (.inr (.inr (i, pv)))) :=
        fun _ _ e => by cases ctx.inj e; rfl
      intro u; rcases u with f | (z | ⟨⟨i, hi⟩, pv⟩)
      · cases f with
        | ent => exact match_ne_self he (ctx.ne_caller _)
        | de => exact match_ne_self hde (fun e => by cases ctx.inj e)
        | di => exact match_ne_self_symm hde (fun e => by cases ctx.inj e)
        | mbt => exact match_ne_self hmbt (fun e => by cases ctx.inj e)
        | be => exact match_ne_self_symm hmbt (fun e => by cases ctx.inj e)
        | mb0 => exact match_ne_self hmb0 (fun e => by cases ctx.inj e)
        | o0 => exact match_ne_self_symm hmb0 (fun e => by cases ctx.inj e)
        | mb1 => exact match_ne_self hmb1 (fun e => by cases ctx.inj e)
        | o1 => exact match_ne_self_symm hmb1 (fun e => by cases ctx.inj e)
        | p j =>
          rcases j with ⟨j, hj⟩
          match j, hj with
          | 0, _ => exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
          | 1, _ => exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
          | 2, _ => exact match_ne_self_symm hm2 (fun e => by cases ctx.inj e)
          | 3, _ => exact match_ne_self_symm hm3 (fun e => by cases ctx.inj e)
          | 4, _ => exact match_ne_self hp4 (ctx.ne_ret _)
        | m j =>
          rcases j with ⟨j, hj⟩
          match j, hj with
          | 0, _ => exact match_ne_self hm0 (fun e => by cases ctx.inj e)
          | 1, _ => exact match_ne_self hm1 (fun e => by cases ctx.inj e)
          | 2, _ => exact match_ne_self hm2 (fun e => by cases ctx.inj e)
          | 3, _ => exact match_ne_self hm3 (fun e => by cases ctx.inj e)
      · exact hnb z (Or.inl rfl)
      · match i, hi with
        | 0, _ => exact portRest_no_single (injP 0) hp0 pv
        | 1, _ => exact portRest_no_single (injP 1) hp1 pv
        | 2, _ => exact portRest_no_single (injP 2) hp2 pv
        | 3, _ => exact portRest_no_single (injP 3) hp3 pv

theorem modUnwind_single {Φ : QBF} {k : ℕ} :
    ∀ (M : Prog Φ.qprefix.length) {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    {div : Option (PortId Φ)} {a_in a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)},
    ModCtx Φ k M caller ret lift →
    ModUnwind Φ k M ret lift div a_in a br τ μ →
    ((br = none ∨ ∀ req, br = some req → req.mode = .both) → μ.val τ = τ) ∧
    (∀ dpid f, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) →
      findPort M dpid.v dpid.kind dpid.slot = some f → μ.val τ = τ) ∧
    ∀ u : ModV M, lift u ≠ τ → μ.val (lift u) ≠ lift u
  | .noop, _, _, lift, _, _, _, _, _, _, ctx, ⟨_, rfl, _, rfl, he, ho⟩ => by
      refine ⟨fun _ => he, fun _ _ _ _ hf => by simp [findPort] at hf, fun u hu => ?_⟩
      cases u
      · exact absurd rfl hu
      · exact match_ne_self ho (ctx.ne_ret _)
  | .fail, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .port v kind slot, _, _, lift, div, _, _, br, τ, μ, ctx, h => by
      obtain ⟨hpid, htau, hns⟩ := portUnwind_single ctx.inj ctx.ne_ret
        (fun pv => ctx.ne_bit pv _) (fun pv => ctx.ne_bit pv _) h
      refine ⟨htau, fun ⟨dv, dk, ds⟩ f hd hne hf => ?_, hns⟩
      simp only [findPort] at hf
      split_ifs at hf with hc
      rcases hc with ⟨rfl, rfl, rfl⟩
      rcases h with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, pk, _, rfl, hbn⟩⟩
      · cases hd
      · cases hd
      · cases hreq : pk.bitReq ⟨v, kind, slot⟩ with
        | none => exact absurd (hbn hreq) (by rw [hd]; simp)
        | some req => exact absurd (hpid req hreq).symm (hne req hreq)
  | .seq2 m0 m1, _, _, lift, _, _, _, _, τ, μ, ctx, ⟨rfl, rfl, _, hp2, hq0, hq1, hcase⟩ => by
      have hn0 := (modQuietDiv_single m0 (modCtx_seq0 ctx) hq0).2
      have hn1 := (modQuietDiv_single m1 (modCtx_seq1 ctx) hq1).2
      have htau : μ.val τ = τ := by
        rcases hcase with ⟨rfl, h, _, _⟩ | ⟨rfl, h, _, _⟩ | ⟨rfl, h, _, _⟩ <;> exact h
      refine ⟨fun _ => htau, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
      rcases u with s | (z | z)
      · rcases hcase with ⟨rfl, _, hm0, hm1⟩ | ⟨rfl, _, he, hm1⟩ | ⟨rfl, _, he, hm0⟩
        · cases s with
          | ent => exact absurd rfl hu
          | p0 => exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
          | m0 => exact match_ne_self hm0 (fun e => by cases ctx.inj e)
          | p1 => exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
          | m1 => exact match_ne_self hm1 (fun e => by cases ctx.inj e)
          | p2 => exact match_ne_self hp2 (ctx.ne_ret _)
        · cases s with
          | m0 => exact absurd rfl hu
          | ent => exact match_ne_self he (fun e => by cases ctx.inj e)
          | p0 => exact match_ne_self_symm he (fun e => by cases ctx.inj e)
          | p1 => exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
          | m1 => exact match_ne_self hm1 (fun e => by cases ctx.inj e)
          | p2 => exact match_ne_self hp2 (ctx.ne_ret _)
        · cases s with
          | m1 => exact absurd rfl hu
          | ent => exact match_ne_self he (fun e => by cases ctx.inj e)
          | p0 => exact match_ne_self_symm he (fun e => by cases ctx.inj e)
          | m0 => exact match_ne_self hm0 (fun e => by cases ctx.inj e)
          | p1 => exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
          | p2 => exact match_ne_self hp2 (ctx.ne_ret _)
      · exact hn0 z (Or.inl rfl)
      · exact hn1 z (Or.inl rfl)
  | .choice m0 m1, _, _, lift, _, _, _, _, τ, μ, ctx, ⟨rfl, rfl, _, ho, hq0, hq1, hcase⟩ => by
      have hn0 := (modQuietDiv_single m0 (modCtx_choice0 ctx) hq0).2
      have hn1 := (modQuietDiv_single m1 (modCtx_choice1 ctx) hq1).2
      have htau : μ.val τ = τ := by rcases hcase with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ <;> exact h
      refine ⟨fun _ => htau, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
      rcases u with c | (z | z)
      · rcases hcase with ⟨rfl, _, hi⟩ | ⟨rfl, _, he⟩
        · cases c with
          | ent => exact absurd rfl hu
          | inp => exact match_ne_self hi (fun e => by cases ctx.inj e)
          | m => exact match_ne_self_symm hi (fun e => by cases ctx.inj e)
          | out => exact match_ne_self ho (ctx.ne_ret _)
        · cases c with
          | m => exact absurd rfl hu
          | ent => exact match_ne_self he (fun e => by cases ctx.inj e)
          | inp => exact match_ne_self_symm he (fun e => by cases ctx.inj e)
          | out => exact match_ne_self ho (ctx.ne_ret _)
      · exact hn0 z (Or.inl rfl)
      · exact hn1 z (Or.inl rfl)
  | .forallVar _ _ _ body, _, _, lift, _, _, _, _, τ, μ, ctx,
      ⟨rfl, rfl, _, _, hp4, ⟨hde, hmbt, hmb0, hmb1⟩, hqb, hp0, hp1, hp2, hp3, hcase⟩ => by
      have hnb := (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2
      have injP (i : Fin 4) : Function.Injective (fun pv => lift (.inr (.inr (i, pv)))) :=
        fun _ _ e => by cases ctx.inj e; rfl
      have htau : μ.val τ = τ := by
        rcases hcase with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ <;> exact h
      refine ⟨fun _ => htau, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
      rcases u with f | (z | ⟨⟨i, hi⟩, pv⟩)
      · cases f with
        | de => exact match_ne_self hde (fun e => by cases ctx.inj e)
        | di => exact match_ne_self_symm hde (fun e => by cases ctx.inj e)
        | mbt => exact match_ne_self hmbt (fun e => by cases ctx.inj e)
        | be => exact match_ne_self_symm hmbt (fun e => by cases ctx.inj e)
        | mb0 => exact match_ne_self hmb0 (fun e => by cases ctx.inj e)
        | o0 => exact match_ne_self_symm hmb0 (fun e => by cases ctx.inj e)
        | mb1 => exact match_ne_self hmb1 (fun e => by cases ctx.inj e)
        | o1 => exact match_ne_self_symm hmb1 (fun e => by cases ctx.inj e)
        | ent =>
          rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _, h, _⟩ | ⟨rfl, _, h, _⟩ | ⟨rfl, _, h, _⟩ | ⟨rfl, _, h, _⟩
          · exact absurd rfl hu
          · exact match_ne_self h (fun e => by cases ctx.inj e)
          · exact match_ne_self h (fun e => by cases ctx.inj e)
          · exact match_ne_self h (fun e => by cases ctx.inj e)
          · exact match_ne_self h (fun e => by cases ctx.inj e)
        | p j =>
          rcases j with ⟨j, hj⟩
          match j, hj with
          | 0, _ =>
            rcases hcase with ⟨rfl, _, h, _⟩ | ⟨rfl, _, h, _⟩ | ⟨rfl, _, h, _⟩ | ⟨rfl, _, h, _⟩ | ⟨rfl, _, h, _⟩ <;>
              exact match_ne_self_symm h (fun e => by cases ctx.inj e)
          | 1, _ =>
            rcases hcase with ⟨rfl, _, _, h, _⟩ | ⟨rfl, _, _, h, _⟩ | ⟨rfl, _, _, h, _⟩ | ⟨rfl, _, _, h, _⟩ | ⟨rfl, _, _, h, _⟩ <;>
              exact match_ne_self_symm h (fun e => by cases ctx.inj e)
          | 2, _ =>
            rcases hcase with ⟨rfl, _, _, _, h, _⟩ | ⟨rfl, _, _, _, h, _⟩ | ⟨rfl, _, _, _, h, _⟩ | ⟨rfl, _, _, _, h, _⟩ | ⟨rfl, _, _, _, h, _⟩ <;>
              exact match_ne_self_symm h (fun e => by cases ctx.inj e)
          | 3, _ =>
            rcases hcase with ⟨rfl, _, _, _, _, h⟩ | ⟨rfl, _, _, _, _, h⟩ | ⟨rfl, _, _, _, _, h⟩ | ⟨rfl, _, _, _, _, h⟩ | ⟨rfl, _, _, _, _, h⟩ <;>
              exact match_ne_self_symm h (fun e => by cases ctx.inj e)
          | 4, _ => exact match_ne_self hp4 (ctx.ne_ret _)
        | m j =>
          rcases j with ⟨j, hj⟩
          match j, hj with
          | 0, _ =>
            rcases hcase with ⟨rfl, _, h, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _, h, _⟩ | ⟨rfl, _, _, h, _⟩ | ⟨rfl, _, _, h, _⟩
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact absurd rfl hu
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact match_ne_self h (fun e => by cases ctx.inj e)
          | 1, _ =>
            rcases hcase with ⟨rfl, _, _, h, _⟩ | ⟨rfl, _, _, h, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _, _, h, _⟩ | ⟨rfl, _, _, _, h, _⟩
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact absurd rfl hu
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact match_ne_self h (fun e => by cases ctx.inj e)
          | 2, _ =>
            rcases hcase with ⟨rfl, _, _, _, h, _⟩ | ⟨rfl, _, _, _, h, _⟩ | ⟨rfl, _, _, _, h, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _, _, _, h⟩
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact absurd rfl hu
            · exact match_ne_self h (fun e => by cases ctx.inj e)
          | 3, _ =>
            rcases hcase with ⟨rfl, _, _, _, _, h⟩ | ⟨rfl, _, _, _, _, h⟩ | ⟨rfl, _, _, _, _, h⟩ | ⟨rfl, _, _, _, _, h⟩ | ⟨rfl, _⟩
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact match_ne_self h (fun e => by cases ctx.inj e)
            · exact absurd rfl hu
      · exact hnb z (Or.inl rfl)
      · match i, hi with
        | 0, _ => exact portRest_no_single (injP 0) hp0 pv
        | 1, _ => exact portRest_no_single (injP 1) hp1 pv
        | 2, _ => exact portRest_no_single (injP 2) hp2 pv
        | 3, _ => exact portRest_no_single (injP 3) hp3 pv

theorem forallDispStage_tau {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    {div : Option (PortId Φ)} {a_stage a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    {bodyActive : Prop}
    (ctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift)
    (hBody : bodyActive →
      ((br = none ∨ ∀ req, br = some req → req.mode = .both) → μ.val τ = τ) ∧
      (∀ dpid f, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) →
        findPort body dpid.v dpid.kind dpid.slot = some f → μ.val τ = τ))
    (him : (im = 0 ∧ kmain = .r0 ∧ smain = s0 ∧ io = 1 ∧ kother = .r1 ∧ sother = s1) ∨
           (im = 1 ∧ kmain = .r1 ∧ smain = s1 ∧ io = 0 ∧ kother = .r0 ∧ sother = s0))
    (h : ForallDispStage Φ k v s0 s1 body lift val pc mc pr mbm om mbo oo im io
      kmain kother smain sother div a_stage a br τ μ bodyActive) :
    ((br = none ∨ ∀ req, br = some req → req.mode = .both) → μ.val τ = τ) ∧
    (∀ dpid f, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) →
      findPort (.forallVar v s0 s1 body) dpid.v dpid.kind dpid.slot = some f → μ.val τ = τ) := by
  have injP (i : Fin 4) : Function.Injective (fun pv => lift (.inr (.inr (i, pv)))) :=
    fun _ _ e => by cases ctx.inj e; rfl
  have ntuP (i : Fin 4) (kd : PortKind) (sl : ℕ) :
      ∀ pv, lift (.inr (.inr (i, pv))) ≠ portTu Φ k v kd sl := fun pv => ctx.ne_bit _ _
  have ntvP (i : Fin 4) (kd : PortKind) (sl : ℕ) :
      ∀ pv, lift (.inr (.inr (i, pv))) ≠ portTv Φ k v kd sl := fun pv => ctx.ne_bit _ _
  have neLP (x : ForallV) (i : Fin 4) (pv : PortV) : lift (.inr (.inr (i, pv))) ≠ lift (.inl x) :=
    fun e => by cases ctx.inj e
  rcases h with ⟨_, hqf01, hqf10, hmain | hret⟩
  · have hdf2 := (portQuietDiv_single (injP 2) (ntuP 2 .f01 0) hqf01).1
    have hdf3 := (portQuietDiv_single (injP 3) (ntuP 3 .f10 0) hqf10).1
    rcases hmain with ⟨_, _, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10⟩
    · rcases h1 with ⟨rfl, _, _, rfl, hdi, _⟩
      exact ⟨fun _ => hdi, fun _ _ hd => (by cases hd)⟩
    · rcases h2 with ⟨_, _, _, _, hp0, hp1, hba⟩
      obtain ⟨htau, hdb⟩ := hBody hba
      have hd0 := (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).1
      have hd1 := (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).1
      refine ⟨htau, fun ⟨dv, dk, ds⟩ f hd hne hf => ?_⟩
      rcases findPort_forallVar_cases hf with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
          ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨fb, hfb, _⟩
      · exact hd0 hd
      · exact hd1 hd
      · exact hdf2 hd
      · exact hdf3 hd
      · exact hdb ⟨dv, dk, ds⟩ fb hd hne hfb
    · rcases h3 with ⟨rfl, _, rfl, hmbt, _⟩
      exact ⟨fun _ => hmbt, fun _ _ hd => (by cases hd)⟩
    · rcases h4 with ⟨_, _, _, _, hu, hp0, hp1⟩
      obtain ⟨htau, hdb, _⟩ := modUnwind_single body (modCtx_forall_body ctx) hu
      have hd0 := (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).1
      have hd1 := (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).1
      refine ⟨htau, fun ⟨dv, dk, ds⟩ f hd hne hf => ?_⟩
      rcases findPort_forallVar_cases hf with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
          ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨fb, hfb, _⟩
      · exact hd0 hd
      · exact hd1 hd
      · exact hdf2 hd
      · exact hdf3 hd
      · exact hdb ⟨dv, dk, ds⟩ fb hd hne hfb
    · rcases h5 with ⟨rfl, _, rfl, hbe, _⟩
      exact ⟨fun _ => hbe, fun _ _ hd => (by cases hd)⟩
    · rcases h6 with ⟨_, _, _, _, _, hqb, hqo, hpa⟩
      obtain ⟨hpid, htau, _⟩ := portActive_single (injP im) (neLP .be im)
        (ntvP im kmain smain) (ntuP im kmain smain) hpa
      have hdb := (modQuietDiv_single body (modCtx_forall_body ctx) hqb).1
      have hdo := (portQuietDiv_single (injP io) (ntuP io kother sother) hqo).1
      have hneMain : ∀ dpid, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) →
          dpid = ⟨v, kmain, smain⟩ → False := by
        intro dpid hd hne hEq
        rcases hpa with ⟨_, ⟨rfl, _⟩ | ⟨_, pk, _, _, rfl, hbn⟩⟩
        · cases hd
        · cases hreq : pk.bitReq ⟨v, kmain, smain⟩ with
          | none => exact absurd (hbn hreq) (by rw [hd]; simp)
          | some req => exact hne req hreq (hEq.trans (hpid req hreq).symm)
      refine ⟨htau, fun ⟨dv, dk, ds⟩ f hd hne hf => ?_⟩
      rcases findPort_forallVar_cases hf with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
          ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨fb, hfb, _⟩
      · rcases him with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact (hneMain _ hd hne rfl).elim
        · exact hdo hd
      · rcases him with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact hdo hd
        · exact (hneMain _ hd hne rfl).elim
      · exact hdf2 hd
      · exact hdf3 hd
      · exact hdb ⟨dv, dk, ds⟩ fb hd hfb
    · rcases h7 with ⟨_, _, _, _, _, hqb, hqm, hpa⟩
      obtain ⟨hpid, htau, _⟩ := portActive_single (injP io) (neLP .be io)
        (ntvP io kother sother) (ntuP io kother sother) hpa
      have hdb := (modQuietDiv_single body (modCtx_forall_body ctx) hqb).1
      have hdm := (portQuietDiv_single (injP im) (ntuP im kmain smain) hqm).1
      have hneOther : ∀ dpid, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) →
          dpid = ⟨v, kother, sother⟩ → False := by
        intro dpid hd hne hEq
        rcases hpa with ⟨_, ⟨rfl, _⟩ | ⟨_, pk, _, _, rfl, hbn⟩⟩
        · cases hd
        · cases hreq : pk.bitReq ⟨v, kother, sother⟩ with
          | none => exact absurd (hbn hreq) (by rw [hd]; simp)
          | some req => exact hne req hreq (hEq.trans (hpid req hreq).symm)
      refine ⟨htau, fun ⟨dv, dk, ds⟩ f hd hne hf => ?_⟩
      rcases findPort_forallVar_cases hf with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
          ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨fb, hfb, _⟩
      · rcases him with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact hdm hd
        · exact (hneOther _ hd hne rfl).elim
      · rcases him with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact (hneOther _ hd hne rfl).elim
        · exact hdm hd
      · exact hdf2 hd
      · exact hdf3 hd
      · exact hdb ⟨dv, dk, ds⟩ fb hd hfb
    · rcases h8 with ⟨rfl, _, rfl, hmbm, _⟩
      exact ⟨fun _ => hmbm, fun _ _ hd => (by cases hd)⟩
    · rcases h9 with ⟨_, _, _, _, _, hpu, hqb, hqo⟩
      obtain ⟨hpid, htau, _⟩ := portUnwind_single (injP im) (neLP om im)
        (ntvP im kmain smain) (ntuP im kmain smain) hpu
      have hdb := (modQuietDiv_single body (modCtx_forall_body ctx) hqb).1
      have hdo := (portQuietDiv_single (injP io) (ntuP io kother sother) hqo).1
      have hneMain : ∀ dpid, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) →
          dpid = ⟨v, kmain, smain⟩ → False := by
        intro dpid hd hne hEq
        rcases hpu with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, pk, _, rfl, hbn⟩⟩
        · cases hd
        · cases hd
        · cases hreq : pk.bitReq ⟨v, kmain, smain⟩ with
          | none => exact absurd (hbn hreq) (by rw [hd]; simp)
          | some req => exact hne req hreq (hEq.trans (hpid req hreq).symm)
      refine ⟨htau, fun ⟨dv, dk, ds⟩ f hd hne hf => ?_⟩
      rcases findPort_forallVar_cases hf with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
          ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨fb, hfb, _⟩
      · rcases him with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact (hneMain _ hd hne rfl).elim
        · exact hdo hd
      · rcases him with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact hdo hd
        · exact (hneMain _ hd hne rfl).elim
      · exact hdf2 hd
      · exact hdf3 hd
      · exact hdb ⟨dv, dk, ds⟩ fb hd hfb
    · rcases h10 with ⟨rfl, _, rfl, hom, _⟩
      exact ⟨fun _ => hom, fun _ _ hd => (by cases hd)⟩
  · rcases hret with ⟨rfl, _, _, _, _, _, ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩⟩ <;>
      exact ⟨fun _ => h, fun _ _ hd => (by cases hd)⟩

theorem forallDispStage_no_single {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    {val : Bool} {pc mc pr mbm om mbo oo : ForallV}
    {im io : Fin 4} {kmain kother : PortKind} {smain sother : ℕ}
    {div : Option (PortId Φ)} {a_stage a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    {bodyActive : Prop}
    (ctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift)
    (hBody : bodyActive →
      ∀ z : ModV body, lift (.inr (.inl z)) ≠ τ → μ.val (lift (.inr (.inl z))) ≠ lift (.inr (.inl z)))
    (hneP : pc ≠ .de ∧ mc ≠ pr ∧ mc ≠ pc ∧ pr ≠ om ∧ pr ≠ oo)
    (hcfg : (mbm = .mb0 ∧ om = .o0 ∧ mbo = .mb1 ∧ oo = .o1 ∧ im = 0 ∧ kmain = .r0 ∧ smain = s0 ∧ io = 1 ∧ kother = .r1 ∧ sother = s1) ∨
            (mbm = .mb1 ∧ om = .o1 ∧ mbo = .mb0 ∧ oo = .o0 ∧ im = 1 ∧ kmain = .r1 ∧ smain = s1 ∧ io = 0 ∧ kother = .r0 ∧ sother = s0))
    (h : ForallDispStage Φ k v s0 s1 body lift val pc mc pr mbm om mbo oo im io
      kmain kother smain sother div a_stage a br τ μ bodyActive) :
    (∀ f : ForallV, f = .de ∨ f = .di ∨ f = .mbt ∨ f = .be ∨ f = mbm ∨ f = om ∨
      f = mbo ∨ f = oo ∨ f = mc ∨ f = pc ∨ f = pr →
      lift (.inl f) ≠ τ → μ.val (lift (.inl f)) ≠ lift (.inl f)) ∧
    (∀ z : ModV body, lift (.inr (.inl z)) ≠ τ → μ.val (lift (.inr (.inl z))) ≠ lift (.inr (.inl z))) ∧
    (∀ (i : Fin 4) (pv : PortV), lift (.inr (.inr (i, pv))) ≠ τ →
      μ.val (lift (.inr (.inr (i, pv)))) ≠ lift (.inr (.inr (i, pv)))) := by
  have injL : Function.Injective (fun f : ForallV => lift (.inl f)) :=
    fun _ _ e => by cases ctx.inj e; rfl
  have injP (i : Fin 4) : Function.Injective (fun pv => lift (.inr (.inr (i, pv)))) :=
    fun _ _ e => by cases ctx.inj e; rfl
  have ntuP (i : Fin 4) (kd : PortKind) (sl : ℕ) :
      ∀ pv, lift (.inr (.inr (i, pv))) ≠ portTu Φ k v kd sl := fun pv => ctx.ne_bit _ _
  have ntvP (i : Fin 4) (kd : PortKind) (sl : ℕ) :
      ∀ pv, lift (.inr (.inr (i, pv))) ≠ portTv Φ k v kd sl := fun pv => ctx.ne_bit _ _
  have neL (x y : ForallV) (hxy : x ≠ y) : lift (.inl x) ≠ lift (.inl y) := fun e => hxy (injL e)
  have neLP (x : ForallV) (i : Fin 4) (pv : PortV) : lift (.inl x) ≠ lift (.inr (.inr (i, pv))) :=
    fun e => by cases ctx.inj e
  have neLB (x : ForallV) (z : ModV body) : lift (.inl x) ≠ lift (.inr (.inl z)) :=
    fun e => by cases ctx.inj e
  have hmbNe : mbm ≠ om ∧ mbo ≠ oo ∧ mbm ≠ .be := by
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> simp
  have hmbFrom (h0 : μ.val (lift (.inl .mb0)) = lift (.inl .o0))
      (h1 : μ.val (lift (.inl .mb1)) = lift (.inl .o1)) :
      μ.val (lift (.inl mbm)) = lift (.inl om) ∧ μ.val (lift (.inl mbo)) = lift (.inl oo) := by
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, _⟩
    · exact ⟨h0, h1⟩
    · exact ⟨h1, h0⟩
  rcases h with ⟨_, hqf01, hqf10, hmain | hret⟩
  · have hnf2 := (portQuietDiv_single (injP 2) (ntuP 2 .f01 0) hqf01).2
    have hnf3 := (portQuietDiv_single (injP 3) (ntuP 3 .f10 0) hqf10).2
    have hports01 (hp0 : ∀ pv, lift (.inr (.inr (0, pv))) ≠ τ → μ.val (lift (.inr (.inr (0, pv)))) ≠ lift (.inr (.inr (0, pv))))
        (hp1 : ∀ pv, lift (.inr (.inr (1, pv))) ≠ τ → μ.val (lift (.inr (.inr (1, pv)))) ≠ lift (.inr (.inr (1, pv)))) :
        ∀ (i : Fin 4) (pv : PortV), lift (.inr (.inr (i, pv))) ≠ τ →
          μ.val (lift (.inr (.inr (i, pv)))) ≠ lift (.inr (.inr (i, pv))) := fun ⟨i, hi⟩ pv hp => by
      match i, hi with
      | 0, _ => exact hp0 pv hp
      | 1, _ => exact hp1 pv hp
      | 2, _ => exact hnf2 pv (Or.inr hp)
      | 3, _ => exact hnf3 pv (Or.inr hp)
    have hportsMO (hpm : ∀ pv, lift (.inr (.inr (im, pv))) ≠ τ → μ.val (lift (.inr (.inr (im, pv)))) ≠ lift (.inr (.inr (im, pv))))
        (hpo : ∀ pv, lift (.inr (.inr (io, pv))) ≠ τ → μ.val (lift (.inr (.inr (io, pv)))) ≠ lift (.inr (.inr (io, pv)))) :
        ∀ (i : Fin 4) (pv : PortV), lift (.inr (.inr (i, pv))) ≠ τ →
          μ.val (lift (.inr (.inr (i, pv)))) ≠ lift (.inr (.inr (i, pv))) := by
      apply hports01 <;> (rcases hcfg with ⟨_, _, _, _, rfl, _, _, rfl, _, _⟩ | ⟨_, _, _, _, rfl, _, _, rfl, _, _⟩ <;> assumption)
    rcases hmain with ⟨hmc, hde, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10⟩
    · rcases h1 with ⟨rfl, _, _, rfl, _, hmbt, h0, h1, hqb, hp0, hp1, _, _⟩
      obtain ⟨hmbm, hmbo⟩ := hmbFrom h0 h1
      refine ⟨fun f hf hne => ?_, fun z hz => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inr hz),
        hports01 (fun pv hp => (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inr hp))
                 (fun pv hp => (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inr hp))⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact absurd rfl hne
      · exact match_ne_self hmbt (neL _ _ (by decide))
      · exact match_ne_self_symm hmbt (neL _ _ (by decide))
      · exact match_ne_self hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self_symm hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
    · rcases h2 with ⟨hdi, hmbt, h0, h1, hp0, hp1, hba⟩
      obtain ⟨hmbm, hmbo⟩ := hmbFrom h0 h1
      refine ⟨fun f hf _ => ?_, hBody hba,
        hports01 (fun pv hp => (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inr hp))
                 (fun pv hp => (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inr hp))⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neLB _ _)
      · exact match_ne_self hmbt (neL _ _ (by decide))
      · exact match_ne_self_symm hmbt (neL _ _ (by decide))
      · exact match_ne_self hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self_symm hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
    · rcases h3 with ⟨rfl, _, rfl, _, hdi, hbe, h0, h1, hretB, hp0, hp1⟩
      obtain ⟨hmbm, hmbo⟩ := hmbFrom h0 h1
      refine ⟨fun f hf hne => ?_, fun z _ => modReturned_no_single body (modCtx_forall_body ctx) hretB z,
        hports01 (fun pv hp => (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inr hp))
                 (fun pv hp => (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inr hp))⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neLB _ _)
      · exact absurd rfl hne
      · exact match_ne_self hbe (neLB _ _)
      · exact match_ne_self hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self_symm hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
    · rcases h4 with ⟨hdi, hbe, h0, h1, hu, hp0, hp1⟩
      obtain ⟨hmbm, hmbo⟩ := hmbFrom h0 h1
      refine ⟨fun f hf _ => ?_, (modUnwind_single body (modCtx_forall_body ctx) hu).2.2,
        hports01 (fun pv hp => (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inr hp))
                 (fun pv hp => (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inr hp))⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neL _ _ (by decide))
      · exact match_ne_self_symm hdi (neL _ _ (by decide))
      · exact match_ne_self hbe (neLB _ _)
      · exact match_ne_self hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self_symm hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
    · rcases h5 with ⟨rfl, _, rfl, _, hdi, h0, h1, _, hqb, hp0, hp1, _, _⟩
      obtain ⟨hmbm, hmbo⟩ := hmbFrom h0 h1
      refine ⟨fun f hf hne => ?_, fun z hz => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inr hz),
        hports01 (fun pv hp => (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inr hp))
                 (fun pv hp => (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inr hp))⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neL _ _ (by decide))
      · exact match_ne_self_symm hdi (neL _ _ (by decide))
      · exact absurd rfl hne
      · exact match_ne_self hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self_symm hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
    · rcases h6 with ⟨hdi, hbe, h0, h1, _, hqb, hqo, hpa⟩
      obtain ⟨hmbm, hmbo⟩ := hmbFrom h0 h1
      refine ⟨fun f hf _ => ?_, fun z hz => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inr hz),
        hportsMO (portActive_single (injP im) (fun pv => (neLP .be im pv).symm) (ntvP im kmain smain) (ntuP im kmain smain) hpa).2.2
                 (fun pv hp => (portQuietDiv_single (injP io) (ntuP io kother sother) hqo).2 pv (Or.inr hp))⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neL _ _ (by decide))
      · exact match_ne_self_symm hdi (neL _ _ (by decide))
      · exact match_ne_self hbe (neLP _ _ _)
      · exact match_ne_self hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self_symm hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
    · rcases h7 with ⟨hdi, hbe, h0, h1, _, hqb, hqm, hpa⟩
      obtain ⟨hmbm, hmbo⟩ := hmbFrom h0 h1
      refine ⟨fun f hf _ => ?_, fun z hz => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inr hz),
        hportsMO (fun pv hp => (portQuietDiv_single (injP im) (ntuP im kmain smain) hqm).2 pv (Or.inr hp))
                 (portActive_single (injP io) (fun pv => (neLP .be io pv).symm) (ntvP io kother sother) (ntuP io kother sother) hpa).2.2⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neL _ _ (by decide))
      · exact match_ne_self_symm hdi (neL _ _ (by decide))
      · exact match_ne_self hbe (neLP _ _ _)
      · exact match_ne_self hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self_symm hmbm (neL _ _ hmbNe.1)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
    · rcases h8 with ⟨rfl, _, rfl, _, hdi, hbe, hom, hmbo, _, hpr, hqb, hqo⟩
      refine ⟨fun f hf hne => ?_, fun z hz => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inr hz),
        hportsMO (fun pv _ => portReturned_no_single (injP im) (fun pv => (neLP .be im pv).symm) (fun pv => (neLP om im pv).symm) hpr pv)
                 (fun pv hp => (portQuietDiv_single (injP io) (ntuP io kother sother) hqo).2 pv (Or.inr hp))⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neL _ _ (by decide))
      · exact match_ne_self_symm hdi (neL _ _ (by decide))
      · exact match_ne_self hbe (neLP _ _ _)
      · exact absurd rfl hne
      · exact match_ne_self hom (neLP _ _ _)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
    · rcases h9 with ⟨hdi, hbe, hom, hmbo, _, hpu, hqb, hqo⟩
      refine ⟨fun f hf _ => ?_, fun z hz => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inr hz),
        hportsMO (portUnwind_single (injP im) (fun pv => (neLP om im pv).symm) (ntvP im kmain smain) (ntuP im kmain smain) hpu).2.2
                 (fun pv hp => (portQuietDiv_single (injP io) (ntuP io kother sother) hqo).2 pv (Or.inr hp))⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neL _ _ (by decide))
      · exact match_ne_self_symm hdi (neL _ _ (by decide))
      · exact match_ne_self hbe (neL _ _ hmbNe.2.2.symm)
      · exact match_ne_self_symm hbe (neL _ _ hmbNe.2.2.symm)
      · exact match_ne_self hom (neLP _ _ _)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
    · rcases h10 with ⟨rfl, _, rfl, _, hdi, hbe, hmbo, _, hqb, hp0, hp1, _, _⟩
      refine ⟨fun f hf hne => ?_, fun z hz => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inr hz),
        hports01 (fun pv hp => (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inr hp))
                 (fun pv hp => (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inr hp))⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neL _ _ (by decide))
      · exact match_ne_self_symm hdi (neL _ _ (by decide))
      · exact match_ne_self hbe (neL _ _ hmbNe.2.2.symm)
      · exact match_ne_self_symm hbe (neL _ _ hmbNe.2.2.symm)
      · exact absurd rfl hne
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.1)
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.1)
  · rcases hret with ⟨rfl, _, _, hom, hmbo, ⟨hqb, hp0, hp1, hp2, hp3⟩, hc⟩
    refine ⟨fun f hf hne => ?_, fun z hz => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inr hz),
      fun ⟨i, hi⟩ pv hp => by
        match i, hi with
        | 0, _ => exact (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inr hp)
        | 1, _ => exact (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inr hp)
        | 2, _ => exact (portQuietDiv_single (injP 2) (ntuP 2 .f01 0) hp2).2 pv (Or.inr hp)
        | 3, _ => exact (portQuietDiv_single (injP 3) (ntuP 3 .f10 0) hp3).2 pv (Or.inr hp)⟩
    rcases hc with ⟨rfl, _, hde, hdi, hbe⟩ | ⟨rfl, _, hmc, hdi, hbe⟩ | ⟨rfl, _, hmc, hde, hbe⟩ | ⟨rfl, _, hmc, hde, hmbt⟩
    · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ hneP.1.symm)
      · exact match_ne_self hdi (neL _ _ (by decide))
      · exact match_ne_self_symm hdi (neL _ _ (by decide))
      · exact match_ne_self hbe (neL _ _ hmbNe.2.2.symm)
      · exact match_ne_self_symm hbe (neL _ _ hmbNe.2.2.symm)
      · exact match_ne_self hom (neL _ _ hneP.2.2.2.1.symm)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact absurd rfl hne
      · exact match_ne_self_symm hde (neL _ _ hneP.1.symm)
      · exact match_ne_self_symm hom (neL _ _ hneP.2.2.2.1.symm)
    · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact match_ne_self hdi (neL _ _ (by decide))
      · exact match_ne_self_symm hdi (neL _ _ (by decide))
      · exact match_ne_self hbe (neL _ _ hmbNe.2.2.symm)
      · exact match_ne_self_symm hbe (neL _ _ hmbNe.2.2.symm)
      · exact match_ne_self hom (neL _ _ hneP.2.2.2.1.symm)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.2.1)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.2.1)
      · exact match_ne_self_symm hom (neL _ _ hneP.2.2.2.1.symm)
    · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ (by decide))
      · exact match_ne_self_symm hde (neL _ _ (by decide))
      · exact absurd rfl hne
      · exact match_ne_self hbe (neL _ _ hmbNe.2.2.symm)
      · exact match_ne_self_symm hbe (neL _ _ hmbNe.2.2.symm)
      · exact match_ne_self hom (neL _ _ hneP.2.2.2.1.symm)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.2.1)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.2.1)
      · exact match_ne_self_symm hom (neL _ _ hneP.2.2.2.1.symm)
    · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact match_ne_self hde (neL _ _ (by decide))
      · exact match_ne_self_symm hde (neL _ _ (by decide))
      · exact match_ne_self hmbt (neL _ _ (by decide))
      · exact match_ne_self_symm hmbt (neL _ _ (by decide))
      · exact absurd rfl hne
      · exact match_ne_self hom (neL _ _ hneP.2.2.2.1.symm)
      · exact match_ne_self hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self_symm hmbo (neL _ _ hmbNe.2.1)
      · exact match_ne_self hmc (neL _ _ hneP.2.2.1)
      · exact match_ne_self_symm hmc (neL _ _ hneP.2.2.1)
      · exact match_ne_self_symm hom (neL _ _ hneP.2.2.2.1.symm)

theorem bitInv_single {Φ : QBF} {k : ℕ} {a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {div : Option (PortId Φ)} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)} (h : BitInv Φ k a br div τ μ) :
    (∀ req, br = some req → div = none → (req.mode = .inOnly ∨ req.mode = .cOnly) → μ.val τ = τ) ∧
    (∀ req dpid, br = some req → div = some dpid →
      dpid ≠ req.pid ∧ ∃ g, findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some g) ∧
    ∀ b : BitV Φ, .inl (.bit b) ≠ τ → μ.val (.inl (.bit b)) ≠ .inl (.bit b) := by
  have hclosed (v : Fin Φ.qprefix.length) (hc : BitClosed Φ k v (a v) μ) (idx : Fin (bitLen Φ v)) :
      μ.val (.inl (.bit ⟨v, idx⟩)) ≠ .inl (.bit ⟨v, idx⟩) := by
    have hm := hc idx
    split_ifs at hm
    · rw [hm]; intro e; simp only [Sum.inl.injEq, CoreV.bit.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
      exact bitMatch1_ne_self Φ v idx e
    · rw [hm]; intro e; simp only [Sum.inl.injEq, CoreV.bit.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
      exact bitMatch0_ne_self Φ v idx e
  rcases h with ⟨hnone, hv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro req hbr hdiv hmode
    have h1 := hv req.pid.v
    rw [hbr] at h1; simp only [↓reduceIte] at h1
    rcases h1 with ⟨a_i, b_i, hb, _, _, hm⟩
    rcases hmode with hm1 | hm2
    · rw [hm1] at hm
      rcases hm.2 with ⟨_, rfl, htau⟩ | ⟨dpid, hd, _⟩
      · exact htau
      · rw [hdiv] at hd; cases hd
    · rw [hm2] at hm
      rcases hm.2 with ⟨_, rfl, htau⟩ | ⟨dpid, hd, _⟩
      · exact htau
      · rw [hdiv] at hd; cases hd
  · intro req dpid hbr hdiv
    have h1 := hv req.pid.v
    rw [hbr] at h1; simp only [↓reduceIte] at h1
    rcases h1 with ⟨a_i, b_i, hb, _, _, hm⟩
    cases hmode : req.mode with
    | both => rw [hmode] at hm; rw [hdiv] at hm; cases hm.1
    | inOnly =>
      rw [hmode] at hm
      rcases hm.2 with ⟨hd, _⟩ | ⟨dp, hd, _, hne, _, g, hg, _⟩
      · rw [hdiv] at hd; cases hd
      · rw [hdiv] at hd; cases hd; exact ⟨hne, g, hg⟩
    | cOnly =>
      rw [hmode] at hm
      rcases hm.2 with ⟨hd, _⟩ | ⟨dp, hd, _, hne, _, g, hg, _⟩
      · rw [hdiv] at hd; cases hd
      · rw [hdiv] at hd; cases hd; exact ⟨hne, g, hg⟩
  · rintro ⟨v, idx⟩ hne
    have h1 := hv v
    cases hbr : br with
    | none => rw [hbr] at h1; exact hclosed v h1 idx
    | some req =>
      rw [hbr] at h1; dsimp only at h1
      split_ifs at h1 with heqv
      · rcases h1 with ⟨a_i, b_i, hb, ⟨haL, hbL, hpar, hsplit⟩, hord, hm⟩
        by_cases hia : idx.val = a_i
        · have hbi : bitV Φ k v a_i haL = .inl (.bit ⟨v, idx⟩) := by
            simp only [bitV]; congr 1; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hia.symm))
          unfold BitOpenOrder at hord; dsimp only at hord
          cases hmode : req.mode with
          | both =>
            rw [hmode] at hm hord
            rcases hord with ⟨rfl, _, _, _⟩
            rcases hm with ⟨_, f, _, htv, _⟩
            have htv_eq : portTv Φ k req.pid.v req.pid.kind req.pid.slot = .inl (.bit ⟨v, idx⟩) := by
              subst heqv; simp only [portTv, Nat.mod_eq_of_lt haL]
              exact congrArg (fun x => Sum.inl (CoreV.bit x)) (Sigma.ext rfl (heq_of_eq (Fin.ext hia.symm)))
            rw [htv_eq] at htv; rw [htv]; intro e; cases e
          | inOnly =>
            rw [hmode] at hm hord
            rcases hord with ⟨rfl, _⟩
            rcases hm.1 with ⟨f, _, htv⟩
            have htv_eq : portTv Φ k req.pid.v req.pid.kind req.pid.slot = .inl (.bit ⟨v, idx⟩) := by
              subst heqv; simp only [portTv, Nat.mod_eq_of_lt haL]
              exact congrArg (fun x => Sum.inl (CoreV.bit x)) (Sigma.ext rfl (heq_of_eq (Fin.ext hia.symm)))
            rw [htv_eq] at htv; rw [htv]; intro e; cases e
          | cOnly =>
            rw [hmode] at hm hord
            rcases hord with ⟨rfl, _⟩
            rcases hm.1 with ⟨f, _, htu⟩
            have htu_eq : portTu Φ k req.pid.v req.pid.kind req.pid.slot = .inl (.bit ⟨v, idx⟩) := by
              subst heqv; simp only [portTu, Nat.mod_eq_of_lt haL]
              exact congrArg (fun x => Sum.inl (CoreV.bit x)) (Sigma.ext rfl (heq_of_eq (Fin.ext hia.symm)))
            rw [htu_eq] at htu; rw [htu]; intro e; cases e
        · by_cases hib : idx.val = b_i
          · have hbi : bitV Φ k v b_i hb = .inl (.bit ⟨v, idx⟩) := by
              simp only [bitV]; congr 1; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hib.symm))
            unfold BitOpenOrder at hord; dsimp only at hord
            cases hmode : req.mode with
            | both =>
              rw [hmode] at hm hord
              rcases hord with ⟨_, rfl, _, _⟩
              rcases hm with ⟨_, f, _, _, htu⟩
              have htu_eq : portTu Φ k req.pid.v req.pid.kind req.pid.slot = .inl (.bit ⟨v, idx⟩) := by
                subst heqv; simp only [portTu, Nat.mod_eq_of_lt hbL]
                exact congrArg (fun x => Sum.inl (CoreV.bit x)) (Sigma.ext rfl (heq_of_eq (Fin.ext hib.symm)))
              rw [htu_eq] at htu; rw [htu]; intro e; cases e
            | inOnly =>
              rw [hmode] at hm
              rcases hm.2 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, g, _, hbg⟩
              · exact absurd hbi.symm hne
              · rw [hbi] at hbg; rw [hbg]; intro e; cases e
            | cOnly =>
              rw [hmode] at hm
              rcases hm.2 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, g, _, hbg⟩
              · exact absurd hbi.symm hne
              · rw [hbi] at hbg; rw [hbg]; intro e; cases e
          · rw [hsplit idx hia hib]; intro e
            simp only [Sum.inl.injEq, CoreV.bit.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
            have hL2 : 2 ≤ bitLen Φ v := by simp [bitLen]
            exact bitSplitMate_ne_self hL2 idx.isLt (congrArg Fin.val e)
      · exact hclosed v h1 idx

theorem forallFlip_single {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length} {s0 s1 : ℕ}
    {body : Prog Φ.qprefix.length} {caller ret : QBFV Φ k}
    {lift : ModV (.forallVar v s0 s1 body) → QBFV Φ k}
    {pc mc pr : ForallV} {ip iother : Fin 4} {kf kother : PortKind}
    {div : Option (PortId Φ)} {a_stage a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (ctx : ModCtx Φ k (.forallVar v s0 s1 body) caller ret lift)
    (hcfg : (pc = .p 1 ∧ mc = .m 1 ∧ pr = .p 2 ∧ ip = 2 ∧ kf = .f01 ∧ iother = 3 ∧ kother = .f10) ∨
            (pc = .p 3 ∧ mc = .m 3 ∧ pr = .p 4 ∧ ip = 3 ∧ kf = .f10 ∧ iother = 2 ∧ kother = .f01))
    (hcase :
      (div = none ∧ br = none ∧ a = a_stage ∧ τ = lift (.inl pc) ∧ μ.val (lift (.inl pc)) = lift (.inl pc) ∧
        μ.val (lift (.inl mc)) = lift (.inl pr) ∧
        ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) none a τ μ ∧
        PortQuietDiv Φ k v .r0 s0 (fun pv => lift (.inr (.inr (0, pv)))) none τ μ ∧
        PortQuietDiv Φ k v .r1 s1 (fun pv => lift (.inr (.inr (1, pv)))) none τ μ ∧
        PortQuietDiv Φ k v .f01 0 (fun pv => lift (.inr (.inr (2, pv)))) none τ μ ∧
        PortQuietDiv Φ k v .f10 0 (fun pv => lift (.inr (.inr (3, pv)))) none τ μ) ∨
      (μ.val (lift (.inl pc)) = lift (.inr (.inr (ip, .ent))) ∧ μ.val (lift (.inl mc)) = lift (.inl pr) ∧
        ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) div a τ μ ∧
        PortQuietDiv Φ k v .r0 s0 (fun pv => lift (.inr (.inr (0, pv)))) div τ μ ∧
        PortQuietDiv Φ k v .r1 s1 (fun pv => lift (.inr (.inr (1, pv)))) div τ μ ∧
        PortQuietDiv Φ k v kother 0 (fun pv => lift (.inr (.inr (iother, pv)))) div τ μ ∧
        PortActive Φ k v kf 0 (lift (.inl pc)) (fun pv => lift (.inr (.inr (ip, pv)))) div a_stage a br τ μ) ∨
      (div = none ∧ br = none ∧ τ = lift (.inl mc) ∧ μ.val (lift (.inl mc)) = lift (.inl mc) ∧
        μ.val (lift (.inl pc)) = lift (.inr (.inr (ip, .ent))) ∧ μ.val (lift (.inl pr)) = lift (.inr (.inr (ip, .out))) ∧
        ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) none a τ μ ∧
        PortQuietDiv Φ k v .r0 s0 (fun pv => lift (.inr (.inr (0, pv)))) none τ μ ∧
        PortQuietDiv Φ k v .r1 s1 (fun pv => lift (.inr (.inr (1, pv)))) none τ μ ∧
        PortQuietDiv Φ k v kother 0 (fun pv => lift (.inr (.inr (iother, pv)))) none τ μ ∧
        PortReturned v kf (lift (.inl pc)) (lift (.inl pr)) (fun pv => lift (.inr (.inr (ip, pv)))) a_stage a μ) ∨
      (μ.val (lift (.inl mc)) = lift (.inl pc) ∧ μ.val (lift (.inl pr)) = lift (.inr (.inr (ip, .out))) ∧
        ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) div a τ μ ∧
        PortQuietDiv Φ k v .r0 s0 (fun pv => lift (.inr (.inr (0, pv)))) div τ μ ∧
        PortQuietDiv Φ k v .r1 s1 (fun pv => lift (.inr (.inr (1, pv)))) div τ μ ∧
        PortQuietDiv Φ k v kother 0 (fun pv => lift (.inr (.inr (iother, pv)))) div τ μ ∧
        PortUnwind Φ k v kf 0 (lift (.inl pr)) (fun pv => lift (.inr (.inr (ip, pv)))) div a_stage a br τ μ) ∨
      (div = none ∧ br = none ∧ a = Function.update a_stage v (kf == .f01) ∧ τ = lift (.inl pr) ∧
        μ.val (lift (.inl pr)) = lift (.inl pr) ∧ μ.val (lift (.inl mc)) = lift (.inl pc) ∧
        ModQuietDiv Φ k body (fun z => lift (.inr (.inl z))) none a τ μ ∧
        PortQuietDiv Φ k v .r0 s0 (fun pv => lift (.inr (.inr (0, pv)))) none τ μ ∧
        PortQuietDiv Φ k v .r1 s1 (fun pv => lift (.inr (.inr (1, pv)))) none τ μ ∧
        PortQuietDiv Φ k v .f01 0 (fun pv => lift (.inr (.inr (2, pv)))) none τ μ ∧
        PortQuietDiv Φ k v .f10 0 (fun pv => lift (.inr (.inr (3, pv)))) none τ μ)) :
    ((br = none ∨ ∀ req, br = some req → req.mode = .both) → μ.val τ = τ) ∧
    (∀ dpid f, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) →
      findPort (.forallVar v s0 s1 body) dpid.v dpid.kind dpid.slot = some f → μ.val τ = τ) ∧
    (∀ f : ForallV, f = pc ∨ f = mc ∨ f = pr → lift (.inl f) ≠ τ → μ.val (lift (.inl f)) ≠ lift (.inl f)) ∧
    (∀ z : ModV body, lift (.inr (.inl z)) ≠ τ → μ.val (lift (.inr (.inl z))) ≠ lift (.inr (.inl z))) ∧
    (∀ (i : Fin 4) (pv : PortV), lift (.inr (.inr (i, pv))) ≠ τ →
      μ.val (lift (.inr (.inr (i, pv)))) ≠ lift (.inr (.inr (i, pv)))) := by
  have injL : Function.Injective (fun f : ForallV => lift (.inl f)) := fun _ _ e => by cases ctx.inj e; rfl
  have injP (i : Fin 4) : Function.Injective (fun pv => lift (.inr (.inr (i, pv)))) := fun _ _ e => by cases ctx.inj e; rfl
  have ntuP (i : Fin 4) (kd : PortKind) (sl : ℕ) : ∀ pv, lift (.inr (.inr (i, pv))) ≠ portTu Φ k v kd sl := fun pv => ctx.ne_bit _ _
  have ntvP (i : Fin 4) (kd : PortKind) (sl : ℕ) : ∀ pv, lift (.inr (.inr (i, pv))) ≠ portTv Φ k v kd sl := fun pv => ctx.ne_bit _ _
  have neLP (x : ForallV) (i : Fin 4) (pv : PortV) : lift (.inr (.inr (i, pv))) ≠ lift (.inl x) := fun e => by cases ctx.inj e
  have hneF : mc ≠ pr ∧ mc ≠ pc := by rcases hcfg with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;> simp
  rcases hcase with h1 | h2 | h3 | h4 | h5
  · rcases h1 with ⟨rfl, _, _, rfl, hpc, hmc, hqb, hp0, hp1, hp2, hp3⟩
    refine ⟨fun _ => hpc, fun _ _ hd => (by cases hd), fun f hf hne => ?_,
      fun z _ => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inl rfl),
      fun ⟨i, hi⟩ pv _ => by match i, hi with
        | 0, _ => exact (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inl rfl)
        | 1, _ => exact (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inl rfl)
        | 2, _ => exact (portQuietDiv_single (injP 2) (ntuP 2 .f01 0) hp2).2 pv (Or.inl rfl)
        | 3, _ => exact (portQuietDiv_single (injP 3) (ntuP 3 .f10 0) hp3).2 pv (Or.inl rfl)⟩
    rcases hf with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact match_ne_self hmc (fun e => hneF.1 (injL e))
    · exact match_ne_self_symm hmc (fun e => hneF.1 (injL e))
  · rcases h2 with ⟨hpc, hmc, hqb, hp0, hp1, hpo, hpa⟩
    obtain ⟨hdb, hnb⟩ := modQuietDiv_single body (modCtx_forall_body ctx) hqb
    obtain ⟨hd0, hn0⟩ := portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0
    obtain ⟨hd1, hn1⟩ := portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1
    obtain ⟨hdo, hno⟩ := portQuietDiv_single (injP iother) (ntuP iother kother 0) hpo
    obtain ⟨hpid, htau, hna⟩ := portActive_single (injP ip) (neLP pc ip) (ntvP ip kf 0) (ntuP ip kf 0) hpa
    have hneP : ∀ dpid, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) → dpid = ⟨v, kf, 0⟩ → False := by
      intro dpid hd hne hEq
      rcases hpa with ⟨_, ⟨rfl, _⟩ | ⟨_, pk, _, _, rfl, hbn⟩⟩
      · cases hd
      · cases hreq : pk.bitReq ⟨v, kf, 0⟩ with
        | none => exact absurd (hbn hreq) (by rw [hd]; simp)
        | some req => exact hne req hreq (hEq.trans (hpid req hreq).symm)
    refine ⟨htau, fun ⟨dv, dk, ds⟩ f hd hne hf => ?_, fun f hf _ => ?_, fun z hz => hnb z (Or.inr hz), fun ⟨i, hi⟩ pv hp => ?_⟩
    · rcases findPort_forallVar_cases hf with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨fb, hfb, _⟩
      · exact hd0 hd
      · exact hd1 hd
      · rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩
        · exact (hneP _ hd hne rfl).elim
        · exact hdo hd
      · rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩
        · exact hdo hd
        · exact (hneP _ hd hne rfl).elim
      · exact hdb ⟨dv, dk, ds⟩ fb hd hfb
    · rcases hf with rfl | rfl | rfl
      · exact match_ne_self hpc (neLP f ip .ent).symm
      · exact match_ne_self hmc (fun e => hneF.1 (injL e))
      · exact match_ne_self_symm hmc (fun e => hneF.1 (injL e))
    · match i, hi with
      | 0, _ => exact hn0 pv (Or.inr hp)
      | 1, _ => exact hn1 pv (Or.inr hp)
      | 2, _ => rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩; exact hna pv hp; exact hno pv (Or.inr hp)
      | 3, _ => rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩; exact hno pv (Or.inr hp); exact hna pv hp
  · rcases h3 with ⟨rfl, _, rfl, hmc, hpc, hpr, hqb, hp0, hp1, hpo, hprR⟩
    refine ⟨fun _ => hmc, fun _ _ hd => (by cases hd), fun f hf hne => ?_,
      fun z _ => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inl rfl), fun ⟨i, hi⟩ pv _ => ?_⟩
    · rcases hf with rfl | rfl | rfl
      · exact match_ne_self hpc (neLP f ip .ent).symm
      · exact absurd rfl hne
      · exact match_ne_self hpr (neLP f ip .out).symm
    · match i, hi with
      | 0, _ => exact (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inl rfl)
      | 1, _ => exact (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inl rfl)
      | 2, _ => rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩
                · exact portReturned_no_single (injP 2) (neLP pc 2) (neLP pr 2) hprR pv
                · exact (portQuietDiv_single (injP 2) (ntuP 2 .f01 0) hpo).2 pv (Or.inl rfl)
      | 3, _ => rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩
                · exact (portQuietDiv_single (injP 3) (ntuP 3 .f10 0) hpo).2 pv (Or.inl rfl)
                · exact portReturned_no_single (injP 3) (neLP pc 3) (neLP pr 3) hprR pv
  · rcases h4 with ⟨hmc, hpr, hqb, hp0, hp1, hpo, hpu⟩
    obtain ⟨hdb, hnb⟩ := modQuietDiv_single body (modCtx_forall_body ctx) hqb
    obtain ⟨hd0, hn0⟩ := portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0
    obtain ⟨hd1, hn1⟩ := portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1
    obtain ⟨hdo, hno⟩ := portQuietDiv_single (injP iother) (ntuP iother kother 0) hpo
    obtain ⟨hpid, htau, hnu⟩ := portUnwind_single (injP ip) (neLP pr ip) (ntvP ip kf 0) (ntuP ip kf 0) hpu
    have hneP : ∀ dpid, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) → dpid = ⟨v, kf, 0⟩ → False := by
      intro dpid hd hne hEq
      rcases hpu with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, pk, _, rfl, hbn⟩⟩
      · cases hd
      · cases hd
      · cases hreq : pk.bitReq ⟨v, kf, 0⟩ with
        | none => exact absurd (hbn hreq) (by rw [hd]; simp)
        | some req => exact hne req hreq (hEq.trans (hpid req hreq).symm)
    refine ⟨htau, fun ⟨dv, dk, ds⟩ f hd hne hf => ?_, fun f hf _ => ?_, fun z hz => hnb z (Or.inr hz), fun ⟨i, hi⟩ pv hp => ?_⟩
    · rcases findPort_forallVar_cases hf with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨fb, hfb, _⟩
      · exact hd0 hd
      · exact hd1 hd
      · rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩
        · exact (hneP _ hd hne rfl).elim
        · exact hdo hd
      · rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩
        · exact hdo hd
        · exact (hneP _ hd hne rfl).elim
      · exact hdb ⟨dv, dk, ds⟩ fb hd hfb
    · rcases hf with rfl | rfl | rfl
      · exact match_ne_self_symm hmc (fun e => hneF.2 (injL e))
      · exact match_ne_self hmc (fun e => hneF.2 (injL e))
      · exact match_ne_self hpr (neLP f ip .out).symm
    · match i, hi with
      | 0, _ => exact hn0 pv (Or.inr hp)
      | 1, _ => exact hn1 pv (Or.inr hp)
      | 2, _ => rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩; exact hnu pv hp; exact hno pv (Or.inr hp)
      | 3, _ => rcases hcfg with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩; exact hno pv (Or.inr hp); exact hnu pv hp
  · rcases h5 with ⟨rfl, _, _, rfl, hpr, hmc, hqb, hp0, hp1, hp2, hp3⟩
    refine ⟨fun _ => hpr, fun _ _ hd => (by cases hd), fun f hf hne => ?_,
      fun z _ => (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inl rfl),
      fun ⟨i, hi⟩ pv _ => by match i, hi with
        | 0, _ => exact (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0).2 pv (Or.inl rfl)
        | 1, _ => exact (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1).2 pv (Or.inl rfl)
        | 2, _ => exact (portQuietDiv_single (injP 2) (ntuP 2 .f01 0) hp2).2 pv (Or.inl rfl)
        | 3, _ => exact (portQuietDiv_single (injP 3) (ntuP 3 .f10 0) hp3).2 pv (Or.inl rfl)⟩
    rcases hf with rfl | rfl | rfl
    · exact match_ne_self_symm hmc (fun e => hneF.2 (injL e))
    · exact match_ne_self hmc (fun e => hneF.2 (injL e))
    · exact absurd rfl hne

theorem modActive_single {Φ : QBF} {k : ℕ} :
    ∀ (M : Prog Φ.qprefix.length) {caller ret : QBFV Φ k} {lift : ModV M → QBFV Φ k}
    {div : Option (PortId Φ)} {a_in a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)},
    ModCtx Φ k M caller ret lift →
    ModActive Φ k M caller ret lift div a_in a br τ μ →
    ((br = none ∨ ∀ req, br = some req → req.mode = .both) → μ.val τ = τ) ∧
    (∀ dpid f, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) →
      findPort M dpid.v dpid.kind dpid.slot = some f → μ.val τ = τ) ∧
    ∀ u : ModV M, lift u ≠ τ → μ.val (lift u) ≠ lift u
  | .noop, _, _, lift, _, _, _, _, _, _, ctx, ⟨rfl, rfl, _, he, rfl, ho⟩ => by
      refine ⟨fun _ => ho, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
      cases u
      · exact match_ne_self he (ctx.ne_caller _)
      · exact absurd rfl hu
  | .fail, _, _, lift, _, _, _, _, _, _, ctx, ⟨rfl, rfl, he, hom, hcase⟩ => by
      rcases hcase with h1 | h2
      · rcases h1 with ⟨rfl, hin, hs⟩
        refine ⟨fun _ => hin, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        cases u with
        | ent => exact match_ne_self he (ctx.ne_caller _)
        | inp => exact absurd rfl hu
        | om => exact match_ne_self hom (fun e => by cases ctx.inj e)
        | out => exact match_ne_self_symm hom (fun e => by cases ctx.inj e)
        | sink t => exact sinkRest_no_single (fun _ _ e => by cases ctx.inj e; rfl) hs t
      · obtain ⟨htau, hts⟩ := sinkCyc_single (fun _ _ e => by cases ctx.inj e; rfl)
          (fun t e => by cases ctx.inj e) h2
        refine ⟨fun _ => htau, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        cases u with
        | ent => exact match_ne_self he (ctx.ne_caller _)
        | inp => exact match_ne_self_symm h2.1 (fun e => by cases ctx.inj e)
        | om => exact match_ne_self hom (fun e => by cases ctx.inj e)
        | out => exact match_ne_self_symm hom (fun e => by cases ctx.inj e)
        | sink t => exact hts t hu
  | .port v kind slot, _, _, lift, div, _, _, br, τ, μ, ctx, h => by
      obtain ⟨hpid, htau, hns⟩ := portActive_single ctx.inj ctx.ne_caller
        (fun pv => ctx.ne_bit pv _) (fun pv => ctx.ne_bit pv _) h
      refine ⟨htau, fun ⟨dv, dk, ds⟩ f hd hne hf => ?_, hns⟩
      simp only [findPort] at hf
      split_ifs at hf with hc
      rcases hc with ⟨rfl, rfl, rfl⟩
      rcases h with ⟨_, ⟨rfl, _⟩ | ⟨_, pk, _, _, rfl, hbn⟩⟩
      · cases hd
      · cases hreq : pk.bitReq ⟨v, kind, slot⟩ with
        | none => exact absurd (hbn hreq) (by rw [hd]; simp)
        | some req => exact absurd (hpid req hreq).symm (hne req hreq)
  | .seq2 m0 m1, _, _, lift, div, _, _, br, τ, μ, ctx, ⟨he, hcase⟩ => by
      have hfind (dpid : PortId Φ) (f : PortV → ModV (.seq2 m0 m1))
          (hf : findPort (.seq2 m0 m1) dpid.v dpid.kind dpid.slot = some f) :
          (∃ f0, findPort m0 dpid.v dpid.kind dpid.slot = some f0) ∨
          (∃ f1, findPort m1 dpid.v dpid.kind dpid.slot = some f1) := by
        simp only [findPort] at hf
        cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
        | some f0 => exact Or.inl ⟨f0, rfl⟩
        | none =>
          simp only [hf0, Option.map_eq_some_iff] at hf
          rcases hf with ⟨f1, hf1, _⟩; exact Or.inr ⟨f1, hf1⟩
      rcases hcase with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
      · rcases h1 with ⟨rfl, _, _, rfl, hp0, hm0, hm1, hq0, hq1⟩
        refine ⟨fun _ => hp0, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with s | (z | z)
        · cases s
          · exact match_ne_self he (ctx.ne_caller _)
          · exact absurd rfl hu
          · exact match_ne_self hm0 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
          · exact match_ne_self hm1 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
        · exact (modQuietDiv_single m0 (modCtx_seq0 ctx) hq0).2 z (Or.inl rfl)
        · exact (modQuietDiv_single m1 (modCtx_seq1 ctx) hq1).2 z (Or.inl rfl)
      · rcases h2 with ⟨hp0, hm0, hm1, ha0, hq1⟩
        obtain ⟨htau, hd0, hn0⟩ := modActive_single m0 (modCtx_seq0 ctx) ha0
        obtain ⟨hd1, hn1⟩ := modQuietDiv_single m1 (modCtx_seq1 ctx) hq1
        refine ⟨htau, fun dpid f hd hne hf => ?_, fun u hu => ?_⟩
        · rcases hfind dpid f hf with ⟨f0, hf0⟩ | ⟨f1, hf1⟩
          · exact hd0 dpid f0 hd hne hf0
          · exact hd1 dpid f1 hd hf1
        · rcases u with s | (z | z)
          · cases s
            · exact match_ne_self he (ctx.ne_caller _)
            · exact match_ne_self hp0 (fun e => by cases ctx.inj e)
            · exact match_ne_self hm0 (fun e => by cases ctx.inj e)
            · exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
            · exact match_ne_self hm1 (fun e => by cases ctx.inj e)
            · exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
          · exact hn0 z hu
          · exact hn1 z (Or.inr hu)
      · rcases h3 with ⟨rfl, _, rfl, hm0, hp0, hp1, hm1, hr0, hq1⟩
        refine ⟨fun _ => hm0, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with s | (z | z)
        · cases s
          · exact match_ne_self he (ctx.ne_caller _)
          · exact match_ne_self hp0 (fun e => by cases ctx.inj e)
          · exact absurd rfl hu
          · exact match_ne_self hp1 (fun e => by cases ctx.inj e)
          · exact match_ne_self hm1 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
        · exact modReturned_no_single m0 (modCtx_seq0 ctx) hr0 z
        · exact (modQuietDiv_single m1 (modCtx_seq1 ctx) hq1).2 z (Or.inl rfl)
      · rcases h4 with ⟨hm0, hp1, hm1, hu0, hq1⟩
        obtain ⟨htau, hd0, hn0⟩ := modUnwind_single m0 (modCtx_seq0 ctx) hu0
        obtain ⟨hd1, hn1⟩ := modQuietDiv_single m1 (modCtx_seq1 ctx) hq1
        refine ⟨htau, fun dpid f hd hne hf => ?_, fun u hu => ?_⟩
        · rcases hfind dpid f hf with ⟨f0, hf0⟩ | ⟨f1, hf1⟩
          · exact hd0 dpid f0 hd hne hf0
          · exact hd1 dpid f1 hd hf1
        · rcases u with s | (z | z)
          · cases s
            · exact match_ne_self he (ctx.ne_caller _)
            · exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
            · exact match_ne_self hm0 (fun e => by cases ctx.inj e)
            · exact match_ne_self hp1 (fun e => by cases ctx.inj e)
            · exact match_ne_self hm1 (fun e => by cases ctx.inj e)
            · exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
          · exact hn0 z hu
          · exact hn1 z (Or.inr hu)
      · rcases h5 with ⟨rfl, _, _, rfl, hp1, hm0, hm1, hq0, hq1⟩
        refine ⟨fun _ => hp1, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with s | (z | z)
        · cases s
          · exact match_ne_self he (ctx.ne_caller _)
          · exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
          · exact match_ne_self hm0 (fun e => by cases ctx.inj e)
          · exact absurd rfl hu
          · exact match_ne_self hm1 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
        · exact (modQuietDiv_single m0 (modCtx_seq0 ctx) hq0).2 z (Or.inl rfl)
        · exact (modQuietDiv_single m1 (modCtx_seq1 ctx) hq1).2 z (Or.inl rfl)
      · rcases h6 with ⟨hm0, hp1, hm1, hq0, a1, _, ha1⟩
        obtain ⟨hd0, hn0⟩ := modQuietDiv_single m0 (modCtx_seq0 ctx) hq0
        obtain ⟨htau, hd1, hn1⟩ := modActive_single m1 (modCtx_seq1 ctx) ha1
        refine ⟨htau, fun dpid f hd hne hf => ?_, fun u hu => ?_⟩
        · rcases hfind dpid f hf with ⟨f0, hf0⟩ | ⟨f1, hf1⟩
          · exact hd0 dpid f0 hd hf0
          · exact hd1 dpid f1 hd hne hf1
        · rcases u with s | (z | z)
          · cases s
            · exact match_ne_self he (ctx.ne_caller _)
            · exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
            · exact match_ne_self hm0 (fun e => by cases ctx.inj e)
            · exact match_ne_self hp1 (fun e => by cases ctx.inj e)
            · exact match_ne_self hm1 (fun e => by cases ctx.inj e)
            · exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
          · exact hn0 z (Or.inr hu)
          · exact hn1 z hu
      · rcases h7 with ⟨rfl, _, rfl, hm1, hm0, hp1, hp2, hq0, a1, _, hr1⟩
        refine ⟨fun _ => hm1, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with s | (z | z)
        · cases s
          · exact match_ne_self he (ctx.ne_caller _)
          · exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
          · exact match_ne_self hm0 (fun e => by cases ctx.inj e)
          · exact match_ne_self hp1 (fun e => by cases ctx.inj e)
          · exact absurd rfl hu
          · exact match_ne_self hp2 (fun e => by cases ctx.inj e)
        · exact (modQuietDiv_single m0 (modCtx_seq0 ctx) hq0).2 z (Or.inl rfl)
        · exact modReturned_no_single m1 (modCtx_seq1 ctx) hr1 z
      · rcases h8 with ⟨hm0, hm1, hp2, hq0, a1, _, hu1⟩
        obtain ⟨hd0, hn0⟩ := modQuietDiv_single m0 (modCtx_seq0 ctx) hq0
        obtain ⟨htau, hd1, hn1⟩ := modUnwind_single m1 (modCtx_seq1 ctx) hu1
        refine ⟨htau, fun dpid f hd hne hf => ?_, fun u hu => ?_⟩
        · rcases hfind dpid f hf with ⟨f0, hf0⟩ | ⟨f1, hf1⟩
          · exact hd0 dpid f0 hd hf0
          · exact hd1 dpid f1 hd hne hf1
        · rcases u with s | (z | z)
          · cases s
            · exact match_ne_self he (ctx.ne_caller _)
            · exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
            · exact match_ne_self hm0 (fun e => by cases ctx.inj e)
            · exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
            · exact match_ne_self hm1 (fun e => by cases ctx.inj e)
            · exact match_ne_self hp2 (fun e => by cases ctx.inj e)
          · exact hn0 z (Or.inr hu)
          · exact hn1 z hu
      · rcases h9 with ⟨rfl, _, _, rfl, hp2, hm0, hm1, hq0, hq1⟩
        refine ⟨fun _ => hp2, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with s | (z | z)
        · cases s
          · exact match_ne_self he (ctx.ne_caller _)
          · exact match_ne_self_symm hm0 (fun e => by cases ctx.inj e)
          · exact match_ne_self hm0 (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm hm1 (fun e => by cases ctx.inj e)
          · exact match_ne_self hm1 (fun e => by cases ctx.inj e)
          · exact absurd rfl hu
        · exact (modQuietDiv_single m0 (modCtx_seq0 ctx) hq0).2 z (Or.inl rfl)
        · exact (modQuietDiv_single m1 (modCtx_seq1 ctx) hq1).2 z (Or.inl rfl)
  | .choice m0 m1, _, _, lift, div, _, _, br, τ, μ, ctx, ⟨he, hcase⟩ => by
      have hfind (dpid : PortId Φ) (f : PortV → ModV (.choice m0 m1))
          (hf : findPort (.choice m0 m1) dpid.v dpid.kind dpid.slot = some f) :
          (∃ f0, findPort m0 dpid.v dpid.kind dpid.slot = some f0) ∨
          (∃ f1, findPort m1 dpid.v dpid.kind dpid.slot = some f1) := by
        simp only [findPort] at hf
        cases hf0 : findPort m0 dpid.v dpid.kind dpid.slot with
        | some f0 => exact Or.inl ⟨f0, rfl⟩
        | none =>
          simp only [hf0, Option.map_eq_some_iff] at hf
          rcases hf with ⟨f1, hf1, _⟩; exact Or.inr ⟨f1, hf1⟩
      rcases hcase with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
      · rcases h1 with ⟨rfl, _, _, rfl, hin, hm, hq0, hq1⟩
        refine ⟨fun _ => hin, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with c | (z | z)
        · cases c
          · exact match_ne_self he (ctx.ne_caller _)
          · exact absurd rfl hu
          · exact match_ne_self hm (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm hm (fun e => by cases ctx.inj e)
        · exact (modQuietDiv_single m0 (modCtx_choice0 ctx) hq0).2 z (Or.inl rfl)
        · exact (modQuietDiv_single m1 (modCtx_choice1 ctx) hq1).2 z (Or.inl rfl)
      · rcases h2 with ⟨hin, hm, ha0, hq1⟩
        obtain ⟨htau, hd0, hn0⟩ := modActive_single m0 (modCtx_choice0 ctx) ha0
        obtain ⟨hd1, hn1⟩ := modQuietDiv_single m1 (modCtx_choice1 ctx) hq1
        refine ⟨htau, fun dpid f hd hne hf => ?_, fun u hu => ?_⟩
        · rcases hfind dpid f hf with ⟨f0, hf0⟩ | ⟨f1, hf1⟩
          · exact hd0 dpid f0 hd hne hf0
          · exact hd1 dpid f1 hd hf1
        · rcases u with c | (z | z)
          · cases c
            · exact match_ne_self he (ctx.ne_caller _)
            · exact match_ne_self hin (fun e => by cases ctx.inj e)
            · exact match_ne_self hm (fun e => by cases ctx.inj e)
            · exact match_ne_self_symm hm (fun e => by cases ctx.inj e)
          · exact hn0 z hu
          · exact hn1 z (Or.inr hu)
      · rcases h3 with ⟨rfl, _, rfl, hm, hin, ho, hr0, hq1⟩
        refine ⟨fun _ => hm, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with c | (z | z)
        · cases c
          · exact match_ne_self he (ctx.ne_caller _)
          · exact match_ne_self hin (fun e => by cases ctx.inj e)
          · exact absurd rfl hu
          · exact match_ne_self ho (fun e => by cases ctx.inj e)
        · exact modReturned_no_single m0 (modCtx_choice0 ctx) hr0 z
        · exact (modQuietDiv_single m1 (modCtx_choice1 ctx) hq1).2 z (Or.inl rfl)
      · rcases h4 with ⟨hin, ho, hu0, hq1⟩
        obtain ⟨htau, hd0, hn0⟩ := modUnwind_single m0 (modCtx_choice0 ctx) hu0
        obtain ⟨hd1, hn1⟩ := modQuietDiv_single m1 (modCtx_choice1 ctx) hq1
        refine ⟨htau, fun dpid f hd hne hf => ?_, fun u hu => ?_⟩
        · rcases hfind dpid f hf with ⟨f0, hf0⟩ | ⟨f1, hf1⟩
          · exact hd0 dpid f0 hd hne hf0
          · exact hd1 dpid f1 hd hf1
        · rcases u with c | (z | z)
          · cases c
            · exact match_ne_self he (ctx.ne_caller _)
            · exact match_ne_self hin (fun e => by cases ctx.inj e)
            · exact match_ne_self_symm hin (fun e => by cases ctx.inj e)
            · exact match_ne_self ho (fun e => by cases ctx.inj e)
          · exact hn0 z hu
          · exact hn1 z (Or.inr hu)
      · rcases h5 with ⟨hin, hm, ha1, hq0⟩
        obtain ⟨htau, hd1, hn1⟩ := modActive_single m1 (modCtx_choice1 ctx) ha1
        obtain ⟨hd0, hn0⟩ := modQuietDiv_single m0 (modCtx_choice0 ctx) hq0
        refine ⟨htau, fun dpid f hd hne hf => ?_, fun u hu => ?_⟩
        · rcases hfind dpid f hf with ⟨f0, hf0⟩ | ⟨f1, hf1⟩
          · exact hd0 dpid f0 hd hf0
          · exact hd1 dpid f1 hd hne hf1
        · rcases u with c | (z | z)
          · cases c
            · exact match_ne_self he (ctx.ne_caller _)
            · exact match_ne_self hin (fun e => by cases ctx.inj e)
            · exact match_ne_self hm (fun e => by cases ctx.inj e)
            · exact match_ne_self_symm hm (fun e => by cases ctx.inj e)
          · exact hn0 z (Or.inr hu)
          · exact hn1 z hu
      · rcases h6 with ⟨rfl, _, rfl, hm, hin, ho, hr1, hq0⟩
        refine ⟨fun _ => hm, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with c | (z | z)
        · cases c
          · exact match_ne_self he (ctx.ne_caller _)
          · exact match_ne_self hin (fun e => by cases ctx.inj e)
          · exact absurd rfl hu
          · exact match_ne_self ho (fun e => by cases ctx.inj e)
        · exact (modQuietDiv_single m0 (modCtx_choice0 ctx) hq0).2 z (Or.inl rfl)
        · exact modReturned_no_single m1 (modCtx_choice1 ctx) hr1 z
      · rcases h7 with ⟨hin, ho, hu1, hq0⟩
        obtain ⟨htau, hd1, hn1⟩ := modUnwind_single m1 (modCtx_choice1 ctx) hu1
        obtain ⟨hd0, hn0⟩ := modQuietDiv_single m0 (modCtx_choice0 ctx) hq0
        refine ⟨htau, fun dpid f hd hne hf => ?_, fun u hu => ?_⟩
        · rcases hfind dpid f hf with ⟨f0, hf0⟩ | ⟨f1, hf1⟩
          · exact hd0 dpid f0 hd hf0
          · exact hd1 dpid f1 hd hne hf1
        · rcases u with c | (z | z)
          · cases c
            · exact match_ne_self he (ctx.ne_caller _)
            · exact match_ne_self hin (fun e => by cases ctx.inj e)
            · exact match_ne_self_symm hin (fun e => by cases ctx.inj e)
            · exact match_ne_self ho (fun e => by cases ctx.inj e)
          · exact hn0 z (Or.inr hu)
          · exact hn1 z hu
      · rcases h8 with ⟨rfl, _, _, rfl, ho, hin, hq0, hq1⟩
        refine ⟨fun _ => ho, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with c | (z | z)
        · cases c
          · exact match_ne_self he (ctx.ne_caller _)
          · exact match_ne_self hin (fun e => by cases ctx.inj e)
          · exact match_ne_self_symm hin (fun e => by cases ctx.inj e)
          · exact absurd rfl hu
        · exact (modQuietDiv_single m0 (modCtx_choice0 ctx) hq0).2 z (Or.inl rfl)
        · exact (modQuietDiv_single m1 (modCtx_choice1 ctx) hq1).2 z (Or.inl rfl)
  | .forallVar v s0 s1 body, _, _, lift, div, _, _, br, τ, μ, ctx, ⟨he, _, hcase⟩ => by
      have injL : Function.Injective (fun f : ForallV => lift (.inl f)) := fun _ _ e => by cases ctx.inj e; rfl
      have injP (i : Fin 4) : Function.Injective (fun pv => lift (.inr (.inr (i, pv)))) := fun _ _ e => by cases ctx.inj e; rfl
      have ntuP (i : Fin 4) (kd : PortKind) (sl : ℕ) : ∀ pv, lift (.inr (.inr (i, pv))) ≠ portTu Φ k v kd sl := fun pv => ctx.ne_bit _ _
      rcases hcase with h0 | h1 | h2 | h3 | h4
      · rcases h0 with ⟨rfl, _, _, rfl, hp0, ⟨hde, hmbt, hmb0, hmb1⟩, hm0, hm1, hm2, hm3, hqb, hp0', hp1', hp2', hp3'⟩
        refine ⟨fun _ => hp0, fun _ _ hd => (by cases hd), fun u hu => ?_⟩
        rcases u with f | (z | ⟨⟨i, hi⟩, pv⟩)
        · cases f with
          | ent => exact match_ne_self he (ctx.ne_caller _)
          | de => exact match_ne_self hde (fun e => by cases injL e)
          | di => exact match_ne_self_symm hde (fun e => by cases injL e)
          | mbt => exact match_ne_self hmbt (fun e => by cases injL e)
          | be => exact match_ne_self_symm hmbt (fun e => by cases injL e)
          | mb0 => exact match_ne_self hmb0 (fun e => by cases injL e)
          | o0 => exact match_ne_self_symm hmb0 (fun e => by cases injL e)
          | mb1 => exact match_ne_self hmb1 (fun e => by cases injL e)
          | o1 => exact match_ne_self_symm hmb1 (fun e => by cases injL e)
          | p j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact absurd rfl hu
            | 1, _ => exact match_ne_self_symm hm0 (fun e => by cases injL e)
            | 2, _ => exact match_ne_self_symm hm1 (fun e => by cases injL e)
            | 3, _ => exact match_ne_self_symm hm2 (fun e => by cases injL e)
            | 4, _ => exact match_ne_self_symm hm3 (fun e => by cases injL e)
          | m j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact match_ne_self hm0 (fun e => by cases injL e)
            | 1, _ => exact match_ne_self hm1 (fun e => by cases injL e)
            | 2, _ => exact match_ne_self hm2 (fun e => by cases injL e)
            | 3, _ => exact match_ne_self hm3 (fun e => by cases injL e)
        · exact (modQuietDiv_single body (modCtx_forall_body ctx) hqb).2 z (Or.inl rfl)
        · match i, hi with
          | 0, _ => exact (portQuietDiv_single (injP 0) (ntuP 0 .r0 s0) hp0').2 pv (Or.inl rfl)
          | 1, _ => exact (portQuietDiv_single (injP 1) (ntuP 1 .r1 s1) hp1').2 pv (Or.inl rfl)
          | 2, _ => exact (portQuietDiv_single (injP 2) (ntuP 2 .f01 0) hp2').2 pv (Or.inl rfl)
          | 3, _ => exact (portQuietDiv_single (injP 3) (ntuP 3 .f10 0) hp3').2 pv (Or.inl rfl)
      · rcases h1 with ⟨hm1, hm2, hm3, hdisp⟩
        obtain ⟨htau, hdiv⟩ := forallDispStage_tau ctx (fun ha => let r := modActive_single body (modCtx_forall_body ctx) ha; ⟨r.1, r.2.1⟩) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hdisp
        obtain ⟨hf, hnb, hnp⟩ := forallDispStage_no_single ctx (fun ha => (modActive_single body (modCtx_forall_body ctx) ha).2.2) (by decide) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hdisp
        refine ⟨htau, hdiv, fun u hu => ?_⟩
        rcases u with f | (z | ⟨i, pv⟩)
        · cases f with
          | ent => exact match_ne_self he (ctx.ne_caller _)
          | p j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact hf _ (by simp) hu
            | 1, _ => exact hf _ (by simp) hu
            | 2, _ => exact match_ne_self_symm hm1 (fun e => by cases injL e)
            | 3, _ => exact match_ne_self_symm hm2 (fun e => by cases injL e)
            | 4, _ => exact match_ne_self_symm hm3 (fun e => by cases injL e)
          | m j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact hf _ (by simp) hu
            | 1, _ => exact match_ne_self hm1 (fun e => by cases injL e)
            | 2, _ => exact match_ne_self hm2 (fun e => by cases injL e)
            | 3, _ => exact match_ne_self hm3 (fun e => by cases injL e)
          | _ => exact hf _ (by simp) hu
        · exact hnb z hu
        · exact hnp i pv hu
      · rcases h2 with ⟨⟨hde, hmbt, hmb0, hmb1⟩, hm0, hm2, hm3, a1, _, _, hfl⟩
        obtain ⟨htau, hdiv, hf, hnb, hnp⟩ := forallFlip_single ctx (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfl
        refine ⟨htau, hdiv, fun u hu => ?_⟩
        rcases u with f | (z | ⟨i, pv⟩)
        · cases f with
          | ent => exact match_ne_self he (ctx.ne_caller _)
          | de => exact match_ne_self hde (fun e => by cases injL e)
          | di => exact match_ne_self_symm hde (fun e => by cases injL e)
          | mbt => exact match_ne_self hmbt (fun e => by cases injL e)
          | be => exact match_ne_self_symm hmbt (fun e => by cases injL e)
          | mb0 => exact match_ne_self hmb0 (fun e => by cases injL e)
          | o0 => exact match_ne_self_symm hmb0 (fun e => by cases injL e)
          | mb1 => exact match_ne_self hmb1 (fun e => by cases injL e)
          | o1 => exact match_ne_self_symm hmb1 (fun e => by cases injL e)
          | p j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact match_ne_self_symm hm0 (fun e => by cases injL e)
            | 1, _ => exact hf _ (Or.inl rfl) hu
            | 2, _ => exact hf _ (Or.inr (Or.inr rfl)) hu
            | 3, _ => exact match_ne_self_symm hm2 (fun e => by cases injL e)
            | 4, _ => exact match_ne_self_symm hm3 (fun e => by cases injL e)
          | m j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact match_ne_self hm0 (fun e => by cases injL e)
            | 1, _ => exact hf _ (Or.inr (Or.inl rfl)) hu
            | 2, _ => exact match_ne_self hm2 (fun e => by cases injL e)
            | 3, _ => exact match_ne_self hm3 (fun e => by cases injL e)
        · exact hnb z hu
        · exact hnp i pv hu
      · rcases h3 with ⟨hm0, hm1, hm3, a1, _, _, hdisp⟩
        obtain ⟨htau, hdiv⟩ := forallDispStage_tau ctx (fun ha => let r := modActive_single body (modCtx_forall_body ctx) ha; ⟨r.1, r.2.1⟩) (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hdisp
        obtain ⟨hf, hnb, hnp⟩ := forallDispStage_no_single ctx (fun ha => (modActive_single body (modCtx_forall_body ctx) ha).2.2) (by decide) (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hdisp
        refine ⟨htau, hdiv, fun u hu => ?_⟩
        rcases u with f | (z | ⟨i, pv⟩)
        · cases f with
          | ent => exact match_ne_self he (ctx.ne_caller _)
          | p j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact match_ne_self_symm hm0 (fun e => by cases injL e)
            | 1, _ => exact match_ne_self_symm hm1 (fun e => by cases injL e)
            | 2, _ => exact hf _ (by simp) hu
            | 3, _ => exact hf _ (by simp) hu
            | 4, _ => exact match_ne_self_symm hm3 (fun e => by cases injL e)
          | m j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact match_ne_self hm0 (fun e => by cases injL e)
            | 1, _ => exact match_ne_self hm1 (fun e => by cases injL e)
            | 2, _ => exact hf _ (by simp) hu
            | 3, _ => exact match_ne_self hm3 (fun e => by cases injL e)
          | _ => exact hf _ (by simp) hu
        · exact hnb z hu
        · exact hnp i pv hu
      · rcases h4 with ⟨⟨hde, hmbt, hmb0, hmb1⟩, hm0, hm1, hm2, a1, a3, _, _, _, _, hfl⟩
        obtain ⟨htau, hdiv, hf, hnb, hnp⟩ := forallFlip_single ctx (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hfl
        refine ⟨htau, hdiv, fun u hu => ?_⟩
        rcases u with f | (z | ⟨i, pv⟩)
        · cases f with
          | ent => exact match_ne_self he (ctx.ne_caller _)
          | de => exact match_ne_self hde (fun e => by cases injL e)
          | di => exact match_ne_self_symm hde (fun e => by cases injL e)
          | mbt => exact match_ne_self hmbt (fun e => by cases injL e)
          | be => exact match_ne_self_symm hmbt (fun e => by cases injL e)
          | mb0 => exact match_ne_self hmb0 (fun e => by cases injL e)
          | o0 => exact match_ne_self_symm hmb0 (fun e => by cases injL e)
          | mb1 => exact match_ne_self hmb1 (fun e => by cases injL e)
          | o1 => exact match_ne_self_symm hmb1 (fun e => by cases injL e)
          | p j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact match_ne_self_symm hm0 (fun e => by cases injL e)
            | 1, _ => exact match_ne_self_symm hm1 (fun e => by cases injL e)
            | 2, _ => exact match_ne_self_symm hm2 (fun e => by cases injL e)
            | 3, _ => exact hf _ (Or.inl rfl) hu
            | 4, _ => exact hf _ (Or.inr (Or.inr rfl)) hu
          | m j => rcases j with ⟨j, hj⟩; match j, hj with
            | 0, _ => exact match_ne_self hm0 (fun e => by cases injL e)
            | 1, _ => exact match_ne_self hm1 (fun e => by cases injL e)
            | 2, _ => exact match_ne_self hm2 (fun e => by cases injL e)
            | 3, _ => exact hf _ (Or.inr (Or.inl rfl)) hu
        · exact hnb z hu
        · exact hnp i pv hu

theorem inv_unique_single (Φ : QBF) {k : ℕ} {a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {div : Option (PortId Φ)} {τ : QBFV Φ k}
    {μ : Matching (QBFV Φ k)} (h : InvAt Φ k a br div τ μ) :
    μ.val τ = τ ∧ ∀ x : QBFV Φ k, x ≠ τ → μ.val x ≠ x := by
  rcases h with ⟨hpads, hroot, hbits⟩
  obtain ⟨hbit_tau, hbit_div, hbit_ns⟩ := bitInv_single hbits
  have hpad_ns (p : PadV k) : μ.val (.inr p) ≠ .inr p := by
    rw [hpads p]; intro e; exact padMate_ne p (Sum.inr.inj e)
  have finish (htau : μ.val τ = τ)
      (hr : ∀ r : RootV, .inl (.root r) ≠ τ → μ.val (.inl (.root r)) ≠ .inl (.root r))
      (hm : ∀ m : ModV (compileProg Φ), .inl (.mod m) ≠ τ → μ.val (.inl (.mod m)) ≠ .inl (.mod m)) :
      μ.val τ = τ ∧ ∀ x : QBFV Φ k, x ≠ τ → μ.val x ≠ x := by
    refine ⟨htau, fun x hx => ?_⟩
    rcases x with (r | m | b) | p
    · exact hr r hx
    · exact hm m hx
    · exact hbit_ns b hx
    · exact hpad_ns p
  have htauFromMod
      (h1 : (br = none ∨ ∀ req, br = some req → req.mode = .both) → μ.val τ = τ)
      (h2 : ∀ dpid f, div = some dpid → (∀ req, br = some req → dpid ≠ req.pid) →
        findPort (compileProg Φ) dpid.v dpid.kind dpid.slot = some f → μ.val τ = τ) :
      μ.val τ = τ := by
    cases hbr : br with
    | none => exact h1 (Or.inl hbr)
    | some req =>
      cases hm : req.mode with
      | both => exact h1 (Or.inr fun r hr => by rw [hbr] at hr; cases hr; exact hm)
      | inOnly =>
        cases hdiv : div with
        | none => exact hbit_tau req hbr hdiv (Or.inl hm)
        | some dpid =>
          obtain ⟨hne, g, hg⟩ := hbit_div req dpid hbr hdiv
          exact h2 dpid g hdiv (fun r hr => by rw [hbr] at hr; cases hr; exact hne) hg
      | cOnly =>
        cases hdiv : div with
        | none => exact hbit_tau req hbr hdiv (Or.inr hm)
        | some dpid =>
          obtain ⟨hne, g, hg⟩ := hbit_div req dpid hbr hdiv
          exact h2 dpid g hdiv (fun r hr => by rw [hbr] at hr; cases hr; exact hne) hg
  rcases hroot with h1 | h2 | h3 | h4 | h5 | h6
  · rcases h1 with ⟨rfl, rfl, rfl, hsrc, hmr, hfin, hq⟩
    refine finish hsrc ?_ (fun m _ => (modQuietDiv_single (compileProg Φ) (modCtx_top Φ k) hq).2 m (Or.inl rfl))
    intro r hr; cases r with
    | src => exact absurd rfl hr
    | mr => exact match_ne_self hmr (fun e => by cases e)
    | rr => exact match_ne_self_symm hmr (fun e => by cases e)
    | fin => exact match_ne_self hfin (fun e => by cases e)
    | fin0 => exact match_ne_self_symm hfin (fun e => by cases e)
  · rcases h2 with ⟨rfl, rfl, rfl, hfin0, hmr, hrr, hq, _⟩
    refine finish hfin0 ?_ (fun m _ => (modQuietDiv_single (compileProg Φ) (modCtx_top Φ k) hq).2 m (Or.inl rfl))
    intro r hr; cases r with
    | src => exact match_ne_self_symm hmr (fun e => by cases e)
    | mr => exact match_ne_self hmr (fun e => by cases e)
    | rr => exact match_ne_self hrr (fun e => by cases e)
    | fin => exact match_ne_self_symm hrr (fun e => by cases e)
    | fin0 => exact absurd rfl hr
  · rcases h3 with ⟨rfl, rfl, rfl, hrr, hmr, hfin, hq, _⟩
    refine finish hrr ?_ (fun m _ => (modQuietDiv_single (compileProg Φ) (modCtx_top Φ k) hq).2 m (Or.inl rfl))
    intro r hr; cases r with
    | src => exact match_ne_self_symm hmr (fun e => by cases e)
    | mr => exact match_ne_self hmr (fun e => by cases e)
    | rr => exact absurd rfl hr
    | fin => exact match_ne_self hfin (fun e => by cases e)
    | fin0 => exact match_ne_self_symm hfin (fun e => by cases e)
  · rcases h4 with ⟨rfl, rfl, rfl, hmr, hsrc, hrr, hfin, _, hret⟩
    refine finish hmr ?_ (fun m _ => modReturned_no_single (compileProg Φ) (modCtx_top Φ k) hret m)
    intro r hr; cases r with
    | src => exact match_ne_self hsrc (fun e => by cases e)
    | mr => exact absurd rfl hr
    | rr => exact match_ne_self hrr (fun e => by cases e)
    | fin => exact match_ne_self hfin (fun e => by cases e)
    | fin0 => exact match_ne_self_symm hfin (fun e => by cases e)
  · rcases h5 with ⟨hsrc, hmr, hfin, _, hact⟩
    obtain ⟨ht1, ht2, hnm⟩ := modActive_single (compileProg Φ) (modCtx_top Φ k) hact
    refine finish (htauFromMod ht1 ht2) ?_ hnm
    intro r _; cases r with
    | src => exact match_ne_self hsrc (fun e => by cases e)
    | mr => exact match_ne_self hmr (fun e => by cases e)
    | rr => exact match_ne_self_symm hmr (fun e => by cases e)
    | fin => exact match_ne_self hfin (fun e => by cases e)
    | fin0 => exact match_ne_self_symm hfin (fun e => by cases e)
  · rcases h6 with ⟨hmr, hrr, hfin, _, hunw⟩
    obtain ⟨ht1, ht2, hnm⟩ := modUnwind_single (compileProg Φ) (modCtx_top Φ k) hunw
    refine finish (htauFromMod ht1 ht2) ?_ hnm
    intro r _; cases r with
    | src => exact match_ne_self_symm hmr (fun e => by cases e)
    | mr => exact match_ne_self hmr (fun e => by cases e)
    | rr => exact match_ne_self hrr (fun e => by cases e)
    | fin => exact match_ne_self hfin (fun e => by cases e)
    | fin0 => exact match_ne_self_symm hfin (fun e => by cases e)

end Roommates.Convergence.ReachQBF
