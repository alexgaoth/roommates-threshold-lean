import Convergence.ShortestPathExpAnyDead

/-
Canonical configurations and target reachability for `Convergence.ShortestPathExpAny`:
defines `Cfg m`, `Matches`, and potential `cfgPhi`, and proves `anyTarget_kReachable`.
Used by `Convergence.ShortestPathExpAnyStep` and `Convergence.ShortestPathExpAny`.
-/
namespace Roommates.Convergence.ShortestPathExpAny

open Roommates Roommates.Convergence

/-- State of an edge-splitter `(sa, sb)` on a bit. -/
inductive SpltMode : Type | idle | cross | fwd | bwd deriving DecidableEq

/-- Partner of splitter vertex `(i, s, fl)` in mode `md`. -/
def spltAt (m : ℕ) (i : Fin m) (s : SplitId) : SpltMode → Bool → Core m
  | .idle,  fl    => .splt i s !fl
  | .cross, false => splitSrc m i s
  | .cross, true  => splitDst m i s
  | .fwd,   false => splitSrc m i s
  | .fwd,   true  => .splt i s true
  | .bwd,   false => .splt i s false
  | .bwd,   true  => splitDst m i s

/-- Local state of one bit in a canonical configuration. -/
inductive BitSt : Type
  | m0 | m1 | call
  | enter1 | callSaP1 | callS1 | callC2
  | enter0 | flipSbL | flipS0 | flipSbS0 | flipR1 | flipSaS0
  | flipP1 | flipSbP1 | flipR0 | flipSbR0 | flipSbR1
  | waitR0 | waitR1A | waitR1U
  | finSaLR0 | finP0R0 | finSbP0R0 | finSaR0
  | finSaLA | finP0A | finSaS0A | finP1 | finSaR1
  | unwW (r0 : Bool) | unwS0 (r0 : Bool) | unwC1a (r0 : Bool) | unwSaP0 (r0 : Bool)
  | unwR0 (r0 : Bool) | unwP0 (r0 : Bool) | unwS1 (r0 : Bool) | unwC1b (r0 : Bool)
  | unwU (r0 : Bool) | unwHold (r0 : Bool) | unwV | unwR1 | unwSbR1
  deriving DecidableEq

inductive DrvSt : Type
  | idle | dw (r0 : Bool) | du (r0 : Bool) | hold (r0 : Bool) | dv | dc
  deriving DecidableEq

inductive TopSt : Type
  | idle | lt | fin
  deriving DecidableEq

/-- Return splitter `sb(i+1, r0/r1)` connected to `v_i` during unwind. -/
def nextR (m : ℕ) (i : Fin m) (isR0 : Bool) : Core m :=
  if h : i.val + 1 < m then .splt ⟨i.val + 1, h⟩ (if isR0 then .r0 else .r1) true
  else .bit i .w

def bitM0 (m : ℕ) (i : Fin m) : BitNode → Core m
  | .L => prevU m i | .p0 => .bit i .s0 | .s0 => .bit i .p0
  | .p1 => .bit i .r1 | .r1 => .bit i .p1 | .r0 => .bit i .s1
  | .s1 => .bit i .r0 | .c1 => .bit i .c2 | .c2 => .bit i .c1
  | .u => nextL m i | .v => .bit i .w | .w => .bit i .v

def bitM1 (m : ℕ) (i : Fin m) : BitNode → Core m
  | .L => prevU m i | .p0 => .splt i .p0 false | .r0 => .splt i .p0 true
  | .p1 => .splt i .p1 false | .s1 => .splt i .p1 true | .s0 => .bit i .r1
  | .r1 => .bit i .s0 | .c1 => .bit i .c2 | .c2 => .bit i .c1
  | .u => nextL m i | .v => .bit i .w | .w => .bit i .v

def bitCall (m : ℕ) (i : Fin m) : BitNode → Core m
  | .L => .bit i .p1 | .p1 => .bit i .L | .p0 => .splt i .p0 false
  | .r0 => .splt i .p0 true | .s0 => .bit i .r1 | .r1 => .bit i .s0
  | .s1 => .bit i .c1 | .c1 => .bit i .s1 | .c2 => .bit i .u
  | .u => .bit i .c2 | .v => .bit i .w | .w => .bit i .v

def bitSpltMode : BitSt → SplitId → SpltMode
  | .m1, .p0 => .cross | .m1, .p1 => .cross
  | .call, .p0 => .cross
  | .enter1, .p0 => .cross | .enter1, .p1 => .cross
  | .callSaP1, .p0 => .cross | .callSaP1, .p1 => .bwd
  | .callS1, .p0 => .cross | .callC2, .p0 => .cross
  | .flipSbL, .L => .fwd
  | .flipS0, .L => .cross
  | .flipSbS0, .L => .cross | .flipSbS0, .s0 => .fwd
  | .flipR1, .L => .cross | .flipR1, .s0 => .cross
  | .flipSaS0, .L => .cross | .flipSaS0, .s0 => .bwd
  | .flipP1, .L => .cross
  | .flipSbP1, .L => .cross | .flipSbP1, .p1 => .fwd
  | .flipR0, .L => .cross | .flipR0, .p1 => .cross
  | .flipSbR0, .L => .cross | .flipSbR0, .p1 => .cross | .flipSbR0, .r0 => .fwd
  | .flipSbR1, .L => .cross | .flipSbR1, .s0 => .cross | .flipSbR1, .r1 => .fwd
  | .waitR0, .L => .cross | .waitR0, .p1 => .cross | .waitR0, .r0 => .cross
  | .waitR1A, .L => .cross | .waitR1A, .s0 => .cross | .waitR1A, .r1 => .cross
  | .waitR1U, .r1 => .cross
  | .finSaLR0, .L => .bwd | .finSaLR0, .p1 => .cross | .finSaLR0, .r0 => .cross
  | .finP0R0, .p1 => .cross | .finP0R0, .r0 => .cross
  | .finSbP0R0, .p0 => .fwd | .finSbP0R0, .p1 => .cross | .finSbP0R0, .r0 => .cross
  | .finSaR0, .p0 => .cross | .finSaR0, .p1 => .cross | .finSaR0, .r0 => .bwd
  | .finSaLA, .L => .bwd | .finSaLA, .s0 => .cross | .finSaLA, .r1 => .cross
  | .finP0A, .s0 => .cross | .finP0A, .r1 => .cross
  | .finSaS0A, .s0 => .bwd | .finSaS0A, .r1 => .cross
  | .finP1, .r1 => .cross
  | .finSaR1, .r1 => .bwd
  | .unwW _, .p0 => .cross | .unwS0 _, .p0 => .cross | .unwC1a _, .p0 => .cross
  | .unwSaP0 _, .p0 => .bwd
  | .unwSbR1, .r1 => .fwd
  | _, _ => .idle

def bitCore (m : ℕ) (i : Fin m) : BitSt → BitNode → Core m
  | .m0, bn => bitM0 m i bn
  | .m1, bn => bitM1 m i bn
  | .call, bn => bitCall m i bn
  | .enter1, .L => .bit i .L | .enter1, bn => bitM1 m i bn
  | .callSaP1, .L => .bit i .p1 | .callSaP1, .p1 => .bit i .L | .callSaP1, bn => bitM1 m i bn
  | .callS1, .L => .bit i .p1 | .callS1, .p1 => .bit i .L | .callS1, .s1 => .bit i .s1
  | .callS1, bn => bitM1 m i bn
  | .callC2, .L => .bit i .p1 | .callC2, .p1 => .bit i .L | .callC2, .s1 => .bit i .c1
  | .callC2, .c1 => .bit i .s1 | .callC2, .c2 => .bit i .c2 | .callC2, bn => bitM1 m i bn
  | .enter0, .L => .bit i .L | .enter0, bn => bitM0 m i bn
  | .flipSbL, .L => .splt i .L false | .flipSbL, bn => bitM0 m i bn
  | .flipS0, .L => .splt i .L false | .flipS0, .p0 => .splt i .L true | .flipS0, .s0 => .bit i .s0
  | .flipS0, bn => bitM0 m i bn
  | .flipSbS0, .L => .splt i .L false | .flipSbS0, .p0 => .splt i .L true
  | .flipSbS0, .s0 => .splt i .s0 false | .flipSbS0, bn => bitM0 m i bn
  | .flipR1, .L => .splt i .L false | .flipR1, .p0 => .splt i .L true
  | .flipR1, .s0 => .splt i .s0 false | .flipR1, .p1 => .splt i .s0 true
  | .flipR1, .r1 => .bit i .r1 | .flipR1, bn => bitM0 m i bn
  | .flipSaS0, .L => .splt i .L false | .flipSaS0, .p0 => .splt i .L true
  | .flipSaS0, .s0 => .bit i .r1 | .flipSaS0, .r1 => .bit i .s0
  | .flipSaS0, .p1 => .splt i .s0 true | .flipSaS0, bn => bitM0 m i bn
  | .flipP1, .L => .splt i .L false | .flipP1, .p0 => .splt i .L true
  | .flipP1, .s0 => .bit i .r1 | .flipP1, .r1 => .bit i .s0
  | .flipP1, .p1 => .bit i .p1 | .flipP1, bn => bitM0 m i bn
  | .flipSbP1, .L => .splt i .L false | .flipSbP1, .p0 => .splt i .L true
  | .flipSbP1, .s0 => .bit i .r1 | .flipSbP1, .r1 => .bit i .s0
  | .flipSbP1, .p1 => .splt i .p1 false | .flipSbP1, bn => bitM0 m i bn
  | .flipR0, .L => .splt i .L false | .flipR0, .p0 => .splt i .L true
  | .flipR0, .s0 => .bit i .r1 | .flipR0, .r1 => .bit i .s0
  | .flipR0, .p1 => .splt i .p1 false | .flipR0, .s1 => .splt i .p1 true
  | .flipR0, .r0 => .bit i .r0 | .flipR0, bn => bitM0 m i bn
  | .flipSbR0, .L => .splt i .L false | .flipSbR0, .p0 => .splt i .L true
  | .flipSbR0, .s0 => .bit i .r1 | .flipSbR0, .r1 => .bit i .s0
  | .flipSbR0, .p1 => .splt i .p1 false | .flipSbR0, .s1 => .splt i .p1 true
  | .flipSbR0, .r0 => .splt i .r0 false | .flipSbR0, bn => bitM0 m i bn
  | .flipSbR1, .L => .splt i .L false | .flipSbR1, .p0 => .splt i .L true
  | .flipSbR1, .s0 => .splt i .s0 false | .flipSbR1, .p1 => .splt i .s0 true
  | .flipSbR1, .r1 => .splt i .r1 false | .flipSbR1, bn => bitM0 m i bn
  | .waitR0, .L => .splt i .L false | .waitR0, .p0 => .splt i .L true
  | .waitR0, .r0 => .splt i .r0 false | .waitR0, bn => bitM1 m i bn
  | .waitR1A, .L => .splt i .L false | .waitR1A, .p0 => .splt i .L true
  | .waitR1A, .s0 => .splt i .s0 false | .waitR1A, .p1 => .splt i .s0 true
  | .waitR1A, .r1 => .splt i .r1 false | .waitR1A, bn => bitM0 m i bn
  | .waitR1U, .L => .bit i .p1 | .waitR1U, .p1 => .bit i .L
  | .waitR1U, .r1 => .splt i .r1 false | .waitR1U, bn => bitM0 m i bn
  | .finSaLR0, .p0 => .splt i .L true | .finSaLR0, .r0 => .splt i .r0 false
  | .finSaLR0, bn => bitM1 m i bn
  | .finP0R0, .p0 => .bit i .p0 | .finP0R0, .r0 => .splt i .r0 false | .finP0R0, bn => bitM1 m i bn
  | .finSbP0R0, .r0 => .splt i .r0 false | .finSbP0R0, bn => bitM1 m i bn
  | .finSaR0, bn => bitM1 m i bn
  | .finSaLA, .p0 => .splt i .L true | .finSaLA, .s0 => .splt i .s0 false
  | .finSaLA, .p1 => .splt i .s0 true | .finSaLA, .r1 => .splt i .r1 false | .finSaLA, bn => bitM0 m i bn
  | .finP0A, .p0 => .bit i .p0 | .finP0A, .s0 => .splt i .s0 false
  | .finP0A, .p1 => .splt i .s0 true | .finP0A, .r1 => .splt i .r1 false | .finP0A, bn => bitM0 m i bn
  | .finSaS0A, .p1 => .splt i .s0 true | .finSaS0A, .r1 => .splt i .r1 false | .finSaS0A, bn => bitM0 m i bn
  | .finP1, .p1 => .bit i .p1 | .finP1, .r1 => .splt i .r1 false | .finP1, bn => bitM0 m i bn
  | .finSaR1, bn => bitM0 m i bn
  | .unwW r0, .v => nextR m i r0 | .unwW _, .w => .bit i .w | .unwW _, bn => bitCall m i bn
  | .unwS0 r0, .v => nextR m i r0 | .unwS0 _, .w => .bit i .r1 | .unwS0 _, .r1 => .bit i .w
  | .unwS0 _, .s0 => .bit i .s0 | .unwS0 _, bn => bitCall m i bn
  | .unwC1a r0, .v => nextR m i r0 | .unwC1a _, .w => .bit i .r1 | .unwC1a _, .r1 => .bit i .w
  | .unwC1a _, .s0 => .bit i .s1 | .unwC1a _, .s1 => .bit i .s0 | .unwC1a _, .c1 => .bit i .c1
  | .unwC1a _, bn => bitCall m i bn
  | .unwSaP0 r0, .v => nextR m i r0 | .unwSaP0 _, .w => .bit i .r1 | .unwSaP0 _, .r1 => .bit i .w
  | .unwSaP0 _, .s0 => .bit i .s1 | .unwSaP0 _, .s1 => .bit i .s0
  | .unwSaP0 _, .p0 => .bit i .c1 | .unwSaP0 _, .c1 => .bit i .p0 | .unwSaP0 _, bn => bitCall m i bn
  | .unwR0 r0, .v => nextR m i r0 | .unwR0 _, .w => .bit i .r1 | .unwR0 _, .r1 => .bit i .w
  | .unwR0 _, .s0 => .bit i .s1 | .unwR0 _, .s1 => .bit i .s0 | .unwR0 _, .p0 => .bit i .c1
  | .unwR0 _, .c1 => .bit i .p0 | .unwR0 _, .r0 => .bit i .r0 | .unwR0 _, bn => bitCall m i bn
  | .unwP0 r0, .v => nextR m i r0 | .unwP0 _, .w => .bit i .r1 | .unwP0 _, .r1 => .bit i .w
  | .unwP0 _, .s0 => .bit i .s1 | .unwP0 _, .s1 => .bit i .s0 | .unwP0 _, .r0 => .bit i .c1
  | .unwP0 _, .c1 => .bit i .r0 | .unwP0 _, .p0 => .bit i .p0 | .unwP0 _, bn => bitCall m i bn
  | .unwS1 r0, .v => nextR m i r0 | .unwS1 _, .w => .bit i .r1 | .unwS1 _, .r1 => .bit i .w
  | .unwS1 _, .p0 => .bit i .s0 | .unwS1 _, .s0 => .bit i .p0 | .unwS1 _, .r0 => .bit i .c1
  | .unwS1 _, .c1 => .bit i .r0 | .unwS1 _, .s1 => .bit i .s1 | .unwS1 _, bn => bitCall m i bn
  | .unwC1b r0, .v => nextR m i r0 | .unwC1b _, .w => .bit i .r1 | .unwC1b _, .r1 => .bit i .w
  | .unwC1b _, .p0 => .bit i .s0 | .unwC1b _, .s0 => .bit i .p0 | .unwC1b _, .r0 => .bit i .s1
  | .unwC1b _, .s1 => .bit i .r0 | .unwC1b _, .c1 => .bit i .c1 | .unwC1b _, bn => bitCall m i bn
  | .unwU r0, .v => nextR m i r0 | .unwU _, .w => .bit i .r1 | .unwU _, .r1 => .bit i .w
  | .unwU _, .p0 => .bit i .s0 | .unwU _, .s0 => .bit i .p0 | .unwU _, .r0 => .bit i .s1
  | .unwU _, .s1 => .bit i .r0 | .unwU _, .c1 => .bit i .c2 | .unwU _, .c2 => .bit i .c1
  | .unwU _, .u => .bit i .u | .unwU _, bn => bitCall m i bn
  | .unwHold r0, .v => nextR m i r0 | .unwHold _, .w => .bit i .r1 | .unwHold _, .r1 => .bit i .w
  | .unwHold _, .L => .bit i .p1 | .unwHold _, .p1 => .bit i .L | .unwHold _, bn => bitM0 m i bn
  | .unwV, .v => .bit i .v | .unwV, .w => .bit i .r1 | .unwV, .r1 => .bit i .w
  | .unwV, .L => .bit i .p1 | .unwV, .p1 => .bit i .L | .unwV, bn => bitM0 m i bn
  | .unwR1, .L => .bit i .p1 | .unwR1, .p1 => .bit i .L | .unwR1, .r1 => .bit i .r1
  | .unwR1, bn => bitM0 m i bn
  | .unwSbR1, .L => .bit i .p1 | .unwSbR1, .p1 => .bit i .L | .unwSbR1, .r1 => .splt i .r1 false
  | .unwSbR1, bn => bitM0 m i bn

def drvCore (m : ℕ) (hm : 1 ≤ m) : DrvSt → DrvNode → Core m
  | .idle, .dc => .drv .du | .idle, .du => .drv .dc | .idle, .dv => .drv .dw | .idle, .dw => .drv .dv
  | .dw _, .dc => .drv .du | .dw _, .du => .drv .dc
  | .dw r0, .dv => .splt ⟨0, hm⟩ (if r0 then .r0 else .r1) true | .dw _, .dw => .drv .dw
  | .du _, .dc => .drv .dw | .du _, .dw => .drv .dc
  | .du r0, .dv => .splt ⟨0, hm⟩ (if r0 then .r0 else .r1) true | .du _, .du => .drv .du
  | .hold _, .dc => .drv .dw | .hold _, .dw => .drv .dc
  | .hold _, .du => .bit ⟨0, hm⟩ .L | .hold r0, .dv => .splt ⟨0, hm⟩ (if r0 then .r0 else .r1) true
  | .dv, .dc => .drv .dw | .dv, .dw => .drv .dc | .dv, .du => .bit ⟨0, hm⟩ .L | .dv, .dv => .drv .dv
  | .dc, .dc => .drv .dc | .dc, .du => .bit ⟨0, hm⟩ .L | .dc, .dv => .drv .dw | .dc, .dw => .drv .dv

def topCore (m : ℕ) (hm : 1 ≤ m) : TopSt → TopNode → Core m
  | .idle, .Lt => .bit ⟨m - 1, by omega⟩ .u | .idle, .fin => .top .fin0 | .idle, .fin0 => .top .fin
  | .lt, .Lt => .top .Lt | .lt, .fin => .top .fin0 | .lt, .fin0 => .top .fin
  | .fin, .Lt => .top .fin | .fin, .fin => .top .Lt | .fin, .fin0 => .top .fin0

def trapCore {m : ℕ} (i : Fin m) (t : TrapId) : TrapNode → Core m
  | .td => .trap i t .ta | .ta => .trap i t .td
  | .tb => .trap i t .tc | .tc => .trap i t .tb

inductive WaitKind : Type | R0 | R1A | R1U deriving DecidableEq
inductive Up1St : Type | enter1 | callSaP1 | callS1 | callC2 deriving DecidableEq
inductive Up0St : Type
  | enter0 | flipSbL | flipS0 | flipSbS0 | flipR1 | flipSaS0
  | flipP1 | flipSbP1 | flipR0 | flipSbR0 | flipSbR1
  deriving DecidableEq
inductive FinSt : Type
  | saLR0 | p0R0 | sbP0R0 | saR0 | saLA | p0A | saS0A | p1 | saR1
  deriving DecidableEq
inductive UnwSt : Type | w | s0 | c1a | saP0 | r0 | p0 | s1 | c1b | u deriving DecidableEq
inductive DoneSt : Type | v | r1 | sbR1 deriving DecidableEq

def FinSt.isR0 : FinSt → Bool
  | .saLR0 | .p0R0 | .sbP0R0 | .saR0 => true
  | _ => false

def waitBitSt : WaitKind → BitSt
  | .R0 => .waitR0 | .R1A => .waitR1A | .R1U => .waitR1U

def finBitSt : FinSt → BitSt
  | .saLR0 => .finSaLR0 | .p0R0 => .finP0R0 | .sbP0R0 => .finSbP0R0 | .saR0 => .finSaR0
  | .saLA => .finSaLA | .p0A => .finP0A | .saS0A => .finSaS0A
  | .p1 => .finP1 | .saR1 => .finSaR1

def unwBitSt (r0 : Bool) : UnwSt → BitSt
  | .w => .unwW r0 | .s0 => .unwS0 r0 | .c1a => .unwC1a r0 | .saP0 => .unwSaP0 r0
  | .r0 => .unwR0 r0 | .p0 => .unwP0 r0 | .s1 => .unwS1 r0 | .c1b => .unwC1b r0
  | .u => .unwU r0

def doneBitSt : DoneSt → BitSt
  | .v => .unwV | .r1 => .unwR1 | .sbR1 => .unwSbR1

/-- Canonical configuration family covering all matchings reachable from `anyStart` that can still reach a `k`-stable matching. -/
inductive Cfg (m : ℕ) : Type
  | topLt : Cfg m
  | topFin : Cfg m
  | up1 (p : Fin m) (b : Fin m → Bool) (st : Up1St) : Cfg m
  | up0 (p : Fin m) (b : Fin m → Bool) (st : Up0St) : Cfg m
  | drv (wk : WaitKind) (b : Fin m → Bool) (isDu : Bool) : Cfg m
  | drvFin (b : Fin m → Bool) (st : FinSt) : Cfg m
  | drvDone (b : Fin m → Bool) (isDc : Bool) : Cfg m
  | unw (q : Fin m) (hq : q.val + 1 < m) (wk : WaitKind) (b : Fin m → Bool) (st : UnwSt) : Cfg m
  | unwFin (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) (st : FinSt) : Cfg m
  | unwDone (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) (st : DoneSt) : Cfg m

def quietSt (b : Bool) : BitSt := if b then .m1 else .m0

def cfgDrv {m : ℕ} : Cfg m → DrvSt
  | .drv wk _ false => .dw (wk == .R0)
  | .drv wk _ true => .du (wk == .R0)
  | .drvFin _ st => .hold st.isR0
  | .drvDone _ false => .dv
  | .drvDone _ true => .dc
  | _ => .idle

def cfgTop {m : ℕ} : Cfg m → TopSt
  | .topLt => .lt | .topFin => .fin | _ => .idle

def cfgBit {m : ℕ} : Cfg m → Fin m → BitSt
  | .topLt, _ => .call
  | .topFin, _ => .call
  | .up1 p b st, i =>
      if i.val < p.val then .call
      else if i.val = p.val then
        match st with
        | .enter1 => .enter1 | .callSaP1 => .callSaP1 | .callS1 => .callS1 | .callC2 => .callC2
      else quietSt (b i)
  | .up0 p b st, i =>
      if i.val < p.val then .call
      else if i.val = p.val then
        match st with
        | .enter0 => .enter0 | .flipSbL => .flipSbL | .flipS0 => .flipS0
        | .flipSbS0 => .flipSbS0 | .flipR1 => .flipR1 | .flipSaS0 => .flipSaS0
        | .flipP1 => .flipP1 | .flipSbP1 => .flipSbP1 | .flipR0 => .flipR0
        | .flipSbR0 => .flipSbR0 | .flipSbR1 => .flipSbR1
      else quietSt (b i)
  | .drv wk b _, i => if i.val = 0 then waitBitSt wk else quietSt (b i)
  | .drvFin b st, i => if i.val = 0 then finBitSt st else quietSt (b i)
  | .drvDone b _, i => quietSt (b i)
  | .unw q _ wk b st, i =>
      if i.val < q.val then .call
      else if i.val = q.val then unwBitSt (wk == .R0) st
      else if i.val = q.val + 1 then waitBitSt wk
      else quietSt (b i)
  | .unwFin q _ b st, i =>
      if i.val < q.val then .call
      else if i.val = q.val then .unwHold st.isR0
      else if i.val = q.val + 1 then finBitSt st
      else quietSt (b i)
  | .unwDone q _ b st, i =>
      if i.val < q.val then .call
      else if i.val = q.val then doneBitSt st
      else quietSt (b i)

def cfgCore (m : ℕ) (hm : 1 ≤ m) (c : Cfg m) : Core m → Core m
  | .drv d => drvCore m hm (cfgDrv c) d
  | .bit i bn => bitCore m i (cfgBit c i) bn
  | .splt i s fl => spltAt m i s (bitSpltMode (cfgBit c i) s) fl
  | .trap i t tn => trapCore i t tn
  | .top tp => topCore m hm (cfgTop c) tp

def finTok {m : ℕ} (i : Fin m) : FinSt → Core m
  | .saLR0 => .splt i .L false | .p0R0 => .bit i .p0
  | .sbP0R0 => .splt i .p0 true | .saR0 => .splt i .r0 false
  | .saLA => .splt i .L false | .p0A => .bit i .p0 | .saS0A => .splt i .s0 false
  | .p1 => .bit i .p1 | .saR1 => .splt i .r1 false

def cfgTok (m : ℕ) (hm : 1 ≤ m) : Cfg m → Core m
  | .topLt => .top .Lt
  | .topFin => .top .fin0
  | .up1 p _ .enter1 => .bit p .L | .up1 p _ .callSaP1 => .splt p .p1 false
  | .up1 p _ .callS1 => .bit p .s1 | .up1 p _ .callC2 => .bit p .c2
  | .up0 p _ .enter0 => .bit p .L | .up0 p _ .flipSbL => .splt p .L true
  | .up0 p _ .flipS0 => .bit p .s0 | .up0 p _ .flipSbS0 => .splt p .s0 true
  | .up0 p _ .flipR1 => .bit p .r1 | .up0 p _ .flipSaS0 => .splt p .s0 false
  | .up0 p _ .flipP1 => .bit p .p1 | .up0 p _ .flipSbP1 => .splt p .p1 true
  | .up0 p _ .flipR0 => .bit p .r0 | .up0 p _ .flipSbR0 => .splt p .r0 true
  | .up0 p _ .flipSbR1 => .splt p .r1 true
  | .drv _ _ false => .drv .dw | .drv _ _ true => .drv .du
  | .drvFin _ st => finTok ⟨0, hm⟩ st
  | .drvDone _ false => .drv .dv | .drvDone _ true => .drv .dc
  | .unw q _ _ _ .w => .bit q .w | .unw q _ _ _ .s0 => .bit q .s0
  | .unw q _ _ _ .c1a => .bit q .c1 | .unw q _ _ _ .saP0 => .splt q .p0 false
  | .unw q _ _ _ .r0 => .bit q .r0 | .unw q _ _ _ .p0 => .bit q .p0
  | .unw q _ _ _ .s1 => .bit q .s1 | .unw q _ _ _ .c1b => .bit q .c1
  | .unw q _ _ _ .u => .bit q .u
  | .unwFin q hq _ st => finTok ⟨q.val + 1, hq⟩ st
  | .unwDone q _ _ .v => .bit q .v | .unwDone q _ _ .r1 => .bit q .r1
  | .unwDone q _ _ .sbR1 => .splt q .r1 true

def Matches {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (AnyV m k)) (c : Cfg m) : Prop :=
  IsAcceptable (anyGraph m hm k hk) μ ∧ PadsMated μ ∧
    ∀ x : Core m, μ.val (.inl x) = .inl (cfgCore m hm c x)

def coreMove {m : ℕ} (f : Core m → Core m) (τ b : Core m) (x : Core m) : Core m :=
  if x = τ then b else if x = b then τ else if x = f b then x else f x

theorem matches_of_blockingMove {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {c c' : Cfg m} {τ b : Core m}
    (hM : Matches hm hk μ c)
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ (.inl τ) (.inl b))
    (hτ : cfgCore m hm c τ = τ)
    (hnext : ∀ x : Core m, cfgCore m hm c' x = coreMove (cfgCore m hm c) τ b x) :
    Matches hm hk (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c' := by
  have hstep : KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ
      (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
    ⟨hM.1, .inl τ, .inl b, hb, rfl⟩
  have hacc' : IsAcceptable (anyGraph m hm k hk)
      (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
    blockingMove_isAcceptable hM.1 hb.1 hb.2.1
  have hp' : PadsMated (blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1) := by
    intro d j fl
    change blockingMoveFun μ (.inl τ) (.inl b) (.inr (d, j, fl)) = .inr (d, j, !fl)
    simp [blockingMoveFun, hM.2.2 τ, hM.2.2 b, hM.2.1 d j fl]
  refine ⟨hacc', hp', fun x => ?_⟩
  change blockingMoveFun μ (.inl τ) (.inl b) (.inl x) = .inl (cfgCore m hm c' x)
  rw [hnext x]
  simp only [blockingMoveFun, coreMove, hM.2.2 τ, hM.2.2 b, hM.2.2 x, hτ, Sum.inl.injEq]
  split_ifs <;> simp_all

theorem step_of_matches {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {c c' : Cfg m} {τ b : Core m}
    (hM : Matches hm hk μ c) (hτ : cfgCore m hm c τ = τ)
    (hL : b ∈ (coreHL m hm τ).2) (hbeat : beatsHL m hm b τ (cfgCore m hm c b))
    (hnext : ∀ x : Core m, cfgCore m hm c' x = coreMove (cfgCore m hm c) τ b x) :
    ∃ μ', KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ μ' ∧
      Matches hm hk μ' c' := by
  have hb := kBlockingPair_token_mk hM.1 (hM.2.2 τ |>.trans (congrArg Sum.inl hτ))
    (hM.2.2 b) hL hbeat
  exact ⟨_, ⟨hM.1, .inl τ, .inl b, hb, rfl⟩, matches_of_blockingMove hM hb hτ hnext⟩

theorem matches_anyStart (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    Matches hm hk (anyStart m hm k) (.up0 ⟨0, hm⟩ (fun _ => false) .enter0) := by
  refine ⟨anyStart_isAcceptable m hm k hk, fun c j b => rfl, fun x => ?_⟩
  change anyStartFun m hm k (.inl x) = .inl (cfgCore m hm (.up0 ⟨0, hm⟩ (fun _ => false) .enter0) x)
  rcases x with d | ⟨i, bn⟩ | ⟨i, s, fl⟩ | ⟨i, t, tn⟩ | tp
  · cases d <;> rfl
  · have hlt : ¬ i.val < (⟨0, hm⟩ : Fin m).val := Nat.not_lt_zero _
    dsimp only [cfgCore, cfgBit]; rw [if_neg hlt]
    by_cases h0 : i.val = 0
    · rw [if_pos h0]; cases bn
      · dsimp only [anyStartFun, bitCore]; rw [dif_pos h0]
      all_goals rfl
    · rw [if_neg h0]; change anyStartFun m hm k (.inl (.bit i bn)) = .inl (bitM0 m i bn)
      cases bn
      · dsimp only [anyStartFun, bitM0, prevU]; rw [dif_neg h0, dif_neg h0]
      all_goals rfl
  · have hlt : ¬ i.val < (⟨0, hm⟩ : Fin m).val := Nat.not_lt_zero _
    dsimp only [cfgCore, cfgBit]; rw [if_neg hlt]
    by_cases h0 : i.val = 0
    · rw [if_pos h0]; cases s <;> cases fl <;> rfl
    · rw [if_neg h0]; cases s <;> cases fl <;> rfl
  · cases tn <;> rfl
  · cases tp <;> rfl

theorem eq_anyTarget_of_matches_topFin {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} (hM : Matches hm hk μ .topFin) : μ = anyTarget m k := by
  apply Subtype.ext; apply Equiv.ext; intro x
  rcases x with (d | ⟨i, bn⟩ | ⟨i, s, fl⟩ | ⟨i, t, tn⟩ | tp) | ⟨c, j, b⟩
  · rw [hM.2.2]; cases d <;> rfl
  · rw [hM.2.2]; cases bn <;> rfl
  · rw [hM.2.2]; cases s <;> cases fl <;> rfl
  · rw [hM.2.2]; cases tn <;> rfl
  · rw [hM.2.2]; cases tp <;> rfl
  · rw [hM.2.1]; rfl

private theorem prevU_ne_bit (m : ℕ) (i : Fin m) (bn : BitNode) : prevU m i ≠ .bit i bn := by
  unfold prevU; split_ifs with h
  · simp
  · intro heq; have hval : i.val - 1 = i.val := congrArg Fin.val (Core.bit.inj heq).1; omega

private theorem nextL_ne_bit (m : ℕ) (i : Fin m) (bn : BitNode) : nextL m i ≠ .bit i bn := by
  unfold nextL; split_ifs with h
  · intro heq; have hval : i.val + 1 = i.val := congrArg Fin.val (Core.bit.inj heq).1; omega
  · simp

private theorem nextR_ne_bitV (m : ℕ) (i : Fin m) (r0 : Bool) : nextR m i r0 ≠ .bit i .v := by
  unfold nextR; split_ifs <;> simp

private theorem bitM0_ne_self (m : ℕ) (i : Fin m) (bn : BitNode) : bitM0 m i bn ≠ .bit i bn := by
  cases bn <;> simp [bitM0, prevU_ne_bit, nextL_ne_bit]

private theorem bitM1_ne_self (m : ℕ) (i : Fin m) (bn : BitNode) : bitM1 m i bn ≠ .bit i bn := by
  cases bn <;> simp [bitM1, prevU_ne_bit, nextL_ne_bit]

private theorem bitCall_ne_self (m : ℕ) (i : Fin m) (bn : BitNode) : bitCall m i bn ≠ .bit i bn := by
  cases bn <;> simp [bitCall]

def bitSingle : BitSt → Option BitNode
  | .enter1 => some .L | .callS1 => some .s1 | .callC2 => some .c2
  | .enter0 => some .L | .flipS0 => some .s0 | .flipR1 => some .r1
  | .flipP1 => some .p1 | .flipR0 => some .r0
  | .finP0R0 => some .p0 | .finP0A => some .p0 | .finP1 => some .p1
  | .unwW _ => some .w | .unwS0 _ => some .s0 | .unwC1a _ => some .c1
  | .unwR0 _ => some .r0 | .unwP0 _ => some .p0 | .unwS1 _ => some .s1
  | .unwC1b _ => some .c1 | .unwU _ => some .u
  | .unwV => some .v | .unwR1 => some .r1
  | _ => none

def spltSingle : BitSt → Option (SplitId × Bool)
  | .callSaP1 => some (.p1, false)
  | .flipSbL => some (.L, true) | .flipSbS0 => some (.s0, true)
  | .flipSaS0 => some (.s0, false) | .flipSbP1 => some (.p1, true)
  | .flipSbR0 => some (.r0, true) | .flipSbR1 => some (.r1, true)
  | .finSaLR0 => some (.L, false) | .finSbP0R0 => some (.p0, true) | .finSaR0 => some (.r0, false)
  | .finSaLA => some (.L, false) | .finSaS0A => some (.s0, false) | .finSaR1 => some (.r1, false)
  | .unwSaP0 _ => some (.p0, false) | .unwSbR1 => some (.r1, true)
  | _ => none

theorem bitCore_self_iff (m : ℕ) (i : Fin m) (st : BitSt) (bn : BitNode) :
    bitCore m i st bn = .bit i bn ↔ bitSingle st = some bn := by
  cases st <;> cases bn <;> dsimp only [bitCore, bitSingle] <;>
    first
    | exact iff_of_true rfl rfl
    | exact iff_of_false (bitM0_ne_self m i _) (by decide)
    | exact iff_of_false (bitM1_ne_self m i _) (by decide)
    | exact iff_of_false (bitCall_ne_self m i _) (by decide)
    | exact iff_of_false (nextR_ne_bitV m i _) (by decide)
    | exact iff_of_false (by intro h; cases h) (by decide)

private theorem spltAt_self_iff (m : ℕ) (i : Fin m) (s : SplitId) (md : SpltMode) (fl : Bool) :
    spltAt m i s md fl = .splt i s fl ↔ (md = .fwd ∧ fl = true) ∨ (md = .bwd ∧ fl = false) := by
  cases md <;> cases fl <;> cases s <;>
    simp [spltAt, splitSrc, splitDst, prevV] <;>
    try (split_ifs <;> simp)

private theorem bitSpltMode_single_iff (st : BitSt) (s : SplitId) (fl : Bool) :
    ((bitSpltMode st s = .fwd ∧ fl = true) ∨ (bitSpltMode st s = .bwd ∧ fl = false)) ↔
      spltSingle st = some (s, fl) := by
  cases st <;> cases s <;> cases fl <;> (dsimp only [bitSpltMode, spltSingle]; decide)

theorem spltCore_self_iff (m : ℕ) (i : Fin m) (st : BitSt) (s : SplitId) (fl : Bool) :
    spltAt m i s (bitSpltMode st s) fl = .splt i s fl ↔ spltSingle st = some (s, fl) :=
  (spltAt_self_iff m i s (bitSpltMode st s) fl).trans (bitSpltMode_single_iff st s fl)

def drvSingle : DrvSt → Option DrvNode
  | .dw _ => some .dw | .du _ => some .du | .dv => some .dv | .dc => some .dc | _ => none

theorem drvCore_self_iff (m : ℕ) (hm : 1 ≤ m) (st : DrvSt) (d : DrvNode) :
    drvCore m hm st d = .drv d ↔ drvSingle st = some d := by
  cases st <;> cases d <;> simp [drvCore, drvSingle]

def topSingle : TopSt → Option TopNode
  | .lt => some .Lt | .fin => some .fin0 | _ => none

theorem topCore_self_iff (m : ℕ) (hm : 1 ≤ m) (st : TopSt) (t : TopNode) :
    topCore m hm st t = .top t ↔ topSingle st = some t := by
  cases st <;> cases t <;> simp [topCore, topSingle]

private theorem bitSingle_none_iff {m : ℕ} {i : Fin m} {bn : BitNode} {c : Core m} {st : BitSt}
    (h : bitSingle st = none) (hne : Core.bit i bn ≠ c) :
    bitSingle st = some bn ↔ Core.bit i bn = c := by
  rw [h]; exact iff_of_false (by simp) hne

private theorem spltSingle_none_iff {m : ℕ} {i : Fin m} {s : SplitId} {fl : Bool} {c : Core m}
    {st : BitSt} (h : spltSingle st = none) (hne : Core.splt i s fl ≠ c) :
    spltSingle st = some (s, fl) ↔ Core.splt i s fl = c := by
  rw [h]; exact iff_of_false (by simp) hne

private theorem quietSt_bitSingle (b : Bool) : bitSingle (quietSt b) = none := by cases b <;> rfl
private theorem quietSt_spltSingle (b : Bool) : spltSingle (quietSt b) = none := by cases b <;> rfl
private theorem waitBitSt_bitSingle (wk : WaitKind) : bitSingle (waitBitSt wk) = none := by cases wk <;> rfl
private theorem waitBitSt_spltSingle (wk : WaitKind) : spltSingle (waitBitSt wk) = none := by cases wk <;> rfl

theorem cfgCore_self_iff (m : ℕ) (hm : 1 ≤ m) (c : Cfg m) (x : Core m) :
    cfgCore m hm c x = x ↔ x = cfgTok m hm c := by
  rcases x with d | ⟨i, bn⟩ | ⟨i, s, fl⟩ | ⟨i, t, tn⟩ | tp
  · change drvCore m hm (cfgDrv c) d = .drv d ↔ _
    rw [drvCore_self_iff]
    cases c with
    | drv _ _ isDu => cases isDu <;> simp [cfgDrv, drvSingle, cfgTok, eq_comm]
    | drvFin _ st => cases st <;> simp [cfgDrv, drvSingle, cfgTok, finTok]
    | drvDone _ isDc => cases isDc <;> simp [cfgDrv, drvSingle, cfgTok, eq_comm]
    | unwFin _ _ _ st => cases st <;> simp [cfgDrv, drvSingle, cfgTok, finTok]
    | up1 _ _ st => cases st <;> simp [cfgDrv, drvSingle, cfgTok]
    | up0 _ _ st => cases st <;> simp [cfgDrv, drvSingle, cfgTok]
    | unw _ _ _ _ st => cases st <;> simp [cfgDrv, drvSingle, cfgTok]
    | unwDone _ _ _ st => cases st <;> simp [cfgDrv, drvSingle, cfgTok]
    | topLt | topFin => simp [cfgDrv, drvSingle, cfgTok]
  · change bitCore m i (cfgBit c i) bn = .bit i bn ↔ _
    rw [bitCore_self_iff]
    cases c with
    | topLt | topFin => simp [cfgBit, bitSingle, cfgTok]
    | up1 p b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2
      · have hne : i ≠ p := fun h => by subst h; omega
        exact bitSingle_none_iff rfl (by cases st <;> simp [cfgTok, hne])
      · have hi : i = p := Fin.ext h2; subst hi
        cases st <;> simp [bitSingle, cfgTok, eq_comm]
      · have hne : i ≠ p := fun h => h2 (congrArg Fin.val h)
        exact bitSingle_none_iff (quietSt_bitSingle _) (by cases st <;> simp [cfgTok, hne])
    | up0 p b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2
      · have hne : i ≠ p := fun h => by subst h; omega
        exact bitSingle_none_iff rfl (by cases st <;> simp [cfgTok, hne])
      · have hi : i = p := Fin.ext h2; subst hi
        cases st <;> simp [bitSingle, cfgTok, eq_comm]
      · have hne : i ≠ p := fun h => h2 (congrArg Fin.val h)
        exact bitSingle_none_iff (quietSt_bitSingle _) (by cases st <;> simp [cfgTok, hne])
    | drv wk b isDu =>
      dsimp only [cfgBit]; split_ifs
      · exact bitSingle_none_iff (waitBitSt_bitSingle _) (by cases isDu <;> simp [cfgTok])
      · exact bitSingle_none_iff (quietSt_bitSingle _) (by cases isDu <;> simp [cfgTok])
    | drvFin b st =>
      dsimp only [cfgBit]; split_ifs with h0
      · have hi : i = ⟨0, hm⟩ := Fin.ext h0; subst hi
        cases st <;> simp [finBitSt, bitSingle, cfgTok, finTok, eq_comm]
      · have hne : i ≠ ⟨0, hm⟩ := fun h => h0 (congrArg Fin.val h)
        exact bitSingle_none_iff (quietSt_bitSingle _) (by cases st <;> simp [cfgTok, finTok, hne])
    | drvDone b isDc =>
      exact bitSingle_none_iff (quietSt_bitSingle _) (by cases isDc <;> simp [cfgTok])
    | unw q hq wk b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2 h3
      · have hne : i ≠ q := fun h => by subst h; omega
        exact bitSingle_none_iff rfl (by cases st <;> simp [cfgTok, hne])
      · have hi : i = q := Fin.ext h2; subst hi
        cases st <;> simp [unwBitSt, bitSingle, cfgTok, eq_comm]
      · have hne : i ≠ q := fun h => h2 (congrArg Fin.val h)
        exact bitSingle_none_iff (waitBitSt_bitSingle _) (by cases st <;> simp [cfgTok, hne])
      · have hne : i ≠ q := fun h => h2 (congrArg Fin.val h)
        exact bitSingle_none_iff (quietSt_bitSingle _) (by cases st <;> simp [cfgTok, hne])
    | unwFin q hq b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2 h3
      · have hne : i ≠ ⟨q.val + 1, hq⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        exact bitSingle_none_iff rfl (by cases st <;> simp [cfgTok, finTok, hne])
      · have hne : i ≠ ⟨q.val + 1, hq⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        exact bitSingle_none_iff rfl (by cases st <;> simp [cfgTok, finTok, hne])
      · have hi : i = ⟨q.val + 1, hq⟩ := Fin.ext h3; subst hi
        cases st <;> simp [finBitSt, bitSingle, cfgTok, finTok, eq_comm]
      · have hne : i ≠ ⟨q.val + 1, hq⟩ := fun h => h3 (congrArg Fin.val h)
        exact bitSingle_none_iff (quietSt_bitSingle _) (by cases st <;> simp [cfgTok, finTok, hne])
    | unwDone q hq b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2
      · have hne : i ≠ q := fun h => by subst h; omega
        exact bitSingle_none_iff rfl (by cases st <;> simp [cfgTok, hne])
      · have hi : i = q := Fin.ext h2; subst hi
        cases st <;> simp [doneBitSt, bitSingle, cfgTok, eq_comm]
      · have hne : i ≠ q := fun h => h2 (congrArg Fin.val h)
        exact bitSingle_none_iff (quietSt_bitSingle _) (by cases st <;> simp [cfgTok, hne])
  · change spltAt m i s (bitSpltMode (cfgBit c i) s) fl = .splt i s fl ↔ _
    rw [spltCore_self_iff]
    cases c with
    | topLt | topFin => simp [cfgBit, spltSingle, cfgTok]
    | up1 p b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2
      · have hne : i ≠ p := fun h => by subst h; omega
        exact spltSingle_none_iff rfl (by cases st <;> simp [cfgTok, hne])
      · have hi : i = p := Fin.ext h2; subst hi
        cases st <;> simp [spltSingle, cfgTok, eq_comm]
      · have hne : i ≠ p := fun h => h2 (congrArg Fin.val h)
        exact spltSingle_none_iff (quietSt_spltSingle _) (by cases st <;> simp [cfgTok, hne])
    | up0 p b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2
      · have hne : i ≠ p := fun h => by subst h; omega
        exact spltSingle_none_iff rfl (by cases st <;> simp [cfgTok, hne])
      · have hi : i = p := Fin.ext h2; subst hi
        cases st <;> simp [spltSingle, cfgTok, eq_comm]
      · have hne : i ≠ p := fun h => h2 (congrArg Fin.val h)
        exact spltSingle_none_iff (quietSt_spltSingle _) (by cases st <;> simp [cfgTok, hne])
    | drv wk b isDu =>
      dsimp only [cfgBit]; split_ifs
      · exact spltSingle_none_iff (waitBitSt_spltSingle _) (by cases isDu <;> simp [cfgTok])
      · exact spltSingle_none_iff (quietSt_spltSingle _) (by cases isDu <;> simp [cfgTok])
    | drvFin b st =>
      dsimp only [cfgBit]; split_ifs with h0
      · have hi : i = ⟨0, hm⟩ := Fin.ext h0; subst hi
        cases st <;> simp [finBitSt, spltSingle, cfgTok, finTok, eq_comm]
      · have hne : i ≠ ⟨0, hm⟩ := fun h => h0 (congrArg Fin.val h)
        exact spltSingle_none_iff (quietSt_spltSingle _) (by cases st <;> simp [cfgTok, finTok, hne])
    | drvDone b isDc =>
      exact spltSingle_none_iff (quietSt_spltSingle _) (by cases isDc <;> simp [cfgTok])
    | unw q hq wk b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2 h3
      · have hne : i ≠ q := fun h => by subst h; omega
        exact spltSingle_none_iff rfl (by cases st <;> simp [cfgTok, hne])
      · have hi : i = q := Fin.ext h2; subst hi
        cases st <;> simp [unwBitSt, spltSingle, cfgTok, eq_comm]
      · have hne : i ≠ q := fun h => h2 (congrArg Fin.val h)
        exact spltSingle_none_iff (waitBitSt_spltSingle _) (by cases st <;> simp [cfgTok, hne])
      · have hne : i ≠ q := fun h => h2 (congrArg Fin.val h)
        exact spltSingle_none_iff (quietSt_spltSingle _) (by cases st <;> simp [cfgTok, hne])
    | unwFin q hq b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2 h3
      · have hne : i ≠ ⟨q.val + 1, hq⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        exact spltSingle_none_iff rfl (by cases st <;> simp [cfgTok, finTok, hne])
      · have hne : i ≠ ⟨q.val + 1, hq⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        exact spltSingle_none_iff rfl (by cases st <;> simp [cfgTok, finTok, hne])
      · have hi : i = ⟨q.val + 1, hq⟩ := Fin.ext h3; subst hi
        cases st <;> simp [finBitSt, spltSingle, cfgTok, finTok, eq_comm]
      · have hne : i ≠ ⟨q.val + 1, hq⟩ := fun h => h3 (congrArg Fin.val h)
        exact spltSingle_none_iff (quietSt_spltSingle _) (by cases st <;> simp [cfgTok, finTok, hne])
    | unwDone q hq b st =>
      dsimp only [cfgBit]; split_ifs with h1 h2
      · have hne : i ≠ q := fun h => by subst h; omega
        exact spltSingle_none_iff rfl (by cases st <;> simp [cfgTok, hne])
      · have hi : i = q := Fin.ext h2; subst hi
        cases st <;> simp [doneBitSt, spltSingle, cfgTok, eq_comm]
      · have hne : i ≠ q := fun h => h2 (congrArg Fin.val h)
        exact spltSingle_none_iff (quietSt_spltSingle _) (by cases st <;> simp [cfgTok, hne])
  · change trapCore i t tn = .trap i t tn ↔ _
    have h1 : trapCore i t tn ≠ .trap i t tn := by cases tn <;> simp [trapCore]
    have h2 : .trap i t tn ≠ cfgTok m hm c := by
      cases c with
      | drv _ _ isDu => cases isDu <;> simp [cfgTok]
      | drvFin _ st => cases st <;> simp [cfgTok, finTok]
      | drvDone _ isDc => cases isDc <;> simp [cfgTok]
      | unwFin _ _ _ st => cases st <;> simp [cfgTok, finTok]
      | up1 _ _ st => cases st <;> simp [cfgTok]
      | up0 _ _ st => cases st <;> simp [cfgTok]
      | unw _ _ _ _ st => cases st <;> simp [cfgTok]
      | unwDone _ _ _ st => cases st <;> simp [cfgTok]
      | topLt | topFin => simp [cfgTok]
    exact iff_of_false h1 h2
  · change topCore m hm (cfgTop c) tp = .top tp ↔ _
    rw [topCore_self_iff]
    cases c with
    | topLt | topFin => simp [cfgTop, topSingle, cfgTok, eq_comm]
    | up1 _ _ st => cases st <;> simp [cfgTop, topSingle, cfgTok]
    | up0 _ _ st => cases st <;> simp [cfgTop, topSingle, cfgTok]
    | drv _ _ isDu => cases isDu <;> simp [cfgTop, topSingle, cfgTok]
    | drvFin _ st => cases st <;> simp [cfgTop, topSingle, cfgTok, finTok]
    | drvDone _ isDc => cases isDc <;> simp [cfgTop, topSingle, cfgTok]
    | unw _ _ _ _ st => cases st <;> simp [cfgTop, topSingle, cfgTok]
    | unwFin _ _ _ st => cases st <;> simp [cfgTop, topSingle, cfgTok, finTok]
    | unwDone _ _ _ st => cases st <;> simp [cfgTop, topSingle, cfgTok]

theorem cfgCore_tok (m : ℕ) (hm : 1 ≤ m) (c : Cfg m) :
    cfgCore m hm c (cfgTok m hm c) = cfgTok m hm c :=
  (cfgCore_self_iff m hm c (cfgTok m hm c)).mpr rfl

theorem Matches.coreSingle {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {c : Cfg m} (hM : Matches hm hk μ c) :
    CoreSingle μ (cfgTok m hm c) := by
  intro x; rw [hM.2.2 x, Sum.inl.injEq]; exact cfgCore_self_iff m hm c x

theorem cfg_eq_topFin_of_tok_fin0 {m : ℕ} {hm : 1 ≤ m} {c : Cfg m}
    (h : cfgTok m hm c = .top .fin0) : c = .topFin := by
  cases c with
  | topFin => rfl
  | topLt => simp [cfgTok] at h
  | up1 _ _ st => cases st <;> simp [cfgTok] at h
  | up0 _ _ st => cases st <;> simp [cfgTok] at h
  | drv _ _ isDu => cases isDu <;> simp [cfgTok] at h
  | drvFin _ st => cases st <;> simp [cfgTok, finTok] at h
  | drvDone _ isDc => cases isDc <;> simp [cfgTok] at h
  | unw _ _ _ _ st => cases st <;> simp [cfgTok] at h
  | unwFin _ _ _ st => cases st <;> simp [cfgTok, finTok] at h
  | unwDone _ _ _ st => cases st <;> simp [cfgTok] at h

/-- Upper bit weight: sum of `2^j` over `j ≥ lo` with `b j = true`. -/
def upperVal {m : ℕ} (b : Fin m → Bool) (lo : ℕ) : ℕ :=
  ((List.finRange m).filter (fun j => decide (lo ≤ j.val) && b j)).foldl (fun acc j => acc + 2 ^ j.val) 0

/-- Potential `cfgPhi c` counting bit-flips (`0` at `anyStart`, `2^m` at `topFin`). -/
def cfgPhi {m : ℕ} : Cfg m → ℕ
  | .topLt => 2 ^ m - 1
  | .topFin => 2 ^ m
  | .up1 p b _ => upperVal b (p.val + 1) + 2 ^ (p.val + 1) - 1
  | .up0 p b st =>
      match st with
      | .flipR0 | .flipSbR0 => upperVal b (p.val + 1) + 2 ^ p.val
      | _ => upperVal b (p.val + 1) + 2 ^ p.val - 1
  | .drv wk b _ => upperVal b 1 + if wk = .R0 then 1 else 0
  | .drvFin b st => upperVal b 1 + if st.isR0 then 1 else 0
  | .drvDone b _ => upperVal b 0
  | .unw q _ wk b _ => upperVal b (q.val + 2) + if wk = .R0 then 2 ^ (q.val + 1) else 0
  | .unwFin q _ b st => upperVal b (q.val + 2) + if st.isR0 then 2 ^ (q.val + 1) else 0
  | .unwDone q _ b _ => upperVal b (q.val + 1)

theorem upperVal_false {m : ℕ} (lo : ℕ) : upperVal (fun _ : Fin m => false) lo = 0 := by
  simp [upperVal]

theorem cfgPhi_start {m : ℕ} (hm : 1 ≤ m) :
    cfgPhi (.up0 ⟨0, hm⟩ (fun _ => false) .enter0) = 0 := by
  simp [cfgPhi, upperVal_false]

theorem cfgPhi_topFin {m : ℕ} : cfgPhi (.topFin : Cfg m) = 2 ^ m := rfl

/-- Configuration-level reachability lifted to `KReachable`. -/
def ReachCfg {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) (c₁ c₂ : Cfg m) : Prop :=
  ∀ μ₁, Matches hm hk μ₁ c₁ →
    ∃ μ₂, KReachable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ₁ μ₂ ∧
      Matches hm hk μ₂ c₂

theorem ReachCfg.refl {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} (c : Cfg m) :
    ReachCfg hm hk c c := fun μ hM => ⟨μ, Relation.ReflTransGen.refl, hM⟩

theorem ReachCfg.trans {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c₁ c₂ c₃ : Cfg m}
    (h12 : ReachCfg hm hk c₁ c₂) (h23 : ReachCfg hm hk c₂ c₃) : ReachCfg hm hk c₁ c₃ := by
  intro μ₁ hM₁
  rcases h12 μ₁ hM₁ with ⟨μ₂, hr12, hM₂⟩
  rcases h23 μ₂ hM₂ with ⟨μ₃, hr23, hM₃⟩
  exact ⟨μ₃, hr12.trans hr23, hM₃⟩

theorem ReachCfg.step {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c c' : Cfg m}
    {τ b : Core m} (hτ : cfgCore m hm c τ = τ) (hL : b ∈ (coreHL m hm τ).2)
    (hbeat : beatsHL m hm b τ (cfgCore m hm c b))
    (hnext : ∀ x : Core m, cfgCore m hm c' x = coreMove (cfgCore m hm c) τ b x) :
    ReachCfg hm hk c c' := fun μ hM => by
  rcases step_of_matches hM hτ hL hbeat hnext with ⟨μ', hstep, hM'⟩
  exact ⟨μ', Relation.ReflTransGen.single hstep, hM'⟩

/-- Local vertex address inside bit `i` (either a `BitNode` or a splitter node). -/
abbrev LocalNode := BitNode ⊕ (SplitId × Bool)

def localToCore {m : ℕ} (i : Fin m) : LocalNode → Core m
  | .inl bn => .bit i bn
  | .inr (s, fl) => .splt i s fl

def bitLocal (m : ℕ) (i : Fin m) (st : BitSt) : LocalNode → Core m
  | .inl bn => bitCore m i st bn
  | .inr (s, fl) => spltAt m i s (bitSpltMode st s) fl

theorem localToCore_inj {m : ℕ} {i : Fin m} {u v : LocalNode}
    (h : localToCore i u = localToCore i v) : u = v := by
  rcases u with bn | ⟨s, fl⟩ <;> rcases v with bn' | ⟨s', fl'⟩ <;> simp [localToCore] at h
  · rw [h]
  · rw [h.1, h.2]

theorem coreMove_local {m : ℕ} (hm : 1 ≤ m) (c c' : Cfg m) (i : Fin m)
    (t b old : LocalNode)
    (hdrv : cfgDrv c' = cfgDrv c) (htop : cfgTop c' = cfgTop c)
    (hother : ∀ j : Fin m, j ≠ i → cfgBit c' j = cfgBit c j)
    (hfb : bitLocal m i (cfgBit c i) b = localToCore i old)
    (hloc : ∀ u : LocalNode,
      bitLocal m i (cfgBit c' i) u =
        if u = t then localToCore i b
        else if u = b then localToCore i t
        else if u = old then localToCore i u
        else bitLocal m i (cfgBit c i) u) :
    ∀ x : Core m, cfgCore m hm c' x =
      coreMove (cfgCore m hm c) (localToCore i t) (localToCore i b) x := by
  have hcfgb : cfgCore m hm c (localToCore i b) = localToCore i old := by
    rcases b with bn | ⟨s, fl⟩ <;> exact hfb
  have hne_drv : ∀ d (u : LocalNode), Core.drv d ≠ localToCore i u := by
    intro d u; rcases u with bn | ⟨s, fl⟩ <;> simp [localToCore]
  have hne_trap : ∀ j tn tr (u : LocalNode), Core.trap j tn tr ≠ localToCore i u := by
    intro j tn tr u; rcases u with bn | ⟨s, fl⟩ <;> simp [localToCore]
  have hne_top : ∀ tp (u : LocalNode), Core.top tp ≠ localToCore i u := by
    intro tp u; rcases u with bn | ⟨s, fl⟩ <;> simp [localToCore]
  have hne_bit : ∀ j bn (u : LocalNode), j ≠ i → Core.bit j bn ≠ localToCore i u := by
    intro j bn u hji; rcases u with bn' | ⟨s, fl⟩ <;> simp [localToCore, hji]
  have hne_splt : ∀ j s fl (u : LocalNode), j ≠ i → Core.splt j s fl ≠ localToCore i u := by
    intro j s fl u hji; rcases u with bn' | ⟨s', fl'⟩ <;> simp [localToCore, hji]
  intro x; rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
  · simp only [coreMove, hcfgb]; simp [cfgCore, hdrv, hne_drv]
  · by_cases hji : j = i
    · subst hji
      have := hloc (.inl bn)
      simp only [coreMove, hcfgb]
      change bitLocal m j (cfgBit c' j) (.inl bn) = _
      rw [this]
      have h1 : (localToCore j (.inl bn) = localToCore j t) ↔ (.inl bn = t) :=
        ⟨localToCore_inj, congrArg _⟩
      have h2 : (localToCore j (.inl bn) = localToCore j b) ↔ (.inl bn = b) :=
        ⟨localToCore_inj, congrArg _⟩
      have h3 : (localToCore j (.inl bn) = localToCore j old) ↔ (.inl bn = old) :=
        ⟨localToCore_inj, congrArg _⟩
      change _ = if localToCore j (.inl bn) = localToCore j t then localToCore j b
        else if localToCore j (.inl bn) = localToCore j b then localToCore j t
        else if localToCore j (.inl bn) = localToCore j old then localToCore j (.inl bn)
        else bitLocal m j (cfgBit c j) (.inl bn)
      simp only [h1, h2, h3]
    · simp only [coreMove, hcfgb]; simp [cfgCore, hother j hji, hne_bit j bn _ hji]
  · by_cases hji : j = i
    · subst hji
      have := hloc (.inr (s, fl))
      simp only [coreMove, hcfgb]
      change bitLocal m j (cfgBit c' j) (.inr (s, fl)) = _
      rw [this]
      have h1 : (localToCore j (.inr (s, fl)) = localToCore j t) ↔ (.inr (s, fl) = t) :=
        ⟨localToCore_inj, congrArg _⟩
      have h2 : (localToCore j (.inr (s, fl)) = localToCore j b) ↔ (.inr (s, fl) = b) :=
        ⟨localToCore_inj, congrArg _⟩
      have h3 : (localToCore j (.inr (s, fl)) = localToCore j old) ↔ (.inr (s, fl) = old) :=
        ⟨localToCore_inj, congrArg _⟩
      change _ = if localToCore j (.inr (s, fl)) = localToCore j t then localToCore j b
        else if localToCore j (.inr (s, fl)) = localToCore j b then localToCore j t
        else if localToCore j (.inr (s, fl)) = localToCore j old then localToCore j (.inr (s, fl))
        else bitLocal m j (cfgBit c j) (.inr (s, fl))
      simp only [h1, h2, h3]
    · simp only [coreMove, hcfgb]; simp [cfgCore, hother j hji, hne_splt j s fl _ hji]
  · simp only [coreMove, hcfgb]; simp [cfgCore, hne_trap]
  · simp only [coreMove, hcfgb]; simp [cfgCore, htop, hne_top]

theorem cfgCore_localToCore {m : ℕ} (hm : 1 ≤ m) (c : Cfg m) (i : Fin m) (u : LocalNode) :
    cfgCore m hm c (localToCore i u) = bitLocal m i (cfgBit c i) u := by
  rcases u with bn | ⟨s, fl⟩ <;> rfl

theorem ReachCfg.local {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {c c' : Cfg m} {i : Fin m} (st st' : BitSt) (t b old : LocalNode)
    (hi1 : cfgBit c i = st) (hi2 : cfgBit c' i = st')
    (hdrv : cfgDrv c' = cfgDrv c) (htop : cfgTop c' = cfgTop c)
    (hother : ∀ j : Fin m, j ≠ i → cfgBit c' j = cfgBit c j)
    (hτ : bitLocal m i st t = localToCore i t)
    (hL : localToCore i b ∈ (coreHL m hm (localToCore i t)).2)
    (hfb : bitLocal m i st b = localToCore i old)
    (hbeat : beatsHL m hm (localToCore i b) (localToCore i t) (localToCore i old))
    (hloc : ∀ u : LocalNode,
      bitLocal m i st' u =
        if u = t then localToCore i b
        else if u = b then localToCore i t
        else if u = old then localToCore i u
        else bitLocal m i st u) :
    ReachCfg hm hk c c' := by
  refine ReachCfg.step (τ := localToCore i t) (b := localToCore i b) ?_ hL ?_ ?_
  · rw [cfgCore_localToCore, hi1]; exact hτ
  · rw [cfgCore_localToCore, hi1, hfb]; exact hbeat
  · exact coreMove_local hm c c' i t b old hdrv htop hother
      (by rw [hi1]; exact hfb) (fun u => by rw [hi1, hi2]; exact hloc u)

private theorem local_check {m : ℕ} {i : Fin m} {st st' : BitSt} {t b old : LocalNode}
    (h1 : ∀ bn : BitNode, bitCore m i st' bn =
      if (.inl bn : LocalNode) = t then localToCore i b
      else if (.inl bn : LocalNode) = b then localToCore i t
      else if (.inl bn : LocalNode) = old then .bit i bn
      else bitCore m i st bn)
    (h2 : ∀ (s : SplitId) (fl : Bool), spltAt m i s (bitSpltMode st' s) fl =
      if (.inr (s, fl) : LocalNode) = t then localToCore i b
      else if (.inr (s, fl) : LocalNode) = b then localToCore i t
      else if (.inr (s, fl) : LocalNode) = old then .splt i s fl
      else spltAt m i s (bitSpltMode st s) fl) :
    ∀ u : LocalNode, bitLocal m i st' u =
      if u = t then localToCore i b
      else if u = b then localToCore i t
      else if u = old then localToCore i u
      else bitLocal m i st u := by
  rintro (bn | ⟨s, fl⟩)
  · exact h1 bn
  · exact h2 s fl

theorem reach_up1_local {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up1 p b .enter1) (.up1 p b .callC2) := by
  have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ p →
      cfgBit (.up1 p b st₂) j = cfgBit (.up1 p b st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  have s1 : ReachCfg hm hk (.up1 p b .enter1) (.up1 p b .callSaP1) :=
    ReachCfg.local .enter1 .callSaP1 (.inl .L) (.inl .p1) (.inr (.p1, false))
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s2 : ReachCfg hm hk (.up1 p b .callSaP1) (.up1 p b .callS1) :=
    ReachCfg.local .callSaP1 .callS1 (.inr (.p1, false)) (.inr (.p1, true)) (.inl .s1)
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitDst])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s3 : ReachCfg hm hk (.up1 p b .callS1) (.up1 p b .callC2) :=
    ReachCfg.local .callS1 .callC2 (.inl .s1) (.inl .c1) (.inl .c2)
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  exact (s1.trans s2).trans s3

theorem reach_up0_local {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up0 p b .enter0) (.up0 p b .flipSbR0) := by
  have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ p →
      cfgBit (.up0 p b st₂) j = cfgBit (.up0 p b st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  have s1 : ReachCfg hm hk (.up0 p b .enter0) (.up0 p b .flipSbL) :=
    ReachCfg.local .enter0 .flipSbL (.inl .L) (.inr (.L, false)) (.inr (.L, true))
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitSrc])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s2 : ReachCfg hm hk (.up0 p b .flipSbL) (.up0 p b .flipS0) :=
    ReachCfg.local .flipSbL .flipS0 (.inr (.L, true)) (.inl .p0) (.inl .s0)
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL, splitDst]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s3 : ReachCfg hm hk (.up0 p b .flipS0) (.up0 p b .flipSbS0) :=
    ReachCfg.local .flipS0 .flipSbS0 (.inl .s0) (.inr (.s0, false)) (.inr (.s0, true))
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitSrc])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s4 : ReachCfg hm hk (.up0 p b .flipSbS0) (.up0 p b .flipR1) :=
    ReachCfg.local .flipSbS0 .flipR1 (.inr (.s0, true)) (.inl .p1) (.inl .r1)
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL, splitDst]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s5 : ReachCfg hm hk (.up0 p b .flipR1) (.up0 p b .flipSaS0) :=
    ReachCfg.local .flipR1 .flipSaS0 (.inl .r1) (.inl .s0) (.inr (.s0, false))
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s6 : ReachCfg hm hk (.up0 p b .flipSaS0) (.up0 p b .flipP1) :=
    ReachCfg.local .flipSaS0 .flipP1 (.inr (.s0, false)) (.inr (.s0, true)) (.inl .p1)
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitDst])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s7 : ReachCfg hm hk (.up0 p b .flipP1) (.up0 p b .flipSbP1) :=
    ReachCfg.local .flipP1 .flipSbP1 (.inl .p1) (.inr (.p1, false)) (.inr (.p1, true))
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitSrc])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s8 : ReachCfg hm hk (.up0 p b .flipSbP1) (.up0 p b .flipR0) :=
    ReachCfg.local .flipSbP1 .flipR0 (.inr (.p1, true)) (.inl .s1) (.inl .r0)
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL, splitDst]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s9 : ReachCfg hm hk (.up0 p b .flipR0) (.up0 p b .flipSbR0) :=
    ReachCfg.local .flipR0 .flipSbR0 (.inl .r0) (.inr (.r0, false)) (.inr (.r0, true))
      (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitSrc])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  exact (((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9

theorem reach_unw_local {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (wk : WaitKind) (b : Fin m → Bool) :
    ReachCfg hm hk (.unw q hq wk b .w) (.unw q hq wk b .u) := by
  let r0 : Bool := (wk == .R0)
  have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ q →
      cfgBit (.unw q hq wk b st₂) j = cfgBit (.unw q hq wk b st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ q.val := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  have s1 : ReachCfg hm hk (.unw q hq wk b .w) (.unw q hq wk b .s0) :=
    ReachCfg.local (.unwW r0) (.unwS0 r0) (.inl .w) (.inl .r1) (.inl .s0)
      (by simp [cfgBit, unwBitSt, r0]) (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s2 : ReachCfg hm hk (.unw q hq wk b .s0) (.unw q hq wk b .c1a) :=
    ReachCfg.local (.unwS0 r0) (.unwC1a r0) (.inl .s0) (.inl .s1) (.inl .c1)
      (by simp [cfgBit, unwBitSt, r0]) (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s3 : ReachCfg hm hk (.unw q hq wk b .c1a) (.unw q hq wk b .saP0) :=
    ReachCfg.local (.unwC1a r0) (.unwSaP0 r0) (.inl .c1) (.inl .p0) (.inr (.p0, false))
      (by simp [cfgBit, unwBitSt, r0]) (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s4 : ReachCfg hm hk (.unw q hq wk b .saP0) (.unw q hq wk b .r0) :=
    ReachCfg.local (.unwSaP0 r0) (.unwR0 r0) (.inr (.p0, false)) (.inr (.p0, true)) (.inl .r0)
      (by simp [cfgBit, unwBitSt, r0]) (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitDst])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s5 : ReachCfg hm hk (.unw q hq wk b .r0) (.unw q hq wk b .p0) :=
    ReachCfg.local (.unwR0 r0) (.unwP0 r0) (.inl .r0) (.inl .c1) (.inl .p0)
      (by simp [cfgBit, unwBitSt, r0]) (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s6 : ReachCfg hm hk (.unw q hq wk b .p0) (.unw q hq wk b .s1) :=
    ReachCfg.local (.unwP0 r0) (.unwS1 r0) (.inl .p0) (.inl .s0) (.inl .s1)
      (by simp [cfgBit, unwBitSt, r0]) (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s7 : ReachCfg hm hk (.unw q hq wk b .s1) (.unw q hq wk b .c1b) :=
    ReachCfg.local (.unwS1 r0) (.unwC1b r0) (.inl .s1) (.inl .r0) (.inl .c1)
      (by simp [cfgBit, unwBitSt, r0]) (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s8 : ReachCfg hm hk (.unw q hq wk b .c1b) (.unw q hq wk b .u) :=
    ReachCfg.local (.unwC1b r0) (.unwU r0) (.inl .c1) (.inl .c2) (.inl .u)
      (by simp [cfgBit, unwBitSt, r0]) (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  exact ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8

def enterCfg {m : ℕ} (p : Fin m) (b : Fin m → Bool) : Cfg m :=
  if b p then .up1 p b .enter1 else .up0 p b .enter0

theorem ReachCfg.stepWith {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {c c' : Cfg m} (τ b old : Core m)
    (hτ : cfgCore m hm c τ = τ) (hL : b ∈ (coreHL m hm τ).2)
    (hfb : cfgCore m hm c b = old) (hbeat : beatsHL m hm b τ old)
    (hnext : ∀ x : Core m, cfgCore m hm c' x =
      if x = τ then b else if x = b then τ else if x = old then x else cfgCore m hm c x) :
    ReachCfg hm hk c c' :=
  ReachCfg.step hτ hL (by rw [hfb]; exact hbeat) (fun x => by
    unfold coreMove; rw [hfb]; exact hnext x)

theorem reach_topLt_topFin {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    ReachCfg hm hk .topLt .topFin := by
  refine ReachCfg.stepWith (.top .Lt) (.top .fin) (.top .fin0) rfl (by simp [coreHL]) rfl
    (by simp [beatsHL, coreHL]) (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
  · rfl
  · rfl
  · rfl
  · rfl
  · cases tp <;> rfl

theorem reach_up1_exit_next {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (hp : p.val + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up1 p b .callC2) (enterCfg ⟨p.val + 1, hp⟩ b) := by
  let p1 : Fin m := ⟨p.val + 1, hp⟩
  have hne_pp1 : p ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p1] at this; omega
  have hbp : cfgBit (.up1 p b .callC2) p = .callC2 := by simp [cfgBit]
  have hbp1 : cfgBit (.up1 p b .callC2) p1 = quietSt (b p1) := by
    dsimp only [cfgBit, p1]; rw [if_neg (by omega), if_neg (by omega)]
  have hnl : nextL m p = .bit p1 .L := by unfold nextL; rw [dif_pos hp]
  have hfb : cfgCore m hm (.up1 p b .callC2) (.bit p .u) = .bit p1 .L := by
    change bitCore m p (cfgBit (.up1 p b .callC2) p) .u = _; rw [hbp]; exact hnl
  have hsame : ∀ j : Fin m, j ≠ p → j ≠ p1 →
      cfgBit (enterCfg p1 b) j = cfgBit (.up1 p b .callC2) j := by
    intro j hjp hjp1
    have hv1 : j.val ≠ p.val := fun h => hjp (Fin.ext h)
    have hv2 : j.val ≠ p1.val := fun h => hjp1 (Fin.ext h)
    cases hbv : b p1 <;> dsimp only [enterCfg, cfgBit, p1] at hbv hv2 ⊢ <;>
      simp only [hbv, Bool.false_eq_true, ↓reduceIte]
    · by_cases hlt : j.val < p.val
      · rw [if_pos (by omega), if_pos hlt]
      · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg hv1]
    · by_cases hlt : j.val < p.val
      · rw [if_pos (by omega), if_pos hlt]
      · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg hv1]
  refine ReachCfg.stepWith (.bit p .c2) (.bit p .u) (.bit p1 .L)
    (by change bitCore m p (cfgBit (.up1 p b .callC2) p) .c2 = _; rw [hbp]; rfl)
    (by simp [coreHL]) hfb
    (by simp only [beatsHL, coreHL, hnl]; exact ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
  · cases hbv : b p1 <;> (dsimp only [enterCfg, p1] at hbv ⊢; simp [hbv, cfgCore, cfgDrv])
  · by_cases hjp : j = p
    · subst hjp
      have h1 : cfgBit (enterCfg p1 b) j = .call := by cases hbv : b p1 <;> simp [enterCfg, hbv, cfgBit, p1]
      change bitCore m j (cfgBit (enterCfg p1 b) j) bn = _
      simp only [cfgCore]; rw [h1, hbp]
      cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [hne_pp1]
    · by_cases hjp1 : j = p1
      · subst hjp1; change bitCore m p1 (cfgBit (enterCfg p1 b) p1) bn = _
        simp only [cfgCore]; rw [hbp1]
        cases hbv : b p1
        · have h1 : cfgBit (enterCfg p1 b) p1 = .enter0 := by simp [enterCfg, hbv, cfgBit]
          rw [h1]; cases bn <;> dsimp only [bitCore, bitM0, quietSt] <;> simp [hne_pp1.symm]
        · have h1 : cfgBit (enterCfg p1 b) p1 = .enter1 := by simp [enterCfg, hbv, cfgBit]
          rw [h1]; cases bn <;> dsimp only [bitCore, bitM1, quietSt] <;> simp [hne_pp1.symm]
      · change bitCore m j (cfgBit (enterCfg p1 b) j) bn = _
        simp only [cfgCore]; rw [hsame j hjp hjp1]; simp [hjp, hjp1]
  · by_cases hjp : j = p
    · subst hjp
      have h1 : cfgBit (enterCfg p1 b) j = .call := by cases hbv : b p1 <;> simp [enterCfg, hbv, cfgBit, p1]
      change spltAt m j s (bitSpltMode (cfgBit (enterCfg p1 b) j) s) fl = _
      simp only [cfgCore]; rw [h1, hbp]; cases s <;> cases fl <;> rfl
    · by_cases hjp1 : j = p1
      · subst hjp1; change spltAt m p1 s (bitSpltMode (cfgBit (enterCfg p1 b) p1) s) fl = _
        simp only [cfgCore]; rw [hbp1]
        cases hbv : b p1
        · have h1 : cfgBit (enterCfg p1 b) p1 = .enter0 := by simp [enterCfg, hbv, cfgBit]
          rw [h1]; cases s <;> cases fl <;> rfl
        · have h1 : cfgBit (enterCfg p1 b) p1 = .enter1 := by simp [enterCfg, hbv, cfgBit]
          rw [h1]; cases s <;> cases fl <;> rfl
      · change spltAt m j s (bitSpltMode (cfgBit (enterCfg p1 b) j) s) fl = _
        simp only [cfgCore]; rw [hsame j hjp hjp1]; simp
  · simp [cfgCore]
  · cases hbv : b p1 <;> (dsimp only [enterCfg, p1] at hbv ⊢; simp [hbv, cfgCore, cfgTop])

theorem reach_up1_exit_top {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (hp : ¬ p.val + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up1 p b .callC2) .topLt := by
  have hbp : cfgBit (.up1 p b .callC2) p = .callC2 := by simp [cfgBit]
  have hnl : nextL m p = .top .Lt := by unfold nextL; rw [dif_neg hp]
  have hfb : cfgCore m hm (.up1 p b .callC2) (.bit p .u) = .top .Lt := by
    change bitCore m p (cfgBit (.up1 p b .callC2) p) .u = _; rw [hbp]; exact hnl
  refine ReachCfg.stepWith (.bit p .c2) (.bit p .u) (.top .Lt)
    (by change bitCore m p (cfgBit (.up1 p b .callC2) p) .c2 = _; rw [hbp]; rfl)
    (by simp [coreHL]) hfb
    (by simp only [beatsHL, coreHL, hnl]; exact ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
  · rfl
  · by_cases hjp : j = p
    · subst hjp; change bitCore m j .call bn = _; simp only [cfgCore]; rw [hbp]
      cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp
    · have hlt : j.val < p.val := by have := Fin.val_ne_of_ne hjp; omega
      have h1 : cfgBit (.up1 p b .callC2) j = .call := by simp [cfgBit, hlt]
      change bitCore m j .call bn = _; simp only [cfgCore]; rw [h1]; simp [hjp]
  · by_cases hjp : j = p
    · subst hjp; change spltAt m j s (bitSpltMode .call s) fl = _; simp only [cfgCore]; rw [hbp]
      cases s <;> cases fl <;> rfl
    · have hlt : j.val < p.val := by have := Fin.val_ne_of_ne hjp; omega
      have h1 : cfgBit (.up1 p b .callC2) j = .call := by simp [cfgBit, hlt]
      change spltAt m j s (bitSpltMode .call s) fl = _; simp only [cfgCore]; rw [h1]; simp
  · rfl
  · cases tp <;> rfl

private theorem cfgBit_drv_zero {m : ℕ} (hm : 1 ≤ m) (wk : WaitKind) (b : Fin m → Bool) (isDu : Bool) :
    cfgBit (.drv wk b isDu) ⟨0, hm⟩ = waitBitSt wk := by simp [cfgBit]

private theorem cfgBit_drvFin_zero {m : ℕ} (hm : 1 ≤ m) (b : Fin m → Bool) (st : FinSt) :
    cfgBit (.drvFin b st) ⟨0, hm⟩ = finBitSt st := by simp [cfgBit]

private theorem cfgBit_drvDone {m : ℕ} (b : Fin m → Bool) (isDc : Bool) (j : Fin m) :
    cfgBit (.drvDone b isDc) j = quietSt (b j) := rfl

theorem reach_up0_exit_drv {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (b : Fin m → Bool) :
    ReachCfg hm hk (.up0 ⟨0, hm⟩ b .flipSbR0) (.drv .R0 (Function.update b ⟨0, hm⟩ true) false) := by
  have hbz : cfgBit (.up0 ⟨0, hm⟩ b .flipSbR0) ⟨0, hm⟩ = .flipSbR0 := by simp [cfgBit]
  have hbz' : cfgBit (.drv .R0 (Function.update b ⟨0, hm⟩ true) false) ⟨0, hm⟩ = .waitR0 := by simp [cfgBit, waitBitSt]
  have hdst : splitDst m ⟨0, hm⟩ .r0 = .drv .dv := by simp [splitDst, prevV]
  have hL : .drv .dv ∈ (coreHL m hm (.splt ⟨0, hm⟩ .r0 true)).2 := by simp [coreHL, hdst]
  refine ReachCfg.stepWith (.splt ⟨0, hm⟩ .r0 true) (.drv .dv) (.drv .dw)
    (by dsimp only [cfgCore]; rw [hbz]; rfl) hL rfl
    (by simp only [beatsHL, coreHL]; exact ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
  · cases d <;> rfl
  · by_cases hjz : j = ⟨0, hm⟩
    · subst hjz; dsimp only [cfgCore]; rw [hbz', hbz]; cases bn <;> rfl
    · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
      have h1 : cfgBit (.up0 ⟨0, hm⟩ b .flipSbR0) j = quietSt (b j) := by
        dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
      have h2 : cfgBit (.drv .R0 (Function.update b ⟨0, hm⟩ true) false) j = quietSt (b j) := by
        dsimp only [cfgBit]; rw [if_neg hv, Function.update_of_ne hjz]
      dsimp only [cfgCore]; rw [h1, h2]; rfl
  · by_cases hjz : j = ⟨0, hm⟩
    · subst hjz; dsimp only [cfgCore]; rw [hbz', hbz]
      cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [hdst]
    · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
      have h1 : cfgBit (.up0 ⟨0, hm⟩ b .flipSbR0) j = quietSt (b j) := by
        dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
      have h2 : cfgBit (.drv .R0 (Function.update b ⟨0, hm⟩ true) false) j = quietSt (b j) := by
        dsimp only [cfgBit]; rw [if_neg hv, Function.update_of_ne hjz]
      dsimp only [cfgCore]; rw [h1, h2]; simp [hjz]
  · rfl
  · rfl

theorem reach_drv_R0 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (b : Fin m → Bool) (hbz : b ⟨0, hm⟩ = true) :
    ReachCfg hm hk (.drv .R0 b false) (.up1 ⟨0, hm⟩ b .enter1) := by
  have hothFin : ∀ st₁ st₂ (j : Fin m), j ≠ ⟨0, hm⟩ →
      cfgBit (.drvFin b st₂) j = cfgBit (.drvFin b st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  have s1 : ReachCfg hm hk (.drv .R0 b false) (.drv .R0 b true) := by
    refine ReachCfg.stepWith (.drv .dw) (.drv .dc) (.drv .du) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have s2 : ReachCfg hm hk (.drv .R0 b true) (.drvFin b .saLR0) := by
    have h1 : cfgBit (.drv .R0 b true) ⟨0, hm⟩ = .waitR0 := cfgBit_drv_zero hm .R0 b true
    have h2 : cfgBit (.drvFin b .saLR0) ⟨0, hm⟩ = .finSaLR0 := cfgBit_drvFin_zero hm b .saLR0
    have hpu : prevU m ⟨0, hm⟩ = .drv .du := by simp [prevU]
    have hL : .bit ⟨0, hm⟩ .L ∈ (coreHL m hm (.drv .du)).2 := by simp [coreHL]
    have hbeat : beatsHL m hm (.bit ⟨0, hm⟩ .L) (.drv .du) (.splt ⟨0, hm⟩ .L false) := by
      simp [beatsHL, coreHL, hpu]
    refine ReachCfg.stepWith (.drv .du) (.bit ⟨0, hm⟩ .L) (.splt ⟨0, hm⟩ .L false) rfl
      hL (by dsimp only [cfgCore]; rw [h1]; rfl) hbeat (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases bn <;> dsimp only [bitCore, bitM1, bitM0] <;> simp [hpu]
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.drv .R0 b true) j = quietSt (b j) := by simp [cfgBit, hv]
        have h4 : cfgBit (.drvFin b .saLR0) j = quietSt (b j) := by simp [cfgBit, hv]
        dsimp only [cfgCore]; rw [h3, h4]; simp [hjz]
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt, splitSrc, splitDst] <;> simp
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.drv .R0 b true) j = quietSt (b j) := by simp [cfgBit, hv]
        have h4 : cfgBit (.drvFin b .saLR0) j = quietSt (b j) := by simp [cfgBit, hv]
        dsimp only [cfgCore]; rw [h3, h4]; simp [hjz]
    · rfl
    · rfl
  have s3 : ReachCfg hm hk (.drvFin b .saLR0) (.drvFin b .p0R0) :=
    ReachCfg.local .finSaLR0 .finP0R0 (.inr (.L, false)) (.inr (.L, true)) (.inl .p0)
      (cfgBit_drvFin_zero hm b .saLR0) (cfgBit_drvFin_zero hm b .p0R0) rfl rfl (hothFin _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitDst])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s4 : ReachCfg hm hk (.drvFin b .p0R0) (.drvFin b .sbP0R0) :=
    ReachCfg.local .finP0R0 .finSbP0R0 (.inl .p0) (.inr (.p0, false)) (.inr (.p0, true))
      (cfgBit_drvFin_zero hm b .p0R0) (cfgBit_drvFin_zero hm b .sbP0R0) rfl rfl (hothFin _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitSrc])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s5 : ReachCfg hm hk (.drvFin b .sbP0R0) (.drvFin b .saR0) :=
    ReachCfg.local .finSbP0R0 .finSaR0 (.inr (.p0, true)) (.inl .r0) (.inr (.r0, false))
      (cfgBit_drvFin_zero hm b .sbP0R0) (cfgBit_drvFin_zero hm b .saR0) rfl rfl (hothFin _ _)
      rfl (by simp [localToCore, coreHL, splitDst]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s6 : ReachCfg hm hk (.drvFin b .saR0) (.drvDone b false) := by
    have h1 : cfgBit (.drvFin b .saR0) ⟨0, hm⟩ = .finSaR0 := cfgBit_drvFin_zero hm b .saR0
    have h2 : cfgBit (.drvDone b false) ⟨0, hm⟩ = .m1 := by simp [cfgBit, quietSt, hbz]
    have hdst : splitDst m ⟨0, hm⟩ .r0 = .drv .dv := by simp [splitDst, prevV]
    have hbeat : beatsHL m hm (.splt ⟨0, hm⟩ .r0 true) (.splt ⟨0, hm⟩ .r0 false) (.drv .dv) := by
      simp [beatsHL, coreHL, hdst]
    refine ReachCfg.stepWith (.splt ⟨0, hm⟩ .r0 false) (.splt ⟨0, hm⟩ .r0 true) (.drv .dv)
      (by dsimp only [cfgCore]; rw [h1]; rfl)
      (by simp [coreHL]) (by dsimp only [cfgCore]; rw [h1]; dsimp only [bitSpltMode, spltAt]; exact hdst)
      hbeat (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]; cases bn <;> rfl
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.drvFin b .saR0) j = quietSt (b j) := by simp [cfgBit, hv]
        dsimp only [cfgCore]; rw [h3, cfgBit_drvDone]; rfl
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.drvFin b .saR0) j = quietSt (b j) := by simp [cfgBit, hv]
        dsimp only [cfgCore]; rw [h3, cfgBit_drvDone]; simp [hjz]
    · rfl
    · rfl
  have s7 : ReachCfg hm hk (.drvDone b false) (.drvDone b true) := by
    refine ReachCfg.stepWith (.drv .dv) (.drv .dw) (.drv .dc) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have s8 : ReachCfg hm hk (.drvDone b true) (.up1 ⟨0, hm⟩ b .enter1) := by
    have h1 : cfgBit (.drvDone b true) ⟨0, hm⟩ = .m1 := by simp [cfgBit, quietSt, hbz]
    have h2 : cfgBit (.up1 ⟨0, hm⟩ b .enter1) ⟨0, hm⟩ = .enter1 := by simp [cfgBit]
    refine ReachCfg.stepWith (.drv .dc) (.drv .du) (.bit ⟨0, hm⟩ .L) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases bn <;> dsimp only [bitCore, bitM1] <;> simp
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.up1 ⟨0, hm⟩ b .enter1) j = quietSt (b j) := by
          dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
        dsimp only [cfgCore]; rw [h3, cfgBit_drvDone]; simp [hjz]
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases s <;> cases fl <;> rfl
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.up1 ⟨0, hm⟩ b .enter1) j = quietSt (b j) := by
          dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
        dsimp only [cfgCore]; rw [h3, cfgBit_drvDone]; rfl
    · rfl
    · rfl
  exact ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8

theorem reach_drv_R1U {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (b : Fin m → Bool) (hbz : b ⟨0, hm⟩ = false) :
    ReachCfg hm hk (.drv .R1U b false) (.up0 ⟨0, hm⟩ b .enter0) := by
  have hothFin : ∀ st₁ st₂ (j : Fin m), j ≠ ⟨0, hm⟩ →
      cfgBit (.drvFin b st₂) j = cfgBit (.drvFin b st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  have s1 : ReachCfg hm hk (.drv .R1U b false) (.drv .R1U b true) := by
    refine ReachCfg.stepWith (.drv .dw) (.drv .dc) (.drv .du) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have s2 : ReachCfg hm hk (.drv .R1U b true) (.drvFin b .p1) := by
    have h1 : cfgBit (.drv .R1U b true) ⟨0, hm⟩ = .waitR1U := cfgBit_drv_zero hm .R1U b true
    have h2 : cfgBit (.drvFin b .p1) ⟨0, hm⟩ = .finP1 := cfgBit_drvFin_zero hm b .p1
    have hpu : prevU m ⟨0, hm⟩ = .drv .du := by simp [prevU]
    have hL : .bit ⟨0, hm⟩ .L ∈ (coreHL m hm (.drv .du)).2 := by simp [coreHL]
    have hbeat : beatsHL m hm (.bit ⟨0, hm⟩ .L) (.drv .du) (.bit ⟨0, hm⟩ .p1) := by
      simp [beatsHL, coreHL, hpu]
    refine ReachCfg.stepWith (.drv .du) (.bit ⟨0, hm⟩ .L) (.bit ⟨0, hm⟩ .p1) rfl
      hL (by dsimp only [cfgCore]; rw [h1]; rfl) hbeat (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases bn <;> dsimp only [bitCore, bitM0] <;> simp [hpu]
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.drv .R1U b true) j = quietSt (b j) := by simp [cfgBit, hv]
        have h4 : cfgBit (.drvFin b .p1) j = quietSt (b j) := by simp [cfgBit, hv]
        dsimp only [cfgCore]; rw [h3, h4]; simp [hjz]
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases s <;> cases fl <;> rfl
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.drv .R1U b true) j = quietSt (b j) := by simp [cfgBit, hv]
        have h4 : cfgBit (.drvFin b .p1) j = quietSt (b j) := by simp [cfgBit, hv]
        dsimp only [cfgCore]; rw [h3, h4]; rfl
    · rfl
    · rfl
  have s3 : ReachCfg hm hk (.drvFin b .p1) (.drvFin b .saR1) :=
    ReachCfg.local .finP1 .finSaR1 (.inl .p1) (.inl .r1) (.inr (.r1, false))
      (cfgBit_drvFin_zero hm b .p1) (cfgBit_drvFin_zero hm b .saR1) rfl rfl (hothFin _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s4 : ReachCfg hm hk (.drvFin b .saR1) (.drvDone b false) := by
    have h1 : cfgBit (.drvFin b .saR1) ⟨0, hm⟩ = .finSaR1 := cfgBit_drvFin_zero hm b .saR1
    have h2 : cfgBit (.drvDone b false) ⟨0, hm⟩ = .m0 := by simp [cfgBit, quietSt, hbz]
    have hdst : splitDst m ⟨0, hm⟩ .r1 = .drv .dv := by simp [splitDst, prevV]
    have hbeat : beatsHL m hm (.splt ⟨0, hm⟩ .r1 true) (.splt ⟨0, hm⟩ .r1 false) (.drv .dv) := by
      simp [beatsHL, coreHL, hdst]
    refine ReachCfg.stepWith (.splt ⟨0, hm⟩ .r1 false) (.splt ⟨0, hm⟩ .r1 true) (.drv .dv)
      (by dsimp only [cfgCore]; rw [h1]; rfl)
      (by simp [coreHL]) (by dsimp only [cfgCore]; rw [h1]; dsimp only [bitSpltMode, spltAt]; exact hdst)
      hbeat (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]; cases bn <;> rfl
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.drvFin b .saR1) j = quietSt (b j) := by simp [cfgBit, hv]
        dsimp only [cfgCore]; rw [h3, cfgBit_drvDone]; rfl
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.drvFin b .saR1) j = quietSt (b j) := by simp [cfgBit, hv]
        dsimp only [cfgCore]; rw [h3, cfgBit_drvDone]; simp [hjz]
    · rfl
    · rfl
  have s5 : ReachCfg hm hk (.drvDone b false) (.drvDone b true) := by
    refine ReachCfg.stepWith (.drv .dv) (.drv .dw) (.drv .dc) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have s6 : ReachCfg hm hk (.drvDone b true) (.up0 ⟨0, hm⟩ b .enter0) := by
    have h1 : cfgBit (.drvDone b true) ⟨0, hm⟩ = .m0 := by simp [cfgBit, quietSt, hbz]
    have h2 : cfgBit (.up0 ⟨0, hm⟩ b .enter0) ⟨0, hm⟩ = .enter0 := by simp [cfgBit]
    refine ReachCfg.stepWith (.drv .dc) (.drv .du) (.bit ⟨0, hm⟩ .L) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · cases d <;> rfl
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases bn <;> dsimp only [bitCore, bitM0] <;> simp
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.up0 ⟨0, hm⟩ b .enter0) j = quietSt (b j) := by
          dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
        dsimp only [cfgCore]; rw [h3, cfgBit_drvDone]; simp [hjz]
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
        cases s <;> cases fl <;> rfl
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h3 : cfgBit (.up0 ⟨0, hm⟩ b .enter0) j = quietSt (b j) := by
          dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
        dsimp only [cfgCore]; rw [h3, cfgBit_drvDone]; rfl
    · rfl
    · rfl
  exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6

private theorem nextL_eq {m : ℕ} (q : Fin m) (hq : q.val + 1 < m) :
    nextL m q = .bit ⟨q.val + 1, hq⟩ .L := by
  unfold nextL; rw [dif_pos hq]

private theorem prevU_succ {m : ℕ} (q : Fin m) (hq : q.val + 1 < m) :
    prevU m ⟨q.val + 1, hq⟩ = .bit q .u := by
  unfold prevU; rw [dif_neg (by dsimp; omega)]; exact congrArg (fun j => Core.bit j .u) (Fin.ext (by simp))

private theorem prevV_succ {m : ℕ} (q : Fin m) (hq : q.val + 1 < m) :
    prevV m ⟨q.val + 1, hq⟩ = .bit q .v := by
  unfold prevV; rw [dif_neg (by dsimp; omega)]; exact congrArg (fun j => Core.bit j .v) (Fin.ext (by simp))

private theorem nextR_eq {m : ℕ} (q : Fin m) (hq : q.val + 1 < m) (r0 : Bool) :
    nextR m q r0 = .splt ⟨q.val + 1, hq⟩ (if r0 then .r0 else .r1) true := by
  unfold nextR; rw [dif_pos hq]

theorem reach_up0_exit_unw {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up0 ⟨q.val + 1, hq⟩ b .flipSbR0)
      (.unw q hq .R0 (Function.update b ⟨q.val + 1, hq⟩ true) .w) := by
  let p : Fin m := ⟨q.val + 1, hq⟩
  have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
  have hq1 : cfgBit (.up0 p b .flipSbR0) q = .call := by
    dsimp only [cfgBit, p]; rw [if_pos (by omega)]
  have hp1 : cfgBit (.up0 p b .flipSbR0) p = .flipSbR0 := by
    dsimp only [cfgBit, p]; rw [if_neg (by omega), if_pos rfl]
  have hq2 : cfgBit (.unw q hq .R0 (Function.update b p true) .w) q = .unwW true := by
    dsimp only [cfgBit, unwBitSt]; rw [if_neg (by omega), if_pos rfl]; rfl
  have hp2 : cfgBit (.unw q hq .R0 (Function.update b p true) .w) p = .waitR0 := by
    dsimp only [cfgBit, p, waitBitSt]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hdst : splitDst m p .r0 = .bit q .v := by dsimp only [splitDst, p]; exact prevV_succ q hq
  have hnr : nextR m q true = .splt p .r0 true := nextR_eq q hq true
  have hL : .bit q .v ∈ (coreHL m hm (.splt p .r0 true)).2 := by simp [coreHL, hdst]
  have hbeat : beatsHL m hm (.bit q .v) (.splt p .r0 true) (.bit q .w) := by
    simp only [beatsHL, coreHL, hq, ↓reduceDIte, p]
    exact ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩
  refine ReachCfg.stepWith (.splt p .r0 true) (.bit q .v) (.bit q .w)
    (by dsimp only [cfgCore]; rw [hp1]; rfl) hL
    (by dsimp only [cfgCore]; rw [hq1]; rfl) hbeat (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
  · rfl
  · by_cases hjq : j = q
    · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
      cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [hnr]
    · by_cases hjp : j = p
      · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
        cases bn <;> dsimp only [bitCore, bitM1, bitM0] <;> simp [hne.symm]
      · have hsame : cfgBit (.unw q hq .R0 (Function.update b p true) .w) j =
            cfgBit (.up0 p b .flipSbR0) j := by
          have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          have hvp : j.val ≠ p.val := fun h => hjp (Fin.ext h)
          dsimp only [cfgBit, p] at hvp ⊢
          by_cases hlt : j.val < q.val
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg (by omega), if_neg hvp,
              Function.update_of_ne hjp]
        dsimp only [cfgCore]; rw [hsame]; simp [hjq, p]
  · by_cases hjq : j = q
    · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
      cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [hne]
    · by_cases hjp : j = p
      · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
        cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [hdst]
      · have hsame : cfgBit (.unw q hq .R0 (Function.update b p true) .w) j =
            cfgBit (.up0 p b .flipSbR0) j := by
          have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          have hvp : j.val ≠ p.val := fun h => hjp (Fin.ext h)
          dsimp only [cfgBit, p] at hvp ⊢
          by_cases hlt : j.val < q.val
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg (by omega), if_neg hvp,
              Function.update_of_ne hjp]
        dsimp only [cfgCore]; rw [hsame]; simp [hjp, p]
  · rfl
  · rfl

theorem reach_unwDone_local {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.unwDone q hq b .v) (.unwDone q hq b .sbR1) := by
  have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ q →
      cfgBit (.unwDone q hq b st₂) j = cfgBit (.unwDone q hq b st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ q.val := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  have s1 : ReachCfg hm hk (.unwDone q hq b .v) (.unwDone q hq b .r1) :=
    ReachCfg.local .unwV .unwR1 (.inl .v) (.inl .w) (.inl .r1)
      (by simp [cfgBit, doneBitSt]) (by simp [cfgBit, doneBitSt]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL, hq]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s2 : ReachCfg hm hk (.unwDone q hq b .r1) (.unwDone q hq b .sbR1) :=
    ReachCfg.local .unwR1 .unwSbR1 (.inl .r1) (.inr (.r1, false)) (.inr (.r1, true))
      (by simp [cfgBit, doneBitSt]) (by simp [cfgBit, doneBitSt]) rfl rfl (hoth _ _)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitSrc])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  exact s1.trans s2

theorem reach_unw_R0 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) (hbp : b ⟨q.val + 1, hq⟩ = true) :
    ReachCfg hm hk (.unw q hq .R0 b .w) (.unwDone q hq b .sbR1) := by
  let p : Fin m := ⟨q.val + 1, hq⟩
  have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
  have hothFin : ∀ st₁ st₂, st₂.isR0 = st₁.isR0 → ∀ (j : Fin m), j ≠ p →
      cfgBit (.unwFin q hq b st₂) j = cfgBit (.unwFin q hq b st₁) j := fun st₁ st₂ hiso j hj => by
    have hv : j.val ≠ q.val + 1 := fun h => hj (Fin.ext h)
    dsimp only [cfgBit]; by_cases h1 : j.val < q.val
    · rw [if_pos h1, if_pos h1]
    · by_cases h2 : j.val = q.val
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, hiso]
      · rw [if_neg h1, if_neg h2, if_neg hv, if_neg h1, if_neg h2, if_neg hv]
  have s0 := reach_unw_local hm hk q hq .R0 b
  have s1 : ReachCfg hm hk (.unw q hq .R0 b .u) (.unwFin q hq b .saLR0) := by
    have hq1 : cfgBit (.unw q hq .R0 b .u) q = .unwU true := by simp [cfgBit, unwBitSt]
    have hp1 : cfgBit (.unw q hq .R0 b .u) p = .waitR0 := by
      dsimp only [cfgBit, p, waitBitSt]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hq2 : cfgBit (.unwFin q hq b .saLR0) q = .unwHold true := by simp [cfgBit, FinSt.isR0]
    have hp2 : cfgBit (.unwFin q hq b .saLR0) p = .finSaLR0 := by
      dsimp only [cfgBit, p, finBitSt]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hnl : nextL m q = .bit p .L := nextL_eq q hq
    have hpu : prevU m p = .bit q .u := prevU_succ q hq
    have hL : .bit p .L ∈ (coreHL m hm (.bit q .u)).2 := by simp [coreHL, hnl]
    have hbeat : beatsHL m hm (.bit p .L) (.bit q .u) (.splt p .L false) := by
      simp [beatsHL, coreHL, hpu]
    refine ReachCfg.stepWith (.bit q .u) (.bit p .L) (.splt p .L false)
      (by dsimp only [cfgCore]; rw [hq1]; rfl) hL
      (by dsimp only [cfgCore]; rw [hp1]; rfl) hbeat (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · rfl
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases bn <;> dsimp only [bitCore, bitCall, bitM0, bitM1] <;> simp [hnl, hne]
      · by_cases hjp : j = p
        · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
          cases bn <;> dsimp only [bitCore, bitM1, bitM0] <;> simp [hpu, hne.symm]
        · have hsame : cfgBit (.unwFin q hq b .saLR0) j = cfgBit (.unw q hq .R0 b .u) j := by
            have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
            have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
          dsimp only [cfgCore]; rw [hsame]; simp [hjq, hjp]
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [hne]
      · by_cases hjp : j = p
        · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
          cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt, splitSrc, splitDst] <;> simp
        · have hsame : cfgBit (.unwFin q hq b .saLR0) j = cfgBit (.unw q hq .R0 b .u) j := by
            have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
            have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
          dsimp only [cfgCore]; rw [hsame]; simp [hjp]
    · rfl
    · rfl
  have hfinp : ∀ st, cfgBit (.unwFin q hq b st) p = finBitSt st := fun st => by
    dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have s2 : ReachCfg hm hk (.unwFin q hq b .saLR0) (.unwFin q hq b .p0R0) :=
    ReachCfg.local .finSaLR0 .finP0R0 (.inr (.L, false)) (.inr (.L, true)) (.inl .p0)
      (hfinp .saLR0) (hfinp .p0R0) rfl rfl (hothFin _ _ rfl)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitDst])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s3 : ReachCfg hm hk (.unwFin q hq b .p0R0) (.unwFin q hq b .sbP0R0) :=
    ReachCfg.local .finP0R0 .finSbP0R0 (.inl .p0) (.inr (.p0, false)) (.inr (.p0, true))
      (hfinp .p0R0) (hfinp .sbP0R0) rfl rfl (hothFin _ _ rfl)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL, splitSrc])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s4 : ReachCfg hm hk (.unwFin q hq b .sbP0R0) (.unwFin q hq b .saR0) :=
    ReachCfg.local .finSbP0R0 .finSaR0 (.inr (.p0, true)) (.inl .r0) (.inr (.r0, false))
      (hfinp .sbP0R0) (hfinp .saR0) rfl rfl (hothFin _ _ rfl)
      rfl (by simp [localToCore, coreHL, splitDst]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s5 : ReachCfg hm hk (.unwFin q hq b .saR0) (.unwDone q hq b .v) := by
    have hq1 : cfgBit (.unwFin q hq b .saR0) q = .unwHold true := by simp [cfgBit, FinSt.isR0]
    have hp1 : cfgBit (.unwFin q hq b .saR0) p = .finSaR0 := hfinp .saR0
    have hq2 : cfgBit (.unwDone q hq b .v) q = .unwV := by simp [cfgBit, doneBitSt]
    have hp2 : cfgBit (.unwDone q hq b .v) p = .m1 := by
      dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega)]; simp [quietSt, hbp]
    have hdst : splitDst m p .r0 = .bit q .v := by dsimp only [splitDst, p]; exact prevV_succ q hq
    have hbeat : beatsHL m hm (.splt p .r0 true) (.splt p .r0 false) (.bit q .v) := by
      simp [beatsHL, coreHL, hdst]
    refine ReachCfg.stepWith (.splt p .r0 false) (.splt p .r0 true) (.bit q .v)
      (by dsimp only [cfgCore]; rw [hp1]; rfl) (by simp [coreHL])
      (by dsimp only [cfgCore]; rw [hp1]; dsimp only [bitSpltMode, spltAt]; exact hdst)
      hbeat (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · rfl
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases bn <;> dsimp only [bitCore, bitM0] <;> simp
      · by_cases hjp : j = p
        · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
          cases bn <;> dsimp only [bitCore, bitM1] <;> simp [hne.symm]
        · have hsame : cfgBit (.unwDone q hq b .v) j = cfgBit (.unwFin q hq b .saR0) j := by
            have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
            have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hlt, if_neg hvq, if_neg hvp]
          dsimp only [cfgCore]; rw [hsame]; simp [hjq]
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [hne]
      · by_cases hjp : j = p
        · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
          cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp
        · have hsame : cfgBit (.unwDone q hq b .v) j = cfgBit (.unwFin q hq b .saR0) j := by
            have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
            have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hlt, if_neg hvq, if_neg hvp]
          dsimp only [cfgCore]; rw [hsame]; simp [hjp]
    · rfl
    · rfl
  exact (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans (reach_unwDone_local hm hk q hq b)

theorem reach_unw_R1U {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) (hbp : b ⟨q.val + 1, hq⟩ = false) :
    ReachCfg hm hk (.unw q hq .R1U b .w) (.unwDone q hq b .sbR1) := by
  let p : Fin m := ⟨q.val + 1, hq⟩
  have hne : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
  have hothFin : ∀ st₁ st₂, st₂.isR0 = st₁.isR0 → ∀ (j : Fin m), j ≠ p →
      cfgBit (.unwFin q hq b st₂) j = cfgBit (.unwFin q hq b st₁) j := fun st₁ st₂ hiso j hj => by
    have hv : j.val ≠ q.val + 1 := fun h => hj (Fin.ext h)
    dsimp only [cfgBit]; by_cases h1 : j.val < q.val
    · rw [if_pos h1, if_pos h1]
    · by_cases h2 : j.val = q.val
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, hiso]
      · rw [if_neg h1, if_neg h2, if_neg hv, if_neg h1, if_neg h2, if_neg hv]
  have s0 := reach_unw_local hm hk q hq .R1U b
  have s1 : ReachCfg hm hk (.unw q hq .R1U b .u) (.unwFin q hq b .p1) := by
    have hq1 : cfgBit (.unw q hq .R1U b .u) q = .unwU false := by simp [cfgBit, unwBitSt]
    have hp1 : cfgBit (.unw q hq .R1U b .u) p = .waitR1U := by
      dsimp only [cfgBit, p, waitBitSt]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hq2 : cfgBit (.unwFin q hq b .p1) q = .unwHold false := by simp [cfgBit, FinSt.isR0]
    have hp2 : cfgBit (.unwFin q hq b .p1) p = .finP1 := by
      dsimp only [cfgBit, p, finBitSt]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hnl : nextL m q = .bit p .L := nextL_eq q hq
    have hpu : prevU m p = .bit q .u := prevU_succ q hq
    have hL : .bit p .L ∈ (coreHL m hm (.bit q .u)).2 := by simp [coreHL, hnl]
    have hbeat : beatsHL m hm (.bit p .L) (.bit q .u) (.bit p .p1) := by
      simp [beatsHL, coreHL, hpu]
    refine ReachCfg.stepWith (.bit q .u) (.bit p .L) (.bit p .p1)
      (by dsimp only [cfgCore]; rw [hq1]; rfl) hL
      (by dsimp only [cfgCore]; rw [hp1]; rfl) hbeat (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · rfl
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases bn <;> dsimp only [bitCore, bitCall, bitM0, bitM1] <;> simp [hnl, hne]
      · by_cases hjp : j = p
        · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
          cases bn <;> dsimp only [bitCore, bitM0] <;> simp [hpu, hne.symm]
        · have hsame : cfgBit (.unwFin q hq b .p1) j = cfgBit (.unw q hq .R1U b .u) j := by
            have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
            have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
          dsimp only [cfgCore]; rw [hsame]; simp [hjq, hjp]
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases s <;> cases fl <;> rfl
      · by_cases hjp : j = p
        · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
          cases s <;> cases fl <;> rfl
        · have hsame : cfgBit (.unwFin q hq b .p1) j = cfgBit (.unw q hq .R1U b .u) j := by
            have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
            have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
          dsimp only [cfgCore]; rw [hsame]; rfl
    · rfl
    · rfl
  have hfinp : ∀ st, cfgBit (.unwFin q hq b st) p = finBitSt st := fun st => by
    dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have s2 : ReachCfg hm hk (.unwFin q hq b .p1) (.unwFin q hq b .saR1) :=
    ReachCfg.local .finP1 .finSaR1 (.inl .p1) (.inl .r1) (.inr (.r1, false))
      (hfinp .p1) (hfinp .saR1) rfl rfl (hothFin _ _ rfl)
      rfl (by simp [localToCore, coreHL]) rfl (by simp [localToCore, beatsHL, coreHL])
      (local_check (fun bn => by cases bn <;> rfl) (fun s fl => by cases s <;> cases fl <;> rfl))
  have s3 : ReachCfg hm hk (.unwFin q hq b .saR1) (.unwDone q hq b .v) := by
    have hq1 : cfgBit (.unwFin q hq b .saR1) q = .unwHold false := by simp [cfgBit, FinSt.isR0]
    have hp1 : cfgBit (.unwFin q hq b .saR1) p = .finSaR1 := hfinp .saR1
    have hq2 : cfgBit (.unwDone q hq b .v) q = .unwV := by simp [cfgBit, doneBitSt]
    have hp2 : cfgBit (.unwDone q hq b .v) p = .m0 := by
      dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega)]; simp [quietSt, hbp]
    have hdst : splitDst m p .r1 = .bit q .v := by dsimp only [splitDst, p]; exact prevV_succ q hq
    have hbeat : beatsHL m hm (.splt p .r1 true) (.splt p .r1 false) (.bit q .v) := by
      simp [beatsHL, coreHL, hdst]
    refine ReachCfg.stepWith (.splt p .r1 false) (.splt p .r1 true) (.bit q .v)
      (by dsimp only [cfgCore]; rw [hp1]; rfl) (by simp [coreHL])
      (by dsimp only [cfgCore]; rw [hp1]; dsimp only [bitSpltMode, spltAt]; exact hdst)
      hbeat (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
    · rfl
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases bn <;> dsimp only [bitCore, bitM0] <;> simp
      · by_cases hjp : j = p
        · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
          cases bn <;> dsimp only [bitCore, bitM0] <;> simp [hne.symm]
        · have hsame : cfgBit (.unwDone q hq b .v) j = cfgBit (.unwFin q hq b .saR1) j := by
            have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
            have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hlt, if_neg hvq, if_neg hvp]
          dsimp only [cfgCore]; rw [hsame]; simp [hjq]
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [hne]
      · by_cases hjp : j = p
        · subst hjp; dsimp only [cfgCore]; rw [hp1, hp2]
          cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp
        · have hsame : cfgBit (.unwDone q hq b .v) j = cfgBit (.unwFin q hq b .saR1) j := by
            have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
            have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hlt, if_neg hvq, if_neg hvp]
          dsimp only [cfgCore]; rw [hsame]; simp [hjp]
    · rfl
    · rfl
  exact (((s0.trans s1).trans s2).trans s3).trans (reach_unwDone_local hm hk q hq b)

theorem reach_unwDone_exit_drv {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (hq : (0 : ℕ) + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.unwDone ⟨0, hm⟩ hq b .sbR1)
      (.drv .R1U (Function.update b ⟨0, hm⟩ false) false) := by
  have h1 : cfgBit (.unwDone ⟨0, hm⟩ hq b .sbR1) ⟨0, hm⟩ = .unwSbR1 := by simp [cfgBit, doneBitSt]
  have h2 : cfgBit (.drv .R1U (Function.update b ⟨0, hm⟩ false) false) ⟨0, hm⟩ = .waitR1U := by
    simp [cfgBit, waitBitSt]
  have hdst : splitDst m ⟨0, hm⟩ .r1 = .drv .dv := by simp [splitDst, prevV]
  have hL : .drv .dv ∈ (coreHL m hm (.splt ⟨0, hm⟩ .r1 true)).2 := by simp [coreHL, hdst]
  refine ReachCfg.stepWith (.splt ⟨0, hm⟩ .r1 true) (.drv .dv) (.drv .dw)
    (by dsimp only [cfgCore]; rw [h1]; rfl) hL rfl
    (by simp only [beatsHL, coreHL]; exact ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
  · cases d <;> rfl
  · by_cases hjz : j = ⟨0, hm⟩
    · subst hjz; dsimp only [cfgCore]; rw [h1, h2]; cases bn <;> rfl
    · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
      have ha : cfgBit (.unwDone ⟨0, hm⟩ hq b .sbR1) j = quietSt (b j) := by
        dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
      have hb : cfgBit (.drv .R1U (Function.update b ⟨0, hm⟩ false) false) j = quietSt (b j) := by
        dsimp only [cfgBit]; rw [if_neg hv, Function.update_of_ne hjz]
      dsimp only [cfgCore]; rw [ha, hb]; rfl
  · by_cases hjz : j = ⟨0, hm⟩
    · subst hjz; dsimp only [cfgCore]; rw [h1, h2]
      cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [hdst]
    · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
      have ha : cfgBit (.unwDone ⟨0, hm⟩ hq b .sbR1) j = quietSt (b j) := by
        dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
      have hb : cfgBit (.drv .R1U (Function.update b ⟨0, hm⟩ false) false) j = quietSt (b j) := by
        dsimp only [cfgBit]; rw [if_neg hv, Function.update_of_ne hjz]
      dsimp only [cfgCore]; rw [ha, hb]; simp [hjz]
  · rfl
  · rfl

theorem reach_unwDone_exit_unw {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q' : Fin m) (hq' : q'.val + 1 < m) (hq : (q'.val + 1) + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.unwDone ⟨q'.val + 1, hq'⟩ hq b .sbR1)
      (.unw q' hq' .R1U (Function.update b ⟨q'.val + 1, hq'⟩ false) .w) := by
  let q : Fin m := ⟨q'.val + 1, hq'⟩
  have hne : q' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
  have hq'1 : cfgBit (.unwDone q hq b .sbR1) q' = .call := by
    dsimp only [cfgBit, q]; rw [if_pos (by omega)]
  have hq1 : cfgBit (.unwDone q hq b .sbR1) q = .unwSbR1 := by
    dsimp only [cfgBit, q, doneBitSt]; rw [if_neg (by omega), if_pos rfl]
  have hq'2 : cfgBit (.unw q' hq' .R1U (Function.update b q false) .w) q' = .unwW false := by
    dsimp only [cfgBit, unwBitSt]; rw [if_neg (by omega), if_pos rfl]; rfl
  have hq2 : cfgBit (.unw q' hq' .R1U (Function.update b q false) .w) q = .waitR1U := by
    dsimp only [cfgBit, q, waitBitSt]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hdst : splitDst m q .r1 = .bit q' .v := by dsimp only [splitDst, q]; exact prevV_succ q' hq'
  have hnr : nextR m q' false = .splt q .r1 true := nextR_eq q' hq' false
  have hL : .bit q' .v ∈ (coreHL m hm (.splt q .r1 true)).2 := by simp [coreHL, hdst]
  have hbeat : beatsHL m hm (.bit q' .v) (.splt q .r1 true) (.bit q' .w) := by
    simp only [beatsHL, coreHL, hq', ↓reduceDIte, q]
    exact ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩
  refine ReachCfg.stepWith (.splt q .r1 true) (.bit q' .v) (.bit q' .w)
    (by dsimp only [cfgCore]; rw [hq1]; rfl) hL
    (by dsimp only [cfgCore]; rw [hq'1]; rfl) hbeat (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | ⟨j, s, fl⟩ | ⟨j, tr, tn⟩ | tp
  · rfl
  · by_cases hjq' : j = q'
    · subst hjq'; dsimp only [cfgCore]; rw [hq'1, hq'2]
      cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [hnr]
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases bn <;> dsimp only [bitCore, bitM0] <;> simp [hne.symm]
      · have hsame : cfgBit (.unw q' hq' .R1U (Function.update b q false) .w) j =
            cfgBit (.unwDone q hq b .sbR1) j := by
          have hv1 : j.val ≠ q'.val := fun h => hjq' (Fin.ext h)
          have hv2 : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          dsimp only [cfgBit, q] at hv2 ⊢
          by_cases hlt : j.val < q'.val
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg hv1, if_neg hv2, if_neg (by omega), if_neg hv2,
              Function.update_of_ne hjq]
        dsimp only [cfgCore]; rw [hsame]; simp [hjq', q]
  · by_cases hjq' : j = q'
    · subst hjq'; dsimp only [cfgCore]; rw [hq'1, hq'2]
      cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [hne]
    · by_cases hjq : j = q
      · subst hjq; dsimp only [cfgCore]; rw [hq1, hq2]
        cases s <;> cases fl <;> dsimp only [bitSpltMode, spltAt] <;> simp [hdst]
      · have hsame : cfgBit (.unw q' hq' .R1U (Function.update b q false) .w) j =
            cfgBit (.unwDone q hq b .sbR1) j := by
          have hv1 : j.val ≠ q'.val := fun h => hjq' (Fin.ext h)
          have hv2 : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          dsimp only [cfgBit, q] at hv2 ⊢
          by_cases hlt : j.val < q'.val
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg hv1, if_neg hv2, if_neg (by omega), if_neg hv2,
              Function.update_of_ne hjq]
        dsimp only [cfgCore]; rw [hsame]; simp [hjq, q]
  · rfl
  · rfl

private def clearLe {m : ℕ} (r : ℕ) (b : Fin m → Bool) : Fin m → Bool :=
  fun i => if i.val ≤ r then false else b i

theorem reach_unwind {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ) (hq : n + 1 < m) (b : Fin m → Bool),
      ReachCfg hm hk (.unwDone ⟨n, by omega⟩ hq b .sbR1)
        (.up0 ⟨0, hm⟩ (clearLe n b) .enter0)
  | 0, hq, b => by
      have heq : Function.update b ⟨0, hm⟩ false = clearLe 0 b := by
        funext i; dsimp only [clearLe]
        by_cases hi : i = ⟨0, hm⟩
        · subst hi; simp
        · have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi, if_neg (by omega)]
      have h1 := reach_unwDone_exit_drv hm hk hq b
      rw [heq] at h1
      exact h1.trans (reach_drv_R1U hm hk (clearLe 0 b) (by simp [clearLe]))
  | n + 1, hq, b => by
      let q' : Fin m := ⟨n, by omega⟩
      have hq' : q'.val + 1 < m := by dsimp [q']; omega
      let b1 := Function.update b ⟨n + 1, hq'⟩ false
      have h1 : ReachCfg hm hk (.unwDone ⟨n + 1, by omega⟩ hq b .sbR1)
          (.unw q' hq' .R1U b1 .w) :=
        reach_unwDone_exit_unw hm hk q' hq' hq b
      have h2 : ReachCfg hm hk (.unw q' hq' .R1U b1 .w) (.unwDone q' hq' b1 .sbR1) :=
        reach_unw_R1U hm hk q' hq' b1 (by simp [b1, q'])
      have h3 : ReachCfg hm hk (.unwDone q' hq' b1 .sbR1)
          (.up0 ⟨0, hm⟩ (clearLe n b1) .enter0) :=
        reach_unwind hm hk n hq' b1
      have heq : clearLe n b1 = clearLe (n + 1) b := by
        funext i; dsimp only [clearLe, b1]
        by_cases hle : i.val ≤ n
        · rw [if_pos hle, if_pos (by omega)]
        · by_cases he : i.val = n + 1
          · have hi : i = ⟨n + 1, hq'⟩ := Fin.ext he
            rw [if_neg hle, if_pos (by omega), hi, Function.update_self]
          · have hi : i ≠ ⟨n + 1, hq'⟩ := fun h => he (congrArg Fin.val h)
            rw [if_neg hle, if_neg (by omega), Function.update_of_ne hi]
      rw [heq] at h3
      exact (h1.trans h2).trans h3

private def bitsValN {m : ℕ} (b : Fin m → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitsValN b n + if h : n < m then (if b ⟨n, h⟩ then 2 ^ n else 0) else 0

private def bitsVal {m : ℕ} (b : Fin m → Bool) : ℕ := bitsValN b m

private theorem bitsValN_lt {m : ℕ} (b : Fin m → Bool) : ∀ n, bitsValN b n < 2 ^ n
  | 0 => by simp [bitsValN]
  | n + 1 => by
      have ih := bitsValN_lt b n
      dsimp only [bitsValN]
      have hterm : (if h : n < m then (if b ⟨n, h⟩ then 2 ^ n else 0) else 0) ≤ 2 ^ n := by
        split_ifs <;> omega
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      omega

private theorem bitsVal_lt {m : ℕ} (b : Fin m → Bool) : bitsVal b < 2 ^ m := bitsValN_lt b m

private theorem bitsValN_all_true {m : ℕ} (b : Fin m → Bool) :
    ∀ n, (∀ i : Fin m, i.val < n → b i = true) → n ≤ m → bitsValN b n + 1 = 2 ^ n
  | 0, _, _ => by simp [bitsValN]
  | n + 1, hlt, hle => by
      have ih := bitsValN_all_true b n (fun i hi => hlt i (by omega)) (by omega)
      dsimp only [bitsValN]
      have hnm : n < m := by omega
      rw [dif_pos hnm, hlt ⟨n, hnm⟩ (by simp)]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      simp; omega

private theorem bitsValN_all_false {m : ℕ} (b : Fin m → Bool) :
    ∀ n, (∀ i : Fin m, i.val < n → b i = false) → bitsValN b n = 0
  | 0, _ => rfl
  | n + 1, hlt => by
      have ih := bitsValN_all_false b n (fun i hi => hlt i (by omega))
      dsimp only [bitsValN]; rw [ih]
      split_ifs with hnm hb
      · exfalso; have := hlt ⟨n, hnm⟩ (by simp); simp [hb] at this
      · rfl
      · rfl

private theorem bitsValN_inc {m : ℕ} (p : Fin m) (b : Fin m → Bool)
    (hlt : ∀ i : Fin m, i.val < p.val → b i = true) (hp : b p = false) :
    ∀ n, p.val < n → n ≤ m →
      bitsValN (fun i : Fin m => if i.val < p.val then false else if i.val = p.val then true else b i) n =
        bitsValN b n + 1
  | 0, hgt, _ => by omega
  | n + 1, hgt, hle => by
      let b' : Fin m → Bool := fun i =>
        if i.val < p.val then false else if i.val = p.val then true else b i
      dsimp only [bitsValN]
      have hnm : n < m := by omega
      rw [dif_pos hnm, dif_pos hnm]
      by_cases hnp : n = p.val
      · have h1 : bitsValN b' n = 0 :=
          bitsValN_all_false b' n (fun i hi => by dsimp [b']; rw [if_pos (by omega)])
        have h2 : bitsValN b n + 1 = 2 ^ n := bitsValN_all_true b n (fun i hi => hlt i (by omega)) (by omega)
        have hfi : (⟨n, hnm⟩ : Fin m) = p := Fin.ext hnp
        have hbp0 : b ⟨n, hnm⟩ = false := by rw [hfi]; exact hp
        have hlt_n : ¬ n < p.val := by omega
        change bitsValN b' n + (if b' ⟨n, hnm⟩ = true then 2 ^ n else 0) = _
        have hbp' : b' ⟨n, hnm⟩ = true := by dsimp [b']; rw [if_neg hlt_n, if_pos hnp]
        rw [h1, hbp', hbp0]; simp; omega
      · have ih := bitsValN_inc p b hlt hp n (by omega) (by omega)
        change bitsValN b' n + (if b' ⟨n, hnm⟩ = true then 2 ^ n else 0) = _
        have hbeq : b' ⟨n, hnm⟩ = b ⟨n, hnm⟩ := by
          dsimp [b']; rw [if_neg (by omega), if_neg hnp]
        rw [hbeq, ih]; omega

private theorem bitsVal_inc {m : ℕ} (p : Fin m) (b : Fin m → Bool)
    (hlt : ∀ i : Fin m, i.val < p.val → b i = true) (hp : b p = false) :
    bitsVal (fun i : Fin m => if i.val < p.val then false else if i.val = p.val then true else b i) =
      bitsVal b + 1 :=
  bitsValN_inc p b hlt hp m p.isLt le_rfl

theorem reach_sweep_aux {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    ∀ (fuel : ℕ) (p : Fin m) (b : Fin m → Bool),
      (2 ^ m - bitsVal b) * (m + 1) + (m - p.val) ≤ fuel →
      (∀ i : Fin m, i.val < p.val → b i = true) →
      ReachCfg hm hk (enterCfg p b) .topFin
  | 0, p, b, hfuel, _ => by
      have hlt := bitsVal_lt b
      have hpos : 1 ≤ 2 ^ m - bitsVal b := by omega
      have hmul : m + 1 ≤ (2 ^ m - bitsVal b) * (m + 1) := by
        simpa using Nat.mul_le_mul_right (m + 1) hpos
      omega
  | fuel + 1, p, b, hfuel, hlt => by
      cases hbp : b p
      · have h0 : enterCfg p b = .up0 p b .enter0 := by simp [enterCfg, hbp]
        rw [h0]
        let b' : Fin m → Bool := fun i =>
          if i.val < p.val then false else if i.val = p.val then true else b i
        have hval : bitsVal b' = bitsVal b + 1 := bitsVal_inc p b hlt hbp
        have hlt_b := bitsVal_lt b
        have hfuel' : (2 ^ m - bitsVal b') * (m + 1) + (m - 0) ≤ fuel := by
          rw [hval]
          have hsub : 2 ^ m - bitsVal b = (2 ^ m - (bitsVal b + 1)) + 1 := by omega
          have hmul : (2 ^ m - bitsVal b) * (m + 1) = (2 ^ m - (bitsVal b + 1)) * (m + 1) + (m + 1) := by
            rw [hsub, Nat.add_mul, Nat.one_mul]
          omega
        have hstep : ReachCfg hm hk (.up0 p b .enter0) (enterCfg ⟨0, hm⟩ b') := by
          have s_loc := reach_up0_local hm hk p b
          by_cases hp0 : p.val = 0
          · have hpz : p = ⟨0, hm⟩ := Fin.ext hp0
            subst hpz
            have heq : Function.update b ⟨0, hm⟩ true = b' := by
              funext i; dsimp only [b']
              by_cases hi : i = ⟨0, hm⟩
              · subst hi; simp
              · have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
                rw [Function.update_of_ne hi, if_neg (by omega), if_neg hv]
            have h1 := reach_up0_exit_drv hm hk b
            rw [heq] at h1
            have h2 := reach_drv_R0 hm hk b' (by simp [b'])
            have hent : enterCfg ⟨0, hm⟩ b' = .up1 ⟨0, hm⟩ b' .enter1 := by simp [enterCfg, b']
            rw [hent]; exact (s_loc.trans h1).trans h2
          · let q : Fin m := ⟨p.val - 1, by omega⟩
            have hq : q.val + 1 < m := by dsimp [q]; omega
            have hpq : p = ⟨q.val + 1, hq⟩ := Fin.ext (by dsimp [q]; omega)
            rw [hpq] at s_loc ⊢
            let b1 := Function.update b ⟨q.val + 1, hq⟩ true
            have h1 := reach_up0_exit_unw hm hk q hq b
            have h2 := reach_unw_R0 hm hk q hq b1 (by simp [b1])
            have h3 := reach_unwind hm hk q.val hq b1
            have heq : clearLe q.val b1 = b' := by
              funext i; dsimp only [clearLe, b1, b', q]
              have hqv : (⟨p.val - 1, by omega⟩ : Fin m).val = p.val - 1 := rfl
              have hpv : (⟨p.val - 1 + 1, hq⟩ : Fin m).val = p.val := by dsimp; omega
              by_cases h1 : i.val < p.val
              · rw [if_pos (by omega), if_pos h1]
              · by_cases h2 : i.val = p.val
                · have hi : i = ⟨p.val - 1 + 1, hq⟩ := Fin.ext (by omega)
                  rw [if_neg (by omega), if_neg h1, if_pos h2, hi, Function.update_self]
                · have hi : i ≠ ⟨p.val - 1 + 1, hq⟩ := fun h => h2 (by have := congrArg Fin.val h; omega)
                  rw [if_neg (by omega), if_neg h1, if_neg h2, Function.update_of_ne hi]
            rw [heq] at h3
            have hb'0 : b' ⟨0, hm⟩ = false := by dsimp [b']; rw [if_pos (by omega)]
            have hent : enterCfg ⟨0, hm⟩ b' = .up0 ⟨0, hm⟩ b' .enter0 := by simp [enterCfg, hb'0]
            rw [hent]; exact ((s_loc.trans h1).trans h2).trans h3
        exact hstep.trans (reach_sweep_aux hm hk fuel ⟨0, hm⟩ b' hfuel' (fun i hi => by dsimp at hi; omega))
      · have h1 : enterCfg p b = .up1 p b .enter1 := by simp [enterCfg, hbp]
        rw [h1]
        have s_loc := reach_up1_local hm hk p b
        by_cases hp : p.val + 1 < m
        · have s_next := reach_up1_exit_next hm hk p hp b
          have hfuel' : (2 ^ m - bitsVal b) * (m + 1) + (m - (p.val + 1)) ≤ fuel := by omega
          have hlt' : ∀ i : Fin m, i.val < p.val + 1 → b i = true := by
            intro i hi
            by_cases h2 : i.val < p.val
            · exact hlt i h2
            · have : i = p := Fin.ext (by omega)
              rw [this, hbp]
          exact (s_loc.trans s_next).trans
            (reach_sweep_aux hm hk fuel ⟨p.val + 1, hp⟩ b hfuel' hlt')
        · exact ((s_loc.trans (reach_up1_exit_top hm hk p hp b)).trans
            (reach_topLt_topFin hm hk))

theorem anyTarget_kReachable {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      (anyStart m hm k) (anyTarget m k) := by
  let b0 : Fin m → Bool := fun _ => false
  have hreach : ReachCfg hm hk (enterCfg ⟨0, hm⟩ b0) .topFin :=
    reach_sweep_aux hm hk ((2 ^ m - bitsVal b0) * (m + 1) + m) ⟨0, hm⟩ b0 le_rfl
      (fun i hi => by dsimp at hi; omega)
  have hstart : Matches hm hk (anyStart m hm k) (enterCfg ⟨0, hm⟩ b0) := by
    have : enterCfg ⟨0, hm⟩ b0 = .up0 ⟨0, hm⟩ b0 .enter0 := by simp [enterCfg, b0]
    rw [this]; exact matches_anyStart m hm k hk
  rcases hreach (anyStart m hm k) hstart with ⟨μ', hR, hM'⟩
  rw [eq_anyTarget_of_matches_topFin hM'] at hR
  exact hR

end Roommates.Convergence.ShortestPathExpAny
