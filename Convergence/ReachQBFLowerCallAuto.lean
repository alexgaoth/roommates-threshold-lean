import Convergence.ReachQBFLowerDefs

/-!
Kernel-verified 162-state finite automaton for the 42-vertex `CallV` gadget.
All state-table invariants and transitions are verified by kernel `decide`.
-/

namespace Roommates.Convergence.ReachQBFLower

inductive CallPort where
  | caller | mEnt | mOut | ret
  deriving DecidableEq, Repr

inductive CallRef where
  | logic (u : CallLogicV)
  | port (p : CallPort)
  deriving DecidableEq, Repr

inductive CallPhase where
  | idleClean | idleDirty
  | livePreP1 | liveWaitP1 | livePreP2 | liveWaitP2 | livePostP2 | liveReturned | liveUnwind
  | deadInside | deadWaitP1 | deadWaitP2
  deriving DecidableEq, Repr

inductive CalleeStat where
  | quiet | inP1 | returned | inP2
  deriving DecidableEq, Repr

inductive CallMoveWit where
  | logic (w : CallLogicV)
  | so | sg | sr
  deriving DecidableEq, Repr

/-- Decidable `HTMatchedWants` predicate restricted to `CallLogicV` vertices. -/
def callLogicWants (w : CallLogicV) (cur s : CallRef) : Bool :=
  match w with
  | .A    => (s == .port .caller && (cur == .logic .x0))
  | .x0   => (s == .logic .A && (cur == .logic .b || cur == .logic .g)) || (s == .logic .o0 && cur == .logic .g)
  | .O    => (s == .port .mOut && (cur == .logic .o0))
  | .o0   => (s == .logic .O && (cur == .logic .x0))
  | .g    => (s == .logic .t1 && (cur == .logic .b_hi || cur == .logic .g_hi)) || (s == .logic .x0 && cur == .logic .g_hi)
  | .g_hi => (s == .logic .g && (cur == .logic .e0))
  | .b    => (s == .logic .b_hi && (cur == .logic .t0 || cur == .logic .b_r)) || (s == .logic .x0 && cur == .logic .b_r)
  | .b_hi => (s == .logic .g && (cur == .logic .b))
  | .b_r  => (s == .logic .b_r3 && (cur == .logic .b_r2 || cur == .logic .b_r1)) || (s == .logic .b && cur == .logic .b_r1)
  | .b_r1 => (s == .logic .b_r3 && (cur == .logic .b_m0 || cur == .logic .q1)) || (s == .logic .b_r && cur == .logic .q1)
  | .b_r2 => (s == .logic .b_r && cur == .logic .b_r3)
  | .b_r3 => (s == .logic .b_r2 && (cur == .logic .b_r || cur == .logic .b_r1)) || (s == .logic .q1 && cur == .logic .b_r1)
  | .q0   => (s == .logic .r1 && (cur == .logic .q1))
  | .q1   => (s == .logic .q0 && (cur == .logic .b_m0 || cur == .logic .b_r3)) || (s == .logic .b_r1 && cur == .logic .b_r3)
  | .t0   => (s == .logic .b && (cur == .logic .t1))
  | .t1   => (s == .logic .t0 && (cur == .logic .g))
  | .e0   => (s == .logic .u0 && (cur == .logic .r0 || cur == .logic .e1)) || (s == .logic .g_hi && cur == .logic .e1)
  | .e1   => (s == .logic .s1 && (cur == .logic .e2 || cur == .logic .u0)) || (s == .logic .e0 && cur == .logic .u0)
  | .e2   => (s == .logic .e1 && (cur == .logic .E))
  | .E    => (s == .logic .e2 && (cur == .port .mEnt))
  | .r0   => (s == .logic .e0 && (cur == .logic .r1))
  | .r1   => (s == .logic .r0 && (cur == .logic .q0))
  | .b_m0 => (s == .logic .b_r1 && cur == .logic .b_m1) || (s == .logic .q1 && cur == .logic .b_m1)
  | .b_m1 => (s == .logic .b_m0 && (cur == .logic .s0))
  | .s0   => (s == .logic .b_m1 && (cur == .logic .s1 || cur == .logic .u0))
  | .s1   => (s == .logic .s0 && (cur == .logic .e1))
  | .u0   => (s == .logic .s0 && (cur == .logic .u1 || cur == .logic .e0)) || (s == .logic .e1 && cur == .logic .e0)
  | .u1   => (s == .logic .u0 && (cur == .logic .s2))
  | .s2   => (s == .logic .u1 && (cur == .logic .B))
  | .B    => (s == .logic .s2 && (cur == .port .ret))

/-- Candidate `CallLogicV` vertices that have `s` as `si` or `wi` (at most 2 per `s`). -/
def callLogicTargets : CallRef → List CallLogicV
  | .port .caller => [.A]
  | .port .mOut   => [.O]
  | .port .mEnt   => []
  | .port .ret    => []
  | .logic .A     => [.x0]
  | .logic .x0    => [.b, .g]
  | .logic .O     => [.o0]
  | .logic .o0    => [.x0]
  | .logic .g     => [.b_hi, .g_hi]
  | .logic .g_hi  => [.e0]
  | .logic .b     => [.t0, .b_r]
  | .logic .b_hi  => [.b]
  | .logic .b_r   => [.b_r2, .b_r1]
  | .logic .b_r1  => [.b_m0, .q1]
  | .logic .b_r2  => [.b_r3]
  | .logic .b_r3  => [.b_r, .b_r1]
  | .logic .q0    => [.q1]
  | .logic .q1    => [.b_m0, .b_r3]
  | .logic .t0    => [.t1]
  | .logic .t1    => [.g]
  | .logic .e0    => [.r0, .e1]
  | .logic .e1    => [.e2, .u0]
  | .logic .e2    => [.E]
  | .logic .E     => []
  | .logic .r0    => [.r1]
  | .logic .r1    => [.q0]
  | .logic .b_m0  => [.b_m1]
  | .logic .b_m1  => [.s0]
  | .logic .s0    => [.s1, .u0]
  | .logic .s1    => [.e1]
  | .logic .u0    => [.u1, .e0]
  | .logic .u1    => [.s2]
  | .logic .s2    => [.B]
  | .logic .B     => []

def callIntPhaseOk (p1 p2 : CallPhase) : Bool :=
  match p1, p2 with
  | .livePreP1, .livePreP1 => true
  | .livePreP1, .deadInside => true
  | .livePreP2, .livePreP2 => true
  | .livePreP2, .deadInside => true
  | .livePostP2, .livePostP2 => true
  | .livePostP2, .deadInside => true
  | .liveUnwind, .liveUnwind => true
  | .liveUnwind, .deadInside => true
  | .deadInside, .deadInside => true
  | _, _ => false

def allCallLogic : List CallLogicV :=
  [.A, .x0, .O, .o0, .g, .g_hi, .b, .b_hi,
   .b_r, .b_r1, .b_r2, .b_r3, .q0, .q1, .t0, .t1,
   .e0, .e1, .e2, .E, .r0, .r1,
   .b_m0, .b_m1, .s0, .s1, .u0, .u1, .s2, .B]

def callPhase (st : ℕ) : CallPhase :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then .idleClean else .livePreP1) else (if st < 3 then .livePreP1 else (if st < 4 then .livePreP1 else .livePreP1)))
  else
  (if st < 7 then (if st < 6 then .livePreP1 else .liveWaitP1) else (if st < 8 then .livePreP2 else (if st < 9 then .livePreP2 else .livePreP2))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then .deadInside else .livePreP2) else (if st < 13 then .deadInside else (if st < 14 then .livePreP2 else .livePreP2)))
  else
  (if st < 17 then (if st < 16 then .deadInside else .livePreP2) else (if st < 18 then .livePreP2 else (if st < 19 then .deadInside else .livePreP2)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then .livePreP2 else .deadInside) else (if st < 23 then .livePreP2 else (if st < 24 then .deadInside else .livePreP2)))
  else
  (if st < 27 then (if st < 26 then .deadInside else .liveWaitP2) else (if st < 28 then .deadWaitP2 else (if st < 29 then .livePostP2 else .deadInside))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then .livePostP2 else .deadInside) else (if st < 33 then .livePostP2 else (if st < 34 then .deadInside else .livePostP2)))
  else
  (if st < 37 then (if st < 36 then .livePostP2 else .livePostP2) else (if st < 38 then .livePostP2 else (if st < 39 then .deadInside else .livePostP2))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then .deadInside else .livePostP2) else (if st < 43 then .deadWaitP1 else (if st < 44 then .liveReturned else .deadInside)))
  else
  (if st < 47 then (if st < 46 then .liveUnwind else .deadInside) else (if st < 48 then .liveUnwind else (if st < 49 then .liveUnwind else .liveUnwind))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then .liveUnwind else .liveUnwind) else (if st < 53 then .liveUnwind else (if st < 54 then .liveUnwind else .liveUnwind)))
  else
  (if st < 57 then (if st < 56 then .liveUnwind else .liveUnwind) else (if st < 58 then .liveUnwind else (if st < 59 then .liveUnwind else .liveUnwind)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then .liveUnwind else .liveUnwind) else (if st < 63 then .liveUnwind else (if st < 64 then .liveUnwind else .liveUnwind)))
  else
  (if st < 67 then (if st < 66 then .liveUnwind else .liveUnwind) else (if st < 68 then .liveUnwind else (if st < 69 then .liveUnwind else .liveUnwind))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then .liveUnwind else .liveUnwind) else (if st < 73 then .liveUnwind else (if st < 74 then .idleDirty else .liveUnwind)))
  else
  (if st < 78 then (if st < 76 then .liveUnwind else (if st < 77 then .idleDirty else .liveUnwind)) else (if st < 79 then .deadInside else (if st < 80 then .liveUnwind else .liveUnwind)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then .deadInside else .liveUnwind) else (if st < 84 then .deadInside else (if st < 85 then .liveUnwind else .liveUnwind)))
  else
  (if st < 88 then (if st < 87 then .liveUnwind else .deadInside) else (if st < 89 then .deadInside else (if st < 90 then .liveUnwind else .deadInside))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then .liveUnwind else .liveUnwind) else (if st < 94 then .deadInside else (if st < 95 then .deadWaitP1 else .liveUnwind)))
  else
  (if st < 98 then (if st < 97 then .liveUnwind else .liveUnwind) else (if st < 99 then .idleDirty else (if st < 100 then .deadInside else .liveUnwind)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then .liveUnwind else .liveUnwind) else (if st < 104 then .deadInside else (if st < 105 then .deadInside else .liveUnwind)))
  else
  (if st < 108 then (if st < 107 then .liveUnwind else .liveUnwind) else (if st < 109 then .liveUnwind else (if st < 110 then .liveUnwind else .idleDirty))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then .liveUnwind else .liveUnwind) else (if st < 114 then .liveUnwind else (if st < 115 then .deadInside else .liveUnwind)))
  else
  (if st < 118 then (if st < 117 then .liveUnwind else .deadInside) else (if st < 119 then .liveUnwind else (if st < 120 then .liveUnwind else .deadWaitP1))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then .liveUnwind else .liveUnwind) else (if st < 124 then .deadInside else (if st < 125 then .liveUnwind else .deadInside)))
  else
  (if st < 128 then (if st < 127 then .liveUnwind else .liveUnwind) else (if st < 129 then .deadInside else (if st < 130 then .deadInside else .liveUnwind))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then .liveUnwind else .deadInside) else (if st < 134 then .liveUnwind else (if st < 135 then .deadInside else .deadWaitP1)))
  else
  (if st < 138 then (if st < 137 then .deadInside else .deadInside) else (if st < 139 then .deadInside else (if st < 140 then .deadInside else .deadInside)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then .deadInside else .deadInside) else (if st < 144 then .deadInside else (if st < 145 then .deadInside else .deadInside)))
  else
  (if st < 148 then (if st < 147 then .deadInside else .deadInside) else (if st < 149 then .deadInside else (if st < 150 then .deadInside else .deadInside))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then .deadInside else .deadInside) else (if st < 154 then .deadInside else (if st < 155 then .deadInside else .deadInside)))
  else
  (if st < 159 then (if st < 157 then .deadInside else (if st < 158 then .deadInside else .deadWaitP2)) else (if st < 160 then .deadWaitP2 else (if st < 161 then .deadInside else .deadInside))))))))

def callCalleeStat (st : ℕ) : CalleeStat :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then .quiet else .quiet) else (if st < 3 then .quiet else (if st < 4 then .quiet else .quiet)))
  else
  (if st < 7 then (if st < 6 then .quiet else .inP1) else (if st < 8 then .returned else (if st < 9 then .returned else .returned))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then .returned else .returned) else (if st < 13 then .returned else (if st < 14 then .returned else .returned)))
  else
  (if st < 17 then (if st < 16 then .returned else .returned) else (if st < 18 then .returned else (if st < 19 then .returned else .returned)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then .returned else .returned) else (if st < 23 then .returned else (if st < 24 then .returned else .returned)))
  else
  (if st < 27 then (if st < 26 then .returned else .inP2) else (if st < 28 then .inP2 else (if st < 29 then .quiet else .quiet))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then .quiet else .quiet) else (if st < 33 then .quiet else (if st < 34 then .quiet else .quiet)))
  else
  (if st < 37 then (if st < 36 then .quiet else .quiet) else (if st < 38 then .quiet else (if st < 39 then .quiet else .quiet))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then .quiet else .quiet) else (if st < 43 then .inP1 else (if st < 44 then .quiet else .returned)))
  else
  (if st < 47 then (if st < 46 then .quiet else .returned) else (if st < 48 then .quiet else (if st < 49 then .quiet else .quiet))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then .quiet else .quiet) else (if st < 53 then .quiet else (if st < 54 then .quiet else .quiet)))
  else
  (if st < 57 then (if st < 56 then .quiet else .quiet) else (if st < 58 then .quiet else (if st < 59 then .quiet else .quiet)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then .quiet else .quiet) else (if st < 63 then .quiet else (if st < 64 then .quiet else .quiet)))
  else
  (if st < 67 then (if st < 66 then .quiet else .quiet) else (if st < 68 then .quiet else (if st < 69 then .quiet else .quiet))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then .quiet else .quiet) else (if st < 73 then .quiet else (if st < 74 then .quiet else .quiet)))
  else
  (if st < 78 then (if st < 76 then .quiet else (if st < 77 then .quiet else .quiet)) else (if st < 79 then .quiet else (if st < 80 then .quiet else .quiet)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then .quiet else .quiet) else (if st < 84 then .quiet else (if st < 85 then .quiet else .quiet)))
  else
  (if st < 88 then (if st < 87 then .quiet else .quiet) else (if st < 89 then .quiet else (if st < 90 then .quiet else .quiet))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then .quiet else .quiet) else (if st < 94 then .quiet else (if st < 95 then .inP1 else .quiet)))
  else
  (if st < 98 then (if st < 97 then .quiet else .quiet) else (if st < 99 then .quiet else (if st < 100 then .returned else .quiet)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then .quiet else .quiet) else (if st < 104 then .quiet else (if st < 105 then .returned else .quiet)))
  else
  (if st < 108 then (if st < 107 then .quiet else .quiet) else (if st < 109 then .quiet else (if st < 110 then .quiet else .quiet))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then .quiet else .quiet) else (if st < 114 then .quiet else (if st < 115 then .quiet else .quiet)))
  else
  (if st < 118 then (if st < 117 then .quiet else .quiet) else (if st < 119 then .quiet else (if st < 120 then .quiet else .inP1))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then .quiet else .quiet) else (if st < 124 then .quiet else (if st < 125 then .quiet else .returned)))
  else
  (if st < 128 then (if st < 127 then .quiet else .quiet) else (if st < 129 then .quiet else (if st < 130 then .returned else .quiet))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then .quiet else .quiet) else (if st < 134 then .quiet else (if st < 135 then .quiet else .inP1)))
  else
  (if st < 138 then (if st < 137 then .returned else .returned) else (if st < 139 then .returned else (if st < 140 then .returned else .returned)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then .returned else .returned) else (if st < 144 then .returned else (if st < 145 then .returned else .returned)))
  else
  (if st < 148 then (if st < 147 then .returned else .returned) else (if st < 149 then .returned else (if st < 150 then .returned else .returned))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then .returned else .returned) else (if st < 154 then .returned else (if st < 155 then .returned else .returned)))
  else
  (if st < 159 then (if st < 157 then .returned else (if st < 158 then .returned else .inP2)) else (if st < 160 then .inP2 else (if st < 161 then .quiet else .quiet))))))))

def callTok (st : ℕ) : Option CallRef :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then none else some (.port .caller)) else (if st < 3 then some (.logic .x0) else (if st < 4 then some (.logic .g_hi) else some (.logic .e1))))
  else
  (if st < 7 then (if st < 6 then some (.logic .E) else none) else (if st < 8 then some (.port .mOut) else (if st < 9 then some (.logic .o0) else some (.logic .g)))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then some (.logic .e0) else some (.logic .b)) else (if st < 13 then some (.logic .r1) else (if st < 14 then some (.logic .b_r1) else some (.logic .t1))))
  else
  (if st < 17 then (if st < 16 then some (.logic .q1) else some (.logic .b_m1)) else (if st < 18 then some (.logic .b_hi) else (if st < 19 then some (.logic .b_m1) else some (.logic .s1))))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then some (.logic .t0) else some (.logic .s1)) else (if st < 23 then some (.logic .e2) else (if st < 24 then some (.logic .e2) else some (.port .mEnt))))
  else
  (if st < 27 then (if st < 26 then some (.port .mEnt) else none) else (if st < 28 then none else (if st < 29 then some (.logic .O) else some (.logic .O)))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then some (.logic .x0) else some (.logic .x0)) else (if st < 33 then some (.logic .b_r) else (if st < 34 then some (.logic .g_hi) else some (.logic .b_r3))))
  else
  (if st < 37 then (if st < 36 then some (.logic .b_r2) else some (.logic .b_m0)) else (if st < 38 then some (.logic .s0) else (if st < 39 then some (.logic .e1) else some (.logic .u1)))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then some (.logic .E) else some (.logic .B)) else (if st < 43 then none else (if st < 44 then none else some (.port .mOut))))
  else
  (if st < 47 then (if st < 46 then some (.logic .A) else some (.logic .o0)) else (if st < 48 then some (.logic .b) else (if st < 49 then some (.logic .t1) else some (.logic .b_hi)))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then some (.logic .t0) else some (.logic .g)) else (if st < 53 then some (.logic .e0) else (if st < 54 then some (.logic .r1) else some (.logic .q1))))
  else
  (if st < 57 then (if st < 56 then some (.logic .b_r1) else some (.logic .b_m1)) else (if st < 58 then some (.logic .b_r3) else (if st < 59 then some (.logic .b_m1) else some (.logic .u0))))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then some (.logic .b_r2) else some (.logic .u0)) else (if st < 63 then some (.logic .r0) else (if st < 64 then some (.logic .s2) else some (.logic .b_r))))
  else
  (if st < 67 then (if st < 66 then some (.logic .r0) else some (.logic .s2)) else (if st < 68 then some (.logic .q0) else (if st < 69 then some (.port .ret) else some (.logic .q1)))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then some (.logic .q0) else some (.port .ret)) else (if st < 73 then some (.logic .b_m0) else (if st < 74 then none else some (.logic .b_m1))))
  else
  (if st < 78 then (if st < 76 then some (.logic .b_r3) else (if st < 77 then none else some (.logic .s0))) else (if st < 79 then some (.port .caller) else (if st < 80 then some (.logic .u0) else some (.logic .b_r2))))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then some (.port .caller) else some (.logic .e1)) else (if st < 84 then some (.logic .x0) else (if st < 85 then some (.logic .r0) else some (.logic .s2))))
  else
  (if st < 88 then (if st < 87 then some (.logic .b_r) else some (.logic .x0)) else (if st < 89 then some (.logic .E) else (if st < 90 then some (.logic .e0) else some (.logic .g_hi)))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then some (.logic .q0) else some (.port .ret)) else (if st < 94 then some (.logic .g_hi) else (if st < 95 then none else some (.logic .u0))))
  else
  (if st < 98 then (if st < 97 then some (.logic .r1) else some (.logic .b_m0)) else (if st < 99 then none else (if st < 100 then some (.port .mOut) else some (.logic .s2))))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then some (.logic .q1) else some (.logic .s0)) else (if st < 104 then some (.port .caller) else (if st < 105 then some (.logic .o0) else some (.port .ret))))
  else
  (if st < 108 then (if st < 107 then some (.logic .b_r1) else some (.logic .b_m1)) else (if st < 109 then some (.logic .e1) else (if st < 110 then some (.logic .e0) else none))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then some (.logic .b_r3) else some (.logic .b_m1)) else (if st < 114 then some (.logic .s1) else (if st < 115 then some (.logic .E) else some (.logic .e0))))
  else
  (if st < 118 then (if st < 117 then some (.logic .r1) else some (.port .caller)) else (if st < 119 then some (.logic .b_r2) else (if st < 120 then some (.logic .s1) else none))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then some (.logic .u0) else some (.logic .r1)) else (if st < 124 then some (.logic .x0) else (if st < 125 then some (.logic .b_r) else some (.port .mOut))))
  else
  (if st < 128 then (if st < 127 then some (.logic .s2) else some (.logic .q1)) else (if st < 129 then some (.logic .g_hi) else (if st < 130 then some (.logic .o0) else some (.port .ret)))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then some (.logic .b_m1) else some (.logic .e1)) else (if st < 134 then some (.logic .s1) else (if st < 135 then some (.logic .E) else none)))
  else
  (if st < 138 then (if st < 137 then some (.port .mOut) else some (.logic .o0)) else (if st < 139 then some (.logic .g) else (if st < 140 then some (.logic .e0) else some (.logic .b))))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then some (.logic .r1) else some (.logic .t1)) else (if st < 144 then some (.logic .q1) else (if st < 145 then some (.logic .b_hi) else some (.logic .b_r1))))
  else
  (if st < 148 then (if st < 147 then some (.logic .b_m1) else some (.logic .t0)) else (if st < 149 then some (.logic .b_r3) else (if st < 150 then some (.logic .b_m1) else some (.logic .s1)))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then some (.logic .b_r2) else some (.logic .s1)) else (if st < 154 then some (.logic .e2) else (if st < 155 then some (.logic .b_r) else some (.logic .e2))))
  else
  (if st < 159 then (if st < 157 then some (.port .mEnt) else (if st < 158 then some (.port .mEnt) else none)) else (if st < 160 then none else (if st < 161 then some (.logic .O) else some (.logic .O)))))))))

def callMate (st : ℕ) (u : CallLogicV) : CallRef :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then .logic (callLogicPartner u) else .logic (callLogicPartner u)) else (if st < 3 then (match u with | .A => .port .caller | .x0 => .logic .x0 | _ => .logic (callLogicPartner u)) else (if st < 4 then (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .g_hi | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .e0 | .e0 => .logic .g_hi | .e1 => .logic .e1 | _ => .logic (callLogicPartner u)))))
  else
  (if st < 7 then (if st < 6 then (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .e0 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .logic .E | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .e0 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u))) else (if st < 8 then (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .e0 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (if st < 9 then (match u with | .A => .port .caller | .x0 => .logic .g | .O => .port .mOut | .o0 => .logic .o0 | .g => .logic .x0 | .g_hi => .logic .e0 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .g | .g_hi => .logic .e0 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u))))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .e0 => .logic .e0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b | .b_hi => .logic .g | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u))) else (if st < 13 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .r1 | _ => .logic (callLogicPartner u)) else (if st < 14 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b_r | .b_hi => .logic .g | .b_r => .logic .b | .b_r1 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .t0 | .b_hi => .logic .g | .t0 => .logic .b | .t1 => .logic .t1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)))))
  else
  (if st < 17 then (if st < 16 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .q0 => .logic .r1 | .q1 => .logic .q1 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b_r | .b_hi => .logic .g | .b_r => .logic .b | .b_r1 => .logic .b_m0 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .b_m0 => .logic .b_r1 | .b_m1 => .logic .b_m1 | _ => .logic (callLogicPartner u))) else (if st < 18 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .t1 | .g_hi => .logic .e0 | .b => .logic .t0 | .b_hi => .logic .b_hi | .t0 => .logic .b | .t1 => .logic .g | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (if st < 19 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .b_m1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b_r | .b_hi => .logic .g | .b_r => .logic .b | .b_r1 => .logic .b_m0 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .s1 | _ => .logic (callLogicPartner u)))))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .t1 | .g_hi => .logic .e0 | .t0 => .logic .t0 | .t1 => .logic .g | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .s1 | _ => .logic (callLogicPartner u))) else (if st < 23 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b_r | .b_hi => .logic .g | .b_r => .logic .b | .b_r1 => .logic .b_m0 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .e2 => .logic .e2 | .E => .port .mEnt | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 24 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .e2 => .logic .e2 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b_r | .b_hi => .logic .g | .b_r => .logic .b | .b_r1 => .logic .b_m0 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)))))
  else
  (if st < 27 then (if st < 26 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b_r | .b_hi => .logic .g | .b_r => .logic .b | .b_r1 => .logic .b_m0 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u))) else (if st < 28 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 29 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .logic .O | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b_r | .b_hi => .logic .g | .b_r => .logic .b | .b_r1 => .logic .b_m0 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .logic .O | .o0 => .logic .x0 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u))))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then (match u with | .A => .port .caller | .x0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b_r | .b_hi => .logic .g | .b_r => .logic .b | .b_r1 => .logic .b_m0 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .x0 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u))) else (if st < 33 then (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r | .b_r1 => .logic .b_m0 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 34 then (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .g_hi | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r3 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)))))
  else
  (if st < 37 then (if st < 36 then (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r3 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r2 | .b_r3 => .logic .b_r | .e0 => .logic .g_hi | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .b_m0 => .logic .b_m0 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u))) else (if st < 38 then (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .s0 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 39 then (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .u1 | _ => .logic (callLogicPartner u))))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .logic .E | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .logic .B | _ => .logic (callLogicPartner u))) else (if st < 43 then (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (if st < 44 then (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)))))
  else
  (if st < 47 then (if st < 46 then (match u with | .A => .logic .A | .x0 => .logic .b | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .b | .O => .port .mOut | .o0 => .logic .o0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .x0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u))) else (if st < 48 then (match u with | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 49 then (match u with | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .t0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .t0 => .logic .b | .t1 => .logic .t1 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .g => .logic .t1 | .g_hi => .logic .e0 | .b => .logic .t0 | .b_hi => .logic .b_hi | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .t0 => .logic .b | .t1 => .logic .g | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then (match u with | .g => .logic .t1 | .g_hi => .logic .e0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .t0 => .logic .t0 | .t1 => .logic .g | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .g => .logic .g | .g_hi => .logic .e0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 53 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .e0 | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 54 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .r1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .q1 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)))))
  else
  (if st < 57 then (if st < 56 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r1 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .b_m1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 58 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .q1 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r3 | .q0 => .logic .r1 | .q1 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 59 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .b_m1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .u0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)))))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then (match u with | .b_r => .logic .b_r3 | .b_r1 => .logic .q1 | .b_r2 => .logic .b_r2 | .b_r3 => .logic .b_r | .q0 => .logic .r1 | .q1 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .u0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 63 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .u0 | .e1 => .logic .s1 | .r0 => .logic .r0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 64 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .s2 => .logic .s2 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r | .b_r1 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)))))
  else
  (if st < 67 then (if st < 66 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .u0 | .e1 => .logic .s1 | .r0 => .logic .r0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .s2 => .logic .s2 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 68 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .q0 | .q1 => .logic .b_m0 | .e0 => .logic .u0 | .e1 => .logic .s1 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 69 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .q0 => .logic .r1 | .q1 => .logic .q1 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .q0 | .q1 => .logic .b_r3 | .e0 => .logic .u0 | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u))) else (if st < 73 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .u0 | .e1 => .logic .s1 | .b_m0 => .logic .b_m0 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 74 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .b_m1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)))))
  else
  (if st < 78 then (if st < 76 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r3 | .e0 => .logic .u0 | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 77 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .u0 | .e1 => .logic .s1 | .s0 => .logic .s0 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)))) else (if st < 79 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 80 then (match u with | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .u0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r3 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r2 | .b_r3 => .logic .b_r | .e0 => .logic .u0 | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)))))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .u0 | .e1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 84 then (match u with | .A => .port .caller | .x0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 85 then (match u with | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .u0 | .e1 => .logic .s1 | .r0 => .logic .r0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .s2 => .logic .s2 | .B => .port .ret | _ => .logic (callLogicPartner u)))))
  else
  (if st < 88 then (if st < 87 then (match u with | .b_r => .logic .b_r | .b_r1 => .logic .b_m0 | .e0 => .logic .u0 | .e1 => .logic .s1 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u))) else (if st < 89 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .u0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .logic .E | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 90 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .e0 | .e1 => .logic .u0 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .g_hi | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u))))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then (match u with | .q0 => .logic .q0 | .q1 => .logic .b_m0 | .e0 => .logic .u0 | .e1 => .logic .s1 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u))) else (if st < 94 then (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .g_hi | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 95 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .u0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .u0 => .logic .u0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)))))
  else
  (if st < 98 then (if st < 97 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .r1 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .e0 => .logic .u0 | .e1 => .logic .s1 | .b_m0 => .logic .b_m0 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 99 then (match u with | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 100 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .u0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .s2 => .logic .s2 | .B => .port .ret | _ => .logic (callLogicPartner u)))))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .q1 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .e0 => .logic .u0 | .e1 => .logic .s1 | .s0 => .logic .s0 | .s1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 104 then (match u with | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 105 then (match u with | .O => .port .mOut | .o0 => .logic .o0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .u0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | _ => .logic (callLogicPartner u)))))
  else
  (if st < 108 then (if st < 107 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r1 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .b_m1 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 109 then (match u with | .e0 => .logic .u0 | .e1 => .logic .e1 | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 110 then (match u with | .e0 => .logic .e0 | .e1 => .logic .s1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | _ => .logic (callLogicPartner u))))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .q1 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r3 | .q0 => .logic .r1 | .q1 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .b_m1 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 114 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .s1 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 115 then (match u with | .e0 => .logic .u0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .logic .E | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .e0 => .logic .e0 | .e1 => .logic .u0 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)))))
  else
  (if st < 118 then (if st < 117 then (match u with | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .r1 | .s0 => .logic .u0 | .s1 => .logic .e1 | .u0 => .logic .s0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | _ => .logic (callLogicPartner u))) else (if st < 119 then (match u with | .b_r => .logic .b_r3 | .b_r1 => .logic .q1 | .b_r2 => .logic .b_r2 | .b_r3 => .logic .b_r | .q0 => .logic .r1 | .q1 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 120 then (match u with | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .s1 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .e0 => .logic .u0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then (match u with | .u0 => .logic .u0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .r1 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 124 then (match u with | .A => .port .caller | .x0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | _ => .logic (callLogicPartner u)) else (if st < 125 then (match u with | .b_r => .logic .b_r | .b_r1 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .e0 => .logic .u0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)))))
  else
  (if st < 128 then (if st < 127 then (match u with | .s2 => .logic .s2 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .q0 => .logic .r1 | .q1 => .logic .q1 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u))) else (if st < 129 then (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .g_hi | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | _ => .logic (callLogicPartner u)) else (if st < 130 then (match u with | .O => .port .mOut | .o0 => .logic .o0 | .e0 => .logic .u0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .u0 => .logic .e0 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else .logic (callLogicPartner u)))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then (match u with | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .b_m1 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .e0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e1 | _ => .logic (callLogicPartner u))) else (if st < 134 then (match u with | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .u0 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .s1 | .u0 => .logic .e1 | .u1 => .logic .s2 | .s2 => .logic .u1 | .B => .port .ret | _ => .logic (callLogicPartner u)) else (if st < 135 then (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .e0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .logic .E | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .e0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)))))
  else
  (if st < 138 then (if st < 137 then (match u with | .A => .port .caller | .x0 => .logic .g | .g => .logic .x0 | .g_hi => .logic .e0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .g | .O => .port .mOut | .o0 => .logic .o0 | .g => .logic .x0 | .g_hi => .logic .e0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u))) else (if st < 139 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .g | .g_hi => .logic .e0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (if st < 140 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .e0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .b | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)))))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .r1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .b_hi | .g_hi => .logic .e0 | .b => .logic .t0 | .b_hi => .logic .g | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .t0 => .logic .b | .t1 => .logic .t1 | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u))) else (if st < 144 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .q1 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | _ => .logic (callLogicPartner u)) else (if st < 145 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .t1 | .g_hi => .logic .e0 | .b => .logic .t0 | .b_hi => .logic .b_hi | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .t0 => .logic .b | .t1 => .logic .g | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r1 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | _ => .logic (callLogicPartner u)))))
  else
  (if st < 148 then (if st < 147 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .b_m1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .g => .logic .t1 | .g_hi => .logic .e0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .t0 => .logic .t0 | .t1 => .logic .g | .e0 => .logic .g_hi | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | _ => .logic (callLogicPartner u))) else (if st < 149 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .q1 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r3 | .q0 => .logic .r1 | .q1 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | _ => .logic (callLogicPartner u)) else (if st < 150 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .b_m1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .s1 | _ => .logic (callLogicPartner u))))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r3 | .b_r1 => .logic .q1 | .b_r2 => .logic .b_r2 | .b_r3 => .logic .b_r | .q0 => .logic .r1 | .q1 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .s1 | _ => .logic (callLogicPartner u))) else (if st < 154 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .e2 => .logic .e2 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 155 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r | .b_r1 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r1 | .e0 => .logic .r0 | .e1 => .logic .e2 | .e2 => .logic .e1 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .e2 => .logic .e2 | .E => .port .mEnt | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)))))
  else
  (if st < 159 then (if st < 157 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 158 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)))) else (if st < 160 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .port .mOut | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (if st < 161 then (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .logic .O | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_r3 | .b_r2 => .logic .b_r | .b_r3 => .logic .b_r1 | .q0 => .logic .r1 | .q1 => .logic .b_m0 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .q1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u)) else (match u with | .A => .port .caller | .x0 => .logic .o0 | .O => .logic .O | .o0 => .logic .x0 | .b_r => .logic .b_r2 | .b_r1 => .logic .b_m0 | .b_r2 => .logic .b_r | .b_r3 => .logic .q1 | .q0 => .logic .r1 | .q1 => .logic .b_r3 | .e0 => .logic .r0 | .e1 => .logic .s1 | .r0 => .logic .e0 | .r1 => .logic .q0 | .b_m0 => .logic .b_r1 | .b_m1 => .logic .s0 | .s0 => .logic .b_m1 | .s1 => .logic .e1 | _ => .logic (callLogicPartner u))))))))))

def callEnterHint (st : ℕ) : ℕ :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then 1 else 0) else (if st < 3 then 0 else (if st < 4 then 0 else 0)))
  else
  (if st < 7 then (if st < 6 then 0 else 0) else (if st < 8 then 0 else (if st < 9 then 0 else 0))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then 0 else 0) else (if st < 13 then 0 else (if st < 14 then 0 else 0)))
  else
  (if st < 17 then (if st < 16 then 0 else 0) else (if st < 18 then 0 else (if st < 19 then 0 else 0)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then 0 else 0) else (if st < 23 then 0 else (if st < 24 then 0 else 0)))
  else
  (if st < 27 then (if st < 26 then 0 else 0) else (if st < 28 then 0 else (if st < 29 then 0 else 0))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then 0 else 0) else (if st < 33 then 0 else (if st < 34 then 0 else 0)))
  else
  (if st < 37 then (if st < 36 then 0 else 0) else (if st < 38 then 0 else (if st < 39 then 0 else 0))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then 0 else 0) else (if st < 43 then 0 else (if st < 44 then 0 else 0)))
  else
  (if st < 47 then (if st < 46 then 0 else 0) else (if st < 48 then 0 else (if st < 49 then 0 else 0))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then 0 else 0) else (if st < 53 then 0 else (if st < 54 then 0 else 0)))
  else
  (if st < 57 then (if st < 56 then 0 else 0) else (if st < 58 then 0 else (if st < 59 then 0 else 0)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then 0 else 0) else (if st < 63 then 0 else (if st < 64 then 0 else 0)))
  else
  (if st < 67 then (if st < 66 then 0 else 0) else (if st < 68 then 0 else (if st < 69 then 0 else 0))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then 0 else 0) else (if st < 73 then 0 else (if st < 74 then 78 else 0)))
  else
  (if st < 78 then (if st < 76 then 0 else (if st < 77 then 81 else 0)) else (if st < 79 then 0 else (if st < 80 then 0 else 0)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then 0 else 0) else (if st < 84 then 0 else (if st < 85 then 0 else 0)))
  else
  (if st < 88 then (if st < 87 then 0 else 0) else (if st < 89 then 0 else (if st < 90 then 0 else 0))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then 0 else 0) else (if st < 94 then 0 else (if st < 95 then 0 else 0)))
  else
  (if st < 98 then (if st < 97 then 0 else 0) else (if st < 99 then 103 else (if st < 100 then 0 else 0)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then 0 else 0) else (if st < 104 then 0 else (if st < 105 then 0 else 0)))
  else
  (if st < 108 then (if st < 107 then 0 else 0) else (if st < 109 then 0 else (if st < 110 then 0 else 117))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then 0 else 0) else (if st < 114 then 0 else (if st < 115 then 0 else 0)))
  else
  (if st < 118 then (if st < 117 then 0 else 0) else (if st < 119 then 0 else (if st < 120 then 0 else 0))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then 0 else 0) else (if st < 124 then 0 else (if st < 125 then 0 else 0)))
  else
  (if st < 128 then (if st < 127 then 0 else 0) else (if st < 129 then 0 else (if st < 130 then 0 else 0))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then 0 else 0) else (if st < 134 then 0 else (if st < 135 then 0 else 0)))
  else
  (if st < 138 then (if st < 137 then 0 else 0) else (if st < 139 then 0 else (if st < 140 then 0 else 0)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then 0 else 0) else (if st < 144 then 0 else (if st < 145 then 0 else 0)))
  else
  (if st < 148 then (if st < 147 then 0 else 0) else (if st < 149 then 0 else (if st < 150 then 0 else 0))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then 0 else 0) else (if st < 154 then 0 else (if st < 155 then 0 else 0)))
  else
  (if st < 159 then (if st < 157 then 0 else (if st < 158 then 0 else 0)) else (if st < 160 then 0 else (if st < 161 then 0 else 0))))))))

def callRetP1Hint (st : ℕ) : ℕ :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then 0 else 0) else (if st < 3 then 0 else (if st < 4 then 0 else 0)))
  else
  (if st < 7 then (if st < 6 then 0 else 7) else (if st < 8 then 0 else (if st < 9 then 0 else 0))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then 0 else 0) else (if st < 13 then 0 else (if st < 14 then 0 else 0)))
  else
  (if st < 17 then (if st < 16 then 0 else 0) else (if st < 18 then 0 else (if st < 19 then 0 else 0)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then 0 else 0) else (if st < 23 then 0 else (if st < 24 then 0 else 0)))
  else
  (if st < 27 then (if st < 26 then 0 else 0) else (if st < 28 then 0 else (if st < 29 then 0 else 0))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then 0 else 0) else (if st < 33 then 0 else (if st < 34 then 0 else 0)))
  else
  (if st < 37 then (if st < 36 then 0 else 0) else (if st < 38 then 0 else (if st < 39 then 0 else 0))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then 0 else 0) else (if st < 43 then 44 else (if st < 44 then 0 else 0)))
  else
  (if st < 47 then (if st < 46 then 0 else 0) else (if st < 48 then 0 else (if st < 49 then 0 else 0))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then 0 else 0) else (if st < 53 then 0 else (if st < 54 then 0 else 0)))
  else
  (if st < 57 then (if st < 56 then 0 else 0) else (if st < 58 then 0 else (if st < 59 then 0 else 0)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then 0 else 0) else (if st < 63 then 0 else (if st < 64 then 0 else 0)))
  else
  (if st < 67 then (if st < 66 then 0 else 0) else (if st < 68 then 0 else (if st < 69 then 0 else 0))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then 0 else 0) else (if st < 73 then 0 else (if st < 74 then 0 else 0)))
  else
  (if st < 78 then (if st < 76 then 0 else (if st < 77 then 0 else 0)) else (if st < 79 then 0 else (if st < 80 then 0 else 0)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then 0 else 0) else (if st < 84 then 0 else (if st < 85 then 0 else 0)))
  else
  (if st < 88 then (if st < 87 then 0 else 0) else (if st < 89 then 0 else (if st < 90 then 0 else 0))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then 0 else 0) else (if st < 94 then 0 else (if st < 95 then 99 else 0)))
  else
  (if st < 98 then (if st < 97 then 0 else 0) else (if st < 99 then 0 else (if st < 100 then 0 else 0)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then 0 else 0) else (if st < 104 then 0 else (if st < 105 then 0 else 0)))
  else
  (if st < 108 then (if st < 107 then 0 else 0) else (if st < 109 then 0 else (if st < 110 then 0 else 0))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then 0 else 0) else (if st < 114 then 0 else (if st < 115 then 0 else 0)))
  else
  (if st < 118 then (if st < 117 then 0 else 0) else (if st < 119 then 0 else (if st < 120 then 0 else 125))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then 0 else 0) else (if st < 124 then 0 else (if st < 125 then 0 else 0)))
  else
  (if st < 128 then (if st < 127 then 0 else 0) else (if st < 129 then 0 else (if st < 130 then 0 else 0))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then 0 else 0) else (if st < 134 then 0 else (if st < 135 then 0 else 136)))
  else
  (if st < 138 then (if st < 137 then 0 else 0) else (if st < 139 then 0 else (if st < 140 then 0 else 0)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then 0 else 0) else (if st < 144 then 0 else (if st < 145 then 0 else 0)))
  else
  (if st < 148 then (if st < 147 then 0 else 0) else (if st < 149 then 0 else (if st < 150 then 0 else 0))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then 0 else 0) else (if st < 154 then 0 else (if st < 155 then 0 else 0)))
  else
  (if st < 159 then (if st < 157 then 0 else (if st < 158 then 0 else 0)) else (if st < 160 then 0 else (if st < 161 then 0 else 0))))))))

def callRetP2Hint (st : ℕ) : ℕ :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then 0 else 0) else (if st < 3 then 0 else (if st < 4 then 0 else 0)))
  else
  (if st < 7 then (if st < 6 then 0 else 0) else (if st < 8 then 0 else (if st < 9 then 0 else 0))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then 0 else 0) else (if st < 13 then 0 else (if st < 14 then 0 else 0)))
  else
  (if st < 17 then (if st < 16 then 0 else 0) else (if st < 18 then 0 else (if st < 19 then 0 else 0)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then 0 else 0) else (if st < 23 then 0 else (if st < 24 then 0 else 0)))
  else
  (if st < 27 then (if st < 26 then 0 else 28) else (if st < 28 then 29 else (if st < 29 then 0 else 0))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then 0 else 0) else (if st < 33 then 0 else (if st < 34 then 0 else 0)))
  else
  (if st < 37 then (if st < 36 then 0 else 0) else (if st < 38 then 0 else (if st < 39 then 0 else 0))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then 0 else 0) else (if st < 43 then 0 else (if st < 44 then 0 else 0)))
  else
  (if st < 47 then (if st < 46 then 0 else 0) else (if st < 48 then 0 else (if st < 49 then 0 else 0))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then 0 else 0) else (if st < 53 then 0 else (if st < 54 then 0 else 0)))
  else
  (if st < 57 then (if st < 56 then 0 else 0) else (if st < 58 then 0 else (if st < 59 then 0 else 0)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then 0 else 0) else (if st < 63 then 0 else (if st < 64 then 0 else 0)))
  else
  (if st < 67 then (if st < 66 then 0 else 0) else (if st < 68 then 0 else (if st < 69 then 0 else 0))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then 0 else 0) else (if st < 73 then 0 else (if st < 74 then 0 else 0)))
  else
  (if st < 78 then (if st < 76 then 0 else (if st < 77 then 0 else 0)) else (if st < 79 then 0 else (if st < 80 then 0 else 0)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then 0 else 0) else (if st < 84 then 0 else (if st < 85 then 0 else 0)))
  else
  (if st < 88 then (if st < 87 then 0 else 0) else (if st < 89 then 0 else (if st < 90 then 0 else 0))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then 0 else 0) else (if st < 94 then 0 else (if st < 95 then 0 else 0)))
  else
  (if st < 98 then (if st < 97 then 0 else 0) else (if st < 99 then 0 else (if st < 100 then 0 else 0)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then 0 else 0) else (if st < 104 then 0 else (if st < 105 then 0 else 0)))
  else
  (if st < 108 then (if st < 107 then 0 else 0) else (if st < 109 then 0 else (if st < 110 then 0 else 0))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then 0 else 0) else (if st < 114 then 0 else (if st < 115 then 0 else 0)))
  else
  (if st < 118 then (if st < 117 then 0 else 0) else (if st < 119 then 0 else (if st < 120 then 0 else 0))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then 0 else 0) else (if st < 124 then 0 else (if st < 125 then 0 else 0)))
  else
  (if st < 128 then (if st < 127 then 0 else 0) else (if st < 129 then 0 else (if st < 130 then 0 else 0))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then 0 else 0) else (if st < 134 then 0 else (if st < 135 then 0 else 0)))
  else
  (if st < 138 then (if st < 137 then 0 else 0) else (if st < 139 then 0 else (if st < 140 then 0 else 0)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then 0 else 0) else (if st < 144 then 0 else (if st < 145 then 0 else 0)))
  else
  (if st < 148 then (if st < 147 then 0 else 0) else (if st < 149 then 0 else (if st < 150 then 0 else 0))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then 0 else 0) else (if st < 154 then 0 else (if st < 155 then 0 else 0)))
  else
  (if st < 159 then (if st < 157 then 0 else (if st < 158 then 0 else 160)) else (if st < 160 then 161 else (if st < 161 then 0 else 0))))))))

def callUnwindHint (st : ℕ) : ℕ :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then 0 else 0) else (if st < 3 then 0 else (if st < 4 then 0 else 0)))
  else
  (if st < 7 then (if st < 6 then 0 else 0) else (if st < 8 then 0 else (if st < 9 then 0 else 0))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then 0 else 0) else (if st < 13 then 0 else (if st < 14 then 0 else 0)))
  else
  (if st < 17 then (if st < 16 then 0 else 0) else (if st < 18 then 0 else (if st < 19 then 0 else 0)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then 0 else 0) else (if st < 23 then 0 else (if st < 24 then 0 else 0)))
  else
  (if st < 27 then (if st < 26 then 0 else 0) else (if st < 28 then 0 else (if st < 29 then 0 else 0))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then 0 else 0) else (if st < 33 then 0 else (if st < 34 then 0 else 0)))
  else
  (if st < 37 then (if st < 36 then 0 else 0) else (if st < 38 then 0 else (if st < 39 then 0 else 0))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then 0 else 0) else (if st < 43 then 0 else (if st < 44 then 45 else 0)))
  else
  (if st < 47 then (if st < 46 then 0 else 0) else (if st < 48 then 0 else (if st < 49 then 0 else 0))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then 0 else 0) else (if st < 53 then 0 else (if st < 54 then 0 else 0)))
  else
  (if st < 57 then (if st < 56 then 0 else 0) else (if st < 58 then 0 else (if st < 59 then 0 else 0)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then 0 else 0) else (if st < 63 then 0 else (if st < 64 then 0 else 0)))
  else
  (if st < 67 then (if st < 66 then 0 else 0) else (if st < 68 then 0 else (if st < 69 then 0 else 0))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then 0 else 0) else (if st < 73 then 0 else (if st < 74 then 0 else 0)))
  else
  (if st < 78 then (if st < 76 then 0 else (if st < 77 then 0 else 0)) else (if st < 79 then 0 else (if st < 80 then 0 else 0)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then 0 else 0) else (if st < 84 then 0 else (if st < 85 then 0 else 0)))
  else
  (if st < 88 then (if st < 87 then 0 else 0) else (if st < 89 then 0 else (if st < 90 then 0 else 0))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then 0 else 0) else (if st < 94 then 0 else (if st < 95 then 0 else 0)))
  else
  (if st < 98 then (if st < 97 then 0 else 0) else (if st < 99 then 0 else (if st < 100 then 0 else 0)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then 0 else 0) else (if st < 104 then 0 else (if st < 105 then 0 else 0)))
  else
  (if st < 108 then (if st < 107 then 0 else 0) else (if st < 109 then 0 else (if st < 110 then 0 else 0))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then 0 else 0) else (if st < 114 then 0 else (if st < 115 then 0 else 0)))
  else
  (if st < 118 then (if st < 117 then 0 else 0) else (if st < 119 then 0 else (if st < 120 then 0 else 0))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then 0 else 0) else (if st < 124 then 0 else (if st < 125 then 0 else 0)))
  else
  (if st < 128 then (if st < 127 then 0 else 0) else (if st < 129 then 0 else (if st < 130 then 0 else 0))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then 0 else 0) else (if st < 134 then 0 else (if st < 135 then 0 else 0)))
  else
  (if st < 138 then (if st < 137 then 0 else 0) else (if st < 139 then 0 else (if st < 140 then 0 else 0)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then 0 else 0) else (if st < 144 then 0 else (if st < 145 then 0 else 0)))
  else
  (if st < 148 then (if st < 147 then 0 else 0) else (if st < 149 then 0 else (if st < 150 then 0 else 0))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then 0 else 0) else (if st < 154 then 0 else (if st < 155 then 0 else 0)))
  else
  (if st < 159 then (if st < 157 then 0 else (if st < 158 then 0 else 0)) else (if st < 160 then 0 else (if st < 161 then 0 else 0))))))))

def callCallP1Hint (st : ℕ) : ℕ :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then 0 else 0) else (if st < 3 then 0 else (if st < 4 then 0 else 0)))
  else
  (if st < 7 then (if st < 6 then 6 else 0) else (if st < 8 then 0 else (if st < 9 then 0 else 0))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then 0 else 0) else (if st < 13 then 0 else (if st < 14 then 0 else 0)))
  else
  (if st < 17 then (if st < 16 then 0 else 0) else (if st < 18 then 0 else (if st < 19 then 0 else 0)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then 0 else 0) else (if st < 23 then 0 else (if st < 24 then 0 else 0)))
  else
  (if st < 27 then (if st < 26 then 0 else 0) else (if st < 28 then 0 else (if st < 29 then 0 else 0))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then 0 else 0) else (if st < 33 then 0 else (if st < 34 then 0 else 0)))
  else
  (if st < 37 then (if st < 36 then 0 else 0) else (if st < 38 then 0 else (if st < 39 then 0 else 0))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then 42 else 0) else (if st < 43 then 0 else (if st < 44 then 0 else 0)))
  else
  (if st < 47 then (if st < 46 then 0 else 0) else (if st < 48 then 0 else (if st < 49 then 0 else 0))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then 0 else 0) else (if st < 53 then 0 else (if st < 54 then 0 else 0)))
  else
  (if st < 57 then (if st < 56 then 0 else 0) else (if st < 58 then 0 else (if st < 59 then 0 else 0)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then 0 else 0) else (if st < 63 then 0 else (if st < 64 then 0 else 0)))
  else
  (if st < 67 then (if st < 66 then 0 else 0) else (if st < 68 then 0 else (if st < 69 then 0 else 0))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then 0 else 0) else (if st < 73 then 0 else (if st < 74 then 0 else 0)))
  else
  (if st < 78 then (if st < 76 then 0 else (if st < 77 then 0 else 0)) else (if st < 79 then 0 else (if st < 80 then 0 else 0)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then 0 else 0) else (if st < 84 then 0 else (if st < 85 then 0 else 0)))
  else
  (if st < 88 then (if st < 87 then 0 else 0) else (if st < 89 then 94 else (if st < 90 then 0 else 0))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then 0 else 0) else (if st < 94 then 0 else (if st < 95 then 0 else 0)))
  else
  (if st < 98 then (if st < 97 then 0 else 0) else (if st < 99 then 0 else (if st < 100 then 0 else 0)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then 0 else 0) else (if st < 104 then 0 else (if st < 105 then 0 else 0)))
  else
  (if st < 108 then (if st < 107 then 0 else 0) else (if st < 109 then 0 else (if st < 110 then 0 else 0))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then 0 else 0) else (if st < 114 then 0 else (if st < 115 then 120 else 0)))
  else
  (if st < 118 then (if st < 117 then 0 else 0) else (if st < 119 then 0 else (if st < 120 then 0 else 0))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then 0 else 0) else (if st < 124 then 0 else (if st < 125 then 0 else 0)))
  else
  (if st < 128 then (if st < 127 then 0 else 0) else (if st < 129 then 0 else (if st < 130 then 0 else 0))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then 0 else 0) else (if st < 134 then 0 else (if st < 135 then 135 else 0)))
  else
  (if st < 138 then (if st < 137 then 0 else 0) else (if st < 139 then 0 else (if st < 140 then 0 else 0)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then 0 else 0) else (if st < 144 then 0 else (if st < 145 then 0 else 0)))
  else
  (if st < 148 then (if st < 147 then 0 else 0) else (if st < 149 then 0 else (if st < 150 then 0 else 0))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then 0 else 0) else (if st < 154 then 0 else (if st < 155 then 0 else 0)))
  else
  (if st < 159 then (if st < 157 then 0 else (if st < 158 then 0 else 0)) else (if st < 160 then 0 else (if st < 161 then 0 else 0))))))))

def callCallP2Hint (st : ℕ) : ℕ :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then 0 else 0) else (if st < 3 then 0 else (if st < 4 then 0 else 0)))
  else
  (if st < 7 then (if st < 6 then 0 else 0) else (if st < 8 then 0 else (if st < 9 then 0 else 0))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then 0 else 0) else (if st < 13 then 0 else (if st < 14 then 0 else 0)))
  else
  (if st < 17 then (if st < 16 then 0 else 0) else (if st < 18 then 0 else (if st < 19 then 0 else 0)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then 0 else 0) else (if st < 23 then 0 else (if st < 24 then 0 else 26)))
  else
  (if st < 27 then (if st < 26 then 27 else 0) else (if st < 28 then 0 else (if st < 29 then 0 else 0))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then 0 else 0) else (if st < 33 then 0 else (if st < 34 then 0 else 0)))
  else
  (if st < 37 then (if st < 36 then 0 else 0) else (if st < 38 then 0 else (if st < 39 then 0 else 0))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then 0 else 0) else (if st < 43 then 0 else (if st < 44 then 0 else 0)))
  else
  (if st < 47 then (if st < 46 then 0 else 0) else (if st < 48 then 0 else (if st < 49 then 0 else 0))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then 0 else 0) else (if st < 53 then 0 else (if st < 54 then 0 else 0)))
  else
  (if st < 57 then (if st < 56 then 0 else 0) else (if st < 58 then 0 else (if st < 59 then 0 else 0)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then 0 else 0) else (if st < 63 then 0 else (if st < 64 then 0 else 0)))
  else
  (if st < 67 then (if st < 66 then 0 else 0) else (if st < 68 then 0 else (if st < 69 then 0 else 0))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then 0 else 0) else (if st < 73 then 0 else (if st < 74 then 0 else 0)))
  else
  (if st < 78 then (if st < 76 then 0 else (if st < 77 then 0 else 0)) else (if st < 79 then 0 else (if st < 80 then 0 else 0)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then 0 else 0) else (if st < 84 then 0 else (if st < 85 then 0 else 0)))
  else
  (if st < 88 then (if st < 87 then 0 else 0) else (if st < 89 then 0 else (if st < 90 then 0 else 0))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then 0 else 0) else (if st < 94 then 0 else (if st < 95 then 0 else 0)))
  else
  (if st < 98 then (if st < 97 then 0 else 0) else (if st < 99 then 0 else (if st < 100 then 0 else 0)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then 0 else 0) else (if st < 104 then 0 else (if st < 105 then 0 else 0)))
  else
  (if st < 108 then (if st < 107 then 0 else 0) else (if st < 109 then 0 else (if st < 110 then 0 else 0))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then 0 else 0) else (if st < 114 then 0 else (if st < 115 then 0 else 0)))
  else
  (if st < 118 then (if st < 117 then 0 else 0) else (if st < 119 then 0 else (if st < 120 then 0 else 0))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then 0 else 0) else (if st < 124 then 0 else (if st < 125 then 0 else 0)))
  else
  (if st < 128 then (if st < 127 then 0 else 0) else (if st < 129 then 0 else (if st < 130 then 0 else 0))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then 0 else 0) else (if st < 134 then 0 else (if st < 135 then 0 else 0)))
  else
  (if st < 138 then (if st < 137 then 0 else 0) else (if st < 139 then 0 else (if st < 140 then 0 else 0)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then 0 else 0) else (if st < 144 then 0 else (if st < 145 then 0 else 0)))
  else
  (if st < 148 then (if st < 147 then 0 else 0) else (if st < 149 then 0 else (if st < 150 then 0 else 0))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then 0 else 0) else (if st < 154 then 0 else (if st < 155 then 0 else 0)))
  else
  (if st < 159 then (if st < 157 then 158 else (if st < 158 then 159 else 0)) else (if st < 160 then 0 else (if st < 161 then 0 else 0))))))))

def callExitBHint (st : ℕ) : ℕ :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then 0 else 0) else (if st < 3 then 0 else (if st < 4 then 0 else 0)))
  else
  (if st < 7 then (if st < 6 then 0 else 0) else (if st < 8 then 0 else (if st < 9 then 0 else 0))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then 0 else 0) else (if st < 13 then 0 else (if st < 14 then 0 else 0)))
  else
  (if st < 17 then (if st < 16 then 0 else 0) else (if st < 18 then 0 else (if st < 19 then 0 else 0)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then 0 else 0) else (if st < 23 then 0 else (if st < 24 then 0 else 0)))
  else
  (if st < 27 then (if st < 26 then 0 else 0) else (if st < 28 then 0 else (if st < 29 then 0 else 0))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then 0 else 0) else (if st < 33 then 0 else (if st < 34 then 0 else 0)))
  else
  (if st < 37 then (if st < 36 then 0 else 0) else (if st < 38 then 0 else (if st < 39 then 0 else 0))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then 0 else 43) else (if st < 43 then 0 else (if st < 44 then 0 else 0)))
  else
  (if st < 47 then (if st < 46 then 0 else 0) else (if st < 48 then 0 else (if st < 49 then 0 else 0))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then 0 else 0) else (if st < 53 then 0 else (if st < 54 then 0 else 0)))
  else
  (if st < 57 then (if st < 56 then 0 else 0) else (if st < 58 then 0 else (if st < 59 then 0 else 0)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then 0 else 0) else (if st < 63 then 0 else (if st < 64 then 0 else 0)))
  else
  (if st < 67 then (if st < 66 then 0 else 0) else (if st < 68 then 0 else (if st < 69 then 0 else 0))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then 0 else 0) else (if st < 73 then 0 else (if st < 74 then 0 else 0)))
  else
  (if st < 78 then (if st < 76 then 0 else (if st < 77 then 0 else 0)) else (if st < 79 then 0 else (if st < 80 then 0 else 0)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then 0 else 0) else (if st < 84 then 0 else (if st < 85 then 0 else 0)))
  else
  (if st < 88 then (if st < 87 then 0 else 0) else (if st < 89 then 0 else (if st < 90 then 0 else 0))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then 0 else 0) else (if st < 94 then 0 else (if st < 95 then 0 else 0)))
  else
  (if st < 98 then (if st < 97 then 0 else 0) else (if st < 99 then 0 else (if st < 100 then 0 else 0)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then 0 else 0) else (if st < 104 then 0 else (if st < 105 then 0 else 0)))
  else
  (if st < 108 then (if st < 107 then 0 else 0) else (if st < 109 then 0 else (if st < 110 then 0 else 0))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then 0 else 0) else (if st < 114 then 0 else (if st < 115 then 0 else 0)))
  else
  (if st < 118 then (if st < 117 then 0 else 0) else (if st < 119 then 0 else (if st < 120 then 0 else 0))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then 0 else 0) else (if st < 124 then 0 else (if st < 125 then 0 else 0)))
  else
  (if st < 128 then (if st < 127 then 0 else 0) else (if st < 129 then 0 else (if st < 130 then 0 else 0))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then 0 else 0) else (if st < 134 then 0 else (if st < 135 then 0 else 0)))
  else
  (if st < 138 then (if st < 137 then 0 else 0) else (if st < 139 then 0 else (if st < 140 then 0 else 0)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then 0 else 0) else (if st < 144 then 0 else (if st < 145 then 0 else 0)))
  else
  (if st < 148 then (if st < 147 then 0 else 0) else (if st < 149 then 0 else (if st < 150 then 0 else 0))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then 0 else 0) else (if st < 154 then 0 else (if st < 155 then 0 else 0)))
  else
  (if st < 159 then (if st < 157 then 0 else (if st < 158 then 0 else 0)) else (if st < 160 then 0 else (if st < 161 then 0 else 0))))))))

def callFinishT4Hint (st : ℕ) : ℕ :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then 0 else 0) else (if st < 3 then 0 else (if st < 4 then 0 else 0)))
  else
  (if st < 7 then (if st < 6 then 0 else 0) else (if st < 8 then 0 else (if st < 9 then 0 else 0))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then 0 else 0) else (if st < 13 then 0 else (if st < 14 then 0 else 0)))
  else
  (if st < 17 then (if st < 16 then 0 else 0) else (if st < 18 then 0 else (if st < 19 then 0 else 0)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then 0 else 0) else (if st < 23 then 0 else (if st < 24 then 0 else 0)))
  else
  (if st < 27 then (if st < 26 then 0 else 0) else (if st < 28 then 0 else (if st < 29 then 0 else 0))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then 0 else 0) else (if st < 33 then 0 else (if st < 34 then 0 else 0)))
  else
  (if st < 37 then (if st < 36 then 0 else 0) else (if st < 38 then 0 else (if st < 39 then 0 else 0))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then 0 else 0) else (if st < 43 then 0 else (if st < 44 then 0 else 0)))
  else
  (if st < 47 then (if st < 46 then 0 else 0) else (if st < 48 then 0 else (if st < 49 then 0 else 0))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then 0 else 0) else (if st < 53 then 0 else (if st < 54 then 0 else 0)))
  else
  (if st < 57 then (if st < 56 then 0 else 0) else (if st < 58 then 0 else (if st < 59 then 0 else 0)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then 0 else 0) else (if st < 63 then 0 else (if st < 64 then 0 else 0)))
  else
  (if st < 67 then (if st < 66 then 0 else 0) else (if st < 68 then 0 else (if st < 69 then 73 else 0))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then 0 else 76) else (if st < 73 then 0 else (if st < 74 then 0 else 0)))
  else
  (if st < 78 then (if st < 76 then 0 else (if st < 77 then 0 else 0)) else (if st < 79 then 0 else (if st < 80 then 0 else 0)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then 0 else 0) else (if st < 84 then 0 else (if st < 85 then 0 else 0)))
  else
  (if st < 88 then (if st < 87 then 0 else 0) else (if st < 89 then 0 else (if st < 90 then 0 else 0))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then 0 else 98) else (if st < 94 then 0 else (if st < 95 then 0 else 0)))
  else
  (if st < 98 then (if st < 97 then 0 else 0) else (if st < 99 then 0 else (if st < 100 then 0 else 0)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then 0 else 0) else (if st < 104 then 0 else (if st < 105 then 0 else 110)))
  else
  (if st < 108 then (if st < 107 then 0 else 0) else (if st < 109 then 0 else (if st < 110 then 0 else 0))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then 0 else 0) else (if st < 114 then 0 else (if st < 115 then 0 else 0)))
  else
  (if st < 118 then (if st < 117 then 0 else 0) else (if st < 119 then 0 else (if st < 120 then 0 else 0))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then 0 else 0) else (if st < 124 then 0 else (if st < 125 then 0 else 0)))
  else
  (if st < 128 then (if st < 127 then 0 else 0) else (if st < 129 then 0 else (if st < 130 then 0 else 0))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then 0 else 0) else (if st < 134 then 0 else (if st < 135 then 0 else 0)))
  else
  (if st < 138 then (if st < 137 then 0 else 0) else (if st < 139 then 0 else (if st < 140 then 0 else 0)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then 0 else 0) else (if st < 144 then 0 else (if st < 145 then 0 else 0)))
  else
  (if st < 148 then (if st < 147 then 0 else 0) else (if st < 149 then 0 else (if st < 150 then 0 else 0))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then 0 else 0) else (if st < 154 then 0 else (if st < 155 then 0 else 0)))
  else
  (if st < 159 then (if st < 157 then 0 else (if st < 158 then 0 else 0)) else (if st < 160 then 0 else (if st < 161 then 0 else 0))))))))

def callIntHint (st : ℕ) (w : CallLogicV) : ℕ :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then 0 else (match w with | .A => 2 | _ => 0)) else (if st < 3 then (match w with | .g => 3 | _ => 0) else (if st < 4 then (match w with | .e0 => 4 | _ => 0) else (match w with | .e2 => 5 | _ => 0))))
  else
  (if st < 7 then (if st < 6 then 0 else 0) else (if st < 8 then (match w with | .O => 8 | _ => 0) else (if st < 9 then (match w with | .x0 => 9 | _ => 0) else (match w with | .g_hi => 10 | .b_hi => 11 | _ => 0)))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then (match w with | .r0 => 12 | _ => 0) else (match w with | .b_r => 13 | .t0 => 14 | _ => 0)) else (if st < 13 then (match w with | .q0 => 15 | _ => 0) else (if st < 14 then (match w with | .b_m0 => 16 | _ => 0) else (match w with | .g => 17 | _ => 0))))
  else
  (if st < 17 then (if st < 16 then (match w with | .b_m0 => 18 | _ => 0) else (match w with | .s0 => 19 | _ => 0)) else (if st < 18 then (match w with | .b => 20 | _ => 0) else (if st < 19 then (match w with | .s0 => 21 | _ => 0) else (match w with | .e1 => 22 | _ => 0))))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then (match w with | .t1 => 9 | _ => 0) else (match w with | .e1 => 23 | _ => 0)) else (if st < 23 then (match w with | .E => 24 | _ => 0) else (if st < 24 then (match w with | .E => 25 | _ => 0) else 0)))
  else
  (if st < 27 then (if st < 26 then 0 else 0) else (if st < 28 then 0 else (if st < 29 then (match w with | .o0 => 30 | _ => 0) else (match w with | .o0 => 31 | _ => 0)))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then (match w with | .b => 32 | _ => 0) else (match w with | .g => 33 | _ => 0)) else (if st < 33 then (match w with | .b_r2 => 34 | _ => 0) else (if st < 34 then 0 else (match w with | .b_r => 35 | .b_r1 => 36 | _ => 0))))
  else
  (if st < 37 then (if st < 36 then (match w with | .b_r3 => 32 | _ => 0) else (match w with | .b_m1 => 37 | _ => 0)) else (if st < 38 then (match w with | .s1 => 38 | .u0 => 39 | _ => 0) else (if st < 39 then (match w with | .e2 => 40 | _ => 0) else (match w with | .s2 => 41 | _ => 0)))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then 0 else 0) else (if st < 43 then 0 else (if st < 44 then 0 else (match w with | .O => 46 | _ => 0))))
  else
  (if st < 47 then (if st < 46 then (match w with | .x0 => 47 | _ => 0) else 0) else (if st < 48 then (match w with | .t0 => 48 | _ => 0) else (if st < 49 then (match w with | .g => 49 | _ => 0) else (match w with | .b => 50 | _ => 0)))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then (match w with | .t1 => 51 | _ => 0) else (match w with | .g_hi => 52 | .b_hi => 47 | _ => 0)) else (if st < 53 then (match w with | .r0 => 53 | _ => 0) else (if st < 54 then (match w with | .q0 => 54 | _ => 0) else (match w with | .b_r3 => 55 | .b_m0 => 56 | _ => 0))))
  else
  (if st < 57 then (if st < 56 then (match w with | .q1 => 57 | .b_m0 => 58 | _ => 0) else (match w with | .s0 => 59 | _ => 0)) else (if st < 58 then (match w with | .b_r => 60 | .b_r1 => 54 | _ => 0) else (if st < 59 then (match w with | .s0 => 61 | _ => 0) else (match w with | .e0 => 62 | .u1 => 63 | _ => 0))))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then (match w with | .b_r3 => 64 | _ => 0) else (match w with | .e0 => 65 | .u1 => 66 | _ => 0)) else (if st < 63 then (match w with | .r1 => 67 | _ => 0) else (if st < 64 then (match w with | .B => 68 | _ => 0) else (match w with | .b_r1 => 69 | .b_r2 => 57 | _ => 0))))
  else
  (if st < 67 then (if st < 66 then (match w with | .r1 => 70 | _ => 0) else (match w with | .B => 71 | _ => 0)) else (if st < 68 then (match w with | .q1 => 72 | _ => 0) else (if st < 69 then 0 else (match w with | .b_m0 => 74 | _ => 0)))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then (match w with | .q1 => 75 | _ => 0) else 0) else (if st < 73 then (match w with | .b_m1 => 77 | _ => 0) else (if st < 74 then 0 else (match w with | .s0 => 79 | _ => 0))))
  else
  (if st < 78 then (if st < 76 then (match w with | .b_r => 80 | .b_r1 => 72 | _ => 0) else (if st < 77 then 0 else (match w with | .s1 => 82 | .u0 => 52 | _ => 0))) else (if st < 79 then (match w with | .A => 83 | _ => 0) else (if st < 80 then (match w with | .e0 => 84 | .u1 => 85 | _ => 0) else (match w with | .b_r3 => 86 | _ => 0))))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then (match w with | .A => 87 | _ => 0) else (match w with | .e2 => 88 | .u0 => 89 | _ => 0)) else (if st < 84 then (match w with | .g => 90 | _ => 0) else (if st < 85 then (match w with | .r1 => 91 | _ => 0) else (match w with | .B => 92 | _ => 0))))
  else
  (if st < 88 then (if st < 87 then (match w with | .b_r2 => 75 | _ => 0) else (match w with | .g => 93 | _ => 0)) else (if st < 89 then 0 else (if st < 90 then (match w with | .e1 => 95 | .r0 => 96 | _ => 0) else 0))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then (match w with | .q1 => 97 | _ => 0) else 0) else (if st < 94 then 0 else (if st < 95 then 0 else (match w with | .e0 => 82 | .u1 => 100 | _ => 0))))
  else
  (if st < 98 then (if st < 97 then (match w with | .q0 => 101 | _ => 0) else (match w with | .b_m1 => 102 | _ => 0)) else (if st < 99 then 0 else (if st < 100 then (match w with | .O => 104 | _ => 0) else (match w with | .B => 105 | _ => 0))))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then (match w with | .b_r3 => 106 | .b_m0 => 107 | _ => 0) else (match w with | .s1 => 108 | .u0 => 109 | _ => 0)) else (if st < 104 then (match w with | .A => 31 | _ => 0) else (if st < 105 then 0 else 0)))
  else
  (if st < 108 then (if st < 107 then (match w with | .q1 => 111 | .b_m0 => 112 | _ => 0) else (match w with | .s0 => 113 | _ => 0)) else (if st < 109 then (match w with | .e2 => 114 | .u0 => 115 | _ => 0) else (if st < 110 then (match w with | .r0 => 116 | _ => 0) else 0))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then (match w with | .b_r => 118 | .b_r1 => 101 | _ => 0) else (match w with | .s0 => 119 | _ => 0)) else (if st < 114 then (match w with | .e1 => 59 | _ => 0) else (if st < 115 then 0 else (match w with | .e1 => 121 | .r0 => 122 | _ => 0))))
  else
  (if st < 118 then (if st < 117 then (match w with | .q0 => 69 | _ => 0) else (match w with | .A => 123 | _ => 0)) else (if st < 119 then (match w with | .b_r3 => 124 | _ => 0) else (if st < 120 then (match w with | .e1 => 61 | _ => 0) else 0))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then (match w with | .e0 => 108 | .u1 => 126 | _ => 0) else (match w with | .q0 => 127 | _ => 0)) else (if st < 124 then (match w with | .g => 128 | _ => 0) else (if st < 125 then (match w with | .b_r1 => 127 | .b_r2 => 111 | _ => 0) else (match w with | .O => 129 | _ => 0))))
  else
  (if st < 128 then (if st < 127 then (match w with | .B => 130 | _ => 0) else (match w with | .b_m0 => 131 | _ => 0)) else (if st < 129 then (match w with | .e0 => 132 | _ => 0) else (if st < 130 then 0 else 0))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then (match w with | .s0 => 133 | _ => 0) else (match w with | .e2 => 134 | _ => 0)) else (if st < 134 then (match w with | .e1 => 79 | _ => 0) else (if st < 135 then 0 else 0)))
  else
  (if st < 138 then (if st < 137 then (match w with | .O => 137 | _ => 0) else (match w with | .x0 => 138 | _ => 0)) else (if st < 139 then (match w with | .g_hi => 139 | .b_hi => 140 | _ => 0) else (if st < 140 then (match w with | .r0 => 141 | _ => 0) else (match w with | .t0 => 142 | _ => 0))))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then (match w with | .q0 => 143 | _ => 0) else (match w with | .g => 144 | _ => 0)) else (if st < 144 then (match w with | .b_r3 => 145 | .b_m0 => 146 | _ => 0) else (if st < 145 then (match w with | .b => 147 | _ => 0) else (match w with | .q1 => 148 | .b_m0 => 149 | _ => 0))))
  else
  (if st < 148 then (if st < 147 then (match w with | .s0 => 150 | _ => 0) else (match w with | .t1 => 138 | _ => 0)) else (if st < 149 then (match w with | .b_r => 151 | .b_r1 => 143 | _ => 0) else (if st < 150 then (match w with | .s0 => 152 | _ => 0) else (match w with | .e1 => 153 | _ => 0)))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then (match w with | .b_r3 => 154 | _ => 0) else (match w with | .e1 => 155 | _ => 0)) else (if st < 154 then (match w with | .E => 156 | _ => 0) else (if st < 155 then (match w with | .b_r1 => 15 | .b_r2 => 148 | _ => 0) else (match w with | .E => 157 | _ => 0))))
  else
  (if st < 159 then (if st < 157 then 0 else (if st < 158 then 0 else 0)) else (if st < 160 then 0 else (if st < 161 then (match w with | .o0 => 83 | _ => 0) else (match w with | .o0 => 87 | _ => 0)))))))))

def callMoveHint (st : ℕ) : CallMoveWit :=
  (if st < 81 then
  (if st < 40 then
  (if st < 20 then
  (if st < 10 then
  (if st < 5 then
  (if st < 2 then (if st < 1 then .so else .logic .A) else (if st < 3 then .logic .g else (if st < 4 then .logic .e0 else .logic .e2)))
  else
  (if st < 7 then (if st < 6 then .so else .so) else (if st < 8 then .logic .O else (if st < 9 then .logic .x0 else .logic .g_hi))))
  else
  (if st < 15 then
  (if st < 12 then (if st < 11 then .logic .r0 else .logic .b_r) else (if st < 13 then .logic .q0 else (if st < 14 then .logic .b_m0 else .logic .g)))
  else
  (if st < 17 then (if st < 16 then .logic .b_m0 else .logic .s0) else (if st < 18 then .logic .b else (if st < 19 then .logic .s0 else .logic .e1)))))
  else
  (if st < 30 then
  (if st < 25 then
  (if st < 22 then (if st < 21 then .logic .t1 else .logic .e1) else (if st < 23 then .logic .E else (if st < 24 then .logic .E else .so)))
  else
  (if st < 27 then (if st < 26 then .so else .so) else (if st < 28 then .so else (if st < 29 then .logic .o0 else .logic .o0))))
  else
  (if st < 35 then
  (if st < 32 then (if st < 31 then .logic .b else .logic .g) else (if st < 33 then .logic .b_r2 else (if st < 34 then .sg else .logic .b_r)))
  else
  (if st < 37 then (if st < 36 then .logic .b_r3 else .logic .b_m1) else (if st < 38 then .logic .s1 else (if st < 39 then .logic .e2 else .logic .s2))))))
  else
  (if st < 60 then
  (if st < 50 then
  (if st < 45 then
  (if st < 42 then (if st < 41 then .so else .so) else (if st < 43 then .so else (if st < 44 then .so else .logic .O)))
  else
  (if st < 47 then (if st < 46 then .logic .x0 else .so) else (if st < 48 then .logic .t0 else (if st < 49 then .logic .g else .logic .b))))
  else
  (if st < 55 then
  (if st < 52 then (if st < 51 then .logic .t1 else .logic .g_hi) else (if st < 53 then .logic .r0 else (if st < 54 then .logic .q0 else .logic .b_r3)))
  else
  (if st < 57 then (if st < 56 then .logic .q1 else .logic .s0) else (if st < 58 then .logic .b_r else (if st < 59 then .logic .s0 else .logic .e0)))))
  else
  (if st < 70 then
  (if st < 65 then
  (if st < 62 then (if st < 61 then .logic .b_r3 else .logic .e0) else (if st < 63 then .logic .r1 else (if st < 64 then .logic .B else .logic .b_r1)))
  else
  (if st < 67 then (if st < 66 then .logic .r1 else .logic .B) else (if st < 68 then .logic .q1 else (if st < 69 then .so else .logic .b_m0))))
  else
  (if st < 75 then
  (if st < 72 then (if st < 71 then .logic .q1 else .so) else (if st < 73 then .logic .b_m1 else (if st < 74 then .so else .logic .s0)))
  else
  (if st < 78 then (if st < 76 then .logic .b_r else (if st < 77 then .so else .logic .s1)) else (if st < 79 then .logic .A else (if st < 80 then .logic .e0 else .logic .b_r3)))))))
  else
  (if st < 121 then
  (if st < 101 then
  (if st < 91 then
  (if st < 86 then
  (if st < 83 then (if st < 82 then .logic .A else .logic .e2) else (if st < 84 then .logic .g else (if st < 85 then .logic .r1 else .logic .B)))
  else
  (if st < 88 then (if st < 87 then .logic .b_r2 else .logic .g) else (if st < 89 then .so else (if st < 90 then .logic .e1 else .sg))))
  else
  (if st < 96 then
  (if st < 93 then (if st < 92 then .logic .q1 else .so) else (if st < 94 then .sg else (if st < 95 then .so else .logic .e0)))
  else
  (if st < 98 then (if st < 97 then .logic .q0 else .logic .b_m1) else (if st < 99 then .so else (if st < 100 then .logic .O else .logic .B)))))
  else
  (if st < 111 then
  (if st < 106 then
  (if st < 103 then (if st < 102 then .logic .b_r3 else .logic .s1) else (if st < 104 then .logic .A else (if st < 105 then .so else .so)))
  else
  (if st < 108 then (if st < 107 then .logic .q1 else .logic .s0) else (if st < 109 then .logic .e2 else (if st < 110 then .logic .r0 else .so))))
  else
  (if st < 116 then
  (if st < 113 then (if st < 112 then .logic .b_r else .logic .s0) else (if st < 114 then .logic .e1 else (if st < 115 then .so else .logic .e1)))
  else
  (if st < 118 then (if st < 117 then .logic .q0 else .logic .A) else (if st < 119 then .logic .b_r3 else (if st < 120 then .logic .e1 else .so))))))
  else
  (if st < 141 then
  (if st < 131 then
  (if st < 126 then
  (if st < 123 then (if st < 122 then .logic .e0 else .logic .q0) else (if st < 124 then .logic .g else (if st < 125 then .logic .b_r1 else .logic .O)))
  else
  (if st < 128 then (if st < 127 then .logic .B else .logic .b_m0) else (if st < 129 then .logic .e0 else (if st < 130 then .so else .so))))
  else
  (if st < 136 then
  (if st < 133 then (if st < 132 then .logic .s0 else .logic .e2) else (if st < 134 then .logic .e1 else (if st < 135 then .so else .so)))
  else
  (if st < 138 then (if st < 137 then .logic .O else .logic .x0) else (if st < 139 then .logic .g_hi else (if st < 140 then .logic .r0 else .logic .t0)))))
  else
  (if st < 151 then
  (if st < 146 then
  (if st < 143 then (if st < 142 then .logic .q0 else .logic .g) else (if st < 144 then .logic .b_r3 else (if st < 145 then .logic .b else .logic .q1)))
  else
  (if st < 148 then (if st < 147 then .logic .s0 else .logic .t1) else (if st < 149 then .logic .b_r else (if st < 150 then .logic .s0 else .logic .e1))))
  else
  (if st < 156 then
  (if st < 153 then (if st < 152 then .logic .b_r3 else .logic .e1) else (if st < 154 then .logic .E else (if st < 155 then .logic .b_r1 else .logic .E)))
  else
  (if st < 159 then (if st < 157 then .so else (if st < 158 then .so else .so)) else (if st < 160 then .so else (if st < 161 then .logic .o0 else .logic .o0))))))))


/-! ### Boolean checkers verified by kernel `decide` in small chunks -/

def checkCallState (st : ℕ) : Bool :=
  let ph := callPhase st
  let cs := callCalleeStat st
  let tk := callTok st
  -- 1. Basic symmetry + self-match iff token + phase invariants
  allCallLogic.all (fun u =>
    let mu := callMate st u
    (match mu with | .logic v => callMate st v == .logic u | .port _ => true) &&
    ((mu == .logic u) == (tk == some (.logic u)))) &&
  (match ph with
   | .idleClean | .idleDirty =>
       tk == none && cs == .quiet &&
       callMate st .x0 != .logic .g && callMate st .O == .logic .o0 &&
       callMate st .A == .logic .x0 && callMate st .B != .port .ret &&
       callMate st .E != .port .mEnt && callMate st .O != .port .mOut
   | .liveReturned =>
       tk == none && cs == .quiet &&
       callMate st .x0 != .logic .g && callMate st .O == .logic .o0 &&
       callMate st .A == .port .caller && callMate st .B == .port .ret &&
       callMate st .E != .port .mEnt && callMate st .O != .port .mOut
   | .liveWaitP1 | .deadWaitP1 =>
       tk == none && cs == .inP1 &&
       callMate st .E == .port .mEnt && callMate st .O == .logic .o0
   | .liveWaitP2 | .deadWaitP2 =>
       tk == none && cs == .inP2 &&
       callMate st .O == .port .mOut && callMate st .E != .port .mEnt
   | .liveUnwind =>
       tk.isSome && cs == .quiet &&
       (if tk == some (.port .ret) then callMate st .B != .port .ret else callMate st .B == .port .ret) &&
       callMate st .A != .port .caller &&
       callMate st .E != .port .mEnt && callMate st .O != .port .mOut
   | .livePreP1 | .livePreP2 | .livePostP2 | .deadInside =>
       tk.isSome) &&
  -- 2. Boundary transitions
  (match ph with
   | .idleClean =>
       let st' := callEnterHint st
       st' < 162 && callPhase st' == .livePreP1 && callCalleeStat st' == .quiet &&
       callTok st' == some (.port .caller) &&
       allCallLogic.all (fun u => callMate st' u == callMate st u)
   | .idleDirty =>
       let st' := callEnterHint st
       st' < 162 && callPhase st' == .deadInside && callCalleeStat st' == .quiet &&
       callTok st' == some (.port .caller) &&
       allCallLogic.all (fun u => callMate st' u == callMate st u)
   | _ => true) &&
  (match ph with
   | .liveWaitP1 =>
       let st' := callRetP1Hint st
       st' < 162 && callPhase st' == .livePreP2 && callCalleeStat st' == .returned &&
       callTok st' == some (.port .mOut) &&
       allCallLogic.all (fun u => callMate st' u == callMate st u)
   | .deadWaitP1 =>
       let st' := callRetP1Hint st
       st' < 162 && callPhase st' == .deadInside && callCalleeStat st' == .returned &&
       callTok st' == some (.port .mOut) &&
       allCallLogic.all (fun u => callMate st' u == callMate st u)
   | _ => true) &&
  (match ph with
   | .liveWaitP2 =>
       let st' := callRetP2Hint st
       st' < 162 && callPhase st' == .livePostP2 && callCalleeStat st' == .quiet &&
       callTok st' == some (.logic .O) &&
       allCallLogic.all (fun u => callMate st' u == (if u == .O then .logic .O else callMate st u))
   | .deadWaitP2 =>
       let st' := callRetP2Hint st
       st' < 162 && callPhase st' == .deadInside && callCalleeStat st' == .quiet &&
       callTok st' == some (.logic .O) &&
       allCallLogic.all (fun u => callMate st' u == (if u == .O then .logic .O else callMate st u))
   | _ => true) &&
  (if ph == .liveReturned then
       let st' := callUnwindHint st
       st' < 162 && callPhase st' == .liveUnwind && callCalleeStat st' == .quiet &&
       callTok st' == some (.logic .A) &&
       allCallLogic.all (fun u => callMate st' u == (if u == .A then .logic .A else callMate st u))
   else true) &&
  (if tk == some (.logic .E) then
       let st' := callCallP1Hint st
       st' < 162 && cs == .quiet &&
       ((ph == .livePreP1 && callPhase st' == .liveWaitP1) ||
        (ph == .deadInside && callPhase st' == .deadWaitP1)) &&
       callCalleeStat st' == .inP1 && callTok st' == none &&
       allCallLogic.all (fun u => callMate st' u == (if u == .E then .port .mEnt else callMate st u))
   else true) &&
  (if tk == some (.port .mEnt) then
       let st' := callCallP2Hint st
       st' < 162 && cs == .returned &&
       ((ph == .livePreP2 && callPhase st' == .liveWaitP2) ||
        (ph == .deadInside && callPhase st' == .deadWaitP2)) &&
       callCalleeStat st' == .inP2 && callTok st' == none &&
       allCallLogic.all (fun u => callMate st' u == callMate st u)
   else true) &&
  (if tk == some (.logic .B) then
       let st' := callExitBHint st
       st' < 162 && cs == .quiet && ph == .livePostP2 &&
       callPhase st' == .liveReturned && callCalleeStat st' == .quiet &&
       callTok st' == none && callMate st .A == .port .caller &&
       allCallLogic.all (fun u => callMate st' u == (if u == .B then .port .ret else callMate st u))
   else true) &&
  (if tk == some (.port .ret) then
       let st' := callFinishT4Hint st
       st' < 162 && cs == .quiet && ph == .liveUnwind &&
       (callPhase st' == .idleClean || callPhase st' == .idleDirty) &&
       callCalleeStat st' == .quiet && callTok st' == none &&
       allCallLogic.all (fun u => callMate st' u == callMate st u)
   else true) &&
  -- 3. Internal step closure (only checks callLogicTargets s, at most 2 vertices).
  (match tk with
   | none => true
   | some (.port .mEnt) => true
   | some (.port .ret) => true
   | some s =>
       (callLogicTargets s).all (fun w =>
         if callLogicWants w (callMate st w) s then
           let st' := callIntHint st w
           let mw := callMate st w
           st' < 162 && (mw != .logic w) &&
           (callTok st' == some mw) &&
           (callCalleeStat st' == cs) &&
           callIntPhaseOk ph (callPhase st') &&
           allCallLogic.all (fun u =>
             let exp :=
               if u == w then s
               else if CallRef.logic u == s then .logic w
               else if CallRef.logic u == mw then .logic u
               else callMate st u
             callMate st' u == exp)
         else true)) &&
  -- 4. No dead end witness
  (match tk with
   | none => true
   | some (.logic .E) => true
   | some (.logic .B) => true
   | some (.port .mEnt) => true
   | some (.port .ret) => true
   | some s =>
       match callMoveHint st with
       | .logic w => callLogicWants w (callMate st w) s
       | .so => s == .logic .o0
       | .sg => s == .logic .g_hi
       | .sr => s == .logic .r1)

def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkCallState lo && checkRange (lo + 1) n

theorem checkRange_spec (lo n : ℕ) (h : checkRange lo n = true) :
    ∀ k, lo ≤ k → k < lo + n → checkCallState k = true := by
  induction n generalizing lo with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases hkeq : k = lo
    · subst hkeq; exact h.1
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

private theorem checkCall_c0 : checkRange 0 9 = true := by decide
private theorem checkCall_c1 : checkRange 9 9 = true := by decide
private theorem checkCall_c2 : checkRange 18 9 = true := by decide
private theorem checkCall_c3 : checkRange 27 9 = true := by decide
private theorem checkCall_c4 : checkRange 36 9 = true := by decide
private theorem checkCall_c5 : checkRange 45 9 = true := by decide
private theorem checkCall_c6 : checkRange 54 9 = true := by decide
private theorem checkCall_c7 : checkRange 63 9 = true := by decide
private theorem checkCall_c8 : checkRange 72 9 = true := by decide
private theorem checkCall_c9 : checkRange 81 9 = true := by decide
private theorem checkCall_c10 : checkRange 90 9 = true := by decide
private theorem checkCall_c11 : checkRange 99 9 = true := by decide
private theorem checkCall_c12 : checkRange 108 9 = true := by decide
private theorem checkCall_c13 : checkRange 117 9 = true := by decide
private theorem checkCall_c14 : checkRange 126 9 = true := by decide
private theorem checkCall_c15 : checkRange 135 9 = true := by decide
private theorem checkCall_c16 : checkRange 144 9 = true := by decide
private theorem checkCall_c17 : checkRange 153 9 = true := by decide

theorem checkCallState_all (st : ℕ) (hst : st < 162) : checkCallState st = true := by
  if h0 : st < 9 then exact checkRange_spec 0 9 checkCall_c0 st (by omega) h0 else
  if h1 : st < 18 then exact checkRange_spec 9 9 checkCall_c1 st (by omega) h1 else
  if h2 : st < 27 then exact checkRange_spec 18 9 checkCall_c2 st (by omega) h2 else
  if h3 : st < 36 then exact checkRange_spec 27 9 checkCall_c3 st (by omega) h3 else
  if h4 : st < 45 then exact checkRange_spec 36 9 checkCall_c4 st (by omega) h4 else
  if h5 : st < 54 then exact checkRange_spec 45 9 checkCall_c5 st (by omega) h5 else
  if h6 : st < 63 then exact checkRange_spec 54 9 checkCall_c6 st (by omega) h6 else
  if h7 : st < 72 then exact checkRange_spec 63 9 checkCall_c7 st (by omega) h7 else
  if h8 : st < 81 then exact checkRange_spec 72 9 checkCall_c8 st (by omega) h8 else
  if h9 : st < 90 then exact checkRange_spec 81 9 checkCall_c9 st (by omega) h9 else
  if h10 : st < 99 then exact checkRange_spec 90 9 checkCall_c10 st (by omega) h10 else
  if h11 : st < 108 then exact checkRange_spec 99 9 checkCall_c11 st (by omega) h11 else
  if h12 : st < 117 then exact checkRange_spec 108 9 checkCall_c12 st (by omega) h12 else
  if h13 : st < 126 then exact checkRange_spec 117 9 checkCall_c13 st (by omega) h13 else
  if h14 : st < 135 then exact checkRange_spec 126 9 checkCall_c14 st (by omega) h14 else
  if h15 : st < 144 then exact checkRange_spec 135 9 checkCall_c15 st (by omega) h15 else
  if h16 : st < 153 then exact checkRange_spec 144 9 checkCall_c16 st (by omega) h16 else
  exact checkRange_spec 153 9 checkCall_c17 st (by omega) hst

theorem callLogicTargets_complete (w : CallLogicV) (cur s : CallRef)
    (hw : callLogicWants w cur s = true) : w ∈ callLogicTargets s := by
  cases w <;> simp only [callLogicWants, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hw <;>
    rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

theorem mem_allCallLogic (u : CallLogicV) : u ∈ allCallLogic := by
  cases u <;> decide

end Roommates.Convergence.ReachQBFLower

