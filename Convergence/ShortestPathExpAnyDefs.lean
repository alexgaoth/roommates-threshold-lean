import Convergence.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-
Definitions for `Convergence.ShortestPathExpAny`: the `m`-bit degree-`(2k + 1)`
trapped counter graph `anyGraph`, preference profile `anyProfile`, degree bound
`anyGraph_degree_le`, matchings `anyStart` and `anyTarget`, single-token step
elimination, and `kStable_single_eq_fin0`. Used by `Convergence.ShortestPathExpAnyDead`
and its downstream modules.
-/
namespace Roommates.Convergence.ShortestPathExpAny

open Roommates Roommates.Convergence

/-- Driver gadget vertices (4 vertices). -/
inductive DrvNode : Type
  | dc | du | dv | dw
  deriving DecidableEq, Repr

/-- Per-bit base counter vertices (12 vertices per bit). -/
inductive BitNode : Type
  | L | p0 | p1 | s0 | r1 | r0 | s1 | c1 | c2 | u | v | w
  deriving DecidableEq, Repr

/-- Top termination vertices (3 vertices). -/
inductive TopNode : Type
  | Lt | fin | fin0
  deriving DecidableEq, Repr

/-- Per-bit edge-splitter identifiers (6 splitters per bit). -/
inductive SplitId : Type
  | L | p0 | p1 | s0 | r1 | r0
  deriving DecidableEq, Repr

/-- Per-bit three-cycle trap identifiers (7 traps per bit). -/
inductive TrapId : Type
  | L | p0 | p1 | s0 | r1 | r0 | w
  deriving DecidableEq, Repr

/-- Vertices of each 4-vertex three-cycle trap. -/
inductive TrapNode : Type
  | td | ta | tb | tc
  deriving DecidableEq, Repr

/-- Core vertices of the `m`-bit degree-`(2k + 1)` trapped counter (`52 * m + 7` vertices). -/
inductive Core (m : ℕ) : Type
  | drv  : DrvNode → Core m
  | bit  : Fin m → BitNode → Core m
  | splt : Fin m → SplitId → Bool → Core m
  | trap : Fin m → TrapId → TrapNode → Core m
  | top  : TopNode → Core m
  deriving DecidableEq, Repr

/-- Full vertex type: core vertices plus private pad pairs `(c, j, b)`. -/
abbrev AnyV (m k : ℕ) : Type := Core m ⊕ (Core m × Fin (k - 1) × Bool)

/-- Lift a splitter identifier to its attached trap identifier. -/
def SplitId.toTrap : SplitId → TrapId
  | .L => .L | .p0 => .p0 | .p1 => .p1 | .s0 => .s0 | .r1 => .r1 | .r0 => .r0

private def drvEquiv : DrvNode ≃ Fin 4 where
  toFun | .dc => 0 | .du => 1 | .dv => 2 | .dw => 3
  invFun | ⟨0, _⟩ => .dc | ⟨1, _⟩ => .du | ⟨2, _⟩ => .dv | ⟨3, _⟩ => .dw
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ⟨n, hn⟩; rcases n with _ | _ | _ | _ | n <;> first | rfl | omega

private def bitEquiv : BitNode ≃ Fin 12 where
  toFun
    | .L => 0 | .p0 => 1 | .p1 => 2 | .s0 => 3 | .r1 => 4 | .r0 => 5
    | .s1 => 6 | .c1 => 7 | .c2 => 8 | .u => 9 | .v => 10 | .w => 11
  invFun
    | ⟨0, _⟩ => .L | ⟨1, _⟩ => .p0 | ⟨2, _⟩ => .p1 | ⟨3, _⟩ => .s0
    | ⟨4, _⟩ => .r1 | ⟨5, _⟩ => .r0 | ⟨6, _⟩ => .s1 | ⟨7, _⟩ => .c1
    | ⟨8, _⟩ => .c2 | ⟨9, _⟩ => .u | ⟨10, _⟩ => .v | ⟨11, _⟩ => .w
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro ⟨n, hn⟩
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

private def topEquiv : TopNode ≃ Fin 3 where
  toFun | .Lt => 0 | .fin => 1 | .fin0 => 2
  invFun | ⟨0, _⟩ => .Lt | ⟨1, _⟩ => .fin | ⟨2, _⟩ => .fin0
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ⟨n, hn⟩; rcases n with _ | _ | _ | n <;> first | rfl | omega

private def splitEquiv : SplitId ≃ Fin 6 where
  toFun | .L => 0 | .p0 => 1 | .p1 => 2 | .s0 => 3 | .r1 => 4 | .r0 => 5
  invFun
    | ⟨0, _⟩ => .L | ⟨1, _⟩ => .p0 | ⟨2, _⟩ => .p1
    | ⟨3, _⟩ => .s0 | ⟨4, _⟩ => .r1 | ⟨5, _⟩ => .r0
  left_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro ⟨n, hn⟩; rcases n with _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

private def trapEquiv : TrapId ≃ Fin 7 where
  toFun | .L => 0 | .p0 => 1 | .p1 => 2 | .s0 => 3 | .r1 => 4 | .r0 => 5 | .w => 6
  invFun
    | ⟨0, _⟩ => .L | ⟨1, _⟩ => .p0 | ⟨2, _⟩ => .p1 | ⟨3, _⟩ => .s0
    | ⟨4, _⟩ => .r1 | ⟨5, _⟩ => .r0 | ⟨6, _⟩ => .w
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro ⟨n, hn⟩; rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

private def trapNodeEquiv : TrapNode ≃ Fin 4 where
  toFun | .td => 0 | .ta => 1 | .tb => 2 | .tc => 3
  invFun | ⟨0, _⟩ => .td | ⟨1, _⟩ => .ta | ⟨2, _⟩ => .tb | ⟨3, _⟩ => .tc
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ⟨n, hn⟩; rcases n with _ | _ | _ | _ | n <;> first | rfl | omega

private def coreEquiv (m : ℕ) :
    Core m ≃ (DrvNode ⊕ (Fin m × BitNode) ⊕ (Fin m × SplitId × Bool) ⊕
      (Fin m × TrapId × TrapNode) ⊕ TopNode) where
  toFun
    | .drv d => .inl d
    | .bit i b => .inr (.inl (i, b))
    | .splt i s b => .inr (.inr (.inl (i, s, b)))
    | .trap i t n => .inr (.inr (.inr (.inl (i, t, n))))
    | .top t => .inr (.inr (.inr (.inr t)))
  invFun
    | .inl d => .drv d
    | .inr (.inl (i, b)) => .bit i b
    | .inr (.inr (.inl (i, s, b))) => .splt i s b
    | .inr (.inr (.inr (.inl (i, t, n)))) => .trap i t n
    | .inr (.inr (.inr (.inr t))) => .top t
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _) <;> rfl

instance : Fintype DrvNode := Fintype.ofEquiv (Fin 4) drvEquiv.symm
instance : Fintype BitNode := Fintype.ofEquiv (Fin 12) bitEquiv.symm
instance : Fintype TopNode := Fintype.ofEquiv (Fin 3) topEquiv.symm
instance : Fintype SplitId := Fintype.ofEquiv (Fin 6) splitEquiv.symm
instance : Fintype TrapId := Fintype.ofEquiv (Fin 7) trapEquiv.symm
instance : Fintype TrapNode := Fintype.ofEquiv (Fin 4) trapNodeEquiv.symm
instance (m : ℕ) : Fintype (Core m) := Fintype.ofEquiv _ (coreEquiv m).symm

/-- The vertex count of `AnyV m k` is `(52 * m + 7) * (2 * k - 1)` for `k ≥ 2`. -/
theorem card_anyV (m k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (AnyV m k) = (52 * m + 7) * (2 * k - 1) := by
  have hc : Fintype.card (Core m) = 52 * m + 7 := by
    rw [Fintype.card_congr (coreEquiv m)]
    simp [Fintype.card_sum, Fintype.card_prod,
      Fintype.card_congr drvEquiv, Fintype.card_congr bitEquiv, Fintype.card_congr topEquiv,
      Fintype.card_congr splitEquiv, Fintype.card_congr trapEquiv,
      Fintype.card_congr trapNodeEquiv]
    omega
  simp [AnyV, Fintype.card_sum, Fintype.card_prod, hc]
  have h2k : (k - 1) * 2 + 1 = 2 * k - 1 := by omega
  rw [← h2k]
  ring

section ListProfile

variable {α : Type*} [Fintype α] [DecidableEq α]

def listGraph (pref : α → List α) (hirr : ∀ u, u ∉ pref u)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) : SimpleGraph α where
  Adj u v := v ∈ pref u
  symm u v h := hsymm u v h
  loopless u h := hirr u h

instance listGraphDec (pref : α → List α) (hirr : ∀ u, u ∉ pref u)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) :
    DecidableRel (listGraph pref hirr hsymm).Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ pref u))

def listRank (pref : α → List α) (u v : α) : ℕ :=
  (pref u).idxOf v + 1

def listProfile (pref : α → List α) (hnodup : ∀ u, (pref u).Nodup)
    (hirr : ∀ u, u ∉ pref u) (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) :
    GraphProfile (listGraph pref hirr hsymm) :=
  GraphProfile.ofSurj (listRank pref)
    (fun _ => by simp [listRank])
    (fun _ _ _ => by simp [listRank])
    (fun u v hv => by
      have hself : (pref u).idxOf u = (pref u).length := List.idxOf_eq_length_iff.mpr (hirr u)
      have hlt : (pref u).idxOf v < (pref u).length := List.idxOf_lt_length_of_mem hv
      simp [listRank, hself]; omega)
    (fun u v v' hv hv' heq => by
      simp [listRank] at heq
      have h1 := List.idxOf_lt_length_of_mem hv
      have h2 := List.idxOf_lt_length_of_mem hv'
      have e1 : (pref u)[(pref u).idxOf v]'h1 = v := List.getElem_idxOf h1
      have e2 : (pref u)[(pref u).idxOf v']'h2 = v' := List.getElem_idxOf h2
      rw [← e1, ← e2]; congr 1)
    (fun u r h1 hr => by
      have hself : (pref u).idxOf u = (pref u).length := List.idxOf_eq_length_iff.mpr (hirr u)
      simp [listRank, hself] at hr
      refine ⟨(pref u)[r - 1]'(by omega), List.getElem_mem (by omega), ?_⟩
      simp [listRank, List.idxOf_getElem (hnodup u) (r - 1) (by omega)]
      omega)

theorem listGraph_degree (pref : α → List α) (hnodup : ∀ u, (pref u).Nodup)
    (hirr : ∀ u, u ∉ pref u) (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) (u : α) :
    (listGraph pref hirr hsymm).degree u = (pref u).length := by
  have h := (listProfile pref hnodup hirr hsymm).rank_self u
  have hself : (pref u).idxOf u = (pref u).length := List.idxOf_eq_length_iff.mpr (hirr u)
  simp [listProfile, listRank, hself] at h
  omega

end ListProfile

/-- Previous `u`-link feeding bit `i`: `du` for `i = 0`, else `u_{i-1}`. -/
def prevU (m : ℕ) (i : Fin m) : Core m :=
  if h : i.val = 0 then .drv .du else .bit ⟨i.val - 1, by omega⟩ .u

/-- Previous `v`-link receiving return from bit `i`: `dv` for `i = 0`, else `v_{i-1}`. -/
def prevV (m : ℕ) (i : Fin m) : Core m :=
  if h : i.val = 0 then .drv .dv else .bit ⟨i.val - 1, by omega⟩ .v

/-- Next `L`-link called by bit `i`: `L_{i+1}` for `i + 1 < m`, else `Lt`. -/
def nextL (m : ℕ) (i : Fin m) : Core m :=
  if h : i.val + 1 < m then .bit ⟨i.val + 1, h⟩ .L else .top .Lt

/-- Source endpoint (`L`-side) of splitter `(i, s)`. -/
def splitSrc (m : ℕ) (i : Fin m) : SplitId → Core m
  | .L  => .bit i .L
  | .p0 => .bit i .p0
  | .p1 => .bit i .p1
  | .s0 => .bit i .s0
  | .r1 => .bit i .r1
  | .r0 => .bit i .r0

/-- Target endpoint (`H`-side) of splitter `(i, s)`. -/
def splitDst (m : ℕ) (i : Fin m) : SplitId → Core m
  | .L  => .bit i .p0
  | .p0 => .bit i .r0
  | .p1 => .bit i .s1
  | .s0 => .bit i .p1
  | .r1 => prevV m i
  | .r0 => prevV m i

/-- Trigger vertex (`L`-side) of trap `(i, t)`. -/
def trapTrig (m : ℕ) (i : Fin m) : TrapId → Core m
  | .L  => .splt i .L true
  | .p0 => .splt i .p0 true
  | .p1 => .splt i .p1 true
  | .s0 => .splt i .s0 true
  | .r1 => .splt i .r1 true
  | .r0 => .splt i .r0 true
  | .w  => .bit i .w

/-- High (`H`) and low (`L`) core neighbor lists for each core vertex (`m ≥ 1`). -/
def coreHL (m : ℕ) (hm : 1 ≤ m) : Core m → List (Core m) × List (Core m)
  | .drv .dc => ([.drv .dw], [.drv .du])
  | .drv .du => ([.drv .dc], [.bit ⟨0, hm⟩ .L])
  | .drv .dv => ([.splt ⟨0, hm⟩ .r0 true, .splt ⟨0, hm⟩ .r1 true], [.drv .dw])
  | .drv .dw => ([.drv .dv], [.drv .dc])
  | .bit i .L  => ([prevU m i], [.splt i .L false, .bit i .p1])
  | .bit i .p0 => ([.bit i .c1, .splt i .L true], [.splt i .p0 false, .bit i .s0])
  | .bit i .p1 => ([.splt i .s0 true, .bit i .L], [.bit i .r1, .splt i .p1 false])
  | .bit i .s0 => ([.bit i .p0, .bit i .r1], [.bit i .s1, .splt i .s0 false])
  | .bit i .r1 => ([.bit i .w, .bit i .p1], [.bit i .s0, .splt i .r1 false])
  | .bit i .r0 => ([.bit i .s1, .splt i .p0 true], [.bit i .c1, .splt i .r0 false])
  | .bit i .s1 => ([.splt i .p1 true, .bit i .s0], [.bit i .r0, .bit i .c1])
  | .bit i .c1 => ([.bit i .s1, .bit i .r0], [.bit i .c2, .bit i .p0])
  | .bit i .c2 => ([.bit i .c1], [.bit i .u])
  | .bit i .u  => ([.bit i .c2], [nextL m i])
  | .bit i .v  =>
      if h : i.val + 1 < m then
        ([.splt ⟨i.val + 1, h⟩ .r0 true, .splt ⟨i.val + 1, h⟩ .r1 true], [.bit i .w])
      else ([], [.bit i .w])
  | .bit i .w  => ([.bit i .v], [.bit i .r1, .trap i .w .td])
  | .splt i s false => ([splitSrc m i s], [.splt i s true])
  | .splt i s true  => ([.splt i s false], [splitDst m i s, .trap i s.toTrap .td])
  | .trap i t .td => ([trapTrig m i t], [.trap i t .ta])
  | .trap i t .ta => ([.trap i t .td, .trap i t .tc], [.trap i t .tb])
  | .trap i t .tb => ([.trap i t .ta], [.trap i t .tc])
  | .trap i t .tc => ([.trap i t .tb], [.trap i t .ta])
  | .top .Lt   => ([.bit ⟨m - 1, by omega⟩ .u], [.top .fin])
  | .top .fin  => ([.top .Lt], [.top .fin0])
  | .top .fin0 => ([.top .fin], [])

def padSeg (m k : ℕ) (c : Core m) (b : Bool) (n : ℕ) (hn : n ≤ k - 1) : List (AnyV m k) :=
  (List.finRange n).map (fun j => .inr (c, ⟨j.val, by omega⟩, b))

def gap0 {m : ℕ} (k : ℕ) (hs ls : List (Core m)) : ℕ :=
  if hs.isEmpty then 0 else if hs.length = 2 ∧ ls.length = 2 then k - 2 else k - 1

def makeList (m k : ℕ) (c : Core m) (hs ls : List (Core m)) : List (AnyV m k) :=
  if ls.isEmpty then
    hs.map .inl ++ padSeg m k c false (k - 1) le_rfl
  else
    hs.map .inl ++ padSeg m k c false (gap0 k hs ls) (by unfold gap0; split_ifs <;> omega) ++
      ls.map .inl ++ padSeg m k c true (k - 1) le_rfl

def padInList (m k : ℕ) (hs ls : List (Core m)) (j : Fin (k - 1)) (b : Bool) : Bool :=
  if ls.isEmpty then !b
  else if b then true
  else decide (j.val < gap0 k hs ls)

/-- Strict preference list of each agent in `AnyV m k`. -/
def anyPref (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : AnyV m k → List (AnyV m k)
  | .inl c => makeList m k c (coreHL m hm c).1 (coreHL m hm c).2
  | .inr (c, j, b) =>
      if padInList m k (coreHL m hm c).1 (coreHL m hm c).2 j b then
        [.inr (c, j, !b), .inl c]
      else
        [.inr (c, j, !b)]

theorem padSeg_length (m k : ℕ) (c : Core m) (b : Bool) (n : ℕ) (hn : n ≤ k - 1) :
    (padSeg m k c b n hn).length = n := by
  simp [padSeg]

theorem padSeg_nodup (m k : ℕ) (c : Core m) (b : Bool) (n : ℕ) (hn : n ≤ k - 1) :
    (padSeg m k c b n hn).Nodup := by
  unfold padSeg
  refine (List.nodup_finRange n).map ?_
  intro a a' h
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Fin.ext h.2.1

theorem mem_padSeg {m k : ℕ} {c : Core m} {b : Bool} {n : ℕ} {hn : n ≤ k - 1} {x : AnyV m k} :
    x ∈ padSeg m k c b n hn ↔ ∃ j : Fin (k - 1), j.val < n ∧ x = .inr (c, j, b) := by
  simp only [padSeg, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨⟨a.val, by omega⟩, a.isLt, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.val, hj⟩, rfl⟩

theorem coreHL_len (m : ℕ) (hm : 1 ≤ m) (c : Core m) :
    (coreHL m hm c).1.length ≤ 2 ∧ (coreHL m hm c).2.length ≤ 2 ∧
      ((coreHL m hm c).1.isEmpty → (coreHL m hm c).2.length = 1) ∧
      ((coreHL m hm c).2.isEmpty → (coreHL m hm c).1.length = 1) := by
  rcases c with d | ⟨i, bn⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | t
  · cases d <;> simp [coreHL]
  · cases bn <;> simp [coreHL]
    split_ifs <;> simp
  · cases b <;> simp [coreHL]
  · cases tn <;> simp [coreHL]
  · cases t <;> simp [coreHL]

theorem coreHL_nodup_disj_irr (m : ℕ) (hm : 1 ≤ m) (c : Core m) :
    (coreHL m hm c).1.Nodup ∧ (coreHL m hm c).2.Nodup ∧
      (∀ x, x ∈ (coreHL m hm c).1 → x ∉ (coreHL m hm c).2) ∧
      c ∉ (coreHL m hm c).1 ∧ c ∉ (coreHL m hm c).2 := by
  rcases c with d | ⟨i, bn⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | t
  · cases d <;> simp [coreHL]
  · cases bn <;> simp [coreHL, prevU, nextL]
    all_goals try split_ifs <;> simp
  · cases b <;> cases s <;> simp [coreHL, splitSrc, splitDst, SplitId.toTrap, prevV]
    all_goals try split_ifs <;> simp
  · cases tn <;> cases t <;> simp [coreHL, trapTrig]
  · cases t <;> simp [coreHL]

private theorem coreHL_symm_mp (m : ℕ) (hm : 1 ≤ m) {c d : Core m}
    (h : d ∈ (coreHL m hm c).2) : c ∈ (coreHL m hm d).1 := by
  rcases c with dr | ⟨i, bn⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | tp
  · cases dr <;> simp [coreHL] at h <;> subst h <;> simp [coreHL, prevU]
  · cases bn <;> simp [coreHL] at h
    · rcases h with rfl | rfl <;> simp [coreHL, splitSrc]
    · rcases h with rfl | rfl <;> simp [coreHL, splitSrc]
    · rcases h with rfl | rfl <;> simp [coreHL, splitSrc]
    · rcases h with rfl | rfl <;> simp [coreHL, splitSrc]
    · rcases h with rfl | rfl <;> simp [coreHL, splitSrc]
    · rcases h with rfl | rfl <;> simp [coreHL, splitSrc]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · subst h; simp [coreHL]
    · subst h; unfold nextL; split_ifs with h1
      · simp [coreHL, prevU]
      · simp [coreHL, Fin.ext_iff]; omega
    · split_ifs at h <;> (simp at h; subst h; simp [coreHL])
    · rcases h with rfl | rfl <;> simp [coreHL, trapTrig]
  · cases b
    · simp [coreHL] at h; subst h; simp [coreHL]
    · simp [coreHL] at h
      rcases h with rfl | rfl
      · cases s <;> simp [splitDst, coreHL]
        · unfold prevV; split_ifs with h0
          · simp [Fin.ext_iff, h0]
          · dsimp only [coreHL]; split_ifs with h1
            · simp [Fin.ext_iff]; omega
            · omega
        · unfold prevV; split_ifs with h0
          · simp [Fin.ext_iff, h0]
          · dsimp only [coreHL]; split_ifs with h1
            · simp [Fin.ext_iff]; omega
            · omega
      · cases s <;> simp [SplitId.toTrap, coreHL, trapTrig]
  · cases tn <;> simp [coreHL] at h <;> subst h <;> simp [coreHL]
  · cases tp <;> simp [coreHL] at h <;> subst h <;> simp [coreHL]

private theorem coreHL_symm_mpr (m : ℕ) (hm : 1 ≤ m) {c d : Core m}
    (h : c ∈ (coreHL m hm d).1) : d ∈ (coreHL m hm c).2 := by
  rcases d with dr | ⟨i, bn⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | tp
  · cases dr <;> simp [coreHL] at h
    · subst h; simp [coreHL]
    · subst h; simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL, splitDst, prevV]
    · subst h; simp [coreHL]
  · cases bn <;> simp [coreHL] at h
    · subst h; unfold prevU; split_ifs with h0
      · simp [coreHL, Fin.ext_iff, h0]
      · simp [coreHL, nextL]; split_ifs with h1
        · simp [Fin.ext_iff]; omega
        · omega
    · rcases h with rfl | rfl <;> simp [coreHL, splitDst]
    · rcases h with rfl | rfl <;> simp [coreHL, splitDst]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL, splitDst]
    · rcases h with rfl | rfl <;> simp [coreHL, splitDst]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · subst h; simp [coreHL]
    · subst h; simp [coreHL]
    · split_ifs at h with h1
      · simp at h
        rcases h with rfl | rfl <;> simp [coreHL, splitDst, prevV]
      · simp at h
    · subst h; simp [coreHL]; split_ifs <;> simp
  · cases b
    · simp [coreHL] at h; subst h; cases s <;> simp [splitSrc, coreHL]
    · simp [coreHL] at h; subst h; simp [coreHL]
  · cases tn <;> simp [coreHL] at h
    · subst h; cases t <;> simp [trapTrig, coreHL, SplitId.toTrap]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · subst h; simp [coreHL]
    · subst h; simp [coreHL]
  · cases tp <;> simp [coreHL] at h
    · subst h; simp [coreHL, nextL]; omega
    · subst h; simp [coreHL]
    · subst h; simp [coreHL]

theorem coreHL_symm (m : ℕ) (hm : 1 ≤ m) (c d : Core m) :
    d ∈ (coreHL m hm c).2 ↔ c ∈ (coreHL m hm d).1 :=
  ⟨coreHL_symm_mp m hm, coreHL_symm_mpr m hm⟩

theorem mem_makeList_inl {m k : ℕ} {c d : Core m} {hs ls : List (Core m)} :
    .inl d ∈ makeList m k c hs ls ↔ d ∈ hs ∨ d ∈ ls := by
  unfold makeList
  split_ifs with h
  · simp [List.isEmpty_iff.mp h, mem_padSeg]
  · simp [mem_padSeg]

theorem mem_makeList_inr {m k : ℕ} {c d : Core m} {hs ls : List (Core m)}
    {j : Fin (k - 1)} {b : Bool} :
    .inr (d, j, b) ∈ makeList m k c hs ls ↔
      d = c ∧ padInList m k hs ls j b = true := by
  unfold makeList padInList
  by_cases h : ls.isEmpty = true
  · simp only [h, ite_true, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
      false_or, mem_padSeg, Sum.inr.injEq, Prod.mk.injEq]
    cases b
    · simp only [Bool.not_false, and_true]
      exact ⟨fun ⟨_, _, hd, _⟩ => hd, fun hd => ⟨j, j.isLt, hd, rfl⟩⟩
    · simp
  · simp only [h, ite_false, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
      false_or, or_false, mem_padSeg, Sum.inr.injEq, Prod.mk.injEq]
    cases b
    · simp only [Bool.false_eq_true, ite_false, and_false, exists_false, or_false, and_true,
        decide_eq_true_eq]
      exact ⟨fun ⟨j', hj', hd, hj⟩ => ⟨hd, hj ▸ hj'⟩,
             fun ⟨hd, hj⟩ => ⟨j, hj, hd, rfl⟩⟩
    · simp only [ite_true, Bool.true_eq_false, and_false, exists_false, false_or, and_true]
      exact ⟨fun ⟨_, _, hd, _⟩ => hd, fun hd => ⟨j, j.isLt, hd, rfl⟩⟩

theorem makeList_length_le {m k : ℕ} (hk : 2 ≤ k) (c : Core m) {hs ls : List (Core m)}
    (hh : hs.length ≤ 2) (hl : ls.length ≤ 2)
    (he1 : hs.isEmpty → ls.length = 1) (he2 : ls.isEmpty → hs.length = 1) :
    (makeList m k c hs ls).length ≤ 2 * k + 1 := by
  unfold makeList gap0
  split_ifs with h1 h2 h3
  · simp [padSeg_length, he2 h1]; omega
  · simp [padSeg_length, List.isEmpty_iff.mp h2, he1 h2]; omega
  · simp [padSeg_length, h3.1, h3.2]; omega
  · simp only [List.length_append, List.length_map, padSeg_length]
    have : ¬ (hs.length = 2 ∧ ls.length = 2) := h3
    omega

theorem makeList_nodup {m k : ℕ} (c : Core m) {hs ls : List (Core m)}
    (hh : hs.Nodup) (hl : ls.Nodup) (hdisj : ∀ x, x ∈ hs → x ∉ ls) :
    (makeList m k c hs ls).Nodup := by
  unfold makeList
  split_ifs with h
  · rw [List.nodup_append]
    refine ⟨hh.map Sum.inl_injective, padSeg_nodup m k c false (k - 1) le_rfl, ?_⟩
    intro a ha b hb; simp [mem_padSeg] at ha hb
    rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩; simp
  · simp only [List.nodup_append]
    refine ⟨⟨⟨hh.map Sum.inl_injective, padSeg_nodup m k c false _ _, ?_⟩,
      hl.map Sum.inl_injective, ?_⟩, padSeg_nodup m k c true (k - 1) le_rfl, ?_⟩
    · intro a ha b hb; simp [mem_padSeg] at ha hb
      rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩; simp
    · intro a ha b hb; simp [mem_padSeg] at ha hb
      rcases hb with ⟨x, hx, rfl⟩
      rcases ha with ⟨y, hy, rfl⟩ | ⟨_, _, rfl⟩
      · intro heq; exact hdisj y hy (Sum.inl.inj heq ▸ hx)
      · simp
    · intro a ha b hb; simp [mem_padSeg] at ha hb
      rcases hb with ⟨_, _, rfl⟩
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

theorem anyPref_nodup (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (v : AnyV m k) :
    (anyPref m hm k v).Nodup := by
  rcases v with c | ⟨c, j, b⟩
  · have h := coreHL_nodup_disj_irr m hm c
    exact makeList_nodup c h.1 h.2.1 h.2.2.1
  · dsimp only [anyPref]; split_ifs <;> simp

theorem anyPref_irrefl (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (v : AnyV m k) :
    v ∉ anyPref m hm k v := by
  rcases v with c | ⟨c, j, b⟩
  · simp only [anyPref, mem_makeList_inl, not_or]
    have h := coreHL_nodup_disj_irr m hm c
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · dsimp only [anyPref]; split_ifs <;> simp

theorem anyPref_symm (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (u v : AnyV m k)
    (h : v ∈ anyPref m hm k u) : u ∈ anyPref m hm k v := by
  rcases u with c | ⟨c, j, b⟩ <;> rcases v with d | ⟨d, j', b'⟩
  · simp only [anyPref, mem_makeList_inl] at h ⊢
    rcases h with h | h
    · exact Or.inr ((coreHL_symm m hm d c).mpr h)
    · exact Or.inl ((coreHL_symm m hm c d).mp h)
  · simp only [anyPref, mem_makeList_inr] at h
    rcases h with ⟨rfl, hp⟩
    simp [anyPref, hp]
  · dsimp only [anyPref] at h
    split_ifs at h with hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Sum.inl.injEq] at h
      subst h
      simp [anyPref, mem_makeList_inr, hp]
    · simp at h
  · dsimp only [anyPref] at h
    split_ifs at h with hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        Sum.inr.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [anyPref]; split_ifs <;> simp
    · simp only [List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      dsimp only [anyPref]; split_ifs <;> simp

/-- Acceptability graph of the `m`-bit degree-`(2k + 1)` trapped counter. -/
def anyGraph (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (_hk : 2 ≤ k) : SimpleGraph (AnyV m k) :=
  listGraph (anyPref m hm k) (anyPref_irrefl m hm k) (anyPref_symm m hm k)

instance instDecidableRelAnyGraph (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    DecidableRel (anyGraph m hm k hk).Adj :=
  listGraphDec (anyPref m hm k) (anyPref_irrefl m hm k) (anyPref_symm m hm k)

/-- Strict incomplete-list preference profile on `anyGraph m hm k hk`. -/
def anyProfile (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    GraphProfile (anyGraph m hm k hk) :=
  listProfile (anyPref m hm k) (anyPref_nodup m hm k) (anyPref_irrefl m hm k)
    (anyPref_symm m hm k)

/-- Every vertex of `anyGraph m hm k hk` has degree at most `2 * k + 1`. -/
theorem anyGraph_degree_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) (v : AnyV m k) :
    (anyGraph m hm k hk).degree v ≤ 2 * k + 1 := by
  have hdeg := listGraph_degree (anyPref m hm k) (anyPref_nodup m hm k)
    (anyPref_irrefl m hm k) (anyPref_symm m hm k) v
  change (listGraph (anyPref m hm k) (anyPref_irrefl m hm k) (anyPref_symm m hm k)).degree v ≤ _
  rw [hdeg]
  rcases v with c | ⟨c, j, b⟩
  · have h := coreHL_len m hm c
    exact makeList_length_le hk c h.1 h.2.1 h.2.2.1 h.2.2.2
  · dsimp only [anyPref]; split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- Start matching involution on `AnyV m k` (unique single `L_0`). -/
def anyStartFun (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : AnyV m k → AnyV m k
  | .inl (.drv .dc) => .inl (.drv .du)
  | .inl (.drv .du) => .inl (.drv .dc)
  | .inl (.drv .dv) => .inl (.drv .dw)
  | .inl (.drv .dw) => .inl (.drv .dv)
  | .inl (.bit i .L)  => if h : i.val = 0 then .inl (.bit i .L) else .inl (.bit ⟨i.val - 1, by omega⟩ .u)
  | .inl (.bit i .p0) => .inl (.bit i .s0)
  | .inl (.bit i .s0) => .inl (.bit i .p0)
  | .inl (.bit i .p1) => .inl (.bit i .r1)
  | .inl (.bit i .r1) => .inl (.bit i .p1)
  | .inl (.bit i .r0) => .inl (.bit i .s1)
  | .inl (.bit i .s1) => .inl (.bit i .r0)
  | .inl (.bit i .c1) => .inl (.bit i .c2)
  | .inl (.bit i .c2) => .inl (.bit i .c1)
  | .inl (.bit i .u)  => .inl (nextL m i)
  | .inl (.bit i .v)  => .inl (.bit i .w)
  | .inl (.bit i .w)  => .inl (.bit i .v)
  | .inl (.splt i s b) => .inl (.splt i s !b)
  | .inl (.trap i t .td) => .inl (.trap i t .ta)
  | .inl (.trap i t .ta) => .inl (.trap i t .td)
  | .inl (.trap i t .tb) => .inl (.trap i t .tc)
  | .inl (.trap i t .tc) => .inl (.trap i t .tb)
  | .inl (.top .Lt)   => .inl (.bit ⟨m - 1, by omega⟩ .u)
  | .inl (.top .fin)  => .inl (.top .fin0)
  | .inl (.top .fin0) => .inl (.top .fin)
  | .inr (c, j, b)    => .inr (c, j, !b)

/-- Target `k`-stable matching involution on `AnyV m k` (unique single `fin0`). -/
def anyTargetFun (m : ℕ) (k : ℕ) : AnyV m k → AnyV m k
  | .inl (.drv .dc) => .inl (.drv .du)
  | .inl (.drv .du) => .inl (.drv .dc)
  | .inl (.drv .dv) => .inl (.drv .dw)
  | .inl (.drv .dw) => .inl (.drv .dv)
  | .inl (.bit i .L)  => .inl (.bit i .p1)
  | .inl (.bit i .p1) => .inl (.bit i .L)
  | .inl (.bit i .p0) => .inl (.splt i .p0 false)
  | .inl (.bit i .r0) => .inl (.splt i .p0 true)
  | .inl (.bit i .s0) => .inl (.bit i .r1)
  | .inl (.bit i .r1) => .inl (.bit i .s0)
  | .inl (.bit i .s1) => .inl (.bit i .c1)
  | .inl (.bit i .c1) => .inl (.bit i .s1)
  | .inl (.bit i .c2) => .inl (.bit i .u)
  | .inl (.bit i .u)  => .inl (.bit i .c2)
  | .inl (.bit i .v)  => .inl (.bit i .w)
  | .inl (.bit i .w)  => .inl (.bit i .v)
  | .inl (.splt i .p0 false) => .inl (.bit i .p0)
  | .inl (.splt i .p0 true)  => .inl (.bit i .r0)
  | .inl (.splt i s b) => .inl (.splt i s !b)
  | .inl (.trap i t .td) => .inl (.trap i t .ta)
  | .inl (.trap i t .ta) => .inl (.trap i t .td)
  | .inl (.trap i t .tb) => .inl (.trap i t .tc)
  | .inl (.trap i t .tc) => .inl (.trap i t .tb)
  | .inl (.top .Lt)   => .inl (.top .fin)
  | .inl (.top .fin)  => .inl (.top .Lt)
  | .inl (.top .fin0) => .inl (.top .fin0)
  | .inr (c, j, b)    => .inr (c, j, !b)

private theorem anyStartFun_involutive (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    Function.Involutive (anyStartFun m hm k) := by
  intro v
  rcases v with (d | ⟨i, bn⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | tp) | ⟨c, j, b⟩
  · cases d <;> rfl
  · cases bn <;> try rfl
    · dsimp only [anyStartFun]; split_ifs with h0
      · simp [h0]
      · dsimp only [anyStartFun, nextL]; split_ifs with h1
        · simp [Fin.ext_iff]; omega
        · omega
    · dsimp only [anyStartFun, nextL]; split_ifs with h1
      · simp
      · dsimp only [anyStartFun]; simp [Fin.ext_iff]; omega
  · cases b <;> rfl
  · cases tn <;> rfl
  · cases tp <;> try rfl
    simp [anyStartFun, nextL]; omega
  · cases b <;> rfl

private theorem anyTargetFun_involutive (m : ℕ) (k : ℕ) :
    Function.Involutive (anyTargetFun m k) := by
  intro v
  rcases v with (d | ⟨i, bn⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | tp) | ⟨c, j, b⟩
  · cases d <;> rfl
  · cases bn <;> rfl
  · cases s <;> cases b <;> rfl
  · cases tn <;> rfl
  · cases tp <;> rfl
  · cases b <;> rfl

/-- Start matching `μ₀` of the degree-`(2k + 1)` trapped counter. -/
def anyStart (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : Matching (AnyV m k) :=
  ⟨(anyStartFun_involutive m hm k).toPerm _, anyStartFun_involutive m hm k⟩

/-- Target `k`-stable matching of the degree-`(2k + 1)` trapped counter. -/
def anyTarget (m : ℕ) (k : ℕ) : Matching (AnyV m k) :=
  ⟨(anyTargetFun_involutive m k).toPerm _, anyTargetFun_involutive m k⟩

/-- `anyStart` is acceptable for `anyGraph`. -/
theorem anyStart_isAcceptable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    IsAcceptable (anyGraph m hm k hk) (anyStart m hm k) := by
  intro v
  change anyStartFun m hm k v = v ∨ anyStartFun m hm k v ∈ anyPref m hm k v
  rcases v with (d | ⟨i, bn⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | tp) | ⟨c, j, b⟩
  · cases d <;> right <;> simp [anyStartFun, anyPref, mem_makeList_inl, coreHL]
  · cases bn
    · dsimp only [anyStartFun]; split_ifs with h0
      · left; rfl
      · right; simp [anyPref, mem_makeList_inl, coreHL, prevU, h0]
    all_goals right; simp [anyStartFun, anyPref, mem_makeList_inl, coreHL]
    split_ifs <;> simp
  · cases b <;> right <;> simp [anyStartFun, anyPref, mem_makeList_inl, coreHL]
  · cases tn <;> right <;> simp [anyStartFun, anyPref, mem_makeList_inl, coreHL]
  · cases tp <;> right <;> simp [anyStartFun, anyPref, mem_makeList_inl, coreHL]
  · right; dsimp only [anyStartFun, anyPref]; split_ifs <;> simp

/-- `anyTarget` is acceptable for `anyGraph`. -/
theorem anyTarget_isAcceptable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    IsAcceptable (anyGraph m hm k hk) (anyTarget m k) := by
  intro v
  change anyTargetFun m k v = v ∨ anyTargetFun m k v ∈ anyPref m hm k v
  rcases v with (d | ⟨i, bn⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | tp) | ⟨c, j, b⟩
  · cases d <;> right <;> simp [anyTargetFun, anyPref, mem_makeList_inl, coreHL]
  · cases bn <;> right <;> simp [anyTargetFun, anyPref, mem_makeList_inl, coreHL]
    split_ifs <;> simp
  · cases s <;> cases b <;> right <;>
      simp [anyTargetFun, anyPref, mem_makeList_inl, coreHL, splitSrc, splitDst]
  · cases tn <;> right <;> simp [anyTargetFun, anyPref, mem_makeList_inl, coreHL]
  · cases tp
    · right; simp [anyTargetFun, anyPref, mem_makeList_inl, coreHL]
    · right; simp [anyTargetFun, anyPref, mem_makeList_inl, coreHL]
    · left; rfl
  · right; dsimp only [anyTargetFun, anyPref]; split_ifs <;> simp

private theorem idxOf_append_left {α : Type*} [DecidableEq α] {l1 l2 : List α} {a : α}
    (ha : a ∈ l1) : (l1 ++ l2).idxOf a = l1.idxOf a := by
  induction l1 with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp only [beq_eq_false_iff_ne.mpr hxa, cond_false]
      have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      rw [ih ha']

private theorem idxOf_append_right {α : Type*} [DecidableEq α] {l1 l2 : List α} {a : α}
    (ha : a ∉ l1) : (l1 ++ l2).idxOf a = l1.length + l2.idxOf a := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at ha
    simp only [List.cons_append, List.idxOf_cons, beq_eq_false_iff_ne.mpr (Ne.symm ha.1),
      cond_false, List.length_cons]
    rw [ih ha.2]; omega

private theorem idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hfx : f x ≠ f a := fun h => hxa (hf h)
      simp only [beq_eq_false_iff_ne.mpr hfx, beq_eq_false_iff_ne.mpr hxa, cond_false, ih]

theorem rank_core_H {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c x : Core m}
    (hx : x ∈ (coreHL m hm c).1) :
    (anyProfile m hm k hk).rank (.inl c) (.inl x) = (coreHL m hm c).1.idxOf x + 1 := by
  simp only [anyProfile, listProfile, GraphProfile.ofSurj_rank, listRank, anyPref]
  unfold makeList
  by_cases he : (coreHL m hm c).2.isEmpty
  · simp only [he, ↓reduceIte]
    rw [idxOf_append_left (List.mem_map_of_mem hx), idxOf_map_inj Sum.inl_injective]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [idxOf_append_left (List.mem_map_of_mem hx), idxOf_map_inj Sum.inl_injective]

theorem rank_core_L {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c x : Core m}
    (hx : x ∈ (coreHL m hm c).2) :
    (anyProfile m hm k hk).rank (.inl c) (.inl x) =
      (coreHL m hm c).1.length + gap0 k (coreHL m hm c).1 (coreHL m hm c).2 +
        (coreHL m hm c).2.idxOf x + 1 := by
  have hne : (coreHL m hm c).2.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hx
  simp only [anyProfile, listProfile, GraphProfile.ofSurj_rank, listRank, anyPref]
  unfold makeList
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hnotH : x ∉ (coreHL m hm c).1 := fun h => (coreHL_nodup_disj_irr m hm c).2.2.1 x h hx
  have h1 : (.inl x : AnyV m k) ∉ (coreHL m hm c).1.map .inl := by simpa using hnotH
  have h2 : (.inl x : AnyV m k) ∉ padSeg m k c false (gap0 k (coreHL m hm c).1 (coreHL m hm c).2)
      (by unfold gap0; split_ifs <;> omega) := by simp [mem_padSeg]
  rw [idxOf_append_left, idxOf_append_right]
  · rw [idxOf_map_inj Sum.inl_injective]; simp [padSeg_length]
  · simp [h1, h2]
  · simp [List.mem_map_of_mem hx]

theorem rank_core_self {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} (c : Core m) :
    (anyProfile m hm k hk).rank (.inl c) (.inl c) =
      (makeList m k c (coreHL m hm c).1 (coreHL m hm c).2).length + 1 := by
  have h := (anyProfile m hm k hk).rank_self (.inl c)
  have hdeg : (anyGraph m hm k hk).degree (.inl c) = (anyPref m hm k (.inl c)).length :=
    listGraph_degree (anyPref m hm k) (anyPref_nodup m hm k)
      (anyPref_irrefl m hm k) (anyPref_symm m hm k) (.inl c)
  rw [h, hdeg]; rfl

theorem beats_core_L_iff {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c x y : Core m}
    (hx : x ∈ (coreHL m hm c).2)
    (hy : y = c ∨ y ∈ (coreHL m hm c).1 ∨ y ∈ (coreHL m hm c).2) :
    (anyProfile m hm k hk).rank (.inl c) (.inl x) + k ≤
      (anyProfile m hm k hk).rank (.inl c) (.inl y) ↔ y = c := by
  have hlen := coreHL_len m hm c
  have hxi : (coreHL m hm c).2.idxOf x < (coreHL m hm c).2.length := List.idxOf_lt_length_of_mem hx
  have hne : (coreHL m hm c).2.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hx
  rw [rank_core_L hx]
  rcases hy with rfl | hyH | hyL
  · simp only [iff_true, rank_core_self, makeList, hne, Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_map, padSeg_length]
    omega
  · have hyne : y ≠ c := fun h => (coreHL_nodup_disj_irr m hm c).2.2.2.1 (h ▸ hyH)
    have hHne : (coreHL m hm c).1.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hyH
    have hyi : (coreHL m hm c).1.idxOf y < (coreHL m hm c).1.length := List.idxOf_lt_length_of_mem hyH
    rw [rank_core_H hyH]
    simp only [hyne, iff_false, gap0, hHne, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  · have hyne : y ≠ c := fun h => (coreHL_nodup_disj_irr m hm c).2.2.2.2 (h ▸ hyL)
    have hyi : (coreHL m hm c).2.idxOf y < (coreHL m hm c).2.length := List.idxOf_lt_length_of_mem hyL
    rw [rank_core_L hyL]
    simp only [hyne, iff_false]
    omega

/-- Exact `k`-beating relation for `x ∈ H(c)` against `y` (`y = c` or `y ∈ H(c) ∪ L(c)`). -/
def beatsHL (m : ℕ) (hm : 1 ≤ m) (c x y : Core m) : Prop :=
  let hs := (coreHL m hm c).1
  let ls := (coreHL m hm c).2
  x ∈ hs ∧ (y = c ∨ (y ∈ ls ∧ (hs.length = 2 → ls.length = 2 →
    hs.idxOf x = 0 ∨ ls.idxOf y = 1)))

theorem beats_core_H_iff {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c x y : Core m}
    (hx : x ∈ (coreHL m hm c).1)
    (hy : y = c ∨ y ∈ (coreHL m hm c).1 ∨ y ∈ (coreHL m hm c).2) :
    (anyProfile m hm k hk).rank (.inl c) (.inl x) + k ≤
      (anyProfile m hm k hk).rank (.inl c) (.inl y) ↔ beatsHL m hm c x y := by
  have hlen := coreHL_len m hm c
  have hxi : (coreHL m hm c).1.idxOf x < (coreHL m hm c).1.length := List.idxOf_lt_length_of_mem hx
  have hHne : (coreHL m hm c).1.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hx
  rw [rank_core_H hx]
  rcases hy with rfl | hyH | hyL
  · simp only [beatsHL, hx, true_or, and_self, iff_true, rank_core_self, makeList]
    by_cases he : (coreHL m hm y).2.isEmpty
    · simp only [he, ↓reduceIte, List.length_append, List.length_map, padSeg_length]; omega
    · simp only [he, Bool.false_eq_true, ↓reduceIte, gap0, hHne, Bool.false_eq_true]
      split_ifs <;> simp only [List.length_append, List.length_map, padSeg_length] <;> omega
  · have hyne : y ≠ c := fun h => (coreHL_nodup_disj_irr m hm c).2.2.2.1 (h ▸ hyH)
    have hynL : y ∉ (coreHL m hm c).2 := (coreHL_nodup_disj_irr m hm c).2.2.1 y hyH
    have hyi : (coreHL m hm c).1.idxOf y < (coreHL m hm c).1.length := List.idxOf_lt_length_of_mem hyH
    rw [rank_core_H hyH]
    simp only [beatsHL, hx, hyne, hynL, false_and, or_false, and_false, iff_false]
    omega
  · have hyne : y ≠ c := fun h => (coreHL_nodup_disj_irr m hm c).2.2.2.2 (h ▸ hyL)
    have hyi : (coreHL m hm c).2.idxOf y < (coreHL m hm c).2.length := List.idxOf_lt_length_of_mem hyL
    rw [rank_core_L hyL]
    simp only [beatsHL, hx, hyne, hyL, false_or, true_and, gap0, hHne, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h22
    · constructor <;> intro h
      · intro _ _; omega
      · have := h h22.1 h22.2; omega
    · constructor <;> intro h
      · intro h1 h2; exact absurd ⟨h1, h2⟩ h22
      · omega

/-- Every private pad is matched to its mate. -/
def PadsMated {m k : ℕ} (μ : Matching (AnyV m k)) : Prop :=
  ∀ c j b, μ.val (.inr (c, j, b)) = .inr (c, j, !b)

/-- `τ` is the unique single core vertex of `μ`. -/
def CoreSingle {m k : ℕ} (μ : Matching (AnyV m k)) (τ : Core m) : Prop :=
  ∀ c : Core m, μ.val (.inl c) = .inl c ↔ c = τ

theorem core_partner_of_padsMated {m k : ℕ} {μ : Matching (AnyV m k)}
    (hp : PadsMated μ) (c : Core m) : ∃ d : Core m, μ.val (.inl c) = .inl d := by
  cases h : μ.val (.inl c) with
  | inl d => exact ⟨d, rfl⟩
  | inr p =>
    rcases p with ⟨c', j', b'⟩
    have h1 := μ.2 (.inl c)
    rw [h, hp c' j' b'] at h1
    cases h1

theorem pad_not_blocking {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} (hp : PadsMated μ) {c : Core m} {j : Fin (k - 1)} {b : Bool}
    {v : AnyV m k} :
    ¬ IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ (.inr (c, j, b)) v := by
  intro hb
  have hr : (anyProfile m hm k hk).rank (.inr (c, j, b)) (μ.val (.inr (c, j, b))) = 1 := by
    rw [hp c j b]
    simp only [anyProfile, listProfile, GraphProfile.ofSurj_rank, listRank, anyPref]
    split_ifs <;> simp
  have hpos := (anyProfile m hm k hk).rank_pos (.inr (c, j, b)) v hb.1
  have hgain := hb.2.2.1
  omega

theorem core_partner_mem {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} (hacc : IsAcceptable (anyGraph m hm k hk) μ)
    {c d : Core m} (hcd : μ.val (.inl c) = .inl d) :
    d = c ∨ d ∈ (coreHL m hm c).1 ∨ d ∈ (coreHL m hm c).2 := by
  rcases hacc (.inl c) with hself | hadj
  · left; rw [hcd] at hself; exact Sum.inl_injective hself
  · right; rw [hcd] at hadj; exact (mem_makeList_inl (m := m) (k := k)).mp hadj

theorem kBlockingPair_token_mk {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} (hacc : IsAcceptable (anyGraph m hm k hk) μ)
    {τ b mb : Core m} (hτ : μ.val (.inl τ) = .inl τ) (hb : μ.val (.inl b) = .inl mb)
    (hL : b ∈ (coreHL m hm τ).2) (hbeat : beatsHL m hm b τ mb) :
    IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ (.inl τ) (.inl b) := by
  have hadj : (anyGraph m hm k hk).Adj (.inl τ) (.inl b) :=
    (mem_makeList_inl (m := m) (k := k)).mpr (Or.inr hL)
  have hne : μ.val (.inl τ) ≠ .inl b := by
    rw [hτ]; intro h; exact (coreHL_nodup_disj_irr m hm τ).2.2.2.2 (Sum.inl_injective h.symm ▸ hL)
  have hH : τ ∈ (coreHL m hm b).1 := (coreHL_symm m hm τ b).mp hL
  refine ⟨hadj, hne, ?_, ?_⟩
  · rw [hτ]; exact (beats_core_L_iff (hk := hk) hL (Or.inl rfl)).mpr rfl
  · rw [hb]; exact (beats_core_H_iff (hk := hk) hH (core_partner_mem hacc hb)).mpr hbeat

theorem kBlockingPair_token_elim {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ)
    {τ : Core m} (htok : CoreSingle μ τ) {u v : AnyV m k}
    (hb : IsKBlockingPair (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ u v) :
    ∃ (b mb : Core m),
      ((u = .inl τ ∧ v = .inl b) ∨ (u = .inl b ∧ v = .inl τ)) ∧
      b ∈ (coreHL m hm τ).2 ∧ μ.val (.inl b) = .inl mb ∧ beatsHL m hm b τ mb := by
  rcases u with a | ⟨c, j, b⟩
  · rcases v with b | ⟨c, j, b⟩
    · have hadj : b ∈ (coreHL m hm a).1 ∨ b ∈ (coreHL m hm a).2 :=
        (mem_makeList_inl (m := m) (k := k)).mp hb.1
      obtain ⟨ma, hma⟩ := core_partner_of_padsMated hp a
      obtain ⟨mb, hmb⟩ := core_partner_of_padsMated hp b
      rcases hadj with hH | hL
      · have hL' : a ∈ (coreHL m hm b).2 := (coreHL_symm m hm b a).mpr hH
        have hg2 := hb.2.2.2; rw [hmb] at hg2
        have hmb_eq : mb = b := (beats_core_L_iff (hk := hk) hL' (core_partner_mem hacc hmb)).mp hg2
        have hbτ : b = τ := (htok b).mp (hmb.trans (congrArg Sum.inl hmb_eq))
        subst hbτ
        have hg1 := hb.2.2.1; rw [hma] at hg1
        have hbeat := (beats_core_H_iff (hk := hk) hH (core_partner_mem hacc hma)).mp hg1
        exact ⟨a, ma, Or.inr ⟨rfl, rfl⟩, hL', hma, hbeat⟩
      · have hH' : a ∈ (coreHL m hm b).1 := (coreHL_symm m hm a b).mp hL
        have hg1 := hb.2.2.1; rw [hma] at hg1
        have hma_eq : ma = a := (beats_core_L_iff (hk := hk) hL (core_partner_mem hacc hma)).mp hg1
        have haτ : a = τ := (htok a).mp (hma.trans (congrArg Sum.inl hma_eq))
        subst haτ
        have hg2 := hb.2.2.2; rw [hmb] at hg2
        have hbeat := (beats_core_H_iff (hk := hk) hH' (core_partner_mem hacc hmb)).mp hg2
        exact ⟨b, mb, Or.inl ⟨rfl, rfl⟩, hL, hmb, hbeat⟩
    · exact absurd ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩
        (pad_not_blocking hp)
  · exact absurd hb (pad_not_blocking hp)

/-- `anyTarget m k` is `k`-stable for `anyProfile m hm k hk`. -/
theorem anyTarget_isKStable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    IsKStable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k (anyTarget m k) := by
  refine ⟨anyTarget_isAcceptable m hm k hk, fun u v hb => ?_⟩
  have hp : PadsMated (anyTarget m k) := fun c j b => rfl
  have htok : CoreSingle (anyTarget m k) (.top .fin0) := by
    intro c; rcases c with d | ⟨i, b⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | tp
    · cases d <;> simp [anyTarget, anyTargetFun]
    · cases b <;> simp [anyTarget, anyTargetFun]
    · cases s <;> cases b <;> simp [anyTarget, anyTargetFun]
    · cases tn <;> simp [anyTarget, anyTargetFun]
    · cases tp <;> simp [anyTarget, anyTargetFun]
  obtain ⟨b, _, _, hL, _, _⟩ :=
    kBlockingPair_token_elim (anyTarget_isAcceptable m hm k hk) hp htok hb
  simp [coreHL] at hL

theorem blockingMove_comm {α : Type*} [DecidableEq α] (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2])) := by
  apply Subtype.ext; apply Equiv.ext; intro x
  change blockingMoveFun μ i j x = blockingMoveFun μ j i x
  unfold blockingMoveFun
  by_cases hxi : x = i
  · subst hxi; simp [hij]
  · by_cases hxj : x = j
    · subst hxj; simp [hij.symm]
    · simp only [hxi, hxj, ↓reduceIte]
      by_cases h1 : x = μ.val i ∨ x = μ.val j
      · simp [h1, h1.symm]
      · have h2 : ¬(x = μ.val j ∨ x = μ.val i) := fun h => h1 h.symm
        simp [h1, h2]

/-- Single-token step elimination: every `k`-blocking step from a `PadsMated`/`CoreSingle`
matching takes `(τ, b)` with `b ∈ L(τ)`, `beatsHL b τ mb`, and yields `PadsMated μ'`,
`CoreSingle μ' mb`, and `IsAcceptable μ'`. -/
theorem step_token_elim {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (AnyV m k)} {τ : Core m}
    (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hstep : KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ μ') :
    ∃ (b mb : Core m) (hne : (.inl τ : AnyV m k) ≠ .inl b) (hnm : μ.val (.inl τ) ≠ .inl b),
      b ∈ (coreHL m hm τ).2 ∧ μ.val (.inl b) = .inl mb ∧ beatsHL m hm b τ mb ∧
      μ' = blockingMove μ hne hnm ∧
      IsAcceptable (anyGraph m hm k hk) μ' ∧ PadsMated μ' ∧ CoreSingle μ' mb := by
  rcases hstep with ⟨hacc, u, v, hb, rfl⟩
  obtain ⟨b, mb, huv, hL, hmb, hbeat⟩ := kBlockingPair_token_elim hacc hp htok hb
  have hτ : μ.val (.inl τ) = .inl τ := (htok τ).mpr rfl
  have hτb : τ ≠ b := fun h => (coreHL_nodup_disj_irr m hm τ).2.2.2.2 (h ▸ hL)
  have hne : (.inl τ : AnyV m k) ≠ .inl b := fun h => hτb (Sum.inl_injective h)
  have hnm : μ.val (.inl τ) ≠ .inl b := by rw [hτ]; exact hne
  have hbm_eq : blockingMove μ ((anyGraph m hm k hk).ne_of_adj hb.1) hb.2.1 =
      blockingMove μ hne hnm := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact blockingMove_comm μ _ _
  have hmb_ne_b : mb ≠ b := fun h => hτb.symm ((htok b).mp (hmb.trans (congrArg Sum.inl h)))
  have hmb_ne_τ : mb ≠ τ := fun h => by
    have h1 : μ.val (.inl τ) = .inl b := by rw [← h, ← hmb]; exact μ.2 (.inl b)
    exact hnm h1
  have hacc' : IsAcceptable (anyGraph m hm k hk) (blockingMove μ hne hnm) := by
    rw [← hbm_eq]
    exact blockingMove_isAcceptable hacc hb.1 hb.2.1
  have hp' : PadsMated (blockingMove μ hne hnm) := by
    intro c j d
    change blockingMoveFun μ (.inl τ) (.inl b) (.inr (c, j, d)) = .inr (c, j, !d)
    simp [blockingMoveFun, hτ, hmb, hp c j d]
  have htok' : CoreSingle (blockingMove μ hne hnm) mb := by
    intro c
    change blockingMoveFun μ (.inl τ) (.inl b) (.inl c) = .inl c ↔ c = mb
    unfold blockingMoveFun
    by_cases h1 : c = τ
    · subst h1; simp [hτb.symm, hmb_ne_τ.symm]
    · by_cases h2 : c = b
      · subst h2; simp [h1, hτb, hmb_ne_b.symm]
      · simp only [Sum.inl.injEq, h1, h2, ↓reduceIte, hτ, hmb]
        by_cases h3 : c = mb
        · subst h3; simp
        · simp only [h3, or_false, ↓reduceIte, iff_false]
          intro hc; exact h1 ((htok c).mp hc)
  exact ⟨b, mb, hne, hnm, hL, hmb, hbeat, hbm_eq, hbm_eq ▸ hacc', hbm_eq ▸ hp', hbm_eq ▸ htok'⟩

/-- Anti-stability lemma: if a vertex `τ` has an `L`-neighbor `y` whose `H`-list is
`[τ]`, then `τ` cannot be the unique single core vertex of a `k`-stable matching
under `PadsMated`. -/
private theorem not_kStable_of_uniqueH {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {τ y : Core m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hstab : IsKStable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ)
    (hyL : y ∈ (coreHL m hm τ).2) (hyH : (coreHL m hm y).1 = [τ]) : False := by
  obtain ⟨my, hmy⟩ := core_partner_of_padsMated hp y
  have hτ : μ.val (.inl τ) = .inl τ := (htok τ).mpr rfl
  have hy_ne_τ : y ≠ τ := fun h => (coreHL_nodup_disj_irr m hm τ).2.2.2.2 (h ▸ hyL)
  have hmy_ne_y : my ≠ y := fun h => hy_ne_τ ((htok y).mp (hmy.trans (congrArg Sum.inl h)))
  have hmy_ne_τ : my ≠ τ := fun h => by
    have : μ.val (.inl τ) = .inl y := by rw [← h, ← hmy]; exact μ.2 (.inl y)
    rw [hτ] at this; exact hy_ne_τ (Sum.inl_injective this.symm)
  have hmem := core_partner_mem hacc hmy
  have hmyL : my ∈ (coreHL m hm y).2 := by
    rcases hmem with h | h | h
    · exact absurd h hmy_ne_y
    · rw [hyH, List.mem_singleton] at h; exact absurd h hmy_ne_τ
    · exact h
  have hbeat : beatsHL m hm y τ my := by
    refine ⟨by simp [hyH], Or.inr ⟨hmyL, fun h2 _ => by simp [hyH] at h2⟩⟩
  exact hstab.2 (.inl τ) (.inl y) (kBlockingPair_token_mk hacc hτ hmy hyL hbeat)

/-- Every `k`-stable matching with `PadsMated` and a unique single core vertex `τ` must have
`τ = .top .fin0`. -/
theorem kStable_single_eq_fin0 {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (AnyV m k)} {τ : Core m}
    (hacc : IsAcceptable (anyGraph m hm k hk) μ) (hp : PadsMated μ) (htok : CoreSingle μ τ)
    (hstab : IsKStable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ) :
    τ = .top .fin0 := by
  have hτ : μ.val (.inl τ) = .inl τ := (htok τ).mpr rfl
  by_contra hne_fin0
  rcases τ with d | ⟨i, bn⟩ | ⟨i, s, b⟩ | ⟨i, t, tn⟩ | tp
  · cases d
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .drv .du) (by simp [coreHL]) (by simp [coreHL])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .bit ⟨0, hm⟩ .L) (by simp [coreHL]) (by simp [coreHL, prevU])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .drv .dw) (by simp [coreHL]) (by simp [coreHL])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .drv .dc) (by simp [coreHL]) (by simp [coreHL])
  · cases bn
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .splt i .L false) (by simp [coreHL]) (by simp [coreHL, splitSrc])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .splt i .p0 false) (by simp [coreHL]) (by simp [coreHL, splitSrc])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .splt i .p1 false) (by simp [coreHL]) (by simp [coreHL, splitSrc])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .splt i .s0 false) (by simp [coreHL]) (by simp [coreHL, splitSrc])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .splt i .r1 false) (by simp [coreHL]) (by simp [coreHL, splitSrc])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .splt i .r0 false) (by simp [coreHL]) (by simp [coreHL, splitSrc])
    · -- s1_i: non-blocking with r0_i forces μ(r0_i) = sb_p0_i; with c1_i forces μ(c1_i) = r0_i
      obtain ⟨mr, hmr⟩ := core_partner_of_padsMated hp (.bit i .r0)
      obtain ⟨mc, hmc⟩ := core_partner_of_padsMated hp (.bit i .c1)
      have hmr_ne : mr ≠ .bit i .r0 := fun h => by
        have := (htok (.bit i .r0)).mp (hmr.trans (congrArg Sum.inl h)); simp at this
      have hmr_nes : mr ≠ .bit i .s1 := fun h => by
        have := μ.2 (.inl (.bit i .r0)); rw [hmr, h, hτ] at this; simp at this
      have hmc_ne : mc ≠ .bit i .c1 := fun h => by
        have := (htok (.bit i .c1)).mp (hmc.trans (congrArg Sum.inl h)); simp at this
      have hmc_nes : mc ≠ .bit i .s1 := fun h => by
        have := μ.2 (.inl (.bit i .c1)); rw [hmc, h, hτ] at this; simp at this
      have hr0_eq : mr = .splt i .p0 true := by
        rcases core_partner_mem hacc hmr with h | h | h
        · exact absurd h hmr_ne
        · simp [coreHL] at h; exact h.resolve_left hmr_nes
        · exfalso
          exact hstab.2 (.inl (.bit i .s1)) (.inl (.bit i .r0))
            (kBlockingPair_token_mk hacc hτ hmr (by simp [coreHL])
              ⟨by simp [coreHL], Or.inr ⟨h, fun _ _ => Or.inl (by simp [coreHL])⟩⟩)
      have hc1_eq : mc = .bit i .r0 := by
        rcases core_partner_mem hacc hmc with h | h | h
        · exact absurd h hmc_ne
        · simp [coreHL] at h; exact h.resolve_left hmc_nes
        · exfalso
          exact hstab.2 (.inl (.bit i .s1)) (.inl (.bit i .c1))
            (kBlockingPair_token_mk hacc hτ hmc (by simp [coreHL])
              ⟨by simp [coreHL], Or.inr ⟨h, fun _ _ => Or.inl (by simp [coreHL])⟩⟩)
      have hcontra := μ.2 (.inl (.bit i .c1))
      rw [hmc, hc1_eq, hmr, hr0_eq] at hcontra; simp at hcontra
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .bit i .c2) (by simp [coreHL]) (by simp [coreHL])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .bit i .u) (by simp [coreHL]) (by simp [coreHL])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := nextL m i) (by simp [coreHL]) (by
        unfold nextL; split_ifs with h1
        · simp [coreHL, prevU]
        · simp [coreHL, Fin.ext_iff]; omega)
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .bit i .w) (by
        simp [coreHL]; split_ifs <;> simp) (by simp [coreHL])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .trap i .w .td) (by simp [coreHL]) (by simp [coreHL, trapTrig])
  · cases b
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .splt i s true) (by simp [coreHL]) (by simp [coreHL])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .trap i s.toTrap .td) (by simp [coreHL]) (by cases s <;> simp [coreHL, SplitId.toTrap, trapTrig])
  · cases tn
    · -- td: {ta, tb, tc} is an odd-size component with no external partner
      obtain ⟨ma, hma⟩ := core_partner_of_padsMated hp (.trap i t .ta)
      obtain ⟨mb, hmb⟩ := core_partner_of_padsMated hp (.trap i t .tb)
      have hma_ne : ma ≠ .trap i t .ta := fun h => by
        have := (htok (.trap i t .ta)).mp (hma.trans (congrArg Sum.inl h)); simp at this
      have hma_ned : ma ≠ .trap i t .td := fun h => by
        have := μ.2 (.inl (.trap i t .ta)); rw [hma, h, hτ] at this; simp at this
      have hmb_ne : mb ≠ .trap i t .tb := fun h => by
        have := (htok (.trap i t .tb)).mp (hmb.trans (congrArg Sum.inl h)); simp at this
      have hma_or : ma = .trap i t .tc ∨ ma = .trap i t .tb := by
        rcases core_partner_mem hacc hma with h | h | h
        · exact absurd h hma_ne
        · simp [coreHL] at h; exact Or.inl (h.resolve_left hma_ned)
        · simp [coreHL] at h; exact Or.inr h
      have hmb_or : mb = .trap i t .ta ∨ mb = .trap i t .tc := by
        rcases core_partner_mem hacc hmb with h | h | h
        · exact absurd h hmb_ne
        · simp [coreHL] at h; exact Or.inl h
        · simp [coreHL] at h; exact Or.inr h
      obtain ⟨mc, hmc⟩ := core_partner_of_padsMated hp (.trap i t .tc)
      have hmc_ne : mc ≠ .trap i t .tc := fun h => by
        have := (htok (.trap i t .tc)).mp (hmc.trans (congrArg Sum.inl h)); simp at this
      have hmc_or : mc = .trap i t .tb ∨ mc = .trap i t .ta := by
        rcases core_partner_mem hacc hmc with h | h | h
        · exact absurd h hmc_ne
        · simp [coreHL] at h; exact Or.inl h
        · simp [coreHL] at h; exact Or.inr h
      rcases hma_or with h1 | h1
      · have hc1 := μ.2 (.inl (.trap i t .ta)); rw [hma, h1, hmc] at hc1
        have hmc_a : mc = .trap i t .ta := Sum.inl_injective hc1
        rcases hmb_or with h2 | h2
        · have hb1 := μ.2 (.inl (.trap i t .tb)); rw [hmb, h2, hma, h1] at hb1; simp at hb1
        · have hb1 := μ.2 (.inl (.trap i t .tb)); rw [hmb, h2, hmc, hmc_a] at hb1; simp at hb1
      · have hb1 := μ.2 (.inl (.trap i t .ta)); rw [hma, h1, hmb] at hb1
        have hmb_a : mb = .trap i t .ta := Sum.inl_injective hb1
        rcases hmc_or with h2 | h2
        · have hc1 := μ.2 (.inl (.trap i t .tc)); rw [hmc, h2, hmb, hmb_a] at hc1; simp at hc1
        · have hc1 := μ.2 (.inl (.trap i t .tc)); rw [hmc, h2, hma, h1] at hc1; simp at hc1
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .trap i t .tb) (by simp [coreHL]) (by simp [coreHL])
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .trap i t .tc) (by simp [coreHL]) (by simp [coreHL])
    · -- tc: tb must match ta, so (tc, ta) blocks
      obtain ⟨mb, hmb⟩ := core_partner_of_padsMated hp (.trap i t .tb)
      have hmb_ne : mb ≠ .trap i t .tb := fun h => by
        have := (htok (.trap i t .tb)).mp (hmb.trans (congrArg Sum.inl h)); simp at this
      have hmb_nec : mb ≠ .trap i t .tc := fun h => by
        have := μ.2 (.inl (.trap i t .tb)); rw [hmb, h, hτ] at this; simp at this
      have hmb_a : mb = .trap i t .ta := by
        rcases core_partner_mem hacc hmb with h | h | h
        · exact absurd h hmb_ne
        · simp [coreHL] at h; exact h
        · simp [coreHL] at h; exact absurd h hmb_nec
      have hma : μ.val (.inl (.trap i t .ta)) = .inl (.trap i t .tb) := by
        have := μ.2 (.inl (.trap i t .tb)); rwa [hmb, hmb_a] at this
      exact hstab.2 (.inl (.trap i t .tc)) (.inl (.trap i t .ta))
        (kBlockingPair_token_mk hacc hτ hma (by simp [coreHL])
          ⟨by simp [coreHL], Or.inr ⟨by simp [coreHL], fun _ h2 => by simp [coreHL] at h2⟩⟩)
  · cases tp
    · exact not_kStable_of_uniqueH hacc hp htok hstab (y := .top .fin) (by simp [coreHL]) (by simp [coreHL])
    · obtain ⟨mf, hmf⟩ := core_partner_of_padsMated hp (.top .fin0)
      have hmf_ne : mf ≠ .top .fin0 := fun h => by
        have := (htok (.top .fin0)).mp (hmf.trans (congrArg Sum.inl h)); simp at this
      have hmf_nef : mf ≠ .top .fin := fun h => by
        have := μ.2 (.inl (.top .fin0)); rw [hmf, h, hτ] at this; simp at this
      rcases core_partner_mem hacc hmf with h | h | h
      · exact absurd h hmf_ne
      · simp [coreHL] at h; exact absurd h hmf_nef
      · simp [coreHL] at h
    · exact hne_fin0 rfl

end Roommates.Convergence.ShortestPathExpAny
