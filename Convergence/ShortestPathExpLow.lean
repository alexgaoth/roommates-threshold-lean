import Convergence.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-
# Exponential shortest `k`-blocking paths at maximum degree `2k + 1`

The public bound `kReachable_short_of_degree_le_two_mul` (`Convergence.ReachDeg2kShort`) proves
that at maximum degree at most `2 * k` (`k ≥ 1`), every matching reached from an acceptable start
matching `μ₀` is reached by a `k`-dynamics of length at most `n ^ 3`. For every `m ≥ 1` and
`k ≥ 2`, this file constructs on `N = (12 * m + 7) * (2 * k - 1)` vertices one acceptability graph
of maximum degree at most `2 * k + 1`, one strict incomplete-list preference profile, one
acceptable start matching `μ₀` (`lowStart`), and one `k`-stable matching `μ` (`lowTarget`)
reachable from `μ₀`, such that every `k`-dynamics from `μ₀` to `μ` has length at least `2 ^ m`.

## Construction

For every `m ≥ 1` and `k ≥ 2`, the vertex type `LowV m k` has
`N = (12 * m + 7) * (2 * k - 1)` vertices:
- `12 * m + 7` core vertices (`Core m`): a 4-vertex driver (`DrvNode`), `m` 12-vertex counter bits
  (`BitNode`), and a 3-vertex top termination gadget (`TopNode`), each with at most 2 high (`H`)
  and 2 low (`L`) core neighbors (`coreHL`), and
- `2 * (k - 1)` private pad vertices per core vertex, paired into `k - 1` pad pairs (`P0_j ↔ P1_j`)
  that stay matched under every `k`-blocking sequence starting from `lowStart` and supply the rank
  gaps needed so every `k`-blocking move involves the unique single core vertex and respects the
  `H`/`L` priority order, while keeping every vertex degree at most `2 * k + 1`.

## Main results

- `card_lowV`: `Fintype.card (LowV m k) = (12 * m + 7) * (2 * k - 1)`.
- `lowGraph_degree_le`: every vertex of `lowGraph m hm k hk` has degree at most `2 * k + 1`.
- `lowStart_isAcceptable`, `lowTarget_isAcceptable`, `lowTarget_isKStable`.
- `lowTarget_kReachable`: `KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k
  (lowStart m hm k) (lowTarget m k)`.
- `exp_le_length_of_dynamics_to_lowTarget`: every `k`-dynamics from `lowStart m hm k` to
  `lowTarget m k` has length at least `2 ^ m`.
- `exists_deg_two_mul_add_one_exp_shortest_path`: type-free existential statement on
  `Fin ((12 * m + 7) * (2 * k - 1))`.

## Scope and limits

- Fixes one target matching `μ` (`lowTarget`) and gives no exponential lower bound on sequences
  from `μ₀` to an arbitrary `k`-stable matching (from `lowStart`, another `k`-stable matching is
  reached in 7 moves for every `m ≥ 1`; compare `Convergence.ShortestPathExpDeg`, which bounds
  sequences to any `k`-stable matching at maximum degree at most `4 * k`).
- Gives one strict incomplete-list profile and one acceptable start matching `μ₀`; it gives no
  bound for arbitrary start matchings and makes no claim about `WeakConverges`.
- Does not cover `k = 1` (the core graph here already has maximum degree `4 > 2 * 1 + 1`) or
  `m = 0`.
- Makes no statement about the complexity of any decision problem at maximum degree `2 * k + 1`.
- Proves only the lower bound `2 ^ m ≤ h` (not an exact shortest-path length).
- Closest earlier work: M. Hoefer and L. Wagner, "Locally stable marriage with strict
  preferences", ICALP 2013, arXiv:1207.1265 (exponentially long shortest sequences in a matching
  dynamics model with a visibility rule).
-/

namespace Roommates.Convergence.ShortestPathExpLow

open Roommates Roommates.Convergence

/-- Driver gadget vertices (4 vertices). -/
inductive DrvNode : Type
  | dc | du | dv | dw
  deriving DecidableEq, Repr

/-- Per-bit counter vertices (12 vertices per bit). -/
inductive BitNode : Type
  | L | p0 | p1 | s0 | r1 | r0 | s1 | c1 | c2 | u | v | w
  deriving DecidableEq, Repr

/-- Top termination vertices (3 vertices). -/
inductive TopNode : Type
  | Lt | fin | fin0
  deriving DecidableEq, Repr

/-- Core vertices of the `m`-bit degree-`(2k + 1)` counter (`12 * m + 7` vertices). -/
inductive Core (m : ℕ) : Type
  | drv : DrvNode → Core m
  | bit : Fin m → BitNode → Core m
  | top : TopNode → Core m
  deriving DecidableEq, Repr

/-- Full vertex type: core vertices plus private pad pairs `(c, j, b)`. -/
abbrev LowV (m k : ℕ) : Type := Core m ⊕ (Core m × Fin (k - 1) × Bool)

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

private def coreEquiv (m : ℕ) : Core m ≃ (DrvNode ⊕ (Fin m × BitNode) ⊕ TopNode) where
  toFun | .drv d => .inl d | .bit i b => .inr (.inl (i, b)) | .top t => .inr (.inr t)
  invFun | .inl d => .drv d | .inr (.inl (i, b)) => .bit i b | .inr (.inr t) => .top t
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | _) <;> rfl

instance : Fintype DrvNode := Fintype.ofEquiv (Fin 4) drvEquiv.symm
instance : Fintype BitNode := Fintype.ofEquiv (Fin 12) bitEquiv.symm
instance : Fintype TopNode := Fintype.ofEquiv (Fin 3) topEquiv.symm
instance (m : ℕ) : Fintype (Core m) := Fintype.ofEquiv _ (coreEquiv m).symm

/-- The vertex count of `LowV m k` is `(12 * m + 7) * (2 * k - 1)` for `k ≥ 2`. -/
theorem card_lowV (m k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (LowV m k) = (12 * m + 7) * (2 * k - 1) := by
  have hc : Fintype.card (Core m) = 12 * m + 7 := by
    rw [Fintype.card_congr (coreEquiv m)]
    simp [Fintype.card_sum, Fintype.card_prod,
      Fintype.card_congr drvEquiv, Fintype.card_congr bitEquiv, Fintype.card_congr topEquiv]
    omega
  simp [LowV, Fintype.card_sum, Fintype.card_prod, hc]
  have h2k : (k - 1) * 2 + 1 = 2 * k - 1 := by omega
  rw [← h2k]
  ring

section ListProfile

variable {α : Type*} [Fintype α] [DecidableEq α]

private def listGraph (pref : α → List α) (hirr : ∀ u, u ∉ pref u)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) : SimpleGraph α where
  Adj u v := v ∈ pref u
  symm u v h := hsymm u v h
  loopless u h := hirr u h

private instance listGraphDec (pref : α → List α) (hirr : ∀ u, u ∉ pref u)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) :
    DecidableRel (listGraph pref hirr hsymm).Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ pref u))

private def listRank (pref : α → List α) (u v : α) : ℕ :=
  (pref u).idxOf v + 1

private def listProfile (pref : α → List α) (hnodup : ∀ u, (pref u).Nodup)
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

private theorem listGraph_degree (pref : α → List α) (hnodup : ∀ u, (pref u).Nodup)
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

/-- High (`H`) and low (`L`) core neighbor lists for each core vertex (`m ≥ 1`). -/
def coreHL (m : ℕ) (hm : 1 ≤ m) : Core m → List (Core m) × List (Core m)
  | .drv .dc => ([.drv .dw], [.drv .du])
  | .drv .du => ([.drv .dc], [.bit ⟨0, hm⟩ .L])
  | .drv .dv => ([.bit ⟨0, hm⟩ .r0, .bit ⟨0, hm⟩ .r1], [.drv .dw])
  | .drv .dw => ([.drv .dv], [.drv .dc])
  | .bit i .L  => ([prevU m i], [.bit i .p0, .bit i .p1])
  | .bit i .p0 => ([.bit i .c1, .bit i .L], [.bit i .r0, .bit i .s0])
  | .bit i .p1 => ([.bit i .s0, .bit i .L], [.bit i .r1, .bit i .s1])
  | .bit i .s0 => ([.bit i .p0, .bit i .r1], [.bit i .s1, .bit i .p1])
  | .bit i .r1 => ([.bit i .w, .bit i .p1], [.bit i .s0, prevV m i])
  | .bit i .r0 => ([.bit i .s1, .bit i .p0], [.bit i .c1, prevV m i])
  | .bit i .s1 => ([.bit i .p1, .bit i .s0], [.bit i .r0, .bit i .c1])
  | .bit i .c1 => ([.bit i .s1, .bit i .r0], [.bit i .c2, .bit i .p0])
  | .bit i .c2 => ([.bit i .c1], [.bit i .u])
  | .bit i .u  => ([.bit i .c2], [nextL m i])
  | .bit i .v  =>
      if h : i.val + 1 < m then ([.bit ⟨i.val + 1, h⟩ .r0, .bit ⟨i.val + 1, h⟩ .r1], [.bit i .w])
      else ([], [.bit i .w])
  | .bit i .w  => ([.bit i .v], [.bit i .r1])
  | .top .Lt   => ([.bit ⟨m - 1, by omega⟩ .u], [.top .fin])
  | .top .fin  => ([.top .Lt], [.top .fin0])
  | .top .fin0 => ([.top .fin], [])

private def padSeg (m k : ℕ) (c : Core m) (b : Bool) (n : ℕ) (hn : n ≤ k - 1) : List (LowV m k) :=
  (List.finRange n).map (fun j => .inr (c, ⟨j.val, by omega⟩, b))

private def gap0 {m : ℕ} (k : ℕ) (hs ls : List (Core m)) : ℕ :=
  if hs.isEmpty then 0 else if hs.length = 2 ∧ ls.length = 2 then k - 2 else k - 1

private def makeList (m k : ℕ) (c : Core m) (hs ls : List (Core m)) : List (LowV m k) :=
  if ls.isEmpty then
    hs.map .inl ++ padSeg m k c false (k - 1) le_rfl
  else
    hs.map .inl ++ padSeg m k c false (gap0 k hs ls) (by unfold gap0; split_ifs <;> omega) ++
      ls.map .inl ++ padSeg m k c true (k - 1) le_rfl

private def padInList (m k : ℕ) (hs ls : List (Core m)) (j : Fin (k - 1)) (b : Bool) : Bool :=
  if ls.isEmpty then !b
  else if b then true
  else decide (j.val < gap0 k hs ls)

/-- Strict preference list of each agent in `LowV m k`. -/
def lowPref (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : LowV m k → List (LowV m k)
  | .inl c => makeList m k c (coreHL m hm c).1 (coreHL m hm c).2
  | .inr (c, j, b) =>
      if padInList m k (coreHL m hm c).1 (coreHL m hm c).2 j b then
        [.inr (c, j, !b), .inl c]
      else
        [.inr (c, j, !b)]

private theorem padSeg_length (m k : ℕ) (c : Core m) (b : Bool) (n : ℕ) (hn : n ≤ k - 1) :
    (padSeg m k c b n hn).length = n := by
  simp [padSeg]

private theorem padSeg_nodup (m k : ℕ) (c : Core m) (b : Bool) (n : ℕ) (hn : n ≤ k - 1) :
    (padSeg m k c b n hn).Nodup := by
  unfold padSeg
  refine (List.nodup_finRange n).map ?_
  intro a a' h
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Fin.ext h.2.1

private theorem mem_padSeg {m k : ℕ} {c : Core m} {b : Bool} {n : ℕ} {hn : n ≤ k - 1}
    {x : LowV m k} :
    x ∈ padSeg m k c b n hn ↔ ∃ j : Fin (k - 1), j.val < n ∧ x = .inr (c, j, b) := by
  simp only [padSeg, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.val, by omega⟩, a.isLt, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j.val, hj⟩, rfl⟩

private theorem coreHL_len (m : ℕ) (hm : 1 ≤ m) (c : Core m) :
    (coreHL m hm c).1.length ≤ 2 ∧ (coreHL m hm c).2.length ≤ 2 := by
  rcases c with d | ⟨i, b⟩ | t
  · cases d <;> simp [coreHL]
  · cases b <;> simp [coreHL]
    split_ifs <;> simp
  · cases t <;> simp [coreHL]

private theorem coreHL_nodup_disj_irr (m : ℕ) (hm : 1 ≤ m) (c : Core m) :
    (coreHL m hm c).1.Nodup ∧ (coreHL m hm c).2.Nodup ∧
    (∀ x, x ∈ (coreHL m hm c).1 → x ∉ (coreHL m hm c).2) ∧
    c ∉ (coreHL m hm c).1 ∧ c ∉ (coreHL m hm c).2 := by
  rcases c with d | ⟨i, b⟩ | t
  · cases d <;> simp [coreHL]
  · cases b <;> simp [coreHL, prevU, prevV, nextL] <;> (try split_ifs) <;> simp
  · cases t <;> simp [coreHL]

private theorem coreHL_symm_mp (m : ℕ) (hm : 1 ≤ m) {c d : Core m}
    (h : d ∈ (coreHL m hm c).2) : c ∈ (coreHL m hm d).1 := by
  rcases c with cd | ⟨i, cb⟩ | ct
  · cases cd <;> simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      subst h <;> simp [coreHL, prevU]
  · cases cb <;> simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl
      · simp [coreHL]
      · simp only [prevV]; split_ifs with h0
        · simp [coreHL]; ext; exact h0
        · simp only [coreHL, show i.val - 1 + 1 < m by omega, ↓reduceDIte, List.mem_cons]
          right; left; congr 1; ext; simp; omega
    · rcases h with rfl | rfl
      · simp [coreHL]
      · simp only [prevV]; split_ifs with h0
        · simp [coreHL]; ext; exact h0
        · simp only [coreHL, show i.val - 1 + 1 < m by omega, ↓reduceDIte, List.mem_cons]
          left; congr 1; ext; simp; omega
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · subst h; simp [coreHL]
    · subst h; simp only [nextL]; split_ifs with h1
      · simp [coreHL, prevU]
      · simp only [coreHL, List.mem_cons]; left; congr 1; ext; simp; omega
    · split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        subst h <;> simp [coreHL]
    · subst h; simp [coreHL]
  · cases ct <;> simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at h
    · subst h; simp [coreHL]
    · subst h; simp [coreHL]

private theorem coreHL_symm_mpr (m : ℕ) (hm : 1 ≤ m) {c d : Core m}
    (h : c ∈ (coreHL m hm d).1) : d ∈ (coreHL m hm c).2 := by
  rcases d with dd | ⟨j, db⟩ | dt
  · cases dd <;> simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at h
    · subst h; simp [coreHL]
    · subst h; simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL, prevV]
    · subst h; simp [coreHL]
  · cases db <;> simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at h
    · subst h; simp only [prevU]; split_ifs with h0
      · simp [coreHL]; ext; omega
      · simp only [coreHL, nextL, show j.val - 1 + 1 < m by omega, ↓reduceDIte, List.mem_cons]
        left; congr 1; ext; simp; omega
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · rcases h with rfl | rfl <;> simp [coreHL]
    · subst h; simp [coreHL]
    · subst h; simp [coreHL]
    · split_ifs at h with h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;>
          simp only [coreHL, prevV, show ¬(j.val + 1 = 0) by omega, ↓reduceDIte, List.mem_cons] <;>
          simp
      · simp at h
    · subst h; simp [coreHL]; split_ifs <;> simp
  · cases dt <;> simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at h
    · subst h; simp only [coreHL, nextL, show ¬(m - 1 + 1 < m) by omega, ↓reduceDIte, List.mem_cons]
      left; trivial
    · subst h; simp [coreHL]
    · subst h; simp [coreHL]

private theorem coreHL_symm (m : ℕ) (hm : 1 ≤ m) (c d : Core m) :
    d ∈ (coreHL m hm c).2 ↔ c ∈ (coreHL m hm d).1 :=
  ⟨coreHL_symm_mp m hm, coreHL_symm_mpr m hm⟩

private theorem mem_makeList_inl {m k : ℕ} {c d : Core m} {hs ls : List (Core m)} :
    (.inl d : LowV m k) ∈ makeList m k c hs ls ↔ d ∈ hs ∨ d ∈ ls := by
  unfold makeList
  by_cases he : ls.isEmpty
  · simp [List.isEmpty_iff.mp he, mem_padSeg]
  · simp [he, mem_padSeg]

private theorem mem_makeList_inr {m k : ℕ} {c d : Core m} {hs ls : List (Core m)}
    {j : Fin (k - 1)} {b : Bool} :
    (.inr (d, j, b) : LowV m k) ∈ makeList m k c hs ls ↔
      d = c ∧ padInList m k hs ls j b = true := by
  unfold makeList padInList
  by_cases he : ls.isEmpty
  · simp only [he, ↓reduceIte, List.mem_append, List.mem_map, mem_padSeg,
      Sum.inr.injEq, Prod.mk.injEq, Bool.not_eq_true']
    constructor
    · rintro (⟨_, _, h⟩ | ⟨j', _, h1, _, h3⟩)
      · cases h
      · exact ⟨h1, h3⟩
    · rintro ⟨rfl, rfl⟩
      right; exact ⟨j, j.isLt, rfl, rfl, rfl⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map, mem_padSeg]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    · constructor
      · rintro (((⟨_, _, h⟩ | ⟨j', hj', h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩)
        · cases h
        · cases h; exact ⟨rfl, hj'⟩
        · cases h
        · cases h
      · rintro ⟨rfl, hj⟩
        left; left; right; exact ⟨j, hj, rfl⟩
    · constructor
      · rintro (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨j', _, h⟩)
        · cases h
        · cases h
        · cases h
        · cases h; exact ⟨rfl, trivial⟩
      · rintro ⟨rfl, _⟩
        right; exact ⟨j, j.isLt, rfl⟩

private theorem makeList_length_le {m k : ℕ} (hk : 2 ≤ k) (c : Core m)
    {hs ls : List (Core m)} (hh : hs.length ≤ 2) (hl : ls.length ≤ 2) :
    (makeList m k c hs ls).length ≤ 2 * k + 1 := by
  unfold makeList
  by_cases he : ls.isEmpty
  · simp [he, padSeg_length]; omega
  · simp only [he, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_map,
      padSeg_length, gap0]
    split_ifs with h1 h2
    · rw [List.isEmpty_iff.mp h1]; simp; omega
    · omega
    · omega

private theorem makeList_nodup {m k : ℕ} (c : Core m) {hs ls : List (Core m)}
    (hh : hs.Nodup) (hl : ls.Nodup) (hd : ∀ x, x ∈ hs → x ∉ ls) :
    (makeList m k c hs ls).Nodup := by
  unfold makeList
  by_cases he : ls.isEmpty
  · simp only [he, ↓reduceIte, List.nodup_append]
    refine ⟨hh.map Sum.inl_injective, padSeg_nodup _ _ _ _ _ _, ?_⟩
    intro a ha b hb hab; subst hab
    simp only [List.mem_map, mem_padSeg] at ha hb
    rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, h⟩; cases h
  · simp only [he, Bool.false_eq_true, ↓reduceIte, List.nodup_append]
    refine ⟨⟨⟨hh.map Sum.inl_injective, padSeg_nodup _ _ _ _ _ _, ?_⟩,
      hl.map Sum.inl_injective, ?_⟩, padSeg_nodup _ _ _ _ _ _, ?_⟩
    · intro a ha b hb hab; subst hab
      simp only [List.mem_map, mem_padSeg] at ha hb
      rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, h⟩; cases h
    · intro a ha b hb hab; subst hab
      simp only [List.mem_append, List.mem_map, mem_padSeg] at ha hb
      rcases hb with ⟨x, hx, rfl⟩
      rcases ha with ⟨y, hy, hyx⟩ | ⟨_, _, h⟩
      · cases hyx; exact hd x hy hx
      · cases h
    · intro a ha b hb hab; subst hab
      simp only [List.mem_append, List.mem_map, mem_padSeg] at ha hb
      rcases hb with ⟨j, _, rfl⟩
      rcases ha with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h

private theorem lowPref_nodup (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (v : LowV m k) :
    (lowPref m hm k v).Nodup := by
  rcases v with c | ⟨c, j, b⟩
  · have h := coreHL_nodup_disj_irr m hm c
    exact makeList_nodup c h.1 h.2.1 h.2.2.1
  · simp only [lowPref]; split_ifs <;> simp

private theorem lowPref_irrefl (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (v : LowV m k) :
    v ∉ lowPref m hm k v := by
  rcases v with c | ⟨c, j, b⟩
  · simp only [lowPref, mem_makeList_inl]
    have h := coreHL_nodup_disj_irr m hm c
    rintro (h1 | h2)
    · exact h.2.2.2.1 h1
    · exact h.2.2.2.2 h2
  · simp only [lowPref]; split_ifs <;> simp

private theorem lowPref_symm (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (u v : LowV m k) :
    v ∈ lowPref m hm k u → u ∈ lowPref m hm k v := by
  rcases u with c | ⟨c, j, b⟩ <;> rcases v with d | ⟨d, j', b'⟩
  · simp only [lowPref, mem_makeList_inl]
    rintro (h | h)
    · right; exact (coreHL_symm m hm d c).mpr h
    · left; exact (coreHL_symm m hm c d).mp h
  · simp only [lowPref, mem_makeList_inr]
    rintro ⟨rfl, hp⟩
    simp [hp]
  · simp only [lowPref, mem_makeList_inr]
    split_ifs with hp <;> simp
    rintro rfl; exact ⟨rfl, hp⟩
  · simp only [lowPref]
    intro h
    have hEq : d = c ∧ j' = j ∧ b' = !b := by
      split_ifs at h <;> simp at h <;> exact h
    rcases hEq with ⟨rfl, rfl, rfl⟩
    split_ifs <;> simp

/-- Acceptability graph of the degree-`(2k + 1)` counter on `LowV m k`. -/
def lowGraph (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (_hk : 2 ≤ k) : SimpleGraph (LowV m k) :=
  listGraph (lowPref m hm k) (lowPref_irrefl m hm k) (lowPref_symm m hm k)

instance (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    DecidableRel (lowGraph m hm k hk).Adj :=
  listGraphDec (lowPref m hm k) (lowPref_irrefl m hm k) (lowPref_symm m hm k)

/-- Strict incomplete-list preference profile on `lowGraph m hm k hk`. -/
def lowProfile (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    GraphProfile (lowGraph m hm k hk) :=
  listProfile (lowPref m hm k) (lowPref_nodup m hm k)
    (lowPref_irrefl m hm k) (lowPref_symm m hm k)

private def lowStartFun (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : LowV m k → LowV m k
  | .inr (c, j, b) => .inr (c, j, !b)
  | .inl (.drv .dc) => .inl (.drv .du)
  | .inl (.drv .du) => .inl (.drv .dc)
  | .inl (.drv .dv) => .inl (.drv .dw)
  | .inl (.drv .dw) => .inl (.drv .dv)
  | .inl (.bit i .L) => if h : i.val = 0 then .inl (.bit i .L) else .inl (.bit ⟨i.val - 1, by omega⟩ .u)
  | .inl (.bit i .p0) => .inl (.bit i .s0)
  | .inl (.bit i .s0) => .inl (.bit i .p0)
  | .inl (.bit i .p1) => .inl (.bit i .r1)
  | .inl (.bit i .r1) => .inl (.bit i .p1)
  | .inl (.bit i .s1) => .inl (.bit i .r0)
  | .inl (.bit i .r0) => .inl (.bit i .s1)
  | .inl (.bit i .c1) => .inl (.bit i .c2)
  | .inl (.bit i .c2) => .inl (.bit i .c1)
  | .inl (.bit i .u) => .inl (nextL m i)
  | .inl (.bit i .v) => .inl (.bit i .w)
  | .inl (.bit i .w) => .inl (.bit i .v)
  | .inl (.top .Lt) => .inl (.bit ⟨m - 1, by omega⟩ .u)
  | .inl (.top .fin) => .inl (.top .fin0)
  | .inl (.top .fin0) => .inl (.top .fin)

private def lowTargetFun (m : ℕ) (k : ℕ) : LowV m k → LowV m k
  | .inr (c, j, b) => .inr (c, j, !b)
  | .inl (.drv .dc) => .inl (.drv .du)
  | .inl (.drv .du) => .inl (.drv .dc)
  | .inl (.drv .dv) => .inl (.drv .dw)
  | .inl (.drv .dw) => .inl (.drv .dv)
  | .inl (.bit i .L) => .inl (.bit i .p1)
  | .inl (.bit i .p1) => .inl (.bit i .L)
  | .inl (.bit i .p0) => .inl (.bit i .r0)
  | .inl (.bit i .r0) => .inl (.bit i .p0)
  | .inl (.bit i .s0) => .inl (.bit i .r1)
  | .inl (.bit i .r1) => .inl (.bit i .s0)
  | .inl (.bit i .s1) => .inl (.bit i .c1)
  | .inl (.bit i .c1) => .inl (.bit i .s1)
  | .inl (.bit i .c2) => .inl (.bit i .u)
  | .inl (.bit i .u) => .inl (.bit i .c2)
  | .inl (.bit i .v) => .inl (.bit i .w)
  | .inl (.bit i .w) => .inl (.bit i .v)
  | .inl (.top .Lt) => .inl (.top .fin)
  | .inl (.top .fin) => .inl (.top .Lt)
  | .inl (.top .fin0) => .inl (.top .fin0)

private theorem lowStartFun_involutive (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    Function.Involutive (lowStartFun m hm k) := by
  intro x
  rcases x with (d | ⟨i, b⟩ | t) | ⟨c, j, b⟩
  · cases d <;> rfl
  · cases b <;> simp only [lowStartFun, nextL]
    · split_ifs with h1
      · simp [h1]
      · have h2 : i.val - 1 + 1 < m := by omega
        simp only [h2, ↓reduceDIte]
        congr 2; ext; simp; omega
    · split_ifs with h1
      · simp
      · simp
        ext; simp; omega
  · cases t <;> simp only [lowStartFun, nextL]
    · split_ifs with h1
      · omega
      · rfl
  · simp [lowStartFun]

private theorem lowTargetFun_involutive (m : ℕ) (k : ℕ) :
    Function.Involutive (lowTargetFun m k) := by
  intro x
  rcases x with (d | ⟨i, b⟩ | t) | ⟨c, j, b⟩
  · cases d <;> rfl
  · cases b <;> rfl
  · cases t <;> rfl
  · simp [lowTargetFun]

/-- Initial matching `μ₀` (unique single agent `L_0`; every bit in `M0`). -/
def lowStart (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : Matching (LowV m k) :=
  ⟨(lowStartFun_involutive m hm k).toPerm _, lowStartFun_involutive m hm k⟩

/-- Target matching `μ` (unique single agent `fin0`; every bit in `Call`; `k`-stable). -/
def lowTarget (m : ℕ) (k : ℕ) : Matching (LowV m k) :=
  ⟨(lowTargetFun_involutive m k).toPerm _, lowTargetFun_involutive m k⟩

/-- Maximum degree of `lowGraph m hm k hk` is at most `2 * k + 1`. -/
theorem lowGraph_degree_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) (v : LowV m k) :
    (lowGraph m hm k hk).degree v ≤ 2 * k + 1 := by
  have hdeg : (lowGraph m hm k hk).degree v = (lowPref m hm k v).length :=
    listGraph_degree (lowPref m hm k) (lowPref_nodup m hm k)
      (lowPref_irrefl m hm k) (lowPref_symm m hm k) v
  rw [hdeg]
  rcases v with c | ⟨c, j, b⟩
  · have h := coreHL_len m hm c
    exact makeList_length_le hk c h.1 h.2
  · simp only [lowPref]; split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- `lowStart` is an acceptable matching of `lowGraph`. -/
theorem lowStart_isAcceptable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    IsAcceptable (lowGraph m hm k hk) (lowStart m hm k) := by
  intro v
  show (lowStart m hm k).val v = v ∨ (lowStart m hm k).val v ∈ lowPref m hm k v
  rcases v with (d | ⟨i, b⟩ | t) | ⟨c, j, b⟩
  · cases d <;> right <;> simp [lowStart, lowStartFun, lowPref, mem_makeList_inl, coreHL]
  · cases b
    · by_cases h0 : i.val = 0
      · left; simp [lowStart, lowStartFun, h0]
      · right; simp [lowStart, lowStartFun, h0, lowPref, mem_makeList_inl, coreHL, prevU]
    all_goals
      right; simp [lowStart, lowStartFun, lowPref, mem_makeList_inl, coreHL]
      try (split_ifs <;> simp)
  · cases t <;> right <;> simp [lowStart, lowStartFun, lowPref, mem_makeList_inl, coreHL]
  · right; simp only [lowPref]; split_ifs <;> simp [lowStart, lowStartFun]

/-- `lowTarget` is an acceptable matching of `lowGraph`. -/
theorem lowTarget_isAcceptable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    IsAcceptable (lowGraph m hm k hk) (lowTarget m k) := by
  intro v
  show (lowTarget m k).val v = v ∨ (lowTarget m k).val v ∈ lowPref m hm k v
  rcases v with (d | ⟨i, b⟩ | t) | ⟨c, j, b⟩
  · cases d <;> right <;> simp [lowTarget, lowTargetFun, lowPref, mem_makeList_inl, coreHL]
  · cases b <;> right <;> simp [lowTarget, lowTargetFun, lowPref, mem_makeList_inl, coreHL]
    · split_ifs <;> simp
  · cases t
    · right; simp [lowTarget, lowTargetFun, lowPref, mem_makeList_inl, coreHL]
    · right; simp [lowTarget, lowTargetFun, lowPref, mem_makeList_inl, coreHL]
    · left; simp [lowTarget, lowTargetFun]
  · right; simp only [lowPref]; split_ifs <;> simp [lowTarget, lowTargetFun]

private theorem idxOf_append_left {α : Type*} [DecidableEq α] {l1 l2 : List α} {a : α}
    (ha : a ∈ l1) : (l1 ++ l2).idxOf a = l1.idxOf a := by
  induction l1 with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp only [beq_eq_false_iff_ne.mpr hxa, cond_false]
      have ha' : a ∈ xs := by
        simp only [List.mem_cons] at ha
        exact ha.resolve_left (Ne.symm hxa)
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

private theorem rank_core_H {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c x : Core m}
    (hx : x ∈ (coreHL m hm c).1) :
    (lowProfile m hm k hk).rank (.inl c) (.inl x) = (coreHL m hm c).1.idxOf x + 1 := by
  simp only [lowProfile, listProfile, GraphProfile.ofSurj_rank, listRank, lowPref]
  unfold makeList
  by_cases he : (coreHL m hm c).2.isEmpty
  · simp only [he, ↓reduceIte]
    rw [idxOf_append_left (List.mem_map_of_mem hx), idxOf_map_inj Sum.inl_injective]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [idxOf_append_left (List.mem_map_of_mem hx), idxOf_map_inj Sum.inl_injective]

private theorem rank_core_L {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c x : Core m}
    (hx : x ∈ (coreHL m hm c).2) :
    (lowProfile m hm k hk).rank (.inl c) (.inl x) =
      (coreHL m hm c).1.length + gap0 k (coreHL m hm c).1 (coreHL m hm c).2 +
        (coreHL m hm c).2.idxOf x + 1 := by
  have hne : (coreHL m hm c).2.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hx
  simp only [lowProfile, listProfile, GraphProfile.ofSurj_rank, listRank, lowPref]
  unfold makeList
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hnotH : x ∉ (coreHL m hm c).1 := fun h => (coreHL_nodup_disj_irr m hm c).2.2.1 x h hx
  have h1 : (.inl x : LowV m k) ∉ (coreHL m hm c).1.map .inl := by simpa using hnotH
  have h2 : (.inl x : LowV m k) ∉ padSeg m k c false (gap0 k (coreHL m hm c).1 (coreHL m hm c).2)
      (by unfold gap0; split_ifs <;> omega) := by simp [mem_padSeg]
  rw [idxOf_append_left, idxOf_append_right]
  · rw [idxOf_map_inj Sum.inl_injective]
    simp [padSeg_length]
  · simp [h1, h2]
  · simp [List.mem_map_of_mem hx]

private theorem rank_core_self {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} (c : Core m) :
    (lowProfile m hm k hk).rank (.inl c) (.inl c) =
      (makeList m k c (coreHL m hm c).1 (coreHL m hm c).2).length + 1 := by
  have h := (lowProfile m hm k hk).rank_self (.inl c)
  have hdeg : (lowGraph m hm k hk).degree (.inl c) = (lowPref m hm k (.inl c)).length :=
    listGraph_degree (lowPref m hm k) (lowPref_nodup m hm k)
      (lowPref_irrefl m hm k) (lowPref_symm m hm k) (.inl c)
  rw [h, hdeg]; rfl

private theorem beats_core_L_iff {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c x y : Core m}
    (hx : x ∈ (coreHL m hm c).2)
    (hy : y = c ∨ y ∈ (coreHL m hm c).1 ∨ y ∈ (coreHL m hm c).2) :
    (lowProfile m hm k hk).rank (.inl c) (.inl x) + k ≤
      (lowProfile m hm k hk).rank (.inl c) (.inl y) ↔ y = c := by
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
private def beatsHL (m : ℕ) (hm : 1 ≤ m) (c x y : Core m) : Prop :=
  let hs := (coreHL m hm c).1
  let ls := (coreHL m hm c).2
  x ∈ hs ∧ (y = c ∨ (y ∈ ls ∧ (hs.length = 2 → ls.length = 2 →
    hs.idxOf x = 0 ∨ ls.idxOf y = 1)))

private theorem beats_core_H_iff {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c x y : Core m}
    (hx : x ∈ (coreHL m hm c).1)
    (hy : y = c ∨ y ∈ (coreHL m hm c).1 ∨ y ∈ (coreHL m hm c).2) :
    (lowProfile m hm k hk).rank (.inl c) (.inl x) + k ≤
      (lowProfile m hm k hk).rank (.inl c) (.inl y) ↔ beatsHL m hm c x y := by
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

private def PadsMated {m k : ℕ} (μ : Matching (LowV m k)) : Prop :=
  ∀ c j b, μ.val (.inr (c, j, b)) = .inr (c, j, !b)

private theorem core_partner_of_padsMated {m k : ℕ} {μ : Matching (LowV m k)}
    (hp : PadsMated μ) (c : Core m) : ∃ d : Core m, μ.val (.inl c) = .inl d := by
  cases h : μ.val (.inl c) with
  | inl d => exact ⟨d, rfl⟩
  | inr p =>
    rcases p with ⟨c', j', b'⟩
    have h1 := μ.2 (.inl c)
    rw [h, hp c' j' b'] at h1
    cases h1

private theorem pad_not_blocking {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hp : PadsMated μ) {c : Core m} {j : Fin (k - 1)} {b : Bool}
    {v : LowV m k} :
    ¬ IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (.inr (c, j, b)) v := by
  intro hb
  have hr : (lowProfile m hm k hk).rank (.inr (c, j, b)) (μ.val (.inr (c, j, b))) = 1 := by
    rw [hp c j b]
    simp only [lowProfile, listProfile, GraphProfile.ofSurj_rank, listRank, lowPref]
    split_ifs <;> simp
  have hpos := (lowProfile m hm k hk).rank_pos (.inr (c, j, b)) v hb.1
  have hgain := hb.2.2.1
  omega

private theorem core_partner_mem {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hacc : IsAcceptable (lowGraph m hm k hk) μ)
    {c d : Core m} (hcd : μ.val (.inl c) = .inl d) :
    d = c ∨ d ∈ (coreHL m hm c).1 ∨ d ∈ (coreHL m hm c).2 := by
  rcases hacc (.inl c) with hself | hadj
  · left; rw [hcd] at hself; exact Sum.inl_injective hself
  · right
    rw [hcd] at hadj
    exact (mem_makeList_inl (m := m) (k := k)).mp hadj

private theorem kBlockingPair_token_mk {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hacc : IsAcceptable (lowGraph m hm k hk) μ)
    {τ b mb : Core m} (hτ : μ.val (.inl τ) = .inl τ) (hb : μ.val (.inl b) = .inl mb)
    (hL : b ∈ (coreHL m hm τ).2) (hbeat : beatsHL m hm b τ mb) :
    IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (.inl τ) (.inl b) := by
  have hadj : (lowGraph m hm k hk).Adj (.inl τ) (.inl b) :=
    (mem_makeList_inl (m := m) (k := k)).mpr (Or.inr hL)
  have hne : μ.val (.inl τ) ≠ .inl b := by
    rw [hτ]; intro h; exact (coreHL_nodup_disj_irr m hm τ).2.2.2.2 (Sum.inl_injective h.symm ▸ hL)
  have hH : τ ∈ (coreHL m hm b).1 := (coreHL_symm m hm τ b).mp hL
  refine ⟨hadj, hne, ?_, ?_⟩
  · rw [hτ]
    exact (beats_core_L_iff (hk := hk) hL (Or.inl rfl)).mpr rfl
  · rw [hb]
    exact (beats_core_H_iff (hk := hk) hH (core_partner_mem hacc hb)).mpr hbeat

private theorem kBlockingPair_token_elim {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hacc : IsAcceptable (lowGraph m hm k hk) μ) (hp : PadsMated μ)
    {τ : Core m} (htok : ∀ c : Core m, μ.val (.inl c) = .inl c ↔ c = τ)
    {u v : LowV m k}
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ u v) :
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

/-- `lowTarget` is `k`-stable for `lowProfile`. -/
theorem lowTarget_isKStable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    IsKStable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k (lowTarget m k) := by
  refine ⟨lowTarget_isAcceptable m hm k hk, fun u v hb => ?_⟩
  have hp : PadsMated (lowTarget m k) := fun c j b => rfl
  have htok : ∀ c : Core m, (lowTarget m k).val (.inl c) = .inl c ↔ c = .top .fin0 := by
    intro c; rcases c with d | ⟨i, b⟩ | t
    · cases d <;> simp [lowTarget, lowTargetFun]
    · cases b <;> simp [lowTarget, lowTargetFun]
    · cases t <;> simp [lowTarget, lowTargetFun]
  obtain ⟨b, _, _, hL, _, _⟩ :=
    kBlockingPair_token_elim (lowTarget_isAcceptable m hm k hk) hp htok hb
  simp [coreHL] at hL

private theorem padsMated_step {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} (hp : PadsMated μ)
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    PadsMated μ' := by
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  have hu : ∃ a : Core m, u = .inl a := by
    cases u with
    | inl a => exact ⟨a, rfl⟩
    | inr p => rcases p with ⟨c, j, b⟩; exact absurd hb (pad_not_blocking hp)
  have hv : ∃ b : Core m, v = .inl b := by
    cases v with
    | inl b => exact ⟨b, rfl⟩
    | inr p =>
      rcases p with ⟨c, j, b⟩
      exact absurd ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩
        (pad_not_blocking hp)
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  obtain ⟨ma, hma⟩ := core_partner_of_padsMated hp a
  obtain ⟨mb, hmb⟩ := core_partner_of_padsMated hp b
  intro c j d
  simp [blockingMove, blockingMoveFun, hma, hmb, hp c j d]

private theorem core_H_partner_frozen {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} {a b ma : Core m}
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (.inl a) (.inl b))
    (hma : μ.val (.inl a) = .inl ma) (hH : ma ∈ (coreHL m hm a).1) : False := by
  have hadj : b ∈ (coreHL m hm a).1 ∨ b ∈ (coreHL m hm a).2 :=
    (mem_makeList_inl (m := m) (k := k)).mp hb.1
  have hgain := hb.2.2.1; rw [hma] at hgain
  rcases hadj with hbH | hbL
  · have hbeat := (beats_core_H_iff (hk := hk) hbH (Or.inr (Or.inl hH))).mp hgain
    rcases hbeat.2 with h1 | ⟨h2, _⟩
    · exact (coreHL_nodup_disj_irr m hm a).2.2.2.1 (h1 ▸ hH)
    · exact (coreHL_nodup_disj_irr m hm a).2.2.1 ma hH h2
  · have heq := (beats_core_L_iff (hk := hk) hbL (Or.inr (Or.inl hH))).mp hgain
    exact (coreHL_nodup_disj_irr m hm a).2.2.2.1 (heq ▸ hH)

private theorem blockingPair_symm {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} {u v : LowV m k}
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ u v) :
    IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ v u :=
  ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩

private def Dead1 {m k : ℕ} (μ : Matching (LowV m k)) : Prop :=
  PadsMated μ ∧ ∃ i : Fin m,
    μ.val (.inl (.bit i .p0)) = .inl (.bit i .r0) ∧
    μ.val (.inl (.bit i .s0)) = .inl (.bit i .s1) ∧
    μ.val (.inl (.bit i .c1)) = .inl (.bit i .c2)

private def Dead2 {m k : ℕ} (μ : Matching (LowV m k)) : Prop :=
  PadsMated μ ∧ ∃ i : Fin m,
    μ.val (.inl (.bit i .p0)) = .inl (.bit i .c1) ∧
    μ.val (.inl (.bit i .s0)) = .inl (.bit i .s1) ∧
    μ.val (.inl (.bit i .r0)) = .inl (prevV m i)

private theorem core_matched_blocking_partner_single {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hacc : IsAcceptable (lowGraph m hm k hk) μ) (hp : PadsMated μ)
    {a b ma : Core m}
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (.inl a) (.inl b))
    (hma : μ.val (.inl a) = .inl ma) (hne : ma ≠ a) :
    beatsHL m hm a b ma ∧ μ.val (.inl b) = .inl b := by
  have hadj : b ∈ (coreHL m hm a).1 ∨ b ∈ (coreHL m hm a).2 :=
    (mem_makeList_inl (m := m) (k := k)).mp hb.1
  have hmem := core_partner_mem hacc hma
  have hbH : b ∈ (coreHL m hm a).1 := by
    rcases hadj with hH | hL
    · exact hH
    · have hg := hb.2.2.1; rw [hma] at hg
      exact absurd ((beats_core_L_iff (hk := hk) hL hmem).mp hg) hne
  have hbeat : beatsHL m hm a b ma := by
    have hg := hb.2.2.1; rw [hma] at hg
    exact (beats_core_H_iff (hk := hk) hbH hmem).mp hg
  obtain ⟨mb, hmb⟩ := core_partner_of_padsMated hp b
  have haL : a ∈ (coreHL m hm b).2 := (coreHL_symm m hm b a).mpr hbH
  have hg2 := hb.2.2.2; rw [hmb] at hg2
  have hmb_eq : mb = b := (beats_core_L_iff (hk := hk) haL (core_partner_mem hacc hmb)).mp hg2
  exact ⟨hbeat, hmb.trans (congrArg Sum.inl hmb_eq)⟩

private theorem dead1_no_touch {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hacc : IsAcceptable (lowGraph m hm k hk) μ) (hp : PadsMated μ)
    {i : Fin m}
    (h1 : μ.val (.inl (.bit i .p0)) = .inl (.bit i .r0))
    (h2 : μ.val (.inl (.bit i .s0)) = .inl (.bit i .s1))
    (h3 : μ.val (.inl (.bit i .c1)) = .inl (.bit i .c2))
    {a b : Core m}
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (.inl a) (.inl b)) :
    a ≠ .bit i .p0 ∧ a ≠ .bit i .r0 ∧ a ≠ .bit i .s0 ∧
    a ≠ .bit i .s1 ∧ a ≠ .bit i .c1 ∧ a ≠ .bit i .c2 := by
  have h1' : μ.val (.inl (.bit i .r0)) = .inl (.bit i .p0) := by rw [← h1, μ.2]
  have h2' : μ.val (.inl (.bit i .s1)) = .inl (.bit i .s0) := by rw [← h2, μ.2]
  have h3' : μ.val (.inl (.bit i .c2)) = .inl (.bit i .c1) := by rw [← h3, μ.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · obtain ⟨hbt, hs⟩ := core_matched_blocking_partner_single hacc hp hb h1 (by simp)
    simp only [beatsHL, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hbt
    rcases hbt.1 with rfl | rfl
    · rw [h3] at hs; cases hs
    · have hidx := hbt.2.resolve_left (by simp)
      have := hidx.2 rfl rfl
      simp at this
  · exact core_H_partner_frozen hb h1' (by simp [coreHL])
  · obtain ⟨hbt, hs⟩ := core_matched_blocking_partner_single hacc hp hb h2 (by simp)
    simp only [beatsHL, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hbt
    rcases hbt.1 with rfl | rfl
    · rw [h1] at hs; cases hs
    · have hidx := hbt.2.resolve_left (by simp)
      have := hidx.2 rfl rfl
      simp at this
  · exact core_H_partner_frozen hb h2' (by simp [coreHL])
  · obtain ⟨hbt, hs⟩ := core_matched_blocking_partner_single hacc hp hb h3 (by simp)
    simp only [beatsHL, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hbt
    rcases hbt.1 with rfl | rfl
    · rw [h2'] at hs; cases hs
    · have hidx := hbt.2.resolve_left (by simp)
      have := hidx.2 rfl rfl
      simp at this
  · exact core_H_partner_frozen hb h3' (by simp [coreHL])

private theorem dead1_step {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} (hd : Dead1 μ)
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    Dead1 μ' := by
  refine ⟨padsMated_step hd.1 hstep, ?_⟩
  rcases hd with ⟨hp, i, h1, h2, h3⟩
  rcases hstep with ⟨hacc, u, v, hb, rfl⟩
  have hu : ∃ a : Core m, u = .inl a := by
    cases u with
    | inl a => exact ⟨a, rfl⟩
    | inr p => rcases p with ⟨c, j, b⟩; exact absurd hb (pad_not_blocking hp)
  have hv : ∃ b : Core m, v = .inl b := by
    cases v with
    | inl b => exact ⟨b, rfl⟩
    | inr p => rcases p with ⟨c, j, b⟩; exact absurd (blockingPair_symm hb) (pad_not_blocking hp)
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  have ha := dead1_no_touch hacc hp h1 h2 h3 hb
  have hb' := dead1_no_touch hacc hp h1 h2 h3 (blockingPair_symm hb)
  have h1' : μ.val (.inl (.bit i .r0)) = .inl (.bit i .p0) := by rw [← h1, μ.2]
  have h2' : μ.val (.inl (.bit i .s1)) = .inl (.bit i .s0) := by rw [← h2, μ.2]
  have h3' : μ.val (.inl (.bit i .c2)) = .inl (.bit i .c1) := by rw [← h3, μ.2]
  have hneq : ∀ {x y : Core m}, μ.val (.inl x) = .inl y → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      (blockingMove μ (lowGraph m hm k hk |>.ne_of_adj hb.1) hb.2.1).val (.inl x) = .inl y := by
    intro x y hxy hax hay hbx hby
    have hma : μ.val (.inl a) ≠ .inl x := fun h => hay (Sum.inl_injective (by rw [← hxy, ← h, μ.2]))
    have hmb : μ.val (.inl b) ≠ .inl x := fun h => hby (Sum.inl_injective (by rw [← hxy, ← h, μ.2]))
    simp [blockingMove, blockingMoveFun, hax.symm, hbx.symm, hma.symm, hmb.symm, hxy]
  exact ⟨i, hneq h1 ha.1 ha.2.1 hb'.1 hb'.2.1,
    hneq h2 ha.2.2.1 ha.2.2.2.1 hb'.2.2.1 hb'.2.2.2.1,
    hneq h3 ha.2.2.2.2.1 ha.2.2.2.2.2 hb'.2.2.2.2.1 hb'.2.2.2.2.2⟩

private theorem dead2_no_touch {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hacc : IsAcceptable (lowGraph m hm k hk) μ) (hp : PadsMated μ)
    {i : Fin m}
    (h1 : μ.val (.inl (.bit i .p0)) = .inl (.bit i .c1))
    (h2 : μ.val (.inl (.bit i .s0)) = .inl (.bit i .s1))
    (h3 : μ.val (.inl (.bit i .r0)) = .inl (prevV m i))
    {a b : Core m}
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (.inl a) (.inl b)) :
    a ≠ .bit i .p0 ∧ a ≠ .bit i .c1 ∧ a ≠ .bit i .s0 ∧
    a ≠ .bit i .s1 ∧ a ≠ .bit i .r0 ∧ a ≠ prevV m i := by
  have h1' : μ.val (.inl (.bit i .c1)) = .inl (.bit i .p0) := by rw [← h1, μ.2]
  have h2' : μ.val (.inl (.bit i .s1)) = .inl (.bit i .s0) := by rw [← h2, μ.2]
  have h3' : μ.val (.inl (prevV m i)) = .inl (.bit i .r0) := by rw [← h3, μ.2]
  have hr0_ne : prevV m i ≠ .bit i .r0 := by simp [prevV]; split_ifs <;> simp
  have hr0_in_H : .bit i .r0 ∈ (coreHL m hm (prevV m i)).1 :=
    (coreHL_symm m hm (.bit i .r0) (prevV m i)).mp (by simp [coreHL])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact core_H_partner_frozen hb h1 (by simp [coreHL])
  · obtain ⟨hbt, hs⟩ := core_matched_blocking_partner_single hacc hp hb h1' (by simp)
    simp only [beatsHL, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hbt
    rcases hbt.1 with rfl | rfl
    · rw [h2'] at hs; cases hs
    · rw [h3] at hs; exact hr0_ne (Sum.inl_injective hs)
  · obtain ⟨hbt, hs⟩ := core_matched_blocking_partner_single hacc hp hb h2 (by simp)
    simp only [beatsHL, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hbt
    rcases hbt.1 with rfl | rfl
    · rw [h1] at hs; cases hs
    · have hidx := hbt.2.resolve_left (by simp)
      have := hidx.2 rfl rfl
      simp at this
  · exact core_H_partner_frozen hb h2' (by simp [coreHL])
  · obtain ⟨hbt, hs⟩ := core_matched_blocking_partner_single hacc hp hb h3 hr0_ne
    simp only [beatsHL, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hbt
    rcases hbt.1 with rfl | rfl
    · rw [h2'] at hs; cases hs
    · rw [h1] at hs; cases hs
  · exact core_H_partner_frozen hb h3' hr0_in_H

private theorem dead2_step {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} (hd : Dead2 μ)
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    Dead2 μ' := by
  refine ⟨padsMated_step hd.1 hstep, ?_⟩
  rcases hd with ⟨hp, i, h1, h2, h3⟩
  rcases hstep with ⟨hacc, u, v, hb, rfl⟩
  have hu : ∃ a : Core m, u = .inl a := by
    cases u with
    | inl a => exact ⟨a, rfl⟩
    | inr p => rcases p with ⟨c, j, b⟩; exact absurd hb (pad_not_blocking hp)
  have hv : ∃ b : Core m, v = .inl b := by
    cases v with
    | inl b => exact ⟨b, rfl⟩
    | inr p => rcases p with ⟨c, j, b⟩; exact absurd (blockingPair_symm hb) (pad_not_blocking hp)
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  have ha := dead2_no_touch hacc hp h1 h2 h3 hb
  have hb' := dead2_no_touch hacc hp h1 h2 h3 (blockingPair_symm hb)
  have hneq : ∀ {x y : Core m}, μ.val (.inl x) = .inl y → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      (blockingMove μ (lowGraph m hm k hk |>.ne_of_adj hb.1) hb.2.1).val (.inl x) = .inl y := by
    intro x y hxy hax hay hbx hby
    have hma : μ.val (.inl a) ≠ .inl x := fun h => hay (Sum.inl_injective (by rw [← hxy, ← h, μ.2]))
    have hmb : μ.val (.inl b) ≠ .inl x := fun h => hby (Sum.inl_injective (by rw [← hxy, ← h, μ.2]))
    simp [blockingMove, blockingMoveFun, hax.symm, hbx.symm, hma.symm, hmb.symm, hxy]
  exact ⟨i, hneq h1 ha.1 ha.2.1 hb'.1 hb'.2.1,
    hneq h2 ha.2.2.1 ha.2.2.2.1 hb'.2.2.1 hb'.2.2.2.1,
    hneq h3 ha.2.2.2.2.1 ha.2.2.2.2.2 hb'.2.2.2.2.1 hb'.2.2.2.2.2⟩

private theorem dead1_kReachable {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} (hd : Dead1 μ)
    (hr : KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') : Dead1 μ' := by
  induction hr with
  | refl => exact hd
  | tail _ hstep ih => exact dead1_step ih hstep

private theorem not_kReachable_of_dead1 {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hd : Dead1 μ) :
    ¬ KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (lowTarget m k) := by
  intro hr
  rcases dead1_kReachable hd hr with ⟨_, i, _, _, h3⟩
  simp [lowTarget, lowTargetFun] at h3

private theorem dead2_kReachable {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} (hd : Dead2 μ)
    (hr : KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') : Dead2 μ' := by
  induction hr with
  | refl => exact hd
  | tail _ hstep ih => exact dead2_step ih hstep

private theorem not_kReachable_of_dead2 {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hd : Dead2 μ) :
    ¬ KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (lowTarget m k) := by
  intro hr
  rcases dead2_kReachable hd hr with ⟨_, i, h1, _, _⟩
  simp [lowTarget, lowTargetFun] at h1

private theorem not_kReachable_of_kStable_ne {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)}
    (hs : IsKStable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ)
    (hne : μ ≠ lowTarget m k) :
    ¬ KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (lowTarget m k) := by
  intro hr
  cases hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact hne rfl
  | head hstep _ _ =>
    rcases hstep with ⟨_, u, v, hb, _⟩
    exact hs.2 u v hb

private inductive BitSt : Type
  | m0 | m1 | call
  | enter1 | callS1 | callC2
  | enter0 | flipS0 | flipR1 | flipP1 | flipR0
  | waitR0 | waitR1A | waitR1U
  | finP0R0 | finP0A | finP1
  | unwW (r0 : Bool) | unwS0 (r0 : Bool) | unwC1a (r0 : Bool) | unwR0 (r0 : Bool)
  | unwP0 (r0 : Bool) | unwS1 (r0 : Bool) | unwC1b (r0 : Bool) | unwU (r0 : Bool)
  | unwHold (r0 : Bool) | unwV | unwR1
  deriving DecidableEq

private inductive DrvSt : Type
  | idle | dw (r0 : Bool) | du (r0 : Bool) | hold (r0 : Bool) | dv | dc
  deriving DecidableEq

private inductive TopSt : Type
  | idle | lt | fin
  deriving DecidableEq

private def nextR (m : ℕ) (i : Fin m) (isR0 : Bool) : Core m :=
  if h : i.val + 1 < m then .bit ⟨i.val + 1, h⟩ (if isR0 then .r0 else .r1)
  else .bit i .w

private def bitM0 (m : ℕ) (i : Fin m) : BitNode → Core m
  | .L => prevU m i | .p0 => .bit i .s0 | .s0 => .bit i .p0
  | .p1 => .bit i .r1 | .r1 => .bit i .p1 | .r0 => .bit i .s1
  | .s1 => .bit i .r0 | .c1 => .bit i .c2 | .c2 => .bit i .c1
  | .u => nextL m i | .v => .bit i .w | .w => .bit i .v

private def bitM1 (m : ℕ) (i : Fin m) : BitNode → Core m
  | .L => prevU m i | .p0 => .bit i .r0 | .r0 => .bit i .p0
  | .p1 => .bit i .s1 | .s1 => .bit i .p1 | .s0 => .bit i .r1
  | .r1 => .bit i .s0 | .c1 => .bit i .c2 | .c2 => .bit i .c1
  | .u => nextL m i | .v => .bit i .w | .w => .bit i .v

private def bitCall (m : ℕ) (i : Fin m) : BitNode → Core m
  | .L => .bit i .p1 | .p1 => .bit i .L | .p0 => .bit i .r0
  | .r0 => .bit i .p0 | .s0 => .bit i .r1 | .r1 => .bit i .s0
  | .s1 => .bit i .c1 | .c1 => .bit i .s1 | .c2 => .bit i .u
  | .u => .bit i .c2 | .v => .bit i .w | .w => .bit i .v

private def bitCore (m : ℕ) (i : Fin m) : BitSt → BitNode → Core m
  | .m0, bn => bitM0 m i bn
  | .m1, bn => bitM1 m i bn
  | .call, bn => bitCall m i bn
  | .enter1, .L => .bit i .L | .enter1, bn => bitM1 m i bn
  | .callS1, .L => .bit i .p1 | .callS1, .p1 => .bit i .L | .callS1, .s1 => .bit i .s1
  | .callS1, bn => bitM1 m i bn
  | .callC2, .L => .bit i .p1 | .callC2, .p1 => .bit i .L | .callC2, .s1 => .bit i .c1
  | .callC2, .c1 => .bit i .s1 | .callC2, .c2 => .bit i .c2 | .callC2, bn => bitM1 m i bn
  | .enter0, .L => .bit i .L | .enter0, bn => bitM0 m i bn
  | .flipS0, .L => .bit i .p0 | .flipS0, .p0 => .bit i .L | .flipS0, .s0 => .bit i .s0
  | .flipS0, bn => bitM0 m i bn
  | .flipR1, .L => .bit i .p0 | .flipR1, .p0 => .bit i .L | .flipR1, .p1 => .bit i .s0
  | .flipR1, .s0 => .bit i .p1 | .flipR1, .r1 => .bit i .r1 | .flipR1, bn => bitM0 m i bn
  | .flipP1, .L => .bit i .p0 | .flipP1, .p0 => .bit i .L | .flipP1, .s0 => .bit i .r1
  | .flipP1, .r1 => .bit i .s0 | .flipP1, .p1 => .bit i .p1 | .flipP1, bn => bitM0 m i bn
  | .flipR0, .L => .bit i .p0 | .flipR0, .p0 => .bit i .L | .flipR0, .s0 => .bit i .r1
  | .flipR0, .r1 => .bit i .s0 | .flipR0, .p1 => .bit i .s1 | .flipR0, .s1 => .bit i .p1
  | .flipR0, .r0 => .bit i .r0 | .flipR0, bn => bitM0 m i bn
  | .waitR0, .L => .bit i .p0 | .waitR0, .p0 => .bit i .L | .waitR0, .r0 => prevV m i
  | .waitR0, bn => bitM1 m i bn
  | .waitR1A, .L => .bit i .p0 | .waitR1A, .p0 => .bit i .L | .waitR1A, .p1 => .bit i .s0
  | .waitR1A, .s0 => .bit i .p1 | .waitR1A, .r1 => prevV m i | .waitR1A, bn => bitM0 m i bn
  | .waitR1U, .L => .bit i .p1 | .waitR1U, .p1 => .bit i .L | .waitR1U, .r1 => prevV m i
  | .waitR1U, bn => bitM0 m i bn
  | .finP0R0, .p0 => .bit i .p0 | .finP0R0, .r0 => prevV m i | .finP0R0, bn => bitM1 m i bn
  | .finP0A, .p0 => .bit i .p0 | .finP0A, .p1 => .bit i .s0 | .finP0A, .s0 => .bit i .p1
  | .finP0A, .r1 => prevV m i | .finP0A, bn => bitM0 m i bn
  | .finP1, .p1 => .bit i .p1 | .finP1, .r1 => prevV m i | .finP1, bn => bitM0 m i bn
  | .unwW r0, .v => nextR m i r0 | .unwW _, .w => .bit i .w | .unwW _, bn => bitCall m i bn
  | .unwS0 r0, .v => nextR m i r0 | .unwS0 _, .w => .bit i .r1 | .unwS0 _, .r1 => .bit i .w
  | .unwS0 _, .s0 => .bit i .s0 | .unwS0 _, bn => bitCall m i bn
  | .unwC1a r0, .v => nextR m i r0 | .unwC1a _, .w => .bit i .r1 | .unwC1a _, .r1 => .bit i .w
  | .unwC1a _, .s0 => .bit i .s1 | .unwC1a _, .s1 => .bit i .s0 | .unwC1a _, .c1 => .bit i .c1
  | .unwC1a _, bn => bitCall m i bn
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

private def drvCore (m : ℕ) (hm : 1 ≤ m) : DrvSt → DrvNode → Core m
  | .idle, .dc => .drv .du | .idle, .du => .drv .dc | .idle, .dv => .drv .dw | .idle, .dw => .drv .dv
  | .dw _, .dc => .drv .du | .dw _, .du => .drv .dc
  | .dw r0, .dv => .bit ⟨0, hm⟩ (if r0 then .r0 else .r1) | .dw _, .dw => .drv .dw
  | .du _, .dc => .drv .dw | .du _, .dw => .drv .dc
  | .du r0, .dv => .bit ⟨0, hm⟩ (if r0 then .r0 else .r1) | .du _, .du => .drv .du
  | .hold _, .dc => .drv .dw | .hold _, .dw => .drv .dc
  | .hold _, .du => .bit ⟨0, hm⟩ .L | .hold r0, .dv => .bit ⟨0, hm⟩ (if r0 then .r0 else .r1)
  | .dv, .dc => .drv .dw | .dv, .dw => .drv .dc | .dv, .du => .bit ⟨0, hm⟩ .L | .dv, .dv => .drv .dv
  | .dc, .dc => .drv .dc | .dc, .du => .bit ⟨0, hm⟩ .L | .dc, .dv => .drv .dw | .dc, .dw => .drv .dv

private def topCore (m : ℕ) (hm : 1 ≤ m) : TopSt → TopNode → Core m
  | .idle, .Lt => .bit ⟨m - 1, by omega⟩ .u | .idle, .fin => .top .fin0 | .idle, .fin0 => .top .fin
  | .lt, .Lt => .top .Lt | .lt, .fin => .top .fin0 | .lt, .fin0 => .top .fin
  | .fin, .Lt => .top .fin | .fin, .fin => .top .Lt | .fin, .fin0 => .top .fin0

private inductive WaitKind : Type | R0 | R1A | R1U deriving DecidableEq
private inductive Up1St : Type | enter1 | callS1 | callC2 deriving DecidableEq
private inductive Up0St : Type | enter0 | flipS0 | flipR1 | flipP1 | flipR0 deriving DecidableEq
private inductive FinSt : Type | p0R0 | p0A | p1 deriving DecidableEq
private inductive UnwSt : Type | w | s0 | c1a | r0 | p0 | s1 | c1b | u deriving DecidableEq

private def waitBitSt : WaitKind → BitSt
  | .R0 => .waitR0 | .R1A => .waitR1A | .R1U => .waitR1U

private def finBitSt : FinSt → BitSt
  | .p0R0 => .finP0R0 | .p0A => .finP0A | .p1 => .finP1

private def unwBitSt (r0 : Bool) : UnwSt → BitSt
  | .w => .unwW r0 | .s0 => .unwS0 r0 | .c1a => .unwC1a r0 | .r0 => .unwR0 r0
  | .p0 => .unwP0 r0 | .s1 => .unwS1 r0 | .c1b => .unwC1b r0 | .u => .unwU r0

private inductive Cfg (m : ℕ) : Type
  | topLt : Cfg m
  | topFin : Cfg m
  | up1 (p : Fin m) (b : Fin m → Bool) (st : Up1St) : Cfg m
  | up0 (p : Fin m) (b : Fin m → Bool) (st : Up0St) : Cfg m
  | drv (wk : WaitKind) (b : Fin m → Bool) (isDu : Bool) : Cfg m
  | drvFin (b : Fin m → Bool) (st : FinSt) : Cfg m
  | drvDone (b : Fin m → Bool) (isDc : Bool) : Cfg m
  | unw (q : Fin m) (hq : q.val + 1 < m) (wk : WaitKind) (b : Fin m → Bool) (st : UnwSt) : Cfg m
  | unwFin (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) (st : FinSt) : Cfg m
  | unwDone (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) (isR1 : Bool) : Cfg m

private def quietSt (b : Bool) : BitSt := if b then .m1 else .m0

private def cfgDrv {m : ℕ} : Cfg m → DrvSt
  | .drv wk _ false => .dw (wk == .R0)
  | .drv wk _ true => .du (wk == .R0)
  | .drvFin _ st => .hold (st == .p0R0)
  | .drvDone _ false => .dv
  | .drvDone _ true => .dc
  | _ => .idle

private def cfgTop {m : ℕ} : Cfg m → TopSt
  | .topLt => .lt | .topFin => .fin | _ => .idle

private def cfgBit {m : ℕ} : Cfg m → Fin m → BitSt
  | .topLt, _ => .call
  | .topFin, _ => .call
  | .up1 p b st, i =>
      if i.val < p.val then .call
      else if i.val = p.val then
        match st with | .enter1 => .enter1 | .callS1 => .callS1 | .callC2 => .callC2
      else quietSt (b i)
  | .up0 p b st, i =>
      if i.val < p.val then .call
      else if i.val = p.val then
        match st with
        | .enter0 => .enter0 | .flipS0 => .flipS0 | .flipR1 => .flipR1
        | .flipP1 => .flipP1 | .flipR0 => .flipR0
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
      else if i.val = q.val then .unwHold (st == .p0R0)
      else if i.val = q.val + 1 then finBitSt st
      else quietSt (b i)
  | .unwDone q _ b isR1, i =>
      if i.val < q.val then .call
      else if i.val = q.val then (if isR1 then .unwR1 else .unwV)
      else quietSt (b i)

private def cfgCore (m : ℕ) (hm : 1 ≤ m) (c : Cfg m) : Core m → Core m
  | .drv d => drvCore m hm (cfgDrv c) d
  | .bit i bn => bitCore m i (cfgBit c i) bn
  | .top t => topCore m hm (cfgTop c) t

private def cfgTok (m : ℕ) (hm : 1 ≤ m) : Cfg m → Core m
  | .topLt => .top .Lt
  | .topFin => .top .fin0
  | .up1 p _ .enter1 => .bit p .L | .up1 p _ .callS1 => .bit p .s1 | .up1 p _ .callC2 => .bit p .c2
  | .up0 p _ .enter0 => .bit p .L | .up0 p _ .flipS0 => .bit p .s0 | .up0 p _ .flipR1 => .bit p .r1
  | .up0 p _ .flipP1 => .bit p .p1 | .up0 p _ .flipR0 => .bit p .r0
  | .drv _ _ false => .drv .dw | .drv _ _ true => .drv .du
  | .drvFin _ .p1 => .bit ⟨0, hm⟩ .p1 | .drvFin _ _ => .bit ⟨0, hm⟩ .p0
  | .drvDone _ false => .drv .dv | .drvDone _ true => .drv .dc
  | .unw q _ _ _ .w => .bit q .w | .unw q _ _ _ .s0 => .bit q .s0
  | .unw q _ _ _ .c1a => .bit q .c1 | .unw q _ _ _ .r0 => .bit q .r0
  | .unw q _ _ _ .p0 => .bit q .p0 | .unw q _ _ _ .s1 => .bit q .s1
  | .unw q _ _ _ .c1b => .bit q .c1 | .unw q _ _ _ .u => .bit q .u
  | .unwFin q hq _ .p1 => .bit ⟨q.val + 1, hq⟩ .p1
  | .unwFin q hq _ _ => .bit ⟨q.val + 1, hq⟩ .p0
  | .unwDone q _ _ false => .bit q .v | .unwDone q _ _ true => .bit q .r1

private def Matches {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (LowV m k)) (c : Cfg m) : Prop :=
  IsAcceptable (lowGraph m hm k hk) μ ∧ PadsMated μ ∧
    ∀ x : Core m, μ.val (.inl x) = .inl (cfgCore m hm c x)

private def coreMove {m : ℕ} (f : Core m → Core m) (τ b : Core m) (x : Core m) : Core m :=
  if x = τ then b else if x = b then τ else if x = f b then x else f x

private theorem blockingMove_apply {α : Type*} [DecidableEq α] (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (x : α) :
    (blockingMove μ hij hneq).val x = blockingMoveFun μ i j x := rfl

private theorem lowStart_apply (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (x : LowV m k) :
    (lowStart m hm k).val x = lowStartFun m hm k x := rfl

private theorem lowTarget_apply (m : ℕ) (k : ℕ) (x : LowV m k) :
    (lowTarget m k).val x = lowTargetFun m k x := rfl

private theorem blockingMove_comm {α : Type*} [DecidableEq α] (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2])) := by
  apply Subtype.ext
  ext x
  simp only [blockingMove_apply, blockingMoveFun]
  by_cases hxi : x = i
  · subst hxi; simp [hij]
  · by_cases hxj : x = j
    · subst hxj; simp [hij.symm]
    · simp [hxi, hxj, or_comm]

private theorem matches_of_blockingMove {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} {c c' : Cfg m} {τ b : Core m}
    (hM : Matches hm hk μ c)
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ (.inl τ) (.inl b))
    (hτ : cfgCore m hm c τ = τ)
    (hnext : ∀ x : Core m, cfgCore m hm c' x = coreMove (cfgCore m hm c) τ b x) :
    Matches hm hk (blockingMove μ ((lowGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c' := by
  have hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ
      (blockingMove μ ((lowGraph m hm k hk).ne_of_adj hb.1) hb.2.1) :=
    ⟨hM.1, .inl τ, .inl b, hb, rfl⟩
  refine ⟨hstep.isAcceptable_right, padsMated_step hM.2.1 hstep, fun x => ?_⟩
  rw [blockingMove_apply, hnext x]
  simp only [blockingMoveFun, coreMove, hM.2.2 τ, hM.2.2 b, hM.2.2 x, hτ, Sum.inl.injEq]
  split_ifs <;> simp_all

private theorem step_of_matches {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} {c c' : Cfg m} {τ b : Core m}
    (hM : Matches hm hk μ c) (hτ : cfgCore m hm c τ = τ)
    (hL : b ∈ (coreHL m hm τ).2) (hbeat : beatsHL m hm b τ (cfgCore m hm c b))
    (hnext : ∀ x : Core m, cfgCore m hm c' x = coreMove (cfgCore m hm c) τ b x) :
    ∃ μ', KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ' ∧
      Matches hm hk μ' c' := by
  have hb := kBlockingPair_token_mk hM.1 (hM.2.2 τ |>.trans (congrArg Sum.inl hτ))
    (hM.2.2 b) hL hbeat
  exact ⟨_, ⟨hM.1, .inl τ, .inl b, hb, rfl⟩, matches_of_blockingMove hM hb hτ hnext⟩

private theorem matches_lowStart (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    Matches hm hk (lowStart m hm k) (.up0 ⟨0, hm⟩ (fun _ => false) .enter0) := by
  refine ⟨lowStart_isAcceptable m hm k hk, fun c j b => rfl, fun x => ?_⟩
  rw [lowStart_apply]
  rcases x with d | ⟨i, bn⟩ | t
  · cases d <;> rfl
  · have hlt : ¬ i.val < (⟨0, hm⟩ : Fin m).val := Nat.not_lt_zero _
    dsimp only [cfgCore, cfgBit]
    rw [if_neg hlt]
    by_cases h0 : i.val = 0
    · have h0' : i.val = (⟨0, hm⟩ : Fin m).val := h0
      rw [if_pos h0']
      cases bn
      · dsimp only [lowStartFun, bitCore]; rw [dif_pos h0]
      all_goals rfl
    · have h0' : i.val ≠ (⟨0, hm⟩ : Fin m).val := h0
      rw [if_neg h0']
      have hq : quietSt false = .m0 := rfl
      rw [hq]
      cases bn
      · dsimp only [lowStartFun, bitCore, bitM0, prevU]; rw [dif_neg h0, dif_neg h0]
      all_goals rfl
  · cases t <;> rfl

private theorem eq_lowTarget_of_matches_topFin {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} (hM : Matches hm hk μ .topFin) :
    μ = lowTarget m k := by
  apply Subtype.ext; ext x
  rw [lowTarget_apply]
  rcases x with (d | ⟨i, bn⟩ | t) | ⟨c, j, b⟩
  · rw [hM.2.2]; cases d <;> rfl
  · rw [hM.2.2]; cases bn <;> rfl
  · rw [hM.2.2]; cases t <;> rfl
  · rw [hM.2.1]; rfl

private theorem prevU_ne_bit (m : ℕ) (i : Fin m) (bn : BitNode) : prevU m i ≠ .bit i bn := by
  unfold prevU; split_ifs with h
  · simp
  · intro heq
    have hval : i.val - 1 = i.val := congrArg Fin.val (Core.bit.inj heq).1
    omega

private theorem prevV_ne_bit (m : ℕ) (i : Fin m) (bn : BitNode) : prevV m i ≠ .bit i bn := by
  unfold prevV; split_ifs with h
  · simp
  · intro heq
    have hval : i.val - 1 = i.val := congrArg Fin.val (Core.bit.inj heq).1
    omega

private theorem nextL_ne_bit (m : ℕ) (i : Fin m) (bn : BitNode) : nextL m i ≠ .bit i bn := by
  unfold nextL; split_ifs with h
  · intro heq
    have hval : i.val + 1 = i.val := congrArg Fin.val (Core.bit.inj heq).1
    omega
  · simp

private theorem nextR_ne_bitV (m : ℕ) (i : Fin m) (r0 : Bool) : nextR m i r0 ≠ .bit i .v := by
  unfold nextR
  by_cases h : i.val + 1 < m
  · rw [dif_pos h]
    intro heq
    have hval : i.val + 1 = i.val := congrArg Fin.val (Core.bit.inj heq).1
    omega
  · rw [dif_neg h]
    intro heq; injection heq with _ h2; cases h2

private def bitSingle : BitSt → Option BitNode
  | .enter1 => some .L | .callS1 => some .s1 | .callC2 => some .c2
  | .enter0 => some .L | .flipS0 => some .s0 | .flipR1 => some .r1
  | .flipP1 => some .p1 | .flipR0 => some .r0
  | .finP0R0 => some .p0 | .finP0A => some .p0 | .finP1 => some .p1
  | .unwW _ => some .w | .unwS0 _ => some .s0 | .unwC1a _ => some .c1
  | .unwR0 _ => some .r0 | .unwP0 _ => some .p0 | .unwS1 _ => some .s1
  | .unwC1b _ => some .c1 | .unwU _ => some .u
  | .unwV => some .v | .unwR1 => some .r1
  | _ => none

private theorem bitM0_ne_self (m : ℕ) (i : Fin m) (bn : BitNode) : bitM0 m i bn ≠ .bit i bn := by
  cases bn <;> simp [bitM0, prevU_ne_bit, nextL_ne_bit]

private theorem bitM1_ne_self (m : ℕ) (i : Fin m) (bn : BitNode) : bitM1 m i bn ≠ .bit i bn := by
  cases bn <;> simp [bitM1, prevU_ne_bit, nextL_ne_bit]

private theorem bitCall_ne_self (m : ℕ) (i : Fin m) (bn : BitNode) :
    bitCall m i bn ≠ .bit i bn := by
  cases bn <;> simp [bitCall]

private theorem bitCore_self_iff (m : ℕ) (i : Fin m) (st : BitSt) (bn : BitNode) :
    bitCore m i st bn = .bit i bn ↔ bitSingle st = some bn := by
  cases st <;> cases bn <;> dsimp only [bitCore, bitSingle] <;>
    first
    | exact iff_of_true rfl rfl
    | exact iff_of_false (bitM0_ne_self m i _) (by decide)
    | exact iff_of_false (bitM1_ne_self m i _) (by decide)
    | exact iff_of_false (bitCall_ne_self m i _) (by decide)
    | exact iff_of_false (prevV_ne_bit m i _) (by decide)
    | exact iff_of_false (nextR_ne_bitV m i _) (by decide)
    | exact iff_of_false (by intro h; cases h) (by decide)

private def drvSingle : DrvSt → Option DrvNode
  | .dw _ => some .dw | .du _ => some .du | .dv => some .dv | .dc => some .dc | _ => none

private theorem drvCore_self_iff (m : ℕ) (hm : 1 ≤ m) (st : DrvSt) (d : DrvNode) :
    drvCore m hm st d = .drv d ↔ drvSingle st = some d := by
  cases st <;> cases d <;> simp [drvCore, drvSingle]

private def topSingle : TopSt → Option TopNode
  | .lt => some .Lt | .fin => some .fin0 | _ => none

private theorem topCore_self_iff (m : ℕ) (hm : 1 ≤ m) (st : TopSt) (t : TopNode) :
    topCore m hm st t = .top t ↔ topSingle st = some t := by
  cases st <;> cases t <;> simp [topCore, topSingle]

private theorem quietSt_single (b : Bool) : bitSingle (quietSt b) = none := by
  cases b <;> rfl

private theorem waitBitSt_single (wk : WaitKind) : bitSingle (waitBitSt wk) = none := by
  cases wk <;> rfl

private theorem bitSingle_none_iff {m : ℕ} {i j : Fin m} {bn bn' : BitNode} {st : BitSt}
    (h : bitSingle st = none) (hij : i.val ≠ j.val) :
    bitSingle st = some bn ↔ Core.bit i bn = Core.bit j bn' := by
  rw [h]; exact iff_of_false (by simp) (fun heq => hij (congrArg Fin.val (Core.bit.inj heq).1))

private theorem cfgCore_self_iff (m : ℕ) (hm : 1 ≤ m) (c : Cfg m) (x : Core m) :
    cfgCore m hm c x = x ↔ x = cfgTok m hm c := by
  rcases x with d | ⟨i, bn⟩ | t
  · change drvCore m hm (cfgDrv c) d = .drv d ↔ _
    rw [drvCore_self_iff]
    cases c with
    | drv wk b isDu => cases isDu <;> cases d <;> simp [cfgDrv, drvSingle, cfgTok]
    | drvFin b st => cases st <;> cases d <;> simp [cfgDrv, drvSingle, cfgTok]
    | drvDone b isDc => cases isDc <;> cases d <;> simp [cfgDrv, drvSingle, cfgTok]
    | unwFin q hq b st => cases st <;> cases d <;> simp [cfgDrv, drvSingle, cfgTok]
    | up1 p b st => cases st <;> cases d <;> simp [cfgDrv, drvSingle, cfgTok]
    | up0 p b st => cases st <;> cases d <;> simp [cfgDrv, drvSingle, cfgTok]
    | unw q hq wk b st => cases st <;> cases d <;> simp [cfgDrv, drvSingle, cfgTok]
    | unwDone q hq b isR1 => cases isR1 <;> cases d <;> simp [cfgDrv, drvSingle, cfgTok]
    | topLt => cases d <;> simp [cfgDrv, drvSingle, cfgTok]
    | topFin => cases d <;> simp [cfgDrv, drvSingle, cfgTok]
  · change bitCore m i (cfgBit c i) bn = .bit i bn ↔ _
    rw [bitCore_self_iff]
    cases c with
    | topLt | topFin => simp [cfgBit, bitSingle, cfgTok]
    | up1 p b st =>
      cases st <;> dsimp only [cfgBit, cfgTok] <;> split_ifs with h1 h2
      all_goals try exact bitSingle_none_iff rfl (by omega)
      all_goals try exact bitSingle_none_iff (quietSt_single _) (by omega)
      all_goals (have hi : i = p := Fin.ext h2; subst hi; cases bn <;> simp [bitSingle])
    | up0 p b st =>
      cases st <;> dsimp only [cfgBit, cfgTok] <;> split_ifs with h1 h2
      all_goals try exact bitSingle_none_iff rfl (by omega)
      all_goals try exact bitSingle_none_iff (quietSt_single _) (by omega)
      all_goals (have hi : i = p := Fin.ext h2; subst hi; cases bn <;> simp [bitSingle])
    | drv wk b isDu =>
      cases isDu <;> dsimp only [cfgBit, cfgTok] <;> split_ifs
      all_goals simp [waitBitSt_single, quietSt_single]
    | drvFin b st =>
      cases st <;> dsimp only [cfgBit, cfgTok] <;> split_ifs with h0
      all_goals try exact bitSingle_none_iff (quietSt_single _) (by dsimp; omega)
      all_goals (have hi : i = ⟨0, hm⟩ := Fin.ext h0; subst hi; cases bn <;> simp [finBitSt, bitSingle])
    | drvDone b isDc =>
      cases isDc <;> simp [cfgBit, quietSt_single, cfgTok]
    | unw q hq wk b st =>
      cases st <;> dsimp only [cfgBit, cfgTok] <;> split_ifs with h1 h2 h3
      all_goals try exact bitSingle_none_iff rfl (by omega)
      all_goals try exact bitSingle_none_iff (waitBitSt_single _) (by omega)
      all_goals try exact bitSingle_none_iff (quietSt_single _) (by omega)
      all_goals (have hi : i = q := Fin.ext h2; subst hi; cases bn <;> simp [unwBitSt, bitSingle])
    | unwFin q hq b st =>
      cases st <;> dsimp only [cfgBit, cfgTok] <;> split_ifs with h1 h2 h3
      all_goals try exact bitSingle_none_iff rfl (by dsimp; omega)
      all_goals try exact bitSingle_none_iff (quietSt_single _) (by dsimp; omega)
      all_goals (have hi : i = ⟨q.val + 1, hq⟩ := Fin.ext h3; subst hi; cases bn <;> simp [finBitSt, bitSingle])
    | unwDone q hq b isR1 =>
      dsimp only [cfgBit, cfgTok]
      by_cases h1 : i.val < q.val
      · rw [if_pos h1]; cases isR1 <;> exact bitSingle_none_iff rfl (by omega)
      · rw [if_neg h1]
        by_cases h2 : i.val = q.val
        · rw [if_pos h2]; have hi : i = q := Fin.ext h2; subst hi
          cases isR1 <;> cases bn <;> simp [bitSingle]
        · rw [if_neg h2]; cases isR1 <;> exact bitSingle_none_iff (quietSt_single _) (by omega)
  · change topCore m hm (cfgTop c) t = .top t ↔ _
    rw [topCore_self_iff]
    cases c with
    | topLt => cases t <;> simp [cfgTop, topSingle, cfgTok]
    | topFin => cases t <;> simp [cfgTop, topSingle, cfgTok]
    | up1 p b st => cases st <;> cases t <;> simp [cfgTop, topSingle, cfgTok]
    | up0 p b st => cases st <;> cases t <;> simp [cfgTop, topSingle, cfgTok]
    | drv wk b isDu => cases isDu <;> cases t <;> simp [cfgTop, topSingle, cfgTok]
    | drvFin b st => cases st <;> cases t <;> simp [cfgTop, topSingle, cfgTok]
    | drvDone b isDc => cases isDc <;> cases t <;> simp [cfgTop, topSingle, cfgTok]
    | unw q hq wk b st => cases st <;> cases t <;> simp [cfgTop, topSingle, cfgTok]
    | unwFin q hq b st => cases st <;> cases t <;> simp [cfgTop, topSingle, cfgTok]
    | unwDone q hq b isR1 => cases isR1 <;> cases t <;> simp [cfgTop, topSingle, cfgTok]

private theorem cfgCore_tok (m : ℕ) (hm : 1 ≤ m) (c : Cfg m) :
    cfgCore m hm c (cfgTok m hm c) = cfgTok m hm c :=
  (cfgCore_self_iff m hm c (cfgTok m hm c)).mpr rfl

private def ReachCfg {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) (c₁ c₂ : Cfg m) : Prop :=
  ∀ μ₁, Matches hm hk μ₁ c₁ →
    ∃ μ₂, KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ₁ μ₂ ∧
      Matches hm hk μ₂ c₂

private theorem ReachCfg.refl {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} (c : Cfg m) :
    ReachCfg hm hk c c :=
  fun μ hM => ⟨μ, Relation.ReflTransGen.refl, hM⟩

private theorem ReachCfg.trans {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c₁ c₂ c₃ : Cfg m}
    (h12 : ReachCfg hm hk c₁ c₂) (h23 : ReachCfg hm hk c₂ c₃) :
    ReachCfg hm hk c₁ c₃ := fun μ₁ hM₁ => by
  rcases h12 μ₁ hM₁ with ⟨μ₂, hr12, hM₂⟩
  rcases h23 μ₂ hM₂ with ⟨μ₃, hr23, hM₃⟩
  exact ⟨μ₃, hr12.trans hr23, hM₃⟩

private theorem ReachCfg.step {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k} {c c' : Cfg m}
    {τ b : Core m} (hτ : cfgCore m hm c τ = τ) (hL : b ∈ (coreHL m hm τ).2)
    (hbeat : beatsHL m hm b τ (cfgCore m hm c b))
    (hnext : ∀ x : Core m, cfgCore m hm c' x = coreMove (cfgCore m hm c) τ b x) :
    ReachCfg hm hk c c' := fun μ hM => by
  rcases step_of_matches hM hτ hL hbeat hnext with ⟨μ', hstep, hM'⟩
  exact ⟨μ', Relation.ReflTransGen.single hstep, hM'⟩

private theorem coreMove_local_bit {m : ℕ} (hm : 1 ≤ m) (c c' : Cfg m) (i : Fin m)
    (tbn bbn oldbn : BitNode)
    (hdrv : cfgDrv c' = cfgDrv c) (htop : cfgTop c' = cfgTop c)
    (hother : ∀ j : Fin m, j ≠ i → cfgBit c' j = cfgBit c j)
    (hfb : bitCore m i (cfgBit c i) bbn = .bit i oldbn)
    (hloc : ∀ bn : BitNode,
      bitCore m i (cfgBit c' i) bn =
        if bn = tbn then .bit i bbn
        else if bn = bbn then .bit i tbn
        else if bn = oldbn then .bit i bn
        else bitCore m i (cfgBit c i) bn) :
    ∀ x : Core m, cfgCore m hm c' x = coreMove (cfgCore m hm c) (.bit i tbn) (.bit i bbn) x := by
  intro x
  rcases x with d | ⟨j, bn⟩ | t
  · change drvCore m hm (cfgDrv c') d = _
    simp only [coreMove, hdrv, cfgCore, hfb, reduceCtorEq, ↓reduceIte]
  · change bitCore m j (cfgBit c' j) bn = _
    by_cases hji : j = i
    · subst hji
      simp only [coreMove, cfgCore, hfb, Core.bit.injEq, true_and]
      exact hloc bn
    · simp only [coreMove, cfgCore, hfb, hother j hji, Core.bit.injEq, hji, false_and, ↓reduceIte]
  · change topCore m hm (cfgTop c') t = _
    simp only [coreMove, htop, cfgCore, hfb, reduceCtorEq, ↓reduceIte]

private theorem ReachCfg.localBit {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {c c' : Cfg m} {i : Fin m} (st st' : BitSt) (tbn bbn oldbn : BitNode)
    (hi1 : cfgBit c i = st) (hi2 : cfgBit c' i = st')
    (hdrv : cfgDrv c' = cfgDrv c) (htop : cfgTop c' = cfgTop c)
    (hother : ∀ j : Fin m, j ≠ i → cfgBit c' j = cfgBit c j)
    (hτ : bitCore m i st tbn = .bit i tbn)
    (hL : .bit i bbn ∈ (coreHL m hm (.bit i tbn)).2)
    (hfb : bitCore m i st bbn = .bit i oldbn)
    (hbeat : beatsHL m hm (.bit i bbn) (.bit i tbn) (.bit i oldbn))
    (hloc : ∀ bn : BitNode,
      bitCore m i st' bn =
        if bn = tbn then .bit i bbn
        else if bn = bbn then .bit i tbn
        else if bn = oldbn then .bit i bn
        else bitCore m i st bn) :
    ReachCfg hm hk c c' := by
  refine ReachCfg.step (τ := .bit i tbn) (b := .bit i bbn) ?_ hL ?_ ?_
  · change bitCore m i (cfgBit c i) tbn = _; rw [hi1]; exact hτ
  · change beatsHL m hm (.bit i bbn) (.bit i tbn) (bitCore m i (cfgBit c i) bbn)
    rw [hi1, hfb]; exact hbeat
  · exact coreMove_local_bit hm c c' i tbn bbn oldbn hdrv htop hother
      (by rw [hi1]; exact hfb) (fun bn => by rw [hi1, hi2]; exact hloc bn)

private theorem reach_up1_local {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up1 p b .enter1) (.up1 p b .callC2) := by
  have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ p →
      cfgBit (.up1 p b st₂) j = cfgBit (.up1 p b st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  have s1 : ReachCfg hm hk (.up1 p b .enter1) (.up1 p b .callS1) :=
    ReachCfg.localBit .enter1 .callS1 .L .p1 .s1 (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [coreHL]) rfl (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s2 : ReachCfg hm hk (.up1 p b .callS1) (.up1 p b .callC2) :=
    ReachCfg.localBit .callS1 .callC2 .s1 .c1 .c2 (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [coreHL]) rfl (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  exact s1.trans s2

private theorem reach_up0_local {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up0 p b .enter0) (.up0 p b .flipR0) := by
  have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ p →
      cfgBit (.up0 p b st₂) j = cfgBit (.up0 p b st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  have s1 : ReachCfg hm hk (.up0 p b .enter0) (.up0 p b .flipS0) :=
    ReachCfg.localBit .enter0 .flipS0 .L .p0 .s0 (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [coreHL]) rfl (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s2 : ReachCfg hm hk (.up0 p b .flipS0) (.up0 p b .flipR1) :=
    ReachCfg.localBit .flipS0 .flipR1 .s0 .p1 .r1 (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [coreHL]) rfl (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s3 : ReachCfg hm hk (.up0 p b .flipR1) (.up0 p b .flipP1) :=
    ReachCfg.localBit .flipR1 .flipP1 .r1 .s0 .p1 (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [coreHL]) rfl (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s4 : ReachCfg hm hk (.up0 p b .flipP1) (.up0 p b .flipR0) :=
    ReachCfg.localBit .flipP1 .flipR0 .p1 .s1 .r0 (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl (hoth _ _)
      rfl (by simp [coreHL]) rfl (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  exact ((s1.trans s2).trans s3).trans s4

private theorem reach_unw_local {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (wk : WaitKind) (b : Fin m → Bool) :
    ReachCfg hm hk (.unw q hq wk b .w) (.unw q hq wk b .u) := by
  let r0 : Bool := (wk == .R0)
  have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ q →
      cfgBit (.unw q hq wk b st₂) j = cfgBit (.unw q hq wk b st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ q.val := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  have s1 : ReachCfg hm hk (.unw q hq wk b .w) (.unw q hq wk b .s0) :=
    ReachCfg.localBit (.unwW r0) (.unwS0 r0) .w .r1 .s0 (by simp [cfgBit, unwBitSt, r0])
      (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s2 : ReachCfg hm hk (.unw q hq wk b .s0) (.unw q hq wk b .c1a) :=
    ReachCfg.localBit (.unwS0 r0) (.unwC1a r0) .s0 .s1 .c1 (by simp [cfgBit, unwBitSt, r0])
      (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s3 : ReachCfg hm hk (.unw q hq wk b .c1a) (.unw q hq wk b .r0) :=
    ReachCfg.localBit (.unwC1a r0) (.unwR0 r0) .c1 .p0 .r0 (by simp [cfgBit, unwBitSt, r0])
      (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s4 : ReachCfg hm hk (.unw q hq wk b .r0) (.unw q hq wk b .p0) :=
    ReachCfg.localBit (.unwR0 r0) (.unwP0 r0) .r0 .c1 .p0 (by simp [cfgBit, unwBitSt, r0])
      (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s5 : ReachCfg hm hk (.unw q hq wk b .p0) (.unw q hq wk b .s1) :=
    ReachCfg.localBit (.unwP0 r0) (.unwS1 r0) .p0 .s0 .s1 (by simp [cfgBit, unwBitSt, r0])
      (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s6 : ReachCfg hm hk (.unw q hq wk b .s1) (.unw q hq wk b .c1b) :=
    ReachCfg.localBit (.unwS1 r0) (.unwC1b r0) .s1 .r0 .c1 (by simp [cfgBit, unwBitSt, r0])
      (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  have s7 : ReachCfg hm hk (.unw q hq wk b .c1b) (.unw q hq wk b .u) :=
    ReachCfg.localBit (.unwC1b r0) (.unwU r0) .c1 .c2 .u (by simp [cfgBit, unwBitSt, r0])
      (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  exact (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7

private def enterCfg {m : ℕ} (p : Fin m) (b : Fin m → Bool) : Cfg m :=
  if b p then .up1 p b .enter1 else .up0 p b .enter0

private theorem ReachCfg.stepWith {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {c c' : Cfg m} (τ b old : Core m)
    (hτ : cfgCore m hm c τ = τ) (hL : b ∈ (coreHL m hm τ).2)
    (hfb : cfgCore m hm c b = old) (hbeat : beatsHL m hm b τ old)
    (hnext : ∀ x : Core m, cfgCore m hm c' x =
      if x = τ then b else if x = b then τ else if x = old then x else cfgCore m hm c x) :
    ReachCfg hm hk c c' :=
  ReachCfg.step hτ hL (by rw [hfb]; exact hbeat) (fun x => by
    unfold coreMove; rw [hfb]; exact hnext x)

private theorem reach_topLt_topFin {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    ReachCfg hm hk .topLt .topFin := by
  refine ReachCfg.stepWith (.top .Lt) (.top .fin) (.top .fin0) rfl (by simp [coreHL]) rfl
    (by simp [beatsHL, coreHL]) (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | t
  · rfl
  · rfl
  · cases t <;> rfl

private theorem reach_up1_exit_next {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (hp : p.val + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up1 p b .callC2) (enterCfg ⟨p.val + 1, hp⟩ b) := by
  let p1 : Fin m := ⟨p.val + 1, hp⟩
  have hne_pp1 : p ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p1] at this; omega
  have hbp : cfgBit (.up1 p b .callC2) p = .callC2 := by simp [cfgBit]
  have hbp1 : cfgBit (.up1 p b .callC2) p1 = quietSt (b p1) := by
    dsimp only [cfgBit, p1]; rw [if_neg (by omega), if_neg (by omega)]
  have hnl : nextL m p = .bit p1 .L := by unfold nextL; rw [dif_pos hp]
  have hfb : cfgCore m hm (.up1 p b .callC2) (.bit p .u) = .bit p1 .L := by
    change bitCore m p (cfgBit (.up1 p b .callC2) p) .u = _
    rw [hbp]; exact hnl
  refine ReachCfg.stepWith (.bit p .c2) (.bit p .u) (.bit p1 .L)
    (by change bitCore m p (cfgBit (.up1 p b .callC2) p) .c2 = _; rw [hbp]; rfl)
    (by simp [coreHL]) hfb
    (by simp only [beatsHL, coreHL, hnl]; exact ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | t
  · cases hbv : b p1 <;>
      (dsimp only [enterCfg, p1] at hbv ⊢; simp [hbv, cfgCore, cfgDrv])
  · by_cases hjp : j = p
    · subst hjp
      have h1 : cfgBit (enterCfg p1 b) j = .call := by
        cases hbv : b p1 <;> simp [enterCfg, hbv, cfgBit, p1]
      change bitCore m j (cfgBit (enterCfg p1 b) j) bn =
        if Core.bit j bn = Core.bit j .c2 then Core.bit j .u
        else if Core.bit j bn = Core.bit j .u then Core.bit j .c2
        else if Core.bit j bn = Core.bit p1 .L then Core.bit j bn
        else bitCore m j (cfgBit (.up1 j b .callC2) j) bn
      rw [h1, hbp]
      cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [hne_pp1]
    · by_cases hjp1 : j = p1
      · subst hjp1
        change bitCore m p1 (cfgBit (enterCfg p1 b) p1) bn =
          if Core.bit p1 bn = Core.bit p .c2 then Core.bit p .u
          else if Core.bit p1 bn = Core.bit p .u then Core.bit p .c2
          else if Core.bit p1 bn = Core.bit p1 .L then Core.bit p1 bn
          else bitCore m p1 (cfgBit (.up1 p b .callC2) p1) bn
        rw [hbp1]
        cases hbv : b p1
        · have h1 : cfgBit (enterCfg p1 b) p1 = .enter0 := by simp [enterCfg, hbv, cfgBit]
          rw [h1]
          cases bn <;> dsimp only [bitCore, bitM0, quietSt] <;> simp [hne_pp1.symm]
        · have h1 : cfgBit (enterCfg p1 b) p1 = .enter1 := by simp [enterCfg, hbv, cfgBit]
          rw [h1]
          cases bn <;> dsimp only [bitCore, bitM1, quietSt] <;> simp [hne_pp1.symm]
      · have hv1 : j.val ≠ p.val := fun h => hjp (Fin.ext h)
        have hv2 : j.val ≠ p1.val := fun h => hjp1 (Fin.ext h)
        have hsame : cfgBit (enterCfg p1 b) j = cfgBit (.up1 p b .callC2) j := by
          cases hbv : b p1 <;> dsimp only [enterCfg, cfgBit, p1] at hbv hv2 ⊢ <;>
            simp only [hbv, Bool.false_eq_true, ↓reduceIte]
          · by_cases hlt : j.val < p.val
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg hv1]
          · by_cases hlt : j.val < p.val
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg hv1]
        change bitCore m j (cfgBit (enterCfg p1 b) j) bn =
          if Core.bit j bn = Core.bit p .c2 then Core.bit p .u
          else if Core.bit j bn = Core.bit p .u then Core.bit p .c2
          else if Core.bit j bn = Core.bit p1 .L then Core.bit j bn
          else bitCore m j (cfgBit (.up1 p b .callC2) j) bn
        rw [hsame]; simp [hjp, hjp1]
  · cases hbv : b p1 <;>
      (dsimp only [enterCfg, p1] at hbv ⊢; simp [hbv, cfgCore, cfgTop])

private theorem reach_up1_exit_top {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (hp : ¬ p.val + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up1 p b .callC2) .topLt := by
  have hbp : cfgBit (.up1 p b .callC2) p = .callC2 := by simp [cfgBit]
  have hnl : nextL m p = .top .Lt := by unfold nextL; rw [dif_neg hp]
  have hfb : cfgCore m hm (.up1 p b .callC2) (.bit p .u) = .top .Lt := by
    change bitCore m p (cfgBit (.up1 p b .callC2) p) .u = _
    rw [hbp]; exact hnl
  refine ReachCfg.stepWith (.bit p .c2) (.bit p .u) (.top .Lt)
    (by change bitCore m p (cfgBit (.up1 p b .callC2) p) .c2 = _; rw [hbp]; rfl)
    (by simp [coreHL]) hfb
    (by simp only [beatsHL, coreHL, hnl]; exact ⟨by simp, Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | t
  · rfl
  · by_cases hjp : j = p
    · subst hjp
      change bitCore m j .call bn =
        if Core.bit j bn = Core.bit j .c2 then Core.bit j .u
        else if Core.bit j bn = Core.bit j .u then Core.bit j .c2
        else if Core.bit j bn = Core.top .Lt then Core.bit j bn
        else bitCore m j (cfgBit (.up1 j b .callC2) j) bn
      rw [hbp]; cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp
    · have hlt : j.val < p.val := by
        have := Fin.val_ne_of_ne hjp; omega
      have h1 : cfgBit (.up1 p b .callC2) j = .call := by simp [cfgBit, hlt]
      change bitCore m j .call bn =
        if Core.bit j bn = Core.bit p .c2 then Core.bit p .u
        else if Core.bit j bn = Core.bit p .u then Core.bit p .c2
        else if Core.bit j bn = Core.top .Lt then Core.bit j bn
        else bitCore m j (cfgBit (.up1 p b .callC2) j) bn
      rw [h1]; simp [hjp]
  · cases t <;> rfl

private theorem reach_up0_exit_drv {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (b : Fin m → Bool) :
    ReachCfg hm hk (.up0 ⟨0, hm⟩ b .flipR0) (.drv .R0 b false) := by
  let z : Fin m := ⟨0, hm⟩
  have hbz : cfgBit (.up0 z b .flipR0) z = .flipR0 := by simp [cfgBit]
  have hpv : prevV m z = .drv .dv := by unfold prevV; rw [dif_pos rfl]
  have hL : .drv .dv ∈ (coreHL m hm (.bit z .r0)).2 := by simp [coreHL, hpv]
  refine ReachCfg.stepWith (.bit z .r0) (.drv .dv) (.drv .dw)
    (by change bitCore m z (cfgBit (.up0 z b .flipR0) z) .r0 = _; rw [hbz]; rfl)
    hL rfl
    (by simp only [beatsHL, coreHL]; exact ⟨by simp [z], Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | t
  · cases d <;> rfl
  · by_cases hjz : j = z
    · subst hjz
      change bitCore m z .waitR0 bn =
        if Core.bit z bn = Core.bit z .r0 then Core.drv .dv
        else if Core.bit z bn = Core.drv .dv then Core.bit z .r0
        else if Core.bit z bn = Core.drv .dw then Core.bit z bn
        else bitCore m z (cfgBit (.up0 z b .flipR0) z) bn
      rw [hbz]
      cases bn <;> dsimp only [bitCore, bitM0, bitM1] <;> simp [hpv]
    · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
      have h1 : cfgBit (.drv .R0 b false) j = quietSt (b j) := by simp [cfgBit, hv]
      have h2 : cfgBit (.up0 z b .flipR0) j = quietSt (b j) := by
        dsimp only [cfgBit, z]; rw [if_neg (by omega), if_neg hv]
      change bitCore m j (cfgBit (.drv .R0 b false) j) bn =
        if Core.bit j bn = Core.bit z .r0 then Core.drv .dv
        else if Core.bit j bn = Core.drv .dv then Core.bit z .r0
        else if Core.bit j bn = Core.drv .dw then Core.bit j bn
        else bitCore m j (cfgBit (.up0 z b .flipR0) j) bn
      rw [h1, h2]; simp [hjz]
  · rfl

private theorem reach_up0_exit_unw {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.up0 ⟨q.val + 1, hq⟩ b .flipR0) (.unw q hq .R0 b .w) := by
  let p : Fin m := ⟨q.val + 1, hq⟩
  have hne : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
  have hbp : cfgBit (.up0 p b .flipR0) p = .flipR0 := by simp [cfgBit]
  have hbq : cfgBit (.up0 p b .flipR0) q = .call := by simp [cfgBit, p]
  have hpv : prevV m p = .bit q .v := by
    unfold prevV; rw [dif_neg (by dsimp [p]; omega)]; rfl
  have hnr : nextR m q true = .bit p .r0 := by
    unfold nextR; rw [dif_pos hq]; rfl
  have hL : .bit q .v ∈ (coreHL m hm (.bit p .r0)).2 := by simp [coreHL, hpv]
  have hfb : cfgCore m hm (.up0 p b .flipR0) (.bit q .v) = .bit q .w := by
    change bitCore m q (cfgBit (.up0 p b .flipR0) q) .v = _; rw [hbq]; rfl
  refine ReachCfg.stepWith (.bit p .r0) (.bit q .v) (.bit q .w)
    (by change bitCore m p (cfgBit (.up0 p b .flipR0) p) .r0 = _; rw [hbp]; rfl)
    hL hfb
    (by
      simp only [beatsHL, coreHL, hq, ↓reduceDIte]
      exact ⟨by simp [p], Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | t
  · rfl
  · by_cases hjq : j = q
    · subst hjq
      have h1 : cfgBit (.unw j hq .R0 b .w) j = .unwW true := by simp [cfgBit, unwBitSt]
      change bitCore m j (cfgBit (.unw j hq .R0 b .w) j) bn =
        if Core.bit j bn = Core.bit p .r0 then Core.bit j .v
        else if Core.bit j bn = Core.bit j .v then Core.bit p .r0
        else if Core.bit j bn = Core.bit j .w then Core.bit j bn
        else bitCore m j (cfgBit (.up0 p b .flipR0) j) bn
      rw [h1, hbq]
      cases bn <;> dsimp only [bitCore, bitCall] <;> simp [hne.symm, hnr]
    · by_cases hjp : j = p
      · subst hjp
        have h1 : cfgBit (.unw q hq .R0 b .w) p = .waitR0 := by
          dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
        change bitCore m p (cfgBit (.unw q hq .R0 b .w) p) bn =
          if Core.bit p bn = Core.bit p .r0 then Core.bit q .v
          else if Core.bit p bn = Core.bit q .v then Core.bit p .r0
          else if Core.bit p bn = Core.bit q .w then Core.bit p bn
          else bitCore m p (cfgBit (.up0 p b .flipR0) p) bn
        rw [h1, hbp]
        cases bn <;> dsimp only [bitCore, bitM0, bitM1] <;> simp [hne, hpv]
      · have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
        have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
        have hsame : cfgBit (.unw q hq .R0 b .w) j = cfgBit (.up0 p b .flipR0) j := by
          dsimp only [cfgBit, p]
          by_cases hlt : j.val < q.val
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg (by omega), if_neg hvp]
        change bitCore m j (cfgBit (.unw q hq .R0 b .w) j) bn =
          if Core.bit j bn = Core.bit p .r0 then Core.bit q .v
          else if Core.bit j bn = Core.bit q .v then Core.bit p .r0
          else if Core.bit j bn = Core.bit q .w then Core.bit j bn
          else bitCore m j (cfgBit (.up0 p b .flipR0) j) bn
        rw [hsame]; simp [hjp, hjq]
  · rfl

private theorem reach_drv_cycle {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (r0 : Bool) (b : Fin m → Bool) :
    ReachCfg hm hk (.drv (if r0 then .R0 else .R1U) b false)
      (enterCfg ⟨0, hm⟩ (Function.update b ⟨0, hm⟩ r0)) := by
  let z : Fin m := ⟨0, hm⟩
  let wk : WaitKind := if r0 then .R0 else .R1U
  let fst : FinSt := if r0 then .p0R0 else .p1
  let b' : Fin m → Bool := Function.update b z r0
  have hpv : prevV m z = .drv .dv := by unfold prevV; rw [dif_pos rfl]
  have hpu : prevU m z = .drv .du := by unfold prevU; rw [dif_pos rfl]
  have s1 : ReachCfg hm hk (.drv wk b false) (.drv wk b true) := by
    refine ReachCfg.stepWith (.drv .dw) (.drv .dc) (.drv .du)
      (by cases r0 <;> rfl) (by simp [coreHL]) (by cases r0 <;> rfl)
      (by simp [beatsHL, coreHL]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | t
    · cases r0 <;> cases d <;> rfl
    · simp [cfgCore, cfgBit]
    · rfl
  have s2 : ReachCfg hm hk (.drv wk b true) (.drvFin b fst) := by
    let oldbn : BitNode := if r0 then .p0 else .p1
    have hfb : cfgCore m hm (.drv wk b true) (.bit z .L) = .bit z oldbn := by
      change bitCore m z (cfgBit (.drv wk b true) z) .L = _
      cases r0 <;> rfl
    refine ReachCfg.stepWith (.drv .du) (.bit z .L) (.bit z oldbn)
      (by cases r0 <;> rfl) (by simp [coreHL, z]) hfb
      (by cases r0 <;> simp [beatsHL, coreHL, hpu, oldbn]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | t
    · cases r0 <;> cases d <;> simp [cfgCore, cfgDrv, drvCore, wk, fst, z]
    · by_cases hjz : j = z
      · subst hjz
        change bitCore m z (finBitSt fst) bn =
          if Core.bit z bn = Core.drv .du then Core.bit z .L
          else if Core.bit z bn = Core.bit z .L then Core.drv .du
          else if Core.bit z bn = Core.bit z oldbn then Core.bit z bn
          else bitCore m z (waitBitSt wk) bn
        cases r0 <;> cases bn <;>
          dsimp only [wk, fst, waitBitSt, finBitSt, oldbn, bitCore, bitM0, bitM1] <;>
          simp [hpu]
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        change bitCore m j (cfgBit (.drvFin b fst) j) bn =
          if Core.bit j bn = Core.drv .du then Core.bit z .L
          else if Core.bit j bn = Core.bit z .L then Core.drv .du
          else if Core.bit j bn = Core.bit z oldbn then Core.bit j bn
          else bitCore m j (cfgBit (.drv wk b true) j) bn
        simp only [cfgBit, hv, ↓reduceIte, reduceCtorEq, Core.bit.injEq, hjz, false_and]
    · rfl
  have s3 : ReachCfg hm hk (.drvFin b fst) (.drvDone b' false) := by
    let pbn : BitNode := if r0 then .p0 else .p1
    let rbn : BitNode := if r0 then .r0 else .r1
    have hfb : cfgCore m hm (.drvFin b fst) (.bit z rbn) = .drv .dv := by
      change bitCore m z (cfgBit (.drvFin b fst) z) rbn = _
      cases r0 <;> (dsimp only [cfgBit, fst, finBitSt, rbn, bitCore]; exact hpv)
    refine ReachCfg.stepWith (.bit z pbn) (.bit z rbn) (.drv .dv)
      (by cases r0 <;> rfl) (by cases r0 <;> simp [coreHL, pbn, rbn]) hfb
      (by cases r0 <;> simp [beatsHL, coreHL, hpv, pbn, rbn]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | t
    · cases r0 <;> cases d <;>
        simp [cfgCore, cfgDrv, drvCore, fst, pbn, rbn, z]
    · by_cases hjz : j = z
      · subst hjz
        have hb'z : b' z = r0 := Function.update_self z r0 b
        change bitCore m z (quietSt (b' z)) bn =
          if Core.bit z bn = Core.bit z pbn then Core.bit z rbn
          else if Core.bit z bn = Core.bit z rbn then Core.bit z pbn
          else if Core.bit z bn = Core.drv .dv then Core.bit z bn
          else bitCore m z (cfgBit (.drvFin b fst) z) bn
        rw [hb'z]
        cases r0 <;> cases bn <;>
          dsimp only [cfgBit, fst, finBitSt, quietSt, pbn, rbn, bitCore, bitM0, bitM1, z] <;>
          simp
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have hb'j : b' j = b j := Function.update_of_ne hjz r0 b
        change bitCore m j (quietSt (b' j)) bn =
          if Core.bit j bn = Core.bit z pbn then Core.bit z rbn
          else if Core.bit j bn = Core.bit z rbn then Core.bit z pbn
          else if Core.bit j bn = Core.drv .dv then Core.bit j bn
          else bitCore m j (cfgBit (.drvFin b fst) j) bn
        rw [hb'j]; simp [cfgBit, hv, hjz]
    · rfl
  have s4 : ReachCfg hm hk (.drvDone b' false) (.drvDone b' true) := by
    refine ReachCfg.stepWith (.drv .dv) (.drv .dw) (.drv .dc) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | t
    · cases d <;> rfl
    · simp [cfgCore, cfgBit]
    · rfl
  have s5 : ReachCfg hm hk (.drvDone b' true) (enterCfg z b') := by
    have hb'z : b' z = r0 := Function.update_self z r0 b
    refine ReachCfg.stepWith (.drv .dc) (.drv .du) (.bit z .L) rfl (by simp [coreHL]) rfl
      (by simp [beatsHL, coreHL, z]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | t
    · cases r0 <;> simp [enterCfg, hb'z, cfgCore, cfgDrv, drvCore] <;> cases d <;> rfl
    · by_cases hjz : j = z
      · subst hjz
        change bitCore m z (cfgBit (enterCfg z b') z) bn =
          if Core.bit z bn = Core.drv .dc then Core.drv .du
          else if Core.bit z bn = Core.drv .du then Core.drv .dc
          else if Core.bit z bn = Core.bit z .L then Core.bit z bn
          else bitCore m z (quietSt (b' z)) bn
        rw [hb'z]
        cases r0
        · have h1 : cfgBit (enterCfg z b') z = .enter0 := by simp [enterCfg, hb'z, cfgBit]
          rw [h1]; cases bn <;> dsimp only [quietSt, bitCore, bitM0] <;> simp
        · have h1 : cfgBit (enterCfg z b') z = .enter1 := by simp [enterCfg, hb'z, cfgBit]
          rw [h1]; cases bn <;> dsimp only [quietSt, bitCore, bitM1] <;> simp
      · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
        have h1 : cfgBit (enterCfg z b') j = quietSt (b' j) := by
          cases r0 <;> simp [enterCfg, hb'z, cfgBit, z, hv]
        change bitCore m j (cfgBit (enterCfg z b') j) bn =
          if Core.bit j bn = Core.drv .dc then Core.drv .du
          else if Core.bit j bn = Core.drv .du then Core.drv .dc
          else if Core.bit j bn = Core.bit z .L then Core.bit j bn
          else bitCore m j (quietSt (b' j)) bn
        rw [h1]; simp [hjz]
    · cases r0 <;> simp [enterCfg, hb'z, cfgCore, cfgTop]
  exact (((s1.trans s2).trans s3).trans s4).trans s5

private theorem reach_unw_to_done {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q : Fin m) (hq : q.val + 1 < m) (r0 : Bool) (b : Fin m → Bool) :
    ReachCfg hm hk (.unw q hq (if r0 then .R0 else .R1U) b .u)
      (.unwDone q hq (Function.update b ⟨q.val + 1, hq⟩ r0) true) := by
  let p : Fin m := ⟨q.val + 1, hq⟩
  let wk : WaitKind := if r0 then .R0 else .R1U
  let fst : FinSt := if r0 then .p0R0 else .p1
  let b' : Fin m → Bool := Function.update b p r0
  have hne : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
  have hnl : nextL m q = .bit p .L := by unfold nextL; rw [dif_pos hq]
  have hpu : prevU m p = .bit q .u := by
    unfold prevU; rw [dif_neg (by dsimp [p]; omega)]; rfl
  have hpv : prevV m p = .bit q .v := by
    unfold prevV; rw [dif_neg (by dsimp [p]; omega)]; rfl
  have hnr : nextR m q r0 = .bit p (if r0 then .r0 else .r1) := by
    unfold nextR; rw [dif_pos hq]
  have s1 : ReachCfg hm hk (.unw q hq wk b .u) (.unwFin q hq b fst) := by
    let oldbn : BitNode := if r0 then .p0 else .p1
    have hqst : cfgBit (.unw q hq wk b .u) q = .unwU r0 := by
      cases r0 <;> simp [cfgBit, wk, unwBitSt]
    have hpst : cfgBit (.unw q hq wk b .u) p = waitBitSt wk := by
      dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hfb : cfgCore m hm (.unw q hq wk b .u) (.bit p .L) = .bit p oldbn := by
      change bitCore m p (cfgBit (.unw q hq wk b .u) p) .L = _
      rw [hpst]; cases r0 <;> rfl
    refine ReachCfg.stepWith (.bit q .u) (.bit p .L) (.bit p oldbn)
      (by change bitCore m q (cfgBit (.unw q hq wk b .u) q) .u = _; rw [hqst]; rfl)
      (by simp [coreHL, hnl]) hfb
      (by cases r0 <;> simp [beatsHL, coreHL, hpu, oldbn]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | t
    · rfl
    · by_cases hjq : j = q
      · subst hjq
        have h1 : cfgBit (.unwFin j hq b fst) j = .unwHold r0 := by
          cases r0 <;> simp [cfgBit, fst]
        change bitCore m j (cfgBit (.unwFin j hq b fst) j) bn =
          if Core.bit j bn = Core.bit j .u then Core.bit p .L
          else if Core.bit j bn = Core.bit p .L then Core.bit j .u
          else if Core.bit j bn = Core.bit p oldbn then Core.bit j bn
          else bitCore m j (cfgBit (.unw j hq wk b .u) j) bn
        rw [h1, hqst]
        cases r0 <;> cases bn <;>
          dsimp only [bitCore, bitM0, bitCall, oldbn] <;> simp [hne.symm, hnl]
      · by_cases hjp : j = p
        · subst hjp
          have h1 : cfgBit (.unwFin q hq b fst) p = finBitSt fst := by
            dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          change bitCore m p (cfgBit (.unwFin q hq b fst) p) bn =
            if Core.bit p bn = Core.bit q .u then Core.bit p .L
            else if Core.bit p bn = Core.bit p .L then Core.bit q .u
            else if Core.bit p bn = Core.bit p oldbn then Core.bit p bn
            else bitCore m p (cfgBit (.unw q hq wk b .u) p) bn
          rw [h1, hpst]
          cases r0 <;> cases bn <;>
            dsimp only [wk, fst, waitBitSt, finBitSt, oldbn, bitCore, bitM0, bitM1] <;>
            simp [hne, hpu]
        · have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
          have hsame : cfgBit (.unwFin q hq b fst) j = cfgBit (.unw q hq wk b .u) j := by
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg hlt, if_neg hvq, if_neg hvp]
          change bitCore m j (cfgBit (.unwFin q hq b fst) j) bn =
            if Core.bit j bn = Core.bit q .u then Core.bit p .L
            else if Core.bit j bn = Core.bit p .L then Core.bit q .u
            else if Core.bit j bn = Core.bit p oldbn then Core.bit j bn
            else bitCore m j (cfgBit (.unw q hq wk b .u) j) bn
          rw [hsame]; simp [hjq, hjp]
    · rfl
  have s2 : ReachCfg hm hk (.unwFin q hq b fst) (.unwDone q hq b' false) := by
    let pbn : BitNode := if r0 then .p0 else .p1
    let rbn : BitNode := if r0 then .r0 else .r1
    have hqst : cfgBit (.unwFin q hq b fst) q = .unwHold r0 := by
      cases r0 <;> simp [cfgBit, fst]
    have hpst : cfgBit (.unwFin q hq b fst) p = finBitSt fst := by
      dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hfb : cfgCore m hm (.unwFin q hq b fst) (.bit p rbn) = .bit q .v := by
      change bitCore m p (cfgBit (.unwFin q hq b fst) p) rbn = _
      rw [hpst]; cases r0 <;> (dsimp only [fst, finBitSt, rbn, bitCore]; exact hpv)
    refine ReachCfg.stepWith (.bit p pbn) (.bit p rbn) (.bit q .v)
      (by change bitCore m p (cfgBit (.unwFin q hq b fst) p) pbn = _; rw [hpst]; cases r0 <;> rfl)
      (by cases r0 <;> simp [coreHL, pbn, rbn]) hfb
      (by cases r0 <;> simp [beatsHL, coreHL, hpv, pbn, rbn]) (fun x => ?_)
    rcases x with d | ⟨j, bn⟩ | t
    · rfl
    · by_cases hjq : j = q
      · subst hjq
        have h1 : cfgBit (.unwDone j hq b' false) j = .unwV := by simp [cfgBit]
        change bitCore m j (cfgBit (.unwDone j hq b' false) j) bn =
          if Core.bit j bn = Core.bit p pbn then Core.bit p rbn
          else if Core.bit j bn = Core.bit p rbn then Core.bit p pbn
          else if Core.bit j bn = Core.bit j .v then Core.bit j bn
          else bitCore m j (cfgBit (.unwFin j hq b fst) j) bn
        rw [h1, hqst]
        cases r0 <;> cases bn <;>
          dsimp only [bitCore, bitM0, pbn, rbn] <;> simp [hne.symm]
      · by_cases hjp : j = p
        · subst hjp
          have hb'p : b' p = r0 := Function.update_self p r0 b
          have h1 : cfgBit (.unwDone q hq b' false) p = quietSt r0 := by
            dsimp only [cfgBit, p]; rw [if_neg (by omega), if_neg (by omega)]; exact congrArg quietSt hb'p
          change bitCore m p (cfgBit (.unwDone q hq b' false) p) bn =
            if Core.bit p bn = Core.bit p pbn then Core.bit p rbn
            else if Core.bit p bn = Core.bit p rbn then Core.bit p pbn
            else if Core.bit p bn = Core.bit q .v then Core.bit p bn
            else bitCore m p (cfgBit (.unwFin q hq b fst) p) bn
          rw [h1, hpst]
          cases r0 <;> cases bn <;>
            dsimp only [fst, finBitSt, quietSt, pbn, rbn, bitCore, bitM0, bitM1] <;> simp [hne]
        · have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
          have hb'j : b' j = b j := Function.update_of_ne hjp r0 b
          have hsame : cfgBit (.unwDone q hq b' false) j = cfgBit (.unwFin q hq b fst) j := by
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val
            · rw [if_pos hlt, if_pos hlt]
            · rw [if_neg hlt, if_neg hvq, if_neg hlt, if_neg hvq, if_neg hvp, hb'j]
          change bitCore m j (cfgBit (.unwDone q hq b' false) j) bn =
            if Core.bit j bn = Core.bit p pbn then Core.bit p rbn
            else if Core.bit j bn = Core.bit p rbn then Core.bit p pbn
            else if Core.bit j bn = Core.bit q .v then Core.bit j bn
            else bitCore m j (cfgBit (.unwFin q hq b fst) j) bn
          rw [hsame]; simp [hjq, hjp]
    · rfl
  have s3 : ReachCfg hm hk (.unwDone q hq b' false) (.unwDone q hq b' true) :=
    ReachCfg.localBit (i := q) .unwV .unwR1 .v .w .r1 (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl
      (fun j hj => by have hv : j.val ≠ q.val := fun h => hj (Fin.ext h); simp [cfgBit, hv])
      rfl (by simp [coreHL, hq]) rfl (by simp [beatsHL, coreHL]) (fun bn => by cases bn <;> rfl)
  exact (s1.trans s2).trans s3

private theorem reach_unwDone_drv {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (hq : (⟨0, hm⟩ : Fin m).val + 1 < m) (b : Fin m → Bool) :
    ReachCfg hm hk (.unwDone ⟨0, hm⟩ hq b true) (.drv .R1U b false) := by
  let z : Fin m := ⟨0, hm⟩
  have hbz : cfgBit (.unwDone z hq b true) z = .unwR1 := by simp [cfgBit]
  have hpv : prevV m z = .drv .dv := by unfold prevV; rw [dif_pos rfl]
  refine ReachCfg.stepWith (.bit z .r1) (.drv .dv) (.drv .dw)
    (by change bitCore m z (cfgBit (.unwDone z hq b true) z) .r1 = _; rw [hbz]; rfl)
    (by simp [coreHL, hpv]) rfl
    (by simp only [beatsHL, coreHL]; exact ⟨by simp [z], Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | t
  · cases d <;> rfl
  · by_cases hjz : j = z
    · subst hjz
      change bitCore m z .waitR1U bn =
        if Core.bit z bn = Core.bit z .r1 then Core.drv .dv
        else if Core.bit z bn = Core.drv .dv then Core.bit z .r1
        else if Core.bit z bn = Core.drv .dw then Core.bit z bn
        else bitCore m z (cfgBit (.unwDone z hq b true) z) bn
      rw [hbz]; cases bn <;> dsimp only [bitCore, bitM0] <;> simp [hpv]
    · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
      have h1 : cfgBit (.drv .R1U b false) j = quietSt (b j) := by simp [cfgBit, hv]
      have h2 : cfgBit (.unwDone z hq b true) j = quietSt (b j) := by
        dsimp only [cfgBit, z]; rw [if_neg (by omega), if_neg hv]
      change bitCore m j (cfgBit (.drv .R1U b false) j) bn =
        if Core.bit j bn = Core.bit z .r1 then Core.drv .dv
        else if Core.bit j bn = Core.drv .dv then Core.bit z .r1
        else if Core.bit j bn = Core.drv .dw then Core.bit j bn
        else bitCore m j (cfgBit (.unwDone z hq b true) j) bn
      rw [h1, h2]; simp [hjz]
  · rfl

private theorem reach_unwDone_unw {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (q0 : Fin m) (hq1 : q0.val + 1 < m) (hq2 : (⟨q0.val + 1, hq1⟩ : Fin m).val + 1 < m)
    (b : Fin m → Bool) :
    ReachCfg hm hk (.unwDone ⟨q0.val + 1, hq1⟩ hq2 b true) (.unw q0 hq1 .R1U b .w) := by
  let q : Fin m := ⟨q0.val + 1, hq1⟩
  have hne : q ≠ q0 := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
  have hbq : cfgBit (.unwDone q hq2 b true) q = .unwR1 := by simp [cfgBit]
  have hbq0 : cfgBit (.unwDone q hq2 b true) q0 = .call := by simp [cfgBit, q]
  have hpv : prevV m q = .bit q0 .v := by
    unfold prevV; rw [dif_neg (by dsimp [q]; omega)]; rfl
  have hnr : nextR m q0 false = .bit q .r1 := by
    unfold nextR; rw [dif_pos hq1]; rfl
  have hfb : cfgCore m hm (.unwDone q hq2 b true) (.bit q0 .v) = .bit q0 .w := by
    change bitCore m q0 (cfgBit (.unwDone q hq2 b true) q0) .v = _; rw [hbq0]; rfl
  refine ReachCfg.stepWith (.bit q .r1) (.bit q0 .v) (.bit q0 .w)
    (by change bitCore m q (cfgBit (.unwDone q hq2 b true) q) .r1 = _; rw [hbq]; rfl)
    (by simp [coreHL, hpv]) hfb
    (by simp only [beatsHL, coreHL, hq1, ↓reduceDIte]; exact ⟨by simp [q], Or.inr ⟨by simp, by simp⟩⟩)
    (fun x => ?_)
  rcases x with d | ⟨j, bn⟩ | t
  · rfl
  · by_cases hj0 : j = q0
    · subst hj0
      have h1 : cfgBit (.unw j hq1 .R1U b .w) j = .unwW false := by simp [cfgBit, unwBitSt]
      change bitCore m j (cfgBit (.unw j hq1 .R1U b .w) j) bn =
        if Core.bit j bn = Core.bit q .r1 then Core.bit j .v
        else if Core.bit j bn = Core.bit j .v then Core.bit q .r1
        else if Core.bit j bn = Core.bit j .w then Core.bit j bn
        else bitCore m j (cfgBit (.unwDone q hq2 b true) j) bn
      rw [h1, hbq0]; cases bn <;> dsimp only [bitCore, bitCall] <;> simp [hne.symm, hnr]
    · by_cases hjq : j = q
      · subst hjq
        have h1 : cfgBit (.unw q0 hq1 .R1U b .w) q = .waitR1U := by
          dsimp only [cfgBit, q]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
        change bitCore m q (cfgBit (.unw q0 hq1 .R1U b .w) q) bn =
          if Core.bit q bn = Core.bit q .r1 then Core.bit q0 .v
          else if Core.bit q bn = Core.bit q0 .v then Core.bit q .r1
          else if Core.bit q bn = Core.bit q0 .w then Core.bit q bn
          else bitCore m q (cfgBit (.unwDone q hq2 b true) q) bn
        rw [h1, hbq]; cases bn <;> dsimp only [bitCore, bitM0] <;> simp [hne, hpv]
      · have hv0 : j.val ≠ q0.val := fun h => hj0 (Fin.ext h)
        have hvq : j.val ≠ q0.val + 1 := fun h => hjq (Fin.ext h)
        have hsame : cfgBit (.unw q0 hq1 .R1U b .w) j = cfgBit (.unwDone q hq2 b true) j := by
          dsimp only [cfgBit, q]
          by_cases hlt : j.val < q0.val
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg hv0, if_neg hvq, if_neg (by omega), if_neg hvq]
        change bitCore m j (cfgBit (.unw q0 hq1 .R1U b .w) j) bn =
          if Core.bit j bn = Core.bit q .r1 then Core.bit q0 .v
          else if Core.bit j bn = Core.bit q0 .v then Core.bit q .r1
          else if Core.bit j bn = Core.bit q0 .w then Core.bit j bn
          else bitCore m j (cfgBit (.unwDone q hq2 b true) j) bn
        rw [hsame]; simp [hj0, hjq]
  · rfl

private def unwReset (m : ℕ) (q : ℕ) (r0 : Bool) (b : Fin m → Bool) (j : Fin m) : Bool :=
  if j.val ≤ q then false else if j.val = q + 1 then r0 else b j

private theorem reach_unw_all {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    ∀ (q : ℕ) (hq : q + 1 < m) (r0 : Bool) (b : Fin m → Bool),
      ReachCfg hm hk (.unw ⟨q, by omega⟩ hq (if r0 then .R0 else .R1U) b .w)
        (enterCfg ⟨0, hm⟩ (unwReset m q r0 b))
  | 0, hq, r0, b => by
    have h1 := reach_unw_local hm hk ⟨0, hm⟩ hq (if r0 then .R0 else .R1U) b
    have h2 := reach_unw_to_done hm hk ⟨0, hm⟩ hq r0 b
    have h3 := reach_unwDone_drv hm hk hq (Function.update b ⟨1, hq⟩ r0)
    have h4 := reach_drv_cycle hm hk false (Function.update b ⟨1, hq⟩ r0)
    have heq : Function.update (Function.update b ⟨1, hq⟩ r0) ⟨0, hm⟩ false =
        unwReset m 0 r0 b := by
      funext j; simp only [unwReset, Function.update]
      by_cases h0 : j.val = 0
      · have hj : j = ⟨0, hm⟩ := Fin.ext h0; simp [hj]
      · have hj0 : j ≠ ⟨0, hm⟩ := fun h => h0 (congrArg Fin.val h)
        by_cases h1 : j.val = 1
        · have hj1 : j = ⟨1, hq⟩ := Fin.ext h1; simp [hj1]
        · have hj1 : j ≠ ⟨1, hq⟩ := fun h => h1 (congrArg Fin.val h)
          simp [hj0, hj1, h0, h1]
    rw [heq] at h4
    exact ((h1.trans h2).trans h3).trans h4
  | q0 + 1, hq, r0, b => by
    have hq1 : q0 + 1 < m := by omega
    have h1 := reach_unw_local hm hk ⟨q0 + 1, hq1⟩ hq (if r0 then .R0 else .R1U) b
    have h2 := reach_unw_to_done hm hk ⟨q0 + 1, hq1⟩ hq r0 b
    have h3 := reach_unwDone_unw hm hk ⟨q0, by omega⟩ hq1 hq
      (Function.update b ⟨q0 + 2, hq⟩ r0)
    have h4 := reach_unw_all hm hk q0 hq1 false (Function.update b ⟨q0 + 2, hq⟩ r0)
    have heq : unwReset m q0 false (Function.update b ⟨q0 + 2, hq⟩ r0) =
        unwReset m (q0 + 1) r0 b := by
      funext j; simp only [unwReset, Function.update]
      by_cases hle : j.val ≤ q0
      · rw [if_pos hle, if_pos (by omega)]
      · by_cases he1 : j.val = q0 + 1
        · rw [if_neg hle, if_pos he1, if_pos (by omega)]
        · by_cases he2 : j.val = q0 + 2
          · have hj : j = ⟨q0 + 2, hq⟩ := Fin.ext he2
            rw [if_neg hle, if_neg he1, if_neg (by omega), if_pos he2]; simp [hj]
          · have hj : j ≠ ⟨q0 + 2, hq⟩ := fun h => he2 (congrArg Fin.val h)
            rw [if_neg hle, if_neg he1, if_neg (by omega), if_neg he2]; simp [hj]
    rw [heq] at h4
    exact ((h1.trans h2).trans h3).trans h4

private def bVal (m : ℕ) (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if b i then 2 ^ i.val else 0

private def flipLow (m : ℕ) (p : Fin m) (b : Fin m → Bool) (j : Fin m) : Bool :=
  if j.val < p.val then false else if j.val = p.val then true else b j

private theorem sum_two_pow_fin {m : ℕ} :
    ∀ n : ℕ, n ≤ m →
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < n), 2 ^ i.val) + 1 = 2 ^ n
  | 0, _ => by simp
  | n + 1, hn => by
    have hfilt : Finset.univ.filter (fun i : Fin m => i.val < n + 1) =
        insert ⟨n, by omega⟩ (Finset.univ.filter (fun i : Fin m => i.val < n)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨n, by omega⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.val < n) := by
      simp
    rw [hfilt, Finset.sum_insert hnot]
    have ih := sum_two_pow_fin (m := m) n (by omega)
    dsimp only; rw [pow_succ]; omega

private theorem bVal_lt (m : ℕ) (b : Fin m → Bool) : bVal m b < 2 ^ m := by
  have hle : ∀ s : Finset (Fin m),
      ∑ i ∈ s, (if b i then 2 ^ i.val else 0) ≤ ∑ i ∈ s, 2 ^ i.val := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      split_ifs
      · exact Nat.add_le_add_left ih _
      · rw [Nat.zero_add]; exact Nat.le_add_left_of_le ih
  have h1 : bVal m b ≤ ∑ i : Fin m, 2 ^ i.val := hle Finset.univ
  have h2 : (∑ i : Fin m, 2 ^ i.val) + 1 = 2 ^ m := by
    have := sum_two_pow_fin (m := m) m le_rfl
    simpa [Fin.is_lt] using this
  omega

private theorem bVal_flipLow {m : ℕ} (p : Fin m) (b : Fin m → Bool)
    (h0 : b p = false) (h1 : ∀ j : Fin m, j.val < p.val → b j = true) :
    bVal m (flipLow m p b) = bVal m b + 1 := by
  let Slt := Finset.univ.filter (fun i : Fin m => i.val < p.val)
  let Sge := Finset.univ.filter (fun i : Fin m => ¬ i.val < p.val)
  have hsplit : ∀ f : Fin m → ℕ, ∑ i : Fin m, f i = (∑ i ∈ Slt, f i) + ∑ i ∈ Sge, f i :=
    fun f => (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
  have hlt_b : ∑ i ∈ Slt, (if b i then 2 ^ i.val else 0) = ∑ i ∈ Slt, 2 ^ i.val :=
    Finset.sum_congr rfl (fun i hi => by
      have hlt : i.val < p.val := (Finset.mem_filter.mp hi).2
      simp [h1 i hlt])
  have hlt_f : ∑ i ∈ Slt, (if flipLow m p b i then 2 ^ i.val else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi => by
      have hlt : i.val < p.val := (Finset.mem_filter.mp hi).2
      simp [flipLow, hlt])
  have hpSge : p ∈ Sge := by simp [Sge]
  have hge_diff :
      ∑ i ∈ Sge, (if flipLow m p b i then 2 ^ i.val else 0) =
        (∑ i ∈ Sge, (if b i then 2 ^ i.val else 0)) + 2 ^ p.val := by
    rw [← Finset.add_sum_erase _ _ hpSge, ← Finset.add_sum_erase _ _ hpSge]
    have hrest :
        ∑ i ∈ Sge.erase p, (if flipLow m p b i then 2 ^ i.val else 0) =
          ∑ i ∈ Sge.erase p, (if b i then 2 ^ i.val else 0) :=
      Finset.sum_congr rfl (fun i hi => by
        have hne : i ≠ p := (Finset.mem_erase.mp hi).1
        have hnl : ¬ i.val < p.val := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        have hnv : i.val ≠ p.val := fun h => hne (Fin.ext h)
        simp [flipLow, hnl, hnv])
    rw [hrest]; simp [flipLow, h0]; omega
  have hpow : (∑ i ∈ Slt, 2 ^ i.val) + 1 = 2 ^ p.val :=
    sum_two_pow_fin (m := m) p.val (Nat.le_of_lt p.isLt)
  unfold bVal
  rw [hsplit (fun i => if flipLow m p b i then 2 ^ i.val else 0),
      hsplit (fun i => if b i then 2 ^ i.val else 0), hlt_f, hlt_b, hge_diff]
  omega

private theorem reach_sweep_up1 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (b : Fin m → Bool) :
    ∀ (p : ℕ) (hp : p < m), (∀ j : Fin m, j.val < p → b j = true) →
      ReachCfg hm hk (enterCfg ⟨0, hm⟩ b) (enterCfg ⟨p, hp⟩ b)
  | 0, _, _ => ReachCfg.refl _
  | p + 1, hp, h1 => by
    have hih := reach_sweep_up1 hm hk b p (by omega) (fun j hj => h1 j (by omega))
    have hbp : b ⟨p, by omega⟩ = true := h1 ⟨p, by omega⟩ (by dsimp; omega)
    have hent : enterCfg ⟨p, by omega⟩ b = .up1 ⟨p, by omega⟩ b .enter1 := by
      simp [enterCfg, hbp]
    rw [hent] at hih
    exact (hih.trans (reach_up1_local hm hk ⟨p, by omega⟩ b)).trans
      (reach_up1_exit_next hm hk ⟨p, by omega⟩ hp b)

private theorem reach_inc {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (p : Fin m) (b : Fin m → Bool)
    (h0 : b p = false) (h1 : ∀ j : Fin m, j.val < p.val → b j = true) :
    ReachCfg hm hk (enterCfg ⟨0, hm⟩ b) (enterCfg ⟨0, hm⟩ (flipLow m p b)) := by
  have hsweep := reach_sweep_up1 hm hk b p.val p.isLt h1
  have hent : enterCfg p b = .up0 p b .enter0 := by simp [enterCfg, h0]
  have h0' : enterCfg ⟨p.val, p.isLt⟩ b = .up0 p b .enter0 := hent
  rw [h0'] at hsweep
  have hloc := reach_up0_local hm hk p b
  cases hpv : p.val with
  | zero =>
    have hpz : p = ⟨0, hm⟩ := Fin.ext hpv
    subst hpz
    have hexit := reach_up0_exit_drv hm hk b
    have hcyc := reach_drv_cycle hm hk true b
    have heq : Function.update b ⟨0, hm⟩ true = flipLow m ⟨0, hm⟩ b := by
      funext j; simp only [flipLow, Function.update]
      by_cases hj : j.val = 0
      · have hje : j = ⟨0, hm⟩ := Fin.ext hj; simp [hje]
      · have hje : j ≠ ⟨0, hm⟩ := fun h => hj (congrArg Fin.val h); simp [hje, hj]
    rw [heq] at hcyc
    exact ((hsweep.trans hloc).trans hexit).trans hcyc
  | succ q =>
    have hq1 : q + 1 < m := by omega
    have hpeq : p = ⟨q + 1, hq1⟩ := Fin.ext hpv
    subst hpeq
    have hexit := reach_up0_exit_unw hm hk ⟨q, by omega⟩ hq1 b
    have hunw := reach_unw_all hm hk q hq1 true b
    have heq : unwReset m q true b = flipLow m ⟨q + 1, hq1⟩ b := by
      funext j; simp only [unwReset, flipLow]
      by_cases hlt : j.val ≤ q
      · have hlt' : j.val < q + 1 := by omega
        simp [hlt, hlt']
      · have hge' : ¬ j.val < q + 1 := by omega
        by_cases heq : j.val = q + 1 <;> simp [hlt, heq, hge']
    rw [heq] at hunw
    exact ((hsweep.trans hloc).trans hexit).trans hunw

private theorem reach_to_topFin {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ) (b : Fin m → Bool), 2 ^ m - bVal m b ≤ n →
      ReachCfg hm hk (enterCfg ⟨0, hm⟩ b) .topFin
  | 0, b, hle => absurd (bVal_lt m b) (by omega)
  | n + 1, b, hle => by
    by_cases hall : ∀ i : Fin m, b i = true
    · have htop_p : m - 1 < m := by omega
      have hs := reach_sweep_up1 hm hk b (m - 1) htop_p (fun j _ => hall j)
      have hent : enterCfg ⟨m - 1, htop_p⟩ b = .up1 ⟨m - 1, htop_p⟩ b .enter1 := by
        simp [enterCfg, hall]
      rw [hent] at hs
      exact ((hs.trans (reach_up1_local hm hk ⟨m - 1, htop_p⟩ b)).trans
        (reach_up1_exit_top hm hk ⟨m - 1, htop_p⟩ (by dsimp; omega) b)).trans
        (reach_topLt_topFin hm hk)
    · have hex : ∃ i : ℕ, ∃ hi : i < m, b ⟨i, hi⟩ = false := by
        classical
        push_neg at hall
        rcases hall with ⟨i, hi⟩
        exact ⟨i.val, i.isLt, Bool.eq_false_iff.mpr hi⟩
      classical
      let p0 := Nat.find hex
      have hp0_spec := Nat.find_spec hex
      rcases hp0_spec with ⟨hp0_lt, hp0_false⟩
      have hp0_min : ∀ j : Fin m, j.val < p0 → b j = true := fun j hj => by
        by_contra hnt
        have hfalse : b j = false := Bool.eq_false_iff.mpr hnt
        exact Nat.find_min hex hj ⟨j.isLt, hfalse⟩
      have hinc := reach_inc hm hk ⟨p0, hp0_lt⟩ b hp0_false hp0_min
      have hval := bVal_flipLow ⟨p0, hp0_lt⟩ b hp0_false hp0_min
      have hlt := bVal_lt m b
      exact hinc.trans (reach_to_topFin hm hk n (flipLow m ⟨p0, hp0_lt⟩ b) (by omega))

/-- `lowTarget` is reachable from `lowStart` by `k`-blocking moves. -/
theorem lowTarget_kReachable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k
      (lowStart m hm k) (lowTarget m k) := by
  have hr := reach_to_topFin (m := m) hm (k := k) hk (2 ^ m) (fun _ => false) (Nat.sub_le _ _)
  rcases hr (lowStart m hm k) (matches_lowStart m hm k hk) with ⟨μ', hreach, hM'⟩
  rwa [eq_lowTarget_of_matches_topFin hM'] at hreach

private def upperVal (m : ℕ) (b : Fin m → Bool) (lo : ℕ) : ℕ :=
  ∑ i : Fin m, if lo ≤ i.val ∧ b i then 2 ^ i.val else 0

private theorem upperVal_zero_of_ge (m : ℕ) (b : Fin m → Bool) {lo : ℕ} (hlo : m ≤ lo) :
    upperVal m b lo = 0 := by
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have : ¬ (lo ≤ i.val ∧ b i = true) := fun h => by omega
  simp [this]

private theorem upperVal_split (m : ℕ) (b : Fin m → Bool) (p : Fin m) :
    upperVal m b p.val = upperVal m b (p.val + 1) + (if b p then 2 ^ p.val else 0) := by
  unfold upperVal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hrest :
      ∑ i ∈ Finset.univ.erase p, (if p.val ≤ i.val ∧ b i then 2 ^ i.val else 0) =
        ∑ i ∈ Finset.univ.erase p, (if p.val + 1 ≤ i.val ∧ b i then 2 ^ i.val else 0) :=
    Finset.sum_congr rfl (fun i hi => by
      have hne : i.val ≠ p.val := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
      have hiff : p.val ≤ i.val ↔ p.val + 1 ≤ i.val := by omega
      simp [hiff])
  rw [hrest]
  simp [Nat.add_comm]

private theorem upperVal_update_of_lt (m : ℕ) (b : Fin m → Bool) (p : Fin m) (v : Bool)
    {lo : ℕ} (h : p.val < lo) :
    upperVal m (Function.update b p v) lo = upperVal m b lo := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hip : i = p
  · subst hip
    have hnot : ¬ lo ≤ i.val := by omega
    simp [hnot]
  · simp [Function.update_of_ne hip]

private theorem upperVal_update_self (m : ℕ) (b : Fin m → Bool) (p : Fin m) (v : Bool) :
    upperVal m (Function.update b p v) p.val =
      upperVal m b (p.val + 1) + (if v then 2 ^ p.val else 0) := by
  rw [upperVal_split m _ p, Function.update_self, upperVal_update_of_lt m b p v (by omega)]

private def cfgPhi {m : ℕ} : Cfg m → ℕ
  | .topLt => 2 ^ m - 1
  | .topFin => 2 ^ m
  | .up1 p b _ => upperVal m b (p.val + 1) + 2 ^ (p.val + 1) - 1
  | .up0 p b .flipR0 => upperVal m b (p.val + 1) + 2 ^ p.val
  | .up0 p b _ => upperVal m b (p.val + 1) + 2 ^ p.val - 1
  | .drv wk b _ => upperVal m b 1 + (if wk == .R0 then 1 else 0)
  | .drvFin b st => upperVal m b 1 + (if st == .p0R0 then 1 else 0)
  | .drvDone b _ => upperVal m b 0
  | .unw q _ wk b _ => upperVal m b (q.val + 2) + (if wk == .R0 then 2 ^ (q.val + 1) else 0)
  | .unwFin q _ b st => upperVal m b (q.val + 2) + (if st == .p0R0 then 2 ^ (q.val + 1) else 0)
  | .unwDone q _ b _ => upperVal m b (q.val + 1)

private theorem step_from_matches_elim {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} {c : Cfg m}
    (hM : Matches hm hk μ c)
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    ∃ (b : Core m) (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ
        (.inl (cfgTok m hm c)) (.inl b)),
      b ∈ (coreHL m hm (cfgTok m hm c)).2 ∧
      beatsHL m hm b (cfgTok m hm c) (cfgCore m hm c b) ∧
      μ' = blockingMove μ ((lowGraph m hm k hk).ne_of_adj hb.1) hb.2.1 := by
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  have htok : ∀ x : Core m, μ.val (.inl x) = .inl x ↔ x = cfgTok m hm c := fun x => by
    rw [hM.2.2 x, Sum.inl.injEq]; exact cfgCore_self_iff m hm c x
  obtain ⟨b, mb, hdir, hL, hmb, hbeat⟩ := kBlockingPair_token_elim hM.1 hM.2.1 htok hb
  have hmb_eq : mb = cfgCore m hm c b := Sum.inl.inj (hmb.symm.trans (hM.2.2 b))
  rw [hmb_eq] at hbeat
  rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨b, hb, hL, hbeat, rfl⟩
  · exact ⟨b, blockingPair_symm hb, hL, hbeat,
      blockingMove_comm μ ((lowGraph m hm k hk).ne_of_adj hb.1) hb.2.1⟩

private theorem not_kReachable_of_dead_move {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} {c : Cfg m} {b old : Core m}
    (hM : Matches hm hk μ c)
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ
        (.inl (cfgTok m hm c)) (.inl b))
    (hfb : cfgCore m hm c b = old)
    (hno : ∀ y ∈ (coreHL m hm old).2,
      ¬ beatsHL m hm y old (coreMove (cfgCore m hm c) (cfgTok m hm c) b y))
    (hne_fin0 : old ≠ .top .fin0) :
    ¬ KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k
        (blockingMove μ ((lowGraph m hm k hk).ne_of_adj hb.1) hb.2.1) (lowTarget m k) := by
  let τ := cfgTok m hm c
  let μ' := blockingMove μ ((lowGraph m hm k hk).ne_of_adj hb.1) hb.2.1
  have hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ' :=
    ⟨hM.1, .inl τ, .inl b, hb, rfl⟩
  have hacc' : IsAcceptable (lowGraph m hm k hk) μ' := hstep.isAcceptable_right
  have hpads' : PadsMated μ' := padsMated_step hM.2.1 hstep
  have hτ : cfgCore m hm c τ = τ := cfgCore_tok m hm c
  have hval : ∀ x : Core m, μ'.val (.inl x) = .inl (coreMove (cfgCore m hm c) τ b x) := fun x => by
    change blockingMoveFun μ (.inl τ) (.inl b) (.inl x) = _
    simp only [blockingMoveFun, coreMove, hM.2.2 τ, hM.2.2 b, hM.2.2 x, hτ, Sum.inl.injEq]
    split_ifs <;> simp_all
  have hτ_ne_b : τ ≠ b := fun h =>
    (lowGraph m hm k hk).ne_of_adj hb.1 (congrArg Sum.inl h)
  have hfb_ne_τ : old ≠ τ := fun h => by
    have h1 : μ.val (.inl b) = .inl τ := by rw [hM.2.2 b, hfb, h]
    have h2 : μ.val (.inl τ) = .inl b := by rw [← h1, μ.2]
    exact hb.2.1 h2
  have hfb_ne_b : old ≠ b := fun h => by
    have h1 : cfgCore m hm c b = b := hfb.trans h
    exact hτ_ne_b ((cfgCore_self_iff m hm c b).mp h1).symm
  have hsingle : ∀ x : Core m, coreMove (cfgCore m hm c) τ b x = x ↔ x = old := fun x => by
    unfold coreMove; rw [hfb]
    by_cases h1 : x = τ
    · subst h1; simp [hτ_ne_b.symm, hfb_ne_τ.symm]
    · by_cases h2 : x = b
      · subst h2; simp [h1, hτ_ne_b, hfb_ne_b.symm]
      · by_cases h3 : x = old
        · subst h3; simp [h1, h2]
        · simp only [h1, h2, h3, ↓reduceIte, cfgCore_self_iff]
          exact iff_of_false h1 not_false
  have htok' : ∀ x : Core m, μ'.val (.inl x) = .inl x ↔ x = old := fun x => by
    rw [hval x, Sum.inl.injEq]; exact hsingle x
  have hstab : IsKStable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ' := by
    refine ⟨hacc', fun u v hbp => ?_⟩
    obtain ⟨y, my, _, hL, hmy, hbeat⟩ := kBlockingPair_token_elim hacc' hpads' htok' hbp
    have hmy_eq : my = coreMove (cfgCore m hm c) τ b y := Sum.inl.inj (hmy.symm.trans (hval y))
    rw [hmy_eq] at hbeat
    exact hno y hL hbeat
  have hne : μ' ≠ lowTarget m k := fun heq => by
    have h1 : μ'.val (.inl (.top .fin0)) = .inl (.top .fin0) := by
      rw [heq, lowTarget_apply]; rfl
    exact hne_fin0 ((htok' (.top .fin0)).mp h1).symm
  exact not_kReachable_of_kStable_ne hstab hne

private def StepOrDead {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (μ' : Matching (LowV m k)) (c : Cfg m) : Prop :=
  (∃ c', Matches hm hk μ' c' ∧ cfgPhi c' ≤ cfgPhi c + 1) ∨
    ¬ KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ' (lowTarget m k)

private theorem StepOrDead.of_coreMove {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} {c c' : Cfg m} {b : Core m}
    (hM : Matches hm hk μ c)
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ
        (.inl (cfgTok m hm c)) (.inl b))
    (hnext : ∀ x : Core m, cfgCore m hm c' x = coreMove (cfgCore m hm c) (cfgTok m hm c) b x)
    (hphi : cfgPhi c' ≤ cfgPhi c + 1) :
    StepOrDead hm hk (blockingMove μ ((lowGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c :=
  Or.inl ⟨c', matches_of_blockingMove hM hb (cfgCore_tok m hm c) hnext, hphi⟩

private theorem StepOrDead.of_localBit {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (LowV m k)} {c c' : Cfg m} {i : Fin m}
    (st st' : BitSt) (tbn bbn oldbn : BitNode)
    (hM : Matches hm hk μ c)
    (htok : cfgTok m hm c = .bit i tbn)
    (hb : IsKBlockingPair (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ
        (.inl (cfgTok m hm c)) (.inl (.bit i bbn)))
    (hi1 : cfgBit c i = st) (hi2 : cfgBit c' i = st')
    (hdrv : cfgDrv c' = cfgDrv c) (htop : cfgTop c' = cfgTop c)
    (hother : ∀ j : Fin m, j ≠ i → cfgBit c' j = cfgBit c j)
    (hfb : bitCore m i st bbn = .bit i oldbn)
    (hloc : ∀ bn : BitNode,
      bitCore m i st' bn =
        if bn = tbn then .bit i bbn
        else if bn = bbn then .bit i tbn
        else if bn = oldbn then .bit i bn
        else bitCore m i st bn)
    (hphi : cfgPhi c' ≤ cfgPhi c + 1) :
    StepOrDead hm hk (blockingMove μ ((lowGraph m hm k hk).ne_of_adj hb.1) hb.2.1) c :=
  StepOrDead.of_coreMove hM hb (fun x => by
    rw [htok]
    exact coreMove_local_bit hm c c' i tbn bbn oldbn hdrv htop hother
      (by rw [hi1]; exact hfb) (fun bn => by rw [hi1, hi2]; exact hloc bn) x) hphi

private theorem stepOrDead_top_up1 {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} {c : Cfg m}
    (hc : c = .topFin ∨ c = .topLt ∨ ∃ p b st, c = .up1 p b st)
    (hM : Matches hm hk μ c)
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    StepOrDead hm hk μ' c := by
  obtain ⟨b, hb, hL, hbeat, rfl⟩ := step_from_matches_elim hM hstep
  rcases hc with rfl | rfl | ⟨p, bv, st, rfl⟩
  · simp [cfgTok, coreHL] at hL
  · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    subst hL
    refine StepOrDead.of_coreMove (c' := .topFin) hM hb (fun x => ?_) ?_
    · rcases x with d | ⟨j, bn⟩ | t
      · rfl
      · rfl
      · cases t <;> rfl
    · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      simp only [cfgPhi]; omega
  · have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ p →
        cfgBit (.up1 p bv st₂) j = cfgBit (.up1 p bv st₁) j := fun st₁ st₂ j hj => by
      have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
      simp [cfgBit, hv]
    cases st with
    | enter1 =>
      have hbp : cfgBit (.up1 p bv .enter1) p = .enter1 := by simp [cfgBit]
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exfalso
        have hf : cfgCore m hm (.up1 p bv .enter1) (.bit p .p0) = .bit p .r0 := by
          change bitCore m p (cfgBit (.up1 p bv .enter1) p) .p0 = _; rw [hbp]; rfl
        rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
      · exact StepOrDead.of_localBit (c' := .up1 p bv .callS1) .enter1 .callS1 .L .p1 .s1 hM rfl hb hbp
          (by simp [cfgBit]) rfl rfl (hoth _ _) rfl (fun bn => by cases bn <;> rfl)
          (by simp [cfgPhi])
    | callS1 =>
      have hbp : cfgBit (.up1 p bv .callS1) p = .callS1 := by simp [cfgBit]
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exfalso
        have hf : cfgCore m hm (.up1 p bv .callS1) (.bit p .r0) = .bit p .p0 := by
          change bitCore m p (cfgBit (.up1 p bv .callS1) p) .r0 = _; rw [hbp]; rfl
        rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
        exact prevV_ne_bit m p .p0 hbeat.symm
      · exact StepOrDead.of_localBit (c' := .up1 p bv .callC2) .callS1 .callC2 .s1 .c1 .c2 hM rfl hb hbp
          (by simp [cfgBit]) rfl rfl (hoth _ _) rfl (fun bn => by cases bn <;> rfl)
          (by simp [cfgPhi])
    | callC2 =>
      have hbp : cfgBit (.up1 p bv .callC2) p = .callC2 := by simp [cfgBit]
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      subst hL
      by_cases hp : p.val + 1 < m
      · let p1 : Fin m := ⟨p.val + 1, hp⟩
        have hne_pp1 : p ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p1] at this; omega
        have hbp1 : cfgBit (.up1 p bv .callC2) p1 = quietSt (bv p1) := by
          dsimp only [cfgBit, p1]; rw [if_neg (by omega), if_neg (by omega)]
        have hfb : cfgCore m hm (.up1 p bv .callC2) (.bit p .u) = .bit p1 .L := by
          change bitCore m p (cfgBit (.up1 p bv .callC2) p) .u = _
          rw [hbp]; change nextL m p = _; unfold nextL; rw [dif_pos hp]
        refine StepOrDead.of_coreMove (c' := enterCfg p1 bv) hM hb (fun x => ?_) ?_
        · dsimp only [cfgTok]; unfold coreMove; rw [hfb]
          rcases x with d | ⟨j, bn⟩ | t
          · cases hbv : bv p1 <;> (dsimp only [enterCfg, p1] at hbv ⊢; simp [hbv, cfgCore, cfgDrv])
          · by_cases hjp : j = p
            · subst hjp
              have h1 : cfgBit (enterCfg p1 bv) j = .call := by
                cases hbv : bv p1 <;> simp [enterCfg, hbv, cfgBit, p1]
              change bitCore m j (cfgBit (enterCfg p1 bv) j) bn =
                if Core.bit j bn = Core.bit j .c2 then Core.bit j .u
                else if Core.bit j bn = Core.bit j .u then Core.bit j .c2
                else if Core.bit j bn = Core.bit p1 .L then Core.bit j bn
                else bitCore m j (cfgBit (.up1 j bv .callC2) j) bn
              rw [h1, hbp]; cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp [hne_pp1]
            · by_cases hjp1 : j = p1
              · subst hjp1
                change bitCore m p1 (cfgBit (enterCfg p1 bv) p1) bn =
                  if Core.bit p1 bn = Core.bit p .c2 then Core.bit p .u
                  else if Core.bit p1 bn = Core.bit p .u then Core.bit p .c2
                  else if Core.bit p1 bn = Core.bit p1 .L then Core.bit p1 bn
                  else bitCore m p1 (cfgBit (.up1 p bv .callC2) p1) bn
                rw [hbp1]
                cases hbv : bv p1
                · have h1 : cfgBit (enterCfg p1 bv) p1 = .enter0 := by simp [enterCfg, hbv, cfgBit]
                  rw [h1]; cases bn <;> dsimp only [bitCore, bitM0, quietSt] <;> simp [hne_pp1.symm]
                · have h1 : cfgBit (enterCfg p1 bv) p1 = .enter1 := by simp [enterCfg, hbv, cfgBit]
                  rw [h1]; cases bn <;> dsimp only [bitCore, bitM1, quietSt] <;> simp [hne_pp1.symm]
              · have hv1 : j.val ≠ p.val := fun h => hjp (Fin.ext h)
                have hv2 : j.val ≠ p1.val := fun h => hjp1 (Fin.ext h)
                have hsame : cfgBit (enterCfg p1 bv) j = cfgBit (.up1 p bv .callC2) j := by
                  cases hbv : bv p1 <;> dsimp only [enterCfg, cfgBit, p1] at hbv hv2 ⊢ <;>
                    simp only [hbv, Bool.false_eq_true, ↓reduceIte]
                  · by_cases hlt : j.val < p.val
                    · rw [if_pos (by omega), if_pos hlt]
                    · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg hv1]
                  · by_cases hlt : j.val < p.val
                    · rw [if_pos (by omega), if_pos hlt]
                    · rw [if_neg (by omega), if_neg (by omega), if_neg hlt, if_neg hv1]
                change bitCore m j (cfgBit (enterCfg p1 bv) j) bn =
                  if Core.bit j bn = Core.bit p .c2 then Core.bit p .u
                  else if Core.bit j bn = Core.bit p .u then Core.bit p .c2
                  else if Core.bit j bn = Core.bit p1 .L then Core.bit j bn
                  else bitCore m j (cfgBit (.up1 p bv .callC2) j) bn
                rw [hsame]; simp [hjp, hjp1]
          · cases hbv : bv p1 <;> (dsimp only [enterCfg, p1] at hbv ⊢; simp [hbv, cfgCore, cfgTop])
        · have hsp := upperVal_split m bv p1
          have hpow : 1 ≤ 2 ^ (p.val + 1) := Nat.one_le_two_pow
          cases hbv : bv p1 <;>
            (dsimp only [enterCfg, p1] at hbv hsp ⊢; simp only [hbv, Bool.false_eq_true, ↓reduceIte,
              cfgPhi] at hsp ⊢; try rw [pow_succ]; omega)
      · have hfb : cfgCore m hm (.up1 p bv .callC2) (.bit p .u) = .top .Lt := by
          change bitCore m p (cfgBit (.up1 p bv .callC2) p) .u = _
          rw [hbp]; change nextL m p = _; unfold nextL; rw [dif_neg hp]
        refine StepOrDead.of_coreMove (c' := .topLt) hM hb (fun x => ?_) ?_
        · dsimp only [cfgTok]; unfold coreMove; rw [hfb]
          rcases x with d | ⟨j, bn⟩ | t
          · rfl
          · by_cases hjp : j = p
            · subst hjp
              change bitCore m j .call bn =
                if Core.bit j bn = Core.bit j .c2 then Core.bit j .u
                else if Core.bit j bn = Core.bit j .u then Core.bit j .c2
                else if Core.bit j bn = Core.top .Lt then Core.bit j bn
                else bitCore m j (cfgBit (.up1 j bv .callC2) j) bn
              rw [hbp]; cases bn <;> dsimp only [bitCore, bitCall, bitM1] <;> simp
            · have hlt : j.val < p.val := by have := Fin.val_ne_of_ne hjp; omega
              have h1 : cfgBit (.up1 p bv .callC2) j = .call := by simp [cfgBit, hlt]
              change bitCore m j .call bn =
                if Core.bit j bn = Core.bit p .c2 then Core.bit p .u
                else if Core.bit j bn = Core.bit p .u then Core.bit p .c2
                else if Core.bit j bn = Core.top .Lt then Core.bit j bn
                else bitCore m j (cfgBit (.up1 p bv .callC2) j) bn
              rw [h1]; simp [hjp]
          · cases t <;> rfl
        · have heqm : p.val + 1 = m := by omega
          simp only [cfgPhi, heqm]; omega

private theorem stepOrDead_up0 {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} {p : Fin m} {bv : Fin m → Bool} {st : Up0St}
    (hM : Matches hm hk μ (.up0 p bv st))
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    StepOrDead hm hk μ' (.up0 p bv st) := by
  obtain ⟨b, hb, hL, hbeat, rfl⟩ := step_from_matches_elim hM hstep
  have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ p →
      cfgBit (.up0 p bv st₂) j = cfgBit (.up0 p bv st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
    simp [cfgBit, hv]
  cases st with
  | enter0 =>
    have hbp : cfgBit (.up0 p bv .enter0) p = .enter0 := by simp [cfgBit]
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact StepOrDead.of_localBit (c' := .up0 p bv .flipS0) .enter0 .flipS0 .L .p0 .s0 hM rfl hb
        hbp (by simp [cfgBit]) rfl rfl (hoth _ _) rfl (fun bn => by cases bn <;> rfl)
        (by simp [cfgPhi])
    · exfalso
      have hf : cfgCore m hm (.up0 p bv .enter0) (.bit p .p1) = .bit p .r1 := by
        change bitCore m p (cfgBit (.up0 p bv .enter0) p) .p1 = _; rw [hbp]; rfl
      rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
  | flipS0 =>
    have hbp : cfgBit (.up0 p bv .flipS0) p = .flipS0 := by simp [cfgBit]
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exfalso
      have hf : cfgCore m hm (.up0 p bv .flipS0) (.bit p .s1) = .bit p .r0 := by
        change bitCore m p (cfgBit (.up0 p bv .flipS0) p) .s1 = _; rw [hbp]; rfl
      rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
    · exact StepOrDead.of_localBit (c' := .up0 p bv .flipR1) .flipS0 .flipR1 .s0 .p1 .r1 hM rfl hb
        hbp (by simp [cfgBit]) rfl rfl (hoth _ _) rfl (fun bn => by cases bn <;> rfl)
        (by simp [cfgPhi])
  | flipR1 =>
    have hbp : cfgBit (.up0 p bv .flipR1) p = .flipR1 := by simp [cfgBit]
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact StepOrDead.of_localBit (c' := .up0 p bv .flipP1) .flipR1 .flipP1 .r1 .s0 .p1 hM rfl hb
        hbp (by simp [cfgBit]) rfl rfl (hoth _ _) rfl (fun bn => by cases bn <;> rfl)
        (by simp [cfgPhi])
    · cases hpv : p.val with
      | zero =>
        have hpz : p = ⟨0, hm⟩ := Fin.ext hpv; subst hpz
        have hpv0 : prevV m ⟨0, hm⟩ = .drv .dv := by unfold prevV; rw [dif_pos rfl]
        refine StepOrDead.of_coreMove (c' := .drv .R1A bv false) hM hb (fun x => ?_) ?_
        · dsimp only [cfgTok]; unfold coreMove
          have hfb : cfgCore m hm (.up0 ⟨0, hm⟩ bv .flipR1) (prevV m ⟨0, hm⟩) = .drv .dw := by
            rw [hpv0]; rfl
          rw [hfb, hpv0]
          rcases x with d | ⟨j, bn⟩ | t
          · cases d <;> rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz
              change bitCore m ⟨0, hm⟩ .waitR1A bn =
                if Core.bit ⟨0, hm⟩ bn = Core.bit ⟨0, hm⟩ .r1 then Core.drv .dv
                else if Core.bit ⟨0, hm⟩ bn = Core.drv .dv then Core.bit ⟨0, hm⟩ .r1
                else if Core.bit ⟨0, hm⟩ bn = Core.drv .dw then Core.bit ⟨0, hm⟩ bn
                else bitCore m ⟨0, hm⟩ (cfgBit (.up0 ⟨0, hm⟩ bv .flipR1) ⟨0, hm⟩) bn
              rw [hbp]; cases bn <;> dsimp only [bitCore, bitM0] <;> simp [hpv0]
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have h1 : cfgBit (.drv .R1A bv false) j = quietSt (bv j) := by simp [cfgBit, hv]
              have h2 : cfgBit (.up0 ⟨0, hm⟩ bv .flipR1) j = quietSt (bv j) := by
                dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
              change bitCore m j (cfgBit (.drv .R1A bv false) j) bn =
                if Core.bit j bn = Core.bit ⟨0, hm⟩ .r1 then Core.drv .dv
                else if Core.bit j bn = Core.drv .dv then Core.bit ⟨0, hm⟩ .r1
                else if Core.bit j bn = Core.drv .dw then Core.bit j bn
                else bitCore m j (cfgBit (.up0 ⟨0, hm⟩ bv .flipR1) j) bn
              rw [h1, h2]; simp [hjz]
          · rfl
        · simp [cfgPhi]
      | succ q0 =>
        obtain ⟨q, hq1, rfl⟩ : ∃ (q : Fin m) (hq1 : q.val + 1 < m), p = ⟨q.val + 1, hq1⟩ :=
          ⟨⟨q0, by omega⟩, by dsimp; omega, Fin.ext hpv⟩
        clear hpv
        have hne : (⟨q.val + 1, hq1⟩ : Fin m) ≠ q := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hpvq : prevV m ⟨q.val + 1, hq1⟩ = .bit q .v := by
          unfold prevV; rw [dif_neg (by dsimp; omega)]; rfl
        have hbq : cfgBit (.up0 ⟨q.val + 1, hq1⟩ bv .flipR1) q = .call := by simp [cfgBit]
        have hnr : nextR m q false = .bit ⟨q.val + 1, hq1⟩ .r1 := by
          unfold nextR; rw [dif_pos hq1]; rfl
        refine StepOrDead.of_coreMove (c' := .unw q hq1 .R1A bv .w) hM hb (fun x => ?_) ?_
        · dsimp only [cfgTok]; unfold coreMove
          have hfb : cfgCore m hm (.up0 ⟨q.val + 1, hq1⟩ bv .flipR1)
              (prevV m ⟨q.val + 1, hq1⟩) = .bit q .w := by
            rw [hpvq]; change bitCore m q (cfgBit _ q) .v = _; rw [hbq]; rfl
          rw [hfb, hpvq]
          rcases x with d | ⟨j, bn⟩ | t
          · rfl
          · by_cases hjq : j = q
            · subst hjq
              have h1 : cfgBit (.unw j hq1 .R1A bv .w) j = .unwW false := by simp [cfgBit, unwBitSt]
              change bitCore m j (cfgBit (.unw j hq1 .R1A bv .w) j) bn =
                if Core.bit j bn = Core.bit ⟨j.val + 1, hq1⟩ .r1 then Core.bit j .v
                else if Core.bit j bn = Core.bit j .v then Core.bit ⟨j.val + 1, hq1⟩ .r1
                else if Core.bit j bn = Core.bit j .w then Core.bit j bn
                else bitCore m j (cfgBit (.up0 ⟨j.val + 1, hq1⟩ bv .flipR1) j) bn
              rw [h1, hbq]; cases bn <;> dsimp only [bitCore, bitCall] <;> simp [hne.symm, hnr]
            · by_cases hjp : j = ⟨q.val + 1, hq1⟩
              · subst hjp
                have h1 : cfgBit (.unw q hq1 .R1A bv .w) ⟨q.val + 1, hq1⟩ = .waitR1A := by
                  dsimp only [cfgBit]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
                change bitCore m ⟨q.val + 1, hq1⟩ (cfgBit (.unw q hq1 .R1A bv .w) ⟨q.val + 1, hq1⟩) bn =
                  if Core.bit ⟨q.val + 1, hq1⟩ bn = Core.bit ⟨q.val + 1, hq1⟩ .r1 then Core.bit q .v
                  else if Core.bit ⟨q.val + 1, hq1⟩ bn = Core.bit q .v then Core.bit ⟨q.val + 1, hq1⟩ .r1
                  else if Core.bit ⟨q.val + 1, hq1⟩ bn = Core.bit q .w then Core.bit ⟨q.val + 1, hq1⟩ bn
                  else bitCore m ⟨q.val + 1, hq1⟩ (cfgBit (.up0 ⟨q.val + 1, hq1⟩ bv .flipR1) ⟨q.val + 1, hq1⟩) bn
                rw [h1, hbp]; cases bn <;> dsimp only [bitCore, bitM0] <;> simp [hne, hpvq]
              · have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
                have hsame : cfgBit (.unw q hq1 .R1A bv .w) j =
                    cfgBit (.up0 ⟨q.val + 1, hq1⟩ bv .flipR1) j := by
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q.val
                  · rw [if_pos hlt, if_pos (by omega)]
                  · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg (by omega), if_neg hvp]
                change bitCore m j (cfgBit (.unw q hq1 .R1A bv .w) j) bn =
                  if Core.bit j bn = Core.bit ⟨q.val + 1, hq1⟩ .r1 then Core.bit q .v
                  else if Core.bit j bn = Core.bit q .v then Core.bit ⟨q.val + 1, hq1⟩ .r1
                  else if Core.bit j bn = Core.bit q .w then Core.bit j bn
                  else bitCore m j (cfgBit (.up0 ⟨q.val + 1, hq1⟩ bv .flipR1) j) bn
                rw [hsame]; simp [hjp, hjq]
          · rfl
        · have : 1 ≤ 2 ^ (q.val + 1) := Nat.one_le_two_pow
          have hq2 : q.val + 1 + 1 = q.val + 2 := by omega
          simp only [cfgPhi, hq2]; dsimp; omega
  | flipP1 =>
    have hbp : cfgBit (.up0 p bv .flipP1) p = .flipP1 := by simp [cfgBit]
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exfalso
      have hf : cfgCore m hm (.up0 p bv .flipP1) (.bit p .r1) = .bit p .s0 := by
        change bitCore m p (cfgBit (.up0 p bv .flipP1) p) .r1 = _; rw [hbp]; rfl
      rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
    · exact StepOrDead.of_localBit (c' := .up0 p bv .flipR0) .flipP1 .flipR0 .p1 .s1 .r0 hM rfl hb
        hbp (by simp [cfgBit]) rfl rfl (hoth _ _) rfl (fun bn => by cases bn <;> rfl)
        (by have : 1 ≤ 2 ^ p.val := Nat.one_le_two_pow; simp only [cfgPhi]; omega)
  | flipR0 =>
    have hbp : cfgBit (.up0 p bv .flipR0) p = .flipR0 := by simp [cfgBit]
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exfalso
      have hf : cfgCore m hm (.up0 p bv .flipR0) (.bit p .c1) = .bit p .c2 := by
        change bitCore m p (cfgBit (.up0 p bv .flipR0) p) .c1 = _; rw [hbp]; rfl
      rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
    · cases hpv : p.val with
      | zero =>
        have hpz : p = ⟨0, hm⟩ := Fin.ext hpv; subst hpz
        have hpv0 : prevV m ⟨0, hm⟩ = .drv .dv := by unfold prevV; rw [dif_pos rfl]
        refine StepOrDead.of_coreMove (c' := .drv .R0 bv false) hM hb (fun x => ?_) ?_
        · dsimp only [cfgTok]; unfold coreMove
          have hfb : cfgCore m hm (.up0 ⟨0, hm⟩ bv .flipR0) (prevV m ⟨0, hm⟩) = .drv .dw := by
            rw [hpv0]; rfl
          rw [hfb, hpv0]
          rcases x with d | ⟨j, bn⟩ | t
          · cases d <;> rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz
              change bitCore m ⟨0, hm⟩ .waitR0 bn =
                if Core.bit ⟨0, hm⟩ bn = Core.bit ⟨0, hm⟩ .r0 then Core.drv .dv
                else if Core.bit ⟨0, hm⟩ bn = Core.drv .dv then Core.bit ⟨0, hm⟩ .r0
                else if Core.bit ⟨0, hm⟩ bn = Core.drv .dw then Core.bit ⟨0, hm⟩ bn
                else bitCore m ⟨0, hm⟩ (cfgBit (.up0 ⟨0, hm⟩ bv .flipR0) ⟨0, hm⟩) bn
              rw [hbp]; cases bn <;> dsimp only [bitCore, bitM0, bitM1] <;> simp [hpv0]
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have h1 : cfgBit (.drv .R0 bv false) j = quietSt (bv j) := by simp [cfgBit, hv]
              have h2 : cfgBit (.up0 ⟨0, hm⟩ bv .flipR0) j = quietSt (bv j) := by
                dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
              change bitCore m j (cfgBit (.drv .R0 bv false) j) bn =
                if Core.bit j bn = Core.bit ⟨0, hm⟩ .r0 then Core.drv .dv
                else if Core.bit j bn = Core.drv .dv then Core.bit ⟨0, hm⟩ .r0
                else if Core.bit j bn = Core.drv .dw then Core.bit j bn
                else bitCore m j (cfgBit (.up0 ⟨0, hm⟩ bv .flipR0) j) bn
              rw [h1, h2]; simp [hjz]
          · rfl
        · simp [cfgPhi]
      | succ q0 =>
        obtain ⟨q, hq1, rfl⟩ : ∃ (q : Fin m) (hq1 : q.val + 1 < m), p = ⟨q.val + 1, hq1⟩ :=
          ⟨⟨q0, by omega⟩, by dsimp; omega, Fin.ext hpv⟩
        clear hpv
        have hne : (⟨q.val + 1, hq1⟩ : Fin m) ≠ q := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hpvq : prevV m ⟨q.val + 1, hq1⟩ = .bit q .v := by
          unfold prevV; rw [dif_neg (by dsimp; omega)]; rfl
        have hbq : cfgBit (.up0 ⟨q.val + 1, hq1⟩ bv .flipR0) q = .call := by simp [cfgBit]
        have hnr : nextR m q true = .bit ⟨q.val + 1, hq1⟩ .r0 := by
          unfold nextR; rw [dif_pos hq1]; rfl
        refine StepOrDead.of_coreMove (c' := .unw q hq1 .R0 bv .w) hM hb (fun x => ?_) ?_
        · dsimp only [cfgTok]; unfold coreMove
          have hfb : cfgCore m hm (.up0 ⟨q.val + 1, hq1⟩ bv .flipR0)
              (prevV m ⟨q.val + 1, hq1⟩) = .bit q .w := by
            rw [hpvq]; change bitCore m q (cfgBit _ q) .v = _; rw [hbq]; rfl
          rw [hfb, hpvq]
          rcases x with d | ⟨j, bn⟩ | t
          · rfl
          · by_cases hjq : j = q
            · subst hjq
              have h1 : cfgBit (.unw j hq1 .R0 bv .w) j = .unwW true := by simp [cfgBit, unwBitSt]
              change bitCore m j (cfgBit (.unw j hq1 .R0 bv .w) j) bn =
                if Core.bit j bn = Core.bit ⟨j.val + 1, hq1⟩ .r0 then Core.bit j .v
                else if Core.bit j bn = Core.bit j .v then Core.bit ⟨j.val + 1, hq1⟩ .r0
                else if Core.bit j bn = Core.bit j .w then Core.bit j bn
                else bitCore m j (cfgBit (.up0 ⟨j.val + 1, hq1⟩ bv .flipR0) j) bn
              rw [h1, hbq]; cases bn <;> dsimp only [bitCore, bitCall] <;> simp [hne.symm, hnr]
            · by_cases hjp : j = ⟨q.val + 1, hq1⟩
              · subst hjp
                have h1 : cfgBit (.unw q hq1 .R0 bv .w) ⟨q.val + 1, hq1⟩ = .waitR0 := by
                  dsimp only [cfgBit]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
                change bitCore m ⟨q.val + 1, hq1⟩ (cfgBit (.unw q hq1 .R0 bv .w) ⟨q.val + 1, hq1⟩) bn =
                  if Core.bit ⟨q.val + 1, hq1⟩ bn = Core.bit ⟨q.val + 1, hq1⟩ .r0 then Core.bit q .v
                  else if Core.bit ⟨q.val + 1, hq1⟩ bn = Core.bit q .v then Core.bit ⟨q.val + 1, hq1⟩ .r0
                  else if Core.bit ⟨q.val + 1, hq1⟩ bn = Core.bit q .w then Core.bit ⟨q.val + 1, hq1⟩ bn
                  else bitCore m ⟨q.val + 1, hq1⟩ (cfgBit (.up0 ⟨q.val + 1, hq1⟩ bv .flipR0) ⟨q.val + 1, hq1⟩) bn
                rw [h1, hbp]; cases bn <;> dsimp only [bitCore, bitM0, bitM1] <;> simp [hne, hpvq]
              · have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvp : j.val ≠ q.val + 1 := fun h => hjp (Fin.ext h)
                have hsame : cfgBit (.unw q hq1 .R0 bv .w) j =
                    cfgBit (.up0 ⟨q.val + 1, hq1⟩ bv .flipR0) j := by
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q.val
                  · rw [if_pos hlt, if_pos (by omega)]
                  · rw [if_neg hlt, if_neg hvq, if_neg hvp, if_neg (by omega), if_neg hvp]
                change bitCore m j (cfgBit (.unw q hq1 .R0 bv .w) j) bn =
                  if Core.bit j bn = Core.bit ⟨q.val + 1, hq1⟩ .r0 then Core.bit q .v
                  else if Core.bit j bn = Core.bit q .v then Core.bit ⟨q.val + 1, hq1⟩ .r0
                  else if Core.bit j bn = Core.bit q .w then Core.bit j bn
                  else bitCore m j (cfgBit (.up0 ⟨q.val + 1, hq1⟩ bv .flipR0) j) bn
                rw [hsame]; simp [hjp, hjq]
          · rfl
        · have hq2 : q.val + 1 + 1 = q.val + 2 := by omega
          simp only [cfgPhi, hq2]; dsimp; omega

private def finOfWait : WaitKind → FinSt
  | .R0  => .p0R0
  | .R1A => .p0A
  | .R1U => .p1

private theorem stepOrDead_drv {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} {c : Cfg m}
    (hc : (∃ wk bv d, c = .drv wk bv d) ∨ (∃ bv st, c = .drvFin bv st) ∨ (∃ bv d, c = .drvDone bv d))
    (hM : Matches hm hk μ c)
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    StepOrDead hm hk μ' c := by
  obtain ⟨b, hb, hL, hbeat, rfl⟩ := step_from_matches_elim hM hstep
  have hup0 : ∀ (bv : Fin m → Bool) (v : Bool),
      upperVal m (Function.update bv ⟨0, hm⟩ v) 1 = upperVal m bv 1 := fun bv v =>
    upperVal_update_of_lt m bv ⟨0, hm⟩ v (by simp)
  rcases hc with ⟨wk, bv, isDu, rfl⟩ | ⟨bv, st, rfl⟩ | ⟨bv, isDc, rfl⟩
  · cases isDu
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL; subst hL
      refine StepOrDead.of_coreMove (c' := .drv wk bv true) hM hb (fun x => ?_) (by simp [cfgPhi])
      rcases x with d | ⟨j, bn⟩ | t
      · cases d <;> rfl
      · rfl
      · rfl
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL; subst hL
      refine StepOrDead.of_coreMove (c' := .drvFin bv (finOfWait wk)) hM hb (fun x => ?_) ?_
      · have hfb : cfgCore m hm (.drv wk bv true) (.bit ⟨0, hm⟩ .L) =
            bitCore m ⟨0, hm⟩ (waitBitSt wk) .L := by
          change bitCore m ⟨0, hm⟩ (cfgBit (.drv wk bv true) ⟨0, hm⟩) .L = _; simp [cfgBit]
        dsimp only [cfgTok]; unfold coreMove; rw [hfb]
        rcases x with d | ⟨j, bn⟩ | t
        · cases wk <;> cases d <;> rfl
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz
            have h1 : cfgBit (.drvFin bv (finOfWait wk)) ⟨0, hm⟩ = finBitSt (finOfWait wk) := by
              simp [cfgBit]
            have h2 : cfgBit (.drv wk bv true) ⟨0, hm⟩ = waitBitSt wk := by simp [cfgBit]
            change bitCore m ⟨0, hm⟩ (cfgBit (.drvFin bv (finOfWait wk)) ⟨0, hm⟩) bn =
              if Core.bit ⟨0, hm⟩ bn = Core.drv .du then Core.bit ⟨0, hm⟩ .L
              else if Core.bit ⟨0, hm⟩ bn = Core.bit ⟨0, hm⟩ .L then Core.drv .du
              else if Core.bit ⟨0, hm⟩ bn = bitCore m ⟨0, hm⟩ (waitBitSt wk) .L then Core.bit ⟨0, hm⟩ bn
              else bitCore m ⟨0, hm⟩ (cfgBit (.drv wk bv true) ⟨0, hm⟩) bn
            rw [h1, h2]
            have hpu : prevU m ⟨0, hm⟩ = .drv .du := by unfold prevU; rw [dif_pos rfl]
            cases wk <;> cases bn <;>
              dsimp only [waitBitSt, finOfWait, finBitSt, bitCore, bitM0, bitM1] <;>
              simp only [Core.bit.injEq, true_and, ↓reduceIte, hpu, reduceCtorEq]
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have h1 : cfgBit (.drvFin bv (finOfWait wk)) j = quietSt (bv j) := by simp [cfgBit, hv]
            have h2 : cfgBit (.drv wk bv true) j = quietSt (bv j) := by simp [cfgBit, hv]
            change bitCore m j (cfgBit (.drvFin bv (finOfWait wk)) j) bn =
              if Core.bit j bn = Core.drv .du then Core.bit ⟨0, hm⟩ .L
              else if Core.bit j bn = Core.bit ⟨0, hm⟩ .L then Core.drv .du
              else if Core.bit j bn = bitCore m ⟨0, hm⟩ (waitBitSt wk) .L then Core.bit j bn
              else bitCore m j (cfgBit (.drv wk bv true) j) bn
            have hL0 : bitCore m ⟨0, hm⟩ (waitBitSt wk) .L =
                .bit ⟨0, hm⟩ (if wk = .R1U then .p1 else .p0) := by cases wk <;> rfl
            rw [h1, h2, hL0]; simp [hjz]
        · cases wk <;> rfl
      · cases wk <;> simp [cfgPhi, finOfWait]
  · have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ ⟨0, hm⟩ →
        cfgBit (.drvFin bv st₂) j = cfgBit (.drvFin bv st₁) j := fun st₁ st₂ j hj => by
      have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [cfgBit, hv]
    cases st with
    | p0R0 =>
      have hb0 : cfgBit (.drvFin bv .p0R0) ⟨0, hm⟩ = .finP0R0 := by simp [cfgBit, finBitSt]
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine StepOrDead.of_coreMove (c' := .drvDone (Function.update bv ⟨0, hm⟩ true) false)
          hM hb (fun x => ?_) ?_
        · have hpv0 : prevV m ⟨0, hm⟩ = .drv .dv := by unfold prevV; rw [dif_pos rfl]
          have hfb : cfgCore m hm (.drvFin bv .p0R0) (.bit ⟨0, hm⟩ .r0) = .drv .dv := by
            change bitCore m ⟨0, hm⟩ (cfgBit (.drvFin bv .p0R0) ⟨0, hm⟩) .r0 = _; rw [hb0]; exact hpv0
          dsimp only [cfgTok]; unfold coreMove; rw [hfb]
          rcases x with d | ⟨j, bn⟩ | t
          · cases d <;> rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz
              have h1 : cfgBit (.drvDone (Function.update bv ⟨0, hm⟩ true) false) ⟨0, hm⟩ = .m1 := by
                simp [cfgBit, quietSt]
              change bitCore m ⟨0, hm⟩ (cfgBit (.drvDone (Function.update bv ⟨0, hm⟩ true) false) ⟨0, hm⟩) bn =
                if Core.bit ⟨0, hm⟩ bn = Core.bit ⟨0, hm⟩ .p0 then Core.bit ⟨0, hm⟩ .r0
                else if Core.bit ⟨0, hm⟩ bn = Core.bit ⟨0, hm⟩ .r0 then Core.bit ⟨0, hm⟩ .p0
                else if Core.bit ⟨0, hm⟩ bn = Core.drv .dv then Core.bit ⟨0, hm⟩ bn
                else bitCore m ⟨0, hm⟩ (cfgBit (.drvFin bv .p0R0) ⟨0, hm⟩) bn
              rw [h1, hb0]
              cases bn <;> dsimp only [bitCore, bitM1] <;>
                simp only [Core.bit.injEq, true_and, ↓reduceIte, reduceCtorEq]
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have h1 : cfgBit (.drvDone (Function.update bv ⟨0, hm⟩ true) false) j = quietSt (bv j) := by
                simp [cfgBit, Function.update_of_ne hjz]
              have h2 : cfgBit (.drvFin bv .p0R0) j = quietSt (bv j) := by simp [cfgBit, hv]
              change bitCore m j (cfgBit (.drvDone (Function.update bv ⟨0, hm⟩ true) false) j) bn =
                if Core.bit j bn = Core.bit ⟨0, hm⟩ .p0 then Core.bit ⟨0, hm⟩ .r0
                else if Core.bit j bn = Core.bit ⟨0, hm⟩ .r0 then Core.bit ⟨0, hm⟩ .p0
                else if Core.bit j bn = Core.drv .dv then Core.bit j bn
                else bitCore m j (cfgBit (.drvFin bv .p0R0) j) bn
              rw [h1, h2]; simp [hjz]
          · rfl
        · have hsp := upperVal_split m (Function.update bv ⟨0, hm⟩ true) ⟨0, hm⟩
          simp only [Function.update_self, ↓reduceIte, pow_zero, hup0] at hsp
          simp only [cfgPhi, hsp]; omega
      · exfalso
        have hf : cfgCore m hm (.drvFin bv .p0R0) (.bit ⟨0, hm⟩ .s0) = .bit ⟨0, hm⟩ .r1 := by
          change bitCore m ⟨0, hm⟩ (cfgBit (.drvFin bv .p0R0) ⟨0, hm⟩) .s0 = _; rw [hb0]; rfl
        rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
    | p0A =>
      have hb0 : cfgBit (.drvFin bv .p0A) ⟨0, hm⟩ = .finP0A := by simp [cfgBit, finBitSt]
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exfalso
        have hf : cfgCore m hm (.drvFin bv .p0A) (.bit ⟨0, hm⟩ .r0) = .bit ⟨0, hm⟩ .s1 := by
          change bitCore m ⟨0, hm⟩ (cfgBit (.drvFin bv .p0A) ⟨0, hm⟩) .r0 = _; rw [hb0]; rfl
        rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
        exact prevV_ne_bit m ⟨0, hm⟩ .s1 hbeat.1.symm
      · exact StepOrDead.of_localBit (c' := .drvFin bv .p1) .finP0A .finP1 .p0 .s0 .p1 hM rfl hb
          hb0 (by simp [cfgBit, finBitSt]) rfl rfl (hoth _ _) rfl (fun bn => by cases bn <;> rfl)
          (by simp [cfgPhi])
    | p1 =>
      have hb0 : cfgBit (.drvFin bv .p1) ⟨0, hm⟩ = .finP1 := by simp [cfgBit, finBitSt]
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine StepOrDead.of_coreMove (c' := .drvDone (Function.update bv ⟨0, hm⟩ false) false)
          hM hb (fun x => ?_) ?_
        · have hpv0 : prevV m ⟨0, hm⟩ = .drv .dv := by unfold prevV; rw [dif_pos rfl]
          have hfb : cfgCore m hm (.drvFin bv .p1) (.bit ⟨0, hm⟩ .r1) = .drv .dv := by
            change bitCore m ⟨0, hm⟩ (cfgBit (.drvFin bv .p1) ⟨0, hm⟩) .r1 = _; rw [hb0]; exact hpv0
          dsimp only [cfgTok]; unfold coreMove; rw [hfb]
          rcases x with d | ⟨j, bn⟩ | t
          · cases d <;> rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz
              have h1 : cfgBit (.drvDone (Function.update bv ⟨0, hm⟩ false) false) ⟨0, hm⟩ = .m0 := by
                simp [cfgBit, quietSt]
              change bitCore m ⟨0, hm⟩ (cfgBit (.drvDone (Function.update bv ⟨0, hm⟩ false) false) ⟨0, hm⟩) bn =
                if Core.bit ⟨0, hm⟩ bn = Core.bit ⟨0, hm⟩ .p1 then Core.bit ⟨0, hm⟩ .r1
                else if Core.bit ⟨0, hm⟩ bn = Core.bit ⟨0, hm⟩ .r1 then Core.bit ⟨0, hm⟩ .p1
                else if Core.bit ⟨0, hm⟩ bn = Core.drv .dv then Core.bit ⟨0, hm⟩ bn
                else bitCore m ⟨0, hm⟩ (cfgBit (.drvFin bv .p1) ⟨0, hm⟩) bn
              rw [h1, hb0]
              cases bn <;> dsimp only [bitCore, bitM0] <;>
                simp only [Core.bit.injEq, true_and, ↓reduceIte, reduceCtorEq]
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have h1 : cfgBit (.drvDone (Function.update bv ⟨0, hm⟩ false) false) j = quietSt (bv j) := by
                simp [cfgBit, Function.update_of_ne hjz]
              have h2 : cfgBit (.drvFin bv .p1) j = quietSt (bv j) := by simp [cfgBit, hv]
              change bitCore m j (cfgBit (.drvDone (Function.update bv ⟨0, hm⟩ false) false) j) bn =
                if Core.bit j bn = Core.bit ⟨0, hm⟩ .p1 then Core.bit ⟨0, hm⟩ .r1
                else if Core.bit j bn = Core.bit ⟨0, hm⟩ .r1 then Core.bit ⟨0, hm⟩ .p1
                else if Core.bit j bn = Core.drv .dv then Core.bit j bn
                else bitCore m j (cfgBit (.drvFin bv .p1) j) bn
              rw [h1, h2]; simp [hjz]
          · rfl
        · have hsp := upperVal_split m (Function.update bv ⟨0, hm⟩ false) ⟨0, hm⟩
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, hup0] at hsp
          simp only [cfgPhi, hsp]; omega
      · right
        have hfs1 : cfgCore m hm (.drvFin bv .p1) (.bit ⟨0, hm⟩ .s1) = .bit ⟨0, hm⟩ .r0 := by
          change bitCore m ⟨0, hm⟩ (cfgBit (.drvFin bv .p1) ⟨0, hm⟩) .s1 = _; rw [hb0]; rfl
        refine not_kReachable_of_dead_move hM hb (old := .bit ⟨0, hm⟩ .r0) hfs1 ?_ (by simp)
        intro x hx
        simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · have hfc : cfgCore m hm (.drvFin bv .p1) (.bit ⟨0, hm⟩ .c1) = .bit ⟨0, hm⟩ .c2 := by
            change bitCore m ⟨0, hm⟩ (cfgBit (.drvFin bv .p1) ⟨0, hm⟩) .c1 = _; rw [hb0]; rfl
          simp [coreMove, cfgTok, hfs1, hfc, beatsHL, coreHL]
        · have hpv0 : prevV m ⟨0, hm⟩ = .drv .dv := by unfold prevV; rw [dif_pos rfl]
          have hfd : cfgCore m hm (.drvFin bv .p1) (.drv .dv) = .bit ⟨0, hm⟩ .r1 := rfl
          rw [hpv0]; simp [coreMove, cfgTok, hfs1, hfd, beatsHL, coreHL]
  · cases isDc
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL; subst hL
      refine StepOrDead.of_coreMove (c' := .drvDone bv true) hM hb (fun x => ?_) (by simp [cfgPhi])
      rcases x with d | ⟨j, bn⟩ | t
      · cases d <;> rfl
      · rfl
      · rfl
    · simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL; subst hL
      refine StepOrDead.of_coreMove (c' := enterCfg ⟨0, hm⟩ bv) hM hb (fun x => ?_) ?_
      · dsimp only [cfgTok]; unfold coreMove
        have hfb : cfgCore m hm (.drvDone bv true) (.drv .du) = .bit ⟨0, hm⟩ .L := rfl
        rw [hfb]
        rcases x with d | ⟨j, bn⟩ | t
        · cases hbv : bv ⟨0, hm⟩ <;> (dsimp only [enterCfg]; simp only [hbv, Bool.false_eq_true, ↓reduceIte]; cases d <;> rfl)
        · by_cases hjz : j = ⟨0, hm⟩
          · subst hjz
            have h2 : cfgBit (.drvDone bv true) ⟨0, hm⟩ = quietSt (bv ⟨0, hm⟩) := by simp [cfgBit]
            change bitCore m ⟨0, hm⟩ (cfgBit (enterCfg ⟨0, hm⟩ bv) ⟨0, hm⟩) bn =
              if Core.bit ⟨0, hm⟩ bn = Core.drv .dc then Core.drv .du
              else if Core.bit ⟨0, hm⟩ bn = Core.drv .du then Core.drv .dc
              else if Core.bit ⟨0, hm⟩ bn = Core.bit ⟨0, hm⟩ .L then Core.bit ⟨0, hm⟩ bn
              else bitCore m ⟨0, hm⟩ (cfgBit (.drvDone bv true) ⟨0, hm⟩) bn
            rw [h2]
            cases hbv : bv ⟨0, hm⟩
            · have h1 : cfgBit (enterCfg ⟨0, hm⟩ bv) ⟨0, hm⟩ = .enter0 := by simp [enterCfg, hbv, cfgBit]
              rw [h1]; cases bn <;> dsimp only [bitCore, bitM0, quietSt] <;> simp
            · have h1 : cfgBit (enterCfg ⟨0, hm⟩ bv) ⟨0, hm⟩ = .enter1 := by simp [enterCfg, hbv, cfgBit]
              rw [h1]; cases bn <;> dsimp only [bitCore, bitM1, quietSt] <;> simp
          · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
            have hsame : cfgBit (enterCfg ⟨0, hm⟩ bv) j = cfgBit (.drvDone bv true) j := by
              cases hbv : bv ⟨0, hm⟩ <;> dsimp only [enterCfg] <;>
                simp only [hbv, Bool.false_eq_true, ↓reduceIte, cfgBit, hv, Nat.not_lt_zero, ↓reduceIte]
            change bitCore m j (cfgBit (enterCfg ⟨0, hm⟩ bv) j) bn =
              if Core.bit j bn = Core.drv .dc then Core.drv .du
              else if Core.bit j bn = Core.drv .du then Core.drv .dc
              else if Core.bit j bn = Core.bit ⟨0, hm⟩ .L then Core.bit j bn
              else bitCore m j (cfgBit (.drvDone bv true) j) bn
            rw [hsame]; simp [hjz]
        · cases hbv : bv ⟨0, hm⟩ <;> simp [enterCfg, hbv, cfgCore, cfgTop]
      · have hsp := upperVal_split m bv ⟨0, hm⟩
        cases hbv : bv ⟨0, hm⟩ <;>
          (simp only [hbv, Bool.false_eq_true, ↓reduceIte, pow_zero] at hsp;
           simp only [enterCfg, hbv, Bool.false_eq_true, ↓reduceIte, cfgPhi, hsp]; omega)

private theorem stepOrDead_unw {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} {q : Fin m} {hq : q.val + 1 < m}
    {wk : WaitKind} {bv : Fin m → Bool} {st : UnwSt}
    (hM : Matches hm hk μ (.unw q hq wk bv st))
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    StepOrDead hm hk μ' (.unw q hq wk bv st) := by
  obtain ⟨b, hb, hL, hbeat, rfl⟩ := step_from_matches_elim hM hstep
  have hoth : ∀ st₁ st₂ (j : Fin m), j ≠ q →
      cfgBit (.unw q hq wk bv st₂) j = cfgBit (.unw q hq wk bv st₁) j := fun st₁ st₂ j hj => by
    have hv : j.val ≠ q.val := fun h => hj (Fin.ext h)
    dsimp only [cfgBit]; by_cases hlt : j.val < q.val <;> simp [hlt, hv]
  let r0 : Bool := (wk == .R0)
  have hbq : cfgBit (.unw q hq wk bv st) q = unwBitSt r0 st := by simp [cfgBit, r0]
  cases st with
  | w =>
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL; subst hL
    exact StepOrDead.of_localBit (c' := .unw q hq wk bv .s0) (.unwW r0) (.unwS0 r0) .w .r1 .s0
      hM rfl hb hbq (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl
      (fun bn => by cases bn <;> rfl) (by simp [cfgPhi])
  | s0 =>
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact StepOrDead.of_localBit (c' := .unw q hq wk bv .c1a) (.unwS0 r0) (.unwC1a r0) .s0 .s1 .c1
        hM rfl hb hbq (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl
        (fun bn => by cases bn <;> rfl) (by simp [cfgPhi])
    · exfalso
      have hf : cfgCore m hm (.unw q hq wk bv .s0) (.bit q .p1) = .bit q .L := by
        change bitCore m q (cfgBit (.unw q hq wk bv .s0) q) .p1 = _; rw [hbq]; rfl
      rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
  | c1a =>
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · right
      have hfu : cfgCore m hm (.unw q hq wk bv .c1a) (.bit q .c2) = .bit q .u := by
        change bitCore m q (cfgBit (.unw q hq wk bv .c1a) q) .c2 = _; rw [hbq]; rfl
      have hfp0 : cfgCore m hm (.unw q hq wk bv .c1a) (.bit q .p0) = .bit q .r0 := by
        change bitCore m q (cfgBit (.unw q hq wk bv .c1a) q) .p0 = _; rw [hbq]; rfl
      have hfs0 : cfgCore m hm (.unw q hq wk bv .c1a) (.bit q .s0) = .bit q .s1 := by
        change bitCore m q (cfgBit (.unw q hq wk bv .c1a) q) .s0 = _; rw [hbq]; rfl
      refine not_kReachable_of_dead1 ⟨padsMated_step hM.2.1 hstep, q, ?_, ?_, ?_⟩
      · dsimp only [cfgTok]; rw [blockingMove_apply]; unfold blockingMoveFun
        rw [hM.2.2 (.bit q .c1), hM.2.2 (.bit q .c2), hM.2.2 (.bit q .p0),
            show cfgCore m hm (.unw q hq wk bv .c1a) (.bit q .c1) = .bit q .c1 from cfgCore_tok m hm _,
            hfu, hfp0]; simp
      · dsimp only [cfgTok]; rw [blockingMove_apply]; unfold blockingMoveFun
        rw [hM.2.2 (.bit q .c1), hM.2.2 (.bit q .c2), hM.2.2 (.bit q .s0),
            show cfgCore m hm (.unw q hq wk bv .c1a) (.bit q .c1) = .bit q .c1 from cfgCore_tok m hm _,
            hfu, hfs0]; simp
      · dsimp only [cfgTok]; rw [blockingMove_apply]; unfold blockingMoveFun; simp
    · exact StepOrDead.of_localBit (c' := .unw q hq wk bv .r0) (.unwC1a r0) (.unwR0 r0) .c1 .p0 .r0
        hM rfl hb hbq (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl
        (fun bn => by cases bn <;> rfl) (by simp [cfgPhi])
  | r0 =>
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact StepOrDead.of_localBit (c' := .unw q hq wk bv .p0) (.unwR0 r0) (.unwP0 r0) .r0 .c1 .p0
        hM rfl hb hbq (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl
        (fun bn => by cases bn <;> rfl) (by simp [cfgPhi])
    · right
      have hfpv : cfgCore m hm (.unw q hq wk bv .r0) (prevV m q) ≠ .bit q .p0 ∧
          cfgCore m hm (.unw q hq wk bv .r0) (prevV m q) ≠ .bit q .s0 := by
        unfold prevV; split_ifs with hqz
        · change drvCore m hm (cfgDrv (.unw q hq wk bv .r0)) .dv ≠ _ ∧
              drvCore m hm (cfgDrv (.unw q hq wk bv .r0)) .dv ≠ _
          simp [cfgDrv, drvCore]
        · have hbq1 : cfgBit (.unw q hq wk bv .r0) ⟨q.val - 1, by omega⟩ = .call := by
            simp only [cfgBit, show q.val - 1 < q.val by omega, ↓reduceIte]
          have hval : cfgCore m hm (.unw q hq wk bv .r0) (.bit ⟨q.val - 1, by omega⟩ .v) =
              .bit ⟨q.val - 1, by omega⟩ .w := by
            change bitCore m _ (cfgBit _ _) .v = _; rw [hbq1]; rfl
          rw [hval]; constructor <;> simp
      have hfp0 : cfgCore m hm (.unw q hq wk bv .r0) (.bit q .p0) = .bit q .c1 := by
        change bitCore m q (cfgBit (.unw q hq wk bv .r0) q) .p0 = _; rw [hbq]; rfl
      have hfs0 : cfgCore m hm (.unw q hq wk bv .r0) (.bit q .s0) = .bit q .s1 := by
        change bitCore m q (cfgBit (.unw q hq wk bv .r0) q) .s0 = _; rw [hbq]; rfl
      refine not_kReachable_of_dead2 ⟨padsMated_step hM.2.1 hstep, q, ?_, ?_, ?_⟩
      · dsimp only [cfgTok]; rw [blockingMove_apply]; unfold blockingMoveFun
        rw [hM.2.2 (.bit q .r0), hM.2.2 (prevV m q), hM.2.2 (.bit q .p0),
            show cfgCore m hm (.unw q hq wk bv .r0) (.bit q .r0) = .bit q .r0 from cfgCore_tok m hm _,
            hfp0]
        simp [(prevV_ne_bit m q .p0).symm, hfpv.1.symm]
      · dsimp only [cfgTok]; rw [blockingMove_apply]; unfold blockingMoveFun
        rw [hM.2.2 (.bit q .r0), hM.2.2 (prevV m q), hM.2.2 (.bit q .s0),
            show cfgCore m hm (.unw q hq wk bv .r0) (.bit q .r0) = .bit q .r0 from cfgCore_tok m hm _,
            hfs0]
        simp [(prevV_ne_bit m q .s0).symm, hfpv.2.symm]
      · dsimp only [cfgTok]; rw [blockingMove_apply]; unfold blockingMoveFun; simp
  | p0 =>
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exfalso
      have hf : cfgCore m hm (.unw q hq wk bv .p0) (.bit q .r0) = .bit q .c1 := by
        change bitCore m q (cfgBit (.unw q hq wk bv .p0) q) .r0 = _; rw [hbq]; rfl
      rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
    · exact StepOrDead.of_localBit (c' := .unw q hq wk bv .s1) (.unwP0 r0) (.unwS1 r0) .p0 .s0 .s1
        hM rfl hb hbq (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl
        (fun bn => by cases bn <;> rfl) (by simp [cfgPhi])
  | s1 =>
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact StepOrDead.of_localBit (c' := .unw q hq wk bv .c1b) (.unwS1 r0) (.unwC1b r0) .s1 .r0 .c1
        hM rfl hb hbq (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl
        (fun bn => by cases bn <;> rfl) (by simp [cfgPhi])
    · exfalso
      have hf : cfgCore m hm (.unw q hq wk bv .s1) (.bit q .c1) = .bit q .r0 := by
        change bitCore m q (cfgBit (.unw q hq wk bv .s1) q) .c1 = _; rw [hbq]; rfl
      rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
  | c1b =>
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact StepOrDead.of_localBit (c' := .unw q hq wk bv .u) (.unwC1b r0) (.unwU r0) .c1 .c2 .u
        hM rfl hb hbq (by simp [cfgBit, unwBitSt, r0]) rfl rfl (hoth _ _) rfl
        (fun bn => by cases bn <;> rfl) (by simp [cfgPhi])
    · right
      have hfp0 : cfgCore m hm (.unw q hq wk bv .c1b) (.bit q .p0) = .bit q .s0 := by
        change bitCore m q (cfgBit (.unw q hq wk bv .c1b) q) .p0 = _; rw [hbq]; rfl
      refine not_kReachable_of_dead_move hM hb (old := .bit q .s0) hfp0 ?_ (by simp)
      intro x hx
      simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have hf1 : cfgCore m hm (.unw q hq wk bv .c1b) (.bit q .s1) = .bit q .r0 := by
          change bitCore m q (cfgBit (.unw q hq wk bv .c1b) q) .s1 = _; rw [hbq]; rfl
        simp [coreMove, cfgTok, hfp0, hf1, beatsHL, coreHL]
      · have hf2 : cfgCore m hm (.unw q hq wk bv .c1b) (.bit q .p1) = .bit q .L := by
          change bitCore m q (cfgBit (.unw q hq wk bv .c1b) q) .p1 = _; rw [hbq]; rfl
        simp [coreMove, cfgTok, hfp0, hf2, beatsHL, coreHL]
  | u =>
    simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL; subst hL
    let q1 : Fin m := ⟨q.val + 1, hq⟩
    have hne : q ≠ q1 := fun h => by have := congrArg Fin.val h; dsimp [q1] at this; omega
    have hnl : nextL m q = .bit q1 .L := by unfold nextL; rw [dif_pos hq]
    have hpu : prevU m q1 = .bit q .u := by
      unfold prevU; rw [dif_neg (by dsimp [q1]; omega)]; rfl
    have hbq1 : cfgBit (.unw q hq wk bv .u) q1 = waitBitSt wk := by
      dsimp only [cfgBit, q1]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hL1 : bitCore m q1 (waitBitSt wk) .L = .bit q1 (if wk = .R1U then .p1 else .p0) := by
      cases wk <;> rfl
    refine StepOrDead.of_coreMove (c' := .unwFin q hq bv (finOfWait wk)) hM hb (fun x => ?_)
      (by cases wk <;> simp [cfgPhi, finOfWait])
    have hfb : cfgCore m hm (.unw q hq wk bv .u) (nextL m q) =
        bitCore m q1 (waitBitSt wk) .L := by
      rw [hnl]; change bitCore m q1 (cfgBit _ q1) .L = _; rw [hbq1]
    dsimp only [cfgTok]; unfold coreMove; rw [hfb, hnl]
    rcases x with d | ⟨j, bn⟩ | t
    · rw [hL1]; simp [cfgCore, cfgDrv]
    · by_cases hjq : j = q
      · subst hjq
        have h1 : cfgBit (.unwFin j hq bv (finOfWait wk)) j = .unwHold (finOfWait wk == .p0R0) := by
          simp [cfgBit]
        change bitCore m j (cfgBit (.unwFin j hq bv (finOfWait wk)) j) bn =
          if Core.bit j bn = Core.bit j .u then Core.bit q1 .L
          else if Core.bit j bn = Core.bit q1 .L then Core.bit j .u
          else if Core.bit j bn = bitCore m q1 (waitBitSt wk) .L then Core.bit j bn
          else bitCore m j (cfgBit (.unw j hq wk bv .u) j) bn
        rw [h1, hbq, hL1]
        cases wk <;> cases bn <;>
          dsimp only [unwBitSt, finOfWait, bitCore, bitCall, bitM0] <;>
          simp only [Core.bit.injEq, hne, false_and, true_and, ↓reduceIte, hnl] <;> try rfl
      · by_cases hjq1 : j = q1
        · subst hjq1
          have h1 : cfgBit (.unwFin q hq bv (finOfWait wk)) q1 = finBitSt (finOfWait wk) := by
            dsimp only [cfgBit, q1]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          change bitCore m q1 (cfgBit (.unwFin q hq bv (finOfWait wk)) q1) bn =
            if Core.bit q1 bn = Core.bit q .u then Core.bit q1 .L
            else if Core.bit q1 bn = Core.bit q1 .L then Core.bit q .u
            else if Core.bit q1 bn = bitCore m q1 (waitBitSt wk) .L then Core.bit q1 bn
            else bitCore m q1 (cfgBit (.unw q hq wk bv .u) q1) bn
          rw [h1, hbq1]
          cases wk <;> cases bn <;>
            dsimp only [waitBitSt, finOfWait, finBitSt, bitCore, bitM0, bitM1] <;>
            simp only [Core.bit.injEq, hne.symm, false_and, true_and, ↓reduceIte, hpu] <;> try rfl
        · have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
          have hvq1 : j.val ≠ q.val + 1 := fun h => hjq1 (Fin.ext h)
          have hsame : cfgBit (.unwFin q hq bv (finOfWait wk)) j =
              cfgBit (.unw q hq wk bv .u) j := by
            dsimp only [cfgBit]; by_cases hlt : j.val < q.val <;> simp [hlt, hvq, hvq1]
          change bitCore m j (cfgBit (.unwFin q hq bv (finOfWait wk)) j) bn =
            if Core.bit j bn = Core.bit q .u then Core.bit q1 .L
            else if Core.bit j bn = Core.bit q1 .L then Core.bit q .u
            else if Core.bit j bn = bitCore m q1 (waitBitSt wk) .L then Core.bit j bn
            else bitCore m j (cfgBit (.unw q hq wk bv .u) j) bn
          rw [hsame, hL1]; simp [hjq, hjq1]
    · rw [hL1]; simp [cfgCore, cfgTop]

private theorem stepOrDead_unwFin_done {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} {c : Cfg m}
    (hc : (∃ q hq bv st, c = .unwFin q hq bv st) ∨ (∃ q hq bv d, c = .unwDone q hq bv d))
    (hM : Matches hm hk μ c)
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    StepOrDead hm hk μ' c := by
  obtain ⟨b, hb, hL, hbeat, rfl⟩ := step_from_matches_elim hM hstep
  rcases hc with ⟨q, hq, bv, st, rfl⟩ | ⟨q, hq, bv, isR1, rfl⟩
  · let q1 : Fin m := ⟨q.val + 1, hq⟩
    have hne : q1 ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q1] at this; omega
    have hpvq : prevV m q1 = .bit q .v := by
      unfold prevV; rw [dif_neg (by dsimp [q1]; omega)]; rfl
    have hup : ∀ v : Bool, upperVal m (Function.update bv q1 v) (q.val + 2) =
        upperVal m bv (q.val + 2) := fun v =>
      upperVal_update_of_lt m bv q1 v (by dsimp [q1]; omega)
    have hoth_p0A_p1 : ∀ j : Fin m, j ≠ q1 →
        cfgBit (.unwFin q hq bv .p1) j = cfgBit (.unwFin q hq bv .p0A) j := fun j hj => by
      have hv : j.val ≠ q.val + 1 := fun h => hj (Fin.ext h)
      dsimp only [cfgBit]
      by_cases hlt : j.val < q.val
      · simp [hlt]
      · by_cases heq : j.val = q.val
        · simp [heq]
        · simp [hlt, heq, hv]
    have hbq1 : cfgBit (.unwFin q hq bv st) q1 = finBitSt st := by
      dsimp only [cfgBit, q1]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    cases st with
    | p0R0 =>
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine StepOrDead.of_coreMove (c' := .unwDone q hq (Function.update bv q1 true) false)
          hM hb (fun x => ?_) ?_
        · have hfb : cfgCore m hm (.unwFin q hq bv .p0R0) (.bit q1 .r0) = .bit q .v := by
            change bitCore m q1 (cfgBit _ q1) .r0 = _; rw [hbq1]; exact hpvq
          dsimp only [cfgTok]; unfold coreMove; rw [hfb]
          rcases x with d | ⟨j, bn⟩ | t
          · rfl
          · by_cases hjq : j = q
            · subst hjq
              have h1 : cfgBit (.unwDone j hq (Function.update bv q1 true) false) j = .unwV := by
                simp [cfgBit]
              have h2 : cfgBit (.unwFin j hq bv .p0R0) j = .unwHold true := by simp [cfgBit]
              change bitCore m j (cfgBit (.unwDone j hq (Function.update bv q1 true) false) j) bn =
                if Core.bit j bn = Core.bit q1 .p0 then Core.bit q1 .r0
                else if Core.bit j bn = Core.bit q1 .r0 then Core.bit q1 .p0
                else if Core.bit j bn = Core.bit j .v then Core.bit j bn
                else bitCore m j (cfgBit (.unwFin j hq bv .p0R0) j) bn
              rw [h1, h2]
              cases bn <;> dsimp only [bitCore, bitM0] <;>
                simp only [Core.bit.injEq, hne.symm, false_and, true_and, ↓reduceIte, reduceCtorEq]
            · by_cases hjq1 : j = q1
              · subst hjq1
                have h1 : cfgBit (.unwDone q hq (Function.update bv q1 true) false) q1 = .m1 := by
                  dsimp only [cfgBit, q1]
                  rw [if_neg (by omega), if_neg (by omega)]; simp [quietSt]
                change bitCore m q1 (cfgBit (.unwDone q hq (Function.update bv q1 true) false) q1) bn =
                  if Core.bit q1 bn = Core.bit q1 .p0 then Core.bit q1 .r0
                  else if Core.bit q1 bn = Core.bit q1 .r0 then Core.bit q1 .p0
                  else if Core.bit q1 bn = Core.bit q .v then Core.bit q1 bn
                  else bitCore m q1 (cfgBit (.unwFin q hq bv .p0R0) q1) bn
                rw [h1, hbq1]
                cases bn <;> dsimp only [finBitSt, bitCore, bitM1] <;>
                  simp only [Core.bit.injEq, hne, false_and, true_and, ↓reduceIte, reduceCtorEq]
              · have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvq1 : j.val ≠ q.val + 1 := fun h => hjq1 (Fin.ext h)
                have hsame : cfgBit (.unwDone q hq (Function.update bv q1 true) false) j =
                    cfgBit (.unwFin q hq bv .p0R0) j := by
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q.val
                  · simp [hlt]
                  · simp [hlt, hvq, hvq1, Function.update_of_ne hjq1]
                change bitCore m j (cfgBit (.unwDone q hq (Function.update bv q1 true) false) j) bn =
                  if Core.bit j bn = Core.bit q1 .p0 then Core.bit q1 .r0
                  else if Core.bit j bn = Core.bit q1 .r0 then Core.bit q1 .p0
                  else if Core.bit j bn = Core.bit q .v then Core.bit j bn
                  else bitCore m j (cfgBit (.unwFin q hq bv .p0R0) j) bn
                rw [hsame]; simp [hjq, hjq1]
          · rfl
        · have hsp := upperVal_split m (Function.update bv q1 true) q1
          have hq1v : q1.val = q.val + 1 := rfl
          simp only [Function.update_self, ↓reduceIte, hq1v, hup] at hsp
          simp only [cfgPhi]; dsimp; rw [hsp]; omega
      · exfalso
        have hf : cfgCore m hm (.unwFin q hq bv .p0R0) (.bit q1 .s0) = .bit q1 .r1 := by
          change bitCore m q1 (cfgBit _ q1) .s0 = _; rw [hbq1]; rfl
        rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
    | p0A =>
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exfalso
        have hf : cfgCore m hm (.unwFin q hq bv .p0A) (.bit q1 .r0) = .bit q1 .s1 := by
          change bitCore m q1 (cfgBit _ q1) .r0 = _; rw [hbq1]; rfl
        rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
        exact prevV_ne_bit m q1 .s1 hbeat.1.symm
      · exact StepOrDead.of_localBit (c' := .unwFin q hq bv .p1) .finP0A .finP1 .p0 .s0 .p1
          hM rfl hb hbq1 (by dsimp only [cfgBit, q1]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl)
          rfl rfl hoth_p0A_p1 rfl (fun bn => by cases bn <;> rfl) (by simp [cfgPhi])
    | p1 =>
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine StepOrDead.of_coreMove (c' := .unwDone q hq (Function.update bv q1 false) false)
          hM hb (fun x => ?_) ?_
        · have hfb : cfgCore m hm (.unwFin q hq bv .p1) (.bit q1 .r1) = .bit q .v := by
            change bitCore m q1 (cfgBit _ q1) .r1 = _; rw [hbq1]; exact hpvq
          dsimp only [cfgTok]; unfold coreMove; rw [hfb]
          rcases x with d | ⟨j, bn⟩ | t
          · rfl
          · by_cases hjq : j = q
            · subst hjq
              have h1 : cfgBit (.unwDone j hq (Function.update bv q1 false) false) j = .unwV := by
                simp [cfgBit]
              have h2 : cfgBit (.unwFin j hq bv .p1) j = .unwHold false := by simp [cfgBit]
              change bitCore m j (cfgBit (.unwDone j hq (Function.update bv q1 false) false) j) bn =
                if Core.bit j bn = Core.bit q1 .p1 then Core.bit q1 .r1
                else if Core.bit j bn = Core.bit q1 .r1 then Core.bit q1 .p1
                else if Core.bit j bn = Core.bit j .v then Core.bit j bn
                else bitCore m j (cfgBit (.unwFin j hq bv .p1) j) bn
              rw [h1, h2]
              cases bn <;> dsimp only [bitCore, bitM0] <;>
                simp only [Core.bit.injEq, hne.symm, false_and, true_and, ↓reduceIte, reduceCtorEq]
            · by_cases hjq1 : j = q1
              · subst hjq1
                have h1 : cfgBit (.unwDone q hq (Function.update bv q1 false) false) q1 = .m0 := by
                  dsimp only [cfgBit, q1]
                  rw [if_neg (by omega), if_neg (by omega)]; simp [quietSt]
                change bitCore m q1 (cfgBit (.unwDone q hq (Function.update bv q1 false) false) q1) bn =
                  if Core.bit q1 bn = Core.bit q1 .p1 then Core.bit q1 .r1
                  else if Core.bit q1 bn = Core.bit q1 .r1 then Core.bit q1 .p1
                  else if Core.bit q1 bn = Core.bit q .v then Core.bit q1 bn
                  else bitCore m q1 (cfgBit (.unwFin q hq bv .p1) q1) bn
                rw [h1, hbq1]
                cases bn <;> dsimp only [finBitSt, bitCore, bitM0] <;>
                  simp only [Core.bit.injEq, hne, false_and, true_and, ↓reduceIte, reduceCtorEq]
              · have hvq : j.val ≠ q.val := fun h => hjq (Fin.ext h)
                have hvq1 : j.val ≠ q.val + 1 := fun h => hjq1 (Fin.ext h)
                have hsame : cfgBit (.unwDone q hq (Function.update bv q1 false) false) j =
                    cfgBit (.unwFin q hq bv .p1) j := by
                  dsimp only [cfgBit]
                  by_cases hlt : j.val < q.val
                  · simp [hlt]
                  · simp [hlt, hvq, hvq1, Function.update_of_ne hjq1]
                change bitCore m j (cfgBit (.unwDone q hq (Function.update bv q1 false) false) j) bn =
                  if Core.bit j bn = Core.bit q1 .p1 then Core.bit q1 .r1
                  else if Core.bit j bn = Core.bit q1 .r1 then Core.bit q1 .p1
                  else if Core.bit j bn = Core.bit q .v then Core.bit j bn
                  else bitCore m j (cfgBit (.unwFin q hq bv .p1) j) bn
                rw [hsame]; simp [hjq, hjq1]
          · rfl
        · have hsp := upperVal_split m (Function.update bv q1 false) q1
          have hq2 : q1.val + 1 = q.val + 2 := rfl
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, hq2, hup] at hsp
          simp only [cfgPhi]; dsimp at hsp ⊢; rw [hsp]; omega
      · right
        have hfs1 : cfgCore m hm (.unwFin q hq bv .p1) (.bit q1 .s1) = .bit q1 .r0 := by
          change bitCore m q1 (cfgBit _ q1) .s1 = _; rw [hbq1]; rfl
        refine not_kReachable_of_dead_move hM hb (old := .bit q1 .r0) hfs1 ?_ (by simp)
        intro x hx
        simp only [coreHL, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · have hfc : cfgCore m hm (.unwFin q hq bv .p1) (.bit q1 .c1) = .bit q1 .c2 := by
            change bitCore m q1 (cfgBit _ q1) .c1 = _; rw [hbq1]; rfl
          dsimp only [q1] at hfs1 hfc ⊢
          simp [coreMove, cfgTok, hfs1, hfc, beatsHL, coreHL]
        · have hfv : cfgCore m hm (.unwFin q hq bv .p1) (.bit q .v) = .bit q1 .r1 := by
            have hbq : cfgBit (.unwFin q hq bv .p1) q = .unwHold false := by simp [cfgBit]
            change bitCore m q (cfgBit _ q) .v = _; rw [hbq]
            change nextR m q false = _; unfold nextR; rw [dif_pos hq]; rfl
          rw [hpvq]
          dsimp only [q1] at hfs1 hfv ⊢
          simp [coreMove, cfgTok, hfs1, hfv, beatsHL, coreHL, hq]
  · cases isR1
    · simp only [cfgTok, coreHL, hq, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hL; subst hL
      have hoth : ∀ j : Fin m, j ≠ q →
          cfgBit (.unwDone q hq bv true) j = cfgBit (.unwDone q hq bv false) j := fun j hj => by
        have hv : j.val ≠ q.val := fun h => hj (Fin.ext h)
        dsimp only [cfgBit]; by_cases hlt : j.val < q.val <;> simp [hlt, hv]
      exact StepOrDead.of_localBit (c' := .unwDone q hq bv true) .unwV .unwR1 .v .w .r1
        hM rfl hb (by simp [cfgBit]) (by simp [cfgBit]) rfl rfl hoth rfl
        (fun bn => by cases bn <;> rfl) (by simp [cfgPhi])
    · have hbq : cfgBit (.unwDone q hq bv true) q = .unwR1 := by simp [cfgBit]
      simp only [cfgTok, coreHL, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exfalso
        have hf : cfgCore m hm (.unwDone q hq bv true) (.bit q .s0) = .bit q .p0 := by
          change bitCore m q (cfgBit _ q) .s0 = _; rw [hbq]; rfl
        rw [hf] at hbeat; simp [cfgTok, beatsHL, coreHL] at hbeat
      · cases hqv : q.val with
        | zero =>
          have hqz : q = ⟨0, hm⟩ := Fin.ext hqv; subst hqz
          have hpv0 : prevV m ⟨0, hm⟩ = .drv .dv := by unfold prevV; rw [dif_pos rfl]
          refine StepOrDead.of_coreMove (c' := .drv .R1U bv false) hM hb (fun x => ?_) (by simp [cfgPhi])
          have hfb : cfgCore m hm (.unwDone ⟨0, hm⟩ hq bv true) (prevV m ⟨0, hm⟩) = .drv .dw := by
            rw [hpv0]; rfl
          dsimp only [cfgTok]; unfold coreMove; rw [hfb, hpv0]
          rcases x with d | ⟨j, bn⟩ | t
          · cases d <;> rfl
          · by_cases hjz : j = ⟨0, hm⟩
            · subst hjz
              have h1 : cfgBit (.drv .R1U bv false) ⟨0, hm⟩ = .waitR1U := by simp [cfgBit, waitBitSt]
              change bitCore m ⟨0, hm⟩ (cfgBit (.drv .R1U bv false) ⟨0, hm⟩) bn =
                if Core.bit ⟨0, hm⟩ bn = Core.bit ⟨0, hm⟩ .r1 then Core.drv .dv
                else if Core.bit ⟨0, hm⟩ bn = Core.drv .dv then Core.bit ⟨0, hm⟩ .r1
                else if Core.bit ⟨0, hm⟩ bn = Core.drv .dw then Core.bit ⟨0, hm⟩ bn
                else bitCore m ⟨0, hm⟩ (cfgBit (.unwDone ⟨0, hm⟩ hq bv true) ⟨0, hm⟩) bn
              rw [h1, hbq]
              cases bn <;> dsimp only [bitCore, bitM0] <;>
                simp only [Core.bit.injEq, true_and, ↓reduceIte, hpv0, reduceCtorEq]
            · have hv : j.val ≠ 0 := fun h => hjz (Fin.ext h)
              have h1 : cfgBit (.drv .R1U bv false) j = quietSt (bv j) := by simp [cfgBit, hv]
              have h2 : cfgBit (.unwDone ⟨0, hm⟩ hq bv true) j = quietSt (bv j) := by
                dsimp only [cfgBit]; rw [if_neg (by omega), if_neg hv]
              change bitCore m j (cfgBit (.drv .R1U bv false) j) bn =
                if Core.bit j bn = Core.bit ⟨0, hm⟩ .r1 then Core.drv .dv
                else if Core.bit j bn = Core.drv .dv then Core.bit ⟨0, hm⟩ .r1
                else if Core.bit j bn = Core.drv .dw then Core.bit j bn
                else bitCore m j (cfgBit (.unwDone ⟨0, hm⟩ hq bv true) j) bn
              rw [h1, h2]; simp [hjz]
          · rfl
        | succ r0 =>
          obtain ⟨r, hr1, rfl⟩ : ∃ (r : Fin m) (hr1 : r.val + 1 < m), q = ⟨r.val + 1, hr1⟩ :=
            ⟨⟨r0, by omega⟩, by dsimp; omega, Fin.ext hqv⟩
          clear hqv
          have hne : (⟨r.val + 1, hr1⟩ : Fin m) ≠ r := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hpvr : prevV m ⟨r.val + 1, hr1⟩ = .bit r .v := by
            unfold prevV; rw [dif_neg (by dsimp; omega)]; rfl
          have hbr : cfgBit (.unwDone ⟨r.val + 1, hr1⟩ hq bv true) r = .call := by simp [cfgBit]
          have hnr : nextR m r false = .bit ⟨r.val + 1, hr1⟩ .r1 := by
            unfold nextR; rw [dif_pos hr1]; rfl
          refine StepOrDead.of_coreMove (c' := .unw r hr1 .R1U bv .w) hM hb (fun x => ?_) ?_
          · have hfb : cfgCore m hm (.unwDone ⟨r.val + 1, hr1⟩ hq bv true)
                (prevV m ⟨r.val + 1, hr1⟩) = .bit r .w := by
              rw [hpvr]; change bitCore m r (cfgBit _ r) .v = _; rw [hbr]; rfl
            dsimp only [cfgTok]; unfold coreMove; rw [hfb, hpvr]
            rcases x with d | ⟨j, bn⟩ | t
            · rfl
            · by_cases hjr : j = r
              · subst hjr
                have h1 : cfgBit (.unw j hr1 .R1U bv .w) j = .unwW false := by
                  simp [cfgBit, unwBitSt]
                change bitCore m j (cfgBit (.unw j hr1 .R1U bv .w) j) bn =
                  if Core.bit j bn = Core.bit ⟨j.val + 1, hr1⟩ .r1 then Core.bit j .v
                  else if Core.bit j bn = Core.bit j .v then Core.bit ⟨j.val + 1, hr1⟩ .r1
                  else if Core.bit j bn = Core.bit j .w then Core.bit j bn
                  else bitCore m j (cfgBit (.unwDone ⟨j.val + 1, hr1⟩ hq bv true) j) bn
                rw [h1, hbr]
                cases bn <;> dsimp only [bitCore, bitCall] <;>
                  simp only [Core.bit.injEq, hne.symm, false_and, true_and, ↓reduceIte, hnr, reduceCtorEq]
              · by_cases hjq : j = ⟨r.val + 1, hr1⟩
                · subst hjq
                  have h1 : cfgBit (.unw r hr1 .R1U bv .w) ⟨r.val + 1, hr1⟩ = .waitR1U := by
                    dsimp only [cfgBit]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; rfl
                  change bitCore m ⟨r.val + 1, hr1⟩ (cfgBit (.unw r hr1 .R1U bv .w) ⟨r.val + 1, hr1⟩) bn =
                    if Core.bit ⟨r.val + 1, hr1⟩ bn = Core.bit ⟨r.val + 1, hr1⟩ .r1 then Core.bit r .v
                    else if Core.bit ⟨r.val + 1, hr1⟩ bn = Core.bit r .v then Core.bit ⟨r.val + 1, hr1⟩ .r1
                    else if Core.bit ⟨r.val + 1, hr1⟩ bn = Core.bit r .w then Core.bit ⟨r.val + 1, hr1⟩ bn
                    else bitCore m ⟨r.val + 1, hr1⟩ (cfgBit (.unwDone ⟨r.val + 1, hr1⟩ hq bv true) ⟨r.val + 1, hr1⟩) bn
                  rw [h1, hbq]
                  cases bn <;> dsimp only [bitCore, bitM0] <;>
                    simp only [Core.bit.injEq, hne, false_and, true_and, ↓reduceIte, hpvr, reduceCtorEq]
                · have hvr : j.val ≠ r.val := fun h => hjr (Fin.ext h)
                  have hvq : j.val ≠ r.val + 1 := fun h => hjq (Fin.ext h)
                  have hsame : cfgBit (.unw r hr1 .R1U bv .w) j =
                      cfgBit (.unwDone ⟨r.val + 1, hr1⟩ hq bv true) j := by
                    dsimp only [cfgBit]
                    by_cases hlt : j.val < r.val
                    · rw [if_pos hlt, if_pos (by omega)]
                    · rw [if_neg hlt, if_neg hvr, if_neg hvq, if_neg (by omega), if_neg hvq]
                  change bitCore m j (cfgBit (.unw r hr1 .R1U bv .w) j) bn =
                    if Core.bit j bn = Core.bit ⟨r.val + 1, hr1⟩ .r1 then Core.bit r .v
                    else if Core.bit j bn = Core.bit r .v then Core.bit ⟨r.val + 1, hr1⟩ .r1
                    else if Core.bit j bn = Core.bit r .w then Core.bit j bn
                    else bitCore m j (cfgBit (.unwDone ⟨r.val + 1, hr1⟩ hq bv true) j) bn
                  rw [hsame]; simp [hjr, hjq]
            · rfl
          · have hr2 : r.val + 1 + 1 = r.val + 2 := by omega
            simp only [cfgPhi, hr2]; dsimp; omega

private theorem stepOrDead_all {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {hk : 2 ≤ k}
    {μ μ' : Matching (LowV m k)} {c : Cfg m}
    (hM : Matches hm hk μ c)
    (hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k μ μ') :
    StepOrDead hm hk μ' c := by
  cases c with
  | topFin => exact stepOrDead_top_up1 (Or.inl rfl) hM hstep
  | topLt => exact stepOrDead_top_up1 (Or.inr (Or.inl rfl)) hM hstep
  | up1 p bv st => exact stepOrDead_top_up1 (Or.inr (Or.inr ⟨p, bv, st, rfl⟩)) hM hstep
  | up0 p bv st => exact stepOrDead_up0 hM hstep
  | drv wk bv d => exact stepOrDead_drv (Or.inl ⟨wk, bv, d, rfl⟩) hM hstep
  | drvFin bv st => exact stepOrDead_drv (Or.inr (Or.inl ⟨bv, st, rfl⟩)) hM hstep
  | drvDone bv d => exact stepOrDead_drv (Or.inr (Or.inr ⟨bv, d, rfl⟩)) hM hstep
  | unw q hq wk bv st => exact stepOrDead_unw hM hstep
  | unwFin q hq bv st => exact stepOrDead_unwFin_done (Or.inl ⟨q, hq, bv, st, rfl⟩) hM hstep
  | unwDone q hq bv d => exact stepOrDead_unwFin_done (Or.inr ⟨q, hq, bv, d, rfl⟩) hM hstep

/-- Every `k`-dynamics from `lowStart` to `lowTarget` has length at least `2 ^ m`. -/
theorem exp_le_length_of_dynamics_to_lowTarget (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (LowV m k))
    (hdyn : IsKDynamics (lowGraph m hm k hk) (lowProfile m hm k hk).rank k σ)
    (h0 : σ 0 = lowStart m hm k) (hlast : σ (Fin.last h) = lowTarget m k) :
    2 ^ m ≤ h := by
  have htail : ∀ (d : ℕ) (j : ℕ) (hd : j + d = h),
      KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k
        (σ ⟨j, by omega⟩) (lowTarget m k) := by
    intro d
    induction d with
    | zero =>
      intro j hd
      have heq : (⟨j, by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp [Fin.last]; omega
      rw [heq, hlast]
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro j hd
      have hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k
          (σ ⟨j, by omega⟩) (σ ⟨j + 1, by omega⟩) := hdyn.2 ⟨j, by omega⟩
      exact Relation.ReflTransGen.head hstep (ih (j + 1) (by omega))
  have hinv : ∀ (i : ℕ) (hi : i ≤ h),
      ∃ c : Cfg m, Matches hm hk (σ ⟨i, by omega⟩) c ∧ cfgPhi c ≤ i := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨.up0 ⟨0, hm⟩ (fun _ => false) .enter0, ?_, ?_⟩
      · simpa [h0] using matches_lowStart m hm k hk
      · have hz : upperVal m (fun _ => false) 1 = 0 := by
          unfold upperVal; simp
        simp [cfgPhi, hz]
    | succ i ih =>
      intro hi
      obtain ⟨c, hM, hphi⟩ := ih (by omega)
      have hstep : KBlockingStep (lowGraph m hm k hk) (lowProfile m hm k hk).rank k
          (σ ⟨i, by omega⟩) (σ ⟨i + 1, by omega⟩) := hdyn.2 ⟨i, by omega⟩
      rcases stepOrDead_all hM hstep with ⟨c', hM', hphi'⟩ | hdead
      · exact ⟨c', hM', by omega⟩
      · exact absurd (htail (h - (i + 1)) (i + 1) (by omega)) hdead
  obtain ⟨c, hM, hphi⟩ := hinv h le_rfl
  have hM_tgt : Matches hm hk (lowTarget m k) c := by
    have heq : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := rfl
    rw [heq, hlast] at hM; exact hM
  have htok_eq : cfgTok m hm c = .top .fin0 := by
    have hfix : (lowTarget m k).val (.inl (cfgTok m hm c)) = .inl (cfgTok m hm c) := by
      rw [hM_tgt.2.2, cfgCore_tok]
    rcases hct : cfgTok m hm c with d | ⟨j, bn⟩ | t
    · rw [hct] at hfix; cases d <;> simp [lowTarget, lowTargetFun] at hfix
    · rw [hct] at hfix; cases bn <;> simp [lowTarget, lowTargetFun] at hfix
    · rw [hct] at hfix; cases t
      · simp [lowTarget, lowTargetFun] at hfix
      · simp [lowTarget, lowTargetFun] at hfix
      · rfl
  have hc_fin : c = .topFin := by
    cases c with
    | topFin => rfl
    | topLt => simp [cfgTok] at htok_eq
    | up1 _ _ st => cases st <;> simp [cfgTok] at htok_eq
    | up0 _ _ st => cases st <;> simp [cfgTok] at htok_eq
    | drv _ _ d => cases d <;> simp [cfgTok] at htok_eq
    | drvFin _ st => cases st <;> simp [cfgTok] at htok_eq
    | drvDone _ d => cases d <;> simp [cfgTok] at htok_eq
    | unw _ _ _ _ st => cases st <;> simp [cfgTok] at htok_eq
    | unwFin _ _ _ st => cases st <;> simp [cfgTok] at htok_eq
    | unwDone _ _ _ d => cases d <;> simp [cfgTok] at htok_eq
  subst hc_fin
  simpa [cfgPhi] using hphi

private def mapMatching {α β : Type*} (e : α ≃ β) (μ : Matching α) : Matching β :=
  ⟨(e.symm.trans μ.val).trans e, fun y => by
    change e (μ.val (e.symm (e (μ.val (e.symm y))))) = y
    rw [Equiv.symm_apply_apply, μ.2, Equiv.apply_symm_apply]⟩

@[simp] private theorem mapMatching_apply {α β : Type*} (e : α ≃ β) (μ : Matching α) (y : β) :
    (mapMatching e μ).val y = e (μ.val (e.symm y)) := rfl

private theorem mapMatching_symm_apply {α β : Type*} (e : α ≃ β) (μ : Matching α) :
    mapMatching e.symm (mapMatching e μ) = μ := by
  apply Subtype.ext; ext x; simp

/-- Type-free existential form on `Fin ((12 * m + 7) * (2 * k - 1))`: for every `m ≥ 1` and
`k ≥ 2`, there exist an acceptability graph of maximum degree at most `2 * k + 1`, a strict
incomplete-list preference profile `p`, an acceptable start matching `μ₀`, and one `k`-stable
matching `μ` reachable from `μ₀` such that every `k`-dynamics from `μ₀` to `μ` has length at
least `2 ^ m` (no bound is claimed for sequences to other `k`-stable matchings). -/
theorem exists_deg_two_mul_add_one_exp_shortest_path (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin ((12 * m + 7) * (2 * k - 1)))) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ μ : Matching (Fin ((12 * m + 7) * (2 * k - 1)))),
      (∀ v, G.degree v ≤ 2 * k + 1) ∧
      IsAcceptable G μ₀ ∧
      KReachable G p.rank k μ₀ μ ∧
      IsKStable G p.rank k μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((12 * m + 7) * (2 * k - 1)))),
        IsKDynamics G p.rank k σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 2 ^ m ≤ h) := by
  let N := (12 * m + 7) * (2 * k - 1)
  let e : LowV m k ≃ Fin N := Fintype.equivFinOfCardEq (card_lowV m k hk)
  let G0 := lowGraph m hm k hk
  let p0 := lowProfile m hm k hk
  let G : SimpleGraph (Fin N) := G0.comap e.symm
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (G0.Adj (e.symm u) (e.symm v)))
  have hdeg : ∀ v : Fin N, G.degree v = G0.degree (e.symm v) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx
    · intro x _ y _ h; exact e.symm.injective h
    · intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      refine ⟨e b, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset]; simpa [G] using hb
  let p : GraphProfile G :=
    { rank := fun u v => p0.rank (e.symm u) (e.symm v)
      rank_pos := fun u v h => p0.rank_pos _ _ h
      rank_le := fun u v h => by rw [hdeg]; exact p0.rank_le _ _ h
      rank_inj := fun u v v' hv hv' h => e.symm.injective (p0.rank_inj _ _ _ hv hv' h)
      rank_self := fun u => by rw [hdeg]; exact p0.rank_self _ }
  have hacc_map : ∀ {ν : Matching (LowV m k)},
      IsAcceptable G0 ν → IsAcceptable G (mapMatching e ν) := fun hν y => by
    rcases hν (e.symm y) with h | h
    · left; simp [h]
    · right; simpa [G] using h
  have hacc_unmap : ∀ {ν : Matching (Fin N)},
      IsAcceptable G ν → IsAcceptable G0 (mapMatching e.symm ν) := fun hν x => by
    rcases hν (e x) with h | h
    · left; simp [h]
    · right; simpa [G] using h
  have hbp_map : ∀ {ν : Matching (LowV m k)} {a b : LowV m k},
      IsKBlockingPair G0 p0.rank k ν a b →
        IsKBlockingPair G p.rank k (mapMatching e ν) (e a) (e b) := by
    intro ν a b hb
    refine ⟨by simpa [G] using hb.1, fun h => hb.2.1 (e.injective (by simpa using h)), ?_, ?_⟩
    · simpa [p] using hb.2.2.1
    · simpa [p] using hb.2.2.2
  have hbp_unmap : ∀ {ν : Matching (Fin N)} {u v : Fin N},
      IsKBlockingPair G p.rank k ν u v →
        IsKBlockingPair G0 p0.rank k (mapMatching e.symm ν) (e.symm u) (e.symm v) := by
    intro ν u v hb
    refine ⟨hb.1, fun h => hb.2.1 (by have := congrArg e h; simpa using this), ?_, ?_⟩
    · simpa [p] using hb.2.2.1
    · simpa [p] using hb.2.2.2
  have hbm_map : ∀ (ν : Matching (LowV m k)) {a b : LowV m k} (hab : a ≠ b) (hneq : ν.val a ≠ b),
      mapMatching e (blockingMove ν hab hneq) =
        blockingMove (mapMatching e ν) (e.injective.ne hab)
          (fun h => hneq (e.injective (by simpa using h))) := by
    intro ν a b hab hneq
    apply Subtype.ext; apply Equiv.ext; intro y
    change e (blockingMoveFun ν a b (e.symm y)) =
      blockingMoveFun (mapMatching e ν) (e a) (e b) y
    unfold blockingMoveFun
    by_cases h1 : y = e a
    · subst h1; simp
    · by_cases h2 : y = e b
      · subst h2; simp [hab.symm]
      · have h1' : e.symm y ≠ a := fun h => h1 (by rw [← h]; simp)
        have h2' : e.symm y ≠ b := fun h => h2 (by rw [← h]; simp)
        simp only [h1, h2, h1', h2', ↓reduceIte, mapMatching_apply, Equiv.symm_apply_apply]
        by_cases h3 : e.symm y = ν.val a ∨ e.symm y = ν.val b
        · have h3' : y = e (ν.val a) ∨ y = e (ν.val b) :=
            h3.imp (fun h => by rw [← h]; simp) (fun h => by rw [← h]; simp)
          simp [h3, h3']
        · have h3' : ¬(y = e (ν.val a) ∨ y = e (ν.val b)) := fun h =>
            h3 (h.imp (fun he => by rw [he]; simp) (fun he => by rw [he]; simp))
          simp [h3, h3']
  have hstep_map : ∀ {ν₁ ν₂ : Matching (LowV m k)},
      KBlockingStep G0 p0.rank k ν₁ ν₂ →
        KBlockingStep G p.rank k (mapMatching e ν₁) (mapMatching e ν₂) := by
    rintro ν₁ ν₂ ⟨hacc, a, b, hb, rfl⟩
    refine ⟨hacc_map hacc, e a, e b, hbp_map hb, ?_⟩
    exact hbm_map ν₁ (G0.ne_of_adj hb.1) hb.2.1
  have hstep_unmap : ∀ {ν₁ ν₂ : Matching (Fin N)},
      KBlockingStep G p.rank k ν₁ ν₂ →
        KBlockingStep G0 p0.rank k (mapMatching e.symm ν₁) (mapMatching e.symm ν₂) := by
    rintro ν₁ ν₂ ⟨hacc, u, v, hb, rfl⟩
    refine ⟨hacc_unmap hacc, e.symm u, e.symm v, hbp_unmap hb, ?_⟩
    apply Subtype.ext; ext x
    change e.symm (blockingMoveFun ν₁ u v (e x)) =
      blockingMoveFun (mapMatching e.symm ν₁) (e.symm u) (e.symm v) x
    unfold blockingMoveFun
    by_cases h1 : e x = u
    · have h1' : x = e.symm u := by rw [← h1]; simp
      rw [if_pos h1, if_pos h1']
    · have h1' : x ≠ e.symm u := fun h => h1 (by rw [h]; simp)
      by_cases h2 : e x = v
      · have h2' : x = e.symm v := by rw [← h2]; simp
        rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
      · have h2' : x ≠ e.symm v := fun h => h2 (by rw [h]; simp)
        simp only [h1, h2, h1', h2', ↓reduceIte, mapMatching_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply]
        by_cases h3 : e x = ν₁.val u ∨ e x = ν₁.val v
        · have h3' : x = e.symm (ν₁.val u) ∨ x = e.symm (ν₁.val v) :=
            h3.imp (fun h => by rw [← h]; simp) (fun h => by rw [← h]; simp)
          simp [h3, h3']
        · have h3' : ¬(x = e.symm (ν₁.val u) ∨ x = e.symm (ν₁.val v)) := fun h =>
            h3 (h.imp (fun he => by rw [he]; simp) (fun he => by rw [he]; simp))
          simp [h3, h3']
  refine ⟨G, inferInstance, p, mapMatching e (lowStart m hm k), mapMatching e (lowTarget m k),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [hdeg]; exact lowGraph_degree_le m hm k hk (e.symm v)
  · exact hacc_map (lowStart_isAcceptable m hm k hk)
  · exact (lowTarget_kReachable m hm k hk).lift (mapMatching e) (fun _ _ h => hstep_map h)
  · refine ⟨hacc_map (lowTarget_isAcceptable m hm k hk), fun u v hb => ?_⟩
    have hb0 := hbp_unmap hb
    rw [mapMatching_symm_apply] at hb0
    exact (lowTarget_isKStable m hm k hk).2 _ _ hb0
  · intro h σ hdyn h0 hlast
    let σ0 : Fin (h + 1) → Matching (LowV m k) := fun t => mapMatching e.symm (σ t)
    have hdyn0 : IsKDynamics G0 p0.rank k σ0 :=
      ⟨hacc_unmap hdyn.1, fun t => hstep_unmap (hdyn.2 t)⟩
    have h0' : σ0 0 = lowStart m hm k := by
      dsimp only [σ0]; rw [h0, mapMatching_symm_apply]
    have hlast' : σ0 (Fin.last h) = lowTarget m k := by
      dsimp only [σ0]; rw [hlast, mapMatching_symm_apply]
    exact exp_le_length_of_dynamics_to_lowTarget m hm k hk h σ0 hdyn0 h0' hlast'

end Roommates.Convergence.ShortestPathExpLow
