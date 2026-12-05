import Convergence.Defs
import Complexity.NPComplete

/-!
# Exponential Shortest Path to a `k`-Stable Matching (Complete Lists, `k ≥ 2`)

For every `m ≥ 1` and `k ≥ 2`, this file constructs a complete strict preference profile on
`N = 14 * m + 4 * k + 5` agents and an acceptable initial matching `expStart` such that:

1. Some `k`-stable matching is reachable from `expStart` by `k`-blocking moves
   (`exists_kStable_reachable_succ`).
2. Every `k`-blocking dynamics starting at `expStart` and ending in a `k`-stable matching
   has length at least `4 * 2 ^ m` (`exp_le_length_of_dynamics_to_kStable_succ`, with `m = r + 1`).

Both parts are transported to `CompleteProfile (14 * m + 4 * k + 5)` in
`exists_completeProfile_exp_shortest_path`.

## Scope and limits
* Computational checks for `m ≥ 2` exhibit matchings in the 3-cycle blocks `T_i` that
  cannot reach a `k`-stable matching; this file does not prove `¬ WeakConverges` for the
  family, and makes no statement about profiles that satisfy `WeakConverges`.
* No statement is made for `k = 1`, where a polynomial-length path to a `1`-stable matching
  always exists whenever one exists (Diamantoudi, Miyagawa and Xue 2004), or for `m = 0`.
* Only the lower bound `4 * 2 ^ m` is proved here, not the exact shortest-path length, and
  no statement is made on the complexity of any decision problem.
* Closest earlier work: M. Hoefer and L. Wagner, "Locally stable marriage with strict
  preferences", ICALP 2013, arXiv:1207.1265 (each sequence to a locally stable matching can
  be exponentially long in a model with a visibility rule).
-/

namespace Roommates.Convergence.ShortestPathExp

open Roommates
open Roommates.Convergence
open Roommates.Complexity

/-- Nodes of bit 0 (10 vertices: driver `t0`, 6-cycle `x0..x5`, wire `u, v, w`). -/
inductive Bit0Node : Type
  | t0 | x0 | x1 | x2 | x3 | x4 | x5 | u | v | w
  deriving DecidableEq, Repr

/-- Nodes of an upper bit `i ≥ 1` (14 vertices: entry `L`, 6-cycle `x0..x5`, wire `u, v, w`,
and 4-vertex block `Td, Ta, Tb, Tc`). -/
inductive UpperNode : Type
  | L | x0 | x1 | x2 | x3 | x4 | x5 | u | v | w | Td | Ta | Tb | Tc
  deriving DecidableEq, Repr

/-- Nodes of the top gadget (7 vertices: `Lt, ta, tb, tc, td, fin, fin0`). -/
inductive TopNode : Type
  | Lt | ta | tb | tc | td | fin | fin0
  deriving DecidableEq, Repr

/-- Vertex type for `m = r + 1` bits and threshold `k` (`14 * (r + 1) + 4 * k + 5` vertices). -/
inductive ExpV (r k : ℕ) : Type
  | b0 : Bit0Node → ExpV r k
  | up : Fin r → UpperNode → ExpV r k
  | top : TopNode → ExpV r k
  | pad : Fin (2 * k + 1) → Bool → ExpV r k
  deriving DecidableEq, Repr

def bit0All : List Bit0Node := [.t0, .x0, .x1, .x2, .x3, .x4, .x5, .u, .v, .w]
def upperAll : List UpperNode := [.L, .x0, .x1, .x2, .x3, .x4, .x5, .u, .v, .w, .Td, .Ta, .Tb, .Tc]
def topAll : List TopNode := [.Lt, .ta, .tb, .tc, .td, .fin, .fin0]

instance : Fintype Bit0Node :=
  ⟨bit0All.toFinset, by intro x; cases x <;> decide⟩

instance : Fintype UpperNode :=
  ⟨upperAll.toFinset, by intro x; cases x <;> decide⟩

instance : Fintype TopNode :=
  ⟨topAll.toFinset, by intro x; cases x <;> decide⟩

def expVEquiv (r k : ℕ) :
    ExpV r k ≃ (Bit0Node ⊕ (Fin r × UpperNode)) ⊕ (TopNode ⊕ (Fin (2 * k + 1) × Bool)) where
  toFun
    | .b0 n => Sum.inl (Sum.inl n)
    | .up i n => Sum.inl (Sum.inr (i, n))
    | .top n => Sum.inr (Sum.inl n)
    | .pad j b => Sum.inr (Sum.inr (j, b))
  invFun
    | Sum.inl (Sum.inl n) => .b0 n
    | Sum.inl (Sum.inr (i, n)) => .up i n
    | Sum.inr (Sum.inl n) => .top n
    | Sum.inr (Sum.inr (j, b)) => .pad j b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (n | ⟨i, n⟩) | (n | ⟨j, b⟩) <;> rfl

instance instFintypeExpV (r k : ℕ) : Fintype (ExpV r k) :=
  Fintype.ofEquiv _ (expVEquiv r k).symm

theorem card_ExpV_succ (r k : ℕ) : Fintype.card (ExpV r k) = 14 * (r + 1) + 4 * k + 5 := by
  rw [Fintype.card_congr (expVEquiv r k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h0 : Fintype.card Bit0Node = 10 := by decide
  have h1 : Fintype.card UpperNode = 14 := by decide
  have h2 : Fintype.card TopNode = 7 := by decide
  rw [h0, h1, h2]
  omega

theorem card_ExpV (m k : ℕ) (hm : 1 ≤ m) :
    Fintype.card (ExpV (m - 1) k) = 14 * m + 4 * k + 5 := by
  have h := card_ExpV_succ (m - 1) k
  omega


/-! ### Complete vertex list, core rank table, and complete preference lists -/

def padOfNat (r k : ℕ) (n : ℕ) : ExpV r k :=
  .pad ⟨(n / 2) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ (n % 2 == 1)

def allVerts (r k : ℕ) : List (ExpV r k) :=
  bit0All.map .b0 ++
  ((List.finRange r).flatMap fun i => upperAll.map (.up i)) ++
  topAll.map .top ++
  ((List.finRange (2 * k + 1)).flatMap fun j => [.pad j false, .pad j true])

def nextL (r k : ℕ) (i : ℕ) : ExpV r k :=
  if h : i < r then .up ⟨i, h⟩ .L else .top .Lt

def prevU (r k : ℕ) (i : Fin r) : ExpV r k :=
  if h : 0 < i.val then .up ⟨i.val - 1, by omega⟩ .u else .b0 .u

def prevV (r k : ℕ) (i : Fin r) : ExpV r k :=
  if h : 0 < i.val then .up ⟨i.val - 1, by omega⟩ .v else .b0 .v

def lastU (r k : ℕ) : ExpV r k :=
  if h : 0 < r then .up ⟨r - 1, by omega⟩ .u else .b0 .u

def lastV (r k : ℕ) : ExpV r k :=
  if h : 0 < r then .up ⟨r - 1, by omega⟩ .v else .b0 .v

/-- Core neighbor rank specification `(neighbor, 1-based rank)` for each vertex. -/
def coreSpec (r k : ℕ) : ExpV r k → List (ExpV r k × ℕ)
  | .b0 .t0 => [(.b0 .x1, 1), (.b0 .x2, 2)]
  | .b0 .x0 => [(.b0 .x1, 1), (.b0 .x5, 2)]
  | .b0 .x1 => [(.b0 .x2, 1), (.b0 .t0, k + 1), (.b0 .x0, 2 * k + 1), (.b0 .u, 3 * k + 1)]
  | .b0 .x2 => [(.b0 .x3, 1), (.b0 .t0, k + 1), (.b0 .x1, 2 * k + 1)]
  | .b0 .x3 => [(.b0 .x4, 1), (.b0 .x2, k + 1)]
  | .b0 .x4 => [(.b0 .x5, 1), (.b0 .x3, k + 1)]
  | .b0 .x5 => [(.b0 .w, 1), (.b0 .x0, k + 1), (.b0 .x4, 2 * k + 1)]
  | .b0 .u  => [(.b0 .x1, 1), (nextL r k 0, k + 1)]
  | .b0 .v  => if h : 0 < r then
      [(.up ⟨0, h⟩ .x2, 1), (.up ⟨0, h⟩ .x3, 2), (.b0 .w, k + 2)]
    else [(.top .tb, 1), (.b0 .w, k + 1)]
  | .b0 .w  => [(.b0 .v, 1), (.b0 .x5, k + 1)]
  | .up i .L  => [(prevU r k i, 1), (.up i .x1, k + 1), (.up i .x2, k + 2)]
  | .up i .x0 => [(.up i .x1, 1), (.up i .x5, 2)]
  | .up i .x1 => [(.up i .L, 1), (.up i .x0, k + 1), (.up i .x2, k + 2), (.up i .u, 2 * k + 1)]
  | .up i .x2 => [(.up i .L, 1), (.up i .x1, k + 1), (prevV r k i, 2 * k + 1), (.up i .x3, 2 * k + 2)]
  | .up i .x3 => [(.up i .x4, 1), (.up i .x2, k + 1), (prevV r k i, 2 * k + 1), (.up i .Td, 2 * k + 2)]
  | .up i .x4 => [(.up i .x5, 1), (.up i .x3, k + 1)]
  | .up i .x5 => [(.up i .w, 1), (.up i .x0, k + 1), (.up i .x4, 2 * k + 1)]
  | .up i .u  => [(.up i .x1, 1), (nextL r k (i.val + 1), k + 1)]
  | .up i .v  => if h : i.val + 1 < r then
      [(.up ⟨i.val + 1, h⟩ .x2, 1), (.up ⟨i.val + 1, h⟩ .x3, 2), (.up i .w, k + 2)]
    else [(.top .tb, 1), (.up i .w, k + 1)]
  | .up i .w  => [(.up i .v, 1), (.up i .x5, k + 1)]
  | .up i .Td => [(.up i .x3, 1), (.up i .Ta, k + 1)]
  | .up i .Ta => [(.up i .Td, 1), (.up i .Tc, 2), (.up i .Tb, k + 2)]
  | .up i .Tb => [(.up i .Ta, 1), (.up i .Tc, k + 1)]
  | .up i .Tc => [(.up i .Tb, 1), (.up i .Ta, k + 1)]
  | .top .Lt   => [(lastU r k, 1), (.top .ta, k + 1)]
  | .top .ta   => [(.top .Lt, 1), (.top .tb, k + 1), (.top .tc, k + 2)]
  | .top .tb   => [(.top .ta, 1), (.top .td, 2), (lastV r k, k + 2)]
  | .top .tc   => [(.top .ta, 1), (.top .td, k + 1), (.top .fin, 2 * k + 1)]
  | .top .td   => [(.top .tc, 1), (.top .tb, 2)]
  | .top .fin  => [(.top .tc, 1), (.top .fin0, k + 1)]
  | .top .fin0 => [(.top .fin, 1)]
  | .pad _ _   => []

/-- Threshold rank `s_u`: all core neighbors of `u` have rank `< coreSu r k u`, and all
non-neighbors have rank `≥ coreSu r k u`. -/
def coreSu (r k : ℕ) : ExpV r k → ℕ
  | .b0 .t0 => k + 2 | .b0 .x0 => k + 2 | .b0 .x1 => 4 * k + 1 | .b0 .x2 => 3 * k + 1
  | .b0 .x3 => 2 * k + 1 | .b0 .x4 => 2 * k + 1 | .b0 .x5 => 3 * k + 1
  | .b0 .u  => 2 * k + 1 | .b0 .v  => if 0 < r then 2 * k + 2 else 2 * k + 1 | .b0 .w => 2 * k + 1
  | .up _ .L  => 2 * k + 2 | .up _ .x0 => k + 2 | .up _ .x1 => 3 * k + 1 | .up _ .x2 => 3 * k + 2
  | .up _ .x3 => 3 * k + 2 | .up _ .x4 => 2 * k + 1 | .up _ .x5 => 3 * k + 1
  | .up _ .u  => 2 * k + 1 | .up i .v  => if i.val + 1 < r then 2 * k + 2 else 2 * k + 1
  | .up _ .w  => 2 * k + 1 | .up _ .Td => 2 * k + 1 | .up _ .Ta => 2 * k + 2
  | .up _ .Tb => 2 * k + 1 | .up _ .Tc => 2 * k + 1
  | .top .Lt  => 2 * k + 1 | .top .ta => 2 * k + 2 | .top .tb => 2 * k + 2
  | .top .tc  => 3 * k + 1 | .top .td => k + 2 | .top .fin => 2 * k + 1 | .top .fin0 => k + 1
  | .pad _ _  => 2


/-- Gap index: number of positions `q < pos` not occupied by any core neighbor of `u`. -/
def gapCount (r k : ℕ) (u : ExpV r k) (pos : ℕ) : ℕ :=
  ((List.range pos).filter fun q => !((coreSpec r k u).any fun p => p.2 == q + 1)).length

/-- Prefix of length `coreSu r k u - 1` for a core vertex `u`, placing each core neighbor at its
prescribed rank and filling remaining slots with padding vertices `D_0, D_1, ...` in order. -/
def corePrefix (r k : ℕ) (u : ExpV r k) : List (ExpV r k) :=
  (List.range (coreSu r k u - 1)).map fun pos =>
    match (coreSpec r k u).find? (fun p => p.2 == pos + 1) with
    | some (v, _) => v
    | none => padOfNat r k (gapCount r k u pos)

/-- Complete strict preference list of every agent in `ExpV r k`. -/
def expPref (r k : ℕ) : ExpV r k → List (ExpV r k)
  | .pad j b => .pad j (!b) :: (allVerts r k).filter (fun w => w ≠ .pad j b ∧ w ≠ .pad j (!b))
  | u => corePrefix r k u ++ (allVerts r k).filter (fun w => w ≠ u ∧ w ∉ corePrefix r k u)

/-- Initial matching `mu_0` as an involution on `ExpV r k` (unique single vertex: `b0 .t0`). -/
def expStartFun (r k : ℕ) : ExpV r k → ExpV r k
  | .b0 .t0 => .b0 .t0 | .b0 .x0 => .b0 .x1 | .b0 .x1 => .b0 .x0
  | .b0 .x2 => .b0 .x3 | .b0 .x3 => .b0 .x2 | .b0 .x4 => .b0 .x5 | .b0 .x5 => .b0 .x4
  | .b0 .u  => nextL r k 0 | .b0 .v => .b0 .w | .b0 .w => .b0 .v
  | .up i .L  => prevU r k i | .up i .x0 => .up i .x1 | .up i .x1 => .up i .x0
  | .up i .x2 => .up i .x3   | .up i .x3 => .up i .x2 | .up i .x4 => .up i .x5 | .up i .x5 => .up i .x4
  | .up i .u  => nextL r k (i.val + 1) | .up i .v => .up i .w | .up i .w => .up i .v
  | .up i .Td => .up i .Ta | .up i .Ta => .up i .Td | .up i .Tb => .up i .Tc | .up i .Tc => .up i .Tb
  | .top .Lt  => lastU r k | .top .ta => .top .tb | .top .tb => .top .ta
  | .top .tc  => .top .td  | .top .td => .top .tc | .top .fin => .top .fin0 | .top .fin0 => .top .fin
  | .pad j b  => .pad j (!b)

theorem expStartFun_involutive (r k : ℕ) : Function.Involutive (expStartFun r k) := by
  intro x
  cases x with
  | b0 n =>
    cases n <;> try rfl
    change expStartFun r k (nextL r k 0) = .b0 .u
    unfold nextL; split_ifs with h
    · simp [expStartFun, prevU]
    · simp [expStartFun, lastU, h]
  | up i n =>
    cases n <;> try rfl
    · change expStartFun r k (prevU r k i) = .up i .L
      unfold prevU; split_ifs with h
      · simp only [expStartFun, nextL, show i.val - 1 + 1 < r by omega, dite_true]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [expStartFun, nextL, show 0 < r by omega, dite_true]
        congr 1; exact Fin.ext (by dsimp; omega)
    · change expStartFun r k (nextL r k (i.val + 1)) = .up i .u
      unfold nextL; split_ifs with h
      · simp only [expStartFun, prevU, show 0 < i.val + 1 by omega, dite_true]
        exact congrArg (fun x => ExpV.up x .u) (Fin.ext (show i.val + 1 - 1 = i.val by omega))
      · simp only [expStartFun, lastU, show 0 < r by omega, dite_true]
        exact congrArg (fun x => ExpV.up x .u) (Fin.ext (show r - 1 = i.val by omega))
  | top n =>
    cases n <;> try rfl
    change expStartFun r k (lastU r k) = .top .Lt
    unfold lastU; split_ifs with h
    · simp [expStartFun, nextL, show ¬ (r - 1 + 1 < r) by omega]
    · simp [expStartFun, nextL, h]
  | pad j b => simp [expStartFun]

def expStart (r k : ℕ) : Matching (ExpV r k) :=
  ⟨(expStartFun_involutive r k).toPerm _, expStartFun_involutive r k⟩

def isPad {r k : ℕ} : ExpV r k → Bool
  | .pad _ _ => true
  | _ => false

theorem mem_allVerts (r k : ℕ) (x : ExpV r k) : x ∈ allVerts r k := by
  simp only [allVerts, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  cases x with
  | b0 n => left; left; left; exact ⟨n, by cases n <;> decide, rfl⟩
  | up i n => left; left; right; exact ⟨i, n, by cases n <;> decide, rfl⟩
  | top n => left; right; exact ⟨n, by cases n <;> decide, rfl⟩
  | pad j b => right; refine ⟨j, ?_⟩; cases b <;> simp

theorem allVerts_nodup (r k : ℕ) : (allVerts r k).Nodup := by
  unfold allVerts
  have h1 : (bit0All.map (@ExpV.b0 r k)).Nodup :=
    (by decide : bit0All.Nodup).map (fun _ _ h => by cases h; rfl)
  have h2 : ((List.finRange r).flatMap fun i => upperAll.map (@ExpV.up r k i)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (by decide : upperAll.Nodup).map (fun _ _ h => by cases h; rfl), ?_⟩
    exact (List.nodup_finRange r).imp_of_mem fun {i j} _ _ hij => by
      intro x hxi hxj
      simp only [List.mem_map] at hxi hxj
      rcases hxi with ⟨_, _, rfl⟩; rcases hxj with ⟨_, _, h⟩; cases h; exact hij rfl
  have h3 : (topAll.map (@ExpV.top r k)).Nodup :=
    (by decide : topAll.Nodup).map (fun _ _ h => by cases h; rfl)
  have h4 : ((List.finRange (2 * k + 1)).flatMap fun j =>
      [@ExpV.pad r k j false, .pad j true]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp, ?_⟩
    exact (List.nodup_finRange _).imp_of_mem fun {i j} _ _ hij => by
      intro x hxi hxj
      rcases List.mem_cons.mp hxi with rfl | hxi
      · rcases List.mem_cons.mp hxj with h | hxj
        · cases h; exact hij rfl
        · rcases List.mem_singleton.mp hxj with h; cases h
      · rcases List.mem_singleton.mp hxi with rfl
        rcases List.mem_cons.mp hxj with h | hxj
        · cases h
        · rcases List.mem_singleton.mp hxj with h; cases h; exact hij rfl
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
  · intro x hx y hy hxy; subst hxy
    simp only [List.mem_map, List.mem_flatMap] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, _, _, h⟩; cases h
  · intro x hx y hy hxy; subst hxy
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
    rcases hy with ⟨_, _, rfl⟩
    rcases hx with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  · intro x hx y hy hxy; subst hxy
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
    rcases hy with ⟨j, _, hy⟩
    have hp : isPad x = true := by
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · rcases List.mem_singleton.mp hy with rfl; rfl
    rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [isPad] at hp

theorem padOfNat_inj {r k a b : ℕ} (ha : a < 4 * k + 2) (hb : b < 4 * k + 2)
    (heq : padOfNat r k a = padOfNat r k b) : a = b := by
  unfold padOfNat at heq
  injection heq with h1 h2
  have h1' : (a / 2) % (2 * k + 1) = (b / 2) % (2 * k + 1) := congrArg Fin.val h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1'
  have h2' : a % 2 = b % 2 := by
    by_cases ha2 : a % 2 = 1 <;> by_cases hb2 : b % 2 = 1 <;> simp_all
  omega

theorem gapCount_le (r k : ℕ) (u : ExpV r k) (pos : ℕ) : gapCount r k u pos ≤ pos := by
  unfold gapCount
  calc ((List.range pos).filter _).length ≤ (List.range pos).length := List.length_filter_le _ _
    _ = pos := List.length_range

theorem gapCount_lt_of_lt {r k a b : ℕ} {u : ExpV r k} (hab : a < b)
    (ha : (!((coreSpec r k u).any fun p => p.2 == a + 1)) = true) :
    gapCount r k u a < gapCount r k u b := by
  unfold gapCount
  set P : ℕ → Bool := fun q => !((coreSpec r k u).any fun p => p.2 == q + 1)
  have hPa : P a = true := ha
  have hsplit : List.range b = List.range a ++ a :: (List.range (b - a - 1)).map (fun x => a + (x + 1)) := by
    have h1 : b = a + (1 + (b - a - 1)) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_add]
    simp [List.range_one, List.map_map, Nat.add_comm]
  rw [hsplit, List.filter_append, List.filter_cons, if_pos hPa, List.length_append, List.length_cons]
  omega

/-- Well-formedness of `coreSpec r k u` and `coreSu r k u` for a core vertex `u`. -/
structure ValidSpec (r k : ℕ) (u : ExpV r k) : Prop where
  not_pad : isPad u = false
  su_le : coreSu r k u - 1 ≤ 4 * k + 2
  mem_core : ∀ p ∈ coreSpec r k u, isPad p.1 = false ∧ p.1 ≠ u ∧ 1 ≤ p.2 ∧ p.2 + k ≤ coreSu r k u
  fst_nodup : ((coreSpec r k u).map Prod.fst).Nodup
  snd_nodup : ((coreSpec r k u).map Prod.snd).Nodup

@[local simp] private theorem isPad_nextL (r k i : ℕ) : isPad (nextL r k i) = false := by
  unfold nextL; split_ifs <;> rfl
@[local simp] private theorem isPad_prevU (r k : ℕ) (i : Fin r) : isPad (prevU r k i) = false := by
  unfold prevU; split_ifs <;> rfl
@[local simp] private theorem isPad_prevV (r k : ℕ) (i : Fin r) : isPad (prevV r k i) = false := by
  unfold prevV; split_ifs <;> rfl
@[local simp] private theorem isPad_lastU (r k : ℕ) : isPad (lastU r k) = false := by
  unfold lastU; split_ifs <;> rfl
@[local simp] private theorem isPad_lastV (r k : ℕ) : isPad (lastV r k) = false := by
  unfold lastV; split_ifs <;> rfl

@[local simp] private theorem ne_nextL_b0 (r k i : ℕ) (n : Bit0Node) : nextL r k i ≠ .b0 n := by
  unfold nextL; split_ifs <;> intro h <;> cases h
@[local simp] private theorem ne_b0_nextL (r k i : ℕ) (n : Bit0Node) : .b0 n ≠ nextL r k i :=
  (ne_nextL_b0 r k i n).symm
@[local simp] private theorem ne_nextL_up_self (r k : ℕ) (i : Fin r) (n : UpperNode) :
    nextL r k (i.val + 1) ≠ .up i n := by
  unfold nextL; split_ifs with h
  · intro heq; injection heq with hi _; have := congrArg Fin.val hi; dsimp at this; omega
  · intro heq; cases heq
@[local simp] private theorem ne_up_nextL_self (r k : ℕ) (i : Fin r) (n : UpperNode) :
    .up i n ≠ nextL r k (i.val + 1) := (ne_nextL_up_self r k i n).symm
@[local simp] private theorem ne_prevU_up_self (r k : ℕ) (i : Fin r) (n : UpperNode) :
    prevU r k i ≠ .up i n := by
  unfold prevU; split_ifs with h
  · intro heq; injection heq with hi _; have := congrArg Fin.val hi; dsimp at this; omega
  · intro heq; cases heq
@[local simp] private theorem ne_prevV_up_self (r k : ℕ) (i : Fin r) (n : UpperNode) :
    prevV r k i ≠ .up i n := by
  unfold prevV; split_ifs with h
  · intro heq; injection heq with hi _; have := congrArg Fin.val hi; dsimp at this; omega
  · intro heq; cases heq
@[local simp] private theorem ne_up_prevV_self (r k : ℕ) (i : Fin r) (n : UpperNode) :
    .up i n ≠ prevV r k i := (ne_prevV_up_self r k i n).symm
@[local simp] private theorem ne_lastU_top (r k : ℕ) (n : TopNode) : lastU r k ≠ .top n := by
  unfold lastU; split_ifs <;> intro h <;> cases h
@[local simp] private theorem ne_lastV_top (r k : ℕ) (n : TopNode) : lastV r k ≠ .top n := by
  unfold lastV; split_ifs <;> intro h <;> cases h
@[local simp] private theorem ne_top_lastV (r k : ℕ) (n : TopNode) : .top n ≠ lastV r k :=
  (ne_lastV_top r k n).symm
@[local simp] private theorem ne_up_succ {r k : ℕ} (i : Fin r) (h : i.val + 1 < r) (n1 n2 : UpperNode) :
    ExpV.up (k := k) ⟨i.val + 1, h⟩ n1 ≠ .up i n2 := by
  intro heq; injection heq with hi _; have := congrArg Fin.val hi; dsimp at this; omega

theorem validSpec_core (r k : ℕ) (hk : 2 ≤ k) (u : ExpV r k) (hu : isPad u = false) :
    ValidSpec r k u := by
  cases u with
  | pad _ _ => simp [isPad] at hu
  | b0 n =>
    cases n <;>
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [coreSpec, coreSu] <;> try split_ifs with h
      all_goals simp
      all_goals try simp [isPad]
      all_goals repeat' (apply And.intro)
      all_goals omega
  | up i n =>
    cases n <;>
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [coreSpec, coreSu] <;> try split_ifs with h
      all_goals simp
      all_goals try simp [isPad]
      all_goals repeat' (apply And.intro)
      all_goals omega
  | top n =>
    cases n <;>
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [coreSpec, coreSu]
      all_goals simp
      all_goals try simp [isPad]
      all_goals repeat' (apply And.intro)
      all_goals omega

private theorem find_eq_some_of_mem {r k : ℕ} {u v : ExpV r k} {rnk : ℕ}
    (hs : ValidSpec r k u) (hmem : (v, rnk) ∈ coreSpec r k u) :
    (coreSpec r k u).find? (fun p => p.2 == rnk) = some (v, rnk) := by
  have hsome : ((coreSpec r k u).find? (fun p => p.2 == rnk)).isSome :=
    List.find?_isSome.mpr ⟨(v, rnk), hmem, by simp⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨q, hq⟩
  have hqm := List.mem_of_find?_eq_some hq
  have hq2' : (q.2 == rnk) = true := List.find?_some (p := fun p : ExpV r k × ℕ => p.2 == rnk) hq
  have hq2 : q.2 = rnk := beq_iff_eq.mp hq2'
  have hnd : (coreSpec r k u).Nodup := List.Nodup.of_map Prod.snd hs.snd_nodup
  have hpair : q = (v, rnk) :=
    ((List.nodup_map_iff_inj_on hnd).mp hs.snd_nodup) q hqm (v, rnk) hmem hq2
  rw [hq, hpair]

private theorem corePrefix_getElem {r k : ℕ} (u : ExpV r k) (pos : ℕ)
    (hpos : pos < coreSu r k u - 1) :
    (corePrefix r k u)[pos]'(by simp [corePrefix, hpos]) =
      match (coreSpec r k u).find? (fun p => p.2 == pos + 1) with
      | some (v, _) => v
      | none => padOfNat r k (gapCount r k u pos) := by
  simp [corePrefix]

theorem corePrefix_nodup {r k : ℕ} {u : ExpV r k} (hs : ValidSpec r k u) :
    (corePrefix r k u).Nodup := by
  unfold corePrefix
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb heq
  rw [List.mem_range] at ha hb
  cases hfa : (coreSpec r k u).find? (fun p => p.2 == a + 1) with
  | some pa =>
    cases hfb : (coreSpec r k u).find? (fun p => p.2 == b + 1) with
    | some pb =>
      rw [hfa, hfb] at heq; dsimp only at heq
      have hma := List.mem_of_find?_eq_some hfa
      have hmb := List.mem_of_find?_eq_some hfb
      have ha2' : (pa.2 == a + 1) = true := List.find?_some (p := fun p : ExpV r k × ℕ => p.2 == a + 1) hfa
      have hb2' : (pb.2 == b + 1) = true := List.find?_some (p := fun p : ExpV r k × ℕ => p.2 == b + 1) hfb
      have ha2 : pa.2 = a + 1 := beq_iff_eq.mp ha2'
      have hb2 : pb.2 = b + 1 := beq_iff_eq.mp hb2'
      have hnd : (coreSpec r k u).Nodup := List.Nodup.of_map Prod.fst hs.fst_nodup
      have hp : pa = pb :=
        ((List.nodup_map_iff_inj_on hnd).mp hs.fst_nodup) pa hma pb hmb heq
      rw [hp] at ha2; omega
    | none =>
      rw [hfa, hfb] at heq; dsimp only at heq
      have hnp := (hs.mem_core pa (List.mem_of_find?_eq_some hfa)).1
      rw [heq] at hnp; simp [padOfNat, isPad] at hnp
  | none =>
    cases hfb : (coreSpec r k u).find? (fun p => p.2 == b + 1) with
    | some pb =>
      rw [hfa, hfb] at heq; dsimp only at heq
      have hnp := (hs.mem_core pb (List.mem_of_find?_eq_some hfb)).1
      rw [← heq] at hnp; simp [padOfNat, isPad] at hnp
    | none =>
      rw [hfa, hfb] at heq; dsimp only at heq
      have hsu := hs.su_le
      have hga : gapCount r k u a < 4 * k + 2 := lt_of_le_of_lt (gapCount_le r k u a) (by omega)
      have hgb : gapCount r k u b < 4 * k + 2 := lt_of_le_of_lt (gapCount_le r k u b) (by omega)
      have hge := padOfNat_inj hga hgb heq
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hna : (!((coreSpec r k u).any fun p => p.2 == a + 1)) = true := by
          simp only [Bool.not_eq_true', List.any_eq_false]
          intro p hp; exact List.find?_eq_none.mp hfa p hp
        have := gapCount_lt_of_lt hlt hna; omega
      · rfl
      · have hnb : (!((coreSpec r k u).any fun p => p.2 == b + 1)) = true := by
          simp only [Bool.not_eq_true', List.any_eq_false]
          intro p hp; exact List.find?_eq_none.mp hfb p hp
        have := gapCount_lt_of_lt hgt hnb; omega

theorem not_mem_corePrefix_self {r k : ℕ} {u : ExpV r k} (hs : ValidSpec r k u) :
    u ∉ corePrefix r k u := by
  intro hmem
  unfold corePrefix at hmem
  rcases List.mem_map.mp hmem with ⟨pos, _, heq⟩
  cases hf : (coreSpec r k u).find? (fun p => p.2 == pos + 1) with
  | some p =>
    rw [hf] at heq; dsimp only at heq
    exact (hs.mem_core p (List.mem_of_find?_eq_some hf)).2.1 heq
  | none =>
    rw [hf] at heq; dsimp only at heq
    have := hs.not_pad; rw [← heq] at this; simp [padOfNat, isPad] at this

theorem expPref_eq_of_not_pad {r k : ℕ} {u : ExpV r k} (hu : isPad u = false) :
    expPref r k u = corePrefix r k u ++ (allVerts r k).filter (fun w => w ≠ u ∧ w ∉ corePrefix r k u) := by
  cases u with
  | pad _ _ => simp [isPad] at hu
  | b0 _ | up _ _ | top _ => rfl

theorem expPref_nodup (r k : ℕ) (hk : 2 ≤ k) (u : ExpV r k) : (expPref r k u).Nodup := by
  by_cases hp : isPad u = true
  · cases u with
    | pad j b =>
      simp only [expPref, List.nodup_cons, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2.2 rfl, (allVerts_nodup r k).filter _⟩
    | b0 _ | up _ _ | top _ => simp [isPad] at hp
  · have hu : isPad u = false := by cases h : isPad u <;> simp_all
    have hs := validSpec_core r k hk u hu
    rw [expPref_eq_of_not_pad hu]
    refine List.nodup_append.mpr ⟨corePrefix_nodup hs, (allVerts_nodup r k).filter _, ?_⟩
    intro x hx y hy hxy; subst hxy
    simp only [List.mem_filter, decide_eq_true_eq] at hy
    exact hy.2.2 hx

theorem expPref_irrefl (r k : ℕ) (hk : 2 ≤ k) (u : ExpV r k) : u ∉ expPref r k u := by
  by_cases hp : isPad u = true
  · cases u with
    | pad j b =>
      simp only [expPref, List.mem_cons, List.mem_filter, decide_eq_true_eq, not_or]
      refine ⟨fun h => (by injection h with _ hb; cases b <;> cases hb), fun h => h.2.1 rfl⟩
    | b0 _ | up _ _ | top _ => simp [isPad] at hp
  · have hu : isPad u = false := by cases h : isPad u <;> simp_all
    have hs := validSpec_core r k hk u hu
    rw [expPref_eq_of_not_pad hu]
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, not_or]
    exact ⟨not_mem_corePrefix_self hs, fun h => h.2.1 rfl⟩

theorem expPref_complete (r k : ℕ) (u v : ExpV r k) (hne : v ≠ u) : v ∈ expPref r k u := by
  by_cases hp : isPad u = true
  · cases u with
    | pad j b =>
      simp only [expPref, List.mem_cons, List.mem_filter, decide_eq_true_eq]
      by_cases h : v = .pad j (!b)
      · exact Or.inl h
      · exact Or.inr ⟨mem_allVerts r k v, ⟨hne, h⟩⟩
    | b0 _ | up _ _ | top _ => simp [isPad] at hp
  · have hu : isPad u = false := by cases h : isPad u <;> simp_all
    rw [expPref_eq_of_not_pad hu]
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    by_cases h : v ∈ corePrefix r k u
    · exact Or.inl h
    · exact Or.inr ⟨mem_allVerts r k v, ⟨hne, h⟩⟩

/-- Generic exact rank theorem: every `(v, rnk) ∈ coreSpec r k u` has rank `rnk`. -/
theorem expRank_of_mem_coreSpec {r k : ℕ} (hk : 2 ≤ k) {u v : ExpV r k} {rnk : ℕ}
    (hu : isPad u = false) (hmem : (v, rnk) ∈ coreSpec r k u) :
    listRank (expPref r k) u v = rnk := by
  have hs := validSpec_core r k hk u hu
  have ⟨_, hne, hr1, hr2⟩ := hs.mem_core (v, rnk) hmem
  have hpos : rnk - 1 < coreSu r k u - 1 := by omega
  have hget : (corePrefix r k u)[rnk - 1]'(by simp [corePrefix, hpos]) = v := by
    rw [corePrefix_getElem u (rnk - 1) hpos]
    have hf := find_eq_some_of_mem hs hmem
    have hadd : rnk - 1 + 1 = rnk := by omega
    simp only [hadd, hf]
  have hv_pre : v ∈ corePrefix r k u := hget ▸ List.getElem_mem (by simp [corePrefix, hpos])
  have hv_pref : v ∈ expPref r k u := by
    rw [expPref_eq_of_not_pad hu]; exact List.mem_append_left _ hv_pre
  rw [listRank_of_mem (expPref r k) (expPref_irrefl r k hk) hv_pref, expPref_eq_of_not_pad hu,
      idxOf_append_left hv_pre]
  have hidx : (corePrefix r k u).idxOf v = rnk - 1 := by
    have hnd := corePrefix_nodup hs
    have hlt : (corePrefix r k u).idxOf v < (corePrefix r k u).length :=
      List.idxOf_lt_length_iff.mpr hv_pre
    have hg : (corePrefix r k u)[(corePrefix r k u).idxOf v]'hlt =
        (corePrefix r k u)[rnk - 1]'(by simp [corePrefix, hpos]) := by
      rw [List.getElem_idxOf hlt, hget]
    exact (List.Nodup.getElem_inj_iff hnd).mp hg
  omega

/-- Generic lower bound: every non-pad vertex outside `coreSpec r k u` has rank `≥ coreSu r k u`. -/
theorem expRank_ge_coreSu {r k : ℕ} (hk : 2 ≤ k) {u v : ExpV r k}
    (hu : isPad u = false) (hv : isPad v = false) (hnot : v ∉ (coreSpec r k u).map Prod.fst) :
    coreSu r k u ≤ listRank (expPref r k) u v := by
  have hs := validSpec_core r k hk u hu
  have hsu1 : 1 ≤ coreSu r k u := by
    cases u with
    | pad _ _ => simp [isPad] at hu
    | b0 n => cases n <;> (simp [coreSu]; try split_ifs <;> omega)
    | up i n => cases n <;> (simp [coreSu]; try split_ifs <;> omega)
    | top n => cases n <;> simp [coreSu]
  have hv_not : v ∉ corePrefix r k u := by
    intro hmem
    unfold corePrefix at hmem
    rcases List.mem_map.mp hmem with ⟨pos, _, heq⟩
    cases hf : (coreSpec r k u).find? (fun p => p.2 == pos + 1) with
    | some p =>
      rw [hf] at heq; dsimp only at heq
      exact hnot (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hf, heq⟩)
    | none =>
      rw [hf] at heq; dsimp only at heq
      rw [← heq] at hv; simp [padOfNat, isPad] at hv
  by_cases heq : v = u
  · subst heq
    rw [listRank_self, expPref_eq_of_not_pad hu, List.length_append]
    have hlen : (corePrefix r k v).length = coreSu r k v - 1 := by simp [corePrefix]
    omega
  · have hmem : v ∈ expPref r k u := expPref_complete r k u v heq
    rw [listRank_of_mem (expPref r k) (expPref_irrefl r k hk) hmem, expPref_eq_of_not_pad hu]
    have hge := le_idxOf_of_notMem_left (l₂ := (allVerts r k).filter (fun w => w ≠ u ∧ w ∉ corePrefix r k u)) hv_not
    have hlen : (corePrefix r k u).length = coreSu r k u - 1 := by simp [corePrefix]
    omega

/-- Every padding vertex ranks its mate at rank 1. -/
theorem expRank_pad_mate {r k : ℕ} (hk : 2 ≤ k) (j : Fin (2 * k + 1)) (b : Bool) :
    listRank (expPref r k) (.pad j b) (.pad j (!b)) = 1 := by
  have hmem : ExpV.pad (r := r) j (!b) ∈ expPref r k (.pad j b) := by simp [expPref]
  rw [listRank_of_mem (expPref r k) (expPref_irrefl r k hk) hmem]
  simp [expPref]

/-! ### Core-edge symmetry, static no-double-divorce, single-active step, and frozen (tb, td) -/

/-- `CoreAdj r k u v` means `v` is a core neighbor of `u` (ranked `< coreSu r k u`). -/
def CoreAdj (r k : ℕ) (u v : ExpV r k) : Prop :=
  v ∈ (coreSpec r k u).map Prod.fst

/-- Static no-double-divorce property: for every `(v, ru) ∈ coreSpec r k u`, `u` is in `coreSpec r k v`
at some rank `rv` with `coreSu r k u < ru + 2 * k` or `coreSu r k v < rv + 2 * k`. -/
theorem coreSpec_symm_and_no_dd {r k : ℕ} (hk : 2 ≤ k) {u v : ExpV r k} {ru : ℕ}
    (hmem : (v, ru) ∈ coreSpec r k u) :
    ∃ rv, (u, rv) ∈ coreSpec r k v ∧ (coreSu r k u < ru + 2 * k ∨ coreSu r k v < rv + 2 * k) := by
  cases u with
  | pad _ _ => simp [coreSpec] at hmem
  | b0 n =>
    cases n <;> simp only [coreSpec, List.mem_cons, List.not_mem_nil, or_false] at hmem
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2 * k + 1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2 * k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2 * k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨3 * k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · unfold nextL; split_ifs with h
        · exact ⟨1, by simp [coreSpec, prevU], Or.inl (by simp [coreSu]; omega)⟩
        · exact ⟨1, by simp [coreSpec, lastU, h], Or.inl (by simp [coreSu]; omega)⟩
    · split_ifs at hmem with h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨2 * k + 1, by simp [coreSpec, prevV], Or.inr (by simp [coreSu]; omega)⟩
        · exact ⟨2 * k + 1, by simp [coreSpec, prevV], Or.inr (by simp [coreSu]; omega)⟩
        · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu, h]; omega)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨k + 2, by simp [coreSpec, lastV, h], Or.inr (by simp [coreSu]; omega)⟩
        · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu, h]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases h : 0 < r
        · exact ⟨k + 2, by simp [coreSpec, h], Or.inr (by simp [coreSu, h]; omega)⟩
        · exact ⟨k + 1, by simp [coreSpec, h], Or.inr (by simp [coreSu, h]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
  | up i n =>
    cases n <;> simp only [coreSpec, List.mem_cons, List.not_mem_nil, or_false] at hmem
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · unfold prevU; split_ifs with h
        · exact ⟨k + 1, by simp [coreSpec, nextL, show i.val - 1 + 1 < r by omega, show (⟨i.val - 1 + 1, by omega⟩ : Fin r) = i from Fin.ext (by dsimp; omega)], Or.inr (by simp [coreSu]; omega)⟩
        · exact ⟨k + 1, by simp [coreSpec, nextL, show 0 < r by omega, show (⟨0, by omega⟩ : Fin r) = i from Fin.ext (by dsimp; omega)], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨k + 2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · unfold prevV; split_ifs with h
        · exact ⟨1, by simp [coreSpec, show i.val - 1 + 1 < r by omega, show (⟨i.val - 1 + 1, by omega⟩ : Fin r) = i from Fin.ext (by dsimp; omega)], Or.inl (by simp [coreSu]; omega)⟩
        · exact ⟨1, by simp [coreSpec, show 0 < r by omega, show (⟨0, by omega⟩ : Fin r) = i from Fin.ext (by dsimp; omega)], Or.inl (by simp [coreSu]; omega)⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨2 * k + 2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · unfold prevV; split_ifs with h
        · exact ⟨2, by simp [coreSpec, show i.val - 1 + 1 < r by omega, show (⟨i.val - 1 + 1, by omega⟩ : Fin r) = i from Fin.ext (by dsimp; omega)], Or.inl (by simp [coreSu]; omega)⟩
        · exact ⟨2, by simp [coreSpec, show 0 < r by omega, show (⟨0, by omega⟩ : Fin r) = i from Fin.ext (by dsimp; omega)], Or.inl (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2 * k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2 * k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · unfold nextL; split_ifs with h
        · exact ⟨1, by simp [coreSpec, prevU, show 0 < i.val + 1 by omega], Or.inl (by simp [coreSu]; omega)⟩
        · exact ⟨1, by simp [coreSpec, lastU, show 0 < r by omega, show (⟨r - 1, by omega⟩ : Fin r) = i from Fin.ext (by dsimp; omega)], Or.inl (by simp [coreSu]; omega)⟩
    · split_ifs at hmem with h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨2 * k + 1, by simp [coreSpec, prevV, show 0 < i.val + 1 by omega], Or.inr (by simp [coreSu]; omega)⟩
        · exact ⟨2 * k + 1, by simp [coreSpec, prevV, show 0 < i.val + 1 by omega], Or.inr (by simp [coreSu]; omega)⟩
        · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu, h]; omega)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨k + 2, by simp [coreSpec, lastV, show 0 < r by omega, show (⟨r - 1, by omega⟩ : Fin r) = i from Fin.ext (by dsimp; omega)], Or.inr (by simp [coreSu]; omega)⟩
        · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu, h]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases h : i.val + 1 < r
        · exact ⟨k + 2, by simp [coreSpec, h], Or.inr (by simp [coreSu, h]; omega)⟩
        · exact ⟨k + 1, by simp [coreSpec, h], Or.inr (by simp [coreSu, h]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2 * k + 2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨2, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
  | top n =>
    cases n <;> simp only [coreSpec, List.mem_cons, List.not_mem_nil, or_false] at hmem
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · unfold lastU; split_ifs with h
        · exact ⟨k + 1, by simp [coreSpec, nextL, show ¬ (r - 1 + 1 < r) by omega], Or.inr (by simp [coreSu]; omega)⟩
        · exact ⟨k + 1, by simp [coreSpec, nextL, h], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · unfold lastV; split_ifs with h
        · exact ⟨1, by simp [coreSpec, show ¬ (r - 1 + 1 < r) by omega], Or.inl (by simp [coreSu]; omega)⟩
        · exact ⟨1, by simp [coreSpec, h], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 2, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k + 1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
      · exact ⟨2, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨2 * k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩
      · exact ⟨1, by simp [coreSpec], Or.inl (by simp [coreSu]; omega)⟩
    · rcases hmem with ⟨rfl, rfl⟩
      exact ⟨k + 1, by simp [coreSpec], Or.inr (by simp [coreSu]; omega)⟩

/-- Complete graph profile `P(r + 1, k)` on `⊤ : SimpleGraph (ExpV r k)`. -/
def expProfile (r k : ℕ) (hk : 2 ≤ k) : GraphProfile (⊤ : SimpleGraph (ExpV r k)) :=
  completeListProfile (expPref r k) (expPref_nodup r k hk) (expPref_irrefl r k hk)
    (expPref_complete r k)

/-- Static no-double-divorce + core-edge single-active lemma: if padding pairs are matched, every
matched core vertex has a core neighbor, and `τ` is the unique single core vertex, then every
`k`-blocking pair contains `τ` and is a core edge. -/
theorem single_active_blocking {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)} {τ a b : ExpV r k}
    (hpad : ∀ (j : Fin (2 * k + 1)) (c : Bool), μ.val (.pad j c) = .pad j (!c))
    (hcore : ∀ u, isPad u = false → μ.val u ≠ u → CoreAdj r k u (μ.val u))
    (hsing : ∀ u, μ.val u = u → u = τ)
    (hblk : IsKBlockingPair ⊤ (expProfile r k hk).rank k μ a b) :
    (a = τ ∧ CoreAdj r k τ b ∧
      listRank (expPref r k) b τ + k ≤ listRank (expPref r k) b (μ.val b)) ∨
    (b = τ ∧ CoreAdj r k τ a ∧
      listRank (expPref r k) a τ + k ≤ listRank (expPref r k) a (μ.val a)) := by
  rcases hblk with ⟨hab, hneq, hra, hrb⟩
  simp only [expProfile, completeListProfile_rank] at hra hrb
  have hnp : ∀ u v, isPad u = true → ¬ (listRank (expPref r k) u v + k ≤ listRank (expPref r k) u (μ.val u)) := by
    intro u v hu hle
    cases u with
    | pad j c =>
      rw [hpad j c, expRank_pad_mate hk j c] at hle
      have hpos : 1 ≤ listRank (expPref r k) (.pad j c) v := by
        by_cases hv : v = .pad j c
        · subst hv; rw [listRank_self]; omega
        · rw [listRank_of_mem _ (expPref_irrefl r k hk) (expPref_complete r k _ v hv)]; omega
      omega
    | b0 _ | up _ _ | top _ => simp [isPad] at hu
  have ha_core : isPad a = false := by cases h : isPad a; rfl; exact absurd hra (hnp a b h)
  have hb_core : isPad b = false := by cases h : isPad b; rfl; exact absurd hrb (hnp b a h)
  have hma_lt : ∀ u, isPad u = false → μ.val u ≠ u → listRank (expPref r k) u (μ.val u) + k ≤ coreSu r k u := by
    intro u hu hmu
    rcases List.mem_map.mp (hcore u hu hmu) with ⟨⟨w, rw_⟩, hmw, hw⟩
    dsimp only at hw; subst hw
    rw [expRank_of_mem_coreSpec hk hu hmw]
    exact ((validSpec_core r k hk u hu).mem_core (μ.val u, rw_) hmw).2.2.2
  have h_not_both : ¬ (μ.val a ≠ a ∧ μ.val b ≠ b) := by
    rintro ⟨hma, hmb⟩
    have hlt_a := hma_lt a ha_core hma
    have hlt_b := hma_lt b hb_core hmb
    have hab_c : CoreAdj r k a b := by
      by_contra hnot
      have hge := expRank_ge_coreSu hk ha_core hb_core hnot; omega
    rcases List.mem_map.mp hab_c with ⟨⟨w, ra⟩, hma', hw⟩
    dsimp only at hw; subst hw
    rcases coreSpec_symm_and_no_dd hk hma' with ⟨rb, hmb', hndd⟩
    rw [expRank_of_mem_coreSpec hk ha_core hma'] at hra
    rw [expRank_of_mem_coreSpec hk hb_core hmb'] at hrb
    omega
  by_cases hsa : μ.val a = a
  · have haτ : a = τ := hsing a hsa; subst haτ
    have hmb : μ.val b ≠ b := fun hsb => hab (hsing b hsb).symm
    have hlt_b := hma_lt b hb_core hmb
    have hba_c : CoreAdj r k b a := by
      by_contra hnot; have := expRank_ge_coreSu hk hb_core ha_core hnot; omega
    rcases List.mem_map.mp hba_c with ⟨⟨w, rb⟩, hmb', hw⟩
    dsimp only at hw; subst hw
    rcases coreSpec_symm_and_no_dd hk hmb' with ⟨ra, hma', _⟩
    exact Or.inl ⟨rfl, List.mem_map.mpr ⟨(b, ra), hma', rfl⟩, hrb⟩
  · have hsb : μ.val b = b := by by_contra hmb; exact h_not_both ⟨hsa, hmb⟩
    have hbτ : b = τ := hsing b hsb; subst hbτ
    have hlt_a := hma_lt a ha_core hsa
    have hab_c : CoreAdj r k a b := by
      by_contra hnot; have := expRank_ge_coreSu hk ha_core hb_core hnot; omega
    rcases List.mem_map.mp hab_c with ⟨⟨w, ra⟩, hma', hw⟩
    dsimp only at hw; subst hw
    rcases coreSpec_symm_and_no_dd hk hma' with ⟨rb, hmb', _⟩
    exact Or.inr ⟨rfl, List.mem_map.mpr ⟨(a, rb), hmb', rfl⟩, hra⟩

/-- Once `(tb, td)` is matched, it is permanently frozen under all `k`-blocking steps. -/
theorem frozen_tb_td {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ')
    (htb : μ.val (.top .tb) = .top .td) : μ'.val (.top .tb) = .top .td := by
  have htd : μ.val (.top .td) = .top .tb := by rw [← htb, μ.2]
  have hno : ∀ u v, u = .top .tb ∨ u = .top .td →
      ¬ IsKBlockingPair ⊤ (expProfile r k hk).rank k μ u v := by
    intro u v hu ⟨huv, _, hru, _⟩
    simp only [expProfile, completeListProfile_rank] at hru
    have hpos : 1 ≤ listRank (expPref r k) u v := by
      rw [listRank_of_mem _ (expPref_irrefl r k hk) (expPref_complete r k u v huv.symm)]; omega
    rcases hu with rfl | rfl
    · rw [htb, expRank_of_mem_coreSpec hk (u := .top .tb) (v := .top .td) (rnk := 2) rfl (by simp [coreSpec])] at hru; omega
    · rw [htd, expRank_of_mem_coreSpec hk (u := .top .td) (v := .top .tb) (rnk := 2) rfl (by simp [coreSpec])] at hru; omega
  rcases hstep with ⟨_, a, b, hb, rfl⟩
  have ha1 : .top .tb ≠ a := fun h => hno a b (Or.inl h.symm) hb
  have hb1 : .top .tb ≠ b := fun h => hno b a (Or.inl h.symm)
    ⟨hb.1.symm, fun heq => hb.2.1 (by rw [← heq, μ.2]), hb.2.2.2, hb.2.2.1⟩
  have hma : .top .tb ≠ μ.val a := fun h => by
    have ha' : a = .top .td := by have := congrArg μ.val h; rw [htb, μ.2] at this; exact this.symm
    exact hno a b (Or.inr ha') hb
  have hmb : .top .tb ≠ μ.val b := fun h => by
    have hb' : b = .top .td := by have := congrArg μ.val h; rw [htb, μ.2] at this; exact this.symm
    exact hno b a (Or.inr hb')
      ⟨hb.1.symm, fun heq => hb.2.1 (by rw [← heq, μ.2]), hb.2.2.2, hb.2.2.1⟩
  rw [blockingMove_apply_other μ _ _ ha1 hb1 hma hmb, htb]


/-! ### Single-step helpers and unified local-state predicates -/

private theorem isAcceptable_top {α : Type*} (μ : Matching α) : IsAcceptable (⊤ : SimpleGraph α) μ := by
  intro x
  by_cases h : μ.val x = x
  · exact Or.inl h
  · exact Or.inr (Ne.symm h)

private theorem blockingMove_symm {α : Type*} [DecidableEq α] (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2])) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change blockingMoveFun μ i j x = blockingMoveFun μ j i x
  unfold blockingMoveFun
  by_cases hxi : x = i
  · subst hxi; simp [hij]
  by_cases hxj : x = j
  · subst hxj; simp [hij.symm]
  simp [hxi, hxj, or_comm]

private theorem blockingMove_apply_old_right {α : Type*} [DecidableEq α] (μ : Matching α)
    {a b c : α} (hij : a ≠ b) (hneq : μ.val a ≠ b) (ha : μ.val a = a) (hb : μ.val b = c)
    (hbc : b ≠ c) : (blockingMove μ hij hneq).val c = c := by
  have hac : c ≠ a := fun h => hij (by have := congrArg μ.val (hb.trans h); rw [μ.2, ha] at this; exact this.symm)
  simp [blockingMove, blockingMoveFun, hac, hbc.symm, hb]

/-- Construct a single `k`-blocking step from a core edge `(a, b)` where `a` is single and `b`
is matched to `c`, with `rank_b(a) + k ≤ rank_b(c)`. -/
private theorem kStep_of_core_single {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {a b c : ExpV r k} {ra rb rc : ℕ}
    (ha_pad : isPad a = false) (hb_pad : isPad b = false)
    (ha : μ.val a = a) (hb : μ.val b = c)
    (hma : (b, ra) ∈ coreSpec r k a)
    (hmb : (a, rb) ∈ coreSpec r k b) (hmc : (c, rc) ∈ coreSpec r k b)
    (hr : rb + k ≤ rc) :
    ∃ μ', KBlockingStep ⊤ (expProfile r k hk).rank k μ μ' ∧
      μ'.val a = b ∧ μ'.val b = a ∧ μ'.val c = c ∧
      (∀ x, x ≠ a → x ≠ b → x ≠ c → μ'.val x = μ.val x) := by
  have vsa := validSpec_core r k hk a ha_pad
  have vsb := validSpec_core r k hk b hb_pad
  have hab : a ≠ b := (vsa.mem_core (b, ra) hma).2.1.symm
  have hbc : b ≠ c := (vsb.mem_core (c, rc) hmc).2.1.symm
  have hneq : μ.val a ≠ b := by rw [ha]; exact hab
  have hnot_self : ¬ CoreAdj r k a a := by
    intro h
    rcases List.mem_map.mp h with ⟨⟨w, rw_⟩, hmw, hw⟩
    dsimp only at hw; subst w
    exact (vsa.mem_core (a, rw_) hmw).2.1 rfl
  have hra_le : listRank (expPref r k) a b + k ≤ listRank (expPref r k) a (μ.val a) := by
    rw [ha, expRank_of_mem_coreSpec hk ha_pad hma]
    have h1 := (vsa.mem_core (b, ra) hma).2.2.2
    have h2 := expRank_ge_coreSu hk ha_pad ha_pad hnot_self
    omega
  have hrb_le : listRank (expPref r k) b a + k ≤ listRank (expPref r k) b (μ.val b) := by
    rw [hb, expRank_of_mem_coreSpec hk hb_pad hmb, expRank_of_mem_coreSpec hk hb_pad hmc]
    exact hr
  have hblk : IsKBlockingPair ⊤ (expProfile r k hk).rank k μ a b := by
    refine ⟨hab, hneq, ?_, ?_⟩ <;> simp only [expProfile, completeListProfile_rank]
    · exact hra_le
    · exact hrb_le
  refine ⟨blockingMove μ hab hneq, ⟨isAcceptable_top μ, a, b, hblk, rfl⟩,
    blockingMove_apply_left μ hab hneq, blockingMove_apply_right μ hab hneq,
    blockingMove_apply_old_right μ hab hneq ha hb hbc, ?_⟩
  intro x hxa hxb hxc
  exact blockingMove_apply_other μ hab hneq hxa hxb (by rw [ha]; exact hxa) (by rw [hb]; exact hxc)

/-- Converse step characterization: any `k`-blocking step from a pad-frozen, core-matched matching
with unique single vertex `τ` pairs `τ` with a core neighbor `b` that improves by at least `k`. -/
private theorem kStep_single_core_spec {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)} {τ : ExpV r k}
    (hpad : ∀ (j : Fin (2 * k + 1)) (c : Bool), μ.val (.pad j c) = .pad j (!c))
    (hcore : ∀ u, isPad u = false → μ.val u ≠ u → CoreAdj r k u (μ.val u))
    (hsing : ∀ u, μ.val u = u → u = τ)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    ∃ (b : ExpV r k) (hτb : τ ≠ b) (hneq : μ.val τ ≠ b),
      CoreAdj r k τ b ∧
      listRank (expPref r k) b τ + k ≤ listRank (expPref r k) b (μ.val b) ∧
      μ' = blockingMove μ hτb hneq := by
  rcases hstep with ⟨_, a, b, hb, rfl⟩
  rcases single_active_blocking hk hpad hcore hsing hb with
    ⟨rfl, hc, hr⟩ | ⟨rfl, hc, hr⟩
  · exact ⟨b, hb.1, hb.2.1, hc, hr, rfl⟩
  · have hneq' : μ.val b ≠ a := fun h => hb.2.1 (by rw [← h, μ.2])
    exact ⟨a, hb.1.symm, hneq', hc, hr, blockingMove_symm μ hb.1 hb.2.1⟩

/-! ### Unified bit-level vertex accessors -/

def bitL  (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .L else .b0 .t0
def bitX0 (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .x0 else .b0 .x0
def bitX1 (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .x1 else .b0 .x1
def bitX2 (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .x2 else .b0 .x2
def bitX3 (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .x3 else .b0 .x3
def bitX4 (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .x4 else .b0 .x4
def bitX5 (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .x5 else .b0 .x5
def bitU  (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .u else .b0 .u
def bitV  (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .v else .b0 .v
def bitW  (r k : ℕ) (p : Fin (r + 1)) : ExpV r k :=
  if h : 0 < p.val then .up ⟨p.val - 1, by omega⟩ .w else .b0 .w

def bitNextL (r k : ℕ) (p : Fin (r + 1)) : ExpV r k := nextL r k p.val

/-- Level index of any core vertex: `0..r` for bits `B_0..B_r`, `r + 1` for `Top`, `r + 2` for padding. -/
def vLevel {r k : ℕ} : ExpV r k → ℕ
  | .b0 _     => 0
  | .up i _   => i.val + 1
  | .top _    => r + 1
  | .pad _ _  => r + 2

theorem vLevel_bitL  {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitL  r k p) = p.val := by unfold bitL; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitX0 {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitX0 r k p) = p.val := by unfold bitX0; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitX1 {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitX1 r k p) = p.val := by unfold bitX1; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitX2 {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitX2 r k p) = p.val := by unfold bitX2; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitX3 {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitX3 r k p) = p.val := by unfold bitX3; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitX4 {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitX4 r k p) = p.val := by unfold bitX4; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitX5 {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitX5 r k p) = p.val := by unfold bitX5; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitU  {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitU  r k p) = p.val := by unfold bitU; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitV  {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitV  r k p) = p.val := by unfold bitV; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitW  {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitW  r k p) = p.val := by unfold bitW; split_ifs <;> simp [vLevel] <;> omega
theorem vLevel_bitNextL {r k : ℕ} (p : Fin (r + 1)) : vLevel (bitNextL r k p) = p.val + 1 := by
  unfold bitNextL nextL; split_ifs <;> (simp [vLevel]; try omega)

private theorem prevU_eq_bitU {r k : ℕ} (i : Fin r) : prevU r k i = bitU r k ⟨i.val, by omega⟩ := by
  unfold prevU bitU; rfl

private theorem prevV_eq_bitV {r k : ℕ} (i : Fin r) : prevV r k i = bitV r k ⟨i.val, by omega⟩ := by
  unfold prevV bitV; rfl

private theorem lastU_eq_bitU {r k : ℕ} : lastU r k = bitU r k (Fin.last r) := by
  unfold lastU bitU; rfl

private theorem lastV_eq_bitV {r k : ℕ} : lastV r k = bitV r k (Fin.last r) := by
  unfold lastV bitV; rfl

private theorem bitNextL_eq_bitL {r k : ℕ} (p : Fin (r + 1)) (h : p.val < r) :
    bitNextL r k p = bitL r k ⟨p.val + 1, by omega⟩ := by
  unfold bitNextL nextL bitL; simp [h]

private theorem bitNextL_last {r k : ℕ} : bitNextL r k (Fin.last r) = .top .Lt := by
  unfold bitNextL nextL; simp

/-- Padding frozen predicate: every dummy pair `(D_{2j}, D_{2j+1})` is matched. -/
def PadFrozen {r k : ℕ} (μ : Matching (ExpV r k)) : Prop :=
  ∀ (j : Fin (2 * k + 1)) (c : Bool), μ.val (.pad j c) = .pad j (!c)

/-- Upper-bit 4-vertex cycle-block vertices at rest (`Td — Ta`, `Tb — Tc`) for `p > 0`. -/
def TrapRest {r k : ℕ} (μ : Matching (ExpV r k)) (p : Fin (r + 1)) : Prop :=
  ∀ h : 0 < p.val,
    let i : Fin r := ⟨p.val - 1, by omega⟩
    μ.val (.up i .Td) = .up i .Ta ∧ μ.val (.up i .Tb) = .up i .Tc

/-- Local states of a bit gadget `B_p` (`p : Fin (r + 1)`) outside `DeadCycle`. -/
inductive BitState : Type
  | M0 | M1
  | ActL_M0 | ActL_M1 | Act_x0_Flip | Act_x4 | Act_x2_Up | Act_x1_N
  | Ret2 | Act_x1_C | Ret3 | Act_x2_Ret3
  | CallN | Act_w_N | Act_x0_UnwN | Act_u_N | UnwN | Act_v_N | Act_x5_N | Act_x3_N
  | CallC | Act_w_C | Act_x0_UnwC | Act_u_C | UnwC | Act_v_C | Act_x5_C | Act_x3_C
  deriving DecidableEq

/-- Local states of the `Top` gadget. -/
inductive TopState : Type
  | S0 | ActLt_0 | Act_tb | RetTop | Act_ta | Act_td | S1 | ActLt_1 | Act_tc | FIN
  deriving DecidableEq

/-- Whether `bitV r k p` is matched to a valid upper return target (`x2_{p+1}`, `x3_{p+1}`, or `tb`). -/
def BitVRet {r k : ℕ} (μ : Matching (ExpV r k)) (p : Fin (r + 1)) : Prop :=
  if h : p.val < r then
    μ.val (bitV r k p) = bitX2 r k ⟨p.val + 1, by omega⟩ ∨
    μ.val (bitV r k p) = bitX3 r k ⟨p.val + 1, by omega⟩
  else μ.val (bitV r k p) = .top .tb

/-- Local edge predicate for bit `p : Fin (r + 1)` in state `s : BitState`.
Every equation evaluates `μ.val` only on vertices of level `p.val`. -/
def BitAt {r k : ℕ} (μ : Matching (ExpV r k)) (p : Fin (r + 1)) (s : BitState) : Prop :=
  let L  := bitL r k p;  let x0 := bitX0 r k p; let x1 := bitX1 r k p
  let x2 := bitX2 r k p; let x3 := bitX3 r k p; let x4 := bitX4 r k p
  let x5 := bitX5 r k p; let u  := bitU r k p;  let v  := bitV r k p
  let w  := bitW r k p;  let nL := bitNextL r k p
  let Lrest : Prop := ∃ h : 0 < p.val, μ.val L = bitU r k ⟨p.val - 1, by omega⟩
  let x2pV  : Prop := ∃ h : 0 < p.val, μ.val x2 = bitV r k ⟨p.val - 1, by omega⟩
  let x3pV  : Prop := ∃ h : 0 < p.val, μ.val x3 = bitV r k ⟨p.val - 1, by omega⟩
  TrapRest μ p ∧
  match s with
  | .M0          => Lrest ∧ μ.val x0 = x1 ∧ μ.val x2 = x3 ∧ μ.val x4 = x5 ∧ μ.val u = nL ∧ μ.val v = w
  | .M1          => Lrest ∧ μ.val x0 = x5 ∧ μ.val x1 = x2 ∧ μ.val x3 = x4 ∧ μ.val u = nL ∧ μ.val v = w
  | .ActL_M0     => μ.val L = L ∧ μ.val x0 = x1 ∧ μ.val x2 = x3 ∧ μ.val x4 = x5 ∧ μ.val u = nL ∧ μ.val v = w
  | .ActL_M1     => μ.val L = L ∧ μ.val x0 = x5 ∧ μ.val x1 = x2 ∧ μ.val x3 = x4 ∧ μ.val u = nL ∧ μ.val v = w
  | .Act_x0_Flip => μ.val L = x1 ∧ μ.val x0 = x0 ∧ μ.val x2 = x3 ∧ μ.val x4 = x5 ∧ μ.val u = nL ∧ μ.val v = w
  | .Act_x4      => μ.val L = x1 ∧ μ.val x0 = x5 ∧ μ.val x2 = x3 ∧ μ.val x4 = x4 ∧ μ.val u = nL ∧ μ.val v = w
  | .Act_x2_Up   => μ.val L = x1 ∧ μ.val x0 = x5 ∧ μ.val x2 = x2 ∧ μ.val x3 = x4 ∧ μ.val u = nL ∧ μ.val v = w
  | .Ret2        => μ.val L = x1 ∧ μ.val x0 = x5 ∧ x2pV ∧ μ.val x3 = x4 ∧ μ.val u = nL ∧ μ.val v = w
  | .Act_x1_N    => μ.val L = x2 ∧ μ.val x0 = x5 ∧ μ.val x1 = x1 ∧ μ.val x3 = x4 ∧ μ.val u = nL ∧ μ.val v = w
  | .CallN       => μ.val L = x2 ∧ μ.val x0 = x5 ∧ μ.val x1 = u ∧ μ.val x3 = x4 ∧ μ.val v = w
  | .Act_x1_C    => Lrest ∧ μ.val x0 = x5 ∧ μ.val x1 = x1 ∧ x2pV ∧ μ.val x3 = x4 ∧ μ.val u = nL ∧ μ.val v = w
  | .CallC       => Lrest ∧ μ.val x0 = x5 ∧ μ.val x1 = u ∧ x2pV ∧ μ.val x3 = x4 ∧ μ.val v = w
  | .Act_w_N     => μ.val L = x2 ∧ μ.val x0 = x5 ∧ μ.val x1 = u ∧ μ.val x3 = x4 ∧ BitVRet μ p ∧ μ.val w = w
  | .Act_x0_UnwN => μ.val L = x2 ∧ μ.val x0 = x0 ∧ μ.val x1 = u ∧ μ.val x3 = x4 ∧ μ.val x5 = w ∧ BitVRet μ p
  | .Act_u_N     => μ.val L = x2 ∧ μ.val x0 = x1 ∧ μ.val x3 = x4 ∧ μ.val x5 = w ∧ μ.val u = u ∧ BitVRet μ p
  | .UnwN        => μ.val L = x2 ∧ μ.val x0 = x1 ∧ μ.val x3 = x4 ∧ μ.val x5 = w ∧ μ.val u = nL ∧ BitVRet μ p
  | .Act_v_N     => μ.val L = x2 ∧ μ.val x0 = x1 ∧ μ.val x3 = x4 ∧ μ.val x5 = w ∧ μ.val u = nL ∧ μ.val v = v
  | .Act_x5_N    => μ.val L = x2 ∧ μ.val x0 = x1 ∧ μ.val x3 = x4 ∧ μ.val x5 = x5 ∧ μ.val u = nL ∧ μ.val v = w
  | .Act_x3_N    => μ.val L = x2 ∧ μ.val x0 = x1 ∧ μ.val x3 = x3 ∧ μ.val x4 = x5 ∧ μ.val u = nL ∧ μ.val v = w
  | .Act_w_C     => Lrest ∧ x2pV ∧ μ.val x0 = x5 ∧ μ.val x1 = u ∧ μ.val x3 = x4 ∧ BitVRet μ p ∧ μ.val w = w
  | .Act_x0_UnwC => Lrest ∧ x2pV ∧ μ.val x0 = x0 ∧ μ.val x1 = u ∧ μ.val x3 = x4 ∧ μ.val x5 = w ∧ BitVRet μ p
  | .Act_u_C     => Lrest ∧ x2pV ∧ μ.val x0 = x1 ∧ μ.val x3 = x4 ∧ μ.val x5 = w ∧ μ.val u = u ∧ BitVRet μ p
  | .UnwC        => Lrest ∧ x2pV ∧ μ.val x0 = x1 ∧ μ.val x3 = x4 ∧ μ.val x5 = w ∧ μ.val u = nL ∧ BitVRet μ p
  | .Act_v_C     => Lrest ∧ x2pV ∧ μ.val x0 = x1 ∧ μ.val x3 = x4 ∧ μ.val x5 = w ∧ μ.val u = nL ∧ μ.val v = v
  | .Act_x5_C    => Lrest ∧ x2pV ∧ μ.val x0 = x1 ∧ μ.val x3 = x4 ∧ μ.val x5 = x5 ∧ μ.val u = nL ∧ μ.val v = w
  | .Act_x3_C    => Lrest ∧ x2pV ∧ μ.val x0 = x1 ∧ μ.val x3 = x3 ∧ μ.val x4 = x5 ∧ μ.val u = nL ∧ μ.val v = w
  | .Ret3        => μ.val L = x2 ∧ μ.val x0 = x1 ∧ x3pV ∧ μ.val x4 = x5 ∧ μ.val u = nL ∧ μ.val v = w
  | .Act_x2_Ret3 => Lrest ∧ μ.val x0 = x1 ∧ μ.val x2 = x2 ∧ x3pV ∧ μ.val x4 = x5 ∧ μ.val u = nL ∧ μ.val v = w

/-- Local edge predicate for `Top` in state `s : TopState`.
Every equation evaluates `μ.val` only on vertices of level `r + 1`. -/
def TopAt {r k : ℕ} (μ : Matching (ExpV r k)) (s : TopState) : Prop :=
  let um := lastU r k; let vm := lastV r k
  match s with
  | .S0      => μ.val (.top .Lt) = um ∧ μ.val (.top .ta) = .top .tb ∧ μ.val (.top .tc) = .top .td ∧ μ.val (.top .fin) = .top .fin0
  | .ActLt_0 => μ.val (.top .Lt) = .top .Lt ∧ μ.val (.top .ta) = .top .tb ∧ μ.val (.top .tc) = .top .td ∧ μ.val (.top .fin) = .top .fin0
  | .Act_tb  => μ.val (.top .Lt) = .top .ta ∧ μ.val (.top .tb) = .top .tb ∧ μ.val (.top .tc) = .top .td ∧ μ.val (.top .fin) = .top .fin0
  | .RetTop  => μ.val (.top .Lt) = .top .ta ∧ μ.val (.top .tb) = vm ∧ μ.val (.top .tc) = .top .td ∧ μ.val (.top .fin) = .top .fin0
  | .Act_ta  => μ.val (.top .Lt) = um ∧ μ.val (.top .ta) = .top .ta ∧ μ.val (.top .tb) = vm ∧ μ.val (.top .tc) = .top .td ∧ μ.val (.top .fin) = .top .fin0
  | .Act_td  => μ.val (.top .Lt) = um ∧ μ.val (.top .ta) = .top .tc ∧ μ.val (.top .tb) = vm ∧ μ.val (.top .td) = .top .td ∧ μ.val (.top .fin) = .top .fin0
  | .S1      => μ.val (.top .Lt) = um ∧ μ.val (.top .ta) = .top .tc ∧ μ.val (.top .tb) = .top .td ∧ μ.val (.top .fin) = .top .fin0
  | .ActLt_1 => μ.val (.top .Lt) = .top .Lt ∧ μ.val (.top .ta) = .top .tc ∧ μ.val (.top .tb) = .top .td ∧ μ.val (.top .fin) = .top .fin0
  | .Act_tc  => μ.val (.top .Lt) = .top .ta ∧ μ.val (.top .tb) = .top .td ∧ μ.val (.top .tc) = .top .tc ∧ μ.val (.top .fin) = .top .fin0
  | .FIN     => μ.val (.top .Lt) = .top .ta ∧ μ.val (.top .tb) = .top .td ∧ μ.val (.top .tc) = .top .fin ∧ μ.val (.top .fin0) = .top .fin0

private theorem BitAt_of_eq {r k : ℕ} {μ μ' : Matching (ExpV r k)} {p : Fin (r + 1)} {s : BitState}
    (h : BitAt μ p s) (heq : ∀ v, vLevel v = p.val → μ'.val v = μ.val v) : BitAt μ' p s := by
  have hT : TrapRest μ' p := by
    intro hp
    dsimp only
    have h1 := heq (.up ⟨p.val - 1, by omega⟩ .Td) (by simp [vLevel]; omega)
    have h2 := heq (.up ⟨p.val - 1, by omega⟩ .Tb) (by simp [vLevel]; omega)
    rw [h1, h2]; exact h.1 hp
  have hL  := heq (bitL  r k p) (vLevel_bitL  p)
  have hx0 := heq (bitX0 r k p) (vLevel_bitX0 p)
  have hx1 := heq (bitX1 r k p) (vLevel_bitX1 p)
  have hx2 := heq (bitX2 r k p) (vLevel_bitX2 p)
  have hx3 := heq (bitX3 r k p) (vLevel_bitX3 p)
  have hx4 := heq (bitX4 r k p) (vLevel_bitX4 p)
  have hx5 := heq (bitX5 r k p) (vLevel_bitX5 p)
  have hu  := heq (bitU  r k p) (vLevel_bitU  p)
  have hv  := heq (bitV  r k p) (vLevel_bitV  p)
  have hw  := heq (bitW  r k p) (vLevel_bitW  p)
  have hVR : BitVRet μ' p ↔ BitVRet μ p := by unfold BitVRet; rw [hv]
  cases s <;> refine ⟨hT, ?_⟩ <;> simp only [BitAt, hL, hx0, hx1, hx2, hx3, hx4, hx5, hu, hv, hw, hVR] at h ⊢ <;> exact h.2

private theorem TopAt_of_eq {r k : ℕ} {μ μ' : Matching (ExpV r k)} {s : TopState}
    (h : TopAt μ s) (heq : ∀ v, vLevel v = r + 1 → μ'.val v = μ.val v) : TopAt μ' s := by
  have hLt := heq (.top .Lt) rfl; have hta := heq (.top .ta) rfl
  have htb := heq (.top .tb) rfl; have htc := heq (.top .tc) rfl
  have htd := heq (.top .td) rfl; have hfn := heq (.top .fin) rfl; have hf0 := heq (.top .fin0) rfl
  cases s <;> simp only [TopAt, hLt, hta, htb, htc, htd, hfn, hf0] at h ⊢ <;> exact h

private theorem PadFrozen_of_eq {r k : ℕ} {μ μ' : Matching (ExpV r k)}
    (h : PadFrozen μ) (heq : ∀ v, vLevel v = r + 2 → μ'.val v = μ.val v) : PadFrozen μ' := by
  intro j c; rw [heq (.pad j c) rfl]; exact h j c


/-! ### Explicit reachability path building blocks -/

private theorem kReachable_single {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    (h : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    KReachable ⊤ (expProfile r k hk).rank k μ μ' :=
  Relation.ReflTransGen.single h

private theorem kReachable_trans {r k : ℕ} (hk : 2 ≤ k) {μ₁ μ₂ μ₃ : Matching (ExpV r k)}
    (h1 : KReachable ⊤ (expProfile r k hk).rank k μ₁ μ₂)
    (h2 : KReachable ⊤ (expProfile r k hk).rank k μ₂ μ₃) :
    KReachable ⊤ (expProfile r k hk).rank k μ₁ μ₃ :=
  Relation.ReflTransGen.trans h1 h2

/-- Helper: apply a single blocking step within bit `p` (preserving all other levels and `TrapRest p`). -/
private theorem bit_step_level {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)} {p : Fin (r + 1)}
    {a b c : ExpV r k} {ra rb rc : ℕ}
    (ha_lvl : vLevel a = p.val) (hb_lvl : vLevel b = p.val) (hc_lvl : vLevel c = p.val)
    (ha_pad : isPad a = false) (hb_pad : isPad b = false)
    (ha : μ.val a = a) (hb : μ.val b = c)
    (hma : (b, ra) ∈ coreSpec r k a)
    (hmb : (a, rb) ∈ coreSpec r k b) (hmc : (c, rc) ∈ coreSpec r k b)
    (hr : rb + k ≤ rc) :
    ∃ μ', KBlockingStep ⊤ (expProfile r k hk).rank k μ μ' ∧
      μ'.val a = b ∧ μ'.val b = a ∧ μ'.val c = c ∧
      (∀ x, x ≠ a → x ≠ b → x ≠ c → μ'.val x = μ.val x) ∧
      (∀ x, vLevel x ≠ p.val → μ'.val x = μ.val x) := by
  rcases kStep_of_core_single hk ha_pad hb_pad ha hb hma hmb hmc hr with ⟨μ', hs, h1, h2, h3, h4⟩
  refine ⟨μ', hs, h1, h2, h3, h4, ?_⟩
  intro x hx
  exact h4 x (fun h => hx (h ▸ ha_lvl)) (fun h => hx (h ▸ hb_lvl)) (fun h => hx (h ▸ hc_lvl))

private theorem isPad_bitL  {r k : ℕ} (p : Fin (r + 1)) : isPad (bitL  r k p) = false := by unfold bitL;  split_ifs <;> rfl
private theorem isPad_bitX0 {r k : ℕ} (p : Fin (r + 1)) : isPad (bitX0 r k p) = false := by unfold bitX0; split_ifs <;> rfl
private theorem isPad_bitX1 {r k : ℕ} (p : Fin (r + 1)) : isPad (bitX1 r k p) = false := by unfold bitX1; split_ifs <;> rfl
private theorem isPad_bitX2 {r k : ℕ} (p : Fin (r + 1)) : isPad (bitX2 r k p) = false := by unfold bitX2; split_ifs <;> rfl
private theorem isPad_bitX3 {r k : ℕ} (p : Fin (r + 1)) : isPad (bitX3 r k p) = false := by unfold bitX3; split_ifs <;> rfl
private theorem isPad_bitX4 {r k : ℕ} (p : Fin (r + 1)) : isPad (bitX4 r k p) = false := by unfold bitX4; split_ifs <;> rfl
private theorem isPad_bitX5 {r k : ℕ} (p : Fin (r + 1)) : isPad (bitX5 r k p) = false := by unfold bitX5; split_ifs <;> rfl
private theorem isPad_bitU  {r k : ℕ} (p : Fin (r + 1)) : isPad (bitU  r k p) = false := by unfold bitU;  split_ifs <;> rfl
private theorem isPad_bitV  {r k : ℕ} (p : Fin (r + 1)) : isPad (bitV  r k p) = false := by unfold bitV;  split_ifs <;> rfl
private theorem isPad_bitW  {r k : ℕ} (p : Fin (r + 1)) : isPad (bitW  r k p) = false := by unfold bitW;  split_ifs <;> rfl

/-- Three internal flip moves: `ActL_M0 → Act_x0_Flip → Act_x4 → Act_x2_Up` on any bit `p`. -/
private theorem reach_actL_to_actX2Up {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (p : Fin (r + 1)) (h0 : BitAt μ p .ActL_M0) :
    ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
      BitAt μ' p .Act_x2_Up ∧ (∀ x, vLevel x ≠ p.val → μ'.val x = μ.val x) := by
  have hmem1 : ∃ ra rb rc, (bitX1 r k p, ra) ∈ coreSpec r k (bitL r k p) ∧
      (bitL r k p, rb) ∈ coreSpec r k (bitX1 r k p) ∧
      (bitX0 r k p, rc) ∈ coreSpec r k (bitX1 r k p) ∧ rb + k ≤ rc := by
    unfold bitL bitX1 bitX0; split_ifs
    · exact ⟨k + 1, 1, k + 1, by simp [coreSpec], by simp [coreSpec], by simp [coreSpec], by omega⟩
    · exact ⟨1, k + 1, 2 * k + 1, by simp [coreSpec], by simp [coreSpec], by simp [coreSpec], by omega⟩
  rcases hmem1 with ⟨ra1, rb1, rc1, hma1, hmb1, hmc1, hr1⟩
  have hx1 : μ.val (bitX1 r k p) = bitX0 r k p := by rw [← h0.2.2.1, μ.2]
  rcases bit_step_level hk (vLevel_bitL p) (vLevel_bitX1 p) (vLevel_bitX0 p)
      (isPad_bitL p) (isPad_bitX1 p) h0.2.1 hx1 hma1 hmb1 hmc1 hr1 with
      ⟨μ1, hs1, h1L, h1x1, h1x0, h1o, h1lvl⟩
  have hmem2 : (bitX5 r k p, 2) ∈ coreSpec r k (bitX0 r k p) ∧
      (bitX0 r k p, k + 1) ∈ coreSpec r k (bitX5 r k p) ∧
      (bitX4 r k p, 2 * k + 1) ∈ coreSpec r k (bitX5 r k p) := by
    unfold bitX0 bitX5 bitX4; split_ifs <;> simp [coreSpec]
  have h1x5 : μ1.val (bitX5 r k p) = bitX4 r k p := by
    rw [h1o _ (by unfold bitX5 bitL; split_ifs <;> simp)
              (by unfold bitX5 bitX1; split_ifs <;> simp)
              (by unfold bitX5 bitX0; split_ifs <;> simp), ← h0.2.2.2.2.1, μ.2]
  rcases bit_step_level hk (vLevel_bitX0 p) (vLevel_bitX5 p) (vLevel_bitX4 p)
      (isPad_bitX0 p) (isPad_bitX5 p) h1x0 h1x5 hmem2.1 hmem2.2.1 hmem2.2.2 (by omega) with
      ⟨μ2, hs2, h2x0, h2x5, h2x4, h2o, h2lvl⟩
  have hmem3 : (bitX3 r k p, k + 1) ∈ coreSpec r k (bitX4 r k p) ∧
      (bitX4 r k p, 1) ∈ coreSpec r k (bitX3 r k p) ∧
      (bitX2 r k p, k + 1) ∈ coreSpec r k (bitX3 r k p) := by
    unfold bitX4 bitX3 bitX2; split_ifs <;> simp [coreSpec]
  have h2x3 : μ2.val (bitX3 r k p) = bitX2 r k p := by
    rw [h2o _ (by unfold bitX3 bitX0; split_ifs <;> simp)
              (by unfold bitX3 bitX5; split_ifs <;> simp)
              (by unfold bitX3 bitX4; split_ifs <;> simp),
        h1o _ (by unfold bitX3 bitL; split_ifs <;> simp)
              (by unfold bitX3 bitX1; split_ifs <;> simp)
              (by unfold bitX3 bitX0; split_ifs <;> simp), ← h0.2.2.2.1, μ.2]
  rcases bit_step_level hk (vLevel_bitX4 p) (vLevel_bitX3 p) (vLevel_bitX2 p)
      (isPad_bitX4 p) (isPad_bitX3 p) h2x4 h2x3 hmem3.1 hmem3.2.1 hmem3.2.2 (by omega) with
      ⟨μ3, hs3, h3x4, h3x3, h3x2, h3o, h3lvl⟩
  have hkeep : ∀ v, v ≠ bitL r k p → v ≠ bitX0 r k p → v ≠ bitX1 r k p → v ≠ bitX2 r k p →
      v ≠ bitX3 r k p → v ≠ bitX4 r k p → v ≠ bitX5 r k p → μ3.val v = μ.val v := by
    intro v hvL hv0 hv1 hv2 hv3 hv4 hv5
    rw [h3o v hv4 hv3 hv2, h2o v hv0 hv5 hv4, h1o v hvL hv1 hv0]
  refine ⟨μ3, kReachable_trans hk (kReachable_trans hk (kReachable_single hk hs1) (kReachable_single hk hs2))
      (kReachable_single hk hs3), ⟨?_, ?_, ?_, h3x2, h3x3, ?_, ?_⟩, ?_⟩
  · intro hp
    dsimp only
    have hTd := hkeep (.up ⟨p.val - 1, by omega⟩ .Td)
      (by unfold bitL; simp [hp]) (by unfold bitX0; simp [hp]) (by unfold bitX1; simp [hp])
      (by unfold bitX2; simp [hp]) (by unfold bitX3; simp [hp]) (by unfold bitX4; simp [hp]) (by unfold bitX5; simp [hp])
    have hTb := hkeep (.up ⟨p.val - 1, by omega⟩ .Tb)
      (by unfold bitL; simp [hp]) (by unfold bitX0; simp [hp]) (by unfold bitX1; simp [hp])
      (by unfold bitX2; simp [hp]) (by unfold bitX3; simp [hp]) (by unfold bitX4; simp [hp]) (by unfold bitX5; simp [hp])
    rw [hTd, hTb]; exact h0.1 hp
  · rw [h3o _ (by unfold bitL bitX4; split_ifs <;> simp) (by unfold bitL bitX3; split_ifs <;> simp) (by unfold bitL bitX2; split_ifs <;> simp),
        h2o _ (by unfold bitL bitX0; split_ifs <;> simp) (by unfold bitL bitX5; split_ifs <;> simp) (by unfold bitL bitX4; split_ifs <;> simp), h1L]
  · rw [h3o _ (by unfold bitX0 bitX4; split_ifs <;> simp) (by unfold bitX0 bitX3; split_ifs <;> simp) (by unfold bitX0 bitX2; split_ifs <;> simp), h2x0]
  · rw [hkeep (bitU r k p)
      (by unfold bitU bitL; split_ifs <;> simp) (by unfold bitU bitX0; split_ifs <;> simp)
      (by unfold bitU bitX1; split_ifs <;> simp) (by unfold bitU bitX2; split_ifs <;> simp)
      (by unfold bitU bitX3; split_ifs <;> simp) (by unfold bitU bitX4; split_ifs <;> simp)
      (by unfold bitU bitX5; split_ifs <;> simp)]; exact h0.2.2.2.2.2.1
  · rw [hkeep (bitV r k p)
      (by unfold bitV bitL; split_ifs <;> simp) (by unfold bitV bitX0; split_ifs <;> simp)
      (by unfold bitV bitX1; split_ifs <;> simp) (by unfold bitV bitX2; split_ifs <;> simp)
      (by unfold bitV bitX3; split_ifs <;> simp) (by unfold bitV bitX4; split_ifs <;> simp)
      (by unfold bitV bitX5; split_ifs <;> simp)]; exact h0.2.2.2.2.2.2
  · intro x hx; rw [h3lvl x hx, h2lvl x hx, h1lvl x hx]

/-- `flip_0` (4 moves): `ActL_M0 → ActL_M1` on bit `0`, preserving all levels `≠ 0`. -/
private theorem reach_flip0 {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (h0 : BitAt μ ⟨0, by omega⟩ .ActL_M0) :
    ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
      BitAt μ' ⟨0, by omega⟩ .ActL_M1 ∧ (∀ x, vLevel x ≠ 0 → μ'.val x = μ.val x) := by
  rcases reach_actL_to_actX2Up hk ⟨0, by omega⟩ h0 with ⟨μ1, hr1, h1, h1lvl⟩
  have h1x1 : μ1.val (.b0 .x1) = .b0 .t0 := by
    have := h1.2.1; simp only [bitL, bitX1, lt_self_iff_false, dite_false] at this; rw [← this, μ1.2]
  have h1x2 : μ1.val (.b0 .x2) = .b0 .x2 := by
    have := h1.2.2.2.1; simpa [bitX2] using this
  rcases bit_step_level hk (p := ⟨0, by omega⟩) (a := .b0 .x2) (b := .b0 .x1) (c := .b0 .t0)
      (ra := 2 * k + 1) (rb := 1) (rc := k + 1)
      rfl rfl rfl rfl rfl h1x2 h1x1 (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec])
      (by omega) with ⟨μ2, hs2, h2x2, h2x1, h2t0, h2o, h2lvl⟩
  refine ⟨μ2, kReachable_trans hk hr1 (kReachable_single hk hs2),
    ⟨by intro hp; simp at hp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [bitL] using h2t0
  · simp only [bitX0, bitX5, lt_self_iff_false, dite_false]
    rw [h2o _ (by simp) (by simp) (by simp)]; simpa [bitX0, bitX5] using h1.2.2.1
  · simpa [bitX1, bitX2] using h2x1
  · simp only [bitX3, bitX4, lt_self_iff_false, dite_false]
    rw [h2o _ (by simp) (by simp) (by simp)]; simpa [bitX3, bitX4] using h1.2.2.2.2.1
  · simp only [bitU, lt_self_iff_false, dite_false]
    rw [h2o _ (by simp) (by simp) (by simp)]; simpa [bitU] using h1.2.2.2.2.2.1
  · simp only [bitV, bitW, lt_self_iff_false, dite_false]
    rw [h2o _ (by simp) (by simp) (by simp)]; simpa [bitV, bitW] using h1.2.2.2.2.2.2
  · intro x hx; rw [h2lvl x hx, h1lvl x hx]

/-- Two moves entering a call on bit `p`: `ActL_M1 → Act_x1_N → CallN`, freeing `bitNextL p`. -/
private theorem reach_enter_call {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (p : Fin (r + 1)) (h0 : BitAt μ p .ActL_M1) :
    ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
      BitAt μ' p .CallN ∧ μ'.val (bitNextL r k p) = bitNextL r k p ∧
      (∀ x, vLevel x ≠ p.val → x ≠ bitNextL r k p → μ'.val x = μ.val x) := by
  have hmem1 : ∃ ra rb rc, (bitX2 r k p, ra) ∈ coreSpec r k (bitL r k p) ∧
      (bitL r k p, rb) ∈ coreSpec r k (bitX2 r k p) ∧
      (bitX1 r k p, rc) ∈ coreSpec r k (bitX2 r k p) ∧ rb + k ≤ rc := by
    unfold bitL bitX2 bitX1; split_ifs
    · exact ⟨k + 2, 1, k + 1, by simp [coreSpec], by simp [coreSpec], by simp [coreSpec], by omega⟩
    · exact ⟨2, k + 1, 2 * k + 1, by simp [coreSpec], by simp [coreSpec], by simp [coreSpec], by omega⟩
  rcases hmem1 with ⟨ra1, rb1, rc1, hma1, hmb1, hmc1, hr1⟩
  have hx2 : μ.val (bitX2 r k p) = bitX1 r k p := by rw [← h0.2.2.2.1, μ.2]
  rcases bit_step_level hk (vLevel_bitL p) (vLevel_bitX2 p) (vLevel_bitX1 p)
      (isPad_bitL p) (isPad_bitX2 p) h0.2.1 hx2 hma1 hmb1 hmc1 hr1 with
      ⟨μ1, hs1, h1L, h1x2, h1x1, h1o, h1lvl⟩
  have hmem2 : ∃ ra, (bitU r k p, ra) ∈ coreSpec r k (bitX1 r k p) ∧
      (bitX1 r k p, 1) ∈ coreSpec r k (bitU r k p) ∧
      (bitNextL r k p, k + 1) ∈ coreSpec r k (bitU r k p) := by
    unfold bitX1 bitU bitNextL; split_ifs with h
    · refine ⟨2 * k + 1, by simp [coreSpec], by simp [coreSpec], ?_⟩
      simp only [coreSpec, show p.val - 1 + 1 = p.val by omega]; simp
    · refine ⟨3 * k + 1, by simp [coreSpec], by simp [coreSpec], ?_⟩
      simp only [coreSpec, show p.val = 0 by omega]; simp
  rcases hmem2 with ⟨ra2, hma2, hmb2, hmc2⟩
  have h1u : μ1.val (bitU r k p) = bitNextL r k p := by
    rw [h1o _ (by unfold bitU bitL; split_ifs <;> simp)
              (by unfold bitU bitX2; split_ifs <;> simp)
              (by unfold bitU bitX1; split_ifs <;> simp)]
    exact h0.2.2.2.2.2.1
  rcases kStep_of_core_single hk (isPad_bitX1 p) (isPad_bitU p) h1x1 h1u hma2 hmb2 hmc2 (by omega) with
      ⟨μ2, hs2, h2x1, h2u, h2nL, h2o⟩
  have hkeep : ∀ x, x ≠ bitL r k p → x ≠ bitX1 r k p → x ≠ bitX2 r k p →
      x ≠ bitU r k p → x ≠ bitNextL r k p → μ2.val x = μ.val x := by
    intro x hL hx1 hx2 hu hnL; rw [h2o x hx1 hu hnL, h1o x hL hx2 hx1]
  have hnL_ne : ∀ v, vLevel v = p.val → v ≠ bitNextL r k p := fun v hv heq => by
    have := congrArg vLevel heq; rw [hv, vLevel_bitNextL] at this; omega
  refine ⟨μ2, kReachable_trans hk (kReachable_single hk hs1) (kReachable_single hk hs2),
    ⟨?_, ?_, ?_, h2x1, ?_, ?_⟩, h2nL, ?_⟩
  · intro hp; dsimp only
    have hTd := hkeep (.up ⟨p.val - 1, by omega⟩ .Td)
      (by unfold bitL; simp [hp]) (by unfold bitX1; simp [hp]) (by unfold bitX2; simp [hp])
      (by unfold bitU; simp [hp]) (hnL_ne _ (by simp [vLevel]; omega))
    have hTb := hkeep (.up ⟨p.val - 1, by omega⟩ .Tb)
      (by unfold bitL; simp [hp]) (by unfold bitX1; simp [hp]) (by unfold bitX2; simp [hp])
      (by unfold bitU; simp [hp]) (hnL_ne _ (by simp [vLevel]; omega))
    rw [hTd, hTb]; exact h0.1 hp
  · rw [h2o _ (by unfold bitL bitX1; split_ifs <;> simp) (by unfold bitL bitU; split_ifs <;> simp)
      (hnL_ne _ (vLevel_bitL p)), h1L]
  · rw [hkeep _ (by unfold bitX0 bitL; split_ifs <;> simp) (by unfold bitX0 bitX1; split_ifs <;> simp)
      (by unfold bitX0 bitX2; split_ifs <;> simp) (by unfold bitX0 bitU; split_ifs <;> simp)
      (hnL_ne _ (vLevel_bitX0 p))]; exact h0.2.2.1
  · rw [hkeep _ (by unfold bitX3 bitL; split_ifs <;> simp) (by unfold bitX3 bitX1; split_ifs <;> simp)
      (by unfold bitX3 bitX2; split_ifs <;> simp) (by unfold bitX3 bitU; split_ifs <;> simp)
      (hnL_ne _ (vLevel_bitX3 p))]; exact h0.2.2.2.2.1
  · rw [hkeep _ (by unfold bitV bitL; split_ifs <;> simp) (by unfold bitV bitX1; split_ifs <;> simp)
      (by unfold bitV bitX2; split_ifs <;> simp) (by unfold bitV bitU; split_ifs <;> simp)
      (hnL_ne _ (vLevel_bitV p))]; exact h0.2.2.2.2.2.2
  · intro x hxl hxn
    rw [h2o x (fun h => hxl (h ▸ vLevel_bitX1 p)) (fun h => hxl (h ▸ vLevel_bitU p)) hxn, h1lvl x hxl]


/-- Three moves of `unwind(p)` (`(w, x5)`, `(x0, x1)`, `(u, bitNextL p)`), agnostic to `L_p, x2_p`. -/
private theorem reach_unwind_raw {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (p : Fin (r + 1)) {q : ExpV r k} {rc : ℕ}
    (hw : μ.val (bitW r k p) = bitW r k p)
    (hx0 : μ.val (bitX0 r k p) = bitX5 r k p)
    (hx1 : μ.val (bitX1 r k p) = bitU r k p)
    (hnL : μ.val (bitNextL r k p) = q)
    (hq_lvl : vLevel q ≠ p.val)
    (hmq : (q, rc) ∈ coreSpec r k (bitNextL r k p)) (hrc : 1 + k ≤ rc) :
    ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
      μ'.val (bitX0 r k p) = bitX1 r k p ∧
      μ'.val (bitX5 r k p) = bitW r k p ∧
      μ'.val (bitU r k p) = bitNextL r k p ∧
      μ'.val (bitNextL r k p) = bitU r k p ∧
      μ'.val q = q ∧
      (∀ x, x ≠ bitW r k p → x ≠ bitX5 r k p → x ≠ bitX0 r k p → x ≠ bitX1 r k p →
        x ≠ bitU r k p → x ≠ bitNextL r k p → x ≠ q → μ'.val x = μ.val x) := by
  have hm1 : (bitX5 r k p, k + 1) ∈ coreSpec r k (bitW r k p) ∧
      (bitW r k p, 1) ∈ coreSpec r k (bitX5 r k p) ∧
      (bitX0 r k p, k + 1) ∈ coreSpec r k (bitX5 r k p) := by
    unfold bitW bitX5 bitX0; split_ifs <;> simp [coreSpec]
  have hx5 : μ.val (bitX5 r k p) = bitX0 r k p := by rw [← hx0, μ.2]
  rcases bit_step_level hk (vLevel_bitW p) (vLevel_bitX5 p) (vLevel_bitX0 p)
      (isPad_bitW p) (isPad_bitX5 p) hw hx5 hm1.1 hm1.2.1 hm1.2.2 (by omega) with
      ⟨μ1, hs1, h1w, h1x5, h1x0, h1o, _⟩
  have hm2 : ∃ rb rc2, (bitX1 r k p, 1) ∈ coreSpec r k (bitX0 r k p) ∧
      (bitX0 r k p, rb) ∈ coreSpec r k (bitX1 r k p) ∧
      (bitU r k p, rc2) ∈ coreSpec r k (bitX1 r k p) ∧ rb + k ≤ rc2 := by
    unfold bitX0 bitX1 bitU; split_ifs
    · exact ⟨k + 1, 2 * k + 1, by simp [coreSpec], by simp [coreSpec], by simp [coreSpec], by omega⟩
    · exact ⟨2 * k + 1, 3 * k + 1, by simp [coreSpec], by simp [coreSpec], by simp [coreSpec], by omega⟩
  rcases hm2 with ⟨rb2, rc2, hma2, hmb2, hmc2, hr2⟩
  have h1x1 : μ1.val (bitX1 r k p) = bitU r k p := by
    rw [h1o _ (by unfold bitX1 bitW; split_ifs <;> simp)
              (by unfold bitX1 bitX5; split_ifs <;> simp)
              (by unfold bitX1 bitX0; split_ifs <;> simp), hx1]
  rcases bit_step_level hk (vLevel_bitX0 p) (vLevel_bitX1 p) (vLevel_bitU p)
      (isPad_bitX0 p) (isPad_bitX1 p) h1x0 h1x1 hma2 hmb2 hmc2 hr2 with
      ⟨μ2, hs2, h2x0, h2x1, h2u, h2o, _⟩
  have hm3 : (bitNextL r k p, k + 1) ∈ coreSpec r k (bitU r k p) ∧
      (bitU r k p, 1) ∈ coreSpec r k (bitNextL r k p) ∧ isPad (bitNextL r k p) = false := by
    refine ⟨?_, ?_, ?_⟩
    · unfold bitU bitNextL; split_ifs with h
      · simp only [coreSpec, show p.val - 1 + 1 = p.val by omega]; simp
      · simp only [coreSpec, show p.val = 0 by omega]; simp
    · unfold bitNextL nextL; split_ifs with h
      · simp [coreSpec, prevU_eq_bitU]
      · have hp : p = Fin.last r := Fin.ext (by simp; omega)
        subst hp; simp [coreSpec, lastU_eq_bitU]
    · unfold bitNextL; exact isPad_nextL r k p.val
  have h2nL : μ2.val (bitNextL r k p) = q := by
    have hne : ∀ v, vLevel v = p.val → bitNextL r k p ≠ v := fun v hv heq => by
      have := congrArg vLevel heq; rw [vLevel_bitNextL, hv] at this; omega
    rw [h2o _ (hne _ (vLevel_bitX0 p)) (hne _ (vLevel_bitX1 p)) (hne _ (vLevel_bitU p)),
        h1o _ (hne _ (vLevel_bitW p)) (hne _ (vLevel_bitX5 p)) (hne _ (vLevel_bitX0 p)), hnL]
  rcases kStep_of_core_single hk (isPad_bitU p) hm3.2.2 h2u h2nL hm3.1 hm3.2.1 hmq hrc with
      ⟨μ3, hs3, h3u, h3nL, h3q, h3o⟩
  have hnL_ne : ∀ v, vLevel v = p.val → v ≠ bitNextL r k p := fun v hv heq => by
    have := congrArg vLevel heq; rw [hv, vLevel_bitNextL] at this; omega
  have hq_ne : ∀ v, vLevel v = p.val → v ≠ q := fun v hv heq => hq_lvl (heq ▸ hv)
  refine ⟨μ3, kReachable_trans hk (kReachable_trans hk (kReachable_single hk hs1) (kReachable_single hk hs2))
      (kReachable_single hk hs3), ?_, ?_, h3u, h3nL, h3q, ?_⟩
  · rw [h3o _ (by unfold bitX0 bitU; split_ifs <;> simp) (hnL_ne _ (vLevel_bitX0 p)) (hq_ne _ (vLevel_bitX0 p)), h2x0]
  · rw [h3o _ (by unfold bitX5 bitU; split_ifs <;> simp) (hnL_ne _ (vLevel_bitX5 p)) (hq_ne _ (vLevel_bitX5 p)),
        h2o _ (by unfold bitX5 bitX0; split_ifs <;> simp) (by unfold bitX5 bitX1; split_ifs <;> simp)
              (by unfold bitX5 bitU; split_ifs <;> simp), h1x5]
  · intro x hxw hx5' hx0' hx1' hxu hxnL hxq
    rw [h3o x hxu hxnL hxq, h2o x hx0' hx1' hxu, h1o x hxw hx5' hx0']

/-- Two moves descending inside bit `p`: `Act_v_N → Act_x5_N → Act_x3_N`. -/
private theorem reach_down_inner_N {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (p : Fin (r + 1)) (h0 : BitAt μ p .Act_v_N) :
    ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
      BitAt μ' p .Act_x3_N ∧ (∀ x, vLevel x ≠ p.val → μ'.val x = μ.val x) := by
  have hm1 : ∃ ra, (bitW r k p, ra) ∈ coreSpec r k (bitV r k p) ∧
      (bitV r k p, 1) ∈ coreSpec r k (bitW r k p) ∧
      (bitX5 r k p, k + 1) ∈ coreSpec r k (bitW r k p) := by
    unfold bitW bitV bitX5; split_ifs with h
    · by_cases h2 : p.val - 1 + 1 < r
      · exact ⟨k + 2, by simp [coreSpec, h2], by simp [coreSpec], by simp [coreSpec]⟩
      · exact ⟨k + 1, by simp [coreSpec, h2], by simp [coreSpec], by simp [coreSpec]⟩
    · by_cases h2 : 0 < r
      · exact ⟨k + 2, by simp [coreSpec, h2], by simp [coreSpec], by simp [coreSpec]⟩
      · exact ⟨k + 1, by simp [coreSpec, h2], by simp [coreSpec], by simp [coreSpec]⟩
  rcases hm1 with ⟨ra1, hma1, hmb1, hmc1⟩
  have hw : μ.val (bitW r k p) = bitX5 r k p := by rw [← h0.2.2.2.2.1, μ.2]
  rcases bit_step_level hk (vLevel_bitV p) (vLevel_bitW p) (vLevel_bitX5 p)
      (isPad_bitV p) (isPad_bitW p) h0.2.2.2.2.2.2 hw hma1 hmb1 hmc1 (by omega) with
      ⟨μ1, hs1, h1v, h1w, h1x5, h1o, h1lvl⟩
  have hm2 : (bitX4 r k p, 2 * k + 1) ∈ coreSpec r k (bitX5 r k p) ∧
      (bitX5 r k p, 1) ∈ coreSpec r k (bitX4 r k p) ∧
      (bitX3 r k p, k + 1) ∈ coreSpec r k (bitX4 r k p) := by
    unfold bitX5 bitX4 bitX3; split_ifs <;> simp [coreSpec]
  have h1x4 : μ1.val (bitX4 r k p) = bitX3 r k p := by
    rw [h1o _ (by unfold bitX4 bitV; split_ifs <;> simp)
              (by unfold bitX4 bitW; split_ifs <;> simp)
              (by unfold bitX4 bitX5; split_ifs <;> simp), ← h0.2.2.2.1, μ.2]
  rcases bit_step_level hk (vLevel_bitX5 p) (vLevel_bitX4 p) (vLevel_bitX3 p)
      (isPad_bitX5 p) (isPad_bitX4 p) h1x5 h1x4 hm2.1 hm2.2.1 hm2.2.2 (by omega) with
      ⟨μ2, hs2, h2x5, h2x4, h2x3, h2o, h2lvl⟩
  have hkeep : ∀ x, x ≠ bitV r k p → x ≠ bitW r k p → x ≠ bitX5 r k p →
      x ≠ bitX4 r k p → x ≠ bitX3 r k p → μ2.val x = μ.val x := fun x hv hw' hx5 hx4 hx3 => by
    rw [h2o x hx5 hx4 hx3, h1o x hv hw' hx5]
  refine ⟨μ2, kReachable_trans hk (kReachable_single hk hs1) (kReachable_single hk hs2),
    ⟨?_, ?_, ?_, h2x3, h2x4, ?_, ?_⟩, ?_⟩
  · intro hp; dsimp only
    have hTd := hkeep (.up ⟨p.val - 1, by omega⟩ .Td)
      (by unfold bitV; simp [hp]) (by unfold bitW; simp [hp]) (by unfold bitX5; simp [hp])
      (by unfold bitX4; simp [hp]) (by unfold bitX3; simp [hp])
    have hTb := hkeep (.up ⟨p.val - 1, by omega⟩ .Tb)
      (by unfold bitV; simp [hp]) (by unfold bitW; simp [hp]) (by unfold bitX5; simp [hp])
      (by unfold bitX4; simp [hp]) (by unfold bitX3; simp [hp])
    rw [hTd, hTb]; exact h0.1 hp
  · rw [hkeep _ (by unfold bitL bitV; split_ifs <;> simp) (by unfold bitL bitW; split_ifs <;> simp)
      (by unfold bitL bitX5; split_ifs <;> simp) (by unfold bitL bitX4; split_ifs <;> simp)
      (by unfold bitL bitX3; split_ifs <;> simp)]; exact h0.2.1
  · rw [hkeep _ (by unfold bitX0 bitV; split_ifs <;> simp) (by unfold bitX0 bitW; split_ifs <;> simp)
      (by unfold bitX0 bitX5; split_ifs <;> simp) (by unfold bitX0 bitX4; split_ifs <;> simp)
      (by unfold bitX0 bitX3; split_ifs <;> simp)]; exact h0.2.2.1
  · rw [hkeep _ (by unfold bitU bitV; split_ifs <;> simp) (by unfold bitU bitW; split_ifs <;> simp)
      (by unfold bitU bitX5; split_ifs <;> simp) (by unfold bitU bitX4; split_ifs <;> simp)
      (by unfold bitU bitX3; split_ifs <;> simp)]; exact h0.2.2.2.2.2.1
  · rw [h2o _ (by unfold bitV bitX5; split_ifs <;> simp) (by unfold bitV bitX4; split_ifs <;> simp)
      (by unfold bitV bitX3; split_ifs <;> simp), h1v]
  · intro x hx; rw [h2lvl x hx, h1lvl x hx]

/-- `carry_up(n)` for `1 ≤ n ≤ r + 1`: turns `B_0 = ActL_M1, B_1..B_{n-1} = M1` into
`B_0..B_{n-1} = CallN` with `nextL r k (n - 1)` single, leaving all other vertices of level `≥ n` unchanged. -/
private theorem reach_carry_up {r k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ), n ≤ r + 1 → 1 ≤ n → ∀ (μ : Matching (ExpV r k)),
      BitAt μ ⟨0, by omega⟩ .ActL_M1 →
      (∀ (j : Fin (r + 1)), 0 < j.val → j.val < n → BitAt μ j .M1) →
      ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
        (∀ (j : Fin (r + 1)), j.val < n → BitAt μ' j .CallN) ∧
        μ'.val (nextL r k (n - 1)) = nextL r k (n - 1) ∧
        (∀ x, n ≤ vLevel x → x ≠ nextL r k (n - 1) → μ'.val x = μ.val x) := by
  intro n
  induction n with
  | zero => intro _ hn0; omega
  | succ m ih =>
    intro hm _ μ h0 hall
    by_cases hm0 : m = 0
    · subst hm0
      rcases reach_enter_call hk ⟨0, by omega⟩ h0 with ⟨μ1, hr1, hc0, hnL, hkeep⟩
      refine ⟨μ1, hr1, ?_, hnL, ?_⟩
      · intro j hj
        have hjeq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]; exact hc0
      · intro x hxl hxn; exact hkeep x (by dsimp; omega) hxn
    · have hm1 : 1 ≤ m := by omega
      rcases ih (by omega) hm1 μ h0 (fun j hj1 hj2 => hall j hj1 (by omega)) with
          ⟨μ1, hr1, hcall1, hnL1, hkeep1⟩
      set p : Fin (r + 1) := ⟨m, by omega⟩
      have hM1_old : BitAt μ p .M1 := hall p (by dsimp [p]; omega) (by dsimp [p]; omega)
      have hnext_eq : nextL r k (m - 1) = bitL r k p := by
        have := bitNextL_eq_bitL (r := r) (k := k) ⟨m - 1, by omega⟩ (by dsimp; omega)
        simpa [bitNextL, p, show m - 1 + 1 = m by omega] using this
      have hActL : BitAt μ1 p .ActL_M1 := by
        have hneq_p : ∀ v, vLevel v = p.val → v ≠ bitL r k p → μ1.val v = μ.val v := by
          intro v hvl hne
          apply hkeep1 v (by dsimp [p] at hvl; omega)
          rw [hnext_eq]; exact hne
        have hL1 : μ1.val (bitL r k p) = bitL r k p := by rw [← hnext_eq]; exact hnL1
        refine ⟨?_, hL1, ?_, ?_, ?_, ?_, ?_⟩
        · intro hp; dsimp only
          rw [hneq_p _ (by simp [vLevel, p]; omega) (by unfold bitL; simp [p, hp]),
              hneq_p _ (by simp [vLevel, p]; omega) (by unfold bitL; simp [p, hp])]
          exact hM1_old.1 hp
        · rw [hneq_p _ (vLevel_bitX0 p) (by unfold bitX0 bitL; split_ifs <;> simp)]; exact hM1_old.2.2.1
        · rw [hneq_p _ (vLevel_bitX1 p) (by unfold bitX1 bitL; split_ifs <;> simp)]; exact hM1_old.2.2.2.1
        · rw [hneq_p _ (vLevel_bitX3 p) (by unfold bitX3 bitL; split_ifs <;> simp)]; exact hM1_old.2.2.2.2.1
        · rw [hneq_p _ (vLevel_bitU p)  (by unfold bitU  bitL; split_ifs <;> simp)]; exact hM1_old.2.2.2.2.2.1
        · rw [hneq_p _ (vLevel_bitV p)  (by unfold bitV  bitL; split_ifs <;> simp)]; exact hM1_old.2.2.2.2.2.2
      rcases reach_enter_call hk p hActL with ⟨μ2, hr2, hcp, hnL2, hkeep2⟩
      refine ⟨μ2, kReachable_trans hk hr1 hr2, ?_, hnL2, ?_⟩
      · intro j hj
        by_cases hjm : j.val < m
        · exact BitAt_of_eq (hcall1 j hjm) (fun v hv => hkeep2 v (by dsimp [p]; omega)
            (fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitNextL] at this; dsimp [p] at this; omega))
        · have : j = p := Fin.ext (by dsimp [p]; omega)
          subst this; exact hcp
      · intro x hxl hxn
        rw [hkeep2 x (by dsimp [p]; omega) (by simpa [bitNextL, p] using hxn)]
        apply hkeep1 x (by omega)
        intro heq
        have := congrArg vLevel heq
        have hnl : vLevel (nextL r k (m - 1)) = m := by
          have := vLevel_bitNextL (r := r) (k := k) ⟨m - 1, by omega⟩
          simpa [bitNextL, show m - 1 + 1 = m by omega] using this
        omega


/-- `return_down(n)` for `1 ≤ n ≤ r + 1`: turns `B_0..B_{n-2} = CallN, B_{n-1} = Act_v_N` into
`B_0 = ActL_M0, B_1..B_{n-1} = M0`, leaving all vertices of level `≥ n` unchanged. -/
private theorem reach_return_down {r k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ) (hn : n ≤ r + 1), 1 ≤ n → ∀ (μ : Matching (ExpV r k)),
      BitAt μ ⟨n - 1, by omega⟩ .Act_v_N →
      (∀ (j : Fin (r + 1)), j.val < n - 1 → BitAt μ j .CallN) →
      ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
        BitAt μ' ⟨0, by omega⟩ .ActL_M0 ∧
        (∀ (j : Fin (r + 1)), 0 < j.val → j.val < n → BitAt μ' j .M0) ∧
        (∀ x, n ≤ vLevel x → μ'.val x = μ.val x) := by
  intro n
  induction n with
  | zero => intro _ hn0; omega
  | succ m ih =>
    intro hm _ μ hact hcalls
    by_cases hm0 : m = 0
    · subst hm0
      rcases reach_down_inner_N hk ⟨0, by omega⟩ hact with ⟨μ1, hr1, h1, h1lvl⟩
      have h1x2 : μ1.val (.b0 .x2) = .b0 .t0 := by
        have := h1.2.1; simp only [bitL, bitX2, lt_self_iff_false, dite_false] at this; rw [← this, μ1.2]
      have h1x3 : μ1.val (.b0 .x3) = .b0 .x3 := by simpa [bitX3] using h1.2.2.2.1
      rcases bit_step_level hk (p := ⟨0, by omega⟩) (a := .b0 .x3) (b := .b0 .x2) (c := .b0 .t0)
          (ra := k + 1) (rb := 1) (rc := k + 1) rfl rfl rfl rfl rfl h1x3 h1x2
          (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with
          ⟨μ2, hs2, h2x3, h2x2, h2t0, h2o, h2lvl⟩
      refine ⟨μ2, kReachable_trans hk hr1 (kReachable_single hk hs2),
        ⟨by intro hp; simp at hp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simpa [bitL] using h2t0
      · simp only [bitX0, bitX1, lt_self_iff_false, dite_false]
        rw [h2o _ (by simp) (by simp) (by simp)]; simpa [bitX0, bitX1] using h1.2.2.1
      · simpa [bitX2, bitX3] using h2x2
      · simp only [bitX4, bitX5, lt_self_iff_false, dite_false]
        rw [h2o _ (by simp) (by simp) (by simp)]; simpa [bitX4, bitX5] using h1.2.2.2.2.1
      · simp only [bitU, lt_self_iff_false, dite_false]
        rw [h2o _ (by simp) (by simp) (by simp)]; simpa [bitU] using h1.2.2.2.2.2.1
      · simp only [bitV, bitW, lt_self_iff_false, dite_false]
        rw [h2o _ (by simp) (by simp) (by simp)]; simpa [bitV, bitW] using h1.2.2.2.2.2.2
      · intro j hj1 hj2; omega
      · intro x hx; rw [h2lvl x (by dsimp; omega), h1lvl x (by dsimp; omega)]
    · set p : Fin (r + 1) := ⟨m, by omega⟩
      set q : Fin (r + 1) := ⟨m - 1, by omega⟩
      have hact' : BitAt μ p .Act_v_N := by simpa [p] using hact
      rcases reach_down_inner_N hk p hact' with ⟨μ1, hr1, h1p, h1lvl⟩
      have h1q : BitAt μ1 q .CallN :=
        BitAt_of_eq (hcalls q (by dsimp [q]; omega)) (fun v hv => h1lvl v (by dsimp [p, q] at hv ⊢; omega))
      -- Step (x3_p, v_q)
      have h1x3 : μ1.val (bitX3 r k p) = bitX3 r k p := h1p.2.2.2.1
      have h1vq : μ1.val (bitV r k q) = bitW r k q := h1q.2.2.2.2.2
      have hm_x3v : (bitV r k q, 2 * k + 1) ∈ coreSpec r k (bitX3 r k p) ∧
          (bitX3 r k p, 2) ∈ coreSpec r k (bitV r k q) ∧
          (bitW r k q, k + 2) ∈ coreSpec r k (bitV r k q) := by
        have hpm : 0 < p.val := by dsimp [p]; omega
        have hqr : q.val < r := by dsimp [q]; omega
        refine ⟨?_, ?_, ?_⟩
        · unfold bitX3; simp only [hpm, dite_true, coreSpec, prevV_eq_bitV]
          simp [p, q]
        · unfold bitV bitX3; simp only [hpm, dite_true]; split_ifs with hq0
          · have hlt : q.val - 1 + 1 < r := by dsimp [q]; omega
            simp only [coreSpec, hlt, dite_true]
            have hidx : (⟨q.val - 1 + 1, hlt⟩ : Fin r) = ⟨p.val - 1, by omega⟩ := Fin.ext (by dsimp; have hpv : p.val = m := rfl; have hqv : q.val = m - 1 := rfl; omega)
            rw [hidx]; simp
          · have hlt : 0 < r := by dsimp [q] at hqr; omega
            simp only [coreSpec, hlt, dite_true]
            have hidx : (⟨0, hlt⟩ : Fin r) = ⟨p.val - 1, by omega⟩ := Fin.ext (by dsimp [p, q] at hq0 ⊢; omega)
            rw [hidx]; simp
        · unfold bitV bitW; split_ifs with hq0
          · have hlt : q.val - 1 + 1 < r := by dsimp [q]; omega
            simp [coreSpec, hlt]
          · have hlt : 0 < r := by dsimp [q] at hqr; omega
            simp [coreSpec, hlt]
      rcases kStep_of_core_single hk (isPad_bitX3 p) (isPad_bitV q) h1x3 h1vq
          hm_x3v.1 hm_x3v.2.1 hm_x3v.2.2 (by omega) with ⟨μ2, hs2, h2x3, h2vq, h2wq, h2o⟩
      have hne_q_p : ∀ v, vLevel v = q.val → v ≠ bitX3 r k p := fun v hv heq => by
        have := congrArg vLevel heq; rw [hv, vLevel_bitX3] at this; dsimp [p, q] at this; omega
      have hne_p_q : ∀ v, vLevel v = p.val → v ≠ bitV r k q ∧ v ≠ bitW r k q := fun v hv =>
        ⟨fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitV] at this; dsimp [p, q] at this; omega,
         fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitW] at this; dsimp [p, q] at this; omega⟩
      -- Unwind q with nextL q = bitL p, matched to bitX2 p at rank k + 2
      have hnLq_eq : bitNextL r k q = bitL r k p := by
        have := bitNextL_eq_bitL (r := r) (k := k) q (by dsimp [q]; omega)
        simpa [p, q, show m - 1 + 1 = m by omega] using this
      have h2nL : μ2.val (bitNextL r k q) = bitX2 r k p := by
        rw [hnLq_eq, h2o _ (by unfold bitL bitX3; split_ifs <;> simp)
          (hne_p_q _ (vLevel_bitL p)).1 (hne_p_q _ (vLevel_bitL p)).2]; exact h1p.2.1
      have hmq2 : (bitX2 r k p, k + 2) ∈ coreSpec r k (bitNextL r k q) := by
        rw [hnLq_eq]; unfold bitL bitX2; simp [show 0 < p.val by dsimp [p]; omega, coreSpec]
      have h2x0q : μ2.val (bitX0 r k q) = bitX5 r k q := by
        rw [h2o _ (hne_q_p _ (vLevel_bitX0 q)) (by unfold bitX0 bitV; split_ifs <;> simp)
          (by unfold bitX0 bitW; split_ifs <;> simp)]; exact h1q.2.2.1
      have h2x1q : μ2.val (bitX1 r k q) = bitU r k q := by
        rw [h2o _ (hne_q_p _ (vLevel_bitX1 q)) (by unfold bitX1 bitV; split_ifs <;> simp)
          (by unfold bitX1 bitW; split_ifs <;> simp)]; exact h1q.2.2.2.1
      rcases reach_unwind_raw hk q h2wq h2x0q h2x1q h2nL
          (by rw [vLevel_bitX2]; dsimp [p, q]; omega) hmq2 (by omega) with
          ⟨μ3, hr3, h3x0q, h3x5q, h3uq, h3nLq, h3x2p, h3o⟩
      -- Step (x2_p, x3_p) where μ3(x3_p) = v_q
      have h3x3p : μ3.val (bitX3 r k p) = bitV r k q := by
        have hlv_p : ∀ v, vLevel v = q.val → bitX3 r k p ≠ v := fun v hv heq => by
          have := congrArg vLevel heq; rw [vLevel_bitX3, hv] at this; dsimp [p, q] at this; omega
        rw [h3o _ (hlv_p _ (vLevel_bitW q)) (hlv_p _ (vLevel_bitX5 q)) (hlv_p _ (vLevel_bitX0 q))
          (hlv_p _ (vLevel_bitX1 q)) (hlv_p _ (vLevel_bitU q))
          (by rw [hnLq_eq]; unfold bitX3 bitL; split_ifs <;> simp)
          (by unfold bitX3 bitX2; split_ifs <;> simp), h2x3]
      have hm_x2x3 : (bitX3 r k p, 2 * k + 2) ∈ coreSpec r k (bitX2 r k p) ∧
          (bitX2 r k p, k + 1) ∈ coreSpec r k (bitX3 r k p) ∧
          (bitV r k q, 2 * k + 1) ∈ coreSpec r k (bitX3 r k p) := by
        have hpm : 0 < p.val := by dsimp [p]; omega
        refine ⟨by unfold bitX2 bitX3; simp [hpm, coreSpec],
                by unfold bitX3 bitX2; simp [hpm, coreSpec], hm_x3v.1⟩
      rcases kStep_of_core_single hk (isPad_bitX2 p) (isPad_bitX3 p) h3x2p h3x3p
          hm_x2x3.1 hm_x2x3.2.1 hm_x2x3.2.2 (by omega) with ⟨μ4, hs4, h4x2p, h4x3p, h4vq, h4o⟩
      -- Now μ4 has q in Act_v_N, p in M0, j < m - 1 in CallN, and levels > m unchanged.
      have h4_lvl_other : ∀ x, vLevel x ≠ p.val → vLevel x ≠ q.val → μ4.val x = μ.val x := by
        intro x hxp hxq
        rw [h4o x (fun h => hxp (h ▸ vLevel_bitX2 p)) (fun h => hxp (h ▸ vLevel_bitX3 p)) (fun h => hxq (h ▸ vLevel_bitV q)),
            h3o x (fun h => hxq (h ▸ vLevel_bitW q)) (fun h => hxq (h ▸ vLevel_bitX5 q))
              (fun h => hxq (h ▸ vLevel_bitX0 q)) (fun h => hxq (h ▸ vLevel_bitX1 q))
              (fun h => hxq (h ▸ vLevel_bitU q)) (fun h => hxp (by rw [h, hnLq_eq, vLevel_bitL]))
              (fun h => hxp (h ▸ vLevel_bitX2 p)),
            h2o x (fun h => hxp (h ▸ vLevel_bitX3 p)) (fun h => hxq (h ▸ vLevel_bitV q)) (fun h => hxq (h ▸ vLevel_bitW q)),
            h1lvl x hxp]
      have h4q : BitAt μ4 q .Act_v_N := by
        have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitV r k q → v ≠ bitW r k q →
            v ≠ bitX5 r k q → v ≠ bitX0 r k q → v ≠ bitX1 r k q → v ≠ bitU r k q → μ4.val v = μ1.val v := by
          intro v hv hvv hvw hv5 hv0 hv1 hvu
          rw [h4o v (fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX2] at this; dsimp [p, q] at this; omega)
                    (fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX3] at this; dsimp [p, q] at this; omega) hvv,
              h3o v hvw hv5 hv0 hv1 hvu
                    (fun h => by have := congrArg vLevel h; rw [hv, hnLq_eq, vLevel_bitL] at this; dsimp [p, q] at this; omega)
                    (fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX2] at this; dsimp [p, q] at this; omega),
              h2o v (hne_q_p v hv) hvv hvw]
        have hne_q_p2 : ∀ v, vLevel v = q.val → v ≠ bitX2 r k p ∧ v ≠ bitX3 r k p := fun v hv =>
          ⟨fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX2] at this; dsimp [p, q] at this; omega,
           fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX3] at this; dsimp [p, q] at this; omega⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h4vq⟩
        · intro hq; dsimp only
          rw [hkeep_q _ (by simp [vLevel]; omega) (by unfold bitV; simp [hq]) (by unfold bitW; simp [hq])
                (by unfold bitX5; simp [hq]) (by unfold bitX0; simp [hq]) (by unfold bitX1; simp [hq]) (by unfold bitU; simp [hq]),
              hkeep_q _ (by simp [vLevel]; omega) (by unfold bitV; simp [hq]) (by unfold bitW; simp [hq])
                (by unfold bitX5; simp [hq]) (by unfold bitX0; simp [hq]) (by unfold bitX1; simp [hq]) (by unfold bitU; simp [hq])]
          exact h1q.1 hq
        · rw [hkeep_q _ (vLevel_bitL q) (by unfold bitL bitV; split_ifs <;> simp) (by unfold bitL bitW; split_ifs <;> simp)
            (by unfold bitL bitX5; split_ifs <;> simp) (by unfold bitL bitX0; split_ifs <;> simp)
            (by unfold bitL bitX1; split_ifs <;> simp) (by unfold bitL bitU; split_ifs <;> simp)]; exact h1q.2.1
        · rw [h4o _ (hne_q_p2 _ (vLevel_bitX0 q)).1 (hne_q_p2 _ (vLevel_bitX0 q)).2 (by unfold bitX0 bitV; split_ifs <;> simp), h3x0q]
        · rw [hkeep_q _ (vLevel_bitX3 q) (by unfold bitX3 bitV; split_ifs <;> simp) (by unfold bitX3 bitW; split_ifs <;> simp)
            (by unfold bitX3 bitX5; split_ifs <;> simp) (by unfold bitX3 bitX0; split_ifs <;> simp)
            (by unfold bitX3 bitX1; split_ifs <;> simp) (by unfold bitX3 bitU; split_ifs <;> simp)]; exact h1q.2.2.2.2.1
        · rw [h4o _ (hne_q_p2 _ (vLevel_bitX5 q)).1 (hne_q_p2 _ (vLevel_bitX5 q)).2 (by unfold bitX5 bitV; split_ifs <;> simp), h3x5q]
        · rw [h4o _ (hne_q_p2 _ (vLevel_bitU q)).1 (hne_q_p2 _ (vLevel_bitU q)).2 (by unfold bitU bitV; split_ifs <;> simp), h3uq]
      have h4p : BitAt μ4 p .M0 := by
        have hkeep_p : ∀ v, vLevel v = p.val → v ≠ bitL r k p → v ≠ bitX2 r k p → v ≠ bitX3 r k p → μ4.val v = μ1.val v := by
          intro v hv hvL hv2 hv3
          have hne_qv : ∀ w, vLevel w = q.val → v ≠ w := fun w hw heq => by
            have := congrArg vLevel heq; rw [hv, hw] at this; dsimp [p, q] at this; omega
          rw [h4o v hv2 hv3 (hne_qv _ (vLevel_bitV q)),
              h3o v (hne_qv _ (vLevel_bitW q)) (hne_qv _ (vLevel_bitX5 q)) (hne_qv _ (vLevel_bitX0 q))
                    (hne_qv _ (vLevel_bitX1 q)) (hne_qv _ (vLevel_bitU q)) (by rw [hnLq_eq]; exact hvL) hv2,
              h2o v hv3 (hne_qv _ (vLevel_bitV q)) (hne_qv _ (vLevel_bitW q))]
        refine ⟨?_, ⟨by dsimp [p]; omega, ?_⟩, ?_, h4x2p, ?_, ?_, ?_⟩
        · intro hp; dsimp only
          rw [hkeep_p _ (by simp [vLevel, p]; omega) (by unfold bitL; simp [p, hp]) (by unfold bitX2; simp [p, hp]) (by unfold bitX3; simp [p, hp]),
              hkeep_p _ (by simp [vLevel, p]; omega) (by unfold bitL; simp [p, hp]) (by unfold bitX2; simp [p, hp]) (by unfold bitX3; simp [p, hp])]
          exact h1p.1 hp
        · rw [h4o _ (by unfold bitL bitX2; split_ifs <;> simp) (by unfold bitL bitX3; split_ifs <;> simp) (hne_p_q _ (vLevel_bitL p)).1]
          rw [← hnLq_eq, h3nLq]
        · rw [hkeep_p _ (vLevel_bitX0 p) (by unfold bitX0 bitL; split_ifs <;> simp) (by unfold bitX0 bitX2; split_ifs <;> simp) (by unfold bitX0 bitX3; split_ifs <;> simp)]
          exact h1p.2.2.1
        · rw [hkeep_p _ (vLevel_bitX4 p) (by unfold bitX4 bitL; split_ifs <;> simp) (by unfold bitX4 bitX2; split_ifs <;> simp) (by unfold bitX4 bitX3; split_ifs <;> simp)]
          exact h1p.2.2.2.2.1
        · rw [hkeep_p _ (vLevel_bitU p) (by unfold bitU bitL; split_ifs <;> simp) (by unfold bitU bitX2; split_ifs <;> simp) (by unfold bitU bitX3; split_ifs <;> simp)]
          exact h1p.2.2.2.2.2.1
        · rw [hkeep_p _ (vLevel_bitV p) (by unfold bitV bitL; split_ifs <;> simp) (by unfold bitV bitX2; split_ifs <;> simp) (by unfold bitV bitX3; split_ifs <;> simp)]
          exact h1p.2.2.2.2.2.2
      have hr_step : KReachable ⊤ (expProfile r k hk).rank k μ μ4 :=
        kReachable_trans hk (kReachable_trans hk (kReachable_trans hk hr1 (kReachable_single hk hs2)) hr3) (kReachable_single hk hs4)
      rcases ih (by omega) (by omega) μ4 h4q
          (fun j hj => BitAt_of_eq (hcalls j (by omega)) (fun v hv => h4_lvl_other v (by dsimp [p]; omega) (by dsimp [q]; omega))) with
          ⟨μ5, hr5, h5_0, h5_M0, h5_keep⟩
      refine ⟨μ5, kReachable_trans hk hr_step hr5, h5_0, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjm : j.val < m
        · exact h5_M0 j hj1 hjm
        · have hjp : j = p := Fin.ext (by dsimp [p]; omega)
          rw [hjp]; exact BitAt_of_eq h4p (fun v hv => h5_keep v (by dsimp [p] at hv; omega))
      · intro x hx
        rw [h5_keep x (by omega), h4_lvl_other x (by dsimp [p]; omega) (by dsimp [q]; omega)]


/-- `fill(n)` for `1 ≤ n ≤ r + 1`: turns `B_0 = ActL_M0, B_1..B_{n-1} = M0` into
`B_0 = ActL_M1, B_1..B_{n-1} = M1`, leaving all vertices of level `≥ n` unchanged. -/
private theorem reach_fill {r k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ), n ≤ r + 1 → 1 ≤ n → ∀ (μ : Matching (ExpV r k)),
      BitAt μ ⟨0, by omega⟩ .ActL_M0 →
      (∀ (j : Fin (r + 1)), 0 < j.val → j.val < n → BitAt μ j .M0) →
      ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
        BitAt μ' ⟨0, by omega⟩ .ActL_M1 ∧
        (∀ (j : Fin (r + 1)), 0 < j.val → j.val < n → BitAt μ' j .M1) ∧
        (∀ x, n ≤ vLevel x → μ'.val x = μ.val x) := by
  intro n
  induction n with
  | zero => intro _ hn0; omega
  | succ m ih =>
    intro hm _ μ h0 hM0
    by_cases hm0 : m = 0
    · subst hm0
      rcases reach_flip0 hk h0 with ⟨μ1, hr1, h1, h1lvl⟩
      exact ⟨μ1, hr1, h1, fun j hj1 hj2 => by omega, fun x hx => h1lvl x (by omega)⟩
    · set p : Fin (r + 1) := ⟨m, by omega⟩
      set q : Fin (r + 1) := ⟨m - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      -- 1. fill(m)
      rcases ih (by omega) hm1 μ h0 (fun j hj1 hj2 => hM0 j hj1 (by omega)) with
          ⟨μ1, hr1, h1_0, h1_M1, h1_keep⟩
      -- 2. carry_up(m)
      rcases reach_carry_up hk m (by omega) hm1 μ1 h1_0 h1_M1 with
          ⟨μ2, hr2, h2_call, h2_nL, h2_keep⟩
      have hnext_eq : nextL r k (m - 1) = bitL r k p := by
        have := bitNextL_eq_bitL (r := r) (k := k) q (by dsimp [q]; omega)
        simpa [bitNextL, p, q, show m - 1 + 1 = m by omega] using this
      have hM0p : BitAt μ p .M0 := hM0 p (by dsimp [p]; omega) (by dsimp [p]; omega)
      have h2_ActL : BitAt μ2 p .ActL_M0 := by
        have hneq_p : ∀ v, vLevel v = p.val → v ≠ bitL r k p → μ2.val v = μ.val v := by
          intro v hvl hne
          rw [h2_keep v (by dsimp [p] at hvl; omega) (by rw [hnext_eq]; exact hne),
              h1_keep v (by dsimp [p] at hvl; omega)]
        refine ⟨?_, by rw [← hnext_eq]; exact h2_nL, ?_, ?_, ?_, ?_, ?_⟩
        · intro hp; dsimp only
          rw [hneq_p _ (by simp [vLevel]; omega) (by unfold bitL; simp [hp]),
              hneq_p _ (by simp [vLevel]; omega) (by unfold bitL; simp [hp])]
          exact hM0p.1 hp
        · rw [hneq_p _ (vLevel_bitX0 p) (by unfold bitX0 bitL; split_ifs <;> simp)]; exact hM0p.2.2.1
        · rw [hneq_p _ (vLevel_bitX2 p) (by unfold bitX2 bitL; split_ifs <;> simp)]; exact hM0p.2.2.2.1
        · rw [hneq_p _ (vLevel_bitX4 p) (by unfold bitX4 bitL; split_ifs <;> simp)]; exact hM0p.2.2.2.2.1
        · rw [hneq_p _ (vLevel_bitU p)  (by unfold bitU  bitL; split_ifs <;> simp)]; exact hM0p.2.2.2.2.2.1
        · rw [hneq_p _ (vLevel_bitV p)  (by unfold bitV  bitL; split_ifs <;> simp)]; exact hM0p.2.2.2.2.2.2
      -- 3. ActL_M0 -> Act_x2_Up on p
      rcases reach_actL_to_actX2Up hk p h2_ActL with ⟨μ3, hr3, h3p, h3_lvl⟩
      have h3q : BitAt μ3 q .CallN :=
        BitAt_of_eq (h2_call q (by dsimp [q]; omega)) (fun v hv => h3_lvl v (by dsimp [p, q] at hv ⊢; omega))
      -- 4. Step (x2_p, v_q)
      have hm_x2v : (bitV r k q, 2 * k + 1) ∈ coreSpec r k (bitX2 r k p) ∧
          (bitX2 r k p, 1) ∈ coreSpec r k (bitV r k q) ∧
          (bitW r k q, k + 2) ∈ coreSpec r k (bitV r k q) := by
        have hpm : 0 < p.val := by dsimp [p]; omega
        have hqr : q.val < r := by dsimp [q]; omega
        refine ⟨by unfold bitX2; simp only [hpm, dite_true, coreSpec, prevV_eq_bitV]; simp [p, q], ?_, ?_⟩
        · unfold bitV bitX2; simp only [hpm, dite_true]; split_ifs with hq0
          · have hlt : q.val - 1 + 1 < r := by dsimp [q]; omega
            simp only [coreSpec, hlt, dite_true]
            have hidx : (⟨q.val - 1 + 1, hlt⟩ : Fin r) = ⟨p.val - 1, by omega⟩ := Fin.ext (by dsimp; have hpv : p.val = m := rfl; have hqv : q.val = m - 1 := rfl; omega)
            rw [hidx]; simp
          · have hlt : 0 < r := by dsimp [q] at hqr; omega
            simp only [coreSpec, hlt, dite_true]
            have hidx : (⟨0, hlt⟩ : Fin r) = ⟨p.val - 1, by omega⟩ := Fin.ext (by dsimp [p, q] at hq0 ⊢; omega)
            rw [hidx]; simp
        · unfold bitV bitW; split_ifs with hq0
          · have hlt : q.val - 1 + 1 < r := by dsimp [q]; omega
            simp [coreSpec, hlt]
          · have hlt : 0 < r := by dsimp [q] at hqr; omega
            simp [coreSpec, hlt]
      rcases kStep_of_core_single hk (isPad_bitX2 p) (isPad_bitV q) h3p.2.2.2.1 h3q.2.2.2.2.2
          hm_x2v.1 hm_x2v.2.1 hm_x2v.2.2 (by omega) with ⟨μ4, hs4, h4x2p, h4vq, h4wq, h4o⟩
      have hne_q_p : ∀ v, vLevel v = q.val → v ≠ bitX2 r k p := fun v hv heq => by
        have := congrArg vLevel heq; rw [hv, vLevel_bitX2] at this; dsimp [p, q] at this; omega
      have hne_p_q : ∀ v, vLevel v = p.val → v ≠ bitV r k q ∧ v ≠ bitW r k q := fun v hv =>
        ⟨fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitV] at this; dsimp [p, q] at this; omega,
         fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitW] at this; dsimp [p, q] at this; omega⟩
      -- 5. Unwind q with nextL q = bitL p, matched to bitX1 p at rank k + 1
      have hnLq_eq : bitNextL r k q = bitL r k p := by simpa [bitNextL, q] using hnext_eq
      have h4nL : μ4.val (bitNextL r k q) = bitX1 r k p := by
        rw [hnLq_eq, h4o _ (by unfold bitL bitX2; split_ifs <;> simp)
          (hne_p_q _ (vLevel_bitL p)).1 (hne_p_q _ (vLevel_bitL p)).2]; exact h3p.2.1
      have hmq4 : (bitX1 r k p, k + 1) ∈ coreSpec r k (bitNextL r k q) := by
        rw [hnLq_eq]; unfold bitL bitX1; simp [show 0 < p.val by dsimp [p]; omega, coreSpec]
      have h4x0q : μ4.val (bitX0 r k q) = bitX5 r k q := by
        rw [h4o _ (hne_q_p _ (vLevel_bitX0 q)) (by unfold bitX0 bitV; split_ifs <;> simp)
          (by unfold bitX0 bitW; split_ifs <;> simp)]; exact h3q.2.2.1
      have h4x1q : μ4.val (bitX1 r k q) = bitU r k q := by
        rw [h4o _ (hne_q_p _ (vLevel_bitX1 q)) (by unfold bitX1 bitV; split_ifs <;> simp)
          (by unfold bitX1 bitW; split_ifs <;> simp)]; exact h3q.2.2.2.1
      rcases reach_unwind_raw hk q h4wq h4x0q h4x1q h4nL
          (by rw [vLevel_bitX1]; dsimp [p, q]; omega) hmq4 (by omega) with
          ⟨μ5, hr5, h5x0q, h5x5q, h5uq, h5nLq, h5x1p, h5o⟩
      -- 6. Step (x1_p, x2_p) where μ5(x2_p) = v_q
      have h5x2p : μ5.val (bitX2 r k p) = bitV r k q := by
        have hlv_p : ∀ v, vLevel v = q.val → bitX2 r k p ≠ v := fun v hv heq => by
          have := congrArg vLevel heq; rw [vLevel_bitX2, hv] at this; dsimp [p, q] at this; omega
        rw [h5o _ (hlv_p _ (vLevel_bitW q)) (hlv_p _ (vLevel_bitX5 q)) (hlv_p _ (vLevel_bitX0 q))
          (hlv_p _ (vLevel_bitX1 q)) (hlv_p _ (vLevel_bitU q))
          (by rw [hnLq_eq]; unfold bitX2 bitL; split_ifs <;> simp)
          (by unfold bitX2 bitX1; split_ifs <;> simp), h4x2p]
      have hm_x1x2 : (bitX2 r k p, k + 2) ∈ coreSpec r k (bitX1 r k p) ∧
          (bitX1 r k p, k + 1) ∈ coreSpec r k (bitX2 r k p) ∧
          (bitV r k q, 2 * k + 1) ∈ coreSpec r k (bitX2 r k p) := by
        have hpm : 0 < p.val := by dsimp [p]; omega
        refine ⟨by unfold bitX1 bitX2; simp [hpm, coreSpec],
                by unfold bitX2 bitX1; simp [hpm, coreSpec], hm_x2v.1⟩
      rcases kStep_of_core_single hk (isPad_bitX1 p) (isPad_bitX2 p) h5x1p h5x2p
          hm_x1x2.1 hm_x1x2.2.1 hm_x1x2.2.2 (by omega) with ⟨μ6, hs6, h6x1p, h6x2p, h6vq, h6o⟩
      -- Now μ6 has q in Act_v_N, p in M1, j < m - 1 in CallN, and levels > m unchanged from μ.
      have h6_lvl_gt : ∀ x, m + 1 ≤ vLevel x → μ6.val x = μ.val x := by
        intro x hx
        have hxp : vLevel x ≠ p.val := by dsimp [p]; omega
        have hxq : vLevel x ≠ q.val := by dsimp [q]; omega
        rw [h6o x (fun h => hxp (h ▸ vLevel_bitX1 p)) (fun h => hxp (h ▸ vLevel_bitX2 p)) (fun h => hxq (h ▸ vLevel_bitV q)),
            h5o x (fun h => hxq (h ▸ vLevel_bitW q)) (fun h => hxq (h ▸ vLevel_bitX5 q))
              (fun h => hxq (h ▸ vLevel_bitX0 q)) (fun h => hxq (h ▸ vLevel_bitX1 q))
              (fun h => hxq (h ▸ vLevel_bitU q)) (fun h => hxp (by rw [h, hnLq_eq, vLevel_bitL]))
              (fun h => hxp (h ▸ vLevel_bitX1 p)),
            h4o x (fun h => hxp (h ▸ vLevel_bitX2 p)) (fun h => hxq (h ▸ vLevel_bitV q)) (fun h => hxq (h ▸ vLevel_bitW q)),
            h3_lvl x hxp,
            h2_keep x (by omega) (fun h => hxp (by rw [h, hnext_eq, vLevel_bitL])),
            h1_keep x (by omega)]
      have h6_lvl_lt : ∀ x, vLevel x < m - 1 → μ6.val x = μ2.val x := by
        intro x hx
        have hxp : vLevel x ≠ p.val := by dsimp [p]; omega
        have hxq : vLevel x ≠ q.val := by dsimp [q]; omega
        rw [h6o x (fun h => hxp (h ▸ vLevel_bitX1 p)) (fun h => hxp (h ▸ vLevel_bitX2 p)) (fun h => hxq (h ▸ vLevel_bitV q)),
            h5o x (fun h => hxq (h ▸ vLevel_bitW q)) (fun h => hxq (h ▸ vLevel_bitX5 q))
              (fun h => hxq (h ▸ vLevel_bitX0 q)) (fun h => hxq (h ▸ vLevel_bitX1 q))
              (fun h => hxq (h ▸ vLevel_bitU q)) (fun h => hxp (by rw [h, hnLq_eq, vLevel_bitL]))
              (fun h => hxp (h ▸ vLevel_bitX1 p)),
            h4o x (fun h => hxp (h ▸ vLevel_bitX2 p)) (fun h => hxq (h ▸ vLevel_bitV q)) (fun h => hxq (h ▸ vLevel_bitW q)),
            h3_lvl x hxp]
      have h6q : BitAt μ6 q .Act_v_N := by
        have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitV r k q → v ≠ bitW r k q →
            v ≠ bitX5 r k q → v ≠ bitX0 r k q → v ≠ bitX1 r k q → v ≠ bitU r k q → μ6.val v = μ3.val v := by
          intro v hv hvv hvw hv5 hv0 hv1 hvu
          rw [h6o v (fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX1] at this; dsimp [p, q] at this; omega)
                    (fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX2] at this; dsimp [p, q] at this; omega) hvv,
              h5o v hvw hv5 hv0 hv1 hvu
                    (fun h => by have := congrArg vLevel h; rw [hv, hnLq_eq, vLevel_bitL] at this; dsimp [p, q] at this; omega)
                    (fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX1] at this; dsimp [p, q] at this; omega),
              h4o v (hne_q_p v hv) hvv hvw]
        have hne_q_p2 : ∀ v, vLevel v = q.val → v ≠ bitX1 r k p ∧ v ≠ bitX2 r k p := fun v hv =>
          ⟨fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX1] at this; dsimp [p, q] at this; omega,
           fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX2] at this; dsimp [p, q] at this; omega⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h6vq⟩
        · intro hq; dsimp only
          rw [hkeep_q _ (by simp [vLevel]; omega) (by unfold bitV; simp [hq]) (by unfold bitW; simp [hq])
                (by unfold bitX5; simp [hq]) (by unfold bitX0; simp [hq]) (by unfold bitX1; simp [hq]) (by unfold bitU; simp [hq]),
              hkeep_q _ (by simp [vLevel]; omega) (by unfold bitV; simp [hq]) (by unfold bitW; simp [hq])
                (by unfold bitX5; simp [hq]) (by unfold bitX0; simp [hq]) (by unfold bitX1; simp [hq]) (by unfold bitU; simp [hq])]
          exact h3q.1 hq
        · rw [hkeep_q _ (vLevel_bitL q) (by unfold bitL bitV; split_ifs <;> simp) (by unfold bitL bitW; split_ifs <;> simp)
            (by unfold bitL bitX5; split_ifs <;> simp) (by unfold bitL bitX0; split_ifs <;> simp)
            (by unfold bitL bitX1; split_ifs <;> simp) (by unfold bitL bitU; split_ifs <;> simp)]; exact h3q.2.1
        · rw [h6o _ (hne_q_p2 _ (vLevel_bitX0 q)).1 (hne_q_p2 _ (vLevel_bitX0 q)).2 (by unfold bitX0 bitV; split_ifs <;> simp), h5x0q]
        · rw [hkeep_q _ (vLevel_bitX3 q) (by unfold bitX3 bitV; split_ifs <;> simp) (by unfold bitX3 bitW; split_ifs <;> simp)
            (by unfold bitX3 bitX5; split_ifs <;> simp) (by unfold bitX3 bitX0; split_ifs <;> simp)
            (by unfold bitX3 bitX1; split_ifs <;> simp) (by unfold bitX3 bitU; split_ifs <;> simp)]; exact h3q.2.2.2.2.1
        · rw [h6o _ (hne_q_p2 _ (vLevel_bitX5 q)).1 (hne_q_p2 _ (vLevel_bitX5 q)).2 (by unfold bitX5 bitV; split_ifs <;> simp), h5x5q]
        · rw [h6o _ (hne_q_p2 _ (vLevel_bitU q)).1 (hne_q_p2 _ (vLevel_bitU q)).2 (by unfold bitU bitV; split_ifs <;> simp), h5uq]
      have h6p : BitAt μ6 p .M1 := by
        have hkeep_p : ∀ v, vLevel v = p.val → v ≠ bitL r k p → v ≠ bitX1 r k p → v ≠ bitX2 r k p → μ6.val v = μ3.val v := by
          intro v hv hvL hv1 hv2
          have hne_qv : ∀ w, vLevel w = q.val → v ≠ w := fun w hw heq => by
            have := congrArg vLevel heq; rw [hv, hw] at this; dsimp [p, q] at this; omega
          rw [h6o v hv1 hv2 (hne_qv _ (vLevel_bitV q)),
              h5o v (hne_qv _ (vLevel_bitW q)) (hne_qv _ (vLevel_bitX5 q)) (hne_qv _ (vLevel_bitX0 q))
                    (hne_qv _ (vLevel_bitX1 q)) (hne_qv _ (vLevel_bitU q)) (by rw [hnLq_eq]; exact hvL) hv1,
              h4o v hv2 (hne_qv _ (vLevel_bitV q)) (hne_qv _ (vLevel_bitW q))]
        refine ⟨?_, ⟨by dsimp [p]; omega, ?_⟩, ?_, h6x1p, ?_, ?_, ?_⟩
        · intro hp; dsimp only
          rw [hkeep_p _ (by simp [vLevel]; omega) (by unfold bitL; simp [hp]) (by unfold bitX1; simp [hp]) (by unfold bitX2; simp [hp]),
              hkeep_p _ (by simp [vLevel]; omega) (by unfold bitL; simp [hp]) (by unfold bitX1; simp [hp]) (by unfold bitX2; simp [hp])]
          exact h3p.1 hp
        · rw [h6o _ (by unfold bitL bitX1; split_ifs <;> simp) (by unfold bitL bitX2; split_ifs <;> simp) (hne_p_q _ (vLevel_bitL p)).1]
          rw [← hnLq_eq, h5nLq]
        · rw [hkeep_p _ (vLevel_bitX0 p) (by unfold bitX0 bitL; split_ifs <;> simp) (by unfold bitX0 bitX1; split_ifs <;> simp) (by unfold bitX0 bitX2; split_ifs <;> simp)]
          exact h3p.2.2.1
        · rw [hkeep_p _ (vLevel_bitX3 p) (by unfold bitX3 bitL; split_ifs <;> simp) (by unfold bitX3 bitX1; split_ifs <;> simp) (by unfold bitX3 bitX2; split_ifs <;> simp)]
          exact h3p.2.2.2.2.1
        · rw [hkeep_p _ (vLevel_bitU p) (by unfold bitU bitL; split_ifs <;> simp) (by unfold bitU bitX1; split_ifs <;> simp) (by unfold bitU bitX2; split_ifs <;> simp)]
          exact h3p.2.2.2.2.2.1
        · rw [hkeep_p _ (vLevel_bitV p) (by unfold bitV bitL; split_ifs <;> simp) (by unfold bitV bitX1; split_ifs <;> simp) (by unfold bitV bitX2; split_ifs <;> simp)]
          exact h3p.2.2.2.2.2.2
      -- 7. return_down(m)
      rcases reach_return_down hk m (by omega) hm1 μ6 h6q
          (fun j hj => BitAt_of_eq (h2_call j (by omega)) (fun v hv => h6_lvl_lt v (by omega))) with
          ⟨μ7, hr7, h7_0, h7_M0, h7_keep⟩
      -- 8. fill(m) again
      rcases ih (by omega) hm1 μ7 h7_0 h7_M0 with ⟨μ8, hr8, h8_0, h8_M1, h8_keep⟩
      have hr_all : KReachable ⊤ (expProfile r k hk).rank k μ μ8 :=
        kReachable_trans hk (kReachable_trans hk (kReachable_trans hk (kReachable_trans hk
          (kReachable_trans hk (kReachable_trans hk (kReachable_trans hk hr1 hr2) hr3)
            (kReachable_single hk hs4)) hr5) (kReachable_single hk hs6)) hr7) hr8
      refine ⟨μ8, hr_all, h8_0, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjm : j.val < m
        · exact h8_M1 j hj1 hjm
        · have hjp : j = p := Fin.ext (by dsimp [p]; omega)
          rw [hjp]
          exact BitAt_of_eq h6p (fun v hv => by rw [h8_keep v (by dsimp [p] at hv; omega), h7_keep v (by dsimp [p] at hv; omega)])
      · intro x hx
        rw [h8_keep x (by omega), h7_keep x (by omega), h6_lvl_gt x hx]


/-- Phase 2 bypass climb: starting from `B_0..B_{n-2}` in `{UnwN, UnwC}`, `B_{n-1}` in `{CallN, CallC}`,
`nextL (n - 1)` single, and `B_n..B_r` in `M0` (with `B_n` in `ActL_M0` if `n ≤ r`), reaches a matching
with `B_0..B_{r-1}` in `{UnwN, UnwC}`, `B_r` in `{CallN, CallC}`, `Lt` single, and levels `≥ r + 1` (other than `Lt`) unchanged. -/
private theorem reach_phase2_climb {r k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ) (hn : n ≤ r + 1), 1 ≤ n → ∀ (μ : Matching (ExpV r k)),
      (∀ (j : Fin (r + 1)), j.val < n - 1 → BitAt μ j .UnwN ∨ BitAt μ j .UnwC) →
      (BitAt μ ⟨n - 1, by omega⟩ .CallN ∨ BitAt μ ⟨n - 1, by omega⟩ .CallC) →
      μ.val (nextL r k (n - 1)) = nextL r k (n - 1) →
      (∀ (j : Fin (r + 1)), n ≤ j.val → BitAt μ j .M0 ∨ (j.val = n ∧ BitAt μ j .ActL_M0)) →
      ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
        (∀ (j : Fin (r + 1)), j.val < r → BitAt μ' j .UnwN ∨ BitAt μ' j .UnwC) ∧
        (BitAt μ' (Fin.last r) .CallN ∨ BitAt μ' (Fin.last r) .CallC) ∧
        μ'.val (.top .Lt) = .top .Lt ∧
        (∀ x, r + 1 ≤ vLevel x → x ≠ .top .Lt → μ'.val x = μ.val x) := by
  intro n
  -- Induct downward on (r + 1 - n) via strong induction on d := r + 1 - n
  suffices ∀ (d n : ℕ) (hn : n ≤ r + 1), r + 1 - n = d → 1 ≤ n → ∀ (μ : Matching (ExpV r k)),
      (∀ (j : Fin (r + 1)), j.val < n - 1 → BitAt μ j .UnwN ∨ BitAt μ j .UnwC) →
      (BitAt μ ⟨n - 1, by omega⟩ .CallN ∨ BitAt μ ⟨n - 1, by omega⟩ .CallC) →
      μ.val (nextL r k (n - 1)) = nextL r k (n - 1) →
      (∀ (j : Fin (r + 1)), n ≤ j.val → BitAt μ j .M0 ∨ (j.val = n ∧ BitAt μ j .ActL_M0)) →
      ∃ μ', KReachable ⊤ (expProfile r k hk).rank k μ μ' ∧
        (∀ (j : Fin (r + 1)), j.val < r → BitAt μ' j .UnwN ∨ BitAt μ' j .UnwC) ∧
        (BitAt μ' (Fin.last r) .CallN ∨ BitAt μ' (Fin.last r) .CallC) ∧
        μ'.val (.top .Lt) = .top .Lt ∧
        (∀ x, r + 1 ≤ vLevel x → x ≠ .top .Lt → μ'.val x = μ.val x) by
    intro hn hn1 μ h1 h2 h3 h4; exact this (r + 1 - n) n hn rfl hn1 μ h1 h2 h3 h4
  intro d
  induction d with
  | zero =>
    intro n hn hd _ μ h1 h2 h3 _
    have hnr : n = r + 1 := by omega
    subst hnr
    have hlt : nextL r k (r + 1 - 1) = .top .Lt := by unfold nextL; simp
    have hlast : (⟨r + 1 - 1, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp)
    rw [hlt] at h3; rw [hlast] at h2
    exact ⟨μ, Relation.ReflTransGen.refl, fun j hj => h1 j (by omega), h2, h3, fun _ _ _ => rfl⟩
  | succ d' ih =>
    intro n hn hd hn1 μ h1 h2 h3 h4
    set p : Fin (r + 1) := ⟨n, by omega⟩
    set q : Fin (r + 1) := ⟨n - 1, by omega⟩
    have hnext_eq : nextL r k (n - 1) = bitL r k p := by
      have := bitNextL_eq_bitL (r := r) (k := k) q (by dsimp [q]; omega)
      simpa [bitNextL, p, q, show n - 1 + 1 = n by omega] using this
    have hp_act : BitAt μ p .ActL_M0 := by
      rcases h4 p (by dsimp [p]; omega) with hM0 | ⟨_, hAct⟩
      · exfalso
        have h1L : μ.val (bitL r k p) = bitL r k p := by rw [← hnext_eq]; exact h3
        rcases hM0.2.1 with ⟨_, h2L⟩
        rw [h1L] at h2L
        have := congrArg vLevel h2L
        rw [vLevel_bitL, vLevel_bitU] at this; dsimp [p] at this; omega
      · exact hAct
    -- 1. ActL_M0 -> Act_x2_Up on p
    rcases reach_actL_to_actX2Up hk p hp_act with ⟨μ1, hr1, h1p, h1lvl⟩
    have h1q : BitAt μ1 q .CallN ∨ BitAt μ1 q .CallC := by
      have hfq : ∀ v, vLevel v = q.val → μ1.val v = μ.val v := fun v hv => h1lvl v (by dsimp [p, q] at hv ⊢; omega)
      exact h2.imp (fun h => BitAt_of_eq h hfq) (fun h => BitAt_of_eq h hfq)
    -- 2. (x2_p, v_q)
    have h1vq : μ1.val (bitV r k q) = bitW r k q := by rcases h1q with h | h; exact h.2.2.2.2.2; exact h.2.2.2.2.2.2
    have h1x0q : μ1.val (bitX0 r k q) = bitX5 r k q := by rcases h1q with h | h; exact h.2.2.1; exact h.2.2.1
    have h1x1q : μ1.val (bitX1 r k q) = bitU r k q := by rcases h1q with h | h; exact h.2.2.2.1; exact h.2.2.2.1
    have h1x3q : μ1.val (bitX3 r k q) = bitX4 r k q := by rcases h1q with h | h; exact h.2.2.2.2.1; exact h.2.2.2.2.2.1
    have hm_x2v : (bitV r k q, 2 * k + 1) ∈ coreSpec r k (bitX2 r k p) ∧
        (bitX2 r k p, 1) ∈ coreSpec r k (bitV r k q) ∧
        (bitW r k q, k + 2) ∈ coreSpec r k (bitV r k q) := by
      have hpm : 0 < p.val := by dsimp [p]; omega
      have hqr : q.val < r := by dsimp [q]; omega
      refine ⟨by unfold bitX2; simp only [hpm, dite_true, coreSpec, prevV_eq_bitV]; simp [p, q], ?_, ?_⟩
      · unfold bitV bitX2; simp only [hpm, dite_true]; split_ifs with hq0
        · have hlt : q.val - 1 + 1 < r := by dsimp [q]; omega
          simp only [coreSpec, hlt, dite_true]
          have hidx : (⟨q.val - 1 + 1, hlt⟩ : Fin r) = ⟨p.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; have hpv : p.val = n := rfl; have hqv : q.val = n - 1 := rfl; omega)
          rw [hidx]; simp
        · have hlt : 0 < r := by dsimp [q] at hqr; omega
          simp only [coreSpec, hlt, dite_true]
          have hidx : (⟨0, hlt⟩ : Fin r) = ⟨p.val - 1, by omega⟩ :=
            Fin.ext (by dsimp [p, q] at hq0 ⊢; omega)
          rw [hidx]; simp
      · unfold bitV bitW; split_ifs with hq0
        · have hlt : q.val - 1 + 1 < r := by dsimp [q]; omega
          simp [coreSpec, hlt]
        · have hlt : 0 < r := by dsimp [q] at hqr; omega
          simp [coreSpec, hlt]
    rcases kStep_of_core_single hk (isPad_bitX2 p) (isPad_bitV q) h1p.2.2.2.1 h1vq
        hm_x2v.1 hm_x2v.2.1 hm_x2v.2.2 (by omega) with ⟨μ2, hs2, h2x2p, h2vq, h2wq, h2o⟩
    have hne_q_p : ∀ v, vLevel v = q.val → v ≠ bitX2 r k p := fun v hv heq => by
      have := congrArg vLevel heq; rw [hv, vLevel_bitX2] at this; dsimp [p, q] at this; omega
    have hne_p_q : ∀ v, vLevel v = p.val → v ≠ bitV r k q ∧ v ≠ bitW r k q := fun v hv =>
      ⟨fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitV] at this; dsimp [p, q] at this; omega,
       fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitW] at this; dsimp [p, q] at this; omega⟩
    -- 3. Unwind q with nextL q = bitL p, matched to bitX1 p at rank k + 1
    have hnLq_eq : bitNextL r k q = bitL r k p := by simpa [bitNextL, q] using hnext_eq
    have h2nL : μ2.val (bitNextL r k q) = bitX1 r k p := by
      rw [hnLq_eq, h2o _ (by unfold bitL bitX2; split_ifs <;> simp)
        (hne_p_q _ (vLevel_bitL p)).1 (hne_p_q _ (vLevel_bitL p)).2]; exact h1p.2.1
    have hmq2 : (bitX1 r k p, k + 1) ∈ coreSpec r k (bitNextL r k q) := by
      rw [hnLq_eq]; unfold bitL bitX1; simp [show 0 < p.val by dsimp [p]; omega, coreSpec]
    have h2x0q : μ2.val (bitX0 r k q) = bitX5 r k q := by
      rw [h2o _ (hne_q_p _ (vLevel_bitX0 q)) (by unfold bitX0 bitV; split_ifs <;> simp)
        (by unfold bitX0 bitW; split_ifs <;> simp)]; exact h1x0q
    have h2x1q : μ2.val (bitX1 r k q) = bitU r k q := by
      rw [h2o _ (hne_q_p _ (vLevel_bitX1 q)) (by unfold bitX1 bitV; split_ifs <;> simp)
        (by unfold bitX1 bitW; split_ifs <;> simp)]; exact h1x1q
    rcases reach_unwind_raw hk q h2wq h2x0q h2x1q h2nL
        (by rw [vLevel_bitX1]; dsimp [p, q]; omega) hmq2 (by omega) with
        ⟨μ3, hr3, h3x0q, h3x5q, h3uq, h3nLq, h3x1p, h3o⟩
    -- 4. Step (x1_p, u_p) freeing bitNextL p
    have h3up : μ3.val (bitU r k p) = bitNextL r k p := by
      have hne_qv : ∀ w, vLevel w = q.val → bitU r k p ≠ w := fun w hw heq => by
        have := congrArg vLevel heq; rw [vLevel_bitU, hw] at this; dsimp [p, q] at this; omega
      rw [h3o _ (hne_qv _ (vLevel_bitW q)) (hne_qv _ (vLevel_bitX5 q)) (hne_qv _ (vLevel_bitX0 q))
        (hne_qv _ (vLevel_bitX1 q)) (hne_qv _ (vLevel_bitU q))
        (by rw [hnLq_eq]; unfold bitU bitL; split_ifs <;> simp)
        (by unfold bitU bitX1; split_ifs <;> simp),
        h2o _ (by unfold bitU bitX2; split_ifs <;> simp) (hne_p_q _ (vLevel_bitU p)).1 (hne_p_q _ (vLevel_bitU p)).2]
      exact h1p.2.2.2.2.2.1
    have hm_x1u : (bitU r k p, 2 * k + 1) ∈ coreSpec r k (bitX1 r k p) ∧
        (bitX1 r k p, 1) ∈ coreSpec r k (bitU r k p) ∧
        (bitNextL r k p, k + 1) ∈ coreSpec r k (bitU r k p) := by
      have hpm : 0 < p.val := by dsimp [p]; omega
      refine ⟨by unfold bitX1 bitU; simp [hpm, coreSpec],
              by unfold bitU bitX1; simp [hpm, coreSpec], ?_⟩
      unfold bitU bitNextL; simp only [hpm, dite_true, coreSpec, show p.val - 1 + 1 = p.val by omega]; simp
    rcases kStep_of_core_single hk (isPad_bitX1 p) (isPad_bitU p) h3x1p h3up
        hm_x1u.1 hm_x1u.2.1 hm_x1u.2.2 (by omega) with ⟨μ4, hs4, h4x1p, h4up, h4nLp, h4o⟩
    -- Now check μ4 satisfies invariant at n + 1.
    have h4_eq_other : ∀ x, vLevel x ≠ p.val → vLevel x ≠ q.val → x ≠ bitNextL r k p → μ4.val x = μ.val x := by
      intro x hxp hxq hxn
      rw [h4o x (fun h => hxp (h ▸ vLevel_bitX1 p)) (fun h => hxp (h ▸ vLevel_bitU p)) hxn,
          h3o x (fun h => hxq (h ▸ vLevel_bitW q)) (fun h => hxq (h ▸ vLevel_bitX5 q))
            (fun h => hxq (h ▸ vLevel_bitX0 q)) (fun h => hxq (h ▸ vLevel_bitX1 q))
            (fun h => hxq (h ▸ vLevel_bitU q)) (fun h => hxp (by rw [h, hnLq_eq, vLevel_bitL]))
            (fun h => hxp (h ▸ vLevel_bitX1 p)),
          h2o x (fun h => hxp (h ▸ vLevel_bitX2 p)) (fun h => hxq (h ▸ vLevel_bitV q)) (fun h => hxq (h ▸ vLevel_bitW q)),
          h1lvl x hxp]
    have hne_q_p4 : ∀ v, vLevel v = q.val → v ≠ bitX1 r k p ∧ v ≠ bitU r k p ∧ v ≠ bitNextL r k p := fun v hv =>
      ⟨fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitX1] at this; dsimp [p, q] at this; omega,
       fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitU] at this; dsimp [p, q] at this; omega,
       fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitNextL] at this; dsimp [p, q] at this; omega⟩
    have hkeep_q4 : ∀ v, vLevel v = q.val → v ≠ bitV r k q → v ≠ bitW r k q →
        v ≠ bitX5 r k q → v ≠ bitX0 r k q → v ≠ bitX1 r k q → v ≠ bitU r k q → μ4.val v = μ1.val v := by
      intro v hv hvv hvw hv5 hv0 hv1 hvu
      rw [h4o v (hne_q_p4 v hv).1 (hne_q_p4 v hv).2.1 (hne_q_p4 v hv).2.2,
          h3o v hvw hv5 hv0 hv1 hvu
            (fun h => by have := congrArg vLevel h; rw [hv, hnLq_eq, vLevel_bitL] at this; dsimp [p, q] at this; omega)
            (hne_q_p4 v hv).1,
          h2o v (hne_q_p v hv) hvv hvw]
    have h4vq : BitVRet μ4 q := by
      have hv4 : μ4.val (bitV r k q) = bitX2 r k p := by
        rw [h4o _ (hne_q_p4 _ (vLevel_bitV q)).1 (hne_q_p4 _ (vLevel_bitV q)).2.1 (hne_q_p4 _ (vLevel_bitV q)).2.2,
            h3o _ (by unfold bitV bitW; split_ifs <;> simp) (by unfold bitV bitX5; split_ifs <;> simp)
              (by unfold bitV bitX0; split_ifs <;> simp) (by unfold bitV bitX1; split_ifs <;> simp)
              (by unfold bitV bitU; split_ifs <;> simp)
              (fun h => by have := congrArg vLevel h; rw [vLevel_bitV, hnLq_eq, vLevel_bitL] at this; dsimp [p, q] at this; omega)
              (hne_q_p4 _ (vLevel_bitV q)).1, h2vq]
      unfold BitVRet
      have hqr : q.val < r := by dsimp [q]; omega
      simp only [hqr, dite_true]; left
      have hpeq : (⟨q.val + 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by dsimp [p, q]; omega)
      rw [hpeq]; exact hv4
    have h4x0q : μ4.val (bitX0 r k q) = bitX1 r k q := by
      rw [h4o _ (hne_q_p4 _ (vLevel_bitX0 q)).1 (hne_q_p4 _ (vLevel_bitX0 q)).2.1 (hne_q_p4 _ (vLevel_bitX0 q)).2.2, h3x0q]
    have h4x3q : μ4.val (bitX3 r k q) = bitX4 r k q := by
      rw [hkeep_q4 _ (vLevel_bitX3 q) (by unfold bitX3 bitV; split_ifs <;> simp) (by unfold bitX3 bitW; split_ifs <;> simp)
        (by unfold bitX3 bitX5; split_ifs <;> simp) (by unfold bitX3 bitX0; split_ifs <;> simp)
        (by unfold bitX3 bitX1; split_ifs <;> simp) (by unfold bitX3 bitU; split_ifs <;> simp)]; exact h1x3q
    have h4x5q : μ4.val (bitX5 r k q) = bitW r k q := by
      rw [h4o _ (hne_q_p4 _ (vLevel_bitX5 q)).1 (hne_q_p4 _ (vLevel_bitX5 q)).2.1 (hne_q_p4 _ (vLevel_bitX5 q)).2.2, h3x5q]
    have h4uq : μ4.val (bitU r k q) = bitNextL r k q := by
      rw [h4o _ (hne_q_p4 _ (vLevel_bitU q)).1 (hne_q_p4 _ (vLevel_bitU q)).2.1 (hne_q_p4 _ (vLevel_bitU q)).2.2, h3uq]
    have h4Tq : TrapRest μ4 q := by
      intro hq; dsimp only
      rw [hkeep_q4 _ (by simp [vLevel]; omega) (by unfold bitV; simp [hq]) (by unfold bitW; simp [hq])
            (by unfold bitX5; simp [hq]) (by unfold bitX0; simp [hq]) (by unfold bitX1; simp [hq]) (by unfold bitU; simp [hq]),
          hkeep_q4 _ (by simp [vLevel]; omega) (by unfold bitV; simp [hq]) (by unfold bitW; simp [hq])
            (by unfold bitX5; simp [hq]) (by unfold bitX0; simp [hq]) (by unfold bitX1; simp [hq]) (by unfold bitU; simp [hq])]
      rcases h1q with h | h; exact h.1 hq; exact h.1 hq
    have h4q_unw : BitAt μ4 q .UnwN ∨ BitAt μ4 q .UnwC := by
      have hLq : μ4.val (bitL r k q) = μ1.val (bitL r k q) :=
        hkeep_q4 _ (vLevel_bitL q) (by unfold bitL bitV; split_ifs <;> simp) (by unfold bitL bitW; split_ifs <;> simp)
          (by unfold bitL bitX5; split_ifs <;> simp) (by unfold bitL bitX0; split_ifs <;> simp)
          (by unfold bitL bitX1; split_ifs <;> simp) (by unfold bitL bitU; split_ifs <;> simp)
      have hx2q : μ4.val (bitX2 r k q) = μ1.val (bitX2 r k q) :=
        hkeep_q4 _ (vLevel_bitX2 q) (by unfold bitX2 bitV; split_ifs <;> simp) (by unfold bitX2 bitW; split_ifs <;> simp)
          (by unfold bitX2 bitX5; split_ifs <;> simp) (by unfold bitX2 bitX0; split_ifs <;> simp)
          (by unfold bitX2 bitX1; split_ifs <;> simp) (by unfold bitX2 bitU; split_ifs <;> simp)
      rcases h1q with hN | hC
      · left; exact ⟨h4Tq, hLq.trans hN.2.1, h4x0q, h4x3q, h4x5q, h4uq, h4vq⟩
      · right; exact ⟨h4Tq, by rcases hC.2.1 with ⟨h, he⟩; exact ⟨h, hLq.trans he⟩,
          by rcases hC.2.2.2.2.1 with ⟨h, he⟩; exact ⟨h, hx2q.trans he⟩, h4x0q, h4x3q, h4x5q, h4uq, h4vq⟩
    have h4p_callC : BitAt μ4 p .CallC := by
      have hkeep_p : ∀ v, vLevel v = p.val → v ≠ bitL r k p → v ≠ bitX1 r k p → v ≠ bitX2 r k p → v ≠ bitU r k p → μ4.val v = μ1.val v := by
        intro v hv hvL hv1 hv2 hvu
        have hne_qv : ∀ w, vLevel w = q.val → v ≠ w := fun w hw heq => by
          have := congrArg vLevel heq; rw [hv, hw] at this; dsimp [p, q] at this; omega
        have hne_nLp : v ≠ bitNextL r k p := fun h => by
          have := congrArg vLevel h; rw [hv, vLevel_bitNextL] at this; omega
        rw [h4o v hv1 hvu hne_nLp,
            h3o v (hne_qv _ (vLevel_bitW q)) (hne_qv _ (vLevel_bitX5 q)) (hne_qv _ (vLevel_bitX0 q))
              (hne_qv _ (vLevel_bitX1 q)) (hne_qv _ (vLevel_bitU q)) (by rw [hnLq_eq]; exact hvL) hv1,
            h2o v hv2 (hne_qv _ (vLevel_bitV q)) (hne_qv _ (vLevel_bitW q))]
      have hne_nLp : ∀ v, vLevel v = p.val → v ≠ bitNextL r k p := fun v hv h => by
        have := congrArg vLevel h; rw [hv, vLevel_bitNextL] at this; omega
      refine ⟨?_, ⟨by dsimp [p]; omega, ?_⟩, ?_, h4x1p, ⟨by dsimp [p]; omega, ?_⟩, ?_, ?_⟩
      · intro hp; dsimp only
        rw [hkeep_p _ (by simp [vLevel]; omega) (by unfold bitL; simp [hp]) (by unfold bitX1; simp [hp]) (by unfold bitX2; simp [hp]) (by unfold bitU; simp [hp]),
            hkeep_p _ (by simp [vLevel]; omega) (by unfold bitL; simp [hp]) (by unfold bitX1; simp [hp]) (by unfold bitX2; simp [hp]) (by unfold bitU; simp [hp])]
        exact h1p.1 hp
      · rw [h4o _ (by unfold bitL bitX1; split_ifs <;> simp) (by unfold bitL bitU; split_ifs <;> simp) (hne_nLp _ (vLevel_bitL p)),
            ← hnLq_eq, h3nLq]
      · rw [hkeep_p _ (vLevel_bitX0 p) (by unfold bitX0 bitL; split_ifs <;> simp) (by unfold bitX0 bitX1; split_ifs <;> simp)
            (by unfold bitX0 bitX2; split_ifs <;> simp) (by unfold bitX0 bitU; split_ifs <;> simp)]; exact h1p.2.2.1
      · rw [h4o _ (by unfold bitX2 bitX1; split_ifs <;> simp) (by unfold bitX2 bitU; split_ifs <;> simp) (hne_nLp _ (vLevel_bitX2 p)),
            h3o _ (fun h => by have := congrArg vLevel h; rw [vLevel_bitX2, vLevel_bitW] at this; dsimp [p, q] at this; omega)
              (fun h => by have := congrArg vLevel h; rw [vLevel_bitX2, vLevel_bitX5] at this; dsimp [p, q] at this; omega)
              (fun h => by have := congrArg vLevel h; rw [vLevel_bitX2, vLevel_bitX0] at this; dsimp [p, q] at this; omega)
              (fun h => by have := congrArg vLevel h; rw [vLevel_bitX2, vLevel_bitX1] at this; dsimp [p, q] at this; omega)
              (fun h => by have := congrArg vLevel h; rw [vLevel_bitX2, vLevel_bitU] at this; dsimp [p, q] at this; omega)
              (by rw [hnLq_eq]; unfold bitX2 bitL; split_ifs <;> simp)
              (by unfold bitX2 bitX1; split_ifs <;> simp), h2x2p]
      · rw [hkeep_p _ (vLevel_bitX3 p) (by unfold bitX3 bitL; split_ifs <;> simp) (by unfold bitX3 bitX1; split_ifs <;> simp)
            (by unfold bitX3 bitX2; split_ifs <;> simp) (by unfold bitX3 bitU; split_ifs <;> simp)]; exact h1p.2.2.2.2.1
      · rw [hkeep_p _ (vLevel_bitV p) (by unfold bitV bitL; split_ifs <;> simp) (by unfold bitV bitX1; split_ifs <;> simp)
            (by unfold bitV bitX2; split_ifs <;> simp) (by unfold bitV bitU; split_ifs <;> simp)]; exact h1p.2.2.2.2.2.2
    have hr_step : KReachable ⊤ (expProfile r k hk).rank k μ μ4 :=
      kReachable_trans hk (kReachable_trans hk (kReachable_trans hk hr1 (kReachable_single hk hs2)) hr3) (kReachable_single hk hs4)
    have h4_hi : ∀ (j : Fin (r + 1)), n + 1 ≤ j.val → BitAt μ4 j .M0 ∨ (j.val = n + 1 ∧ BitAt μ4 j .ActL_M0) := by
      intro j hj
      have hM0j : BitAt μ j .M0 := by
        rcases h4 j (by omega) with h | ⟨heq, _⟩; exact h; omega
      by_cases hjn : j.val = n + 1
      · right
        have hnlj : bitNextL r k p = bitL r k j := by
          have := bitNextL_eq_bitL (r := r) (k := k) p (by dsimp [p]; omega)
          have hpv : p.val = n := rfl; have hjeq : (⟨p.val + 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by dsimp; omega)
          exact this.trans (congrArg (bitL r k) hjeq)
        have hneq_j : ∀ v, vLevel v = j.val → v ≠ bitL r k j → μ4.val v = μ.val v := fun v hv hne =>
          h4_eq_other v (by dsimp [p]; omega) (by dsimp [q]; omega) (by rw [hnlj]; exact hne)
        refine ⟨hjn, ?_, by rw [← hnlj]; exact h4nLp, ?_, ?_, ?_, ?_, ?_⟩
        · intro hj0; dsimp only
          rw [hneq_j _ (by simp [vLevel]; omega) (by unfold bitL; simp [hj0]),
              hneq_j _ (by simp [vLevel]; omega) (by unfold bitL; simp [hj0])]
          exact hM0j.1 hj0
        · rw [hneq_j _ (vLevel_bitX0 j) (by unfold bitX0 bitL; split_ifs <;> simp)]; exact hM0j.2.2.1
        · rw [hneq_j _ (vLevel_bitX2 j) (by unfold bitX2 bitL; split_ifs <;> simp)]; exact hM0j.2.2.2.1
        · rw [hneq_j _ (vLevel_bitX4 j) (by unfold bitX4 bitL; split_ifs <;> simp)]; exact hM0j.2.2.2.2.1
        · rw [hneq_j _ (vLevel_bitU j)  (by unfold bitU  bitL; split_ifs <;> simp)]; exact hM0j.2.2.2.2.2.1
        · rw [hneq_j _ (vLevel_bitV j)  (by unfold bitV  bitL; split_ifs <;> simp)]; exact hM0j.2.2.2.2.2.2
      · left
        exact BitAt_of_eq hM0j (fun v hv => h4_eq_other v (by dsimp [p]; omega) (by dsimp [q]; omega)
          (fun h => by have := congrArg vLevel h; rw [hv, vLevel_bitNextL] at this; dsimp [p] at this; omega))
    rcases ih (n + 1) (by omega) (by omega) (by omega) μ4
        (fun j hj => by
          by_cases hjm : j.val < n - 1
          · exact (h1 j hjm).imp
              (fun h => BitAt_of_eq h (fun v hv => h4_eq_other v (by dsimp [p]; omega) (by dsimp [q]; omega)
                (fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitNextL] at this; dsimp [p] at this; omega)))
              (fun h => BitAt_of_eq h (fun v hv => h4_eq_other v (by dsimp [p]; omega) (by dsimp [q]; omega)
                (fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitNextL] at this; dsimp [p] at this; omega)))
          · have hjq : j = q := Fin.ext (by dsimp [q]; omega)
            rw [hjq]; exact h4q_unw)
        (Or.inr (by simpa [p] using h4p_callC))
        (by simpa [bitNextL, p] using h4nLp) h4_hi with ⟨μ5, hr5, h5_u, h5_c, h5_Lt, h5_keep⟩
    refine ⟨μ5, kReachable_trans hk hr_step hr5, h5_u, h5_c, h5_Lt, ?_⟩
    intro x hx hneLt
    rw [h5_keep x hx hneLt, h4_eq_other x (by dsimp [p]; omega) (by dsimp [q]; omega)]
    intro heq
    by_cases hnr : p.val < r
    · have hpv : p.val = n := rfl; have := congrArg vLevel heq; rw [vLevel_bitNextL] at this; omega
    · have hpv : p.val = n := rfl; have hp_last : p = Fin.last r := Fin.ext (by simp [hpv]; omega)
      rw [hp_last, bitNextL_last] at heq; exact hneLt heq


/-- `expStart r k` has `PadFrozen`, `TopAt .S0`, `B_0 = ActL_M0`, and `B_j = M0` for `j > 0`. -/
private theorem expStart_local (r k : ℕ) :
    PadFrozen (expStart r k) ∧ TopAt (expStart r k) .S0 ∧
    BitAt (expStart r k) ⟨0, by omega⟩ .ActL_M0 ∧
    (∀ (j : Fin (r + 1)), 0 < j.val → BitAt (expStart r k) j .M0) := by
  refine ⟨fun j c => rfl, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨fun hp => by simp at hp, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro j hj
  refine ⟨fun _ => ⟨rfl, rfl⟩, ⟨hj, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bitL bitU; simp only [hj, dite_true]
    change expStartFun r k (.up ⟨j.val - 1, by omega⟩ .L) = _
    simp only [expStartFun, prevU_eq_bitU, bitU]
  · unfold bitX0 bitX1; simp only [hj, dite_true]; rfl
  · unfold bitX2 bitX3; simp only [hj, dite_true]; rfl
  · unfold bitX4 bitX5; simp only [hj, dite_true]; rfl
  · unfold bitU bitNextL; simp only [hj, dite_true]
    change expStartFun r k (.up ⟨j.val - 1, by omega⟩ .u) = nextL r k j.val
    simp [expStartFun, show j.val - 1 + 1 = j.val by omega]
  · unfold bitV bitW; simp only [hj, dite_true]; rfl

/-- Unique single vertex (if any) in bit `p` for each `BitState`. -/
def bitSingle (r k : ℕ) (p : Fin (r + 1)) : BitState → Option (ExpV r k)
  | .M0 | .M1 | .Ret2 | .CallN | .CallC | .UnwN | .UnwC | .Ret3 => none
  | .ActL_M0 | .ActL_M1 => some (bitL r k p)
  | .Act_x0_Flip | .Act_x0_UnwN | .Act_x0_UnwC => some (bitX0 r k p)
  | .Act_x1_N | .Act_x1_C => some (bitX1 r k p)
  | .Act_x2_Up | .Act_x2_Ret3 => some (bitX2 r k p)
  | .Act_x3_N | .Act_x3_C => some (bitX3 r k p)
  | .Act_x4 => some (bitX4 r k p)
  | .Act_x5_N | .Act_x5_C => some (bitX5 r k p)
  | .Act_u_N | .Act_u_C => some (bitU r k p)
  | .Act_v_N | .Act_v_C => some (bitV r k p)
  | .Act_w_N | .Act_w_C => some (bitW r k p)

/-- Unique single vertex (if any) in `Top` for each `TopState`. -/
def topSingle (r k : ℕ) : TopState → Option (ExpV r k)
  | .S0 | .RetTop | .S1 => none
  | .ActLt_0 | .ActLt_1 => some (.top .Lt)
  | .Act_tb => some (.top .tb)
  | .Act_ta => some (.top .ta)
  | .Act_td => some (.top .td)
  | .Act_tc => some (.top .tc)
  | .FIN => some (.top .fin0)

private theorem BitVRet_core_ne {r k : ℕ} {μ : Matching (ExpV r k)} {p : Fin (r + 1)}
    (hvr : BitVRet μ p) :
    μ.val (bitV r k p) ≠ bitV r k p ∧ CoreAdj r k (bitV r k p) (μ.val (bitV r k p)) := by
  unfold BitVRet at hvr
  split_ifs at hvr with hlt
  · have hpos : 0 < (⟨p.val + 1, by omega⟩ : Fin (r + 1)).val := by simp
    rcases hvr with h2 | h3
    · rw [h2]
      refine ⟨fun heq => by have := congrArg vLevel heq; rw [vLevel_bitX2, vLevel_bitV] at this; dsimp at this; omega, ?_⟩
      unfold bitX2 bitV; simp only [hpos, dite_true]
      split_ifs with hp0
      · have hlt' : p.val - 1 + 1 < r := by omega
        simp only [CoreAdj, coreSpec, hlt', dite_true, List.map_cons, List.mem_cons]
        left; congr 1; exact Fin.ext (by dsimp; omega)
      · have hr0 : 0 < r := by omega
        simp only [CoreAdj, coreSpec, hr0, dite_true, List.map_cons, List.mem_cons]
        left; congr 1; exact Fin.ext (by dsimp; omega)
    · rw [h3]
      refine ⟨fun heq => by have := congrArg vLevel heq; rw [vLevel_bitX3, vLevel_bitV] at this; dsimp at this; omega, ?_⟩
      unfold bitX3 bitV; simp only [hpos, dite_true]
      split_ifs with hp0
      · have hlt' : p.val - 1 + 1 < r := by omega
        simp only [CoreAdj, coreSpec, hlt', dite_true, List.map_cons, List.mem_cons]
        right; left; congr 1; exact Fin.ext (by dsimp; omega)
      · have hr0 : 0 < r := by omega
        simp only [CoreAdj, coreSpec, hr0, dite_true, List.map_cons, List.mem_cons]
        right; left; congr 1; exact Fin.ext (by dsimp; omega)
  · rw [hvr]
    refine ⟨fun heq => by have := congrArg vLevel heq; rw [vLevel_bitV] at this; simp [vLevel] at this; omega, ?_⟩
    unfold bitV; split_ifs with hp0
    · have hnl : ¬ (p.val - 1 + 1 < r) := by omega
      simp [CoreAdj, coreSpec, hnl]
    · have hnl : ¬ (0 < r) := by omega
      simp [CoreAdj, coreSpec, hnl]

private theorem CoreAdj_symm {r k : ℕ} (hk : 2 ≤ k) {a b : ExpV r k} (h : CoreAdj r k a b) :
    CoreAdj r k b a := by
  rcases List.mem_map.mp h with ⟨⟨w, ra⟩, hmw, hw⟩
  dsimp only at hw; cases hw
  rcases coreSpec_symm_and_no_dd hk hmw with ⟨rb, hmb, _⟩
  exact List.mem_map.mpr ⟨(a, rb), hmb, rfl⟩

/-- Slot index within a gadget, used for instant distinctness of vertices at the same level. -/
private def bitTag {r k : ℕ} : ExpV r k → ℕ
  | .b0 .t0 => 0 | .b0 .x0 => 1 | .b0 .x1 => 2 | .b0 .x2 => 3 | .b0 .x3 => 4
  | .b0 .x4 => 5 | .b0 .x5 => 6 | .b0 .u  => 7 | .b0 .v  => 8 | .b0 .w  => 9
  | .up _ .L  => 0 | .up _ .x0 => 1 | .up _ .x1 => 2 | .up _ .x2 => 3 | .up _ .x3 => 4
  | .up _ .x4 => 5 | .up _ .x5 => 6 | .up _ .u  => 7 | .up _ .v  => 8 | .up _ .w  => 9
  | .up _ .Td => 10 | .up _ .Ta => 11 | .up _ .Tb => 12 | .up _ .Tc => 13
  | .top .Lt => 20 | .top .ta => 21 | .top .tb => 22 | .top .tc => 23
  | .top .td => 24 | .top .fin => 25 | .top .fin0 => 26
  | .pad _ _ => 30

@[local simp] private theorem bitTag_bitL  {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitL  r k p) = 0 := by unfold bitL;  split_ifs <;> rfl
@[local simp] private theorem bitTag_bitX0 {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitX0 r k p) = 1 := by unfold bitX0; split_ifs <;> rfl
@[local simp] private theorem bitTag_bitX1 {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitX1 r k p) = 2 := by unfold bitX1; split_ifs <;> rfl
@[local simp] private theorem bitTag_bitX2 {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitX2 r k p) = 3 := by unfold bitX2; split_ifs <;> rfl
@[local simp] private theorem bitTag_bitX3 {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitX3 r k p) = 4 := by unfold bitX3; split_ifs <;> rfl
@[local simp] private theorem bitTag_bitX4 {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitX4 r k p) = 5 := by unfold bitX4; split_ifs <;> rfl
@[local simp] private theorem bitTag_bitX5 {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitX5 r k p) = 6 := by unfold bitX5; split_ifs <;> rfl
@[local simp] private theorem bitTag_bitU  {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitU  r k p) = 7 := by unfold bitU;  split_ifs <;> rfl
@[local simp] private theorem bitTag_bitV  {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitV  r k p) = 8 := by unfold bitV;  split_ifs <;> rfl
@[local simp] private theorem bitTag_bitW  {r k : ℕ} (p : Fin (r + 1)) : bitTag (bitW  r k p) = 9 := by unfold bitW;  split_ifs <;> rfl
@[local simp] private theorem bitTag_upTd  {r k : ℕ} (i : Fin r) : bitTag (ExpV.up (k := k) i .Td) = 10 := rfl
@[local simp] private theorem bitTag_upTa  {r k : ℕ} (i : Fin r) : bitTag (ExpV.up (k := k) i .Ta) = 11 := rfl
@[local simp] private theorem bitTag_upTb  {r k : ℕ} (i : Fin r) : bitTag (ExpV.up (k := k) i .Tb) = 12 := rfl
@[local simp] private theorem bitTag_upTc  {r k : ℕ} (i : Fin r) : bitTag (ExpV.up (k := k) i .Tc) = 13 := rfl
@[local simp] private theorem bitTag_top   {r k : ℕ} (n : TopNode) :
    bitTag (ExpV.top (r := r) (k := k) n) = match n with
      | .Lt => 20 | .ta => 21 | .tb => 22 | .tc => 23 | .td => 24 | .fin => 25 | .fin0 => 26 := by
  cases n <;> rfl

private theorem ne_of_bitTag {r k : ℕ} {a b : ExpV r k} (h : bitTag a ≠ bitTag b) : a ≠ b :=
  fun heq => h (congrArg bitTag heq)

private theorem opt_ne_of_bitTag {r k : ℕ} {o : Option (ExpV r k)} {v : ExpV r k}
    (h : o.map bitTag ≠ some (bitTag v)) : o ≠ some v :=
  fun heq => h (by rw [heq]; rfl)

/-- Every vertex at level `p` under `BitAt μ p s` is single iff it equals `bitSingle r k p s`,
and whenever matched it is matched along a core edge. -/
private theorem BitAt_vertex_info {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {p : Fin (r + 1)} {s : BitState} (h : BitAt μ p s)
    (v : ExpV r k) (hv : vLevel v = p.val) :
    (μ.val v = v ↔ bitSingle r k p s = some v) ∧
    (μ.val v ≠ v → CoreAdj r k v (μ.val v)) := by
  have mk_m : ∀ {w : ExpV r k} {opt : Option (ExpV r k)},
      μ.val w ≠ w → CoreAdj r k w (μ.val w) → opt ≠ some w →
      (μ.val w = w ↔ opt = some w) ∧ (μ.val w ≠ w → CoreAdj r k w (μ.val w)) :=
    fun hne hc hopt => ⟨⟨fun ha => absurd ha hne, fun hb => absurd hb hopt⟩, fun _ => hc⟩
  have mk_s : ∀ {w : ExpV r k} {opt : Option (ExpV r k)},
      μ.val w = w → opt = some w →
      (μ.val w = w ↔ opt = some w) ∧ (μ.val w ≠ w → CoreAdj r k w (μ.val w)) :=
    fun hw hopt => ⟨⟨fun _ => hopt, fun _ => hw⟩, fun hne => absurd hw hne⟩
  have mk_l : ∀ {a b : ExpV r k} {opt : Option (ExpV r k)},
      CoreAdj r k a b → μ.val a = b → a ≠ b → opt ≠ some a →
      (μ.val a = a ↔ opt = some a) ∧ (μ.val a ≠ a → CoreAdj r k a (μ.val a)) :=
    fun hc hab hne hopt => mk_m (by rw [hab]; exact hne.symm) (by rw [hab]; exact hc) hopt
  have mk_r : ∀ {a b : ExpV r k} {opt : Option (ExpV r k)},
      CoreAdj r k a b → μ.val a = b → a ≠ b → opt ≠ some b →
      (μ.val b = b ↔ opt = some b) ∧ (μ.val b ≠ b → CoreAdj r k b (μ.val b)) := by
    intro a b opt hc hab hne hopt
    have hba : μ.val b = a := by rw [← hab, μ.2]
    exact mk_m (by rw [hba]; exact hne) (by rw [hba]; exact CoreAdj_symm hk hc) hopt
  have c_Lx1  : CoreAdj r k (bitL  r k p) (bitX1 r k p) := by unfold bitL  bitX1; split_ifs <;> simp [CoreAdj, coreSpec]
  have c_Lx2  : CoreAdj r k (bitL  r k p) (bitX2 r k p) := by unfold bitL  bitX2; split_ifs <;> simp [CoreAdj, coreSpec]
  have c_x0x1 : CoreAdj r k (bitX0 r k p) (bitX1 r k p) := by unfold bitX0 bitX1; split_ifs <;> simp [CoreAdj, coreSpec]
  have c_x0x5 : CoreAdj r k (bitX0 r k p) (bitX5 r k p) := by unfold bitX0 bitX5; split_ifs <;> simp [CoreAdj, coreSpec]
  have c_x1x2 : CoreAdj r k (bitX1 r k p) (bitX2 r k p) := by unfold bitX1 bitX2; split_ifs <;> simp [CoreAdj, coreSpec]
  have c_x1u  : CoreAdj r k (bitX1 r k p) (bitU  r k p) := by unfold bitX1 bitU;  split_ifs <;> simp [CoreAdj, coreSpec]
  have c_x2x3 : CoreAdj r k (bitX2 r k p) (bitX3 r k p) := by unfold bitX2 bitX3; split_ifs <;> simp [CoreAdj, coreSpec]
  have c_x3x4 : CoreAdj r k (bitX3 r k p) (bitX4 r k p) := by unfold bitX3 bitX4; split_ifs <;> simp [CoreAdj, coreSpec]
  have c_x4x5 : CoreAdj r k (bitX4 r k p) (bitX5 r k p) := by unfold bitX4 bitX5; split_ifs <;> simp [CoreAdj, coreSpec]
  have c_x5w  : CoreAdj r k (bitX5 r k p) (bitW  r k p) := by unfold bitX5 bitW;  split_ifs <;> simp [CoreAdj, coreSpec]
  have c_unL  : CoreAdj r k (bitU  r k p) (bitNextL r k p) := by
    unfold bitU bitNextL; split_ifs with hp
    · simp [CoreAdj, coreSpec, show p.val - 1 + 1 = p.val by omega]
    · simp [CoreAdj, coreSpec, show p.val = 0 by omega]
  have c_vw   : CoreAdj r k (bitV r k p) (bitW r k p) := by
    unfold bitV bitW; split_ifs <;> (simp only [CoreAdj, coreSpec]; split_ifs <;> simp)
  have ne_Lx1  : bitL  r k p ≠ bitX1 r k p := ne_of_bitTag (by simp)
  have ne_Lx2  : bitL  r k p ≠ bitX2 r k p := ne_of_bitTag (by simp)
  have ne_x0x1 : bitX0 r k p ≠ bitX1 r k p := ne_of_bitTag (by simp)
  have ne_x0x5 : bitX0 r k p ≠ bitX5 r k p := ne_of_bitTag (by simp)
  have ne_x1x2 : bitX1 r k p ≠ bitX2 r k p := ne_of_bitTag (by simp)
  have ne_x1u  : bitX1 r k p ≠ bitU  r k p := ne_of_bitTag (by simp)
  have ne_x2x3 : bitX2 r k p ≠ bitX3 r k p := ne_of_bitTag (by simp)
  have ne_x3x4 : bitX3 r k p ≠ bitX4 r k p := ne_of_bitTag (by simp)
  have ne_x4x5 : bitX4 r k p ≠ bitX5 r k p := ne_of_bitTag (by simp)
  have ne_x5w  : bitX5 r k p ≠ bitW  r k p := ne_of_bitTag (by simp)
  have ne_vw   : bitV  r k p ≠ bitW  r k p := ne_of_bitTag (by simp)
  have ne_unL  : bitU  r k p ≠ bitNextL r k p := fun heq => by
    have := congrArg vLevel heq; rw [vLevel_bitU, vLevel_bitNextL] at this; omega
  have hLrest : (∃ hp : 0 < p.val, μ.val (bitL r k p) = bitU r k ⟨p.val - 1, by omega⟩) →
      μ.val (bitL r k p) ≠ bitL r k p ∧ CoreAdj r k (bitL r k p) (μ.val (bitL r k p)) := by
    rintro ⟨hp, hL⟩; rw [hL]
    refine ⟨fun heq => by have := congrArg vLevel heq; rw [vLevel_bitU, vLevel_bitL] at this; dsimp at this; omega, ?_⟩
    unfold bitL; simp only [hp, dite_true, CoreAdj, coreSpec, prevU_eq_bitU]; simp
  have hx2pV : (∃ hp : 0 < p.val, μ.val (bitX2 r k p) = bitV r k ⟨p.val - 1, by omega⟩) →
      μ.val (bitX2 r k p) ≠ bitX2 r k p ∧ CoreAdj r k (bitX2 r k p) (μ.val (bitX2 r k p)) := by
    rintro ⟨hp, hx⟩; rw [hx]
    refine ⟨fun heq => by have := congrArg vLevel heq; rw [vLevel_bitV, vLevel_bitX2] at this; dsimp at this; omega, ?_⟩
    unfold bitX2; simp only [hp, dite_true, CoreAdj, coreSpec, prevV_eq_bitV]; simp
  have hx3pV : (∃ hp : 0 < p.val, μ.val (bitX3 r k p) = bitV r k ⟨p.val - 1, by omega⟩) →
      μ.val (bitX3 r k p) ≠ bitX3 r k p ∧ CoreAdj r k (bitX3 r k p) (μ.val (bitX3 r k p)) := by
    rintro ⟨hp, hx⟩; rw [hx]
    refine ⟨fun heq => by have := congrArg vLevel heq; rw [vLevel_bitV, vLevel_bitX3] at this; dsimp at this; omega, ?_⟩
    unfold bitX3; simp only [hp, dite_true, CoreAdj, coreSpec, prevV_eq_bitV]; simp
  have hdecomp : v = bitL r k p ∨ v = bitX0 r k p ∨ v = bitX1 r k p ∨ v = bitX2 r k p ∨
      v = bitX3 r k p ∨ v = bitX4 r k p ∨ v = bitX5 r k p ∨ v = bitU r k p ∨
      v = bitV r k p ∨ v = bitW r k p ∨
      (∃ hp : 0 < p.val,
        v = .up ⟨p.val - 1, by omega⟩ .Td ∨ v = .up ⟨p.val - 1, by omega⟩ .Ta ∨
        v = .up ⟨p.val - 1, by omega⟩ .Tb ∨ v = .up ⟨p.val - 1, by omega⟩ .Tc) := by
    cases v with
    | pad _ _ => simp [vLevel] at hv; omega
    | top _ => simp [vLevel] at hv; omega
    | b0 n =>
      have hp0 : ¬ (0 < p.val) := by simp [vLevel] at hv; omega
      cases n <;> simp [bitL, bitX0, bitX1, bitX2, bitX3, bitX4, bitX5, bitU, bitV, bitW, hp0]
    | up i n =>
      have hp0 : 0 < p.val := by simp [vLevel] at hv; omega
      have hival : i.val = p.val - 1 := by simp [vLevel] at hv; omega
      have hi : i = ⟨p.val - 1, by omega⟩ := Fin.ext hival
      rw [hi]
      cases n <;> simp [bitL, bitX0, bitX1, bitX2, bitX3, bitX4, bitX5, bitU, bitV, bitW, hp0]
  rcases hdecomp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hp, htr⟩
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rcases h.1 hp with ⟨hTd, hTb⟩
    rcases htr with hv' | hv' | hv' | hv' <;> rw [hv']
    · exact mk_l (by simp [CoreAdj, coreSpec]) hTd (by simp) (opt_ne_of_bitTag (by cases s <;> simp [bitSingle]))
    · exact mk_r (by simp [CoreAdj, coreSpec]) hTd (by simp) (opt_ne_of_bitTag (by cases s <;> simp [bitSingle]))
    · exact mk_l (by simp [CoreAdj, coreSpec]) hTb (by simp) (opt_ne_of_bitTag (by cases s <;> simp [bitSingle]))
    · exact mk_r (by simp [CoreAdj, coreSpec]) hTb (by simp) (opt_ne_of_bitTag (by cases s <;> simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, h1, _⟩
    all_goals first
      | exact mk_s h1 rfl
      | exact mk_m (hLrest h1).1 (hLrest h1).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_Lx1 h1 ne_Lx1 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_Lx2 h1 ne_Lx2 (opt_ne_of_bitTag (by simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, _, h2, h3, _⟩
    all_goals first
      | exact mk_s h2 rfl | exact mk_s h3 rfl
      | exact mk_l c_x0x1 h2 ne_x0x1 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x0x5 h2 ne_x0x5 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x0x1 h3 ne_x0x1 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x0x5 h3 ne_x0x5 (opt_ne_of_bitTag (by simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, h1, h2, h3, h4, _⟩
    all_goals first
      | exact mk_s h3 rfl
      | exact mk_r c_Lx1  h1 ne_Lx1  (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x0x1 h2 ne_x0x1 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x0x1 h3 ne_x0x1 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x1x2 h3 ne_x1x2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x1u  h3 ne_x1u  (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x1u  h4 ne_x1u  (opt_ne_of_bitTag (by simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, h1, h2, h3, h4, _⟩
    all_goals first
      | exact mk_s h3 rfl
      | exact mk_m (hx2pV h2).1 (hx2pV h2).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_m (hx2pV h3).1 (hx2pV h3).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_m (hx2pV h4).1 (hx2pV h4).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_Lx2  h1 ne_Lx2  (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x1x2 h3 ne_x1x2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x2x3 h3 ne_x2x3 (opt_ne_of_bitTag (by simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, _, _, h3, h4, h5⟩
    all_goals first
      | exact mk_s h3 rfl | exact mk_s h4 rfl
      | exact mk_m (hx3pV h3).1 (hx3pV h3).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_m (hx3pV h4).1 (hx3pV h4).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x2x3 h3 ne_x2x3 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x3x4 h3 ne_x3x4 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x3x4 h4 ne_x3x4 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x3x4 h5.1 ne_x3x4 (opt_ne_of_bitTag (by simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, _, _, h3, h4, h5⟩
    all_goals first
      | exact mk_s h4 rfl
      | exact mk_r c_x3x4 h3 ne_x3x4 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x3x4 h4 ne_x3x4 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x3x4 h5.1 ne_x3x4 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x4x5 h4 ne_x4x5 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x4x5 h5.1 ne_x4x5 (opt_ne_of_bitTag (by simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, _, h2, h3, h4, h5⟩
    all_goals first
      | exact mk_s h4 rfl | exact mk_s h5.1 rfl
      | exact mk_r c_x0x5 h2 ne_x0x5 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x0x5 h3 ne_x0x5 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x4x5 h4 ne_x4x5 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x5w  h4 ne_x5w  (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x4x5 h5.1 ne_x4x5 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x5w  h5.1 ne_x5w  (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_x5w  h5.2.1 ne_x5w (opt_ne_of_bitTag (by simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, _, _, h3, h4, h5⟩
    all_goals first
      | exact mk_s h5.1 rfl | exact mk_s h5.2.1 rfl
      | exact mk_r c_x1u h3 ne_x1u (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x1u h4 ne_x1u (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_unL h5.1 ne_unL (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_unL h5.2.1 ne_unL (opt_ne_of_bitTag (by simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, _, _, _, _, h5⟩
    all_goals first
      | exact mk_s h5.2 rfl | exact mk_s h5.2.2 rfl
      | exact mk_m (BitVRet_core_ne h5.1).1 (BitVRet_core_ne h5.1).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_m (BitVRet_core_ne h5.2).1 (BitVRet_core_ne h5.2).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_m (BitVRet_core_ne h5.2.1).1 (BitVRet_core_ne h5.2.1).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_m (BitVRet_core_ne h5.2.2).1 (BitVRet_core_ne h5.2.2).2 (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_vw h5 ne_vw (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_vw h5.2 ne_vw (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_l c_vw h5.2.2 ne_vw (opt_ne_of_bitTag (by simp [bitSingle]))
  · cases s <;> rcases h with ⟨_, _, _, _, h4, h5⟩
    all_goals first
      | exact mk_s h5.2 rfl | exact mk_s h5.2.2 rfl
      | exact mk_r c_x5w h4 ne_x5w (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_vw  h5 ne_vw  (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x5w h5.1 ne_x5w (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_vw  h5.2 ne_vw  (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_x5w h5.2.1 ne_x5w (opt_ne_of_bitTag (by simp [bitSingle]))
      | exact mk_r c_vw  h5.2.2 ne_vw  (opt_ne_of_bitTag (by simp [bitSingle]))

/-- Every vertex at level `r + 1` under `TopAt μ s` is single iff it equals `topSingle r k s`,
and whenever matched it is matched along a core edge. -/
private theorem TopAt_vertex_info {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)} {s : TopState}
    (h : TopAt μ s) (v : ExpV r k) (hv : vLevel v = r + 1) :
    (μ.val v = v ↔ topSingle r k s = some v) ∧
    (μ.val v ≠ v → CoreAdj r k v (μ.val v)) := by
  have mk_s : ∀ {w : ExpV r k} {opt : Option (ExpV r k)},
      μ.val w = w → opt = some w →
      (μ.val w = w ↔ opt = some w) ∧ (μ.val w ≠ w → CoreAdj r k w (μ.val w)) :=
    fun hw hopt => ⟨⟨fun _ => hopt, fun _ => hw⟩, fun hne => absurd hw hne⟩
  have mk_l : ∀ {a b : ExpV r k} {opt : Option (ExpV r k)},
      CoreAdj r k a b → μ.val a = b → a ≠ b → opt ≠ some a →
      (μ.val a = a ↔ opt = some a) ∧ (μ.val a ≠ a → CoreAdj r k a (μ.val a)) :=
    fun hc hab hne hopt => ⟨⟨fun ha => absurd (hab.symm.trans ha) hne.symm, fun hb => absurd hb hopt⟩, fun _ => by rw [hab]; exact hc⟩
  have mk_r : ∀ {a b : ExpV r k} {opt : Option (ExpV r k)},
      CoreAdj r k a b → μ.val a = b → a ≠ b → opt ≠ some b →
      (μ.val b = b ↔ opt = some b) ∧ (μ.val b ≠ b → CoreAdj r k b (μ.val b)) := by
    intro a b opt hc hab hne hopt
    have hba : μ.val b = a := by rw [← hab, μ.2]
    exact ⟨⟨fun hb => absurd (hba.symm.trans hb) hne, fun ha => absurd ha hopt⟩, fun _ => by rw [hba]; exact CoreAdj_symm hk hc⟩
  have c_Lt_lu   : CoreAdj r k (ExpV.top .Lt) (lastU r k) := by simp [CoreAdj, coreSpec]
  have c_Lt_ta   : CoreAdj r k (ExpV.top .Lt) (ExpV.top .ta) := by simp [CoreAdj, coreSpec]
  have c_ta_tb   : CoreAdj r k (ExpV.top .ta) (ExpV.top .tb) := by simp [CoreAdj, coreSpec]
  have c_ta_tc   : CoreAdj r k (ExpV.top .ta) (ExpV.top .tc) := by simp [CoreAdj, coreSpec]
  have c_tb_lv   : CoreAdj r k (ExpV.top .tb) (lastV r k) := by simp [CoreAdj, coreSpec]
  have c_tb_td   : CoreAdj r k (ExpV.top .tb) (ExpV.top .td) := by simp [CoreAdj, coreSpec]
  have c_tc_td   : CoreAdj r k (ExpV.top .tc) (ExpV.top .td) := by simp [CoreAdj, coreSpec]
  have c_tc_fin  : CoreAdj r k (ExpV.top .tc) (ExpV.top .fin) := by simp [CoreAdj, coreSpec]
  have c_fin_fin0 : CoreAdj r k (ExpV.top .fin) (ExpV.top .fin0) := by simp [CoreAdj, coreSpec]
  have ne_Lt_lu  : ExpV.top (k := k) .Lt ≠ lastU r k := (ne_lastU_top r k .Lt).symm
  have ne_tb_lv  : ExpV.top (k := k) .tb ≠ lastV r k := (ne_lastV_top r k .tb).symm
  cases v with
  | b0 _ => simp [vLevel] at hv
  | up i _ => simp [vLevel] at hv; omega
  | pad _ _ => simp [vLevel] at hv
  | top n =>
    cases s <;> cases n <;> simp only [TopAt] at h
    all_goals first
      | exact mk_s h.1 rfl | exact mk_s h.2.1 rfl | exact mk_s h.2.2.1 rfl
      | exact mk_s h.2.2.2 rfl | exact mk_s h.2.2.2.1 rfl
      | exact mk_l c_Lt_lu    h.1     ne_Lt_lu (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_Lt_ta    h.1     (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_Lt_ta    h.1     (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_ta_tb    h.2.1   (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_ta_tb    h.2.1   (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_ta_tc    h.2.1   (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_ta_tc    h.2.1   (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_tb_lv    h.2.1   ne_tb_lv (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_tb_lv    h.2.2.1 ne_tb_lv (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_tb_td    h.2.1   (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_tb_td    h.2.1   (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_tb_td    h.2.2.1 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_tb_td    h.2.2.1 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_tc_td    h.2.2.1 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_tc_td    h.2.2.1 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_tc_td    h.2.2.2.1 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_tc_td    h.2.2.2.1 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_tc_fin   h.2.2.1 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_tc_fin   h.2.2.1 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_fin_fin0 h.2.2.2 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_fin_fin0 h.2.2.2 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_l c_fin_fin0 h.2.2.2.2 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))
      | exact mk_r c_fin_fin0 h.2.2.2.2 (by simp) (opt_ne_of_bitTag (by simp [topSingle]))

/-- Any matching with `PadFrozen`, `TopAt .FIN`, and every bit in `{CallN, UnwN, CallC, UnwC}`
is `k`-stable. -/
private theorem isKStable_of_FIN {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hpad : PadFrozen μ) (htop : TopAt μ .FIN)
    (hbits : ∀ p : Fin (r + 1), BitAt μ p .CallN ∨ BitAt μ p .UnwN ∨ BitAt μ p .CallC ∨ BitAt μ p .UnwC) :
    IsKStable ⊤ (expProfile r k hk).rank k μ := by
  have hsing : ∀ u, μ.val u = u → u = .top .fin0 := by
    intro u hu
    cases u with
    | pad j c => rw [hpad j c] at hu; cases c <;> simp at hu
    | top n =>
      have := (TopAt_vertex_info hk htop (.top n) rfl).1.mp hu
      simp only [topSingle, Option.some.injEq] at this; exact this.symm
    | b0 n =>
      exfalso
      rcases hbits ⟨0, by omega⟩ with h | h | h | h <;>
        have := (BitAt_vertex_info hk h (.b0 n) rfl).1.mp hu <;> simp [bitSingle] at this
    | up i n =>
      exfalso
      rcases hbits ⟨i.val + 1, by omega⟩ with h | h | h | h <;>
        have := (BitAt_vertex_info hk h (.up i n) rfl).1.mp hu <;> simp [bitSingle] at this
  have hcore : ∀ u, isPad u = false → μ.val u ≠ u → CoreAdj r k u (μ.val u) := by
    intro u hu hne
    cases u with
    | pad _ _ => simp [isPad] at hu
    | top n => exact (TopAt_vertex_info hk htop (.top n) rfl).2 hne
    | b0 n =>
      rcases hbits ⟨0, by omega⟩ with h | h | h | h <;> exact (BitAt_vertex_info hk h (.b0 n) rfl).2 hne
    | up i n =>
      rcases hbits ⟨i.val + 1, by omega⟩ with h | h | h | h <;> exact (BitAt_vertex_info hk h (.up i n) rfl).2 hne
  refine ⟨isAcceptable_top μ, ?_⟩
  intro a b hblk
  have hno : ∀ w, CoreAdj r k (.top .fin0) w →
      ¬ (listRank (expPref r k) w (.top .fin0) + k ≤ listRank (expPref r k) w (μ.val w)) := by
    intro w hcw hle
    simp only [CoreAdj, coreSpec, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcw
    subst hcw
    have hfin : μ.val (.top .fin) = .top .tc := by rw [← htop.2.2.1, μ.2]
    rw [hfin, expRank_of_mem_coreSpec hk (u := .top .fin) (v := .top .tc) (rnk := 1) rfl (by simp [coreSpec]),
        expRank_of_mem_coreSpec hk (u := .top .fin) (v := .top .fin0) (rnk := k + 1) rfl (by simp [coreSpec])] at hle
    omega
  rcases single_active_blocking hk hpad hcore hsing hblk with ⟨rfl, hcb, hle⟩ | ⟨rfl, hca, hle⟩
  · exact hno b hcb hle
  · exact hno a hca hle

/-- Every `P(m, k)` (`m = r + 1 ≥ 1`, `k ≥ 2`) reaches a `k`-stable matching from `expStart`. -/
theorem exists_kStable_reachable_succ (r k : ℕ) (hk : 2 ≤ k) :
    ∃ μ', KReachable ⊤ (expProfile r k hk).rank k (expStart r k) μ' ∧
      IsKStable ⊤ (expProfile r k hk).rank k μ' := by
  have h0 := expStart_local r k
  -- Phase 1a: fill(r + 1) then carry_up(r + 1)
  rcases reach_fill hk (r + 1) le_rfl (by omega) (expStart r k) h0.2.2.1
      (fun j hj _ => h0.2.2.2 j hj) with ⟨μ1, hr1, h1_0, h1_M1, h1_keep⟩
  rcases reach_carry_up hk (r + 1) le_rfl (by omega) μ1 h1_0
      (fun j hj _ => h1_M1 j hj (by omega)) with ⟨μ2, hr2, h2_call, h2_nL, h2_keep⟩
  have hnl_r : nextL r k (r + 1 - 1) = .top .Lt := by unfold nextL; simp
  have h2_Lt : μ2.val (.top .Lt) = .top .Lt := by rw [← hnl_r]; exact h2_nL
  have h2_top_eq : ∀ x, r + 1 ≤ vLevel x → x ≠ .top .Lt → μ2.val x = (expStart r k).val x := fun x hx hne => by
    rw [h2_keep x hx (by rw [hnl_r]; exact hne), h1_keep x hx]
  have h2_ta : μ2.val (.top .ta) = .top .tb := h2_top_eq (.top .ta) le_rfl (by simp)
  have h2_tc : μ2.val (.top .tc) = .top .td := h2_top_eq (.top .tc) le_rfl (by simp)
  have h2_fn : μ2.val (.top .fin) = .top .fin0 := h2_top_eq (.top .fin) le_rfl (by simp)
  -- Top transition: (Lt, ta), (tb, lastV), unwind(Fin.last r), (ta, tc), (td, tb)
  rcases kStep_of_core_single hk (a := .top .Lt) (b := .top .ta) (c := .top .tb)
      (ra := k + 1) (rb := 1) (rc := k + 1) rfl rfl h2_Lt h2_ta
      (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with
      ⟨μ3, hs3, h3_Lt, h3_ta, h3_tb, h3o⟩
  have hlv_eq : lastV r k = bitV r k (Fin.last r) := lastV_eq_bitV
  have h3_lv : μ3.val (lastV r k) = bitW r k (Fin.last r) := by
    rw [hlv_eq, h3o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]
    exact (h2_call (Fin.last r) (by simp)).2.2.2.2.2
  have hm_lv : (ExpV.top .tb, 1) ∈ coreSpec r k (lastV r k) ∧
      (bitW r k (Fin.last r), k + 1) ∈ coreSpec r k (lastV r k) := by
    rw [hlv_eq]; unfold bitV bitW; split_ifs with hr
    · simp [coreSpec, show ¬ (r - 1 + 1 < r) by omega]
    · simp [coreSpec, show ¬ (0 < r) by simpa using hr]
  rcases kStep_of_core_single hk (a := .top .tb) (b := lastV r k) (c := bitW r k (Fin.last r))
      (ra := k + 2) (rb := 1) (rc := k + 1) rfl (by rw [hlv_eq]; exact isPad_bitV _) h3_tb h3_lv
      (by simp [coreSpec]) hm_lv.1 hm_lv.2 (by omega) with
      ⟨μ4, hs4, h4_tb, h4_lv, h4_lw, h4o⟩
  have hne_top_bit : ∀ (n : TopNode) (v : ExpV r k), vLevel v = r → v ≠ .top n := fun n v hv heq => by
    have := congrArg vLevel heq; rw [hv] at this; simp [vLevel] at this
  have h4_call_last : μ4.val (bitW r k (Fin.last r)) = bitW r k (Fin.last r) ∧
      μ4.val (bitX0 r k (Fin.last r)) = bitX5 r k (Fin.last r) ∧
      μ4.val (bitX1 r k (Fin.last r)) = bitU r k (Fin.last r) ∧
      μ4.val (bitNextL r k (Fin.last r)) = .top .ta := by
    have h2l := h2_call (Fin.last r) (by simp)
    refine ⟨h4_lw, ?_, ?_, ?_⟩
    · rw [h4o _ (ne_of_bitTag (by simp)) (by rw [hlv_eq]; exact ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
          h3o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact h2l.2.2.1
    · rw [h4o _ (ne_of_bitTag (by simp)) (by rw [hlv_eq]; exact ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
          h3o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact h2l.2.2.2.1
    · rw [bitNextL_last, h4o _ (by simp) (ne_lastV_top r k .Lt).symm (ne_of_bitTag (by simp))]; exact h3_Lt
  rcases reach_unwind_raw hk (Fin.last r) (q := .top .ta) (rc := k + 1)
      h4_call_last.1 h4_call_last.2.1 h4_call_last.2.2.1 h4_call_last.2.2.2
      (by simp [vLevel]) (by rw [bitNextL_last]; simp [coreSpec]) (by omega) with
      ⟨μ5, hr5, h5_x0, h5_x5, h5_u, h5_Lt, h5_ta, h5o⟩
  have h5_tc : μ5.val (.top .tc) = .top .td := by
    rw [h5o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))
          (ne_of_bitTag (by simp)) (by rw [bitNextL_last]; simp) (by simp),
        h4o _ (by simp) (ne_lastV_top r k .tc).symm (ne_of_bitTag (by simp)),
        h3o _ (by simp) (by simp) (by simp)]; exact h2_tc
  rcases kStep_of_core_single hk (a := .top .ta) (b := .top .tc) (c := .top .td)
      (ra := k + 2) (rb := 1) (rc := k + 1) rfl rfl h5_ta h5_tc
      (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with
      ⟨μ6, hs6, h6_ta, h6_tc, h6_td, h6o⟩
  have h6_tb : μ6.val (.top .tb) = lastV r k := by
    rw [h6o _ (by simp) (by simp) (by simp),
        h5o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))
          (ne_of_bitTag (by simp)) (by rw [bitNextL_last]; simp) (by simp)]; exact h4_tb
  rcases kStep_of_core_single hk (a := .top .td) (b := .top .tb) (c := lastV r k)
      (ra := 2) (rb := 2) (rc := k + 2) rfl rfl h6_td h6_tb
      (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with
      ⟨μ7, hs7, h7_td, h7_tb, h7_lv, h7o⟩
  have h7_keep_lt : ∀ x, vLevel x < r → μ7.val x = μ2.val x := fun x hx => by
    have hne_r : ∀ y, vLevel y = r → x ≠ y := fun y hy heq => by rw [heq, hy] at hx; omega
    have hne_t : ∀ n : TopNode, x ≠ .top n := fun n heq => by rw [heq] at hx; simp [vLevel] at hx; omega
    rw [h7o _ (hne_t .td) (hne_t .tb) (by rw [hlv_eq]; exact hne_r _ (vLevel_bitV _)),
        h6o _ (hne_t .ta) (hne_t .tc) (hne_t .td),
        h5o _ (hne_r _ (vLevel_bitW _)) (hne_r _ (vLevel_bitX5 _)) (hne_r _ (vLevel_bitX0 _))
          (hne_r _ (vLevel_bitX1 _)) (hne_r _ (vLevel_bitU _)) (by rw [bitNextL_last]; exact hne_t .Lt) (hne_t .ta),
        h4o _ (hne_t .tb) (by rw [hlv_eq]; exact hne_r _ (vLevel_bitV _)) (hne_r _ (vLevel_bitW _)),
        h3o _ (hne_t .Lt) (hne_t .ta) (hne_t .tb)]
  have h7_keep_pad : ∀ x, vLevel x = r + 2 → μ7.val x = (expStart r k).val x := fun x hx => by
    have hne_r : ∀ y, vLevel y = r → x ≠ y := fun y hy heq => by rw [heq, hy] at hx; omega
    have hne_t : ∀ n : TopNode, x ≠ .top n := fun n heq => by rw [heq] at hx; simp [vLevel] at hx
    rw [h7o _ (hne_t .td) (hne_t .tb) (by rw [hlv_eq]; exact hne_r _ (vLevel_bitV _)),
        h6o _ (hne_t .ta) (hne_t .tc) (hne_t .td),
        h5o _ (hne_r _ (vLevel_bitW _)) (hne_r _ (vLevel_bitX5 _)) (hne_r _ (vLevel_bitX0 _))
          (hne_r _ (vLevel_bitX1 _)) (hne_r _ (vLevel_bitU _)) (by rw [bitNextL_last]; exact hne_t .Lt) (hne_t .ta),
        h4o _ (hne_t .tb) (by rw [hlv_eq]; exact hne_r _ (vLevel_bitV _)) (hne_r _ (vLevel_bitW _)),
        h3o _ (hne_t .Lt) (hne_t .ta) (hne_t .tb),
        h2_top_eq x (by omega) (hne_t .Lt)]
  have h7_last : BitAt μ7 (Fin.last r) .Act_v_N := by
    have h2l := h2_call (Fin.last r) (by simp)
    have hkeep_r : ∀ v, vLevel v = r → v ≠ bitW r k (Fin.last r) → v ≠ bitX5 r k (Fin.last r) →
        v ≠ bitX0 r k (Fin.last r) → v ≠ bitX1 r k (Fin.last r) → v ≠ bitU r k (Fin.last r) →
        v ≠ bitV r k (Fin.last r) → μ7.val v = μ2.val v := fun v hv hw h5 h0 h1 hu hvv => by
      rw [h7o _ (hne_top_bit .td v hv) (hne_top_bit .tb v hv) (by rw [hlv_eq]; exact hvv),
          h6o _ (hne_top_bit .ta v hv) (hne_top_bit .tc v hv) (hne_top_bit .td v hv),
          h5o _ hw h5 h0 h1 hu (by rw [bitNextL_last]; exact hne_top_bit .Lt v hv) (hne_top_bit .ta v hv),
          h4o _ (hne_top_bit .tb v hv) (by rw [hlv_eq]; exact hvv) hw,
          h3o _ (hne_top_bit .Lt v hv) (hne_top_bit .ta v hv) (hne_top_bit .tb v hv)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [← hlv_eq]; exact h7_lv⟩
    · intro hr; dsimp only
      rw [hkeep_r _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))
            (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
          hkeep_r _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))
            (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]
      exact h2l.1 hr
    · rw [hkeep_r _ (vLevel_bitL _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))
            (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact h2l.2.1
    · rw [h7o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (by rw [hlv_eq]; exact ne_of_bitTag (by simp)),
          h6o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact h5_x0
    · rw [hkeep_r _ (vLevel_bitX3 _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))
            (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact h2l.2.2.2.2.1
    · rw [h7o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (by rw [hlv_eq]; exact ne_of_bitTag (by simp)),
          h6o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact h5_x5
    · rw [h7o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (by rw [hlv_eq]; exact ne_of_bitTag (by simp)),
          h6o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact h5_u
  have h7_top : TopAt μ7 .S1 := by
    refine ⟨?_, ?_, h7_tb, ?_⟩
    · rw [h7o _ (by simp) (by simp) (ne_lastV_top r k .Lt).symm, h6o _ (by simp) (by simp) (by simp),
          lastU_eq_bitU, ← bitNextL_last]; exact h5_Lt
    · rw [h7o _ (by simp) (by simp) (ne_lastV_top r k .ta).symm]; exact h6_ta
    · rw [h7o _ (by simp) (by simp) (ne_lastV_top r k .fin).symm, h6o _ (by simp) (by simp) (by simp),
          h5o _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))
            (ne_of_bitTag (by simp)) (by rw [bitNextL_last]; simp) (by simp),
          h4o _ (by simp) (ne_lastV_top r k .fin).symm (ne_of_bitTag (by simp)),
          h3o _ (by simp) (by simp) (by simp)]; exact h2_fn
  -- Phase 1b: return_down(r + 1)
  rcases reach_return_down hk (r + 1) le_rfl (by omega) μ7 (by simpa [Fin.last] using h7_last)
      (fun j hj => BitAt_of_eq (h2_call j (by omega)) (fun v hv => h7_keep_lt v (by omega))) with
      ⟨μ8, hr8, h8_0, h8_M0, h8_keep⟩
  -- Phase 2: flip0, enter_call(0), phase2_climb(1), (Lt, ta), (tc, fin)
  rcases reach_flip0 hk h8_0 with ⟨μ9, hr9, h9_0, h9_lvl⟩
  rcases reach_enter_call hk ⟨0, by omega⟩ h9_0 with ⟨μ10, hr10, h10_c0, h10_nL0, h10_keep⟩
  have h10_hi : ∀ (j : Fin (r + 1)), 1 ≤ j.val → BitAt μ10 j .M0 ∨ (j.val = 1 ∧ BitAt μ10 j .ActL_M0) := by
    intro j hj
    have h8j : BitAt μ8 j .M0 := h8_M0 j (by omega) (by omega)
    by_cases hj1 : j.val = 1
    · right
      have hnl0 : bitNextL r k ⟨0, by omega⟩ = bitL r k j := by
        have := bitNextL_eq_bitL (r := r) (k := k) ⟨0, by omega⟩ (by dsimp; omega)
        have hjeq : (⟨0 + 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by dsimp; omega)
        exact this.trans (congrArg (bitL r k) hjeq)
      have hneq_j : ∀ v, vLevel v = j.val → v ≠ bitL r k j → μ10.val v = μ8.val v := fun v hv hne => by
        rw [h10_keep v (by dsimp; omega) (by rw [hnl0]; exact hne), h9_lvl v (by omega)]
      refine ⟨hj1, ?_, by rw [← hnl0]; exact h10_nL0, ?_, ?_, ?_, ?_, ?_⟩
      · intro hj0; dsimp only
        rw [hneq_j _ (by simp [vLevel]; omega) (by unfold bitL; simp [hj0]),
            hneq_j _ (by simp [vLevel]; omega) (by unfold bitL; simp [hj0])]; exact h8j.1 hj0
      · rw [hneq_j _ (vLevel_bitX0 j) (ne_of_bitTag (by simp))]; exact h8j.2.2.1
      · rw [hneq_j _ (vLevel_bitX2 j) (ne_of_bitTag (by simp))]; exact h8j.2.2.2.1
      · rw [hneq_j _ (vLevel_bitX4 j) (ne_of_bitTag (by simp))]; exact h8j.2.2.2.2.1
      · rw [hneq_j _ (vLevel_bitU j)  (ne_of_bitTag (by simp))]; exact h8j.2.2.2.2.2.1
      · rw [hneq_j _ (vLevel_bitV j)  (ne_of_bitTag (by simp))]; exact h8j.2.2.2.2.2.2
    · left
      exact BitAt_of_eq h8j (fun v hv => by
        rw [h10_keep v (by dsimp; omega) (fun heq => by have := congrArg vLevel heq; rw [hv, vLevel_bitNextL] at this; dsimp at this; omega),
            h9_lvl v (by omega)])
  rcases reach_phase2_climb hk 1 (by omega) le_rfl μ10 (fun j hj => by omega) (Or.inl h10_c0)
      (by simpa [bitNextL] using h10_nL0) h10_hi with
      ⟨μ11, hr11, h11_u, h11_c, h11_Lt, h11_keep⟩
  have h11_top_eq : ∀ x, r + 1 ≤ vLevel x → x ≠ .top .Lt → μ11.val x = μ7.val x := fun x hx hne => by
    rw [h11_keep x hx hne,
        h10_keep x (by dsimp; omega) (fun heq => by
          by_cases hr0 : 0 < r
          · have := congrArg vLevel heq; rw [vLevel_bitNextL] at this; dsimp at this; omega
          · have h0l : (⟨0, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp; omega)
            rw [h0l, bitNextL_last] at heq; exact hne heq),
        h9_lvl x (by omega), h8_keep x hx]
  have h11_ta : μ11.val (.top .ta) = .top .tc := by rw [h11_top_eq (.top .ta) le_rfl (by simp)]; exact h7_top.2.1
  rcases kStep_of_core_single hk (a := .top .Lt) (b := .top .ta) (c := .top .tc)
      (ra := k + 1) (rb := 1) (rc := k + 2) rfl rfl h11_Lt h11_ta
      (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with
      ⟨μ12, hs12, h12_Lt, h12_ta, h12_tc, h12o⟩
  have h12_fn : μ12.val (.top .fin) = .top .fin0 := by
    rw [h12o _ (by simp) (by simp) (by simp), h11_top_eq (.top .fin) le_rfl (by simp)]; exact h7_top.2.2.2
  rcases kStep_of_core_single hk (a := .top .tc) (b := .top .fin) (c := .top .fin0)
      (ra := 2 * k + 1) (rb := 1) (rc := k + 1) rfl rfl h12_tc h12_fn
      (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with
      ⟨μ13, hs13, h13_tc, h13_fn, h13_f0, h13o⟩
  have hr_all : KReachable ⊤ (expProfile r k hk).rank k (expStart r k) μ13 :=
    kReachable_trans hk hr1 (kReachable_trans hk hr2 (kReachable_trans hk (kReachable_single hk hs3)
      (kReachable_trans hk (kReachable_single hk hs4) (kReachable_trans hk hr5
        (kReachable_trans hk (kReachable_single hk hs6) (kReachable_trans hk (kReachable_single hk hs7)
          (kReachable_trans hk hr8 (kReachable_trans hk hr9 (kReachable_trans hk hr10
            (kReachable_trans hk hr11 (kReachable_trans hk (kReachable_single hk hs12)
              (kReachable_single hk hs13))))))))))))
  have h13_non_top : ∀ x, vLevel x ≠ r + 1 → μ13.val x = μ11.val x := fun x hx => by
    have hne : ∀ n : TopNode, x ≠ .top n := fun n heq => hx (heq ▸ rfl)
    rw [h13o _ (hne .tc) (hne .fin) (hne .fin0), h12o _ (hne .Lt) (hne .ta) (hne .tc)]
  refine ⟨μ13, hr_all, isKStable_of_FIN hk ?_ ?_ ?_⟩
  · exact PadFrozen_of_eq h0.1 (fun v hv => by
      rw [h13_non_top v (by omega), h11_top_eq v (by omega) (fun heq => by rw [heq] at hv; simp [vLevel] at hv),
          h7_keep_pad v hv])
  · refine ⟨by rw [h13o _ (by simp) (by simp) (by simp)]; exact h12_Lt,
            by rw [h13o _ (by simp) (by simp) (by simp), h12o _ (by simp) (by simp) (by simp),
                   h11_top_eq (.top .tb) le_rfl (by simp)]; exact h7_top.2.2.1,
            h13_tc, h13_f0⟩
  · intro p
    by_cases hpr : p.val < r
    · rcases h11_u p hpr with hu | hc
      · exact Or.inr (Or.inl (BitAt_of_eq hu (fun v hv => h13_non_top v (by omega))))
      · exact Or.inr (Or.inr (Or.inr (BitAt_of_eq hc (fun v hv => h13_non_top v (by omega)))))
    · have hpl : p = Fin.last r := Fin.ext (by simp; omega)
      rw [hpl]
      rcases h11_c with hcN | hcC
      · exact Or.inl (BitAt_of_eq hcN (fun v hv => h13_non_top v (by simp at hv; omega)))
      · exact Or.inr (Or.inr (Or.inl (BitAt_of_eq hcC (fun v hv => h13_non_top v (by simp at hv; omega)))))

/-! ### Invariant, dead region, and potential for the exponential lower bound -/

/-- Whether a `TopState` has `μ(tb) = td` (post-phase-1). -/
def TopInS1 : TopState → Bool
  | .S1 | .ActLt_1 | .Act_tc | .FIN => true
  | _ => false

/-- Whether a `BitState` is in bypass (`C`) mode. -/
def isC : BitState → Bool
  | .CallC | .Act_w_C | .Act_x0_UnwC | .Act_u_C | .UnwC | .Act_v_C | .Act_x5_C | .Act_x3_C => true
  | _ => false

/-- Global local-state assignment matching `μ`: frozen padding, `TopAt`, and `BitAt` at every bit. -/
def ConfigMatch {r k : ℕ} (μ : Matching (ExpV r k))
    (bits : Fin (r + 1) → BitState) (top : TopState) : Prop :=
  PadFrozen μ ∧ TopAt μ top ∧ ∀ p : Fin (r + 1), BitAt μ p (bits p)

/-- Exactly one component (either `top` or a unique bit `p`) holds a single vertex. -/
def UniqueSingle {r : ℕ} (bits : Fin (r + 1) → BitState) (top : TopState) : Prop :=
  (topSingle r 2 top ≠ none ∧ ∀ p : Fin (r + 1), bitSingle r 2 p (bits p) = none) ∨
  (topSingle r 2 top = none ∧ ∃ p : Fin (r + 1),
    bitSingle r 2 p (bits p) ≠ none ∧ ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)

private theorem bitSingle_isSome_iff (r k₁ k₂ : ℕ) (p : Fin (r + 1)) (s : BitState) :
    bitSingle r k₁ p s = none ↔ bitSingle r k₂ p s = none := by
  cases s <;> simp [bitSingle]

private theorem topSingle_isSome_iff (r k₁ k₂ : ℕ) (s : TopState) :
    topSingle r k₁ s = none ↔ topSingle r k₂ s = none := by
  cases s <;> simp [topSingle]

/-- Active bit `p` is in a descending state (or unwinding below `Ret3`) for `DeadBypassDown`. -/
def DownActive {r : ℕ} (bits : Fin (r + 1) → BitState) (p : Fin (r + 1)) : Prop :=
  (bits p = .Act_v_N ∨ bits p = .Act_v_C ∨ bits p = .Act_x5_N ∨ bits p = .Act_x5_C ∨
   bits p = .Act_x3_N ∨ bits p = .Act_x3_C ∨ bits p = .Act_x2_Ret3) ∨
  ((bits p = .Act_w_N ∨ bits p = .Act_x0_UnwN ∨ bits p = .Act_u_N ∨
    bits p = .Act_w_C ∨ bits p = .Act_x0_UnwC ∨ bits p = .Act_u_C) ∧
    ∃ h : p.val < r, bits ⟨p.val + 1, by omega⟩ = .Ret3)

/-- Cycle-block dead region: `x3_i = Td_i` with the unique single vertex circulating in `{Ta_i, Tb_i, Tc_i}`. -/
def DeadCycle {r k : ℕ} (μ : Matching (ExpV r k)) : Prop :=
  PadFrozen μ ∧
  (∀ u, isPad u = false → μ.val u ≠ u → CoreAdj r k u (μ.val u)) ∧
  ∃ i : Fin r, μ.val (.up i .x3) = .up i .Td ∧
    ((μ.val (.up i .Ta) = .up i .Ta ∧ μ.val (.up i .Tb) = .up i .Tc ∧ ∀ v, μ.val v = v ↔ v = .up i .Ta) ∨
     (μ.val (.up i .Tc) = .up i .Tc ∧ μ.val (.up i .Ta) = .up i .Tb ∧ ∀ v, μ.val v = v ↔ v = .up i .Tc) ∨
     (μ.val (.up i .Tb) = .up i .Tb ∧ μ.val (.up i .Tc) = .up i .Ta ∧ ∀ v, μ.val v = v ↔ v = .up i .Tb))

/-- Bypass-before-S1 dead region: valid local states with `TopInS1 top = false` and some bit in `C` mode. -/
def DeadBypassUp {r k : ℕ} (μ : Matching (ExpV r k)) : Prop :=
  ∃ (bits : Fin (r + 1) → BitState) (top : TopState),
    ConfigMatch μ bits top ∧ UniqueSingle bits top ∧
    TopInS1 top = false ∧ ∃ i : Fin (r + 1), isC (bits i) = true

/-- Bypass-descending dead region: `top = S1`, active descending bit `p`, and some `i ≤ p` in `C` mode. -/
def DeadBypassDown {r k : ℕ} (μ : Matching (ExpV r k)) : Prop :=
  ∃ (bits : Fin (r + 1) → BitState) (p : Fin (r + 1)),
    ConfigMatch μ bits .S1 ∧
    bitSingle r 2 p (bits p) ≠ none ∧
    (∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none) ∧
    (∃ i : Fin (r + 1), i.val ≤ p.val ∧ isC (bits i) = true) ∧
    DownActive bits p

def Dead {r k : ℕ} (μ : Matching (ExpV r k)) : Prop :=
  DeadCycle μ ∨ DeadBypassUp μ ∨ DeadBypassDown μ

/-- Bit contribution to binary counter value `V`. -/
def bitVal : BitState → ℕ
  | .M1 | .ActL_M1 | .Act_x1_N | .Ret2 | .Act_x1_C => 1
  | _ => 0

/-- Lower-bit bonus `2^p - 1` when bit `p` is up-active. -/
def bitUpBonus {r : ℕ} (p : Fin (r + 1)) : BitState → ℕ
  | .ActL_M0 | .ActL_M1 | .Act_x0_Flip | .Act_x4 | .Act_x2_Up | .Act_x1_N => 2 ^ p.val - 1
  | _ => 0

/-- Within-bit phase contribution `0..3`. -/
def bitPhase : BitState → ℕ
  | .Act_x0_Flip => 1
  | .Act_x4      => 2
  | .Act_x2_Up   => 3
  | _            => 0

/-- Additive per-bit contribution `4 * (bitVal * 2^j + bitUpBonus) + bitPhase`. -/
def bitTerm {r : ℕ} (j : Fin (r + 1)) (s : BitState) : ℕ :=
  4 * (bitVal s * 2 ^ j.val + bitUpBonus j s) + bitPhase s

private def finSum : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => finSum (fun j => f j.castSucc) + f (Fin.last _)

private theorem finSum_update : ∀ {n : ℕ} (f : Fin n → ℕ) (p : Fin n) (v : ℕ),
    finSum (Function.update f p v) + f p = finSum f + v
  | 0, _, p, _ => p.elim0
  | m + 1, f, p, v => by
    refine Fin.lastCases ?_ (fun q => ?_) p
    · have heq : (fun j : Fin m => Function.update f (Fin.last m) v j.castSucc) = (fun j => f j.castSucc) := by
        funext j; exact Function.update_of_ne (Fin.castSucc_ne_last j) _ _
      simp only [finSum, heq, Function.update_self]; omega
    · have hne : Fin.last m ≠ q.castSucc := (Fin.castSucc_ne_last q).symm
      have heq : (fun j : Fin m => Function.update f q.castSucc v j.castSucc) =
          Function.update (fun j : Fin m => f j.castSucc) q v := by
        funext j
        by_cases hj : j = q
        · subst hj; simp
        · rw [Function.update_of_ne (by intro h; exact hj (Fin.castSucc_injective m h)), Function.update_of_ne hj]
      simp only [finSum, heq, Function.update_of_ne hne]
      have ih := finSum_update (fun j : Fin m => f j.castSucc) q v
      omega

private theorem le_finSum : ∀ {n : ℕ} (f : Fin n → ℕ) (p : Fin n), f p ≤ finSum f
  | 0, _, p => p.elim0
  | m + 1, f, p => by
    refine Fin.lastCases ?_ (fun q => ?_) p
    · simp only [finSum]; omega
    · simp only [finSum]; have := le_finSum (fun j : Fin m => f j.castSucc) q; omega

private theorem finSum_le_finSum : ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ j, f j ≤ g j) → finSum f ≤ finSum g
  | 0, _, _, _ => le_rfl
  | _ + 1, _, _, h => Nat.add_le_add (finSum_le_finSum fun j => h j.castSucc) (h (Fin.last _))

private theorem finSum_mul_left : ∀ {n : ℕ} (c : ℕ) (f : Fin n → ℕ),
    finSum (fun j => c * f j) = c * finSum f
  | 0, _, _ => by simp [finSum]
  | _ + 1, c, f => by simp only [finSum, finSum_mul_left c (fun j => f j.castSucc), Nat.mul_add]

private theorem finSum_pow_two : ∀ (n : ℕ), finSum (fun j : Fin n => 2 ^ j.val) = 2 ^ n - 1
  | 0 => rfl
  | m + 1 => by
    have hstep : finSum (fun j : Fin (m + 1) => 2 ^ j.val) = finSum (fun j : Fin m => 2 ^ j.val) + 2 ^ m := rfl
    rw [hstep, finSum_pow_two m]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    omega

/-- Potential `Phi` on pre-`S1`, `C`-free configurations `(bits, top)`. -/
def Phi {r : ℕ} (bits : Fin (r + 1) → BitState) (top : TopState) : ℕ :=
  match top with
  | .S0 => finSum (fun j : Fin (r + 1) => bitTerm j (bits j))
  | .ActLt_0 => 4 * (2 ^ (r + 1) - 1)
  | .Act_tb  => 4 * (2 ^ (r + 1) - 1) + 1
  | .RetTop  => 4 * (2 ^ (r + 1) - 1) + (if bits (Fin.last r) = .Act_w_N then 2 else 3)
  | .Act_ta  => 4 * (2 ^ (r + 1) - 1) + 3
  | .Act_td  => 4 * 2 ^ (r + 1)
  | _        => 0

private theorem Phi_S0_update {r : ℕ} (bits : Fin (r + 1) → BitState) (p : Fin (r + 1)) (s' : BitState) :
    Phi (Function.update bits p s') .S0 + bitTerm p (bits p) = Phi bits .S0 + bitTerm p s' := by
  have heq : (fun j : Fin (r + 1) => bitTerm j (Function.update bits p s' j)) =
      Function.update (fun j : Fin (r + 1) => bitTerm j (bits j)) p (bitTerm p s') := by
    funext j
    by_cases hj : j = p
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  simp only [Phi, heq]
  exact finSum_update (fun j => bitTerm j (bits j)) p (bitTerm p s')

private theorem Phi_S0_update2 {r : ℕ} (bits : Fin (r + 1) → BitState)
    {p q : Fin (r + 1)} (hpq : p ≠ q) (sp sq : BitState) :
    Phi (Function.update (Function.update bits p sp) q sq) .S0 + bitTerm p (bits p) + bitTerm q (bits q) =
    Phi bits .S0 + bitTerm p sp + bitTerm q sq := by
  have h1 := Phi_S0_update (Function.update bits p sp) q sq
  have h2 := Phi_S0_update bits p sp
  rw [Function.update_of_ne hpq.symm] at h1
  omega

private theorem bitTerm_le_Phi_S0 {r : ℕ} (bits : Fin (r + 1) → BitState) (p : Fin (r + 1)) :
    bitTerm p (bits p) ≤ Phi bits .S0 :=
  le_finSum (fun j => bitTerm j (bits j)) p

private theorem Phi_S0_le_of_passive_lt {r : ℕ} (bits : Fin (r + 1) → BitState)
    (hlast : bitTerm (Fin.last r) (bits (Fin.last r)) = 0)
    (hpass : ∀ j : Fin (r + 1), j ≠ Fin.last r → bitSingle r 2 j (bits j) = none) :
    Phi bits .S0 ≤ 4 * (2 ^ (r + 1) - 1) := by
  simp only [Phi]
  have hle : ∀ j : Fin (r + 1), bitTerm j (bits j) ≤ 4 * 2 ^ j.val := by
    intro j
    by_cases hj : j = Fin.last r
    · rw [hj, hlast]; exact Nat.zero_le _
    · have hp := hpass j hj
      cases h : bits j <;> simp [h, bitSingle] at hp
      all_goals simp [bitTerm, bitVal, bitUpBonus, bitPhase]
  calc finSum (fun j : Fin (r + 1) => bitTerm j (bits j))
      ≤ finSum (fun j : Fin (r + 1) => 4 * 2 ^ j.val) := finSum_le_finSum hle
    _ = 4 * finSum (fun j : Fin (r + 1) => 2 ^ j.val) := finSum_mul_left 4 _
    _ = 4 * (2 ^ (r + 1) - 1) := by rw [finSum_pow_two]

/-! #### Passive-neighbor classification from involution -/

private theorem ne_bitU_prev {r k : ℕ} {p : Fin (r + 1)} (hp : 0 < p.val) (v : ExpV r k)
    (hv : vLevel v = p.val) : v ≠ bitU r k ⟨p.val - 1, by omega⟩ := fun heq => by
  have := congrArg vLevel heq; rw [hv, vLevel_bitU] at this; dsimp at this; omega

private theorem ne_bitV_prev {r k : ℕ} {p : Fin (r + 1)} (hp : 0 < p.val) (v : ExpV r k)
    (hv : vLevel v = p.val) : v ≠ bitV r k ⟨p.val - 1, by omega⟩ := fun heq => by
  have := congrArg vLevel heq; rw [hv, vLevel_bitV] at this; dsimp at this; omega

private theorem not_BitVRet_of_eq_bitW {r k : ℕ} {μ : Matching (ExpV r k)} {p : Fin (r + 1)}
    (h : μ.val (bitV r k p) = bitW r k p) : ¬ BitVRet μ p := by
  intro hvr; unfold BitVRet at hvr; rw [h] at hvr
  split_ifs at hvr with hlt
  · rcases hvr with heq | heq
    · have := congrArg vLevel heq; rw [vLevel_bitW, vLevel_bitX2] at this; dsimp at this; omega
    · have := congrArg vLevel heq; rw [vLevel_bitW, vLevel_bitX3] at this; dsimp at this; omega
  · have := congrArg vLevel hvr; rw [vLevel_bitW] at this; simp [vLevel] at this; omega

private theorem passive_next_of_L_eq_u {r k : ℕ} {μ : Matching (ExpV r k)}
    {p : Fin (r + 1)} {s : BitState} (hp : 0 < p.val)
    (hbit : BitAt μ p s) (hpass : bitSingle r 2 p s = none)
    (hL : μ.val (bitL r k p) = bitU r k ⟨p.val - 1, by omega⟩)
    (hx2 : μ.val (bitX2 r k p) ≠ bitV r k ⟨p.val - 1, by omega⟩) :
    s = .M0 ∨ s = .M1 := by
  cases s <;> simp [bitSingle] at hpass
  · left; rfl
  · right; rfl
  · exfalso; exact ne_bitU_prev hp (bitX1 r k p) (vLevel_bitX1 p) (hbit.2.1.symm.trans hL)
  · exfalso; exact ne_bitU_prev hp (bitX2 r k p) (vLevel_bitX2 p) (hbit.2.1.symm.trans hL)
  · exfalso; exact ne_bitU_prev hp (bitX2 r k p) (vLevel_bitX2 p) (hbit.2.1.symm.trans hL)
  · exfalso; exact ne_bitU_prev hp (bitX2 r k p) (vLevel_bitX2 p) (hbit.2.1.symm.trans hL)
  · exfalso; exact hx2 hbit.2.2.2.2.1.choose_spec
  · exfalso; exact hx2 hbit.2.2.1.choose_spec

private theorem passive_next_of_x2_eq_v {r k : ℕ} {μ : Matching (ExpV r k)}
    {p : Fin (r + 1)} {s : BitState} (hp : 0 < p.val)
    (hbit : BitAt μ p s) (hpass : bitSingle r 2 p s = none)
    (hL : μ.val (bitL r k p) ≠ bitU r k ⟨p.val - 1, by omega⟩)
    (hx2 : μ.val (bitX2 r k p) = bitV r k ⟨p.val - 1, by omega⟩) :
    s = .Ret2 := by
  cases s <;> simp [bitSingle] at hpass
  · exfalso; exact hL hbit.2.1.choose_spec
  · exfalso; exact hL hbit.2.1.choose_spec
  · rfl
  · exfalso; have h2 : μ.val (bitX2 r k p) = bitL r k p := by rw [← hbit.2.1, μ.2]
    exact ne_bitV_prev hp (bitL r k p) (vLevel_bitL p) (h2.symm.trans hx2)
  · exfalso; have h2 : μ.val (bitX2 r k p) = bitL r k p := by rw [← hbit.2.1, μ.2]
    exact ne_bitV_prev hp (bitL r k p) (vLevel_bitL p) (h2.symm.trans hx2)
  · exfalso; have h2 : μ.val (bitX2 r k p) = bitL r k p := by rw [← hbit.2.1, μ.2]
    exact ne_bitV_prev hp (bitL r k p) (vLevel_bitL p) (h2.symm.trans hx2)
  · exfalso; exact hL hbit.2.1.choose_spec
  · exfalso; exact hL hbit.2.1.choose_spec

private theorem passive_next_of_x3_eq_v {r k : ℕ} {μ : Matching (ExpV r k)}
    {p : Fin (r + 1)} {s : BitState} (hp : 0 < p.val)
    (hbit : BitAt μ p s) (hpass : bitSingle r 2 p s = none)
    (hx3 : μ.val (bitX3 r k p) = bitV r k ⟨p.val - 1, by omega⟩) :
    s = .Ret3 := by
  cases s <;> simp [bitSingle] at hpass
  · exfalso; have h3 : μ.val (bitX3 r k p) = bitX2 r k p := by rw [← hbit.2.2.2.1, μ.2]
    exact ne_bitV_prev hp (bitX2 r k p) (vLevel_bitX2 p) (h3.symm.trans hx3)
  · exfalso; exact ne_bitV_prev hp (bitX4 r k p) (vLevel_bitX4 p) (hbit.2.2.2.2.1.symm.trans hx3)
  · exfalso; exact ne_bitV_prev hp (bitX4 r k p) (vLevel_bitX4 p) (hbit.2.2.2.2.1.symm.trans hx3)
  · rfl
  · exfalso; exact ne_bitV_prev hp (bitX4 r k p) (vLevel_bitX4 p) (hbit.2.2.2.2.1.symm.trans hx3)
  · exfalso; exact ne_bitV_prev hp (bitX4 r k p) (vLevel_bitX4 p) (hbit.2.2.2.1.symm.trans hx3)
  · exfalso; exact ne_bitV_prev hp (bitX4 r k p) (vLevel_bitX4 p) (hbit.2.2.2.2.2.1.symm.trans hx3)
  · exfalso; exact ne_bitV_prev hp (bitX4 r k p) (vLevel_bitX4 p) (hbit.2.2.2.2.1.symm.trans hx3)

private theorem passive_prev_of_u_ne_nL {r k : ℕ} {μ : Matching (ExpV r k)}
    {p : Fin (r + 1)} {s : BitState}
    (hbit : BitAt μ p s) (hpass : bitSingle r 2 p s = none)
    (hu : μ.val (bitU r k p) ≠ bitNextL r k p) :
    s = .CallN ∨ s = .CallC := by
  cases s <;> simp [bitSingle] at hpass
  · exfalso; exact hu hbit.2.2.2.2.2.1
  · exfalso; exact hu hbit.2.2.2.2.2.1
  · exfalso; exact hu hbit.2.2.2.2.2.1
  · exfalso; exact hu hbit.2.2.2.2.2.1
  · left; rfl
  · exfalso; exact hu hbit.2.2.2.2.2.1
  · right; rfl
  · exfalso; exact hu hbit.2.2.2.2.2.2.1

private theorem passive_prev_of_vRet {r k : ℕ} {μ : Matching (ExpV r k)}
    {p : Fin (r + 1)} {s : BitState}
    (hbit : BitAt μ p s) (hpass : bitSingle r 2 p s = none)
    (hvr : BitVRet μ p) :
    s = .UnwN ∨ s = .UnwC := by
  cases s <;> simp [bitSingle] at hpass
  · exfalso; exact not_BitVRet_of_eq_bitW hbit.2.2.2.2.2.2 hvr
  · exfalso; exact not_BitVRet_of_eq_bitW hbit.2.2.2.2.2.2 hvr
  · exfalso; exact not_BitVRet_of_eq_bitW hbit.2.2.2.2.2.2 hvr
  · exfalso; exact not_BitVRet_of_eq_bitW hbit.2.2.2.2.2.2 hvr
  · exfalso; exact not_BitVRet_of_eq_bitW hbit.2.2.2.2.2 hvr
  · left; rfl
  · exfalso; exact not_BitVRet_of_eq_bitW hbit.2.2.2.2.2.2 hvr
  · right; rfl

private theorem passive_top_of_Lt_eq_u {r k : ℕ} {μ : Matching (ExpV r k)} {top : TopState}
    (htop : TopAt μ top) (hpass : topSingle r 2 top = none)
    (hLt : μ.val (.top .Lt) = lastU r k) : top = .S0 ∨ top = .S1 := by
  cases top <;> simp [topSingle] at hpass
  · left; rfl
  · exfalso; exact ne_lastU_top r k .ta (hLt.symm.trans htop.1)
  · right; rfl

private theorem passive_top_of_tb_eq_v {r k : ℕ} {μ : Matching (ExpV r k)} {top : TopState}
    (htop : TopAt μ top) (hpass : topSingle r 2 top = none)
    (htb : μ.val (.top .tb) = lastV r k) : top = .RetTop := by
  cases top <;> simp [topSingle] at hpass
  · exfalso; have h2 : μ.val (.top .tb) = .top .ta := by rw [← htop.2.1, μ.2]
    exact ne_lastV_top r k .ta (htb.symm.trans h2)
  · rfl
  · exfalso; exact ne_lastV_top r k .td (htb.symm.trans htop.2.2.1)

/-! #### Step analysis helpers and `DeadCycle` closure -/

private theorem not_kStable_of_step {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    (h : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    ¬ IsKStable ⊤ (expProfile r k hk).rank k μ := by
  intro hst
  rcases h with ⟨_, a, b, hblk, _⟩
  exact hst.2 a b hblk

private theorem no_core_improve {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {a b c : ExpV r k} (ra rc : ℕ)
    (hb_pad : isPad b = false) (hμ : μ.val b = c)
    (hba : (a, ra) ∈ coreSpec r k b) (hbc : (c, rc) ∈ coreSpec r k b)
    (hno : ¬ (ra + k ≤ rc)) :
    ¬ (listRank (expPref r k) b a + k ≤ listRank (expPref r k) b (μ.val b)) := by
  rw [hμ, expRank_of_mem_coreSpec hk hb_pad hba, expRank_of_mem_coreSpec hk hb_pad hbc]
  exact hno

private theorem blockingMove_eval_single {r k : ℕ} {μ μ' : Matching (ExpV r k)}
    {τ b c : ExpV r k} {hτb : τ ≠ b} {hneq : μ.val τ ≠ b}
    (heq : μ' = blockingMove μ hτb hneq) (hτ : μ.val τ = τ) (hb : μ.val b = c) (hbc : b ≠ c) :
    μ'.val τ = b ∧ μ'.val b = τ ∧ μ'.val c = c ∧
    (∀ x, x ≠ τ → x ≠ b → x ≠ c → μ'.val x = μ.val x) := by
  subst heq
  refine ⟨blockingMove_apply_left μ hτb hneq, blockingMove_apply_right μ hτb hneq,
    blockingMove_apply_old_right μ hτb hneq hτ hb hbc, fun x hxτ hxb hxc =>
    blockingMove_apply_other μ hτb hneq hxτ hxb (by rw [hτ]; exact hxτ) (by rw [hb]; exact hxc)⟩

private theorem isPad_of_CoreAdj {r k : ℕ} (hk : 2 ≤ k) {a b : ExpV r k}
    (ha : isPad a = false) (hc : CoreAdj r k a b) : isPad b = false := by
  rcases List.mem_map.mp hc with ⟨⟨w, rw_⟩, hmw, hw⟩
  dsimp only at hw; subst w
  exact (validSpec_core r k hk a ha).mem_core (b, rw_) hmw |>.1

private theorem blockingMove_preserves_core {r k : ℕ} (hk : 2 ≤ k)
    {μ μ' : Matching (ExpV r k)} {τ b c : ExpV r k} {hτb : τ ≠ b} {hneq : μ.val τ ≠ b}
    (hpad : PadFrozen μ)
    (hcore : ∀ u, isPad u = false → μ.val u ≠ u → CoreAdj r k u (μ.val u))
    (hsing : ∀ v, μ.val v = v ↔ v = τ)
    (hτ_pad : isPad τ = false) (hc : CoreAdj r k τ b)
    (hb : μ.val b = c) (heq : μ' = blockingMove μ hτb hneq) :
    PadFrozen μ' ∧
    (∀ u, isPad u = false → μ'.val u ≠ u → CoreAdj r k u (μ'.val u)) ∧
    (∀ v, μ'.val v = v ↔ v = c) := by
  have hb_pad : isPad b = false := isPad_of_CoreAdj hk hτ_pad hc
  have hτ : μ.val τ = τ := (hsing τ).mpr rfl
  have hbc : b ≠ c := fun h => hτb.symm ((hsing b).mp (hb.trans h.symm))
  have hc_pad : isPad c = false := isPad_of_CoreAdj hk hb_pad (by rw [← hb]; exact hcore b hb_pad (by rw [hb]; exact hbc.symm))
  rcases blockingMove_eval_single heq hτ hb hbc with ⟨h1, h2, h3, ho⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j d
    rw [ho (.pad j d) (fun h => by rw [← h] at hτ_pad; simp [isPad] at hτ_pad)
        (fun h => by rw [← h] at hb_pad; simp [isPad] at hb_pad)
        (fun h => by rw [← h] at hc_pad; simp [isPad] at hc_pad)]
    exact hpad j d
  · intro u hu hne
    by_cases huτ : u = τ
    · rw [huτ, h1]; exact hc
    · by_cases hub : u = b
      · rw [hub, h2]; exact CoreAdj_symm hk hc
      · by_cases huc : u = c
        · exact absurd (by rw [huc, h3]) hne
        · rw [ho u huτ hub huc] at hne ⊢
          exact hcore u hu hne
  · intro v
    constructor
    · intro hv
      by_cases hvτ : v = τ
      · rw [hvτ, h1] at hv; exact absurd hv.symm hτb
      · by_cases hvb : v = b
        · rw [hvb, h2] at hv; exact absurd hv hτb
        · by_cases hvc : v = c
          · exact hvc
          · rw [ho v hvτ hvb hvc] at hv; exact absurd ((hsing v).mp hv) hvτ
    · intro hv; rw [hv]; exact h3

private theorem ConfigMatch_core {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} (hcm : ConfigMatch μ bits top) :
    ∀ u, isPad u = false → μ.val u ≠ u → CoreAdj r k u (μ.val u) := by
  intro u hu hne
  cases u with
  | pad _ _ => simp [isPad] at hu
  | top n => exact (TopAt_vertex_info hk hcm.2.1 (.top n) rfl).2 hne
  | b0 n => exact (BitAt_vertex_info hk (hcm.2.2 ⟨0, by omega⟩) (.b0 n) rfl).2 hne
  | up i n => exact (BitAt_vertex_info hk (hcm.2.2 ⟨i.val + 1, by omega⟩) (.up i n) rfl).2 hne

private theorem ConfigMatch_single_top {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {τ : ExpV r k}
    (hcm : ConfigMatch μ bits top)
    (ht : topSingle r k top = some τ)
    (hb : ∀ p : Fin (r + 1), bitSingle r 2 p (bits p) = none) :
    ∀ v, μ.val v = v ↔ v = τ := by
  intro v
  have h1 : ∀ u, μ.val u = u → u = τ := by
    intro u hu
    cases u with
    | pad j c => rw [hcm.1 j c] at hu; cases c <;> simp at hu
    | top n =>
      have := (TopAt_vertex_info hk hcm.2.1 (.top n) rfl).1.mp hu
      rw [ht] at this; exact (Option.some.inj this).symm
    | b0 n =>
      have h0 := (bitSingle_isSome_iff r 2 k ⟨0, by omega⟩ (bits ⟨0, by omega⟩)).mp (hb ⟨0, by omega⟩)
      have := (BitAt_vertex_info hk (hcm.2.2 ⟨0, by omega⟩) (.b0 n) rfl).1.mp hu
      rw [h0] at this; simp at this
    | up i n =>
      have hi := (bitSingle_isSome_iff r 2 k ⟨i.val + 1, by omega⟩ (bits ⟨i.val + 1, by omega⟩)).mp (hb ⟨i.val + 1, by omega⟩)
      have := (BitAt_vertex_info hk (hcm.2.2 ⟨i.val + 1, by omega⟩) (.up i n) rfl).1.mp hu
      rw [hi] at this; simp at this
  have hτ_lvl : vLevel τ = r + 1 := by
    cases top <;> simp [topSingle] at ht <;> subst ht <;> rfl
  exact ⟨h1 v, fun hv => by rw [hv]; exact (TopAt_vertex_info hk hcm.2.1 τ hτ_lvl).1.mpr ht⟩

private theorem ConfigMatch_single_bit {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)} {τ : ExpV r k}
    (hcm : ConfigMatch μ bits top)
    (ht : topSingle r 2 top = none)
    (hp : bitSingle r k p (bits p) = some τ)
    (hq : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none) :
    ∀ v, μ.val v = v ↔ v = τ := by
  intro v
  have h1 : ∀ u, μ.val u = u → u = τ := by
    intro u hu
    cases u with
    | pad j c => rw [hcm.1 j c] at hu; cases c <;> simp at hu
    | top n =>
      have ht' := (topSingle_isSome_iff r 2 k top).mp ht
      have := (TopAt_vertex_info hk hcm.2.1 (.top n) rfl).1.mp hu
      rw [ht'] at this; simp at this
    | b0 n =>
      let q : Fin (r + 1) := ⟨0, by omega⟩
      by_cases hqp : q = p
      · have := (BitAt_vertex_info hk (hcm.2.2 q) (.b0 n) rfl).1.mp hu
        rw [hqp, hp] at this; exact (Option.some.inj this).symm
      · have hqn := (bitSingle_isSome_iff r 2 k q (bits q)).mp (hq q hqp)
        have := (BitAt_vertex_info hk (hcm.2.2 q) (.b0 n) rfl).1.mp hu
        rw [hqn] at this; simp at this
    | up i n =>
      let q : Fin (r + 1) := ⟨i.val + 1, by omega⟩
      by_cases hqp : q = p
      · have := (BitAt_vertex_info hk (hcm.2.2 q) (.up i n) rfl).1.mp hu
        rw [hqp, hp] at this; exact (Option.some.inj this).symm
      · have hqn := (bitSingle_isSome_iff r 2 k q (bits q)).mp (hq q hqp)
        have := (BitAt_vertex_info hk (hcm.2.2 q) (.up i n) rfl).1.mp hu
        rw [hqn] at this; simp at this
  have hτ_lvl : vLevel τ = p.val := by
    cases hbp : bits p <;> simp [hbp, bitSingle] at hp <;> subst hp
    all_goals first
      | exact vLevel_bitL p | exact vLevel_bitX0 p | exact vLevel_bitX1 p
      | exact vLevel_bitX2 p | exact vLevel_bitX3 p | exact vLevel_bitX4 p
      | exact vLevel_bitX5 p | exact vLevel_bitU p | exact vLevel_bitV p | exact vLevel_bitW p
  exact ⟨h1 v, fun hv => by rw [hv]; exact (BitAt_vertex_info hk (hcm.2.2 p) τ hτ_lvl).1.mpr hp⟩

/-- `DeadCycle` is closed under `k`-blocking steps. -/
private theorem DeadCycle_step {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    (hd : DeadCycle μ) (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    DeadCycle μ' := by
  rcases hd with ⟨hpad, hcore, i, hx3, hcyc⟩
  have hTd : μ.val (.up i .Td) = .up i .x3 := by rw [← hx3, μ.2]
  rcases hcyc with ⟨hTa, hTb, hsing⟩ | ⟨hTc, hTa, hsing⟩ | ⟨hTb, hTc, hsing⟩
  · rcases kStep_single_core_spec hk hpad hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = .up i .Td ∨ b = .up i .Tc ∨ b = .up i .Tb := by
      simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl | rfl
    · exact absurd hle (no_core_improve hk (k + 1) 1 rfl hTd (by simp [coreSpec]) (by simp [coreSpec]) (by omega))
    · have hTc : μ.val (.up i .Tc) = .up i .Tb := by rw [← hTb, μ.2]
      exact absurd hle (no_core_improve hk (k + 1) 1 rfl hTc (by simp [coreSpec]) (by simp [coreSpec]) (by omega))
    · rcases blockingMove_preserves_core hk hpad hcore hsing rfl hcb hTb hμ' with ⟨hpad', hcore', hsing'⟩
      rcases blockingMove_eval_single hμ' hTa hTb (by simp) with ⟨h1, _, h3, ho⟩
      exact ⟨hpad', hcore', i, by rw [ho _ (by simp) (by simp) (by simp)]; exact hx3, Or.inr (Or.inl ⟨h3, h1, hsing'⟩)⟩
  · rcases kStep_single_core_spec hk hpad hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = .up i .Tb ∨ b = .up i .Ta := by simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · have hTb : μ.val (.up i .Tb) = .up i .Ta := by rw [← hTa, μ.2]
      exact absurd hle (no_core_improve hk (k + 1) 1 rfl hTb (by simp [coreSpec]) (by simp [coreSpec]) (by omega))
    · rcases blockingMove_preserves_core hk hpad hcore hsing rfl hcb hTa hμ' with ⟨hpad', hcore', hsing'⟩
      rcases blockingMove_eval_single hμ' hTc hTa (by simp) with ⟨h1, _, h3, ho⟩
      exact ⟨hpad', hcore', i, by rw [ho _ (by simp) (by simp) (by simp)]; exact hx3, Or.inr (Or.inr ⟨h3, h1, hsing'⟩)⟩
  · rcases kStep_single_core_spec hk hpad hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = .up i .Ta ∨ b = .up i .Tc := by simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · have hTa : μ.val (.up i .Ta) = .up i .Tc := by rw [← hTc, μ.2]
      exact absurd hle (no_core_improve hk (k + 2) 2 rfl hTa (by simp [coreSpec]) (by simp [coreSpec]) (by omega))
    · rcases blockingMove_preserves_core hk hpad hcore hsing rfl hcb hTc hμ' with ⟨hpad', hcore', hsing'⟩
      rcases blockingMove_eval_single hμ' hTb hTc (by simp) with ⟨h1, _, h3, ho⟩
      exact ⟨hpad', hcore', i, by rw [ho _ (by simp) (by simp) (by simp)]; exact hx3, Or.inl ⟨h3, h1, hsing'⟩⟩

/-- No matching in `DeadCycle` is `k`-stable. -/
private theorem DeadCycle_not_kStable {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hd : DeadCycle μ) : ¬ IsKStable ⊤ (expProfile r k hk).rank k μ := by
  rcases hd with ⟨_, _, i, _, hcyc⟩
  rcases hcyc with ⟨hTa, hTb, _⟩ | ⟨hTc, hTa, _⟩ | ⟨hTb, hTc, _⟩
  · rcases kStep_of_core_single hk (a := .up i .Ta) (b := .up i .Tb) (c := .up i .Tc)
        (ra := k + 2) (rb := 1) (rc := k + 1) rfl rfl hTa hTb
        (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with ⟨_, hs, _⟩
    exact not_kStable_of_step hk hs
  · rcases kStep_of_core_single hk (a := .up i .Tc) (b := .up i .Ta) (c := .up i .Tb)
        (ra := k + 1) (rb := 2) (rc := k + 2) rfl rfl hTc hTa
        (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with ⟨_, hs, _⟩
    exact not_kStable_of_step hk hs
  · rcases kStep_of_core_single hk (a := .up i .Tb) (b := .up i .Tc) (c := .up i .Ta)
        (ra := k + 1) (rb := 1) (rc := k + 1) rfl rfl hTb hTc
        (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with ⟨_, hs, _⟩
    exact not_kStable_of_step hk hs

/-! #### Unified transition outcome and active-Top step analysis -/

private def StepOutcome {r k : ℕ} (μ' : Matching (ExpV r k))
    (bits : Fin (r + 1) → BitState) (top : TopState) : Prop :=
  DeadCycle μ' ∨
  (∃ bits' top', ConfigMatch μ' bits' top' ∧ UniqueSingle bits' top' ∧ TopInS1 top' = false ∧
    ((∀ i, isC (bits i) = false) →
      ((∀ i, isC (bits' i) = false) ∧ Phi bits' top' ≤ Phi bits top + 1) ∨
      (∃ i, isC (bits' i) = true)) ∧
    ((∃ i, isC (bits i) = true) → ∃ i, isC (bits' i) = true)) ∨
  (top = .Act_td ∧ ((∃ i, isC (bits i) = true) → DeadBypassDown μ'))

/-- Helper: preserve `PadFrozen` across a single-active blocking move on non-pad vertices `τ, b, c`. -/
private theorem PadFrozen_of_move3 {r k : ℕ} {μ μ' : Matching (ExpV r k)} {τ b c : ExpV r k}
    (hpad : PadFrozen μ) (hτ : isPad τ = false) (hb : isPad b = false) (hc : isPad c = false)
    (ho : ∀ x, x ≠ τ → x ≠ b → x ≠ c → μ'.val x = μ.val x) : PadFrozen μ' :=
  PadFrozen_of_eq hpad fun v hv => ho v
    (fun h => by rw [h] at hv; cases τ <;> simp [vLevel, isPad] at hv hτ; omega)
    (fun h => by rw [h] at hv; cases b <;> simp [vLevel, isPad] at hv hb; omega)
    (fun h => by rw [h] at hv; cases c <;> simp [vLevel, isPad] at hv hc; omega)

/-- Helper: if `μ'` agrees with `μ` outside `{τ, b, c}` whose levels all lie in `S`, preserve `BitAt` at other levels. -/
private theorem BitAt_of_move3 {r k : ℕ} {μ μ' : Matching (ExpV r k)} {τ b c : ExpV r k}
    {q : Fin (r + 1)} {s : BitState} (hq : BitAt μ q s)
    (h1 : vLevel τ ≠ q.val) (h2 : vLevel b ≠ q.val) (h3 : vLevel c ≠ q.val)
    (ho : ∀ x, x ≠ τ → x ≠ b → x ≠ c → μ'.val x = μ.val x) : BitAt μ' q s :=
  BitAt_of_eq hq fun v hv => ho v (fun h => h1 (h ▸ hv)) (fun h => h2 (h ▸ hv)) (fun h => h3 (h ▸ hv))

private theorem TopAt_of_move3 {r k : ℕ} {μ μ' : Matching (ExpV r k)} {τ b c : ExpV r k}
    {top : TopState} (ht : TopAt μ top)
    (h1 : vLevel τ ≠ r + 1) (h2 : vLevel b ≠ r + 1) (h3 : vLevel c ≠ r + 1)
    (ho : ∀ x, x ≠ τ → x ≠ b → x ≠ c → μ'.val x = μ.val x) : TopAt μ' top :=
  TopAt_of_eq ht fun v hv => ho v (fun h => h1 (h ▸ hv)) (fun h => h2 (h ▸ hv)) (fun h => h3 (h ▸ hv))

private theorem ne_of_vLevel {r k : ℕ} {a b : ExpV r k} (h : vLevel a ≠ vLevel b) : a ≠ b :=
  fun heq => h (congrArg vLevel heq)

/-- Step analysis when `top` is the active component (`top ∈ {ActLt_0, Act_tb, Act_ta, Act_td}`). -/
private theorem step_active_top {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState}
    (hcm : ConfigMatch μ bits top) (ht_act : topSingle r 2 top ≠ none)
    (hb_pass : ∀ p : Fin (r + 1), bitSingle r 2 p (bits p) = none)
    (ht_ns1 : TopInS1 top = false)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    StepOutcome μ' bits top := by
  have hcore := ConfigMatch_core hk hcm
  have hpow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by omega)
  cases top <;> simp [topSingle, TopInS1] at ht_act ht_ns1
  · -- ActLt_0: τ = .top .Lt
    have hsing := ConfigMatch_single_top hk hcm (τ := .top .Lt) rfl hb_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = lastU r k ∨ b = .top .ta := by simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · exfalso
      have hlu_eq : lastU r k = bitU r k (Fin.last r) := lastU_eq_bitU
      have hlu_ne : μ.val (bitU r k (Fin.last r)) ≠ bitNextL r k (Fin.last r) := fun heq => by
        have hLt : μ.val (.top .Lt) = bitU r k (Fin.last r) := by rw [← bitNextL_last, ← heq, μ.2]
        exact ne_lastU_top r k .Lt (by rw [hlu_eq, ← hLt, hcm.2.1.1])
      have hlast_call := passive_prev_of_u_ne_nL (hcm.2.2 (Fin.last r)) (hb_pass (Fin.last r)) hlu_ne
      have hlu_x1 : μ.val (lastU r k) = bitX1 r k (Fin.last r) := by
        rw [hlu_eq]
        rcases hlast_call with hN | hC
        · have h1 := (hcm.2.2 (Fin.last r)); rw [hN] at h1; rw [← h1.2.2.2.1, μ.2]
        · have h1 := (hcm.2.2 (Fin.last r)); rw [hC] at h1; rw [← h1.2.2.2.1, μ.2]
      have hm1 : (ExpV.top .Lt, k + 1) ∈ coreSpec r k (lastU r k) ∧
          (bitX1 r k (Fin.last r), 1) ∈ coreSpec r k (lastU r k) := by
        rw [hlu_eq]; unfold bitU bitX1; split_ifs with hr
        · simp [coreSpec, nextL, show ¬ (r - 1 + 1 < r) by omega]
        · simp [coreSpec, nextL, show ¬ (0 < r) by simpa using hr]
      exact no_core_improve hk (k + 1) 1 (by rw [hlu_eq]; exact isPad_bitU _) hlu_x1 hm1.1 hm1.2 (by omega) hle
    · rcases blockingMove_eval_single hμ' hcm.2.1.1 hcm.2.1.2.1 (by simp) with ⟨h1, _, h3, ho⟩
      refine Or.inr (Or.inl ⟨bits, .Act_tb, ?_, Or.inl ⟨by simp [topSingle], hb_pass⟩, rfl, ?_, id⟩)
      · refine ⟨PadFrozen_of_move3 hcm.1 rfl rfl rfl ho,
          ⟨h1, h3, by rw [ho _ (by simp) (by simp) (by simp)]; exact hcm.2.1.2.2.1,
                   by rw [ho _ (by simp) (by simp) (by simp)]; exact hcm.2.1.2.2.2⟩,
          fun p => BitAt_of_move3 (hcm.2.2 p) (by simp [vLevel]; omega) (by simp [vLevel]; omega) (by simp [vLevel]; omega) ho⟩
      · intro hall; left; exact ⟨hall, by simp [Phi]⟩
  · -- Act_tb: τ = .top .tb
    have hsing := ConfigMatch_single_top hk hcm (τ := .top .tb) rfl hb_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = .top .ta ∨ b = .top .td ∨ b = lastV r k := by simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl | rfl
    · have hta : μ.val (.top .ta) = .top .Lt := by rw [← hcm.2.1.1, μ.2]
      exact absurd hle (no_core_improve hk (k + 1) 1 rfl hta (by simp [coreSpec]) (by simp [coreSpec]) (by omega))
    · have htd : μ.val (.top .td) = .top .tc := by rw [← hcm.2.1.2.2.1, μ.2]
      exact absurd hle (no_core_improve hk 2 1 rfl htd (by simp [coreSpec]) (by simp [coreSpec]) (by omega))
    · have hlu_ne : μ.val (bitU r k (Fin.last r)) ≠ bitNextL r k (Fin.last r) := fun heq => by
        have hLt : μ.val (.top .Lt) = bitU r k (Fin.last r) := by rw [← bitNextL_last, ← heq, μ.2]
        exact ne_lastU_top r k .ta (by rw [lastU_eq_bitU, ← hLt, hcm.2.1.1])
      have hlast_call := passive_prev_of_u_ne_nL (hcm.2.2 (Fin.last r)) (hb_pass (Fin.last r)) hlu_ne
      have hlv_eq : lastV r k = bitV r k (Fin.last r) := lastV_eq_bitV
      have hlv_w : μ.val (lastV r k) = bitW r k (Fin.last r) := by
        rw [hlv_eq]; rcases hlast_call with hN | hC
        · have h := hcm.2.2 (Fin.last r); rw [hN] at h; exact h.2.2.2.2.2
        · have h := hcm.2.2 (Fin.last r); rw [hC] at h; exact h.2.2.2.2.2.2
      have hne_vw : lastV r k ≠ bitW r k (Fin.last r) := by rw [hlv_eq]; exact ne_of_bitTag (by simp)
      rcases blockingMove_eval_single hμ' hcm.2.1.2.1 hlv_w hne_vw with ⟨h1, h2, h3, ho⟩
      have hpad' : PadFrozen μ' :=
        PadFrozen_of_move3 hcm.1 rfl (by rw [hlv_eq]; exact isPad_bitV _) (isPad_bitW _) ho
      have htop' : TopAt μ' .RetTop :=
        ⟨by rw [ho _ (by simp) (ne_lastV_top r k .Lt).symm (ne_of_vLevel (by rw [vLevel_bitW]; simp [vLevel]))]; exact hcm.2.1.1,
         h1,
         by rw [ho _ (by simp) (ne_lastV_top r k .tc).symm (ne_of_vLevel (by rw [vLevel_bitW]; simp [vLevel]))]; exact hcm.2.1.2.2.1,
         by rw [ho _ (by simp) (ne_lastV_top r k .fin).symm (ne_of_vLevel (by rw [vLevel_bitW]; simp [vLevel]))]; exact hcm.2.1.2.2.2⟩
      have hVRet : BitVRet μ' (Fin.last r) := by unfold BitVRet; simp [← hlv_eq, h2]
      have hkeep_r : ∀ v, vLevel v = r → v ≠ bitV r k (Fin.last r) → v ≠ bitW r k (Fin.last r) → μ'.val v = μ.val v :=
        fun v hv hvv hvw => ho v (ne_of_vLevel (by rw [hv]; simp [vLevel])) (by rw [hlv_eq]; exact hvv) hvw
      have hTrap' : TrapRest μ' (Fin.last r) := fun hr => by
        dsimp only
        rw [hkeep_r _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
            hkeep_r _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]
        exact (hcm.2.2 (Fin.last r)).1 hr
      have hbit_other : ∀ q : Fin (r + 1), q ≠ Fin.last r → BitAt μ' q (bits q) := fun q hq =>
        BitAt_of_move3 (hcm.2.2 q) (by simp [vLevel]; omega)
          (by rw [hlv_eq, vLevel_bitV]; exact fun h => hq (Fin.ext (by simp [← h])))
          (by rw [vLevel_bitW]; exact fun h => hq (Fin.ext (by simp [← h]))) ho
      rcases hlast_call with hN | hC
      · let bits' := Function.update bits (Fin.last r) .Act_w_N
        have hlast_bit := hcm.2.2 (Fin.last r); rw [hN] at hlast_bit
        have hlast' : BitAt μ' (Fin.last r) .Act_w_N :=
          ⟨hTrap',
           by rw [hkeep_r _ (vLevel_bitL _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hlast_bit.2.1,
           by rw [hkeep_r _ (vLevel_bitX0 _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX1 _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX3 _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.1,
           hVRet, h3⟩
        refine Or.inr (Or.inl ⟨bits', .RetTop, ⟨hpad', htop', fun q => by
          by_cases hq : q = Fin.last r
          · subst hq; simpa [bits'] using hlast'
          · simpa [bits', Function.update_of_ne hq] using hbit_other q hq⟩,
          Or.inr ⟨rfl, Fin.last r, by simp [bits', bitSingle], fun q hq => by simp only [bits', Function.update_of_ne hq]; exact hb_pass q⟩,
          rfl, ?_, ?_⟩)
        · intro hall; left; refine ⟨fun i => ?_, by simp [Phi, bits']⟩
          by_cases hi : i = Fin.last r
          · subst hi; simp [bits', isC]
          · simp only [bits', Function.update_of_ne hi]; exact hall i
        · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
          by_cases hif : i = Fin.last r
          · subst hif; rw [hN] at hi; simp [isC] at hi
          · simp only [bits', Function.update_of_ne hif]; exact hi
      · let bits' := Function.update bits (Fin.last r) .Act_w_C
        have hlast_bit := hcm.2.2 (Fin.last r); rw [hC] at hlast_bit
        have hlast' : BitAt μ' (Fin.last r) .Act_w_C :=
          ⟨hTrap',
           by rcases hlast_bit.2.1 with ⟨hr, hL⟩
              exact ⟨hr, by rw [hkeep_r _ (vLevel_bitL _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hL⟩,
           by rcases hlast_bit.2.2.2.2.1 with ⟨hr, hx2⟩
              exact ⟨hr, by rw [hkeep_r _ (vLevel_bitX2 _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hx2⟩,
           by rw [hkeep_r _ (vLevel_bitX0 _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX1 _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX3 _) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.2.1,
           hVRet, h3⟩
        refine Or.inr (Or.inl ⟨bits', .RetTop, ⟨hpad', htop', fun q => by
          by_cases hq : q = Fin.last r
          · subst hq; simpa [bits'] using hlast'
          · simpa [bits', Function.update_of_ne hq] using hbit_other q hq⟩,
          Or.inr ⟨rfl, Fin.last r, by simp [bits', bitSingle], fun q hq => by simp only [bits', Function.update_of_ne hq]; exact hb_pass q⟩,
          rfl, ?_, ?_⟩)
        · intro hall; exfalso; have := hall (Fin.last r); rw [hC] at this; simp [isC] at this
        · intro _; exact ⟨Fin.last r, by simp [bits', isC]⟩
  · -- Act_ta: τ = .top .ta
    have hsing := ConfigMatch_single_top hk hcm (τ := .top .ta) rfl hb_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = .top .Lt ∨ b = .top .tb ∨ b = .top .tc := by simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl | rfl
    · exact absurd hle (no_core_improve hk (k + 1) 1 rfl hcm.2.1.1 (by simp [coreSpec]) (by simp [coreSpec]) (by omega))
    · -- (ta, tb) -> Top = S0, last bit Unw{N,C} -> Act_v_{N,C}
      have hlv_eq : lastV r k = bitV r k (Fin.last r) := lastV_eq_bitV
      have hVRet_old : BitVRet μ (Fin.last r) := by
        unfold BitVRet; simp only [Fin.val_last, lt_self_iff_false, dite_false]
        rw [← hlv_eq, ← hcm.2.1.2.2.1, μ.2]
      have hlast_unw := passive_prev_of_vRet (hcm.2.2 (Fin.last r)) (hb_pass (Fin.last r)) hVRet_old
      rcases blockingMove_eval_single hμ' hcm.2.1.2.1 hcm.2.1.2.2.1 (ne_lastV_top r k .tb).symm with ⟨h1, _, h3, ho⟩
      have hpad' : PadFrozen μ' :=
        PadFrozen_of_move3 hcm.1 rfl rfl (by rw [hlv_eq]; exact isPad_bitV _) ho
      have htop' : TopAt μ' .S0 :=
        ⟨by rw [ho _ (by simp) (by simp) (ne_lastV_top r k .Lt).symm]; exact hcm.2.1.1,
         h1,
         by rw [ho _ (by simp) (by simp) (ne_lastV_top r k .tc).symm]; exact hcm.2.1.2.2.2.1,
         by rw [ho _ (by simp) (by simp) (ne_lastV_top r k .fin).symm]; exact hcm.2.1.2.2.2.2⟩
      have hkeep_r : ∀ v, vLevel v = r → v ≠ bitV r k (Fin.last r) → μ'.val v = μ.val v :=
        fun v hv hvv => ho v (ne_of_vLevel (by rw [hv]; simp [vLevel])) (ne_of_vLevel (by rw [hv]; simp [vLevel])) (by rw [hlv_eq]; exact hvv)
      have hTrap' : TrapRest μ' (Fin.last r) := fun hr => by
        dsimp only
        rw [hkeep_r _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)),
            hkeep_r _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp))]
        exact (hcm.2.2 (Fin.last r)).1 hr
      have hbit_other : ∀ q : Fin (r + 1), q ≠ Fin.last r → BitAt μ' q (bits q) := fun q hq =>
        BitAt_of_move3 (hcm.2.2 q) (by simp [vLevel]; omega) (by simp [vLevel]; omega)
          (by rw [hlv_eq, vLevel_bitV]; exact fun h => hq (Fin.ext (by simp [← h]))) ho
      rcases hlast_unw with hN | hC
      · let bits' := Function.update bits (Fin.last r) .Act_v_N
        have hlast_bit := hcm.2.2 (Fin.last r); rw [hN] at hlast_bit
        have hlast' : BitAt μ' (Fin.last r) .Act_v_N :=
          ⟨hTrap',
           by rw [hkeep_r _ (vLevel_bitL _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.1,
           by rw [hkeep_r _ (vLevel_bitX0 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX3 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX5 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitU _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.2.1,
           by rw [← hlv_eq]; exact h3⟩
        refine Or.inr (Or.inl ⟨bits', .S0, ⟨hpad', htop', fun q => by
          by_cases hq : q = Fin.last r
          · subst hq; simpa [bits'] using hlast'
          · simpa [bits', Function.update_of_ne hq] using hbit_other q hq⟩,
          Or.inr ⟨rfl, Fin.last r, by simp [bits', bitSingle], fun q hq => by simp only [bits', Function.update_of_ne hq]; exact hb_pass q⟩,
          rfl, ?_, ?_⟩)
        · intro hall; left
          have hle_phi : Phi bits' .S0 ≤ 4 * (2 ^ (r + 1) - 1) :=
            Phi_S0_le_of_passive_lt bits' (by simp [bits', bitTerm, bitVal, bitUpBonus, bitPhase])
              (fun j hj => by simp only [bits', Function.update_of_ne hj]; exact hb_pass j)
          refine ⟨fun i => ?_, by simp only [Phi] at hle_phi ⊢; omega⟩
          by_cases hi : i = Fin.last r
          · subst hi; simp [bits', isC]
          · simp only [bits', Function.update_of_ne hi]; exact hall i
        · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
          by_cases hif : i = Fin.last r
          · subst hif; rw [hN] at hi; simp [isC] at hi
          · simp only [bits', Function.update_of_ne hif]; exact hi
      · let bits' := Function.update bits (Fin.last r) .Act_v_C
        have hlast_bit := hcm.2.2 (Fin.last r); rw [hC] at hlast_bit
        have hlast' : BitAt μ' (Fin.last r) .Act_v_C :=
          ⟨hTrap',
           by rcases hlast_bit.2.1 with ⟨hr, hL⟩
              exact ⟨hr, by rw [hkeep_r _ (vLevel_bitL _) (ne_of_bitTag (by simp))]; exact hL⟩,
           by rcases hlast_bit.2.2.1 with ⟨hr, hx2⟩
              exact ⟨hr, by rw [hkeep_r _ (vLevel_bitX2 _) (ne_of_bitTag (by simp))]; exact hx2⟩,
           by rw [hkeep_r _ (vLevel_bitX0 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX3 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX5 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitU _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.2.2.1,
           by rw [← hlv_eq]; exact h3⟩
        refine Or.inr (Or.inl ⟨bits', .S0, ⟨hpad', htop', fun q => by
          by_cases hq : q = Fin.last r
          · subst hq; simpa [bits'] using hlast'
          · simpa [bits', Function.update_of_ne hq] using hbit_other q hq⟩,
          Or.inr ⟨rfl, Fin.last r, by simp [bits', bitSingle], fun q hq => by simp only [bits', Function.update_of_ne hq]; exact hb_pass q⟩,
          rfl, ?_, ?_⟩)
        · intro hall; exfalso; have := hall (Fin.last r); rw [hC] at this; simp [isC] at this
        · intro _; exact ⟨Fin.last r, by simp [bits', isC]⟩
    · -- (ta, tc) -> Top = Act_td
      rcases blockingMove_eval_single hμ' hcm.2.1.2.1 hcm.2.1.2.2.2.1 (by simp) with ⟨h1, _, h3, ho⟩
      refine Or.inr (Or.inl ⟨bits, .Act_td, ?_, Or.inl ⟨by simp [topSingle], hb_pass⟩, rfl, ?_, id⟩)
      · refine ⟨PadFrozen_of_move3 hcm.1 rfl rfl rfl ho,
          ⟨by rw [ho _ (by simp) (by simp) (by simp)]; exact hcm.2.1.1,
           h1,
           by rw [ho _ (by simp) (by simp) (by simp)]; exact hcm.2.1.2.2.1,
           h3,
           by rw [ho _ (by simp) (by simp) (by simp)]; exact hcm.2.1.2.2.2.2⟩,
          fun p => BitAt_of_move3 (hcm.2.2 p) (by simp [vLevel]; omega) (by simp [vLevel]; omega) (by simp [vLevel]; omega) ho⟩
      · intro hall; left; exact ⟨hall, by simp only [Phi]; omega⟩
  · -- Act_td: τ = .top .td -> unique (td, tb) -> Top = S1, last bit Act_v_{N,C}
    have hsing := ConfigMatch_single_top hk hcm (τ := .top .td) rfl hb_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = .top .tc ∨ b = .top .tb := by simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · have htc : μ.val (.top .tc) = .top .ta := by rw [← hcm.2.1.2.1, μ.2]
      exact absurd hle (no_core_improve hk (k + 1) 1 rfl htc (by simp [coreSpec]) (by simp [coreSpec]) (by omega))
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rintro ⟨i, hi⟩
      have hlv_eq : lastV r k = bitV r k (Fin.last r) := lastV_eq_bitV
      have hVRet_old : BitVRet μ (Fin.last r) := by
        unfold BitVRet; simp only [Fin.val_last, lt_self_iff_false, dite_false]
        rw [← hlv_eq, ← hcm.2.1.2.2.1, μ.2]
      have hlast_unw := passive_prev_of_vRet (hcm.2.2 (Fin.last r)) (hb_pass (Fin.last r)) hVRet_old
      rcases blockingMove_eval_single hμ' hcm.2.1.2.2.2.1 hcm.2.1.2.2.1 (ne_lastV_top r k .tb).symm with ⟨_, h2, h3, ho⟩
      have hpad' : PadFrozen μ' :=
        PadFrozen_of_move3 hcm.1 rfl rfl (by rw [hlv_eq]; exact isPad_bitV _) ho
      have htop' : TopAt μ' .S1 :=
        ⟨by rw [ho _ (by simp) (by simp) (ne_lastV_top r k .Lt).symm]; exact hcm.2.1.1,
         by rw [ho _ (by simp) (by simp) (ne_lastV_top r k .ta).symm]; exact hcm.2.1.2.1,
         h2,
         by rw [ho _ (by simp) (by simp) (ne_lastV_top r k .fin).symm]; exact hcm.2.1.2.2.2.2⟩
      have hkeep_r : ∀ v, vLevel v = r → v ≠ bitV r k (Fin.last r) → μ'.val v = μ.val v :=
        fun v hv hvv => ho v (ne_of_vLevel (by rw [hv]; simp [vLevel])) (ne_of_vLevel (by rw [hv]; simp [vLevel])) (by rw [hlv_eq]; exact hvv)
      have hTrap' : TrapRest μ' (Fin.last r) := fun hr => by
        dsimp only
        rw [hkeep_r _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)),
            hkeep_r _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp))]
        exact (hcm.2.2 (Fin.last r)).1 hr
      have hbit_other : ∀ q : Fin (r + 1), q ≠ Fin.last r → BitAt μ' q (bits q) := fun q hq =>
        BitAt_of_move3 (hcm.2.2 q) (by simp [vLevel]; omega) (by simp [vLevel]; omega)
          (by rw [hlv_eq, vLevel_bitV]; exact fun h => hq (Fin.ext (by simp [← h]))) ho
      rcases hlast_unw with hN | hC
      · let bits' := Function.update bits (Fin.last r) .Act_v_N
        have hlast_bit := hcm.2.2 (Fin.last r); rw [hN] at hlast_bit
        have hlast' : BitAt μ' (Fin.last r) .Act_v_N :=
          ⟨hTrap',
           by rw [hkeep_r _ (vLevel_bitL _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.1,
           by rw [hkeep_r _ (vLevel_bitX0 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX3 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX5 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitU _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.2.1,
           by rw [← hlv_eq]; exact h3⟩
        refine ⟨bits', Fin.last r, ⟨hpad', htop', fun q => by
          by_cases hq : q = Fin.last r
          · subst hq; simpa [bits'] using hlast'
          · simpa [bits', Function.update_of_ne hq] using hbit_other q hq⟩,
          by simp [bits', bitSingle], fun q hq => by simp only [bits', Function.update_of_ne hq]; exact hb_pass q,
          ⟨i, by simp; omega, by
            by_cases hif : i = Fin.last r
            · subst hif; rw [hN] at hi; simp [isC] at hi
            · simp only [bits', Function.update_of_ne hif]; exact hi⟩,
          Or.inl (Or.inl (by simp [bits']))⟩
      · let bits' := Function.update bits (Fin.last r) .Act_v_C
        have hlast_bit := hcm.2.2 (Fin.last r); rw [hC] at hlast_bit
        have hlast' : BitAt μ' (Fin.last r) .Act_v_C :=
          ⟨hTrap',
           by rcases hlast_bit.2.1 with ⟨hr, hL⟩
              exact ⟨hr, by rw [hkeep_r _ (vLevel_bitL _) (ne_of_bitTag (by simp))]; exact hL⟩,
           by rcases hlast_bit.2.2.1 with ⟨hr, hx2⟩
              exact ⟨hr, by rw [hkeep_r _ (vLevel_bitX2 _) (ne_of_bitTag (by simp))]; exact hx2⟩,
           by rw [hkeep_r _ (vLevel_bitX0 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX3 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitX5 _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.2.1,
           by rw [hkeep_r _ (vLevel_bitU _) (ne_of_bitTag (by simp))]; exact hlast_bit.2.2.2.2.2.2.1,
           by rw [← hlv_eq]; exact h3⟩
        refine ⟨bits', Fin.last r, ⟨hpad', htop', fun q => by
          by_cases hq : q = Fin.last r
          · subst hq; simpa [bits'] using hlast'
          · simpa [bits', Function.update_of_ne hq] using hbit_other q hq⟩,
          by simp [bits', bitSingle], fun q hq => by simp only [bits', Function.update_of_ne hq]; exact hb_pass q,
          ⟨Fin.last r, le_rfl, by simp [bits', isC]⟩,
          Or.inl (Or.inr (Or.inl (by simp [bits'])))⟩

/-! #### Reusable StepOutcome builders & active-bit up-states (part 1) -/

private theorem top_eq_S0_of_v_eq_w {r k : ℕ} {μ : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (ht_ns1 : TopInS1 top = false)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hpv : μ.val (bitV r k p) = bitW r k p) : top = .S0 := by
  cases top <;> simp [topSingle, TopInS1] at ht_pass ht_ns1
  · rfl
  · exfalso
    have hlv : μ.val (bitV r k (Fin.last r)) = .top .tb := by rw [← lastV_eq_bitV, ← hcm.2.1.2.1, μ.2]
    have hvr : BitVRet μ (Fin.last r) := by unfold BitVRet; simp [hlv]
    by_cases hpl : Fin.last r = p
    · subst hpl; exact not_BitVRet_of_eq_bitW hpv hvr
    · rcases passive_prev_of_vRet (hcm.2.2 (Fin.last r)) (hq_pass _ hpl) hvr with hN | hC
      · have hb := hcm.2.2 (Fin.last r); rw [hN] at hb
        have hLt : μ.val (.top .Lt) = bitU r k (Fin.last r) := by rw [← bitNextL_last, ← hb.2.2.2.2.2.1, μ.2]
        exact ne_lastU_top r k .ta (by rw [lastU_eq_bitU, ← hLt, hcm.2.1.1])
      · have hb := hcm.2.2 (Fin.last r); rw [hC] at hb
        have hLt : μ.val (.top .Lt) = bitU r k (Fin.last r) := by rw [← bitNextL_last, ← hb.2.2.2.2.2.2.1, μ.2]
        exact ne_lastU_top r k .ta (by rw [lastU_eq_bitU, ← hLt, hcm.2.1.1])

private theorem mk_outcome_same_bit {r k : ℕ} {μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {p : Fin (r + 1)} {s' : BitState}
    (hpad' : PadFrozen μ') (htop' : TopAt μ' .S0)
    (hp' : BitAt μ' p s') (hother' : ∀ q : Fin (r + 1), q ≠ p → BitAt μ' q (bits q))
    (hs'_act : bitSingle r 2 p s' ≠ none)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hc_eq : isC s' = isC (bits p))
    (hphi : bitTerm p s' ≤ bitTerm p (bits p) + 1) :
    StepOutcome μ' bits .S0 := by
  let bits' := Function.update bits p s'
  refine Or.inr (Or.inl ⟨bits', .S0, ⟨hpad', htop', fun q => by
    by_cases hq : q = p
    · subst hq; simpa [bits'] using hp'
    · simpa [bits', Function.update_of_ne hq] using hother' q hq⟩,
    Or.inr ⟨rfl, p, by simp [bits', hs'_act], fun q hq => by simp only [bits', Function.update_of_ne hq]; exact hq_pass q hq⟩,
    rfl, ?_, ?_⟩)
  · intro hall; left
    have hupd := Phi_S0_update bits p s'
    refine ⟨fun i => ?_, by dsimp only [bits']; omega⟩
    by_cases hi : i = p
    · subst hi; simp [bits', hc_eq, hall i]
    · simp only [bits', Function.update_of_ne hi]; exact hall i
  · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
    by_cases hi' : i = p
    · subst hi'; simp [bits', hc_eq, hi]
    · simp only [bits', Function.update_of_ne hi']; exact hi

private theorem mk_outcome_pair_S0 {r k : ℕ} {μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {p q : Fin (r + 1)} {sp sq : BitState}
    (hpq : p ≠ q) (hpad' : PadFrozen μ') (htop' : TopAt μ' .S0)
    (hp' : BitAt μ' p sp) (hq' : BitAt μ' q sq)
    (hother' : ∀ j : Fin (r + 1), j ≠ p → j ≠ q → BitAt μ' j (bits j))
    (hsp_pass : bitSingle r 2 p sp = none) (hsq_act : bitSingle r 2 q sq ≠ none)
    (hpass : ∀ j : Fin (r + 1), j ≠ p → bitSingle r 2 j (bits j) = none)
    (hcp : isC (bits p) = true → isC sp = true)
    (hcq : isC (bits q) = true → isC sq = true)
    (hphi : isC sp = false → isC sq = false →
      bitTerm p sp + bitTerm q sq ≤ bitTerm p (bits p) + bitTerm q (bits q) + 1) :
    StepOutcome μ' bits .S0 := by
  let bits' := Function.update (Function.update bits p sp) q sq
  refine Or.inr (Or.inl ⟨bits', .S0, ⟨hpad', htop', fun j => by
    by_cases hjq : j = q
    · subst hjq; simpa [bits'] using hq'
    · by_cases hjp : j = p
      · subst hjp; simpa [bits', Function.update_of_ne hpq] using hp'
      · simpa [bits', Function.update_of_ne hjq, Function.update_of_ne hjp] using hother' j hjp hjq⟩,
    Or.inr ⟨rfl, q, by simp [bits', hsq_act], fun j hj => by
      by_cases hjp : j = p
      · subst hjp; simp [bits', Function.update_of_ne hpq, hsp_pass]
      · simp only [bits', Function.update_of_ne hj, Function.update_of_ne hjp]; exact hpass j hjp⟩,
    rfl, ?_, ?_⟩)
  · intro hall
    by_cases hsp_c : isC sp = true
    · right; exact ⟨p, by simp [bits', Function.update_of_ne hpq, hsp_c]⟩
    · by_cases hsq_c : isC sq = true
      · right; exact ⟨q, by simp [bits', hsq_c]⟩
      · left
        have hsp_f : isC sp = false := by cases h : isC sp <;> simp_all
        have hsq_f : isC sq = false := by cases h : isC sq <;> simp_all
        have hupd := Phi_S0_update2 bits hpq sp sq
        have hle := hphi hsp_f hsq_f
        refine ⟨fun i => ?_, by dsimp only [bits']; omega⟩
        by_cases hiq : i = q
        · subst hiq; simp [bits', hsq_f]
        · by_cases hip : i = p
          · subst hip; simp [bits', Function.update_of_ne hpq, hsp_f]
          · simp only [bits', Function.update_of_ne hiq, Function.update_of_ne hip]; exact hall i
  · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
    by_cases hiq : i = q
    · subst hiq; simp [bits', hcq hi]
    · by_cases hip : i = p
      · subst hip; simp [bits', Function.update_of_ne hpq, hcp hi]
      · simp only [bits', Function.update_of_ne hiq, Function.update_of_ne hip]; exact hi

/-- Helper: build `BitAt` from a move inside bit `p` on three vertices of level `p`, preserving `TrapRest p`. -/
private theorem TrapRest_of_move3_bit {r k : ℕ} {μ μ' : Matching (ExpV r k)} {p : Fin (r + 1)}
    {τ b c : ExpV r k} (ht : TrapRest μ p)
    (h1 : bitTag τ < 10) (h2 : bitTag b < 10) (h3 : bitTag c < 10)
    (ho : ∀ x, x ≠ τ → x ≠ b → x ≠ c → μ'.val x = μ.val x) : TrapRest μ' p := by
  intro hp; dsimp only
  have hne : ∀ (t : UpperNode), (t = .Td ∨ t = .Tb) →
      μ'.val (.up ⟨p.val - 1, by omega⟩ t) = μ.val (.up ⟨p.val - 1, by omega⟩ t) := fun t ht_eq => by
    let u : ExpV r k := .up ⟨p.val - 1, by omega⟩ t
    have htag : 10 ≤ bitTag u := by rcases ht_eq with rfl | rfl <;> simp [u]
    exact ho u (ne_of_bitTag (by omega)) (ne_of_bitTag (by omega)) (ne_of_bitTag (by omega))
  rw [hne .Td (Or.inl rfl), hne .Tb (Or.inr rfl)]
  exact ht hp

/-- Step analysis for active bit `p` in `{ActL_M0, ActL_M1, Act_x0_Flip, Act_x4}`. -/
private theorem step_bit_up1 {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (ht_ns1 : TopInS1 top = false)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hstate : bits p = .ActL_M0 ∨ bits p = .ActL_M1 ∨ bits p = .Act_x0_Flip ∨ bits p = .Act_x4)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    StepOutcome μ' bits top := by
  have hcore := ConfigMatch_core hk hcm
  have hbp := hcm.2.2 p
  have htop_S0 : top = .S0 := by
    apply top_eq_S0_of_v_eq_w hcm ht_pass ht_ns1 hq_pass
    rcases hstate with h | h | h | h <;> (rw [h] at hbp; exact hbp.2.2.2.2.2.2)
  subst htop_S0
  rcases hstate with hs | hs | hs | hs
  · -- ActL_M0: τ = bitL r k p
    rw [hs] at hbp
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitL r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : (∃ hp : 0 < p.val, b = bitU r k ⟨p.val - 1, by omega⟩) ∨ b = bitX1 r k p ∨ b = bitX2 r k p := by
      unfold bitL at hcb; split_ifs at hcb with hp
      · simp only [CoreAdj, coreSpec, prevU_eq_bitU, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
        rcases hcb with rfl | rfl | rfl
        · exact Or.inl ⟨hp, rfl⟩
        · exact Or.inr (Or.inl (by unfold bitX1; simp [hp]))
        · exact Or.inr (Or.inr (by unfold bitX2; simp [hp]))
      · simp only [CoreAdj, coreSpec, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
        rcases hcb with rfl | rfl
        · exact Or.inr (Or.inl (by unfold bitX1; simp [hp]))
        · exact Or.inr (Or.inr (by unfold bitX2; simp [hp]))
    rcases hb_mem with ⟨hp, hb_eq⟩ | rfl | rfl
    · exfalso
      rw [hb_eq] at hle
      let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
      have hqp : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
      have hnlq : bitNextL r k q = bitL r k p := by
        have := bitNextL_eq_bitL (r := r) (k := k) q (by dsimp [q]; omega)
        exact this.trans (congrArg (bitL r k) (Fin.ext (by dsimp [q]; omega)))
      have hu_ne : μ.val (bitU r k q) ≠ bitNextL r k q := fun heq => by
        have hLp : μ.val (bitL r k p) = bitU r k q := by rw [← hnlq, ← heq, μ.2]
        exact ne_bitU_prev hp (bitL r k p) (vLevel_bitL p) (hbp.2.1.symm.trans hLp)
      have hq_call := passive_prev_of_u_ne_nL (hcm.2.2 q) (hq_pass q hqp) hu_ne
      have hu_x1 : μ.val (bitU r k q) = bitX1 r k q := by
        rcases hq_call with hN | hC
        · have hb := hcm.2.2 q; rw [hN] at hb; rw [← hb.2.2.2.1, μ.2]
        · have hb := hcm.2.2 q; rw [hC] at hb; rw [← hb.2.2.2.1, μ.2]
      have hm : (bitL r k p, k + 1) ∈ coreSpec r k (bitU r k q) ∧ (bitX1 r k q, 1) ∈ coreSpec r k (bitU r k q) := by
        rw [← hnlq]; unfold bitU bitX1 bitNextL; split_ifs with hq0
        · simp [coreSpec, show q.val - 1 + 1 = q.val by omega]
        · simp [coreSpec, show q.val = 0 by omega]
      exact no_core_improve hk (k + 1) 1 (isPad_bitU q) hu_x1 hm.1 hm.2 (by omega) hle
    · -- (L_p, x1_p) -> Act_x0_Flip
      have hx1 : μ.val (bitX1 r k p) = bitX0 r k p := by rw [← hbp.2.2.1, μ.2]
      rcases blockingMove_eval_single hμ' hbp.2.1 hx1 (ne_of_bitTag (by simp)) with ⟨h1, _, h3, ho⟩
      refine mk_outcome_same_bit (s' := .Act_x0_Flip)
        (PadFrozen_of_move3 hcm.1 (isPad_bitL p) (isPad_bitX1 p) (isPad_bitX0 p) ho)
        (TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitL]; omega) (by rw [vLevel_bitX1]; omega) (by rw [vLevel_bitX0]; omega) ho)
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho, h1, h3,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
        (fun q hq => BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitL]; exact fun h => hq (Fin.ext h.symm))
          (by rw [vLevel_bitX1]; exact fun h => hq (Fin.ext h.symm)) (by rw [vLevel_bitX0]; exact fun h => hq (Fin.ext h.symm)) ho)
        (by simp [bitSingle]) hq_pass (by simp [hs, isC]) (by simp [hs, bitTerm, bitVal, bitUpBonus, bitPhase])
    · -- (L_p, x2_p): impossible at p = 0 (x2_0 = x3_0 at rank 1); at p > 0 -> Act_x3_N
      by_cases hp0 : 0 < p.val
      · rcases blockingMove_eval_single hμ' hbp.2.1 hbp.2.2.2.1 (ne_of_bitTag (by simp)) with ⟨h1, _, h3, ho⟩
        refine mk_outcome_same_bit (s' := .Act_x3_N)
          (PadFrozen_of_move3 hcm.1 (isPad_bitL p) (isPad_bitX2 p) (isPad_bitX3 p) ho)
          (TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitL]; omega) (by rw [vLevel_bitX2]; omega) (by rw [vLevel_bitX3]; omega) ho)
          ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho, h1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
           h3,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
          (fun q hq => BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitL]; exact fun h => hq (Fin.ext h.symm))
            (by rw [vLevel_bitX2]; exact fun h => hq (Fin.ext h.symm)) (by rw [vLevel_bitX3]; exact fun h => hq (Fin.ext h.symm)) ho)
          (by simp [bitSingle]) hq_pass (by simp [hs, isC]) (by simp [hs, bitTerm, bitVal, bitUpBonus, bitPhase])
      · exfalso
        have hL0 : bitL r k p = .b0 .t0 := by unfold bitL; simp [hp0]
        have hx20 : bitX2 r k p = .b0 .x2 := by unfold bitX2; simp [hp0]
        have hx30 : bitX3 r k p = .b0 .x3 := by unfold bitX3; simp [hp0]
        rw [hL0, hx20] at hle
        exact no_core_improve hk (c := .b0 .x3) (k + 1) 1 rfl (by rw [← hx20, ← hx30]; exact hbp.2.2.2.1)
          (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
  · -- ActL_M1: τ = bitL r k p
    rw [hs] at hbp
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitL r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : (∃ hp : 0 < p.val, b = bitU r k ⟨p.val - 1, by omega⟩) ∨ b = bitX1 r k p ∨ b = bitX2 r k p := by
      unfold bitL at hcb; split_ifs at hcb with hp
      · simp only [CoreAdj, coreSpec, prevU_eq_bitU, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
        rcases hcb with rfl | rfl | rfl
        · exact Or.inl ⟨hp, rfl⟩
        · exact Or.inr (Or.inl (by unfold bitX1; simp [hp]))
        · exact Or.inr (Or.inr (by unfold bitX2; simp [hp]))
      · simp only [CoreAdj, coreSpec, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
        rcases hcb with rfl | rfl
        · exact Or.inr (Or.inl (by unfold bitX1; simp [hp]))
        · exact Or.inr (Or.inr (by unfold bitX2; simp [hp]))
    rcases hb_mem with ⟨hp, hb_eq⟩ | rfl | rfl
    · exfalso
      rw [hb_eq] at hle
      let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
      have hqp : q ≠ p := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
      have hnlq : bitNextL r k q = bitL r k p := by
        have := bitNextL_eq_bitL (r := r) (k := k) q (by dsimp [q]; omega)
        exact this.trans (congrArg (bitL r k) (Fin.ext (by dsimp [q]; omega)))
      have hu_ne : μ.val (bitU r k q) ≠ bitNextL r k q := fun heq => by
        have hLp : μ.val (bitL r k p) = bitU r k q := by rw [← hnlq, ← heq, μ.2]
        exact ne_bitU_prev hp (bitL r k p) (vLevel_bitL p) (hbp.2.1.symm.trans hLp)
      have hq_call := passive_prev_of_u_ne_nL (hcm.2.2 q) (hq_pass q hqp) hu_ne
      have hu_x1 : μ.val (bitU r k q) = bitX1 r k q := by
        rcases hq_call with hN | hC
        · have hb := hcm.2.2 q; rw [hN] at hb; rw [← hb.2.2.2.1, μ.2]
        · have hb := hcm.2.2 q; rw [hC] at hb; rw [← hb.2.2.2.1, μ.2]
      have hm : (bitL r k p, k + 1) ∈ coreSpec r k (bitU r k q) ∧ (bitX1 r k q, 1) ∈ coreSpec r k (bitU r k q) := by
        rw [← hnlq]; unfold bitU bitX1 bitNextL; split_ifs with hq0
        · simp [coreSpec, show q.val - 1 + 1 = q.val by omega]
        · simp [coreSpec, show q.val = 0 by omega]
      exact no_core_improve hk (k + 1) 1 (isPad_bitU q) hu_x1 hm.1 hm.2 (by omega) hle
    · -- (L_p, x1_p): impossible at p = 0; at p > 0 -> Act_x2_Up (Delta Phi = -4*2^p + 3 <= 0)
      by_cases hp0 : 0 < p.val
      · rcases blockingMove_eval_single hμ' hbp.2.1 hbp.2.2.2.1 (ne_of_bitTag (by simp)) with ⟨h1, _, h3, ho⟩
        have h2p : 2 ≤ 2 ^ p.val := by
          have : 2 ^ 1 ≤ 2 ^ p.val := Nat.pow_le_pow_right (by omega) hp0
          simpa using this
        refine mk_outcome_same_bit (s' := .Act_x2_Up)
          (PadFrozen_of_move3 hcm.1 (isPad_bitL p) (isPad_bitX1 p) (isPad_bitX2 p) ho)
          (TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitL]; omega) (by rw [vLevel_bitX1]; omega) (by rw [vLevel_bitX2]; omega) ho)
          ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho, h1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
           h3,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
          (fun q hq => BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitL]; exact fun h => hq (Fin.ext h.symm))
            (by rw [vLevel_bitX1]; exact fun h => hq (Fin.ext h.symm)) (by rw [vLevel_bitX2]; exact fun h => hq (Fin.ext h.symm)) ho)
          (by simp [bitSingle]) hq_pass (by simp [hs, isC])
          (by simp only [hs, bitTerm, bitVal, bitUpBonus, bitPhase]; omega)
      · exfalso
        have hL0 : bitL r k p = .b0 .t0 := by unfold bitL; simp [hp0]
        have hx10 : bitX1 r k p = .b0 .x1 := by unfold bitX1; simp [hp0]
        have hx20 : bitX2 r k p = .b0 .x2 := by unfold bitX2; simp [hp0]
        rw [hL0, hx10] at hle
        exact no_core_improve hk (c := .b0 .x2) (k + 1) 1 rfl (by rw [← hx10, ← hx20]; exact hbp.2.2.2.1)
          (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · -- (L_p, x2_p) -> Act_x1_N
      have hx2 : μ.val (bitX2 r k p) = bitX1 r k p := by rw [← hbp.2.2.2.1, μ.2]
      rcases blockingMove_eval_single hμ' hbp.2.1 hx2 (ne_of_bitTag (by simp)) with ⟨h1, _, h3, ho⟩
      refine mk_outcome_same_bit (s' := .Act_x1_N)
        (PadFrozen_of_move3 hcm.1 (isPad_bitL p) (isPad_bitX2 p) (isPad_bitX1 p) ho)
        (TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitL]; omega) (by rw [vLevel_bitX2]; omega) (by rw [vLevel_bitX1]; omega) ho)
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho, h1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
         h3,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
        (fun q hq => BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitL]; exact fun h => hq (Fin.ext h.symm))
          (by rw [vLevel_bitX2]; exact fun h => hq (Fin.ext h.symm)) (by rw [vLevel_bitX1]; exact fun h => hq (Fin.ext h.symm)) ho)
        (by simp [bitSingle]) hq_pass (by simp [hs, isC]) (by simp [hs, bitTerm, bitVal, bitUpBonus, bitPhase])
  · -- Act_x0_Flip: τ = bitX0 r k p -> unique (x0, x5) -> Act_x4
    rw [hs] at hbp
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX0 r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitX1 r k p ∨ b = bitX5 r k p := by
      unfold bitX0 at hcb; unfold bitX1 bitX5; split_ifs at hcb ⊢ <;> simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · exfalso
      have hx1 : μ.val (bitX1 r k p) = bitL r k p := by rw [← hbp.2.1, μ.2]
      unfold bitX0 bitX1 at hle; unfold bitX1 bitL at hx1; split_ifs at hle hx1
      · exact no_core_improve hk (k + 1) 1 rfl hx1 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk (2 * k + 1) (k + 1) rfl hx1 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · have hx5 : μ.val (bitX5 r k p) = bitX4 r k p := by rw [← hbp.2.2.2.2.1, μ.2]
      rcases blockingMove_eval_single hμ' hbp.2.2.1 hx5 (ne_of_bitTag (by simp)) with ⟨h1, _, h3, ho⟩
      refine mk_outcome_same_bit (s' := .Act_x4)
        (PadFrozen_of_move3 hcm.1 (isPad_bitX0 p) (isPad_bitX5 p) (isPad_bitX4 p) ho)
        (TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX0]; omega) (by rw [vLevel_bitX5]; omega) (by rw [vLevel_bitX4]; omega) ho)
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.1,
         h1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.1,
         h3,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
        (fun q hq => BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitX0]; exact fun h => hq (Fin.ext h.symm))
          (by rw [vLevel_bitX5]; exact fun h => hq (Fin.ext h.symm)) (by rw [vLevel_bitX4]; exact fun h => hq (Fin.ext h.symm)) ho)
        (by simp [bitSingle]) hq_pass (by simp [hs, isC]) (by simp [hs, bitTerm, bitVal, bitUpBonus, bitPhase])
  · -- Act_x4: τ = bitX4 r k p -> unique (x4, x3) -> Act_x2_Up
    rw [hs] at hbp
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX4 r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitX5 r k p ∨ b = bitX3 r k p := by
      unfold bitX4 at hcb; unfold bitX5 bitX3; split_ifs at hcb ⊢ <;> simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · exfalso
      have hx5 : μ.val (bitX5 r k p) = bitX0 r k p := by rw [← hbp.2.2.1, μ.2]
      unfold bitX4 bitX5 at hle; unfold bitX5 bitX0 at hx5; split_ifs at hle hx5
      · exact no_core_improve hk (2 * k + 1) (k + 1) rfl hx5 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk (2 * k + 1) (k + 1) rfl hx5 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · have hx3 : μ.val (bitX3 r k p) = bitX2 r k p := by rw [← hbp.2.2.2.1, μ.2]
      rcases blockingMove_eval_single hμ' hbp.2.2.2.2.1 hx3 (ne_of_bitTag (by simp)) with ⟨_, h2, h3, ho⟩
      refine mk_outcome_same_bit (s' := .Act_x2_Up)
        (PadFrozen_of_move3 hcm.1 (isPad_bitX4 p) (isPad_bitX3 p) (isPad_bitX2 p) ho)
        (TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX4]; omega) (by rw [vLevel_bitX3]; omega) (by rw [vLevel_bitX2]; omega) ho)
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
         h3, h2,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
        (fun q hq => BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitX4]; exact fun h => hq (Fin.ext h.symm))
          (by rw [vLevel_bitX3]; exact fun h => hq (Fin.ext h.symm)) (by rw [vLevel_bitX2]; exact fun h => hq (Fin.ext h.symm)) ho)
        (by simp [bitSingle]) hq_pass (by simp [hs, isC]) (by simp [hs, bitTerm, bitVal, bitUpBonus, bitPhase])

@[simp] private theorem isPad_bitNextL {r k : ℕ} (p : Fin (r + 1)) : isPad (bitNextL r k p) = false := by
  unfold bitNextL nextL; split_ifs <;> simp [isPad]

/-- Step analysis for active bit `p` in `{Act_x2_Up, Act_x1_N}`. -/
private theorem step_bit_x2_Up_x1_N {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (ht_ns1 : TopInS1 top = false)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hstate : bits p = .Act_x2_Up ∨ bits p = .Act_x1_N)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    StepOutcome μ' bits top := by
  have hcore := ConfigMatch_core hk hcm
  have hbp := hcm.2.2 p
  have htop_S0 : top = .S0 := by
    apply top_eq_S0_of_v_eq_w hcm ht_pass ht_ns1 hq_pass
    rcases hstate with h | h <;> (rw [h] at hbp; exact hbp.2.2.2.2.2.2)
  subst htop_S0
  rcases hstate with hs | hs
  · -- Act_x2_Up: τ = bitX2 r k p
    rw [hs] at hbp
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX2 r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitL r k p ∨ b = bitX1 r k p ∨ b = bitX3 r k p ∨
        (∃ q : Fin (r + 1), q.val + 1 = p.val ∧ b = bitV r k q) := by
      unfold bitX2 at hcb; split_ifs at hcb with hp
      · simp only [CoreAdj, coreSpec, prevV_eq_bitV, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
        rcases hcb with rfl | rfl | rfl | rfl
        · exact Or.inl (by unfold bitL; simp [hp])
        · exact Or.inr (Or.inl (by unfold bitX1; simp [hp]))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨p.val - 1, by omega⟩, by simp; omega, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl (by unfold bitX3; simp [hp])))
      · simp only [CoreAdj, coreSpec, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
        rcases hcb with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (by unfold bitX3; simp [hp])))
        · exact Or.inl (by unfold bitL; simp [hp])
        · exact Or.inr (Or.inl (by unfold bitX1; simp [hp]))
    rcases hb_mem with rfl | rfl | rfl | ⟨q, hqp, rfl⟩
    · exfalso
      have hL := hbp.2.1
      unfold bitX2 bitL at hle; unfold bitL bitX1 at hL; split_ifs at hle hL
      · exact no_core_improve hk (k + 2) (k + 1) rfl hL (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk 2 1 rfl hL (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · by_cases hp0 : 0 < p.val
      · exfalso
        have hx1 : μ.val (bitX1 r k p) = bitL r k p := by rw [← hbp.2.1, μ.2]
        unfold bitX2 bitX1 at hle; unfold bitX1 bitL at hx1; simp only [hp0, dite_true] at hle hx1
        exact no_core_improve hk (k + 2) 1 rfl hx1 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · -- p = 0: (x2_0, x1_0) -> ActL_M1
        have hx1 : μ.val (bitX1 r k p) = bitL r k p := by rw [← hbp.2.1, μ.2]
        rcases blockingMove_eval_single hμ' hbp.2.2.2.1 hx1 (ne_of_bitTag (by simp)) with ⟨_, h2, h3, ho⟩
        have hpv0 : p.val = 0 := by omega
        refine mk_outcome_same_bit (s' := .ActL_M1)
          (PadFrozen_of_move3 hcm.1 (isPad_bitX2 p) (isPad_bitX1 p) (isPad_bitL p) ho)
          (TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX2]; omega) (by rw [vLevel_bitX1]; omega) (by rw [vLevel_bitL]; omega) ho)
          ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho, h3,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
           h2,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
          (fun q hq => BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitX2]; exact fun h => hq (Fin.ext h.symm))
            (by rw [vLevel_bitX1]; exact fun h => hq (Fin.ext h.symm)) (by rw [vLevel_bitL]; exact fun h => hq (Fin.ext h.symm)) ho)
          (by simp [bitSingle]) hq_pass (by simp [hs, isC])
          (by simp [hs, bitTerm, bitVal, bitUpBonus, bitPhase, hpv0])
    · exfalso
      have hx3 := hbp.2.2.2.2.1
      unfold bitX2 bitX3 at hle; unfold bitX3 bitX4 at hx3; split_ifs at hle hx3
      · exact no_core_improve hk (k + 1) 1 rfl hx3 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk (k + 1) 1 rfl hx3 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · -- p > 0, b = bitV q (q = p - 1) -> Ret2 at p, Act_w_{N,C} at q
      have hp : 0 < p.val := by omega
      have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; omega
      have hqp_eq : (⟨p.val - 1, by omega⟩ : Fin (r + 1)) = q := Fin.ext (by simp; omega)
      have hnlq : bitNextL r k q = bitL r k p := by
        have := bitNextL_eq_bitL (r := r) (k := k) q (by omega)
        exact this.trans (congrArg (bitL r k) (Fin.ext (by simp; omega)))
      have hu_ne : μ.val (bitU r k q) ≠ bitNextL r k q := fun heq => by
        have hLp : μ.val (bitL r k p) = bitU r k q := by rw [← hnlq, ← heq, μ.2]
        have hLp' : μ.val (bitL r k p) = bitU r k ⟨p.val - 1, by omega⟩ := by rw [hqp_eq]; exact hLp
        exact ne_bitU_prev hp (bitX1 r k p) (vLevel_bitX1 p) (hbp.2.1.symm.trans hLp')
      have hq_call := passive_prev_of_u_ne_nL (hcm.2.2 q) (hq_pass q hpq.symm) hu_ne
      have hvq_w : μ.val (bitV r k q) = bitW r k q := by
        rcases hq_call with hN | hC
        · have hb := hcm.2.2 q; rw [hN] at hb; exact hb.2.2.2.2.2
        · have hb := hcm.2.2 q; rw [hC] at hb; exact hb.2.2.2.2.2.2
      rcases blockingMove_eval_single hμ' hbp.2.2.2.1 hvq_w (ne_of_bitTag (by simp)) with ⟨h1, h2, h3, ho⟩
      have hpad' := PadFrozen_of_move3 hcm.1 (isPad_bitX2 p) (isPad_bitV q) (isPad_bitW q) ho
      have htop' := TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX2]; omega) (by rw [vLevel_bitV]; omega)
        (by rw [vLevel_bitW]; omega) ho
      have hother' : ∀ j : Fin (r + 1), j ≠ p → j ≠ q → BitAt μ' j (bits j) := fun j hjp hjq =>
        BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitX2]; exact fun h => hjp (Fin.ext h.symm))
          (by rw [vLevel_bitV]; exact fun h => hjq (Fin.ext h.symm))
          (by rw [vLevel_bitW]; exact fun h => hjq (Fin.ext h.symm)) ho
      have hkeep_p : ∀ v, vLevel v = p.val → v ≠ bitX2 r k p → μ'.val v = μ.val v := fun v hv hv2 =>
        ho v hv2 (ne_of_vLevel (by rw [hv, vLevel_bitV]; omega))
          (ne_of_vLevel (by rw [hv, vLevel_bitW]; omega))
      have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitV r k q → v ≠ bitW r k q → μ'.val v = μ.val v := fun v hv hvv hvw =>
        ho v (ne_of_vLevel (by rw [hv, vLevel_bitX2]; omega)) hvv hvw
      have hp' : BitAt μ' p .Ret2 :=
        ⟨fun hp' => by dsimp only; rw [hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)), hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp))]; exact hbp.1 hp',
         by rw [hkeep_p _ (vLevel_bitL p) (ne_of_bitTag (by simp))]; exact hbp.2.1,
         by rw [hkeep_p _ (vLevel_bitX0 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
         ⟨hp, by rw [hqp_eq]; exact h1⟩,
         by rw [hkeep_p _ (vLevel_bitX3 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
         by rw [hkeep_p _ (vLevel_bitU p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
         by rw [hkeep_p _ (vLevel_bitV p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
      have hvr_q : BitVRet μ' q := by
        unfold BitVRet; have hqr : q.val < r := by omega
        simp only [hqr, dite_true]; left
        have hqp1 : (⟨q.val + 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by simp; omega)
        rw [hqp1]; exact h2
      have hTq' : TrapRest μ' q := fun hq0 => by
        dsimp only; rw [hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
          hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]
        exact (hcm.2.2 q).1 hq0
      have h2p : 1 ≤ 2 ^ p.val := Nat.one_le_pow p.val 2 (by omega)
      rcases hq_call with hN | hC
      · have hbq := hcm.2.2 q; rw [hN] at hbq
        have hq' : BitAt μ' q .Act_w_N :=
          ⟨hTq',
           by rw [hkeep_q _ (vLevel_bitL q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.1,
           by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
           by rw [hkeep_q _ (vLevel_bitX1 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
           hvr_q, h3⟩
        exact mk_outcome_pair_S0 hpq hpad' htop' hp' hq' hother' rfl (by simp [bitSingle]) hq_pass
          (by simp [hs, isC]) (by simp [hN, isC]) (fun _ _ => by simp only [hs, hN, bitTerm, bitVal, bitUpBonus, bitPhase]; omega)
      · have hbq := hcm.2.2 q; rw [hC] at hbq
        have hq' : BitAt μ' q .Act_w_C :=
          ⟨hTq',
           by rcases hbq.2.1 with ⟨h, e⟩; exact ⟨h, by rw [hkeep_q _ (vLevel_bitL q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
           by rcases hbq.2.2.2.2.1 with ⟨h, e⟩; exact ⟨h, by rw [hkeep_q _ (vLevel_bitX2 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
           by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
           by rw [hkeep_q _ (vLevel_bitX1 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
           hvr_q, h3⟩
        exact mk_outcome_pair_S0 hpq hpad' htop' hp' hq' hother' rfl (by simp [bitSingle]) hq_pass
          (by simp [hs, isC]) (by simp [hC, isC]) (by simp [isC])
  · -- Act_x1_N: τ = bitX1 r k p -> unique (x1, u) -> CallN at p, ActL_{M0,M1} at p+1 (or ActLt_0 at Top)
    rw [hs] at hbp
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX1 r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitL r k p ∨ b = bitX0 r k p ∨ b = bitX2 r k p ∨ b = bitU r k p := by
      unfold bitX1 at hcb; unfold bitL bitX0 bitX2 bitU; split_ifs at hcb ⊢ <;>
        (simp only [CoreAdj, coreSpec, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb;
         rcases hcb with rfl | rfl | rfl | rfl <;> simp)
    rcases hb_mem with rfl | rfl | rfl | rfl
    · exfalso
      have hL := hbp.2.1
      unfold bitX1 bitL at hle; unfold bitL bitX2 at hL; split_ifs at hle hL
      · exact no_core_improve hk (k + 1) (k + 2) rfl hL (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk 1 2 rfl hL (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · exfalso
      have hx0 := hbp.2.2.1
      unfold bitX1 bitX0 at hle; unfold bitX0 bitX5 at hx0; split_ifs at hle hx0
      · exact no_core_improve hk 1 2 rfl hx0 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk 1 2 rfl hx0 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · exfalso
      have hx2 : μ.val (bitX2 r k p) = bitL r k p := by rw [← hbp.2.1, μ.2]
      unfold bitX1 bitX2 at hle; unfold bitX2 bitL at hx2; split_ifs at hle hx2
      · exact no_core_improve hk (k + 1) 1 rfl hx2 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk (2 * k + 1) (k + 1) rfl hx2 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · -- (x1_p, u_p) divorcing bitNextL r k p
      have hne_unL : bitU r k p ≠ bitNextL r k p := ne_of_vLevel (by rw [vLevel_bitU, vLevel_bitNextL]; omega)
      rcases blockingMove_eval_single hμ' hbp.2.2.2.1 hbp.2.2.2.2.2.1 hne_unL with ⟨h1, _, h3, ho⟩
      have hpad' := PadFrozen_of_move3 hcm.1 (isPad_bitX1 p) (isPad_bitU p) (isPad_bitNextL p) ho
      have hkeep_p : ∀ v, vLevel v = p.val → v ≠ bitX1 r k p → v ≠ bitU r k p → μ'.val v = μ.val v := fun v hv hv1 hvu =>
        ho v hv1 hvu (ne_of_vLevel (by rw [hv, vLevel_bitNextL]; omega))
      have hp' : BitAt μ' p .CallN :=
        ⟨fun hp0 => by dsimp only; rw [hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
            hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.1 hp0,
         by rw [hkeep_p _ (vLevel_bitL p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.1,
         by rw [hkeep_p _ (vLevel_bitX0 p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
         h1,
         by rw [hkeep_p _ (vLevel_bitX3 p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
         by rw [hkeep_p _ (vLevel_bitV p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
      by_cases hpr : p.val < r
      · let q : Fin (r + 1) := ⟨p.val + 1, by omega⟩
        have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
        have hnl_eq : bitNextL r k p = bitL r k q := bitNextL_eq_bitL p hpr
        have hLq_u : μ.val (bitL r k q) = bitU r k ⟨q.val - 1, by omega⟩ := by
          have hqp : (⟨q.val - 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by simp [q])
          rw [hqp, ← hnl_eq, ← hbp.2.2.2.2.2.1, μ.2]
        have hx2q_ne : μ.val (bitX2 r k q) ≠ bitV r k ⟨q.val - 1, by omega⟩ := fun heq => by
          have hqp : (⟨q.val - 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by simp [q])
          rw [hqp] at heq
          have hv : μ.val (bitV r k p) = bitX2 r k q := by rw [← heq, μ.2]
          exact ne_of_vLevel (by rw [vLevel_bitW, vLevel_bitX2]; dsimp [q]; omega) (hbp.2.2.2.2.2.2.symm.trans hv)
        have hq_m := passive_next_of_L_eq_u (by dsimp [q]; omega) (hcm.2.2 q) (hq_pass q hpq.symm) hLq_u hx2q_ne
        have htop' := TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX1]; omega) (by rw [vLevel_bitU]; omega)
          (by rw [vLevel_bitNextL]; omega) ho
        have hother' : ∀ j : Fin (r + 1), j ≠ p → j ≠ q → BitAt μ' j (bits j) := fun j hjp hjq =>
          BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitX1]; exact fun h => hjp (Fin.ext h.symm))
            (by rw [vLevel_bitU]; exact fun h => hjp (Fin.ext h.symm))
            (by rw [vLevel_bitNextL]; exact fun h => hjq (Fin.ext (by dsimp [q]; omega))) ho
        have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitL r k q → μ'.val v = μ.val v := fun v hv hvL =>
          ho v (ne_of_vLevel (by rw [hv, vLevel_bitX1]; dsimp [q]; omega))
            (ne_of_vLevel (by rw [hv, vLevel_bitU]; dsimp [q]; omega)) (by rw [hnl_eq]; exact hvL)
        have hTq' : TrapRest μ' q := fun hq0 => by
          dsimp only; rw [hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)),
            hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp))]; exact (hcm.2.2 q).1 hq0
        have hpow : 2 ^ q.val = 2 ^ p.val + 2 ^ p.val := by
          have : q.val = p.val + 1 := rfl; rw [this, Nat.pow_succ]; omega
        have h2p : 1 ≤ 2 ^ p.val := Nat.one_le_pow p.val 2 (by omega)
        rcases hq_m with hM0 | hM1
        · have hbq := hcm.2.2 q; rw [hM0] at hbq
          have hq' : BitAt μ' q .ActL_M0 :=
            ⟨hTq', by rw [← hnl_eq]; exact h3,
             by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
             by rw [hkeep_q _ (vLevel_bitX2 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
             by rw [hkeep_q _ (vLevel_bitX4 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
             by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
             by rw [hkeep_q _ (vLevel_bitV q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.2⟩
          exact mk_outcome_pair_S0 hpq hpad' htop' hp' hq' hother' rfl (by simp [bitSingle]) hq_pass
            (by simp [hs, isC]) (by simp [hM0, isC]) (fun _ _ => by simp only [hs, hM0, bitTerm, bitVal, bitUpBonus, bitPhase]; omega)
        · have hbq := hcm.2.2 q; rw [hM1] at hbq
          have hq' : BitAt μ' q .ActL_M1 :=
            ⟨hTq', by rw [← hnl_eq]; exact h3,
             by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
             by rw [hkeep_q _ (vLevel_bitX1 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
             by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
             by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
             by rw [hkeep_q _ (vLevel_bitV q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.2⟩
          exact mk_outcome_pair_S0 hpq hpad' htop' hp' hq' hother' rfl (by simp [bitSingle]) hq_pass
            (by simp [hs, isC]) (by simp [hM1, isC]) (fun _ _ => by simp only [hs, hM1, bitTerm, bitVal, bitUpBonus, bitPhase]; omega)
      · -- p = Fin.last r -> CallN at r, Top = ActLt_0
        have hpl : p = Fin.last r := Fin.ext (by simp; omega)
        have hnl_Lt : bitNextL r k p = .top .Lt := by rw [hpl, bitNextL_last]
        have htop' : TopAt μ' .ActLt_0 :=
          ⟨by rw [← hnl_Lt]; exact h3,
           by rw [ho _ (ne_of_vLevel (by rw [vLevel_bitX1]; simp [vLevel]; omega))
                    (ne_of_vLevel (by rw [vLevel_bitU]; simp [vLevel]; omega)) (by rw [hnl_Lt]; simp)]; exact hcm.2.1.2.1,
           by rw [ho _ (ne_of_vLevel (by rw [vLevel_bitX1]; simp [vLevel]; omega))
                    (ne_of_vLevel (by rw [vLevel_bitU]; simp [vLevel]; omega)) (by rw [hnl_Lt]; simp)]; exact hcm.2.1.2.2.1,
           by rw [ho _ (ne_of_vLevel (by rw [vLevel_bitX1]; simp [vLevel]; omega))
                    (ne_of_vLevel (by rw [vLevel_bitU]; simp [vLevel]; omega)) (by rw [hnl_Lt]; simp)]; exact hcm.2.1.2.2.2⟩
        let bits' := Function.update bits p .CallN
        refine Or.inr (Or.inl ⟨bits', .ActLt_0, ⟨hpad', htop', fun q => by
          by_cases hq : q = p
          · subst hq; simpa [bits'] using hp'
          · simp only [bits', Function.update_of_ne hq]
            exact BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitX1]; exact fun h => hq (Fin.ext h.symm))
              (by rw [vLevel_bitU]; exact fun h => hq (Fin.ext h.symm)) (by rw [hnl_Lt]; simp [vLevel]; omega) ho⟩,
          Or.inl ⟨by simp [topSingle], fun q => by
            by_cases hq : q = p
            · subst hq; simp [bits', bitSingle]
            · simp only [bits', Function.update_of_ne hq]; exact hq_pass q hq⟩,
          rfl, ?_, ?_⟩)
        · intro hall; left
          have hbt := bitTerm_le_Phi_S0 bits p
          have hpv : p.val = r := by rw [hpl]; simp
          have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
          have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
          have hbt_eq : bitTerm p (bits p) = 4 * (2 ^ (r + 1) - 1) := by
            simp only [hs, bitTerm, bitVal, bitUpBonus, bitPhase, hpv]; omega
          refine ⟨fun i => ?_, by simp only [Phi] at hbt ⊢; omega⟩
          by_cases hi : i = p
          · subst hi; simp [bits', isC]
          · simp only [bits', Function.update_of_ne hi]; exact hall i
        · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
          by_cases hip : i = p
          · subst hip; rw [hs] at hi; simp [isC] at hi
          · simp only [bits', Function.update_of_ne hip]; exact hi

/-- Step analysis for active bit `p` in `Act_x1_C`. -/
private theorem step_bit_x1_C {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (ht_ns1 : TopInS1 top = false)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hs : bits p = .Act_x1_C)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    StepOutcome μ' bits top := by
  have hcore := ConfigMatch_core hk hcm
  have hbp := hcm.2.2 p; rw [hs] at hbp
  have htop_S0 : top = .S0 := top_eq_S0_of_v_eq_w hcm ht_pass ht_ns1 hq_pass hbp.2.2.2.2.2.2.2
  subst htop_S0
  rcases hbp.2.1 with ⟨hp, hLp⟩
  rcases hbp.2.2.2.2.1 with ⟨_, hx2p⟩
  have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX1 r k p) (by rw [hs]; rfl) hq_pass
  rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
    ⟨b, hτb, hneq, hcb, hle, hμ'⟩
  have hb_mem : b = bitL r k p ∨ b = bitX0 r k p ∨ b = bitX2 r k p ∨ b = bitU r k p := by
    unfold bitX1 at hcb; unfold bitL bitX0 bitX2 bitU; simp only [hp, dite_true] at hcb ⊢
    simp only [CoreAdj, coreSpec, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
    rcases hcb with rfl | rfl | rfl | rfl <;> simp
  rcases hb_mem with rfl | rfl | rfl | rfl
  · exfalso
    have hL' : μ.val (.up ⟨p.val - 1, by omega⟩ .L) = prevU r k ⟨p.val - 1, by omega⟩ := by
      rw [prevU_eq_bitU]; simpa [bitL, hp] using hLp
    unfold bitX1 bitL at hle; simp only [hp, dite_true] at hle
    exact no_core_improve hk (k + 1) 1 rfl hL' (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
  · exfalso
    have hx0 := hbp.2.2.1
    unfold bitX1 bitX0 at hle; unfold bitX0 bitX5 at hx0; simp only [hp, dite_true] at hle hx0
    exact no_core_improve hk 1 2 rfl hx0 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
  · -- (x1_p, x2_p) divorcing prevV = bitV q (q = p - 1) -> M1 at p, Act_v_{N,C} at q
    let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
    have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
    have hvr_q : BitVRet μ q := by
      unfold BitVRet; have hqr : q.val < r := by dsimp [q]; omega
      simp only [hqr, dite_true]; left
      have hqp1 : (⟨q.val + 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by dsimp [q]; omega)
      rw [hqp1, ← hx2p, μ.2]
    have hq_unw := passive_prev_of_vRet (hcm.2.2 q) (hq_pass q hpq.symm) hvr_q
    have hne_x2vq : bitX2 r k p ≠ bitV r k q := ne_of_vLevel (by rw [vLevel_bitX2, vLevel_bitV]; dsimp [q]; omega)
    rcases blockingMove_eval_single hμ' hbp.2.2.2.1 hx2p hne_x2vq with ⟨h1, _, h3, ho⟩
    have hpad' := PadFrozen_of_move3 hcm.1 (isPad_bitX1 p) (isPad_bitX2 p) (isPad_bitV q) ho
    have htop' := TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX1]; omega) (by rw [vLevel_bitX2]; omega)
      (by rw [vLevel_bitV]; dsimp [q]; omega) ho
    have hother' : ∀ j : Fin (r + 1), j ≠ p → j ≠ q → BitAt μ' j (bits j) := fun j hjp hjq =>
      BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitX1]; exact fun h => hjp (Fin.ext h.symm))
        (by rw [vLevel_bitX2]; exact fun h => hjp (Fin.ext h.symm))
        (by rw [vLevel_bitV]; exact fun h => hjq (Fin.ext h.symm)) ho
    have hkeep_p : ∀ v, vLevel v = p.val → v ≠ bitX1 r k p → v ≠ bitX2 r k p → μ'.val v = μ.val v := fun v hv hv1 hv2 =>
      ho v hv1 hv2 (ne_of_vLevel (by rw [hv, vLevel_bitV]; dsimp [q]; omega))
    have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitV r k q → μ'.val v = μ.val v := fun v hv hvv =>
      ho v (ne_of_vLevel (by rw [hv, vLevel_bitX1]; dsimp [q]; omega))
        (ne_of_vLevel (by rw [hv, vLevel_bitX2]; dsimp [q]; omega)) hvv
    have hp' : BitAt μ' p .M1 :=
      ⟨fun hp0 => by dsimp only; rw [hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
          hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.1 hp0,
       ⟨hp, by rw [hkeep_p _ (vLevel_bitL p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hLp⟩,
       by rw [hkeep_p _ (vLevel_bitX0 p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
       h1,
       by rw [hkeep_p _ (vLevel_bitX3 p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
       by rw [hkeep_p _ (vLevel_bitU p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.1,
       by rw [hkeep_p _ (vLevel_bitV p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.2⟩
    have hTq' : TrapRest μ' q := fun hq0 => by
      dsimp only; rw [hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)),
        hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp))]; exact (hcm.2.2 q).1 hq0
    rcases hq_unw with hN | hC
    · have hbq := hcm.2.2 q; rw [hN] at hbq
      have hq' : BitAt μ' q .Act_v_N :=
        ⟨hTq',
         by rw [hkeep_q _ (vLevel_bitL q) (ne_of_bitTag (by simp))]; exact hbq.2.1,
         by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
         by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitX5 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
         h3⟩
      exact mk_outcome_pair_S0 hpq hpad' htop' hp' hq' hother' rfl (by simp [bitSingle]) hq_pass
        (by simp [hs, isC]) (by simp [hN, isC]) (fun _ _ => by simp [hs, hN, bitTerm, bitVal, bitUpBonus, bitPhase])
    · have hbq := hcm.2.2 q; rw [hC] at hbq
      have hq' : BitAt μ' q .Act_v_C :=
        ⟨hTq',
         by rcases hbq.2.1 with ⟨h, e⟩; exact ⟨h, by rw [hkeep_q _ (vLevel_bitL q) (ne_of_bitTag (by simp))]; exact e⟩,
         by rcases hbq.2.2.1 with ⟨h, e⟩; exact ⟨h, by rw [hkeep_q _ (vLevel_bitX2 q) (ne_of_bitTag (by simp))]; exact e⟩,
         by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitX5 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.2.1,
         h3⟩
      exact mk_outcome_pair_S0 hpq hpad' htop' hp' hq' hother' rfl (by simp [bitSingle]) hq_pass
        (by simp [hs, isC]) (by simp [hC, isC]) (by simp [isC])
  · -- (x1_p, u_p) divorcing bitNextL r k p -> CallC at p
    have hne_unL : bitU r k p ≠ bitNextL r k p := ne_of_vLevel (by rw [vLevel_bitU, vLevel_bitNextL]; omega)
    rcases blockingMove_eval_single hμ' hbp.2.2.2.1 hbp.2.2.2.2.2.2.1 hne_unL with ⟨h1, _, h3, ho⟩
    have hpad' := PadFrozen_of_move3 hcm.1 (isPad_bitX1 p) (isPad_bitU p) (isPad_bitNextL p) ho
    have hkeep_p : ∀ v, vLevel v = p.val → v ≠ bitX1 r k p → v ≠ bitU r k p → μ'.val v = μ.val v := fun v hv hv1 hvu =>
      ho v hv1 hvu (ne_of_vLevel (by rw [hv, vLevel_bitNextL]; omega))
    have hp' : BitAt μ' p .CallC :=
      ⟨fun hp0 => by dsimp only; rw [hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
          hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.1 hp0,
       ⟨hp, by rw [hkeep_p _ (vLevel_bitL p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hLp⟩,
       by rw [hkeep_p _ (vLevel_bitX0 p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
       h1,
       ⟨hp, by rw [hkeep_p _ (vLevel_bitX2 p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hx2p⟩,
       by rw [hkeep_p _ (vLevel_bitX3 p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
       by rw [hkeep_p _ (vLevel_bitV p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.2⟩
    by_cases hpr : p.val < r
    · let q : Fin (r + 1) := ⟨p.val + 1, by omega⟩
      have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
      have hnl_eq : bitNextL r k p = bitL r k q := bitNextL_eq_bitL p hpr
      have hLq_u : μ.val (bitL r k q) = bitU r k ⟨q.val - 1, by omega⟩ := by
        have hqp : (⟨q.val - 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by simp [q])
        rw [hqp, ← hnl_eq, ← hbp.2.2.2.2.2.2.1, μ.2]
      have hx2q_ne : μ.val (bitX2 r k q) ≠ bitV r k ⟨q.val - 1, by omega⟩ := fun heq => by
        have hqp : (⟨q.val - 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by simp [q])
        rw [hqp] at heq
        have hv : μ.val (bitV r k p) = bitX2 r k q := by rw [← heq, μ.2]
        exact ne_of_vLevel (by rw [vLevel_bitW, vLevel_bitX2]; dsimp [q]; omega) (hbp.2.2.2.2.2.2.2.symm.trans hv)
      have hq_m := passive_next_of_L_eq_u (by dsimp [q]; omega) (hcm.2.2 q) (hq_pass q hpq.symm) hLq_u hx2q_ne
      have htop' := TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX1]; omega) (by rw [vLevel_bitU]; omega)
        (by rw [vLevel_bitNextL]; omega) ho
      have hother' : ∀ j : Fin (r + 1), j ≠ p → j ≠ q → BitAt μ' j (bits j) := fun j hjp hjq =>
        BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitX1]; exact fun h => hjp (Fin.ext h.symm))
          (by rw [vLevel_bitU]; exact fun h => hjp (Fin.ext h.symm))
          (by rw [vLevel_bitNextL]; exact fun h => hjq (Fin.ext (by dsimp [q]; omega))) ho
      have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitL r k q → μ'.val v = μ.val v := fun v hv hvL =>
        ho v (ne_of_vLevel (by rw [hv, vLevel_bitX1]; dsimp [q]; omega))
          (ne_of_vLevel (by rw [hv, vLevel_bitU]; dsimp [q]; omega)) (by rw [hnl_eq]; exact hvL)
      have hTq' : TrapRest μ' q := fun hq0 => by
        dsimp only; rw [hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)),
          hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp))]; exact (hcm.2.2 q).1 hq0
      rcases hq_m with hM0 | hM1
      · have hbq := hcm.2.2 q; rw [hM0] at hbq
        have hq' : BitAt μ' q .ActL_M0 :=
          ⟨hTq', by rw [← hnl_eq]; exact h3,
           by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
           by rw [hkeep_q _ (vLevel_bitX2 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitX4 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitV q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.2⟩
        exact mk_outcome_pair_S0 hpq hpad' htop' hp' hq' hother' rfl (by simp [bitSingle]) hq_pass
          (fun _ => rfl) (by simp [hM0, isC]) (by simp [isC])
      · have hbq := hcm.2.2 q; rw [hM1] at hbq
        have hq' : BitAt μ' q .ActL_M1 :=
          ⟨hTq', by rw [← hnl_eq]; exact h3,
           by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
           by rw [hkeep_q _ (vLevel_bitX1 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitV q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.2⟩
        exact mk_outcome_pair_S0 hpq hpad' htop' hp' hq' hother' rfl (by simp [bitSingle]) hq_pass
          (fun _ => rfl) (by simp [hM1, isC]) (by simp [isC])
    · -- p = Fin.last r -> CallC at r, Top = ActLt_0
      have hpl : p = Fin.last r := Fin.ext (by simp; omega)
      have hnl_Lt : bitNextL r k p = .top .Lt := by rw [hpl, bitNextL_last]
      have htop' : TopAt μ' .ActLt_0 :=
        ⟨by rw [← hnl_Lt]; exact h3,
         by rw [ho _ (ne_of_vLevel (by rw [vLevel_bitX1]; simp [vLevel]; omega))
                  (ne_of_vLevel (by rw [vLevel_bitU]; simp [vLevel]; omega)) (by rw [hnl_Lt]; simp)]; exact hcm.2.1.2.1,
         by rw [ho _ (ne_of_vLevel (by rw [vLevel_bitX1]; simp [vLevel]; omega))
                  (ne_of_vLevel (by rw [vLevel_bitU]; simp [vLevel]; omega)) (by rw [hnl_Lt]; simp)]; exact hcm.2.1.2.2.1,
         by rw [ho _ (ne_of_vLevel (by rw [vLevel_bitX1]; simp [vLevel]; omega))
                  (ne_of_vLevel (by rw [vLevel_bitU]; simp [vLevel]; omega)) (by rw [hnl_Lt]; simp)]; exact hcm.2.1.2.2.2⟩
      let bits' := Function.update bits p .CallC
      refine Or.inr (Or.inl ⟨bits', .ActLt_0, ⟨hpad', htop', fun q => by
        by_cases hq : q = p
        · subst hq; simpa [bits'] using hp'
        · simp only [bits', Function.update_of_ne hq]
          exact BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitX1]; exact fun h => hq (Fin.ext h.symm))
            (by rw [vLevel_bitU]; exact fun h => hq (Fin.ext h.symm)) (by rw [hnl_Lt]; simp [vLevel]; omega) ho⟩,
        Or.inl ⟨by simp [topSingle], fun q => by
          by_cases hq : q = p
          · subst hq; simp [bits', bitSingle]
          · simp only [bits', Function.update_of_ne hq]; exact hq_pass q hq⟩,
        rfl, fun _ => Or.inr ⟨p, by simp [bits', isC]⟩, fun _ => ⟨p, by simp [bits', isC]⟩⟩)

/-- When `BitVRet μ p` holds, `v_p` cannot `k`-improve to `w_p`. -/
private theorem BitVRet_no_improve_bitW {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {p : Fin (r + 1)} (hvr : BitVRet μ p)
    (hle : listRank (expPref r k) (bitV r k p) (bitW r k p) + k ≤
      listRank (expPref r k) (bitV r k p) (μ.val (bitV r k p))) : False := by
  unfold BitVRet at hvr
  by_cases hpr : p.val < r
  · simp only [hpr, dite_true] at hvr
    have hp1pos : 0 < (⟨p.val + 1, by omega⟩ : Fin (r + 1)).val := by simp
    by_cases hp : 0 < p.val
    · have hlt : p.val - 1 + 1 < r := by omega
      have hidx : (⟨(⟨p.val + 1, by omega⟩ : Fin (r + 1)).val - 1, by omega⟩ : Fin r) = ⟨p.val - 1 + 1, hlt⟩ :=
        Fin.ext (by simp; omega)
      simp only [bitV, bitW, bitX2, bitX3, hp, hp1pos, dite_true, hidx] at hle hvr
      rcases hvr with h2 | h3
      · exact no_core_improve hk (k + 2) 1 rfl h2 (by simp [coreSpec, hlt]) (by simp [coreSpec, hlt]) (by omega) hle
      · exact no_core_improve hk (k + 2) 2 rfl h3 (by simp [coreSpec, hlt]) (by simp [coreSpec, hlt]) (by omega) hle
    · have h0r : 0 < r := by omega
      have hidx : (⟨(⟨p.val + 1, by omega⟩ : Fin (r + 1)).val - 1, by omega⟩ : Fin r) = ⟨0, h0r⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [bitV, bitW, bitX2, bitX3, hp, hp1pos, dite_false, dite_true, hidx] at hle hvr
      rcases hvr with h2 | h3
      · exact no_core_improve hk (k + 2) 1 rfl h2 (by simp [coreSpec, h0r]) (by simp [coreSpec, h0r]) (by omega) hle
      · exact no_core_improve hk (k + 2) 2 rfl h3 (by simp [coreSpec, h0r]) (by simp [coreSpec, h0r]) (by omega) hle
  · simp only [hpr, dite_false] at hvr
    by_cases hp : 0 < p.val
    · have hnl : ¬(p.val - 1 + 1 < r) := by omega
      simp only [bitV, bitW, hp, dite_true] at hle hvr
      exact no_core_improve hk (k + 1) 1 rfl hvr (by simp [coreSpec, hnl]) (by simp [coreSpec, hnl]) (by omega) hle
    · have hnl : ¬(0 < r) := by omega
      simp only [bitV, bitW, hp, dite_false] at hle hvr
      exact no_core_improve hk (k + 1) 1 rfl hvr (by simp [coreSpec, hnl]) (by simp [coreSpec, hnl]) (by omega) hle

/-- Successor state for unwind steps 1 and 2 (`Act_w_* -> Act_x0_Unw* -> Act_u_*`). -/
def unwNext12 : BitState → BitState
  | .Act_w_N     => .Act_x0_UnwN
  | .Act_w_C     => .Act_x0_UnwC
  | .Act_x0_UnwN => .Act_u_N
  | .Act_x0_UnwC => .Act_u_C
  | s            => s

/-- Raw transition for active bit `p` in `{Act_w_N, Act_w_C, Act_x0_UnwN, Act_x0_UnwC}` (any passive `top`). -/
private theorem step_raw_unw12 {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hstate : bits p = .Act_w_N ∨ bits p = .Act_w_C ∨ bits p = .Act_x0_UnwN ∨ bits p = .Act_x0_UnwC)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    ConfigMatch μ' (Function.update bits p (unwNext12 (bits p))) top := by
  have hcore := ConfigMatch_core hk hcm
  have hbp := hcm.2.2 p
  have mk_same : ∀ (s' : BitState) (a b c : ExpV r k),
      isPad a = false → isPad b = false → isPad c = false →
      vLevel a = p.val → vLevel b = p.val → vLevel c = p.val →
      (∀ x, x ≠ a → x ≠ b → x ≠ c → μ'.val x = μ.val x) →
      BitAt μ' p s' →
      ConfigMatch μ' (Function.update bits p s') top := fun s' a b c ha hb hc hla hlb hlc ho hp' =>
    ⟨PadFrozen_of_move3 hcm.1 ha hb hc ho,
     TopAt_of_move3 hcm.2.1 (by omega) (by omega) (by omega) ho,
     fun q => by
       by_cases hq : q = p
       · subst hq; simpa using hp'
       · rw [Function.update_of_ne hq]
         exact BitAt_of_move3 (hcm.2.2 q) (by rw [hla]; exact fun h => hq (Fin.ext h.symm))
           (by rw [hlb]; exact fun h => hq (Fin.ext h.symm))
           (by rw [hlc]; exact fun h => hq (Fin.ext h.symm)) ho⟩
  rcases hstate with hs | hs | hs | hs
  · -- Act_w_N: τ = bitW r k p -> (w_p, x5_p) divorcing x0_p -> Act_x0_UnwN
    rw [hs] at hbp ⊢; dsimp only [unwNext12]
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitW r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitV r k p ∨ b = bitX5 r k p := by
      unfold bitW at hcb; unfold bitV bitX5; split_ifs at hcb ⊢ <;> simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · exact absurd hle (BitVRet_no_improve_bitW hk hbp.2.2.2.2.2.1)
    · have hx5 : μ.val (bitX5 r k p) = bitX0 r k p := by rw [← hbp.2.2.1, μ.2]
      rcases blockingMove_eval_single hμ' hbp.2.2.2.2.2.2 hx5 (ne_of_bitTag (by simp)) with ⟨_, h2, h3, ho⟩
      refine mk_same .Act_x0_UnwN (bitW r k p) (bitX5 r k p) (bitX0 r k p)
        (isPad_bitW p) (isPad_bitX5 p) (isPad_bitX0 p) (vLevel_bitW p) (vLevel_bitX5 p) (vLevel_bitX0 p) ho
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.1,
         h3,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
         h2,
         by unfold BitVRet; rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1⟩
  · -- Act_w_C: τ = bitW r k p -> (w_p, x5_p) divorcing x0_p -> Act_x0_UnwC
    rw [hs] at hbp ⊢; dsimp only [unwNext12]
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitW r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitV r k p ∨ b = bitX5 r k p := by
      unfold bitW at hcb; unfold bitV bitX5; split_ifs at hcb ⊢ <;> simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · exact absurd hle (BitVRet_no_improve_bitW hk hbp.2.2.2.2.2.2.1)
    · have hx5 : μ.val (bitX5 r k p) = bitX0 r k p := by rw [← hbp.2.2.2.1, μ.2]
      rcases blockingMove_eval_single hμ' hbp.2.2.2.2.2.2.2 hx5 (ne_of_bitTag (by simp)) with ⟨_, h2, h3, ho⟩
      refine mk_same .Act_x0_UnwC (bitW r k p) (bitX5 r k p) (bitX0 r k p)
        (isPad_bitW p) (isPad_bitX5 p) (isPad_bitX0 p) (vLevel_bitW p) (vLevel_bitX5 p) (vLevel_bitX0 p) ho
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
         by rcases hbp.2.1 with ⟨h, e⟩; exact ⟨h, by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
         by rcases hbp.2.2.1 with ⟨h, e⟩; exact ⟨h, by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
         h3,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
         h2,
         by unfold BitVRet; rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.1⟩
  · -- Act_x0_UnwN: τ = bitX0 r k p -> (x0_p, x1_p) divorcing u_p -> Act_u_N
    rw [hs] at hbp ⊢; dsimp only [unwNext12]
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX0 r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitX1 r k p ∨ b = bitX5 r k p := by
      unfold bitX0 at hcb; unfold bitX1 bitX5; split_ifs at hcb ⊢ <;> simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · rcases blockingMove_eval_single hμ' hbp.2.2.1 hbp.2.2.2.1 (ne_of_bitTag (by simp)) with ⟨h1, _, h3, ho⟩
      refine mk_same .Act_u_N (bitX0 r k p) (bitX1 r k p) (bitU r k p)
        (isPad_bitX0 p) (isPad_bitX1 p) (isPad_bitU p) (vLevel_bitX0 p) (vLevel_bitX1 p) (vLevel_bitU p) ho
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.1,
         h1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
         h3,
         by unfold BitVRet; rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
    · exfalso
      have hx5 := hbp.2.2.2.2.2.1
      unfold bitX0 bitX5 at hle; unfold bitX5 bitW at hx5; split_ifs at hle hx5
      · exact no_core_improve hk (k + 1) 1 rfl hx5 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk (k + 1) 1 rfl hx5 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
  · -- Act_x0_UnwC: τ = bitX0 r k p -> (x0_p, x1_p) divorcing u_p -> Act_u_C
    rw [hs] at hbp ⊢; dsimp only [unwNext12]
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX0 r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitX1 r k p ∨ b = bitX5 r k p := by
      unfold bitX0 at hcb; unfold bitX1 bitX5; split_ifs at hcb ⊢ <;> simpa [CoreAdj, coreSpec] using hcb
    rcases hb_mem with rfl | rfl
    · rcases blockingMove_eval_single hμ' hbp.2.2.2.1 hbp.2.2.2.2.1 (ne_of_bitTag (by simp)) with ⟨h1, _, h3, ho⟩
      refine mk_same .Act_u_C (bitX0 r k p) (bitX1 r k p) (bitU r k p)
        (isPad_bitX0 p) (isPad_bitX1 p) (isPad_bitU p) (vLevel_bitX0 p) (vLevel_bitX1 p) (vLevel_bitU p) ho
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
         by rcases hbp.2.1 with ⟨h, e⟩; exact ⟨h, by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
         by rcases hbp.2.2.1 with ⟨h, e⟩; exact ⟨h, by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
         h1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.1,
         h3,
         by unfold BitVRet; rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.2⟩
    · exfalso
      have hx5 := hbp.2.2.2.2.2.2.1
      unfold bitX0 bitX5 at hle; unfold bitX5 bitW at hx5; split_ifs at hle hx5
      · exact no_core_improve hk (k + 1) 1 rfl hx5 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk (k + 1) 1 rfl hx5 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle

/-- Raw transition for active bit `p` in `{Act_u_N, Act_u_C}` (any passive `top`). -/
private theorem step_raw_act_u {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hstate : bits p = .Act_u_N ∨ bits p = .Act_u_C)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    let s' := if bits p = .Act_u_N then BitState.UnwN else BitState.UnwC
    (∃ (hpr : p.val < r), let q : Fin (r + 1) := ⟨p.val + 1, by omega⟩
      (bits q = .Ret2 ∧ ConfigMatch μ' (Function.update (Function.update bits p s') q .Act_x1_C) top) ∨
      (bits q = .Ret3 ∧ ConfigMatch μ' (Function.update (Function.update bits p s') q .Act_x2_Ret3) top)) ∨
    (p = Fin.last r ∧ top = .RetTop ∧ ConfigMatch μ' (Function.update bits p s') .Act_ta) := by
  intro s'
  have hcore := ConfigMatch_core hk hcm
  have hbp := hcm.2.2 p
  have hsing : ∀ v : ExpV r k, μ.val v = v ↔ v = bitU r k p :=
    ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitU r k p)
      (by rcases hstate with h | h <;> simp [h, bitSingle]) hq_pass
  have hu_sing : μ.val (bitU r k p) = bitU r k p := (hsing _).mpr rfl
  have hx0_x1 : μ.val (bitX0 r k p) = bitX1 r k p := by
    rcases hstate with h | h <;> rw [h] at hbp
    · exact hbp.2.2.1
    · exact hbp.2.2.2.1
  have hvr_p : BitVRet μ p := by
    rcases hstate with h | h <;> rw [h] at hbp
    · exact hbp.2.2.2.2.2.2
    · exact hbp.2.2.2.2.2.2.2
  rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
    ⟨b, hτb, hneq, hcb, hle, hμ'⟩
  have hb_mem : b = bitX1 r k p ∨ b = bitNextL r k p := by
    unfold bitU at hcb; unfold bitX1 bitNextL; split_ifs at hcb ⊢ with hp
    · have : p.val - 1 + 1 = p.val := by omega
      simpa [CoreAdj, coreSpec, this] using hcb
    · have : p.val = 0 := by omega
      simpa [CoreAdj, coreSpec, this] using hcb
  rcases hb_mem with rfl | rfl
  · exfalso
    have hx1 : μ.val (bitX1 r k p) = bitX0 r k p := by rw [← hx0_x1, μ.2]
    unfold bitU bitX1 at hle; unfold bitX1 bitX0 at hx1; split_ifs at hle hx1
    · exact no_core_improve hk (2 * k + 1) (k + 1) rfl hx1 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · exact no_core_improve hk (3 * k + 1) (2 * k + 1) rfl hx1 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
  · -- (u_p, bitNextL r k p) divorcing μ(bitNextL r k p)
    have mk_p' : ∀ (c : ExpV r k), vLevel c ≠ p.val →
        μ'.val (bitU r k p) = bitNextL r k p →
        (∀ x, x ≠ bitU r k p → x ≠ bitNextL r k p → x ≠ c → μ'.val x = μ.val x) →
        BitAt μ' p s' := fun c hlc h1 ho => by
      have hkeep : ∀ v, vLevel v = p.val → v ≠ bitU r k p → μ'.val v = μ.val v := fun v hv hvu =>
        ho v hvu (ne_of_vLevel (by rw [hv, vLevel_bitNextL]; omega)) (ne_of_vLevel (by rw [hv]; exact hlc.symm))
      have hT : TrapRest μ' p := fun hp0 => by
        dsimp only; rw [hkeep _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)),
          hkeep _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp))]; exact hbp.1 hp0
      have hvr' : BitVRet μ' p := by
        unfold BitVRet; rw [hkeep _ (vLevel_bitV p) (ne_of_bitTag (by simp))]; exact hvr_p
      rcases hstate with h | h
      · rw [h] at hbp; have hs' : s' = .UnwN := by simp [s', h]
        rw [hs']; exact ⟨hT,
          by rw [hkeep _ (vLevel_bitL p) (ne_of_bitTag (by simp))]; exact hbp.2.1,
          by rw [hkeep _ (vLevel_bitX0 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
          by rw [hkeep _ (vLevel_bitX3 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.1,
          by rw [hkeep _ (vLevel_bitX5 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
          h1, hvr'⟩
      · rw [h] at hbp; have hs' : s' = .UnwC := by simp [s', h]
        rw [hs']; exact ⟨hT,
          by rcases hbp.2.1 with ⟨h0, e⟩; exact ⟨h0, by rw [hkeep _ (vLevel_bitL p) (ne_of_bitTag (by simp))]; exact e⟩,
          by rcases hbp.2.2.1 with ⟨h0, e⟩; exact ⟨h0, by rw [hkeep _ (vLevel_bitX2 p) (ne_of_bitTag (by simp))]; exact e⟩,
          by rw [hkeep _ (vLevel_bitX0 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.1,
          by rw [hkeep _ (vLevel_bitX3 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
          by rw [hkeep _ (vLevel_bitX5 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
          h1, hvr'⟩
    by_cases hpr : p.val < r
    · left; refine ⟨hpr, ?_⟩
      let q : Fin (r + 1) := ⟨p.val + 1, by omega⟩
      have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
      have hqp : (⟨q.val - 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by simp [q])
      have hnl_eq : bitNextL r k p = bitL r k q := bitNextL_eq_bitL p hpr
      unfold BitVRet at hvr_p; simp only [hpr, dite_true] at hvr_p
      rcases hvr_p with hv2 | hv3
      · -- bits q = Ret2 -> Act_x1_C
        have hx2q : μ.val (bitX2 r k q) = bitV r k ⟨q.val - 1, by omega⟩ := by rw [hqp, ← hv2, μ.2]
        have hLq_ne : μ.val (bitL r k q) ≠ bitU r k ⟨q.val - 1, by omega⟩ := fun heq => by
          rw [hqp] at heq
          have huL : μ.val (bitU r k p) = bitL r k q := by rw [← heq, μ.2]
          exact ne_of_vLevel (by rw [vLevel_bitU, vLevel_bitL]; dsimp [q]; omega) (hu_sing.symm.trans huL)
        have hq_ret2 : bits q = .Ret2 := passive_next_of_x2_eq_v (by dsimp [q]; omega) (hcm.2.2 q) (hq_pass q hpq.symm) hLq_ne hx2q
        have hbq := hcm.2.2 q; rw [hq_ret2] at hbq
        have hμL : μ.val (bitNextL r k p) = bitX1 r k q := by rw [hnl_eq]; exact hbq.2.1
        rcases blockingMove_eval_single hμ' hu_sing hμL (by rw [hnl_eq]; exact ne_of_bitTag (by simp)) with ⟨h1, h2, h3, ho⟩
        have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitL r k q → v ≠ bitX1 r k q → μ'.val v = μ.val v := fun v hv hvL hv1 =>
          ho v (ne_of_vLevel (by rw [hv, vLevel_bitU]; dsimp [q]; omega)) (by rw [hnl_eq]; exact hvL) hv1
        have hp' := mk_p' (bitX1 r k q) (by rw [vLevel_bitX1]; dsimp [q]; omega) h1 ho
        have hq' : BitAt μ' q .Act_x1_C :=
          ⟨fun hq0 => by dsimp only; rw [hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
              hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.1 hq0,
           ⟨by dsimp [q]; omega, by rw [hqp, ← hnl_eq]; exact h2⟩,
           by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
           h3,
           by rcases hbq.2.2.2.1 with ⟨h0, e⟩; exact ⟨h0, by rw [hkeep_q _ (vLevel_bitX2 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
           by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitV q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.2⟩
        left; refine ⟨hq_ret2,
          PadFrozen_of_move3 hcm.1 (isPad_bitU p) (isPad_bitNextL p) (isPad_bitX1 q) ho,
          TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitU]; omega) (by rw [vLevel_bitNextL]; omega) (by rw [vLevel_bitX1]; dsimp [q]; omega) ho,
          fun j => by
            by_cases hjq : j = q
            · subst hjq; simpa [q] using hq'
            · rw [Function.update_of_ne hjq]
              by_cases hjp : j = p
              · subst hjp; simpa using hp'
              · rw [Function.update_of_ne hjp]
                exact BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitU]; exact fun h => hjp (Fin.ext h.symm))
                  (by rw [vLevel_bitNextL]; exact fun h => hjq (Fin.ext (by dsimp [q]; omega)))
                  (by rw [vLevel_bitX1]; exact fun h => hjq (Fin.ext h.symm)) ho⟩
      · -- bits q = Ret3 -> Act_x2_Ret3
        have hx3q : μ.val (bitX3 r k q) = bitV r k ⟨q.val - 1, by omega⟩ := by rw [hqp, ← hv3, μ.2]
        have hq_ret3 : bits q = .Ret3 := passive_next_of_x3_eq_v (by dsimp [q]; omega) (hcm.2.2 q) (hq_pass q hpq.symm) hx3q
        have hbq := hcm.2.2 q; rw [hq_ret3] at hbq
        have hμL : μ.val (bitNextL r k p) = bitX2 r k q := by rw [hnl_eq]; exact hbq.2.1
        rcases blockingMove_eval_single hμ' hu_sing hμL (by rw [hnl_eq]; exact ne_of_bitTag (by simp)) with ⟨h1, h2, h3, ho⟩
        have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitL r k q → v ≠ bitX2 r k q → μ'.val v = μ.val v := fun v hv hvL hv2 =>
          ho v (ne_of_vLevel (by rw [hv, vLevel_bitU]; dsimp [q]; omega)) (by rw [hnl_eq]; exact hvL) hv2
        have hp' := mk_p' (bitX2 r k q) (by rw [vLevel_bitX2]; dsimp [q]; omega) h1 ho
        have hq' : BitAt μ' q .Act_x2_Ret3 :=
          ⟨fun hq0 => by dsimp only; rw [hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
              hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.1 hq0,
           ⟨by dsimp [q]; omega, by rw [hqp, ← hnl_eq]; exact h2⟩,
           by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
           h3,
           by rcases hbq.2.2.2.1 with ⟨h0, e⟩; exact ⟨h0, by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
           by rw [hkeep_q _ (vLevel_bitX4 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
           by rw [hkeep_q _ (vLevel_bitV q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.2⟩
        right; refine ⟨hq_ret3,
          PadFrozen_of_move3 hcm.1 (isPad_bitU p) (isPad_bitNextL p) (isPad_bitX2 q) ho,
          TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitU]; omega) (by rw [vLevel_bitNextL]; omega) (by rw [vLevel_bitX2]; dsimp [q]; omega) ho,
          fun j => by
            by_cases hjq : j = q
            · subst hjq; simpa [q] using hq'
            · rw [Function.update_of_ne hjq]
              by_cases hjp : j = p
              · subst hjp; simpa using hp'
              · rw [Function.update_of_ne hjp]
                exact BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitU]; exact fun h => hjp (Fin.ext h.symm))
                  (by rw [vLevel_bitNextL]; exact fun h => hjq (Fin.ext (by dsimp [q]; omega)))
                  (by rw [vLevel_bitX2]; exact fun h => hjq (Fin.ext h.symm)) ho⟩
    · -- p = Fin.last r -> top = RetTop -> Act_ta
      right
      have hpl : p = Fin.last r := Fin.ext (by simp; omega)
      have hnl_Lt : bitNextL r k p = .top .Lt := by rw [hpl, bitNextL_last]
      have hvr_tb : μ.val (bitV r k p) = .top .tb := by unfold BitVRet at hvr_p; simpa [hpr] using hvr_p
      have htb_v : μ.val (.top .tb) = lastV r k := by
        have hv_eq : bitV r k p = lastV r k := by rw [hpl]; unfold bitV lastV; simp
        rw [← hv_eq, ← hvr_tb, μ.2]
      have htop_rt : top = .RetTop := passive_top_of_tb_eq_v hcm.2.1 ht_pass htb_v
      have htop_at := hcm.2.1; rw [htop_rt] at htop_at
      have hμL : μ.val (bitNextL r k p) = .top .ta := by rw [hnl_Lt]; exact htop_at.1
      rcases blockingMove_eval_single hμ' hu_sing hμL (by rw [hnl_Lt]; simp) with ⟨h1, h2, h3, ho⟩
      have hp' := mk_p' (.top .ta) (by simp [vLevel]; omega) h1 ho
      have hu_eq : bitU r k p = lastU r k := by rw [hpl]; unfold bitU lastU; simp
      have htop' : TopAt μ' .Act_ta :=
        ⟨by rw [← hnl_Lt, ← hu_eq]; exact h2,
         h3,
         by rw [ho _ (ne_of_vLevel (by rw [vLevel_bitU]; simp [vLevel]; omega)) (by rw [hnl_Lt]; simp) (by simp)]; exact htop_at.2.1,
         by rw [ho _ (ne_of_vLevel (by rw [vLevel_bitU]; simp [vLevel]; omega)) (by rw [hnl_Lt]; simp) (by simp)]; exact htop_at.2.2.1,
         by rw [ho _ (ne_of_vLevel (by rw [vLevel_bitU]; simp [vLevel]; omega)) (by rw [hnl_Lt]; simp) (by simp)]; exact htop_at.2.2.2⟩
      refine ⟨hpl, htop_rt,
        PadFrozen_of_move3 hcm.1 (isPad_bitU p) (isPad_bitNextL p) rfl ho,
        htop',
        fun j => by
          by_cases hjp : j = p
          · subst hjp; simpa using hp'
          · rw [Function.update_of_ne hjp]
            exact BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitU]; exact fun h => hjp (Fin.ext h.symm))
              (by rw [hnl_Lt]; simp [vLevel]; omega) (by simp [vLevel]; omega) ho⟩

/-- Successor state for `Act_v_* -> Act_x5_* -> Act_x3_*`. -/
def downNextVX5 : BitState → BitState
  | .Act_v_N  => .Act_x5_N
  | .Act_v_C  => .Act_x5_C
  | .Act_x5_N => .Act_x3_N
  | .Act_x5_C => .Act_x3_C
  | s         => s

/-- When `bitV r k p` is single and `bitU r k p = bitNextL r k p`, any blocking partner of `bitV r k p` is `bitW r k p`. -/
private theorem bitV_single_partner_eq_bitW {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)} {b : ExpV r k}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hv_sing : μ.val (bitV r k p) = bitV r k p)
    (hu_nL : μ.val (bitU r k p) = bitNextL r k p)
    (hcb : CoreAdj r k (bitV r k p) b)
    (hle : listRank (expPref r k) b (bitV r k p) + k ≤ listRank (expPref r k) b (μ.val b)) :
    b = bitW r k p := by
  by_cases hpr : p.val < r
  · let q : Fin (r + 1) := ⟨p.val + 1, Nat.succ_lt_succ hpr⟩
    have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
    have hqp : (⟨q.val - 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by simp [q])
    have hq0 : 0 < q.val := by dsimp [q]; omega
    have hnl_eq : bitNextL r k p = bitL r k q := bitNextL_eq_bitL p hpr
    have hLq_u : μ.val (bitL r k q) = bitU r k ⟨q.val - 1, by omega⟩ := by
      rw [hqp, ← hnl_eq, ← hu_nL, μ.2]
    have hx2q_ne : μ.val (bitX2 r k q) ≠ bitV r k ⟨q.val - 1, by omega⟩ := fun heq => by
      rw [hqp] at heq
      have hvv : μ.val (bitV r k p) = bitX2 r k q := by rw [← heq, μ.2]
      exact ne_of_vLevel (by rw [vLevel_bitV, vLevel_bitX2]; dsimp [q]; omega) (hv_sing.symm.trans hvv)
    have hq_m := passive_next_of_L_eq_u hq0 (hcm.2.2 q) (hq_pass q hpq.symm) hLq_u hx2q_ne
    have hb_mem : b = bitX2 r k q ∨ b = bitX3 r k q ∨ b = bitW r k p := by
      unfold bitV at hcb; unfold bitX2 bitX3 bitW
      by_cases hp : 0 < p.val
      · have hlt : p.val - 1 + 1 < r := by omega
        have hidx : (⟨q.val - 1, by omega⟩ : Fin r) = ⟨p.val - 1 + 1, hlt⟩ := Fin.ext (by dsimp [q]; omega)
        simp only [hp, hq0, dite_true, CoreAdj, coreSpec, hlt, hidx, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hcb ⊢
        exact hcb
      · have h0r : 0 < r := by omega
        have hidx : (⟨q.val - 1, by omega⟩ : Fin r) = ⟨0, h0r⟩ := Fin.ext (by dsimp [q]; omega)
        simp only [hp, hq0, dite_false, dite_true, CoreAdj, coreSpec, h0r, hidx, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hcb ⊢
        exact hcb
    rcases hb_mem with rfl | rfl | rfl
    · exfalso
      have hvp_eq : bitV r k p = prevV r k ⟨q.val - 1, by omega⟩ := by
        rw [prevV_eq_bitV]; exact congrArg (bitV r k) hqp.symm
      rw [hvp_eq] at hle
      have hbq := hcm.2.2 q
      rcases hq_m with hM0 | hM1
      · rw [hM0] at hbq
        have hx2 := hbq.2.2.2.1
        unfold bitX2 at hle; unfold bitX2 bitX3 at hx2; simp only [hq0, dite_true] at hle hx2
        exact no_core_improve hk (2 * k + 1) (2 * k + 2) rfl hx2 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · rw [hM1] at hbq
        have hx2 : μ.val (bitX2 r k q) = bitX1 r k q := by rw [← hbq.2.2.2.1, μ.2]
        unfold bitX2 at hle; unfold bitX2 bitX1 at hx2; simp only [hq0, dite_true] at hle hx2
        exact no_core_improve hk (2 * k + 1) (k + 1) rfl hx2 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · exfalso
      have hvp_eq : bitV r k p = prevV r k ⟨q.val - 1, by omega⟩ := by
        rw [prevV_eq_bitV]; exact congrArg (bitV r k) hqp.symm
      rw [hvp_eq] at hle
      have hbq := hcm.2.2 q
      rcases hq_m with hM0 | hM1
      · rw [hM0] at hbq
        have hx3 : μ.val (bitX3 r k q) = bitX2 r k q := by rw [← hbq.2.2.2.1, μ.2]
        unfold bitX3 at hle; unfold bitX3 bitX2 at hx3; simp only [hq0, dite_true] at hle hx3
        exact no_core_improve hk (2 * k + 1) (k + 1) rfl hx3 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · rw [hM1] at hbq
        have hx3 := hbq.2.2.2.2.1
        unfold bitX3 at hle; unfold bitX3 bitX4 at hx3; simp only [hq0, dite_true] at hle hx3
        exact no_core_improve hk (2 * k + 1) 1 rfl hx3 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · rfl
  · have hpl : p = Fin.last r := Fin.ext (by simp; omega)
    have hnl_Lt : bitNextL r k p = .top .Lt := by rw [hpl, bitNextL_last]
    have hu_eq : bitU r k p = lastU r k := by rw [hpl]; unfold bitU lastU; simp
    have hv_eq : bitV r k p = lastV r k := by rw [hpl]; unfold bitV lastV; simp
    have hLt_u : μ.val (.top .Lt) = lastU r k := by rw [← hu_eq, ← hnl_Lt, ← hu_nL, μ.2]
    have htop_s := passive_top_of_Lt_eq_u hcm.2.1 ht_pass hLt_u
    have hb_mem : b = .top .tb ∨ b = bitW r k p := by
      unfold bitV at hcb; unfold bitW
      by_cases hp : 0 < p.val
      · have hnl : ¬(p.val - 1 + 1 < r) := by omega
        simp only [hp, dite_true, CoreAdj, coreSpec, hnl, dite_false, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hcb ⊢
        exact hcb
      · have hnl : ¬(0 < r) := by omega
        simp only [hp, dite_false, CoreAdj, coreSpec, hnl, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hcb ⊢
        exact hcb
    rcases hb_mem with rfl | rfl
    · exfalso
      rw [hv_eq] at hle
      have htop_at := hcm.2.1
      rcases htop_s with hS0 | hS1
      · rw [hS0] at htop_at
        have htb : μ.val (.top .tb) = .top .ta := by rw [← htop_at.2.1, μ.2]
        exact no_core_improve hk (k + 2) 1 rfl htb (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · rw [hS1] at htop_at
        exact no_core_improve hk (k + 2) 2 rfl htop_at.2.2.1 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · rfl

/-- Raw transition for active bit `p` in `{Act_v_N, Act_v_C, Act_x5_N, Act_x5_C}` (any passive `top`). -/
private theorem step_raw_down_v_x5 {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hstate : bits p = .Act_v_N ∨ bits p = .Act_v_C ∨ bits p = .Act_x5_N ∨ bits p = .Act_x5_C)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    ConfigMatch μ' (Function.update bits p (downNextVX5 (bits p))) top := by
  have hcore := ConfigMatch_core hk hcm
  have hbp := hcm.2.2 p
  have mk_same : ∀ (s' : BitState) (a b c : ExpV r k),
      isPad a = false → isPad b = false → isPad c = false →
      vLevel a = p.val → vLevel b = p.val → vLevel c = p.val →
      (∀ x, x ≠ a → x ≠ b → x ≠ c → μ'.val x = μ.val x) →
      BitAt μ' p s' →
      ConfigMatch μ' (Function.update bits p s') top := fun s' a b c ha hb hc hla hlb hlc ho hp' =>
    ⟨PadFrozen_of_move3 hcm.1 ha hb hc ho,
     TopAt_of_move3 hcm.2.1 (by omega) (by omega) (by omega) ho,
     fun q => by
       by_cases hq : q = p
       · subst hq; simpa using hp'
       · rw [Function.update_of_ne hq]
         exact BitAt_of_move3 (hcm.2.2 q) (by rw [hla]; exact fun h => hq (Fin.ext h.symm))
           (by rw [hlb]; exact fun h => hq (Fin.ext h.symm))
           (by rw [hlc]; exact fun h => hq (Fin.ext h.symm)) ho⟩
  rcases hstate with hs | hs | hs | hs
  · -- Act_v_N -> (v_p, w_p) divorcing x5_p -> Act_x5_N
    rw [hs] at hbp ⊢; dsimp only [downNextVX5]
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitV r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hbw : b = bitW r k p := bitV_single_partner_eq_bitW hk hcm ht_pass hq_pass hbp.2.2.2.2.2.2 hbp.2.2.2.2.2.1 hcb hle
    subst hbw
    have hw : μ.val (bitW r k p) = bitX5 r k p := by rw [← hbp.2.2.2.2.1, μ.2]
    rcases blockingMove_eval_single hμ' hbp.2.2.2.2.2.2 hw (ne_of_bitTag (by simp)) with ⟨h1, _, h3, ho⟩
    refine mk_same .Act_x5_N (bitV r k p) (bitW r k p) (bitX5 r k p)
      (isPad_bitV p) (isPad_bitW p) (isPad_bitX5 p) (vLevel_bitV p) (vLevel_bitW p) (vLevel_bitX5 p) ho
      ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
       by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.1,
       by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
       by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.1,
       h3,
       by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
       h1⟩
  · -- Act_v_C -> (v_p, w_p) divorcing x5_p -> Act_x5_C
    rw [hs] at hbp ⊢; dsimp only [downNextVX5]
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitV r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hbw : b = bitW r k p := bitV_single_partner_eq_bitW hk hcm ht_pass hq_pass hbp.2.2.2.2.2.2.2 hbp.2.2.2.2.2.2.1 hcb hle
    subst hbw
    have hw : μ.val (bitW r k p) = bitX5 r k p := by rw [← hbp.2.2.2.2.2.1, μ.2]
    rcases blockingMove_eval_single hμ' hbp.2.2.2.2.2.2.2 hw (ne_of_bitTag (by simp)) with ⟨h1, _, h3, ho⟩
    refine mk_same .Act_x5_C (bitV r k p) (bitW r k p) (bitX5 r k p)
      (isPad_bitV p) (isPad_bitW p) (isPad_bitX5 p) (vLevel_bitV p) (vLevel_bitW p) (vLevel_bitX5 p) ho
      ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
       by rcases hbp.2.1 with ⟨h, e⟩; exact ⟨h, by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
       by rcases hbp.2.2.1 with ⟨h, e⟩; exact ⟨h, by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
       by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.1,
       by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
       h3,
       by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.1,
       h1⟩
  · -- Act_x5_N -> (x5_p, x4_p) divorcing x3_p -> Act_x3_N
    rw [hs] at hbp ⊢; dsimp only [downNextVX5]
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX5 r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitW r k p ∨ b = bitX0 r k p ∨ b = bitX4 r k p := by
      unfold bitX5 at hcb; unfold bitW bitX0 bitX4; split_ifs at hcb ⊢ <;>
        (simp only [CoreAdj, coreSpec, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb;
         rcases hcb with rfl | rfl | rfl <;> simp)
    rcases hb_mem with rfl | rfl | rfl
    · exfalso
      have hw : μ.val (bitW r k p) = bitV r k p := by rw [← hbp.2.2.2.2.2.2, μ.2]
      unfold bitX5 bitW at hle; unfold bitW bitV at hw; split_ifs at hle hw
      · exact no_core_improve hk (k + 1) 1 rfl hw (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk (k + 1) 1 rfl hw (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · exfalso
      have hx0 := hbp.2.2.1
      unfold bitX5 bitX0 at hle; unfold bitX0 bitX1 at hx0; split_ifs at hle hx0
      · exact no_core_improve hk 2 1 rfl hx0 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk 2 1 rfl hx0 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · have hx4 : μ.val (bitX4 r k p) = bitX3 r k p := by rw [← hbp.2.2.2.1, μ.2]
      rcases blockingMove_eval_single hμ' hbp.2.2.2.2.1 hx4 (ne_of_bitTag (by simp)) with ⟨_, h2, h3, ho⟩
      refine mk_same .Act_x3_N (bitX5 r k p) (bitX4 r k p) (bitX3 r k p)
        (isPad_bitX5 p) (isPad_bitX4 p) (isPad_bitX3 p) (vLevel_bitX5 p) (vLevel_bitX4 p) (vLevel_bitX3 p) ho
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
         h3, h2,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
  · -- Act_x5_C -> (x5_p, x4_p) divorcing x3_p -> Act_x3_C
    rw [hs] at hbp ⊢; dsimp only [downNextVX5]
    have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX5 r k p) (by rw [hs]; rfl) hq_pass
    rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
      ⟨b, hτb, hneq, hcb, hle, hμ'⟩
    have hb_mem : b = bitW r k p ∨ b = bitX0 r k p ∨ b = bitX4 r k p := by
      unfold bitX5 at hcb; unfold bitW bitX0 bitX4; split_ifs at hcb ⊢ <;>
        (simp only [CoreAdj, coreSpec, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb;
         rcases hcb with rfl | rfl | rfl <;> simp)
    rcases hb_mem with rfl | rfl | rfl
    · exfalso
      have hw : μ.val (bitW r k p) = bitV r k p := by rw [← hbp.2.2.2.2.2.2.2, μ.2]
      unfold bitX5 bitW at hle; unfold bitW bitV at hw; split_ifs at hle hw
      · exact no_core_improve hk (k + 1) 1 rfl hw (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk (k + 1) 1 rfl hw (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · exfalso
      have hx0 := hbp.2.2.2.1
      unfold bitX5 bitX0 at hle; unfold bitX0 bitX1 at hx0; split_ifs at hle hx0
      · exact no_core_improve hk 2 1 rfl hx0 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact no_core_improve hk 2 1 rfl hx0 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · have hx4 : μ.val (bitX4 r k p) = bitX3 r k p := by rw [← hbp.2.2.2.2.1, μ.2]
      rcases blockingMove_eval_single hμ' hbp.2.2.2.2.2.1 hx4 (ne_of_bitTag (by simp)) with ⟨_, h2, h3, ho⟩
      refine mk_same .Act_x3_C (bitX5 r k p) (bitX4 r k p) (bitX3 r k p)
        (isPad_bitX5 p) (isPad_bitX4 p) (isPad_bitX3 p) (vLevel_bitX5 p) (vLevel_bitX4 p) (vLevel_bitX3 p) ho
        ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
         by rcases hbp.2.1 with ⟨h, e⟩; exact ⟨h, by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
         by rcases hbp.2.2.1 with ⟨h, e⟩; exact ⟨h, by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.1,
         h3, h2,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.1,
         by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.2⟩

/-- Raw transition for active bit `p` in `Act_x2_Ret3` (any passive `top`). -/
private theorem step_raw_x2_Ret3 {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hs : bits p = .Act_x2_Ret3)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    ∃ (hp : 0 < p.val), let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
      (bits q = .UnwN ∧ ConfigMatch μ' (Function.update (Function.update bits p .M0) q .Act_v_N) top) ∨
      (bits q = .UnwC ∧ ConfigMatch μ' (Function.update (Function.update bits p .M0) q .Act_v_C) top) := by
  have hcore := ConfigMatch_core hk hcm
  have hbp := hcm.2.2 p; rw [hs] at hbp
  rcases hbp.2.1 with ⟨hp, hLp⟩
  rcases hbp.2.2.2.2.1 with ⟨_, hx3p⟩
  have hsing := ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX2 r k p) (by rw [hs]; rfl) hq_pass
  rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
    ⟨b, hτb, hneq, hcb, hle, hμ'⟩
  have hb_mem : b = bitL r k p ∨ b = bitX1 r k p ∨ b = bitV r k ⟨p.val - 1, by omega⟩ ∨ b = bitX3 r k p := by
    unfold bitX2 at hcb; unfold bitL bitX1 bitX3; simp only [hp, dite_true] at hcb ⊢
    simp only [CoreAdj, coreSpec, prevV_eq_bitV, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
    exact hcb
  rcases hb_mem with rfl | rfl | hb_v | rfl
  · exfalso
    have hL' : μ.val (.up ⟨p.val - 1, by omega⟩ .L) = prevU r k ⟨p.val - 1, by omega⟩ := by
      rw [prevU_eq_bitU]; simpa [bitL, hp] using hLp
    unfold bitX2 bitL at hle; simp only [hp, dite_true] at hle
    exact no_core_improve hk (k + 2) 1 rfl hL' (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
  · exfalso
    have hx1 : μ.val (bitX1 r k p) = bitX0 r k p := by rw [← hbp.2.2.1, μ.2]
    unfold bitX2 bitX1 at hle; unfold bitX1 bitX0 at hx1; simp only [hp, dite_true] at hle hx1
    exact no_core_improve hk (k + 2) (k + 1) rfl hx1 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
  · exfalso
    let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
    have hbvq : b = bitV r k q := hb_v
    rw [hbvq] at hle
    have hv_x3 : μ.val (bitV r k q) = bitX3 r k p := by rw [← hx3p, μ.2]
    have hqr : q.val < r := by dsimp [q]; omega
    by_cases hq0 : 0 < q.val
    · have hlt : q.val - 1 + 1 < r := by omega
      have hidx : (⟨p.val - 1, by omega⟩ : Fin r) = ⟨q.val - 1 + 1, hlt⟩ := Fin.ext (by dsimp [q] at hq0 ⊢; omega)
      simp only [bitV, bitX2, bitX3, hq0, hp, dite_true, hidx] at hle hv_x3
      exact no_core_improve hk 1 2 rfl hv_x3 (by simp [coreSpec, hlt]) (by simp [coreSpec, hlt]) (by omega) hle
    · have h0r : 0 < r := by omega
      have hidx : (⟨p.val - 1, by omega⟩ : Fin r) = ⟨0, h0r⟩ := Fin.ext (by dsimp [q] at hq0 ⊢; omega)
      simp only [bitV, bitX2, bitX3, hq0, hp, dite_false, dite_true, hidx] at hle hv_x3
      exact no_core_improve hk 1 2 rfl hv_x3 (by simp [coreSpec, h0r]) (by simp [coreSpec, h0r]) (by omega) hle
  · -- (x2_p, x3_p) divorcing bitV q (q = p - 1)
    refine ⟨hp, ?_⟩
    let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
    have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
    have hvr_q : BitVRet μ q := by
      unfold BitVRet; have hqr : q.val < r := by dsimp [q]; omega
      simp only [hqr, dite_true]; right
      have hqp1 : (⟨q.val + 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by dsimp [q]; omega)
      rw [hqp1, ← hx3p, μ.2]
    have hq_unw := passive_prev_of_vRet (hcm.2.2 q) (hq_pass q hpq.symm) hvr_q
    have hne_x3vq : bitX3 r k p ≠ bitV r k q := ne_of_vLevel (by rw [vLevel_bitX3, vLevel_bitV]; dsimp [q]; omega)
    rcases blockingMove_eval_single hμ' hbp.2.2.2.1 hx3p hne_x3vq with ⟨h1, _, h3, ho⟩
    have hpad' := PadFrozen_of_move3 hcm.1 (isPad_bitX2 p) (isPad_bitX3 p) (isPad_bitV q) ho
    have htop' := TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX2]; omega) (by rw [vLevel_bitX3]; omega)
      (by rw [vLevel_bitV]; dsimp [q]; omega) ho
    have hkeep_p : ∀ v, vLevel v = p.val → v ≠ bitX2 r k p → v ≠ bitX3 r k p → μ'.val v = μ.val v := fun v hv hv2 hv3 =>
      ho v hv2 hv3 (ne_of_vLevel (by rw [hv, vLevel_bitV]; dsimp [q]; omega))
    have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitV r k q → μ'.val v = μ.val v := fun v hv hvv =>
      ho v (ne_of_vLevel (by rw [hv, vLevel_bitX2]; dsimp [q]; omega))
        (ne_of_vLevel (by rw [hv, vLevel_bitX3]; dsimp [q]; omega)) hvv
    have hp' : BitAt μ' p .M0 :=
      ⟨fun hp0 => by dsimp only; rw [hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
          hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.1 hp0,
       ⟨hp, by rw [hkeep_p _ (vLevel_bitL p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hLp⟩,
       by rw [hkeep_p _ (vLevel_bitX0 p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
       h1,
       by rw [hkeep_p _ (vLevel_bitX4 p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
       by rw [hkeep_p _ (vLevel_bitU p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.1,
       by rw [hkeep_p _ (vLevel_bitV p) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2.2⟩
    have hTq' : TrapRest μ' q := fun hq0 => by
      dsimp only; rw [hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)),
        hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp))]; exact (hcm.2.2 q).1 hq0
    rcases hq_unw with hN | hC
    · left; have hbq := hcm.2.2 q; rw [hN] at hbq
      have hq' : BitAt μ' q .Act_v_N :=
        ⟨hTq',
         by rw [hkeep_q _ (vLevel_bitL q) (ne_of_bitTag (by simp))]; exact hbq.2.1,
         by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
         by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitX5 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
         h3⟩
      refine ⟨hN, hpad', htop', fun j => by
        by_cases hjq : j = q
        · subst hjq; simpa [q] using hq'
        · rw [Function.update_of_ne hjq]
          by_cases hjp : j = p
          · subst hjp; simpa using hp'
          · rw [Function.update_of_ne hjp]
            exact BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitX2]; exact fun h => hjp (Fin.ext h.symm))
              (by rw [vLevel_bitX3]; exact fun h => hjp (Fin.ext h.symm))
              (by rw [vLevel_bitV]; exact fun h => hjq (Fin.ext h.symm)) ho⟩
    · right; have hbq := hcm.2.2 q; rw [hC] at hbq
      have hq' : BitAt μ' q .Act_v_C :=
        ⟨hTq',
         by rcases hbq.2.1 with ⟨h, e⟩; exact ⟨h, by rw [hkeep_q _ (vLevel_bitL q) (ne_of_bitTag (by simp))]; exact e⟩,
         by rcases hbq.2.2.1 with ⟨h, e⟩; exact ⟨h, by rw [hkeep_q _ (vLevel_bitX2 q) (ne_of_bitTag (by simp))]; exact e⟩,
         by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitX5 q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
         by rw [hkeep_q _ (vLevel_bitU q) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.2.1,
         h3⟩
      refine ⟨hC, hpad', htop', fun j => by
        by_cases hjq : j = q
        · subst hjq; simpa [q] using hq'
        · rw [Function.update_of_ne hjq]
          by_cases hjp : j = p
          · subst hjp; simpa using hp'
          · rw [Function.update_of_ne hjp]
            exact BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitX2]; exact fun h => hjp (Fin.ext h.symm))
              (by rw [vLevel_bitX3]; exact fun h => hjp (Fin.ext h.symm))
              (by rw [vLevel_bitV]; exact fun h => hjq (Fin.ext h.symm)) ho⟩

/-- Helper: moving `(x3_p, Td_p)` from `TrapRest μ p` with unique single `x3_p` enters `DeadCycle`. -/
private theorem DeadCycle_of_x3_Td {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {p : Fin (r + 1)} {b : ExpV r k} (hp : 0 < p.val) (hpad : PadFrozen μ)
    (hcore : ∀ u : ExpV r k, isPad u = false → μ.val u ≠ u → CoreAdj r k u (μ.val u))
    (hTrap : TrapRest μ p)
    (hsing : ∀ v : ExpV r k, μ.val v = v ↔ v = bitX3 r k p)
    {hτb : bitX3 r k p ≠ b} {hneq : μ.val (bitX3 r k p) ≠ b}
    (hb : b = .up ⟨p.val - 1, by omega⟩ .Td)
    (hcb : CoreAdj r k (bitX3 r k p) b)
    (hμ' : μ' = blockingMove μ hτb hneq) :
    DeadCycle μ' := by
  let i : Fin r := ⟨p.val - 1, by omega⟩
  have hbi : b = .up i .Td := hb
  have hx3_eq : bitX3 r k p = .up i .x3 := by unfold bitX3; simp [hp, i]
  have htr := hTrap hp
  have hTda : μ.val (.up i .Td) = .up i .Ta := htr.1
  have hTbc : μ.val (.up i .Tb) = .up i .Tc := htr.2
  have hTda' : μ.val b = .up i .Ta := by rw [hbi]; exact hTda
  rcases blockingMove_eval_single hμ' ((hsing _).mpr rfl) hTda' (by rw [hbi]; simp) with ⟨h1, h2, h3, ho⟩
  rw [hbi] at h1 h2 ho
  have hpc := blockingMove_preserves_core hk hpad hcore hsing (isPad_bitX3 p) hcb hTda' hμ'
  refine ⟨hpc.1, hpc.2.1, i, by rw [← hx3_eq]; exact h1, Or.inl ⟨h3,
    by rw [ho (.up i .Tb) (by rw [hx3_eq]; simp) (by simp) (by simp)]; exact hTbc, hpc.2.2⟩⟩

/-- Raw transition for active bit `p` in `{Act_x3_N, Act_x3_C}` (any passive `top`). -/
private theorem step_raw_act_x3 {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hstate : bits p = .Act_x3_N ∨ bits p = .Act_x3_C)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    DeadCycle μ' ∨
    (bits p = .Act_x3_N ∧ p.val = 0 ∧ ConfigMatch μ' (Function.update bits p .ActL_M0) top) ∨
    (bits p = .Act_x3_N ∧ ∃ (hp : 0 < p.val), let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
      (bits q = .CallN ∧ ConfigMatch μ' (Function.update (Function.update bits p .Ret3) q .Act_w_N) top) ∨
      (bits q = .CallC ∧ ConfigMatch μ' (Function.update (Function.update bits p .Ret3) q .Act_w_C) top)) := by
  have hcore := ConfigMatch_core hk hcm
  have hbp := hcm.2.2 p
  have hsing : ∀ v : ExpV r k, μ.val v = v ↔ v = bitX3 r k p :=
    ConfigMatch_single_bit hk hcm ht_pass (p := p) (τ := bitX3 r k p)
      (by rcases hstate with h | h <;> simp [h, bitSingle]) hq_pass
  rcases kStep_single_core_spec hk hcm.1 hcore (fun u hu => (hsing u).mp hu) hstep with
    ⟨b, hτb, hneq, hcb, hle, hμ'⟩
  rcases hstate with hs | hs
  · -- Act_x3_N
    rw [hs] at hbp
    by_cases hp : 0 < p.val
    · have hb_mem : b = bitX4 r k p ∨ b = bitX2 r k p ∨ b = .up ⟨p.val - 1, by omega⟩ .Td ∨
          (∃ q : Fin (r + 1), q.val + 1 = p.val ∧ b = bitV r k q) := by
        unfold bitX3 at hcb; unfold bitX4 bitX2; simp only [hp, dite_true] at hcb ⊢
        simp only [CoreAdj, coreSpec, prevV_eq_bitV, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
        rcases hcb with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨⟨p.val - 1, by omega⟩, by simp; omega, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl rfl))
      rcases hb_mem with rfl | rfl | hb_td | ⟨q, hqp, rfl⟩
      · exfalso
        have hx4 := hbp.2.2.2.2.1
        unfold bitX3 bitX4 at hle; unfold bitX4 bitX5 at hx4; simp only [hp, dite_true] at hle hx4
        exact no_core_improve hk (k + 1) 1 rfl hx4 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exfalso
        have hx2 : μ.val (bitX2 r k p) = bitL r k p := by rw [← hbp.2.1, μ.2]
        unfold bitX3 bitX2 at hle; unfold bitX2 bitL at hx2; simp only [hp, dite_true] at hle hx2
        exact no_core_improve hk (2 * k + 2) 1 rfl hx2 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · exact Or.inl (DeadCycle_of_x3_Td hk hp hcm.1 hcore hbp.1 hsing hb_td hcb hμ')
      · -- (x3_p, bitV q) divorcing bitW q -> Ret3 at p, Act_w_{N,C} at q
        right; right; refine ⟨hs, hp, ?_⟩
        have hqp_eq : (⟨p.val - 1, by omega⟩ : Fin (r + 1)) = q := Fin.ext (by simp; omega)
        have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; omega
        have hnlq : bitNextL r k q = bitL r k p := by
          have := bitNextL_eq_bitL (r := r) (k := k) q (by omega)
          exact this.trans (congrArg (bitL r k) (Fin.ext (by simp; omega)))
        have hu_ne : μ.val (bitU r k q) ≠ bitNextL r k q := fun heq => by
          have hLp : μ.val (bitL r k p) = bitU r k ⟨p.val - 1, by omega⟩ := by
            rw [hqp_eq, ← hnlq, ← heq, μ.2]
          exact ne_bitU_prev hp (bitX2 r k p) (vLevel_bitX2 p) (hbp.2.1.symm.trans hLp)
        have hq_call := passive_prev_of_u_ne_nL (hcm.2.2 q) (hq_pass q hpq.symm) hu_ne
        have hvq_w : μ.val (bitV r k q) = bitW r k q := by
          rcases hq_call with hN | hC
          · have hb := hcm.2.2 q; rw [hN] at hb; exact hb.2.2.2.2.2
          · have hb := hcm.2.2 q; rw [hC] at hb; exact hb.2.2.2.2.2.2
        rcases blockingMove_eval_single hμ' hbp.2.2.2.1 hvq_w (ne_of_bitTag (by simp)) with ⟨h1, h2, h3, ho⟩
        have hpad' := PadFrozen_of_move3 hcm.1 (isPad_bitX3 p) (isPad_bitV q) (isPad_bitW q) ho
        have htop' := TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX3]; omega) (by rw [vLevel_bitV]; omega)
          (by rw [vLevel_bitW]; omega) ho
        have hkeep_p : ∀ v, vLevel v = p.val → v ≠ bitX3 r k p → μ'.val v = μ.val v := fun v hv hv3 =>
          ho v hv3 (ne_of_vLevel (by rw [hv, vLevel_bitV]; omega)) (ne_of_vLevel (by rw [hv, vLevel_bitW]; omega))
        have hkeep_q : ∀ v, vLevel v = q.val → v ≠ bitV r k q → v ≠ bitW r k q → μ'.val v = μ.val v := fun v hv hvv hvw =>
          ho v (ne_of_vLevel (by rw [hv, vLevel_bitX3]; omega)) hvv hvw
        have hp' : BitAt μ' p .Ret3 :=
          ⟨fun hp0 => by dsimp only; rw [hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)),
              hkeep_p _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp))]; exact hbp.1 hp0,
           by rw [hkeep_p _ (vLevel_bitL p) (ne_of_bitTag (by simp))]; exact hbp.2.1,
           by rw [hkeep_p _ (vLevel_bitX0 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
           ⟨hp, by rw [hqp_eq]; exact h1⟩,
           by rw [hkeep_p _ (vLevel_bitX4 p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
           by rw [hkeep_p _ (vLevel_bitU p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
           by rw [hkeep_p _ (vLevel_bitV p) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
        have hvr_q : BitVRet μ' q := by
          unfold BitVRet; have hqr : q.val < r := by omega
          simp only [hqr, dite_true]; right
          have hqp1 : (⟨q.val + 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by simp; omega)
          rw [hqp1]; exact h2
        have hTq' : TrapRest μ' q := fun hq0 => by
          dsimp only; rw [hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)),
            hkeep_q _ (by simp [vLevel]; omega) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact (hcm.2.2 q).1 hq0
        rcases hq_call with hN | hC
        · left; have hbq := hcm.2.2 q; rw [hN] at hbq
          have hq' : BitAt μ' q .Act_w_N :=
            ⟨hTq',
             by rw [hkeep_q _ (vLevel_bitL q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.1,
             by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
             by rw [hkeep_q _ (vLevel_bitX1 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
             by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.1,
             hvr_q, h3⟩
          refine ⟨by rw [hqp_eq]; exact hN, hpad', htop', fun j => by
            by_cases hjq : j = q
            · subst hjq; rw [hqp_eq]; simpa using hq'
            · rw [Function.update_of_ne (by rw [hqp_eq]; exact hjq)]
              by_cases hjp : j = p
              · subst hjp; simpa using hp'
              · rw [Function.update_of_ne hjp]
                exact BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitX3]; exact fun h => hjp (Fin.ext h.symm))
                  (by rw [vLevel_bitV]; exact fun h => hjq (Fin.ext h.symm))
                  (by rw [vLevel_bitW]; exact fun h => hjq (Fin.ext h.symm)) ho⟩
        · right; have hbq := hcm.2.2 q; rw [hC] at hbq
          have hq' : BitAt μ' q .Act_w_C :=
            ⟨hTq',
             by rcases hbq.2.1 with ⟨h, e⟩; exact ⟨h, by rw [hkeep_q _ (vLevel_bitL q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
             by rcases hbq.2.2.2.2.1 with ⟨h, e⟩; exact ⟨h, by rw [hkeep_q _ (vLevel_bitX2 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact e⟩,
             by rw [hkeep_q _ (vLevel_bitX0 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.1,
             by rw [hkeep_q _ (vLevel_bitX1 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.1,
             by rw [hkeep_q _ (vLevel_bitX3 q) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbq.2.2.2.2.2.1,
             hvr_q, h3⟩
          refine ⟨by rw [hqp_eq]; exact hC, hpad', htop', fun j => by
            by_cases hjq : j = q
            · subst hjq; rw [hqp_eq]; simpa using hq'
            · rw [Function.update_of_ne (by rw [hqp_eq]; exact hjq)]
              by_cases hjp : j = p
              · subst hjp; simpa using hp'
              · rw [Function.update_of_ne hjp]
                exact BitAt_of_move3 (hcm.2.2 j) (by rw [vLevel_bitX3]; exact fun h => hjp (Fin.ext h.symm))
                  (by rw [vLevel_bitV]; exact fun h => hjq (Fin.ext h.symm))
                  (by rw [vLevel_bitW]; exact fun h => hjq (Fin.ext h.symm)) ho⟩
    · -- p = 0: (x3_0, x2_0) divorcing t0 -> ActL_M0 at p = 0
      have hb_mem : b = bitX4 r k p ∨ b = bitX2 r k p := by
        unfold bitX3 at hcb; unfold bitX4 bitX2; simp only [hp, dite_false] at hcb ⊢
        simpa [CoreAdj, coreSpec] using hcb
      rcases hb_mem with rfl | rfl
      · exfalso
        have hx4 := hbp.2.2.2.2.1
        unfold bitX3 bitX4 at hle; unfold bitX4 bitX5 at hx4; simp only [hp, dite_false] at hle hx4
        exact no_core_improve hk (k + 1) 1 rfl hx4 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
      · have hx2 : μ.val (bitX2 r k p) = bitL r k p := by rw [← hbp.2.1, μ.2]
        rcases blockingMove_eval_single hμ' hbp.2.2.2.1 hx2 (ne_of_bitTag (by simp)) with ⟨_, h2, h3, ho⟩
        have hp' : BitAt μ' p .ActL_M0 :=
          ⟨TrapRest_of_move3_bit hbp.1 (by simp) (by simp) (by simp) ho,
           h3,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.1,
           h2,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.1,
           by rw [ho _ (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp)) (ne_of_bitTag (by simp))]; exact hbp.2.2.2.2.2.2⟩
        exact Or.inr (Or.inl ⟨hs, by omega,
          PadFrozen_of_move3 hcm.1 (isPad_bitX3 p) (isPad_bitX2 p) (isPad_bitL p) ho,
          TopAt_of_move3 hcm.2.1 (by rw [vLevel_bitX3]; omega) (by rw [vLevel_bitX2]; omega) (by rw [vLevel_bitL]; omega) ho,
          fun q => by
            by_cases hq : q = p
            · subst hq; simpa using hp'
            · rw [Function.update_of_ne hq]
              exact BitAt_of_move3 (hcm.2.2 q) (by rw [vLevel_bitX3]; exact fun h => hq (Fin.ext h.symm))
                (by rw [vLevel_bitX2]; exact fun h => hq (Fin.ext h.symm))
                (by rw [vLevel_bitL]; exact fun h => hq (Fin.ext h.symm)) ho⟩)
  · -- Act_x3_C: only (x3_p, Td_p) works -> DeadCycle μ'
    rw [hs] at hbp
    rcases hbp.2.1 with ⟨hp, _⟩
    rcases hbp.2.2.1 with ⟨_, hx2p⟩
    have hb_mem : b = bitX4 r k p ∨ b = bitX2 r k p ∨ b = bitV r k ⟨p.val - 1, by omega⟩ ∨
        b = .up ⟨p.val - 1, by omega⟩ .Td := by
      unfold bitX3 at hcb; unfold bitX4 bitX2; simp only [hp, dite_true] at hcb ⊢
      simp only [CoreAdj, coreSpec, prevV_eq_bitV, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hcb
      exact hcb
    rcases hb_mem with rfl | rfl | hb_v | hb_td
    · exfalso
      have hx4 := hbp.2.2.2.2.2.1
      unfold bitX3 bitX4 at hle; unfold bitX4 bitX5 at hx4; simp only [hp, dite_true] at hle hx4
      exact no_core_improve hk (k + 1) 1 rfl hx4 (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · exfalso
      have hx2' : μ.val (.up ⟨p.val - 1, by omega⟩ .x2) = prevV r k ⟨p.val - 1, by omega⟩ := by
        rw [prevV_eq_bitV]; simpa [bitX2, hp] using hx2p
      unfold bitX3 bitX2 at hle; simp only [hp, dite_true] at hle
      exact no_core_improve hk (2 * k + 2) (2 * k + 1) rfl hx2' (by simp [coreSpec]) (by simp [coreSpec]) (by omega) hle
    · exfalso
      let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
      have hbvq : b = bitV r k q := hb_v
      rw [hbvq] at hle
      have hv_x2 : μ.val (bitV r k q) = bitX2 r k p := by rw [← hx2p, μ.2]
      have hqr : q.val < r := by dsimp [q]; omega
      by_cases hq0 : 0 < q.val
      · have hlt : q.val - 1 + 1 < r := by omega
        have hidx : (⟨p.val - 1, by omega⟩ : Fin r) = ⟨q.val - 1 + 1, hlt⟩ := Fin.ext (by dsimp [q] at hq0 ⊢; omega)
        simp only [bitV, bitX2, bitX3, hq0, hp, dite_true, hidx] at hle hv_x2
        exact no_core_improve hk 2 1 rfl hv_x2 (by simp [coreSpec, hlt]) (by simp [coreSpec, hlt]) (by omega) hle
      · have h0r : 0 < r := by omega
        have hidx : (⟨p.val - 1, by omega⟩ : Fin r) = ⟨0, h0r⟩ := Fin.ext (by dsimp [q] at hq0 ⊢; omega)
        simp only [bitV, bitX2, bitX3, hq0, hp, dite_false, dite_true, hidx] at hle hv_x2
        exact no_core_improve hk 2 1 rfl hv_x2 (by simp [coreSpec, h0r]) (by simp [coreSpec, h0r]) (by omega) hle
    · exact Or.inl (DeadCycle_of_x3_Td hk hp hcm.1 hcore hbp.1 hsing hb_td hcb hμ')

/-- Helper: lift a same-bit raw update under any passive non-`S1` `top` to `StepOutcome`. -/
private theorem mk_outcome_update1 {r k : ℕ} {μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)} {s' : BitState}
    (hcm' : ConfigMatch μ' (Function.update bits p s') top)
    (ht_pass : topSingle r 2 top = none) (ht_ns1 : TopInS1 top = false)
    (hs'_act : bitSingle r 2 p s' ≠ none)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none)
    (hc_eq : isC s' = isC (bits p))
    (hphi_S0 : isC (bits p) = false → bitTerm p s' ≤ bitTerm p (bits p) + 1) :
    StepOutcome μ' bits top := by
  let bits' := Function.update bits p s'
  have huniq' : UniqueSingle bits' top := Or.inr ⟨ht_pass, p, by simpa [bits'] using hs'_act, fun q hq => by
    simp only [bits', Function.update_of_ne hq]; exact hq_pass q hq⟩
  refine Or.inr (Or.inl ⟨bits', top, hcm', huniq', ht_ns1, ?_, ?_⟩)
  · intro hall; left
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = p
      · subst hi; simp [bits', hc_eq, hall i]
      · simp [bits', Function.update_of_ne hi, hall i]
    · cases top <;> simp [topSingle, TopInS1] at ht_pass ht_ns1
      · have h1 := Phi_S0_update bits p s'
        have h2 := hphi_S0 (hall p)
        dsimp only [bits']; omega
      · simp only [Phi]; split_ifs <;> omega
  · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
    by_cases hip : i = p
    · subst hip; simpa [bits', hc_eq] using hi
    · simpa [bits', Function.update_of_ne hip] using hi

/-- Helper: lift a 2-bit raw update under any passive non-`S1` `top` to `StepOutcome`. -/
private theorem mk_outcome_update2 {r k : ℕ} {μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p q : Fin (r + 1)} {sp sq : BitState}
    (hpq : p ≠ q)
    (hcm' : ConfigMatch μ' (Function.update (Function.update bits p sp) q sq) top)
    (ht_pass : topSingle r 2 top = none) (ht_ns1 : TopInS1 top = false)
    (hsp_pass : bitSingle r 2 p sp = none) (hsq_act : bitSingle r 2 q sq ≠ none)
    (hq_pass : ∀ j : Fin (r + 1), j ≠ p → bitSingle r 2 j (bits j) = none)
    (hcp : isC sp = isC (bits p)) (hcq : isC sq = isC (bits q))
    (hphi_S0 : isC (bits p) = false → isC (bits q) = false →
      bitTerm p sp + bitTerm q sq ≤ bitTerm p (bits p) + bitTerm q (bits q) + 1) :
    StepOutcome μ' bits top := by
  let bits' := Function.update (Function.update bits p sp) q sq
  have huniq' : UniqueSingle bits' top := Or.inr ⟨ht_pass, q, by simpa [bits'] using hsq_act, fun j hjq => by
    simp only [bits', Function.update_of_ne hjq]
    by_cases hjp : j = p
    · subst hjp; simpa using hsp_pass
    · simp only [Function.update_of_ne hjp]; exact hq_pass j hjp⟩
  refine Or.inr (Or.inl ⟨bits', top, hcm', huniq', ht_ns1, ?_, ?_⟩)
  · intro hall; left
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hiq : i = q
      · subst hiq; simp [bits', hcq, hall i]
      · simp only [bits', Function.update_of_ne hiq]
        by_cases hip : i = p
        · subst hip; simp [hcp, hall i]
        · simp [Function.update_of_ne hip, hall i]
    · cases top <;> simp [topSingle, TopInS1] at ht_pass ht_ns1
      · have h1 := Phi_S0_update2 bits hpq sp sq
        have h2 := hphi_S0 (hall p) (hall q)
        dsimp only [bits']; omega
      · simp only [Phi]; split_ifs <;> omega
  · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
    by_cases hiq : i = q
    · subst hiq; simpa [bits', hcq] using hi
    · simp only [bits', Function.update_of_ne hiq]
      by_cases hip : i = p
      · subst hip; simpa [hcp] using hi
      · simpa [Function.update_of_ne hip] using hi

/-- Unified step theorem for every non-`S1` configuration `(bits, top)` with `UniqueSingle`. -/
private theorem step_nonS1 {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState}
    (hcm : ConfigMatch μ bits top) (huniq : UniqueSingle bits top) (ht_ns1 : TopInS1 top = false)
    (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    StepOutcome μ' bits top := by
  rcases huniq with ⟨ht_act, hbits_pass⟩ | ⟨ht_pass, p, hp_act, hq_pass⟩
  · exact step_active_top hk hcm ht_act hbits_pass ht_ns1 hstep
  · cases hbp : bits p
    case M0 | M1 | Ret2 | CallN | CallC | UnwN | UnwC | Ret3 =>
      rw [hbp] at hp_act; simp [bitSingle] at hp_act
    case ActL_M0 => exact step_bit_up1 hk hcm ht_pass ht_ns1 hq_pass (Or.inl hbp) hstep
    case ActL_M1 => exact step_bit_up1 hk hcm ht_pass ht_ns1 hq_pass (Or.inr (Or.inl hbp)) hstep
    case Act_x0_Flip => exact step_bit_up1 hk hcm ht_pass ht_ns1 hq_pass (Or.inr (Or.inr (Or.inl hbp))) hstep
    case Act_x4 => exact step_bit_up1 hk hcm ht_pass ht_ns1 hq_pass (Or.inr (Or.inr (Or.inr hbp))) hstep
    case Act_x2_Up => exact step_bit_x2_Up_x1_N hk hcm ht_pass ht_ns1 hq_pass (Or.inl hbp) hstep
    case Act_x1_N => exact step_bit_x2_Up_x1_N hk hcm ht_pass ht_ns1 hq_pass (Or.inr hbp) hstep
    case Act_x1_C => exact step_bit_x1_C hk hcm ht_pass ht_ns1 hq_pass hbp hstep
    case Act_w_N =>
      have h := step_raw_unw12 hk hcm ht_pass hq_pass (Or.inl hbp) hstep
      rw [hbp] at h; dsimp only [unwNext12] at h
      exact mk_outcome_update1 h ht_pass ht_ns1 (by simp [bitSingle]) hq_pass (by simp [hbp, isC])
        (fun _ => by simp [hbp, bitTerm, bitVal, bitUpBonus, bitPhase])
    case Act_w_C =>
      have h := step_raw_unw12 hk hcm ht_pass hq_pass (Or.inr (Or.inl hbp)) hstep
      rw [hbp] at h; dsimp only [unwNext12] at h
      exact mk_outcome_update1 h ht_pass ht_ns1 (by simp [bitSingle]) hq_pass (by simp [hbp, isC]) (by simp [hbp, isC])
    case Act_x0_UnwN =>
      have h := step_raw_unw12 hk hcm ht_pass hq_pass (Or.inr (Or.inr (Or.inl hbp))) hstep
      rw [hbp] at h; dsimp only [unwNext12] at h
      exact mk_outcome_update1 h ht_pass ht_ns1 (by simp [bitSingle]) hq_pass (by simp [hbp, isC])
        (fun _ => by simp [hbp, bitTerm, bitVal, bitUpBonus, bitPhase])
    case Act_x0_UnwC =>
      have h := step_raw_unw12 hk hcm ht_pass hq_pass (Or.inr (Or.inr (Or.inr hbp))) hstep
      rw [hbp] at h; dsimp only [unwNext12] at h
      exact mk_outcome_update1 h ht_pass ht_ns1 (by simp [bitSingle]) hq_pass (by simp [hbp, isC]) (by simp [hbp, isC])
    case Act_u_N =>
      have h := step_raw_act_u hk hcm ht_pass hq_pass (Or.inl hbp) hstep
      simp only [hbp, ite_true] at h
      rcases h with ⟨hpr, ⟨hq_r2, hcm'⟩ | ⟨hq_r3, hcm'⟩⟩ | ⟨hpl, htop_rt, hcm'⟩
      · have hpq : p ≠ ⟨p.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this
        exact mk_outcome_update2 hpq hcm' ht_pass ht_ns1 rfl (by simp [bitSingle]) hq_pass
          (by simp [hbp, isC]) (by simp [hq_r2, isC])
          (fun _ _ => by simp [hbp, hq_r2, bitTerm, bitVal, bitUpBonus, bitPhase])
      · have hpq : p ≠ ⟨p.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this
        exact mk_outcome_update2 hpq hcm' ht_pass ht_ns1 rfl (by simp [bitSingle]) hq_pass
          (by simp [hbp, isC]) (by simp [hq_r3, isC])
          (fun _ _ => by simp [hbp, hq_r3, bitTerm, bitVal, bitUpBonus, bitPhase])
      · let bits' := Function.update bits p .UnwN
        refine Or.inr (Or.inl ⟨bits', .Act_ta, hcm',
          Or.inl ⟨by simp [topSingle], fun q => by
            by_cases hq : q = p
            · subst hq; simp [bits', bitSingle]
            · simp only [bits', Function.update_of_ne hq]; exact hq_pass q hq⟩,
          rfl, ?_, ?_⟩)
        · intro hall; left
          refine ⟨fun i => ?_, ?_⟩
          · by_cases hi : i = p
            · subst hi; simp [bits', isC]
            · simp [bits', Function.update_of_ne hi, hall i]
          · subst htop_rt; simp only [Phi, ← hpl, hbp]; split_ifs <;> omega
        · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
          by_cases hip : i = p
          · subst hip; rw [hbp] at hi; simp [isC] at hi
          · simpa [bits', Function.update_of_ne hip] using hi
    case Act_u_C =>
      have h := step_raw_act_u hk hcm ht_pass hq_pass (Or.inr hbp) hstep
      simp only [hbp, show BitState.Act_u_C ≠ .Act_u_N by decide, ite_false] at h
      rcases h with ⟨hpr, ⟨hq_r2, hcm'⟩ | ⟨hq_r3, hcm'⟩⟩ | ⟨hpl, htop_rt, hcm'⟩
      · have hpq : p ≠ ⟨p.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this
        exact mk_outcome_update2 hpq hcm' ht_pass ht_ns1 rfl (by simp [bitSingle]) hq_pass
          (by simp [hbp, isC]) (by simp [hq_r2, isC]) (by simp [hbp, isC])
      · have hpq : p ≠ ⟨p.val + 1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this
        exact mk_outcome_update2 hpq hcm' ht_pass ht_ns1 rfl (by simp [bitSingle]) hq_pass
          (by simp [hbp, isC]) (by simp [hq_r3, isC]) (by simp [hbp, isC])
      · let bits' := Function.update bits p .UnwC
        refine Or.inr (Or.inl ⟨bits', .Act_ta, hcm',
          Or.inl ⟨by simp [topSingle], fun q => by
            by_cases hq : q = p
            · subst hq; simp [bits', bitSingle]
            · simp only [bits', Function.update_of_ne hq]; exact hq_pass q hq⟩,
          rfl, fun _ => Or.inr ⟨p, by simp [bits', isC]⟩, fun _ => ⟨p, by simp [bits', isC]⟩⟩)
    case Act_v_N =>
      have h := step_raw_down_v_x5 hk hcm ht_pass hq_pass (Or.inl hbp) hstep
      rw [hbp] at h; dsimp only [downNextVX5] at h
      exact mk_outcome_update1 h ht_pass ht_ns1 (by simp [bitSingle]) hq_pass (by simp [hbp, isC])
        (fun _ => by simp [hbp, bitTerm, bitVal, bitUpBonus, bitPhase])
    case Act_v_C =>
      have h := step_raw_down_v_x5 hk hcm ht_pass hq_pass (Or.inr (Or.inl hbp)) hstep
      rw [hbp] at h; dsimp only [downNextVX5] at h
      exact mk_outcome_update1 h ht_pass ht_ns1 (by simp [bitSingle]) hq_pass (by simp [hbp, isC]) (by simp [hbp, isC])
    case Act_x5_N =>
      have h := step_raw_down_v_x5 hk hcm ht_pass hq_pass (Or.inr (Or.inr (Or.inl hbp))) hstep
      rw [hbp] at h; dsimp only [downNextVX5] at h
      exact mk_outcome_update1 h ht_pass ht_ns1 (by simp [bitSingle]) hq_pass (by simp [hbp, isC])
        (fun _ => by simp [hbp, bitTerm, bitVal, bitUpBonus, bitPhase])
    case Act_x5_C =>
      have h := step_raw_down_v_x5 hk hcm ht_pass hq_pass (Or.inr (Or.inr (Or.inr hbp))) hstep
      rw [hbp] at h; dsimp only [downNextVX5] at h
      exact mk_outcome_update1 h ht_pass ht_ns1 (by simp [bitSingle]) hq_pass (by simp [hbp, isC]) (by simp [hbp, isC])
    case Act_x2_Ret3 =>
      rcases step_raw_x2_Ret3 hk hcm ht_pass hq_pass hbp hstep with ⟨hp, ⟨hqN, hcm'⟩ | ⟨hqC, hcm'⟩⟩
      · have hpq : p ≠ ⟨p.val - 1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this; omega
        exact mk_outcome_update2 hpq hcm' ht_pass ht_ns1 rfl (by simp [bitSingle]) hq_pass
          (by simp [hbp, isC]) (by simp [hqN, isC])
          (fun _ _ => by simp [hbp, hqN, bitTerm, bitVal, bitUpBonus, bitPhase])
      · have hpq : p ≠ ⟨p.val - 1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this; omega
        exact mk_outcome_update2 hpq hcm' ht_pass ht_ns1 rfl (by simp [bitSingle]) hq_pass
          (by simp [hbp, isC]) (by simp [hqC, isC]) (by simp [hqC, isC])
    case Act_x3_N =>
      rcases step_raw_act_x3 hk hcm ht_pass hq_pass (Or.inl hbp) hstep with
        hdc | ⟨_, hp0, hcm'⟩ | ⟨_, hp, ⟨hqN, hcm'⟩ | ⟨hqC, hcm'⟩⟩
      · exact Or.inl hdc
      · exact mk_outcome_update1 hcm' ht_pass ht_ns1 (by simp [bitSingle]) hq_pass (by simp [hbp, isC])
          (fun _ => by simp [hbp, bitTerm, bitVal, bitUpBonus, bitPhase, hp0])
      · have hpq : p ≠ ⟨p.val - 1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this; omega
        exact mk_outcome_update2 hpq hcm' ht_pass ht_ns1 rfl (by simp [bitSingle]) hq_pass
          (by simp [hbp, isC]) (by simp [hqN, isC])
          (fun _ _ => by simp [hbp, hqN, bitTerm, bitVal, bitUpBonus, bitPhase])
      · have hpq : p ≠ ⟨p.val - 1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this; omega
        exact mk_outcome_update2 hpq hcm' ht_pass ht_ns1 rfl (by simp [bitSingle]) hq_pass
          (by simp [hbp, isC]) (by simp [hqC, isC]) (by simp [hqC, isC])
    case Act_x3_C =>
      rcases step_raw_act_x3 hk hcm ht_pass hq_pass (Or.inr hbp) hstep with
        hdc | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩
      · exact Or.inl hdc
      · rw [hbp] at hbad; exact absurd hbad (by decide)
      · rw [hbp] at hbad; exact absurd hbad (by decide)

/-- `DeadBypassDown` is closed under `k`-blocking steps (into `DeadCycle ∨ DeadBypassDown`). -/
private theorem DeadBypassDown_step {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    (hd : DeadBypassDown μ) (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    DeadCycle μ' ∨ DeadBypassDown μ' := by
  rcases hd with ⟨bits, p, hcm, _, hq_pass, ⟨i, hip, hiC⟩, hdown⟩
  have ht_pass : topSingle r 2 .S1 = none := rfl
  rcases hdown with hdirect | ⟨hunw, hpr, hret3⟩
  · rcases hdirect with hp_vN | hp_vC | hp_x5N | hp_x5C | hp_x3N | hp_x3C | hp_ret3
    · have hcm' := step_raw_down_v_x5 hk hcm ht_pass hq_pass (Or.inl hp_vN) hstep
      rw [hp_vN] at hcm'; dsimp only [downNextVX5] at hcm'
      have hip_ne : i ≠ p := fun e => by subst e; rw [hp_vN] at hiC; simp [isC] at hiC
      right; refine ⟨_, p, hcm', by simp [bitSingle], fun q hq => by rw [Function.update_of_ne hq]; exact hq_pass q hq,
        ⟨i, hip, by rw [Function.update_of_ne hip_ne]; exact hiC⟩,
        Or.inl (Or.inr (Or.inr (Or.inl (by simp))))⟩
    · have hcm' := step_raw_down_v_x5 hk hcm ht_pass hq_pass (Or.inr (Or.inl hp_vC)) hstep
      rw [hp_vC] at hcm'; dsimp only [downNextVX5] at hcm'
      right; refine ⟨_, p, hcm', by simp [bitSingle], fun q hq => by rw [Function.update_of_ne hq]; exact hq_pass q hq,
        ⟨p, le_rfl, by simp [isC]⟩, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))⟩
    · have hcm' := step_raw_down_v_x5 hk hcm ht_pass hq_pass (Or.inr (Or.inr (Or.inl hp_x5N))) hstep
      rw [hp_x5N] at hcm'; dsimp only [downNextVX5] at hcm'
      have hip_ne : i ≠ p := fun e => by subst e; rw [hp_x5N] at hiC; simp [isC] at hiC
      right; refine ⟨_, p, hcm', by simp [bitSingle], fun q hq => by rw [Function.update_of_ne hq]; exact hq_pass q hq,
        ⟨i, hip, by rw [Function.update_of_ne hip_ne]; exact hiC⟩,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp))))))⟩
    · have hcm' := step_raw_down_v_x5 hk hcm ht_pass hq_pass (Or.inr (Or.inr (Or.inr hp_x5C))) hstep
      rw [hp_x5C] at hcm'; dsimp only [downNextVX5] at hcm'
      right; refine ⟨_, p, hcm', by simp [bitSingle], fun q hq => by rw [Function.update_of_ne hq]; exact hq_pass q hq,
        ⟨p, le_rfl, by simp [isC]⟩, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))))⟩
    · have hip_lt : i.val < p.val := by
        by_contra hge
        have : i = p := Fin.ext (by omega)
        subst this; rw [hp_x3N] at hiC; simp [isC] at hiC
      rcases step_raw_act_x3 hk hcm ht_pass hq_pass (Or.inl hp_x3N) hstep with
        hdc | ⟨_, hp0, _⟩ | ⟨_, hp, ⟨hqN, hcm'⟩ | ⟨hqC, hcm'⟩⟩
      · exact Or.inl hdc
      · omega
      · right
        let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
        have hpq : p ≠ q := fun e => by have := congrArg Fin.val e; dsimp [q] at this; omega
        have hqp1 : (⟨q.val + 1, by dsimp [q]; omega⟩ : Fin (r + 1)) = p := Fin.ext (by dsimp [q]; omega)
        have hiq_ne : i ≠ q := fun e => by rw [e] at hiC; dsimp only [q] at hiC; rw [hqN] at hiC; simp [isC] at hiC
        have hip_ne : i ≠ p := fun e => by subst e; omega
        refine ⟨_, q, hcm', by simp [q, bitSingle], fun j hjq => by
            rw [Function.update_of_ne hjq]
            by_cases hjp : j = p
            · subst hjp; simp [bitSingle]
            · rw [Function.update_of_ne hjp]; exact hq_pass j hjp,
          ⟨i, by dsimp [q]; omega, by rw [Function.update_of_ne hiq_ne, Function.update_of_ne hip_ne]; exact hiC⟩,
          Or.inr ⟨Or.inl (by simp [q]), by dsimp [q]; omega, by rw [hqp1, Function.update_of_ne hpq, Function.update_self]⟩⟩
      · right
        let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
        have hpq : p ≠ q := fun e => by have := congrArg Fin.val e; dsimp [q] at this; omega
        have hqp1 : (⟨q.val + 1, by dsimp [q]; omega⟩ : Fin (r + 1)) = p := Fin.ext (by dsimp [q]; omega)
        refine ⟨_, q, hcm', by simp [q, bitSingle], fun j hjq => by
            rw [Function.update_of_ne hjq]
            by_cases hjp : j = p
            · subst hjp; simp [bitSingle]
            · rw [Function.update_of_ne hjp]; exact hq_pass j hjp,
          ⟨q, le_rfl, by simp [q, isC]⟩,
          Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl (by simp [q])))), by dsimp [q]; omega,
            by rw [hqp1, Function.update_of_ne hpq, Function.update_self]⟩⟩
    · rcases step_raw_act_x3 hk hcm ht_pass hq_pass (Or.inr hp_x3C) hstep with
        hdc | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩
      · exact Or.inl hdc
      · rw [hp_x3C] at hbad; exact absurd hbad (by decide)
      · rw [hp_x3C] at hbad; exact absurd hbad (by decide)
    · have hip_lt : i.val < p.val := by
        by_contra hge
        have : i = p := Fin.ext (by omega)
        subst this; rw [hp_ret3] at hiC; simp [isC] at hiC
      rcases step_raw_x2_Ret3 hk hcm ht_pass hq_pass hp_ret3 hstep with ⟨hp, ⟨hqN, hcm'⟩ | ⟨hqC, hcm'⟩⟩
      · right
        let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
        have hiq_ne : i ≠ q := fun e => by rw [e] at hiC; dsimp only [q] at hiC; rw [hqN] at hiC; simp [isC] at hiC
        have hip_ne : i ≠ p := fun e => by subst e; omega
        refine ⟨_, q, hcm', by simp [q, bitSingle], fun j hjq => by
            rw [Function.update_of_ne hjq]
            by_cases hjp : j = p
            · subst hjp; simp [bitSingle]
            · rw [Function.update_of_ne hjp]; exact hq_pass j hjp,
          ⟨i, by dsimp [q]; omega, by rw [Function.update_of_ne hiq_ne, Function.update_of_ne hip_ne]; exact hiC⟩,
          Or.inl (Or.inl (by simp [q]))⟩
      · right
        let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
        refine ⟨_, q, hcm', by simp [q, bitSingle], fun j hjq => by
            rw [Function.update_of_ne hjq]
            by_cases hjp : j = p
            · subst hjp; simp [bitSingle]
            · rw [Function.update_of_ne hjp]; exact hq_pass j hjp,
          ⟨q, le_rfl, by simp [q, isC]⟩,
          Or.inl (Or.inr (Or.inl (by simp [q])))⟩
  · have hqne : (⟨p.val + 1, by omega⟩ : Fin (r + 1)) ≠ p := fun e => by have := congrArg Fin.val e; simp at this
    rcases hunw with hp_wN | hp_x0N | hp_uN | hp_wC | hp_x0C | hp_uC
    · have hcm' := step_raw_unw12 hk hcm ht_pass hq_pass (Or.inl hp_wN) hstep
      rw [hp_wN] at hcm'; dsimp only [unwNext12] at hcm'
      have hip_ne : i ≠ p := fun e => by subst e; rw [hp_wN] at hiC; simp [isC] at hiC
      right; refine ⟨_, p, hcm', by simp [bitSingle], fun q hq => by rw [Function.update_of_ne hq]; exact hq_pass q hq,
        ⟨i, hip, by rw [Function.update_of_ne hip_ne]; exact hiC⟩,
        Or.inr ⟨Or.inr (Or.inl (by simp)), hpr, by rw [Function.update_of_ne hqne]; exact hret3⟩⟩
    · have hcm' := step_raw_unw12 hk hcm ht_pass hq_pass (Or.inr (Or.inr (Or.inl hp_x0N))) hstep
      rw [hp_x0N] at hcm'; dsimp only [unwNext12] at hcm'
      have hip_ne : i ≠ p := fun e => by subst e; rw [hp_x0N] at hiC; simp [isC] at hiC
      right; refine ⟨_, p, hcm', by simp [bitSingle], fun q hq => by rw [Function.update_of_ne hq]; exact hq_pass q hq,
        ⟨i, hip, by rw [Function.update_of_ne hip_ne]; exact hiC⟩,
        Or.inr ⟨Or.inr (Or.inr (Or.inl (by simp))), hpr, by rw [Function.update_of_ne hqne]; exact hret3⟩⟩
    · have h := step_raw_act_u hk hcm ht_pass hq_pass (Or.inl hp_uN) hstep
      simp only [hp_uN, ite_true] at h
      rcases h with ⟨_, ⟨hbad, _⟩ | ⟨_, hcm'⟩⟩ | ⟨hpl, _, _⟩
      · rw [hret3] at hbad; exact absurd hbad (by decide)
      · right
        let q : Fin (r + 1) := ⟨p.val + 1, by omega⟩
        have hiq_ne : i ≠ q := fun e => by have := congrArg Fin.val e; dsimp [q] at this; omega
        have hip_ne : i ≠ p := fun e => by subst e; rw [hp_uN] at hiC; simp [isC] at hiC
        refine ⟨_, q, hcm', by simp [q, bitSingle], fun j hjq => by
            rw [Function.update_of_ne hjq]
            by_cases hjp : j = p
            · subst hjp; simp [bitSingle]
            · rw [Function.update_of_ne hjp]; exact hq_pass j hjp,
          ⟨i, by dsimp [q]; omega, by rw [Function.update_of_ne hiq_ne, Function.update_of_ne hip_ne]; exact hiC⟩,
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [q])))))))⟩
      · have := congrArg Fin.val hpl; simp at this; omega
    · have hcm' := step_raw_unw12 hk hcm ht_pass hq_pass (Or.inr (Or.inl hp_wC)) hstep
      rw [hp_wC] at hcm'; dsimp only [unwNext12] at hcm'
      right; refine ⟨_, p, hcm', by simp [bitSingle], fun q hq => by rw [Function.update_of_ne hq]; exact hq_pass q hq,
        ⟨p, le_rfl, by simp [isC]⟩,
        Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp))))), hpr, by rw [Function.update_of_ne hqne]; exact hret3⟩⟩
    · have hcm' := step_raw_unw12 hk hcm ht_pass hq_pass (Or.inr (Or.inr (Or.inr hp_x0C))) hstep
      rw [hp_x0C] at hcm'; dsimp only [unwNext12] at hcm'
      right; refine ⟨_, p, hcm', by simp [bitSingle], fun q hq => by rw [Function.update_of_ne hq]; exact hq_pass q hq,
        ⟨p, le_rfl, by simp [isC]⟩,
        Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))), hpr, by rw [Function.update_of_ne hqne]; exact hret3⟩⟩
    · have h := step_raw_act_u hk hcm ht_pass hq_pass (Or.inr hp_uC) hstep
      simp only [hp_uC, show BitState.Act_u_C ≠ .Act_u_N by decide, ite_false] at h
      rcases h with ⟨_, ⟨hbad, _⟩ | ⟨_, hcm'⟩⟩ | ⟨hpl, _, _⟩
      · rw [hret3] at hbad; exact absurd hbad (by decide)
      · right
        let q : Fin (r + 1) := ⟨p.val + 1, by omega⟩
        refine ⟨_, q, hcm', by simp [q, bitSingle], fun j hjq => by
            rw [Function.update_of_ne hjq]
            by_cases hjp : j = p
            · subst hjp; simp [bitSingle]
            · rw [Function.update_of_ne hjp]; exact hq_pass j hjp,
          ⟨p, by dsimp [q]; omega, by rw [Function.update_of_ne hqne.symm, Function.update_self]; rfl⟩,
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [q])))))))⟩
      · have := congrArg Fin.val hpl; simp at this; omega

/-- `Dead` is closed under every `k`-blocking step. -/
private theorem Dead_step {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    (hd : Dead μ) (hstep : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') : Dead μ' := by
  rcases hd with hc | hup | hdn
  · exact Or.inl (DeadCycle_step hk hc hstep)
  · rcases hup with ⟨bits, top, hcm, huniq, ht_ns1, hC⟩
    rcases step_nonS1 hk hcm huniq ht_ns1 hstep with
      hdc | ⟨bits', top', hcm', huniq', ht_ns1', _, hC'⟩ | ⟨_, hdn'⟩
    · exact Or.inl hdc
    · exact Or.inr (Or.inl ⟨bits', top', hcm', huniq', ht_ns1', hC' hC⟩)
    · exact Or.inr (Or.inr (hdn' hC))
  · rcases DeadBypassDown_step hk hdn hstep with hdc | hdn'
    · exact Or.inl hdc
    · exact Or.inr (Or.inr hdn')

/-- Every non-`S1` active-`Top` configuration has a `k`-blocking step and is not `k`-stable. -/
private theorem not_kStable_of_active_top_nonS1 {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState}
    (hcm : ConfigMatch μ bits top) (ht_act : topSingle r 2 top ≠ none)
    (hbits_pass : ∀ p : Fin (r + 1), bitSingle r 2 p (bits p) = none)
    (ht_ns1 : TopInS1 top = false) :
    ¬ IsKStable ⊤ (expProfile r k hk).rank k μ := by
  have htop := hcm.2.1
  cases top <;> simp [topSingle, TopInS1] at ht_act ht_ns1
  · -- ActLt_0: (Lt, ta)
    rcases kStep_of_core_single hk (a := .top .Lt) (b := .top .ta) (ra := k + 1) (rb := 1) (rc := k + 1) rfl rfl htop.1 htop.2.1
      (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with ⟨μ', hs, _⟩
    exact not_kStable_of_step hk hs
  · -- Act_tb: (tb, lastV)
    let p : Fin (r + 1) := Fin.last r
    have hnl_Lt : bitNextL r k p = .top .Lt := bitNextL_last
    have hu_eq : bitU r k p = lastU r k := by unfold bitU lastU; simp [p]
    have hv_eq : bitV r k p = lastV r k := by unfold bitV lastV; simp [p]
    have hu_ne : μ.val (bitU r k p) ≠ bitNextL r k p := fun heq => by
      have hLt : μ.val (.top .Lt) = lastU r k := by rw [← hu_eq, ← hnl_Lt, ← heq, μ.2]
      exact ne_lastU_top r k .ta (hLt.symm.trans htop.1)
    have hv_w : μ.val (bitV r k p) = bitW r k p := by
      rcases passive_prev_of_u_ne_nL (hcm.2.2 p) (hbits_pass p) hu_ne with hN | hC
      · have h := hcm.2.2 p; rw [hN] at h; exact h.2.2.2.2.2
      · have h := hcm.2.2 p; rw [hC] at h; exact h.2.2.2.2.2.2
    have hstep : ∃ μ', KBlockingStep ⊤ (expProfile r k hk).rank k μ μ' := by
      by_cases hr : 0 < r
      · have hnl : ¬(r - 1 + 1 < r) := by omega
        have hv_eq' : lastV r k = .up ⟨r - 1, by omega⟩ .v := by unfold lastV; simp [hr]
        have hw_eq' : bitW r k p = .up ⟨r - 1, by omega⟩ .w := by unfold bitW; simp [p, hr]
        have hv_w' : μ.val (.up ⟨r - 1, by omega⟩ .v) = .up ⟨r - 1, by omega⟩ .w := by
          rw [← hv_eq', ← hv_eq, ← hw_eq']; exact hv_w
        rcases kStep_of_core_single hk (a := .top .tb) (b := .up ⟨r - 1, by omega⟩ .v) (ra := k + 2) (rb := 1) (rc := k + 1) rfl rfl htop.2.1 hv_w'
          (by simp [coreSpec, hv_eq']) (by simp [coreSpec, hnl]) (by simp [coreSpec, hnl]) (by omega) with ⟨μ', hs, _⟩
        exact ⟨μ', hs⟩
      · have hv_eq' : lastV r k = .b0 .v := by unfold lastV; simp [hr]
        have hw_eq' : bitW r k p = .b0 .w := by unfold bitW; simp [p, hr]
        have hv_w' : μ.val (.b0 .v) = .b0 .w := by rw [← hv_eq', ← hv_eq, ← hw_eq']; exact hv_w
        rcases kStep_of_core_single hk (a := .top .tb) (b := .b0 .v) (ra := k + 2) (rb := 1) (rc := k + 1) rfl rfl htop.2.1 hv_w'
          (by simp [coreSpec, hv_eq']) (by simp [coreSpec, hr]) (by simp [coreSpec, hr]) (by omega) with ⟨μ', hs, _⟩
        exact ⟨μ', hs⟩
    rcases hstep with ⟨μ', hs⟩; exact not_kStable_of_step hk hs
  · -- Act_ta: (ta, tc)
    rcases kStep_of_core_single hk (a := .top .ta) (b := .top .tc) (ra := k + 2) (rb := 1) (rc := k + 1) rfl rfl htop.2.1 htop.2.2.2.1
      (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with ⟨μ', hs, _⟩
    exact not_kStable_of_step hk hs
  · -- Act_td: (td, tb)
    rcases kStep_of_core_single hk (a := .top .td) (b := .top .tb) (ra := 2) (rb := 2) (rc := k + 2) rfl rfl htop.2.2.2.1 htop.2.2.1
      (by simp [coreSpec]) (by simp [coreSpec]) (by simp [coreSpec]) (by omega) with ⟨μ', hs, _⟩
    exact not_kStable_of_step hk hs

/-- Every active-bit configuration (under any passive `top`) has a `k`-blocking step and is not `k`-stable. -/
private theorem not_kStable_of_active_bit {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    {bits : Fin (r + 1) → BitState} {top : TopState} {p : Fin (r + 1)}
    (hcm : ConfigMatch μ bits top) (ht_pass : topSingle r 2 top = none)
    (hp_act : bitSingle r 2 p (bits p) ≠ none)
    (hq_pass : ∀ q : Fin (r + 1), q ≠ p → bitSingle r 2 q (bits q) = none) :
    ¬ IsKStable ⊤ (expProfile r k hk).rank k μ := by
  have hbp := hcm.2.2 p
  have run : ∀ (a b c : ExpV r k) (ra rb rc : ℕ), isPad a = false → isPad b = false →
      μ.val a = a → μ.val b = c → (b, ra) ∈ coreSpec r k a → (a, rb) ∈ coreSpec r k b →
      (c, rc) ∈ coreSpec r k b → rb + k ≤ rc → ¬ IsKStable ⊤ (expProfile r k hk).rank k μ :=
    fun a b c ra rb rc ha hb h1 h2 m1 m2 m3 hle =>
      let ⟨_, hs, _⟩ := kStep_of_core_single hk ha hb h1 h2 m1 m2 m3 hle
      not_kStable_of_step hk hs
  cases hst : bits p <;> rw [hst] at hbp hp_act
  case M0 | M1 | Ret2 | CallN | CallC | UnwN | UnwC | Ret3 => simp [bitSingle] at hp_act
  case ActL_M0 => -- (L_p, x1_p)
    have hx1 : μ.val (bitX1 r k p) = bitX0 r k p := by rw [← hbp.2.2.1, μ.2]
    by_cases hp : 0 < p.val
    · exact run (bitL r k p) (bitX1 r k p) (bitX0 r k p) (k + 1) 1 (k + 1) (isPad_bitL p) (isPad_bitX1 p) hbp.2.1 hx1
        (by unfold bitL bitX1; simp [hp, coreSpec]) (by unfold bitX1 bitL; simp [hp, coreSpec])
        (by unfold bitX1 bitX0; simp [hp, coreSpec]) (by omega)
    · exact run (bitL r k p) (bitX1 r k p) (bitX0 r k p) 1 (k + 1) (2 * k + 1) (isPad_bitL p) (isPad_bitX1 p) hbp.2.1 hx1
        (by unfold bitL bitX1; simp [hp, coreSpec]) (by unfold bitX1 bitL; simp [hp, coreSpec])
        (by unfold bitX1 bitX0; simp [hp, coreSpec]) (by omega)
  case ActL_M1 => -- (L_p, x2_p)
    have hx2 : μ.val (bitX2 r k p) = bitX1 r k p := by rw [← hbp.2.2.2.1, μ.2]
    by_cases hp : 0 < p.val
    · exact run (bitL r k p) (bitX2 r k p) (bitX1 r k p) (k + 2) 1 (k + 1) (isPad_bitL p) (isPad_bitX2 p) hbp.2.1 hx2
        (by unfold bitL bitX2; simp [hp, coreSpec]) (by unfold bitX2 bitL; simp [hp, coreSpec])
        (by unfold bitX2 bitX1; simp [hp, coreSpec]) (by omega)
    · exact run (bitL r k p) (bitX2 r k p) (bitX1 r k p) 2 (k + 1) (2 * k + 1) (isPad_bitL p) (isPad_bitX2 p) hbp.2.1 hx2
        (by unfold bitL bitX2; simp [hp, coreSpec]) (by unfold bitX2 bitL; simp [hp, coreSpec])
        (by unfold bitX2 bitX1; simp [hp, coreSpec]) (by omega)
  case Act_x0_Flip => -- (x0_p, x5_p)
    have hx5 : μ.val (bitX5 r k p) = bitX4 r k p := by rw [← hbp.2.2.2.2.1, μ.2]
    exact run (bitX0 r k p) (bitX5 r k p) (bitX4 r k p) 2 (k + 1) (2 * k + 1) (isPad_bitX0 p) (isPad_bitX5 p) hbp.2.2.1 hx5
      (by unfold bitX0 bitX5; split_ifs <;> simp [coreSpec]) (by unfold bitX5 bitX0; split_ifs <;> simp [coreSpec])
      (by unfold bitX5 bitX4; split_ifs <;> simp [coreSpec]) (by omega)
  case Act_x4 => -- (x4_p, x3_p)
    have hx3 : μ.val (bitX3 r k p) = bitX2 r k p := by rw [← hbp.2.2.2.1, μ.2]
    exact run (bitX4 r k p) (bitX3 r k p) (bitX2 r k p) (k + 1) 1 (k + 1) (isPad_bitX4 p) (isPad_bitX3 p) hbp.2.2.2.2.1 hx3
      (by unfold bitX4 bitX3; split_ifs <;> simp [coreSpec]) (by unfold bitX3 bitX4; split_ifs <;> simp [coreSpec])
      (by unfold bitX3 bitX2; split_ifs <;> simp [coreSpec]) (by omega)
  case Act_x2_Up =>
    by_cases hp : 0 < p.val
    · let q : Fin (r + 1) := ⟨p.val - 1, by omega⟩
      have hpq : p ≠ q := fun e => by have := congrArg Fin.val e; dsimp [q] at this; omega
      have hnlq : bitNextL r k q = bitL r k p := by
        have := bitNextL_eq_bitL (r := r) (k := k) q (by dsimp [q]; omega)
        exact this.trans (congrArg (bitL r k) (Fin.ext (by dsimp [q]; omega)))
      have hu_ne : μ.val (bitU r k q) ≠ bitNextL r k q := fun heq => by
        have hLp : μ.val (bitL r k p) = bitU r k q := by rw [← hnlq, ← heq, μ.2]
        exact ne_bitU_prev hp (bitX1 r k p) (vLevel_bitX1 p) (hbp.2.1.symm.trans hLp)
      have hvq : μ.val (bitV r k q) = bitW r k q := by
        rcases passive_prev_of_u_ne_nL (hcm.2.2 q) (hq_pass q hpq.symm) hu_ne with hN | hC
        · have h := hcm.2.2 q; rw [hN] at h; exact h.2.2.2.2.2
        · have h := hcm.2.2 q; rw [hC] at h; exact h.2.2.2.2.2.2
      have hqr : q.val < r := by dsimp [q]; omega
      have hm1 : (bitV r k q, 2 * k + 1) ∈ coreSpec r k (bitX2 r k p) := by
        unfold bitX2; simp only [hp, dite_true, coreSpec, prevV_eq_bitV, List.mem_cons]
        right; right; left; rfl
      by_cases hq0 : 0 < q.val
      · have hlt : q.val - 1 + 1 < r := by omega
        have hidx : (⟨p.val - 1, by omega⟩ : Fin r) = ⟨q.val - 1 + 1, hlt⟩ := Fin.ext (by dsimp [q] at hq0 ⊢; omega)
        exact run (bitX2 r k p) (bitV r k q) (bitW r k q) (2 * k + 1) 1 (k + 2) (isPad_bitX2 p) (isPad_bitV q) hbp.2.2.2.1 hvq
          hm1 (by unfold bitV bitX2; simp [hq0, hp, coreSpec, hlt, hidx])
          (by unfold bitV bitW; simp [hq0, coreSpec, hlt]) (by omega)
      · have h0r : 0 < r := by omega
        have hidx : (⟨p.val - 1, by omega⟩ : Fin r) = ⟨0, h0r⟩ := Fin.ext (by dsimp [q] at hq0 ⊢; omega)
        exact run (bitX2 r k p) (bitV r k q) (bitW r k q) (2 * k + 1) 1 (k + 2) (isPad_bitX2 p) (isPad_bitV q) hbp.2.2.2.1 hvq
          hm1 (by unfold bitV bitX2; simp [hq0, hp, coreSpec, h0r, hidx])
          (by unfold bitV bitW; simp [hq0, coreSpec, h0r]) (by omega)
    · have hx1 : μ.val (bitX1 r k p) = bitL r k p := by rw [← hbp.2.1, μ.2]
      exact run (bitX2 r k p) (bitX1 r k p) (bitL r k p) (2 * k + 1) 1 (k + 1) (isPad_bitX2 p) (isPad_bitX1 p) hbp.2.2.2.1 hx1
        (by unfold bitX2 bitX1; simp [hp, coreSpec]) (by unfold bitX1 bitX2; simp [hp, coreSpec])
        (by unfold bitX1 bitL; simp [hp, coreSpec]) (by omega)
  case Act_x1_N => -- (x1_p, u_p)
    by_cases hp : 0 < p.val
    · have hu_eq : nextL r k (p.val - 1 + 1) = bitNextL r k p := by unfold bitNextL; congr 1; omega
      exact run (bitX1 r k p) (bitU r k p) (bitNextL r k p) (2 * k + 1) 1 (k + 1) (isPad_bitX1 p) (isPad_bitU p)
        hbp.2.2.2.1 hbp.2.2.2.2.2.1
        (by unfold bitX1 bitU; simp [hp, coreSpec]) (by unfold bitU bitX1; simp [hp, coreSpec])
        (by unfold bitU; simp [hp, coreSpec, hu_eq]) (by omega)
    · have hp0 : p.val = 0 := by omega
      exact run (bitX1 r k p) (bitU r k p) (bitNextL r k p) (3 * k + 1) 1 (k + 1) (isPad_bitX1 p) (isPad_bitU p)
        hbp.2.2.2.1 hbp.2.2.2.2.2.1
        (by unfold bitX1 bitU; simp [hp, coreSpec]) (by unfold bitU bitX1; simp [hp, coreSpec])
        (by unfold bitU bitNextL; simp [hp0, coreSpec]) (by omega)
  case Act_x1_C => -- (x1_p, u_p)
    rcases hbp.2.1 with ⟨hp, _⟩
    have hu_eq : nextL r k (p.val - 1 + 1) = bitNextL r k p := by unfold bitNextL; congr 1; omega
    exact run (bitX1 r k p) (bitU r k p) (bitNextL r k p) (2 * k + 1) 1 (k + 1) (isPad_bitX1 p) (isPad_bitU p)
      hbp.2.2.2.1 hbp.2.2.2.2.2.2.1
      (by unfold bitX1 bitU; simp [hp, coreSpec]) (by unfold bitU bitX1; simp [hp, coreSpec])
      (by unfold bitU; simp [hp, coreSpec, hu_eq]) (by omega)
  case Act_w_N => -- (w_p, x5_p)
    have hx5 : μ.val (bitX5 r k p) = bitX0 r k p := by rw [← hbp.2.2.1, μ.2]
    exact run (bitW r k p) (bitX5 r k p) (bitX0 r k p) (k + 1) 1 (k + 1) (isPad_bitW p) (isPad_bitX5 p) hbp.2.2.2.2.2.2 hx5
      (by unfold bitW bitX5; split_ifs <;> simp [coreSpec]) (by unfold bitX5 bitW; split_ifs <;> simp [coreSpec])
      (by unfold bitX5 bitX0; split_ifs <;> simp [coreSpec]) (by omega)
  case Act_w_C => -- (w_p, x5_p)
    have hx5 : μ.val (bitX5 r k p) = bitX0 r k p := by rw [← hbp.2.2.2.1, μ.2]
    exact run (bitW r k p) (bitX5 r k p) (bitX0 r k p) (k + 1) 1 (k + 1) (isPad_bitW p) (isPad_bitX5 p) hbp.2.2.2.2.2.2.2 hx5
      (by unfold bitW bitX5; split_ifs <;> simp [coreSpec]) (by unfold bitX5 bitW; split_ifs <;> simp [coreSpec])
      (by unfold bitX5 bitX0; split_ifs <;> simp [coreSpec]) (by omega)
  case Act_x0_UnwN => -- (x0_p, x1_p)
    by_cases hp : 0 < p.val
    · exact run (bitX0 r k p) (bitX1 r k p) (bitU r k p) 1 (k + 1) (2 * k + 1) (isPad_bitX0 p) (isPad_bitX1 p) hbp.2.2.1 hbp.2.2.2.1
        (by unfold bitX0 bitX1; simp [hp, coreSpec]) (by unfold bitX1 bitX0; simp [hp, coreSpec])
        (by unfold bitX1 bitU; simp [hp, coreSpec]) (by omega)
    · exact run (bitX0 r k p) (bitX1 r k p) (bitU r k p) 1 (2 * k + 1) (3 * k + 1) (isPad_bitX0 p) (isPad_bitX1 p) hbp.2.2.1 hbp.2.2.2.1
        (by unfold bitX0 bitX1; simp [hp, coreSpec]) (by unfold bitX1 bitX0; simp [hp, coreSpec])
        (by unfold bitX1 bitU; simp [hp, coreSpec]) (by omega)
  case Act_x0_UnwC => -- (x0_p, x1_p)
    rcases hbp.2.1 with ⟨hp, _⟩
    exact run (bitX0 r k p) (bitX1 r k p) (bitU r k p) 1 (k + 1) (2 * k + 1) (isPad_bitX0 p) (isPad_bitX1 p) hbp.2.2.2.1 hbp.2.2.2.2.1
      (by unfold bitX0 bitX1; simp [hp, coreSpec]) (by unfold bitX1 bitX0; simp [hp, coreSpec])
      (by unfold bitX1 bitU; simp [hp, coreSpec]) (by omega)
  case Act_u_N | Act_u_C => -- (u_p, bitNextL r k p)
    have hu_sing : μ.val (bitU r k p) = bitU r k p := by first | exact hbp.2.2.2.2.2.1 | exact hbp.2.2.2.2.2.2.1
    have hvr_p : BitVRet μ p := by first | exact hbp.2.2.2.2.2.2 | exact hbp.2.2.2.2.2.2.2
    have hm_u : (bitNextL r k p, k + 1) ∈ coreSpec r k (bitU r k p) := by
      unfold bitU bitNextL; split_ifs with hp
      · have : p.val - 1 + 1 = p.val := by omega
        simp [coreSpec, this]
      · have : p.val = 0 := by omega
        simp [coreSpec, this]
    by_cases hpr : p.val < r
    · let q : Fin (r + 1) := ⟨p.val + 1, by omega⟩
      have hpq : p ≠ q := fun e => by have := congrArg Fin.val e; dsimp [q] at this; omega
      have hqp : (⟨q.val - 1, by omega⟩ : Fin (r + 1)) = p := Fin.ext (by simp [q])
      have hq0 : 0 < q.val := by dsimp [q]; omega
      have hnl_eq : bitNextL r k p = bitL r k q := bitNextL_eq_bitL p hpr
      have hmu_L : (bitU r k p, 1) ∈ coreSpec r k (bitNextL r k p) := by
        rw [hnl_eq]; unfold bitL; simp only [hq0, dite_true, coreSpec, prevU_eq_bitU, List.mem_cons]
        left; exact congrArg (fun x => (bitU r k x, 1)) hqp.symm
      unfold BitVRet at hvr_p; simp only [hpr, dite_true] at hvr_p
      rcases hvr_p with hv2 | hv3
      · have hx2q : μ.val (bitX2 r k q) = bitV r k ⟨q.val - 1, by omega⟩ := by rw [hqp, ← hv2, μ.2]
        have hLq_ne : μ.val (bitL r k q) ≠ bitU r k ⟨q.val - 1, by omega⟩ := fun heq => by
          rw [hqp] at heq; have huL : μ.val (bitU r k p) = bitL r k q := by rw [← heq, μ.2]
          exact ne_of_vLevel (by rw [vLevel_bitU, vLevel_bitL]; dsimp [q]; omega) (hu_sing.symm.trans huL)
        have hqr2 := passive_next_of_x2_eq_v hq0 (hcm.2.2 q) (hq_pass q hpq.symm) hLq_ne hx2q
        have hbq := hcm.2.2 q; rw [hqr2] at hbq
        exact run (bitU r k p) (bitNextL r k p) (bitX1 r k q) (k + 1) 1 (k + 1) (isPad_bitU p) (isPad_bitNextL p)
          hu_sing (by rw [hnl_eq]; exact hbq.2.1) hm_u hmu_L
          (by rw [hnl_eq]; unfold bitL bitX1; simp [hq0, coreSpec]) (by omega)
      · have hx3q : μ.val (bitX3 r k q) = bitV r k ⟨q.val - 1, by omega⟩ := by rw [hqp, ← hv3, μ.2]
        have hqr3 := passive_next_of_x3_eq_v hq0 (hcm.2.2 q) (hq_pass q hpq.symm) hx3q
        have hbq := hcm.2.2 q; rw [hqr3] at hbq
        exact run (bitU r k p) (bitNextL r k p) (bitX2 r k q) (k + 1) 1 (k + 2) (isPad_bitU p) (isPad_bitNextL p)
          hu_sing (by rw [hnl_eq]; exact hbq.2.1) hm_u hmu_L
          (by rw [hnl_eq]; unfold bitL bitX2; simp [hq0, coreSpec]) (by omega)
    · have hpl : p = Fin.last r := Fin.ext (by simp; omega)
      have hnl_Lt : bitNextL r k p = .top .Lt := by rw [hpl, bitNextL_last]
      have hu_eq : bitU r k p = lastU r k := by rw [hpl]; unfold bitU lastU; simp
      have hv_eq : bitV r k p = lastV r k := by rw [hpl]; unfold bitV lastV; simp
      have hvr_tb : μ.val (bitV r k p) = .top .tb := by unfold BitVRet at hvr_p; simpa [hpr] using hvr_p
      have htb_v : μ.val (.top .tb) = lastV r k := by rw [← hv_eq, ← hvr_tb, μ.2]
      have htop_rt := passive_top_of_tb_eq_v hcm.2.1 ht_pass htb_v
      have htop_at := hcm.2.1; rw [htop_rt] at htop_at
      exact run (bitU r k p) (.top .Lt) (.top .ta) (k + 1) 1 (k + 1) (isPad_bitU p) rfl
        hu_sing htop_at.1 (by rw [← hnl_Lt]; exact hm_u)
        (by simp [coreSpec, hu_eq]) (by simp [coreSpec]) (by omega)
  case Act_v_N | Act_v_C => -- (v_p, w_p)
    have hv_sing : μ.val (bitV r k p) = bitV r k p := by first | exact hbp.2.2.2.2.2.2 | exact hbp.2.2.2.2.2.2.2
    have hw : μ.val (bitW r k p) = bitX5 r k p := by
      first | (rw [← hbp.2.2.2.2.1, μ.2]) | (rw [← hbp.2.2.2.2.2.1, μ.2])
    have hmw : (bitW r k p, if p.val < r then k + 2 else k + 1) ∈ coreSpec r k (bitV r k p) := by
      unfold bitV bitW; by_cases hp : 0 < p.val
      · simp only [hp, dite_true, coreSpec]
        by_cases hpr : p.val < r
        · have h1 : p.val - 1 + 1 < r := by omega
          simp [hpr, h1]
        · have h1 : ¬(p.val - 1 + 1 < r) := by omega
          simp [hpr, h1]
      · simp only [hp, dite_false, coreSpec]
        by_cases hpr : p.val < r
        · have h1 : 0 < r := by omega
          simp [hpr, h1]
        · have h1 : ¬(0 < r) := by omega
          simp [hpr, h1]
    exact run (bitV r k p) (bitW r k p) (bitX5 r k p) _ 1 (k + 1) (isPad_bitV p) (isPad_bitW p) hv_sing hw
      hmw (by unfold bitW bitV; split_ifs <;> simp [coreSpec]) (by unfold bitW bitX5; split_ifs <;> simp [coreSpec]) (by omega)
  case Act_x5_N => -- (x5_p, x4_p)
    have hx4 : μ.val (bitX4 r k p) = bitX3 r k p := by rw [← hbp.2.2.2.1, μ.2]
    exact run (bitX5 r k p) (bitX4 r k p) (bitX3 r k p) (2 * k + 1) 1 (k + 1) (isPad_bitX5 p) (isPad_bitX4 p) hbp.2.2.2.2.1 hx4
      (by unfold bitX5 bitX4; split_ifs <;> simp [coreSpec]) (by unfold bitX4 bitX5; split_ifs <;> simp [coreSpec])
      (by unfold bitX4 bitX3; split_ifs <;> simp [coreSpec]) (by omega)
  case Act_x5_C => -- (x5_p, x4_p)
    have hx4 : μ.val (bitX4 r k p) = bitX3 r k p := by rw [← hbp.2.2.2.2.1, μ.2]
    exact run (bitX5 r k p) (bitX4 r k p) (bitX3 r k p) (2 * k + 1) 1 (k + 1) (isPad_bitX5 p) (isPad_bitX4 p) hbp.2.2.2.2.2.1 hx4
      (by unfold bitX5 bitX4; split_ifs <;> simp [coreSpec]) (by unfold bitX4 bitX5; split_ifs <;> simp [coreSpec])
      (by unfold bitX4 bitX3; split_ifs <;> simp [coreSpec]) (by omega)
  case Act_x3_N =>
    by_cases hp : 0 < p.val
    · let i : Fin r := ⟨p.val - 1, by omega⟩
      exact run (bitX3 r k p) (.up i .Td) (.up i .Ta) (2 * k + 2) 1 (k + 1) (isPad_bitX3 p) rfl
        hbp.2.2.2.1 (hbp.1 hp).1 (by unfold bitX3; simp [hp, i, coreSpec])
        (by unfold bitX3; simp [hp, i, coreSpec]) (by simp [coreSpec]) (by omega)
    · have hx2 : μ.val (bitX2 r k p) = bitL r k p := by rw [← hbp.2.1, μ.2]
      exact run (bitX3 r k p) (bitX2 r k p) (bitL r k p) (k + 1) 1 (k + 1) (isPad_bitX3 p) (isPad_bitX2 p) hbp.2.2.2.1 hx2
        (by unfold bitX3 bitX2; simp [hp, coreSpec]) (by unfold bitX2 bitX3; simp [hp, coreSpec])
        (by unfold bitX2 bitL; simp [hp, coreSpec]) (by omega)
  case Act_x3_C =>
    rcases hbp.2.1 with ⟨hp, _⟩
    let i : Fin r := ⟨p.val - 1, by omega⟩
    exact run (bitX3 r k p) (.up i .Td) (.up i .Ta) (2 * k + 2) 1 (k + 1) (isPad_bitX3 p) rfl
      hbp.2.2.2.2.1 (hbp.1 hp).1 (by unfold bitX3; simp [hp, i, coreSpec])
      (by unfold bitX3; simp [hp, i, coreSpec]) (by simp [coreSpec]) (by omega)
  case Act_x2_Ret3 =>
    rcases hbp.2.1 with ⟨hp, _⟩
    rcases hbp.2.2.2.2.1 with ⟨_, hx3p⟩
    exact run (bitX2 r k p) (bitX3 r k p) (bitV r k ⟨p.val - 1, by omega⟩) (2 * k + 2) (k + 1) (2 * k + 1)
      (isPad_bitX2 p) (isPad_bitX3 p) hbp.2.2.2.1 hx3p
      (by unfold bitX2 bitX3; simp [hp, coreSpec]) (by unfold bitX3 bitX2; simp [hp, coreSpec])
      (by unfold bitX3; simp [hp, coreSpec, prevV_eq_bitV]) (by omega)

/-- No matching in `Dead` is `k`-stable. -/
private theorem Dead_not_kStable {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hd : Dead μ) : ¬ IsKStable ⊤ (expProfile r k hk).rank k μ := by
  rcases hd with hc | hup | hdn
  · exact DeadCycle_not_kStable hk hc
  · rcases hup with ⟨bits, top, hcm, huniq, ht_ns1, _⟩
    rcases huniq with ⟨ht_act, hbits_pass⟩ | ⟨ht_pass, p, hp_act, hq_pass⟩
    · exact not_kStable_of_active_top_nonS1 hk hcm ht_act hbits_pass ht_ns1
    · exact not_kStable_of_active_bit hk hcm ht_pass hp_act hq_pass
  · rcases hdn with ⟨bits, p, hcm, hp_act, hq_pass, _, _⟩
    exact not_kStable_of_active_bit hk hcm rfl hp_act hq_pass

/-- No `k`-dynamics starting in `Dead` can end in a `k`-stable matching. -/
private theorem Dead_not_reach_kStable {r k : ℕ} (hk : 2 ≤ k) :
    ∀ {h : ℕ} (σ : Fin (h + 1) → Matching (ExpV r k)),
      IsKDynamics ⊤ (expProfile r k hk).rank k σ → Dead (σ 0) →
      ¬ IsKStable ⊤ (expProfile r k hk).rank k (σ (Fin.last h))
  | 0, σ, _, hd => Dead_not_kStable hk hd
  | h + 1, σ, hdyn, hd => by
      have hstep : KBlockingStep ⊤ (expProfile r k hk).rank k (σ 0) (σ ⟨1, by omega⟩) :=
        hdyn.2 ⟨0, by omega⟩
      have hd1 : Dead (σ ⟨1, by omega⟩) := Dead_step hk hd hstep
      let σ' : Fin (h + 1) → Matching (ExpV r k) := fun t => σ t.succ
      have hdyn' : IsKDynamics ⊤ (expProfile r k hk).rank k σ' :=
        ⟨hstep.isAcceptable_right, fun t => hdyn.2 t.succ⟩
      have hlast : σ' (Fin.last h) = σ (Fin.last (h + 1)) := rfl
      rw [← hlast]
      exact Dead_not_reach_kStable hk σ' hdyn' hd1

/-- Potential lower bound on any `k`-dynamics from a non-`S1`, `C`-free configuration to a `k`-stable matching. -/
private theorem Good0_le_length {r k : ℕ} (hk : 2 ≤ k) :
    ∀ {h : ℕ} (σ : Fin (h + 1) → Matching (ExpV r k))
      {bits : Fin (r + 1) → BitState} {top : TopState},
      ConfigMatch (σ 0) bits top → UniqueSingle bits top → TopInS1 top = false →
      (∀ i : Fin (r + 1), isC (bits i) = false) →
      IsKDynamics ⊤ (expProfile r k hk).rank k σ →
      IsKStable ⊤ (expProfile r k hk).rank k (σ (Fin.last h)) →
      4 * 2 ^ (r + 1) ≤ Phi bits top + h
  | 0, σ, bits, top, hcm, huniq, ht_ns1, _, _, hstab => by
      exfalso
      rcases huniq with ⟨ht_act, hbits_pass⟩ | ⟨ht_pass, p, hp_act, hq_pass⟩
      · exact not_kStable_of_active_top_nonS1 hk hcm ht_act hbits_pass ht_ns1 hstab
      · exact not_kStable_of_active_bit hk hcm ht_pass hp_act hq_pass hstab
  | h + 1, σ, bits, top, hcm, huniq, ht_ns1, hall, hdyn, hstab => by
      have hstep : KBlockingStep ⊤ (expProfile r k hk).rank k (σ 0) (σ ⟨1, by omega⟩) :=
        hdyn.2 ⟨0, by omega⟩
      let σ' : Fin (h + 1) → Matching (ExpV r k) := fun t => σ t.succ
      have hdyn' : IsKDynamics ⊤ (expProfile r k hk).rank k σ' :=
        ⟨hstep.isAcceptable_right, fun t => hdyn.2 t.succ⟩
      have hstab' : IsKStable ⊤ (expProfile r k hk).rank k (σ' (Fin.last h)) := hstab
      have h0' : σ' 0 = σ ⟨1, by omega⟩ := rfl
      rcases step_nonS1 hk hcm huniq ht_ns1 hstep with
        hdc | ⟨bits1, top1, hcm1, huniq1, ht_ns11, hgood1, _⟩ | ⟨htop_td, _⟩
      · exact absurd hstab' (Dead_not_reach_kStable hk σ' hdyn' (Or.inl (by rw [h0']; exact hdc)))
      · rcases hgood1 hall with ⟨hall1, hphi1⟩ | hC1
        · have ih := Good0_le_length hk σ' (by rw [h0']; exact hcm1) huniq1 ht_ns11 hall1 hdyn' hstab'
          omega
        · exact absurd hstab' (Dead_not_reach_kStable hk σ' hdyn'
            (Or.inr (Or.inl ⟨bits1, top1, by rw [h0']; exact hcm1, huniq1, ht_ns11, hC1⟩)))
      · subst htop_td
        simp only [Phi]; omega

/-- Every `k`-dynamics from `expStart` to a `k`-stable matching has length at least `4 * 2 ^ (r + 1)`. -/
theorem exp_le_length_of_dynamics_to_kStable_succ (r k : ℕ) (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (ExpV r k)) :
    IsKDynamics ⊤ (expProfile r k hk).rank k σ → σ 0 = expStart r k →
      IsKStable ⊤ (expProfile r k hk).rank k (σ (Fin.last h)) → 4 * 2 ^ (r + 1) ≤ h := by
  intro hdyn h0 hstab
  let bits0 : Fin (r + 1) → BitState := fun j => if j = 0 then .ActL_M0 else .M0
  have hstart : ∀ x : ExpV r k, (expStart r k).val x = expStartFun r k x := fun _ => rfl
  have hcm0 : ConfigMatch (expStart r k) bits0 .S0 := by
    refine ⟨fun j c => rfl, ⟨rfl, rfl, rfl, rfl⟩, fun j => ?_⟩
    by_cases hj : j = 0
    · subst hj
      simp only [bits0, ite_true]
      refine ⟨fun hpos => by simp at hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hstart, bitL, expStartFun]
      · simp [hstart, bitX0, bitX1, expStartFun]
      · simp [hstart, bitX2, bitX3, expStartFun]
      · simp [hstart, bitX4, bitX5, expStartFun]
      · simp [hstart, bitU, bitNextL, expStartFun]
      · simp [hstart, bitV, bitW, expStartFun]
    · simp only [bits0, hj, ite_false]
      have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))
      refine ⟨fun _ => ⟨rfl, rfl⟩, ⟨hpos, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hstart, bitL, hpos, dite_true, expStartFun, prevU_eq_bitU]
      · simp [hstart, bitX0, bitX1, hpos, expStartFun]
      · simp [hstart, bitX2, bitX3, hpos, expStartFun]
      · simp [hstart, bitX4, bitX5, hpos, expStartFun]
      · simp only [hstart, bitU, bitNextL, hpos, dite_true, expStartFun]
        congr 1; omega
      · simp [hstart, bitV, bitW, hpos, expStartFun]
  have huniq0 : UniqueSingle bits0 .S0 :=
    Or.inr ⟨rfl, 0, by simp [bits0, bitSingle], fun q hq => by simp [bits0, hq, bitSingle]⟩
  have hall0 : ∀ i : Fin (r + 1), isC (bits0 i) = false := fun i => by
    by_cases hi : i = 0 <;> simp [bits0, hi, isC]
  have hphi0 : Phi bits0 .S0 = 0 := by
    have hz : ∀ j : Fin (r + 1), bitTerm j (bits0 j) = 0 := fun j => by
      by_cases hj : j = 0
      · subst hj; simp [bits0, bitTerm, bitVal, bitUpBonus, bitPhase]
      · simp [bits0, hj, bitTerm, bitVal, bitUpBonus, bitPhase]
    have hle : finSum (fun j : Fin (r + 1) => bitTerm j (bits0 j)) ≤ finSum (fun _ : Fin (r + 1) => 0) :=
      finSum_le_finSum fun j => by rw [hz j]
    have hsum0 : ∀ n : ℕ, finSum (fun _ : Fin n => 0) = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [finSum, ih]
    simp only [Phi]; rw [hsum0] at hle; omega
  have hbound := Good0_le_length hk σ (by rw [h0]; exact hcm0) huniq0 rfl hall0 hdyn hstab
  rw [hphi0, Nat.zero_add] at hbound
  exact hbound

/-- Transport a matching along an equivalence `e : α ≃ β`. -/
private def mapMatching {α β : Type} (e : α ≃ β) (μ : Matching α) : Matching β :=
  ⟨e.symm.trans (μ.1.trans e), fun b => by simp [μ.2 (e.symm b)]⟩

private theorem mapMatching_val {α β : Type} (e : α ≃ β) (μ : Matching α) (b : β) :
    (mapMatching e μ).val b = e (μ.val (e.symm b)) := rfl

private theorem mapMatching_symm_apply {α β : Type} (e : α ≃ β) (μ : Matching α) :
    mapMatching e.symm (mapMatching e μ) = μ := by
  ext a; simp [mapMatching_val]

private theorem mapMatching_apply_symm {α β : Type} (e : α ≃ β) (μ : Matching β) :
    mapMatching e (mapMatching e.symm μ) = μ := by
  ext b; simp [mapMatching_val]

private theorem mapMatching_blockingMove {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (μ : Matching α) {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    mapMatching e (blockingMove μ hij hneq) =
      blockingMove (mapMatching e μ) (fun h => hij (e.injective h))
        (fun h => hneq (e.injective (by simpa [mapMatching_val] using h))) := by
  ext b
  change e (blockingMoveFun μ i j (e.symm b)) = blockingMoveFun (mapMatching e μ) (e i) (e j) b
  unfold blockingMoveFun
  by_cases h1 : e.symm b = i
  · have hb : b = e i := by rw [← h1, Equiv.apply_symm_apply]
    simp [hb]
  · have hb1 : b ≠ e i := fun h => h1 (by rw [h, Equiv.symm_apply_apply])
    by_cases h2 : e.symm b = j
    · have hb : b = e j := by rw [← h2, Equiv.apply_symm_apply]
      simp [hb, hij.symm]
    · have hb2 : b ≠ e j := fun h => h2 (by rw [h, Equiv.symm_apply_apply])
      have h3 : (e.symm b = μ.val i ∨ e.symm b = μ.val j) ↔
          (b = (mapMatching e μ).val (e i) ∨ b = (mapMatching e μ).val (e j)) := by
        simp only [mapMatching_val, Equiv.symm_apply_apply]
        constructor
        · rintro (h | h)
          · left; rw [← h, Equiv.apply_symm_apply]
          · right; rw [← h, Equiv.apply_symm_apply]
        · rintro (h | h)
          · left; rw [h, Equiv.symm_apply_apply]
          · right; rw [h, Equiv.symm_apply_apply]
      by_cases hp : e.symm b = μ.val i ∨ e.symm b = μ.val j
      · have hp' := h3.mp hp
        simp [h1, h2, hb1, hb2, hp, hp']
      · have hp' : ¬(b = (mapMatching e μ).val (e i) ∨ b = (mapMatching e μ).val (e j)) :=
          fun h => hp (h3.mpr h)
        rw [if_neg h1, if_neg h2, if_neg hp, if_neg hb1, if_neg hb2, if_neg hp']; rfl

private theorem isAcceptable_top_any {γ : Type} (m : Matching γ) : IsAcceptable (⊤ : SimpleGraph γ) m :=
  fun x => (Classical.em (m.val x = x)).elim Or.inl (fun h => Or.inr (Ne.symm h))

private theorem mapMatching_isKStable_iff {α : Type} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α)
    (k : ℕ) (μ : Matching (Fin (Fintype.card α))) :
    IsKStable ⊤ (graphProfileTopToComplete p e).partnerRank k μ ↔
      IsKStable ⊤ p.rank k (mapMatching e μ) := by
  constructor
  · rintro ⟨_, hns⟩
    refine ⟨isAcceptable_top_any _, fun a b ⟨hab, hne, ha, hb⟩ => hns (e.symm a) (e.symm b)
      ⟨fun h => hab (by simpa using congrArg e h), ?_, ?_, ?_⟩⟩
    · intro h; exact hne (by rw [mapMatching_val, h, Equiv.apply_symm_apply])
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simpa [mapMatching_val] using ha
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simpa [mapMatching_val] using hb
  · rintro ⟨_, hns⟩
    refine ⟨isAcceptable_top_any _, fun i j ⟨hij, hne, hi, hj⟩ => hns (e i) (e j) ⟨fun h => hij (e.injective h), ?_, ?_, ?_⟩⟩
    · intro h; exact hne (e.injective (by simpa [mapMatching_val] using h))
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at hi
      simpa [mapMatching_val] using hi
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at hj
      simpa [mapMatching_val] using hj

private theorem mapMatching_kStep_iff {α : Type} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α)
    (k : ℕ) (μ μ' : Matching (Fin (Fintype.card α))) :
    KBlockingStep ⊤ (graphProfileTopToComplete p e).partnerRank k μ μ' ↔
      KBlockingStep ⊤ p.rank k (mapMatching e μ) (mapMatching e μ') := by
  constructor
  · rintro ⟨_, i, j, ⟨hij, hne, hi, hj⟩, rfl⟩
    rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at hi hj
    refine ⟨isAcceptable_top_any _, e i, e j, ⟨fun h => hij (e.injective h),
      fun h => hne (e.injective (by simpa [mapMatching_val] using h)),
      by simpa [mapMatching_val] using hi, by simpa [mapMatching_val] using hj⟩,
      mapMatching_blockingMove e μ hij hne⟩
  · rintro ⟨_, a, b, ⟨hab, hne, ha, hb⟩, hμ'⟩
    have hbp : IsKBlockingPair ⊤ (graphProfileTopToComplete p e).partnerRank k μ (e.symm a) (e.symm b) := by
      refine ⟨fun h => hab (by simpa using congrArg e h),
        fun h => hne (by rw [mapMatching_val, h, Equiv.apply_symm_apply]), ?_, ?_⟩
      · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simpa [mapMatching_val] using ha
      · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simpa [mapMatching_val] using hb
    refine ⟨isAcceptable_top_any _, e.symm a, e.symm b, hbp, ?_⟩
    have hbm := mapMatching_blockingMove e μ hbp.1 hbp.2.1
    have hbm' : mapMatching e (blockingMove μ hbp.1 hbp.2.1) = mapMatching e μ' := by
      rw [hμ', hbm]; ext x; simp [blockingMove, blockingMoveFun]
    have hinv := congrArg (mapMatching e.symm) hbm'
    rw [mapMatching_symm_apply, mapMatching_symm_apply] at hinv
    exact hinv.symm

private theorem mapMatching_kReachable {α : Type} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α)
    (k : ℕ) {μ₁ μ₂ : Matching α} (hr : KReachable ⊤ p.rank k μ₁ μ₂) :
    KReachable ⊤ (graphProfileTopToComplete p e).partnerRank k (mapMatching e.symm μ₁) (mapMatching e.symm μ₂) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail μa μb _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ((mapMatching_kStep_iff p e k _ _).mpr ?_)
    rwa [mapMatching_apply_symm e μa, mapMatching_apply_symm e μb]

private theorem exists_completeProfile_exp_of_card (r k N : ℕ) (hk : 2 ≤ k)
    (hN : Fintype.card (ExpV r k) = N) :
    ∃ (p : CompleteProfile N) (μ₀ : Matching (Fin N)),
      (∃ μ', KReachable ⊤ p.partnerRank k μ₀ μ' ∧ IsKStable ⊤ p.partnerRank k μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin N)),
        IsKDynamics ⊤ p.partnerRank k σ → σ 0 = μ₀ →
          IsKStable ⊤ p.partnerRank k (σ (Fin.last h)) → 4 * 2 ^ (r + 1) ≤ h) := by
  subst hN
  let e : Fin (Fintype.card (ExpV r k)) ≃ ExpV r k := (Fintype.equivFin (ExpV r k)).symm
  let P : CompleteProfile (Fintype.card (ExpV r k)) := graphProfileTopToComplete (expProfile r k hk) e
  let μ₀ : Matching (Fin (Fintype.card (ExpV r k))) := mapMatching e.symm (expStart r k)
  refine ⟨P, μ₀, ?_, ?_⟩
  · rcases exists_kStable_reachable_succ r k hk with ⟨μ', hreach, hstab⟩
    refine ⟨mapMatching e.symm μ', mapMatching_kReachable (expProfile r k hk) e k hreach,
      (mapMatching_isKStable_iff (expProfile r k hk) e k _).mpr ?_⟩
    rwa [mapMatching_apply_symm e μ']
  · intro h σ hdyn h0 hstab
    let σ' : Fin (h + 1) → Matching (ExpV r k) := fun t => mapMatching e (σ t)
    have hdyn' : IsKDynamics ⊤ (expProfile r k hk).rank k σ' :=
      ⟨isAcceptable_top_any _, fun t => (mapMatching_kStep_iff (expProfile r k hk) e k (σ t.castSucc) (σ t.succ)).mp (hdyn.2 t)⟩
    have h0' : σ' 0 = expStart r k := by
      dsimp only [σ']; rw [h0]; exact mapMatching_apply_symm e (expStart r k)
    have hstab' : IsKStable ⊤ (expProfile r k hk).rank k (σ' (Fin.last h)) :=
      (mapMatching_isKStable_iff (expProfile r k hk) e k _).mp hstab
    exact exp_le_length_of_dynamics_to_kStable_succ r k hk h σ' hdyn' h0' hstab'

/-- For every `m ≥ 1` and `k ≥ 2`, there exist `p : CompleteProfile (14 * m + 4 * k + 5)` and `μ₀`
such that a `k`-stable matching is reachable from `μ₀` and every `k`-dynamics from `μ₀` to a
`k`-stable matching has length at least `4 * 2 ^ m`. -/
theorem exists_completeProfile_exp_shortest_path (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (p : CompleteProfile (14 * m + 4 * k + 5)) (μ₀ : Matching (Fin (14 * m + 4 * k + 5))),
      (∃ μ', KReachable ⊤ p.partnerRank k μ₀ μ' ∧ IsKStable ⊤ p.partnerRank k μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (14 * m + 4 * k + 5))),
        IsKDynamics ⊤ p.partnerRank k σ → σ 0 = μ₀ →
          IsKStable ⊤ p.partnerRank k (σ (Fin.last h)) → 4 * 2 ^ m ≤ h) := by
  have hrm : (m - 1) + 1 = m := by omega
  have hres := exists_completeProfile_exp_of_card (m - 1) k (14 * m + 4 * k + 5) hk (card_ExpV m k hm)
  rwa [hrm] at hres

end Roommates.Convergence.ShortestPathExp
