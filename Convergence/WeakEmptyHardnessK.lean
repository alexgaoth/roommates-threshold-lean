import Convergence.WeakEmptyHardness

/-!
# General-`k` (`k ≥ 2`) Degree-`2k` 3-SAT Reduction for Empty-Start and General Weak `k`-Convergence

For every integer `k ≥ 2` and every 3-CNF formula `φ : Formula` with `0 < φ.numVars`, we construct
an explicit simple graph `emptyHardGraphK k φ hvars` on `EmptyVertK k φ` (with decidable adjacency)
using a zero-drain cyclic bipartite clause gadget (`3 * (k - 1)` cycle vertices against `3 * k - 4`
alive clause vertices) such that:
- `Fintype.card (EmptyVertK k φ) = (10 * k - 7) * φ.numVars + (6 * k - 7 + 3 * ((k - 1) % 2) * (2 * k - 1)) * φ.clauses.length + (2 * k - 1)`
  (linear in `φ.numVars + φ.clauses.length` for each fixed `k`, bounded above by
  `12 * k * (φ.numVars + φ.clauses.length)`),
- `∀ v, (emptyHardGraphK k φ hvars).degree v ≤ 2 * k` (attained at `backV false`, hence `< 3 * k`),
- at `k = 2`, `emptyHardGraphK 2 φ hvars ≃g emptyHardGraph4 φ hvars` (`emptyHardGraphKTwoIso`),
- `CutCoverEmptyOddCycle (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable`,
- `CutCoverHeavyM (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable`,
- `CutCoverOddCycle (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable`,
- `¬ WeakEmptyConvBound (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable` (combining forward
  `CutCoverEmptyOddCycle` with `WeakEmptyExact.not_weakEmptyConvBound_of_cutCoverEmptyOddCycle`,
  and backward `¬ CutCoverHeavyM` with
  `WeakEmptyExact.weakEmptyConvBound_of_not_cutCoverHeavyM_of_deg_lt_three_mul`),
- `¬ WeakConvBound (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable` (via
  `WeakExact.weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul`).

Motivation (outside Lean; hand argument + finite tests): on the earlier general-`k` construction
`WeakHardnessK.hardGraphK` (`Δ ≤ 2k + 1`, with drains), for every even `k ≥ 2` (`k = 2t`),
`CutCoverEmptyOddCycle · k` collapses to `2T-SAT` (in `P`) because `2 * (k / 2) = 2t > 2t - 1 = k - 1`
prevents an unmatched `clauseV` from absorbing two falsified literals alongside saturated drains
(whereas for odd `k = 2t + 1 ≥ 3`, `2 * (k / 2) = 2t = k - 1` so `CutCoverEmptyOddCycle · k` already
matches 3-SAT on `hardGraphK`, though only at `Δ ≤ 2k + 1`). Here, the zero-drain cyclic bipartite
clause gadget achieves maximum degree `Δ ≤ 2k` for all `k ≥ 2` (both even and odd) and forces every
falsified clause to overflow `3 * (k - 1) * (2 * k - 2) > (3 * (k - 1) + (3 * k - 4)) * (k - 1)`
under arbitrary matchings while every satisfied clause is covered from `M = emptyMatching`.

The hypothesis `2 ≤ k` is essential: at `k = 1`, `3 * k - 4` and `2 * k - 3` underflow in `ℕ`,
`k - 1 = 0` leaves zero occurrence vertices and zero cut capacity, degree-`1` leaves become alive
(`1 ≥ k`), and in fact `CutCoverOddCycle G 1 ↔ ¬ G.IsBipartite` (`WeakExact.cutCoverOddCycle_one_iff_not_isBipartite`)
is decidable in polynomial time.

Three standard complexity-theoretic facts remain external to Lean:
1. 3-SAT (`Formula.Satisfiable`) is NP-complete (in particular NP-hard).
2. For each fixed `k ≥ 2` (or `k` given in unary), `emptyHardGraphK k φ hvars` can be constructed in
   time polynomial in `k` and the size of `φ` (Lean proves the exact vertex count, not a runtime
   bound).
3. Membership in NP / coNP is by hand: `CutCoverEmptyOddCycle G k`, `CutCoverHeavyM G k`, and
   `CutCoverOddCycle G k` belong to NP.

Combined with those external facts, this file yields:
- NP-completeness (with membership, which is by hand) of `CutCoverEmptyOddCycle G k`,
  `CutCoverHeavyM G k`, and `CutCoverOddCycle G k` on graphs with each degree at most `2 * k`,
- coNP-completeness (with membership, which is by hand) of `WeakConvBound G k` on graphs with each
  degree below `3 * k` (coNP-hardness on graphs with each degree at most `2 * k` and on all graphs),
- coNP-hardness of `WeakEmptyConvBound G k` on graphs with each degree at most `2 * k` (and on all
  graphs).
The degree bound `2 * k` is sharp against the public easy side
`WeakHardnessDeg4.weakConvBound_of_degree_lt_two_mul` (deriving from
`WeakChar.weakConvBound_of_coreGraph_bipartite` that `∀ v, G.degree v < 2 * k` implies
`WeakConvBound G k`, and hence also `WeakEmptyConvBound G k`). This file does not establish
coNP-membership of `WeakEmptyConvBound G k` on general graphs with each degree below `3 * k`.
-/

namespace Roommates.Convergence.WeakEmptyHardnessK

open Roommates.Complexity (Formula)
open Roommates Roommates.Convergence
open Roommates.Convergence.WeakThresholds Roommates.Convergence.WeakChar
open Roommates.Convergence.WeakExact Roommates.Convergence.WeakEmptyExact
open Roommates.Convergence.WeakEmptyHardness (EmptyVert4 emptyHardGraph4)
open Roommates.Convergence.WeakHardness
  (OccIdx occCount occPair occPair_mem_litOccs occPair_spec occPair_injective occPair_surjective
   occEquiv occIdxOf occPair_occIdxOf occIdxOf_occPair occIdxOf_injective card_occIdx)

/-! ## Section 1: Vertex Type, Exact Cardinality, and Cyclic Clause Gadget -/

/-- Vertices of the degree-`2k` empty-start hardness graph `emptyHardGraphK k φ hvars`. -/
inductive EmptyVertK (k : ℕ) (φ : Formula) where
  | inV (i : Fin φ.numVars)
  | outV (i : Fin φ.numVars)
  | linkV (j : Fin (φ.numVars - 1))
  | backV (b : Bool)
  | brS0 (i : Fin φ.numVars) (b : Bool)
  | occU     (x : OccIdx φ) (r : Fin (k - 1))
  | occPad   (x : OccIdx φ) (p : Fin ((k - 1) % 2))
  | clauseW  (c : Fin φ.clauses.length) (d : Fin (3 * k - 4))
  | inLeaf   (i : Fin φ.numVars) (l : Fin (2 * k - 3))
  | outLeaf  (i : Fin φ.numVars) (l : Fin (2 * k - 3))
  | linkLeaf (j : Fin (φ.numVars - 1)) (l : Fin (2 * k - 2))
  | backLeaf (b : Bool) (l : Fin (2 * k - 2))
  | brS0Leaf (i : Fin φ.numVars) (b : Bool) (l : Fin (2 * k - 2))
  | padLeaf  (x : OccIdx φ) (p : Fin ((k - 1) % 2)) (l : Fin (2 * k - 2))
  deriving DecidableEq

/-- Sum-type encoding of `EmptyVertK k φ` grouped into variable-ring, clause, and occurrence blocks. -/
private abbrev EmptyVertKEnc (k : ℕ) (φ : Formula) : Type :=
  ((Fin φ.numVars × Bool × (Unit ⊕ Fin (2 * k - 3))) ⊕
   ((Fin (φ.numVars - 1) ⊕ Bool) × (Unit ⊕ Fin (2 * k - 2))) ⊕
   (Fin φ.numVars × Bool × (Unit ⊕ Fin (2 * k - 2)))) ⊕
  ((Fin φ.clauses.length × Fin (3 * k - 4)) ⊕
   (OccIdx φ × (Fin (k - 1) ⊕ (Fin ((k - 1) % 2) × (Unit ⊕ Fin (2 * k - 2))))))

private def toEncK {k : ℕ} {φ : Formula} : EmptyVertK k φ → EmptyVertKEnc k φ
  | .inV i           => .inl (.inl (i, false, .inl ()))
  | .inLeaf i l      => .inl (.inl (i, false, .inr l))
  | .outV i          => .inl (.inl (i, true, .inl ()))
  | .outLeaf i l     => .inl (.inl (i, true, .inr l))
  | .linkV j         => .inl (.inr (.inl (.inl j, .inl ())))
  | .linkLeaf j l    => .inl (.inr (.inl (.inl j, .inr l)))
  | .backV b         => .inl (.inr (.inl (.inr b, .inl ())))
  | .backLeaf b l    => .inl (.inr (.inl (.inr b, .inr l)))
  | .brS0 i b        => .inl (.inr (.inr (i, b, .inl ())))
  | .brS0Leaf i b l  => .inl (.inr (.inr (i, b, .inr l)))
  | .clauseW c d     => .inr (.inl (c, d))
  | .occU x r        => .inr (.inr (x, .inl r))
  | .occPad x p      => .inr (.inr (x, .inr (p, .inl ())))
  | .padLeaf x p l   => .inr (.inr (x, .inr (p, .inr l)))

private def ofEncK {k : ℕ} {φ : Formula} : EmptyVertKEnc k φ → EmptyVertK k φ
  | .inl (.inl (i, false, .inl ()))             => .inV i
  | .inl (.inl (i, false, .inr l))              => .inLeaf i l
  | .inl (.inl (i, true, .inl ()))              => .outV i
  | .inl (.inl (i, true, .inr l))               => .outLeaf i l
  | .inl (.inr (.inl (.inl j, .inl ())))        => .linkV j
  | .inl (.inr (.inl (.inl j, .inr l)))         => .linkLeaf j l
  | .inl (.inr (.inl (.inr b, .inl ())))        => .backV b
  | .inl (.inr (.inl (.inr b, .inr l)))         => .backLeaf b l
  | .inl (.inr (.inr (i, b, .inl ())))          => .brS0 i b
  | .inl (.inr (.inr (i, b, .inr l)))           => .brS0Leaf i b l
  | .inr (.inl (c, d))                          => .clauseW c d
  | .inr (.inr (x, .inl r))                     => .occU x r
  | .inr (.inr (x, .inr (p, .inl ())))          => .occPad x p
  | .inr (.inr (x, .inr (p, .inr l)))           => .padLeaf x p l

private def emptyVertKEquiv (k : ℕ) (φ : Formula) : EmptyVertK k φ ≃ EmptyVertKEnc k φ where
  toFun := toEncK
  invFun := ofEncK
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with (⟨i, b, ⟨⟩ | l⟩ | (⟨j | b, ⟨⟩ | l⟩ | ⟨i, b, ⟨⟩ | l⟩)) |
      (⟨c, d⟩ | ⟨x, r | ⟨p, ⟨⟩ | l⟩⟩) <;> first | (cases b <;> rfl) | rfl

instance instFintypeEmptyVertK (k : ℕ) (φ : Formula) : Fintype (EmptyVertK k φ) :=
  Fintype.ofEquiv (EmptyVertKEnc k φ) (emptyVertKEquiv k φ).symm

/-- Exact vertex count of `EmptyVertK k φ` for every `k ≥ 2` and `0 < φ.numVars`. -/
theorem card_emptyVertK_eq (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (EmptyVertK k φ) =
      (10 * k - 7) * φ.numVars +
      (6 * k - 7 + 3 * ((k - 1) % 2) * (2 * k - 1)) * φ.clauses.length +
      (2 * k - 1) := by
  rw [Fintype.card_congr (emptyVertKEquiv k φ)]
  simp only [EmptyVertKEnc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, card_occIdx]
  have hn : 1 ≤ φ.numVars := hvars
  have hk1 : 1 ≤ k := by omega
  have hk3 : 3 ≤ 2 * k := by omega
  have hk2 : 2 ≤ 2 * k := by omega
  have hk4 : 4 ≤ 3 * k := by omega
  have hk7 : 7 ≤ 10 * k := by omega
  have hk67 : 7 ≤ 6 * k := by omega
  have hk21 : 1 ≤ 2 * k := by omega
  zify [hn, hk1, hk3, hk2, hk4, hk7, hk67, hk21]
  ring

/-- Linear vertex-count upper bound `≤ 12 * k * (φ.numVars + φ.clauses.length)` for fixed `k ≥ 2`. -/
theorem card_emptyVertK_le (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (EmptyVertK k φ) ≤ 12 * k * (φ.numVars + φ.clauses.length) := by
  rw [card_emptyVertK_eq k hk φ hvars]
  have hp : (k - 1) % 2 ≤ 1 := by omega
  have h1 : (10 * k - 7) * φ.numVars + (2 * k - 1) ≤ 12 * k * φ.numVars := by
    have : 1 ≤ φ.numVars := hvars
    zify [show 7 ≤ 10 * k by omega, show 1 ≤ 2 * k by omega]
    nlinarith
  have h2 : (6 * k - 7 + 3 * ((k - 1) % 2) * (2 * k - 1)) * φ.clauses.length ≤
      12 * k * φ.clauses.length := by
    apply Nat.mul_le_mul_right
    have : 3 * ((k - 1) % 2) * (2 * k - 1) ≤ 3 * 1 * (2 * k - 1) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    omega
  linarith

/-! ### Cyclic Bipartite Clause Gadget Helpers -/

/-- Position index of occurrence step `(j, r)` in `{0, …, 3 * k - 4}`. -/
def clausePos (k : ℕ) (j : Fin 3) (r : Fin (k - 1)) : ℕ :=
  j.val * (k - 1) + r.val

/-- Cyclic offset from `clausePos k j r` to clause vertex `d : Fin (3 * k - 4)`. -/
def clauseOff (k : ℕ) (j : Fin 3) (r : Fin (k - 1)) (d : Fin (3 * k - 4)) : ℕ :=
  (d.val + (3 * k - 4) - clausePos k j r % (3 * k - 4)) % (3 * k - 4)

/-- Cyclic bipartite clause adjacency between `occU (occIdxOf φ c j) r` and `clauseW c d`. -/
def clauseAdjK (k : ℕ) (j : Fin 3) (r : Fin (k - 1)) (d : Fin (3 * k - 4)) : Prop :=
  clauseOff k j r d < 2 * k - 2

instance instDecidableClauseAdjK (k : ℕ) (j : Fin 3) (r : Fin (k - 1)) (d : Fin (3 * k - 4)) :
    Decidable (clauseAdjK k j r d) :=
  inferInstanceAs (Decidable (_ < _))

private theorem mod_shift_sub {N a t : ℕ} (ha : a < N) (ht : t < N) :
    ((a + t) % N + N - a) % N = t := by
  by_cases h : a + t < N
  · rw [Nat.mod_eq_of_lt h]
    have : a + t + N - a = t + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have hlt : a + t - N < N := by omega
    have hm : (a + t) % N = a + t - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
    rw [hm]
    have : a + t - N + N - a = t := by omega
    rw [this, Nat.mod_eq_of_lt ht]

private theorem mod_shift_add {N a d : ℕ} (ha : a < N) (hd : d < N) :
    (a + (d + N - a) % N) % N = d := by
  by_cases h : a ≤ d
  · have hlt : d - a < N := by omega
    have hm : (d + N - a) % N = d - a := by
      have : d + N - a = (d - a) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hm]
    have : a + (d - a) = d := by omega
    rw [this, Nat.mod_eq_of_lt hd]
  · have hlt : d + N - a < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : a + (d + N - a) = d + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]

private theorem mod_sub_invol {N d t : ℕ} (hd : d < N) (ht : t < N) :
    (d + N - (d + N - t) % N) % N = t := by
  by_cases hle : t ≤ d
  · have hm : (d + N - t) % N = d - t := by
      have : d + N - t = (d - t) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have : d + N - (d - t) = t + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have hm : (d + N - t) % N = d + N - t := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have : d + N - (d + N - t) = t := by omega
    rw [this, Nat.mod_eq_of_lt ht]

private theorem mod_cancel_left {N a b t : ℕ} (hN : 0 < N)
    (h : (a + t) % N = (b + t) % N) : a % N = b % N := by
  have ha : (a % N + t % N) % N = (b % N + t % N) % N := by
    simpa [Nat.add_mod] using h
  have h1 := congrArg (fun x => (x + N - t % N) % N) ha
  dsimp only at h1
  have ht : t % N < N := Nat.mod_lt _ hN
  have hL : ((a % N + t % N) % N + N - t % N) % N = a % N := by
    rw [Nat.add_comm (a % N), mod_shift_sub ht (Nat.mod_lt _ hN)]
  have hR : ((b % N + t % N) % N + N - t % N) % N = b % N := by
    rw [Nat.add_comm (b % N), mod_shift_sub ht (Nat.mod_lt _ hN)]
  omega

/-- Every occurrence vertex `(j, r)` has exactly `2 * k - 2` clause neighbors in `Fin (3 * k - 4)`. -/
theorem card_clauseAdjK_right (k : ℕ) (hk : 2 ≤ k) (j : Fin 3) (r : Fin (k - 1)) :
    (Finset.univ.filter fun d : Fin (3 * k - 4) => clauseAdjK k j r d).card = 2 * k - 2 := by
  have hN : 0 < 3 * k - 4 := by omega
  let a := clausePos k j r % (3 * k - 4)
  have ha : a < 3 * k - 4 := Nat.mod_lt _ hN
  let f : Fin (2 * k - 2) → Fin (3 * k - 4) := fun t =>
    ⟨(a + t.val) % (3 * k - 4), Nat.mod_lt _ hN⟩
  have hEq : (Finset.univ.filter fun d : Fin (3 * k - 4) => clauseAdjK k j r d) =
      Finset.univ.image f := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, clauseAdjK,
      clauseOff]
    constructor
    · intro hd
      refine ⟨⟨(d.val + (3 * k - 4) - a) % (3 * k - 4), hd⟩, ?_⟩
      ext
      exact mod_shift_add ha d.isLt
    · rintro ⟨t, rfl⟩
      have ht : t.val < 3 * k - 4 := by omega
      rw [mod_shift_sub ha ht]
      exact t.isLt
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro t1 t2 h
    have hv : (a + t1.val) % (3 * k - 4) = (a + t2.val) % (3 * k - 4) := congrArg Fin.val h
    have h1 := mod_shift_sub ha (show t1.val < 3 * k - 4 by omega)
    have h2 := mod_shift_sub ha (show t2.val < 3 * k - 4 by omega)
    rw [hv] at h1
    exact Fin.ext (by rw [← h1, h2])

/-- Every clause vertex `d : Fin (3 * k - 4)` has degree `2 * k - 1` if `d < 2 * k - 2`
and `2 * k - 2` otherwise among the `3 * (k - 1)` occurrence vertices of its clause. -/
theorem card_clauseAdjK_left (k : ℕ) (hk : 2 ≤ k) (d : Fin (3 * k - 4)) :
    (Finset.univ.filter fun u : Fin 3 × Fin (k - 1) => clauseAdjK k u.1 u.2 d).card =
      if d.val < 2 * k - 2 then 2 * k - 1 else 2 * k - 2 := by
  have hN : 0 < 3 * k - 4 := by omega
  let uTop : Fin 3 × Fin (k - 1) := (⟨2, by omega⟩, ⟨k - 2, by omega⟩)
  have hpos_top : clausePos k uTop.1 uTop.2 = 3 * k - 4 := by
    dsimp [clausePos, uTop]; omega
  have hpos_lt : ∀ u : Fin 3 × Fin (k - 1), u ≠ uTop → clausePos k u.1 u.2 < 3 * k - 4 := by
    intro ⟨j, r⟩ hne
    dsimp [clausePos]
    have hcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hcases with hj | hj | hj
    · rw [hj]; omega
    · rw [hj]; omega
    · rw [hj]
      by_contra hge
      apply hne
      exact Prod.ext (Fin.ext hj) (Fin.ext (by dsimp [uTop]; omega))
  let S := Finset.univ.filter fun u : Fin 3 × Fin (k - 1) => clauseAdjK k u.1 u.2 d
  have htop_mem : uTop ∈ S ↔ d.val < 2 * k - 2 := by
    simp [S, clauseAdjK, clauseOff, hpos_top, Nat.mod_eq_of_lt d.isLt]
  have hcard_rest : (S.erase uTop).card = 2 * k - 2 := by
    let g : Fin (2 * k - 2) → Fin 3 × Fin (k - 1) := fun t =>
      let a := (d.val + (3 * k - 4) - t.val) % (3 * k - 4)
      (⟨a / (k - 1), Nat.div_lt_of_lt_mul (by
          have ha : a < 3 * k - 4 := Nat.mod_lt _ hN; omega)⟩,
       ⟨a % (k - 1), Nat.mod_lt _ (by omega)⟩)
    have hg_pos : ∀ t : Fin (2 * k - 2),
        clausePos k (g t).1 (g t).2 = (d.val + (3 * k - 4) - t.val) % (3 * k - 4) := by
      intro t
      dsimp [g, clausePos]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod ((d.val + (3 * k - 4) - t.val) % (3 * k - 4)) (k - 1)
    have hEq : S.erase uTop = Finset.univ.image g := by
      ext u
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hne, hadj⟩
        have hlt := hpos_lt u hne
        have hoff : clauseOff k u.1 u.2 d =
            (d.val + (3 * k - 4) - clausePos k u.1 u.2) % (3 * k - 4) := by
          simp [clauseOff, Nat.mod_eq_of_lt hlt]
        refine ⟨⟨clauseOff k u.1 u.2 d, hadj⟩, ?_⟩
        have hpos_eq : clausePos k (g ⟨clauseOff k u.1 u.2 d, hadj⟩).1
            (g ⟨clauseOff k u.1 u.2 d, hadj⟩).2 = clausePos k u.1 u.2 := by
          rw [hg_pos]
          change (d.val + (3 * k - 4) - clauseOff k u.1 u.2 d) % (3 * k - 4) =
            clausePos k u.1 u.2
          rw [hoff]
          exact mod_sub_invol d.isLt hlt
        rcases u with ⟨j, r⟩
        dsimp [clausePos] at hpos_eq
        have hj : (g ⟨clauseOff k j r d, hadj⟩).1.val = j.val := by
          have := (g ⟨clauseOff k j r d, hadj⟩).2.isLt
          have := r.isLt
          nlinarith
        have hr : (g ⟨clauseOff k j r d, hadj⟩).2.val = r.val := by
          rw [hj] at hpos_eq; omega
        exact Prod.ext (Fin.ext hj) (Fin.ext hr)
      · rintro ⟨t, rfl⟩
        have ha : clausePos k (g t).1 (g t).2 < 3 * k - 4 := by
          rw [hg_pos]; exact Nat.mod_lt _ hN
        refine ⟨fun heq => by rw [heq, hpos_top] at ha; omega, ?_⟩
        simp only [clauseAdjK, clauseOff, hg_pos, Nat.mod_mod]
        rw [mod_sub_invol d.isLt (by omega)]
        exact t.isLt
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro t1 t2 h
      have hp : clausePos k (g t1).1 (g t1).2 = clausePos k (g t2).1 (g t2).2 :=
        congrArg (fun u => clausePos k u.1 u.2) h
      rw [hg_pos, hg_pos] at hp
      have h1 := mod_sub_invol d.isLt (show t1.val < 3 * k - 4 by omega)
      have h2 := mod_sub_invol d.isLt (show t2.val < 3 * k - 4 by omega)
      exact Fin.ext (by rw [← h1, hp, h2])
  change S.card = _
  by_cases hd : d.val < 2 * k - 2
  · rw [if_pos hd]
    have hadd := Finset.card_erase_add_one (htop_mem.mpr hd)
    omega
  · rw [if_neg hd]
    have hnot : uTop ∉ S := fun h => hd (htop_mem.mp h)
    rw [Finset.erase_eq_of_notMem hnot] at hcard_rest
    exact hcard_rest

/-- Closed-form forward cut assignment on a clause whose satisfied literal is `jstar : Fin 3`. -/
def clauseCutToC (k : ℕ) (jstar j : Fin 3) (r : Fin (k - 1)) (d : Fin (3 * k - 4)) : Prop :=
  if jstar.val = 1 ∧ j.val = 2 then
    k - 1 ≤ clauseOff k j r d
  else
    clauseOff k j r d < k - 1

instance instDecidableClauseCutToC (k : ℕ) (jstar j : Fin 3) (r : Fin (k - 1))
    (d : Fin (3 * k - 4)) : Decidable (clauseCutToC k jstar j r d) := by
  unfold clauseCutToC; split_ifs <;> infer_instance

/-- Each on-cycle occurrence vertex absorbs at most `k - 1` clause edges under `clauseCutToC`. -/
theorem card_clauseAdjK_cutToC (k : ℕ) (hk : 2 ≤ k) (jstar j : Fin 3) (r : Fin (k - 1)) :
    (Finset.univ.filter fun d : Fin (3 * k - 4) =>
      clauseAdjK k j r d ∧ clauseCutToC k jstar j r d).card ≤ k - 1 := by
  have hN : 0 < 3 * k - 4 := by omega
  let a := clausePos k j r % (3 * k - 4)
  have ha : a < 3 * k - 4 := Nat.mod_lt _ hN
  let f : Fin (3 * k - 4) → ℕ := fun d =>
    if jstar.val = 1 ∧ j.val = 2 then clauseOff k j r d - (k - 1) else clauseOff k j r d
  have hle : (Finset.univ.filter fun d : Fin (3 * k - 4) =>
      clauseAdjK k j r d ∧ clauseCutToC k jstar j r d).card ≤ (Finset.range (k - 1)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, clauseAdjK,
        clauseCutToC] at hd
      simp only [Finset.mem_coe, Finset.mem_range, f]
      by_cases h12 : jstar.val = 1 ∧ j.val = 2
      · simp only [if_pos h12] at hd ⊢; omega
      · simp only [if_neg h12] at hd ⊢; exact hd.2
    · intro d1 hd1 d2 hd2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, clauseAdjK,
        clauseCutToC] at hd1 hd2
      have hoff : clauseOff k j r d1 = clauseOff k j r d2 := by
        dsimp only [f] at hEq
        by_cases h12 : jstar.val = 1 ∧ j.val = 2
        · simp only [if_pos h12] at hd1 hd2 hEq; omega
        · simp only [if_neg h12] at hd1 hd2 hEq; exact hEq
      have h1 := mod_shift_add ha d1.isLt
      have h2 := mod_shift_add ha d2.isLt
      exact Fin.ext (by rw [← h1, ← h2]; exact congrArg (fun t => (a + t) % (3 * k - 4)) hoff)
  simpa using hle

/-- Each clause vertex `d` receives at most `k - 1` edges from the non-`jstar` literals. -/
theorem card_clauseAdjK_cutToR (k : ℕ) (hk : 2 ≤ k) (jstar : Fin 3) (d : Fin (3 * k - 4)) :
    (Finset.univ.filter fun u : Fin 3 × Fin (k - 1) =>
      u.1 ≠ jstar ∧ clauseAdjK k u.1 u.2 d ∧ ¬ clauseCutToC k jstar u.1 u.2 d).card ≤ k - 1 := by
  have hN : 0 < 3 * k - 4 := by omega
  let f : Fin 3 × Fin (k - 1) → ℕ := fun u =>
    if jstar.val = 1 ∧ u.1.val = 2 then clauseOff k u.1 u.2 d else clauseOff k u.1 u.2 d - (k - 1)
  let spos : Fin 3 × Fin (k - 1) → ℕ := fun u =>
    if jstar.val = 1 ∧ u.1.val = 2 then (k - 1) + u.2.val else clausePos k u.1 u.2
  have hsum : ∀ u : Fin 3 × Fin (k - 1),
      clauseAdjK k u.1 u.2 d → ¬ clauseCutToC k jstar u.1 u.2 d →
      (spos u + (f u + (k - 1))) % (3 * k - 4) = d.val := by
    intro u hadj hnot
    simp only [clauseAdjK, clauseCutToC] at hadj hnot
    have hadd : (clausePos k u.1 u.2 + clauseOff k u.1 u.2 d) % (3 * k - 4) = d.val := by
      have hm := mod_shift_add (Nat.mod_lt (clausePos k u.1 u.2) hN) d.isLt
      simpa [clauseOff, Nat.add_mod] using hm
    by_cases h12 : jstar.val = 1 ∧ u.1.val = 2
    · simp only [if_pos h12] at hnot
      have heq : spos u + (f u + (k - 1)) = clausePos k u.1 u.2 + clauseOff k u.1 u.2 d := by
        dsimp [spos, f, clausePos]
        rw [if_pos h12, if_pos h12, h12.2]
        omega
      rw [heq, hadd]
    · simp only [if_neg h12] at hnot
      have heq : spos u + (f u + (k - 1)) = clausePos k u.1 u.2 + clauseOff k u.1 u.2 d := by
        dsimp [spos, f]
        rw [if_neg h12, if_neg h12]
        omega
      rw [heq, hadd]
  have hle : (Finset.univ.filter fun u : Fin 3 × Fin (k - 1) =>
      u.1 ≠ jstar ∧ clauseAdjK k u.1 u.2 d ∧ ¬ clauseCutToC k jstar u.1 u.2 d).card ≤
      (Finset.range (k - 1)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, clauseAdjK,
        clauseCutToC] at hu
      simp only [Finset.mem_coe, Finset.mem_range, f]
      by_cases h12 : jstar.val = 1 ∧ u.1.val = 2
      · simp only [if_pos h12] at hu ⊢; omega
      · simp only [if_neg h12] at hu ⊢; omega
    · intro u1 hu1 u2 hu2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      have hs1 := hsum u1 hu1.2.1 hu1.2.2
      have hs2 := hsum u2 hu2.2.1 hu2.2.2
      rw [hEq] at hs1
      have hmod : spos u1 % (3 * k - 4) = spos u2 % (3 * k - 4) :=
        mod_cancel_left hN (hs1.trans hs2.symm)
      rcases u1 with ⟨j1, r1⟩
      rcases u2 with ⟨j2, r2⟩
      have hne1 : j1.val ≠ jstar.val := fun h => hu1.1 (Fin.ext h)
      have hne2 : j2.val ≠ jstar.val := fun h => hu2.1 (Fin.ext h)
      have hjs : jstar.val = 0 ∨ jstar.val = 1 ∨ jstar.val = 2 := by omega
      have h1c : j1.val = 0 ∨ j1.val = 1 ∨ j1.val = 2 := by omega
      have h2c : j2.val = 0 ∨ j2.val = 1 ∨ j2.val = 2 := by omega
      rcases hjs with hj | hj | hj
      · -- jstar = 0: j1, j2 ∈ {1, 2}, spos = clausePos ∈ [k - 1, 3*k - 4]
        dsimp [spos, clausePos] at hmod
        rw [if_neg (by omega), if_neg (by omega)] at hmod
        have hlt1 : j1.val * (k - 1) + r1.val ≤ 3 * k - 4 := by
          rcases h1c with h | h | h <;> simp [h] <;> omega
        have hlt2 : j2.val * (k - 1) + r2.val ≤ 3 * k - 4 := by
          rcases h2c with h | h | h <;> simp [h] <;> omega
        have hpos1 : 0 < j1.val * (k - 1) + r1.val := by
          rcases h1c with h | h | h <;> simp [h] at hne1 ⊢ <;> omega
        have hpos2 : 0 < j2.val * (k - 1) + r2.val := by
          rcases h2c with h | h | h <;> simp [h] at hne2 ⊢ <;> omega
        have heq_pos : j1.val * (k - 1) + r1.val = j2.val * (k - 1) + r2.val := by
          by_cases h1eq : j1.val * (k - 1) + r1.val = 3 * k - 4 <;>
            by_cases h2eq : j2.val * (k - 1) + r2.val = 3 * k - 4
          · omega
          · rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [h2eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
        have hjEq : j1.val = j2.val := by
          rcases h1c with h1 | h1 | h1 <;> rcases h2c with h2 | h2 | h2 <;>
            simp [h1, h2] at hne1 hne2 heq_pos ⊢ <;> omega
        rw [hjEq] at heq_pos
        exact Prod.ext (Fin.ext hjEq) (Fin.ext (Nat.add_left_cancel heq_pos))
      · -- jstar = 1: j1, j2 ∈ {0, 2}, spos ∈ [0, 2*k - 3] < 3*k - 4
        have hr1 : r1.val < k - 1 := r1.isLt
        have hr2 : r2.val < k - 1 := r2.isLt
        dsimp [spos, clausePos] at hmod
        rcases h1c with h1 | h1 | h1 <;> rcases h2c with h2 | h2 | h2 <;>
          simp [hj, h1, h2] at hne1 hne2 hmod ⊢
        · rw [Nat.mod_eq_of_lt (by omega : r1.val < 3 * k - 4),
              Nat.mod_eq_of_lt (by omega : r2.val < 3 * k - 4)] at hmod
          exact ⟨Fin.ext (h1.trans h2.symm), Fin.ext hmod⟩
        · rw [Nat.mod_eq_of_lt (by omega : r1.val < 3 * k - 4),
              Nat.mod_eq_of_lt (by omega : k - 1 + r2.val < 3 * k - 4)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega : k - 1 + r1.val < 3 * k - 4),
              Nat.mod_eq_of_lt (by omega : r2.val < 3 * k - 4)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega : k - 1 + r1.val < 3 * k - 4),
              Nat.mod_eq_of_lt (by omega : k - 1 + r2.val < 3 * k - 4)] at hmod
          exact ⟨Fin.ext (h1.trans h2.symm), Fin.ext (by omega)⟩
      · -- jstar = 2: j1, j2 ∈ {0, 1}, spos = clausePos ∈ [0, 2*k - 3] < 3*k - 4
        have hr1 : r1.val < k - 1 := r1.isLt
        have hr2 : r2.val < k - 1 := r2.isLt
        dsimp [spos, clausePos] at hmod
        rw [if_neg (by omega), if_neg (by omega)] at hmod
        rcases h1c with h1 | h1 | h1 <;> rcases h2c with h2 | h2 | h2 <;>
          simp [hj, h1, h2] at hne1 hne2 hmod ⊢
        · rw [Nat.mod_eq_of_lt (by omega : r1.val < 3 * k - 4),
              Nat.mod_eq_of_lt (by omega : r2.val < 3 * k - 4)] at hmod
          exact ⟨Fin.ext (h1.trans h2.symm), Fin.ext hmod⟩
        · rw [Nat.mod_eq_of_lt (by omega : r1.val < 3 * k - 4),
              Nat.mod_eq_of_lt (by omega : k - 1 + r2.val < 3 * k - 4)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega : k - 1 + r1.val < 3 * k - 4),
              Nat.mod_eq_of_lt (by omega : r2.val < 3 * k - 4)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega : k - 1 + r1.val < 3 * k - 4),
              Nat.mod_eq_of_lt (by omega : k - 1 + r2.val < 3 * k - 4)] at hmod
          exact ⟨Fin.ext (h1.trans h2.symm), Fin.ext (by omega)⟩
  simpa using hle

/-! ## Section 2: Skeleton Step, Gadget Edges, `emptyHardGraphK`, Degrees, and `k = 2` Isomorphism -/

/-- Indicator of skeleton (heavy, degree-`2k`) vertices in `EmptyVertK k φ`. -/
def isSkelK {k : ℕ} {φ : Formula} : EmptyVertK k φ → Bool
  | .inV _       => true
  | .outV _      => true
  | .linkV _     => true
  | .backV _     => true
  | .brS0 _ _    => true
  | .occU _ _    => true
  | .occPad _ _  => true
  | _            => false

/-- Indicator of alive non-heavy clause vertices `clauseW` in `EmptyVertK k φ`. -/
def isClauseWK {k : ℕ} {φ : Formula} : EmptyVertK k φ → Bool
  | .clauseW _ _ => true
  | _            => false

/-- Directed successor step along the diamond-ring skeleton of `emptyHardGraphK k φ hvars`. -/
def skelStepK (k : ℕ) (φ : Formula) (_hvars : 0 < φ.numVars) :
    EmptyVertK k φ → EmptyVertK k φ → Prop
  | .inV i, .brS0 j _ => i = j
  | .brS0 i b, .outV j => i = j ∧ occCount φ i b = 0
  | .brS0 i b, .occU x r => x.1 = i ∧ x.2.1 = b ∧ x.2.2.val = 0 ∧ r.val = 0
  | .occU x r, .occU y s =>
      (x = y ∧ r.val + 1 = s.val) ∨
      ((k - 1) % 2 = 0 ∧ r.val + 1 = k - 1 ∧
        x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.val + 1 = y.2.2.val ∧ s.val = 0)
  | .occU x r, .occPad y _ => x = y ∧ r.val + 1 = k - 1
  | .occU x r, .outV i =>
      (k - 1) % 2 = 0 ∧ r.val + 1 = k - 1 ∧ x.1 = i ∧ x.2.2.val + 1 = occCount φ x.1 x.2.1
  | .occPad x _, .occU y s =>
      x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.val + 1 = y.2.2.val ∧ s.val = 0
  | .occPad x _, .outV i => x.1 = i ∧ x.2.2.val + 1 = occCount φ x.1 x.2.1
  | .outV i, .linkV j => i.val = j.val
  | .outV i, .backV b => i.val + 1 = φ.numVars ∧ b = false
  | .linkV j, .inV i => j.val + 1 = i.val
  | .backV b, .backV b' => b = false ∧ b' = true
  | .backV b, .inV i => b = true ∧ i.val = 0
  | _, _ => False

instance instDecidableRelSkelStepK (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (skelStepK k φ hvars) := by
  intro u v
  cases u <;> cases v <;> dsimp only [skelStepK] <;> infer_instance

/-- Directed non-skeleton edge from a skeleton vertex to a clause vertex or pendant leaf. -/
def gadgetEdgeK (k : ℕ) (φ : Formula) : EmptyVertK k φ → EmptyVertK k φ → Prop
  | .inV i, .inLeaf j _          => i = j
  | .outV i, .outLeaf j _        => i = j
  | .linkV j, .linkLeaf j' _     => j = j'
  | .backV b, .backLeaf b' _     => b = b'
  | .brS0 i b, .brS0Leaf j b' _  => i = j ∧ b = b'
  | .occPad x p, .padLeaf y q _  => x = y ∧ p = q
  | .occU x r, .clauseW c d      => (occPair φ x).1 = c ∧ clauseAdjK k (occPair φ x).2 r d
  | _, _                         => False

instance instDecidableRelGadgetEdgeK (k : ℕ) (φ : Formula) :
    DecidableRel (gadgetEdgeK k φ) := by
  intro u v
  cases u <;> cases v <;> dsimp only [gadgetEdgeK] <;> infer_instance

private theorem skelStepK_isSkel {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    {u v : EmptyVertK k φ} (h : skelStepK k φ hvars u v) :
    isSkelK u = true ∧ isSkelK v = true := by
  cases u <;> cases v <;> simp [skelStepK, isSkelK] at h ⊢

private theorem skelStepK_ne {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    {u v : EmptyVertK k φ} (h : skelStepK k φ hvars u v) : u ≠ v := by
  intro heq; subst heq
  cases u with
  | occU x r =>
    simp only [skelStepK] at h
    rcases h with ⟨_, hr⟩ | ⟨_, _, _, _, hq, _⟩ <;> omega
  | backV b => simp only [skelStepK] at h; cases b <;> simp at h
  | _ => simp [skelStepK] at h

private theorem gadgetEdgeK_isSkel {k : ℕ} {φ : Formula}
    {u v : EmptyVertK k φ} (h : gadgetEdgeK k φ u v) :
    isSkelK u = true ∧ isSkelK v = false := by
  cases u <;> cases v <;> simp [gadgetEdgeK, isSkelK] at h ⊢

private theorem gadgetEdgeK_ne {k : ℕ} {φ : Formula}
    {u v : EmptyVertK k φ} (h : gadgetEdgeK k φ u v) : u ≠ v := by
  intro heq; subst heq
  have ⟨h1, h2⟩ := gadgetEdgeK_isSkel h
  rw [h1] at h2; cases h2

/-- Symmetric adjacency relation of `emptyHardGraphK k φ hvars`. -/
def emptyAdjK (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars) (u v : EmptyVertK k φ) : Prop :=
  skelStepK k φ hvars u v ∨ skelStepK k φ hvars v u ∨
    gadgetEdgeK k φ u v ∨ gadgetEdgeK k φ v u

/-- The general-`k` (`k ≥ 2`) maximum-degree-`2k` empty-start 3-SAT reduction graph.
The definition accepts any `k : ℕ`; all structural and equivalence theorems assume `2 ≤ k`. -/
def emptyHardGraphK (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars) :
    SimpleGraph (EmptyVertK k φ) where
  Adj := emptyAdjK k φ hvars
  symm _ _
    | .inl h => .inr (.inl h)
    | .inr (.inl h) => .inl h
    | .inr (.inr (.inl h)) => .inr (.inr (.inr h))
    | .inr (.inr (.inr h)) => .inr (.inr (.inl h))
  loopless u h := by
    rcases h with h | h | h | h
    · exact skelStepK_ne h rfl
    · exact skelStepK_ne h rfl
    · exact gadgetEdgeK_ne h rfl
    · exact gadgetEdgeK_ne h rfl

instance instDecidableRelEmptyHardGraphK (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (emptyHardGraphK k φ hvars).Adj := by
  intro u v
  dsimp only [emptyHardGraphK, emptyAdjK]
  infer_instance

/-! ### Explicit Graph Isomorphism at `k = 2`: `emptyHardGraphK 2 φ hvars ≃g emptyHardGraph4 φ hvars` -/

private def fin2ToBool (d : Fin 2) : Bool := decide (d.val = 1)
private def boolToFin2 (b : Bool) : Fin 2 := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem fin2ToBool_left (d : Fin 2) : boolToFin2 (fin2ToBool d) = d := by
  fin_cases d <;> rfl

private theorem fin2ToBool_right (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

private def vertK2To4 {φ : Formula} : EmptyVertK 2 φ → EmptyVert4 φ
  | .inV i            => .inV i
  | .outV i           => .outV i
  | .linkV j          => .linkV j
  | .backV b          => .backV b
  | .brS0 i b         => .brS0 i b
  | .occU x _         => .occU x
  | .occPad x _       => .occPad x
  | .clauseW c d      => .clauseW c (fin2ToBool d)
  | .inLeaf i _       => .inLeaf i
  | .outLeaf i _      => .outLeaf i
  | .linkLeaf j l     => .linkLeaf j (fin2ToBool l)
  | .backLeaf b l     => .backLeaf b (fin2ToBool l)
  | .brS0Leaf i b l   => .brS0Leaf i b (fin2ToBool l)
  | .padLeaf x _ l    => .padLeaf x (fin2ToBool l)

private def vert4ToK2 {φ : Formula} : EmptyVert4 φ → EmptyVertK 2 φ
  | .inV i            => .inV i
  | .outV i           => .outV i
  | .linkV j          => .linkV j
  | .backV b          => .backV b
  | .brS0 i b         => .brS0 i b
  | .occU x           => .occU x ⟨0, by omega⟩
  | .occPad x         => .occPad x ⟨0, by omega⟩
  | .clauseW c d      => .clauseW c (boolToFin2 d)
  | .inLeaf i         => .inLeaf i ⟨0, by omega⟩
  | .outLeaf i        => .outLeaf i ⟨0, by omega⟩
  | .linkLeaf j l     => .linkLeaf j (boolToFin2 l)
  | .backLeaf b l     => .backLeaf b (boolToFin2 l)
  | .brS0Leaf i b l   => .brS0Leaf i b (boolToFin2 l)
  | .padLeaf x l      => .padLeaf x ⟨0, by omega⟩ (boolToFin2 l)

private theorem vertK2To4_left {φ : Formula} (v : EmptyVertK 2 φ) : vert4ToK2 (vertK2To4 v) = v := by
  cases v with
  | occU x r | occPad x r | inLeaf x r | outLeaf x r =>
    fin_cases r; rfl
  | clauseW c d | linkLeaf c d | backLeaf c d =>
    simp [vertK2To4, vert4ToK2, fin2ToBool_left]
  | brS0Leaf i b l =>
    simp [vertK2To4, vert4ToK2, fin2ToBool_left]
  | padLeaf x p l =>
    fin_cases p
    simp [vertK2To4, vert4ToK2, fin2ToBool_left]
  | _ => rfl

private theorem vertK2To4_right {φ : Formula} (v : EmptyVert4 φ) : vertK2To4 (vert4ToK2 v) = v := by
  cases v with
  | clauseW c d | linkLeaf c d | backLeaf c d | padLeaf c d =>
    simp [vertK2To4, vert4ToK2, fin2ToBool_right]
  | brS0Leaf i b l =>
    simp [vertK2To4, vert4ToK2, fin2ToBool_right]
  | _ => rfl

private theorem skelStepK2_iff {φ : Formula} {hvars : 0 < φ.numVars}
    (u v : EmptyVertK 2 φ) :
    skelStepK 2 φ hvars u v ↔
      Roommates.Convergence.WeakEmptyHardness.skelStepE φ hvars (vertK2To4 u) (vertK2To4 v) := by
  cases u with
  | inV i => cases v <;> simp [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
  | brS0 i b =>
    cases v with
    | outV j =>
      simp only [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
      split_ifs with h0
      · simp [h0, eq_comm]
      · simp [h0]
    | occU x r =>
      fin_cases r
      simp only [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
      split_ifs with h0
      · constructor
        · rintro ⟨rfl, rfl, hq, _⟩; exact absurd x.2.2.isLt (by omega)
        · intro h; cases h
      · constructor
        · rintro ⟨rfl, rfl, hq, _⟩
          congr 1
          rcases x with ⟨xi, xb, ⟨xq, hxq⟩⟩
          dsimp at hq
          subst hq; rfl
        · intro h
          injection h with hx
          subst hx
          exact ⟨rfl, rfl, rfl, trivial⟩
    | _ =>
      simp only [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
      split_ifs <;> simp
  | occU x r =>
    fin_cases r
    cases v with
    | occPad y p =>
      fin_cases p
      simp [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE, eq_comm]
    | occU y s =>
      fin_cases s
      simp [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
    | _ => simp [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
  | occPad x p =>
    fin_cases p
    rcases x with ⟨xi, xb, ⟨xq, hxq⟩⟩
    cases v with
    | occU y s =>
      fin_cases s
      simp only [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
      split_ifs with hlt
      · constructor
        · rintro ⟨h1, h2, h3, _⟩
          rcases y with ⟨yi, yb, ⟨yq, hyq⟩⟩
          dsimp at h1 h2 h3
          subst h1; subst h2; subst h3; rfl
        · intro h
          injection h with hy
          subst hy
          exact ⟨rfl, rfl, rfl, trivial⟩
      · constructor
        · rintro ⟨h1, h2, h3, _⟩
          rcases y with ⟨yi, yb, ⟨yq, hyq⟩⟩
          dsimp at h1 h2 h3
          subst h1; subst h2; omega
        · intro h; cases h
    | outV i =>
      simp only [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
      split_ifs with hlt
      · constructor
        · rintro ⟨_, h2⟩; omega
        · intro h; cases h
      · constructor
        · rintro ⟨h1, _⟩; exact h1.symm ▸ rfl
        · intro h; injection h with hi; subst hi; exact ⟨rfl, by omega⟩
    | _ =>
      simp only [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
      split_ifs <;> simp
  | outV i =>
    cases v with
    | linkV j =>
      simp only [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
      split_ifs with hlt
      · constructor
        · intro h; congr 1; exact Fin.ext h.symm
        · intro h; injection h with hj; exact (congrArg Fin.val hj).symm
      · constructor
        · intro h; omega
        · intro h; cases h
    | backV b =>
      simp only [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
      split_ifs with hlt
      · constructor
        · rintro ⟨h1, _⟩; omega
        · intro h; cases h
      · constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro h; injection h with hb; exact ⟨by omega, hb⟩
    | _ =>
      simp only [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
      split_ifs <;> simp
  | linkV j =>
    cases v <;> simp [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE, eq_comm]
  | backV b =>
    cases b <;> cases v with
    | backV b' => cases b' <;> simp [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
    | _ => simp [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]
  | _ => cases v <;> simp [skelStepK, vertK2To4, WeakEmptyHardness.skelStepE]

private theorem gadgetEdgeK2_iff {φ : Formula} (u v : EmptyVertK 2 φ) :
    gadgetEdgeK 2 φ u v ↔
      WeakEmptyHardness.gadgetEdgeE φ (vertK2To4 u) (vertK2To4 v) := by
  cases u with
  | occU x r =>
    fin_cases r
    cases v with
    | clauseW c d =>
      simp only [gadgetEdgeK, vertK2To4, WeakEmptyHardness.gadgetEdgeE, clauseAdjK, clauseOff]
      exact and_iff_left_of_imp (fun _ => Nat.mod_lt _ (by omega))
    | _ => simp [gadgetEdgeK, vertK2To4, WeakEmptyHardness.gadgetEdgeE]
  | occPad x p =>
    fin_cases p
    cases v with
    | padLeaf y q l =>
      fin_cases q
      simp [gadgetEdgeK, vertK2To4, WeakEmptyHardness.gadgetEdgeE]
    | _ => simp [gadgetEdgeK, vertK2To4, WeakEmptyHardness.gadgetEdgeE]
  | _ => cases v <;> simp [gadgetEdgeK, vertK2To4, WeakEmptyHardness.gadgetEdgeE]

/-- At `k = 2`, `emptyHardGraphK 2 φ hvars` is explicitly graph-isomorphic to
`emptyHardGraph4 φ hvars` (`Convergence.WeakEmptyHardness`). -/
def emptyHardGraphKTwoIso (φ : Formula) (hvars : 0 < φ.numVars) :
    emptyHardGraphK 2 φ hvars ≃g emptyHardGraph4 φ hvars where
  toFun := vertK2To4
  invFun := vert4ToK2
  left_inv := vertK2To4_left
  right_inv := vertK2To4_right
  map_rel_iff' {u v} := by
    change (emptyHardGraph4 φ hvars).Adj (vertK2To4 u) (vertK2To4 v) ↔
      (emptyHardGraphK 2 φ hvars).Adj u v
    simp only [emptyHardGraph4, emptyHardGraphK, WeakEmptyHardness.emptyAdj4, emptyAdjK,
      skelStepK2_iff, gadgetEdgeK2_iff]

/-! ### Predecessor and Successor Characterizations along the Skeleton -/

private theorem occIdx_ext {φ : Formula} {x y : OccIdx φ}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2.val = y.2.2.val) : x = y := by
  rcases x with ⟨xi, xb, ⟨xq, hxq⟩⟩
  rcases y with ⟨yi, yb, ⟨yq, hyq⟩⟩
  dsimp at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

private theorem occCount_eq {φ : Formula} {i₁ i₂ : Fin φ.numVars} {b₁ b₂ : Bool}
    (h1 : i₁ = i₂) (h2 : b₁ = b₂) : occCount φ i₁ b₁ = occCount φ i₂ b₂ := by
  subst h1; subst h2; rfl

/-- Unique predecessor of `inV i` along the skeleton. -/
def prevInK (k : ℕ) (φ : Formula) (i : Fin φ.numVars) : EmptyVertK k φ :=
  if h0 : i.val = 0 then .backV true else .linkV ⟨i.val - 1, by omega⟩

/-- Unique successor of `outV i` along the skeleton. -/
def nextOutK (k : ℕ) (φ : Formula) (i : Fin φ.numVars) : EmptyVertK k φ :=
  if hi : i.val + 1 < φ.numVars then .linkV ⟨i.val, by omega⟩ else .backV false

/-- Last internal vertex on branch `(i, b)` preceding `outV i`. -/
def branchEndK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    EmptyVertK k φ :=
  if h0 : occCount φ i b = 0 then .brS0 i b
  else
    let xLast : OccIdx φ := ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩
    if hp : (k - 1) % 2 = 1 then .occPad xLast ⟨0, by omega⟩
    else .occU xLast ⟨k - 2, by omega⟩

/-- Unique successor of `brS0 i b` along the skeleton. -/
def nextBrS0K (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    EmptyVertK k φ :=
  if h0 : occCount φ i b = 0 then .outV i
  else .occU ⟨i, b, ⟨0, Nat.pos_of_ne_zero h0⟩⟩ ⟨0, by omega⟩

/-- Skeleton vertex immediately following the final vertex of occurrence block `x`. -/
def nextAfterOccK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (x : OccIdx φ) : EmptyVertK k φ :=
  if hq : x.2.2.val + 1 < occCount φ x.1 x.2.1 then
    .occU ⟨x.1, x.2.1, ⟨x.2.2.val + 1, hq⟩⟩ ⟨0, by omega⟩
  else
    .outV x.1

/-- Unique predecessor of `occU x r` along the skeleton. -/
def prevOccUK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (x : OccIdx φ) (r : Fin (k - 1)) :
    EmptyVertK k φ :=
  if hr : 0 < r.val then .occU x ⟨r.val - 1, by omega⟩
  else if hq : x.2.2.val = 0 then .brS0 x.1 x.2.1
  else
    let xPrev : OccIdx φ := ⟨x.1, x.2.1, ⟨x.2.2.val - 1, by have := x.2.2.isLt; omega⟩⟩
    if hp : (k - 1) % 2 = 1 then .occPad xPrev ⟨0, by omega⟩
    else .occU xPrev ⟨k - 2, by omega⟩

/-- Unique successor of `occU x r` along the skeleton. -/
def nextOccUK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (x : OccIdx φ) (r : Fin (k - 1)) :
    EmptyVertK k φ :=
  if hr : r.val + 1 < k - 1 then .occU x ⟨r.val + 1, hr⟩
  else if hp : (k - 1) % 2 = 1 then .occPad x ⟨0, by omega⟩
  else nextAfterOccK k hk φ x

private theorem branchEndK_ne {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (i : Fin φ.numVars) :
    branchEndK k hk φ i false ≠ branchEndK k hk φ i true := by
  unfold branchEndK
  split_ifs <;> intro h <;> cases h

private theorem skelStepK_inV_right {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (v : EmptyVertK k φ) :
    skelStepK k φ hvars (.inV i) v ↔ v = .brS0 i false ∨ v = .brS0 i true := by
  cases v with
  | brS0 j b => cases b <;> simp [skelStepK, eq_comm]
  | _ => simp [skelStepK]

private theorem skelStepK_inV_left {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (v : EmptyVertK k φ) :
    skelStepK k φ hvars v (.inV i) ↔ v = prevInK k φ i := by
  unfold prevInK
  cases v with
  | backV b =>
    split_ifs with h0 <;> cases b <;> simp [skelStepK, h0]
  | linkV j =>
    split_ifs with h0
    · simp [skelStepK]; omega
    · simp only [skelStepK, EmptyVertK.linkV.injEq, Fin.ext_iff]; omega
  | _ => split_ifs <;> simp [skelStepK]

private theorem skelStepK_outV_right {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (v : EmptyVertK k φ) :
    skelStepK k φ hvars (.outV i) v ↔ v = nextOutK k φ i := by
  unfold nextOutK
  cases v with
  | linkV j =>
    split_ifs with hi
    · simp only [skelStepK, EmptyVertK.linkV.injEq, Fin.ext_iff]; omega
    · simp only [skelStepK, iff_false]; omega
  | backV b =>
    split_ifs with hi
    · simp only [skelStepK, iff_false]; omega
    · simp only [skelStepK, EmptyVertK.backV.injEq]
      have : i.val + 1 = φ.numVars := by omega
      simp [this]
  | _ => split_ifs <;> simp [skelStepK]

private theorem skelStepK_outV_left {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (v : EmptyVertK k φ) :
    skelStepK k φ hvars v (.outV i) ↔
      v = branchEndK k hk φ i false ∨ v = branchEndK k hk φ i true := by
  suffices h : skelStepK k φ hvars v (.outV i) ↔ ∃ b : Bool, v = branchEndK k hk φ i b by
    simpa [Bool.exists_bool] using h
  cases v with
  | brS0 j b =>
    simp only [skelStepK]
    constructor
    · rintro ⟨rfl, h0⟩
      refine ⟨b, ?_⟩
      simp [branchEndK, h0]
    · rintro ⟨b', hEq⟩
      dsimp only [branchEndK] at hEq
      split_ifs at hEq with h0
      · cases hEq; exact ⟨rfl, h0⟩
  | occU x r =>
    simp only [skelStepK]
    constructor
    · rintro ⟨hmod, hr, hi, hq⟩
      refine ⟨x.2.1, ?_⟩
      have hoc := occCount_eq hi (rfl : x.2.1 = x.2.1)
      have hne0 : occCount φ i x.2.1 ≠ 0 := by have := x.2.2.isLt; omega
      simp only [branchEndK, hne0, dite_false, show ¬ (k - 1) % 2 = 1 by omega, dite_false]
      congr 1
      · exact occIdx_ext hi rfl (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
    · rintro ⟨b', hEq⟩
      dsimp only [branchEndK] at hEq
      split_ifs at hEq with h0 hp
      cases hEq
      exact ⟨by omega, by dsimp; omega, rfl, by dsimp; omega⟩
  | occPad x p =>
    have hp1 : (k - 1) % 2 = 1 := by have := p.isLt; omega
    simp only [skelStepK]
    constructor
    · rintro ⟨hi, hq⟩
      refine ⟨x.2.1, ?_⟩
      have hoc := occCount_eq hi (rfl : x.2.1 = x.2.1)
      have hne0 : occCount φ i x.2.1 ≠ 0 := by have := x.2.2.isLt; omega
      simp only [branchEndK, hne0, dite_false, hp1, dite_true]
      congr 1
      · exact occIdx_ext hi rfl (by dsimp; omega)
      · exact Fin.ext (by have := p.isLt; dsimp; omega)
    · rintro ⟨b', hEq⟩
      dsimp only [branchEndK] at hEq
      split_ifs at hEq with h0
      cases hEq
      exact ⟨rfl, by dsimp; omega⟩
  | _ =>
    simp only [skelStepK, false_iff, not_exists]
    intro b' hEq
    dsimp only [branchEndK] at hEq
    split_ifs at hEq

private theorem skelStepK_linkV_right {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (j : Fin (φ.numVars - 1)) (v : EmptyVertK k φ) :
    skelStepK k φ hvars (.linkV j) v ↔ v = .inV ⟨j.val + 1, by omega⟩ := by
  cases v with
  | inV i => simp only [skelStepK, EmptyVertK.inV.injEq, Fin.ext_iff]; omega
  | _ => simp [skelStepK]

private theorem skelStepK_linkV_left {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (j : Fin (φ.numVars - 1)) (v : EmptyVertK k φ) :
    skelStepK k φ hvars v (.linkV j) ↔ v = .outV ⟨j.val, by omega⟩ := by
  cases v with
  | outV i => simp only [skelStepK, EmptyVertK.outV.injEq, Fin.ext_iff]
  | _ => simp [skelStepK]

private theorem skelStepK_backV_right {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (b : Bool) (v : EmptyVertK k φ) :
    skelStepK k φ hvars (.backV b) v ↔
      v = if b then .inV ⟨0, hvars⟩ else .backV true := by
  cases b <;> cases v with
  | backV b' => cases b' <;> simp [skelStepK]
  | inV i => simp [skelStepK, Fin.ext_iff]
  | _ => simp [skelStepK]

private theorem skelStepK_backV_left {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (b : Bool) (v : EmptyVertK k φ) :
    skelStepK k φ hvars v (.backV b) ↔
      v = if b then .backV false else .outV ⟨φ.numVars - 1, by omega⟩ := by
  cases b
  · cases v with
    | outV i =>
      simp [skelStepK, Fin.ext_iff]
      have := i.isLt
      omega
    | _ => simp [skelStepK]
  · cases v with
    | backV b' => cases b' <;> simp [skelStepK]
    | _ => simp [skelStepK]

private theorem skelStepK_brS0_right {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (b : Bool) (v : EmptyVertK k φ) :
    skelStepK k φ hvars (.brS0 i b) v ↔ v = nextBrS0K k hk φ i b := by
  unfold nextBrS0K
  cases v with
  | outV j =>
    split_ifs with h0 <;> simp [skelStepK, h0, eq_comm]
  | occU x r =>
    split_ifs with h0
    · simp only [skelStepK, iff_false]
      rintro ⟨h1, h2, _, _⟩
      have hlt := x.2.2.isLt
      have hoc := occCount_eq h1 h2
      omega
    · simp only [skelStepK, EmptyVertK.occU.injEq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨occIdx_ext h1 h2 h3, Fin.ext h4⟩
      · rintro ⟨hx, hr⟩
        exact ⟨congrArg Sigma.fst hx, congrArg (fun z : OccIdx φ => z.2.1) hx,
          congrArg (fun z : OccIdx φ => z.2.2.val) hx, congrArg Fin.val hr⟩
  | _ => split_ifs <;> simp [skelStepK]

private theorem skelStepK_brS0_left {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (b : Bool) (v : EmptyVertK k φ) :
    skelStepK k φ hvars v (.brS0 i b) ↔ v = .inV i := by
  cases v <;> simp [skelStepK]

private theorem skelStepK_occPad_right {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (x : OccIdx φ) (p : Fin ((k - 1) % 2)) (v : EmptyVertK k φ) :
    skelStepK k φ hvars (.occPad x p) v ↔ v = nextAfterOccK k hk φ x := by
  unfold nextAfterOccK
  cases v with
  | occU y s =>
    split_ifs with hq
    · simp only [skelStepK, EmptyVertK.occU.injEq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨occIdx_ext h1.symm h2.symm h3.symm, Fin.ext h4⟩
      · rintro ⟨hy, hs⟩
        exact ⟨(congrArg Sigma.fst hy).symm, (congrArg (fun z : OccIdx φ => z.2.1) hy).symm,
          (congrArg (fun z : OccIdx φ => z.2.2.val) hy).symm, congrArg Fin.val hs⟩
    · simp only [skelStepK, iff_false]
      rintro ⟨h1, h2, h3, _⟩
      have hlt := y.2.2.isLt
      have hoc := occCount_eq h1 h2
      omega
  | outV i =>
    split_ifs with hq
    · simp only [skelStepK, iff_false]; rintro ⟨_, h2⟩; omega
    · simp only [skelStepK, EmptyVertK.outV.injEq]
      have hxlt := x.2.2.isLt
      constructor
      · rintro ⟨h1, _⟩; exact h1.symm
      · intro hi; exact ⟨hi.symm, by omega⟩
  | _ => split_ifs <;> simp [skelStepK]

private theorem skelStepK_occPad_left {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (x : OccIdx φ) (p : Fin ((k - 1) % 2)) (v : EmptyVertK k φ) :
    skelStepK k φ hvars v (.occPad x p) ↔ v = .occU x ⟨k - 2, by omega⟩ := by
  cases v with
  | occU y r =>
    simp only [skelStepK, EmptyVertK.occU.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨rfl, hr⟩; exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, hr⟩; exact ⟨rfl, by omega⟩
  | _ => simp [skelStepK]

private theorem skelStepK_occU_right {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (x : OccIdx φ) (r : Fin (k - 1)) (v : EmptyVertK k φ) :
    skelStepK k φ hvars (.occU x r) v ↔ v = nextOccUK k hk φ x r := by
  unfold nextOccUK nextAfterOccK
  have hrl := r.isLt
  have hxl := x.2.2.isLt
  cases v with
  | occU y s =>
    split_ifs with hr hp hq
    · simp only [skelStepK, EmptyVertK.occU.injEq]
      constructor
      · rintro (⟨hy, hs⟩ | ⟨_, hlast, _⟩)
        · exact ⟨hy.symm, Fin.ext hs.symm⟩
        · omega
      · rintro ⟨hy, hs⟩
        exact Or.inl ⟨hy.symm, (congrArg Fin.val hs).symm⟩
    · simp only [skelStepK, iff_false]
      rintro (⟨_, hs⟩ | ⟨hmod, _⟩)
      · have := s.isLt; omega
      · omega
    · simp only [skelStepK, EmptyVertK.occU.injEq]
      constructor
      · rintro (⟨_, hs⟩ | ⟨_, _, h1, h2, h3, h4⟩)
        · have := s.isLt; omega
        · exact ⟨occIdx_ext h1.symm h2.symm h3.symm, Fin.ext h4⟩
      · rintro ⟨hy, hs⟩
        exact Or.inr ⟨by omega, by omega, (congrArg Sigma.fst hy).symm,
          (congrArg (fun z : OccIdx φ => z.2.1) hy).symm,
          (congrArg (fun z : OccIdx φ => z.2.2.val) hy).symm, congrArg Fin.val hs⟩
    · simp only [skelStepK, iff_false]
      rintro (⟨_, hs⟩ | ⟨_, _, h1, h2, h3, _⟩)
      · have := s.isLt; omega
      · have hlt := y.2.2.isLt
        have hoc := occCount_eq h1 h2
        omega
  | occPad y p =>
    split_ifs with hr hp hq
    · simp only [skelStepK, iff_false]; rintro ⟨_, hlast⟩; omega
    · simp only [skelStepK, EmptyVertK.occPad.injEq]
      constructor
      · rintro ⟨hy, _⟩; exact ⟨hy.symm, Fin.ext (by have := p.isLt; omega)⟩
      · rintro ⟨hy, _⟩; exact ⟨hy.symm, by omega⟩
    · have := p.isLt; omega
    · have := p.isLt; omega
  | outV i =>
    split_ifs with hr hp hq
    · simp only [skelStepK, iff_false]; rintro ⟨_, hlast, _⟩; omega
    · simp only [skelStepK, iff_false]; rintro ⟨hmod, _⟩; omega
    · simp only [skelStepK, iff_false]; rintro ⟨_, _, _, h3⟩; omega
    · simp only [skelStepK, EmptyVertK.outV.injEq]
      constructor
      · rintro ⟨_, _, h1, _⟩; exact h1.symm
      · intro hi; exact ⟨by omega, by omega, hi.symm, by omega⟩
  | _ => split_ifs <;> simp [skelStepK]

private theorem skelStepK_occU_left {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (x : OccIdx φ) (r : Fin (k - 1)) (v : EmptyVertK k φ) :
    skelStepK k φ hvars v (.occU x r) ↔ v = prevOccUK k hk φ x r := by
  unfold prevOccUK
  have hrl := r.isLt
  have hxl := x.2.2.isLt
  cases v with
  | brS0 i b =>
    split_ifs with hr hq hp
    · simp only [skelStepK, iff_false]; rintro ⟨_, _, _, hr0⟩; omega
    · simp only [skelStepK, EmptyVertK.brS0.injEq]
      constructor
      · rintro ⟨h1, h2, _, _⟩; exact ⟨h1.symm, h2.symm⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, hq, by omega⟩
    · simp only [skelStepK, iff_false]; rintro ⟨_, _, hq0, _⟩; omega
    · simp only [skelStepK, iff_false]; rintro ⟨_, _, hq0, _⟩; omega
  | occPad y p =>
    split_ifs with hr hq hp
    · simp only [skelStepK, iff_false]; rintro ⟨_, _, _, hr0⟩; omega
    · simp only [skelStepK, iff_false]; rintro ⟨_, _, h3, _⟩; omega
    · simp only [skelStepK, EmptyVertK.occPad.injEq]
      constructor
      · rintro ⟨h1, h2, h3, _⟩
        exact ⟨occIdx_ext h1 h2 (by dsimp; omega), Fin.ext (by have := p.isLt; dsimp; omega)⟩
      · rintro ⟨rfl, _⟩
        exact ⟨rfl, rfl, by dsimp; omega, by omega⟩
    · have := p.isLt; omega
  | occU y s =>
    split_ifs with hr hq hp
    · simp only [skelStepK, EmptyVertK.occU.injEq]
      constructor
      · rintro (⟨hy, hs⟩ | ⟨_, _, _, _, _, hr0⟩)
        · exact ⟨hy, Fin.ext (by dsimp; omega)⟩
        · omega
      · rintro ⟨hy, hs⟩
        exact Or.inl ⟨hy, by have := congrArg Fin.val hs; dsimp at this; omega⟩
    · simp only [skelStepK, iff_false]
      rintro (⟨_, hs⟩ | ⟨_, _, _, _, h3, _⟩) <;> omega
    · simp only [skelStepK, iff_false]
      rintro (⟨_, hs⟩ | ⟨hmod, _⟩) <;> omega
    · simp only [skelStepK, EmptyVertK.occU.injEq]
      constructor
      · rintro (⟨_, hs⟩ | ⟨_, hs, h1, h2, h3, _⟩)
        · omega
        · exact ⟨occIdx_ext h1 h2 (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      · rintro ⟨rfl, rfl⟩
        exact Or.inr ⟨by omega, by dsimp; omega, rfl, rfl, by dsimp; omega, by omega⟩
  | _ => split_ifs <;> simp [skelStepK]

/-! ### Exact Vertex Degrees and Threshold Characterizations -/

private theorem prevOccUK_ne_nextOccUK {k : ℕ} (hk : 2 ≤ k) {φ : Formula}
    (x : OccIdx φ) (r : Fin (k - 1)) :
    prevOccUK k hk φ x r ≠ nextOccUK k hk φ x r := by
  dsimp only [prevOccUK, nextOccUK, nextAfterOccK]
  have hrl := r.isLt
  have hxl := x.2.2.isLt
  intro h
  split_ifs at h
  all_goals
    first
    | exact EmptyVertK.noConfusion h
    | (injection h with hx hr
       first
       | (have hrv := congrArg Fin.val hr; dsimp at hrv; omega)
       | (have hqv := congrArg (fun z : OccIdx φ => z.2.2.val) hx; dsimp at hqv; omega))

private theorem prevInK_isSkel {k : ℕ} {φ : Formula} (i : Fin φ.numVars) :
    isSkelK (prevInK k φ i) = true := by
  unfold prevInK; split_ifs <;> rfl

private theorem nextOutK_isSkel {k : ℕ} {φ : Formula} (i : Fin φ.numVars) :
    isSkelK (nextOutK k φ i) = true := by
  unfold nextOutK; split_ifs <;> rfl

private theorem branchEndK_isSkel {k : ℕ} (hk : 2 ≤ k) {φ : Formula}
    (i : Fin φ.numVars) (b : Bool) : isSkelK (branchEndK k hk φ i b) = true := by
  unfold branchEndK; split_ifs <;> rfl

private theorem nextBrS0K_isSkel {k : ℕ} (hk : 2 ≤ k) {φ : Formula}
    (i : Fin φ.numVars) (b : Bool) : isSkelK (nextBrS0K k hk φ i b) = true := by
  unfold nextBrS0K; split_ifs <;> rfl

private theorem nextAfterOccK_isSkel {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (x : OccIdx φ) :
    isSkelK (nextAfterOccK k hk φ x) = true := by
  unfold nextAfterOccK; split_ifs <;> rfl

private theorem prevOccUK_isSkel {k : ℕ} (hk : 2 ≤ k) {φ : Formula}
    (x : OccIdx φ) (r : Fin (k - 1)) : isSkelK (prevOccUK k hk φ x r) = true := by
  unfold prevOccUK; split_ifs <;> rfl

private theorem nextOccUK_isSkel {k : ℕ} (hk : 2 ≤ k) {φ : Formula}
    (x : OccIdx φ) (r : Fin (k - 1)) : isSkelK (nextOccUK k hk φ x r) = true := by
  unfold nextOccUK nextAfterOccK; split_ifs <;> rfl

private theorem degreeK_inV {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) :
    (emptyHardGraphK k φ hvars).degree (.inV i) = 2 * k := by
  let S : Finset (EmptyVertK k φ) := {prevInK k φ i, .brS0 i false, .brS0 i true}
  let L : Finset (EmptyVertK k φ) := Finset.univ.image (fun l : Fin (2 * k - 3) => .inLeaf i l)
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.inV i) = S ∪ L := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK,
      skelStepK_inV_right, skelStepK_inV_left, Finset.mem_union, S, L,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ((rfl | rfl) | rfl | hg | hg)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inl rfl)
      · cases v with
        | inLeaf j l => simp only [gadgetEdgeK] at hg; subst hg; exact Or.inr ⟨l, rfl⟩
        | _ => simp [gadgetEdgeK] at hg
      · cases v <;> simp [gadgetEdgeK] at hg
    · rintro ((rfl | rfl | rfl) | ⟨l, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    rcases hv2 with ⟨l, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with h | h | h
    · have := prevInK_isSkel (k := k) i; rw [← h] at this; cases this
    · cases h
    · cases h
  have hS : S.card = 3 := by
    have h1 : prevInK k φ i ≠ .brS0 i false := by unfold prevInK; split_ifs <;> intro h <;> cases h
    have h2 : prevInK k φ i ≠ .brS0 i true := by unfold prevInK; split_ifs <;> intro h <;> cases h
    have h3 : (.brS0 i false : EmptyVertK k φ) ≠ .brS0 i true := by intro h; cases h
    simp [S, h1, h2, h3]
  have hL : L.card = 2 * k - 3 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint hdisj, hS, hL]
  omega

private theorem degreeK_outV {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) :
    (emptyHardGraphK k φ hvars).degree (.outV i) = 2 * k := by
  let S : Finset (EmptyVertK k φ) :=
    {nextOutK k φ i, branchEndK k hk φ i false, branchEndK k hk φ i true}
  let L : Finset (EmptyVertK k φ) := Finset.univ.image (fun l : Fin (2 * k - 3) => .outLeaf i l)
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.outV i) = S ∪ L := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK,
      skelStepK_outV_right, skelStepK_outV_left hk, Finset.mem_union, S, L,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | (rfl | rfl) | hg | hg)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · cases v with
        | outLeaf j l => simp only [gadgetEdgeK] at hg; subst hg; exact Or.inr ⟨l, rfl⟩
        | _ => simp [gadgetEdgeK] at hg
      · cases v <;> simp [gadgetEdgeK] at hg
    · rintro ((rfl | rfl | rfl) | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    rcases hv2 with ⟨l, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with h | h | h
    · have := nextOutK_isSkel (k := k) i; rw [← h] at this; cases this
    · have := branchEndK_isSkel hk i false; rw [← h] at this; cases this
    · have := branchEndK_isSkel hk i true; rw [← h] at this; cases this
  have hS : S.card = 3 := by
    have h1 : nextOutK k φ i ≠ branchEndK k hk φ i false := by
      unfold nextOutK branchEndK; split_ifs <;> intro h <;> cases h
    have h2 : nextOutK k φ i ≠ branchEndK k hk φ i true := by
      unfold nextOutK branchEndK; split_ifs <;> intro h <;> cases h
    have h3 := branchEndK_ne hk i
    simp [S, h1, h2, h3]
  have hL : L.card = 2 * k - 3 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint hdisj, hS, hL]
  omega

private theorem degreeK_linkV {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (j : Fin (φ.numVars - 1)) :
    (emptyHardGraphK k φ hvars).degree (.linkV j) = 2 * k := by
  let S : Finset (EmptyVertK k φ) := {.inV ⟨j.val + 1, by omega⟩, .outV ⟨j.val, by omega⟩}
  let L : Finset (EmptyVertK k φ) := Finset.univ.image (fun l : Fin (2 * k - 2) => .linkLeaf j l)
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.linkV j) = S ∪ L := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK,
      skelStepK_linkV_right, skelStepK_linkV_left, Finset.mem_union, S, L,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | hg | hg)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · cases v with
        | linkLeaf j' l => simp only [gadgetEdgeK] at hg; subst hg; exact Or.inr ⟨l, rfl⟩
        | _ => simp [gadgetEdgeK] at hg
      · cases v <;> simp [gadgetEdgeK] at hg
    · rintro ((rfl | rfl) | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    rcases hv2 with ⟨l, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with h | h <;> cases h
  have hS : S.card = 2 := by
    have hne : (EmptyVertK.inV ⟨j.val + 1, by omega⟩ : EmptyVertK k φ) ≠ .outV ⟨j.val, by omega⟩ :=
      by intro h; cases h
    simp [S, hne]
  have hL : L.card = 2 * k - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint hdisj, hS, hL]
  omega

private theorem degreeK_backV {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (b : Bool) :
    (emptyHardGraphK k φ hvars).degree (.backV b) = 2 * k := by
  let s1 : EmptyVertK k φ := if b then .inV ⟨0, hvars⟩ else .backV true
  let s2 : EmptyVertK k φ := if b then .backV false else .outV ⟨φ.numVars - 1, by omega⟩
  let S : Finset (EmptyVertK k φ) := {s1, s2}
  let L : Finset (EmptyVertK k φ) := Finset.univ.image (fun l : Fin (2 * k - 2) => .backLeaf b l)
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.backV b) = S ∪ L := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK,
      skelStepK_backV_right, skelStepK_backV_left, Finset.mem_union, S, L, s1, s2,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | hg | hg)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · cases v with
        | backLeaf b' l => simp only [gadgetEdgeK] at hg; subst hg; exact Or.inr ⟨l, rfl⟩
        | _ => simp [gadgetEdgeK] at hg
      · cases v <;> simp [gadgetEdgeK] at hg
    · rintro ((rfl | rfl) | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    rcases hv2 with ⟨l, rfl⟩
    simp only [S, s1, s2, Finset.mem_insert, Finset.mem_singleton] at hv1
    cases b <;> rcases hv1 with h | h <;> cases h
  have hS : S.card = 2 := by
    have hne : s1 ≠ s2 := by cases b <;> dsimp [s1, s2] <;> intro h <;> cases h
    simp [S, hne]
  have hL : L.card = 2 * k - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint hdisj, hS, hL]
  omega

private theorem degreeK_brS0 {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (b : Bool) :
    (emptyHardGraphK k φ hvars).degree (.brS0 i b) = 2 * k := by
  let S : Finset (EmptyVertK k φ) := {nextBrS0K k hk φ i b, .inV i}
  let L : Finset (EmptyVertK k φ) := Finset.univ.image (fun l : Fin (2 * k - 2) => .brS0Leaf i b l)
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.brS0 i b) = S ∪ L := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK,
      skelStepK_brS0_right hk, skelStepK_brS0_left, Finset.mem_union, S, L,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | hg | hg)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · cases v with
        | brS0Leaf j b' l =>
          simp only [gadgetEdgeK] at hg
          rcases hg with ⟨rfl, rfl⟩
          exact Or.inr ⟨l, rfl⟩
        | _ => simp [gadgetEdgeK] at hg
      · cases v <;> simp [gadgetEdgeK] at hg
    · rintro ((rfl | rfl) | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    rcases hv2 with ⟨l, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with h | h
    · have := nextBrS0K_isSkel hk i b; rw [← h] at this; cases this
    · cases h
  have hS : S.card = 2 := by
    have hne : nextBrS0K k hk φ i b ≠ .inV i := by unfold nextBrS0K; split_ifs <;> intro h <;> cases h
    simp [S, hne]
  have hL : L.card = 2 * k - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint hdisj, hS, hL]
  omega

private theorem degreeK_occPad {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (x : OccIdx φ) (p : Fin ((k - 1) % 2)) :
    (emptyHardGraphK k φ hvars).degree (.occPad x p) = 2 * k := by
  let S : Finset (EmptyVertK k φ) := {nextAfterOccK k hk φ x, .occU x ⟨k - 2, by omega⟩}
  let L : Finset (EmptyVertK k φ) := Finset.univ.image (fun l : Fin (2 * k - 2) => .padLeaf x p l)
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.occPad x p) = S ∪ L := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK,
      skelStepK_occPad_right hk, skelStepK_occPad_left hk, Finset.mem_union, S, L,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | hg | hg)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · cases v with
        | padLeaf y q l =>
          simp only [gadgetEdgeK] at hg
          rcases hg with ⟨rfl, rfl⟩
          exact Or.inr ⟨l, rfl⟩
        | _ => simp [gadgetEdgeK] at hg
      · cases v <;> simp [gadgetEdgeK] at hg
    · rintro ((rfl | rfl) | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    rcases hv2 with ⟨l, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with h | h
    · have := nextAfterOccK_isSkel hk x; rw [← h] at this; cases this
    · cases h
  have hS : S.card = 2 := by
    have hne : nextAfterOccK k hk φ x ≠ .occU x ⟨k - 2, by omega⟩ := by
      unfold nextAfterOccK
      split_ifs with hq
      · intro h
        injection h with hx _
        have h3 := congrArg (fun z : OccIdx φ => z.2.2.val) hx
        dsimp at h3; omega
      · intro h; cases h
    simp [S, hne]
  have hL : L.card = 2 * k - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint hdisj, hS, hL]
  omega

private theorem degreeK_occU {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (x : OccIdx φ) (r : Fin (k - 1)) :
    (emptyHardGraphK k φ hvars).degree (.occU x r) = 2 * k := by
  let S : Finset (EmptyVertK k φ) := {nextOccUK k hk φ x r, prevOccUK k hk φ x r}
  let C : Finset (EmptyVertK k φ) :=
    (Finset.univ.filter fun d : Fin (3 * k - 4) => clauseAdjK k (occPair φ x).2 r d).image
      (fun d => .clauseW (occPair φ x).1 d)
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.occU x r) = S ∪ C := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK,
      skelStepK_occU_right hk, skelStepK_occU_left hk, Finset.mem_union, S, C,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | hg | hg)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · cases v with
        | clauseW c d =>
          simp only [gadgetEdgeK] at hg
          rcases hg with ⟨hc, hadj⟩
          exact Or.inr ⟨d, hadj, by rw [hc]⟩
        | _ => simp [gadgetEdgeK] at hg
      · cases v <;> simp [gadgetEdgeK] at hg
    · rintro ((rfl | rfl) | ⟨d, hadj, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hadj⟩))
  have hdisj : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv2
    rcases hv2 with ⟨d, _, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with h | h
    · have := nextOccUK_isSkel hk x r; rw [← h] at this; cases this
    · have := prevOccUK_isSkel hk x r; rw [← h] at this; cases this
  have hS : S.card = 2 := by
    have hne : nextOccUK k hk φ x r ≠ prevOccUK k hk φ x r := (prevOccUK_ne_nextOccUK hk x r).symm
    simp [S, hne]
  have hC : C.card = 2 * k - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    exact card_clauseAdjK_right k hk (occPair φ x).2 r
  rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint hdisj, hS, hC]
  omega

private theorem degreeK_clauseW {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (c : Fin φ.clauses.length) (d : Fin (3 * k - 4)) :
    (emptyHardGraphK k φ hvars).degree (.clauseW c d) =
      if d.val < 2 * k - 2 then 2 * k - 1 else 2 * k - 2 := by
  let U : Finset (EmptyVertK k φ) :=
    (Finset.univ.filter fun u : Fin 3 × Fin (k - 1) => clauseAdjK k u.1 u.2 d).image
      (fun u => .occU (occIdxOf φ c u.1) u.2)
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.clauseW c d) = U := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK, U,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hs | hs | hg | hg)
      · cases v <;> simp [skelStepK] at hs
      · cases v <;> simp [skelStepK] at hs
      · cases v <;> simp [gadgetEdgeK] at hg
      · cases v with
        | occU x r =>
          simp only [gadgetEdgeK] at hg
          rcases hg with ⟨hc, hadj⟩
          refine ⟨((occPair φ x).2, r), hadj, ?_⟩
          congr 1
          have hpair : occPair φ x = (c, (occPair φ x).2) := Prod.ext hc rfl
          calc occIdxOf φ c (occPair φ x).2
              = occIdxOf φ (occPair φ x).1 (occPair φ x).2 := by rw [hc]
            _ = x := occIdxOf_occPair φ x
        | _ => simp [gadgetEdgeK] at hg
    · rintro ⟨⟨j, r⟩, hadj, rfl⟩
      exact Or.inr (Or.inr (Or.inr (by simp [gadgetEdgeK, occPair_occIdxOf, hadj])))
  rw [SimpleGraph.degree, hnb, Finset.card_image_of_injective]
  · exact card_clauseAdjK_left k hk d
  · intro u1 u2 h
    injection h with hx hr
    have hp := congrArg (occPair φ) hx
    simp only [occPair_occIdxOf] at hp
    exact Prod.ext (congrArg Prod.snd hp) hr

private theorem degreeK_inLeaf {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (l : Fin (2 * k - 3)) :
    (emptyHardGraphK k φ hvars).degree (.inLeaf i l) = 1 := by
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.inLeaf i l) = {.inV i} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK, Finset.mem_singleton]
    cases v <;> simp [skelStepK, gadgetEdgeK, eq_comm]
  rw [SimpleGraph.degree, hnb]; simp

private theorem degreeK_outLeaf {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (l : Fin (2 * k - 3)) :
    (emptyHardGraphK k φ hvars).degree (.outLeaf i l) = 1 := by
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.outLeaf i l) = {.outV i} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK, Finset.mem_singleton]
    cases v <;> simp [skelStepK, gadgetEdgeK, eq_comm]
  rw [SimpleGraph.degree, hnb]; simp

private theorem degreeK_linkLeaf {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (j : Fin (φ.numVars - 1)) (l : Fin (2 * k - 2)) :
    (emptyHardGraphK k φ hvars).degree (.linkLeaf j l) = 1 := by
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.linkLeaf j l) = {.linkV j} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK, Finset.mem_singleton]
    cases v <;> simp [skelStepK, gadgetEdgeK, eq_comm]
  rw [SimpleGraph.degree, hnb]; simp

private theorem degreeK_backLeaf {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (b : Bool) (l : Fin (2 * k - 2)) :
    (emptyHardGraphK k φ hvars).degree (.backLeaf b l) = 1 := by
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.backLeaf b l) = {.backV b} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK, Finset.mem_singleton]
    cases v <;> simp [skelStepK, gadgetEdgeK, eq_comm]
  rw [SimpleGraph.degree, hnb]; simp

private theorem degreeK_brS0Leaf {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (b : Bool) (l : Fin (2 * k - 2)) :
    (emptyHardGraphK k φ hvars).degree (.brS0Leaf i b l) = 1 := by
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.brS0Leaf i b l) = {.brS0 i b} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK, Finset.mem_singleton]
    cases v <;> simp [skelStepK, gadgetEdgeK, eq_comm]
  rw [SimpleGraph.degree, hnb]; simp

private theorem degreeK_padLeaf {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    (x : OccIdx φ) (p : Fin ((k - 1) % 2)) (l : Fin (2 * k - 2)) :
    (emptyHardGraphK k φ hvars).degree (.padLeaf x p l) = 1 := by
  have hnb : (emptyHardGraphK k φ hvars).neighborFinset (.padLeaf x p l) = {.occPad x p} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, emptyHardGraphK, emptyAdjK, Finset.mem_singleton]
    cases v <;> simp [skelStepK, gadgetEdgeK, eq_comm]
  rw [SimpleGraph.degree, hnb]; simp

/-- Maximum degree of `emptyHardGraphK k φ hvars` is at most `2 * k` (exact on skeleton vertices). -/
theorem emptyHardGraphK_degree_le (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (v : EmptyVertK k φ) :
    (emptyHardGraphK k φ hvars).degree v ≤ 2 * k := by
  cases v with
  | inV i => rw [degreeK_inV hk]
  | outV i => rw [degreeK_outV hk]
  | linkV j => rw [degreeK_linkV hk]
  | backV b => rw [degreeK_backV hk]
  | brS0 i b => rw [degreeK_brS0 hk]
  | occU x r => rw [degreeK_occU hk]
  | occPad x p => rw [degreeK_occPad hk]
  | clauseW c d => rw [degreeK_clauseW hk]; split_ifs <;> omega
  | inLeaf i l => rw [degreeK_inLeaf]; omega
  | outLeaf i l => rw [degreeK_outLeaf]; omega
  | linkLeaf j l => rw [degreeK_linkLeaf]; omega
  | backLeaf b l => rw [degreeK_backLeaf]; omega
  | brS0Leaf i b l => rw [degreeK_brS0Leaf]; omega
  | padLeaf x p l => rw [degreeK_padLeaf]; omega

/-- Exact attainment of the maximum degree `2 * k` at `backV b` (e.g. `backV false`). -/
theorem emptyHardGraphK_degree_backV (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (b : Bool) :
    (emptyHardGraphK k φ hvars).degree (.backV b) = 2 * k :=
  degreeK_backV hk b

/-- Corollary: `emptyHardGraphK k φ hvars` has every degree strictly below `3 * k`, discharging
the degree hypothesis of the public `WeakExact` and `WeakEmptyExact` `< 3 * k` bridge theorems. -/
theorem emptyHardGraphK_degree_lt_three_mul (k : ℕ) (hk : 2 ≤ k) (φ : Formula)
    (hvars : 0 < φ.numVars) (v : EmptyVertK k φ) :
    (emptyHardGraphK k φ hvars).degree v < 3 * k := by
  have h := emptyHardGraphK_degree_le k hk φ hvars v
  omega

/-- The heavy vertices (`deg ≥ 2 * k`) are precisely the skeleton vertices. -/
theorem two_mul_le_degreeK_iff (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (v : EmptyVertK k φ) :
    2 * k ≤ (emptyHardGraphK k φ hvars).degree v ↔ isSkelK v = true := by
  cases v with
  | inV i => simp [degreeK_inV hk, isSkelK]
  | outV i => simp [degreeK_outV hk, isSkelK]
  | linkV j => simp [degreeK_linkV hk, isSkelK]
  | backV b => simp [degreeK_backV hk, isSkelK]
  | brS0 i b => simp [degreeK_brS0 hk, isSkelK]
  | occU x r => simp [degreeK_occU hk, isSkelK]
  | occPad x p => simp [degreeK_occPad hk, isSkelK]
  | clauseW c d => rw [degreeK_clauseW hk]; simp only [isSkelK, Bool.false_eq_true, iff_false]; split_ifs <;> omega
  | inLeaf i l => rw [degreeK_inLeaf]; simp only [isSkelK, Bool.false_eq_true, iff_false]; omega
  | outLeaf i l => rw [degreeK_outLeaf]; simp only [isSkelK, Bool.false_eq_true, iff_false]; omega
  | linkLeaf j l => rw [degreeK_linkLeaf]; simp only [isSkelK, Bool.false_eq_true, iff_false]; omega
  | backLeaf b l => rw [degreeK_backLeaf]; simp only [isSkelK, Bool.false_eq_true, iff_false]; omega
  | brS0Leaf i b l => rw [degreeK_brS0Leaf]; simp only [isSkelK, Bool.false_eq_true, iff_false]; omega
  | padLeaf x p l => rw [degreeK_padLeaf]; simp only [isSkelK, Bool.false_eq_true, iff_false]; omega

/-- The alive vertices (`deg ≥ k`) are precisely the skeleton and clause vertices. -/
theorem k_le_degreeK_iff (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (v : EmptyVertK k φ) :
    k ≤ (emptyHardGraphK k φ hvars).degree v ↔ isSkelK v = true ∨ isClauseWK v = true := by
  cases v with
  | inV i => simp [degreeK_inV hk, isSkelK]; omega
  | outV i => simp [degreeK_outV hk, isSkelK]; omega
  | linkV j => simp [degreeK_linkV hk, isSkelK]; omega
  | backV b => simp [degreeK_backV hk, isSkelK]; omega
  | brS0 i b => simp [degreeK_brS0 hk, isSkelK]; omega
  | occU x r => simp [degreeK_occU hk, isSkelK]; omega
  | occPad x p => simp [degreeK_occPad hk, isSkelK]; omega
  | clauseW c d => rw [degreeK_clauseW hk]; simp only [isSkelK, isClauseWK, or_true, iff_true]; split_ifs <;> omega
  | inLeaf i l => rw [degreeK_inLeaf]; simp only [isSkelK, isClauseWK, Bool.false_eq_true, or_self, iff_false]; omega
  | outLeaf i l => rw [degreeK_outLeaf]; simp only [isSkelK, isClauseWK, Bool.false_eq_true, or_self, iff_false]; omega
  | linkLeaf j l => rw [degreeK_linkLeaf]; simp only [isSkelK, isClauseWK, Bool.false_eq_true, or_self, iff_false]; omega
  | backLeaf b l => rw [degreeK_backLeaf]; simp only [isSkelK, isClauseWK, Bool.false_eq_true, or_self, iff_false]; omega
  | brS0Leaf i b l => rw [degreeK_brS0Leaf]; simp only [isSkelK, isClauseWK, Bool.false_eq_true, or_self, iff_false]; omega
  | padLeaf x p l => rw [degreeK_padLeaf]; simp only [isSkelK, isClauseWK, Bool.false_eq_true, or_self, iff_false]; omega

/-! ## Section 3: Forward Direction (`φ.Satisfiable → CutCoverEmptyOddCycle`) -/

/-- Vertices selected for the assignment odd cycle `C_α`: variable `i` traverses branch `α i`
(the branch carrying occurrences of literals falsified by `α`). -/
private def onCycK {k : ℕ} {φ : Formula} (α : Fin φ.numVars → Bool) : EmptyVertK k φ → Prop
  | .inV _      => True
  | .outV _     => True
  | .linkV _    => True
  | .backV _    => True
  | .brS0 i b   => b = α i
  | .occU x _   => x.2.1 = α x.1
  | .occPad x _ => x.2.1 = α x.1
  | _           => False

private theorem onCycK_isSkel {k : ℕ} {φ : Formula} {α : Fin φ.numVars → Bool}
    {u : EmptyVertK k φ} (hu : onCycK α u) : isSkelK u = true := by
  cases u <;> simp [onCycK, isSkelK] at hu ⊢

/-- Successor along the selected cycle `C_α`. -/
private def nextOnCycK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) : EmptyVertK k φ → EmptyVertK k φ
  | .inV i      => .brS0 i (α i)
  | .outV i     => nextOutK k φ i
  | .linkV j    => .inV ⟨j.val + 1, by omega⟩
  | .backV b    => if b then .inV ⟨0, hvars⟩ else .backV true
  | .brS0 i b   => nextBrS0K k hk φ i b
  | .occU x r   => nextOccUK k hk φ x r
  | .occPad x _ => nextAfterOccK k hk φ x
  | _           => .backV false

private theorem skelStepK_nextOnCycK {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (α : Fin φ.numVars → Bool) {u : EmptyVertK k φ} (hu : onCycK α u) :
    skelStepK k φ hvars u (nextOnCycK k hk φ hvars α u) := by
  cases u with
  | inV i => simp [nextOnCycK, skelStepK]
  | outV i => exact (skelStepK_outV_right i _).mpr rfl
  | linkV j => exact (skelStepK_linkV_right j _).mpr rfl
  | backV b => exact (skelStepK_backV_right b _).mpr rfl
  | brS0 i b => exact (skelStepK_brS0_right hk i b _).mpr rfl
  | occU x r => exact (skelStepK_occU_right hk x r _).mpr rfl
  | occPad x p => exact (skelStepK_occPad_right hk x p _).mpr rfl
  | _ => simp [onCycK] at hu

private theorem skelStepK_eq_nextOnCycK {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    {α : Fin φ.numVars → Bool} {u v : EmptyVertK k φ}
    (hu : onCycK α u) (hv : onCycK α v) (hs : skelStepK k φ hvars u v) :
    v = nextOnCycK k hk φ hvars α u := by
  cases u with
  | inV i =>
    rcases (skelStepK_inV_right i v).mp hs with rfl | rfl <;>
    · simp only [onCycK] at hv
      simp [nextOnCycK, hv]
  | outV i => exact (skelStepK_outV_right i v).mp hs
  | linkV j => exact (skelStepK_linkV_right j v).mp hs
  | backV b => exact (skelStepK_backV_right b v).mp hs
  | brS0 i b => exact (skelStepK_brS0_right hk i b v).mp hs
  | occU x r => exact (skelStepK_occU_right hk x r v).mp hs
  | occPad x p => exact (skelStepK_occPad_right hk x p v).mp hs
  | _ => simp [onCycK] at hu

private theorem onCycK_adj_iff_step {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    {α : Fin φ.numVars → Bool} {u v : EmptyVertK k φ}
    (hu : onCycK α u) (hv : onCycK α v) :
    (emptyHardGraphK k φ hvars).Adj u v ↔
      v = nextOnCycK k hk φ hvars α u ∨ u = nextOnCycK k hk φ hvars α v := by
  constructor
  · rintro (hs | hs | hg | hg)
    · exact Or.inl (skelStepK_eq_nextOnCycK hk hu hv hs)
    · exact Or.inr (skelStepK_eq_nextOnCycK hk hv hu hs)
    · have ⟨_, h2⟩ := gadgetEdgeK_isSkel hg
      rw [onCycK_isSkel hv] at h2; cases h2
    · have ⟨_, h2⟩ := gadgetEdgeK_isSkel hg
      rw [onCycK_isSkel hu] at h2; cases h2
  · rintro (rfl | rfl)
    · exact Or.inl (skelStepK_nextOnCycK hk α hu)
    · exact Or.inr (Or.inl (skelStepK_nextOnCycK hk α hv))

/-- Occurrence vertices `occU x 0, ..., occU x (k - 2)` of occurrence `x`. -/
private def occUListK (k : ℕ) (φ : Formula) (x : OccIdx φ) : List (EmptyVertK k φ) :=
  (List.finRange (k - 1)).map (fun r => .occU x r)

/-- Full occurrence block (`occU` vertices plus optional `occPad`), always of even length `2*(k/2)`. -/
private def occBlockK (k : ℕ) (φ : Formula) (x : OccIdx φ) : List (EmptyVertK k φ) :=
  occUListK k φ x ++ (List.finRange ((k - 1) % 2)).map (fun p => .occPad x p)

/-- All occurrence blocks along branch `(i, b)`. -/
private def occSeqK (k : ℕ) (φ : Formula) (i : Fin φ.numVars) (b : Bool) : List (EmptyVertK k φ) :=
  (List.finRange (occCount φ i b)).flatMap (fun q => occBlockK k φ ⟨i, b, q⟩)

/-- Cycle segment for variable `i` under assignment `α`. -/
private def varSegK (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    List (EmptyVertK k φ) :=
  [.inV i, .brS0 i (α i)] ++ occSeqK k φ i (α i) ++ [.outV i] ++
    if hi : i.val + 1 < φ.numVars then [.linkV ⟨i.val, by omega⟩] else []

/-- Complete cyclic ordering of `C_α`. -/
private def ringListK (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool) : List (EmptyVertK k φ) :=
  (List.finRange φ.numVars).flatMap (varSegK k φ α) ++ [.backV false, .backV true]

private theorem occBlockK_length (k : ℕ) (φ : Formula) (x : OccIdx φ) :
    (occBlockK k φ x).length = (k - 1) + (k - 1) % 2 := by
  simp [occBlockK, occUListK]

private theorem occSeqK_length (k : ℕ) (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    (occSeqK k φ i b).length = occCount φ i b * ((k - 1) + (k - 1) % 2) := by
  simp [occSeqK, List.length_flatMap, occBlockK_length]

private theorem varSegK_length (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) :
    (varSegK k φ α i).length =
      3 + occCount φ i (α i) * ((k - 1) + (k - 1) % 2) +
        (if i.val + 1 < φ.numVars then 1 else 0) := by
  unfold varSegK
  split_ifs with hi <;> simp [occSeqK_length] <;> omega

private theorem ringListK_length_odd_ge_three (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    3 ≤ (ringListK k φ α).length ∧ Odd (ringListK k φ α).length := by
  have heven_blk : ((k - 1) + (k - 1) % 2) % 2 = 0 := by omega
  have hsum_mod :
      ((List.finRange φ.numVars).map (fun i => (varSegK k φ α i).length)).sum % 2 = 1 := by
    have hfin : ∀ (m : ℕ) (hm : m ≤ φ.numVars),
        (((List.finRange m).map (fun t : Fin m =>
          (varSegK k φ α ⟨t.val, by omega⟩).length)).sum) % 2 =
        if m = φ.numVars then 1 else 0 := by
      intro m hm
      induction m with
      | zero => simp; omega
      | succ m ih =>
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.sum_append,
          List.map_singleton, List.sum_singleton]
        have hih := ih (by omega)
        simp only [if_neg (show m ≠ φ.numVars by omega)] at hih
        have hlast := varSegK_length k φ α ⟨m, hm⟩
        have hmul : (occCount φ ⟨m, hm⟩ (α ⟨m, hm⟩) * ((k - 1) + (k - 1) % 2)) % 2 = 0 := by
          rw [Nat.mul_mod, heven_blk]; simp
        by_cases hfull : m + 1 = φ.numVars
        · rw [if_pos hfull]
          simp only [show ¬ m + 1 < φ.numVars by omega, ↓reduceIte] at hlast
          have hcast :
              ((List.finRange m).map ((fun t : Fin (m + 1) =>
                  (varSegK k φ α ⟨t.val, by omega⟩).length) ∘ Fin.castSucc)).sum =
              ((List.finRange m).map (fun t : Fin m =>
                  (varSegK k φ α ⟨t.val, by omega⟩).length)).sum := by rfl
          rw [hcast, Nat.add_mod, hih]
          change (0 + (varSegK k φ α ⟨m, hm⟩).length % 2) % 2 = 1
          omega
        · rw [if_neg hfull]
          simp only [show m + 1 < φ.numVars by omega, ↓reduceIte] at hlast
          have hcast :
              ((List.finRange m).map ((fun t : Fin (m + 1) =>
                  (varSegK k φ α ⟨t.val, by omega⟩).length) ∘ Fin.castSucc)).sum =
              ((List.finRange m).map (fun t : Fin m =>
                  (varSegK k φ α ⟨t.val, by omega⟩).length)).sum := by rfl
          rw [hcast, Nat.add_mod, hih]
          change (0 + (varSegK k φ α ⟨m, hm⟩).length % 2) % 2 = 0
          omega
    simpa using hfin φ.numVars le_rfl
  have hlen : (ringListK k φ α).length =
      ((List.finRange φ.numVars).map (fun i => (varSegK k φ α i).length)).sum + 2 := by
    simp [ringListK, List.length_flatMap]
  have hge1 : 1 ≤ ((List.finRange φ.numVars).map (fun i => (varSegK k φ α i).length)).sum := by
    have hmem : (varSegK k φ α ⟨0, hvars⟩).length ∈
        (List.finRange φ.numVars).map (fun i => (varSegK k φ α i).length) :=
      List.mem_map.mpr ⟨⟨0, hvars⟩, List.mem_finRange _, rfl⟩
    have hle := List.le_sum_of_mem hmem
    rw [varSegK_length] at hle
    omega
  refine ⟨by omega, ?_⟩
  rw [Nat.odd_iff]
  omega

private theorem mem_ringListK_iff {k : ℕ} {φ : Formula} (α : Fin φ.numVars → Bool)
    (u : EmptyVertK k φ) :
    u ∈ ringListK k φ α ↔ onCycK α u := by
  simp only [ringListK, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨i, hi⟩ | rfl | rfl)
    · unfold varSegK at hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with (((rfl | rfl) | hocc) | rfl) | hlk
      · trivial
      · rfl
      · simp only [occSeqK, occBlockK, occUListK, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_append, List.mem_map] at hocc
        rcases hocc with ⟨q, ⟨r, rfl⟩ | ⟨p, rfl⟩⟩ <;> rfl
      · trivial
      · split_ifs at hlk with hlt
        · simp only [List.mem_singleton] at hlk; subst hlk; trivial
        · simp at hlk
    · trivial
    · trivial
  · intro hu
    cases u with
    | inV i => exact Or.inl ⟨i, by unfold varSegK; simp⟩
    | outV i => exact Or.inl ⟨i, by unfold varSegK; simp⟩
    | linkV j =>
      refine Or.inl ⟨⟨j.val, by omega⟩, ?_⟩
      unfold varSegK
      have hlt : j.val + 1 < φ.numVars := by omega
      simp [hlt]
    | backV b => cases b <;> simp
    | brS0 i b =>
      simp only [onCycK] at hu; subst hu
      exact Or.inl ⟨i, by unfold varSegK; simp⟩
    | occU x r =>
      simp only [onCycK] at hu
      refine Or.inl ⟨x.1, ?_⟩
      unfold varSegK
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; right
      simp only [occSeqK, occBlockK, occUListK, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_append, List.mem_map]
      refine ⟨⟨x.2.2.val, by rw [← hu]; exact x.2.2.isLt⟩, Or.inl ⟨r, ?_⟩⟩
      congr 1
      exact occIdx_ext rfl hu.symm rfl
    | occPad x p =>
      simp only [onCycK] at hu
      refine Or.inl ⟨x.1, ?_⟩
      unfold varSegK
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; right
      simp only [occSeqK, occBlockK, occUListK, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_append, List.mem_map]
      refine ⟨⟨x.2.2.val, by rw [← hu]; exact x.2.2.isLt⟩, Or.inr ⟨p, ?_⟩⟩
      congr 1
      exact occIdx_ext rfl hu.symm rfl
    | _ => simp [onCycK] at hu

private theorem varSegK_var {k : ℕ} {φ : Formula} {α : Fin φ.numVars → Bool}
    {i j : Fin φ.numVars} {u : EmptyVertK k φ}
    (hi : u ∈ varSegK k φ α i) (hj : u ∈ varSegK k φ α j) : i = j := by
  have hvar : ∀ {i : Fin φ.numVars} {u : EmptyVertK k φ}, u ∈ varSegK k φ α i →
      match u with
      | .inV i'      => i' = i
      | .brS0 i' _   => i' = i
      | .occU x _    => x.1 = i
      | .occPad x _  => x.1 = i
      | .outV i'     => i' = i
      | .linkV j'    => j'.val = i.val
      | _            => False := by
    intro i u hu
    unfold varSegK at hu
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with (((rfl | rfl) | hocc) | rfl) | hlk
    · rfl
    · rfl
    · simp only [occSeqK, occBlockK, occUListK, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_append, List.mem_map] at hocc
      rcases hocc with ⟨q, ⟨r, rfl⟩ | ⟨p, rfl⟩⟩ <;> rfl
    · rfl
    · split_ifs at hlk with hlt
      · simp only [List.mem_singleton] at hlk; subst hlk; rfl
      · simp at hlk
  have h1 := hvar hi
  have h2 := hvar hj
  cases u with
  | inV _ => exact h1.symm.trans h2
  | brS0 _ _ => exact h1.symm.trans h2
  | occU _ _ => exact h1.symm.trans h2
  | occPad _ _ => exact h1.symm.trans h2
  | outV _ => exact h1.symm.trans h2
  | linkV _ => exact Fin.ext (h1.symm.trans h2)
  | _ => exact False.elim h1

private theorem occBlockK_nodup (k : ℕ) (φ : Formula) (x : OccIdx φ) :
    (occBlockK k φ x).Nodup := by
  unfold occBlockK occUListK
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange _).map (fun _ _ h => by cases h; rfl),
    (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl), ?_⟩
  intro u hu1 v hv2 hEq
  subst hEq
  simp only [List.mem_map, List.mem_finRange, true_and] at hu1 hv2
  rcases hu1 with ⟨r, rfl⟩
  rcases hv2 with ⟨p, h⟩
  cases h

private theorem occSeqK_nodup (k : ℕ) (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    (occSeqK k φ i b).Nodup := by
  unfold occSeqK
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => occBlockK_nodup k φ ⟨i, b, q⟩, ?_⟩
  refine (List.nodup_finRange _).imp_of_mem ?_
  intro q1 q2 _ _ hne u hu1 hu2
  simp only [occBlockK, occUListK, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu1 hu2
  rcases hu1 with ⟨r1, rfl⟩ | ⟨p1, rfl⟩
  · rcases hu2 with ⟨r2, h⟩ | ⟨p2, h⟩
    · injection h with hx _; have := congrArg (fun z : OccIdx φ => z.2.2.val) hx; exact hne (Fin.ext this.symm)
    · cases h
  · rcases hu2 with ⟨r2, h⟩ | ⟨p2, h⟩
    · cases h
    · injection h with hx _; have := congrArg (fun z : OccIdx φ => z.2.2.val) hx; exact hne (Fin.ext this.symm)

private theorem varSegK_nodup (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) : (varSegK k φ α i).Nodup := by
  unfold varSegK
  have h1 : ([.inV i, .brS0 i (α i)] : List (EmptyVertK k φ)).Nodup := by simp
  have h2 : (([.inV i, .brS0 i (α i)] : List (EmptyVertK k φ)) ++ occSeqK k φ i (α i)).Nodup := by
    rw [List.nodup_append]
    refine ⟨h1, occSeqK_nodup k φ i (α i), ?_⟩
    intro u hu1 v hv2 hEq; subst hEq
    simp only [occSeqK, occBlockK, occUListK, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_append, List.mem_map] at hv2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1
    rcases hv2 with ⟨q, ⟨r, rfl⟩ | ⟨p, rfl⟩⟩ <;> rcases hu1 with h | h <;> cases h
  have h3 : ((([.inV i, .brS0 i (α i)] : List (EmptyVertK k φ)) ++ occSeqK k φ i (α i)) ++ [EmptyVertK.outV i]).Nodup := by
    rw [List.nodup_append]
    refine ⟨h2, List.nodup_singleton _, ?_⟩
    intro u hu1 v hv2 hEq; subst hEq
    simp only [List.mem_singleton] at hv2; subst hv2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, occSeqK, occBlockK,
      occUListK, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hu1
    rcases hu1 with (h | h) | ⟨q, ⟨r, h⟩ | ⟨p, h⟩⟩ <;> cases h
  rw [List.nodup_append]
  refine ⟨h3, by split_ifs <;> simp, ?_⟩
  intro u hu1 v hv2 hEq; subst hEq
  split_ifs at hv2 with hlt
  · simp only [List.mem_singleton] at hv2; subst hv2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, occSeqK, occBlockK,
      occUListK, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hu1
    rcases hu1 with ((h | h) | ⟨q, ⟨r, h⟩ | ⟨p, h⟩⟩) | h <;> cases h
  · simp at hv2

private theorem ringListK_nodup (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool) :
    (ringListK k φ α).Nodup := by
  unfold ringListK
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => varSegK_nodup k φ α i, ?_⟩
    refine (List.nodup_finRange _).imp_of_mem ?_
    intro i j _ _ hne u hi hj
    exact hne (varSegK_var hi hj)
  · intro u hu1 v hv2 hEq; subst hEq
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hu1
    rcases hu1 with ⟨i, hi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
    unfold varSegK at hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, occSeqK, occBlockK,
      occUListK, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hi
    rcases hv2 with rfl | rfl <;>
    · rcases hi with (((h | h) | ⟨q, ⟨r, h⟩ | ⟨p, h⟩⟩) | h) | hlk
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · split_ifs at hlk <;> simp at hlk

private def IsStepChainK {α : Type*} (step : α → α) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => b = step a ∧ IsStepChainK step (b :: l)

private theorem isStepChainK_append {α : Type*} {step : α → α} {l1 l2 : List α}
    (h1 : IsStepChainK step l1) (h2 : IsStepChainK step l2)
    (hlink : ∀ (hne1 : l1 ≠ []) (hne2 : l2 ≠ []), l2.head hne2 = step (l1.getLast hne1)) :
    IsStepChainK step (l1 ++ l2) := by
  induction l1 with
  | nil => simpa using h2
  | cons a t ih =>
    cases t with
    | nil =>
      cases l2 with
      | nil => trivial
      | cons b s =>
        exact ⟨hlink (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), h2⟩
    | cons b s =>
      refine ⟨h1.1, ih h1.2 ?_⟩
      intro hne1 hne2
      simpa using hlink (List.cons_ne_nil _ _) hne2

private theorem isStepChainK_getElem {α : Type*} {step : α → α} {l : List α}
    (hc : IsStepChainK step l) {t : ℕ} (ht : t + 1 < l.length) :
    l[t + 1] = step (l[t]'(by omega)) := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a s ih =>
    cases s with
    | nil => simp at ht
    | cons b r =>
      cases t with
      | zero => exact hc.1
      | succ t' => exact ih hc.2 (by simpa using ht)

private theorem occUListK_ne_nil {k : ℕ} (hk : 2 ≤ k) (φ : Formula) (x : OccIdx φ) :
    occUListK k φ x ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [occUListK] at this; omega

private theorem occBlockK_ne_nil {k : ℕ} (hk : 2 ≤ k) (φ : Formula) (x : OccIdx φ) :
    occBlockK k φ x ≠ [] := by
  unfold occBlockK
  exact List.append_ne_nil_of_left_ne_nil (occUListK_ne_nil hk φ x) _

private theorem occBlockK_head {k : ℕ} (hk : 2 ≤ k) (φ : Formula) (x : OccIdx φ) :
    (occBlockK k φ x).head (occBlockK_ne_nil hk φ x) = .occU x ⟨0, by omega⟩ := by
  rw [← List.getElem_zero (by have := occBlockK_length k φ x; omega)]
  have hlt : 0 < (occUListK k φ x).length := by simp [occUListK]; omega
  unfold occBlockK
  rw [List.getElem_append_left hlt]
  simp [occUListK]

private theorem occBlockK_getLast {k : ℕ} (hk : 2 ≤ k) (φ : Formula) (x : OccIdx φ) :
    (occBlockK k φ x).getLast (occBlockK_ne_nil hk φ x) =
      if hp : (k - 1) % 2 = 1 then .occPad x ⟨0, by omega⟩ else .occU x ⟨k - 2, by omega⟩ := by
  unfold occBlockK
  split_ifs with hp
  · have hne : ((List.finRange ((k - 1) % 2)).map (fun p => EmptyVertK.occPad x p)) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    rw [List.getLast_append_of_right_ne_nil _ _ hne, List.getLast_eq_getElem]
    simp [hp]
  · have hnil : (List.finRange ((k - 1) % 2)).map (fun p => EmptyVertK.occPad x p) = [] := by
      have : (k - 1) % 2 = 0 := by omega
      simp [this]
    simp only [hnil, List.append_nil, List.getLast_eq_getElem, occUListK, List.length_map,
      List.length_finRange, List.getElem_map, List.getElem_finRange]
    exact congrArg (EmptyVertK.occU x) (Fin.ext (by simp; omega))

private theorem occBlockK_isStepChainK {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (α : Fin φ.numVars → Bool) (x : OccIdx φ) :
    IsStepChainK (nextOnCycK k hk φ hvars α) (occBlockK k φ x) := by
  have hU : ∀ (m : ℕ) (hm : m ≤ k - 1),
      IsStepChainK (nextOnCycK k hk φ hvars α)
        ((List.finRange m).map (fun r : Fin m => EmptyVertK.occU x ⟨r.val, by omega⟩)) := by
    intro m hm
    induction m with
    | zero => simp [IsStepChainK]
    | succ m ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      have hcast :
          (List.finRange m).map ((fun r : Fin (m + 1) =>
            (EmptyVertK.occU x ⟨r.val, by omega⟩ : EmptyVertK k φ)) ∘ Fin.castSucc) =
          (List.finRange m).map (fun r : Fin m =>
            (EmptyVertK.occU x ⟨r.val, by omega⟩ : EmptyVertK k φ)) := rfl
      rw [hcast]
      apply isStepChainK_append (ih (by omega)) (by trivial)
      intro hne1 _
      rw [List.head_singleton, List.getLast_eq_getElem]
      have hmpos : 0 < m := by
        by_contra h0
        have : m = 0 := by omega
        subst this; simp at hne1
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
        nextOnCycK, nextOccUK]
      have hlt : m - 1 + 1 < k - 1 := by omega
      simp only [Fin.coe_cast, hlt, dite_true]
      congr 1; exact Fin.ext (by dsimp; omega)
  have hUfull : IsStepChainK (nextOnCycK k hk φ hvars α) (occUListK k φ x) := by
    simpa [occUListK] using hU (k - 1) le_rfl
  unfold occBlockK
  apply isStepChainK_append hUfull
  · by_cases hp : (k - 1) % 2 = 1
    · have hlen : ((List.finRange ((k - 1) % 2)).map (fun p => EmptyVertK.occPad x p)).length = 1 := by
        simp [hp]
      rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
      rw [ha]; trivial
    · have hnil : (List.finRange ((k - 1) % 2)).map (fun p => EmptyVertK.occPad x p) = [] :=
        List.eq_nil_of_length_eq_zero (by simp; omega)
      rw [hnil]; trivial
  · intro _ hne2
    have hp : (k - 1) % 2 = 1 := by
      have hlen : 0 < ((List.finRange ((k - 1) % 2)).map (fun p => EmptyVertK.occPad x p)).length :=
        List.length_pos_of_ne_nil hne2
      simp only [List.length_map, List.length_finRange] at hlen; omega
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
    simp only [occUListK, List.length_map, List.length_finRange, List.getElem_map,
      List.getElem_finRange, nextOnCycK, nextOccUK, hp, dite_true]
    have hnot : ¬ (k - 1 - 1 + 1 < k - 1) := by omega
    simp [hnot]

private theorem occSeqK_chain_and_ends {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) (b : Bool) :
    IsStepChainK (nextOnCycK k hk φ hvars α) (occSeqK k φ i b) ∧
    (∀ (hpos : 0 < occCount φ i b) (hne : occSeqK k φ i b ≠ []),
      (occSeqK k φ i b).head hne = .occU ⟨i, b, ⟨0, hpos⟩⟩ ⟨0, by omega⟩) ∧
    (∀ hne : occSeqK k φ i b ≠ [],
      (occSeqK k φ i b).getLast hne = branchEndK k hk φ i b) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ occCount φ i b),
      let L := (List.finRange m).flatMap (fun q : Fin m => occBlockK k φ ⟨i, b, ⟨q.val, by omega⟩⟩)
      IsStepChainK (nextOnCycK k hk φ hvars α) L ∧
      (∀ (hmpos : 0 < m) (hne : L ≠ []),
        L.head hne = .occU ⟨i, b, ⟨0, by omega⟩⟩ ⟨0, by omega⟩) ∧
      (∀ (hmpos : 0 < m) (hne : L ≠ []),
        L.getLast hne =
          let xLast : OccIdx φ := ⟨i, b, ⟨m - 1, by omega⟩⟩
          if hp : (k - 1) % 2 = 1 then .occPad xLast ⟨0, by omega⟩ else .occU xLast ⟨k - 2, by omega⟩) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨trivial, fun h => by omega, fun h => by omega⟩
    | succ m ih =>
      have hih := ih (by omega)
      dsimp only
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      have hblk_ne : occBlockK k φ ⟨i, b, ⟨m, hm⟩⟩ ≠ [] := occBlockK_ne_nil hk φ _
      have hleft_eq :
          (List.finRange m).flatMap (fun a : Fin m =>
            occBlockK k φ ⟨i, b, ⟨a.castSucc.val, by omega⟩⟩) =
          (List.finRange m).flatMap (fun q : Fin m => occBlockK k φ ⟨i, b, ⟨q.val, by omega⟩⟩) := rfl
      rw [hleft_eq]
      refine ⟨?_, ?_, ?_⟩
      · apply isStepChainK_append hih.1 (occBlockK_isStepChainK hk α _)
        intro hne1 _
        have hmpos : 0 < m := by
          cases m with
          | zero => simp at hne1
          | succ _ => omega
        rw [occBlockK_head hk, hih.2.2 hmpos hne1]
        dsimp only
        split_ifs with hp
        · simp only [nextOnCycK, nextAfterOccK]
          have hq : m - 1 + 1 < occCount φ i b := by omega
          simp only [hq, dite_true]
          congr 1; exact occIdx_ext rfl rfl (by dsimp; omega)
        · simp only [nextOnCycK, nextOccUK, nextAfterOccK]
          have hnot : ¬ (k - 2 + 1 < k - 1) := by omega
          have hq : m - 1 + 1 < occCount φ i b := by omega
          simp only [hnot, dite_false, hp, hq, dite_true]
          congr 1; exact occIdx_ext rfl rfl (by dsimp; omega)
      · intro _ _
        by_cases hm0 : m = 0
        · subst hm0; simpa using occBlockK_head hk φ ⟨i, b, ⟨0, hm⟩⟩
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          have hne1 : (List.finRange m).flatMap (fun q : Fin m =>
              occBlockK k φ ⟨i, b, ⟨q.val, by omega⟩⟩) ≠ [] := by
            intro h
            have hlen := congrArg List.length h
            simp only [List.length_flatMap, occBlockK_length, List.map_const', List.sum_replicate,
              List.length_finRange, smul_eq_mul, List.length_nil] at hlen
            have : 0 < (k - 1) + (k - 1) % 2 := by omega
            nlinarith
          rw [List.head_append_of_ne_nil hne1]
          exact hih.2.1 hmpos hne1
      · intro _ _
        rw [List.getLast_append_of_right_ne_nil _ _ (occBlockK_ne_nil hk φ _), occBlockK_getLast hk]
        simp only [Fin.val_last]
        split_ifs <;> rfl
  have hfull := hgen (occCount φ i b) le_rfl
  refine ⟨hfull.1, hfull.2.1, ?_⟩
  intro hne
  have hne0 : occCount φ i b ≠ 0 := by
    intro h0
    have hlen := congrArg List.length (show occSeqK k φ i b = [] by
      have : (occSeqK k φ i b).length = 0 := by rw [occSeqK_length, h0]; simp
      exact List.eq_nil_of_length_eq_zero this)
    exact hne (List.eq_nil_of_length_eq_zero (by rw [occSeqK_length, h0]; simp))
  have hlast := hfull.2.2 (Nat.pos_of_ne_zero hne0) hne
  simpa [occSeqK, branchEndK, hne0] using hlast

private theorem varSegK_ne_nil (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) : varSegK k φ α i ≠ [] := by
  intro h; have := congrArg List.length h; rw [varSegK_length] at this; simp at this

private theorem varSegK_head (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) :
    (varSegK k φ α i).head (varSegK_ne_nil k φ α i) = .inV i := by
  unfold varSegK; simp

private theorem varSegK_getLast (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) :
    (varSegK k φ α i).getLast (varSegK_ne_nil k φ α i) =
      if hi : i.val + 1 < φ.numVars then .linkV ⟨i.val, by omega⟩ else .outV i := by
  unfold varSegK
  split_ifs with hi
  · rw [List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)]; simp
  · simp

private theorem varSegK_isStepChainK {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    IsStepChainK (nextOnCycK k hk φ hvars α) (varSegK k φ α i) := by
  have hseq := occSeqK_chain_and_ends hk hvars α i (α i)
  have h1 : IsStepChainK (nextOnCycK k hk φ hvars α)
      (([.inV i, .brS0 i (α i)] : List (EmptyVertK k φ)) ++ occSeqK k φ i (α i)) := by
    apply isStepChainK_append (by simp [IsStepChainK, nextOnCycK]) hseq.1
    intro _ hne2
    have hne0 : occCount φ i (α i) ≠ 0 := by
      intro h0
      exact hne2 (List.eq_nil_of_length_eq_zero (by rw [occSeqK_length, h0]; simp))
    rw [hseq.2.1 (Nat.pos_of_ne_zero hne0) hne2]
    simp [nextOnCycK, nextBrS0K, hne0]
  have h2 : IsStepChainK (nextOnCycK k hk φ hvars α)
      ((([.inV i, .brS0 i (α i)] : List (EmptyVertK k φ)) ++ occSeqK k φ i (α i)) ++
        [EmptyVertK.outV i]) := by
    apply isStepChainK_append h1 (by trivial)
    intro _ _
    rw [List.head_singleton]
    by_cases hne2 : occSeqK k φ i (α i) = []
    · have h0 : occCount φ i (α i) = 0 := by
        have hlen := congrArg List.length hne2
        rw [occSeqK_length] at hlen; simp at hlen
        have : 0 < (k - 1) + (k - 1) % 2 := by omega
        rcases hlen with h | h
        · exact h
        · omega
      simp [hne2, nextOnCycK, nextBrS0K, h0]
    · rw [List.getLast_append_of_right_ne_nil _ _ hne2, hseq.2.2 hne2]
      have hne0 : occCount φ i (α i) ≠ 0 := by
        intro h0
        exact hne2 (List.eq_nil_of_length_eq_zero (by rw [occSeqK_length, h0]; simp))
      unfold branchEndK
      simp only [hne0, dite_false]
      split_ifs with hp
      · simp only [nextOnCycK, nextAfterOccK]
        have hnot : ¬ (occCount φ i (α i) - 1 + 1 < occCount φ i (α i)) := by omega
        simp [hnot]
      · simp only [nextOnCycK, nextOccUK, nextAfterOccK]
        have hnot1 : ¬ (k - 2 + 1 < k - 1) := by omega
        have hnot2 : ¬ (occCount φ i (α i) - 1 + 1 < occCount φ i (α i)) := by omega
        simp [hnot1, hp, hnot2]
  unfold varSegK
  apply isStepChainK_append h2
  · split_ifs <;> trivial
  · intro _ hne2
    split_ifs at hne2 ⊢ with hi
    · rw [List.head_singleton, List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)]
      simp [nextOnCycK, nextOutK, hi]
    · exact absurd rfl hne2

private theorem ringListK_step {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    (α : Fin φ.numVars → Bool) (t : Fin (ringListK k φ α).length) :
    (ringListK k φ α)[(t.val + 1) % (ringListK k φ α).length]'(Nat.mod_lt _ (by
        have := (ringListK_length_odd_ge_three k φ hvars α).1; omega)) =
      nextOnCycK k hk φ hvars α ((ringListK k φ α)[t.val]) := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ φ.numVars),
      let P := (List.finRange m).flatMap (fun i : Fin m => varSegK k φ α ⟨i.val, by omega⟩)
      IsStepChainK (nextOnCycK k hk φ hvars α) P ∧
      (∀ (hmpos : 0 < m) (hne : P ≠ []), P.head hne = .inV ⟨0, hvars⟩) ∧
      (∀ (hmpos : 0 < m) (hne : P ≠ []), P.getLast hne =
        if hi : m < φ.numVars then .linkV ⟨m - 1, by omega⟩
        else .outV ⟨m - 1, by omega⟩) := by
    intro m hm
    induction m with
    | zero => exact ⟨trivial, fun h => by omega, fun h => by omega⟩
    | succ m ih =>
      have hih := ih (by omega)
      dsimp only
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      have hcast :
          (List.finRange m).flatMap (fun a : Fin m =>
            varSegK k φ α ⟨a.castSucc.val, by omega⟩) =
          (List.finRange m).flatMap (fun i : Fin m => varSegK k φ α ⟨i.val, by omega⟩) := rfl
      rw [hcast]
      refine ⟨?_, ?_, ?_⟩
      · apply isStepChainK_append hih.1 (varSegK_isStepChainK hk α _)
        intro hne1 _
        have hmpos : 0 < m := by
          cases m with
          | zero => simp at hne1
          | succ _ => omega
        rw [varSegK_head, hih.2.2 hmpos hne1]
        have hmlt : m < φ.numVars := by omega
        simp only [hmlt, dite_true, nextOnCycK]
        congr 1; exact Fin.ext (by dsimp; omega)
      · intro _ _
        by_cases hm0 : m = 0
        · subst hm0; simpa using varSegK_head k φ α ⟨0, hm⟩
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          have hne1 : (List.finRange m).flatMap (fun i : Fin m =>
              varSegK k φ α ⟨i.val, by omega⟩) ≠ [] := by
            intro h
            have hmem : EmptyVertK.inV ⟨0, by omega⟩ ∈
                (List.finRange m).flatMap (fun i : Fin m => varSegK k φ α ⟨i.val, by omega⟩) := by
              rw [List.mem_flatMap]
              refine ⟨⟨0, hmpos⟩, List.mem_finRange _, ?_⟩
              unfold varSegK; simp
            rw [h] at hmem; simp at hmem
          rw [List.head_append_of_ne_nil hne1]
          exact hih.2.1 hmpos hne1
      · intro _ _
        rw [List.getLast_append_of_right_ne_nil _ _ (varSegK_ne_nil k φ α _), varSegK_getLast]
        simp only [Fin.val_last]
        split_ifs <;> rfl
  have hfull := hprefix φ.numVars le_rfl
  have hP_ne : ((List.finRange φ.numVars).flatMap (varSegK k φ α)) ≠ [] := by
    intro h
    have hmem : EmptyVertK.inV ⟨0, hvars⟩ ∈
        (List.finRange φ.numVars).flatMap (varSegK k φ α) := by
      rw [List.mem_flatMap]
      exact ⟨⟨0, hvars⟩, List.mem_finRange _, by unfold varSegK; simp⟩
    rw [h] at hmem; simp at hmem
  have hring_chain : IsStepChainK (nextOnCycK k hk φ hvars α) (ringListK k φ α) := by
    unfold ringListK
    apply isStepChainK_append hfull.1 (by simp [IsStepChainK, nextOnCycK])
    intro hne1 _
    rw [List.head_cons, hfull.2.2 hvars hne1]
    simp only [lt_irrefl, dite_false, nextOnCycK, nextOutK]
    have hnot : ¬ (φ.numVars - 1 + 1 < φ.numVars) := by omega
    simp [hnot]
  have hne_ring : ringListK k φ α ≠ [] :=
    List.ne_nil_of_length_pos (by have := (ringListK_length_odd_ge_three k φ hvars α).1; omega)
  by_cases hlt : t.val + 1 < (ringListK k φ α).length
  · simp only [Nat.mod_eq_of_lt hlt]
    exact isStepChainK_getElem hring_chain hlt
  · have hlast : t.val + 1 = (ringListK k φ α).length := by omega
    have hmod : (t.val + 1) % (ringListK k φ α).length = 0 := by rw [hlast, Nat.mod_self]
    simp only [hmod]
    have hhead : (ringListK k φ α)[0]'(by
        have := (ringListK_length_odd_ge_three k φ hvars α).1; omega) = .inV ⟨0, hvars⟩ := by
      rw [← List.head_eq_getElem_zero hne_ring]
      unfold ringListK
      rw [List.head_append_of_ne_nil hP_ne]
      exact hfull.2.1 hvars hP_ne
    have htail : (ringListK k φ α)[t.val] = .backV true := by
      have hgl : (ringListK k φ α).getLast hne_ring = .backV true := by
        unfold ringListK
        rw [List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)]; simp
      rw [List.getLast_eq_getElem] at hgl
      convert hgl using 2
      omega
    rw [hhead, htail]
    simp [nextOnCycK]

/-- Forward direction: every satisfying assignment of `φ` induces a `CutCoverEmptyOddCycle`
witness (with empty initial matching `M = emptyMatching`) in `emptyHardGraphK k φ hvars`. -/
theorem cutCoverEmptyOddCycle_emptyHardGraphK_of_satisfiable
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (hsat : φ.Satisfiable) :
    CutCoverEmptyOddCycle (emptyHardGraphK k φ hvars) k := by
  classical
  rcases hsat with ⟨α, hα⟩
  let G := emptyHardGraphK k φ hvars
  let L := ringListK k φ α
  have hlen := ringListK_length_odd_ge_three k φ hvars α
  let m := L.length
  have hm3 : 3 ≤ m := hlen.1
  have hodd : Odd m := hlen.2
  let v : Fin m → EmptyVertK k φ := fun t => L[t.val]
  have hv_inj : Function.Injective v := by
    intro a b hab
    exact Fin.ext (((ringListK_nodup k φ α).getElem_inj_iff).mp hab)
  have hv_mem : ∀ u : EmptyVertK k φ, (∃ t : Fin m, v t = u) ↔ onCycK α u := by
    intro u
    rw [← mem_ringListK_iff α u, List.mem_iff_getElem]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t.val, t.isLt, rfl⟩
    · rintro ⟨idx, hidx, rfl⟩; exact ⟨⟨idx, hidx⟩, rfl⟩
  have hv_on : ∀ t : Fin m, onCycK α (v t) := fun t => (hv_mem (v t)).mp ⟨t, rfl⟩
  have hv_step : ∀ t : Fin m,
      v ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = nextOnCycK k hk φ hvars α (v t) :=
    fun t => ringListK_step hk α t
  have hv_adj : ∀ t : Fin m, G.Adj (v t) (v ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    rw [hv_step t]
    exact Or.inl (skelStepK_nextOnCycK hk α (hv_on t))
  have hv_ind : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i j hadj
    rcases (onCycK_adj_iff_step hk (hv_on i) (hv_on j)).mp hadj with h1 | h2
    · left
      apply hv_inj
      rw [hv_step i, h1]
    · right
      have hij : i = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        apply hv_inj; rw [hv_step j, h2]
      have hval : i.val = (j.val + 1) % m := congrArg Fin.val hij
      apply Fin.ext
      dsimp only
      by_cases hj : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt hj] at hval
        have hsum : i.val + m - 1 = j.val + m := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      · have hjlast : j.val + 1 = m := by omega
        rw [hjlast, Nat.mod_self] at hval
        rw [hval, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
  have hv_heavy : ∀ t : Fin m, 2 * k ≤ G.degree (v t) := fun t =>
    (two_mul_le_degreeK_iff k hk φ hvars (v t)).mpr (onCycK_isSkel (hv_on t))
  -- Choose one satisfied literal slot per clause; its `occU` vertices are off-cycle.
  let jSat : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hα c)
  have hjSat_off : ∀ (c : Fin φ.clauses.length) (r : Fin (k - 1)),
      ¬ onCycK α (.occU (occIdxOf φ c (jSat c)) r) := by
    intro c r hon
    have hsat_c : α (φ.clauses[c] (jSat c)).1 = (φ.clauses[c] (jSat c)).2 :=
      Classical.choose_spec (hα c)
    have hspec := occPair_spec φ (occIdxOf φ c (jSat c))
    rw [occPair_occIdxOf] at hspec
    rw [hspec] at hsat_c
    simp only [onCycK] at hon
    cases h1 : α (occIdxOf φ c (jSat c)).1 <;> cases h2 : (occIdxOf φ c (jSat c)).2.1 <;>
      simp_all
  let cutToC : EmptyVertK k φ → EmptyVertK k φ → Prop
    | .occU x r, .clauseW c d => clauseCutToC k (jSat c) (occPair φ x).2 r d
    | _, _                    => True
  refine ⟨m, hm3, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, cutToC, ?_, ?_⟩
  · -- Capacity on cycle vertices `v t`: at most `k - 1 ≤ max (k - 1) (deg - 2k)`.
    intro t
    refine le_trans ?_ (le_max_left (k - 1) (G.degree (v t) - 2 * k))
    have hnot_on : ∀ w : EmptyVertK k φ, (∀ j : Fin m, v j ≠ w) → ¬ onCycK α w := by
      intro w hnot hon
      rcases (hv_mem w).mpr hon with ⟨j, hj⟩
      exact hnot j hj
    have hon := hv_on t
    cases hu : v t with
    | inV a =>
      refine le_trans (Finset.card_le_card (t := {EmptyVertK.brS0 a (!(α a))}) ?_) (by simp; omega)
      intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw ⊢
      rcases hw with ⟨hadj, hnot, hkdeg, _⟩
      have hnoff := hnot_on w hnot
      rcases hadj with hs | hs | hg | hg
      · rcases (skelStepK_inV_right a w).mp hs with rfl | rfl
        · cases hαa : α a
          · exact absurd hαa.symm hnoff
          · simp
        · cases hαa : α a
          · simp
          · exact absurd hαa.symm hnoff
      · rw [(skelStepK_inV_left a w).mp hs] at hnoff
        unfold prevInK at hnoff; split_ifs at hnoff <;> exact absurd trivial hnoff
      · cases w with
        | inLeaf _ _ => rw [degreeK_inLeaf] at hkdeg; omega
        | _ => simp [gadgetEdgeK] at hg
      · cases w <;> simp [gadgetEdgeK] at hg
    | outV a =>
      refine le_trans (Finset.card_le_card (t := {branchEndK k hk φ a (!(α a))}) ?_) (by simp; omega)
      intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw ⊢
      rcases hw with ⟨hadj, hnot, hkdeg, _⟩
      have hnoff := hnot_on w hnot
      rcases hadj with hs | hs | hg | hg
      · rw [(skelStepK_outV_right a w).mp hs] at hnoff
        unfold nextOutK at hnoff; split_ifs at hnoff <;> exact absurd trivial hnoff
      · rcases (skelStepK_outV_left hk a w).mp hs with rfl | rfl
        · cases hαa : α a
          · exfalso; apply hnoff; unfold branchEndK; split_ifs <;> simp [onCycK, hαa]
          · simp
        · cases hαa : α a
          · simp
          · exfalso; apply hnoff; unfold branchEndK; split_ifs <;> simp [onCycK, hαa]
      · cases w with
        | outLeaf _ _ => rw [degreeK_outLeaf] at hkdeg; omega
        | _ => simp [gadgetEdgeK] at hg
      · cases w <;> simp [gadgetEdgeK] at hg
    | linkV j =>
      refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
      intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      rcases hw with ⟨hadj, hnot, hkdeg, _⟩
      have hnoff := hnot_on w hnot
      rcases hadj with hs | hs | hg | hg
      · rw [(skelStepK_linkV_right j w).mp hs] at hnoff; exact absurd trivial hnoff
      · rw [(skelStepK_linkV_left j w).mp hs] at hnoff; exact absurd trivial hnoff
      · cases w with
        | linkLeaf _ _ => rw [degreeK_linkLeaf] at hkdeg; omega
        | _ => simp [gadgetEdgeK] at hg
      · cases w <;> simp [gadgetEdgeK] at hg
    | backV b =>
      refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
      intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      rcases hw with ⟨hadj, hnot, hkdeg, _⟩
      have hnoff := hnot_on w hnot
      rcases hadj with hs | hs | hg | hg
      · rw [(skelStepK_backV_right b w).mp hs] at hnoff; cases b <;> exact absurd trivial hnoff
      · rw [(skelStepK_backV_left b w).mp hs] at hnoff; cases b <;> exact absurd trivial hnoff
      · cases w with
        | backLeaf _ _ => rw [degreeK_backLeaf] at hkdeg; omega
        | _ => simp [gadgetEdgeK] at hg
      · cases w <;> simp [gadgetEdgeK] at hg
    | brS0 a b =>
      rw [hu] at hon; simp only [onCycK] at hon
      refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
      intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      rcases hw with ⟨hadj, hnot, hkdeg, _⟩
      have hnoff := hnot_on w hnot
      rcases hadj with hs | hs | hg | hg
      · rw [(skelStepK_brS0_right hk a b w).mp hs] at hnoff
        unfold nextBrS0K at hnoff; split_ifs at hnoff <;> simp [onCycK, hon] at hnoff
      · rw [(skelStepK_brS0_left a b w).mp hs] at hnoff; exact absurd trivial hnoff
      · cases w with
        | brS0Leaf _ _ _ => rw [degreeK_brS0Leaf] at hkdeg; omega
        | _ => simp [gadgetEdgeK] at hg
      · cases w <;> simp [gadgetEdgeK] at hg
    | occPad x p =>
      rw [hu] at hon; simp only [onCycK] at hon
      refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
      intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      rcases hw with ⟨hadj, hnot, hkdeg, _⟩
      have hnoff := hnot_on w hnot
      rcases hadj with hs | hs | hg | hg
      · rw [(skelStepK_occPad_right hk x p w).mp hs] at hnoff
        unfold nextAfterOccK at hnoff; split_ifs at hnoff <;> simp [onCycK, hon] at hnoff
      · rw [(skelStepK_occPad_left hk x p w).mp hs] at hnoff; exact absurd hon hnoff
      · cases w with
        | padLeaf _ _ _ => rw [degreeK_padLeaf] at hkdeg; omega
        | _ => simp [gadgetEdgeK] at hg
      · cases w <;> simp [gadgetEdgeK] at hg
    | occU x r =>
      rw [hu] at hon; simp only [onCycK] at hon
      let c := (occPair φ x).1
      let j := (occPair φ x).2
      refine le_trans (Finset.card_le_card
        (t := (Finset.univ.filter fun d : Fin (3 * k - 4) =>
          clauseAdjK k j r d ∧ clauseCutToC k (jSat c) j r d).image
          (fun d => EmptyVertK.clauseW c d)) ?_)
        (le_trans Finset.card_image_le (card_clauseAdjK_cutToC k hk (jSat c) j r))
      intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
        Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨hadj, hnot, _, hcut⟩
      have hnoff := hnot_on w hnot
      rcases hadj with hs | hs | hg | hg
      · rw [(skelStepK_occU_right hk x r w).mp hs] at hnoff
        unfold nextOccUK nextAfterOccK at hnoff
        split_ifs at hnoff <;> simp [onCycK, hon] at hnoff
      · rw [(skelStepK_occU_left hk x r w).mp hs] at hnoff
        unfold prevOccUK at hnoff
        split_ifs at hnoff <;> simp [onCycK, hon] at hnoff
      · cases w with
        | clauseW c' d =>
          simp only [gadgetEdgeK] at hg
          rcases hg with ⟨hc, hadj_k⟩
          subst hc
          exact ⟨d, ⟨hadj_k, hcut⟩, rfl⟩
        | _ => simp [gadgetEdgeK] at hg
      · cases w <;> simp [gadgetEdgeK] at hg
    | inLeaf _ _ | outLeaf _ _ | linkLeaf _ _ | backLeaf _ _ | brS0Leaf _ _ _ | padLeaf _ _ _ | clauseW _ _ =>
      rw [hu] at hon; simp [onCycK] at hon
  · -- Capacity on off-cycle alive vertices `w`: `0` on non-`clauseW`, `≤ k - 1` on `clauseW c d`.
    intro w _ _
    cases w with
    | clauseW c d =>
      refine le_trans (Finset.card_le_card
        (t := (Finset.univ.filter fun p : Fin 3 × Fin (k - 1) =>
          p.1 ≠ jSat c ∧ clauseAdjK k p.1 p.2 d ∧ ¬ clauseCutToC k (jSat c) p.1 p.2 d).image
          (fun p => EmptyVertK.occU (occIdxOf φ c p.1) p.2)) ?_)
        (le_trans Finset.card_image_le (card_clauseAdjK_cutToR k hk (jSat c) d))
      intro u hu
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
        Finset.mem_univ, true_and] at hu ⊢
      rcases hu with ⟨hadj, hmem, hncut⟩
      have hon : onCycK α u := (hv_mem u).mp hmem
      rcases hadj with hs | hs | hg | hg
      · cases u <;> simp [skelStepK] at hs
      · cases u <;> simp [skelStepK] at hs
      · cases u <;> simp [gadgetEdgeK] at hg
      · cases u with
        | occU x r =>
          simp only [gadgetEdgeK] at hg
          rcases hg with ⟨hc, hadj_k⟩
          have hx : occIdxOf φ c (occPair φ x).2 = x := by
            rw [← hc]; exact occIdxOf_occPair φ x
          have hne : (occPair φ x).2 ≠ jSat c := by
            intro heq
            apply hjSat_off c r
            rw [← heq, hx]
            exact hon
          exact ⟨((occPair φ x).2, r), ⟨hne, hadj_k, hncut⟩, by rw [hx]⟩
        | _ => simp [gadgetEdgeK] at hg
    | inV _ | outV _ | linkV _ | backV _ | brS0 _ _ | occU _ _ | occPad _ _
    | inLeaf _ _ | outLeaf _ _ | linkLeaf _ _ | backLeaf _ _ | brS0Leaf _ _ _ | padLeaf _ _ _ =>
      refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
      intro u hu
      simp only [Finset.mem_filter] at hu
      rcases hu with ⟨_, _, hncut⟩
      cases u <;> exact absurd trivial hncut

/-! ## Section 4: Backward Direction (`CutCoverOddCycle → φ.Satisfiable`) -/

/-- 2-coloring of the heavy skeleton `H_k` whose unique monochromatic edge is
`(.backV true, .inV ⟨0, hvars⟩)`. -/
private def skelColorK {k : ℕ} {φ : Formula} : EmptyVertK k φ → Bool
  | .inV _      => false
  | .outV _     => false
  | .linkV _    => true
  | .backV b    => !b
  | .brS0 _ _   => true
  | .occU _ r   => decide (r.val % 2 = 1)
  | .occPad _ _ => true
  | _           => false

private theorem skelStepK_color_ne {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    {u v : EmptyVertK k φ} (hs : skelStepK k φ hvars u v)
    (hne : ¬ (u = .backV true ∧ v = .inV ⟨0, hvars⟩)) :
    skelColorK u ≠ skelColorK v := by
  match u, v, hs with
  | .inV _, .brS0 _ _, _ => simp [skelColorK]
  | .brS0 _ _, .outV _, _ => simp [skelColorK]
  | .brS0 _ _, .occU _ r, ⟨_, _, _, hr0⟩ => simp [skelColorK, hr0]
  | .occU x r, .occU y s, Or.inl ⟨_, hr⟩ =>
    simp only [skelColorK, ← hr]
    intro heq
    have hiff := decide_eq_decide.mp heq
    omega
  | .occU x r, .occU y s, Or.inr ⟨hmod, hr, _, _, _, hs0⟩ =>
    simp only [skelColorK, hs0]
    have hrv : r.val % 2 = 1 := by omega
    simp [hrv]
  | .occU x r, .occPad y p, ⟨_, hr⟩ =>
    have hp1 : (k - 1) % 2 = 1 := by have := p.isLt; omega
    have hrv : r.val % 2 = 0 := by omega
    simp [skelColorK, hrv]
  | .occU x r, .outV _, ⟨hmod, hr, _, _⟩ =>
    have hrv : r.val % 2 = 1 := by omega
    simp [skelColorK, hrv]
  | .occPad _ _, .occU _ r, ⟨_, _, _, hr0⟩ => simp [skelColorK, hr0]
  | .occPad _ _, .outV _, _ => simp [skelColorK]
  | .outV _, .linkV _, _ => simp [skelColorK]
  | .outV _, .backV b, ⟨_, hb⟩ => subst hb; simp [skelColorK]
  | .linkV _, .inV _, _ => simp [skelColorK]
  | .backV b1, .backV b2, ⟨h1, h2⟩ => subst h1; subst h2; simp [skelColorK]
  | .backV b, .inV i, ⟨hb, hi0⟩ =>
    subst hb
    exact absurd ⟨rfl, congrArg EmptyVertK.inV (Fin.ext hi0)⟩ hne

private theorem skelAdjK_iff_step {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    {u v : EmptyVertK k φ} (hu : isSkelK u = true) (hv : isSkelK v = true) :
    (emptyHardGraphK k φ hvars).Adj u v ↔
      skelStepK k φ hvars u v ∨ skelStepK k φ hvars v u := by
  constructor
  · rintro (h | h | hg | hg)
    · exact Or.inl h
    · exact Or.inr h
    · have ⟨_, h2⟩ := gadgetEdgeK_isSkel hg; rw [hv] at h2; cases h2
    · have ⟨_, h2⟩ := gadgetEdgeK_isSkel hg; rw [hu] at h2; cases h2
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Every odd cycle in the heavy skeleton must traverse the unique monochromatic edge
`(.backV true, .inV ⟨0, hvars⟩)`. -/
private theorem oddCycleK_contains_backV_and_inV0
    {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {v : Fin m → EmptyVertK k φ}
    (hv_adj : ∀ t : Fin m, (emptyHardGraphK k φ hvars).Adj (v t) (v ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_skel : ∀ t : Fin m, isSkelK (v t) = true) :
    (∃ t : Fin m, v t = .backV true) ∧ (∃ t : Fin m, v t = .inV ⟨0, hvars⟩) := by
  by_contra hno
  have hflip : ∀ t : Fin m,
      skelColorK (v ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩) = !skelColorK (v t) := by
    intro t
    let t' : Fin m := ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hadj := (skelAdjK_iff_step (hv_skel t) (hv_skel t')).mp (hv_adj t)
    have hne_col : skelColorK (v t) ≠ skelColorK (v t') := by
      rcases hadj with hs | hs
      · exact skelStepK_color_ne hs (fun ⟨h1, h2⟩ => hno ⟨⟨t, h1⟩, ⟨t', h2⟩⟩)
      · exact (skelStepK_color_ne hs (fun ⟨h1, h2⟩ => hno ⟨⟨t', h1⟩, ⟨t, h2⟩⟩)).symm
    cases h1 : skelColorK (v t) <;> cases h2 : skelColorK (v t') <;> simp_all
  have hwalk : ∀ (n : ℕ) (hn : n < m),
      skelColorK (v ⟨n, hn⟩) =
        if n % 2 = 0 then skelColorK (v ⟨0, by omega⟩) else !skelColorK (v ⟨0, by omega⟩) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hf := hflip ⟨n, by omega⟩
      have hmod : (n + 1) % m = n + 1 := Nat.mod_eq_of_lt hn
      have hidx : (⟨(n + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨n + 1, hn⟩ := Fin.ext hmod
      have hf' : skelColorK (v ⟨n + 1, hn⟩) = !skelColorK (v ⟨n, by omega⟩) := by
        rw [← hidx]; exact hf
      rw [hf', hprev]
      by_cases hp : n % 2 = 0
      · have hnp : (n + 1) % 2 ≠ 0 := by omega
        simp [hp, hnp]
      · have hnp : (n + 1) % 2 = 0 := by omega
        simp [hp, hnp]
  have hlast := hwalk (m - 1) (by omega)
  have hwrap := hflip ⟨m - 1, by omega⟩
  have hmod0 : (m - 1 + 1) % m = 0 := by
    have : m - 1 + 1 = m := by omega
    rw [this, Nat.mod_self]
  have hidx0 : (⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hmod0
  have hwrap' : skelColorK (v ⟨0, by omega⟩) = !skelColorK (v ⟨m - 1, by omega⟩) := by
    rw [← hidx0]; exact hwrap
  have hm_even : (m - 1) % 2 = 0 := by
    rcases hodd with ⟨r, rfl⟩; omega
  rw [hlast, if_pos hm_even] at hwrap'
  cases hc : skelColorK (v ⟨0, by omega⟩) <;> simp [hc] at hwrap'

private theorem cycleK_two_distinct_neighbors
    {α : Type*} {G : SimpleGraph α} {m : ℕ} (hm : 3 ≤ m)
    {v : Fin m → α}
    (hv_adj : ∀ t : Fin m, G.Adj (v t) (v ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (t : Fin m) :
    ∃ a b : Fin m, a ≠ b ∧ G.Adj (v t) (v a) ∧ G.Adj (v t) (v b) := by
  let a : Fin m := ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let b : Fin m := ⟨(t.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    have ht := t.isLt
    by_cases h0 : t.val = 0
    · rw [h0] at hv
      have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + m - 1) % m = m - 1 := by
        rw [show 0 + m - 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hv; omega
    · by_cases hl : t.val + 1 = m
      · rw [hl, Nat.mod_self] at hv
        have h2 : (t.val + m - 1) % m = t.val - 1 := by
          have : t.val + m - 1 = (t.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (t.val + m - 1) % m = t.val - 1 := by
          have : t.val + m - 1 = (t.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  have hadj_b : G.Adj (v t) (v b) := by
    have hstep : (b.val + 1) % m = t.val := by
      dsimp [b]
      have ht := t.isLt
      by_cases h0 : t.val = 0
      · rw [h0]
        have : (0 + m - 1) % m = m - 1 := by
          rw [show 0 + m - 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [this, show m - 1 + 1 = m by omega, Nat.mod_self]
      · have : (t.val + m - 1) % m = t.val - 1 := by
          have : t.val + m - 1 = (t.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt ht]
    have h1 := (hv_adj b).symm
    have heq : (⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t := Fin.ext hstep
    rw [heq] at h1
    exact h1
  exact ⟨a, b, hab, hv_adj t, hadj_b⟩

private theorem cycleK_not_three_neighbors
    {α : Type*} {G : SimpleGraph α} {m : ℕ} (hm : 3 ≤ m)
    {v : Fin m → α}
    (hv_ind : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    {t a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj (v t) (v a)) (hb : G.Adj (v t) (v b)) (hc : G.Adj (v t) (v c)) : False := by
  rcases hv_ind t a ha with rfl | rfl <;>
  rcases hv_ind t b hb with h1 | h1 <;>
  rcases hv_ind t c hc with h2 | h2
  all_goals first
    | exact hab h1.symm
    | exact hac h2.symm
    | exact hbc (h1.trans h2.symm)

/-- Degree-2 propagation step on an induced cycle inside the heavy skeleton: if `u ∈ C`,
and every heavy neighbor of `u` is `p` or `q`, then both `p ∈ C` and `q ∈ C`. -/
private theorem skel_deg2_step_inC
    {k : ℕ} {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → EmptyVertK k φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ t : Fin m, (emptyHardGraphK k φ hvars).Adj (v t) (v ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_skel : ∀ t : Fin m, isSkelK (v t) = true)
    {u p q : EmptyVertK k φ}
    (hu : ∃ t : Fin m, v t = u)
    (hnbr : ∀ w : EmptyVertK k φ, isSkelK w = true → (emptyHardGraphK k φ hvars).Adj u w → w = p ∨ w = q) :
    (∃ t : Fin m, v t = p) ∧ (∃ t : Fin m, v t = q) := by
  rcases hu with ⟨tu, rfl⟩
  obtain ⟨ta, tb, hab, hadja, hadjb⟩ := cycleK_two_distinct_neighbors hm hv_adj tu
  have hne_v : v ta ≠ v tb := fun h => hab (hv_inj h)
  rcases hnbr (v ta) (hv_skel ta) hadja with ha | ha <;>
  rcases hnbr (v tb) (hv_skel tb) hadjb with hb | hb
  · exact absurd (ha.trans hb.symm) hne_v
  · exact ⟨⟨ta, ha⟩, ⟨tb, hb⟩⟩
  · exact ⟨⟨tb, hb⟩, ⟨ta, ha⟩⟩
  · exact absurd (ha.trans hb.symm) hne_v

/-- Once `brS0 i b` lies on a heavy induced cycle `C`, every vertex along branch `(i, b)`
(all `occU`, all `occPad`, `branchEndK`, and `outV i`) lies on `C`. -/
private theorem branch_inC_of_brS0
    {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → EmptyVertK k φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ t : Fin m, (emptyHardGraphK k φ hvars).Adj (v t) (v ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_skel : ∀ t : Fin m, isSkelK (v t) = true)
    (i : Fin φ.numVars) (b : Bool)
    (hbr : ∃ t : Fin m, v t = .brS0 i b) :
    (∀ (q : Fin (occCount φ i b)) (r : Fin (k - 1)), ∃ t : Fin m, v t = .occU ⟨i, b, q⟩ r) ∧
    (∃ t : Fin m, v t = branchEndK k hk φ i b) ∧
    (∃ t : Fin m, v t = .outV i) := by
  have hnext_br : ∃ t : Fin m, v t = nextBrS0K k hk φ i b := by
    have h := skel_deg2_step_inC hm hv_inj hv_adj hv_skel hbr
      (fun w hw hadj => by
        rcases (skelAdjK_iff_step rfl hw).mp hadj with hs | hs
        · exact Or.inr ((skelStepK_brS0_right hk i b w).mp hs)
        · exact Or.inl ((skelStepK_brS0_left i b w).mp hs))
    exact h.2
  have hoccU_step : ∀ (x : OccIdx φ) (r : Fin (k - 1)),
      (∃ t : Fin m, v t = .occU x r) →
      (∃ t : Fin m, v t = nextOccUK k hk φ x r) := by
    intro x r hx
    have h := skel_deg2_step_inC hm hv_inj hv_adj hv_skel hx
      (fun w hw hadj => by
        rcases (skelAdjK_iff_step rfl hw).mp hadj with hs | hs
        · exact Or.inr ((skelStepK_occU_right hk x r w).mp hs)
        · exact Or.inl ((skelStepK_occU_left hk x r w).mp hs))
    exact h.2
  have hoccPad_step : ∀ (x : OccIdx φ) (p : Fin ((k - 1) % 2)),
      (∃ t : Fin m, v t = .occPad x p) →
      (∃ t : Fin m, v t = nextAfterOccK k hk φ x) := by
    intro x p hx
    have h := skel_deg2_step_inC hm hv_inj hv_adj hv_skel hx
      (fun w hw hadj => by
        rcases (skelAdjK_iff_step rfl hw).mp hadj with hs | hs
        · exact Or.inr ((skelStepK_occPad_right hk x p w).mp hs)
        · exact Or.inl ((skelStepK_occPad_left hk x p w).mp hs))
    exact h.2
  have hblock : ∀ (x : OccIdx φ),
      (∃ t : Fin m, v t = .occU x ⟨0, by omega⟩) →
      (∀ r : Fin (k - 1), ∃ t : Fin m, v t = .occU x r) ∧
      (∃ t : Fin m, v t =
        if hp : (k - 1) % 2 = 1 then .occPad x ⟨0, by omega⟩ else .occU x ⟨k - 2, by omega⟩) ∧
      (∃ t : Fin m, v t = nextAfterOccK k hk φ x) := by
    intro x hx0
    have hall_r : ∀ (r : ℕ) (hr : r < k - 1), ∃ t : Fin m, v t = .occU x ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero => intro _; exact hx0
      | succ r ih =>
        intro hr
        have hstep := hoccU_step x ⟨r, by omega⟩ (ih (by omega))
        simpa [nextOccUK, hr] using hstep
    have hlast_u : ∃ t : Fin m, v t = .occU x ⟨k - 2, by omega⟩ := hall_r (k - 2) (by omega)
    have hlast_step := hoccU_step x ⟨k - 2, by omega⟩ hlast_u
    have hnot : ¬ (k - 2 + 1 < k - 1) := by omega
    refine ⟨fun r => hall_r r.val r.isLt, ?_, ?_⟩
    · split_ifs with hp
      · simpa [nextOccUK, hnot, hp] using hlast_step
      · exact hlast_u
    · by_cases hp : (k - 1) % 2 = 1
      · have hpad : ∃ t : Fin m, v t = .occPad x ⟨0, by omega⟩ := by
          simpa [nextOccUK, hnot, hp] using hlast_step
        exact hoccPad_step x ⟨0, by omega⟩ hpad
      · simpa [nextOccUK, hnot, hp] using hlast_step
  by_cases h0 : occCount φ i b = 0
  · refine ⟨fun q => absurd q.isLt (by omega), ?_, ?_⟩
    · simp only [branchEndK, h0, dite_true]; exact hbr
    · simpa [nextBrS0K, h0] using hnext_br
  · have hq_in : ∀ (q : ℕ) (hq : q < occCount φ i b),
        ∃ t : Fin m, v t = .occU ⟨i, b, ⟨q, hq⟩⟩ ⟨0, by omega⟩ := by
      intro q
      induction q with
      | zero =>
        intro hq
        simpa [nextBrS0K, h0] using hnext_br
      | succ q ih =>
        intro hq
        have hblk := hblock ⟨i, b, ⟨q, by omega⟩⟩ (ih (by omega))
        have hstep := hblk.2.2
        simpa [nextAfterOccK, hq] using hstep
    have hlast_blk := hblock ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩
      (hq_in (occCount φ i b - 1) (by omega))
    refine ⟨fun q r => (hblock ⟨i, b, q⟩ (hq_in q.val q.isLt)).1 r, ?_, ?_⟩
    · simpa [branchEndK, h0] using hlast_blk.2.1
    · have hnot : ¬ (occCount φ i b - 1 + 1 < occCount φ i b) := by omega
      simpa [nextAfterOccK, hnot] using hlast_blk.2.2


/-- Reverse propagation along branch `(i, b)`: if `branchEndK k hk φ i b` lies on a heavy
induced cycle `C`, then `brS0 i b` also lies on `C`. -/
private theorem brS0_inC_of_branchEnd
    {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → EmptyVertK k φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ t : Fin m, (emptyHardGraphK k φ hvars).Adj (v t) (v ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_skel : ∀ t : Fin m, isSkelK (v t) = true)
    (i : Fin φ.numVars) (b : Bool)
    (hend : ∃ t : Fin m, v t = branchEndK k hk φ i b) :
    ∃ t : Fin m, v t = .brS0 i b := by
  have hoccU_prev : ∀ (x : OccIdx φ) (r : Fin (k - 1)),
      (∃ t : Fin m, v t = .occU x r) →
      (∃ t : Fin m, v t = prevOccUK k hk φ x r) := by
    intro x r hx
    have h := skel_deg2_step_inC hm hv_inj hv_adj hv_skel hx
      (fun w hw hadj => by
        rcases (skelAdjK_iff_step rfl hw).mp hadj with hs | hs
        · exact Or.inr ((skelStepK_occU_right hk x r w).mp hs)
        · exact Or.inl ((skelStepK_occU_left hk x r w).mp hs))
    exact h.1
  have hoccPad_prev : ∀ (x : OccIdx φ) (p : Fin ((k - 1) % 2)),
      (∃ t : Fin m, v t = .occPad x p) →
      (∃ t : Fin m, v t = .occU x ⟨k - 2, by omega⟩) := by
    intro x p hx
    have h := skel_deg2_step_inC hm hv_inj hv_adj hv_skel hx
      (fun w hw hadj => by
        rcases (skelAdjK_iff_step rfl hw).mp hadj with hs | hs
        · exact Or.inr ((skelStepK_occPad_right hk x p w).mp hs)
        · exact Or.inl ((skelStepK_occPad_left hk x p w).mp hs))
    exact h.1
  have hblock_back : ∀ (x : OccIdx φ),
      (∃ t : Fin m, v t =
        if hp : (k - 1) % 2 = 1 then .occPad x ⟨0, by omega⟩ else .occU x ⟨k - 2, by omega⟩) →
      ∃ t : Fin m, v t = prevOccUK k hk φ x ⟨0, by omega⟩ := by
    intro x hlast
    have hlast_u : ∃ t : Fin m, v t = .occU x ⟨k - 2, by omega⟩ := by
      split_ifs at hlast with hp
      · exact hoccPad_prev x ⟨0, by omega⟩ hlast
      · exact hlast
    have hdown : ∀ (d : ℕ) (hd : d ≤ k - 2),
        ∃ t : Fin m, v t = .occU x ⟨k - 2 - d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; simpa using hlast_u
      | succ d ih =>
        intro hd
        have hstep := hoccU_prev x ⟨k - 2 - d, by omega⟩ (ih (by omega))
        have hpos : k - 2 - d ≠ 0 := by omega
        have hlt : d < k - 2 := by omega
        have heq : k - 2 - d - 1 = k - 2 - (d + 1) := by omega
        simpa [prevOccUK, hpos, hlt, heq] using hstep
    have h0 : ∃ t : Fin m, v t = .occU x ⟨0, by omega⟩ := by
      simpa [Nat.sub_self] using hdown (k - 2) le_rfl
    exact hoccU_prev x ⟨0, by omega⟩ h0
  by_cases h0 : occCount φ i b = 0
  · simpa [branchEndK, h0] using hend
  · have hq_down : ∀ (d : ℕ) (hd : d ≤ occCount φ i b - 1),
        ∃ t : Fin m, v t =
          let x : OccIdx φ := ⟨i, b, ⟨occCount φ i b - 1 - d, by omega⟩⟩
          if hp : (k - 1) % 2 = 1 then .occPad x ⟨0, by omega⟩ else .occU x ⟨k - 2, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa [branchEndK, h0] using hend
      | succ d ih =>
        intro hd
        have hprev := hblock_back ⟨i, b, ⟨occCount φ i b - 1 - d, by omega⟩⟩ (ih (by omega))
        have hpos : occCount φ i b - 1 - d ≠ 0 := by omega
        have heq : occCount φ i b - 1 - d - 1 = occCount φ i b - 1 - (d + 1) := by omega
        simpa [prevOccUK, hpos, heq] using hprev
    have hfirst := hblock_back ⟨i, b, ⟨0, by omega⟩⟩ (by
      simpa [Nat.sub_self] using hq_down (occCount φ i b - 1) le_rfl)
    simpa [prevOccUK] using hfirst

/-- Double-counting overflow on the cyclic bipartite clause gadget: if all `3 * (k - 1)`
occurrence vertices of a clause `c` lie on the cycle `C`, no cut assignment satisfies both
capacity bounds (`≤ k - 1` at each `occU` on `C` and `≤ k - 1` at each alive `clauseW c d`). -/
private theorem clause_cutCover_overflow
    {k : ℕ} (hk : 2 ≤ k) {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} {v : Fin m → EmptyVertK k φ}
    (hv_skel : ∀ t : Fin m, isSkelK (v t) = true)
    {M : Matching (EmptyVertK k φ)} {cutToC : EmptyVertK k φ → EmptyVertK k φ → Prop}
    (hM_acc : IsAcceptable (emptyHardGraphK k φ hvars) M)
    (hM_disj : ∀ i : Fin m, M.val (v i) = v i)
    (hcapC : ∀ i : Fin m,
      (open Classical in
        (((emptyHardGraphK k φ hvars).neighborFinset (v i)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k ≤ (emptyHardGraphK k φ hvars).degree w ∧
            cutToC (v i) w).card) ≤
      max (k - 1) ((emptyHardGraphK k φ hvars).degree (v i) - 2 * k))
    (hcapR : ∀ w : EmptyVertK k φ, (∀ j : Fin m, v j ≠ w) → M.val w = w →
      k ≤ (emptyHardGraphK k φ hvars).degree w →
      (open Classical in
        (((emptyHardGraphK k φ hvars).neighborFinset w).filter fun u =>
          (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w).card) ≤ k - 1)
    (c : Fin φ.clauses.length)
    (hall_onC : ∀ (j : Fin 3) (r : Fin (k - 1)), ∃ t : Fin m, v t = .occU (occIdxOf φ c j) r) :
    False := by
  let G := emptyHardGraphK k φ hvars
  have hW_offC : ∀ (d : Fin (3 * k - 4)) (t : Fin m), v t ≠ .clauseW c d := by
    intro d t ht
    have hsk := hv_skel t
    rw [ht] at hsk
    cases hsk
  have hW_nbr : ∀ (d : Fin (3 * k - 4)) (w : EmptyVertK k φ),
      G.Adj (.clauseW c d) w → ∃ (j : Fin 3) (r : Fin (k - 1)), w = .occU (occIdxOf φ c j) r := by
    intro d w hadj
    change emptyAdjK k φ hvars (.clauseW c d) w at hadj
    rcases hadj with hs | hs | hg | hg
    · exact False.elim (by cases w <;> exact hs)
    · exact False.elim (by cases w <;> exact hs)
    · exact False.elim (by cases w <;> exact hg)
    · cases w with
      | occU x r =>
        rcases hg with ⟨hc, _⟩
        refine ⟨(occPair φ x).2, r, ?_⟩
        congr 1
        have hinv := occIdxOf_occPair φ x
        rw [hc] at hinv
        exact hinv.symm
      | _ => exact False.elim hg
  have hW_unmatched : ∀ d : Fin (3 * k - 4), M.val (.clauseW c d) = .clauseW c d := by
    intro d
    rcases hM_acc (.clauseW c d) with hfix | hadj
    · exact hfix
    · exfalso
      obtain ⟨j, r, hw_eq⟩ := hW_nbr d (M.val (.clauseW c d)) hadj
      obtain ⟨t, ht⟩ := hall_onC j r
      have hvt_eq : v t = M.val (.clauseW c d) := ht.trans hw_eq.symm
      have hM_inv : M.val (v t) = .clauseW c d := by
        rw [hvt_eq]; exact M.property (.clauseW c d)
      have hM_fix := hM_disj t
      rw [hM_inv] at hM_fix
      exact hW_offC d t hM_fix.symm
  have hW_deg : ∀ d : Fin (3 * k - 4), k ≤ G.degree (.clauseW c d) := fun d =>
    (k_le_degreeK_iff k hk φ hvars (.clauseW c d)).mpr (Or.inr rfl)
  open Classical in
  let E : Finset ((Fin 3 × Fin (k - 1)) × Fin (3 * k - 4)) :=
    Finset.univ.filter fun e => clauseAdjK k e.1.1 e.1.2 e.2
  open Classical in
  let EC : Finset ((Fin 3 × Fin (k - 1)) × Fin (3 * k - 4)) :=
    E.filter fun e => cutToC (.occU (occIdxOf φ c e.1.1) e.1.2) (.clauseW c e.2)
  open Classical in
  let ER : Finset ((Fin 3 × Fin (k - 1)) × Fin (3 * k - 4)) :=
    E.filter fun e => ¬ cutToC (.occU (occIdxOf φ c e.1.1) e.1.2) (.clauseW c e.2)
  have hE_split : E.card = EC.card + ER.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hE_card : E.card = 3 * (k - 1) * (2 * k - 2) := by
    have hbij : E.card =
        ∑ p : Fin 3 × Fin (k - 1),
          (Finset.univ.filter fun d : Fin (3 * k - 4) => clauseAdjK k p.1 p.2 d).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact (Finset.mem_filter.mp he).2
      · intro e₁ _ e₂ _ h
        cases e₁; cases e₂; simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, h2⟩
        exact Prod.ext rfl (eq_of_heq h2)
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
    rw [hbij]
    have hconst : ∀ p : Fin 3 × Fin (k - 1),
        (Finset.univ.filter fun d : Fin (3 * k - 4) => clauseAdjK k p.1 p.2 d).card = 2 * k - 2 :=
      fun p => card_clauseAdjK_right k hk p.1 p.2
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul]
  have hEC_le : EC.card ≤ 3 * (k - 1) * (k - 1) := by
    have hsum : EC.card =
        ∑ p : Fin 3 × Fin (k - 1),
          (Finset.univ.filter fun d : Fin (3 * k - 4) =>
            clauseAdjK k p.1 p.2 d ∧
            cutToC (.occU (occIdxOf φ c p.1) p.2) (.clauseW c d)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_
      · intro e he
        simp only [EC, E, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact he
      · intro e₁ _ e₂ _ h
        cases e₁; cases e₂; simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, h2⟩
        exact Prod.ext rfl (eq_of_heq h2)
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        simp only [EC, E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hs
    rw [hsum]
    have hpt : ∀ p : Fin 3 × Fin (k - 1),
        (Finset.univ.filter fun d : Fin (3 * k - 4) =>
          clauseAdjK k p.1 p.2 d ∧
          cutToC (.occU (occIdxOf φ c p.1) p.2) (.clauseW c d)).card ≤ k - 1 := by
      intro p
      obtain ⟨t, ht⟩ := hall_onC p.1 p.2
      have hcap := hcapC t
      rw [ht] at hcap
      have hdeg_occ : G.degree (.occU (occIdxOf φ c p.1) p.2) = 2 * k :=
        degreeK_occU hk (occIdxOf φ c p.1) p.2
      rw [hdeg_occ, Nat.sub_self, Nat.max_eq_left (Nat.zero_le _)] at hcap
      refine le_trans ?_ hcap
      refine Finset.card_le_card_of_injOn (fun d => EmptyVertK.clauseW c d) ?_ ?_
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨?_, hW_offC d, hW_unmatched d, hW_deg d, hd.2⟩
        exact Or.inr (Or.inr (Or.inl ⟨by rw [occPair_occIdxOf], by rw [occPair_occIdxOf]; exact hd.1⟩))
      · intro d₁ _ d₂ _ hEq
        injection hEq
    calc
      ∑ p : Fin 3 × Fin (k - 1),
          (Finset.univ.filter fun d : Fin (3 * k - 4) =>
            clauseAdjK k p.1 p.2 d ∧
            cutToC (.occU (occIdxOf φ c p.1) p.2) (.clauseW c d)).card
          ≤ ∑ _p : Fin 3 × Fin (k - 1), (k - 1) := Finset.sum_le_sum (fun p _ => hpt p)
      _ = 3 * (k - 1) * (k - 1) := by
        simp [Finset.sum_const, Fintype.card_prod]
  have hER_le : ER.card ≤ (3 * k - 4) * (k - 1) := by
    have hsum : ER.card =
        ∑ d : Fin (3 * k - 4),
          (Finset.univ.filter fun p : Fin 3 × Fin (k - 1) =>
            clauseAdjK k p.1 p.2 d ∧
            ¬ cutToC (.occU (occIdxOf φ c p.1) p.2) (.clauseW c d)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun e _ => ⟨e.2, e.1⟩) ?_ ?_ ?_
      · intro e he
        simp only [ER, E, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact he
      · intro e₁ _ e₂ _ h
        cases e₁; cases e₂; simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, h2⟩
        exact Prod.ext (eq_of_heq h2) rfl
      · intro s hs
        refine ⟨(s.2, s.1), ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        simp only [ER, E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hs
    rw [hsum]
    have hpt : ∀ d : Fin (3 * k - 4),
        (Finset.univ.filter fun p : Fin 3 × Fin (k - 1) =>
          clauseAdjK k p.1 p.2 d ∧
          ¬ cutToC (.occU (occIdxOf φ c p.1) p.2) (.clauseW c d)).card ≤ k - 1 := by
      intro d
      have hcap := hcapR (.clauseW c d) (hW_offC d) (hW_unmatched d) (hW_deg d)
      refine le_trans ?_ hcap
      refine Finset.card_le_card_of_injOn
        (fun p : Fin 3 × Fin (k - 1) => EmptyVertK.occU (occIdxOf φ c p.1) p.2) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨?_, hall_onC p.1 p.2, hp.2⟩
        exact Or.inr (Or.inr (Or.inr ⟨by rw [occPair_occIdxOf], by rw [occPair_occIdxOf]; exact hp.1⟩))
      · intro p₁ _ p₂ _ hEq
        injection hEq with hx hr
        have hpair : occPair φ (occIdxOf φ c p₁.1) = occPair φ (occIdxOf φ c p₂.1) :=
          congrArg (occPair φ) hx
        rw [occPair_occIdxOf, occPair_occIdxOf] at hpair
        exact Prod.ext (congrArg Prod.snd hpair) hr
    calc
      ∑ d : Fin (3 * k - 4),
          (Finset.univ.filter fun p : Fin 3 × Fin (k - 1) =>
            clauseAdjK k p.1 p.2 d ∧
            ¬ cutToC (.occU (occIdxOf φ c p.1) p.2) (.clauseW c d)).card
          ≤ ∑ _d : Fin (3 * k - 4), (k - 1) := Finset.sum_le_sum (fun d _ => hpt d)
      _ = (3 * k - 4) * (k - 1) := by simp [Finset.sum_const]
  have h1 : 3 * (k - 1) * (2 * k - 2) ≤ 3 * (k - 1) * (k - 1) + (3 * k - 4) * (k - 1) := by
    omega
  have h2 : 3 * (k - 1) * (2 * k - 2) = (6 * k - 6) * (k - 1) := by
    have h2k : 2 * k - 2 = 2 * (k - 1) := by omega
    have h6k : 6 * k - 6 = 6 * (k - 1) := by omega
    rw [h2k, h6k]; ring
  have h3 : 3 * (k - 1) * (k - 1) + (3 * k - 4) * (k - 1) = (6 * k - 7) * (k - 1) := by
    have : 3 * (k - 1) + (3 * k - 4) = 6 * k - 7 := by omega
    rw [← Nat.add_mul, this]
  rw [h2, h3] at h1
  have hlt : (6 * k - 7) * (k - 1) < (6 * k - 6) * (k - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

/-- **Backward direction**: for every `k ≥ 2` and every 3-CNF formula `φ` with `0 < φ.numVars`,
`CutCoverOddCycle (emptyHardGraphK k φ hvars) k → φ.Satisfiable`. -/
theorem satisfiable_of_cutCoverOddCycle_emptyHardGraphK
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (hcc : CutCoverOddCycle (emptyHardGraphK k φ hvars) k) :
    φ.Satisfiable := by
  let G := emptyHardGraphK k φ hvars
  rcases hcc with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, cutToC,
    hM_acc, hM_disj, hcapC, hcapR⟩
  have hv_skel : ∀ t : Fin m, isSkelK (v t) = true := fun t =>
    (two_mul_le_degreeK_iff k hk φ hvars (v t)).mp (hv_heavy t)
  obtain ⟨hbackT_in, hin0_in⟩ := oddCycleK_contains_backV_and_inV0 hm hodd hv_adj hv_skel
  have hprevIn_adj : ∀ i : Fin φ.numVars, G.Adj (.inV i) (prevInK k φ i) := fun i =>
    Or.inr (Or.inl ((skelStepK_inV_left i (prevInK k φ i)).mpr rfl))
  have hinV_nbrs : ∀ (i : Fin φ.numVars) (w : EmptyVertK k φ),
      isSkelK w = true → G.Adj (.inV i) w →
      w = prevInK k φ i ∨ w = .brS0 i false ∨ w = .brS0 i true := by
    intro i w hw hadj
    rcases (skelAdjK_iff_step rfl hw).mp hadj with hs | hs
    · exact Or.inr ((skelStepK_inV_right i w).mp hs)
    · exact Or.inl ((skelStepK_inV_left i w).mp hs)
  have houtV_nbrs : ∀ (i : Fin φ.numVars) (w : EmptyVertK k φ),
      isSkelK w = true → G.Adj (.outV i) w →
      w = branchEndK k hk φ i false ∨ w = branchEndK k hk φ i true ∨ w = nextOutK k φ i := by
    intro i w hw hadj
    rcases (skelAdjK_iff_step rfl hw).mp hadj with hs | hs
    · exact Or.inr (Or.inr ((skelStepK_outV_right i w).mp hs))
    · rcases (skelStepK_outV_left hk i w).mp hs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  -- Induction along the variable chain: every `prevInK i` and `inV i` lie on `C`.
  have hchain : ∀ (i : ℕ) (hi : i < φ.numVars),
      (∃ t : Fin m, v t = prevInK k φ ⟨i, hi⟩) ∧
      (∃ t : Fin m, v t = .inV ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨?_, ?_⟩
      · simpa [prevInK] using hbackT_in
      · exact hin0_in
    | succ i ih =>
      intro hi
      obtain ⟨hpred_in, hin_in⟩ := ih (by omega)
      let iv : Fin φ.numVars := ⟨i, by omega⟩
      rcases hin_in with ⟨tin, htin⟩
      rcases hpred_in with ⟨tp, htp⟩
      obtain ⟨ta, tb, hab, ha_adj, hb_adj⟩ := cycleK_two_distinct_neighbors hm hv_adj tin
      rw [htin] at ha_adj hb_adj
      have hne_ab : v ta ≠ v tb := fun h => hab (hv_inj h)
      have hhas_br : ∃ b : Bool, ∃ t : Fin m, v t = .brS0 iv b := by
        rcases hinV_nbrs iv (v ta) (hv_skel ta) ha_adj with ha | ha | ha
        · rcases hinV_nbrs iv (v tb) (hv_skel tb) hb_adj with hb | hb | hb
          · exact absurd (ha.trans hb.symm) hne_ab
          · exact ⟨false, tb, hb⟩
          · exact ⟨true, tb, hb⟩
        · exact ⟨false, ta, ha⟩
        · exact ⟨true, ta, ha⟩
      rcases hhas_br with ⟨b, tbr, htbr⟩
      have hnot_opp : ¬ ∃ t : Fin m, v t = .brS0 iv (!b) := by
        rintro ⟨topp, htopp⟩
        have hadj_p : G.Adj (v tin) (v tp) := by rw [htin, htp]; exact hprevIn_adj iv
        have hadj_b : G.Adj (v tin) (v tbr) := by rw [htin, htbr]; exact Or.inl rfl
        have hadj_o : G.Adj (v tin) (v topp) := by rw [htin, htopp]; exact Or.inl rfl
        have hne_pb : tp ≠ tbr := fun h => by
          have := htp.symm.trans ((congrArg v h).trans htbr)
          unfold prevInK at this; split_ifs at this
        have hne_po : tp ≠ topp := fun h => by
          have := htp.symm.trans ((congrArg v h).trans htopp)
          unfold prevInK at this; split_ifs at this
        have hne_bo : tbr ≠ topp := fun h => by
          have := htbr.symm.trans ((congrArg v h).trans htopp)
          injection this with _ hb; cases b <;> cases hb
        exact cycleK_not_three_neighbors hm hv_ind hne_pb hne_po hne_bo hadj_p hadj_b hadj_o
      have hbr_prop := branch_inC_of_brS0 hk hm hv_inj hv_adj hv_skel iv b ⟨tbr, htbr⟩
      have hnot_end_opp : ¬ ∃ t : Fin m, v t = branchEndK k hk φ iv (!b) := fun h =>
        hnot_opp (brS0_inC_of_branchEnd hk hm hv_inj hv_adj hv_skel iv (!b) h)
      rcases hbr_prop.2.2 with ⟨tout, htout⟩
      obtain ⟨tc, td, hcd, hc_adj, hd_adj⟩ := cycleK_two_distinct_neighbors hm hv_adj tout
      rw [htout] at hc_adj hd_adj
      have hne_cd : v tc ≠ v td := fun h => hcd (hv_inj h)
      have hnext_in : ∃ t : Fin m, v t = nextOutK k φ iv := by
        have hcase : ∀ (t : Fin m), G.Adj (.outV iv) (v t) →
            v t = branchEndK k hk φ iv b ∨ v t = nextOutK k φ iv := by
          intro t ht
          rcases houtV_nbrs iv (v t) (hv_skel t) ht with h1 | h1 | h1
          · cases b
            · exact Or.inl h1
            · exact absurd ⟨t, h1⟩ hnot_end_opp
          · cases b
            · exact absurd ⟨t, h1⟩ hnot_end_opp
            · exact Or.inl h1
          · exact Or.inr h1
        rcases hcase tc hc_adj with hc | hc <;> rcases hcase td hd_adj with hd | hd
        · exact absurd (hc.trans hd.symm) hne_cd
        · exact ⟨td, hd⟩
        · exact ⟨tc, hc⟩
        · exact ⟨tc, hc⟩
      have hlink_in : ∃ t : Fin m, v t = .linkV ⟨i, by omega⟩ := by
        simpa [nextOutK, iv, hi] using hnext_in
      have hnext_inV : ∃ t : Fin m, v t = .inV ⟨i + 1, hi⟩ := by
        have h := skel_deg2_step_inC hm hv_inj hv_adj hv_skel hlink_in
          (fun w hw hadj => by
            rcases (skelAdjK_iff_step rfl hw).mp hadj with hs | hs
            · exact Or.inr ((skelStepK_linkV_right ⟨i, by omega⟩ w).mp hs)
            · exact Or.inl ((skelStepK_linkV_left ⟨i, by omega⟩ w).mp hs))
        exact h.2
      refine ⟨?_, hnext_inV⟩
      simpa [prevInK] using hlink_in
  -- Extract the truth assignment `α`.
  have hvar_choice : ∀ i : Fin φ.numVars,
      ∃ b : Bool, (∃ t : Fin m, v t = .brS0 i b) ∧ ¬ (∃ t : Fin m, v t = .brS0 i (!b)) := by
    intro i
    obtain ⟨⟨tp, htp⟩, ⟨tin, htin⟩⟩ := hchain i.val i.isLt
    obtain ⟨ta, tb, hab, ha_adj, hb_adj⟩ := cycleK_two_distinct_neighbors hm hv_adj tin
    rw [htin] at ha_adj hb_adj
    have hne_ab : v ta ≠ v tb := fun h => hab (hv_inj h)
    have hhas : ∃ b : Bool, ∃ t : Fin m, v t = .brS0 i b := by
      rcases hinV_nbrs i (v ta) (hv_skel ta) ha_adj with ha | ha | ha
      · rcases hinV_nbrs i (v tb) (hv_skel tb) hb_adj with hb | hb | hb
        · exact absurd (ha.trans hb.symm) hne_ab
        · exact ⟨false, tb, hb⟩
        · exact ⟨true, tb, hb⟩
      · exact ⟨false, ta, ha⟩
      · exact ⟨true, ta, ha⟩
    rcases hhas with ⟨b, tbr, htbr⟩
    refine ⟨b, ⟨tbr, htbr⟩, ?_⟩
    rintro ⟨topp, htopp⟩
    have hadj_p : G.Adj (v tin) (v tp) := by rw [htin, htp]; exact hprevIn_adj i
    have hadj_b : G.Adj (v tin) (v tbr) := by rw [htin, htbr]; exact Or.inl rfl
    have hadj_o : G.Adj (v tin) (v topp) := by rw [htin, htopp]; exact Or.inl rfl
    have hne_pb : tp ≠ tbr := fun h => by
      have := htp.symm.trans ((congrArg v h).trans htbr)
      unfold prevInK at this; split_ifs at this
    have hne_po : tp ≠ topp := fun h => by
      have := htp.symm.trans ((congrArg v h).trans htopp)
      unfold prevInK at this; split_ifs at this
    have hne_bo : tbr ≠ topp := fun h => by
      have := htbr.symm.trans ((congrArg v h).trans htopp)
      injection this with _ hb; cases b <;> cases hb
    exact cycleK_not_three_neighbors hm hv_ind hne_pb hne_po hne_bo hadj_p hadj_b hadj_o
  let α : Fin φ.numVars → Bool := fun i => Classical.choose (hvar_choice i)
  have hα_in : ∀ i : Fin φ.numVars, ∃ t : Fin m, v t = .brS0 i (α i) :=
    fun i => (Classical.choose_spec (hvar_choice i)).1
  refine ⟨α, fun c => ?_⟩
  by_contra hunsat
  have hall_onC : ∀ (j : Fin 3) (r : Fin (k - 1)),
      ∃ t : Fin m, v t = .occU (occIdxOf φ c j) r := by
    intro j r
    let x := occIdxOf φ c j
    have hlit_false : α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 := fun h => hunsat ⟨j, h⟩
    have hspec := occPair_spec φ x
    rw [occPair_occIdxOf] at hspec
    have hv_eq : (φ.clauses[c] j).1 = x.1 := congrArg Prod.fst hspec
    have hb_eq : (φ.clauses[c] j).2 = !x.2.1 := congrArg Prod.snd hspec
    rw [hv_eq, hb_eq] at hlit_false
    have hx_pol : x.2.1 = α x.1 := by
      cases h1 : x.2.1 <;> cases h2 : α x.1 <;> simp_all
    have hbr := hα_in x.1
    rw [← hx_pol] at hbr
    have hprop := branch_inC_of_brS0 hk hm hv_inj hv_adj hv_skel x.1 x.2.1 hbr
    exact hprop.1 x.2.2 r
  exact clause_cutCover_overflow hk hv_skel hM_acc hM_disj hcapC hcapR c hall_onC

/-! ## Section 5: Main Complexity Equivalence Theorems (all `k ≥ 2`, max degree `2k`) -/

/-- **Main reduction 1 (`CutCoverEmptyOddCycle`)**: for every `k ≥ 2` and every 3-CNF formula `φ`
with `0 < φ.numVars`, `CutCoverEmptyOddCycle (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable`. -/
theorem cutCoverEmptyOddCycle_emptyHardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverEmptyOddCycle (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable :=
  ⟨fun h =>
      satisfiable_of_cutCoverOddCycle_emptyHardGraphK k hk φ hvars
        (vecCutCoverOddCycle_of_vecCutCoverHeavyM
          (vecCutCoverHeavyM_of_vecCutCoverEmptyOddCycle h)),
    cutCoverEmptyOddCycle_emptyHardGraphK_of_satisfiable k hk φ hvars⟩

/-- **Main reduction 2 (`CutCoverHeavyM`)**: for every `k ≥ 2` and every 3-CNF formula `φ`
with `0 < φ.numVars`, `CutCoverHeavyM (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable`. -/
theorem cutCoverHeavyM_emptyHardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverHeavyM (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable :=
  ⟨fun h =>
      satisfiable_of_cutCoverOddCycle_emptyHardGraphK k hk φ hvars
        (vecCutCoverOddCycle_of_vecCutCoverHeavyM h),
    fun h =>
      vecCutCoverHeavyM_of_vecCutCoverEmptyOddCycle
        (cutCoverEmptyOddCycle_emptyHardGraphK_of_satisfiable k hk φ hvars h)⟩

/-- **Main reduction 3 (`CutCoverOddCycle`)**: for every `k ≥ 2` and every 3-CNF formula `φ`
with `0 < φ.numVars`, `CutCoverOddCycle (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable`. -/
theorem cutCoverOddCycle_emptyHardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverOddCycle (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable :=
  ⟨satisfiable_of_cutCoverOddCycle_emptyHardGraphK k hk φ hvars,
    fun h =>
      vecCutCoverOddCycle_of_vecCutCoverHeavyM
        (vecCutCoverHeavyM_of_vecCutCoverEmptyOddCycle
          (cutCoverEmptyOddCycle_emptyHardGraphK_of_satisfiable k hk φ hvars h))⟩

/-- **Main reduction 4 (`¬ WeakEmptyConvBound`)**: for every `k ≥ 2` and every 3-CNF formula `φ`
with `0 < φ.numVars`, `¬ WeakEmptyConvBound (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable`. -/
theorem not_weakEmptyConvBound_emptyHardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakEmptyConvBound (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable := by
  constructor
  · intro hnot
    by_contra hunsat
    have hnoM : ¬ CutCoverHeavyM (emptyHardGraphK k φ hvars) k := fun hM =>
      hunsat ((cutCoverHeavyM_emptyHardGraphK_iff k hk φ hvars).mp hM)
    exact hnot (weakEmptyConvBound_of_not_cutCoverHeavyM_of_deg_lt_three_mul
      (emptyHardGraphK_degree_lt_three_mul k hk φ hvars) hnoM)
  · intro hsat
    exact not_weakEmptyConvBound_of_cutCoverEmptyOddCycle (by omega)
      (cutCoverEmptyOddCycle_emptyHardGraphK_of_satisfiable k hk φ hvars hsat)

/-- **Main reduction 5 (`WeakEmptyConvBound`, coNP-hard form)**: for every `k ≥ 2` and every
3-CNF formula `φ` with `0 < φ.numVars`,
`WeakEmptyConvBound (emptyHardGraphK k φ hvars) k ↔ ¬ φ.Satisfiable`. -/
theorem weakEmptyConvBound_emptyHardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    WeakEmptyConvBound (emptyHardGraphK k φ hvars) k ↔ ¬ φ.Satisfiable := by
  rw [← not_weakEmptyConvBound_emptyHardGraphK_iff k hk φ hvars, not_not]

/-- **Main reduction 6 (`¬ WeakConvBound`)**: for every `k ≥ 2` and every 3-CNF formula `φ`
with `0 < φ.numVars`, `¬ WeakConvBound (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable`. -/
theorem not_weakConvBound_emptyHardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable := by
  rw [weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul (by omega)
    (emptyHardGraphK_degree_lt_three_mul k hk φ hvars), not_not]
  exact cutCoverOddCycle_emptyHardGraphK_iff k hk φ hvars

/-- **Main reduction 7 (`WeakConvBound`, coNP-hard form)**: for every `k ≥ 2` and every
3-CNF formula `φ` with `0 < φ.numVars`,
`WeakConvBound (emptyHardGraphK k φ hvars) k ↔ ¬ φ.Satisfiable`. -/
theorem weakConvBound_emptyHardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    WeakConvBound (emptyHardGraphK k φ hvars) k ↔ ¬ φ.Satisfiable := by
  rw [← not_weakConvBound_emptyHardGraphK_iff k hk φ hvars, not_not]

end Roommates.Convergence.WeakEmptyHardnessK
