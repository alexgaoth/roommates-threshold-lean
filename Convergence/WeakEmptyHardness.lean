import Convergence.WeakEmptyExact
import Convergence.WeakHardness

/-!
# Degree-4 3-SAT Reduction for Empty-Start and General Weak `2`-Convergence

For every 3-CNF formula `φ : Formula` with `0 < φ.numVars`, we construct an explicit linear-size
simple graph `emptyHardGraph4 φ hvars` (with decidable adjacency) on `EmptyVert4 φ` using a
zero-drain `K_{3,2}` clause gadget such that:
- `Fintype.card (EmptyVert4 φ) = 13 * φ.numVars + 14 * φ.clauses.length + 3`
  (`≤ 16 * (φ.numVars + φ.clauses.length)`),
- `∀ v, (emptyHardGraph4 φ hvars).degree v ≤ 4` (attained at `backV false`),
- `CutCoverEmptyOddCycle (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable`,
- `CutCoverHeavyM (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable`,
- `CutCoverOddCycle (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable`,
- `¬ WeakEmptyConvBound (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable`
  (combining forward `CutCoverEmptyOddCycle` with public
  `WeakEmptyExact.not_weakEmptyConvBound_of_cutCoverEmptyOddCycle` and backward `¬ CutCoverHeavyM`
  with public Theorem 15 `WeakEmptyExact.weakEmptyConvBound_of_not_cutCoverHeavyM_of_deg_lt_three_mul`),
- `¬ WeakConvBound (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable`
  (via public Theorem 13 `WeakExact.weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul`).

Motivation (outside Lean; hand argument + finite tests): on the earlier `Δ ≤ 5`
(`WeakHardness.lean`) and `Δ ≤ 4` (`WeakHardnessDeg4.lean`) constructions, `CutCoverEmptyOddCycle`
collapses to 2-true-literals-per-clause (`2T-SAT`, equivalent to 2-SAT, hence in `P`), because an
unmatched clause vertex cannot absorb two falsified literals alongside saturated drains. Here, the
zero-drain `K_{3,2}` clause gadget forces every falsified clause to overflow `3 * 2 = 6 > 3 + 2 = 5`
even under arbitrary matchings, while every satisfied clause (`≤ 2` on-cycle occurrences) is covered
from `M = emptyMatching`.

Three standard complexity-theoretic facts remain external to Lean:
1. 3-SAT is NP-complete.
2. The graph `emptyHardGraph4 φ hvars` is constructed in polynomial time in `φ`.
3. `CutCoverEmptyOddCycle G 2`, `CutCoverHeavyM G 2`, and `CutCoverOddCycle G 2` belong to NP.

Combined with those external facts, this file gives NP-completeness of `CutCoverEmptyOddCycle G 2`,
`CutCoverHeavyM G 2`, and `CutCoverOddCycle G 2` on `Δ ≤ 4`, coNP-completeness of
`WeakConvBound G 2` on `Δ < 6` (coNP-hardness on `Δ ≤ 4` and on all graphs), and coNP-hardness of
`WeakEmptyConvBound G 2` on `Δ ≤ 4` and on all graphs. Sharpness against `Δ ≤ 3` relies on public
theorems outside this file (e.g. `StrongChar.strongConvBound_iff_highDeg_acyclic`,
`WeakHardnessDeg4.weakConvBound_of_degree_lt_two_mul`, or
`WeakEmptyExact.weakEmptyConvBound_of_not_cutCoverHeavyM_of_deg_lt_three_mul`, each giving
`WeakEmptyConvBound G 2` whenever `∀ v, G.degree v ≤ 3`). This file does not establish
coNP-membership of `WeakEmptyConvBound G 2` on general `Δ < 6` graphs, nor does it treat `k ≥ 3`.
-/

namespace Roommates.Convergence.WeakEmptyHardness

open Roommates Roommates.Convergence Roommates.Convergence.WeakThresholds
  Roommates.Convergence.WeakChar Roommates.Convergence.WeakExact
  Roommates.Convergence.WeakEmptyExact
open Roommates.Convergence.WeakHardness
  (occCount OccIdx occPair occPair_mem_litOccs occPair_spec occPair_injective occPair_surjective
   occEquiv occIdxOf occPair_occIdxOf occIdxOf_occPair occIdxOf_injective card_occIdx)
open Roommates.Complexity (Formula)

/-! ## Section 1: Vertex Type and Exact Cardinality -/

/-- Vertices of the zero-drain `K_{3,2}` degree-4 empty-start hardness graph `emptyHardGraph4`. -/
inductive EmptyVert4 (φ : Formula) where
  | inV      (i : Fin φ.numVars)
  | outV     (i : Fin φ.numVars)
  | linkV    (j : Fin (φ.numVars - 1))
  | backV    (b : Bool)
  | brS0     (i : Fin φ.numVars) (b : Bool)
  | occU     (x : OccIdx φ)
  | occPad   (x : OccIdx φ)
  | clauseW  (c : Fin φ.clauses.length) (d : Bool)
  | inLeaf   (i : Fin φ.numVars)
  | outLeaf  (i : Fin φ.numVars)
  | linkLeaf (j : Fin (φ.numVars - 1)) (l : Bool)
  | backLeaf (b : Bool) (l : Bool)
  | brS0Leaf (i : Fin φ.numVars) (b : Bool) (l : Bool)
  | padLeaf  (x : OccIdx φ) (l : Bool)
  deriving DecidableEq

/-- Explicit equivalence from `EmptyVert4 φ` to a sum of standard finite types. -/
private def emptyVert4Equiv (φ : Formula) :
    EmptyVert4 φ ≃
      (Fin φ.numVars ⊕ Fin φ.numVars ⊕ Fin (φ.numVars - 1) ⊕ Bool ⊕
       (Fin φ.numVars × Bool) ⊕ OccIdx φ ⊕ OccIdx φ) ⊕
      ((Fin φ.clauses.length × Bool) ⊕ Fin φ.numVars ⊕ Fin φ.numVars ⊕
       (Fin (φ.numVars - 1) × Bool) ⊕ (Bool × Bool) ⊕
       (Fin φ.numVars × Bool × Bool) ⊕ (OccIdx φ × Bool)) where
  toFun
    | .inV i          => .inl (.inl i)
    | .outV i         => .inl (.inr (.inl i))
    | .linkV j        => .inl (.inr (.inr (.inl j)))
    | .backV b        => .inl (.inr (.inr (.inr (.inl b))))
    | .brS0 i b       => .inl (.inr (.inr (.inr (.inr (.inl (i, b))))))
    | .occU x         => .inl (.inr (.inr (.inr (.inr (.inr (.inl x))))))
    | .occPad x       => .inl (.inr (.inr (.inr (.inr (.inr (.inr x))))))
    | .clauseW c d    => .inr (.inl (c, d))
    | .inLeaf i       => .inr (.inr (.inl i))
    | .outLeaf i      => .inr (.inr (.inr (.inl i)))
    | .linkLeaf j l   => .inr (.inr (.inr (.inr (.inl (j, l)))))
    | .backLeaf b l   => .inr (.inr (.inr (.inr (.inr (.inl (b, l))))))
    | .brS0Leaf i b l => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, b, l)))))))
    | .padLeaf x l    => .inr (.inr (.inr (.inr (.inr (.inr (.inr (x, l)))))))
  invFun
    | .inl (.inl i) => .inV i
    | .inl (.inr (.inl i)) => .outV i
    | .inl (.inr (.inr (.inl j))) => .linkV j
    | .inl (.inr (.inr (.inr (.inl b)))) => .backV b
    | .inl (.inr (.inr (.inr (.inr (.inl (i, b)))))) => .brS0 i b
    | .inl (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => .occU x
    | .inl (.inr (.inr (.inr (.inr (.inr (.inr x)))))) => .occPad x
    | .inr (.inl (c, d)) => .clauseW c d
    | .inr (.inr (.inl i)) => .inLeaf i
    | .inr (.inr (.inr (.inl i))) => .outLeaf i
    | .inr (.inr (.inr (.inr (.inl (j, l))))) => .linkLeaf j l
    | .inr (.inr (.inr (.inr (.inr (.inl (b, l)))))) => .backLeaf b l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, b, l))))))) => .brS0Leaf i b l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (x, l))))))) => .padLeaf x l
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with (i | i | j | b | ⟨i, b⟩ | x | x) |
      (⟨c, d⟩ | i | i | ⟨j, l⟩ | ⟨b, l⟩ | ⟨i, b, l⟩ | ⟨x, l⟩) <;> rfl

instance instFintypeEmptyVert4 (φ : Formula) : Fintype (EmptyVert4 φ) :=
  Fintype.ofEquiv _ (emptyVert4Equiv φ).symm

/-- Exact vertex count of `EmptyVert4 φ` for every formula with `0 < φ.numVars`. -/
theorem card_emptyVert4_eq (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (EmptyVert4 φ) = 13 * φ.numVars + 14 * φ.clauses.length + 3 := by
  rw [Fintype.card_congr (emptyVert4Equiv φ)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_occIdx]
  omega

/-- Linear vertex-count upper bound `≤ 16 * (φ.numVars + φ.clauses.length)`. -/
theorem card_emptyVert4_le (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (EmptyVert4 φ) ≤ 16 * (φ.numVars + φ.clauses.length) := by
  rw [card_emptyVert4_eq φ hvars]; omega

/-! ## Section 2: Skeleton Step, Gadget Edges, and `emptyHardGraph4` -/

/-- Indicator of skeleton (degree-`4`, heavy) vertices in `EmptyVert4 φ`. -/
def isSkelE {φ : Formula} : EmptyVert4 φ → Bool
  | .inV _     => true
  | .outV _    => true
  | .linkV _   => true
  | .backV _   => true
  | .brS0 _ _  => true
  | .occU _    => true
  | .occPad _  => true
  | _          => false

/-- Directed successor relation along the diamond-ring skeleton of `emptyHardGraph4`. -/
def skelStepE (φ : Formula) (hvars : 0 < φ.numVars) : EmptyVert4 φ → EmptyVert4 φ → Prop
  | .inV i, .brS0 j _ => i = j
  | .brS0 i b, v =>
      if h0 : occCount φ i b = 0 then v = .outV i
      else v = .occU ⟨i, b, ⟨0, Nat.pos_of_ne_zero h0⟩⟩
  | .occU x, v => v = .occPad x
  | .occPad ⟨i, b, q⟩, v =>
      if hq : q.1 + 1 < occCount φ i b then
        v = .occU ⟨i, b, ⟨q.1 + 1, hq⟩⟩
      else
        v = .outV i
  | .outV i, v =>
      if hi : i.1 + 1 < φ.numVars then v = .linkV ⟨i.1, by omega⟩
      else v = .backV false
  | .linkV j, .inV i => i.1 = j.1 + 1
  | .backV false, .backV true => True
  | .backV true, .inV i => i.1 = 0
  | _, _ => False

instance instDecidableRelSkelStepE (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (skelStepE φ hvars) := by
  intro u v
  cases u with
  | inV i => cases v <;> simp only [skelStepE] <;> infer_instance
  | brS0 i b => simp only [skelStepE]; split_ifs <;> infer_instance
  | occU x => simp only [skelStepE]; infer_instance
  | occPad x => rcases x with ⟨i, b, q⟩; simp only [skelStepE]; split_ifs <;> infer_instance
  | outV i => simp only [skelStepE]; split_ifs <;> infer_instance
  | linkV j => cases v <;> simp only [skelStepE] <;> infer_instance
  | backV b =>
    cases b <;> cases v with
    | backV b' => cases b' <;> (simp only [skelStepE]; infer_instance)
    | _ => simp only [skelStepE]; infer_instance
  | _ => simp only [skelStepE]; exact isFalse id

/-- Directed edge from a skeleton vertex to a non-skeleton vertex (`clauseW` or leaf). -/
def gadgetEdgeE (φ : Formula) : EmptyVert4 φ → EmptyVert4 φ → Prop
  | .inV i, .inLeaf j => i = j
  | .outV i, .outLeaf j => i = j
  | .linkV j, .linkLeaf j' _ => j = j'
  | .backV b, .backLeaf b' _ => b = b'
  | .brS0 i b, .brS0Leaf j b' _ => i = j ∧ b = b'
  | .occU x, .clauseW c _ => (occPair φ x).1 = c
  | .occPad x, .padLeaf x' _ => x = x'
  | _, _ => False

instance instDecidableRelGadgetEdgeE (φ : Formula) : DecidableRel (gadgetEdgeE φ) := by
  intro u v
  cases u <;> cases v <;> simp only [gadgetEdgeE] <;> infer_instance

private theorem skelStepE_isSkel {φ : Formula} {hvars : 0 < φ.numVars}
    {u v : EmptyVert4 φ} (h : skelStepE φ hvars u v) :
    isSkelE u = true ∧ isSkelE v = true := by
  cases u with
  | inV i => cases v <;> simp [skelStepE, isSkelE] at h ⊢
  | brS0 i b => simp only [skelStepE] at h; split_ifs at h <;> subst h <;> simp [isSkelE]
  | occU x => simp only [skelStepE] at h; subst h; simp [isSkelE]
  | occPad x => rcases x with ⟨i, b, q⟩; simp only [skelStepE] at h; split_ifs at h <;> subst h <;> simp [isSkelE]
  | outV i => simp only [skelStepE] at h; split_ifs at h <;> subst h <;> simp [isSkelE]
  | linkV j => cases v <;> simp [skelStepE, isSkelE] at h ⊢
  | backV b =>
    cases b <;> cases v with
    | backV b' => cases b' <;> simp [skelStepE, isSkelE] at h ⊢
    | _ => simp [skelStepE, isSkelE] at h ⊢
  | _ => simp [skelStepE] at h

private theorem skelStepE_ne {φ : Formula} {hvars : 0 < φ.numVars}
    {u v : EmptyVert4 φ} (h : skelStepE φ hvars u v) : u ≠ v := by
  intro heq; subst heq
  cases u with
  | inV _ | linkV _ | occU _ => simp [skelStepE] at h
  | backV b => cases b <;> simp [skelStepE] at h
  | brS0 i b => simp only [skelStepE] at h; split_ifs at h
  | occPad x => rcases x with ⟨i, b, q⟩; simp only [skelStepE] at h; split_ifs at h
  | outV i => simp only [skelStepE] at h; split_ifs at h
  | _ => simp [skelStepE] at h

private theorem gadgetEdgeE_isSkel {φ : Formula} {u v : EmptyVert4 φ}
    (h : gadgetEdgeE φ u v) : isSkelE u = true ∧ isSkelE v = false := by
  cases u <;> cases v <;> simp [gadgetEdgeE, isSkelE] at h ⊢

/-- Symmetric adjacency relation of `emptyHardGraph4 φ hvars`. -/
def emptyAdj4 (φ : Formula) (hvars : 0 < φ.numVars) (u v : EmptyVert4 φ) : Prop :=
  skelStepE φ hvars u v ∨ skelStepE φ hvars v u ∨ gadgetEdgeE φ u v ∨ gadgetEdgeE φ v u

instance instDecidableRelEmptyAdj4 (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (emptyAdj4 φ hvars) := by
  intro u v; unfold emptyAdj4; infer_instance

/-- The explicit linear-size, maximum-degree-`4` empty-start hardness graph. -/
def emptyHardGraph4 (φ : Formula) (hvars : 0 < φ.numVars) : SimpleGraph (EmptyVert4 φ) where
  Adj := emptyAdj4 φ hvars
  symm := by
    intro u v h
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  loopless := by
    intro u h
    rcases h with h | h | h | h
    · exact skelStepE_ne h rfl
    · exact skelStepE_ne h rfl
    · have ⟨h1, h2⟩ := gadgetEdgeE_isSkel h; rw [h1] at h2; cases h2
    · have ⟨h1, h2⟩ := gadgetEdgeE_isSkel h; rw [h1] at h2; cases h2

instance instDecidableRelEmptyHardGraph4 (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (emptyHardGraph4 φ hvars).Adj :=
  instDecidableRelEmptyAdj4 φ hvars

/-! ### Skeleton Navigation Helpers and Exact Step Characterizations -/

/-- The last skeleton vertex on branch `(i, b)` before `outV i`. -/
def branchEndE (φ : Formula) (i : Fin φ.numVars) (b : Bool) : EmptyVert4 φ :=
  if h0 : occCount φ i b = 0 then .brS0 i b
  else .occPad ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩

/-- Unique skeleton predecessor of `inV i`. -/
def prevInE (φ : Formula) (i : Fin φ.numVars) : EmptyVert4 φ :=
  if hi : 0 < i.1 then .linkV ⟨i.1 - 1, by omega⟩ else .backV true

/-- Unique skeleton successor of `outV i`. -/
def nextOutE (φ : Formula) (i : Fin φ.numVars) : EmptyVert4 φ :=
  if hi : i.1 + 1 < φ.numVars then .linkV ⟨i.1, by omega⟩ else .backV false

/-- Unique skeleton successor of `brS0 i b`. -/
def nextBrS0E (φ : Formula) (i : Fin φ.numVars) (b : Bool) : EmptyVert4 φ :=
  if h0 : occCount φ i b = 0 then .outV i
  else .occU ⟨i, b, ⟨0, Nat.pos_of_ne_zero h0⟩⟩

/-- Unique skeleton predecessor of `occU x`. -/
def prevOccUE (φ : Formula) (x : OccIdx φ) : EmptyVert4 φ :=
  if hq : 0 < x.2.2.1 then .occPad ⟨x.1, x.2.1, ⟨x.2.2.1 - 1, by omega⟩⟩
  else .brS0 x.1 x.2.1

/-- Unique skeleton successor of `occPad x`. -/
def nextOccPadE (φ : Formula) (x : OccIdx φ) : EmptyVert4 φ :=
  if hq : x.2.2.1 + 1 < occCount φ x.1 x.2.1 then
    .occU ⟨x.1, x.2.1, ⟨x.2.2.1 + 1, hq⟩⟩
  else .outV x.1

private theorem branchEndE_ne {φ : Formula} {i : Fin φ.numVars} :
    branchEndE φ i false ≠ branchEndE φ i true := by
  unfold branchEndE; split_ifs <;> intro h <;> cases h

private theorem skelStepE_to_brS0_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {u : EmptyVert4 φ} {i : Fin φ.numVars} {b : Bool} :
    skelStepE φ hvars u (.brS0 i b) ↔ u = .inV i := by
  cases u with
  | inV j => simp [skelStepE, eq_comm]
  | brS0 _ _ | outV _ => simp only [skelStepE]; split_ifs <;> simp
  | occPad x => rcases x with ⟨_, _, _⟩; simp only [skelStepE]; split_ifs <;> simp
  | occU _ | linkV _ => simp [skelStepE]
  | backV b' => cases b' <;> simp [skelStepE]
  | _ => simp [skelStepE]

private theorem skelStepE_to_outV_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {u : EmptyVert4 φ} {i : Fin φ.numVars} :
    skelStepE φ hvars u (.outV i) ↔ u = branchEndE φ i false ∨ u = branchEndE φ i true := by
  constructor
  · intro h
    cases u with
    | brS0 j b =>
      simp only [skelStepE] at h
      split_ifs at h with h0
      · cases h; cases b
        · left; simp [branchEndE, h0]
        · right; simp [branchEndE, h0]
    | occPad x =>
      rcases x with ⟨j, b, q⟩
      simp only [skelStepE] at h
      split_ifs at h with hq
      cases h
      have hne : occCount φ i b ≠ 0 := by omega
      have hqeq : q = ⟨occCount φ i b - 1, by omega⟩ := by apply Fin.ext; dsimp; omega
      cases b
      · left; simp [branchEndE, hne, hqeq]
      · right; simp [branchEndE, hne, hqeq]
    | outV _ => simp only [skelStepE] at h; split_ifs at h
    | inV _ | occU _ | linkV _ => simp [skelStepE] at h
    | backV b => cases b <;> simp [skelStepE] at h
    | _ => simp [skelStepE] at h
  · intro h
    rcases h with rfl | rfl
    · simp only [branchEndE]
      split_ifs with h0
      · simp [skelStepE, h0]
      · have hnot : ¬ (occCount φ i false - 1 + 1 < occCount φ i false) := by omega
        simp [skelStepE, hnot]
    · simp only [branchEndE]
      split_ifs with h0
      · simp [skelStepE, h0]
      · have hnot : ¬ (occCount φ i true - 1 + 1 < occCount φ i true) := by omega
        simp [skelStepE, hnot]

private theorem skelStepE_to_inV_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {u : EmptyVert4 φ} {i : Fin φ.numVars} :
    skelStepE φ hvars u (.inV i) ↔ u = prevInE φ i := by
  constructor
  · intro h
    cases u with
    | linkV j =>
      simp only [skelStepE] at h
      have hi : 0 < i.1 := by omega
      simp only [prevInE, hi, dite_true]
      congr 1; apply Fin.ext; dsimp; omega
    | backV b =>
      cases b
      · simp [skelStepE] at h
      · simp only [skelStepE] at h
        have hi : ¬ (0 < i.1) := by omega
        simp [prevInE, hi]
    | brS0 _ _ | outV _ => simp only [skelStepE] at h; split_ifs at h
    | occPad x => rcases x with ⟨_, _, _⟩; simp only [skelStepE] at h; split_ifs at h
    | inV _ | occU _ => simp [skelStepE] at h
    | _ => simp [skelStepE] at h
  · rintro rfl
    simp only [prevInE]
    split_ifs with hi
    · simp only [skelStepE]; omega
    · simp only [skelStepE]; omega

private theorem skelStepE_to_linkV_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {u : EmptyVert4 φ} {j : Fin (φ.numVars - 1)} :
    skelStepE φ hvars u (.linkV j) ↔ u = .outV ⟨j.1, by omega⟩ := by
  constructor
  · intro h
    cases u with
    | outV i =>
      simp only [skelStepE] at h
      split_ifs at h with hi
      · cases h; rfl
    | brS0 _ _ => simp only [skelStepE] at h; split_ifs at h
    | occPad x => rcases x with ⟨_, _, _⟩; simp only [skelStepE] at h; split_ifs at h
    | inV _ | occU _ | linkV _ => simp [skelStepE] at h
    | backV b => cases b <;> simp [skelStepE] at h
    | _ => simp [skelStepE] at h
  · rintro rfl
    have hj : j.1 + 1 < φ.numVars := by omega
    simp [skelStepE, hj]

private theorem skelStepE_to_backV_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {u : EmptyVert4 φ} {b : Bool} :
    skelStepE φ hvars u (.backV b) ↔
      if b then u = .backV false else u = .outV ⟨φ.numVars - 1, by omega⟩ := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      cases u with
      | outV i =>
        simp only [skelStepE] at h
        split_ifs at h with hi
        congr 1; apply Fin.ext; dsimp; omega
      | brS0 _ _ => simp only [skelStepE] at h; split_ifs at h
      | occPad x => rcases x with ⟨_, _, _⟩; simp only [skelStepE] at h; split_ifs at h
      | inV _ | occU _ | linkV _ => simp [skelStepE] at h
      | backV b' => cases b' <;> simp [skelStepE] at h
      | _ => simp [skelStepE] at h
    · rintro rfl
      have hnot : ¬ (φ.numVars - 1 + 1 < φ.numVars) := by omega
      simp [skelStepE, hnot]
  · simp only [↓reduceIte]
    constructor
    · intro h
      cases u with
      | backV b' => cases b' <;> simp [skelStepE] at h ⊢
      | brS0 _ _ | outV _ => simp only [skelStepE] at h; split_ifs at h <;> cases h
      | occPad x => rcases x with ⟨_, _, _⟩; simp only [skelStepE] at h; split_ifs at h
      | inV _ | occU _ | linkV _ => simp [skelStepE] at h
      | _ => simp [skelStepE] at h
    · rintro rfl; simp [skelStepE]

private theorem skelStepE_to_occU_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {u : EmptyVert4 φ} {x : OccIdx φ} :
    skelStepE φ hvars u (.occU x) ↔ u = prevOccUE φ x := by
  rcases x with ⟨i, b, q⟩
  constructor
  · intro h
    cases u with
    | brS0 j b' =>
      simp only [skelStepE] at h
      split_ifs at h with h0
      cases h; simp [prevOccUE]
    | occPad x' =>
      rcases x' with ⟨j, b', q'⟩
      simp only [skelStepE] at h
      split_ifs at h with hq'
      cases h
      have hq : 0 < q'.1 + 1 := by omega
      simp only [prevOccUE, hq, dite_true]
      congr 1
    | outV _ => simp only [skelStepE] at h; split_ifs at h
    | inV _ | occU _ | linkV _ => simp [skelStepE] at h
    | backV b' => cases b' <;> simp [skelStepE] at h
    | _ => simp [skelStepE] at h
  · rintro rfl
    simp only [prevOccUE]
    split_ifs with hq
    · have hq' : q.1 - 1 + 1 < occCount φ i b := by omega
      simp only [skelStepE, hq', dite_true]
      congr 1
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (by apply Fin.ext; dsimp; omega))))
    · have hne : occCount φ i b ≠ 0 := by omega
      simp only [skelStepE, hne, dite_false]
      congr 1
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (by apply Fin.ext; dsimp; omega))))

private theorem skelStepE_to_occPad_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {u : EmptyVert4 φ} {x : OccIdx φ} :
    skelStepE φ hvars u (.occPad x) ↔ u = .occU x := by
  cases u with
  | occU x' => simp [skelStepE, eq_comm]
  | brS0 _ _ | outV _ => simp only [skelStepE]; split_ifs <;> simp
  | occPad x' => rcases x' with ⟨_, _, _⟩; simp only [skelStepE]; split_ifs <;> simp
  | inV _ | linkV _ => simp [skelStepE]
  | backV b => cases b <;> simp [skelStepE]
  | _ => simp [skelStepE]

private theorem skelStepE_from_brS0_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {i : Fin φ.numVars} {b : Bool} {v : EmptyVert4 φ} :
    skelStepE φ hvars (.brS0 i b) v ↔ v = nextBrS0E φ i b := by
  simp only [skelStepE, nextBrS0E]; split_ifs <;> rfl

private theorem skelStepE_from_occPad_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {x : OccIdx φ} {v : EmptyVert4 φ} :
    skelStepE φ hvars (.occPad x) v ↔ v = nextOccPadE φ x := by
  rcases x with ⟨i, b, q⟩; simp only [skelStepE, nextOccPadE]; split_ifs <;> rfl

private theorem skelStepE_from_outV_iff {φ : Formula} {hvars : 0 < φ.numVars}
    {i : Fin φ.numVars} {v : EmptyVert4 φ} :
    skelStepE φ hvars (.outV i) v ↔ v = nextOutE φ i := by
  simp only [skelStepE, nextOutE]; split_ifs <;> rfl

/-! ### Exact Degrees of All 14 Constructors, `Δ ≤ 4`, Heavy and Alive Characterizations -/

private theorem degreeE_inV {φ : Formula} {hvars : 0 < φ.numVars} (i : Fin φ.numVars) :
    (emptyHardGraph4 φ hvars).degree (.inV i) = 4 := by
  let G := emptyHardGraph4 φ hvars
  have hS : G.neighborFinset (.inV i) = {prevInE φ i, .brS0 i false, .brS0 i true, .inLeaf i} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change emptyAdj4 φ hvars (.inV i) v ↔ _
    unfold emptyAdj4
    rw [skelStepE_to_inV_iff]
    constructor
    · intro h
      rcases h with h | h | h | h
      · cases v <;> simp [skelStepE] at h; subst h; rename_i b; cases b <;> simp
      · exact Or.inl h
      · cases v <;> simp [gadgetEdgeE] at h; subst h; exact Or.inr (Or.inr (Or.inr rfl))
      · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by simp [skelStepE])
      · exact Or.inl (by simp [skelStepE])
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
  have hp1 : prevInE φ i ≠ .brS0 i false := by unfold prevInE; split_ifs <;> intro h <;> cases h
  have hp2 : prevInE φ i ≠ .brS0 i true := by unfold prevInE; split_ifs <;> intro h <;> cases h
  have hp3 : prevInE φ i ≠ .inLeaf i := by unfold prevInE; split_ifs <;> intro h <;> cases h
  change (G.neighborFinset (.inV i)).card = 4
  rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hp1, hp2, hp3]

private theorem degreeE_outV {φ : Formula} {hvars : 0 < φ.numVars} (i : Fin φ.numVars) :
    (emptyHardGraph4 φ hvars).degree (.outV i) = 4 := by
  let G := emptyHardGraph4 φ hvars
  have hS : G.neighborFinset (.outV i) =
      {nextOutE φ i, branchEndE φ i false, branchEndE φ i true, .outLeaf i} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change emptyAdj4 φ hvars (.outV i) v ↔ _
    unfold emptyAdj4
    rw [skelStepE_from_outV_iff, skelStepE_to_outV_iff]
    constructor
    · intro h
      rcases h with h | (h | h) | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · cases v <;> simp [gadgetEdgeE] at h; subst h; exact Or.inr (Or.inr (Or.inr rfl))
      · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
  have h1 : nextOutE φ i ≠ branchEndE φ i false := by unfold nextOutE branchEndE; split_ifs <;> intro h <;> cases h
  have h2 : nextOutE φ i ≠ branchEndE φ i true := by unfold nextOutE branchEndE; split_ifs <;> intro h <;> cases h
  have h3 : nextOutE φ i ≠ .outLeaf i := by unfold nextOutE; split_ifs <;> intro h <;> cases h
  have h4 : branchEndE φ i false ≠ .outLeaf i := by unfold branchEndE; split_ifs <;> intro h <;> cases h
  have h5 : branchEndE φ i true ≠ .outLeaf i := by unfold branchEndE; split_ifs <;> intro h <;> cases h
  change (G.neighborFinset (.outV i)).card = 4
  rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h1, h2, h3, h4, h5, branchEndE_ne]

private theorem degreeE_linkV {φ : Formula} {hvars : 0 < φ.numVars} (j : Fin (φ.numVars - 1)) :
    (emptyHardGraph4 φ hvars).degree (.linkV j) = 4 := by
  let G := emptyHardGraph4 φ hvars
  have hS : G.neighborFinset (.linkV j) =
      {.outV ⟨j.1, by omega⟩, .inV ⟨j.1 + 1, by omega⟩, .linkLeaf j false, .linkLeaf j true} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change emptyAdj4 φ hvars (.linkV j) v ↔ _
    unfold emptyAdj4
    rw [skelStepE_to_linkV_iff]
    constructor
    · intro h
      rcases h with h | h | h | h
      · cases v <;> simp [skelStepE] at h
        exact Or.inr (Or.inl (by congr 1; exact Fin.ext h))
      · exact Or.inl h
      · cases v <;> simp [gadgetEdgeE] at h; subst h; rename_i l; cases l <;> simp
      · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by simp [skelStepE])
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
  change (G.neighborFinset (.linkV j)).card = 4
  rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp

/-- Exact degree `4` at `backV b` (showing the upper bound `Δ ≤ 4` is attained). -/
theorem degreeE_backV {φ : Formula} {hvars : 0 < φ.numVars} (b : Bool) :
    (emptyHardGraph4 φ hvars).degree (.backV b) = 4 := by
  let G := emptyHardGraph4 φ hvars
  let p1 : EmptyVert4 φ := if b then .backV false else .outV ⟨φ.numVars - 1, by omega⟩
  let p2 : EmptyVert4 φ := if b then .inV ⟨0, hvars⟩ else .backV true
  have hS : G.neighborFinset (.backV b) = {p1, p2, .backLeaf b false, .backLeaf b true} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change emptyAdj4 φ hvars (.backV b) v ↔ _
    unfold emptyAdj4
    rw [skelStepE_to_backV_iff]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, p1, p2]
      constructor
      · intro h
        rcases h with h | h | h | h
        · cases v with
          | backV b' => cases b' <;> simp [skelStepE] at h ⊢
          | _ => simp [skelStepE] at h
        · exact Or.inl h
        · cases v <;> simp [gadgetEdgeE] at h; subst h; rename_i l; cases l <;> simp
        · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (by simp [skelStepE])
        · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
        · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
    · simp only [↓reduceIte, p1, p2]
      constructor
      · intro h
        rcases h with h | h | h | h
        · cases v <;> simp [skelStepE] at h
          exact Or.inr (Or.inl (by congr 1; exact Fin.ext h))
        · exact Or.inl h
        · cases v <;> simp [gadgetEdgeE] at h; subst h; rename_i l; cases l <;> simp
        · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (by simp [skelStepE])
        · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
        · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
  change (G.neighborFinset (.backV b)).card = 4
  rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> cases b <;> simp [p1, p2]

private theorem degreeE_brS0 {φ : Formula} {hvars : 0 < φ.numVars} (i : Fin φ.numVars) (b : Bool) :
    (emptyHardGraph4 φ hvars).degree (.brS0 i b) = 4 := by
  let G := emptyHardGraph4 φ hvars
  have hS : G.neighborFinset (.brS0 i b) =
      {.inV i, nextBrS0E φ i b, .brS0Leaf i b false, .brS0Leaf i b true} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change emptyAdj4 φ hvars (.brS0 i b) v ↔ _
    unfold emptyAdj4
    rw [skelStepE_from_brS0_iff, skelStepE_to_brS0_iff]
    constructor
    · intro h
      rcases h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · cases v <;> simp [gadgetEdgeE] at h; rcases h with ⟨rfl, rfl⟩; rename_i l; cases l <;> simp
      · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
  have h1 : (EmptyVert4.inV i : EmptyVert4 φ) ≠ nextBrS0E φ i b := by unfold nextBrS0E; split_ifs <;> intro h <;> cases h
  have h2 : nextBrS0E φ i b ≠ .brS0Leaf i b false := by unfold nextBrS0E; split_ifs <;> intro h <;> cases h
  have h3 : nextBrS0E φ i b ≠ .brS0Leaf i b true := by unfold nextBrS0E; split_ifs <;> intro h <;> cases h
  change (G.neighborFinset (.brS0 i b)).card = 4
  rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h1, h2, h3]

private theorem degreeE_occU {φ : Formula} {hvars : 0 < φ.numVars} (x : OccIdx φ) :
    (emptyHardGraph4 φ hvars).degree (.occU x) = 4 := by
  let G := emptyHardGraph4 φ hvars
  let c := (occPair φ x).1
  have hS : G.neighborFinset (.occU x) =
      {prevOccUE φ x, .occPad x, .clauseW c false, .clauseW c true} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change emptyAdj4 φ hvars (.occU x) v ↔ _
    unfold emptyAdj4
    rw [skelStepE_to_occU_iff]
    constructor
    · intro h
      rcases h with h | h | h | h
      · simp only [skelStepE] at h; exact Or.inr (Or.inl h)
      · exact Or.inl h
      · cases v <;> simp [gadgetEdgeE] at h; subst h; rename_i d; cases d <;> simp [c]
      · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by simp [skelStepE])
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE, c])))
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE, c])))
  have h1 : prevOccUE φ x ≠ .occPad x := by
    rcases x with ⟨i, b, q⟩
    unfold prevOccUE; split_ifs with hq
    · intro h
      have := congrArg (fun z => match z with | .occPad x' => x'.2.2.1 | _ => 0) h
      dsimp at this hq; omega
    · intro h; cases h
  have h2 : prevOccUE φ x ≠ .clauseW c false := by unfold prevOccUE; split_ifs <;> intro h <;> cases h
  have h3 : prevOccUE φ x ≠ .clauseW c true := by unfold prevOccUE; split_ifs <;> intro h <;> cases h
  change (G.neighborFinset (.occU x)).card = 4
  rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h1, h2, h3]

private theorem degreeE_occPad {φ : Formula} {hvars : 0 < φ.numVars} (x : OccIdx φ) :
    (emptyHardGraph4 φ hvars).degree (.occPad x) = 4 := by
  let G := emptyHardGraph4 φ hvars
  have hS : G.neighborFinset (.occPad x) =
      {.occU x, nextOccPadE φ x, .padLeaf x false, .padLeaf x true} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change emptyAdj4 φ hvars (.occPad x) v ↔ _
    unfold emptyAdj4
    rw [skelStepE_from_occPad_iff, skelStepE_to_occPad_iff]
    constructor
    · intro h
      rcases h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · cases v <;> simp [gadgetEdgeE] at h; subst h; rename_i l; cases l <;> simp
      · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
      · exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE])))
  have h1 : (EmptyVert4.occU x : EmptyVert4 φ) ≠ nextOccPadE φ x := by
    rcases x with ⟨i, b, q⟩
    unfold nextOccPadE; split_ifs with hq
    · intro h
      have := congrArg (fun z => match z with | .occU x' => x'.2.2.1 | _ => 0) h
      dsimp at this; omega
    · intro h; cases h
  have h2 : nextOccPadE φ x ≠ .padLeaf x false := by unfold nextOccPadE; split_ifs <;> intro h <;> cases h
  have h3 : nextOccPadE φ x ≠ .padLeaf x true := by unfold nextOccPadE; split_ifs <;> intro h <;> cases h
  change (G.neighborFinset (.occPad x)).card = 4
  rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h1, h2, h3]

private theorem degreeE_clauseW {φ : Formula} {hvars : 0 < φ.numVars}
    (c : Fin φ.clauses.length) (d : Bool) :
    (emptyHardGraph4 φ hvars).degree (.clauseW c d) = 3 := by
  let G := emptyHardGraph4 φ hvars
  have hS : G.neighborFinset (.clauseW c d) =
      (Finset.univ : Finset (Fin 3)).image (fun j => EmptyVert4.occU (occIdxOf φ c j)) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    change emptyAdj4 φ hvars (.clauseW c d) v ↔ _
    unfold emptyAdj4
    constructor
    · intro h
      rcases h with h | h | h | h
      · have ⟨h1, _⟩ := skelStepE_isSkel h; simp [isSkelE] at h1
      · have ⟨_, h2⟩ := skelStepE_isSkel h; simp [isSkelE] at h2
      · have ⟨h1, _⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h1
      · cases v with
        | occU x =>
          simp only [gadgetEdgeE] at h
          refine ⟨(occPair φ x).2, ?_⟩
          congr 1; rw [← h]; exact occIdxOf_occPair φ x
        | _ => simp [gadgetEdgeE] at h
    · rintro ⟨j, rfl⟩
      exact Or.inr (Or.inr (Or.inr (by simp [gadgetEdgeE, occPair_occIdxOf])))
  change (G.neighborFinset (.clauseW c d)).card = 3
  rw [hS, Finset.card_image_of_injective]
  · simp
  · intro j1 j2 h
    have hx : occIdxOf φ c j1 = occIdxOf φ c j2 := EmptyVert4.occU.inj h
    have hpair := congrArg (occPair φ) hx
    simp only [occPair_occIdxOf] at hpair
    exact congrArg Prod.snd hpair

private theorem degreeE_leaf_aux {φ : Formula} {hvars : 0 < φ.numVars}
    {v : EmptyVert4 φ} (p : EmptyVert4 φ) (hns : isSkelE v = false)
    (huniq : ∀ u, gadgetEdgeE φ u v ↔ u = p) :
    (emptyHardGraph4 φ hvars).degree v = 1 := by
  let G := emptyHardGraph4 φ hvars
  have hS : G.neighborFinset v = {p} := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    change emptyAdj4 φ hvars v u ↔ u = p
    unfold emptyAdj4
    constructor
    · intro h
      rcases h with h | h | h | h
      · have ⟨h1, _⟩ := skelStepE_isSkel h; rw [hns] at h1; cases h1
      · have ⟨_, h2⟩ := skelStepE_isSkel h; rw [hns] at h2; cases h2
      · have ⟨h1, _⟩ := gadgetEdgeE_isSkel h; rw [hns] at h1; cases h1
      · exact (huniq u).mp h
    · rintro rfl; exact Or.inr (Or.inr (Or.inr ((huniq u).mpr rfl)))
  change (G.neighborFinset v).card = 1
  rw [hS, Finset.card_singleton]

private theorem degreeE_inLeaf {φ : Formula} {hvars : 0 < φ.numVars} (i : Fin φ.numVars) :
    (emptyHardGraph4 φ hvars).degree (.inLeaf i) = 1 :=
  degreeE_leaf_aux (.inV i) rfl (fun u => by cases u <;> simp [gadgetEdgeE])

private theorem degreeE_outLeaf {φ : Formula} {hvars : 0 < φ.numVars} (i : Fin φ.numVars) :
    (emptyHardGraph4 φ hvars).degree (.outLeaf i) = 1 :=
  degreeE_leaf_aux (.outV i) rfl (fun u => by cases u <;> simp [gadgetEdgeE])

private theorem degreeE_linkLeaf {φ : Formula} {hvars : 0 < φ.numVars}
    (j : Fin (φ.numVars - 1)) (l : Bool) :
    (emptyHardGraph4 φ hvars).degree (.linkLeaf j l) = 1 :=
  degreeE_leaf_aux (.linkV j) rfl (fun u => by cases u <;> simp [gadgetEdgeE])

private theorem degreeE_backLeaf {φ : Formula} {hvars : 0 < φ.numVars} (b l : Bool) :
    (emptyHardGraph4 φ hvars).degree (.backLeaf b l) = 1 :=
  degreeE_leaf_aux (.backV b) rfl (fun u => by cases u <;> simp [gadgetEdgeE])

private theorem degreeE_brS0Leaf {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (b l : Bool) :
    (emptyHardGraph4 φ hvars).degree (.brS0Leaf i b l) = 1 :=
  degreeE_leaf_aux (.brS0 i b) rfl (fun u => by cases u <;> simp [gadgetEdgeE])

private theorem degreeE_padLeaf {φ : Formula} {hvars : 0 < φ.numVars}
    (x : OccIdx φ) (l : Bool) :
    (emptyHardGraph4 φ hvars).degree (.padLeaf x l) = 1 :=
  degreeE_leaf_aux (.occPad x) rfl (fun u => by cases u <;> simp [gadgetEdgeE])

/-- Maximum degree upper bound `∀ v, (emptyHardGraph4 φ hvars).degree v ≤ 4`
(attained at `backV false` by `degreeE_backV`). -/
theorem emptyHardGraph4_degree_le_four (φ : Formula) (hvars : 0 < φ.numVars)
    (v : EmptyVert4 φ) :
    (emptyHardGraph4 φ hvars).degree v ≤ 4 := by
  cases v with
  | inV i => rw [degreeE_inV]
  | outV i => rw [degreeE_outV]
  | linkV j => rw [degreeE_linkV]
  | backV b => rw [degreeE_backV]
  | brS0 i b => rw [degreeE_brS0]
  | occU x => rw [degreeE_occU]
  | occPad x => rw [degreeE_occPad]
  | clauseW c d => rw [degreeE_clauseW]; omega
  | inLeaf i => rw [degreeE_inLeaf]; omega
  | outLeaf i => rw [degreeE_outLeaf]; omega
  | linkLeaf j l => rw [degreeE_linkLeaf]; omega
  | backLeaf b l => rw [degreeE_backLeaf]; omega
  | brS0Leaf i b l => rw [degreeE_brS0Leaf]; omega
  | padLeaf x l => rw [degreeE_padLeaf]; omega

/-- Strict `deg < 3 * 2 = 6` bound needed for public Theorems 13 and 15. -/
theorem emptyHardGraph4_degree_lt_six (φ : Formula) (hvars : 0 < φ.numVars)
    (v : EmptyVert4 φ) :
    (emptyHardGraph4 φ hvars).degree v < 3 * 2 := by
  have := emptyHardGraph4_degree_le_four φ hvars v; omega

/-- Exact characterization of heavy vertices (`4 ≤ degree v`) in `emptyHardGraph4`. -/
theorem four_le_degreeE_iff (φ : Formula) (hvars : 0 < φ.numVars) (v : EmptyVert4 φ) :
    4 ≤ (emptyHardGraph4 φ hvars).degree v ↔ isSkelE v = true := by
  cases v with
  | inV i => simp [degreeE_inV, isSkelE]
  | outV i => simp [degreeE_outV, isSkelE]
  | linkV j => simp [degreeE_linkV, isSkelE]
  | backV b => simp [degreeE_backV, isSkelE]
  | brS0 i b => simp [degreeE_brS0, isSkelE]
  | occU x => simp [degreeE_occU, isSkelE]
  | occPad x => simp [degreeE_occPad, isSkelE]
  | clauseW c d => simp [degreeE_clauseW, isSkelE]
  | inLeaf i => simp [degreeE_inLeaf, isSkelE]
  | outLeaf i => simp [degreeE_outLeaf, isSkelE]
  | linkLeaf j l => simp [degreeE_linkLeaf, isSkelE]
  | backLeaf b l => simp [degreeE_backLeaf, isSkelE]
  | brS0Leaf i b l => simp [degreeE_brS0Leaf, isSkelE]
  | padLeaf x l => simp [degreeE_padLeaf, isSkelE]

/-- Exact characterization of alive vertices (`2 ≤ degree v`) in `emptyHardGraph4`. -/
theorem two_le_degreeE_iff (φ : Formula) (hvars : 0 < φ.numVars) (v : EmptyVert4 φ) :
    2 ≤ (emptyHardGraph4 φ hvars).degree v ↔
      isSkelE v = true ∨ ∃ c d, v = .clauseW c d := by
  cases v with
  | inV i => simp [degreeE_inV, isSkelE]
  | outV i => simp [degreeE_outV, isSkelE]
  | linkV j => simp [degreeE_linkV, isSkelE]
  | backV b => simp [degreeE_backV, isSkelE]
  | brS0 i b => simp [degreeE_brS0, isSkelE]
  | occU x => simp [degreeE_occU, isSkelE]
  | occPad x => simp [degreeE_occPad, isSkelE]
  | clauseW c d => simp [degreeE_clauseW, isSkelE]
  | inLeaf i => simp [degreeE_inLeaf, isSkelE]
  | outLeaf i => simp [degreeE_outLeaf, isSkelE]
  | linkLeaf j l => simp [degreeE_linkLeaf, isSkelE]
  | backLeaf b l => simp [degreeE_backLeaf, isSkelE]
  | brS0Leaf i b l => simp [degreeE_brS0Leaf, isSkelE]
  | padLeaf x l => simp [degreeE_padLeaf, isSkelE]

/-! ## Section 3: Forward Direction (`φ.Satisfiable → CutCoverEmptyOddCycle (emptyHardGraph4 φ hvars) 2`) -/

/-- Vertices of the cycle `C_α` selected by assignment `α : Fin φ.numVars → Bool`. -/
def onCycE {φ : Formula} (α : Fin φ.numVars → Bool) : EmptyVert4 φ → Prop
  | .inV _     => True
  | .outV _    => True
  | .linkV _   => True
  | .backV _   => True
  | .brS0 i b  => b = α i
  | .occU x    => x.2.1 = α x.1
  | .occPad x  => x.2.1 = α x.1
  | _          => False

private theorem onCycE_isSkel {φ : Formula} {α : Fin φ.numVars → Bool} {u : EmptyVert4 φ}
    (hu : onCycE α u) : isSkelE u = true := by
  cases u <;> simp [onCycE, isSkelE] at hu ⊢

/-- Cyclic successor on `C_α`. -/
def nextOnCycE {φ : Formula} (hvars : 0 < φ.numVars) (α : Fin φ.numVars → Bool) :
    EmptyVert4 φ → EmptyVert4 φ
  | .inV i     => .brS0 i (α i)
  | .brS0 i b  => nextBrS0E φ i b
  | .occU x    => .occPad x
  | .occPad x  => nextOccPadE φ x
  | .outV i    => nextOutE φ i
  | .linkV j   => .inV ⟨j.1 + 1, by omega⟩
  | .backV false => .backV true
  | .backV true  => .inV ⟨0, hvars⟩
  | v          => v

private theorem skelStepE_nextOnCycE {φ : Formula} {hvars : 0 < φ.numVars}
    {α : Fin φ.numVars → Bool} {u : EmptyVert4 φ} (hu : onCycE α u) :
    skelStepE φ hvars u (nextOnCycE hvars α u) := by
  cases u with
  | inV i => simp [nextOnCycE, skelStepE]
  | brS0 i b => exact skelStepE_from_brS0_iff.mpr rfl
  | occU x => simp [nextOnCycE, skelStepE]
  | occPad x => exact skelStepE_from_occPad_iff.mpr rfl
  | outV i => exact skelStepE_from_outV_iff.mpr rfl
  | linkV j => simp [nextOnCycE, skelStepE]
  | backV b => cases b <;> simp [nextOnCycE, skelStepE]
  | _ => simp [onCycE] at hu

private theorem onCycE_adj_iff_step {φ : Formula} {hvars : 0 < φ.numVars}
    {α : Fin φ.numVars → Bool} {u v : EmptyVert4 φ}
    (hu : onCycE α u) (hv : onCycE α v) :
    (emptyHardGraph4 φ hvars).Adj u v ↔
      v = nextOnCycE hvars α u ∨ u = nextOnCycE hvars α v := by
  constructor
  · intro hadj
    change emptyAdj4 φ hvars u v at hadj
    rcases hadj with h | h | h | h
    · left
      cases u with
      | inV i =>
        cases v <;> simp [skelStepE] at h
        subst h; simp only [onCycE] at hv; subst hv; rfl
      | brS0 i b => exact skelStepE_from_brS0_iff.mp h
      | occU x => exact h
      | occPad x => exact skelStepE_from_occPad_iff.mp h
      | outV i => exact skelStepE_from_outV_iff.mp h
      | linkV j =>
        cases v <;> simp [skelStepE] at h
        simp only [nextOnCycE]; congr 1; exact Fin.ext h
      | backV b =>
        cases b
        · cases v with
          | backV b' => cases b' <;> simp [skelStepE, nextOnCycE] at h ⊢
          | _ => simp [skelStepE] at h
        · cases v <;> simp [skelStepE] at h
          simp only [nextOnCycE]; congr 1; exact Fin.ext h
      | _ => simp [onCycE] at hu
    · right
      cases v with
      | inV i =>
        cases u <;> simp [skelStepE] at h
        subst h; simp only [onCycE] at hu; subst hu; rfl
      | brS0 i b => exact skelStepE_from_brS0_iff.mp h
      | occU x => exact h
      | occPad x => exact skelStepE_from_occPad_iff.mp h
      | outV i => exact skelStepE_from_outV_iff.mp h
      | linkV j =>
        cases u <;> simp [skelStepE] at h
        simp only [nextOnCycE]; congr 1; exact Fin.ext h
      | backV b =>
        cases b
        · cases u with
          | backV b' => cases b' <;> simp [skelStepE, nextOnCycE] at h ⊢
          | _ => simp [skelStepE] at h
        · cases u <;> simp [skelStepE] at h
          simp only [nextOnCycE]; congr 1; exact Fin.ext h
      | _ => simp [onCycE] at hv
    · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; rw [onCycE_isSkel hv] at h2; cases h2
    · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; rw [onCycE_isSkel hu] at h2; cases h2
  · rintro (rfl | rfl)
    · exact Or.inl (skelStepE_nextOnCycE hu)
    · exact Or.inr (Or.inl (skelStepE_nextOnCycE hv))

/-- Occurrence pairs `[occU, occPad]` along branch `(i, b)` for `q = 0, ..., occCount - 1`. -/
def occListE (φ : Formula) (i : Fin φ.numVars) (b : Bool) : List (EmptyVert4 φ) :=
  (List.finRange (occCount φ i b)).flatMap fun q => [.occU ⟨i, b, q⟩, .occPad ⟨i, b, q⟩]

/-- Variable segment for `i : Fin φ.numVars` along branch `α i`, including trailing `linkV` if `i + 1 < n`. -/
def varSegE (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) : List (EmptyVert4 φ) :=
  [.inV i, .brS0 i (α i)] ++ occListE φ i (α i) ++ [.outV i] ++
    (if hi : i.1 + 1 < φ.numVars then [.linkV ⟨i.1, by omega⟩] else [])

/-- Complete odd cycle list `C_α` on `emptyHardGraph4`. -/
def ringListE (φ : Formula) (α : Fin φ.numVars → Bool) : List (EmptyVert4 φ) :=
  (List.finRange φ.numVars).flatMap (varSegE φ α) ++ [.backV false, .backV true]

private theorem occListE_length (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    (occListE φ i b).length = 2 * occCount φ i b := by
  unfold occListE
  rw [List.length_flatMap]
  have h : (List.finRange (occCount φ i b)).map
      (fun q : Fin (occCount φ i b) => ([EmptyVert4.occU ⟨i, b, q⟩, .occPad ⟨i, b, q⟩]).length) =
      List.replicate (occCount φ i b) 2 := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2; simp
  rw [h, List.sum_replicate, smul_eq_mul]; omega

private theorem varSegE_length (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    (varSegE φ α i).length =
      2 * occCount φ i (α i) + (if i.1 + 1 < φ.numVars then 4 else 3) := by
  unfold varSegE
  split_ifs with hi <;> simp [occListE_length]

private theorem ringListE_length_odd_and_ge_three (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    3 ≤ (ringListE φ α).length ∧ Odd (ringListE φ α).length := by
  unfold ringListE
  rw [List.length_append, List.length_flatMap]
  have hmod : ∀ l : List (Fin φ.numVars),
      (l.map fun i => (varSegE φ α i).length).sum % 2 =
      (l.countP fun i => decide (¬ (i.1 + 1 < φ.numVars))) % 2 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.countP_cons, varSegE_length]
      by_cases h : a.1 + 1 < φ.numVars
      · simp only [h, ↓reduceIte, not_true_eq_false, decide_false, Bool.false_eq_true]; omega
      · simp only [h, ↓reduceIte, not_false_eq_true, decide_true]; omega
  have hcnt : ((List.finRange φ.numVars).countP fun i => decide (¬ (i.1 + 1 < φ.numVars))) = 1 := by
    have hfilt : (List.finRange φ.numVars).filter (fun i => decide (¬ (i.1 + 1 < φ.numVars))) =
        [⟨φ.numVars - 1, by omega⟩] := by
      have hsub : ∀ x : Fin φ.numVars,
          x ∈ (List.finRange φ.numVars).filter (fun i => decide (¬ (i.1 + 1 < φ.numVars))) ↔
          x = ⟨φ.numVars - 1, by omega⟩ := by
        intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨fun hx => by apply Fin.ext; dsimp; omega, fun hx => by subst hx; dsimp; omega⟩
      have hnd : ((List.finRange φ.numVars).filter (fun i => decide (¬ (i.1 + 1 < φ.numVars)))).Nodup :=
        (List.nodup_finRange _).filter _
      have hmem : (⟨φ.numVars - 1, by omega⟩ : Fin φ.numVars) ∈
          (List.finRange φ.numVars).filter (fun i => decide (¬ (i.1 + 1 < φ.numVars))) :=
        (hsub _).mpr rfl
      cases hf : (List.finRange φ.numVars).filter (fun i => decide (¬ (i.1 + 1 < φ.numVars))) with
      | nil => rw [hf] at hmem; cases hmem
      | cons a tl =>
        have ha : a = ⟨φ.numVars - 1, by omega⟩ := (hsub a).mp (by rw [hf]; simp)
        subst ha
        cases tl with
        | nil => rfl
        | cons b tl' =>
          have hb : b = ⟨φ.numVars - 1, by omega⟩ := (hsub b).mp (by rw [hf]; simp)
          rw [hf, List.nodup_cons] at hnd
          exact absurd (by simp [hb]) hnd.1
    rw [List.countP_eq_length_filter, hfilt]; rfl
  have hge1 : 1 ≤ ((List.finRange φ.numVars).map fun i => (varSegE φ α i).length).sum := by
    have hmem : (varSegE φ α ⟨0, hvars⟩).length ∈
        (List.finRange φ.numVars).map fun i => (varSegE φ α i).length :=
      List.mem_map.mpr ⟨⟨0, hvars⟩, List.mem_finRange _, rfl⟩
    have hle := List.le_sum_of_mem hmem
    rw [varSegE_length] at hle; split_ifs at hle <;> omega
  have hodd : ((List.finRange φ.numVars).map fun i => (varSegE φ α i).length).sum % 2 = 1 := by
    rw [hmod, hcnt]
  constructor
  · simp; omega
  · rw [Nat.odd_iff]; simp; omega

private theorem mem_ringListE_iff (φ : Formula) (α : Fin φ.numVars → Bool) (v : EmptyVert4 φ) :
    v ∈ ringListE φ α ↔ onCycE α v := by
  simp only [ringListE, varSegE, occListE, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_cons, List.not_mem_nil, or_false]
  cases v with
  | inV i => simp [onCycE]
  | outV i => simp [onCycE]
  | linkV j =>
    simp only [onCycE, iff_true]
    left; refine ⟨⟨j.1, by omega⟩, Or.inr ?_⟩
    have hj : j.1 + 1 < φ.numVars := by omega
    simp [hj]
  | backV b => cases b <;> simp [onCycE]
  | brS0 i b =>
    simp only [onCycE]
    constructor
    · rintro (⟨k, (((h | h) | ⟨q, h | h⟩) | h) | h⟩ | (h | h))
      · cases h
      · cases h; rfl
      · cases h
      · cases h
      · cases h
      · split_ifs at h <;> simp at h
      · cases h
      · cases h
    · intro hb; subst hb; left; exact ⟨i, Or.inl (Or.inl (Or.inl (Or.inr rfl)))⟩
  | occU x =>
    rcases x with ⟨i, b, q⟩
    simp only [onCycE]
    constructor
    · rintro (⟨k, (((h | h) | ⟨q', h | h⟩) | h) | h⟩ | (h | h))
      · cases h
      · cases h
      · cases h; rfl
      · cases h
      · cases h
      · split_ifs at h <;> simp at h
      · cases h
      · cases h
    · intro hb; subst hb; left; exact ⟨i, Or.inl (Or.inl (Or.inr ⟨q, Or.inl rfl⟩))⟩
  | occPad x =>
    rcases x with ⟨i, b, q⟩
    simp only [onCycE]
    constructor
    · rintro (⟨k, (((h | h) | ⟨q', h | h⟩) | h) | h⟩ | (h | h))
      · cases h
      · cases h
      · cases h
      · cases h; rfl
      · cases h
      · split_ifs at h <;> simp at h
      · cases h
      · cases h
    · intro hb; subst hb; left; exact ⟨i, Or.inl (Or.inl (Or.inr ⟨q, Or.inr rfl⟩))⟩
  | _ =>
    simp only [onCycE, iff_false]
    rintro (⟨k, (((h | h) | ⟨q', h | h⟩) | h) | h⟩ | (h | h))
    all_goals try cases h
    split_ifs at h <;> simp at h

private theorem varSegE_var {φ : Formula} {α : Fin φ.numVars → Bool} {i : Fin φ.numVars}
    {v : EmptyVert4 φ} (hv : v ∈ varSegE φ α i) :
    match v with
    | .inV k => k = i
    | .brS0 k _ => k = i
    | .occU x => x.1 = i
    | .occPad x => x.1 = i
    | .outV k => k = i
    | .linkV j => j.1 = i.1
    | _ => False := by
  simp only [varSegE, occListE, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (((rfl | rfl) | ⟨q, rfl | rfl⟩) | rfl) | h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · split_ifs at h <;> simp at h; subst h; rfl

private theorem ringListE_nodup (φ : Formula) (α : Fin φ.numVars → Bool) :
    (ringListE φ α).Nodup := by
  unfold ringListE
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      unfold varSegE
      have hocc_nd : (occListE φ i (α i)).Nodup := by
        unfold occListE
        rw [List.nodup_flatMap]
        refine ⟨fun q _ => by simp, ?_⟩
        exact (List.nodup_finRange _).imp_of_mem fun {a b} _ _ hab v hva hvb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hva hvb
          rcases hva with rfl | rfl <;> rcases hvb with h | h
          · cases h; exact hab rfl
          · cases h
          · cases h
          · cases h; exact hab rfl
      have h1 : ([EmptyVert4.inV i, .brS0 i (α i)] ++ occListE φ i (α i)).Nodup := by
        rw [List.nodup_append]
        refine ⟨by simp, hocc_nd, fun a ha b hb heq => ?_⟩
        subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        simp only [occListE, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
          List.not_mem_nil, or_false] at hb
        rcases ha with rfl | rfl <;> rcases hb with ⟨_, h | h⟩ <;> cases h
      have h2 : (([EmptyVert4.inV i, .brS0 i (α i)] ++ occListE φ i (α i)) ++
          [EmptyVert4.outV i]).Nodup := by
        rw [List.nodup_append]
        refine ⟨h1, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        simp only [occListE, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | h) | ⟨_, h | h⟩ <;> cases h
      rw [List.nodup_append]
      refine ⟨h2, by split_ifs <;> simp, fun a ha b hb heq => ?_⟩
      subst heq
      split_ifs at hb with hi
      · simp only [List.mem_singleton] at hb; subst hb
        simp only [occListE, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ((h | h) | ⟨_, h | h⟩) | h <;> cases h
      · simp at hb
    · exact (List.nodup_finRange _).imp_of_mem fun {i j} _ _ hij v hvi hvj => by
        have hi := varSegE_var hvi
        have hj := varSegE_var hvj
        cases v <;> simp at hi hj
        · exact hij (hi.symm.trans hj)
        · exact hij (hi.symm.trans hj)
        · exact hij (Fin.ext (hi.symm.trans hj))
        · exact hij (hi.symm.trans hj)
        · exact hij (hi.symm.trans hj)
        · exact hij (hi.symm.trans hj)
  · intro a ha b hb heq
    subst heq
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at ha
    rcases ha with ⟨i, hvi⟩
    have hi := varSegE_var hvi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hi

/-- Helper: a list `l` satisfies the successor chain `∀ i, i + 1 < l.length → l[i+1] = f l[i]`. -/
private def IsNextChain {α : Type*} (f : α → α) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b = f a ∧ IsNextChain f (b :: t)

private theorem isNextChain_append {α : Type*} {f : α → α} {l₁ l₂ : List α}
    (h₁ : IsNextChain f l₁) (h₂ : IsNextChain f l₂)
    (hjoin : ∀ (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []), l₂.head hne₂ = f (l₁.getLast hne₁)) :
    IsNextChain f (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons b t₂ =>
        exact ⟨hjoin (by simp) (by simp), h₂⟩
    | cons a₂ t' =>
      exact ⟨h₁.1, ih h₁.2 (fun _ hne₂ => hjoin (by simp) hne₂)⟩

private theorem isNextChain_getElem {α : Type*} {f : α → α} {l : List α}
    (h : IsNextChain f l) :
    ∀ (idx : ℕ) (h1 : idx + 1 < l.length), l[idx + 1]'h1 = f (l[idx]'(by omega)) := by
  induction l with
  | nil => intro idx h1; simp at h1
  | cons a t ih =>
    cases t with
    | nil => intro idx h1; simp at h1
    | cons b t' =>
      intro idx h1
      cases idx with
      | zero => exact h.1
      | succ j => exact ih h.2 j (by simpa using h1)

private theorem occListE_isNextChain (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    IsNextChain (nextOnCycE hvars α) (occListE φ i (α i)) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ occCount φ i (α i)),
      IsNextChain (nextOnCycE hvars α)
        ((List.finRange m).flatMap fun q : Fin m =>
          [EmptyVert4.occU ⟨i, α i, ⟨q.1, by omega⟩⟩, .occPad ⟨i, α i, ⟨q.1, by omega⟩⟩]) := by
    intro m
    induction m with
    | zero => intro _; simp [IsNextChain]
    | succ m ih =>
      intro hm
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
      have h1 := ih (by omega)
      have h2 : IsNextChain (nextOnCycE hvars α)
          [EmptyVert4.occU ⟨i, α i, ⟨m, by omega⟩⟩, .occPad ⟨i, α i, ⟨m, by omega⟩⟩] :=
        ⟨rfl, trivial⟩
      -- Map over finRange m: rewrite Fin.castSucc
      have hmap : (List.map Fin.castSucc (List.finRange m)).flatMap
          (fun q : Fin (m + 1) =>
            [EmptyVert4.occU ⟨i, α i, ⟨q.1, by omega⟩⟩, .occPad ⟨i, α i, ⟨q.1, by omega⟩⟩]) =
          (List.finRange m).flatMap
          (fun q : Fin m =>
            [EmptyVert4.occU ⟨i, α i, ⟨q.1, by omega⟩⟩, .occPad ⟨i, α i, ⟨q.1, by omega⟩⟩]) := by
        rw [List.flatMap_map]; rfl
      rw [hmap]
      refine isNextChain_append h1 h2 (fun hne1 _ => ?_)
      cases m with
      | zero => simp at hne1
      | succ m' =>
        have hlast : ((List.finRange (m' + 1)).flatMap fun q : Fin (m' + 1) =>
            [EmptyVert4.occU ⟨i, α i, ⟨q.1, by omega⟩⟩, .occPad ⟨i, α i, ⟨q.1, by omega⟩⟩]).getLast hne1 =
            .occPad ⟨i, α i, ⟨m', by omega⟩⟩ := by
          have hsplit : (List.finRange (m' + 1)).flatMap (fun q : Fin (m' + 1) =>
              [EmptyVert4.occU ⟨i, α i, ⟨q.1, by omega⟩⟩, .occPad ⟨i, α i, ⟨q.1, by omega⟩⟩]) =
            ((List.finRange m').map Fin.castSucc).flatMap (fun q : Fin (m' + 1) =>
              [EmptyVert4.occU ⟨i, α i, ⟨q.1, by omega⟩⟩, .occPad ⟨i, α i, ⟨q.1, by omega⟩⟩]) ++
            [EmptyVert4.occU ⟨i, α i, ⟨m', by omega⟩⟩, .occPad ⟨i, α i, ⟨m', by omega⟩⟩] := by
            rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]; rfl
          simp [hsplit]
        rw [hlast]
        have hlt : m' + 1 < occCount φ i (α i) := by omega
        simp [nextOnCycE, nextOccPadE, hlt]
  simpa [occListE] using hgen (occCount φ i (α i)) le_rfl

private theorem occListE_head_last (φ : Formula) (i : Fin φ.numVars) (b : Bool)
    (hne : occListE φ i b ≠ []) :
    (occListE φ i b).head hne = .occU ⟨i, b, ⟨0, by
      by_contra h0
      have hz : occCount φ i b = 0 := by omega
      apply hne; simp [occListE, hz]⟩⟩ ∧
    (occListE φ i b).getLast hne = .occPad ⟨i, b, ⟨occCount φ i b - 1, by
      by_contra h0
      have hz : occCount φ i b = 0 := by omega
      apply hne; simp [occListE, hz]⟩⟩ := by
  have hpos : 0 < occCount φ i b := by
    by_contra h0
    have hz : occCount φ i b = 0 := by omega
    apply hne; simp [occListE, hz]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  constructor
  · have h1 : (occListE φ i b)[0]'(List.length_pos_of_ne_nil hne) =
        .occU ⟨i, b, ⟨0, hpos⟩⟩ := by
      unfold occListE
      have hf : List.finRange (occCount φ i b) =
          ⟨0, hpos⟩ :: (List.finRange m).map (fun q : Fin m => (⟨q.1 + 1, by omega⟩ : Fin (occCount φ i b))) := by
        apply List.ext_getElem
        · simp [hm]
        · intro idx h1 h2
          cases idx with
          | zero => simp
          | succ j => simp
      simp [hf]
    rw [List.head_eq_getElem_zero]; exact h1
  · have hf : List.finRange (occCount φ i b) =
        (List.finRange m).map (fun q : Fin m => (⟨q.1, by omega⟩ : Fin (occCount φ i b))) ++
        [⟨occCount φ i b - 1, by omega⟩] := by
      apply List.ext_getElem
      · simp [hm]
      · intro idx h1 h2
        rw [List.getElem_finRange]
        by_cases hlt : idx < m
        · rw [List.getElem_append_left (by simp [hlt])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          have hidx : idx = m := by simp [hm] at h1; omega
          simp [hidx, hm]
    simp [occListE, hf]

private theorem varSegE_head (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars)
    (hne : varSegE φ α i ≠ []) : (varSegE φ α i).head hne = .inV i := by
  simp [varSegE]

private theorem varSegE_last (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars)
    (hne : varSegE φ α i ≠ []) :
    (varSegE φ α i).getLast hne =
      if hi : i.1 + 1 < φ.numVars then .linkV ⟨i.1, by omega⟩ else .outV i := by
  unfold varSegE
  split_ifs with hi
  · simp
  · simp

private theorem varSegE_isNextChain (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    IsNextChain (nextOnCycE hvars α) (varSegE φ α i) := by
  unfold varSegE
  have h12 : IsNextChain (nextOnCycE hvars α) ([EmptyVert4.inV i, .brS0 i (α i)] ++ occListE φ i (α i)) := by
    refine isNextChain_append ⟨rfl, trivial⟩ (occListE_isNextChain φ hvars α i) (fun _ hne2 => ?_)
    rw [(occListE_head_last φ i (α i) hne2).1]
    have hne0 : occCount φ i (α i) ≠ 0 := by
      intro h0; apply hne2; simp [occListE, h0]
    simp [nextOnCycE, nextBrS0E, hne0]
  have h123 : IsNextChain (nextOnCycE hvars α)
      (([EmptyVert4.inV i, .brS0 i (α i)] ++ occListE φ i (α i)) ++ [EmptyVert4.outV i]) := by
    refine isNextChain_append h12 trivial (fun hne1 _ => ?_)
    by_cases h0 : occCount φ i (α i) = 0
    · have hemp : occListE φ i (α i) = [] := by simp [occListE, h0]
      simp [hemp, nextOnCycE, nextBrS0E, h0]
    · have hne_occ : occListE φ i (α i) ≠ [] := by
        intro h; have hl := occListE_length φ i (α i); rw [h] at hl; simp at hl; omega
      rw [List.getLast_append_of_ne_nil _ hne_occ, (occListE_head_last φ i (α i) hne_occ).2]
      have hnot : ¬ (occCount φ i (α i) - 1 + 1 < occCount φ i (α i)) := by omega
      simp [nextOnCycE, nextOccPadE, hnot]
  refine isNextChain_append h123 (by split_ifs <;> trivial) (fun _ hne2 => ?_)
  split_ifs with hi
  · simp [nextOnCycE, nextOutE, hi]
  · simp [hi] at hne2

private theorem ringListE_step (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    ∀ idx : Fin (ringListE φ α).length,
      (ringListE φ α)[(idx.1 + 1) % (ringListE φ α).length]'(Nat.mod_lt _ (by
        have := (ringListE_length_odd_and_ge_three φ hvars α).1; omega)) =
      nextOnCycE hvars α ((ringListE φ α)[idx.1]'idx.2) := by
  have hflat : ∀ (m : ℕ) (hm : m ≤ φ.numVars),
      IsNextChain (nextOnCycE hvars α)
        ((List.finRange m).flatMap fun i : Fin m => varSegE φ α ⟨i.1, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; simp [IsNextChain]
    | succ m ih =>
      intro hm
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
      have hmap : (List.map Fin.castSucc (List.finRange m)).flatMap
          (fun i : Fin (m + 1) => varSegE φ α ⟨i.1, by omega⟩) =
          (List.finRange m).flatMap (fun i : Fin m => varSegE φ α ⟨i.1, by omega⟩) := by
        rw [List.flatMap_map]; rfl
      rw [hmap]
      refine isNextChain_append (ih (by omega)) (varSegE_isNextChain φ hvars α ⟨m, by omega⟩)
        (fun hne1 hne2 => ?_)
      rw [varSegE_head]
      cases m with
      | zero => simp at hne1
      | succ m' =>
        have hsplit : (List.finRange (m' + 1)).flatMap (fun i : Fin (m' + 1) => varSegE φ α ⟨i.1, by omega⟩) =
            ((List.finRange m').map Fin.castSucc).flatMap (fun i : Fin (m' + 1) => varSegE φ α ⟨i.1, by omega⟩) ++
            varSegE φ α ⟨m', by omega⟩ := by
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]; rfl
        have hne_seg : varSegE φ α ⟨m', by omega⟩ ≠ [] := by simp [varSegE]
        have hlast : ((List.finRange (m' + 1)).flatMap fun i : Fin (m' + 1) => varSegE φ α ⟨i.1, by omega⟩).getLast hne1 =
            (varSegE φ α ⟨m', by omega⟩).getLast hne_seg := by
          simp only [hsplit, List.getLast_append_of_ne_nil _ hne_seg]
        rw [hlast, varSegE_last]
        have hlt : m' + 1 < φ.numVars := by omega
        simp [hlt, nextOnCycE]
  have hring_chain : IsNextChain (nextOnCycE hvars α) (ringListE φ α) := by
    unfold ringListE
    refine isNextChain_append (by simpa using hflat φ.numVars le_rfl) ⟨rfl, trivial⟩ (fun hne1 _ => ?_)
    have hsplit : (List.finRange φ.numVars).flatMap (varSegE φ α) =
        ((List.finRange (φ.numVars - 1)).map (fun i : Fin (φ.numVars - 1) => (⟨i.1, by omega⟩ : Fin φ.numVars))).flatMap (varSegE φ α) ++
        varSegE φ α ⟨φ.numVars - 1, by omega⟩ := by
      have hf : List.finRange φ.numVars =
          (List.finRange (φ.numVars - 1)).map (fun i : Fin (φ.numVars - 1) => (⟨i.1, by omega⟩ : Fin φ.numVars)) ++
          [⟨φ.numVars - 1, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          rw [List.getElem_finRange]
          by_cases hlt : idx < φ.numVars - 1
          · rw [List.getElem_append_left (by simp [hlt])]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp at h1; apply Fin.ext; simp; omega
      rw [hf, List.flatMap_append, List.flatMap_singleton]
    have hne_seg : varSegE φ α ⟨φ.numVars - 1, by omega⟩ ≠ [] := by simp [varSegE]
    have hlast : ((List.finRange φ.numVars).flatMap (varSegE φ α)).getLast hne1 =
        (varSegE φ α ⟨φ.numVars - 1, by omega⟩).getLast hne_seg := by
      simp only [hsplit, List.getLast_append_of_ne_nil _ hne_seg]
    rw [hlast, varSegE_last]
    have hnot : ¬ (φ.numVars - 1 + 1 < φ.numVars) := by omega
    simp [hnot, nextOnCycE, nextOutE]
  intro idx
  by_cases hlt : idx.1 + 1 < (ringListE φ α).length
  · have hmod : (idx.1 + 1) % (ringListE φ α).length = idx.1 + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod]
    exact isNextChain_getElem hring_chain idx.1 hlt
  · have heq : idx.1 + 1 = (ringListE φ α).length := by omega
    have hmod : (idx.1 + 1) % (ringListE φ α).length = 0 := by rw [heq, Nat.mod_self]
    simp only [hmod]
    have hlast : (ringListE φ α)[idx.1]'idx.2 = .backV true := by
      have hne : ringListE φ α ≠ [] := by
        have := (ringListE_length_odd_and_ge_three φ hvars α).1; intro h; rw [h] at this; simp at this
      have hget : (ringListE φ α)[idx.1]'idx.2 = (ringListE φ α).getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hget]; simp [ringListE]
    have hhead : (ringListE φ α)[0]'(by have := (ringListE_length_odd_and_ge_three φ hvars α).1; omega) =
        .inV ⟨0, hvars⟩ := by
      have hne : ringListE φ α ≠ [] := by
        have := (ringListE_length_odd_and_ge_three φ hvars α).1; intro h; rw [h] at this; simp at this
      have hf : List.finRange φ.numVars =
          ⟨0, hvars⟩ :: (List.finRange (φ.numVars - 1)).map (fun i : Fin (φ.numVars - 1) => (⟨i.1 + 1, by omega⟩ : Fin φ.numVars)) := by
        apply List.ext_getElem
        · simp; omega
        · intro k hk1 hk2
          cases k with
          | zero => simp
          | succ k' => simp
      simp [ringListE, hf, varSegE]
    rw [hlast, hhead]; rfl

/-- Bijection from the two slots `j ≠ jSat` of `Fin 3` onto `Bool`. -/
private def slotBit (jSat j : Fin 3) : Bool :=
  decide (j.1 = (jSat.1 + 1) % 3)

private theorem slotBit_ne_of_ne {jSat j₁ j₂ : Fin 3}
    (h1 : j₁ ≠ jSat) (h2 : j₂ ≠ jSat) (hne : j₁ ≠ j₂) :
    slotBit jSat j₁ ≠ slotBit jSat j₂ := by
  fin_cases jSat <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [slotBit]

/-- **Forward direction (`φ.Satisfiable → CutCoverEmptyOddCycle (emptyHardGraph4 φ hvars) 2`)**:
With `M = emptyMatching` (no matching edges at all), the cycle `C_α` and the 2-rule cut assignment
(`inV i → brS0 i _`, `occU x → clauseW c (slotBit (jSat c) j)`) satisfy all capacity bounds. -/
theorem cutCoverEmptyOddCycle_emptyHardGraph4_of_satisfiable
    (φ : Formula) (hvars : 0 < φ.numVars) (hsat : φ.Satisfiable) :
    CutCoverEmptyOddCycle (emptyHardGraph4 φ hvars) 2 := by
  classical
  obtain ⟨α, hα⟩ := hsat
  let G := emptyHardGraph4 φ hvars
  let L := ringListE φ α
  let m := L.length
  obtain ⟨hm3, hmodd⟩ := ringListE_length_odd_and_ge_three φ hvars α
  have hm3' : 3 ≤ m := hm3
  let v : Fin m → EmptyVert4 φ := fun i => L[i.1]'i.2
  have hv_inj : Function.Injective v := by
    intro i j hij
    exact List.nodup_iff_injective_getElem.mp (ringListE_nodup φ α) hij
  have hv_mem : ∀ u, (∃ i : Fin m, v i = u) ↔ onCycE α u := by
    intro u
    rw [← mem_ringListE_iff φ α u, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨k, hk, hku⟩ => ⟨⟨k, hk⟩, hku⟩⟩
  have hv_step : ∀ i : Fin m,
      v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = nextOnCycE hvars α (v i) :=
    ringListE_step φ hvars α
  have hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    rw [hv_step i]
    exact Or.inl (skelStepE_nextOnCycE ((hv_mem (v i)).mp ⟨i, rfl⟩))
  have hv_ind : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i j hij
    have hi : onCycE α (v i) := (hv_mem _).mp ⟨i, rfl⟩
    have hj : onCycE α (v j) := (hv_mem _).mp ⟨j, rfl⟩
    rw [onCycE_adj_iff_step hi hj] at hij
    rcases hij with h1 | h2
    · left; exact hv_inj (h1.trans (hv_step i).symm)
    · right
      let jprev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hsucc_prev : (jprev.1 + 1) % m = i.1 := by
        dsimp only [jprev]
        have hi_lt : i.1 < m := i.2
        by_cases h0 : i.1 = 0
        · rw [h0]; simp [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        · have hsub : (i.1 + m - 1) % m = i.1 - 1 := by
            have : i.1 + m - 1 = (i.1 - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi_lt]
      have hstep_j : v ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = v i := by
        rw [hv_step j]; exact h2.symm
      have hmod_eq : (j.1 + 1) % m = i.1 := congrArg Fin.val (hv_inj hstep_j)
      have hj_eq : j.1 = (i.1 + m - 1) % m := by
        have hj_lt : j.1 < m := j.2
        by_cases hjm : j.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hjm] at hmod_eq
          have : i.1 + m - 1 = j.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
        · have hj1 : j.1 + 1 = m := by omega
          rw [hj1, Nat.mod_self] at hmod_eq
          rw [← hmod_eq, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      exact Fin.ext hj_eq
  have hv_heavy : ∀ i : Fin m, 2 * 2 ≤ G.degree (v i) := by
    intro i
    exact (four_le_degreeE_iff φ hvars (v i)).mpr (onCycE_isSkel ((hv_mem _).mp ⟨i, rfl⟩))
  -- For each clause c, choose a satisfied literal slot jSat c : Fin 3
  have hex_sat : ∀ c : Fin φ.clauses.length,
      ∃ j : Fin 3, ¬ onCycE α (.occU (occIdxOf φ c j)) := by
    intro c
    obtain ⟨j, hj⟩ := hα c
    refine ⟨j, ?_⟩
    simp only [onCycE]
    have hspec := occPair_spec φ (occIdxOf φ c j)
    rw [occPair_occIdxOf] at hspec
    have hv_eq := congrArg Prod.fst hspec
    have hb_eq := congrArg Prod.snd hspec
    intro hbad
    have hj' : α (φ.clauses[c] j).1 = (φ.clauses[c] j).2 := hj
    rw [hv_eq, hb_eq, ← hbad] at hj'
    cases (occIdxOf φ c j).2.1 <;> simp at hj'
  let jSat : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hex_sat c)
  have hjSat_off : ∀ c : Fin φ.clauses.length, ¬ onCycE α (.occU (occIdxOf φ c (jSat c))) :=
    fun c => Classical.choose_spec (hex_sat c)
  -- The 2-rule cut assignment `cutToC`
  let cutToC : EmptyVert4 φ → EmptyVert4 φ → Prop := fun u w =>
    match u, w with
    | .inV i, .brS0 j _ => i = j
    | .occU x, .clauseW c d => (occPair φ x).1 = c ∧ d = slotBit (jSat c) (occPair φ x).2
    | _, _ => False
  refine ⟨m, hm3, hmodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, cutToC, ?_, ?_⟩
  · -- capC bound at every v i (max 1 (deg - 4) = 1)
    intro i
    have hdeg_eq : G.degree (v i) = 4 :=
      le_antisymm (emptyHardGraph4_degree_le_four φ hvars (v i)) (hv_heavy i)
    rw [hdeg_eq]; simp only [Nat.reduceSub, Nat.max_eq_left (Nat.zero_le 1)]
    have hcard_le1 : ∀ (S : Finset (EmptyVert4 φ)),
        (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ = w₂) → S.card ≤ 1 := by
      intro S huniq
      exact Finset.card_le_one.mpr huniq
    apply hcard_le1
    intro w₁ hw₁ w₂ hw₂
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    rcases hw₁ with ⟨_, hnotC₁, _, hcut₁⟩
    rcases hw₂ with ⟨_, hnotC₂, _, hcut₂⟩
    have hcut_cases : ∀ u w, cutToC u w →
        (∃ k b, u = .inV k ∧ w = .brS0 k b) ∨
        (∃ x, u = .occU x ∧ w = .clauseW (occPair φ x).1 (slotBit (jSat (occPair φ x).1) (occPair φ x).2)) := by
      intro u w h
      cases u with
      | inV k =>
        cases w with
        | brS0 j b => exact Or.inl ⟨k, b, rfl, by dsimp only [cutToC] at h; rw [h]⟩
        | _ => exact False.elim h
      | occU x =>
        cases w with
        | clauseW c d =>
          dsimp only [cutToC] at h
          rcases h with ⟨rfl, rfl⟩
          exact Or.inr ⟨x, rfl, rfl⟩
        | _ => exact False.elim h
      | _ => exact False.elim h
    rcases hcut_cases _ _ hcut₁ with ⟨k, b₁, hvi, rfl⟩ | ⟨x, hvi, rfl⟩
    · rcases hcut_cases _ _ hcut₂ with ⟨k₂, b₂, hvi2, rfl⟩ | ⟨x₂, hvi2, rfl⟩
      · rw [hvi] at hvi2; cases hvi2
        have hb1 : b₁ ≠ α k := fun h => by
          obtain ⟨j, hj⟩ := (hv_mem (.brS0 k b₁)).mpr h
          exact hnotC₁ j hj
        have hb2 : b₂ ≠ α k := fun h => by
          obtain ⟨j, hj⟩ := (hv_mem (.brS0 k b₂)).mpr h
          exact hnotC₂ j hj
        have hb_eq : b₁ = b₂ := by cases hαk : α k <;> rw [hαk] at hb1 hb2 <;> cases b₁ <;> cases b₂ <;> first | rfl | exact absurd rfl hb1 | exact absurd rfl hb2
        rw [hb_eq]
      · rw [hvi] at hvi2; cases hvi2
    · rcases hcut_cases _ _ hcut₂ with ⟨k₂, b₂, hvi2, rfl⟩ | ⟨x₂, hvi2, rfl⟩
      · rw [hvi] at hvi2; cases hvi2
      · rw [hvi] at hvi2; cases hvi2; rfl
  · -- capR bound at every w ∉ C with deg w ≥ 2 (≤ 1)
    intro w hnotC hdeg2
    have hnot_on : ¬ onCycE α w := fun hon => by
      obtain ⟨j, hj⟩ := (hv_mem w).mpr hon; exact hnotC j hj
    apply Finset.card_le_one.mpr
    intro u₁ hu₁ u₂ hu₂
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    rcases hu₁ with ⟨hadj₁, ⟨i₁, rfl⟩, hncut₁⟩
    rcases hu₂ with ⟨hadj₂, ⟨i₂, rfl⟩, hncut₂⟩
    have hon₁ : onCycE α (v i₁) := (hv_mem _).mp ⟨i₁, rfl⟩
    have hon₂ : onCycE α (v i₂) := (hv_mem _).mp ⟨i₂, rfl⟩
    rw [two_le_degreeE_iff] at hdeg2
    cases w with
    | inV _ | outV _ | linkV _ | backV _ => simp [onCycE] at hnot_on
    | brS0 k b =>
      -- Off-cycle brS0 k b: only skeleton neighbors are inV k (which has cutToC = True!) and nextBrS0E k b
      have hnbr : ∀ u, G.Adj (.brS0 k b) u → onCycE α u → ¬ cutToC u (.brS0 k b) → u = .outV k := by
        intro u hadj hu hnc
        change emptyAdj4 φ hvars (.brS0 k b) u at hadj
        rcases hadj with h | h | h | h
        · rw [skelStepE_from_brS0_iff] at h; subst h
          unfold nextBrS0E at hu ⊢
          split_ifs with h0
          · rfl
          · simp only [h0, ↓reduceDIte, onCycE] at hu; simp only [onCycE] at hnot_on; exact absurd hu hnot_on
        · rw [skelStepE_to_brS0_iff] at h; subst h
          exact absurd rfl hnc
        · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; rw [onCycE_isSkel hu] at h2; cases h2
        · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
      rw [hnbr _ hadj₁ hon₁ hncut₁, hnbr _ hadj₂ hon₂ hncut₂]
    | occU x =>
      -- Off-cycle occU x has NO on-cycle neighbors (prevOccUE and occPad x are on same off-branch, or brS0 off-branch)!
      exfalso
      change emptyAdj4 φ hvars (.occU x) (v i₁) at hadj₁
      rcases hadj₁ with h | h | h | h
      · simp only [skelStepE] at h; rw [h] at hon₁
        simp only [onCycE] at hon₁ hnot_on; exact hnot_on hon₁
      · rw [skelStepE_to_occU_iff] at h; rw [h] at hon₁
        rcases x with ⟨k, b, q⟩
        simp only [prevOccUE] at hon₁
        split_ifs at hon₁ <;> simp only [onCycE] at hon₁ hnot_on <;> exact hnot_on hon₁
      · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; rw [onCycE_isSkel hon₁] at h2; cases h2
      · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
    | occPad x =>
      -- Off-cycle occPad x: only possible on-cycle neighbor is outV x.1
      have hnbr : ∀ u, G.Adj (.occPad x) u → onCycE α u → u = .outV x.1 := by
        intro u hadj hu
        change emptyAdj4 φ hvars (.occPad x) u at hadj
        rcases hadj with h | h | h | h
        · rw [skelStepE_from_occPad_iff] at h; subst h
          unfold nextOccPadE at hu ⊢
          split_ifs with hq
          · simp only [hq, ↓reduceDIte, onCycE] at hu; simp only [onCycE] at hnot_on; exact absurd hu hnot_on
          · rfl
        · rw [skelStepE_to_occPad_iff] at h; subst h
          simp only [onCycE] at hu hnot_on; exact absurd hu hnot_on
        · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; rw [onCycE_isSkel hu] at h2; cases h2
        · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h2
      rw [hnbr _ hadj₁ hon₁, hnbr _ hadj₂ hon₂]
    | clauseW c d =>
      -- Neighbors of clauseW c d are occU (occIdxOf φ c j) for j : Fin 3;
      -- j ≠ jSat c and slotBit (jSat c) j ≠ d uniquely determines j!
      have hnbr : ∀ u, G.Adj (.clauseW c d) u → onCycE α u → ¬ cutToC u (.clauseW c d) →
          ∃ j : Fin 3, u = .occU (occIdxOf φ c j) ∧ j ≠ jSat c ∧ slotBit (jSat c) j ≠ d := by
        intro u hadj hu hnc
        change emptyAdj4 φ hvars (.clauseW c d) u at hadj
        rcases hadj with h | h | h | h
        · have ⟨h1, _⟩ := skelStepE_isSkel h; simp [isSkelE] at h1
        · have ⟨_, h2⟩ := skelStepE_isSkel h; simp [isSkelE] at h2
        · have ⟨h1, _⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h1
        · cases u with
          | occU x =>
            simp only [gadgetEdgeE] at h
            refine ⟨(occPair φ x).2, ?_, ?_, ?_⟩
            · congr 1; rw [← h]; exact (occIdxOf_occPair φ x).symm
            · intro hj
              have hxe : x = occIdxOf φ c (jSat c) := by
                rw [← hj, ← h]; exact (occIdxOf_occPair φ x).symm
              rw [hxe] at hu; exact hjSat_off c hu
            · intro hbit
              exact hnc ⟨h, hbit.symm⟩
          | _ => simp [gadgetEdgeE] at h
      obtain ⟨j₁, hu₁_eq, hj₁_ne, hb₁⟩ := hnbr _ hadj₁ hon₁ hncut₁
      obtain ⟨j₂, hu₂_eq, hj₂_ne, hb₂⟩ := hnbr _ hadj₂ hon₂ hncut₂
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        have hdiff := slotBit_ne_of_ne hj₁_ne hj₂_ne hne
        cases h1 : slotBit (jSat c) j₁ <;> cases h2 : slotBit (jSat c) j₂ <;>
          cases d <;> first | exact hb₁ h1 | exact hb₂ h2 | exact hdiff (h1.trans h2.symm)
      rw [hu₁_eq, hu₂_eq, hj_eq]
    | inLeaf _ | outLeaf _ | linkLeaf _ _ | backLeaf _ _ | brS0Leaf _ _ _ | padLeaf _ _ =>
      simp [isSkelE] at hdeg2

/-! ## 4. Reverse Direction: `CutCoverOddCycle (emptyHardGraph4 φ hvars) 2 → φ.Satisfiable` -/

/-- Bipartite 2-coloring of the skeleton minus the unique back-edge `{backV true, inV 0}`. -/
private def skelColorE {φ : Formula} : EmptyVert4 φ → Bool
  | .inV _ => false
  | .brS0 _ _ => true
  | .occU _ => false
  | .occPad _ => true
  | .outV _ => false
  | .linkV _ => true
  | .backV false => true
  | .backV true => false
  | _ => false

private theorem skelStepE_color_ne {φ : Formula} {hvars : 0 < φ.numVars}
    {u w : EmptyVert4 φ} (h : skelStepE φ hvars u w)
    (hnot : ¬ (u = .backV true ∧ w = .inV ⟨0, hvars⟩)) :
    skelColorE u ≠ skelColorE w := by
  cases u with
  | inV i =>
    cases w <;> simp [skelStepE] at h
    simp [skelColorE]
  | brS0 i b =>
    rw [skelStepE_from_brS0_iff] at h; subst h
    unfold nextBrS0E; split_ifs <;> simp [skelColorE]
  | occU x =>
    simp only [skelStepE] at h; subst h; simp [skelColorE]
  | occPad x =>
    rw [skelStepE_from_occPad_iff] at h; subst h
    unfold nextOccPadE; split_ifs <;> simp [skelColorE]
  | outV i =>
    rw [skelStepE_from_outV_iff] at h; subst h
    unfold nextOutE; split_ifs <;> simp [skelColorE]
  | linkV j =>
    cases w <;> simp [skelStepE] at h
    simp [skelColorE]
  | backV b =>
    cases b
    · cases w <;> simp [skelStepE] at h
      rename_i b2; cases b2 <;> simp at h
      simp [skelColorE]
    · cases w <;> simp [skelStepE] at h
      rename_i k
      have hk0 : k = ⟨0, hvars⟩ := Fin.ext h
      exact absurd ⟨rfl, congrArg EmptyVert4.inV hk0⟩ hnot
  | _ => simp [skelStepE] at h

private theorem skelAdjE_iff_step {φ : Formula} {hvars : 0 < φ.numVars}
    {u w : EmptyVert4 φ} (hu : isSkelE u = true) (hw : isSkelE w = true) :
    (emptyHardGraph4 φ hvars).Adj u w ↔ skelStepE φ hvars u w ∨ skelStepE φ hvars w u := by
  change emptyAdj4 φ hvars u w ↔ _
  unfold emptyAdj4
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; rw [hw] at h2; cases h2
    · have ⟨_, h2⟩ := gadgetEdgeE_isSkel h; rw [hu] at h2; cases h2
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Every odd cycle of skeleton vertices must contain the unique monochromatic back-edge
`{backV true, inV 0}`, hence contains both `backV true` and `inV 0`. -/
private theorem oddCycleE_contains_backV_and_inV0 {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (v : Fin m → EmptyVert4 φ)
    (hv_adj : ∀ i : Fin m,
      (emptyHardGraph4 φ hvars).Adj (v i) (v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_skel : ∀ i : Fin m, isSkelE (v i) = true) :
    (∃ i : Fin m, v i = .backV true) ∧ (∃ i : Fin m, v i = .inV ⟨0, hvars⟩) := by
  by_contra hno
  have hcol : ∀ i : Fin m,
      skelColorE (v i) ≠ skelColorE (v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    let j : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hadj := (skelAdjE_iff_step (hv_skel i) (hv_skel j)).mp (hv_adj i)
    rcases hadj with h | h
    · exact skelStepE_color_ne h (fun ⟨h1, h2⟩ => hno ⟨⟨i, h1⟩, ⟨j, h2⟩⟩)
    · exact (skelStepE_color_ne h (fun ⟨h1, h2⟩ => hno ⟨⟨j, h1⟩, ⟨i, h2⟩⟩)).symm
  have hpar : ∀ t : ℕ, (ht : t < m) →
      (t % 2 = 0 → skelColorE (v ⟨t, ht⟩) = skelColorE (v ⟨0, by omega⟩)) ∧
      (t % 2 = 1 → skelColorE (v ⟨t, ht⟩) ≠ skelColorE (v ⟨0, by omega⟩)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ t ih =>
      intro ht
      have ⟨he, ho⟩ := ih (by omega)
      have hstep := hcol ⟨t, by omega⟩
      have hmod : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt ht
      have hstep' : skelColorE (v ⟨t, by omega⟩) ≠ skelColorE (v ⟨t + 1, ht⟩) := by
        simpa [hmod] using hstep
      constructor
      · intro h0
        have h1 : t % 2 = 1 := by omega
        have hne := ho h1
        cases ha : skelColorE (v ⟨t, by omega⟩) <;> cases hb : skelColorE (v ⟨t + 1, ht⟩) <;>
          cases hc : skelColorE (v ⟨0, by omega⟩) <;> simp_all
      · intro h1
        have h0 : t % 2 = 0 := by omega
        rw [he h0] at hstep'; exact hstep'.symm
  obtain ⟨r, hr⟩ := hodd
  have hlast_par : (m - 1) % 2 = 0 := by omega
  have hlast_eq : skelColorE (v ⟨m - 1, by omega⟩) = skelColorE (v ⟨0, by omega⟩) :=
    (hpar (m - 1) (by omega)).1 hlast_par
  have hwrap := hcol ⟨m - 1, by omega⟩
  have hmod0 : (m - 1 + 1) % m = 0 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
  have hwrap' : skelColorE (v ⟨m - 1, by omega⟩) ≠ skelColorE (v ⟨0, by omega⟩) := by
    simpa [hmod0] using hwrap
  exact hwrap' hlast_eq

/-- For any vertex `u` on an induced cycle of length `m ≥ 3`, `u` has two distinct cycle
neighbors and at most two cycle neighbors. -/
private theorem cycle_two_distinct_neighbors {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → EmptyVert4 φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m,
      (emptyHardGraph4 φ hvars).Adj (v i) (v ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (i : Fin m) :
    ∃ w₁ w₂ : EmptyVert4 φ, w₁ ≠ w₂ ∧
      (∃ j₁, v j₁ = w₁) ∧ (∃ j₂, v j₂ = w₂) ∧
      (emptyHardGraph4 φ hvars).Adj (v i) w₁ ∧ (emptyHardGraph4 φ hvars).Adj (v i) w₂ := by
  let j₁ : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let j₂ : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hjne : j₁ ≠ j₂ := by
    intro h
    have hval : (i.1 + 1) % m = (i.1 + m - 1) % m := congrArg Fin.val h
    have hi : i.1 < m := i.2
    by_cases h0 : i.1 = 0
    · rw [h0] at hval
      have h1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + m - 1) % m = m - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      omega
    · by_cases hlast : i.1 + 1 = m
      · have h1 : (i.1 + 1) % m = 0 := by rw [hlast, Nat.mod_self]
        have h2 : (i.1 + m - 1) % m = i.1 - 1 := by
          have : i.1 + m - 1 = (i.1 - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (i.1 + m - 1) % m = i.1 - 1 := by
          have : i.1 + m - 1 = (i.1 - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  have hadj2 : (emptyHardGraph4 φ hvars).Adj (v i) (v j₂) := by
    have hstep := hv_adj j₂
    have hmod : (j₂.1 + 1) % m = i.1 := by
      dsimp only [j₂]
      have hi : i.1 < m := i.2
      by_cases h0 : i.1 = 0
      · rw [h0]; simp [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      · have : (i.1 + m - 1) % m = i.1 - 1 := by
          have : i.1 + m - 1 = (i.1 - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
    have hfin : (⟨(j₂.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := Fin.ext hmod
    rw [hfin] at hstep
    exact hstep.symm
  exact ⟨v j₁, v j₂, fun h => hjne (hv_inj h), ⟨j₁, rfl⟩, ⟨j₂, rfl⟩, hv_adj i, hadj2⟩

/-- In an induced cycle, a cycle vertex cannot be adjacent to three pairwise distinct cycle vertices. -/
private theorem cycle_not_three_neighbors {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → EmptyVert4 φ}
    (hv_ind : ∀ i j : Fin m, (emptyHardGraph4 φ hvars).Adj (v i) (v j) →
      j = ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    {i : Fin m} {a b c : EmptyVert4 φ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haC : ∃ j, v j = a) (hbC : ∃ j, v j = b) (hcC : ∃ j, v j = c)
    (haA : (emptyHardGraph4 φ hvars).Adj (v i) a)
    (hbA : (emptyHardGraph4 φ hvars).Adj (v i) b)
    (hcA : (emptyHardGraph4 φ hvars).Adj (v i) c) : False := by
  rcases haC with ⟨ja, rfl⟩; rcases hbC with ⟨jb, rfl⟩; rcases hcC with ⟨jc, rfl⟩
  rcases hv_ind i ja haA with rfl | rfl <;>
  rcases hv_ind i jb hbA with rfl | rfl <;>
  rcases hv_ind i jc hcA with rfl | rfl <;>
  first | exact hab rfl | exact hac rfl | exact hbc rfl

/-- **Reverse direction (`CutCoverOddCycle (emptyHardGraph4 φ hvars) 2 → φ.Satisfiable`)**:
Any induced odd cycle in the degree-≥4 skeleton of `emptyHardGraph4 φ hvars` must contain the
back-edge `{backV true, inV 0}`, hence traverses every variable gadget on exactly one branch
`α i : Bool`. If a clause had all three literals false under `α`, all three of its `occU`
vertices would lie on `C`, forcing both degree-3 `clauseW` vertices to be outside `C` and
unmatched by `M`, giving a `K_{3,2}` cut-cover contradiction (`2` edges at each of 3 `occU`s,
each using at most 1 `cutToC`, leaves 3 non-`cutToC` edges into 2 `clauseW`s of capacity 1). -/
theorem satisfiable_of_cutCoverOddCycle_emptyHardGraph4
    (φ : Formula) (hvars : 0 < φ.numVars)
    (hcc : CutCoverOddCycle (emptyHardGraph4 φ hvars) 2) :
    φ.Satisfiable := by
  classical
  let G := emptyHardGraph4 φ hvars
  rcases hcc with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, cutToC,
    hM_acc, hM_disj, hcapC, hcapR⟩
  let inC : EmptyVert4 φ → Prop := fun u => ∃ i : Fin m, v i = u
  have hv_skel : ∀ i : Fin m, isSkelE (v i) = true := fun i =>
    (four_le_degreeE_iff φ hvars (v i)).mp (hv_heavy i)
  have hinC_skel : ∀ {u}, inC u → isSkelE u = true := by
    rintro u ⟨i, rfl⟩; exact hv_skel i
  have htwo : ∀ {u}, inC u →
      ∃ w₁ w₂ : EmptyVert4 φ, w₁ ≠ w₂ ∧ inC w₁ ∧ inC w₂ ∧ G.Adj u w₁ ∧ G.Adj u w₂ := by
    rintro u ⟨i, rfl⟩; exact cycle_two_distinct_neighbors hm hv_inj hv_adj i
  have hnot3 : ∀ {u a b c : EmptyVert4 φ}, inC u →
      a ≠ b → a ≠ c → b ≠ c → inC a → inC b → inC c →
      G.Adj u a → G.Adj u b → G.Adj u c → False := by
    rintro u a b c ⟨i, rfl⟩ hab hac hbc haC hbC hcC haA hbA hcA
    exact cycle_not_three_neighbors hm hv_ind hab hac hbc haC hbC hcC haA hbA hcA
  -- Helper: if u ∈ C and every skeleton neighbor of u lies in {a, b}, then a ∈ C and b ∈ C.
  have hforce2 : ∀ {u a b : EmptyVert4 φ}, inC u →
      (∀ w, isSkelE w = true → G.Adj u w → w = a ∨ w = b) → inC a ∧ inC b := by
    intro u a b hu hdom
    obtain ⟨w₁, w₂, hne, hw₁C, hw₂C, ha₁, ha₂⟩ := htwo hu
    rcases hdom w₁ (hinC_skel hw₁C) ha₁ with rfl | rfl <;>
    rcases hdom w₂ (hinC_skel hw₂C) ha₂ with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨hw₁C, hw₂C⟩
    · exact ⟨hw₂C, hw₁C⟩
    · exact absurd rfl hne
  -- Skeleton neighbor classification for degree-2 and degree-3 skeleton vertices
  have hnbr_brS0 : ∀ (i : Fin φ.numVars) (b : Bool) (w : EmptyVert4 φ),
      isSkelE w = true → G.Adj (.brS0 i b) w → w = .inV i ∨ w = nextBrS0E φ i b := by
    intro i b w hw hadj
    rcases (skelAdjE_iff_step rfl hw).mp hadj with h | h
    · exact Or.inr ((skelStepE_from_brS0_iff).mp h)
    · exact Or.inl ((skelStepE_to_brS0_iff).mp h)
  have hnbr_occU : ∀ (x : OccIdx φ) (w : EmptyVert4 φ),
      isSkelE w = true → G.Adj (.occU x) w → w = prevOccUE φ x ∨ w = .occPad x := by
    intro x w hw hadj
    rcases (skelAdjE_iff_step rfl hw).mp hadj with h | h
    · exact Or.inr h
    · exact Or.inl ((skelStepE_to_occU_iff).mp h)
  have hnbr_occPad : ∀ (x : OccIdx φ) (w : EmptyVert4 φ),
      isSkelE w = true → G.Adj (.occPad x) w → w = .occU x ∨ w = nextOccPadE φ x := by
    intro x w hw hadj
    rcases (skelAdjE_iff_step rfl hw).mp hadj with h | h
    · exact Or.inr ((skelStepE_from_occPad_iff).mp h)
    · exact Or.inl ((skelStepE_to_occPad_iff).mp h)
  have hnbr_linkV : ∀ (j : Fin (φ.numVars - 1)) (w : EmptyVert4 φ),
      isSkelE w = true → G.Adj (.linkV j) w →
      w = .outV ⟨j.1, by omega⟩ ∨ w = .inV ⟨j.1 + 1, by omega⟩ := by
    intro j w hw hadj
    rcases (skelAdjE_iff_step rfl hw).mp hadj with h | h
    · cases w with
      | inV k =>
        simp only [skelStepE] at h
        exact Or.inr (congrArg EmptyVert4.inV (Fin.ext h))
      | _ => simp [skelStepE] at h
    · exact Or.inl ((skelStepE_to_linkV_iff).mp h)
  have hnbr_inV : ∀ (i : Fin φ.numVars) (w : EmptyVert4 φ),
      isSkelE w = true → G.Adj (.inV i) w →
      w = prevInE φ i ∨ w = .brS0 i false ∨ w = .brS0 i true := by
    intro i w hw hadj
    rcases (skelAdjE_iff_step rfl hw).mp hadj with h | h
    · cases w with
      | brS0 k b =>
        simp only [skelStepE] at h; subst h
        cases b
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      | _ => simp [skelStepE] at h
    · exact Or.inl ((skelStepE_to_inV_iff).mp h)
  have hnbr_outV : ∀ (i : Fin φ.numVars) (w : EmptyVert4 φ),
      isSkelE w = true → G.Adj (.outV i) w →
      w = branchEndE φ i false ∨ w = branchEndE φ i true ∨ w = nextOutE φ i := by
    intro i w hw hadj
    rcases (skelAdjE_iff_step rfl hw).mp hadj with h | h
    · exact Or.inr (Or.inr ((skelStepE_from_outV_iff).mp h))
    · rcases (skelStepE_to_outV_iff).mp h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  -- Forward propagation along an active branch (i, b): brS0 i b ∈ C → all occU/occPad & outV i ∈ C
  have hbranch_on : ∀ (i : Fin φ.numVars) (b : Bool), inC (.brS0 i b) →
      (∀ q : Fin (occCount φ i b), inC (.occU ⟨i, b, q⟩) ∧ inC (.occPad ⟨i, b, q⟩)) ∧
      inC (.outV i) := by
    intro i b hbr
    have hnext := (hforce2 hbr (hnbr_brS0 i b)).2
    by_cases h0 : occCount φ i b = 0
    · refine ⟨fun q => absurd q.2 (by omega), ?_⟩
      simpa [nextBrS0E, h0] using hnext
    · have hpos : 0 < occCount φ i b := Nat.pos_of_ne_zero h0
      have hq0 : inC (.occU ⟨i, b, ⟨0, hpos⟩⟩) := by simpa [nextBrS0E, h0] using hnext
      have hstep : ∀ (t : ℕ) (ht : t < occCount φ i b),
          inC (.occU ⟨i, b, ⟨t, ht⟩⟩) ∧ inC (.occPad ⟨i, b, ⟨t, ht⟩⟩) := by
        intro t
        induction t with
        | zero =>
          intro ht
          have hu : inC (.occU ⟨i, b, ⟨0, ht⟩⟩) := hq0
          exact ⟨hu, (hforce2 hu (hnbr_occU _)).2⟩
        | succ t ih =>
          intro ht
          have hpad := (ih (by omega)).2
          have hnx := (hforce2 hpad (hnbr_occPad _)).2
          have hu : inC (.occU ⟨i, b, ⟨t + 1, ht⟩⟩) := by simpa [nextOccPadE, ht] using hnx
          exact ⟨hu, (hforce2 hu (hnbr_occU _)).2⟩
      refine ⟨fun q => hstep q.1 q.2, ?_⟩
      have hlast_pad := (hstep (occCount φ i b - 1) (by omega)).2
      have hnx := (hforce2 hlast_pad (hnbr_occPad _)).2
      have hnot : ¬ (occCount φ i b - 1 + 1 < occCount φ i b) := by omega
      simpa [nextOccPadE, hnot] using hnx
  -- Backward exclusion along an inactive branch (i, b): brS0 i b ∉ C → no occU/occPad & branchEndE ∉ C
  have hbranch_off : ∀ (i : Fin φ.numVars) (b : Bool), ¬ inC (.brS0 i b) →
      (∀ q : Fin (occCount φ i b), ¬ inC (.occU ⟨i, b, q⟩) ∧ ¬ inC (.occPad ⟨i, b, q⟩)) ∧
      ¬ inC (branchEndE φ i b) := by
    intro i b hnbr0
    have hstep : ∀ (t : ℕ) (ht : t < occCount φ i b),
        ¬ inC (.occU ⟨i, b, ⟨t, ht⟩⟩) ∧ ¬ inC (.occPad ⟨i, b, ⟨t, ht⟩⟩) := by
      intro t
      induction t with
      | zero =>
        intro ht
        have hnu : ¬ inC (.occU ⟨i, b, ⟨0, ht⟩⟩) := fun hu =>
          hnbr0 (by simpa [prevOccUE] using (hforce2 hu (hnbr_occU _)).1)
        exact ⟨hnu, fun hp => hnu (hforce2 hp (hnbr_occPad _)).1⟩
      | succ t ih =>
        intro ht
        have hnp_prev := (ih (by omega)).2
        have hnu : ¬ inC (.occU ⟨i, b, ⟨t + 1, ht⟩⟩) := fun hu =>
          hnp_prev (by simpa [prevOccUE] using (hforce2 hu (hnbr_occU _)).1)
        exact ⟨hnu, fun hp => hnu (hforce2 hp (hnbr_occPad _)).1⟩
    refine ⟨fun q => hstep q.1 q.2, ?_⟩
    unfold branchEndE
    split_ifs with h0
    · exact hnbr0
    · exact (hstep (occCount φ i b - 1) (by omega)).2
  -- Start from the odd-cycle back-edge: backV true ∈ C and inV 0 ∈ C
  obtain ⟨hback_inC, hin0_inC⟩ := oddCycleE_contains_backV_and_inV0 hm hodd v hv_adj hv_skel
  -- Induct across variables 0 .. φ.numVars - 1
  have hvar_inC : ∀ (k : ℕ) (hk : k < φ.numVars),
      inC (.inV ⟨k, hk⟩) ∧ inC (prevInE φ ⟨k, hk⟩) ∧
      ∃ b : Bool,
        (∀ q : Fin (occCount φ ⟨k, hk⟩ b), inC (.occU ⟨⟨k, hk⟩, b, q⟩)) ∧
        (∀ q : Fin (occCount φ ⟨k, hk⟩ (!b)), ¬ inC (.occU ⟨⟨k, hk⟩, !b, q⟩)) ∧
        inC (.outV ⟨k, hk⟩) ∧ inC (nextOutE φ ⟨k, hk⟩) := by
    intro k
    have hstep_var : ∀ (i : Fin φ.numVars),
        inC (.inV i) → inC (prevInE φ i) →
        ∃ b : Bool,
          (∀ q : Fin (occCount φ i b), inC (.occU ⟨i, b, q⟩)) ∧
          (∀ q : Fin (occCount φ i (!b)), ¬ inC (.occU ⟨i, !b, q⟩)) ∧
          inC (.outV i) ∧ inC (nextOutE φ i) := by
      intro i hin hprev
      -- Exactly one of brS0 i false, brS0 i true is in C
      have hat_least : inC (.brS0 i false) ∨ inC (.brS0 i true) := by
        obtain ⟨w₁, w₂, hne, hw₁C, hw₂C, ha₁, ha₂⟩ := htwo hin
        rcases hnbr_inV i w₁ (hinC_skel hw₁C) ha₁ with rfl | rfl | rfl
        · rcases hnbr_inV i w₂ (hinC_skel hw₂C) ha₂ with h | rfl | rfl
          · exact absurd h.symm hne
          · exact Or.inl hw₂C
          · exact Or.inr hw₂C
        · exact Or.inl hw₁C
        · exact Or.inr hw₁C
      have hnot_both : ¬ (inC (.brS0 i false) ∧ inC (.brS0 i true)) := by
        rintro ⟨hf, ht⟩
        have hne1 : prevInE φ i ≠ .brS0 i false := by unfold prevInE; split_ifs <;> simp
        have hne2 : prevInE φ i ≠ .brS0 i true := by unfold prevInE; split_ifs <;> simp
        have hadj_prev : G.Adj (.inV i) (prevInE φ i) :=
          Or.inr (Or.inl ((skelStepE_to_inV_iff).mpr rfl))
        have hadj_f : G.Adj (.inV i) (.brS0 i false) := Or.inl rfl
        have hadj_t : G.Adj (.inV i) (.brS0 i true) := Or.inl rfl
        exact hnot3 hin hne1 hne2 (by simp) hprev hf ht hadj_prev hadj_f hadj_t
      obtain ⟨b, hb_on, hb_off⟩ : ∃ b : Bool, inC (.brS0 i b) ∧ ¬ inC (.brS0 i (!b)) := by
        rcases hat_least with hf | ht
        · exact ⟨false, hf, fun h => hnot_both ⟨hf, h⟩⟩
        · exact ⟨true, ht, fun h => hnot_both ⟨h, ht⟩⟩
      obtain ⟨hon_occ, hout⟩ := hbranch_on i b hb_on
      obtain ⟨hoff_occ, hoff_end⟩ := hbranch_off i (!b) hb_off
      -- At outV i ∈ C, branchEndE i (!b) ∉ C forces nextOutE i ∈ C
      have hnextOut : inC (nextOutE φ i) := by
        obtain ⟨w₁, w₂, hne, hw₁C, hw₂C, ha₁, ha₂⟩ := htwo hout
        have hcase : ∀ w, inC w → G.Adj (.outV i) w → w = branchEndE φ i b ∨ w = nextOutE φ i := by
          intro w hwC hadj
          rcases hnbr_outV i w (hinC_skel hwC) hadj with rfl | rfl | rfl
          · cases b
            · exact Or.inl rfl
            · exact absurd hwC hoff_end
          · cases b
            · exact absurd hwC hoff_end
            · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hcase w₁ hw₁C ha₁ with rfl | rfl
        · rcases hcase w₂ hw₂C ha₂ with h | rfl
          · exact absurd h.symm hne
          · exact hw₂C
        · exact hw₁C
      exact ⟨b, fun q => (hon_occ q).1, fun q => (hoff_occ q).1, hout, hnextOut⟩
    induction k with
    | zero =>
      intro hk
      have hin0 : inC (.inV ⟨0, hk⟩) := hin0_inC
      have hprev0 : inC (prevInE φ ⟨0, hk⟩) := by simpa [prevInE] using hback_inC
      exact ⟨hin0, hprev0, hstep_var ⟨0, hk⟩ hin0 hprev0⟩
    | succ k ih =>
      intro hk
      obtain ⟨_, _, _, _, _, _, hnext_prev⟩ := ih (by omega)
      have hlink : inC (.linkV ⟨k, by omega⟩) := by
        have hlt : k + 1 < φ.numVars := hk
        simpa [nextOutE, hlt] using hnext_prev
      have hin_k : inC (.inV ⟨k + 1, hk⟩) := (hforce2 hlink (hnbr_linkV ⟨k, by omega⟩)).2
      have hprev_k : inC (prevInE φ ⟨k + 1, hk⟩) := by
        have hpos : 0 < k + 1 := Nat.succ_pos k
        simpa [prevInE, hpos] using hlink
      exact ⟨hin_k, hprev_k, hstep_var ⟨k + 1, hk⟩ hin_k hprev_k⟩
  -- Extract the truth assignment α : Fin φ.numVars → Bool
  let α : Fin φ.numVars → Bool := fun i => Classical.choose (hvar_inC i.1 i.2).2.2
  have hα_on : ∀ (i : Fin φ.numVars) (q : Fin (occCount φ i (α i))),
      inC (.occU ⟨i, α i, q⟩) := fun i =>
    (Classical.choose_spec (hvar_inC i.1 i.2).2.2).1
  refine ⟨α, fun c => ?_⟩
  -- Prove clause c has a satisfied literal by contradiction (K_{3,2} cut-cover contradiction)
  by_contra hall_false
  push_neg at hall_false
  -- All 3 literal occurrence vertices u j := occU (occIdxOf φ c j) lie in C!
  have hu_inC : ∀ j : Fin 3, inC (.occU (occIdxOf φ c j)) := by
    intro j
    have hspec := occPair_spec φ (occIdxOf φ c j)
    rw [occPair_occIdxOf] at hspec
    have hv_eq := congrArg Prod.fst hspec
    have hb_eq := congrArg Prod.snd hspec
    have hf : α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 := hall_false j
    rw [hv_eq, hb_eq] at hf
    have hbeq : (occIdxOf φ c j).2.1 = α (occIdxOf φ c j).1 := by
      cases ha : α (occIdxOf φ c j).1 <;> cases hb : (occIdxOf φ c j).2.1 <;>
        rw [ha, hb] at hf <;> first | rfl | exact absurd rfl hf
    rcases hx : occIdxOf φ c j with ⟨ivar, b, q⟩
    rw [hx] at hbeq
    dsimp only at hbeq
    subst hbeq
    exact hα_on ivar q
  -- Both clauseW c d (d : Bool) are outside C, have degree 3 ≥ 2, and are fixed by M!
  have hw_notC : ∀ d : Bool, ∀ r : Fin m, v r ≠ .clauseW c d := by
    intro d r hr
    have hsk := hv_skel r; rw [hr] at hsk; simp [isSkelE] at hsk
  have hw_deg : ∀ d : Bool, G.degree (.clauseW c d) = 3 := fun d =>
    degreeE_clauseW c d
  have hw_adj : ∀ (j : Fin 3) (d : Bool), G.Adj (.occU (occIdxOf φ c j)) (.clauseW c d) := by
    intro j d
    exact Or.inr (Or.inr (Or.inl (by simp [gadgetEdgeE, occPair_occIdxOf])))
  have hw_fixM : ∀ d : Bool, M.val (.clauseW c d) = .clauseW c d := by
    intro d
    rcases hM_acc (.clauseW c d) with hfix | hadj
    · exact hfix
    · -- Any neighbor of clauseW c d is an occU (occIdxOf φ c j), which is in C and fixed by M!
      exfalso
      change emptyAdj4 φ hvars (.clauseW c d) (M.val (.clauseW c d)) at hadj
      rcases hadj with h | h | h | h
      · have ⟨h1, _⟩ := skelStepE_isSkel h; simp [isSkelE] at h1
      · have ⟨_, h2⟩ := skelStepE_isSkel h; simp [isSkelE] at h2
      · have ⟨h1, _⟩ := gadgetEdgeE_isSkel h; simp [isSkelE] at h1
      · cases hm_eq : M.val (.clauseW c d) with
        | occU x =>
          rw [hm_eq] at h
          simp only [gadgetEdgeE] at h
          have hxe : x = occIdxOf φ c (occPair φ x).2 := by
            rw [← h]; exact (occIdxOf_occPair φ x).symm
          obtain ⟨r, hr⟩ := hu_inC (occPair φ x).2
          rw [← hxe] at hr
          have hMr := hM_disj r
          rw [hr] at hMr
          have hinv := M.prop (.clauseW c d)
          rw [hm_eq, hMr] at hinv
          cases hinv
        | _ => rw [hm_eq] at h; simp [gadgetEdgeE] at h
  -- At each j : Fin 3, capC at u_j ≤ 1 gives some d : Bool with ¬ cutToC u_j (clauseW c d)
  have hex_uncut : ∀ j : Fin 3, ∃ d : Bool, ¬ cutToC (.occU (occIdxOf φ c j)) (.clauseW c d) := by
    intro j
    obtain ⟨r, hr⟩ := hu_inC j
    by_contra hall_cut
    push_neg at hall_cut
    have hcap := hcapC r
    have hdeg_r : G.degree (v r) = 4 := by
      rw [hr]; exact degreeE_occU (occIdxOf φ c j)
    rw [hdeg_r] at hcap
    simp only [Nat.reduceSub, Nat.max_eq_left (Nat.zero_le 1)] at hcap
    have hmem : ∀ d : Bool,
        .clauseW c d ∈ ((G.neighborFinset (v r)).filter fun w =>
          (∀ s : Fin m, v s ≠ w) ∧ M.val w = w ∧ 2 ≤ G.degree w ∧ cutToC (v r) w) := by
      intro d
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨by rw [hr]; exact hw_adj j d, hw_notC d, hw_fixM d, by rw [hw_deg d]; omega,
        by rw [hr]; exact hall_cut d⟩
    have heq : EmptyVert4.clauseW c false = .clauseW c true :=
      Finset.card_le_one.mp hcap _ (hmem false) _ (hmem true)
    cases heq
  -- Pigeonhole on Fin 3 → Bool: two distinct j₁ ≠ j₂ share the same d* : Bool
  let dOf : Fin 3 → Bool := fun j => Classical.choose (hex_uncut j)
  have hdOf : ∀ j : Fin 3, ¬ cutToC (.occU (occIdxOf φ c j)) (.clauseW c (dOf j)) :=
    fun j => Classical.choose_spec (hex_uncut j)
  have hpig : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ dOf j₁ = dOf j₂ := by
    cases h0 : dOf 0 <;> cases h1 : dOf 1 <;> cases h2 : dOf 2
    · exact ⟨0, 1, by decide, by rw [h0, h1]⟩
    · exact ⟨0, 1, by decide, by rw [h0, h1]⟩
    · exact ⟨0, 2, by decide, by rw [h0, h2]⟩
    · exact ⟨1, 2, by decide, by rw [h1, h2]⟩
    · exact ⟨1, 2, by decide, by rw [h1, h2]⟩
    · exact ⟨0, 2, by decide, by rw [h0, h2]⟩
    · exact ⟨0, 1, by decide, by rw [h0, h1]⟩
    · exact ⟨0, 1, by decide, by rw [h0, h1]⟩
  obtain ⟨j₁, j₂, hjne, hdeq⟩ := hpig
  -- Contradict hcapR at clauseW c (dOf j₁) (bound ≤ 1, but both u_{j₁} ≠ u_{j₂} belong!)
  let dStar := dOf j₁
  have hcapW := hcapR (.clauseW c dStar) (hw_notC dStar) (hw_fixM dStar)
    (by dsimp only; rw [hw_deg dStar]; omega)
  simp only [Nat.reduceSub] at hcapW
  have hmem1 : .occU (occIdxOf φ c j₁) ∈ ((G.neighborFinset (.clauseW c dStar)).filter fun u =>
      (∃ s : Fin m, v s = u) ∧ ¬ cutToC u (.clauseW c dStar)) := by
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨(hw_adj j₁ dStar).symm, hu_inC j₁, hdOf j₁⟩
  have hmem2 : .occU (occIdxOf φ c j₂) ∈ ((G.neighborFinset (.clauseW c dStar)).filter fun u =>
      (∃ s : Fin m, v s = u) ∧ ¬ cutToC u (.clauseW c dStar)) := by
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨(hw_adj j₂ dStar).symm, hu_inC j₂, by dsimp only [dStar]; rw [hdeq]; exact hdOf j₂⟩
  have hu_eq : EmptyVert4.occU (occIdxOf φ c j₁) = .occU (occIdxOf φ c j₂) :=
    Finset.card_le_one.mp hcapW _ hmem1 _ hmem2
  have hidx_eq : occIdxOf φ c j₁ = occIdxOf φ c j₂ := EmptyVert4.occU.inj hu_eq
  have hpair_eq := congrArg (occPair φ) hidx_eq
  rw [occPair_occIdxOf, occPair_occIdxOf] at hpair_eq
  exact hjne (congrArg Prod.snd hpair_eq)

/-! ## 5. Main Equivalences: Empty-Start and General Weak Convergence at `k = 2, Δ ≤ 4` -/

/-- All three cut-cover conditions collapse to `φ.Satisfiable` on `emptyHardGraph4 φ hvars`! -/
theorem cutCoverEmptyOddCycle_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverEmptyOddCycle (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable :=
  ⟨fun h =>
      satisfiable_of_cutCoverOddCycle_emptyHardGraph4 φ hvars
        (vecCutCoverOddCycle_of_vecCutCoverHeavyM
          (vecCutCoverHeavyM_of_vecCutCoverEmptyOddCycle h)),
    cutCoverEmptyOddCycle_emptyHardGraph4_of_satisfiable φ hvars⟩

theorem cutCoverHeavyM_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverHeavyM (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable :=
  ⟨fun h =>
      satisfiable_of_cutCoverOddCycle_emptyHardGraph4 φ hvars
        (vecCutCoverOddCycle_of_vecCutCoverHeavyM h),
    fun h =>
      vecCutCoverHeavyM_of_vecCutCoverEmptyOddCycle
        (cutCoverEmptyOddCycle_emptyHardGraph4_of_satisfiable φ hvars h)⟩

theorem cutCoverOddCycle_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverOddCycle (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable :=
  ⟨satisfiable_of_cutCoverOddCycle_emptyHardGraph4 φ hvars,
    fun h =>
      vecCutCoverOddCycle_of_vecCutCoverHeavyM
        (vecCutCoverHeavyM_of_vecCutCoverEmptyOddCycle
          (cutCoverEmptyOddCycle_emptyHardGraph4_of_satisfiable φ hvars h))⟩

/-- **Main Theorem (Empty-Start Weak Convergence at `k = 2, Δ ≤ 4`)**:
`¬ WeakEmptyConvBound (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable`. -/
theorem not_weakEmptyConvBound_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakEmptyConvBound (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable := by
  constructor
  · intro hnot
    have hhm : CutCoverHeavyM (emptyHardGraph4 φ hvars) 2 := by
      by_contra hn
      exact hnot (weakEmptyConvBound_of_not_cutCoverHeavyM_of_deg_lt_three_mul
        (emptyHardGraph4_degree_lt_six φ hvars) hn)
    exact (cutCoverHeavyM_emptyHardGraph4_iff φ hvars).mp hhm
  · intro hsat
    exact not_weakEmptyConvBound_of_cutCoverEmptyOddCycle (by omega)
      (cutCoverEmptyOddCycle_emptyHardGraph4_of_satisfiable φ hvars hsat)

theorem weakEmptyConvBound_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    WeakEmptyConvBound (emptyHardGraph4 φ hvars) 2 ↔ ¬ φ.Satisfiable := by
  rw [← not_weakEmptyConvBound_emptyHardGraph4_iff φ hvars, not_not]

/-- **Simultaneous General-Start Weak Convergence Equivalence at `k = 2, Δ ≤ 4`**:
`¬ WeakConvBound (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable`. -/
theorem not_weakConvBound_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable := by
  rw [weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul (by omega)
        (emptyHardGraph4_degree_lt_six φ hvars),
      not_not]
  exact cutCoverOddCycle_emptyHardGraph4_iff φ hvars

theorem weakConvBound_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    WeakConvBound (emptyHardGraph4 φ hvars) 2 ↔ ¬ φ.Satisfiable := by
  rw [weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul (by omega)
        (emptyHardGraph4_degree_lt_six φ hvars),
      cutCoverOddCycle_emptyHardGraph4_iff φ hvars]

end Roommates.Convergence.WeakEmptyHardness
