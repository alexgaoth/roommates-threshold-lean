import Convergence.WeakHardness

/-!
# Sharp Degree-4 NP/coNP-Hardness of `CutCoverOddCycle G 2` and `WeakConvBound G 2`

For every 3-CNF formula `φ : Formula` with `0 < φ.numVars`, we construct an explicit linear-size
simple graph (with decidable adjacency) `hardGraph4 φ hvars` on `HardVert4 φ` such that:
- `Fintype.card (HardVert4 φ) = 13 * φ.numVars + 25 * φ.clauses.length + 3`
  (`≤ 25 * (φ.numVars + φ.clauses.length)`),
- `∀ v, (hardGraph4 φ hvars).degree v ≤ 4`,
- `CutCoverOddCycle (hardGraph4 φ hvars) 2 ↔ φ.Satisfiable`,
- `¬ WeakConvBound (hardGraph4 φ hvars) 2 ↔ φ.Satisfiable`
  (combining with Theorem 13 of `Convergence.WeakExact`).

Together with the easy-side theorem `weakConvBound_of_degree_lt_two_mul` proved below from the
public theorem `WeakChar.weakConvBound_of_coreGraph_bipartite` (`∀ v, G.degree v < 2 * k →
WeakConvBound G k`), this gives the two sides of the maximum-degree threshold for
`WeakConvBound G 2` (weak `2`-convergence of each strict profile from each acceptable
matching): with `Δ ≤ 3` it holds, and with `Δ ≤ 4` the reduction below applies.

What this file does not give: for `Δ ≤ 3` the public Theorem 1 (`StrongChar.lean`) already gives
strong convergence, which is more; nothing on `WeakEmptyConvBound` (the start from the empty
matching); nothing on maximum degree `2 * k` for `k ≥ 3`. The statement for `Δ ≤ 4` also follows
from the reduction of `Convergence.WeakHardness` (`Δ ≤ 5`) by a local replacement of each
occurrence block (4 vertices by 8 vertices); that derivation is by hand and is not in Lean.
This file proves the reduction again for the new graph.

No extra hypothesis on the clauses is needed: the clause list may be empty, a clause may have
repeated or complementary literals, and a variable need not occur in any clause.
As in `Complexity.NPComplete` and `Convergence.WeakHardness`, three complexity-theoretic facts
remain external to Lean: 3-SAT is NP-complete, the graph construction runs in polynomial time,
and `CutCoverOddCycle G 2` (resp. `WeakConvBound G 2`) belongs to NP (resp. coNP under `Δ < 6`).
-/

namespace Roommates.Convergence.WeakHardnessDeg4

open Roommates Roommates.Convergence Roommates.Convergence.WeakThresholds
  Roommates.Convergence.WeakChar Roommates.Convergence.WeakExact
open Roommates.Convergence.WeakHardness
  (occCount OccIdx occPair occPair_mem_litOccs occPair_spec occPair_injective occPair_surjective
   occEquiv occIdxOf occPair_occIdxOf occIdxOf_occPair occIdxOf_injective card_occIdx)
open Roommates.Complexity (Formula)

/-! ## Section 0: Easy Side of the Maximum-Degree Threshold (`Δ(G) < 2k`) -/

/-- **Easy side of the maximum-degree threshold (`Δ(G) < 2 * k`)**:
Every finite simple graph with `∀ v, G.degree v < 2 * k` satisfies `WeakConvBound G k`.
For `1 ≤ k`, this follows directly from the public theorem
`Roommates.Convergence.WeakChar.weakConvBound_of_coreGraph_bipartite` (in `Convergence/WeakChar.lean`),
since `coreGraph G k` has no edges when every vertex has degree strictly less than `2 * k`.
For `k = 0`, the degree hypothesis forces the vertex set to be empty, where stability is vacuous. -/
theorem weakConvBound_of_degree_lt_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v < 2 * k) :
    WeakConvBound G k := by
  by_cases hk : 1 ≤ k
  · apply weakConvBound_of_coreGraph_bipartite hk
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
    intro u v huv
    exfalso
    have hu := hdeg u
    have hv := hdeg v
    rcases huv.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · intro p μ₀ hacc
    refine ⟨μ₀, Relation.ReflTransGen.refl, hacc, fun u _ _ => ?_⟩
    have := hdeg u
    omega

/-- Complementary easy-side statement for `CutCoverOddCycle`: no graph with all degrees strictly
below `2 * k` admits a cut-cover odd cycle in `H_k(G)` (since `H_k(G)` is empty). -/
theorem not_cutCoverOddCycle_of_degree_lt_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v < 2 * k) :
    ¬ CutCoverOddCycle G k := by
  rintro ⟨m, hm, _, v, _, _, _, hv_heavy, _⟩
  have h0 : 2 * k ≤ G.degree (v ⟨0, by omega⟩) := hv_heavy ⟨0, by omega⟩
  have hlt := hdeg (v ⟨0, by omega⟩)
  omega

/-! ## Section 1: Vertex Type `HardVert4`, `Fintype`, and Exact Linear Cardinality -/

/-- Vertex set of the degree-`≤ 4` 3-SAT reduction graph `hardGraph4 φ hvars`. -/
inductive HardVert4 (φ : Formula) where
  | clauseV  (c : Fin φ.clauses.length)
  | inV      (i : Fin φ.numVars)
  | outV     (i : Fin φ.numVars)
  | inLeaf   (i : Fin φ.numVars)
  | outLeaf  (i : Fin φ.numVars)
  | linkV    (j : Fin (φ.numVars - 1))
  | linkLeaf (j : Fin (φ.numVars - 1)) (l : Bool)
  | backV    (b : Bool)
  | backLeaf (b : Bool) (l : Bool)
  | brS0     (i : Fin φ.numVars) (b : Bool)
  | brS0Leaf (i : Fin φ.numVars) (b : Bool) (l : Bool)
  | occV     (x : OccIdx φ) (t : Fin 4)
  | padLeaf  (x : OccIdx φ) (l : Bool)
  | drain    (x : OccIdx φ) (d : Bool)
  deriving DecidableEq

/-- Sum-product representation of `HardVert4 φ` used for `Fintype` and exact vertex counting. -/
private abbrev HardVert4Repr (φ : Formula) : Type :=
  (Fin φ.clauses.length ⊕ (Fin φ.numVars × Fin 4)) ⊕
  (((Fin (φ.numVars - 1) ⊕ Bool) × (Unit ⊕ Bool)) ⊕
   ((Fin φ.numVars × Bool × (Unit ⊕ Bool)) ⊕
    (OccIdx φ × (Fin 4 ⊕ (Bool ⊕ Bool)))))

private def toRepr4 {φ : Formula} : HardVert4 φ → HardVert4Repr φ
  | .clauseV c      => .inl (.inl c)
  | .inV i          => .inl (.inr (i, 0))
  | .inLeaf i       => .inl (.inr (i, 1))
  | .outV i         => .inl (.inr (i, 2))
  | .outLeaf i      => .inl (.inr (i, 3))
  | .linkV j        => .inr (.inl (.inl j, .inl ()))
  | .linkLeaf j l   => .inr (.inl (.inl j, .inr l))
  | .backV b        => .inr (.inl (.inr b, .inl ()))
  | .backLeaf b l   => .inr (.inl (.inr b, .inr l))
  | .brS0 i b       => .inr (.inr (.inl (i, b, .inl ())))
  | .brS0Leaf i b l => .inr (.inr (.inl (i, b, .inr l)))
  | .occV x t       => .inr (.inr (.inr (x, .inl t)))
  | .padLeaf x l    => .inr (.inr (.inr (x, .inr (.inl l))))
  | .drain x d      => .inr (.inr (.inr (x, .inr (.inr d))))

private def fromRepr4 {φ : Formula} : HardVert4Repr φ → HardVert4 φ
  | .inl (.inl c)                          => .clauseV c
  | .inl (.inr (i, ⟨0, _⟩))                => .inV i
  | .inl (.inr (i, ⟨1, _⟩))                => .inLeaf i
  | .inl (.inr (i, ⟨2, _⟩))                => .outV i
  | .inl (.inr (i, ⟨3, _⟩))                => .outLeaf i
  | .inr (.inl (.inl j, .inl ()))          => .linkV j
  | .inr (.inl (.inl j, .inr l))           => .linkLeaf j l
  | .inr (.inl (.inr b, .inl ()))          => .backV b
  | .inr (.inl (.inr b, .inr l))           => .backLeaf b l
  | .inr (.inr (.inl (i, b, .inl ())))     => .brS0 i b
  | .inr (.inr (.inl (i, b, .inr l)))      => .brS0Leaf i b l
  | .inr (.inr (.inr (x, .inl t)))         => .occV x t
  | .inr (.inr (.inr (x, .inr (.inl l))))  => .padLeaf x l
  | .inr (.inr (.inr (x, .inr (.inr d))))  => .drain x d

private def hardVert4Equiv (φ : Formula) : HardVert4 φ ≃ HardVert4Repr φ where
  toFun := toRepr4
  invFun := fromRepr4
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with (c | ⟨i, t⟩) | (⟨j | b, u | l⟩ | (⟨i, b, u | l⟩ | ⟨x, t | (l | d)⟩))
    · rfl
    · fin_cases t <;> rfl
    · cases u; rfl
    · rfl
    · cases u; rfl
    · rfl
    · cases u; rfl
    · rfl
    · rfl
    · rfl
    · rfl

instance instFintypeHardVert4 (φ : Formula) : Fintype (HardVert4 φ) :=
  Fintype.ofEquiv (HardVert4Repr φ) (hardVert4Equiv φ).symm

/-- Exact vertex count of `hardGraph4 φ hvars`. -/
theorem card_hardVert4_eq (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (HardVert4 φ) = 13 * φ.numVars + 25 * φ.clauses.length + 3 := by
  rw [Fintype.card_congr (hardVert4Equiv φ)]
  simp only [HardVert4Repr, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, card_occIdx]
  omega

/-- Linear vertex-count upper bound `≤ 25 * (φ.numVars + φ.clauses.length)`. -/
theorem card_hardGraph4_le (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (HardVert4 φ) ≤ 25 * (φ.numVars + φ.clauses.length) := by
  rw [card_hardVert4_eq φ hvars]
  omega

/-! ## Section 2: Graph Definition, Navigation Helpers, Explicit Neighborhoods, and Degrees -/

/-- Oriented adjacency relation of `hardGraph4 φ hvars`; the simple graph is its symmetric closure. -/
def hard4AdjDir (φ : Formula) (_hvars : 0 < φ.numVars) : HardVert4 φ → HardVert4 φ → Prop
  | .inV i, .inLeaf i'          => i = i'
  | .inV i, .brS0 i' _          => i = i'
  | .outV i, .outLeaf i'        => i = i'
  | .outV i, .linkV j           => i.val = j.val
  | .outV i, .backV b           => i.val + 1 = φ.numVars ∧ b = false
  | .linkV j, .linkLeaf j' _    => j = j'
  | .linkV j, .inV i            => j.val + 1 = i.val
  | .backV b, .backLeaf b' _    => b = b'
  | .backV b, .backV b'         => b = false ∧ b' = true
  | .backV b, .inV i            => b = true ∧ i.val = 0
  | .brS0 i b, .brS0Leaf i' b' _ => i = i' ∧ b = b'
  | .brS0 i b, .outV i'         => i = i' ∧ occCount φ i b = 0
  | .brS0 i b, .occV x t        => x.1 = i ∧ x.2.1 = b ∧ x.2.2.val = 0 ∧ t.val = 0
  | .occV x t, .occV y s        =>
      (x = y ∧ t.val + 1 = s.val) ∨
      (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.val + 1 = y.2.2.val ∧ t.val = 3 ∧ s.val = 0)
  | .occV x t, .outV i          =>
      x.1 = i ∧ x.2.2.val + 1 = occCount φ x.1 x.2.1 ∧ t.val = 3
  | .occV x t, .padLeaf y _     => x = y ∧ t.val = 3
  | .occV x t, .clauseV c       => (occPair φ x).1 = c ∧ t.val = 0
  | .occV x t, .drain y d       =>
      x = y ∧ ((d = false ∧ t.val ≤ 2) ∨ (d = true ∧ (t.val = 1 ∨ t.val = 2)))
  | _, _                        => False

instance instDecidableRelHard4AdjDir (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (hard4AdjDir φ hvars) := by
  intro u v
  cases u <;> cases v <;> dsimp only [hard4AdjDir] <;> infer_instance

theorem hard4AdjDir_irrefl (φ : Formula) (hvars : 0 < φ.numVars) (u : HardVert4 φ) :
    ¬ hard4AdjDir φ hvars u u := by
  cases u with
  | occV x t => simp [hard4AdjDir]
  | _ => simp [hard4AdjDir]

/-- The degree-`≤ 4` 3-SAT reduction graph `G₄(φ)` for `k = 2`. -/
def hardGraph4 (φ : Formula) (hvars : 0 < φ.numVars) : SimpleGraph (HardVert4 φ) where
  Adj u v := hard4AdjDir φ hvars u v ∨ hard4AdjDir φ hvars v u
  symm _ _ h := h.symm
  loopless u h := h.elim (hard4AdjDir_irrefl φ hvars u) (hard4AdjDir_irrefl φ hvars u)

instance instDecidableRelHardGraph4 (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (hardGraph4 φ hvars).Adj := by
  intro u v
  dsimp only [hardGraph4]
  infer_instance

/-- Unique skeleton predecessor of `inV i` on the diamond ring. -/
def inPred4 (φ : Formula) (i : Fin φ.numVars) : HardVert4 φ :=
  if h : i.val = 0 then .backV true else .linkV ⟨i.val - 1, by omega⟩

/-- Unique skeleton successor of `outV i` on the diamond ring. -/
def outSucc4 (φ : Formula) (i : Fin φ.numVars) : HardVert4 φ :=
  if h : i.val + 1 < φ.numVars then .linkV ⟨i.val, by omega⟩ else .backV false

/-- Last branch vertex before `outV i` along branch `(i, b)`. -/
def branchEnd4 (φ : Formula) (i : Fin φ.numVars) (b : Bool) : HardVert4 φ :=
  if h : 0 < occCount φ i b then
    .occV ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩ ⟨3, by omega⟩
  else
    .brS0 i b

/-- First skeleton vertex after `brS0 i b` along branch `(i, b)`. -/
def branchAfterS04 (φ : Formula) (i : Fin φ.numVars) (b : Bool) : HardVert4 φ :=
  if h : 0 < occCount φ i b then
    .occV ⟨i, b, ⟨0, h⟩⟩ ⟨0, by omega⟩
  else
    .outV i

/-- Unique branch predecessor of `occV x t`. -/
def occPrev4 (φ : Formula) (x : OccIdx φ) (t : Fin 4) : HardVert4 φ :=
  if h : 0 < t.val then
    .occV x ⟨t.val - 1, by omega⟩
  else if hq : 0 < x.2.2.val then
    .occV ⟨x.1, x.2.1, ⟨x.2.2.val - 1, by omega⟩⟩ ⟨3, by omega⟩
  else
    .brS0 x.1 x.2.1

/-- Unique branch successor of `occV x t`. -/
def occNext4 (φ : Formula) (x : OccIdx φ) (t : Fin 4) : HardVert4 φ :=
  if h : t.val < 3 then
    .occV x ⟨t.val + 1, by omega⟩
  else if hq : x.2.2.val + 1 < occCount φ x.1 x.2.1 then
    .occV ⟨x.1, x.2.1, ⟨x.2.2.val + 1, hq⟩⟩ ⟨0, by omega⟩
  else
    .outV x.1

/-- Explicit neighbor finset of every vertex in `hardGraph4 φ hvars`. -/
noncomputable def hard4Nbrs (φ : Formula) (hvars : 0 < φ.numVars) :
    HardVert4 φ → Finset (HardVert4 φ)
  | .clauseV c => Finset.univ.image (fun j : Fin 3 => HardVert4.occV (occIdxOf φ c j) 0)
  | .inV i => {inPred4 φ i, .brS0 i false, .brS0 i true, .inLeaf i}
  | .inLeaf i => {.inV i}
  | .outV i => {outSucc4 φ i, branchEnd4 φ i false, branchEnd4 φ i true, .outLeaf i}
  | .outLeaf i => {.outV i}
  | .linkV j => {.outV ⟨j.val, by omega⟩, .inV ⟨j.val + 1, by omega⟩,
      .linkLeaf j false, .linkLeaf j true}
  | .linkLeaf j _ => {.linkV j}
  | .backV false => {.outV ⟨φ.numVars - 1, by omega⟩, .backV true,
      .backLeaf false false, .backLeaf false true}
  | .backV true => {.backV false, .inV ⟨0, hvars⟩, .backLeaf true false, .backLeaf true true}
  | .backLeaf b _ => {.backV b}
  | .brS0 i b => {.inV i, branchAfterS04 φ i b, .brS0Leaf i b false, .brS0Leaf i b true}
  | .brS0Leaf i b _ => {.brS0 i b}
  | .occV x ⟨0, _⟩ => {occPrev4 φ x 0, .occV x 1, .clauseV (occPair φ x).1, .drain x false}
  | .occV x ⟨1, _⟩ => {.occV x 0, .occV x 2, .drain x false, .drain x true}
  | .occV x ⟨2, _⟩ => {.occV x 1, .occV x 3, .drain x false, .drain x true}
  | .occV x ⟨3, _⟩ => {.occV x 2, occNext4 φ x 3, .padLeaf x false, .padLeaf x true}
  | .padLeaf x _ => {.occV x 3}
  | .drain x false => {.occV x 0, .occV x 1, .occV x 2}
  | .drain x true => {.occV x 1, .occV x 2}

private lemma occPrev4_zero_ne_occV_one (φ : Formula) (x : OccIdx φ) :
    occPrev4 φ x 0 ≠ .occV x 1 := by
  unfold occPrev4
  split_ifs with h1 h2
  · omega
  · intro heq
    injection heq with _ ht
    have hval := congrArg Fin.val ht
    dsimp at hval; omega
  · intro heq; cases heq

private lemma occPrev4_zero_ne_clause (φ : Formula) (x : OccIdx φ) (c : Fin φ.clauses.length) :
    occPrev4 φ x 0 ≠ .clauseV c := by
  unfold occPrev4
  split_ifs <;> intro h <;> cases h

private lemma occPrev4_zero_ne_drain (φ : Formula) (x : OccIdx φ) (d : Bool) :
    occPrev4 φ x 0 ≠ .drain x d := by
  unfold occPrev4
  split_ifs <;> intro h <;> cases h

private lemma occNext4_three_ne_occV_two (φ : Formula) (x : OccIdx φ) :
    occNext4 φ x 3 ≠ .occV x 2 := by
  unfold occNext4
  split_ifs with h1 h2
  · omega
  · intro heq
    injection heq with _ ht
    have hval := congrArg Fin.val ht
    dsimp at hval; omega
  · intro heq; cases heq

private lemma occNext4_three_ne_padLeaf (φ : Formula) (x : OccIdx φ) (l : Bool) :
    occNext4 φ x 3 ≠ .padLeaf x l := by
  unfold occNext4
  split_ifs <;> intro h <;> cases h

private lemma branchEnd4_false_ne_true (φ : Formula) (i : Fin φ.numVars) :
    branchEnd4 φ i false ≠ branchEnd4 φ i true := by
  unfold branchEnd4
  split_ifs <;> intro h
  · injection h with hx
    have : (false : Bool) = true := congrArg (fun z : OccIdx φ => z.2.1) hx
    cases this
  · cases h
  · cases h
  · cases h

private lemma branchEnd4_ne_outSucc4 (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    branchEnd4 φ i b ≠ outSucc4 φ i := by
  unfold branchEnd4 outSucc4
  split_ifs <;> intro h <;> cases h

private lemma branchEnd4_ne_outLeaf (φ : Formula) (i i' : Fin φ.numVars) (b : Bool) :
    branchEnd4 φ i b ≠ .outLeaf i' := by
  unfold branchEnd4
  split_ifs <;> intro h <;> cases h

private lemma outSucc4_ne_outLeaf (φ : Formula) (i i' : Fin φ.numVars) :
    outSucc4 φ i ≠ .outLeaf i' := by
  unfold outSucc4
  split_ifs <;> intro h <;> cases h

private lemma outSucc4_ne_brS0 (φ : Formula) (i i' : Fin φ.numVars) (b' : Bool) :
    outSucc4 φ i ≠ .brS0 i' b' := by
  unfold outSucc4
  split_ifs <;> intro h <;> cases h

private lemma outSucc4_ne_occV (φ : Formula) (i : Fin φ.numVars) (x : OccIdx φ) (t : Fin 4) :
    outSucc4 φ i ≠ .occV x t := by
  unfold outSucc4
  split_ifs <;> intro h <;> cases h

private lemma inPred4_ne_brS0 (φ : Formula) (i i' : Fin φ.numVars) (b : Bool) :
    inPred4 φ i ≠ .brS0 i' b := by
  unfold inPred4
  split_ifs <;> intro h <;> cases h

private lemma inPred4_ne_inLeaf (φ : Formula) (i i' : Fin φ.numVars) :
    inPred4 φ i ≠ .inLeaf i' := by
  unfold inPred4
  split_ifs <;> intro h <;> cases h

private lemma branchAfterS04_ne_inV (φ : Formula) (i i' : Fin φ.numVars) (b : Bool) :
    branchAfterS04 φ i b ≠ .inV i' := by
  unfold branchAfterS04
  split_ifs <;> intro h <;> cases h

private lemma branchAfterS04_ne_brS0Leaf (φ : Formula) (i i' : Fin φ.numVars) (b b' l : Bool) :
    branchAfterS04 φ i b ≠ .brS0Leaf i' b' l := by
  unfold branchAfterS04
  split_ifs <;> intro h <;> cases h

private lemma eq_branchEnd4_iff (φ : Formula) (i : Fin φ.numVars) (b : Bool) (w : HardVert4 φ) :
    w = branchEnd4 φ i b ↔
      (match w with
      | .brS0 i' b' => i' = i ∧ b' = b ∧ occCount φ i b = 0
      | .occV x t => x.1 = i ∧ x.2.1 = b ∧ x.2.2.val + 1 = occCount φ i b ∧ t.val = 3
      | _ => False) := by
  unfold branchEnd4
  split_ifs with hpos
  · cases w with
    | occV x t =>
      simp only [HardVert4.occV.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, by dsimp; omega, rfl⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨?_, Fin.ext h4⟩
        cases x with | mk xi xb => cases xb with | mk xbl xq =>
        dsimp at h1 h2 h3
        subst h1; subst h2
        congr 1; congr 1
        exact Fin.ext (by dsimp; omega)
    | brS0 i' b' =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, _, h0⟩; omega
    | _ => simp
  · cases w with
    | brS0 i' b' =>
      simp only [HardVert4.brS0.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    | occV x t =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h1, h2, h3, _⟩; omega
    | _ => simp

/-- Helper: `occPrev4 φ x 0 = w` matches the incoming branch adjacency to `occV x 0`. -/
private lemma eq_occPrev4_zero_iff (φ : Formula) (x : OccIdx φ) (w : HardVert4 φ) :
    w = occPrev4 φ x 0 ↔
      (match w with
      | .brS0 i b => x.1 = i ∧ x.2.1 = b ∧ x.2.2.val = 0
      | .occV y s => y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ y.2.2.val + 1 = x.2.2.val ∧ s.val = 3
      | _ => False) := by
  unfold occPrev4
  have h0 : ¬ (0 < (0 : Fin 4).val) := by decide
  rw [dif_neg h0]
  split_ifs with hq
  · cases w with
    | occV y s =>
      simp only [HardVert4.occV.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, by dsimp; omega, rfl⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨?_, Fin.ext h4⟩
        cases x with
        | mk xi xb =>
          cases xb with
          | mk xbl xq =>
            cases y with
            | mk yi yb =>
              cases yb with
              | mk ybl yq =>
                dsimp at h1 h2 h3
                subst h1; subst h2
                congr 1; congr 1
                exact Fin.ext (by dsimp; omega)
    | brS0 i b =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, _, h⟩; omega
    | _ => simp
  · cases w with
    | brS0 i b =>
      simp only [HardVert4.brS0.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, by omega⟩
      · rintro ⟨h1, h2, _⟩
        exact ⟨h1.symm, h2.symm⟩
    | occV y s =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, _, h, _⟩; omega
    | _ => simp

/-- Helper: `occNext4 φ x 3 = w` matches the outgoing branch adjacency from `occV x 3`. -/
private lemma eq_occNext4_three_iff (φ : Formula) (x : OccIdx φ) (w : HardVert4 φ) :
    w = occNext4 φ x 3 ↔
      (match w with
      | .occV y s => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.val + 1 = y.2.2.val ∧ s.val = 0
      | .outV i => x.1 = i ∧ x.2.2.val + 1 = occCount φ x.1 x.2.1
      | _ => False) := by
  unfold occNext4
  have h3 : ¬ ((3 : Fin 4).val < 3) := by decide
  rw [dif_neg h3]
  split_ifs with hq
  · cases w with
    | occV y s =>
      simp only [HardVert4.occV.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨?_, Fin.ext h4⟩
        cases x with
        | mk xi xb =>
          cases xb with
          | mk xbl xq =>
            cases y with
            | mk yi yb =>
              cases yb with
              | mk ybl yq =>
                dsimp at h1 h2 h3
                subst h1; subst h2
                congr 1; congr 1
                exact Fin.ext (by dsimp; omega)
    | outV i =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, h⟩; omega
    | _ => simp
  · cases w with
    | outV i =>
      simp only [HardVert4.outV.injEq]
      have hxlt := x.2.2.isLt
      constructor
      · rintro rfl; exact ⟨rfl, by omega⟩
      · rintro ⟨h1, _⟩; exact h1.symm
    | occV y s =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h1, h2, h3, _⟩
      cases x with | mk xi xb => cases xb with | mk xbl xq =>
      cases y with | mk yi yb => cases yb with | mk ybl yq =>
      dsimp at h1 h2 h3 hq
      subst h1; subst h2
      omega
    | _ => simp

/-- Exact membership characterization of `hard4Nbrs φ hvars u`. -/
theorem mem_hard4Nbrs_iff (φ : Formula) (hvars : 0 < φ.numVars) (u w : HardVert4 φ) :
    w ∈ hard4Nbrs φ hvars u ↔ (hardGraph4 φ hvars).Adj u w := by
  cases u with
  | clauseV c =>
    simp only [hard4Nbrs, Finset.mem_image, Finset.mem_univ, true_and, hardGraph4]
    cases w with
    | occV x t =>
      simp only [HardVert4.occV.injEq, hard4AdjDir, false_or]
      constructor
      · rintro ⟨j, hxj, ht⟩
        rw [← hxj, occPair_occIdxOf]
        exact ⟨rfl, congrArg Fin.val ht.symm⟩
      · rintro ⟨hc, ht⟩
        refine ⟨(occPair φ x).2, ?_, Fin.ext ht.symm⟩
        rw [← hc]
        exact occIdxOf_occPair φ x
    | _ => simp [hard4AdjDir]
  | inV i =>
    simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
    cases w with
    | inLeaf i' =>
      have hne := (inPred4_ne_inLeaf φ i i').symm
      simp [hard4AdjDir, hne, eq_comm]
    | brS0 i' b' =>
      have hne := (inPred4_ne_brS0 φ i i' b').symm
      cases b' <;> simp [hard4AdjDir, hne, eq_comm]
    | linkV j =>
      unfold inPred4
      split_ifs with h0
      · simp [hard4AdjDir]; omega
      · simp only [HardVert4.linkV.injEq, or_false, hard4AdjDir, false_or]
        constructor
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; exact Fin.ext (by dsimp; omega)
    | backV b =>
      unfold inPred4
      split_ifs with h0
      · simp [hard4AdjDir, h0]
      · simp [hard4AdjDir, h0]
    | _ =>
      unfold inPred4
      split_ifs <;> simp [hard4AdjDir]
  | inLeaf i =>
    simp only [hard4Nbrs, Finset.mem_singleton, hardGraph4]
    cases w <;> simp [hard4AdjDir, eq_comm]
  | outV i =>
    simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
    cases w with
    | outLeaf i' =>
      have h1 := (outSucc4_ne_outLeaf φ i i').symm
      have h2 := (branchEnd4_ne_outLeaf φ i i' false).symm
      have h3 := (branchEnd4_ne_outLeaf φ i i' true).symm
      simp [hard4AdjDir, h1, h2, h3, eq_comm]
    | linkV j =>
      unfold outSucc4 branchEnd4
      split_ifs <;> simp [hard4AdjDir, Fin.ext_iff, eq_comm] <;> omega
    | backV b =>
      unfold outSucc4 branchEnd4
      split_ifs <;> simp [hard4AdjDir] <;> omega
    | brS0 i' b' =>
      have h1 := (outSucc4_ne_brS0 φ i i' b').symm
      rw [eq_branchEnd4_iff, eq_branchEnd4_iff]
      cases b' <;> (simp [hard4AdjDir, h1, eq_comm]; rintro rfl; rfl)
    | occV x t =>
      cases x with | mk xi xb => cases xb with | mk xbl xq =>
      have h1 := (outSucc4_ne_occV φ i ⟨xi, xbl, xq⟩ t).symm
      rw [eq_branchEnd4_iff, eq_branchEnd4_iff]
      simp only [h1, false_or, reduceCtorEq, or_false, hard4AdjDir]
      constructor
      · rintro (⟨rfl, rfl, h3', h4'⟩ | ⟨rfl, rfl, h3', h4'⟩)
        · exact ⟨rfl, h3', h4'⟩
        · exact ⟨rfl, h3', h4'⟩
      · rintro ⟨rfl, h2', h3'⟩
        cases xbl
        · exact Or.inl ⟨rfl, rfl, h2', h3'⟩
        · exact Or.inr ⟨rfl, rfl, h2', h3'⟩
    | _ =>
      unfold outSucc4 branchEnd4
      split_ifs <;> simp [hard4AdjDir]
  | outLeaf i =>
    simp only [hard4Nbrs, Finset.mem_singleton, hardGraph4]
    cases w <;> simp [hard4AdjDir, eq_comm]
  | linkV j =>
    simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
    cases w with
    | outV i => simp [hard4AdjDir, Fin.ext_iff, eq_comm]
    | inV i => simp [hard4AdjDir, Fin.ext_iff, eq_comm]
    | linkLeaf j' l' => cases l' <;> simp [hard4AdjDir, eq_comm]
    | _ => simp [hard4AdjDir]
  | linkLeaf j l =>
    simp only [hard4Nbrs, Finset.mem_singleton, hardGraph4]
    cases w <;> simp [hard4AdjDir, eq_comm]
  | backV b =>
    cases b
    · simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
      cases w with
      | outV i =>
        simp only [HardVert4.outV.injEq, reduceCtorEq, or_false, hard4AdjDir, false_or, and_true]
        constructor
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; exact Fin.ext (by dsimp; omega)
      | backV b' => cases b' <;> simp [hard4AdjDir]
      | backLeaf b' l' => cases b' <;> cases l' <;> simp [hard4AdjDir]
      | _ => simp [hard4AdjDir]
    · simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
      cases w with
      | inV i => simp [hard4AdjDir, Fin.ext_iff]
      | backV b' => cases b' <;> simp [hard4AdjDir]
      | backLeaf b' l' => cases b' <;> cases l' <;> simp [hard4AdjDir]
      | _ => simp [hard4AdjDir]
  | backLeaf b l =>
    simp only [hard4Nbrs, Finset.mem_singleton, hardGraph4]
    cases w <;> simp [hard4AdjDir, eq_comm]
  | brS0 i b =>
    simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
    cases w with
    | inV i' =>
      have hne := (branchAfterS04_ne_inV φ i i' b).symm
      simp [hard4AdjDir, hne, eq_comm]
    | brS0Leaf i' b' l' =>
      have hne := (branchAfterS04_ne_brS0Leaf φ i i' b b' l').symm
      cases l' <;> simp [hard4AdjDir, hne, eq_comm]
    | outV i' =>
      unfold branchAfterS04
      split_ifs with hpos
      · simp [hard4AdjDir]; omega
      · simp [hard4AdjDir, eq_comm]; omega
    | occV x t =>
      unfold branchAfterS04
      split_ifs with hpos
      · simp only [HardVert4.occV.injEq, false_or, or_false, hard4AdjDir]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨?_, Fin.ext h4⟩
          cases x with | mk xi xb => cases xb with | mk xbl xq =>
            dsimp at h1 h2 h3; subst h1; subst h2
            congr 1; congr 1; exact Fin.ext h3
      · simp only [false_iff, hard4AdjDir, or_false]
        rintro ⟨h1, h2, _, _⟩
        cases x with | mk xi xb => cases xb with | mk xbl xq =>
        dsimp at h1 h2
        subst h1; subst h2
        have := xq.isLt
        omega
    | _ =>
      unfold branchAfterS04
      split_ifs <;> simp [hard4AdjDir]
  | brS0Leaf i b l =>
    simp only [hard4Nbrs, Finset.mem_singleton, hardGraph4]
    cases w <;> simp [hard4AdjDir, eq_comm]
  | occV x t =>
    fin_cases t
    · -- t = 0
      simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
      rw [eq_occPrev4_zero_iff]
      cases w with
      | brS0 i b => simp [hard4AdjDir]
      | occV y s =>
        simp only [HardVert4.occV.injEq, reduceCtorEq, or_false, hard4AdjDir]
        constructor
        · rintro (⟨h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, trivial⟩)
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · rintro ((⟨rfl, hs⟩ | ⟨_, _, _, h3, _⟩) | (⟨rfl, hs⟩ | ⟨h1, h2, h3, h4, _⟩))
          · exact Or.inr ⟨rfl, Fin.ext (by dsimp at hs; omega)⟩
          · exact absurd h3 (by decide)
          · exact hs.elim
          · exact Or.inl ⟨h1, h2, h3, h4⟩
      | clauseV c => simp [hard4AdjDir, eq_comm]
      | drain y d =>
        cases d <;> simp [hard4AdjDir, eq_comm]
      | _ => simp [hard4AdjDir]
    · -- t = 1
      simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
      cases w with
      | occV y s =>
        simp only [HardVert4.occV.injEq, reduceCtorEq, or_false, hard4AdjDir]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · rintro ((⟨rfl, hs⟩ | ⟨_, _, _, h3, _⟩) | (⟨rfl, hs⟩ | ⟨_, _, _, _, h0⟩))
          · exact Or.inr ⟨rfl, Fin.ext (by dsimp at hs; omega)⟩
          · exact absurd h3 (by decide)
          · exact Or.inl ⟨rfl, Fin.ext (by omega)⟩
          · exact absurd h0 (by decide)
      | drain y d =>
        cases d <;> simp [hard4AdjDir, eq_comm]
      | _ => simp [hard4AdjDir]
    · -- t = 2
      simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
      cases w with
      | occV y s =>
        simp only [HardVert4.occV.injEq, reduceCtorEq, or_false, hard4AdjDir]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · rintro ((⟨rfl, hs⟩ | ⟨_, _, _, h3, _⟩) | (⟨rfl, hs⟩ | ⟨_, _, _, _, h0⟩))
          · exact Or.inr ⟨rfl, Fin.ext (by dsimp at hs; omega)⟩
          · exact absurd h3 (by decide)
          · exact Or.inl ⟨rfl, Fin.ext (by omega)⟩
          · exact absurd h0 (by decide)
      | drain y d =>
        cases d <;> simp [hard4AdjDir, eq_comm]
      | _ => simp [hard4AdjDir]
    · -- t = 3
      simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
      rw [eq_occNext4_three_iff]
      cases w with
      | occV y s =>
        simp only [HardVert4.occV.injEq, reduceCtorEq, or_false, hard4AdjDir]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨h1, h2, h3, trivial, h4⟩)
        · rintro ((⟨rfl, hs⟩ | ⟨h1, h2, h3, _, h4⟩) | (⟨rfl, hs⟩ | ⟨_, _, _, _, h0⟩))
          · have : s.val < 4 := s.isLt; dsimp at hs; omega
          · exact Or.inr ⟨h1, h2, h3, h4⟩
          · exact Or.inl ⟨rfl, Fin.ext (by omega)⟩
          · exact absurd h0 (by decide)
      | outV i => simp [hard4AdjDir]
      | padLeaf y l => cases l <;> simp [hard4AdjDir, eq_comm]
      | _ => simp [hard4AdjDir]
  | padLeaf x l =>
    simp only [hard4Nbrs, Finset.mem_singleton, hardGraph4]
    cases w with
    | occV y s =>
      simp only [HardVert4.occV.injEq, hard4AdjDir, false_or]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, hs⟩; exact ⟨rfl, Fin.ext hs⟩
    | _ => simp [hard4AdjDir]
  | drain x d =>
    cases d
    · simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
      cases w with
      | occV y s =>
        simp only [HardVert4.occV.injEq, hard4AdjDir, false_or]
        fin_cases s <;> simp [eq_comm]
      | _ => simp [hard4AdjDir]
    · simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton, hardGraph4]
      cases w with
      | occV y s =>
        simp only [HardVert4.occV.injEq, hard4AdjDir, false_or]
        fin_cases s <;> simp [eq_comm]
      | _ => simp [hard4AdjDir]

theorem neighborFinset_hardGraph4 (φ : Formula) (hvars : 0 < φ.numVars) (u : HardVert4 φ) :
    (hardGraph4 φ hvars).neighborFinset u = hard4Nbrs φ hvars u := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, mem_hard4Nbrs_iff]

theorem hard4Degree_eq (φ : Formula) (hvars : 0 < φ.numVars) (u : HardVert4 φ) :
    (hardGraph4 φ hvars).degree u = (hard4Nbrs φ hvars u).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_hardGraph4]

theorem hard4Degree_clauseV (φ : Formula) (hvars : 0 < φ.numVars) (c : Fin φ.clauses.length) :
    (hardGraph4 φ hvars).degree (.clauseV c) = 3 := by
  rw [hard4Degree_eq, hard4Nbrs]
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    injection h with hx
    have hp := congrArg (occPair φ) hx
    simp only [occPair_occIdxOf, Prod.mk.injEq] at hp
    exact hp.2

theorem hard4Degree_inV (φ : Formula) (hvars : 0 < φ.numVars) (i : Fin φ.numVars) :
    (hardGraph4 φ hvars).degree (.inV i) = 4 := by
  rw [hard4Degree_eq, hard4Nbrs]
  simp [inPred4_ne_brS0, inPred4_ne_inLeaf]

theorem hard4Degree_outV (φ : Formula) (hvars : 0 < φ.numVars) (i : Fin φ.numVars) :
    (hardGraph4 φ hvars).degree (.outV i) = 4 := by
  rw [hard4Degree_eq, hard4Nbrs]
  simp [branchEnd4_ne_outSucc4, branchEnd4_ne_outLeaf, outSucc4_ne_outLeaf,
    branchEnd4_false_ne_true, eq_comm]

theorem hard4Degree_linkV (φ : Formula) (hvars : 0 < φ.numVars) (j : Fin (φ.numVars - 1)) :
    (hardGraph4 φ hvars).degree (.linkV j) = 4 := by
  rw [hard4Degree_eq, hard4Nbrs]
  simp

theorem hard4Degree_backV (φ : Formula) (hvars : 0 < φ.numVars) (b : Bool) :
    (hardGraph4 φ hvars).degree (.backV b) = 4 := by
  cases b <;> rw [hard4Degree_eq, hard4Nbrs] <;> simp

theorem hard4Degree_brS0 (φ : Formula) (hvars : 0 < φ.numVars) (i : Fin φ.numVars) (b : Bool) :
    (hardGraph4 φ hvars).degree (.brS0 i b) = 4 := by
  rw [hard4Degree_eq, hard4Nbrs]
  simp [branchAfterS04_ne_inV, branchAfterS04_ne_brS0Leaf, eq_comm]

theorem hard4Degree_occV (φ : Formula) (hvars : 0 < φ.numVars) (x : OccIdx φ) (t : Fin 4) :
    (hardGraph4 φ hvars).degree (.occV x t) = 4 := by
  fin_cases t
  · rw [hard4Degree_eq, hard4Nbrs]
    simp [occPrev4_zero_ne_occV_one, occPrev4_zero_ne_clause, occPrev4_zero_ne_drain]
  · rw [hard4Degree_eq, hard4Nbrs]
    simp
  · rw [hard4Degree_eq, hard4Nbrs]
    simp
  · rw [hard4Degree_eq, hard4Nbrs]
    simp [occNext4_three_ne_occV_two, occNext4_three_ne_padLeaf, eq_comm]

theorem hard4Degree_drain (φ : Formula) (hvars : 0 < φ.numVars) (x : OccIdx φ) (d : Bool) :
    (hardGraph4 φ hvars).degree (.drain x d) = if d then 2 else 3 := by
  cases d <;> rw [hard4Degree_eq, hard4Nbrs] <;> simp

theorem hard4Degree_leaf (φ : Formula) (hvars : 0 < φ.numVars) :
    (∀ i, (hardGraph4 φ hvars).degree (.inLeaf i) = 1) ∧
    (∀ i, (hardGraph4 φ hvars).degree (.outLeaf i) = 1) ∧
    (∀ j l, (hardGraph4 φ hvars).degree (.linkLeaf j l) = 1) ∧
    (∀ b l, (hardGraph4 φ hvars).degree (.backLeaf b l) = 1) ∧
    (∀ i b l, (hardGraph4 φ hvars).degree (.brS0Leaf i b l) = 1) ∧
    (∀ x l, (hardGraph4 φ hvars).degree (.padLeaf x l) = 1) := by
  refine ⟨fun i => ?_, fun i => ?_, fun j l => ?_, fun b l => ?_, fun i b l => ?_, fun x l => ?_⟩
  all_goals rw [hard4Degree_eq, hard4Nbrs]; simp

/-- Each degree of `hardGraph4 φ hvars` is at most `4` (a vertex of degree `4` exists:
`hard4Degree_backV`). -/
theorem hardGraph4_degree_le_four (φ : Formula) (hvars : 0 < φ.numVars) (v : HardVert4 φ) :
    (hardGraph4 φ hvars).degree v ≤ 4 := by
  cases v with
  | clauseV c => rw [hard4Degree_clauseV]; omega
  | inV i => rw [hard4Degree_inV]
  | inLeaf i => rw [(hard4Degree_leaf φ hvars).1]; omega
  | outV i => rw [hard4Degree_outV]
  | outLeaf i => rw [(hard4Degree_leaf φ hvars).2.1]; omega
  | linkV j => rw [hard4Degree_linkV]
  | linkLeaf j l => rw [(hard4Degree_leaf φ hvars).2.2.1]; omega
  | backV b => rw [hard4Degree_backV]
  | backLeaf b l => rw [(hard4Degree_leaf φ hvars).2.2.2.1]; omega
  | brS0 i b => rw [hard4Degree_brS0]
  | brS0Leaf i b l => rw [(hard4Degree_leaf φ hvars).2.2.2.2.1]; omega
  | occV x t => rw [hard4Degree_occV]
  | padLeaf x l => rw [(hard4Degree_leaf φ hvars).2.2.2.2.2]; omega
  | drain x d => rw [hard4Degree_drain]; split_ifs <;> omega

theorem hardGraph4_degree_lt_six (φ : Formula) (hvars : 0 < φ.numVars) (v : HardVert4 φ) :
    (hardGraph4 φ hvars).degree v < 3 * 2 := by
  have := hardGraph4_degree_le_four φ hvars v
  omega

/-- Skeleton (heavy, `deg = 4`) vertex predicate for `hardGraph4`. -/
def isHeavy4 {φ : Formula} : HardVert4 φ → Prop
  | .inV _ | .outV _ | .linkV _ | .backV _ | .brS0 _ _ | .occV _ _ => True
  | _ => False

theorem four_le_degree4_iff (φ : Formula) (hvars : 0 < φ.numVars) (v : HardVert4 φ) :
    4 ≤ (hardGraph4 φ hvars).degree v ↔ isHeavy4 v := by
  cases v with
  | clauseV c => rw [hard4Degree_clauseV]; simp [isHeavy4]
  | inV i => rw [hard4Degree_inV]; simp [isHeavy4]
  | inLeaf i => rw [(hard4Degree_leaf φ hvars).1]; simp [isHeavy4]
  | outV i => rw [hard4Degree_outV]; simp [isHeavy4]
  | outLeaf i => rw [(hard4Degree_leaf φ hvars).2.1]; simp [isHeavy4]
  | linkV j => rw [hard4Degree_linkV]; simp [isHeavy4]
  | linkLeaf j l => rw [(hard4Degree_leaf φ hvars).2.2.1]; simp [isHeavy4]
  | backV b => rw [hard4Degree_backV]; simp [isHeavy4]
  | backLeaf b l => rw [(hard4Degree_leaf φ hvars).2.2.2.1]; simp [isHeavy4]
  | brS0 i b => rw [hard4Degree_brS0]; simp [isHeavy4]
  | brS0Leaf i b l => rw [(hard4Degree_leaf φ hvars).2.2.2.2.1]; simp [isHeavy4]
  | occV x t => rw [hard4Degree_occV]; simp [isHeavy4]
  | padLeaf x l => rw [(hard4Degree_leaf φ hvars).2.2.2.2.2]; simp [isHeavy4]
  | drain x d => rw [hard4Degree_drain]; cases d <;> simp [isHeavy4]

/-- Alive (`deg ≥ 2`, non-leaf) vertex predicate for `hardGraph4`. -/
def isAlive4 {φ : Formula} : HardVert4 φ → Prop
  | .inLeaf _ | .outLeaf _ | .linkLeaf _ _ | .backLeaf _ _ | .brS0Leaf _ _ _ | .padLeaf _ _ => False
  | _ => True

theorem two_le_degree4_iff (φ : Formula) (hvars : 0 < φ.numVars) (v : HardVert4 φ) :
    2 ≤ (hardGraph4 φ hvars).degree v ↔ isAlive4 v := by
  cases v with
  | clauseV c => rw [hard4Degree_clauseV]; simp [isAlive4]
  | inV i => rw [hard4Degree_inV]; simp [isAlive4]
  | inLeaf i => rw [(hard4Degree_leaf φ hvars).1]; simp [isAlive4]
  | outV i => rw [hard4Degree_outV]; simp [isAlive4]
  | outLeaf i => rw [(hard4Degree_leaf φ hvars).2.1]; simp [isAlive4]
  | linkV j => rw [hard4Degree_linkV]; simp [isAlive4]
  | linkLeaf j l => rw [(hard4Degree_leaf φ hvars).2.2.1]; simp [isAlive4]
  | backV b => rw [hard4Degree_backV]; simp [isAlive4]
  | backLeaf b l => rw [(hard4Degree_leaf φ hvars).2.2.2.1]; simp [isAlive4]
  | brS0 i b => rw [hard4Degree_brS0]; simp [isAlive4]
  | brS0Leaf i b l => rw [(hard4Degree_leaf φ hvars).2.2.2.2.1]; simp [isAlive4]
  | occV x t => rw [hard4Degree_occV]; simp [isAlive4]
  | padLeaf x l => rw [(hard4Degree_leaf φ hvars).2.2.2.2.2]; simp [isAlive4]
  | drain x d => rw [hard4Degree_drain]; cases d <;> simp [isAlive4]

/-! ## Section 3: Forward Direction (`φ.Satisfiable → CutCoverOddCycle (hardGraph4 φ hvars) 2`) -/

/-- Membership predicate for the odd cycle `C_α` selected by assignment `α`. -/
def onCycle4 {φ : Formula} (α : Fin φ.numVars → Bool) : HardVert4 φ → Prop
  | .inV _ | .outV _ | .linkV _ | .backV _ => True
  | .brS0 i b => b = α i
  | .occV x _ => x.2.1 = α x.1
  | _ => False

/-- Directed successor along the cycle `C_α`. -/
def cycNext4 (φ : Formula) (hvars : 0 < φ.numVars) (α : Fin φ.numVars → Bool) :
    HardVert4 φ → HardVert4 φ
  | .inV i => .brS0 i (α i)
  | .brS0 i b => branchAfterS04 φ i b
  | .occV x t => occNext4 φ x t
  | .outV i => outSucc4 φ i
  | .linkV j => .inV ⟨j.val + 1, by omega⟩
  | .backV false => .backV true
  | .backV true => .inV ⟨0, hvars⟩
  | u => u

theorem onCycle4_isHeavy4 {φ : Formula} {α : Fin φ.numVars → Bool} {u : HardVert4 φ}
    (hu : onCycle4 α u) : isHeavy4 u := by
  cases u <;> simp_all [onCycle4, isHeavy4]

theorem adj_cycNext4 (φ : Formula) (hvars : 0 < φ.numVars) (α : Fin φ.numVars → Bool)
    {u : HardVert4 φ} (hu : onCycle4 α u) :
    (hardGraph4 φ hvars).Adj u (cycNext4 φ hvars α u) := by
  rw [← mem_hard4Nbrs_iff]
  cases u with
  | inV i => cases α i <;> simp [cycNext4, hard4Nbrs]
  | brS0 i b => simp [cycNext4, hard4Nbrs]
  | occV x t =>
    fin_cases t
    · simp [cycNext4, occNext4, hard4Nbrs]
    · simp [cycNext4, occNext4, hard4Nbrs]
    · simp [cycNext4, occNext4, hard4Nbrs]
    · simp [cycNext4, hard4Nbrs]
  | outV i => simp [cycNext4, hard4Nbrs]
  | linkV j => simp [cycNext4, hard4Nbrs]
  | backV b => cases b <;> simp [cycNext4, hard4Nbrs]
  | _ => simp [onCycle4] at hu

/-- On `C_α`, every graph edge is a directed `cycNext4` step in one direction or the other. -/
theorem onCycle4_adj_imp_cycNext4 (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) {u w : HardVert4 φ}
    (hu : onCycle4 α u) (hw : onCycle4 α w) (hadj : (hardGraph4 φ hvars).Adj u w) :
    w = cycNext4 φ hvars α u ∨ u = cycNext4 φ hvars α w := by
  suffices hdir : ∀ a b, onCycle4 α a → onCycle4 α b → hard4AdjDir φ hvars a b →
      b = cycNext4 φ hvars α a ∨ a = cycNext4 φ hvars α b by
    exact hadj.elim (hdir u w hu hw) (fun h => (hdir w u hw hu h).symm)
  intro a b ha hb h
  cases a with
  | inV i =>
    cases b with
    | brS0 i' b' =>
      simp only [hard4AdjDir] at h
      simp only [onCycle4] at hb
      subst h; subst hb
      exact Or.inl rfl
    | _ => simp [hard4AdjDir, onCycle4] at h hb
  | outV i =>
    cases b with
    | linkV j =>
      simp only [hard4AdjDir] at h
      left; simp only [cycNext4, outSucc4, dif_pos (show i.val + 1 < φ.numVars by omega)]
      congr 1; exact Fin.ext h.symm
    | backV bl =>
      simp only [hard4AdjDir] at h
      left; simp only [cycNext4, outSucc4, dif_neg (show ¬ (i.val + 1 < φ.numVars) by omega)]
      rw [h.2]
    | _ => simp [hard4AdjDir, onCycle4] at h hb
  | linkV j =>
    cases b with
    | inV i =>
      simp only [hard4AdjDir] at h
      left; simp only [cycNext4]; congr 1; exact Fin.ext h.symm
    | _ => simp [hard4AdjDir, onCycle4] at h hb
  | backV bl =>
    cases b with
    | backV bl' =>
      simp only [hard4AdjDir] at h
      rcases h with ⟨rfl, rfl⟩; exact Or.inl rfl
    | inV i =>
      simp only [hard4AdjDir] at h
      rcases h with ⟨rfl, hi⟩
      left; simp only [cycNext4]; congr 1; exact Fin.ext hi
    | _ => simp [hard4AdjDir, onCycle4] at h hb
  | brS0 i bl =>
    cases b with
    | outV i' =>
      simp only [hard4AdjDir] at h
      left; simp only [cycNext4, branchAfterS04, dif_neg (show ¬ (0 < occCount φ i bl) by omega)]
      rw [h.1]
    | occV x t =>
      simp only [hard4AdjDir] at h
      rcases h with ⟨h1, h2, h3, h4⟩
      have hpos : 0 < occCount φ i bl := by
        cases x with | mk xi xb => cases xb with | mk xbl xq =>
        dsimp at h1 h2; subst h1; subst h2; exact Nat.zero_lt_of_lt xq.isLt
      left; simp only [cycNext4, branchAfterS04, dif_pos hpos]
      cases x with | mk xi xb => cases xb with | mk xbl xq =>
      dsimp at h1 h2 h3; subst h1; subst h2
      congr 1
      · congr 1; congr 1; exact Fin.ext h3
      · exact Fin.ext h4
    | _ => simp [hard4AdjDir, onCycle4] at h hb
  | occV x t =>
    cases b with
    | occV y s =>
      simp only [hard4AdjDir] at h
      rcases h with ⟨rfl, ht⟩ | ⟨h1, h2, h3, h4, h5⟩
      · left; simp only [cycNext4, occNext4, dif_pos (show t.val < 3 by omega)]
        congr 1; exact Fin.ext ht.symm
      · left
        have hlt : x.2.2.val + 1 < occCount φ x.1 x.2.1 := by
          cases x with | mk xi xb => cases xb with | mk xbl xq =>
          cases y with | mk yi yb => cases yb with | mk ybl yq =>
          dsimp at h1 h2 h3; subst h1; subst h2; have := yq.isLt; dsimp; omega
        simp only [cycNext4, occNext4, dif_neg (show ¬ (t.val < 3) by omega), dif_pos hlt]
        cases x with | mk xi xb => cases xb with | mk xbl xq =>
        cases y with | mk yi yb => cases yb with | mk ybl yq =>
        dsimp at h1 h2 h3; subst h1; subst h2
        congr 1
        · congr 1; congr 1; exact Fin.ext h3.symm
        · exact Fin.ext h5
    | outV i =>
      simp only [hard4AdjDir] at h
      rcases h with ⟨rfl, h2, h3⟩
      left; simp only [cycNext4, occNext4, dif_neg (show ¬ (t.val < 3) by omega),
        dif_neg (show ¬ (x.2.2.val + 1 < occCount φ x.1 x.2.1) by omega)]
    | _ => simp [hard4AdjDir, onCycle4] at h hb
  | _ => simp [onCycle4] at ha

/-- The 4 skeleton vertices of a single occurrence block `x`. -/
def occVerts4 {φ : Formula} (x : OccIdx φ) : List (HardVert4 φ) :=
  [.occV x 0, .occV x 1, .occV x 2, .occV x 3]

/-- All occurrence skeleton vertices along branch `(i, b)` in order. -/
def branchVerts4 (φ : Formula) (i : Fin φ.numVars) (b : Bool) : List (HardVert4 φ) :=
  (List.finRange (occCount φ i b)).flatMap fun q => occVerts4 ⟨i, b, q⟩

/-- Variable segment for variable `i` under assignment `α`. -/
def varSeg4 (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) : List (HardVert4 φ) :=
  [.inV i, .brS0 i (α i)] ++ branchVerts4 φ i (α i) ++ [.outV i] ++
    if h : i.val + 1 < φ.numVars then [.linkV ⟨i.val, by omega⟩] else []

/-- Full cycle vertex list `C_α` for assignment `α`. -/
def assignCycleList4 (φ : Formula) (α : Fin φ.numVars → Bool) : List (HardVert4 φ) :=
  (List.finRange φ.numVars).flatMap (varSeg4 φ α) ++ [.backV false, .backV true]

private theorem branchVerts4_length (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    (branchVerts4 φ i b).length = 4 * occCount φ i b := by
  unfold branchVerts4
  rw [List.length_flatMap]
  have : ((List.finRange (occCount φ i b)).map fun q => (occVerts4 ⟨i, b, q⟩).length) =
      List.replicate (occCount φ i b) 4 := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp [occVerts4]
  rw [this, List.sum_replicate, smul_eq_mul]
  omega

private theorem varSeg4_length (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    (varSeg4 φ α i).length =
      3 + 4 * occCount φ i (α i) + if i.val + 1 < φ.numVars then 1 else 0 := by
  unfold varSeg4
  split_ifs <;> simp [branchVerts4_length] <;> omega

private theorem sum_varSeg4_length_mod_two (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    ((List.finRange φ.numVars).flatMap (varSeg4 φ α)).length % 2 = 1 ∧
    3 ≤ ((List.finRange φ.numVars).flatMap (varSeg4 φ α)).length := by
  rw [List.length_flatMap]
  have hsum : ∀ k (hk : k ≤ φ.numVars),
      (((List.finRange φ.numVars).take k).map fun i => (varSeg4 φ α i).length).sum % 2 =
        (if k = φ.numVars then 1 else 0) ∧
      3 * k ≤ (((List.finRange φ.numVars).take k).map fun i => (varSeg4 φ α i).length).sum := by
    intro k
    induction k with
    | zero =>
      intro _; simp; omega
    | succ k ih =>
      intro hk
      have htake : (List.finRange φ.numVars).take (k + 1) =
          (List.finRange φ.numVars).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have ⟨hmod, hge⟩ := ih (by omega)
      have hlen := varSeg4_length φ α ⟨k, by omega⟩
      dsimp at hlen
      by_cases hlast : k + 1 < φ.numVars
      · rw [if_pos hlast] at hlen
        rw [if_neg (by omega)] at hmod ⊢
        exact ⟨by omega, by omega⟩
      · rw [if_neg hlast] at hlen
        rw [if_neg (by omega)] at hmod
        rw [if_pos (by omega)]
        exact ⟨by omega, by omega⟩
  have hfull := hsum φ.numVars (le_refl _)
  rw [List.take_of_length_le (by simp), if_pos rfl] at hfull
  exact ⟨hfull.1, by omega⟩

theorem assignCycleList4_length_props (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    3 ≤ (assignCycleList4 φ α).length ∧ Odd (assignCycleList4 φ α).length := by
  have ⟨hmod, hge⟩ := sum_varSeg4_length_mod_two φ hvars α
  unfold assignCycleList4
  simp only [List.length_append, List.length_cons, List.length_nil]
  refine ⟨by omega, ⟨((List.finRange φ.numVars).flatMap (varSeg4 φ α)).length / 2 + 1, by omega⟩⟩

theorem mem_assignCycleList4_iff (φ : Formula) (α : Fin φ.numVars → Bool) (u : HardVert4 φ) :
    u ∈ assignCycleList4 φ α ↔ onCycle4 α u := by
  unfold assignCycleList4
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  cases u with
  | inV i =>
    simp only [onCycle4, iff_true]
    left; refine ⟨i, ?_⟩; simp [varSeg4]
  | outV i =>
    simp only [onCycle4, iff_true]
    left; refine ⟨i, ?_⟩; simp [varSeg4]
  | linkV j =>
    simp only [onCycle4, iff_true]
    left; refine ⟨⟨j.val, by omega⟩, ?_⟩
    unfold varSeg4
    rw [dif_pos (by dsimp; omega)]
    simp
  | backV b =>
    cases b <;> simp [onCycle4]
  | brS0 i b =>
    simp only [onCycle4]
    constructor
    · rintro (⟨i', hi'⟩ | h | h)
      · unfold varSeg4 branchVerts4 at hi'
        split_ifs at hi' <;> simp [occVerts4] at hi'
        · rcases hi' with ⟨rfl, rfl⟩; rfl
        · rcases hi' with ⟨rfl, rfl⟩; rfl
      · cases h
      · cases h
    · intro hb; subst hb
      left; refine ⟨i, ?_⟩; simp [varSeg4]
  | occV x t =>
    simp only [onCycle4]
    constructor
    · rintro (⟨i', hi'⟩ | h | h)
      · unfold varSeg4 branchVerts4 at hi'
        split_ifs at hi' <;> simp [occVerts4] at hi'
        · rcases hi' with ⟨q, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> rfl
        · rcases hi' with ⟨q, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> rfl
      · cases h
      · cases h
    · intro hx
      left; refine ⟨x.1, ?_⟩
      unfold varSeg4 branchVerts4
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      left; left; right
      refine ⟨⟨x.2.2.val, by rw [← hx]; exact x.2.2.isLt⟩, ?_⟩
      have hx_eq : (⟨x.1, α x.1, ⟨x.2.2.val, by rw [← hx]; exact x.2.2.isLt⟩⟩ : OccIdx φ) = x := by
        cases x with | mk xi xb => cases xb with | mk xbl xq =>
        dsimp at hx; subst hx; rfl
      rw [hx_eq]
      fin_cases t <;> simp [occVerts4]
  | _ =>
    simp only [onCycle4, iff_false]
    rintro (⟨i', hi'⟩ | h | h)
    · unfold varSeg4 branchVerts4 at hi'
      split_ifs at hi' <;> simp [occVerts4] at hi'
    · cases h
    · cases h

private def varOwner4 {φ : Formula} : HardVert4 φ → Option ℕ
  | .inV i | .outV i | .brS0 i _ => some i.val
  | .linkV j => some j.val
  | .occV x _ => some x.1.val
  | _ => none

private theorem varOwner4_of_mem_varSeg4 (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) {u : HardVert4 φ} (hu : u ∈ varSeg4 φ α i) :
    varOwner4 u = some i.val := by
  unfold varSeg4 branchVerts4 at hu
  split_ifs at hu <;> simp [occVerts4] at hu
  · rcases hu with rfl | rfl | ⟨q, rfl | rfl | rfl | rfl⟩ | rfl | rfl <;> rfl
  · rcases hu with rfl | rfl | ⟨q, rfl | rfl | rfl | rfl⟩ | rfl <;> rfl

private theorem branchVerts4_nodup (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    (branchVerts4 φ i b).Nodup := by
  unfold branchVerts4
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => by simp [occVerts4], ?_⟩
  apply (List.nodup_finRange _).imp
  intro q₁ q₂ hne u hu₁ hu₂
  simp only [occVerts4, List.mem_cons, List.not_mem_nil, or_false] at hu₁ hu₂
  rcases hu₁ with rfl | rfl | rfl | rfl <;>
    rcases hu₂ with h | h | h | h <;>
    (injection h with hx; cases hx; exact hne rfl)

private theorem varSeg4_nodup (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    (varSeg4 φ α i).Nodup := by
  unfold varSeg4
  have hbr := branchVerts4_nodup φ i (α i)
  have hdisj : ∀ u ∈ branchVerts4 φ i (α i),
      u ≠ .inV i ∧ u ≠ .brS0 i (α i) ∧ u ≠ .outV i ∧ ∀ j, u ≠ .linkV j := by
    intro u hu
    simp only [branchVerts4, occVerts4, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with ⟨_, rfl | rfl | rfl | rfl⟩ <;> simp
  split_ifs
  · simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, hbr, true_and, and_true]
    refine ⟨⟨⟨by simp, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · rcases ha with rfl | rfl <;> intro heq <;> subst heq
      · exact (hdisj _ hb).1 rfl
      · exact (hdisj _ hb).2.1 rfl
    · subst hb
      rcases ha with (rfl | rfl) | ha
      · simp
      · simp
      · exact (hdisj _ ha).2.2.1
    · subst hb
      rcases ha with ((rfl | rfl) | ha) | rfl
      · simp
      · simp
      · exact (hdisj _ ha).2.2.2 _
      · simp
  · simp only [List.append_nil, List.nodup_append, List.nodup_cons, List.nodup_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, hbr, true_and, and_true]
    refine ⟨⟨by simp, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · rcases ha with rfl | rfl <;> intro heq <;> subst heq
      · exact (hdisj _ hb).1 rfl
      · exact (hdisj _ hb).2.1 rfl
    · subst hb
      rcases ha with (rfl | rfl) | ha
      · simp
      · simp
      · exact (hdisj _ ha).2.2.1

theorem assignCycleList4_nodup (φ : Formula) (α : Fin φ.numVars → Bool) :
    (assignCycleList4 φ α).Nodup := by
  unfold assignCycleList4
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => varSeg4_nodup φ α i, ?_⟩
    apply (List.nodup_finRange _).imp
    intro i₁ i₂ hne u hu₁ hu₂
    have h1 := varOwner4_of_mem_varSeg4 φ α i₁ hu₁
    have h2 := varOwner4_of_mem_varSeg4 φ α i₂ hu₂
    rw [h1] at h2
    exact hne (Fin.ext (Option.some.inj h2))
  · intro u hu v hv heq
    subst heq
    rw [List.mem_flatMap] at hu
    rcases hu with ⟨i, _, hi⟩
    have ho := varOwner4_of_mem_varSeg4 φ α i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [varOwner4] at ho

/-- Helper: every consecutive pair of elements in `L` satisfies `b = f a`. -/
private def IsStepChain {β : Type*} (f : β → β) (L : List β) : Prop :=
  ∀ k (hk : k + 1 < L.length), L[k + 1] = f L[k]

private theorem isStepChain_append {β : Type*} {f : β → β} {L₁ L₂ : List β}
    (h₁ : IsStepChain f L₁) (h₂ : IsStepChain f L₂)
    (hlink : ∀ (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ []), L₂.head hne₂ = f (L₁.getLast hne₁)) :
    IsStepChain f (L₁ ++ L₂) := by
  intro k hk
  simp only [List.length_append] at hk
  by_cases hlt : k + 1 < L₁.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
    exact h₁ k hlt
  · by_cases hlt' : k < L₁.length
    · have hk_eq : k + 1 = L₁.length := by omega
      have hne₁ : L₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hne₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getElem_append_right (by omega), List.getElem_append_left hlt']
      have h0 : L₂[k + 1 - L₁.length]'(by omega) = L₂[0]'(by omega) := by congr 1; omega
      have hl : L₁[k]'hlt' = L₁[L₁.length - 1]'(by omega) := by congr 1; omega
      rw [h0, hl, ← List.head_eq_getElem_zero hne₂, ← List.getLast_eq_getElem hne₁]
      exact hlink hne₁ hne₂
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have heq : k + 1 - L₁.length = (k - L₁.length) + 1 := by omega
      simp only [heq]
      exact h₂ (k - L₁.length) (by omega)

private theorem isStepChain_occVerts4 (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (x : OccIdx φ) :
    IsStepChain (cycNext4 φ hvars α) (occVerts4 x) := by
  intro k hk
  simp only [occVerts4, List.length_cons, List.length_nil] at hk
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [occVerts4, cycNext4, occNext4]

private theorem branchVerts4_step_head_last (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) (b : Bool) :
    IsStepChain (cycNext4 φ hvars α) (branchVerts4 φ i b) ∧
    (∀ hne : branchVerts4 φ i b ≠ [],
      ∃ hpos : 0 < occCount φ i b,
        (branchVerts4 φ i b).head hne = .occV ⟨i, b, ⟨0, hpos⟩⟩ 0 ∧
        (branchVerts4 φ i b).getLast hne = .occV ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩ 3) := by
  have hrec : ∀ r (hr : r ≤ occCount φ i b),
      let L := ((List.finRange (occCount φ i b)).take r).flatMap fun q => occVerts4 ⟨i, b, q⟩
      IsStepChain (cycNext4 φ hvars α) L ∧
      (∀ hpos : 0 < r, ∃ hne : L ≠ [],
        L.head hne = .occV ⟨i, b, ⟨0, by omega⟩⟩ 0 ∧
        L.getLast hne = .occV ⟨i, b, ⟨r - 1, by omega⟩⟩ 3) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun k hk => by simp at hk, fun hpos => by omega⟩
    | succ r ih =>
      intro hr
      have htake : (List.finRange (occCount φ i b)).take (r + 1) =
          (List.finRange (occCount φ i b)).take r ++ [⟨r, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      dsimp only
      rw [htake, List.flatMap_append, List.flatMap_singleton]
      have ⟨hch_prev, hhl_prev⟩ := ih (by omega)
      have hch_cur := isStepChain_occVerts4 φ hvars α ⟨i, b, ⟨r, by omega⟩⟩
      by_cases hr0 : r = 0
      · subst hr0
        simp only [List.take_zero, List.flatMap_nil, List.nil_append]
        refine ⟨hch_cur, fun _ => ⟨by simp [occVerts4], by simp [occVerts4], by simp [occVerts4]⟩⟩
      · obtain ⟨hne_prev, hhead_prev, hlast_prev⟩ := hhl_prev (by omega)
        have hch : IsStepChain (cycNext4 φ hvars α)
            ((((List.finRange (occCount φ i b)).take r).flatMap fun q => occVerts4 ⟨i, b, q⟩) ++
              occVerts4 ⟨i, b, ⟨r, by omega⟩⟩) := by
          apply isStepChain_append hch_prev hch_cur
          intro h1 h2
          rw [hlast_prev]
          simp only [occVerts4, List.head_cons, cycNext4, occNext4]
          rw [dif_neg (by decide), dif_pos (by omega)]
          congr 1; congr 1; congr 1; exact Fin.ext (by dsimp; omega)
        refine ⟨hch, fun _ => ?_⟩
        refine ⟨by simp [occVerts4], ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hne_prev, hhead_prev]
        · rw [List.getLast_append_of_ne_nil _ (by simp [occVerts4])]; simp [occVerts4]
  have hfull := hrec (occCount φ i b) (le_refl _)
  rw [List.take_of_length_le (by simp)] at hfull
  refine ⟨hfull.1, fun hne => ?_⟩
  have hpos : 0 < occCount φ i b := by
    by_contra h0
    have hlen := branchVerts4_length φ i b
    have : (branchVerts4 φ i b).length = 0 := by omega
    exact hne (List.eq_nil_of_length_eq_zero this)
  obtain ⟨_, hhead, hlast⟩ := hfull.2 hpos
  exact ⟨hpos, hhead, hlast⟩

private theorem varSeg4_step_head_last (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    IsStepChain (cycNext4 φ hvars α) (varSeg4 φ α i) ∧
    (∃ hne : varSeg4 φ α i ≠ [],
      (varSeg4 φ α i).head hne = .inV i ∧
      (varSeg4 φ α i).getLast hne =
        if h : i.val + 1 < φ.numVars then .linkV ⟨i.val, by omega⟩ else .outV i) := by
  have ⟨hbr_ch, hbr_hl⟩ := branchVerts4_step_head_last φ hvars α i (α i)
  have h12 : IsStepChain (cycNext4 φ hvars α) ([.inV i, .brS0 i (α i)] ++ branchVerts4 φ i (α i)) := by
    apply isStepChain_append
    · intro k hk
      simp at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    · exact hbr_ch
    · intro _ hne2
      obtain ⟨hpos, hhead, _⟩ := hbr_hl hne2
      rw [hhead]; simp [cycNext4, branchAfterS04, dif_pos hpos]
  have h123 : IsStepChain (cycNext4 φ hvars α)
      ([.inV i, .brS0 i (α i)] ++ branchVerts4 φ i (α i) ++ [.outV i]) := by
    apply isStepChain_append h12 (fun k hk => by simp at hk)
    intro hne1 _
    by_cases hbr_nil : branchVerts4 φ i (α i) = []
    · have h0 : occCount φ i (α i) = 0 := by
        have := branchVerts4_length φ i (α i); rw [hbr_nil] at this; simp at this; omega
      simp [hbr_nil, cycNext4, branchAfterS04, dif_neg (show ¬ (0 < occCount φ i (α i)) by omega)]
    · obtain ⟨hpos, _, hlast⟩ := hbr_hl hbr_nil
      rw [List.getLast_append_of_ne_nil _ hbr_nil, hlast]
      simp [cycNext4, occNext4,
        dif_neg (show ¬ (occCount φ i (α i) - 1 + 1 < occCount φ i (α i)) by omega)]
  unfold varSeg4
  by_cases hlt : i.val + 1 < φ.numVars
  · rw [dif_pos hlt]
    refine ⟨?_, by simp, by simp, by simp [hlt]⟩
    apply isStepChain_append h123 (fun k hk => by simp at hk)
    intro _ _
    simp [cycNext4, outSucc4, dif_pos hlt]
  · rw [dif_neg hlt, List.append_nil]
    exact ⟨h123, by simp, by simp, by simp [hlt]⟩

theorem assignCycleList4_cycNext4 (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    ∀ k (hk : k < (assignCycleList4 φ α).length),
      (assignCycleList4 φ α)[(k + 1) % (assignCycleList4 φ α).length]'(Nat.mod_lt _
        (by have := (assignCycleList4_length_props φ hvars α).1; omega)) =
        cycNext4 φ hvars α ((assignCycleList4 φ α)[k]'hk) := by
  have hpre : ∀ r (hr : r ≤ φ.numVars),
      let P := ((List.finRange φ.numVars).take r).flatMap (varSeg4 φ α)
      IsStepChain (cycNext4 φ hvars α) P ∧
      (∀ hpos : 0 < r, ∃ hne : P ≠ [],
        P.head hne = .inV ⟨0, hvars⟩ ∧
        P.getLast hne =
          if h : r < φ.numVars then .linkV ⟨r - 1, by omega⟩ else .outV ⟨r - 1, by omega⟩) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨fun k hk => by simp at hk, fun hpos => by omega⟩
    | succ r ih =>
      intro hr
      have htake : (List.finRange φ.numVars).take (r + 1) =
          (List.finRange φ.numVars).take r ++ [⟨r, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      dsimp only
      rw [htake, List.flatMap_append, List.flatMap_singleton]
      have ⟨hch_prev, hhl_prev⟩ := ih (by omega)
      have ⟨hch_cur, hne_cur, hhead_cur, hlast_cur⟩ := varSeg4_step_head_last φ hvars α ⟨r, by omega⟩
      by_cases hr0 : r = 0
      · subst hr0
        simp only [List.take_zero, List.flatMap_nil, List.nil_append]
        refine ⟨hch_cur, fun _ => ⟨hne_cur, hhead_cur, ?_⟩⟩
        exact hlast_cur
      · obtain ⟨hne_prev, hhead_prev, hlast_prev⟩ := hhl_prev (by omega)
        have hch : IsStepChain (cycNext4 φ hvars α)
            ((((List.finRange φ.numVars).take r).flatMap (varSeg4 φ α)) ++
              varSeg4 φ α ⟨r, by omega⟩) := by
          apply isStepChain_append hch_prev hch_cur
          intro _ _
          rw [hhead_cur, hlast_prev, dif_pos (by omega)]
          simp only [cycNext4]; congr 1; exact Fin.ext (by dsimp; omega)
        refine ⟨hch, fun _ => ⟨List.append_ne_nil_of_right_ne_nil _ hne_cur, ?_, ?_⟩⟩
        · rw [List.head_append_of_ne_nil hne_prev, hhead_prev]
        · rw [List.getLast_append_of_ne_nil _ hne_cur, hlast_cur]; rfl
  have hfull := hpre φ.numVars (le_refl _)
  rw [List.take_of_length_le (by simp)] at hfull
  obtain ⟨hneP, hheadP, hlastP⟩ := hfull.2 hvars
  rw [dif_neg (Nat.lt_irrefl _)] at hlastP
  have hchain : IsStepChain (cycNext4 φ hvars α) (assignCycleList4 φ α) := by
    unfold assignCycleList4
    apply isStepChain_append hfull.1
    · intro k hk
      simp at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    · intro _ _
      rw [hlastP]
      simp [cycNext4, outSucc4, dif_neg (show ¬ (φ.numVars - 1 + 1 < φ.numVars) by omega)]
  have hwrap :
      (assignCycleList4 φ α).head (by unfold assignCycleList4; simp) =
      cycNext4 φ hvars α ((assignCycleList4 φ α).getLast (by unfold assignCycleList4; simp)) := by
    unfold assignCycleList4
    rw [List.head_append_of_ne_nil hneP, hheadP]
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    rfl
  intro k hk
  by_cases hlt : k + 1 < (assignCycleList4 φ α).length
  · have hmod : (k + 1) % (assignCycleList4 φ α).length = k + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod]
    exact hchain k hlt
  · have hkeq : k + 1 = (assignCycleList4 φ α).length := by omega
    have hmod : (k + 1) % (assignCycleList4 φ α).length = 0 := by rw [hkeq, Nat.mod_self]
    have hne : assignCycleList4 φ α ≠ [] := by unfold assignCycleList4; simp
    have hL : (assignCycleList4 φ α)[(k + 1) % (assignCycleList4 φ α).length]'(Nat.mod_lt _
        (by have := (assignCycleList4_length_props φ hvars α).1; omega)) =
        (assignCycleList4 φ α)[0]'(by have := (assignCycleList4_length_props φ hvars α).1; omega) := by
      congr 1
    have hR : (assignCycleList4 φ α)[k]'hk =
        (assignCycleList4 φ α)[(assignCycleList4 φ α).length - 1]'(by
          have := (assignCycleList4_length_props φ hvars α).1; omega) := by
      congr 1; omega
    rw [hL, hR, ← List.head_eq_getElem_zero hne, ← List.getLast_eq_getElem hne]
    exact hwrap

/-- Cut assignment for the forward direction: assigns at most one cut edge per `u ∈ C_α` and
leaves at most one unassigned cut edge per `drain x d ∈ R_alive`. -/
def satCutToC4 {φ : Formula} : HardVert4 φ → HardVert4 φ → Prop
  | .occV x t, .drain y d =>
      x = y ∧ ((t.val = 0 ∧ d = false) ∨ (t.val = 1 ∧ d = true) ∨ (t.val = 2 ∧ d = false))
  | _, _ => False

private theorem satCutToC4_unique {φ : Formula} {u w₁ w₂ : HardVert4 φ}
    (h₁ : satCutToC4 u w₁) (h₂ : satCutToC4 u w₂) : w₁ = w₂ := by
  cases u <;> cases w₁ <;> cases w₂ <;> simp only [satCutToC4] at h₁ h₂
  rcases h₁ with ⟨rfl, ⟨ht0, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht2, rfl⟩⟩ <;>
    rcases h₂ with ⟨rfl, ⟨h0', rfl⟩ | ⟨h1', rfl⟩ | ⟨h2', rfl⟩⟩ <;>
    first | rfl | omega

/-- Underlying involution for the forward matching `M` given satisfying assignment `α` and
clause-witness selector `jc`. -/
noncomputable def satMatchFun4 (φ : Formula) (α : Fin φ.numVars → Bool)
    (jc : Fin φ.clauses.length → Fin 3) : HardVert4 φ → HardVert4 φ
  | .clauseV c => .occV (occIdxOf φ c (jc c)) 0
  | .occV x t =>
      if t.val = 0 ∧ (occPair φ x).2 = jc (occPair φ x).1 then
        .clauseV (occPair φ x).1
      else if t.val = 3 ∧ x.2.1 ≠ α x.1 then
        .padLeaf x false
      else
        .occV x t
  | .padLeaf x false => if x.2.1 ≠ α x.1 then .occV x 3 else .padLeaf x false
  | .brS0 i b => if b ≠ α i then .brS0Leaf i b false else .brS0 i b
  | .brS0Leaf i b false => if b ≠ α i then .brS0 i b else .brS0Leaf i b false
  | u => u

private theorem satMatchFun4_invol (φ : Formula) (α : Fin φ.numVars → Bool)
    (jc : Fin φ.clauses.length → Fin 3) :
    Function.Involutive (satMatchFun4 φ α jc) := by
  intro u
  cases u with
  | clauseV c =>
    simp [satMatchFun4]
  | occV x t =>
    dsimp only [satMatchFun4]
    split_ifs with h1 h2
    · rcases h1 with ⟨ht0, hpair⟩
      dsimp only
      rw [← hpair, occIdxOf_occPair]
      congr 1; exact Fin.ext ht0.symm
    · rcases h2 with ⟨ht3, hne⟩
      simp only [if_pos hne]
      congr 1; exact Fin.ext ht3.symm
    · dsimp only [satMatchFun4]
      rw [if_neg h1, if_neg h2]
  | padLeaf x l =>
    cases l
    · dsimp only [satMatchFun4]
      split_ifs with hne <;> simp [hne]
    · rfl
  | brS0 i b =>
    dsimp only [satMatchFun4]
    split_ifs with hne <;> simp [hne]
  | brS0Leaf i b l =>
    cases l
    · dsimp only [satMatchFun4]
      split_ifs with hne <;> simp [hne]
    · rfl
  | _ => rfl

/-- Forward direction: every satisfiable 3-CNF formula `φ` (with `0 < φ.numVars`) gives
`CutCoverOddCycle (hardGraph4 φ hvars) 2`. -/
theorem cutCoverOddCycle_hardGraph4_of_satisfiable (φ : Formula) (hvars : 0 < φ.numVars)
    (hsat : φ.Satisfiable) :
    CutCoverOddCycle (hardGraph4 φ hvars) 2 := by
  classical
  obtain ⟨α, hα⟩ := hsat
  let jc : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hα c)
  have hjc : ∀ c : Fin φ.clauses.length,
      α (φ.clauses[c] (jc c)).1 = (φ.clauses[c] (jc c)).2 :=
    fun c => Classical.choose_spec (hα c)
  set L := assignCycleList4 φ α
  have ⟨hm3, hodd⟩ := assignCycleList4_length_props φ hvars α
  set m := L.length
  let v : Fin m → HardVert4 φ := fun k => L[k]
  have hv_inj : Function.Injective v := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff (assignCycleList4_nodup φ α)).mp hij)
  have hv_mem : ∀ u : HardVert4 φ, (∃ j : Fin m, v j = u) ↔ onCycle4 α u := by
    intro u
    rw [← mem_assignCycleList4_iff φ α u, List.mem_iff_getElem]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j.val, j.isLt, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
  have hv_next : ∀ i : Fin m,
      v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = cycNext4 φ hvars α (v i) :=
    fun i => assignCycleList4_cycNext4 φ hvars α i.val i.isLt
  have hv_adj : ∀ i : Fin m,
      (hardGraph4 φ hvars).Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    rw [hv_next i]
    exact adj_cycNext4 φ hvars α ((hv_mem (v i)).mp ⟨i, rfl⟩)
  have hv_ind : ∀ i j : Fin m, (hardGraph4 φ hvars).Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i j hadj
    have hi := (hv_mem (v i)).mp ⟨i, rfl⟩
    have hj := (hv_mem (v j)).mp ⟨j, rfl⟩
    rcases onCycle4_adj_imp_cycNext4 φ hvars α hi hj hadj with h1 | h2
    · left
      rw [← hv_next i] at h1
      exact hv_inj h1
    · right
      rw [← hv_next j] at h2
      have hidx : i.val = (j.val + 1) % m := congrArg Fin.val (hv_inj h2)
      apply Fin.ext
      dsimp only
      by_cases hjlast : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt hjlast] at hidx
        have heq : i.val + m - 1 = j.val + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      · have hjend : j.val + 1 = m := by omega
        rw [hjend, Nat.mod_self] at hidx
        rw [hidx, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
  have hv_heavy : ∀ i : Fin m, 2 * 2 ≤ (hardGraph4 φ hvars).degree (v i) := by
    intro i
    rw [four_le_degree4_iff]
    exact onCycle4_isHeavy4 ((hv_mem (v i)).mp ⟨i, rfl⟩)
  let f := satMatchFun4 φ α jc
  have hinv := satMatchFun4_invol φ α jc
  let M : Matching (HardVert4 φ) := ⟨hinv.toPerm f, hinv⟩
  have hM_acc : IsAcceptable (hardGraph4 φ hvars) M := by
    intro u
    by_cases hne : f u = u
    · exact Or.inl hne
    · right
      change (hardGraph4 φ hvars).Adj u (f u)
      rw [← mem_hard4Nbrs_iff]
      cases u with
      | clauseV c =>
        simp only [f, satMatchFun4, hard4Nbrs, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨jc c, rfl⟩
      | occV x t =>
        dsimp only [f, satMatchFun4] at hne ⊢
        split_ifs at hne ⊢ with h1 h2
        · rcases h1 with ⟨ht0, _⟩
          have ht : t = 0 := Fin.ext ht0
          subst ht; simp [hard4Nbrs]
        · rcases h2 with ⟨ht3, _⟩
          have ht : t = 3 := Fin.ext ht3
          subst ht; simp [hard4Nbrs]
        · exact (hne rfl).elim
      | padLeaf x l =>
        cases l
        · dsimp only [f, satMatchFun4] at hne ⊢
          split_ifs at hne ⊢
          · simp [hard4Nbrs]
          · exact (hne rfl).elim
        · exact (hne rfl).elim
      | brS0 i b =>
        dsimp only [f, satMatchFun4] at hne ⊢
        split_ifs at hne ⊢
        · simp [hard4Nbrs]
        · exact (hne rfl).elim
      | brS0Leaf i b l =>
        cases l
        · dsimp only [f, satMatchFun4] at hne ⊢
          split_ifs at hne ⊢
          · simp [hard4Nbrs]
          · exact (hne rfl).elim
        · exact (hne rfl).elim
      | _ => exact (hne rfl).elim
  have hM_disj : ∀ i : Fin m, M.val (v i) = v i := by
    intro i
    change f (v i) = v i
    have hon : onCycle4 α (v i) := (hv_mem (v i)).mp ⟨i, rfl⟩
    cases hv : v i with
    | inV _ | outV _ | linkV _ | backV _ => rfl
    | brS0 k b =>
      rw [hv] at hon
      simp [f, satMatchFun4, show b = α k from hon]
    | occV x t =>
      rw [hv] at hon
      dsimp only [onCycle4] at hon
      dsimp only [f, satMatchFun4]
      rw [if_neg, if_neg]
      · simp [hon]
      · rintro ⟨_, hpair⟩
        set c := (occPair φ x).1
        have hspec := occPair_spec φ x
        change φ.clauses[c] (occPair φ x).2 = (x.1, !x.2.1) at hspec
        rw [hpair] at hspec
        have hsat_c := hjc c
        rw [hspec] at hsat_c
        dsimp only at hsat_c
        rw [hon] at hsat_c
        cases α x.1 <;> simp at hsat_c
    | _ => rw [hv] at hon; simp [onCycle4] at hon
  refine ⟨m, hm3, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, satCutToC4,
    hM_acc, hM_disj, ?_, ?_⟩
  · -- hcapC: at most 1 edge cut to C at each cycle vertex
    intro i
    have hle1 :
        (((hardGraph4 φ hvars).neighborFinset (v i)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ 2 ≤ (hardGraph4 φ hvars).degree w ∧
          satCutToC4 (v i) w).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      rw [Finset.mem_filter] at hw₁ hw₂
      exact satCutToC4_unique hw₁.2.2.2.2 hw₂.2.2.2.2
    exact le_trans hle1 (le_max_left _ _)
  · -- hcapR: at most 1 edge cut to R_alive at each w ∈ R_alive
    intro w hnotC hMw hdeg2
    have hnotOn : ¬ onCycle4 α w := by
      intro hon
      obtain ⟨j, hj⟩ := (hv_mem w).mpr hon
      exact hnotC j hj
    have halive : isAlive4 w := (two_le_degree4_iff φ hvars w).mp hdeg2
    have hfw : f w = w := hMw
    change (((hardGraph4 φ hvars).neighborFinset w).filter fun u =>
      (∃ j : Fin m, v j = u) ∧ ¬ satCutToC4 u w).card ≤ 2 - 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    rw [Finset.mem_filter, neighborFinset_hardGraph4] at hu₁ hu₂
    have hu₁C : onCycle4 α u₁ := (hv_mem u₁).mp hu₁.2.1
    have hu₂C : onCycle4 α u₂ := (hv_mem u₂).mp hu₂.2.1
    cases w with
    | clauseV c =>
      simp [f, satMatchFun4] at hfw
    | inV _ | outV _ | linkV _ | backV _ =>
      exact (hnotOn trivial).elim
    | inLeaf _ | outLeaf _ | linkLeaf _ _ | backLeaf _ _ | brS0Leaf _ _ _ | padLeaf _ _ =>
      exact halive.elim
    | brS0 i b =>
      have hne : b ≠ α i := hnotOn
      simp [f, satMatchFun4, hne] at hfw
    | occV x t =>
      have hne : x.2.1 ≠ α x.1 := hnotOn
      exfalso
      fin_cases t
      · -- t = 0: no neighbor is on C_α
        have hmem := hu₁.1
        simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · unfold occPrev4 at hu₁C
          split_ifs at hu₁C <;> simp [onCycle4] at hu₁C <;> exact hne hu₁C
        · exact hne hu₁C
        · exact hu₁C
        · exact hu₁C
      · -- t = 1: no neighbor is on C_α
        have hmem := hu₁.1
        simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hne hu₁C
        · exact hne hu₁C
        · exact hu₁C
        · exact hu₁C
      · -- t = 2: no neighbor is on C_α
        have hmem := hu₁.1
        simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hne hu₁C
        · exact hne hu₁C
        · exact hu₁C
        · exact hu₁C
      · -- t = 3: matched to padLeaf x false, contradicts f w = w
        dsimp only at hfw
        have h3 : f (.occV x ⟨3, by omega⟩) = .padLeaf x false := by
          dsimp only [f, satMatchFun4]
          rw [if_neg (by rintro ⟨h0, _⟩; exact absurd h0 (by decide)), if_pos ⟨rfl, hne⟩]
        rw [h3] at hfw
        cases hfw
    | drain x d =>
      cases d
      · -- drain x false: only occV x 1 has ¬ satCutToC4 u (drain x false)
        have h1 : u₁ = .occV x 1 := by
          have hm := hu₁.1
          simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exfalso; exact hu₁.2.2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
          · rfl
          · exfalso; exact hu₁.2.2 ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        have h2 : u₂ = .occV x 1 := by
          have hm := hu₂.1
          simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exfalso; exact hu₂.2.2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
          · rfl
          · exfalso; exact hu₂.2.2 ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        rw [h1, h2]
      · -- drain x true: only occV x 2 has ¬ satCutToC4 u (drain x true)
        have h1 : u₁ = .occV x 2 := by
          have hm := hu₁.1
          simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exfalso; exact hu₁.2.2 ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · rfl
        have h2 : u₂ = .occV x 2 := by
          have hm := hu₂.1
          simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exfalso; exact hu₂.2.2 ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · rfl
        rw [h1, h2]

/-! ## Section 4: Backward Direction (`CutCoverOddCycle (hardGraph4 φ hvars) 2 → φ.Satisfiable`) -/

/-- 2-coloring of the heavy subgraph `H_2(hardGraph4 φ hvars)` minus the single edge
`{backV false, backV true}`. -/
private def skelColor4 {φ : Formula} : HardVert4 φ → Bool
  | .inV _ | .outV _ => false
  | .linkV _ | .backV _ | .brS0 _ _ => true
  | .occV _ t => decide (t.val % 2 = 1)
  | _ => false

private theorem skelColor4_eq_imp_backEdge {φ : Formula} {hvars : 0 < φ.numVars}
    {u w : HardVert4 φ} (hu : isHeavy4 u) (hw : isHeavy4 w)
    (hadj : (hardGraph4 φ hvars).Adj u w) (hcol : skelColor4 u = skelColor4 w) :
    (u = .backV false ∧ w = .backV true) ∨ (u = .backV true ∧ w = .backV false) := by
  suffices hdir : ∀ a b, isHeavy4 a → isHeavy4 b → hard4AdjDir φ hvars a b →
      skelColor4 a = skelColor4 b → a = .backV false ∧ b = .backV true by
    exact hadj.elim (fun h => Or.inl (hdir u w hu hw h hcol))
      (fun h => Or.inr (let ⟨h1, h2⟩ := hdir w u hw hu h hcol.symm; ⟨h2, h1⟩))
  intro a b ha hb h hab
  cases a with
  | inV i =>
    cases b <;> simp [hard4AdjDir, isHeavy4, skelColor4] at h hb hab
  | outV i =>
    cases b <;> simp [hard4AdjDir, isHeavy4, skelColor4] at h hb hab
  | linkV j =>
    cases b <;> simp [hard4AdjDir, isHeavy4, skelColor4] at h hb hab
  | backV bl =>
    cases b with
    | backV bl' =>
      simp only [hard4AdjDir] at h
      exact ⟨congrArg HardVert4.backV h.1, congrArg HardVert4.backV h.2⟩
    | _ => simp [hard4AdjDir, isHeavy4, skelColor4] at h hb hab
  | brS0 i bl =>
    cases b with
    | occV x t =>
      simp only [hard4AdjDir] at h
      simp only [skelColor4, h.2.2.2] at hab
      cases hab
    | _ => simp [hard4AdjDir, isHeavy4, skelColor4] at h hb hab
  | occV x t =>
    cases b with
    | occV y s =>
      simp only [hard4AdjDir] at h
      rcases h with ⟨_, ht⟩ | ⟨_, _, _, ht, hs⟩
      · simp only [skelColor4] at hab
        have : t.val % 2 = 1 ↔ s.val % 2 = 1 := by simpa using hab
        omega
      · simp only [skelColor4, ht, hs] at hab
        cases hab
    | outV i =>
      simp only [hard4AdjDir] at h
      simp only [skelColor4, h.2.2] at hab
      cases hab
    | _ => simp [hard4AdjDir, isHeavy4] at h hb hab
  | _ => simp [isHeavy4] at ha

/-- Any odd cycle in `H_2(hardGraph4 φ hvars)` must contain a monochromatic edge under
`skelColor4`, hence contains both `backV false` and `backV true`. -/
private theorem oddCycle4_contains_backV {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {v : Fin m → HardVert4 φ}
    (hv_adj : ∀ i : Fin m,
      (hardGraph4 φ hvars).Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_heavy : ∀ i : Fin m, isHeavy4 (v i)) :
    (∃ i : Fin m, v i = .backV false) ∧ (∃ i : Fin m, v i = .backV true) := by
  have hex : ∃ i : Fin m,
      skelColor4 (v i) = skelColor4 (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    by_contra hnone
    push_neg at hnone
    have hpar : ∀ k (hk : k < m),
        skelColor4 (v ⟨k, hk⟩) = if k % 2 = 0 then skelColor4 (v ⟨0, by omega⟩)
          else !skelColor4 (v ⟨0, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hnone ⟨k, by omega⟩
        have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
        simp only [hmod] at hstep
        rw [hprev] at hstep
        by_cases hke : k % 2 = 0
        · rw [if_pos hke] at hstep
          rw [if_neg (by omega)]
          cases h0 : skelColor4 (v ⟨0, by omega⟩) <;>
            cases h1 : skelColor4 (v ⟨k + 1, hk⟩) <;> simp_all
        · rw [if_neg hke] at hstep
          rw [if_pos (by omega)]
          cases h0 : skelColor4 (v ⟨0, by omega⟩) <;>
            cases h1 : skelColor4 (v ⟨k + 1, hk⟩) <;> simp_all
    have hlast := hpar (m - 1) (by omega)
    rcases hodd with ⟨r, hr⟩
    rw [if_pos (by omega)] at hlast
    have hwrap := hnone ⟨m - 1, by omega⟩
    have hmod0 : (m - 1 + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [hmod0] at hwrap
    exact hwrap hlast
  obtain ⟨i, hcol⟩ := hex
  let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  rcases skelColor4_eq_imp_backEdge (hv_heavy i) (hv_heavy j) (hv_adj i) hcol with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨i, h1⟩, ⟨j, h2⟩⟩
  · exact ⟨⟨j, h2⟩, ⟨i, h1⟩⟩

/-- On an induced cycle `v`, every cycle vertex `v i` has two distinct neighbors `v_next`, `v_prev`
in the cycle, and every cycle neighbor of `v i` equals one of them. -/
private theorem induced_cycle_two_nbrs {α : Type*} {G : SimpleGraph α} {m : ℕ} (hm : 3 ≤ m)
    {v : Fin m → α} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_ind : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (i : Fin m) :
    ∃ a b : α, a ≠ b ∧
      G.Adj (v i) a ∧ (∃ j, v j = a) ∧
      G.Adj (v i) b ∧ (∃ j, v j = b) ∧
      ∀ w, G.Adj (v i) w → (∃ j, v j = w) → w = a ∨ w = b := by
  let nxt : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prv : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hne_idx : nxt ≠ prv := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [nxt, prv] at hv
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), zero_add, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self] at hv
        have heq : i.val + m - 1 = (m - 2) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        have heq : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
        omega
  have hprv_next : (prv.val + 1) % m = i.val := by
    dsimp only [prv]
    by_cases h0 : i.val = 0
    · have h1 : (i.val + m - 1) % m = m - 1 := by
        rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self, h0]
    · have h1 : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show i.val - 1 + 1 = i.val by omega]
      exact Nat.mod_eq_of_lt i.isLt
  have hprv_adj : G.Adj (v i) (v prv) := by
    have h := (hv_adj prv).symm
    have hfin : (⟨(prv.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := Fin.ext hprv_next
    rwa [hfin] at h
  refine ⟨v nxt, v prv, fun h => hne_idx (hv_inj h),
    hv_adj i, ⟨nxt, rfl⟩, hprv_adj, ⟨prv, rfl⟩, ?_⟩
  rintro w hadj ⟨j, rfl⟩
  rcases hv_ind i j hadj with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- If `u` lies on an induced cycle in `H_2` and all heavy neighbors of `u` belong to `{a, b}`,
then both `a` and `b` lie on the cycle. -/
private theorem both_inC_of_heavy_nbrs_pair {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → HardVert4 φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m,
      (hardGraph4 φ hvars).Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_ind : ∀ i j : Fin m, (hardGraph4 φ hvars).Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hv_heavy : ∀ i : Fin m, isHeavy4 (v i))
    {u a b : HardVert4 φ} (hu : ∃ i, v i = u)
    (hnbrs : ∀ w, (hardGraph4 φ hvars).Adj u w → isHeavy4 w → w = a ∨ w = b) :
    (∃ i, v i = a) ∧ (∃ i, v i = b) := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨x, y, hxy, hax, ⟨jx, rfl⟩, hay, ⟨jy, rfl⟩, _⟩ :=
    induced_cycle_two_nbrs hm hv_inj hv_adj hv_ind i
  have hx := hnbrs _ hax (hv_heavy jx)
  have hy := hnbrs _ hay (hv_heavy jy)
  rcases hx with rfl | rfl <;> rcases hy with h | h
  · exact (hxy h.symm).elim
  · subst h; exact ⟨⟨jx, rfl⟩, ⟨jy, rfl⟩⟩
  · subst h; exact ⟨⟨jy, rfl⟩, ⟨jx, rfl⟩⟩
  · exact (hxy h.symm).elim

/-- No vertex `u` on an induced cycle can have three pairwise distinct neighbors on the cycle. -/
private theorem not_three_inC_nbrs {α : Type*} {G : SimpleGraph α} {m : ℕ} (hm : 3 ≤ m)
    {v : Fin m → α} (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_ind : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    {u a b c : α} (hu : ∃ i, v i = u)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj u a ∧ ∃ i, v i = a)
    (hb : G.Adj u b ∧ ∃ i, v i = b)
    (hc : G.Adj u c ∧ ∃ i, v i = c) : False := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨x, y, _, _, _, _, _, honly⟩ := induced_cycle_two_nbrs hm hv_inj hv_adj hv_ind i
  rcases honly a ha.1 ha.2 with rfl | rfl <;>
    rcases honly b hb.1 hb.2 with h1 | h1 <;>
    rcases honly c hc.1 hc.2 with h2 | h2
  · exact hab h1.symm
  · exact hab h1.symm
  · exact hac h2.symm
  · exact hbc (h1.trans h2.symm)
  · exact hbc (h1.trans h2.symm)
  · exact hac h2.symm
  · exact hab h1.symm
  · exact hab h1.symm

/-- Heavy-neighbor lists for the degree-2-in-`H_2` skeleton vertices. -/
private theorem heavy_nbrs_backV_true (φ : Formula) (hvars : 0 < φ.numVars) {w : HardVert4 φ}
    (hadj : (hardGraph4 φ hvars).Adj (.backV true) w) (hw : isHeavy4 w) :
    w = .backV false ∨ w = .inV ⟨0, hvars⟩ := by
  rw [← mem_hard4Nbrs_iff] at hadj
  simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [isHeavy4] at hw
  · simp [isHeavy4] at hw

private theorem heavy_nbrs_linkV (φ : Formula) (hvars : 0 < φ.numVars) (j : Fin (φ.numVars - 1))
    {w : HardVert4 φ} (hadj : (hardGraph4 φ hvars).Adj (.linkV j) w) (hw : isHeavy4 w) :
    w = .outV ⟨j.val, by omega⟩ ∨ w = .inV ⟨j.val + 1, by omega⟩ := by
  rw [← mem_hard4Nbrs_iff] at hadj
  simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [isHeavy4] at hw
  · simp [isHeavy4] at hw

private theorem heavy_nbrs_brS0 (φ : Formula) (hvars : 0 < φ.numVars) (i : Fin φ.numVars) (b : Bool)
    {w : HardVert4 φ} (hadj : (hardGraph4 φ hvars).Adj (.brS0 i b) w) (hw : isHeavy4 w) :
    w = .inV i ∨ w = branchAfterS04 φ i b := by
  rw [← mem_hard4Nbrs_iff] at hadj
  simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [isHeavy4] at hw
  · simp [isHeavy4] at hw

private theorem heavy_nbrs_occV (φ : Formula) (hvars : 0 < φ.numVars) (x : OccIdx φ) (t : Fin 4)
    {w : HardVert4 φ} (hadj : (hardGraph4 φ hvars).Adj (.occV x t) w) (hw : isHeavy4 w) :
    w = occPrev4 φ x t ∨ w = occNext4 φ x t := by
  rw [← mem_hard4Nbrs_iff] at hadj
  fin_cases t <;>
    simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hadj <;>
    rcases hadj with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp [occNext4])
  · simp [isHeavy4] at hw
  · simp [isHeavy4] at hw
  · exact Or.inl (by simp [occPrev4])
  · exact Or.inr (by simp [occNext4])
  · simp [isHeavy4] at hw
  · simp [isHeavy4] at hw
  · exact Or.inl (by simp [occPrev4])
  · exact Or.inr (by simp [occNext4])
  · simp [isHeavy4] at hw
  · simp [isHeavy4] at hw
  · exact Or.inl (by simp [occPrev4])
  · exact Or.inr rfl
  · simp [isHeavy4] at hw
  · simp [isHeavy4] at hw

private theorem heavy_nbrs_inV (φ : Formula) (hvars : 0 < φ.numVars) (i : Fin φ.numVars)
    {w : HardVert4 φ} (hadj : (hardGraph4 φ hvars).Adj (.inV i) w) (hw : isHeavy4 w) :
    w = inPred4 φ i ∨ w = .brS0 i false ∨ w = .brS0 i true := by
  rw [← mem_hard4Nbrs_iff] at hadj
  simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · simp [isHeavy4] at hw

private theorem heavy_nbrs_outV (φ : Formula) (hvars : 0 < φ.numVars) (i : Fin φ.numVars)
    {w : HardVert4 φ} (hadj : (hardGraph4 φ hvars).Adj (.outV i) w) (hw : isHeavy4 w) :
    w = outSucc4 φ i ∨ w = branchEnd4 φ i false ∨ w = branchEnd4 φ i true := by
  rw [← mem_hard4Nbrs_iff] at hadj
  simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · simp [isHeavy4] at hw

/-- Forward propagation along branch `(i, b)`: if `brS0 i b` lies on an induced cycle in `H_2`,
then every `occV ⟨i, b, q⟩ t` and `outV i` also lie on the cycle. -/
private theorem branch4_fwd_propagate {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → HardVert4 φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m,
      (hardGraph4 φ hvars).Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_ind : ∀ i j : Fin m, (hardGraph4 φ hvars).Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hv_heavy : ∀ i : Fin m, isHeavy4 (v i))
    (i : Fin φ.numVars) (b : Bool) (hbr : ∃ k, v k = .brS0 i b) :
    (∀ q : Fin (occCount φ i b), ∀ t : Fin 4, ∃ k, v k = .occV ⟨i, b, q⟩ t) ∧
    (∃ k, v k = .outV i) := by
  have hstep_block : ∀ (x : OccIdx φ), (∃ k, v k = .occV x 0) →
      (∀ t : Fin 4, ∃ k, v k = .occV x t) ∧ (∃ k, v k = occNext4 φ x 3) := by
    intro x h0
    have h1 : ∃ k, v k = .occV x 1 := by
      have h := (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy h0
        (fun w ha hw => heavy_nbrs_occV φ hvars x 0 ha hw)).2
      simpa [occNext4] using h
    have h2 : ∃ k, v k = .occV x 2 := by
      have h := (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy h1
        (fun w ha hw => heavy_nbrs_occV φ hvars x 1 ha hw)).2
      simpa [occNext4] using h
    have h3 : ∃ k, v k = .occV x 3 := by
      have h := (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy h2
        (fun w ha hw => heavy_nbrs_occV φ hvars x 2 ha hw)).2
      simpa [occNext4] using h
    have hnext : ∃ k, v k = occNext4 φ x 3 :=
      (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy h3
        (fun w ha hw => heavy_nbrs_occV φ hvars x 3 ha hw)).2
    refine ⟨fun t => ?_, hnext⟩
    fin_cases t
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hafter : ∃ k, v k = branchAfterS04 φ i b :=
    (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy hbr
      (fun w ha hw => heavy_nbrs_brS0 φ hvars i b ha hw)).2
  by_cases hpos : 0 < occCount φ i b
  · rw [branchAfterS04, dif_pos hpos] at hafter
    have h0_all : ∀ q : ℕ, (hq : q < occCount φ i b) → ∃ k, v k = .occV ⟨i, b, ⟨q, hq⟩⟩ 0 := by
      intro q
      induction q with
      | zero => intro _; exact hafter
      | succ q ih =>
        intro hq
        have hprev := ih (by omega)
        have hnext := (hstep_block ⟨i, b, ⟨q, by omega⟩⟩ hprev).2
        unfold occNext4 at hnext
        rw [dif_neg (by decide), dif_pos (by dsimp; omega)] at hnext
        exact hnext
    refine ⟨fun q t => (hstep_block ⟨i, b, q⟩ (h0_all q.val q.isLt)).1 t, ?_⟩
    have hlast := (hstep_block ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩
      (h0_all (occCount φ i b - 1) (by omega))).2
    unfold occNext4 at hlast
    rw [dif_neg (by decide), dif_neg (by dsimp; omega)] at hlast
    exact hlast
  · rw [branchAfterS04, dif_neg hpos] at hafter
    exact ⟨fun q => absurd q.isLt (by omega), hafter⟩

/-- Backward propagation along branch `(i, b)`: if `branchEnd4 φ i b` lies on an induced cycle
in `H_2`, then `brS0 i b` also lies on the cycle. -/
private theorem branch4_bwd_propagate {φ : Formula} {hvars : 0 < φ.numVars}
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → HardVert4 φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m,
      (hardGraph4 φ hvars).Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_ind : ∀ i j : Fin m, (hardGraph4 φ hvars).Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hv_heavy : ∀ i : Fin m, isHeavy4 (v i))
    (i : Fin φ.numVars) (b : Bool) (hend : ∃ k, v k = branchEnd4 φ i b) :
    ∃ k, v k = .brS0 i b := by
  have hstep_back : ∀ (x : OccIdx φ), (∃ k, v k = .occV x 3) → ∃ k, v k = occPrev4 φ x 0 := by
    intro x h3
    have h2 : ∃ k, v k = .occV x 2 := by
      have h := (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy h3
        (fun w ha hw => heavy_nbrs_occV φ hvars x 3 ha hw)).1
      simpa [occPrev4] using h
    have h1 : ∃ k, v k = .occV x 1 := by
      have h := (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy h2
        (fun w ha hw => heavy_nbrs_occV φ hvars x 2 ha hw)).1
      simpa [occPrev4] using h
    have h0 : ∃ k, v k = .occV x 0 := by
      have h := (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy h1
        (fun w ha hw => heavy_nbrs_occV φ hvars x 1 ha hw)).1
      simpa [occPrev4] using h
    exact (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy h0
      (fun w ha hw => heavy_nbrs_occV φ hvars x 0 ha hw)).1
  by_cases hpos : 0 < occCount φ i b
  · rw [branchEnd4, dif_pos hpos] at hend
    have hdown : ∀ d : ℕ, (hd : d < occCount φ i b) →
        ∃ k, v k = .occV ⟨i, b, ⟨occCount φ i b - 1 - d, by omega⟩⟩ 3 := by
      intro d
      induction d with
      | zero => intro _; simpa using hend
      | succ d ih =>
        intro hd
        have hprev := hstep_back ⟨i, b, ⟨occCount φ i b - 1 - d, by omega⟩⟩ (ih (by omega))
        unfold occPrev4 at hprev
        rw [dif_neg (by decide), dif_pos (by dsimp; omega)] at hprev
        obtain ⟨k, hk⟩ := hprev
        refine ⟨k, hk.trans ?_⟩
        exact congrArg (fun q => HardVert4.occV ⟨i, b, q⟩ 3) (Fin.ext (by dsimp; omega))
    have hq0 := hstep_back ⟨i, b, ⟨0, hpos⟩⟩ (by
      obtain ⟨k, hk⟩ := hdown (occCount φ i b - 1) (by omega)
      refine ⟨k, hk.trans ?_⟩
      exact congrArg (fun q => HardVert4.occV ⟨i, b, q⟩ 3) (Fin.ext (by dsimp; omega)))
    unfold occPrev4 at hq0
    rw [dif_neg (by decide), dif_neg (by dsimp; omega)] at hq0
    exact hq0
  · rw [branchEnd4, dif_neg hpos] at hend
    exact hend

/-- Backward direction: `CutCoverOddCycle (hardGraph4 φ hvars) 2` implies `φ.Satisfiable`. -/
theorem satisfiable_of_cutCoverOddCycle_hardGraph4 (φ : Formula) (hvars : 0 < φ.numVars)
    (hcc : CutCoverOddCycle (hardGraph4 φ hvars) 2) :
    φ.Satisfiable := by
  classical
  rcases hcc with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy_deg,
    M, cutToC, hM_acc, hM_disj, hcapC, hcapR⟩
  have hv_heavy : ∀ i : Fin m, isHeavy4 (v i) := fun i =>
    (four_le_degree4_iff φ hvars (v i)).mp (hv_heavy_deg i)
  -- Step 1: Odd cycle contains `backV false` and `backV true`.
  have ⟨_, hbackT⟩ := oddCycle4_contains_backV hm hodd hv_adj hv_heavy
  -- Step 2: Diamond-ring induction gives `inV i` and `inPred4 φ i` on `C` for every `i`.
  have hring : ∀ r (hr : r < φ.numVars),
      (∃ k, v k = .inV ⟨r, hr⟩) ∧ (∃ k, v k = inPred4 φ ⟨r, hr⟩) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hin0 : ∃ k, v k = .inV ⟨0, hvars⟩ :=
        (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy hbackT
          (fun w ha hw => heavy_nbrs_backV_true φ hvars ha hw)).2
      refine ⟨hin0, ?_⟩
      unfold inPred4; rw [dif_pos rfl]; exact hbackT
    | succ r ih =>
      intro hr
      set i : Fin φ.numVars := ⟨r, by omega⟩
      have ⟨hin, hpred⟩ := ih (by omega)
      -- `inV i` has 2 distinct heavy neighbors in `C`, so at least one `brS0 i b` is in `C`.
      obtain ⟨ki, hki⟩ := hin
      obtain ⟨a, b, hab, ha_adj, ha_in, hb_adj, hb_in, _⟩ :=
        induced_cycle_two_nbrs hm hv_inj hv_adj hv_ind ki
      rw [hki] at ha_adj hb_adj
      obtain ⟨ka, rfl⟩ := ha_in
      obtain ⟨kb, rfl⟩ := hb_in
      have ha_cases := heavy_nbrs_inV φ hvars i ha_adj (hv_heavy ka)
      have hb_cases := heavy_nbrs_inV φ hvars i hb_adj (hv_heavy kb)
      have hsome_br : ∃ bl : Bool, ∃ k, v k = .brS0 i bl := by
        rcases ha_cases with h1 | h1 | h1
        · rcases hb_cases with h2 | h2 | h2
          · exact (hab (h1.trans h2.symm)).elim
          · exact ⟨false, kb, h2⟩
          · exact ⟨true, kb, h2⟩
        · exact ⟨false, ka, h1⟩
        · exact ⟨true, ka, h1⟩
      obtain ⟨bl, hbl⟩ := hsome_br
      have hout : ∃ k, v k = .outV i :=
        (branch4_fwd_propagate hm hv_inj hv_adj hv_ind hv_heavy i bl hbl).2
      -- Prove `outSucc4 φ i` (`= linkV ⟨r, _⟩`) is in `C`.
      have hsucc : ∃ k, v k = outSucc4 φ i := by
        by_contra hnsucc
        obtain ⟨ko, hko⟩ := hout
        obtain ⟨x, y, hxy, hx_adj, hx_in, hy_adj, hy_in, _⟩ :=
          induced_cycle_two_nbrs hm hv_inj hv_adj hv_ind ko
        rw [hko] at hx_adj hy_adj
        obtain ⟨kx, rfl⟩ := hx_in
        obtain ⟨ky, rfl⟩ := hy_in
        have hx_cases := heavy_nbrs_outV φ hvars i hx_adj (hv_heavy kx)
        have hy_cases := heavy_nbrs_outV φ hvars i hy_adj (hv_heavy ky)
        have hendF : ∃ k, v k = branchEnd4 φ i false := by
          rcases hx_cases with h1 | h1 | h1
          · exact (hnsucc ⟨kx, h1⟩).elim
          · exact ⟨kx, h1⟩
          · rcases hy_cases with h2 | h2 | h2
            · exact (hnsucc ⟨ky, h2⟩).elim
            · exact ⟨ky, h2⟩
            · exact (hxy (h1.trans h2.symm)).elim
        have hendT : ∃ k, v k = branchEnd4 φ i true := by
          rcases hx_cases with h1 | h1 | h1
          · exact (hnsucc ⟨kx, h1⟩).elim
          · rcases hy_cases with h2 | h2 | h2
            · exact (hnsucc ⟨ky, h2⟩).elim
            · exact (hxy (h1.trans h2.symm)).elim
            · exact ⟨ky, h2⟩
          · exact ⟨kx, h1⟩
        have hbrF := branch4_bwd_propagate hm hv_inj hv_adj hv_ind hv_heavy i false hendF
        have hbrT := branch4_bwd_propagate hm hv_inj hv_adj hv_ind hv_heavy i true hendT
        exact not_three_inC_nbrs hm hv_inj hv_adj hv_ind ⟨ki, hki⟩
          (inPred4_ne_brS0 φ i i false) (inPred4_ne_brS0 φ i i true) (by simp)
          ⟨(mem_hard4Nbrs_iff φ hvars (.inV i) (inPred4 φ i)).mp (by simp [hard4Nbrs]), hpred⟩
          ⟨(mem_hard4Nbrs_iff φ hvars (.inV i) (.brS0 i false)).mp (by simp [hard4Nbrs]), hbrF⟩
          ⟨(mem_hard4Nbrs_iff φ hvars (.inV i) (.brS0 i true)).mp (by simp [hard4Nbrs]), hbrT⟩
      have hlink : ∃ k, v k = .linkV ⟨r, by omega⟩ := by
        unfold outSucc4 at hsucc
        rw [dif_pos (by dsimp [i]; omega)] at hsucc
        exact hsucc
      have hin_next : ∃ k, v k = .inV ⟨r + 1, hr⟩ :=
        (both_inC_of_heavy_nbrs_pair hm hv_inj hv_adj hv_ind hv_heavy hlink
          (fun w ha hw => heavy_nbrs_linkV φ hvars ⟨r, by omega⟩ ha hw)).2
      refine ⟨hin_next, ?_⟩
      unfold inPred4
      rw [dif_neg (by dsimp; omega)]
      exact hlink
  -- Step 3: Define the truth assignment `α i := decide (∃ k, v k = .brS0 i true)`.
  let α : Fin φ.numVars → Bool := fun i => decide (∃ k, v k = .brS0 i true)
  have hbr_alpha : ∀ i : Fin φ.numVars, ∃ k, v k = .brS0 i (α i) := by
    intro i
    by_cases hT : ∃ k, v k = .brS0 i true
    · simp only [α, decide_eq_true_eq.mpr hT]; exact hT
    · simp only [α, decide_eq_false_iff_not.mpr hT]
      have ⟨hin, _⟩ := hring i.val i.isLt
      obtain ⟨ki, hki⟩ := hin
      obtain ⟨a, b, hab, ha_adj, ha_in, hb_adj, hb_in, _⟩ :=
        induced_cycle_two_nbrs hm hv_inj hv_adj hv_ind ki
      rw [hki] at ha_adj hb_adj
      obtain ⟨ka, rfl⟩ := ha_in
      obtain ⟨kb, rfl⟩ := hb_in
      have ha_cases := heavy_nbrs_inV φ hvars i ha_adj (hv_heavy ka)
      have hb_cases := heavy_nbrs_inV φ hvars i hb_adj (hv_heavy kb)
      rcases ha_cases with h1 | h1 | h1
      · rcases hb_cases with h2 | h2 | h2
        · exact (hab (h1.trans h2.symm)).elim
        · exact ⟨kb, h2⟩
        · exact (hT ⟨kb, h2⟩).elim
      · exact ⟨ka, h1⟩
      · exact (hT ⟨ka, h1⟩).elim
  have hocc_inC : ∀ x : OccIdx φ, x.2.1 = α x.1 → ∀ t : Fin 4, ∃ k, v k = .occV x t := by
    intro x hx t
    cases x with | mk xi xb => cases xb with | mk xbl xq =>
    dsimp only at hx
    subst hx
    exact (branch4_fwd_propagate hm hv_inj hv_adj hv_ind hv_heavy xi (α xi) (hbr_alpha xi)).1 xq t
  -- Step 4: Deduce every clause `c` is satisfied by `α`.
  refine ⟨α, fun c => ?_⟩
  by_contra hunsat
  push_neg at hunsat
  -- Every literal occurrence `x j = occIdxOf φ c j` lies on the chosen branch `α`, hence in `C`.
  let x : Fin 3 → OccIdx φ := fun j => occIdxOf φ c j
  have hx_inC : ∀ (j : Fin 3) (t : Fin 4), ∃ k, v k = .occV (x j) t := by
    intro j t
    apply hocc_inC (x j) _ t
    have hspec := occPair_spec φ (x j)
    have hpair : occPair φ (x j) = (c, j) := occPair_occIdxOf φ c j
    rw [hpair] at hspec
    have hne := hunsat j
    rw [hspec] at hne
    dsimp only at hne
    cases h1 : (x j).2.1 <;> cases h2 : α (x j).1 <;> rw [h1, h2] at hne <;> simp at hne ⊢
  -- Helper: any non-heavy vertex whose neighbors are all in `C` is unmatched in `M` (`∈ R_alive`).
  have hunmatched : ∀ w : HardVert4 φ,
      (∀ u, (hardGraph4 φ hvars).Adj w u → ∃ k, v k = u) → M.val w = w := by
    intro w hall
    by_contra hne
    have hadj : (hardGraph4 φ hvars).Adj w (M.val w) := (hM_acc w).resolve_left hne
    obtain ⟨k, hk⟩ := hall (M.val w) hadj
    have hfix : M.val (M.val w) = M.val w := by rw [← hk]; exact hM_disj k
    rw [M.2 w] at hfix
    exact hne hfix.symm
  -- Helper: at `u ∈ C` (which has `deg u = 4`), no two distinct `R_alive` neighbors both get `cutToC`.
  have hcapC_pair : ∀ (u w₁ w₂ : HardVert4 φ), (∃ k, v k = u) → w₁ ≠ w₂ →
      (hardGraph4 φ hvars).Adj u w₁ → (∀ k, v k ≠ w₁) → M.val w₁ = w₁ →
      2 ≤ (hardGraph4 φ hvars).degree w₁ → cutToC u w₁ →
      (hardGraph4 φ hvars).Adj u w₂ → (∀ k, v k ≠ w₂) → M.val w₂ = w₂ →
      2 ≤ (hardGraph4 φ hvars).degree w₂ → cutToC u w₂ → False := by
    rintro u w₁ w₂ ⟨k, rfl⟩ hne ha1 hn1 hm1 hd1 hc1 ha2 hn2 hm2 hd2 hc2
    have hcard := hcapC k
    have hdeg4 : (hardGraph4 φ hvars).degree (v k) ≤ 4 := hardGraph4_degree_le_four φ hvars (v k)
    have hle1 :
        (((hardGraph4 φ hvars).neighborFinset (v k)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ 2 ≤ (hardGraph4 φ hvars).degree w ∧
          cutToC (v k) w).card ≤ 1 := by
      have hmax : max (2 - 1) ((hardGraph4 φ hvars).degree (v k) - 2 * 2) = 1 := by omega
      rwa [hmax] at hcard
    have hmem1 : w₁ ∈ ((hardGraph4 φ hvars).neighborFinset (v k)).filter fun w =>
        (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ 2 ≤ (hardGraph4 φ hvars).degree w ∧ cutToC (v k) w := by
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨ha1, hn1, hm1, hd1, hc1⟩
    have hmem2 : w₂ ∈ ((hardGraph4 φ hvars).neighborFinset (v k)).filter fun w =>
        (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ 2 ≤ (hardGraph4 φ hvars).degree w ∧ cutToC (v k) w := by
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨ha2, hn2, hm2, hd2, hc2⟩
    exact hne (Finset.card_le_one.mp hle1 _ hmem1 _ hmem2)
  -- Helper: at `w ∈ R_alive`, no two distinct `C` neighbors both have `¬ cutToC`.
  have hcapR_pair : ∀ (w u₁ u₂ : HardVert4 φ),
      (∀ k, v k ≠ w) → M.val w = w → 2 ≤ (hardGraph4 φ hvars).degree w → u₁ ≠ u₂ →
      (hardGraph4 φ hvars).Adj w u₁ → (∃ k, v k = u₁) → ¬ cutToC u₁ w →
      (hardGraph4 φ hvars).Adj w u₂ → (∃ k, v k = u₂) → ¬ cutToC u₂ w → False := by
    intro w u₁ u₂ hn hm hd hne ha1 hu1 hc1 ha2 hu2 hc2
    have hle1 := hcapR w hn hm hd
    have hmem1 : u₁ ∈ ((hardGraph4 φ hvars).neighborFinset w).filter fun u =>
        (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w := by
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨ha1, hu1, hc1⟩
    have hmem2 : u₂ ∈ ((hardGraph4 φ hvars).neighborFinset w).filter fun u =>
        (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w := by
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨ha2, hu2, hc2⟩
    exact hne (Finset.card_le_one.mp hle1 _ hmem1 _ hmem2)
  -- Check `clauseV c` and all `drain (x j) d` belong to `R_alive`.
  have hcl_notC : ∀ k, v k ≠ .clauseV c := fun k h => by
    have := hv_heavy k; rw [h] at this; exact this
  have hcl_deg : 2 ≤ (hardGraph4 φ hvars).degree (.clauseV c) := by
    rw [hard4Degree_clauseV]; omega
  have hcl_M : M.val (.clauseV c) = .clauseV c := by
    apply hunmatched
    intro u hadj
    rw [← mem_hard4Nbrs_iff] at hadj
    simp only [hard4Nbrs, Finset.mem_image, Finset.mem_univ, true_and] at hadj
    obtain ⟨j, rfl⟩ := hadj
    exact hx_inC j 0
  have hdr_notC : ∀ (j : Fin 3) (d : Bool) (k : Fin m), v k ≠ .drain (x j) d := fun j d k h => by
    have := hv_heavy k; rw [h] at this; exact this
  have hdr_deg : ∀ (j : Fin 3) (d : Bool), 2 ≤ (hardGraph4 φ hvars).degree (.drain (x j) d) := by
    intro j d; rw [hard4Degree_drain]; cases d <;> simp
  have hdr_M : ∀ (j : Fin 3) (d : Bool), M.val (.drain (x j) d) = .drain (x j) d := by
    intro j d
    apply hunmatched
    intro u hadj
    rw [← mem_hard4Nbrs_iff] at hadj
    cases d
    · simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hadj
      rcases hadj with rfl | rfl | rfl
      · exact hx_inC j 0
      · exact hx_inC j 1
      · exact hx_inC j 2
    · simp only [hard4Nbrs, Finset.mem_insert, Finset.mem_singleton] at hadj
      rcases hadj with rfl | rfl
      · exact hx_inC j 1
      · exact hx_inC j 2
  -- For each `j : Fin 3`, the two drains force `¬ cutToC (occV (x j) 0) (clauseV c)`.
  have hcl_not_cut : ∀ j : Fin 3, ¬ cutToC (.occV (x j) 0) (.clauseV c) := by
    intro j
    have hadj_t1 : (hardGraph4 φ hvars).Adj (.drain (x j) true) (.occV (x j) 1) :=
      (mem_hard4Nbrs_iff φ hvars _ _).mp (by simp [hard4Nbrs])
    have hadj_t2 : (hardGraph4 φ hvars).Adj (.drain (x j) true) (.occV (x j) 2) :=
      (mem_hard4Nbrs_iff φ hvars _ _).mp (by simp [hard4Nbrs])
    have hadj_f0 : (hardGraph4 φ hvars).Adj (.drain (x j) false) (.occV (x j) 0) :=
      (mem_hard4Nbrs_iff φ hvars _ _).mp (by simp [hard4Nbrs])
    have hadj_f1 : (hardGraph4 φ hvars).Adj (.drain (x j) false) (.occV (x j) 1) :=
      (mem_hard4Nbrs_iff φ hvars _ _).mp (by simp [hard4Nbrs])
    have hadj_f2 : (hardGraph4 φ hvars).Adj (.drain (x j) false) (.occV (x j) 2) :=
      (mem_hard4Nbrs_iff φ hvars _ _).mp (by simp [hard4Nbrs])
    have hadj_cl : (hardGraph4 φ hvars).Adj (.occV (x j) 0) (.clauseV c) :=
      ((mem_hard4Nbrs_iff φ hvars (.clauseV c) (.occV (x j) 0)).mp (by
        simp only [hard4Nbrs, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨j, rfl⟩)).symm
    -- At `drain (x j) true`, at least one of `occV 1`, `occV 2` is cut to `C`.
    have hdt : cutToC (.occV (x j) 1) (.drain (x j) true) ∨
        cutToC (.occV (x j) 2) (.drain (x j) true) := by
      by_contra hboth
      push_neg at hboth
      exact hcapR_pair (.drain (x j) true) (.occV (x j) 1) (.occV (x j) 2)
        (hdr_notC j true) (hdr_M j true) (hdr_deg j true) (by simp)
        hadj_t1 (hx_inC j 1) hboth.1 hadj_t2 (hx_inC j 2) hboth.2
    -- Hence at least one of `occV 1`, `occV 2` is NOT cut to `C` on `drain (x j) false`.
    have hdf12 : ¬ cutToC (.occV (x j) 1) (.drain (x j) false) ∨
        ¬ cutToC (.occV (x j) 2) (.drain (x j) false) := by
      rcases hdt with h1 | h2
      · left; intro hf1
        exact hcapC_pair (.occV (x j) 1) (.drain (x j) true) (.drain (x j) false)
          (hx_inC j 1) (by simp)
          hadj_t1.symm (hdr_notC j true) (hdr_M j true) (hdr_deg j true) h1
          hadj_f1.symm (hdr_notC j false) (hdr_M j false) (hdr_deg j false) hf1
      · right; intro hf2
        exact hcapC_pair (.occV (x j) 2) (.drain (x j) true) (.drain (x j) false)
          (hx_inC j 2) (by simp)
          hadj_t2.symm (hdr_notC j true) (hdr_M j true) (hdr_deg j true) h2
          hadj_f2.symm (hdr_notC j false) (hdr_M j false) (hdr_deg j false) hf2
    -- At `drain (x j) false`, `occV (x j) 0` MUST be cut to `C`.
    have hdf0 : cutToC (.occV (x j) 0) (.drain (x j) false) := by
      by_contra hnf0
      rcases hdf12 with hnf1 | hnf2
      · exact hcapR_pair (.drain (x j) false) (.occV (x j) 0) (.occV (x j) 1)
          (hdr_notC j false) (hdr_M j false) (hdr_deg j false) (by simp)
          hadj_f0 (hx_inC j 0) hnf0 hadj_f1 (hx_inC j 1) hnf1
      · exact hcapR_pair (.drain (x j) false) (.occV (x j) 0) (.occV (x j) 2)
          (hdr_notC j false) (hdr_M j false) (hdr_deg j false) (by simp)
          hadj_f0 (hx_inC j 0) hnf0 hadj_f2 (hx_inC j 2) hnf2
    -- At `occV (x j) 0`, `clauseV c` therefore CANNOT be cut to `C`.
    intro hcl_cut
    exact hcapC_pair (.occV (x j) 0) (.drain (x j) false) (.clauseV c)
      (hx_inC j 0) (by simp)
      hadj_f0.symm (hdr_notC j false) (hdr_M j false) (hdr_deg j false) hdf0
      hadj_cl hcl_notC hcl_M hcl_deg hcl_cut
  -- Finally, `occV (x 0) 0` and `occV (x 1) 0` are two distinct `C`-neighbors of `clauseV c`
  -- both with `¬ cutToC _ (clauseV c)`, contradicting `hcapR` at `clauseV c`!
  have hne01 : HardVert4.occV (x 0) 0 ≠ HardVert4.occV (x 1) 0 := by
    intro h
    injection h with hx
    have : (0 : Fin 3) = 1 := occIdxOf_injective φ c hx
    exact absurd this (by decide)
  have hadj0 : (hardGraph4 φ hvars).Adj (.clauseV c) (.occV (x 0) 0) :=
    (mem_hard4Nbrs_iff φ hvars (.clauseV c) (.occV (x 0) 0)).mp (by
      simp only [hard4Nbrs, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩)
  have hadj1 : (hardGraph4 φ hvars).Adj (.clauseV c) (.occV (x 1) 0) :=
    (mem_hard4Nbrs_iff φ hvars (.clauseV c) (.occV (x 1) 0)).mp (by
      simp only [hard4Nbrs, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨1, rfl⟩)
  exact hcapR_pair (.clauseV c) (.occV (x 0) 0) (.occV (x 1) 0)
    hcl_notC hcl_M hcl_deg hne01
    hadj0 (hx_inC 0 0) (hcl_not_cut 0)
    hadj1 (hx_inC 1 0) (hcl_not_cut 1)

/-! ## Section 5: Main Reduction Equivalences at `Δ ≤ 4` (`k = 2`) -/

/-- **Main Reduction Theorem (Combinatorial)**: for every 3-CNF formula `φ` with `0 < φ.numVars`,
`hardGraph4 φ hvars` has `13 * n + 25 * m + 3` vertices, maximum degree `≤ 4`, and satisfies
`CutCoverOddCycle (hardGraph4 φ hvars) 2 ↔ φ.Satisfiable`. -/
theorem cutCoverOddCycle_hardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverOddCycle (hardGraph4 φ hvars) 2 ↔ φ.Satisfiable :=
  ⟨satisfiable_of_cutCoverOddCycle_hardGraph4 φ hvars,
   cutCoverOddCycle_hardGraph4_of_satisfiable φ hvars⟩

/-- **Main Reduction Theorem (Weak `2`-Convergence at `Δ ≤ 4`)**: for every 3-CNF formula `φ` with
`0 < φ.numVars`, `hardGraph4 φ hvars` has maximum degree `≤ 4 < 3 * 2`, so by Theorem 13 of
`Convergence.WeakExact`, `¬ WeakConvBound (hardGraph4 φ hvars) 2 ↔ φ.Satisfiable`. -/
theorem not_weakConvBound_hardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (hardGraph4 φ hvars) 2 ↔ φ.Satisfiable := by
  rw [weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul (by omega)
        (hardGraph4_degree_lt_six φ hvars),
      not_not]
  exact cutCoverOddCycle_hardGraph4_iff φ hvars

end Roommates.Convergence.WeakHardnessDeg4
