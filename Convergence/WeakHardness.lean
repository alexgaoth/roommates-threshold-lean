import Convergence.WeakExact
import Complexity.NPComplete

/-!
# NP-Hardness of `CutCoverOddCycle G 2` and coNP-Hardness of `WeakConvBound G 2` on `Δ(G) ≤ 5`

For every 3-CNF formula `φ : Formula` (from `Complexity.NPComplete`) with `0 < φ.numVars`,
we construct an explicit linear-size simple graph `hardGraph φ hvars` on `HardVert φ` with:
- `Fintype.card (HardVert φ) = 13 * φ.numVars + 13 * φ.clauses.length + 3`
  (in particular `≤ 16 * (φ.numVars + φ.clauses.length)`),
- maximum degree at most `5`: `∀ v, (hardGraph φ hvars).degree v ≤ 5`,
- `CutCoverOddCycle (hardGraph φ hvars) 2 ↔ φ.Satisfiable`,
- `¬ WeakConvBound (hardGraph φ hvars) 2 ↔ φ.Satisfiable`
  (combining the previous equivalence with Theorem 13 of `Convergence.WeakExact`).

No extra hypothesis on the clauses is needed: the list of clauses can be empty, a clause can
have repeated or complementary literals, and a variable need not occur in any clause.
Three complexity-theoretic facts remain external to Lean, as in `Complexity.NPComplete`:
3-SAT is NP-complete, the graph construction runs in polynomial time, and membership of
`CutCoverOddCycle G 2` in NP (resp. `WeakConvBound G 2` in coNP).
-/

namespace Roommates.Convergence.WeakHardness

open Roommates
open Roommates.Convergence
open Roommates.Convergence.WeakThresholds
open Roommates.Convergence.WeakExact
open Roommates.Complexity (Formula allOccs litOccs mem_litOccs nodup_litOccs)

/-! ## Section 1: Occurrence Indexing, Vertex Type, and Cardinality -/

/-- Number of occurrences placed on branch `(i, b)`: positive occurrences of `x_i` go on the
`false` branch (falsified when `x_i = false`), negative occurrences go on the `true` branch. -/
def occCount (φ : Formula) (i : Fin φ.numVars) (b : Bool) : ℕ :=
  (litOccs φ i (!b)).length

/-- Indexed occurrence along variable `i`'s branch `b`. -/
abbrev OccIdx (φ : Formula) : Type :=
  Σ (i : Fin φ.numVars) (b : Bool), Fin (occCount φ i b)

/-- The `(clause, slot)` pair assigned to occurrence index `x : OccIdx φ`. -/
def occPair (φ : Formula) (x : OccIdx φ) : Fin φ.clauses.length × Fin 3 :=
  (litOccs φ x.1 (!x.2.1))[x.2.2]

theorem occPair_mem_litOccs (φ : Formula) (x : OccIdx φ) :
    occPair φ x ∈ litOccs φ x.1 (!x.2.1) :=
  List.getElem_mem x.2.2.isLt

theorem occPair_spec (φ : Formula) (x : OccIdx φ) :
    φ.clauses[(occPair φ x).1] (occPair φ x).2 = (x.1, !x.2.1) :=
  (mem_litOccs φ x.1 (!x.2.1) (occPair φ x)).mp (occPair_mem_litOccs φ x)

theorem occPair_injective (φ : Formula) : Function.Injective (occPair φ) := by
  intro x y hxy
  have hx := occPair_spec φ x
  have hy := occPair_spec φ y
  rw [hxy] at hx
  have hpair : (x.1, !x.2.1) = (y.1, !y.2.1) := hx.symm.trans hy
  have hi : x.1 = y.1 := (Prod.mk.inj hpair).1
  have hb : x.2.1 = y.2.1 := by
    have hnb : (!x.2.1) = (!y.2.1) := (Prod.mk.inj hpair).2
    cases hx' : x.2.1 <;> cases hy' : y.2.1 <;> simp_all
  rcases x with ⟨xi, xb, xq⟩
  rcases y with ⟨yi, yb, yq⟩
  dsimp only at hi hb
  subst hi; subst hb
  have hq : xq = yq :=
    Fin.ext ((List.Nodup.getElem_inj_iff (nodup_litOccs φ xi (!xb))).mp hxy)
  subst hq
  rfl

theorem occPair_surjective (φ : Formula) : Function.Surjective (occPair φ) := by
  intro p
  set lit := φ.clauses[p.1] p.2 with hlit
  have hmem : p ∈ litOccs φ lit.1 (!(!lit.2)) := by
    rw [Bool.not_not, mem_litOccs]
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨lit.1, !lit.2, ⟨k, hk⟩⟩, hget⟩

/-- Bijection between branch-indexed occurrences and all `(clause, slot)` pairs of `φ`. -/
noncomputable def occEquiv (φ : Formula) : OccIdx φ ≃ Fin φ.clauses.length × Fin 3 :=
  Equiv.ofBijective (occPair φ) ⟨occPair_injective φ, occPair_surjective φ⟩

/-- Unique occurrence index for `(c, j)`. -/
noncomputable def occIdxOf (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) : OccIdx φ :=
  (occEquiv φ).symm (c, j)

@[simp] theorem occPair_occIdxOf (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) :
    occPair φ (occIdxOf φ c j) = (c, j) :=
  (occEquiv φ).apply_symm_apply (c, j)

@[simp] theorem occIdxOf_occPair (φ : Formula) (x : OccIdx φ) :
    occIdxOf φ (occPair φ x).1 (occPair φ x).2 = x :=
  (occEquiv φ).symm_apply_apply x

theorem occIdxOf_injective (φ : Formula) (c : Fin φ.clauses.length) :
    Function.Injective (occIdxOf φ c) := by
  intro j₁ j₂ h
  have h' := congrArg (occPair φ) h
  simp only [occPair_occIdxOf] at h'
  exact (Prod.mk.inj h').2

theorem card_occIdx (φ : Formula) : Fintype.card (OccIdx φ) = 3 * φ.clauses.length := by
  rw [Fintype.card_congr (occEquiv φ), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Vertex set of the reduction graph `hardGraph φ hvars`. -/
inductive HardVert (φ : Formula) where
  | clauseV  (c : Fin φ.clauses.length)
  | inV      (i : Fin φ.numVars)
  | inLeaf   (i : Fin φ.numVars)
  | outV     (i : Fin φ.numVars)
  | outLeaf  (i : Fin φ.numVars)
  | linkV    (i : Fin (φ.numVars - 1))
  | linkLeaf (i : Fin (φ.numVars - 1)) (d : Bool)
  | backV    (b : Bool)
  | backLeaf (b d : Bool)
  | brS0     (i : Fin φ.numVars) (b : Bool)
  | brS0Leaf (i : Fin φ.numVars) (b d : Bool)
  | brU      (x : OccIdx φ)
  | brUp     (x : OccIdx φ)
  | drain    (x : OccIdx φ) (d : Bool)
  deriving DecidableEq

/-- Balanced sum-type encoding of `HardVert φ` for `Fintype` and exact cardinality. -/
private abbrev HardVertSum (φ : Formula) : Type :=
  ((Fin φ.clauses.length ⊕ (Fin φ.numVars ⊕ Fin φ.numVars)) ⊕
   ((Fin φ.numVars ⊕ Fin φ.numVars) ⊕ (Fin (φ.numVars - 1) ⊕ (Fin (φ.numVars - 1) × Bool)))) ⊕
  (((Bool ⊕ (Bool × Bool)) ⊕ ((Fin φ.numVars × Bool) ⊕ (Fin φ.numVars × Bool × Bool))) ⊕
   ((OccIdx φ ⊕ OccIdx φ) ⊕ (OccIdx φ × Bool)))

private def hardVertToSum (φ : Formula) : HardVert φ → HardVertSum φ
  | .clauseV c      => .inl (.inl (.inl c))
  | .inV i          => .inl (.inl (.inr (.inl i)))
  | .inLeaf i       => .inl (.inl (.inr (.inr i)))
  | .outV i         => .inl (.inr (.inl (.inl i)))
  | .outLeaf i      => .inl (.inr (.inl (.inr i)))
  | .linkV i        => .inl (.inr (.inr (.inl i)))
  | .linkLeaf i d   => .inl (.inr (.inr (.inr (i, d))))
  | .backV b        => .inr (.inl (.inl (.inl b)))
  | .backLeaf b d   => .inr (.inl (.inl (.inr (b, d))))
  | .brS0 i b       => .inr (.inl (.inr (.inl (i, b))))
  | .brS0Leaf i b d => .inr (.inl (.inr (.inr (i, b, d))))
  | .brU x          => .inr (.inr (.inl (.inl x)))
  | .brUp x         => .inr (.inr (.inl (.inr x)))
  | .drain x d      => .inr (.inr (.inr (x, d)))

private def hardVertOfSum (φ : Formula) : HardVertSum φ → HardVert φ
  | .inl (.inl (.inl c))              => .clauseV c
  | .inl (.inl (.inr (.inl i)))       => .inV i
  | .inl (.inl (.inr (.inr i)))       => .inLeaf i
  | .inl (.inr (.inl (.inl i)))       => .outV i
  | .inl (.inr (.inl (.inr i)))       => .outLeaf i
  | .inl (.inr (.inr (.inl i)))       => .linkV i
  | .inl (.inr (.inr (.inr (i, d))))  => .linkLeaf i d
  | .inr (.inl (.inl (.inl b)))       => .backV b
  | .inr (.inl (.inl (.inr (b, d))))  => .backLeaf b d
  | .inr (.inl (.inr (.inl (i, b))))  => .brS0 i b
  | .inr (.inl (.inr (.inr (i, b, d)))) => .brS0Leaf i b d
  | .inr (.inr (.inl (.inl x)))       => .brU x
  | .inr (.inr (.inl (.inr x)))       => .brUp x
  | .inr (.inr (.inr (x, d)))         => .drain x d

private def hardVertEquiv (φ : Formula) : HardVert φ ≃ HardVertSum φ where
  toFun := hardVertToSum φ
  invFun := hardVertOfSum φ
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with (((c | (i | i)) | ((i | i) | (i | ⟨i, d⟩))) | (((b | ⟨b, d⟩) | (⟨i, b⟩ | ⟨i, b, d⟩)) | ((x | x) | ⟨x, d⟩))) <;> rfl

instance instFintypeHardVert (φ : Formula) : Fintype (HardVert φ) :=
  Fintype.ofEquiv (HardVertSum φ) (hardVertEquiv φ).symm

/-- Exact vertex count of `hardGraph φ hvars`. -/
theorem card_hardVert_eq (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (HardVert φ) = 13 * φ.numVars + 13 * φ.clauses.length + 3 := by
  rw [Fintype.card_congr (hardVertEquiv φ)]
  simp only [HardVertSum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, card_occIdx]
  omega

/-- Linear vertex-count bound for the reduction. -/
theorem card_hardGraph_le (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (HardVert φ) ≤ 16 * (φ.numVars + φ.clauses.length) := by
  rw [card_hardVert_eq φ hvars]
  omega

/-! ## Section 2: Reduction Graph, Explicit Neighborhoods, Degrees, and Heavy Skeleton -/

/-- Directed adjacency relation of `hardGraph φ hvars`; the graph is its symmetric closure. -/
def hardAdjDir (φ : Formula) (_hvars : 0 < φ.numVars) : HardVert φ → HardVert φ → Prop
  | .inV i, .inLeaf i'           => i = i'
  | .inV i, .brS0 i' _           => i = i'
  | .outV i, .outLeaf i'         => i = i'
  | .outV i, .linkV j            => i.val = j.val
  | .outV i, .backV b            => i.val + 1 = φ.numVars ∧ b = false
  | .linkV j, .linkLeaf j' _     => j = j'
  | .linkV j, .inV i             => j.val + 1 = i.val
  | .backV b, .backLeaf b' _     => b = b'
  | .backV b, .backV b'          => b = false ∧ b' = true
  | .backV b, .inV i             => b = true ∧ i.val = 0
  | .brS0 i b, .brS0Leaf i' b' _ => i = i' ∧ b = b'
  | .brS0 i b, .outV i'          => i = i' ∧ occCount φ i b = 0
  | .brS0 i b, .brU x            => x.1 = i ∧ x.2.1 = b ∧ x.2.2.val = 0
  | .brU x, .brUp y              => x = y
  | .brU x, .drain y _           => x = y
  | .brU x, .clauseV c           => (occPair φ x).1 = c
  | .brUp x, .brU y              => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.val + 1 = y.2.2.val
  | .brUp x, .outV i             => x.1 = i ∧ x.2.2.val + 1 = occCount φ x.1 x.2.1
  | .brUp x, .drain y _          => x = y
  | _, _                         => False

instance instDecidableRelHardAdjDir (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (hardAdjDir φ hvars) := by
  intro u v
  cases u <;> cases v <;> dsimp only [hardAdjDir] <;> infer_instance

theorem hardAdjDir_irrefl (φ : Formula) (hvars : 0 < φ.numVars) (u : HardVert φ) :
    ¬ hardAdjDir φ hvars u u := by
  cases u <;> simp [hardAdjDir]

/-- The 3-SAT reduction graph `G(φ)` of maximum degree at most `5`. -/
def hardGraph (φ : Formula) (hvars : 0 < φ.numVars) : SimpleGraph (HardVert φ) where
  Adj u v := hardAdjDir φ hvars u v ∨ hardAdjDir φ hvars v u
  symm _ _ h := h.symm
  loopless u h := h.elim (hardAdjDir_irrefl φ hvars u) (hardAdjDir_irrefl φ hvars u)

instance instDecidableRelHardGraph (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (hardGraph φ hvars).Adj := by
  intro u v
  dsimp only [hardGraph]
  infer_instance

/-- Ring predecessor of `inV i` (either `backV true` for `i = 0` or `linkV (i - 1)`). -/
def inPred (φ : Formula) (i : Fin φ.numVars) : HardVert φ :=
  if h : i.val = 0 then .backV true else .linkV ⟨i.val - 1, by omega⟩

/-- Ring successor of `outV i` (either `linkV i` for `i + 1 < n` or `backV false`). -/
def outSucc (φ : Formula) (i : Fin φ.numVars) : HardVert φ :=
  if h : i.val + 1 < φ.numVars then .linkV ⟨i.val, by omega⟩ else .backV false

/-- Last vertex of branch `(i, b)` adjacent to `outV i`. -/
def branchEnd (φ : Formula) (i : Fin φ.numVars) (b : Bool) : HardVert φ :=
  if hr : 0 < occCount φ i b then .brUp ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩
  else .brS0 i b

/-- Successor of `brS0 i b` along branch `(i, b)`. -/
def branchAfterS0 (φ : Formula) (i : Fin φ.numVars) (b : Bool) : HardVert φ :=
  if hr : 0 < occCount φ i b then .brU ⟨i, b, ⟨0, hr⟩⟩ else .outV i

/-- Predecessor of `brU x` along its branch. -/
def prevOfU (φ : Formula) (x : OccIdx φ) : HardVert φ :=
  if hq : x.2.2.val = 0 then .brS0 x.1 x.2.1
  else .brUp ⟨x.1, x.2.1, ⟨x.2.2.val - 1, by omega⟩⟩

/-- Successor of `brUp x` along its branch. -/
def nextOfUp (φ : Formula) (x : OccIdx φ) : HardVert φ :=
  if hq : x.2.2.val + 1 < occCount φ x.1 x.2.1 then
    .brU ⟨x.1, x.2.1, ⟨x.2.2.val + 1, hq⟩⟩
  else .outV x.1

/-- Explicit duplicate-free neighbor list of every vertex in `hardGraph φ hvars`. -/
noncomputable def hardNbrs (φ : Formula) (hvars : 0 < φ.numVars) : HardVert φ → List (HardVert φ)
  | .clauseV c       => [.brU (occIdxOf φ c 0), .brU (occIdxOf φ c 1), .brU (occIdxOf φ c 2)]
  | .inV i           => [.inLeaf i, .brS0 i false, .brS0 i true, inPred φ i]
  | .inLeaf i        => [.inV i]
  | .outV i          => [.outLeaf i, branchEnd φ i false, branchEnd φ i true, outSucc φ i]
  | .outLeaf i       => [.outV i]
  | .linkV j         => [.outV ⟨j.val, by omega⟩, .inV ⟨j.val + 1, by omega⟩,
                         .linkLeaf j false, .linkLeaf j true]
  | .linkLeaf j _    => [.linkV j]
  | .backV b         => [.backLeaf b false, .backLeaf b true, .backV (!b),
                         if b then .inV ⟨0, hvars⟩ else .outV ⟨φ.numVars - 1, by omega⟩]
  | .backLeaf b _    => [.backV b]
  | .brS0 i b        => [.inV i, .brS0Leaf i b false, .brS0Leaf i b true, branchAfterS0 φ i b]
  | .brS0Leaf i b _  => [.brS0 i b]
  | .brU x           => [prevOfU φ x, .brUp x, .drain x false, .drain x true,
                         .clauseV (occPair φ x).1]
  | .brUp x          => [.brU x, nextOfUp φ x, .drain x false, .drain x true]
  | .drain x _       => [.brU x, .brUp x]

private theorem mem_hardNbrs_imp_adj (φ : Formula) (hvars : 0 < φ.numVars)
    {u v : HardVert φ} (hv : v ∈ hardNbrs φ hvars u) :
    (hardGraph φ hvars).Adj u v := by
  cases u with
  | clauseV c =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact Or.inr (by simp [hardAdjDir, occPair_occIdxOf])
  | inV i =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · unfold inPred; split_ifs with hi
      · exact Or.inr ⟨rfl, hi⟩
      · exact Or.inr (by dsimp [hardAdjDir]; omega)
  | inLeaf i =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; exact Or.inr rfl
  | outV i =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · unfold branchEnd; split_ifs with hr
      · exact Or.inr ⟨rfl, by dsimp; omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
    · unfold branchEnd; split_ifs with hr
      · exact Or.inr ⟨rfl, by dsimp; omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
    · unfold outSucc; split_ifs with hi
      · exact Or.inl rfl
      · exact Or.inl ⟨by omega, rfl⟩
  | outLeaf i =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; exact Or.inr rfl
  | linkV j =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  | linkLeaf j d =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; exact Or.inr rfl
  | backV b =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · cases b
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · cases b
      · exact Or.inr ⟨by dsimp; omega, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
  | backLeaf b d =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; exact Or.inr rfl
  | brS0 i b =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · unfold branchAfterS0; split_ifs with hr
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, by omega⟩
  | brS0Leaf i b d =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; exact Or.inr ⟨rfl, rfl⟩
  | brU x =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · unfold prevOfU; split_ifs with hq
      · exact Or.inr ⟨rfl, rfl, hq⟩
      · exact Or.inr ⟨rfl, rfl, by dsimp; omega⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  | brUp x =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · unfold nextOfUp; split_ifs with hq
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
  | drain x d =>
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr rfl

private theorem hardAdjDir_imp_mem_hardNbrs (φ : Formula) (hvars : 0 < φ.numVars)
    {u v : HardVert φ} (h : hardAdjDir φ hvars u v) :
    v ∈ hardNbrs φ hvars u ∧ u ∈ hardNbrs φ hvars v := by
  match u, v with
  | .inV i, .inLeaf i' =>
    dsimp only [hardAdjDir] at h; subst h; simp [hardNbrs]
  | .inV i, .brS0 i' b =>
    dsimp only [hardAdjDir] at h; subst h; cases b <;> simp [hardNbrs]
  | .outV i, .outLeaf i' =>
    dsimp only [hardAdjDir] at h; subst h; simp [hardNbrs]
  | .outV i, .linkV j =>
    dsimp only [hardAdjDir] at h
    have hij : i.val + 1 < φ.numVars := by omega
    have hj : j = ⟨i.val, by omega⟩ := Fin.ext h.symm
    have hi : i = ⟨j.val, by omega⟩ := Fin.ext h
    exact ⟨by simp [hardNbrs, outSucc, hij, hj], by simp [hardNbrs, hi]⟩
  | .outV i, .backV b =>
    rcases h with ⟨hi, rfl⟩
    have hnot : ¬ (i.val + 1 < φ.numVars) := by omega
    have hi' : i = ⟨φ.numVars - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact ⟨by simp [hardNbrs, outSucc, hnot], by simp [hardNbrs, hi']⟩
  | .linkV j, .linkLeaf j' d =>
    dsimp only [hardAdjDir] at h; subst h; cases d <;> simp [hardNbrs]
  | .linkV j, .inV i =>
    dsimp only [hardAdjDir] at h
    have hne : i.val ≠ 0 := by omega
    have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
    exact ⟨by simp [hardNbrs, hi], by simp [hardNbrs, inPred, hne, hj]⟩
  | .backV b, .backLeaf b' d =>
    dsimp only [hardAdjDir] at h; subst h; cases d <;> simp [hardNbrs]
  | .backV b, .backV b' =>
    rcases h with ⟨rfl, rfl⟩; simp [hardNbrs]
  | .backV b, .inV i =>
    rcases h with ⟨rfl, hi⟩
    have hi' : i = ⟨0, hvars⟩ := Fin.ext hi
    exact ⟨by simp [hardNbrs, hi'], by simp [hardNbrs, inPred, hi]⟩
  | .brS0 i b, .brS0Leaf i' b' d =>
    rcases h with ⟨rfl, rfl⟩; cases d <;> simp [hardNbrs]
  | .brS0 i b, .outV i' =>
    rcases h with ⟨rfl, hr⟩
    have hnr : ¬ (0 < occCount φ i b) := by omega
    refine ⟨by simp [hardNbrs, branchAfterS0, hnr], ?_⟩
    cases b <;> simp [hardNbrs, branchEnd, hnr]
  | .brS0 i b, .brU ⟨xi, xb, xq⟩ =>
    rcases h with ⟨hx1, hx2, hx3⟩
    dsimp at hx1 hx2 hx3; subst hx1; subst hx2
    have hr : 0 < occCount φ xi xb := by omega
    have hxq : xq = ⟨0, hr⟩ := Fin.ext hx3
    subst hxq
    exact ⟨by simp [hardNbrs, branchAfterS0, hr], by simp [hardNbrs, prevOfU]⟩
  | .brU x, .brUp y =>
    dsimp only [hardAdjDir] at h; subst h; simp [hardNbrs]
  | .brU x, .drain y d =>
    dsimp only [hardAdjDir] at h; subst h; cases d <;> simp [hardNbrs]
  | .brU x, .clauseV c =>
    dsimp only [hardAdjDir] at h; subst h
    refine ⟨by simp [hardNbrs], ?_⟩
    simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false, HardVert.brU.injEq]
    have hx := (occIdxOf_occPair φ x).symm
    match h2 : (occPair φ x).2 with
    | ⟨0, _⟩ => left; simpa [h2] using hx
    | ⟨1, _⟩ => right; left; simpa [h2] using hx
    | ⟨2, _⟩ => right; right; simpa [h2] using hx
  | .brUp ⟨xi, xb, xq⟩, .brU ⟨yi, yb, yq⟩ =>
    rcases h with ⟨h1, h2, h3⟩
    dsimp at h1 h2 h3; subst h1; subst h2
    have hlt : xq.val + 1 < occCount φ xi xb := by omega
    have hne : yq.val ≠ 0 := by omega
    have hyq : yq = ⟨xq.val + 1, hlt⟩ := Fin.ext h3.symm
    have hxq : xq = ⟨yq.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact ⟨by simp [hardNbrs, nextOfUp, hlt, hyq], by simp [hardNbrs, prevOfU, hne, hxq]⟩
  | .brUp ⟨xi, xb, xq⟩, .outV i =>
    rcases h with ⟨h1, h2⟩
    dsimp at h1 h2; subst h1
    have hnot : ¬ (xq.val + 1 < occCount φ xi xb) := by omega
    have hr : 0 < occCount φ xi xb := by omega
    have hxq : xq = ⟨occCount φ xi xb - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    refine ⟨by simp [hardNbrs, nextOfUp, hnot], ?_⟩
    cases xb <;> simp [hardNbrs, branchEnd, hr, hxq]
  | .brUp x, .drain y d =>
    dsimp only [hardAdjDir] at h; subst h; cases d <;> simp [hardNbrs]
theorem mem_hardNbrs_iff (φ : Formula) (hvars : 0 < φ.numVars) (u v : HardVert φ) :
    v ∈ hardNbrs φ hvars u ↔ (hardGraph φ hvars).Adj u v := by
  constructor
  · exact mem_hardNbrs_imp_adj φ hvars
  · rintro (h | h)
    · exact (hardAdjDir_imp_mem_hardNbrs φ hvars h).1
    · exact (hardAdjDir_imp_mem_hardNbrs φ hvars h).2
theorem nodup_hardNbrs (φ : Formula) (hvars : 0 < φ.numVars) (u : HardVert φ) :
    (hardNbrs φ hvars u).Nodup := by
  cases u with
  | clauseV c =>
    simp only [hardNbrs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      HardVert.brU.injEq, List.nodup_nil, and_true, not_or, not_false_eq_true]
    exact ⟨⟨fun h => by have := occIdxOf_injective φ c h; simp at this,
            fun h => by have := occIdxOf_injective φ c h; simp at this⟩,
           fun h => by have := occIdxOf_injective φ c h; simp at this⟩
  | inV i => simp [hardNbrs, inPred]; split_ifs <;> simp
  | inLeaf i => simp [hardNbrs]
  | outV i =>
    simp only [hardNbrs, branchEnd, outSucc]
    split_ifs <;> simp
  | outLeaf i => simp [hardNbrs]
  | linkV j => simp [hardNbrs]
  | linkLeaf j d => simp [hardNbrs]
  | backV b => cases b <;> simp [hardNbrs]
  | backLeaf b d => simp [hardNbrs]
  | brS0 i b => simp only [hardNbrs, branchAfterS0]; split_ifs <;> simp
  | brS0Leaf i b d => simp [hardNbrs]
  | brU x =>
    simp only [hardNbrs, prevOfU]
    split_ifs with hq
    · simp
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        HardVert.brUp.injEq, List.nodup_nil, and_true, not_false_eq_true, true_and]
      refine ⟨fun h => ?_, by simp⟩
      have := congrArg (fun z : OccIdx φ => z.2.2.val) h
      dsimp at this; omega
  | brUp x =>
    simp only [hardNbrs, nextOfUp]
    split_ifs with hq
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        HardVert.brU.injEq, List.nodup_nil, and_true, not_false_eq_true, true_and]
      refine ⟨fun h => ?_, by simp⟩
      have := congrArg (fun z : OccIdx φ => z.2.2.val) h
      dsimp at this; omega
    · simp
  | drain x d => simp [hardNbrs]

theorem neighborFinset_hardGraph (φ : Formula) (hvars : 0 < φ.numVars) (u : HardVert φ) :
    (hardGraph φ hvars).neighborFinset u = (hardNbrs φ hvars u).toFinset := by
  ext v
  simp [SimpleGraph.mem_neighborFinset, mem_hardNbrs_iff]

theorem hardDegree_eq (φ : Formula) (hvars : 0 < φ.numVars) (u : HardVert φ) :
    (hardGraph φ hvars).degree u = (hardNbrs φ hvars u).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_hardGraph,
    List.toFinset_card_of_nodup (nodup_hardNbrs φ hvars u)]

/-- Exact degree of every vertex in `hardGraph φ hvars`. -/
theorem hardDegree_clauseV (φ : Formula) (hvars : 0 < φ.numVars) (c : Fin φ.clauses.length) :
    (hardGraph φ hvars).degree (.clauseV c) = 3 := by simp [hardDegree_eq, hardNbrs]

theorem hardDegree_drain (φ : Formula) (hvars : 0 < φ.numVars) (x : OccIdx φ) (d : Bool) :
    (hardGraph φ hvars).degree (.drain x d) = 2 := by simp [hardDegree_eq, hardNbrs]

theorem hardDegree_brU (φ : Formula) (hvars : 0 < φ.numVars) (x : OccIdx φ) :
    (hardGraph φ hvars).degree (.brU x) = 5 := by simp [hardDegree_eq, hardNbrs]

theorem hardDegree_brUp (φ : Formula) (hvars : 0 < φ.numVars) (x : OccIdx φ) :
    (hardGraph φ hvars).degree (.brUp x) = 4 := by simp [hardDegree_eq, hardNbrs]

/-- **Maximum degree bound**: every vertex of `hardGraph φ hvars` has degree at most `5`. -/
theorem hardGraph_degree_le_five (φ : Formula) (hvars : 0 < φ.numVars) :
    ∀ v : HardVert φ, (hardGraph φ hvars).degree v ≤ 5 := by
  intro v
  rw [hardDegree_eq]
  cases v <;> simp [hardNbrs]

/-- The heavy skeleton `H_2 = {v | deg v ≥ 4}` of `hardGraph φ hvars`. -/
def isHeavy {φ : Formula} : HardVert φ → Bool
  | .inV _ | .outV _ | .linkV _ | .backV _ | .brS0 _ _ | .brU _ | .brUp _ => true
  | _ => false

theorem four_le_degree_iff (φ : Formula) (hvars : 0 < φ.numVars) (v : HardVert φ) :
    4 ≤ (hardGraph φ hvars).degree v ↔ isHeavy v = true := by
  rw [hardDegree_eq]
  cases v <;> simp [hardNbrs, isHeavy]

/-- Vertices of `hardGraph φ hvars` with degree at least `2` (all non-leaves). -/
def isNonLeaf {φ : Formula} : HardVert φ → Bool
  | .inLeaf _ | .outLeaf _ | .linkLeaf _ _ | .backLeaf _ _ | .brS0Leaf _ _ _ => false
  | _ => true

theorem two_le_degree_iff (φ : Formula) (hvars : 0 < φ.numVars) (v : HardVert φ) :
    2 ≤ (hardGraph φ hvars).degree v ↔ isNonLeaf v = true := by
  rw [hardDegree_eq]
  cases v <;> simp [hardNbrs, isNonLeaf]

/-- Concrete formula smoke test (`1` variable, `0` clauses): exact cardinality and degree bound. -/
example :
    let φ : Formula := ⟨1, []⟩
    Fintype.card (HardVert φ) = 16 ∧ ∀ v : HardVert φ, (hardGraph φ (by decide)).degree v ≤ 5 :=
  ⟨card_hardVert_eq ⟨1, []⟩ (by decide), hardGraph_degree_le_five ⟨1, []⟩ (by decide)⟩

/-! ## Section 3: Forward Direction (`φ.Satisfiable → CutCoverOddCycle (hardGraph φ hvars) 2`) -/

/-- Membership predicate for the assignment cycle `C_α`. -/
def onCycle (φ : Formula) (α : Fin φ.numVars → Bool) : HardVert φ → Bool
  | .inV _       => true
  | .outV _      => true
  | .linkV _     => true
  | .backV _     => true
  | .brS0 i b    => b == α i
  | .brU x       => x.2.1 == α x.1
  | .brUp x      => x.2.1 == α x.1
  | _            => false

/-- Ordered list of internal vertices along branch `(i, b)`. -/
def branchVerts (φ : Formula) (i : Fin φ.numVars) (b : Bool) : List (HardVert φ) :=
  .brS0 i b :: (List.finRange (occCount φ i b)).flatMap fun q =>
    [.brU ⟨i, b, q⟩, .brUp ⟨i, b, q⟩]

/-- Variable block for `i` along assignment `α`: `inV i`, branch `(i, α i)`, `outV i`,
followed by `linkV i` when `i + 1 < φ.numVars`. -/
def varBlock (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) : List (HardVert φ) :=
  if h : i.val + 1 < φ.numVars then
    .inV i :: (branchVerts φ i (α i) ++ [.outV i, .linkV ⟨i.val, by omega⟩])
  else
    .inV i :: (branchVerts φ i (α i) ++ [.outV i])

/-- Ordered vertex list of the assignment odd cycle `C_α`. -/
def assignCycleList (φ : Formula) (α : Fin φ.numVars → Bool) : List (HardVert φ) :=
  .backV true :: ((List.finRange φ.numVars).flatMap (varBlock φ α) ++ [.backV false])

private theorem length_branchVerts (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    (branchVerts φ i b).length = 2 * occCount φ i b + 1 := by
  unfold branchVerts
  rw [List.length_cons, List.length_flatMap]
  simp [List.length_finRange, Nat.mul_comm]

private theorem length_varBlock_even (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) (h : i.val + 1 < φ.numVars) :
    Even (varBlock φ α i).length := by
  unfold varBlock
  rw [dif_pos h, List.length_cons, List.length_append, length_branchVerts]
  refine ⟨occCount φ i (α i) + 2, ?_⟩
  simp; omega

private theorem length_varBlock_odd (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) (h : ¬ (i.val + 1 < φ.numVars)) :
    Odd (varBlock φ α i).length := by
  unfold varBlock
  rw [dif_neg h, List.length_cons, List.length_append, length_branchVerts]
  refine ⟨occCount φ i (α i) + 1, ?_⟩
  simp; omega

private theorem three_le_length_varBlock (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) : 3 ≤ (varBlock φ α i).length := by
  unfold varBlock
  split_ifs <;> simp [length_branchVerts]

private theorem assignCycleList_length_odd (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    Odd (assignCycleList φ α).length := by
  unfold assignCycleList
  rw [List.length_cons, List.length_append, List.length_singleton, List.length_flatMap]
  have hsum : Odd (((List.finRange φ.numVars).map fun i => (varBlock φ α i).length).sum) := by
    have hsplit :
        ∀ (L : List (Fin φ.numVars)),
          (∀ i ∈ L, i.val + 1 < φ.numVars) → Even ((L.map fun i => (varBlock φ α i).length).sum) := by
      intro L hL
      induction L with
      | nil => exact ⟨0, rfl⟩
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons]
        exact (length_varBlock_even φ α a (hL a (by simp))).add
          (ih fun x hx => hL x (by simp [hx]))
    have hfr : List.finRange φ.numVars =
        ((List.finRange (φ.numVars - 1)).map fun j => (⟨j.val, by omega⟩ : Fin φ.numVars)) ++
        [⟨φ.numVars - 1, by omega⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        simp only [List.getElem_finRange]
        by_cases hlt : k < φ.numVars - 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          have hk' : k = φ.numVars - 1 := by simp at hk1; omega
          simp [hk']
    rw [hfr, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hev := hsplit ((List.finRange (φ.numVars - 1)).map fun j => ⟨j.val, by omega⟩) (by
      intro i hi
      simp only [List.mem_map, List.mem_finRange, true_and] at hi
      rcases hi with ⟨j, rfl⟩
      dsimp; omega)
    have hodd := length_varBlock_odd φ α ⟨φ.numVars - 1, by omega⟩ (by dsimp; omega)
    rcases hev with ⟨a, ha⟩
    rcases hodd with ⟨b, hb⟩
    exact ⟨a + b, by omega⟩
  rcases hsum with ⟨k, hk⟩
  exact ⟨k + 1, by omega⟩

private theorem three_le_assignCycleList_length (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    3 ≤ (assignCycleList φ α).length := by
  unfold assignCycleList
  rw [List.length_cons, List.length_append, List.length_singleton, List.length_flatMap]
  have hmem : (⟨0, hvars⟩ : Fin φ.numVars) ∈ List.finRange φ.numVars := List.mem_finRange _
  have hle : (varBlock φ α ⟨0, hvars⟩).length ≤
      ((List.finRange φ.numVars).map fun i => (varBlock φ α i).length).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hmem)
  have h3 := three_le_length_varBlock φ α ⟨0, hvars⟩
  omega

private theorem mem_branchVerts_iff (φ : Formula) (i : Fin φ.numVars) (b : Bool) (v : HardVert φ) :
    v ∈ branchVerts φ i b ↔
      v = .brS0 i b ∨ (∃ q : Fin (occCount φ i b), v = .brU ⟨i, b, q⟩ ∨ v = .brUp ⟨i, b, q⟩) := by
  unfold branchVerts
  simp [List.mem_flatMap, List.mem_finRange]

private theorem mem_varBlock_iff (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) (v : HardVert φ) :
    v ∈ varBlock φ α i ↔
      v = .inV i ∨ v ∈ branchVerts φ i (α i) ∨ v = .outV i ∨
        (∃ h : i.val + 1 < φ.numVars, v = .linkV ⟨i.val, by omega⟩) := by
  unfold varBlock
  split_ifs with h <;> simp [h]

private theorem mem_assignCycleList_iff (φ : Formula) (α : Fin φ.numVars → Bool)
    (v : HardVert φ) :
    v ∈ assignCycleList φ α ↔ onCycle φ α v = true := by
  unfold assignCycleList
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.not_mem_nil, or_false, mem_varBlock_iff, mem_branchVerts_iff]
  cases v with
  | inV i => simp [onCycle]
  | outV i => simp [onCycle]
  | linkV j =>
    have hjlt := j.isLt
    simp only [onCycle, reduceCtorEq, false_or, or_false, exists_false, HardVert.linkV.injEq,
      iff_true]
    exact ⟨⟨j.val, by omega⟩, ⟨by dsimp; omega, Fin.ext rfl⟩⟩
  | backV b => cases b <;> simp [onCycle]
  | brS0 i b =>
    simp only [onCycle, reduceCtorEq, false_or, or_false, exists_false, HardVert.brS0.injEq,
      beq_iff_eq]
    constructor
    · rintro ⟨i', rfl, rfl⟩; rfl
    · intro hb; exact ⟨i, rfl, hb⟩
  | brU x =>
    rcases x with ⟨xi, xb, xq⟩
    simp only [onCycle, reduceCtorEq, false_or, or_false, exists_false, HardVert.brU.injEq,
      beq_iff_eq]
    constructor
    · rintro ⟨i', q, h⟩
      have h1 : xi = i' := by injection h
      subst h1
      have h2 : xb = α xi := by
        have := congrArg (fun z : OccIdx φ => z.2.1) h; exact this
      exact h2
    · intro hb; subst hb; exact ⟨xi, xq, rfl⟩
  | brUp x =>
    rcases x with ⟨xi, xb, xq⟩
    simp only [onCycle, reduceCtorEq, false_or, or_false, exists_false, HardVert.brUp.injEq,
      beq_iff_eq]
    constructor
    · rintro ⟨i', q, h⟩
      have h1 : xi = i' := by injection h
      subst h1
      have h2 : xb = α xi := by
        have := congrArg (fun z : OccIdx φ => z.2.1) h; exact this
      exact h2
    · intro hb; subst hb; exact ⟨xi, xq, rfl⟩
  | _ => simp [onCycle]

private theorem nodup_branchVerts (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    (branchVerts φ i b).Nodup := by
  unfold branchVerts
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp [List.mem_flatMap]
  · rw [List.nodup_flatMap]
    refine ⟨fun q _ => by simp, ?_⟩
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun q₁ _ q₂ _ hne => ?_
    intro z hz₁ hz₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · exact hne (Fin.ext (congrArg (fun u : OccIdx φ => u.2.2.val) (HardVert.brU.inj h)))
    · cases h
    · cases h
    · exact hne (Fin.ext (congrArg (fun u : OccIdx φ => u.2.2.val) (HardVert.brUp.inj h)))

private theorem nodup_varBlock (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    (varBlock φ α i).Nodup := by
  unfold varBlock
  split_ifs with h
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, nodup_branchVerts φ i (α i), by simp, ?_⟩
    · simp [mem_branchVerts_iff]
    · intro x hx y hy hxy; subst hxy
      rw [mem_branchVerts_iff] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hx with rfl | ⟨_, rfl | rfl⟩ <;> rcases hy with h' | h' <;> simp at h'
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, nodup_branchVerts φ i (α i), by simp, ?_⟩
    · simp [mem_branchVerts_iff]
    · intro x hx y hy hxy; subst hxy
      rw [mem_branchVerts_iff] at hx
      simp only [List.mem_singleton] at hy
      rcases hx with rfl | ⟨_, rfl | rfl⟩ <;> simp at hy

private theorem nodup_assignCycleList (φ : Formula) (α : Fin φ.numVars → Bool) :
    (assignCycleList φ α).Nodup := by
  unfold assignCycleList
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, by simp, ?_⟩
  · simp [List.mem_flatMap, mem_varBlock_iff, mem_branchVerts_iff]
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => nodup_varBlock φ α i, ?_⟩
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
    intro x hx₁ hx₂
    rw [mem_varBlock_iff, mem_branchVerts_iff] at hx₁ hx₂
    rcases hx₁ with rfl | (rfl | ⟨q₁, rfl | rfl⟩) | rfl | ⟨h₁, rfl⟩ <;>
    rcases hx₂ with h | (h | ⟨q₂, h | h⟩) | h | ⟨h₂, h⟩ <;>
      try (simp only [reduceCtorEq] at h)
    · exact hne (HardVert.inV.inj h)
    · exact hne (HardVert.brS0.inj h).1
    · exact hne (by have := congrArg Sigma.fst (HardVert.brU.inj h); exact this)
    · exact hne (by have := congrArg Sigma.fst (HardVert.brUp.inj h); exact this)
    · exact hne (HardVert.outV.inj h)
    · exact hne (Fin.ext (by have := congrArg Fin.val (HardVert.linkV.inj h); exact this))
  · intro x hx y hy hxy; subst hxy
    simp only [List.mem_singleton] at hy; subst hy
    simp [List.mem_flatMap, mem_varBlock_iff, mem_branchVerts_iff] at hx

/-- Generic `IsChain` lemma for concatenating non-empty lists indexed by `Fin n`. -/
private theorem isChain_flatMap_finRange {α : Type*} {R : α → α → Prop} {n : ℕ}
    (B : Fin n → List α)
    (hne : ∀ k : Fin n, B k ≠ [])
    (hch : ∀ k : Fin n, (B k).IsChain R)
    (hlink : ∀ (k : ℕ) (hk : k + 1 < n),
      R ((B ⟨k, by omega⟩).getLast (hne _)) ((B ⟨k + 1, hk⟩).head (hne _))) :
    ((List.finRange n).flatMap B).IsChain R := by
  have haux : ∀ (m : ℕ) (hm : m ≤ n),
      let L := (List.finRange m).flatMap fun k => B ⟨k.val, by omega⟩
      L.IsChain R ∧
      (∀ hm0 : 0 < m, ∃ hL : L ≠ [],
        L.head hL = (B ⟨0, by omega⟩).head (hne _) ∧
        L.getLast hL = (B ⟨m - 1, by omega⟩).getLast (hne _)) := by
    intro m hm
    induction m with
    | zero => exact ⟨by simp, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
    | succ m ih =>
      obtain ⟨hprev_ch, hprev_end⟩ := ih (by omega)
      have hfr : List.finRange (m + 1) =
          ((List.finRange m).map fun k => (⟨k.val, by omega⟩ : Fin (m + 1))) ++ [⟨m, by omega⟩] := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.getElem_finRange]
          by_cases hlt : k < m
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hk' : k = m := by simp at hk1; omega
            simp [hk']
      have hL_eq :
          ((List.finRange (m + 1)).flatMap fun k => B ⟨k.val, by omega⟩) =
          ((List.finRange m).flatMap fun k => B ⟨k.val, by omega⟩) ++ B ⟨m, by omega⟩ := by
        rw [hfr, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      rw [hL_eq]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [List.finRange_zero, List.flatMap_nil, List.nil_append]
        exact ⟨hch ⟨0, by omega⟩, fun _ => ⟨hne _, by simp⟩⟩
      · obtain ⟨hP_ne, hP_head, hP_last⟩ := hprev_end (by omega)
        have hBm_ne := hne ⟨m, by omega⟩
        have hch_all :
            (((List.finRange m).flatMap fun k => B ⟨k.val, by omega⟩) ++ B ⟨m, by omega⟩).IsChain R := by
          rw [List.isChain_append]
          refine ⟨hprev_ch, hch _, fun a ha b hb => ?_⟩
          have ha' : a = ((List.finRange m).flatMap fun k => B ⟨k.val, by omega⟩).getLast hP_ne :=
            Option.some.inj ((List.getLast?_eq_some_getLast hP_ne).symm.trans ha).symm
          have hb' : b = (B ⟨m, by omega⟩).head hBm_ne :=
            Option.some.inj ((List.head?_eq_some_head hBm_ne).symm.trans hb).symm
          rw [ha', hb', hP_last]
          have hidx : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          have hl := hlink (m - 1) (by omega)
          simpa only [hidx] using hl
        refine ⟨hch_all, fun _ => ⟨List.append_ne_nil_of_right_ne_nil _ hBm_ne, ?_, ?_⟩⟩
        · rw [List.head_append_of_ne_nil hP_ne, hP_head]
        · rw [List.getLast_append_of_ne_nil _ hBm_ne]
          simp
  exact (haux n le_rfl).1

private theorem flatMap_finRange_head_last {α : Type*} {n : ℕ} (hn : 0 < n)
    (B : Fin n → List α) (hne : ∀ k : Fin n, B k ≠ []) :
    ∃ hL : ((List.finRange n).flatMap B) ≠ [],
      ((List.finRange n).flatMap B).head hL = (B ⟨0, hn⟩).head (hne _) ∧
      ((List.finRange n).flatMap B).getLast hL = (B ⟨n - 1, by omega⟩).getLast (hne _) := by
  have hfr_head : List.finRange n = ⟨0, hn⟩ :: (List.finRange n).tail := by
    cases h : List.finRange n with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons a t =>
      have ha : a = ⟨0, hn⟩ := by
        have := congrArg (fun l => l[0]?) h; simp [hn] at this; exact this.symm
      subst ha; rfl
  have hfr_last : List.finRange n = (List.finRange n).dropLast ++ [⟨n - 1, by omega⟩] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      by_cases hlt : k < n - 1
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        have hk' : k = n - 1 := by simp at hk1; omega
        simp [hk']
  have hneL : (List.finRange n).flatMap B ≠ [] := by
    rw [hfr_head, List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (hne _) _
  refine ⟨hneL, ?_, ?_⟩
  · apply Option.some.inj
    rw [← List.head?_eq_some_head hneL, hfr_head, List.flatMap_cons,
      List.head?_append_of_ne_nil _ (hne _), List.head?_eq_some_head (hne _)]
  · apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hneL, hfr_last, List.flatMap_append, List.flatMap_singleton,
      List.getLast?_append_of_ne_nil _ (hne _), List.getLast?_eq_some_getLast (hne _)]

private theorem isChain_branchVerts (φ : Formula) (hvars : 0 < φ.numVars)
    (i : Fin φ.numVars) (b : Bool) :
    (branchVerts φ i b).IsChain (hardGraph φ hvars).Adj ∧
    (branchVerts φ i b).head (by simp [branchVerts]) = .brS0 i b ∧
    (branchVerts φ i b).getLast (by simp [branchVerts]) = branchEnd φ i b := by
  unfold branchVerts
  set r := occCount φ i b
  set B : Fin r → List (HardVert φ) := fun q => [.brU ⟨i, b, q⟩, .brUp ⟨i, b, q⟩]
  have hBne : ∀ q : Fin r, B q ≠ [] := fun _ => by simp [B]
  have hBch : ∀ q : Fin r, (B q).IsChain (hardGraph φ hvars).Adj := fun q => by
    simp only [B, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact Or.inl rfl
  have hBlink : ∀ (q : ℕ) (hq : q + 1 < r),
      (hardGraph φ hvars).Adj ((B ⟨q, by omega⟩).getLast (hBne _))
        ((B ⟨q + 1, hq⟩).head (hBne _)) := fun q hq => by
    simp only [B, List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
    exact Or.inl ⟨rfl, rfl, rfl⟩
  have hPch := isChain_flatMap_finRange B hBne hBch hBlink
  by_cases hr : 0 < r
  · obtain ⟨hPne, hPhead, hPlast⟩ := flatMap_finRange_head_last hr B hBne
    have hch : (.brS0 i b :: (List.finRange r).flatMap B).IsChain (hardGraph φ hvars).Adj := by
      rw [List.isChain_cons']
      refine ⟨fun w hw => ?_, hPch⟩
      have hw' : w = ((List.finRange r).flatMap B).head hPne :=
        Option.some.inj ((List.head?_eq_some_head hPne).symm.trans hw).symm
      rw [hw', hPhead]
      simp only [B, List.head_cons]
      exact Or.inl ⟨rfl, rfl, rfl⟩
    refine ⟨hch, rfl, ?_⟩
    rw [List.getLast_cons hPne, hPlast]
    simp only [B, List.getLast_cons_cons, List.getLast_singleton, branchEnd, r, hr, dite_true]
  · have hr0 : occCount φ i b = 0 := by omega
    have hnil : (List.finRange (occCount φ i b)).flatMap
        (fun q => ([HardVert.brU ⟨i, b, q⟩, HardVert.brUp ⟨i, b, q⟩] : List (HardVert φ))) = [] :=
      List.eq_nil_of_length_eq_zero (by simp [hr0])
    refine ⟨?_, rfl, ?_⟩
    · rw [hnil]; exact List.isChain_singleton _
    · rw [hnil, List.getLast_singleton]; simp [branchEnd, hr0]

private theorem isChain_varBlock (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    ∃ hne : varBlock φ α i ≠ [],
      (varBlock φ α i).IsChain (hardGraph φ hvars).Adj ∧
      (varBlock φ α i).head hne = .inV i ∧
      (varBlock φ α i).getLast hne =
        if h : i.val + 1 < φ.numVars then .linkV ⟨i.val, by omega⟩ else .outV i := by
  obtain ⟨hBch, hBhead, hBlast⟩ := isChain_branchVerts φ hvars i (α i)
  have hBne : branchVerts φ i (α i) ≠ [] := by simp [branchVerts]
  have h_end_out : (hardGraph φ hvars).Adj (branchEnd φ i (α i)) (.outV i) := by
    unfold branchEnd; split_ifs with hr
    · exact Or.inl ⟨rfl, by dsimp; omega⟩
    · exact Or.inl ⟨rfl, by omega⟩
  unfold varBlock
  split_ifs with hi
  · refine ⟨by simp, ?_, rfl, by simp⟩
    rw [List.isChain_cons', List.isChain_append]
    refine ⟨fun w hw => ?_, hBch, ?_, fun a ha b hb => ?_⟩
    · have hw' : w = (branchVerts φ i (α i)).head hBne := by
        have hne' := List.append_ne_nil_of_left_ne_nil hBne [.outV i, .linkV ⟨i.val, by omega⟩]
        have := Option.some.inj ((List.head?_eq_some_head hne').symm.trans hw).symm
        rw [this, List.head_append_of_ne_nil hBne]
      rw [hw', hBhead]; exact Or.inl rfl
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact Or.inl rfl
    · have ha' : a = (branchVerts φ i (α i)).getLast hBne :=
        Option.some.inj ((List.getLast?_eq_some_getLast hBne).symm.trans ha).symm
      have hb' : b = .outV i := by simp at hb; exact hb.symm
      rw [ha', hb', hBlast]; exact h_end_out
  · refine ⟨by simp, ?_, rfl, by simp⟩
    rw [List.isChain_cons', List.isChain_append]
    refine ⟨fun w hw => ?_, hBch, List.isChain_singleton _, fun a ha b hb => ?_⟩
    · have hw' : w = (branchVerts φ i (α i)).head hBne := by
        have hne' := List.append_ne_nil_of_left_ne_nil hBne [.outV i]
        have := Option.some.inj ((List.head?_eq_some_head hne').symm.trans hw).symm
        rw [this, List.head_append_of_ne_nil hBne]
      rw [hw', hBhead]; exact Or.inl rfl
    · have ha' : a = (branchVerts φ i (α i)).getLast hBne :=
        Option.some.inj ((List.getLast?_eq_some_getLast hBne).symm.trans ha).symm
      have hb' : b = .outV i := by simp at hb; exact hb.symm
      rw [ha', hb', hBlast]; exact h_end_out

private theorem isChain_assignCycleList (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    ∃ hne : assignCycleList φ α ≠ [],
      (assignCycleList φ α).IsChain (hardGraph φ hvars).Adj ∧
      (hardGraph φ hvars).Adj ((assignCycleList φ α).getLast hne)
        ((assignCycleList φ α).head hne) := by
  have hVBne : ∀ i : Fin φ.numVars, varBlock φ α i ≠ [] :=
    fun i => (isChain_varBlock φ hvars α i).1
  have hVBch : ∀ i : Fin φ.numVars, (varBlock φ α i).IsChain (hardGraph φ hvars).Adj :=
    fun i => (isChain_varBlock φ hvars α i).2.1
  have hVBhead : ∀ i : Fin φ.numVars, (varBlock φ α i).head (hVBne i) = .inV i :=
    fun i => (isChain_varBlock φ hvars α i).2.2.1
  have hVBlast : ∀ i : Fin φ.numVars,
      (varBlock φ α i).getLast (hVBne i) =
        if h : i.val + 1 < φ.numVars then .linkV ⟨i.val, by omega⟩ else .outV i :=
    fun i => (isChain_varBlock φ hvars α i).2.2.2
  have hFch : ((List.finRange φ.numVars).flatMap (varBlock φ α)).IsChain (hardGraph φ hvars).Adj := by
    apply isChain_flatMap_finRange (varBlock φ α) hVBne hVBch
    intro k hk
    rw [hVBlast, dif_pos hk, hVBhead]
    exact Or.inl rfl
  obtain ⟨hFne, hFhead, hFlast⟩ := flatMap_finRange_head_last hvars (varBlock φ α) hVBne
  unfold assignCycleList
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.isChain_cons', List.isChain_append]
    refine ⟨fun w hw => ?_, hFch, List.isChain_singleton _, fun a ha b hb => ?_⟩
    · have hne' := List.append_ne_nil_of_left_ne_nil hFne [.backV false]
      have hw' : w = ((List.finRange φ.numVars).flatMap (varBlock φ α)).head hFne := by
        have := Option.some.inj ((List.head?_eq_some_head hne').symm.trans hw).symm
        rw [this, List.head_append_of_ne_nil hFne]
      rw [hw', hFhead, hVBhead]
      exact Or.inl ⟨rfl, rfl⟩
    · have ha' : a = ((List.finRange φ.numVars).flatMap (varBlock φ α)).getLast hFne :=
        Option.some.inj ((List.getLast?_eq_some_getLast hFne).symm.trans ha).symm
      have hb' : b = .backV false := by simp at hb; exact hb.symm
      rw [ha', hb', hFlast, hVBlast, dif_neg (by dsimp; omega)]
      exact Or.inl ⟨by dsimp; omega, rfl⟩
  · rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (by simp)),
      List.getLast_append_of_ne_nil _ (by simp), List.getLast_singleton, List.head_cons]
    exact Or.inl ⟨rfl, rfl⟩

private theorem onCycle_inPred (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    onCycle φ α (inPred φ i) = true := by
  unfold inPred; split_ifs <;> rfl

private theorem onCycle_outSucc (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    onCycle φ α (outSucc φ i) = true := by
  unfold outSucc; split_ifs <;> rfl

private theorem onCycle_branchEnd (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) (b : Bool) :
    onCycle φ α (branchEnd φ i b) = (b == α i) := by
  unfold branchEnd; split_ifs <;> rfl

private theorem onCycle_branchAfterS0 (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) (b : Bool) (hb : b = α i) :
    onCycle φ α (branchAfterS0 φ i b) = true := by
  unfold branchAfterS0; split_ifs <;> simp [onCycle, hb]

private theorem onCycle_prevOfU (φ : Formula) (α : Fin φ.numVars → Bool)
    (x : OccIdx φ) (hx : x.2.1 = α x.1) :
    onCycle φ α (prevOfU φ x) = true := by
  unfold prevOfU; split_ifs <;> simp [onCycle, hx]

private theorem onCycle_nextOfUp (φ : Formula) (α : Fin φ.numVars → Bool)
    (x : OccIdx φ) (hx : x.2.1 = α x.1) :
    onCycle φ α (nextOfUp φ x) = true := by
  unfold nextOfUp; split_ifs <;> simp [onCycle, hx]

/-- Every vertex on `C_α` has at most `2` neighbors on `C_α` (implies `C_α` is induced). -/
private theorem card_onCycle_nbrs_le_two (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (u : HardVert φ) (hu : onCycle φ α u = true) :
    ((hardNbrs φ hvars u).filter (onCycle φ α)).length ≤ 2 := by
  cases u with
  | inV i =>
    simp only [hardNbrs, List.filter_cons, List.filter_nil, onCycle_inPred]
    cases hα : α i <;> simp [onCycle, hα]
  | outV i =>
    simp only [hardNbrs, List.filter_cons, List.filter_nil, onCycle_branchEnd, onCycle_outSucc]
    cases hα : α i <;> simp [onCycle]
  | linkV j => simp [hardNbrs, onCycle]
  | backV b => cases b <;> simp [hardNbrs, onCycle]
  | brS0 i b =>
    have hb : b = α i := by simpa [onCycle] using hu
    simp only [hardNbrs, List.filter_cons, List.filter_nil, onCycle_branchAfterS0 φ α i b hb]
    simp [onCycle]
  | brU x =>
    have hx : x.2.1 = α x.1 := by simpa [onCycle] using hu
    simp only [hardNbrs, List.filter_cons, List.filter_nil, onCycle_prevOfU φ α x hx]
    simp [onCycle, hx]
  | brUp x =>
    have hx : x.2.1 = α x.1 := by simpa [onCycle] using hu
    simp only [hardNbrs, List.filter_cons, List.filter_nil, onCycle_nextOfUp φ α x hx]
    simp [onCycle, hx]
  | _ => simp [onCycle] at hu

private theorem assignCycleList_step (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (k : Fin (assignCycleList φ α).length) :
    (hardGraph φ hvars).Adj ((assignCycleList φ α)[k])
      ((assignCycleList φ α)[(⟨(k.val + 1) % (assignCycleList φ α).length,
        Nat.mod_lt _ (by have := three_le_assignCycleList_length φ hvars α; omega)⟩ :
        Fin (assignCycleList φ α).length)]) := by
  have hm3 : 3 ≤ (assignCycleList φ α).length := three_le_assignCycleList_length φ hvars α
  obtain ⟨hne, hch, hwrap⟩ := isChain_assignCycleList φ hvars α
  simp only [Fin.getElem_fin]
  by_cases hlt : k.val + 1 < (assignCycleList φ α).length
  · have hmod : (k.val + 1) % (assignCycleList φ α).length = k.val + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod]
    exact (List.isChain_iff_getElem.mp hch) k.val (by omega)
  · have hk : k.val = (assignCycleList φ α).length - 1 := by omega
    have hmod : (k.val + 1) % (assignCycleList φ α).length = 0 := by
      rw [hk, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod]
    have hlast : (assignCycleList φ α)[k.val] = (assignCycleList φ α).getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1
    have hhead : (assignCycleList φ α)[0] = (assignCycleList φ α).head hne :=
      (List.head_eq_getElem hne).symm
    rw [hlast, hhead]; exact hwrap

/-- Inducedness of `assignCycleList φ α` from `card_onCycle_nbrs_le_two`. -/
private theorem assignCycleList_induced (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool)
    (i j : Fin (assignCycleList φ α).length)
    (hij : (hardGraph φ hvars).Adj ((assignCycleList φ α)[i]) ((assignCycleList φ α)[j])) :
    j = ⟨(i.val + 1) % (assignCycleList φ α).length,
          Nat.mod_lt _ (by have := three_le_assignCycleList_length φ hvars α; omega)⟩ ∨
    j = ⟨(i.val + (assignCycleList φ α).length - 1) % (assignCycleList φ α).length,
          Nat.mod_lt _ (by have := three_le_assignCycleList_length φ hvars α; omega)⟩ := by
  have hm3 : 3 ≤ (assignCycleList φ α).length := three_le_assignCycleList_length φ hvars α
  have hnodup : (assignCycleList φ α).Nodup := nodup_assignCycleList φ α
  have hv_inj : Function.Injective (fun k : Fin (assignCycleList φ α).length => (assignCycleList φ α)[k]) :=
    fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  have hstep := assignCycleList_step φ hvars α
  set j₁ : Fin (assignCycleList φ α).length := ⟨(i.val + 1) % (assignCycleList φ α).length, Nat.mod_lt _ (by omega)⟩
  set j₂ : Fin (assignCycleList φ α).length := ⟨(i.val + (assignCycleList φ α).length - 1) % (assignCycleList φ α).length, Nat.mod_lt _ (by omega)⟩
  have hj₁_adj : (hardGraph φ hvars).Adj ((assignCycleList φ α)[i]) ((assignCycleList φ α)[j₁]) := hstep i
  have hj₂_adj : (hardGraph φ hvars).Adj ((assignCycleList φ α)[i]) ((assignCycleList φ α)[j₂]) := by
    have hback : (j₂.val + 1) % (assignCycleList φ α).length = i.val := by
      dsimp [j₂]
      by_cases hi0 : i.val = 0
      · rw [hi0]; simp [Nat.sub_add_cancel (by omega : 1 ≤ (assignCycleList φ α).length)]
      · have h1 : (i.val + (assignCycleList φ α).length - 1) % (assignCycleList φ α).length = i.val - 1 := by
          have hadd : i.val + (assignCycleList φ α).length - 1 = (i.val - 1) + (assignCycleList φ α).length := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
    have hs := hstep j₂
    have heq : (⟨(j₂.val + 1) % (assignCycleList φ α).length, Nat.mod_lt _ (by omega)⟩ :
        Fin (assignCycleList φ α).length) = i := Fin.ext hback
    rw [heq] at hs
    exact hs.symm
  have hj₁₂_ne : j₁ ≠ j₂ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [j₁, j₂] at hval
    by_cases hi0 : i.val = 0
    · rw [hi0] at hval
      simp [Nat.mod_eq_of_lt (by omega : 1 < (assignCycleList φ α).length),
        Nat.mod_eq_of_lt (by omega : (assignCycleList φ α).length - 1 < (assignCycleList φ α).length)] at hval
      omega
    · by_cases him : i.val + 1 = (assignCycleList φ α).length
      · rw [him, Nat.mod_self] at hval
        have h2 : (i.val + (assignCycleList φ α).length - 1) % (assignCycleList φ α).length =
            (assignCycleList φ α).length - 2 := by
          have hadd : i.val + (assignCycleList φ α).length - 1 =
              ((assignCycleList φ α).length - 2) + (assignCycleList φ α).length := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval
        have h2 : (i.val + (assignCycleList φ α).length - 1) % (assignCycleList φ α).length = i.val - 1 := by
          have hadd : i.val + (assignCycleList φ α).length - 1 =
              (i.val - 1) + (assignCycleList φ α).length := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2] at hval; omega
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hne1, hne2⟩
  set S : Finset (HardVert φ) := ((hardNbrs φ hvars ((assignCycleList φ α)[i])).filter (onCycle φ α)).toFinset
  have hcard_le : S.card ≤ 2 := by
    have h1 : S.card ≤ ((hardNbrs φ hvars ((assignCycleList φ α)[i])).filter (onCycle φ α)).length :=
      List.toFinset_card_le _
    have hvi_on : onCycle φ α ((assignCycleList φ α)[i]) = true :=
      (mem_assignCycleList_iff φ α _).mp (List.getElem_mem _)
    exact h1.trans (card_onCycle_nbrs_le_two φ hvars α _ hvi_on)
  have hmem : ∀ k : Fin (assignCycleList φ α).length,
      (hardGraph φ hvars).Adj ((assignCycleList φ α)[i]) ((assignCycleList φ α)[k]) →
      (assignCycleList φ α)[k] ∈ S := fun k hk => by
    simp only [S, List.mem_toFinset, List.mem_filter, mem_hardNbrs_iff]
    exact ⟨hk, (mem_assignCycleList_iff φ α _).mp (List.getElem_mem _)⟩
  have hsub : ({(assignCycleList φ α)[j], (assignCycleList φ α)[j₁], (assignCycleList φ α)[j₂]} :
      Finset (HardVert φ)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hmem j hij
    · exact hmem j₁ hj₁_adj
    · exact hmem j₂ hj₂_adj
  have h3 : ({(assignCycleList φ α)[j], (assignCycleList φ α)[j₁], (assignCycleList φ α)[j₂]} :
      Finset (HardVert φ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact fun h => hj₁₂_ne (hv_inj h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hne1 (hv_inj h), fun h => hne2 (hv_inj h)⟩
  have := Finset.card_le_card hsub
  omega

/-- Every vertex on `C_α` has degree at least `4`. -/
private theorem assignCycleList_heavy (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (k : Fin (assignCycleList φ α).length) :
    4 ≤ (hardGraph φ hvars).degree ((assignCycleList φ α)[k]) := by
  have hon : onCycle φ α ((assignCycleList φ α)[k]) = true :=
    (mem_assignCycleList_iff φ α _).mp (List.getElem_mem _)
  rw [four_le_degree_iff]
  generalize (assignCycleList φ α)[k] = u at hon ⊢
  cases u <;> simp [onCycle, isHeavy] at hon ⊢

/-- Cut orientation for the forward direction: on each ON-branch `K_{2,2}`, direct
`(brU x, drain x false)` to `brU x` and `(brUp x, drain x true)` to `brUp x`. -/
private def satCutToC {φ : Formula} : HardVert φ → HardVert φ → Prop
  | .brU x, .drain y false => x = y
  | .brUp x, .drain y true => x = y
  | _, _ => False

/-- **Forward direction**: if `φ` is satisfiable (with `0 < φ.numVars`), then
`CutCoverOddCycle (hardGraph φ hvars) 2` holds. -/
theorem cutCoverOddCycle_hardGraph_of_satisfiable (φ : Formula) (hvars : 0 < φ.numVars)
    (hsat : φ.Satisfiable) :
    CutCoverOddCycle (hardGraph φ hvars) 2 := by
  obtain ⟨α, hα⟩ := hsat
  classical
  -- Choose one true literal slot per clause
  let witSlot : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hα c)
  have hwit_true : ∀ c : Fin φ.clauses.length,
      α (φ.clauses[c] (witSlot c)).1 = (φ.clauses[c] (witSlot c)).2 :=
    fun c => Classical.choose_spec (hα c)
  let witOcc : Fin φ.clauses.length → OccIdx φ := fun c => occIdxOf φ c (witSlot c)
  have hwit_off : ∀ c : Fin φ.clauses.length, (witOcc c).2.1 ≠ α (witOcc c).1 := by
    intro c
    have hsp := occPair_spec φ (witOcc c)
    rw [show occPair φ (witOcc c) = (c, witSlot c) from occPair_occIdxOf φ c (witSlot c)] at hsp
    dsimp only at hsp
    have ht := hwit_true c
    rw [hsp] at ht
    cases hb : (witOcc c).2.1 <;> simp [hb] at ht <;> simp [ht]
  have hwit_clause : ∀ c : Fin φ.clauses.length, (occPair φ (witOcc c)).1 = c := by
    intro c; simp [witOcc]
  let isWit : OccIdx φ → Bool := fun x => decide (x = witOcc (occPair φ x).1)
  have hisWit_wit : ∀ c, isWit (witOcc c) = true := fun c => by
    simp [isWit, hwit_clause]
  have hisWit_eq : ∀ x, isWit x = true → x = witOcc (occPair φ x).1 := fun x hx => by
    simpa [isWit] using hx
  -- Define the matching involution M on G - C_α
  let mate : HardVert φ → HardVert φ := fun v =>
    match v with
    | .clauseV c => .brU (witOcc c)
    | .brS0 i b => if b = α i then .brS0 i b else .brS0Leaf i b false
    | .brS0Leaf i b d => if b ≠ α i ∧ d = false then .brS0 i b else .brS0Leaf i b d
    | .brU x =>
        if x.2.1 = α x.1 then .brU x
        else if isWit x then .clauseV (occPair φ x).1
        else .drain x false
    | .brUp x =>
        if x.2.1 = α x.1 then .brUp x
        else if isWit x then .drain x false
        else .drain x true
    | .drain x d =>
        if x.2.1 = α x.1 then .drain x d
        else if isWit x then (if d = false then .brUp x else .drain x d)
        else (if d = false then .brU x else .brUp x)
    | other => other
  have hmate_invol : Function.Involutive mate := by
    intro v
    cases v with
    | clauseV c =>
      simp only [mate, hwit_off c, ↓reduceIte, hisWit_wit c, hwit_clause c]
    | brS0 i b =>
      dsimp only [mate]
      by_cases h1 : b = α i <;> simp [h1]
    | brS0Leaf i b d =>
      dsimp only [mate]
      by_cases h1 : b ≠ α i ∧ d = false
      · rcases h1 with ⟨hne, rfl⟩; simp [hne]
      · simp [h1]
    | brU x =>
      dsimp only [mate]
      by_cases h1 : x.2.1 = α x.1
      · simp [h1]
      · by_cases h2 : isWit x = true
        · simp only [h1, h2, ↓reduceIte, ← hisWit_eq x h2]
        · simp [h1, h2]
    | brUp x =>
      dsimp only [mate]
      by_cases h1 : x.2.1 = α x.1
      · simp [h1]
      · by_cases h2 : isWit x = true <;> simp [h1, h2]
    | drain x d =>
      dsimp only [mate]
      cases d <;> by_cases h1 : x.2.1 = α x.1 <;> by_cases h2 : isWit x = true <;> simp [h1, h2]
    | _ => rfl
  let M : Matching (HardVert φ) := ⟨hmate_invol.toPerm mate, hmate_invol⟩
  have hM_val : ∀ u, M.val u = mate u := fun _ => rfl
  have hM_acc : IsAcceptable (hardGraph φ hvars) M := by
    intro u
    rw [hM_val]
    cases u with
    | clauseV c =>
      exact Or.inr (Or.inr (by dsimp [hardAdjDir]; exact hwit_clause c))
    | brS0 i b =>
      dsimp only [mate]
      by_cases h1 : b = α i
      · exact Or.inl (by simp [h1])
      · exact Or.inr (by simp only [h1, ↓reduceIte]; exact Or.inl ⟨rfl, rfl⟩)
    | brS0Leaf i b d =>
      dsimp only [mate]
      by_cases h1 : b ≠ α i ∧ d = false
      · rcases h1 with ⟨hne, rfl⟩
        exact Or.inr (by simp only [hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; exact Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (by simp [h1])
    | brU x =>
      dsimp only [mate]
      by_cases h1 : x.2.1 = α x.1
      · exact Or.inl (by simp [h1])
      · by_cases h2 : isWit x = true
        · exact Or.inr (by simp only [h1, h2, ↓reduceIte]; exact Or.inl rfl)
        · exact Or.inr (by simp only [h1, h2, ↓reduceIte]; exact Or.inl rfl)
    | brUp x =>
      dsimp only [mate]
      by_cases h1 : x.2.1 = α x.1
      · exact Or.inl (by simp [h1])
      · by_cases h2 : isWit x = true
        · exact Or.inr (by simp only [h1, h2, ↓reduceIte]; exact Or.inl rfl)
        · exact Or.inr (by simp only [h1, h2, ↓reduceIte]; exact Or.inl rfl)
    | drain x d =>
      dsimp only [mate]
      cases d <;> by_cases h1 : x.2.1 = α x.1 <;> by_cases h2 : isWit x = true
      · exact Or.inl (by simp [h1])
      · exact Or.inl (by simp [h1])
      · exact Or.inr (by simp only [h1, h2, ↓reduceIte]; exact Or.inr rfl)
      · exact Or.inr (by simp only [h1, h2, ↓reduceIte]; exact Or.inr rfl)
      · exact Or.inl (by simp [h1])
      · exact Or.inl (by simp [h1])
      · exact Or.inl (by simp [h1, h2])
      · exact Or.inr (by simp only [h1, h2, ↓reduceIte]; exact Or.inr rfl)
    | _ => exact Or.inl rfl
  -- Package the cycle C_α
  set L := assignCycleList φ α
  have hm3 : 3 ≤ L.length := three_le_assignCycleList_length φ hvars α
  have hmodd : Odd L.length := assignCycleList_length_odd φ hvars α
  let v : Fin L.length → HardVert φ := fun k => L[k]
  have hv_inj : Function.Injective v := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff (nodup_assignCycleList φ α)).mp hab)
  have hmem_range_iff : ∀ u : HardVert φ, (∃ j : Fin L.length, v j = u) ↔ onCycle φ α u = true := by
    intro u
    rw [← mem_assignCycleList_iff φ α u, List.mem_iff_getElem]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j.val, j.isLt, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
  have hM_disj : ∀ k : Fin L.length, M.val (v k) = v k := by
    intro k
    have hon : onCycle φ α (v k) = true := (hmem_range_iff (v k)).mp ⟨k, rfl⟩
    rw [hM_val]
    cases hv : v k with
    | brS0 i b =>
      rw [hv] at hon; have hb : b = α i := by simpa [onCycle] using hon
      simp [mate, hb]
    | brU x =>
      rw [hv] at hon; have hx : x.2.1 = α x.1 := by simpa [onCycle] using hon
      simp [mate, hx]
    | brUp x =>
      rw [hv] at hon; have hx : x.2.1 = α x.1 := by simpa [onCycle] using hon
      simp [mate, hx]
    | clauseV c => rw [hv] at hon; simp [onCycle] at hon
    | brS0Leaf i b d => rw [hv] at hon; simp [onCycle] at hon
    | drain x d => rw [hv] at hon; simp [onCycle] at hon
    | _ => rfl
  -- Witness CutCoverOddCycle (hardGraph φ hvars) 2
  refine ⟨L.length, hm3, hmodd, v, hv_inj, assignCycleList_step φ hvars α,
    assignCycleList_induced φ hvars α, ?_, M, satCutToC, hM_acc, hM_disj, ?_, ?_⟩
  · intro k
    have h4 := assignCycleList_heavy φ hvars α k
    simpa using h4
  · -- Capacity on C_α: every vertex of C_α has at most 1 outgoing cutToC edge to R_alive
    intro k
    have hcap_ge : 1 ≤ max (2 - 1) ((hardGraph φ hvars).degree (v k) - 2 * 2) :=
      le_max_left _ _
    refine le_trans ?_ hcap_ge
    cases hvk : v k with
    | brU x =>
      have hsub :
          ((hardGraph φ hvars).neighborFinset (.brU x)).filter
            (fun w => (∀ j : Fin L.length, v j ≠ w) ∧ M.val w = w ∧
              2 ≤ (hardGraph φ hvars).degree w ∧ satCutToC (.brU x) w) ⊆
          ({.drain x false} : Finset (HardVert φ)) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_singleton] at hw ⊢
        rcases hw with ⟨_, _, _, _, hcut⟩
        cases w with
        | drain y d =>
          cases d
          · dsimp [satCutToC] at hcut; subst hcut; rfl
          · exact False.elim hcut
        | _ => exact False.elim hcut
      exact (Finset.card_le_card hsub).trans (by simp)
    | brUp x =>
      have hsub :
          ((hardGraph φ hvars).neighborFinset (.brUp x)).filter
            (fun w => (∀ j : Fin L.length, v j ≠ w) ∧ M.val w = w ∧
              2 ≤ (hardGraph φ hvars).degree w ∧ satCutToC (.brUp x) w) ⊆
          ({.drain x true} : Finset (HardVert φ)) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_singleton] at hw ⊢
        rcases hw with ⟨_, _, _, _, hcut⟩
        cases w with
        | drain y d =>
          cases d
          · exact False.elim hcut
          · dsimp [satCutToC] at hcut; subst hcut; rfl
        | _ => exact False.elim hcut
      exact (Finset.card_le_card hsub).trans (by simp)
    | _ =>
      have hempty :
          ((hardGraph φ hvars).neighborFinset (v k)).filter
            (fun w => (∀ j : Fin L.length, v j ≠ w) ∧ M.val w = w ∧
              2 ≤ (hardGraph φ hvars).degree w ∧ satCutToC (v k) w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _
        rintro ⟨_, _, _, hcut⟩
        rw [hvk] at hcut
        exact hcut
      rw [← hvk, hempty]; simp
  · -- Capacity on R_alive: only drain vertices can be unmatched with deg ≥ 2 outside C_α
    intro w hw_notC hw_fix hw_deg2
    have hw_not_on : onCycle φ α w = false := by
      cases h : onCycle φ α w
      · rfl
      · exfalso
        obtain ⟨j, hj⟩ := (hmem_range_iff w).mpr h
        exact hw_notC j hj
    rw [hM_val] at hw_fix
    cases w with
    | clauseV c => simp [mate] at hw_fix
    | inV i => simp [onCycle] at hw_not_on
    | outV i => simp [onCycle] at hw_not_on
    | linkV j => simp [onCycle] at hw_not_on
    | backV b => simp [onCycle] at hw_not_on
    | inLeaf i => rw [two_le_degree_iff] at hw_deg2; simp [isNonLeaf] at hw_deg2
    | outLeaf i => rw [two_le_degree_iff] at hw_deg2; simp [isNonLeaf] at hw_deg2
    | linkLeaf j d => rw [two_le_degree_iff] at hw_deg2; simp [isNonLeaf] at hw_deg2
    | backLeaf b d => rw [two_le_degree_iff] at hw_deg2; simp [isNonLeaf] at hw_deg2
    | brS0Leaf i b d => rw [two_le_degree_iff] at hw_deg2; simp [isNonLeaf] at hw_deg2
    | brS0 i b =>
      exfalso
      have hne : b ≠ α i := by simpa [onCycle] using hw_not_on
      simp [mate, hne] at hw_fix
    | brU x =>
      exfalso
      have hne : x.2.1 ≠ α x.1 := by simpa [onCycle] using hw_not_on
      simp only [mate, hne, ↓reduceIte] at hw_fix
      split_ifs at hw_fix
    | brUp x =>
      exfalso
      have hne : x.2.1 ≠ α x.1 := by simpa [onCycle] using hw_not_on
      simp only [mate, hne, ↓reduceIte] at hw_fix
      split_ifs at hw_fix
    | drain x d =>
      cases d with
      | false =>
        have hsub :
            ((hardGraph φ hvars).neighborFinset (.drain x false)).filter
              (fun u => (∃ j : Fin L.length, v j = u) ∧ ¬ satCutToC u (.drain x false)) ⊆
            ({.brUp x} : Finset (HardVert φ)) := by
          intro u hu
          simp only [Finset.mem_filter, neighborFinset_hardGraph, List.mem_toFinset, hardNbrs,
            List.mem_cons, List.not_mem_nil, or_false, Finset.mem_singleton] at hu ⊢
          rcases hu with ⟨rfl | rfl, _, hnc⟩
          · exact absurd rfl hnc
          · rfl
        exact (Finset.card_le_card hsub).trans (by simp)
      | true =>
        have hsub :
            ((hardGraph φ hvars).neighborFinset (.drain x true)).filter
              (fun u => (∃ j : Fin L.length, v j = u) ∧ ¬ satCutToC u (.drain x true)) ⊆
            ({.brU x} : Finset (HardVert φ)) := by
          intro u hu
          simp only [Finset.mem_filter, neighborFinset_hardGraph, List.mem_toFinset, hardNbrs,
            List.mem_cons, List.not_mem_nil, or_false, Finset.mem_singleton] at hu ⊢
          rcases hu with ⟨rfl | rfl, _, hnc⟩
          · rfl
          · exact absurd rfl hnc
        exact (Finset.card_le_card hsub).trans (by simp)

/-! ## Section 4: Backward Direction (`CutCoverOddCycle (hardGraph φ hvars) 2 → φ.Satisfiable`) -/

/-- Explicit 2-coloring of the heavy skeleton `H_2(G)` whose unique monochromatic edge is
`{backV false, backV true}`. -/
private def skelColor {φ : Formula} : HardVert φ → Bool
  | .inV _    => false
  | .outV _   => false
  | .brS0 _ _ => true
  | .brU _    => false
  | .brUp _   => true
  | .linkV _  => true
  | .backV _  => true
  | _         => false

private theorem skelColor_mono_dir (φ : Formula) (hvars : 0 < φ.numVars)
    {u w : HardVert φ} (hu : isHeavy u = true) (hw : isHeavy w = true)
    (hdir : hardAdjDir φ hvars u w) (hcol : skelColor u = skelColor w) :
    u = .backV false ∧ w = .backV true := by
  cases u <;> cases w <;> simp [isHeavy, hardAdjDir, skelColor] at hu hw hdir hcol ⊢
  exact hdir

private theorem skelColor_mono_adj (φ : Formula) (hvars : 0 < φ.numVars)
    {u w : HardVert φ} (hu : isHeavy u = true) (hw : isHeavy w = true)
    (hadj : (hardGraph φ hvars).Adj u w) (hcol : skelColor u = skelColor w) :
    (u = .backV false ∧ w = .backV true) ∨ (u = .backV true ∧ w = .backV false) := by
  rcases hadj with hdir | hdir
  · exact Or.inl (skelColor_mono_dir φ hvars hu hw hdir hcol)
  · exact Or.inr ((skelColor_mono_dir φ hvars hw hu hdir hcol.symm).symm)

private def cycNext {m : ℕ} (hm : 0 < m) (k : Fin m) : Fin m :=
  ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩

private def cycPrev {m : ℕ} (hm : 0 < m) (k : Fin m) : Fin m :=
  ⟨(k.val + m - 1) % m, Nat.mod_lt _ hm⟩

private theorem cycNext_cycPrev {m : ℕ} (hm : 0 < m) (k : Fin m) :
    cycNext hm (cycPrev hm k) = k := by
  apply Fin.ext
  dsimp only [cycNext, cycPrev]
  by_cases hk0 : k.val = 0
  · rw [hk0]; simp [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  · have h1 : (k.val + m - 1) % m = k.val - 1 := by
      have hadd : k.val + m - 1 = (k.val - 1) + m := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k.isLt]

private theorem cycPrev_cycNext {m : ℕ} (hm : 0 < m) (k : Fin m) :
    cycPrev hm (cycNext hm k) = k := by
  apply Fin.ext
  dsimp only [cycNext, cycPrev]
  by_cases hkm : k.val + 1 = m
  · rw [hkm, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have hlt : k.val + 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hadd : k.val + 1 + m - 1 = k.val + m := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private theorem cycNext_ne_cycPrev {m : ℕ} (hm3 : 3 ≤ m) (k : Fin m) :
    cycNext (by omega) k ≠ cycPrev (by omega) k := by
  intro h
  have hval := congrArg Fin.val h
  dsimp only [cycNext, cycPrev] at hval
  by_cases hk0 : k.val = 0
  · rw [hk0] at hval
    simp [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hval
    omega
  · by_cases hkm : k.val + 1 = m
    · rw [hkm, Nat.mod_self] at hval
      have h2 : (k.val + m - 1) % m = m - 2 := by
        have hadd : k.val + m - 1 = (m - 2) + m := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval
      have h2 : (k.val + m - 1) % m = k.val - 1 := by
        have hadd : k.val + m - 1 = (k.val - 1) + m := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hval; omega

/-- Every odd cycle in `H_2(G)` uses the unique monochromatic edge `{backV false, backV true}`. -/
private theorem oddCycle_uses_backEdge (φ : Formula) (hvars : 0 < φ.numVars)
    {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) {v : Fin m → HardVert φ}
    (hv_adj : ∀ k : Fin m, (hardGraph φ hvars).Adj (v k) (v (cycNext (by omega) k)))
    (hv_heavy : ∀ k : Fin m, isHeavy (v k) = true) :
    ∃ k₀ : Fin m,
      (v k₀ = .backV false ∧ v (cycNext (by omega) k₀) = .backV true) ∨
      (v k₀ = .backV true ∧ v (cycNext (by omega) k₀) = .backV false) := by
  by_contra hno
  push_neg at hno
  have hdiff : ∀ k : Fin m, skelColor (v (cycNext (by omega) k)) = !skelColor (v k) := by
    intro k
    have hne : skelColor (v k) ≠ skelColor (v (cycNext (by omega) k)) := by
      intro heq
      rcases skelColor_mono_adj φ hvars (hv_heavy k) (hv_heavy _) (hv_adj k) heq with h1 | h2
      · exact (hno k).1 h1.1 h1.2
      · exact (hno k).2 h2.1 h2.2
    cases h1 : skelColor (v k) <;> cases h2 : skelColor (v (cycNext (by omega) k)) <;>
      simp_all
  have halt : ∀ t : ℕ,
      skelColor (v ⟨t % m, Nat.mod_lt _ (by omega)⟩) =
        if t % 2 = 0 then skelColor (v ⟨0, by omega⟩) else !skelColor (v ⟨0, by omega⟩) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hidx : (⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          cycNext (by omega) ⟨t % m, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [cycNext]; simp [Nat.add_mod]
      rw [hidx, hdiff, ih]
      by_cases ht : t % 2 = 0
      · have ht1 : (t + 1) % 2 ≠ 0 := by omega
        simp [ht, ht1]
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp [ht, ht1]
  have hAtM := halt m
  have hm_mod : m % m = 0 := Nat.mod_self m
  have hm_odd : m % 2 ≠ 0 := by rcases hodd with ⟨r, rfl⟩; omega
  simp only [hm_mod, hm_odd, ↓reduceIte] at hAtM
  cases hc : skelColor (v ⟨0, by omega⟩) <;> simp [hc] at hAtM

/-- Degree-2 heavy neighbor propagation along any injective cycle in `H_2(G)`. -/
private theorem cycle_deg2_heavy (φ : Formula) (hvars : 0 < φ.numVars)
    {m : ℕ} (hm3 : 3 ≤ m) {v : Fin m → HardVert φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ k : Fin m, (hardGraph φ hvars).Adj (v k) (v (cycNext (by omega) k)))
    (hv_heavy : ∀ k : Fin m, isHeavy (v k) = true)
    {k : Fin m} {a b : HardVert φ}
    (h2 : ∀ w : HardVert φ, (hardGraph φ hvars).Adj (v k) w → isHeavy w = true → w = a ∨ w = b) :
    (v (cycNext (by omega) k) = a ∧ v (cycPrev (by omega) k) = b) ∨
    (v (cycNext (by omega) k) = b ∧ v (cycPrev (by omega) k) = a) := by
  have hne : v (cycNext (by omega) k) ≠ v (cycPrev (by omega) k) :=
    fun h => cycNext_ne_cycPrev hm3 k (hv_inj h)
  have h1 : v (cycNext (by omega) k) = a ∨ v (cycNext (by omega) k) = b :=
    h2 _ (hv_adj k) (hv_heavy _)
  have hprev_adj : (hardGraph φ hvars).Adj (v k) (v (cycPrev (by omega) k)) := by
    have := hv_adj (cycPrev (by omega) k)
    rw [cycNext_cycPrev] at this
    exact this.symm
  have h2' : v (cycPrev (by omega) k) = a ∨ v (cycPrev (by omega) k) = b :=
    h2 _ hprev_adj (hv_heavy _)
  rcases h1 with h1a | h1b <;> rcases h2' with h2a | h2b
  · exact absurd (h1a.trans h2a.symm) hne
  · exact Or.inl ⟨h1a, h2b⟩
  · exact Or.inr ⟨h1b, h2a⟩
  · exact absurd (h1b.trans h2b.symm) hne

private theorem heavy_adj_brS0 (φ : Formula) (hvars : 0 < φ.numVars)
    (i : Fin φ.numVars) (b : Bool) {w : HardVert φ}
    (hadj : (hardGraph φ hvars).Adj (.brS0 i b) w) (hw : isHeavy w = true) :
    w = .inV i ∨ w = branchAfterS0 φ i b := by
  rw [← mem_hardNbrs_iff] at hadj
  simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · simp [isHeavy] at hw
  · simp [isHeavy] at hw
  · exact Or.inr rfl

private theorem heavy_adj_brU (φ : Formula) (hvars : 0 < φ.numVars)
    (x : OccIdx φ) {w : HardVert φ}
    (hadj : (hardGraph φ hvars).Adj (.brU x) w) (hw : isHeavy w = true) :
    w = prevOfU φ x ∨ w = .brUp x := by
  rw [← mem_hardNbrs_iff] at hadj
  simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
  rcases hadj with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [isHeavy] at hw
  · simp [isHeavy] at hw
  · simp [isHeavy] at hw

private theorem heavy_adj_brUp (φ : Formula) (hvars : 0 < φ.numVars)
    (x : OccIdx φ) {w : HardVert φ}
    (hadj : (hardGraph φ hvars).Adj (.brUp x) w) (hw : isHeavy w = true) :
    w = .brU x ∨ w = nextOfUp φ x := by
  rw [← mem_hardNbrs_iff] at hadj
  simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [isHeavy] at hw
  · simp [isHeavy] at hw

/-- If `brS0 i b` lies on an injective cycle `v` in `H_2(G)`, then the ENTIRE branch `(i, b)`
lies on `v`, `inV i` is cycle-adjacent to `brS0 i b`, and `outV i` is cycle-adjacent to
`branchEnd φ i b`. -/
private theorem branch_propagate_of_brS0 (φ : Formula) (hvars : 0 < φ.numVars)
    {m : ℕ} (hm3 : 3 ≤ m) {v : Fin m → HardVert φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ k : Fin m, (hardGraph φ hvars).Adj (v k) (v (cycNext (by omega) k)))
    (hv_heavy : ∀ k : Fin m, isHeavy (v k) = true)
    (i : Fin φ.numVars) (b : Bool) (hs0 : ∃ k : Fin m, v k = .brS0 i b) :
    (∀ q : Fin (occCount φ i b),
      (∃ k : Fin m, v k = .brU ⟨i, b, q⟩) ∧ (∃ k : Fin m, v k = .brUp ⟨i, b, q⟩)) ∧
    (∃ k_in : Fin m, v k_in = .inV i ∧
      (v (cycNext (by omega) k_in) = .brS0 i b ∨ v (cycPrev (by omega) k_in) = .brS0 i b)) ∧
    (∃ k_out : Fin m, v k_out = .outV i ∧
      (v (cycNext (by omega) k_out) = branchEnd φ i b ∨
       v (cycPrev (by omega) k_out) = branchEnd φ i b)) := by
  have hm0 : 0 < m := by omega
  rcases hs0 with ⟨ks, hks⟩
  have h_s0_nbrs := cycle_deg2_heavy φ hvars hm3 hv_inj hv_adj hv_heavy (k := ks)
    (a := .inV i) (b := branchAfterS0 φ i b) (by rw [hks]; exact fun w => heavy_adj_brS0 φ hvars i b)
  have h_in : ∃ k_in : Fin m, v k_in = .inV i ∧
      (v (cycNext hm0 k_in) = .brS0 i b ∨ v (cycPrev hm0 k_in) = .brS0 i b) := by
    rcases h_s0_nbrs with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨cycNext hm0 ks, h1, Or.inr (by rw [cycPrev_cycNext, hks])⟩
    · exact ⟨cycPrev hm0 ks, h2, Or.inl (by rw [cycNext_cycPrev, hks])⟩
  have h_after_adj : ∃ ka : Fin m, v ka = branchAfterS0 φ i b ∧
      (v (cycNext hm0 ka) = .brS0 i b ∨ v (cycPrev hm0 ka) = .brS0 i b) := by
    rcases h_s0_nbrs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨cycPrev hm0 ks, h2, Or.inl (by rw [cycNext_cycPrev, hks])⟩
    · exact ⟨cycNext hm0 ks, h1, Or.inr (by rw [cycPrev_cycNext, hks])⟩
  by_cases hr : 0 < occCount φ i b
  · have hstep_all : ∀ (q : ℕ) (hq : q < occCount φ i b),
        (∃ k : Fin m, v k = .brU ⟨i, b, ⟨q, hq⟩⟩) ∧ (∃ k : Fin m, v k = .brUp ⟨i, b, ⟨q, hq⟩⟩) := by
      intro q
      induction q with
      | zero =>
        intro hq
        have hu : ∃ k : Fin m, v k = .brU ⟨i, b, ⟨0, hq⟩⟩ := by
          rcases h_after_adj with ⟨ka, hka, _⟩
          simp only [branchAfterS0, hr, dite_true] at hka
          exact ⟨ka, hka⟩
        rcases hu with ⟨ku, hku⟩
        have hnbr := cycle_deg2_heavy φ hvars hm3 hv_inj hv_adj hv_heavy (k := ku)
          (a := prevOfU φ ⟨i, b, ⟨0, hq⟩⟩) (b := .brUp ⟨i, b, ⟨0, hq⟩⟩)
          (by rw [hku]; exact fun w => heavy_adj_brU φ hvars _)
        have hup : ∃ k : Fin m, v k = .brUp ⟨i, b, ⟨0, hq⟩⟩ := by
          rcases hnbr with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨cycPrev hm0 ku, h2⟩
          · exact ⟨cycNext hm0 ku, h1⟩
        exact ⟨⟨ku, hku⟩, hup⟩
      | succ q ih =>
        intro hq
        obtain ⟨_, ⟨kup, hkup⟩⟩ := ih (by omega)
        have hnbr1 := cycle_deg2_heavy φ hvars hm3 hv_inj hv_adj hv_heavy (k := kup)
          (a := .brU ⟨i, b, ⟨q, by omega⟩⟩) (b := nextOfUp φ ⟨i, b, ⟨q, by omega⟩⟩)
          (by rw [hkup]; exact fun w => heavy_adj_brUp φ hvars _)
        have hu : ∃ k : Fin m, v k = .brU ⟨i, b, ⟨q + 1, hq⟩⟩ := by
          have hnext : nextOfUp φ ⟨i, b, ⟨q, by omega⟩⟩ = .brU ⟨i, b, ⟨q + 1, hq⟩⟩ := by
            simp [nextOfUp, hq]
          rw [hnext] at hnbr1
          rcases hnbr1 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨cycPrev hm0 kup, h2⟩
          · exact ⟨cycNext hm0 kup, h1⟩
        rcases hu with ⟨ku, hku⟩
        have hnbr2 := cycle_deg2_heavy φ hvars hm3 hv_inj hv_adj hv_heavy (k := ku)
          (a := prevOfU φ ⟨i, b, ⟨q + 1, hq⟩⟩) (b := .brUp ⟨i, b, ⟨q + 1, hq⟩⟩)
          (by rw [hku]; exact fun w => heavy_adj_brU φ hvars _)
        have hup : ∃ k : Fin m, v k = .brUp ⟨i, b, ⟨q + 1, hq⟩⟩ := by
          rcases hnbr2 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨cycPrev hm0 ku, h2⟩
          · exact ⟨cycNext hm0 ku, h1⟩
        exact ⟨⟨ku, hku⟩, hup⟩
    obtain ⟨_, ⟨klast, hklast⟩⟩ := hstep_all (occCount φ i b - 1) (by omega)
    have hnbr_last := cycle_deg2_heavy φ hvars hm3 hv_inj hv_adj hv_heavy (k := klast)
      (a := .brU ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩)
      (b := nextOfUp φ ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩)
      (by rw [hklast]; exact fun w => heavy_adj_brUp φ hvars _)
    have hnext_out : nextOfUp φ ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩ = .outV i := by
      simp only [nextOfUp]; rw [dif_neg (by omega)]
    rw [hnext_out] at hnbr_last
    have hend_eq : branchEnd φ i b = .brUp ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩ := by
      simp [branchEnd, hr]
    have h_out : ∃ k_out : Fin m, v k_out = .outV i ∧
        (v (cycNext hm0 k_out) = branchEnd φ i b ∨ v (cycPrev hm0 k_out) = branchEnd φ i b) := by
      rw [hend_eq]
      rcases hnbr_last with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ⟨cycPrev hm0 klast, h2, Or.inl (by rw [cycNext_cycPrev, hklast])⟩
      · exact ⟨cycNext hm0 klast, h1, Or.inr (by rw [cycPrev_cycNext, hklast])⟩
    exact ⟨fun q => hstep_all q.val q.isLt, h_in, h_out⟩
  · have h_out : ∃ k_out : Fin m, v k_out = .outV i ∧
        (v (cycNext hm0 k_out) = branchEnd φ i b ∨ v (cycPrev hm0 k_out) = branchEnd φ i b) := by
      rcases h_after_adj with ⟨ka, hka, hadj_s0⟩
      simp only [branchAfterS0, hr, dite_false] at hka
      simp only [branchEnd, hr, dite_false]
      exact ⟨ka, hka, hadj_s0⟩
    exact ⟨fun q => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt) hr, h_in, h_out⟩

/-- Cut function separating `backV true` (`true`) from `backV false` (`false`) inside
`H_2(G) - {backV false, backV true}`: every crossing edge enters `brS0 i false` or `brS0 i true`. -/
private def isBefore {φ : Formula} (i : Fin φ.numVars) : HardVert φ → Bool
  | .backV true  => true
  | .inV j       => decide (j.val ≤ i.val)
  | .outV j      => decide (j.val < i.val)
  | .linkV j     => decide (j.val < i.val)
  | .brS0 j _    => decide (j.val < i.val)
  | .brU x       => decide (x.1.val < i.val)
  | .brUp x      => decide (x.1.val < i.val)
  | _            => false

private theorem isBefore_cross_dir (φ : Formula) (hvars : 0 < φ.numVars) (i : Fin φ.numVars)
    {u w : HardVert φ} (hu : isHeavy u = true) (hw : isHeavy w = true)
    (hdir : hardAdjDir φ hvars u w) (hdiff : isBefore i u ≠ isBefore i w)
    (hnoback : ¬ (u = .backV false ∧ w = .backV true)) :
    w = .brS0 i false ∨ w = .brS0 i true := by
  match u, w with
  | .inV j, .brS0 j' b =>
    dsimp only [hardAdjDir] at hdir; subst hdir
    simp only [isBefore] at hdiff
    have hji : j = i := by
      apply Fin.ext
      by_contra hne
      apply hdiff
      by_cases hlt : j.val < i.val
      · have hle : j.val ≤ i.val := by omega
        simp [hlt, hle]
      · have hle : ¬ (j.val ≤ i.val) := by omega
        simp [hlt, hle]
    subst hji
    cases b <;> simp
  | .outV j, .linkV j' =>
    dsimp only [hardAdjDir] at hdir
    simp only [isBefore, hdir] at hdiff; exact absurd rfl hdiff
  | .outV j, .backV b =>
    rcases hdir with ⟨hj, rfl⟩
    have hnot : ¬ (j.val < i.val) := by omega
    simp [isBefore, hnot] at hdiff
  | .linkV j, .inV j' =>
    dsimp only [hardAdjDir] at hdir
    have hiff : (j.val < i.val) ↔ (j'.val ≤ i.val) := by omega
    simp [isBefore, hiff] at hdiff
  | .backV b, .backV b' =>
    rcases hdir with ⟨rfl, rfl⟩; exact absurd ⟨rfl, rfl⟩ hnoback
  | .backV b, .inV j =>
    rcases hdir with ⟨rfl, hj0⟩
    simp [isBefore, hj0] at hdiff
  | .brS0 j b, .outV j' =>
    rcases hdir with ⟨rfl, _⟩; simp [isBefore] at hdiff
  | .brS0 j b, .brU x =>
    rcases hdir with ⟨hx1, _, _⟩; simp [isBefore, hx1] at hdiff
  | .brU x, .brUp y =>
    dsimp only [hardAdjDir] at hdir; subst hdir; simp [isBefore] at hdiff
  | .brUp x, .brU y =>
    rcases hdir with ⟨h1, _, _⟩; simp [isBefore, h1] at hdiff
  | .brUp x, .outV j =>
    rcases hdir with ⟨rfl, _⟩; simp [isBefore] at hdiff
  | .inV _, .inLeaf _ | .outV _, .outLeaf _ | .linkV _, .linkLeaf _ _
  | .backV _, .backLeaf _ _ | .brS0 _ _, .brS0Leaf _ _ _ | .brU _, .drain _ _
  | .brU _, .clauseV _ | .brUp _, .drain _ _ =>
    simp [isHeavy] at hw

private theorem isBefore_cross_adj (φ : Formula) (hvars : 0 < φ.numVars) (i : Fin φ.numVars)
    {u w : HardVert φ} (hu : isHeavy u = true) (hw : isHeavy w = true)
    (hadj : (hardGraph φ hvars).Adj u w) (hdiff : isBefore i u ≠ isBefore i w)
    (hnoback : ¬ ((u = .backV false ∧ w = .backV true) ∨ (u = .backV true ∧ w = .backV false))) :
    u = .brS0 i false ∨ u = .brS0 i true ∨ w = .brS0 i false ∨ w = .brS0 i true := by
  rcases hadj with hdir | hdir
  · have h := isBefore_cross_dir φ hvars i hu hw hdir hdiff (fun h => hnoback (Or.inl h))
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · have h := isBefore_cross_dir φ hvars i hw hu hdir hdiff.symm
      (fun h => hnoback (Or.inr ⟨h.2, h.1⟩))
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Every injective odd cycle in `H_2(G)` enters at least one branch of every variable `i`. -/
private theorem oddCycle_has_some_branch (φ : Formula) (hvars : 0 < φ.numVars)
    {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) {v : Fin m → HardVert φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ k : Fin m, (hardGraph φ hvars).Adj (v k) (v (cycNext (by omega) k)))
    (hv_heavy : ∀ k : Fin m, isHeavy (v k) = true)
    (i : Fin φ.numVars) :
    (∃ k : Fin m, v k = .brS0 i false) ∨ (∃ k : Fin m, v k = .brS0 i true) := by
  have hm0 : 0 < m := by omega
  obtain ⟨k₀, hk₀⟩ := oddCycle_uses_backEdge φ hvars hm3 hodd hv_adj hv_heavy
  -- Walk the other `m - 1` steps around the cycle from `cycNext k₀` to `k₀`
  let step : ℕ → Fin m := fun t => ⟨(k₀.val + 1 + t) % m, Nat.mod_lt _ hm0⟩
  have hstep_succ : ∀ t : ℕ, step (t + 1) = cycNext hm0 (step t) := fun t => by
    apply Fin.ext; dsimp [step, cycNext]; rw [← Nat.add_assoc, Nat.mod_add_mod]
  have hstep_zero : step 0 = cycNext hm0 k₀ := by
    apply Fin.ext; dsimp [step, cycNext]
  have hstep_last : step (m - 1) = k₀ := by
    apply Fin.ext; dsimp [step]
    have hadd : k₀.val + 1 + (m - 1) = k₀.val + m := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
  have hdiff_ends : isBefore i (v (step 0)) ≠ isBefore i (v (step (m - 1))) := by
    rw [hstep_zero, hstep_last]
    rcases hk₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, isBefore]
  -- Some step `t < m - 1` must cross `isBefore i`
  have hex : ∃ t : ℕ, t < m - 1 ∧ isBefore i (v (step t)) ≠ isBefore i (v (step (t + 1))) := by
    by_contra hno
    push_neg at hno
    have hconst : ∀ t : ℕ, t ≤ m - 1 → isBefore i (v (step t)) = isBefore i (v (step 0)) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        rw [← hno t (by omega), ih (by omega)]
    exact hdiff_ends (hconst (m - 1) le_rfl).symm
  obtain ⟨t, ht_lt, ht_diff⟩ := hex
  have ht_ne_k₀ : step t ≠ k₀ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [step] at hval
    have hlt1 : 1 + t < m := by omega
    by_cases hsum : k₀.val + (1 + t) < m
    · rw [Nat.add_assoc, Nat.mod_eq_of_lt hsum] at hval; omega
    · have hsub : k₀.val + 1 + t = (k₀.val + 1 + t - m) + m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hnoback :
      ¬ ((v (step t) = .backV false ∧ v (step (t + 1)) = .backV true) ∨
         (v (step t) = .backV true ∧ v (step (t + 1)) = .backV false)) := by
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rcases hk₀ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ht_ne_k₀ (hv_inj (ha.trans h0.symm))
    · have hst : step t = cycNext hm0 k₀ := hv_inj (ha.trans h1.symm)
      have hst1 : step (t + 1) = k₀ := hv_inj (hb.trans h0.symm)
      rw [hstep_succ, hst] at hst1
      have h2 := congrArg (cycPrev hm0) hst1
      rw [cycPrev_cycNext] at h2
      exact cycNext_ne_cycPrev hm3 k₀ h2
    · have hst : step t = cycNext hm0 k₀ := hv_inj (ha.trans h1.symm)
      have hst1 : step (t + 1) = k₀ := hv_inj (hb.trans h0.symm)
      rw [hstep_succ, hst] at hst1
      have h2 := congrArg (cycPrev hm0) hst1
      rw [cycPrev_cycNext] at h2
      exact cycNext_ne_cycPrev hm3 k₀ h2
    · exact ht_ne_k₀ (hv_inj (ha.trans h0.symm))
  have hadj_t : (hardGraph φ hvars).Adj (v (step t)) (v (step (t + 1))) := by
    rw [hstep_succ]; exact hv_adj (step t)
  rcases isBefore_cross_adj φ hvars i (hv_heavy _) (hv_heavy _) hadj_t ht_diff hnoback with
    h | h | h | h
  · exact Or.inl ⟨step t, h⟩
  · exact Or.inr ⟨step t, h⟩
  · exact Or.inl ⟨step (t + 1), h⟩
  · exact Or.inr ⟨step (t + 1), h⟩

/-- **Backward direction**: `CutCoverOddCycle (hardGraph φ hvars) 2` implies `φ.Satisfiable`. -/
theorem satisfiable_of_cutCoverOddCycle_hardGraph (φ : Formula) (hvars : 0 < φ.numVars)
    (hcc : CutCoverOddCycle (hardGraph φ hvars) 2) :
    φ.Satisfiable := by
  classical
  rcases hcc with ⟨m, hm3, hodd, v, hv_inj, hv_adj, _hv_ind, hv_heavy_deg, M, cutToC, hM_acc,
    hM_disj, hcapC, hcapR⟩
  have hm0 : 0 < m := by omega
  have hv_heavy : ∀ k : Fin m, isHeavy (v k) = true := fun k => by
    rw [← four_le_degree_iff φ hvars]
    simpa using hv_heavy_deg k
  have hv_adj' : ∀ k : Fin m, (hardGraph φ hvars).Adj (v k) (v (cycNext hm0 k)) := hv_adj
  -- Extract truth assignment α from which branches appear on the cycle v
  let α : Fin φ.numVars → Bool := fun i => decide (∃ k : Fin m, v k = .brS0 i true)
  have hbranch_on : ∀ i : Fin φ.numVars, ∃ k : Fin m, v k = .brS0 i (α i) := by
    intro i
    by_cases ht : ∃ k : Fin m, v k = .brS0 i true
    · have hαt : α i = true := by simp [α, ht]
      rw [hαt]; exact ht
    · have hαf : α i = false := by simp [α, ht]
      rw [hαf]
      exact (oddCycle_has_some_branch φ hvars hm3 hodd hv_inj hv_adj' hv_heavy i).resolve_right ht
  refine ⟨α, fun c => ?_⟩
  -- Suppose for contradiction that clause c is falsified by α
  by_contra hfals
  push_neg at hfals
  let x : Fin 3 → OccIdx φ := fun j => occIdxOf φ c j
  have hx_inj : Function.Injective x := occIdxOf_injective φ c
  have hx_on_C : ∀ j : Fin 3,
      (∃ k : Fin m, v k = .brU (x j)) ∧ (∃ k : Fin m, v k = .brUp (x j)) := by
    intro j
    have hsp := occPair_spec φ (x j)
    rw [show occPair φ (x j) = (c, j) from occPair_occIdxOf φ c j] at hsp
    dsimp only at hsp
    have hne : α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 := hfals j
    rw [hsp] at hne
    have hα_eq : (x j).2.1 = α (x j).1 := by
      cases hb : (x j).2.1 <;> simp [hb] at hne <;> simp [hne]
    rcases hxj : x j with ⟨xi, xb, xq⟩
    rw [hxj] at hα_eq
    dsimp only at hα_eq
    subst hα_eq
    exact (branch_propagate_of_brS0 φ hvars hm3 hv_inj hv_adj' hv_heavy
      xi (α xi) (hbranch_on xi)).1 xq
  -- The 6 vertices C_c ⊆ range v and 7 vertices R_c ⊆ R_alive around clause c
  let C_c : Finset (HardVert φ) :=
    {.brU (x 0), .brUp (x 0), .brU (x 1), .brUp (x 1), .brU (x 2), .brUp (x 2)}
  let R_c : Finset (HardVert φ) :=
    {.clauseV c, .drain (x 0) false, .drain (x 0) true,
      .drain (x 1) false, .drain (x 1) true, .drain (x 2) false, .drain (x 2) true}
  have hx01 : x 0 ≠ x 1 := fun h => by have := hx_inj h; simp at this
  have hx02 : x 0 ≠ x 2 := fun h => by have := hx_inj h; simp at this
  have hx12 : x 1 ≠ x 2 := fun h => by have := hx_inj h; simp at this
  have hCc_card : C_c.card = 6 := by simp [C_c, hx01, hx02, hx12]
  have hRc_card : R_c.card = 7 := by simp [R_c, hx01, hx02, hx12]
  have hCc_in_C : ∀ u ∈ C_c, ∃ k : Fin m, v k = u := by
    intro u hu
    simp only [C_c, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hx_on_C 0).1
    · exact (hx_on_C 0).2
    · exact (hx_on_C 1).1
    · exact (hx_on_C 1).2
    · exact (hx_on_C 2).1
    · exact (hx_on_C 2).2
  have hRc_not_C : ∀ w ∈ R_c, ∀ k : Fin m, v k ≠ w := by
    intro w hw k heq
    have hhv := hv_heavy k
    rw [heq] at hhv
    simp only [R_c, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isHeavy] at hhv
  have hRc_deg2 : ∀ w ∈ R_c, 2 ≤ (hardGraph φ hvars).degree w := by
    intro w hw
    rw [two_le_degree_iff]
    simp only [R_c, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hRc_nbrs_in_C : ∀ w ∈ R_c, ∀ u, (hardGraph φ hvars).Adj w u → ∃ k : Fin m, v k = u := by
    intro w hw u hadj
    rw [← mem_hardNbrs_iff] at hadj
    simp only [R_c, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl | rfl
      · exact (hx_on_C 0).1
      · exact (hx_on_C 1).1
      · exact (hx_on_C 2).1
    · simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl; exact (hx_on_C 0).1; exact (hx_on_C 0).2
    · simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl; exact (hx_on_C 0).1; exact (hx_on_C 0).2
    · simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl; exact (hx_on_C 1).1; exact (hx_on_C 1).2
    · simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl; exact (hx_on_C 1).1; exact (hx_on_C 1).2
    · simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl; exact (hx_on_C 2).1; exact (hx_on_C 2).2
    · simp only [hardNbrs, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl; exact (hx_on_C 2).1; exact (hx_on_C 2).2
  have hRc_fixed : ∀ w ∈ R_c, M.val w = w := by
    intro w hw
    rcases hM_acc w with hfix | hadj
    · exact hfix
    · obtain ⟨k, hk⟩ := hRc_nbrs_in_C w hw (M.val w) hadj
      have h1 : w = M.val (M.val w) := (M.property w).symm
      rw [← hk, hM_disj k] at h1
      exact absurd h1.symm (hRc_not_C w hw k)
  -- Double counting: 15 edges between C_c and R_c vs total capacity 6 + 7 = 13
  let edgeInd : HardVert φ → HardVert φ → ℕ :=
    fun u w => if (hardGraph φ hvars).Adj u w then 1 else 0
  let cutCInd : HardVert φ → HardVert φ → ℕ :=
    fun u w => if (hardGraph φ hvars).Adj u w ∧ cutToC u w then 1 else 0
  let cutRInd : HardVert φ → HardVert φ → ℕ :=
    fun u w => if (hardGraph φ hvars).Adj u w ∧ ¬ cutToC u w then 1 else 0
  have hsplit :
      (∑ u ∈ C_c, ∑ w ∈ R_c, edgeInd u w) =
      (∑ u ∈ C_c, ∑ w ∈ R_c, cutCInd u w) + (∑ w ∈ R_c, ∑ u ∈ C_c, cutRInd u w) := by
    rw [Finset.sum_comm (s := R_c) (t := C_c), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [edgeInd, cutCInd, cutRInd]
    by_cases ha : (hardGraph φ hvars).Adj u w <;> by_cases hc : cutToC u w <;> simp [ha, hc]
  -- Lower bound: ∑_{u ∈ C_c} ∑_{w ∈ R_c} edgeInd u w ≥ 15
  have hlb_u : ∀ j : Fin 3, 3 ≤ ∑ w ∈ R_c, edgeInd (.brU (x j)) w := by
    intro j
    have hsub : ({.clauseV c, .drain (x j) false, .drain (x j) true} : Finset (HardVert φ)) ⊆ R_c := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> fin_cases j <;> simp [R_c]
    have h3 : ({.clauseV c, .drain (x j) false, .drain (x j) true} : Finset (HardVert φ)).card = 3 := by
      simp
    calc
      3 = ∑ _w ∈ ({.clauseV c, .drain (x j) false, .drain (x j) true} : Finset (HardVert φ)), 1 := by
        simp [h3]
      _ ≤ ∑ w ∈ ({.clauseV c, .drain (x j) false, .drain (x j) true} : Finset (HardVert φ)),
            edgeInd (.brU (x j)) w := by
        refine Finset.sum_le_sum fun w hw => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        have hadj : (hardGraph φ hvars).Adj (.brU (x j)) w := by
          rcases hw with rfl | rfl | rfl
          · exact Or.inl (by dsimp [hardAdjDir, x]; simp)
          · exact Or.inl rfl
          · exact Or.inl rfl
        simp [edgeInd, hadj]
      _ ≤ ∑ w ∈ R_c, edgeInd (.brU (x j)) w :=
        Finset.sum_le_sum_of_subset hsub
  have hlb_up : ∀ j : Fin 3, 2 ≤ ∑ w ∈ R_c, edgeInd (.brUp (x j)) w := by
    intro j
    have hsub : ({.drain (x j) false, .drain (x j) true} : Finset (HardVert φ)) ⊆ R_c := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> fin_cases j <;> simp [R_c]
    have h2 : ({.drain (x j) false, .drain (x j) true} : Finset (HardVert φ)).card = 2 := by simp
    calc
      2 = ∑ _w ∈ ({.drain (x j) false, .drain (x j) true} : Finset (HardVert φ)), 1 := by simp [h2]
      _ ≤ ∑ w ∈ ({.drain (x j) false, .drain (x j) true} : Finset (HardVert φ)),
            edgeInd (.brUp (x j)) w := by
        refine Finset.sum_le_sum fun w hw => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        have hadj : (hardGraph φ hvars).Adj (.brUp (x j)) w := by
          rcases hw with rfl | rfl <;> exact Or.inl rfl
        simp [edgeInd, hadj]
      _ ≤ ∑ w ∈ R_c, edgeInd (.brUp (x j)) w :=
        Finset.sum_le_sum_of_subset hsub
  have hlb_total : 15 ≤ ∑ u ∈ C_c, ∑ w ∈ R_c, edgeInd u w := by
    let f : HardVert φ → ℕ := fun u => ∑ w ∈ R_c, edgeInd u w
    have hsum_eq :
        (∑ u ∈ C_c, f u) =
        f (.brU (x 0)) + f (.brUp (x 0)) + f (.brU (x 1)) + f (.brUp (x 1)) +
        f (.brU (x 2)) + f (.brUp (x 2)) := by
      simp only [C_c]
      rw [Finset.sum_insert (by simp [hx01, hx02]),
          Finset.sum_insert (by simp [hx01, hx02]),
          Finset.sum_insert (by simp [hx12]),
          Finset.sum_insert (by simp [hx12]),
          Finset.sum_insert (by simp),
          Finset.sum_singleton]
      omega
    change 15 ≤ ∑ u ∈ C_c, f u
    rw [hsum_eq]
    have := hlb_u 0; have := hlb_u 1; have := hlb_u 2
    have := hlb_up 0; have := hlb_up 1; have := hlb_up 2
    dsimp only [f] at *
    omega
  -- Upper bound on C_c side: ≤ 6
  have hub_C : (∑ u ∈ C_c, ∑ w ∈ R_c, cutCInd u w) ≤ 6 := by
    calc
      (∑ u ∈ C_c, ∑ w ∈ R_c, cutCInd u w) ≤ ∑ _u ∈ C_c, 1 := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨k, hk⟩ := hCc_in_C u hu
        have hfilt_eq :
            (∑ w ∈ R_c, cutCInd u w) =
            (R_c.filter fun w => (hardGraph φ hvars).Adj u w ∧ cutToC u w).card := by
          simp [cutCInd, Finset.sum_boole]
        rw [hfilt_eq]
        have hcap := hcapC k
        have hdeg5 := hardGraph_degree_le_five φ hvars (v k)
        have hmax1 : max ((fun _ : HardVert φ => 2) (v k) - 1)
            ((hardGraph φ hvars).degree (v k) - 2 * (fun _ : HardVert φ => 2) (v k)) = 1 := by
          dsimp; omega
        rw [hmax1] at hcap
        refine le_trans (Finset.card_le_card ?_) hcap
        intro w hw
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
        rcases hw with ⟨hwR, hadj, hcut⟩
        rw [hk]
        exact ⟨hadj, hRc_not_C w hwR, hRc_fixed w hwR, hRc_deg2 w hwR, hcut⟩
      _ = 6 := by simp [hCc_card]
  -- Upper bound on R_c side: ≤ 7
  have hub_R : (∑ w ∈ R_c, ∑ u ∈ C_c, cutRInd u w) ≤ 7 := by
    calc
      (∑ w ∈ R_c, ∑ u ∈ C_c, cutRInd u w) ≤ ∑ _w ∈ R_c, 1 := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hfilt_eq :
            (∑ u ∈ C_c, cutRInd u w) =
            (C_c.filter fun u => (hardGraph φ hvars).Adj u w ∧ ¬ cutToC u w).card := by
          simp [cutRInd, Finset.sum_boole]
        rw [hfilt_eq]
        have hcap := hcapR w (hRc_not_C w hw) (hRc_fixed w hw) (hRc_deg2 w hw)
        refine le_trans (Finset.card_le_card ?_) hcap
        intro u hu
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu ⊢
        rcases hu with ⟨huC, hadj, hncut⟩
        exact ⟨hadj.symm, hCc_in_C u huC, hncut⟩
      _ = 7 := by simp [hRc_card]
  omega

/-! ## Section 5: Main Reduction Equivalences -/

/-- **Main NP-Hardness Equivalence (`CutCoverOddCycle` at `k = 2`, `Δ ≤ 5`)**:
for every 3-CNF formula `φ` with `0 < φ.numVars`, the linear-size graph `hardGraph φ hvars`
(on `13 * φ.numVars + 13 * φ.clauses.length + 3` vertices, maximum degree `≤ 5`) satisfies
`CutCoverOddCycle (hardGraph φ hvars) 2 ↔ φ.Satisfiable`. -/
theorem cutCoverOddCycle_hardGraph_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverOddCycle (hardGraph φ hvars) 2 ↔ φ.Satisfiable :=
  ⟨satisfiable_of_cutCoverOddCycle_hardGraph φ hvars,
   cutCoverOddCycle_hardGraph_of_satisfiable φ hvars⟩

/-- **Main coNP-Hardness Equivalence (`WeakConvBound` at `k = 2`, `Δ ≤ 5`)**:
combining `cutCoverOddCycle_hardGraph_iff` with Theorem 13 (`WeakExact.lean`),
`¬ WeakConvBound (hardGraph φ hvars) 2 ↔ φ.Satisfiable`. -/
theorem not_weakConvBound_hardGraph_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (hardGraph φ hvars) 2 ↔ φ.Satisfiable := by
  have hdeg : ∀ v : HardVert φ, (hardGraph φ hvars).degree v < 3 * 2 := fun v => by
    have := hardGraph_degree_le_five φ hvars v; omega
  rw [weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul (by omega) hdeg,
    not_not, cutCoverOddCycle_hardGraph_iff φ hvars]

end Roommates.Convergence.WeakHardness
