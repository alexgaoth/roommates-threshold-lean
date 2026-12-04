import Convergence.WeakHardness

/-!
# A reduction from 3-SAT to `CutCoverOddCycle G k` and to `¬ WeakConvBound G k`, for each `k ≥ 2`

For every fixed `k ≥ 2` and every 3-CNF formula `φ : Formula` with `0 < φ.numVars`, we construct
an explicit simple graph `hardGraphK k φ hvars` on `HardVertK k φ` (its adjacency has a
`DecidableRel` instance; the helper `hardKNbrs` is `noncomputable`) such that:
- `Fintype.card (HardVertK k φ) = (10 * k - 7) * φ.numVars + (12 * k - 11) * φ.clauses.length + (2 * k - 1)`
  (linear in `φ.numVars + φ.clauses.length` for each fixed `k`),
- `∀ v, (hardGraphK k φ hvars).degree v ≤ 2 * k + 1` (hence `< 3 * k`),
- at `k = 2`, `hardGraphK 2 φ hvars` is explicitly graph-isomorphic to `hardGraph φ hvars`
  (`Convergence.WeakHardness`),
- `CutCoverOddCycle (hardGraphK k φ hvars) k ↔ φ.Satisfiable`,
- `¬ WeakConvBound (hardGraphK k φ hvars) k ↔ φ.Satisfiable` (via Theorem 13 of `Convergence.WeakExact`).

What is not in Lean, as in `Convergence.WeakHardness`: 3-SAT is NP-complete; the graph can be
built in time polynomial in `k` and the size of `φ` (Lean proves the vertex count, no bound on
a running time; the size grows with `k`, so this is for a fixed `k`, or for `k` in unary); and
membership (with Theorem 13: only on graphs with each degree below `3 * k`). With these facts
the statements read: for each fixed `k ≥ 2`, `CutCoverOddCycle G k` is NP-hard and
`WeakConvBound G k` is coNP-hard on graphs of maximum degree at most `2 * k + 1`. The file says
nothing on the start from the empty matching.
-/

namespace Roommates.Convergence.WeakHardnessK

open Roommates Roommates.Convergence Roommates.Convergence.WeakThresholds
  Roommates.Convergence.WeakExact
open Roommates.Convergence.WeakHardness
  (occCount OccIdx occPair occPair_mem_litOccs occPair_spec occPair_injective occPair_surjective
   occEquiv occIdxOf occPair_occIdxOf occIdxOf_occPair occIdxOf_injective card_occIdx
   HardVert hardGraph)
open Roommates.Complexity (Formula)

/-! ## Section 1: Vertex Type `HardVertK`, `Fintype`, and Linear Cardinality -/

/-- Vertex set of the generalized reduction graph `hardGraphK k φ hvars`. -/
inductive HardVertK (k : ℕ) (φ : Formula) where
  | clauseV  (c : Fin φ.clauses.length)
  | inV      (i : Fin φ.numVars)
  | inLeaf   (i : Fin φ.numVars) (l : Fin (2 * k - 3))
  | outV     (i : Fin φ.numVars)
  | outLeaf  (i : Fin φ.numVars) (l : Fin (2 * k - 3))
  | linkV    (j : Fin (φ.numVars - 1))
  | linkLeaf (j : Fin (φ.numVars - 1)) (l : Fin (2 * k - 2))
  | backV    (b : Bool)
  | backLeaf (b : Bool) (l : Fin (2 * k - 2))
  | brS0     (i : Fin φ.numVars) (b : Bool)
  | brS0Leaf (i : Fin φ.numVars) (b : Bool) (l : Fin (2 * k - 2))
  | brOcc    (x : OccIdx φ) (t : Fin (2 * k - 2))
  | drain    (x : OccIdx φ) (d : Fin (2 * k - 2))
  deriving DecidableEq

/-- Compact four-part encoding of `HardVertK k φ` for `Fintype` and cardinality. -/
private abbrev HardVertKEnc (k : ℕ) (φ : Formula) : Type :=
  (Fin φ.clauses.length ⊕ (Fin φ.numVars × Bool × (Unit ⊕ Fin (2 * k - 3)))) ⊕
  (((Fin (φ.numVars - 1) ⊕ Bool) × (Unit ⊕ Fin (2 * k - 2))) ⊕
   ((Fin φ.numVars × Bool × (Unit ⊕ Fin (2 * k - 2))) ⊕
    (OccIdx φ × Bool × Fin (2 * k - 2))))

private def encodeVertK {k : ℕ} {φ : Formula} : HardVertK k φ → HardVertKEnc k φ
  | .clauseV c      => .inl (.inl c)
  | .inV i          => .inl (.inr (i, false, .inl ()))
  | .inLeaf i l     => .inl (.inr (i, false, .inr l))
  | .outV i         => .inl (.inr (i, true, .inl ()))
  | .outLeaf i l    => .inl (.inr (i, true, .inr l))
  | .linkV j        => .inr (.inl (.inl j, .inl ()))
  | .linkLeaf j l   => .inr (.inl (.inl j, .inr l))
  | .backV b        => .inr (.inl (.inr b, .inl ()))
  | .backLeaf b l   => .inr (.inl (.inr b, .inr l))
  | .brS0 i b       => .inr (.inr (.inl (i, b, .inl ())))
  | .brS0Leaf i b l => .inr (.inr (.inl (i, b, .inr l)))
  | .brOcc x t      => .inr (.inr (.inr (x, false, t)))
  | .drain x d      => .inr (.inr (.inr (x, true, d)))

private def decodeVertK {k : ℕ} {φ : Formula} : HardVertKEnc k φ → HardVertK k φ
  | .inl (.inl c)                       => .clauseV c
  | .inl (.inr (i, false, .inl ()))     => .inV i
  | .inl (.inr (i, false, .inr l))      => .inLeaf i l
  | .inl (.inr (i, true, .inl ()))      => .outV i
  | .inl (.inr (i, true, .inr l))       => .outLeaf i l
  | .inr (.inl (.inl j, .inl ()))       => .linkV j
  | .inr (.inl (.inl j, .inr l))        => .linkLeaf j l
  | .inr (.inl (.inr b, .inl ()))       => .backV b
  | .inr (.inl (.inr b, .inr l))        => .backLeaf b l
  | .inr (.inr (.inl (i, b, .inl ())))  => .brS0 i b
  | .inr (.inr (.inl (i, b, .inr l)))   => .brS0Leaf i b l
  | .inr (.inr (.inr (x, false, t)))    => .brOcc x t
  | .inr (.inr (.inr (x, true, d)))     => .drain x d

private def hardVertKEquiv (k : ℕ) (φ : Formula) : HardVertK k φ ≃ HardVertKEnc k φ where
  toFun := encodeVertK
  invFun := decodeVertK
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with (c | ⟨i, b, u | l⟩) | (⟨j | b, u | l⟩ | (⟨i, b, u | l⟩ | ⟨x, b, t⟩))
    · rfl
    · cases b <;> cases u <;> rfl
    · cases b <;> rfl
    · cases u; rfl
    · rfl
    · cases u; rfl
    · rfl
    · cases u; rfl
    · rfl
    · cases b <;> rfl

instance instFintypeHardVertK (k : ℕ) (φ : Formula) : Fintype (HardVertK k φ) :=
  Fintype.ofEquiv (HardVertKEnc k φ) (hardVertKEquiv k φ).symm

/-- Exact vertex count of `hardGraphK k φ hvars` for every `k ≥ 2` and `0 < φ.numVars`. -/
theorem card_hardVertK_eq (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (HardVertK k φ) =
      (10 * k - 7) * φ.numVars + (12 * k - 11) * φ.clauses.length + (2 * k - 1) := by
  rw [Fintype.card_congr (hardVertKEquiv k φ)]
  simp only [HardVertKEnc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, card_occIdx]
  have hn : 1 ≤ φ.numVars := hvars
  have hk2 : 4 ≤ 2 * k := by omega
  zify [hn, hk2, show 3 ≤ 2 * k by omega, show 2 ≤ 2 * k by omega,
    show 7 ≤ 10 * k by omega, show 11 ≤ 12 * k by omega, show 1 ≤ 2 * k by omega]
  ring

/-- Linear vertex-count upper bound for each fixed `k ≥ 2`. -/
theorem card_hardGraphK_le (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (HardVertK k φ) ≤ 12 * k * (φ.numVars + φ.clauses.length) := by
  rw [card_hardVertK_eq k hk φ hvars]
  have h1 : (10 * k - 7) * φ.numVars + (2 * k - 1) ≤ 12 * k * φ.numVars := by
    zify [show 7 ≤ 10 * k by omega, show 1 ≤ 2 * k by omega]
    nlinarith
  have h2 : (12 * k - 11) * φ.clauses.length ≤ 12 * k * φ.clauses.length :=
    Nat.mul_le_mul_right _ (by omega)
  calc
    (10 * k - 7) * φ.numVars + (12 * k - 11) * φ.clauses.length + (2 * k - 1)
        = ((10 * k - 7) * φ.numVars + (2 * k - 1)) + (12 * k - 11) * φ.clauses.length := by ring
    _ ≤ 12 * k * φ.numVars + 12 * k * φ.clauses.length := Nat.add_le_add h1 h2
    _ = 12 * k * (φ.numVars + φ.clauses.length) := by ring

/-! ## Section 2: Reduction Graph, Explicit Neighborhoods, Degrees, and `k = 2` Isomorphism -/

/-- Directed adjacency relation of `hardGraphK k φ hvars`; the graph is its symmetric closure. -/
def hardAdjKDir (k : ℕ) (φ : Formula) (_hvars : 0 < φ.numVars) :
    HardVertK k φ → HardVertK k φ → Prop
  | .inV i, .inLeaf i' _          => i = i'
  | .inV i, .brS0 i' _            => i = i'
  | .outV i, .outLeaf i' _        => i = i'
  | .outV i, .linkV j             => i.val = j.val
  | .outV i, .backV b             => i.val + 1 = φ.numVars ∧ b = false
  | .linkV j, .linkLeaf j' _      => j = j'
  | .linkV j, .inV i              => j.val + 1 = i.val
  | .backV b, .backLeaf b' _      => b = b'
  | .backV b, .backV b'           => b = false ∧ b' = true
  | .backV b, .inV i              => b = true ∧ i.val = 0
  | .brS0 i b, .brS0Leaf i' b' _  => i = i' ∧ b = b'
  | .brS0 i b, .outV i'           => i = i' ∧ occCount φ i b = 0
  | .brS0 i b, .brOcc x t         => x.1 = i ∧ x.2.1 = b ∧ x.2.2.val = 0 ∧ t.val = 0
  | .brOcc x t, .brOcc y s        =>
      (x = y ∧ t.val + 1 = s.val) ∨
      (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.val + 1 = y.2.2.val ∧
        t.val + 1 = 2 * k - 2 ∧ s.val = 0)
  | .brOcc x t, .outV i           =>
      x.1 = i ∧ x.2.2.val + 1 = occCount φ x.1 x.2.1 ∧ t.val + 1 = 2 * k - 2
  | .brOcc x _, .drain y _        => x = y
  | .brOcc x t, .clauseV c        => (occPair φ x).1 = c ∧ t.val < k / 2
  | _, _                          => False

instance instDecidableRelHardAdjKDir (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (hardAdjKDir k φ hvars) := by
  intro u v
  cases u <;> cases v <;> dsimp only [hardAdjKDir] <;> infer_instance

theorem hardAdjKDir_irrefl (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars) (u : HardVertK k φ) :
    ¬ hardAdjKDir k φ hvars u u := by
  cases u with
  | brOcc x t => simp [hardAdjKDir]
  | _ => simp [hardAdjKDir]

/-- The 3-SAT reduction graph `G_k(φ)`. For `2 ≤ k` its maximum degree is `≤ 2k + 1 < 3k`
(`hardGraphK_degree_le`). The definition accepts each `k`; the theorems need `2 ≤ k`. -/
def hardGraphK (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars) : SimpleGraph (HardVertK k φ) where
  Adj u v := hardAdjKDir k φ hvars u v ∨ hardAdjKDir k φ hvars v u
  symm _ _ h := h.symm
  loopless u h := h.elim (hardAdjKDir_irrefl k φ hvars u) (hardAdjKDir_irrefl k φ hvars u)

instance instDecidableRelHardGraphK (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars) :
    DecidableRel (hardGraphK k φ hvars).Adj := by
  intro u v
  dsimp only [hardGraphK]
  infer_instance

/-- Ring predecessor of `inV i`. -/
def inPredK (k : ℕ) (φ : Formula) (i : Fin φ.numVars) : HardVertK k φ :=
  if h : i.val = 0 then .backV true else .linkV ⟨i.val - 1, by omega⟩

/-- Ring successor of `outV i`. -/
def outSuccK (k : ℕ) (φ : Formula) (i : Fin φ.numVars) : HardVertK k φ :=
  if h : i.val + 1 < φ.numVars then .linkV ⟨i.val, by omega⟩ else .backV false

/-- Last vertex of branch `(i, b)` adjacent to `outV i`. -/
def branchEndK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (i : Fin φ.numVars) (b : Bool) : HardVertK k φ :=
  if hr : 0 < occCount φ i b then
    .brOcc ⟨i, b, ⟨occCount φ i b - 1, by omega⟩⟩ ⟨2 * k - 3, by omega⟩
  else .brS0 i b

/-- Successor of `brS0 i b` along branch `(i, b)`. -/
def branchAfterS0K (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    HardVertK k φ :=
  if hr : 0 < occCount φ i b then .brOcc ⟨i, b, ⟨0, hr⟩⟩ ⟨0, by omega⟩ else .outV i

/-- Predecessor of `brOcc x t` along its branch. -/
def prevOccK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (x : OccIdx φ) (t : Fin (2 * k - 2)) :
    HardVertK k φ :=
  if ht : 0 < t.val then
    .brOcc x ⟨t.val - 1, by omega⟩
  else if hq : 0 < x.2.2.val then
    .brOcc ⟨x.1, x.2.1, ⟨x.2.2.val - 1, by omega⟩⟩ ⟨2 * k - 3, by omega⟩
  else
    .brS0 x.1 x.2.1

/-- Successor of `brOcc x t` along its branch. -/
def nextOccK (k : ℕ) (φ : Formula) (x : OccIdx φ) (t : Fin (2 * k - 2)) :
    HardVertK k φ :=
  if ht : t.val + 1 < 2 * k - 2 then
    .brOcc x ⟨t.val + 1, ht⟩
  else if hq : x.2.2.val + 1 < occCount φ x.1 x.2.1 then
    .brOcc ⟨x.1, x.2.1, ⟨x.2.2.val + 1, hq⟩⟩ ⟨0, by omega⟩
  else
    .outV x.1

/-- Explicit neighbor finset of each vertex in `hardGraphK k φ hvars`. -/
noncomputable def hardKNbrs (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    HardVertK k φ → Finset (HardVertK k φ)
  | .clauseV c =>
      (Finset.univ ×ˢ Finset.univ).image fun (p : Fin 3 × Fin (k / 2)) =>
        .brOcc (occIdxOf φ c p.1) ⟨p.2.val, by omega⟩
  | .inV i =>
      {inPredK k φ i, .brS0 i false, .brS0 i true} ∪ Finset.univ.image (.inLeaf i)
  | .inLeaf i _ => {.inV i}
  | .outV i =>
      {outSuccK k φ i, branchEndK k hk φ i false, branchEndK k hk φ i true} ∪
        Finset.univ.image (.outLeaf i)
  | .outLeaf i _ => {.outV i}
  | .linkV j =>
      {.outV ⟨j.val, by omega⟩, .inV ⟨j.val + 1, by omega⟩} ∪ Finset.univ.image (.linkLeaf j)
  | .linkLeaf j _ => {.linkV j}
  | .backV b =>
      {if b then .inV ⟨0, hvars⟩ else .outV ⟨φ.numVars - 1, by omega⟩, .backV (!b)} ∪
        Finset.univ.image (.backLeaf b)
  | .backLeaf b _ => {.backV b}
  | .brS0 i b =>
      {.inV i, branchAfterS0K k hk φ i b} ∪ Finset.univ.image (.brS0Leaf i b)
  | .brS0Leaf i b _ => {.brS0 i b}
  | .brOcc x t =>
      let base : Finset (HardVertK k φ) :=
        {prevOccK k hk φ x t, nextOccK k φ x t} ∪ Finset.univ.image (.drain x)
      if t.val < k / 2 then insert (.clauseV (occPair φ x).1) base else base
  | .drain x _ => Finset.univ.image (.brOcc x)

private theorem eq_occIdx_of_parts {φ : Formula} {x y : OccIdx φ}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2.val = y.2.2.val) : x = y := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  dsimp only at h1 h2 h3
  subst h1; subst h2
  have h3' : x3 = y3 := Fin.ext h3
  subst h3'
  rfl

private theorem inPredK_eq_linkV_iff {k : ℕ} {φ : Formula} {i : Fin φ.numVars}
    {j : Fin (φ.numVars - 1)} :
    inPredK k φ i = .linkV j ↔ j.val + 1 = i.val := by
  unfold inPredK
  split_ifs with hi0
  · simp [show j.val + 1 ≠ i.val by omega]
  · exact ⟨fun h => by injection h with h'; have := congrArg Fin.val h'; dsimp at this; omega,
      fun h => congrArg HardVertK.linkV (Fin.ext (by dsimp; omega))⟩

private theorem inPredK_eq_backV_iff {k : ℕ} {φ : Formula} {i : Fin φ.numVars} {b : Bool} :
    inPredK k φ i = .backV b ↔ b = true ∧ i.val = 0 := by
  unfold inPredK
  split_ifs with hi0
  · exact ⟨fun h => by injection h with hb; exact ⟨hb.symm, hi0⟩,
      fun ⟨hb, _⟩ => by subst hb; rfl⟩
  · simp [hi0]

private theorem outSuccK_eq_linkV_iff {k : ℕ} {φ : Formula} {i : Fin φ.numVars}
    {j : Fin (φ.numVars - 1)} :
    outSuccK k φ i = .linkV j ↔ i.val = j.val := by
  unfold outSuccK
  split_ifs with hi
  · exact ⟨fun h => by injection h with h'; exact congrArg Fin.val h',
      fun h => congrArg HardVertK.linkV (Fin.ext h)⟩
  · simp [show i.val ≠ j.val by omega]

private theorem outSuccK_eq_backV_iff {k : ℕ} {φ : Formula} {i : Fin φ.numVars} {b : Bool} :
    outSuccK k φ i = .backV b ↔ i.val + 1 = φ.numVars ∧ b = false := by
  unfold outSuccK
  split_ifs with hi
  · simp [show i.val + 1 ≠ φ.numVars by omega]
  · exact ⟨fun h => by injection h with hb; exact ⟨by omega, hb.symm⟩,
      fun ⟨_, hb⟩ => by subst hb; rfl⟩

private theorem branchEndK_eq_brS0_iff {k : ℕ} {hk : 2 ≤ k} {φ : Formula}
    {i i' : Fin φ.numVars} {b b' : Bool} :
    branchEndK k hk φ i b = .brS0 i' b' ↔ i = i' ∧ b = b' ∧ occCount φ i b = 0 := by
  unfold branchEndK
  split_ifs with hr
  · simp [show occCount φ i b ≠ 0 by omega]
  · constructor
    · intro h; injection h with h1 h2; exact ⟨h1, h2, by omega⟩
    · rintro ⟨rfl, rfl, _⟩; rfl

private theorem branchEndK_eq_brOcc_iff {k : ℕ} {hk : 2 ≤ k} {φ : Formula}
    {i : Fin φ.numVars} {b : Bool} {x : OccIdx φ} {t : Fin (2 * k - 2)} :
    branchEndK k hk φ i b = .brOcc x t ↔
      x.1 = i ∧ x.2.1 = b ∧ x.2.2.val + 1 = occCount φ x.1 x.2.1 ∧ t.val + 1 = 2 * k - 2 := by
  unfold branchEndK
  split_ifs with hr
  · constructor
    · intro h; injection h with hx ht
      subst hx; subst ht
      exact ⟨rfl, rfl, by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨h1, h2, h3, ht⟩
      rcases x with ⟨xi, xb, xq⟩
      dsimp only at h1 h2 h3
      subst h1; subst h2
      congr 1
      · exact eq_occIdx_of_parts rfl rfl (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
  · constructor
    · intro h; cases h
    · rintro ⟨h1, h2, _, _⟩
      rcases x with ⟨xi, xb, xq⟩
      dsimp only at h1 h2
      subst h1; subst h2
      have := xq.isLt; omega

private theorem branchAfterS0K_eq_outV_iff {k : ℕ} {hk : 2 ≤ k} {φ : Formula}
    {i i' : Fin φ.numVars} {b : Bool} :
    branchAfterS0K k hk φ i b = .outV i' ↔ i = i' ∧ occCount φ i b = 0 := by
  unfold branchAfterS0K
  split_ifs with hr
  · simp [show occCount φ i b ≠ 0 by omega]
  · constructor
    · intro h; injection h with h1; exact ⟨h1, by omega⟩
    · rintro ⟨rfl, _⟩; rfl

private theorem branchAfterS0K_eq_brOcc_iff {k : ℕ} {hk : 2 ≤ k} {φ : Formula}
    {i : Fin φ.numVars} {b : Bool} {x : OccIdx φ} {t : Fin (2 * k - 2)} :
    branchAfterS0K k hk φ i b = .brOcc x t ↔
      x.1 = i ∧ x.2.1 = b ∧ x.2.2.val = 0 ∧ t.val = 0 := by
  unfold branchAfterS0K
  split_ifs with hr
  · constructor
    · intro h; injection h with hx ht
      subst hx; subst ht
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3, ht⟩
      congr 1
      · exact eq_occIdx_of_parts h1.symm h2.symm (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
  · constructor
    · intro h; cases h
    · rintro ⟨h1, h2, _, _⟩
      rcases x with ⟨xi, xb, xq⟩
      dsimp only at h1 h2
      subst h1; subst h2
      have := xq.isLt; omega

private theorem prevOccK_eq_brS0_iff {k : ℕ} {hk : 2 ≤ k} {φ : Formula}
    {x : OccIdx φ} {t : Fin (2 * k - 2)} {i : Fin φ.numVars} {b : Bool} :
    prevOccK k hk φ x t = .brS0 i b ↔ x.1 = i ∧ x.2.1 = b ∧ x.2.2.val = 0 ∧ t.val = 0 := by
  unfold prevOccK
  split_ifs with ht hq
  · simp [show t.val ≠ 0 by omega]
  · simp [show x.2.2.val ≠ 0 by omega]
  · constructor
    · intro h; injection h with h1 h2; exact ⟨h1, h2, by omega, by omega⟩
    · rintro ⟨rfl, rfl, _, _⟩; rfl

private theorem prevOccK_eq_brOcc_iff {k : ℕ} {hk : 2 ≤ k} {φ : Formula}
    {x y : OccIdx φ} {t s : Fin (2 * k - 2)} :
    prevOccK k hk φ x t = .brOcc y s ↔
      (y = x ∧ s.val + 1 = t.val) ∨
      (y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ y.2.2.val + 1 = x.2.2.val ∧
        s.val + 1 = 2 * k - 2 ∧ t.val = 0) := by
  unfold prevOccK
  split_ifs with ht hq
  · constructor
    · intro h; injection h with hx hs
      left; exact ⟨hx.symm, by have := congrArg Fin.val hs; dsimp at this; omega⟩
    · rintro (⟨rfl, hst⟩ | ⟨_, _, _, _, ht0⟩)
      · congr 1; exact Fin.ext (by dsimp; omega)
      · omega
  · constructor
    · intro h; injection h with hx hs
      right
      have h1 : y.1 = x.1 := by rw [← hx]
      have h2 : y.2.1 = x.2.1 := by rw [← hx]
      have h3 : y.2.2.val = x.2.2.val - 1 := by rw [← hx]
      have hs' : s.val = 2 * k - 3 := by have := congrArg Fin.val hs; dsimp at this; omega
      exact ⟨h1, h2, by omega, by omega, by omega⟩
    · rintro (⟨rfl, hst⟩ | ⟨h1, h2, h3, hs, _⟩)
      · omega
      · congr 1
        · exact eq_occIdx_of_parts h1.symm h2.symm (by dsimp; omega)
        · exact Fin.ext (by dsimp; omega)
  · simp only [false_iff, not_or]
    constructor
    · rintro ⟨_, hst⟩; omega
    · rintro ⟨_, _, h3, _, _⟩; omega

private theorem nextOccK_eq_outV_iff {k : ℕ} {φ : Formula}
    {x : OccIdx φ} {t : Fin (2 * k - 2)} {i : Fin φ.numVars} :
    nextOccK k φ x t = .outV i ↔
      x.1 = i ∧ x.2.2.val + 1 = occCount φ x.1 x.2.1 ∧ t.val + 1 = 2 * k - 2 := by
  unfold nextOccK
  split_ifs with ht hq
  · simp [show t.val + 1 ≠ 2 * k - 2 by omega]
  · simp [show x.2.2.val + 1 ≠ occCount φ x.1 x.2.1 by omega]
  · constructor
    · intro h; injection h with h1
      exact ⟨h1, by have := x.2.2.isLt; omega, by have := t.isLt; omega⟩
    · rintro ⟨rfl, _, _⟩; rfl

private theorem nextOccK_eq_brOcc_iff {k : ℕ} {φ : Formula}
    {x y : OccIdx φ} {t s : Fin (2 * k - 2)} :
    nextOccK k φ x t = .brOcc y s ↔
      (x = y ∧ t.val + 1 = s.val) ∨
      (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.val + 1 = y.2.2.val ∧
        t.val + 1 = 2 * k - 2 ∧ s.val = 0) := by
  unfold nextOccK
  split_ifs with ht hq
  · constructor
    · intro h; injection h with hx hs
      left; exact ⟨hx, by have := congrArg Fin.val hs; dsimp at this; omega⟩
    · rintro (⟨rfl, hts⟩ | ⟨_, _, _, ht', _⟩)
      · congr 1; exact Fin.ext (by dsimp; omega)
      · omega
  · constructor
    · intro h; injection h with hx hs
      right
      have h1 : x.1 = y.1 := by rw [← hx]
      have h2 : x.2.1 = y.2.1 := by rw [← hx]
      have h3 : x.2.2.val + 1 = y.2.2.val := by rw [← hx]
      have hs' : s.val = 0 := by have := congrArg Fin.val hs; dsimp at this; omega
      exact ⟨h1, h2, h3, by have := t.isLt; omega, hs'⟩
    · rintro (⟨rfl, hts⟩ | ⟨h1, h2, h3, _, hs0⟩)
      · have := s.isLt; omega
      · congr 1
        · exact eq_occIdx_of_parts h1 h2 h3
        · exact Fin.ext (by dsimp; omega)
  · simp only [false_iff, not_or]
    constructor
    · rintro ⟨_, hts⟩; have := s.isLt; omega
    · rintro ⟨h1, h2, h3, _, _⟩
      rcases x with ⟨xi, xb, xq⟩
      rcases y with ⟨yi, yb, yq⟩
      dsimp only at h1 h2 h3 hq
      subst h1; subst h2
      have := yq.isLt; omega

private theorem mem_hardKNbrs_inV {k : ℕ} {hk : 2 ≤ k} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (w : HardVertK k φ) :
    w ∈ hardKNbrs k hk φ hvars (.inV i) ↔ (hardGraphK k φ hvars).Adj (.inV i) w := by
  simp only [hardKNbrs, hardGraphK, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  cases w with
  | inLeaf i' l =>
    have h1 : inPredK k φ i ≠ .inLeaf i' l := by unfold inPredK; split_ifs <;> simp
    simp [hardAdjKDir, h1.symm]
  | linkV j =>
    simp [hardAdjKDir, eq_comm (a := HardVertK.linkV j), inPredK_eq_linkV_iff]
  | backV b =>
    simp [hardAdjKDir, eq_comm (a := HardVertK.backV b), inPredK_eq_backV_iff]
  | brS0 i' b =>
    have h1 : inPredK k φ i ≠ .brS0 i' b := by unfold inPredK; split_ifs <;> simp
    cases b <;> simp [hardAdjKDir, h1.symm, eq_comm]
  | _ =>
    simp only [hardAdjKDir, or_self, reduceCtorEq, or_false, exists_false, iff_false]
    unfold inPredK; split_ifs <;> simp

private theorem mem_hardKNbrs_outV {k : ℕ} {hk : 2 ≤ k} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (w : HardVertK k φ) :
    w ∈ hardKNbrs k hk φ hvars (.outV i) ↔ (hardGraphK k φ hvars).Adj (.outV i) w := by
  simp only [hardKNbrs, hardGraphK, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  cases w with
  | outLeaf i' l =>
    have h0 : outSuccK k φ i ≠ .outLeaf i' l := by unfold outSuccK; split_ifs <;> simp
    have h1 : ∀ b, branchEndK k hk φ i b ≠ .outLeaf i' l := fun _ => by
      unfold branchEndK; split_ifs <;> simp
    simp [hardAdjKDir, h0.symm, (h1 false).symm, (h1 true).symm]
  | linkV j =>
    have h1 : ∀ b, branchEndK k hk φ i b ≠ .linkV j := fun _ => by
      unfold branchEndK; split_ifs <;> simp
    simp [hardAdjKDir, eq_comm (a := HardVertK.linkV j), outSuccK_eq_linkV_iff, h1]
  | backV b =>
    have h1 : ∀ b', branchEndK k hk φ i b' ≠ .backV b := fun _ => by
      unfold branchEndK; split_ifs <;> simp
    simp [hardAdjKDir, eq_comm (a := HardVertK.backV b), outSuccK_eq_backV_iff, h1]
  | brS0 i' b =>
    have h0 : outSuccK k φ i ≠ .brS0 i' b := by unfold outSuccK; split_ifs <;> simp
    simp only [hardAdjKDir, false_or, reduceCtorEq, exists_false, or_false,
      eq_comm (a := HardVertK.brS0 i' b), h0, branchEndK_eq_brS0_iff]
    cases b
    · constructor
      · rintro (⟨rfl, _, h⟩ | ⟨_, h, _⟩)
        · exact ⟨rfl, h⟩
        · exact absurd h (by decide)
      · rintro ⟨rfl, h⟩; left; exact ⟨rfl, rfl, h⟩
    · constructor
      · rintro (⟨_, h, _⟩ | ⟨rfl, _, h⟩)
        · exact absurd h (by decide)
        · exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; right; exact ⟨rfl, rfl, h⟩
  | brOcc x t =>
    have h0 : outSuccK k φ i ≠ .brOcc x t := by unfold outSuccK; split_ifs <;> simp
    simp only [hardAdjKDir, false_or, reduceCtorEq, exists_false, or_false,
      eq_comm (a := HardVertK.brOcc x t), h0, branchEndK_eq_brOcc_iff]
    rcases x with ⟨xi, xb, xq⟩
    cases xb <;> simp
  | _ =>
    simp only [hardAdjKDir, or_self, reduceCtorEq, exists_false, or_false, iff_false]
    unfold outSuccK branchEndK
    rintro (h | h | h) <;> split_ifs at h

private theorem mem_hardKNbrs_brS0 {k : ℕ} {hk : 2 ≤ k} {φ : Formula} {hvars : 0 < φ.numVars}
    (i : Fin φ.numVars) (b : Bool) (w : HardVertK k φ) :
    w ∈ hardKNbrs k hk φ hvars (.brS0 i b) ↔ (hardGraphK k φ hvars).Adj (.brS0 i b) w := by
  simp only [hardKNbrs, hardGraphK, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  cases w with
  | inV i' =>
    have h1 : branchAfterS0K k hk φ i b ≠ .inV i' := by unfold branchAfterS0K; split_ifs <;> simp
    simp [hardAdjKDir, h1.symm, eq_comm]
  | outV i' =>
    simp [hardAdjKDir, eq_comm (a := HardVertK.outV i'), branchAfterS0K_eq_outV_iff]
  | brS0Leaf i' b' l =>
    have h1 : branchAfterS0K k hk φ i b ≠ .brS0Leaf i' b' l := by
      unfold branchAfterS0K; split_ifs <;> simp
    simp [hardAdjKDir, h1.symm]
  | brOcc x t =>
    simp [hardAdjKDir, eq_comm (a := HardVertK.brOcc x t), branchAfterS0K_eq_brOcc_iff]
  | _ =>
    simp only [hardAdjKDir, or_self, reduceCtorEq, false_or, or_false, exists_false, iff_false]
    unfold branchAfterS0K; split_ifs <;> simp

private theorem mem_hardKNbrs_brOcc {k : ℕ} {hk : 2 ≤ k} {φ : Formula} {hvars : 0 < φ.numVars}
    (x : OccIdx φ) (t : Fin (2 * k - 2)) (w : HardVertK k φ) :
    w ∈ hardKNbrs k hk φ hvars (.brOcc x t) ↔ (hardGraphK k φ hvars).Adj (.brOcc x t) w := by
  dsimp only [hardKNbrs]
  have hprev_ne : ∀ (v : HardVertK k φ),
      (∀ i b, v ≠ .brS0 i b) → (∀ y s, v ≠ .brOcc y s) → v ≠ prevOccK k hk φ x t := by
    intro v h1 h2; unfold prevOccK; split_ifs <;> [exact h2 _ _; exact h2 _ _; exact h1 _ _]
  have hnext_ne : ∀ (v : HardVertK k φ),
      (∀ i, v ≠ .outV i) → (∀ y s, v ≠ .brOcc y s) → v ≠ nextOccK k φ x t := by
    intro v h1 h2; unfold nextOccK; split_ifs <;> [exact h2 _ _; exact h2 _ _; exact h1 _]
  cases w with
  | clauseV c =>
    have hp := hprev_ne (.clauseV c) (by simp) (by simp)
    have hn := hnext_ne (.clauseV c) (by simp) (by simp)
    split_ifs with ht <;> simp [hardGraphK, hardAdjKDir, hp, hn, ht, eq_comm]
  | outV i =>
    have hp := hprev_ne (.outV i) (by simp) (by simp)
    split_ifs <;>
      simp [hardGraphK, hardAdjKDir, hp, eq_comm (a := HardVertK.outV i), nextOccK_eq_outV_iff]
  | brS0 i b =>
    have hn := hnext_ne (.brS0 i b) (by simp) (by simp)
    split_ifs <;>
      simp [hardGraphK, hardAdjKDir, hn, eq_comm (a := HardVertK.brS0 i b), prevOccK_eq_brS0_iff]
  | brOcc y s =>
    split_ifs <;>
      (simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, reduceCtorEq, exists_false, false_or, or_false,
        hardGraphK, hardAdjKDir, eq_comm (a := HardVertK.brOcc y s),
        prevOccK_eq_brOcc_iff, nextOccK_eq_brOcc_iff]; exact or_comm)
  | drain y d =>
    have hp := hprev_ne (.drain y d) (by simp) (by simp)
    have hn := hnext_ne (.drain y d) (by simp) (by simp)
    split_ifs <;> simp [hardGraphK, hardAdjKDir, hp, hn]
  | _ =>
    have hp : ∀ i b, prevOccK k hk φ x t ≠ .brS0 i b → True := fun _ _ _ => trivial
    split_ifs <;>
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, reduceCtorEq, exists_false, false_or, or_false, or_self,
        hardGraphK, hardAdjKDir, iff_false, not_or] <;>
      (refine ⟨?_, ?_⟩ <;> [unfold prevOccK; unfold nextOccK] <;> split_ifs <;> simp)

theorem mem_hardKNbrs_iff (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (u w : HardVertK k φ) :
    w ∈ hardKNbrs k hk φ hvars u ↔ (hardGraphK k φ hvars).Adj u w := by
  cases u with
  | clauseV c =>
    cases w <;> simp only [hardKNbrs, hardGraphK, hardAdjKDir, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and, or_false, false_or, reduceCtorEq, exists_false]
    case brOcc x t =>
      constructor
      · rintro ⟨⟨j, s⟩, h⟩
        injection h with hx ht
        have hpair : occPair φ x = (c, j) := by rw [← hx, occPair_occIdxOf]
        exact ⟨by rw [hpair], by rw [← congrArg Fin.val ht]; exact s.isLt⟩
      · rintro ⟨hc, ht⟩
        refine ⟨((occPair φ x).2, ⟨t.val, ht⟩), ?_⟩
        simp only [← hc, occIdxOf_occPair, Fin.eta]
  | inV i => exact mem_hardKNbrs_inV i w
  | inLeaf i l =>
    cases w <;> simp only [hardKNbrs, hardGraphK, hardAdjKDir, Finset.mem_singleton,
      HardVertK.inV.injEq, reduceCtorEq, false_or, or_false]
  | outV i => exact mem_hardKNbrs_outV i w
  | outLeaf i l =>
    cases w <;> simp only [hardKNbrs, hardGraphK, hardAdjKDir, Finset.mem_singleton,
      HardVertK.outV.injEq, reduceCtorEq, false_or, or_false]
  | linkV j =>
    cases w <;> simp only [hardKNbrs, hardGraphK, hardAdjKDir, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
      or_false, false_or, reduceCtorEq, exists_false, HardVertK.inV.injEq, HardVertK.outV.injEq]
    case inV i =>
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        fun h => Fin.ext (by dsimp; omega)⟩
    case outV i =>
      exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    case linkLeaf j' l =>
      exact ⟨fun ⟨_, h⟩ => by injection h, fun h => ⟨l, by subst h; rfl⟩⟩
  | linkLeaf j l =>
    cases w <;> simp only [hardKNbrs, hardGraphK, hardAdjKDir, Finset.mem_singleton,
      HardVertK.linkV.injEq, reduceCtorEq, false_or, or_false]
  | backV b =>
    cases b <;> cases w <;> simp only [hardKNbrs, hardGraphK, hardAdjKDir, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true,
      or_false, false_or, reduceCtorEq, exists_false, and_false, and_true, true_and,
      HardVertK.inV.injEq, HardVertK.outV.injEq, HardVertK.backV.injEq, HardVertK.backLeaf.injEq]
    case false.inV i => simp
    case false.outV i =>
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        fun h => Fin.ext (by dsimp; omega)⟩

    case false.backLeaf b' l => exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨l, h, rfl⟩⟩
    case true.inV i => simp [Fin.ext_iff]
    case true.backV b' => simp
    case true.backLeaf b' l => exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨l, h, rfl⟩⟩
  | backLeaf b l =>
    cases w <;> simp only [hardKNbrs, hardGraphK, hardAdjKDir, Finset.mem_singleton,
      HardVertK.backV.injEq, reduceCtorEq, false_or, or_false]
  | brS0 i b => exact mem_hardKNbrs_brS0 i b w
  | brS0Leaf i b l =>
    cases w <;> simp only [hardKNbrs, hardGraphK, hardAdjKDir, Finset.mem_singleton,
      HardVertK.brS0.injEq, reduceCtorEq, false_or, or_false]
  | brOcc x t => exact mem_hardKNbrs_brOcc x t w
  | drain x d =>
    cases w <;> simp only [hardKNbrs, hardGraphK, hardAdjKDir, Finset.mem_image, Finset.mem_univ,
      true_and, HardVertK.brOcc.injEq, reduceCtorEq, exists_false, false_or, or_false]
    case brOcc y s =>
      exact ⟨fun ⟨_, hx, _⟩ => hx.symm, fun hx => ⟨s, hx.symm, rfl⟩⟩

theorem neighborFinset_hardGraphK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (u : HardVertK k φ) :
    (hardGraphK k φ hvars).neighborFinset u = hardKNbrs k hk φ hvars u := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, mem_hardKNbrs_iff]

private theorem prevOccK_ne_nextOccK {k : ℕ} {hk : 2 ≤ k} {φ : Formula}
    (x : OccIdx φ) (t : Fin (2 * k - 2)) :
    prevOccK k hk φ x t ≠ nextOccK k φ x t := by
  unfold prevOccK nextOccK
  split_ifs with ht1 ht2 hq1 hq2 hq3 hq4
  · intro h; injection h with _ hfin; have := congrArg Fin.val hfin; dsimp at this; omega
  · intro h; injection h with hx _; have := congrArg (fun z : OccIdx φ => z.2.2.val) hx; dsimp at this; omega
  · simp
  · intro h; injection h with hx _; have := congrArg (fun z : OccIdx φ => z.2.2.val) hx; dsimp at this; omega
  · intro h; injection h with hx _; have := congrArg (fun z : OccIdx φ => z.2.2.val) hx; dsimp at this; omega
  · simp
  · simp
  · simp
  · simp

private theorem card_pair_union_image {α β : Type*} [DecidableEq α] [Fintype β]
    {a b : α} {f : β → α} (hab : a ≠ b) (hf : Function.Injective f)
    (ha : ∀ x, f x ≠ a) (hb : ∀ x, f x ≠ b) :
    (({a, b} : Finset α) ∪ Finset.univ.image f).card = 2 + Fintype.card β := by
  rw [Finset.card_union_of_disjoint, Finset.card_pair hab, Finset.card_image_of_injective _ hf,
    Finset.card_univ]
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv2
  rcases hv2 with ⟨x, rfl⟩
  rcases hv1 with h | h
  · exact ha x h
  · exact hb x h

private theorem card_triple_union_image {α β : Type*} [DecidableEq α] [Fintype β]
    {a b c : α} {f : β → α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : Function.Injective f)
    (ha : ∀ x, f x ≠ a) (hb : ∀ x, f x ≠ b) (hc : ∀ x, f x ≠ c) :
    (({a, b, c} : Finset α) ∪ Finset.univ.image f).card = 3 + Fintype.card β := by
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hf, Finset.card_univ]
  · rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv2
    rcases hv2 with ⟨x, rfl⟩
    rcases hv1 with h | h | h
    · exact ha x h
    · exact hb x h
    · exact hc x h

theorem hardKDegree_eq (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (u : HardVertK k φ) :
    (hardGraphK k φ hvars).degree u = (hardKNbrs k hk φ hvars u).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_hardGraphK k hk φ hvars u]

theorem hardKDegree_clauseV (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (c : Fin φ.clauses.length) :
    (hardGraphK k φ hvars).degree (.clauseV c) = 3 * (k / 2) := by
  rw [hardKDegree_eq k hk φ hvars, hardKNbrs]
  rw [Finset.card_image_of_injective]
  · simp
  · intro p₁ p₂ h
    injection h with hx ht
    exact Prod.ext (occIdxOf_injective φ c hx) (Fin.ext (by simpa using congrArg Fin.val ht))

theorem hardKDegree_inV (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (i : Fin φ.numVars) :
    (hardGraphK k φ hvars).degree (.inV i) = 2 * k := by
  rw [hardKDegree_eq k hk φ hvars, hardKNbrs]
  have h1 : inPredK k φ i ≠ .brS0 i false := by unfold inPredK; split_ifs <;> simp
  have h2 : inPredK k φ i ≠ .brS0 i true := by unfold inPredK; split_ifs <;> simp
  have h3 : ∀ l, HardVertK.inLeaf (k := k) i l ≠ inPredK k φ i := fun _ => by
    unfold inPredK; split_ifs <;> simp
  rw [card_triple_union_image h1 h2 (by simp) (fun _ _ h => by injection h) h3 (by simp) (by simp),
    Fintype.card_fin]
  omega

theorem hardKDegree_outV (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (i : Fin φ.numVars) :
    (hardGraphK k φ hvars).degree (.outV i) = 2 * k := by
  rw [hardKDegree_eq k hk φ hvars, hardKNbrs]
  have h1 : ∀ b, outSuccK k φ i ≠ branchEndK k hk φ i b := fun _ => by
    unfold outSuccK branchEndK; split_ifs <;> simp
  have hbc : branchEndK k hk φ i false ≠ branchEndK k hk φ i true := by
    unfold branchEndK; split_ifs <;> simp
  have h3 : ∀ l, HardVertK.outLeaf (k := k) i l ≠ outSuccK k φ i := fun _ => by
    unfold outSuccK; split_ifs <;> simp
  have h4 : ∀ b l, HardVertK.outLeaf (k := k) i l ≠ branchEndK k hk φ i b := fun _ _ => by
    unfold branchEndK; split_ifs <;> simp
  rw [card_triple_union_image (h1 false) (h1 true) hbc (fun _ _ h => by injection h) h3
    (h4 false) (h4 true), Fintype.card_fin]
  omega

theorem hardKDegree_linkV (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (j : Fin (φ.numVars - 1)) :
    (hardGraphK k φ hvars).degree (.linkV j) = 2 * k := by
  rw [hardKDegree_eq k hk φ hvars, hardKNbrs]
  rw [card_pair_union_image (by simp) (fun _ _ h => by injection h) (by simp) (by simp),
    Fintype.card_fin]
  omega

theorem hardKDegree_backV (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (b : Bool) :
    (hardGraphK k φ hvars).degree (.backV b) = 2 * k := by
  rw [hardKDegree_eq k hk φ hvars, hardKNbrs]
  have hab : (if b then HardVertK.inV (k := k) ⟨0, hvars⟩ else .outV ⟨φ.numVars - 1, by omega⟩) ≠
      .backV (!b) := by cases b <;> simp
  have ha : ∀ l, HardVertK.backLeaf (k := k) b l ≠
      (if b then .inV ⟨0, hvars⟩ else .outV ⟨φ.numVars - 1, by omega⟩) := fun _ => by
    cases b <;> simp
  rw [card_pair_union_image hab (fun _ _ h => by injection h) ha (by simp), Fintype.card_fin]
  omega

theorem hardKDegree_brS0 (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (i : Fin φ.numVars) (b : Bool) :
    (hardGraphK k φ hvars).degree (.brS0 i b) = 2 * k := by
  rw [hardKDegree_eq k hk φ hvars, hardKNbrs]
  have hab : HardVertK.inV (k := k) i ≠ branchAfterS0K k hk φ i b := by
    unfold branchAfterS0K; split_ifs <;> simp
  have hb : ∀ l, HardVertK.brS0Leaf (k := k) i b l ≠ branchAfterS0K k hk φ i b := fun _ => by
    unfold branchAfterS0K; split_ifs <;> simp
  rw [card_pair_union_image hab (fun _ _ h => by injection h) (by simp) hb, Fintype.card_fin]
  omega

theorem hardKDegree_brOcc (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (x : OccIdx φ) (t : Fin (2 * k - 2)) :
    (hardGraphK k φ hvars).degree (.brOcc x t) = if t.val < k / 2 then 2 * k + 1 else 2 * k := by
  rw [hardKDegree_eq k hk φ hvars, hardKNbrs]
  have ha : ∀ d, HardVertK.drain (k := k) x d ≠ prevOccK k hk φ x t := fun _ => by
    unfold prevOccK; split_ifs <;> simp
  have hb : ∀ d, HardVertK.drain (k := k) x d ≠ nextOccK k φ x t := fun _ => by
    unfold nextOccK; split_ifs <;> simp
  have hbase : ({prevOccK k hk φ x t, nextOccK k φ x t} ∪ Finset.univ.image (.drain x)).card =
      2 * k := by
    rw [card_pair_union_image (prevOccK_ne_nextOccK x t) (fun _ _ h => by injection h) ha hb,
      Fintype.card_fin]
    omega
  split_ifs with ht
  · rw [Finset.card_insert_of_notMem, hbase]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · unfold prevOccK; split_ifs <;> simp
    · unfold nextOccK; split_ifs <;> simp
  · exact hbase

theorem hardKDegree_drain (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (x : OccIdx φ) (d : Fin (2 * k - 2)) :
    (hardGraphK k φ hvars).degree (.drain x d) = 2 * k - 2 := by
  rw [hardKDegree_eq k hk φ hvars, hardKNbrs]
  rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ,
    Fintype.card_fin]

theorem hardKDegree_leaf (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    (∀ i l, (hardGraphK k φ hvars).degree (.inLeaf i l) = 1) ∧
    (∀ i l, (hardGraphK k φ hvars).degree (.outLeaf i l) = 1) ∧
    (∀ j l, (hardGraphK k φ hvars).degree (.linkLeaf j l) = 1) ∧
    (∀ b l, (hardGraphK k φ hvars).degree (.backLeaf b l) = 1) ∧
    (∀ i b l, (hardGraphK k φ hvars).degree (.brS0Leaf i b l) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [hardKDegree_eq k hk φ hvars, hardKNbrs]

/-- Every vertex of `hardGraphK k φ hvars` has degree at most `2 * k + 1`. -/
theorem hardGraphK_degree_le (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (v : HardVertK k φ) :
    (hardGraphK k φ hvars).degree v ≤ 2 * k + 1 := by
  have hl := hardKDegree_leaf k hk φ hvars
  cases v with
  | clauseV c => rw [hardKDegree_clauseV k hk φ hvars]; omega
  | inV i => rw [hardKDegree_inV k hk φ hvars]; omega
  | inLeaf i l => rw [hl.1]; omega
  | outV i => rw [hardKDegree_outV k hk φ hvars]; omega
  | outLeaf i l => rw [hl.2.1]; omega
  | linkV j => rw [hardKDegree_linkV k hk φ hvars]; omega
  | linkLeaf j l => rw [hl.2.2.1]; omega
  | backV b => rw [hardKDegree_backV k hk φ hvars]; omega
  | backLeaf b l => rw [hl.2.2.2.1]; omega
  | brS0 i b => rw [hardKDegree_brS0 k hk φ hvars]; omega
  | brS0Leaf i b l => rw [hl.2.2.2.2]; omega
  | brOcc x t => rw [hardKDegree_brOcc k hk φ hvars]; split_ifs <;> omega
  | drain x d => rw [hardKDegree_drain k hk φ hvars]; omega

/-- Every vertex of `hardGraphK k φ hvars` has degree strictly below `3 * k`. -/
theorem hardGraphK_degree_lt_three_mul (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (v : HardVertK k φ) :
    (hardGraphK k φ hvars).degree v < 3 * k := by
  have := hardGraphK_degree_le k hk φ hvars v; omega

/-- Predicate identifying the heavy skeleton `H_k = {v | 2 * k ≤ degree v}`. -/
def isHeavyK {k : ℕ} {φ : Formula} : HardVertK k φ → Prop
  | .inV _ | .outV _ | .linkV _ | .backV _ | .brS0 _ _ | .brOcc _ _ => True
  | _ => False

theorem two_mul_le_degree_iff (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (v : HardVertK k φ) :
    2 * k ≤ (hardGraphK k φ hvars).degree v ↔ isHeavyK v := by
  have hl := hardKDegree_leaf k hk φ hvars
  cases v with
  | clauseV c => rw [hardKDegree_clauseV k hk φ hvars]; simp [isHeavyK]; omega
  | inV i => rw [hardKDegree_inV k hk φ hvars]; simp [isHeavyK]
  | inLeaf i l => rw [hl.1]; simp [isHeavyK]; omega
  | outV i => rw [hardKDegree_outV k hk φ hvars]; simp [isHeavyK]
  | outLeaf i l => rw [hl.2.1]; simp [isHeavyK]; omega
  | linkV j => rw [hardKDegree_linkV k hk φ hvars]; simp [isHeavyK]
  | linkLeaf j l => rw [hl.2.2.1]; simp [isHeavyK]; omega
  | backV b => rw [hardKDegree_backV k hk φ hvars]; simp [isHeavyK]
  | backLeaf b l => rw [hl.2.2.2.1]; simp [isHeavyK]; omega
  | brS0 i b => rw [hardKDegree_brS0 k hk φ hvars]; simp [isHeavyK]
  | brS0Leaf i b l => rw [hl.2.2.2.2]; simp [isHeavyK]; omega
  | brOcc x t => rw [hardKDegree_brOcc k hk φ hvars]; simp only [isHeavyK, iff_true]; split_ifs <;> omega
  | drain x d => rw [hardKDegree_drain k hk φ hvars]; simp [isHeavyK]; omega

/-- Predicate identifying non-leaf vertices (`k ≤ degree v`). -/
def isAliveVertK {k : ℕ} {φ : Formula} : HardVertK k φ → Prop
  | .inLeaf _ _ | .outLeaf _ _ | .linkLeaf _ _ | .backLeaf _ _ | .brS0Leaf _ _ _ => False
  | _ => True

theorem k_le_degree_iff (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (v : HardVertK k φ) :
    k ≤ (hardGraphK k φ hvars).degree v ↔ isAliveVertK v := by
  have hl := hardKDegree_leaf k hk φ hvars
  cases v with
  | clauseV c => rw [hardKDegree_clauseV k hk φ hvars]; simp [isAliveVertK]; omega
  | inV i => rw [hardKDegree_inV k hk φ hvars]; simp [isAliveVertK]; omega
  | inLeaf i l => rw [hl.1]; simp [isAliveVertK]; omega
  | outV i => rw [hardKDegree_outV k hk φ hvars]; simp [isAliveVertK]; omega
  | outLeaf i l => rw [hl.2.1]; simp [isAliveVertK]; omega
  | linkV j => rw [hardKDegree_linkV k hk φ hvars]; simp [isAliveVertK]; omega
  | linkLeaf j l => rw [hl.2.2.1]; simp [isAliveVertK]; omega
  | backV b => rw [hardKDegree_backV k hk φ hvars]; simp [isAliveVertK]; omega
  | backLeaf b l => rw [hl.2.2.2.1]; simp [isAliveVertK]; omega
  | brS0 i b => rw [hardKDegree_brS0 k hk φ hvars]; simp [isAliveVertK]; omega
  | brS0Leaf i b l => rw [hl.2.2.2.2]; simp [isAliveVertK]; omega
  | brOcc x t => rw [hardKDegree_brOcc k hk φ hvars]; simp only [isAliveVertK, iff_true]; split_ifs <;> omega
  | drain x d => rw [hardKDegree_drain k hk φ hvars]; simp [isAliveVertK]; omega

/-- Explicit vertex bijection between `HardVertK 2 φ` and `HardVert φ`. -/
private def k2ToTwo {φ : Formula} : HardVertK 2 φ → HardVert φ
  | .clauseV c      => .clauseV c
  | .inV i          => .inV i
  | .inLeaf i _     => .inLeaf i
  | .outV i         => .outV i
  | .outLeaf i _    => .outLeaf i
  | .linkV j        => .linkV j
  | .linkLeaf j l   => .linkLeaf j (decide (l.val = 1))
  | .backV b        => .backV b
  | .backLeaf b l   => .backLeaf b (decide (l.val = 1))
  | .brS0 i b       => .brS0 i b
  | .brS0Leaf i b l => .brS0Leaf i b (decide (l.val = 1))
  | .brOcc x t      => if t.val = 0 then .brU x else .brUp x
  | .drain x d      => .drain x (decide (d.val = 1))

private def twoToK2 {φ : Formula} : HardVert φ → HardVertK 2 φ
  | .clauseV c      => .clauseV c
  | .inV i          => .inV i
  | .inLeaf i       => .inLeaf i ⟨0, by omega⟩
  | .outV i         => .outV i
  | .outLeaf i      => .outLeaf i ⟨0, by omega⟩
  | .linkV j        => .linkV j
  | .linkLeaf j d   => .linkLeaf j (if d then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  | .backV b        => .backV b
  | .backLeaf b d   => .backLeaf b (if d then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  | .brS0 i b       => .brS0 i b
  | .brS0Leaf i b d => .brS0Leaf i b (if d then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  | .brU x          => .brOcc x ⟨0, by omega⟩
  | .brUp x         => .brOcc x ⟨1, by omega⟩
  | .drain x d      => .drain x (if d then ⟨1, by omega⟩ else ⟨0, by omega⟩)

private theorem hardAdjKDir_two_iff (φ : Formula) (hvars : 0 < φ.numVars)
    (u v : HardVertK 2 φ) :
    hardAdjKDir 2 φ hvars u v ↔
      WeakHardness.hardAdjDir φ hvars (k2ToTwo u) (k2ToTwo v) := by
  cases u with
  | brOcc x t =>
    cases v with
    | brOcc y s =>
      fin_cases t <;> fin_cases s <;> simp [hardAdjKDir, k2ToTwo, WeakHardness.hardAdjDir]
    | outV i => fin_cases t <;> simp [hardAdjKDir, k2ToTwo, WeakHardness.hardAdjDir]
    | drain y d => fin_cases t <;> simp [hardAdjKDir, k2ToTwo, WeakHardness.hardAdjDir]
    | clauseV c => fin_cases t <;> simp [hardAdjKDir, k2ToTwo, WeakHardness.hardAdjDir]
    | _ => fin_cases t <;> simp [hardAdjKDir, k2ToTwo, WeakHardness.hardAdjDir]
  | brS0 i b =>
    cases v with
    | brOcc x t => fin_cases t <;> simp [hardAdjKDir, k2ToTwo, WeakHardness.hardAdjDir]
    | _ => simp [hardAdjKDir, k2ToTwo, WeakHardness.hardAdjDir]
  | _ =>
    cases v with
    | brOcc x t => fin_cases t <;> simp [hardAdjKDir, k2ToTwo, WeakHardness.hardAdjDir]
    | _ => simp [hardAdjKDir, k2ToTwo, WeakHardness.hardAdjDir]

/-- At `k = 2`, `hardGraphK 2 φ hvars` is graph-isomorphic to `hardGraph φ hvars`. -/
def hardGraphKTwoIso (φ : Formula) (hvars : 0 < φ.numVars) :
    hardGraphK 2 φ hvars ≃g hardGraph φ hvars where
  toFun := k2ToTwo
  invFun := twoToK2
  left_inv v := by
    cases v with
    | inLeaf i l | outLeaf i l => fin_cases l; rfl
    | linkLeaf j l | backLeaf j l | brS0Leaf j _ l | brOcc j l | drain j l => fin_cases l <;> rfl
    | _ => rfl
  right_inv v := by
    cases v with
    | linkLeaf j d | backLeaf j d | brS0Leaf j _ d | drain j d => cases d <;> rfl
    | _ => rfl
  map_rel_iff' {u v} := by
    change (hardGraph φ hvars).Adj (k2ToTwo u) (k2ToTwo v) ↔ (hardGraphK 2 φ hvars).Adj u v
    dsimp only [hardGraphK, hardGraph]
    rw [hardAdjKDir_two_iff, hardAdjKDir_two_iff]

/-! ## Section 3: Forward Direction (`φ.Satisfiable → CutCoverOddCycle (hardGraphK k φ hvars) k`) -/

/-- Vertices selected by truth assignment `α` for the induced odd cycle in `H_k`. -/
def onCycleK {k : ℕ} {φ : Formula} (α : Fin φ.numVars → Bool) : HardVertK k φ → Prop
  | .inV _ | .outV _ | .linkV _ | .backV _ => True
  | .brS0 i b => b = α i
  | .brOcc x _ => x.2.1 = α x.1
  | _ => False

/-- Cyclic successor map along the induced odd cycle determined by `α`. -/
def cycNextK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) : HardVertK k φ → HardVertK k φ
  | .inV i      => .brS0 i (α i)
  | .brS0 i b   => branchAfterS0K k hk φ i b
  | .brOcc x t  => nextOccK k φ x t
  | .outV i     => outSuccK k φ i
  | .linkV j    => .inV ⟨j.val + 1, by omega⟩
  | .backV false => .backV true
  | .backV true => .inV ⟨0, hvars⟩
  | _           => .backV false

private theorem cycNextK_prevOccK {k : ℕ} {hk : 2 ≤ k} {φ : Formula} {hvars : 0 < φ.numVars}
    {α : Fin φ.numVars → Bool} (x : OccIdx φ) (t : Fin (2 * k - 2)) :
    cycNextK k hk φ hvars α (prevOccK k hk φ x t) = .brOcc x t := by
  unfold prevOccK
  split_ifs with ht hq
  · simp only [cycNextK, nextOccK]
    have hlt : t.val - 1 + 1 < 2 * k - 2 := by omega
    rw [dif_pos hlt]
    congr 1; exact Fin.ext (by dsimp; omega)
  · simp only [cycNextK, nextOccK]
    have hnot : ¬ (2 * k - 3 + 1 < 2 * k - 2) := by omega
    have hqlt : x.2.2.val - 1 + 1 < occCount φ x.1 x.2.1 := by have := x.2.2.isLt; omega
    rw [dif_neg hnot, dif_pos hqlt]
    congr 1
    · exact eq_occIdx_of_parts rfl rfl (by dsimp; omega)
    · exact Fin.ext (by dsimp; omega)
  · simp only [cycNextK, branchAfterS0K]
    have hpos : 0 < occCount φ x.1 x.2.1 := by have := x.2.2.isLt; omega
    rw [dif_pos hpos]
    congr 1
    · exact eq_occIdx_of_parts rfl rfl (by dsimp; omega)
    · exact Fin.ext (by dsimp; omega)

private theorem cycNextK_inPredK {k : ℕ} {hk : 2 ≤ k} {φ : Formula} {hvars : 0 < φ.numVars}
    {α : Fin φ.numVars → Bool} (i : Fin φ.numVars) :
    cycNextK k hk φ hvars α (inPredK k φ i) = .inV i := by
  unfold inPredK
  split_ifs with hi0
  · simp only [cycNextK]; congr 1; exact Fin.ext hi0.symm
  · simp only [cycNextK]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem cycNextK_branchEndK {k : ℕ} {hk : 2 ≤ k} {φ : Formula} {hvars : 0 < φ.numVars}
    {α : Fin φ.numVars → Bool} (i : Fin φ.numVars) (b : Bool) :
    cycNextK k hk φ hvars α (branchEndK k hk φ i b) = .outV i := by
  unfold branchEndK
  split_ifs with hr
  · simp only [cycNextK, nextOccK]
    have h1 : ¬ (2 * k - 3 + 1 < 2 * k - 2) := by omega
    have h2 : ¬ (occCount φ i b - 1 + 1 < occCount φ i b) := by omega
    rw [dif_neg h1, dif_neg h2]
  · simp only [cycNextK, branchAfterS0K, dif_neg hr]

private theorem adj_cycNextK {k : ℕ} {hk : 2 ≤ k} {φ : Formula} {hvars : 0 < φ.numVars}
    {α : Fin φ.numVars → Bool} {u : HardVertK k φ} (hu : onCycleK α u) :
    (hardGraphK k φ hvars).Adj u (cycNextK k hk φ hvars α u) := by
  rw [← mem_hardKNbrs_iff k hk φ hvars]
  cases u with
  | inV i => cases α i <;> simp [hardKNbrs, cycNextK]
  | outV i => simp [hardKNbrs, cycNextK]
  | linkV j => simp [hardKNbrs, cycNextK]
  | backV b => cases b <;> simp [hardKNbrs, cycNextK]
  | brS0 i b => simp [hardKNbrs, cycNextK]
  | brOcc x t => dsimp only [hardKNbrs, cycNextK]; split_ifs <;> simp
  | _ => cases hu

private theorem onCycleK_adj_iff {k : ℕ} {hk : 2 ≤ k} {φ : Formula} {hvars : 0 < φ.numVars}
    {α : Fin φ.numVars → Bool} {u w : HardVertK k φ}
    (hu : onCycleK α u) (hw : onCycleK α w) :
    (hardGraphK k φ hvars).Adj u w →
      w = cycNextK k hk φ hvars α u ∨ u = cycNextK k hk φ hvars α w := by
  rw [← mem_hardKNbrs_iff k hk φ hvars]
  intro hmem
  cases u with
  | inV i =>
    simp only [hardKNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with (rfl | rfl | rfl) | ⟨l, rfl⟩
    · right; exact (cycNextK_inPredK i).symm
    · cases hα : α i
      · left; simp [cycNextK, hα]
      · simp [onCycleK, hα] at hw
    · cases hα : α i
      · simp [onCycleK, hα] at hw
      · left; simp [cycNextK, hα]
    · cases hw
  | outV i =>
    simp only [hardKNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with (rfl | rfl | rfl) | ⟨l, rfl⟩
    · left; rfl
    · right; exact (cycNextK_branchEndK i false).symm
    · right; exact (cycNextK_branchEndK i true).symm
    · cases hw
  | linkV j =>
    simp only [hardKNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with (rfl | rfl) | ⟨l, rfl⟩
    · right; simp [cycNextK, outSuccK, show j.val + 1 < φ.numVars by omega]
    · left; rfl
    · cases hw
  | backV b =>
    simp only [hardKNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with (rfl | rfl) | ⟨l, rfl⟩
    · cases b
      · right; simp [cycNextK, outSuccK, show ¬ (φ.numVars - 1 + 1 < φ.numVars) by omega]
      · left; rfl
    · cases b
      · left; rfl
      · right; rfl
    · cases hw
  | brS0 i b =>
    simp only [hardKNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with (rfl | rfl) | ⟨l, rfl⟩
    · right; simp only [onCycleK] at hu; simp [cycNextK, hu]
    · left; rfl
    · cases hw
  | brOcc x t =>
    dsimp only [hardKNbrs] at hmem
    split_ifs at hmem with ht
    · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with rfl | (rfl | rfl) | ⟨d, rfl⟩
      · cases hw
      · right; exact (cycNextK_prevOccK x t).symm
      · left; rfl
      · cases hw
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with (rfl | rfl) | ⟨d, rfl⟩
      · right; exact (cycNextK_prevOccK x t).symm
      · left; rfl
      · cases hw
  | _ => cases hu

/-- Vertices of a single occurrence block `x` in order along the branch. -/
def occVertsK (k : ℕ) (φ : Formula) (x : OccIdx φ) : List (HardVertK k φ) :=
  (List.finRange (2 * k - 2)).map (.brOcc x)

/-- Vertices along branch `(i, b)` from `brS0 i b` through the last occurrence block. -/
def branchVertsK (k : ℕ) (φ : Formula) (i : Fin φ.numVars) (b : Bool) : List (HardVertK k φ) :=
  .brS0 i b :: ((List.finRange (occCount φ i b)).flatMap fun q => occVertsK k φ ⟨i, b, q⟩)

/-- Vertices of variable `i`'s segment in the ring cycle. -/
def varSegK (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    List (HardVertK k φ) :=
  (.inV i :: branchVertsK k φ i (α i)) ++
    (.outV i :: (if h : i.val + 1 < φ.numVars then [.linkV ⟨i.val, by omega⟩] else []))

/-- Explicit ordered vertex list of the induced odd cycle for assignment `α`. -/
def assignCycleListK (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool) : List (HardVertK k φ) :=
  ((List.finRange φ.numVars).flatMap (varSegK k φ α)) ++ [.backV false, .backV true]

private theorem length_occVertsK (k : ℕ) (φ : Formula) (x : OccIdx φ) :
    (occVertsK k φ x).length = 2 * k - 2 := by
  simp [occVertsK]

private theorem length_branchVertsK (k : ℕ) (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    (branchVertsK k φ i b).length = 1 + occCount φ i b * (2 * k - 2) := by
  simp [branchVertsK, List.length_flatMap, length_occVertsK]; omega

private theorem length_varSegK (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) :
    (varSegK k φ α i).length =
      3 + occCount φ i (α i) * (2 * k - 2) + if i.val + 1 < φ.numVars then 1 else 0 := by
  simp only [varSegK, List.length_append, List.length_cons, length_branchVertsK]
  split_ifs <;> simp <;> omega

private theorem assignCycleListK_length_odd (k : ℕ) (hk : 2 ≤ k) (φ : Formula)
    (hvars : 0 < φ.numVars) (α : Fin φ.numVars → Bool) :
    Odd (assignCycleListK k φ α).length := by
  have hsum : ∀ (l : List (Fin φ.numVars)),
      ((l.flatMap (varSegK k φ α)).length) % 2 =
        (l.countP fun i => decide ¬ (i.val + 1 < φ.numVars)) % 2 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.countP_cons, length_varSegK]
      have hev : (occCount φ a (α a) * (2 * k - 2)) % 2 = 0 := by
        rw [Nat.mul_mod, show (2 * k - 2) % 2 = 0 by omega]; simp
      by_cases h : a.val + 1 < φ.numVars
      · simp only [h, ↓reduceIte, not_true_eq_false, decide_false, Bool.false_eq_true]; omega
      · simp only [h, ↓reduceIte, not_false_eq_true, decide_true]; omega
  have hcnt : ((List.finRange φ.numVars).countP fun i => decide ¬ (i.val + 1 < φ.numVars)) = 1 := by
    rw [List.countP_eq_length_filter]
    have hfilt : (List.finRange φ.numVars).filter (fun i => decide ¬ (i.val + 1 < φ.numVars)) =
        [⟨φ.numVars - 1, by omega⟩] := by
      have hnd : ((List.finRange φ.numVars).filter
          (fun i => decide ¬ (i.val + 1 < φ.numVars))).Nodup :=
        (List.nodup_finRange _).filter _
      have hmem : ∀ x, x ∈ (List.finRange φ.numVars).filter
          (fun i => decide ¬ (i.val + 1 < φ.numVars)) ↔ x = ⟨φ.numVars - 1, by omega⟩ := by
        intro x; simp [Fin.ext_iff]; omega
      rcases hl : (List.finRange φ.numVars).filter
          (fun i => decide ¬ (i.val + 1 < φ.numVars)) with _ | ⟨a, tl⟩
      · exfalso; have := (hmem ⟨φ.numVars - 1, by omega⟩).mpr rfl; rw [hl] at this; simp at this
      · have ha : a = ⟨φ.numVars - 1, by omega⟩ := (hmem a).mp (by rw [hl]; simp)
        subst ha
        cases tl with
        | nil => exact hl
        | cons b tl' =>
          exfalso
          have hb : b = ⟨φ.numVars - 1, by omega⟩ := (hmem b).mp (by rw [hl]; simp)
          rw [hl, hb] at hnd; simp at hnd
    rw [hfilt]; rfl
  rw [Nat.odd_iff]
  simp only [assignCycleListK, List.length_append, List.length_cons, List.length_nil]
  have := hsum (List.finRange φ.numVars)
  rw [hcnt] at this
  omega

private theorem three_le_assignCycleListK_length (k : ℕ) (φ : Formula)
    (hvars : 0 < φ.numVars) (α : Fin φ.numVars → Bool) :
    3 ≤ (assignCycleListK k φ α).length := by
  have h0 : (⟨0, hvars⟩ : Fin φ.numVars) ∈ List.finRange φ.numVars := List.mem_finRange _
  have hlen : (varSegK k φ α ⟨0, hvars⟩).length ≤ ((List.finRange φ.numVars).flatMap (varSegK k φ α)).length := by
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h0
    rw [hl, List.flatMap_append, List.flatMap_cons]
    simp; omega
  have hseg : 3 ≤ (varSegK k φ α ⟨0, hvars⟩).length := by
    rw [length_varSegK]; omega
  simp only [assignCycleListK, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem mem_assignCycleListK_iff (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool)
    (u : HardVertK k φ) :
    u ∈ assignCycleListK k φ α ↔ onCycleK α u := by
  simp only [assignCycleListK, varSegK, branchVertsK, occVertsK, List.mem_append,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false]
  cases u with
  | inV i =>
    simp only [onCycleK, iff_true]; left; exact ⟨i, Or.inl (Or.inl rfl)⟩
  | outV i =>
    simp only [onCycleK, iff_true]; left; exact ⟨i, Or.inr (Or.inl rfl)⟩
  | linkV j =>
    simp only [onCycleK, iff_true]; left
    refine ⟨⟨j.val, by omega⟩, Or.inr (Or.inr ?_)⟩
    rw [dif_pos (by dsimp; omega)]; simp
  | backV b =>
    cases b <;> simp [onCycleK]
  | brS0 i b =>
    simp only [onCycleK, reduceCtorEq, false_or, or_false, exists_false]
    constructor
    · rintro ⟨i', h | h⟩
      · injection h with hi hb; subst hi; exact hb
      · split_ifs at h <;> simp at h
    · rintro rfl; exact ⟨i, Or.inl rfl⟩
  | brOcc x t =>
    simp only [onCycleK, reduceCtorEq, false_or, or_false]
    constructor
    · rintro ⟨i', ⟨q, s, h⟩ | h⟩
      · injection h with hx _; rw [← hx]
      · split_ifs at h <;> simp at h
    · intro hx
      refine ⟨x.1, Or.inl ⟨⟨x.2.2.val, by rw [← hx]; exact x.2.2.isLt⟩, t, ?_⟩⟩
      congr 1; exact eq_occIdx_of_parts rfl hx.symm rfl
  | _ =>
    simp only [onCycleK, reduceCtorEq, false_or, or_false, iff_false, not_exists]
    intro i h; split_ifs at h <;> simp at h

private theorem occVertsK_nodup (k : ℕ) (φ : Formula) (x : OccIdx φ) :
    (occVertsK k φ x).Nodup :=
  (List.nodup_finRange _).map (fun _ _ h => by injection h)

private theorem branchVertsK_nodup (k : ℕ) (φ : Formula) (i : Fin φ.numVars) (b : Bool) :
    (branchVertsK k φ i b).Nodup := by
  rw [branchVertsK, List.nodup_cons]
  constructor
  · simp [occVertsK]
  · rw [List.nodup_flatMap]
    refine ⟨fun q _ => occVertsK_nodup k φ ⟨i, b, q⟩, ?_⟩
    exact (List.nodup_finRange _).imp fun {q₁ q₂} hne => by
      intro v hv1 hv2
      simp only [occVertsK, List.mem_map, List.mem_finRange, true_and] at hv1 hv2
      rcases hv1 with ⟨t₁, rfl⟩
      rcases hv2 with ⟨t₂, h⟩
      injection h with hx _
      have : q₂.val = q₁.val := congrArg (fun z : OccIdx φ => z.2.2.val) hx
      exact hne (Fin.ext this.symm)

private theorem varSegK_nodup (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) : (varSegK k φ α i).Nodup := by
  unfold varSegK
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, branchVertsK_nodup k φ i (α i)⟩
    simp [branchVertsK, occVertsK]
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · split_ifs <;> simp
    · split_ifs <;> simp
  · intro u hu v hv heq
    subst heq
    simp only [List.mem_cons, branchVertsK, occVertsK, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_map] at hu hv
    rcases hv with rfl | hv
    · rcases hu with h | h | ⟨_, _, h⟩ <;> cases h
    · split_ifs at hv with hlt
      · simp only [List.mem_singleton] at hv
        subst hv
        rcases hu with h | h | ⟨_, _, h⟩ <;> cases h
      · simp at hv

private theorem assignCycleListK_nodup (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool) :
    (assignCycleListK k φ α).Nodup := by
  unfold assignCycleListK
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => varSegK_nodup k φ α i, ?_⟩
    exact (List.nodup_finRange _).imp fun {i₁ i₂} hne => by
      intro u hu1 hu2
      simp only [varSegK, branchVertsK, occVertsK, List.mem_append, List.mem_cons,
        List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hu1 hu2
      have hvar : ∀ (i : Fin φ.numVars),
          (u = .inV i ∨ u = .brS0 i (α i) ∨ ∃ q t, HardVertK.brOcc ⟨i, α i, q⟩ t = u) ∨
          (u = .outV i ∨ u ∈ if h : i.val + 1 < φ.numVars then [.linkV ⟨i.val, by omega⟩] else []) →
          (match u with
            | .inV i' | .outV i' | .brS0 i' _ => i'.val = i.val
            | .brOcc x _ => x.1.val = i.val
            | .linkV j => j.val = i.val
            | _ => False) := by
        intro i hu
        rcases hu with (rfl | rfl | ⟨q, t, rfl⟩) | (rfl | hu)
        · rfl
        · rfl
        · rfl
        · rfl
        · split_ifs at hu with hlt
          · simp only [List.mem_singleton] at hu; subst hu; rfl
          · simp at hu
      have h1 := hvar i₁ hu1
      have h2 := hvar i₂ hu2
      cases u <;> simp only at h1 h2
      all_goals exact hne (Fin.ext (h1.symm.trans h2))
  · intro u hu v hv heq
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [List.mem_flatMap, List.mem_finRange, true_and, varSegK, branchVertsK, occVertsK,
      List.mem_append, List.mem_cons, List.mem_map] at hu
    rcases hu with ⟨i, (h | h | ⟨_, _, h⟩) | (h | h)⟩
    · rcases hv with rfl | rfl <;> cases h
    · rcases hv with rfl | rfl <;> cases h
    · rcases hv with rfl | rfl <;> cases h
    · rcases hv with rfl | rfl <;> cases h
    · split_ifs at h with hlt
      · simp only [List.mem_singleton] at h
        rcases hv with rfl | rfl <;> cases h
      · simp at h

private theorem isChain_append_of_edges {β : Type*} {R : β → β → Prop} {l₁ l₂ : List β}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hlink : ∀ (h1 : l₁ ≠ []) (h2 : l₂ ≠ []), R (l₁.getLast h1) (l₂.head h2)) :
    (l₁ ++ l₂).IsChain R := by
  cases l₁ with
  | nil => simpa using h₂
  | cons a t =>
    cases l₂ with
    | nil => simpa using h₁
    | cons b s =>
      rw [List.isChain_append]
      refine ⟨h₁, h₂, ?_⟩
      intro x hx y hy
      rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hx
      rw [Option.mem_def, List.head?_cons] at hy
      injection hx with hx'; injection hy with hy'
      rw [← hx', ← hy']
      exact hlink (List.cons_ne_nil a t) (List.cons_ne_nil b s)

private theorem isChain_occVertsK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (x : OccIdx φ) :
    (occVertsK k φ x).IsChain (fun a b => b = cycNextK k hk φ hvars α a) := by
  rw [List.isChain_iff_getElem]
  intro idx hidx
  have hlt : idx + 1 < 2 * k - 2 := by simpa [occVertsK] using hidx
  simp [occVertsK, cycNextK, nextOccK, hlt]

private theorem finRange_ne_nil_of_pos {n : ℕ} (hn : 0 < n) : List.finRange n ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this
  omega

private theorem isChain_flatMap_finRange {β : Type*} {R : β → β → Prop} {n : ℕ}
    (f : Fin n → List β) (hf_ne : ∀ i, f i ≠ [])
    (hf_ch : ∀ i, (f i).IsChain R)
    (hf_link : ∀ (i : ℕ) (hi : i + 1 < n),
      R ((f ⟨i, by omega⟩).getLast (hf_ne _)) ((f ⟨i + 1, hi⟩).head (hf_ne _))) :
    ((List.finRange n).flatMap f).IsChain R := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ n),
      (((List.finRange m).map fun j => ⟨j.val, by omega⟩).flatMap f).IsChain R ∧
      (∀ (hm0 : 0 < m),
        ((((List.finRange m).map fun j => ⟨j.val, by omega⟩).flatMap f) ≠ []) ∧
        ∀ (hne : (((List.finRange m).map fun j => ⟨j.val, by omega⟩).flatMap f) ≠ []),
          (((List.finRange m).map fun j => ⟨j.val, by omega⟩).flatMap f).getLast hne =
            (f ⟨m - 1, by omega⟩).getLast (hf_ne _)) by
    have hspec := (h n (le_refl n)).1
    have hmap : (List.finRange n).map (fun j : Fin n => (⟨j.val, by omega⟩ : Fin n)) =
        List.finRange n := by
      simp
    simpa [hmap] using hspec
  intro m hm
  induction m with
  | zero => exact ⟨by simp, fun h => by omega⟩
  | succ m ih =>
    have hfin : (List.finRange (m + 1)).map (fun j : Fin (m + 1) => (⟨j.val, by omega⟩ : Fin n)) =
        ((List.finRange m).map (fun j : Fin m => (⟨j.val, by omega⟩ : Fin n))) ++
          [⟨m, by omega⟩] := by
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      rfl
    rw [hfin, List.flatMap_append, List.flatMap_singleton]
    rcases ih (by omega) with ⟨ih_ch, ih_last⟩
    have hchain : (((List.finRange m).map fun j : Fin m => (⟨j.val, by omega⟩ : Fin n)).flatMap f ++
        f ⟨m, by omega⟩).IsChain R := by
      refine isChain_append_of_edges ih_ch (hf_ch _) fun h1 h2 => ?_
      have hm0 : 0 < m := by
        by_contra h0
        have : m = 0 := by omega
        subst this; simp at h1
      rw [(ih_last hm0).2 h1]
      have hlk := hf_link (m - 1) (by omega)
      convert hlk using 2
      congr 1; exact Fin.ext (by dsimp; omega)
    refine ⟨hchain, fun _ => ⟨?_, fun hne => ?_⟩⟩
    · exact List.append_ne_nil_of_right_ne_nil _ (hf_ne _)
    · exact List.getLast_append_of_right_ne_nil _ _ (hf_ne _)

private theorem varSegK_ne_nil (k : ℕ) (φ : Formula) (α : Fin φ.numVars → Bool)
    (i : Fin φ.numVars) : varSegK k φ α i ≠ [] := by
  simp [varSegK]

private theorem isChain_varSegK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (i : Fin φ.numVars) :
    (varSegK k φ α i).IsChain (fun a b => b = cycNextK k hk φ hvars α a) := by
  unfold varSegK
  have hocc_ne : ∀ q : Fin (occCount φ i (α i)), occVertsK k φ ⟨i, α i, q⟩ ≠ [] := fun q => by
    simp only [occVertsK, ne_eq, List.map_eq_nil_iff]
    exact finRange_ne_nil_of_pos (by omega)
  have hflat : ((List.finRange (occCount φ i (α i))).flatMap
      fun q => occVertsK k φ ⟨i, α i, q⟩).IsChain (fun a b => b = cycNextK k hk φ hvars α a) := by
    refine isChain_flatMap_finRange _ hocc_ne (fun q => isChain_occVertsK k hk φ hvars α _) ?_
    intro q hq
    have hlast : (occVertsK k φ ⟨i, α i, ⟨q, by omega⟩⟩).getLast (hocc_ne _) =
        .brOcc ⟨i, α i, ⟨q, by omega⟩⟩ ⟨2 * k - 3, by omega⟩ := by
      rw [List.getLast_eq_getElem]
      simp only [occVertsK, List.getElem_map, List.getElem_finRange, List.length_map,
        List.length_finRange]
      simp [Fin.ext_iff]; omega
    have hhead : (occVertsK k φ ⟨i, α i, ⟨q + 1, hq⟩⟩).head (hocc_ne _) =
        .brOcc ⟨i, α i, ⟨q + 1, hq⟩⟩ ⟨0, by omega⟩ := by
      rw [List.head_eq_getElem]
      simp only [occVertsK, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hlast, hhead]
    simp only [cycNextK, nextOccK]
    rw [dif_neg (by omega), dif_pos (show q + 1 < occCount φ i (α i) from hq)]
  have hbr : (branchVertsK k φ i (α i)).IsChain (fun a b => b = cycNextK k hk φ hvars α a) := by
    unfold branchVertsK
    by_cases hr : 0 < occCount φ i (α i)
    · have hfr_cons : List.finRange (occCount φ i (α i)) =
          ⟨0, hr⟩ :: (List.finRange (occCount φ i (α i))).tail := by
        rcases hfr : List.finRange (occCount φ i (α i)) with _ | ⟨a, tl⟩
        · exact absurd hfr (finRange_ne_nil_of_pos hr)
        · have ha : a = ⟨0, hr⟩ := by
            have := congrArg (fun l => l[0]?) hfr
            simp [hr] at this; exact this.symm
          subst ha; rfl
      have hne_flat : ((List.finRange (occCount φ i (α i))).flatMap
          fun q => occVertsK k φ ⟨i, α i, q⟩) ≠ [] := by
        rw [hfr_cons, List.flatMap_cons]
        exact List.append_ne_nil_of_left_ne_nil (hocc_ne ⟨0, hr⟩) _
      have hhd : ((List.finRange (occCount φ i (α i))).flatMap
          fun q => occVertsK k φ ⟨i, α i, q⟩).head hne_flat =
          .brOcc ⟨i, α i, ⟨0, hr⟩⟩ ⟨0, by omega⟩ := by
        have h1 : ((List.finRange (occCount φ i (α i))).flatMap
            fun q => occVertsK k φ ⟨i, α i, q⟩).head hne_flat =
            (occVertsK k φ ⟨i, α i, ⟨0, hr⟩⟩).head (hocc_ne ⟨0, hr⟩) := by
          conv_lhs => arg 1; rw [hfr_cons, List.flatMap_cons]
          rw [List.head_append_of_ne_nil (hocc_ne ⟨0, hr⟩)]
        rw [h1, List.head_eq_getElem]
        simp [occVertsK]
      cases hfl : ((List.finRange (occCount φ i (α i))).flatMap
          fun q => occVertsK k φ ⟨i, α i, q⟩) with
      | nil => exact absurd hfl hne_flat
      | cons y ys =>
        rw [hfl] at hflat
        simp only [hfl, List.head_cons] at hhd
        rw [List.isChain_cons_cons]
        refine ⟨?_, hflat⟩
        rw [hhd]
        simp only [cycNextK, branchAfterS0K, dif_pos hr]
    · have h0 : occCount φ i (α i) = 0 := by omega
      have : ((List.finRange (occCount φ i (α i))).flatMap
          fun q => occVertsK k φ ⟨i, α i, q⟩) = [] := by
        rw [List.eq_nil_iff_length_eq_zero, List.length_flatMap]
        simp [length_occVertsK, h0]
      rw [this]; simp
  have hleft : (.inV i :: branchVertsK k φ i (α i)).IsChain
      (fun a b => b = cycNextK k hk φ hvars α a) := by
    unfold branchVertsK at hbr ⊢
    rw [List.isChain_cons_cons]
    exact ⟨rfl, hbr⟩
  have hright : (.outV i :: (if h : i.val + 1 < φ.numVars then [.linkV ⟨i.val, by omega⟩] else [])).IsChain
      (fun a b => b = cycNextK k hk φ hvars α a) := by
    split_ifs with hlt
    · simp [cycNextK, outSuccK, hlt]
    · simp
  refine isChain_append_of_edges hleft hright fun h1 h2 => ?_
  have hlast_br : (.inV i :: branchVertsK k φ i (α i)).getLast h1 =
      branchEndK k hk φ i (α i) := by
    rw [List.getLast_cons (by simp [branchVertsK])]
    unfold branchVertsK branchEndK
    split_ifs with hr
    · have hne_flat : ((List.finRange (occCount φ i (α i))).flatMap
          fun q => occVertsK k φ ⟨i, α i, q⟩) ≠ [] := by
        rw [List.ne_nil_iff_length_pos, List.length_flatMap]
        simp [length_occVertsK]; exact ⟨hr, by omega⟩
      rw [List.getLast_cons hne_flat]
      have hne : List.finRange (occCount φ i (α i)) ≠ [] := finRange_ne_nil_of_pos hr
      have hsplit : List.finRange (occCount φ i (α i)) =
          (List.finRange (occCount φ i (α i))).dropLast ++
            [⟨occCount φ i (α i) - 1, by omega⟩] := by
        conv_lhs => rw [← List.dropLast_append_getLast hne]
        congr 2
        rw [List.getLast_eq_getElem]; simp
      conv_lhs =>
        arg 1
        rw [hsplit, List.flatMap_append, List.flatMap_singleton]
      rw [List.getLast_append_of_right_ne_nil _ _ (hocc_ne _), List.getLast_eq_getElem]
      simp only [occVertsK, List.getElem_map, List.getElem_finRange, List.length_map,
        List.length_finRange]
      simp [Fin.ext_iff]; omega
    · have h0 : occCount φ i (α i) = 0 := by omega
      have : ((List.finRange (occCount φ i (α i))).flatMap
          fun q => occVertsK k φ ⟨i, α i, q⟩) = [] := by
        rw [List.eq_nil_iff_length_eq_zero, List.length_flatMap]
        simp [length_occVertsK, h0]
      simp [this]
  rw [hlast_br, List.head_cons]
  exact (cycNextK_branchEndK i (α i)).symm

private theorem isChain_assignCycleListK (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) :
    (assignCycleListK k φ α).IsChain (fun a b => b = cycNextK k hk φ hvars α a) := by
  unfold assignCycleListK
  have hflat : ((List.finRange φ.numVars).flatMap (varSegK k φ α)).IsChain
      (fun a b => b = cycNextK k hk φ hvars α a) := by
    refine isChain_flatMap_finRange (varSegK k φ α) (varSegK_ne_nil k φ α)
      (isChain_varSegK k hk φ hvars α) ?_
    intro i hi
    have hlast : (varSegK k φ α ⟨i, by omega⟩).getLast (varSegK_ne_nil k φ α _) =
        .linkV ⟨i, by omega⟩ := by
      unfold varSegK
      rw [List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)]
      rw [dif_pos (show i + 1 < φ.numVars from hi)]
      rfl
    have hhead : (varSegK k φ α ⟨i + 1, hi⟩).head (varSegK_ne_nil k φ α _) =
        .inV ⟨i + 1, hi⟩ := by
      unfold varSegK; rfl
    rw [hlast, hhead]; rfl
  refine isChain_append_of_edges hflat (by simp [cycNextK]) fun h1 h2 => ?_
  have hne : List.finRange φ.numVars ≠ [] := finRange_ne_nil_of_pos hvars
  have hsplit : List.finRange φ.numVars =
      (List.finRange φ.numVars).dropLast ++ [⟨φ.numVars - 1, by omega⟩] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    congr 2; rw [List.getLast_eq_getElem]; simp
  have hlast : ((List.finRange φ.numVars).flatMap (varSegK k φ α)).getLast h1 =
      .outV ⟨φ.numVars - 1, by omega⟩ := by
    conv_lhs =>
      arg 1
      rw [hsplit, List.flatMap_append, List.flatMap_singleton]
    rw [List.getLast_append_of_right_ne_nil _ _ (varSegK_ne_nil k φ α _)]
    unfold varSegK
    rw [List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)]
    rw [dif_neg (show ¬ (φ.numVars - 1 + 1 < φ.numVars) by omega)]
    rfl
  rw [hlast, List.head_cons]
  simp [cycNextK, outSuccK, show ¬ (φ.numVars - 1 + 1 < φ.numVars) by omega]

private theorem assignCycleListK_head_and_last (k : ℕ) (φ : Formula) (hvars : 0 < φ.numVars)
    (α : Fin φ.numVars → Bool) (hne : assignCycleListK k φ α ≠ []) :
    (assignCycleListK k φ α).head hne = .inV ⟨0, hvars⟩ ∧
    (assignCycleListK k φ α).getLast hne = .backV true := by
  constructor
  · have hcons : List.finRange φ.numVars = ⟨0, hvars⟩ :: (List.finRange φ.numVars).tail := by
      rcases hfr : List.finRange φ.numVars with _ | ⟨a, tl⟩
      · exact absurd hfr (finRange_ne_nil_of_pos hvars)
      · have ha : a = ⟨0, hvars⟩ := by
          have := congrArg (fun l => l[0]?) hfr
          simp [hvars] at this; exact this.symm
        subst ha; rfl
    have hne_flat : (List.finRange φ.numVars).flatMap (varSegK k φ α) ≠ [] := by
      rw [hcons, List.flatMap_cons]
      exact List.append_ne_nil_of_left_ne_nil (varSegK_ne_nil k φ α _) _
    unfold assignCycleListK
    rw [List.head_append_of_ne_nil hne_flat]
    have hhd : ((List.finRange φ.numVars).flatMap (varSegK k φ α)).head hne_flat =
        (varSegK k φ α ⟨0, hvars⟩).head (varSegK_ne_nil k φ α _) := by
      conv_lhs => arg 1; rw [hcons, List.flatMap_cons]
      rw [List.head_append_of_ne_nil (varSegK_ne_nil k φ α _)]
    rw [hhd]; rfl
  · unfold assignCycleListK
    rw [List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)]
    rfl

private theorem card_fin_half_eq (k : ℕ) (hk : 2 ≤ k) (p : Bool) :
    (Finset.univ.filter fun d : Fin (2 * k - 2) => decide (d.val < k - 1) = p).card = k - 1 := by
  cases p
  · symm
    conv_lhs => rw [← Fintype.card_fin (k - 1), ← Finset.card_univ]
    refine Finset.card_bij (fun (i : Fin (k - 1)) _ => (⟨i.val + (k - 1), by omega⟩ : Fin (2 * k - 2)))
      ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not] at hd
      exact ⟨⟨d.val - (k - 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · symm
    conv_lhs => rw [← Fintype.card_fin (k - 1), ← Finset.card_univ]
    refine Finset.card_bij (fun (i : Fin (k - 1)) _ => (⟨i.val, by omega⟩ : Fin (2 * k - 2)))
      ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]; exact i.isLt
    · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hd
      exact ⟨⟨d.val, hd⟩, Finset.mem_univ _, Fin.ext rfl⟩

private def satCutToCK (k : ℕ) (φ : Formula) : HardVertK k φ → HardVertK k φ → Prop
  | .brOcc x t, .drain x' d => x = x' ∧ decide (t.val < k - 1) = decide (d.val < k - 1)
  | _, _ => False

private noncomputable def satMatchingFunK (k : ℕ) (hk : 2 ≤ k) (φ : Formula)
    (α : Fin φ.numVars → Bool)
    (winOcc : Fin φ.clauses.length → OccIdx φ) :
    HardVertK k φ → HardVertK k φ
  | .clauseV c => .brOcc (winOcc c) ⟨0, by omega⟩
  | .brOcc x t =>
    open Classical in
    if x = winOcc (occPair φ x).1 ∧ t.val = 0 then .clauseV (occPair φ x).1
    else .brOcc x t
  | .brS0 i b =>
    if b ≠ α i then .brS0Leaf i b ⟨0, by omega⟩ else .brS0 i b
  | .brS0Leaf i b l =>
    if b ≠ α i ∧ l.val = 0 then .brS0 i b else .brS0Leaf i b l
  | u => u

private theorem satMatchingFunK_invol (k : ℕ) (hk : 2 ≤ k) (φ : Formula)
    (α : Fin φ.numVars → Bool)
    (winOcc : Fin φ.clauses.length → OccIdx φ)
    (hwin_clause : ∀ c, (occPair φ (winOcc c)).1 = c) :
    Function.Involutive (satMatchingFunK k hk φ α winOcc) := by
  intro u
  cases u with
  | clauseV c =>
    simp only [satMatchingFunK, hwin_clause, and_self, ↓reduceIte]
  | brOcc x t =>
    dsimp only [satMatchingFunK]
    split_ifs with h
    · dsimp only [satMatchingFunK]
      exact congrArg₂ HardVertK.brOcc h.1.symm (Fin.ext h.2.symm)
    · dsimp only [satMatchingFunK]; rw [if_neg h]
  | brS0 i b =>
    dsimp only [satMatchingFunK]
    split_ifs with h
    · dsimp only [satMatchingFunK]; rw [if_pos ⟨h, rfl⟩]
    · dsimp only [satMatchingFunK]; rw [if_neg h]
  | brS0Leaf i b l =>
    dsimp only [satMatchingFunK]
    split_ifs with h
    · dsimp only [satMatchingFunK]; rw [if_pos h.1]
      congr 1; exact Fin.ext (show (0 : ℕ) = _ from h.2.symm)
    · dsimp only [satMatchingFunK]; rw [if_neg h]
  | _ => rfl

/-- Forward direction of the general-`k` reduction: every satisfiable 3-CNF formula produces
a cut-cover induced odd cycle in `hardGraphK k φ hvars`. -/
theorem cutCoverOddCycle_hardGraphK_of_satisfiable
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (hsat : φ.Satisfiable) :
    CutCoverOddCycle (hardGraphK k φ hvars) k := by
  classical
  rcases hsat with ⟨α, hα⟩
  let winSlot : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hα c)
  have hwinSlot : ∀ c : Fin φ.clauses.length,
      α (φ.clauses[c] (winSlot c)).1 = (φ.clauses[c] (winSlot c)).2 :=
    fun c => Classical.choose_spec (hα c)
  let winOcc : Fin φ.clauses.length → OccIdx φ := fun c => occIdxOf φ c (winSlot c)
  have hwin_clause : ∀ c, (occPair φ (winOcc c)).1 = c := fun c => by
    simp [winOcc]
  have hwin_off : ∀ c, (winOcc c).2.1 ≠ α (winOcc c).1 := by
    intro c
    have hsp := occPair_spec φ (winOcc c)
    have hslot : (occPair φ (winOcc c)).2 = winSlot c := by simp [winOcc]
    rw [hwin_clause c, hslot] at hsp
    have hsatc := hwinSlot c
    rw [hsp] at hsatc
    cases hb : (winOcc c).2.1 <;> simp_all
  let L := assignCycleListK k φ α
  let m := L.length
  have hm : 3 ≤ m := three_le_assignCycleListK_length k φ hvars α
  have hodd : Odd m := assignCycleListK_length_odd k hk φ hvars α
  have hne : L ≠ [] := by intro h; simp [m, h] at hm
  let v : Fin m → HardVertK k φ := fun idx => L[idx.val]'idx.isLt
  have hv_inj : Function.Injective v := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff (assignCycleListK_nodup k φ α)).mp hij)
  have hv_mem : ∀ u, (∃ j : Fin m, v j = u) ↔ onCycleK α u := by
    intro u
    rw [← mem_assignCycleListK_iff k φ α u, List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j.val, j.isLt, hj⟩
    · rintro ⟨idx, hidx, hget⟩; exact ⟨⟨idx, hidx⟩, hget⟩
  have hv_on : ∀ j : Fin m, onCycleK α (v j) := fun j => (hv_mem (v j)).mp ⟨j, rfl⟩
  have hv_step : ∀ j : Fin m,
      v ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = cycNextK k hk φ hvars α (v j) := by
    intro j
    by_cases hlt : j.val + 1 < m
    · have hmod : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt hlt
      have hch := (List.isChain_iff_getElem.mp (isChain_assignCycleListK k hk φ hvars α)) j.val hlt
      simpa [v, hmod] using hch
    · have hlast_idx : j.val = m - 1 := by omega
      have hmod : (j.val + 1) % m = 0 := by
        rw [show j.val + 1 = m by omega, Nat.mod_self]
      have hhl := assignCycleListK_head_and_last k φ hvars α hne
      have hvj : v j = .backV true := by
        have hgl := hhl.2
        rw [List.getLast_eq_getElem] at hgl
        simpa [v, m, hlast_idx] using hgl
      have hv0 : v ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = .inV ⟨0, hvars⟩ := by
        have hhd := hhl.1
        rw [List.head_eq_getElem] at hhd
        simpa [v, hmod] using hhd
      rw [hvj, hv0]; rfl
  have hv_adj : ∀ j : Fin m,
      (hardGraphK k φ hvars).Adj (v j) (v ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro j
    rw [hv_step j]
    exact adj_cycNextK (hv_on j)
  have hv_ind : ∀ i j : Fin m, (hardGraphK k φ hvars).Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i j hadj
    rcases onCycleK_adj_iff (hv_on i) (hv_on j) hadj with h1 | h2
    · left
      rw [← hv_step i] at h1
      exact hv_inj h1
    · right
      rw [← hv_step j] at h2
      have hi := hv_inj h2
      have hval : i.val = (j.val + 1) % m := congrArg Fin.val hi
      apply Fin.ext
      dsimp only
      by_cases hj : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt hj] at hval
        have : i.val + m - 1 = j.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      · have hjlast : j.val = m - 1 := by omega
        rw [show j.val + 1 = m by omega, Nat.mod_self] at hval
        rw [hval, hjlast]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
  have hv_heavy : ∀ j : Fin m, 2 * k ≤ (hardGraphK k φ hvars).degree (v j) := by
    intro j
    have hon := hv_on j
    rw [two_mul_le_degree_iff k hk φ hvars (v j)]
    cases hvj : v j <;> simp [hvj, onCycleK, isHeavyK] at hon ⊢
  let hinv := satMatchingFunK_invol k hk φ α winOcc hwin_clause
  let M : Matching (HardVertK k φ) := ⟨hinv.toPerm _, hinv⟩
  have hM_apply : ∀ u, M.val u = satMatchingFunK k hk φ α winOcc u := fun _ => rfl
  have hM_acc : IsAcceptable (hardGraphK k φ hvars) M := by
    intro u
    rw [hM_apply]
    cases u with
    | clauseV c =>
      right
      exact Or.inr (by simp [satMatchingFunK, hardAdjKDir, hwin_clause c, show 0 < k / 2 by omega])
    | brOcc x t =>
      dsimp only [satMatchingFunK]
      split_ifs with h
      · right
        exact Or.inl (by simp [hardAdjKDir, h.2, show 0 < k / 2 by omega])
      · left; rfl
    | brS0 i b =>
      dsimp only [satMatchingFunK]
      split_ifs with h
      · right
        exact Or.inl (by simp [hardAdjKDir])
      · left; rfl
    | brS0Leaf i b l =>
      dsimp only [satMatchingFunK]
      split_ifs with h
      · right
        exact Or.inr (by simp [hardAdjKDir])
      · left; rfl
    | _ => left; rfl
  have hM_disj : ∀ j : Fin m, M.val (v j) = v j := by
    intro j
    rw [hM_apply]
    have hon := hv_on j
    cases hvj : v j with
    | brS0 i b =>
      simp [hvj, onCycleK] at hon
      simp [satMatchingFunK, hon]
    | brOcc x t =>
      simp [hvj, onCycleK] at hon
      simp only [satMatchingFunK, ite_eq_right_iff]
      intro ⟨hx, _⟩
      have hoff := hwin_off (occPair φ x).1
      rw [← hx] at hoff
      exact absurd hon hoff
    | inV _ | outV _ | linkV _ | backV _ => rfl
    | _ => simp [hvj, onCycleK] at hon
  have hcapC : ∀ i : Fin m,
      (((hardGraphK k φ hvars).neighborFinset (v i)).filter fun w =>
        (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k ≤ (hardGraphK k φ hvars).degree w ∧
        satCutToCK k φ (v i) w).card ≤
      max (k - 1) ((hardGraphK k φ hvars).degree (v i) - 2 * k) := by
    intro i
    refine le_trans ?_ (le_max_left (k - 1) _)
    cases hvi : v i with
    | brOcc x t =>
      have hsub : (((hardGraphK k φ hvars).neighborFinset (.brOcc x t)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k ≤ (hardGraphK k φ hvars).degree w ∧
          satCutToCK k φ (.brOcc x t) w) ⊆
        (Finset.univ.filter fun d : Fin (2 * k - 2) =>
          decide (t.val < k - 1) = decide (d.val < k - 1)).image (HardVertK.drain x) := by
        intro w hw
        simp only [Finset.mem_filter] at hw
        rcases hw with ⟨_, _, _, _, hcut⟩
        cases w with
        | drain x' d =>
          simp only [satCutToCK] at hcut
          rcases hcut with ⟨rfl, hdec⟩
          exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdec⟩, rfl⟩
        | _ => simp [satCutToCK] at hcut
      calc _ ≤ ((Finset.univ.filter fun d : Fin (2 * k - 2) =>
            decide (t.val < k - 1) = decide (d.val < k - 1)).image (HardVertK.drain x)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun d : Fin (2 * k - 2) =>
            decide (t.val < k - 1) = decide (d.val < k - 1)).card := Finset.card_image_le
        _ = (Finset.univ.filter fun d : Fin (2 * k - 2) =>
            decide (d.val < k - 1) = decide (t.val < k - 1)).card := by
            congr 1; ext d; simp [eq_comm]
        _ = k - 1 := card_fin_half_eq k hk (decide (t.val < k - 1))
    | _ =>
      rw [Finset.card_eq_zero.mpr (by ext w; simp [satCutToCK])]; omega
  have hcapR : ∀ w : HardVertK k φ, (∀ j : Fin m, v j ≠ w) → M.val w = w →
      k ≤ (hardGraphK k φ hvars).degree w →
      (((hardGraphK k φ hvars).neighborFinset w).filter fun u =>
        (∃ j : Fin m, v j = u) ∧ ¬ satCutToCK k φ u w).card ≤ k - 1 := by
    intro w hnotC hMw hdeg
    rw [hM_apply] at hMw
    have hoff : ¬ onCycleK α w := by
      intro hon; obtain ⟨j, hj⟩ := (hv_mem w).mpr hon; exact hnotC j hj
    cases w with
    | inLeaf _ _ | outLeaf _ _ | linkLeaf _ _ | backLeaf _ _ | brS0Leaf _ _ _ =>
      rw [k_le_degree_iff k hk φ hvars] at hdeg; simp [isAliveVertK] at hdeg
    | inV _ | outV _ | linkV _ | backV _ =>
      exact absurd (by simp [onCycleK]) hoff
    | clauseV c =>
      simp [satMatchingFunK] at hMw
    | brS0 i b =>
      have hne_b : b ≠ α i := by simpa [onCycleK] using hoff
      simp [satMatchingFunK, hne_b] at hMw
    | brOcc x t =>
      have hne_b : x.2.1 ≠ α x.1 := by simpa [onCycleK] using hoff
      have hsub : (((hardGraphK k φ hvars).neighborFinset (.brOcc x t)).filter fun u =>
          (∃ j : Fin m, v j = u) ∧ ¬ satCutToCK k φ u (.brOcc x t)) ⊆
        {nextOccK k φ x t} := by
        intro u hu
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, hv_mem] at hu
        rcases hu with ⟨hadj, hon, _⟩
        have hmem := (mem_hardKNbrs_iff k hk φ hvars (.brOcc x t) u).mpr hadj
        simp only [hardKNbrs] at hmem
        have hprev_off : ¬ onCycleK α (prevOccK k hk φ x t) := by
          unfold prevOccK
          split_ifs <;> simp [onCycleK, hne_b]
        split_ifs at hmem with hlt
        · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with rfl | (rfl | rfl) | ⟨d, rfl⟩
          · simp [onCycleK] at hon
          · exact absurd hon hprev_off
          · exact Finset.mem_singleton_self _
          · simp [onCycleK] at hon
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with (rfl | rfl) | ⟨d, rfl⟩
          · exact absurd hon hprev_off
          · exact Finset.mem_singleton_self _
          · simp [onCycleK] at hon
      calc _ ≤ ({nextOccK k φ x t} : Finset _).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ k - 1 := by omega
    | drain x d =>
      by_cases hbx : x.2.1 = α x.1
      · have hsub : (((hardGraphK k φ hvars).neighborFinset (.drain x d)).filter fun u =>
            (∃ j : Fin m, v j = u) ∧ ¬ satCutToCK k φ u (.drain x d)) ⊆
          (Finset.univ.filter fun t : Fin (2 * k - 2) =>
            decide (t.val < k - 1) = !(decide (d.val < k - 1))).image (HardVertK.brOcc x) := by
          intro u hu
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
          rcases hu with ⟨hadj, _, hncut⟩
          have hmem := (mem_hardKNbrs_iff k hk φ hvars (.drain x d) u).mpr hadj
          simp only [hardKNbrs, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨t, rfl⟩
          simp only [satCutToCK, true_and] at hncut
          refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩, rfl⟩
          cases h1 : decide (t.val < k - 1) <;> cases h2 : decide (d.val < k - 1) <;> simp_all
        calc _ ≤ ((Finset.univ.filter fun t : Fin (2 * k - 2) =>
              decide (t.val < k - 1) = !(decide (d.val < k - 1))).image (HardVertK.brOcc x)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun t : Fin (2 * k - 2) =>
              decide (t.val < k - 1) = !(decide (d.val < k - 1))).card := Finset.card_image_le
          _ = k - 1 := card_fin_half_eq k hk (!(decide (d.val < k - 1)))
      · have hempty : (((hardGraphK k φ hvars).neighborFinset (.drain x d)).filter fun u =>
            (∃ j : Fin m, v j = u) ∧ ¬ satCutToCK k φ u (.drain x d)) = ∅ := by
          ext u
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, hv_mem, Finset.notMem_empty,
            iff_false, not_and]
          intro hadj hon _
          have hmem := (mem_hardKNbrs_iff k hk φ hvars (.drain x d) u).mpr hadj
          simp only [hardKNbrs, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨t, rfl⟩
          exact hbx (by simpa [onCycleK] using hon)
        rw [hempty, Finset.card_empty]; omega
  exact ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, satCutToCK k φ,
    hM_acc, hM_disj, hcapC, hcapR⟩

/-! ## Section 4: Backward Direction (`CutCoverOddCycle (hardGraphK k φ hvars) k → φ.Satisfiable`) -/

private def skelColorK {k : ℕ} {φ : Formula} : HardVertK k φ → Bool
  | .inV _ | .outV _ => false
  | .linkV _ | .backV _ | .brS0 _ _ => true
  | .brOcc _ t => decide (t.val % 2 = 1)
  | _ => false

private theorem skelColorK_eq_of_hardAdjKDir {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    {u w : HardVertK k φ} (hu : isHeavyK u) (hw : isHeavyK w)
    (hdir : hardAdjKDir k φ hvars u w) (hcol : skelColorK u = skelColorK w) :
    u = .backV false ∧ w = .backV true := by
  cases u <;> cases w <;> simp only [isHeavyK, hardAdjKDir, skelColorK] at hu hw hdir hcol
  all_goals try cases hcol
  · rcases hdir with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases hdir with ⟨_, _, _, ht⟩; simp [ht] at hcol
  · rcases hdir with ⟨_, _, ht⟩; simp only [decide_eq_false_iff_not] at hcol; omega
  · rcases hdir with ⟨_, hstep⟩ | ⟨_, _, _, ht, hs⟩
    · simp only [decide_eq_decide] at hcol; omega
    · simp only [hs, Nat.zero_mod, Nat.zero_ne_one, decide_false, decide_eq_false_iff_not] at hcol; omega

private theorem skelColorK_eq_of_adj {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    {u w : HardVertK k φ} (hu : isHeavyK u) (hw : isHeavyK w)
    (hadj : (hardGraphK k φ hvars).Adj u w) (hcol : skelColorK u = skelColorK w) :
    (u = .backV false ∧ w = .backV true) ∨ (u = .backV true ∧ w = .backV false) := by
  rcases hadj with hdir | hdir
  · exact Or.inl (skelColorK_eq_of_hardAdjKDir hk hvars hu hw hdir hcol)
  · rcases skelColorK_eq_of_hardAdjKDir hk hvars hw hu hdir hcol.symm with ⟨rfl, rfl⟩
    exact Or.inr ⟨rfl, rfl⟩

private theorem oddCycle_exists_same_color {α : Type*} {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (v : Fin m → α) (c : α → Bool) :
    ∃ i : Fin m, c (v i) = c (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  by_contra hall
  push_neg at hall
  have hflip : ∀ i : Fin m, c (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) = !(c (v i)) := by
    intro i
    have hne := hall i
    cases h1 : c (v i) <;> cases h2 : c (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) <;> simp_all
  have hwalk : ∀ r : ℕ, c (v ⟨r % m, Nat.mod_lt _ (by omega)⟩) =
      if r % 2 = 0 then c (v ⟨0, by omega⟩) else !(c (v ⟨0, by omega⟩)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hmod : (r + 1) % m = (r % m + 1) % m := by simp [Nat.add_mod]
      have hstep := hflip ⟨r % m, Nat.mod_lt _ (by omega)⟩
      have hidx : (⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(r % m + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
      rw [hidx, hstep, ih]
      split_ifs with h1 h2
      · omega
      · rfl
      · simp
      · omega
  have hm0 := hwalk m
  simp only [Nat.mod_self] at hm0
  have hmod2 : m % 2 = 1 := by rcases hodd with ⟨t, rfl⟩; omega
  rw [if_neg (by omega)] at hm0
  cases hc : c (v ⟨0, by omega⟩) <;> simp [hc] at hm0

private theorem heavy_nbrs_subset_two {k : ℕ} {φ : Formula} (hvars : 0 < φ.numVars)
    {u w₁ w₂ : HardVertK k φ}
    (hspec : ∀ z, (hardGraphK k φ hvars).Adj u z → isHeavyK z → z = w₁ ∨ z = w₂)
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → HardVertK k φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, (hardGraphK k φ hvars).Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_heavy : ∀ i : Fin m, isHeavyK (v i))
    (hon : ∃ i : Fin m, v i = u) :
    (∃ j : Fin m, v j = w₁) ∧ (∃ j : Fin m, v j = w₂) := by
  rcases hon with ⟨i, rfl⟩
  let iprev : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  let inext : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext_adj : (hardGraphK k φ hvars).Adj (v i) (v inext) := hv_adj i
  have hprev_adj : (hardGraphK k φ hvars).Adj (v i) (v iprev) := by
    have hstep := hv_adj iprev
    have heq : (⟨(iprev.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
      apply Fin.ext
      dsimp only [iprev]
      by_cases hi0 : i.val = 0
      · rw [hi0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
      · have : (i.val + m - 1) % m = i.val - 1 := by
          rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [this, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    rw [heq] at hstep
    exact hstep.symm
  have hne : v iprev ≠ v inext := by
    intro heq
    have hidx := congrArg Fin.val (hv_inj heq)
    dsimp only [iprev, inext] at hidx
    by_cases hi0 : i.val = 0
    · rw [hi0] at hidx; simp only [Nat.zero_add] at hidx
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
    · by_cases hilast : i.val + 1 = m
      · have h1 : (i.val + m - 1) % m = m - 2 := by
          rw [show i.val + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, hilast, Nat.mod_self] at hidx; omega
      · have h1 : (i.val + m - 1) % m = i.val - 1 := by
          rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.mod_eq_of_lt (by omega)] at hidx; omega
  have hp := hspec (v iprev) hprev_adj (hv_heavy iprev)
  have hq := hspec (v inext) hnext_adj (hv_heavy inext)
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact absurd (hp.trans hq.symm) hne
  · exact ⟨⟨iprev, hp⟩, ⟨inext, hq⟩⟩
  · exact ⟨⟨inext, hq⟩, ⟨iprev, hp⟩⟩
  · exact absurd (hp.trans hq.symm) hne

private theorem not_three_nbrs_on_induced_cycle {α : Type*} {G : SimpleGraph α}
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → α}
    (hv_ind : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    {u a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : ∃ i : Fin m, v i = u)
    (ha : ∃ j : Fin m, v j = a) (hb : ∃ j : Fin m, v j = b) (hc : ∃ j : Fin m, v j = c)
    (hadja : G.Adj u a) (hadjb : G.Adj u b) (hadjc : G.Adj u c) : False := by
  rcases hu with ⟨i, rfl⟩
  rcases ha with ⟨ja, rfl⟩
  rcases hb with ⟨jb, rfl⟩
  rcases hc with ⟨jc, rfl⟩
  rcases hv_ind i ja hadja with rfl | rfl <;>
  rcases hv_ind i jb hadjb with rfl | rfl <;>
  rcases hv_ind i jc hadjc with rfl | rfl <;>
  first
  | exact hab rfl
  | exact hac rfl
  | exact hbc rfl

private theorem heavy_nbrs_backV_true {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    (z : HardVertK k φ) (hadj : (hardGraphK k φ hvars).Adj (.backV true) z) (hz : isHeavyK z) :
    z = .backV false ∨ z = .inV ⟨0, hvars⟩ := by
  have hmem := (mem_hardKNbrs_iff k hk φ hvars (.backV true) z).mpr hadj
  simp only [hardKNbrs, ↓reduceIte, Bool.not_true, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with (rfl | rfl) | ⟨l, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl rfl
  · simp [isHeavyK] at hz

private theorem heavy_nbrs_linkV {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    (j : Fin (φ.numVars - 1)) (z : HardVertK k φ)
    (hadj : (hardGraphK k φ hvars).Adj (.linkV j) z) (hz : isHeavyK z) :
    z = .outV ⟨j.val, by omega⟩ ∨ z = .inV ⟨j.val + 1, by omega⟩ := by
  have hmem := (mem_hardKNbrs_iff k hk φ hvars (.linkV j) z).mpr hadj
  simp only [hardKNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with (rfl | rfl) | ⟨l, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [isHeavyK] at hz

private theorem heavy_nbrs_brS0 {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    (i : Fin φ.numVars) (b : Bool) (z : HardVertK k φ)
    (hadj : (hardGraphK k φ hvars).Adj (.brS0 i b) z) (hz : isHeavyK z) :
    z = .inV i ∨ z = branchAfterS0K k hk φ i b := by
  have hmem := (mem_hardKNbrs_iff k hk φ hvars (.brS0 i b) z).mpr hadj
  simp only [hardKNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with (rfl | rfl) | ⟨l, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [isHeavyK] at hz

private theorem heavy_nbrs_brOcc {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    (x : OccIdx φ) (t : Fin (2 * k - 2)) (z : HardVertK k φ)
    (hadj : (hardGraphK k φ hvars).Adj (.brOcc x t) z) (hz : isHeavyK z) :
    z = prevOccK k hk φ x t ∨ z = nextOccK k φ x t := by
  have hmem := (mem_hardKNbrs_iff k hk φ hvars (.brOcc x t) z).mpr hadj
  simp only [hardKNbrs] at hmem
  split_ifs at hmem
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with rfl | (rfl | rfl) | ⟨d, rfl⟩
    · simp [isHeavyK] at hz
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [isHeavyK] at hz
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with (rfl | rfl) | ⟨d, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [isHeavyK] at hz

private theorem heavy_nbrs_inV {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    (i : Fin φ.numVars) (z : HardVertK k φ)
    (hadj : (hardGraphK k φ hvars).Adj (.inV i) z) (hz : isHeavyK z) :
    z = inPredK k φ i ∨ z = .brS0 i false ∨ z = .brS0 i true := by
  have hmem := (mem_hardKNbrs_iff k hk φ hvars (.inV i) z).mpr hadj
  simp only [hardKNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with (rfl | rfl | rfl) | ⟨l, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · simp [isHeavyK] at hz

private theorem heavy_nbrs_outV {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    (i : Fin φ.numVars) (z : HardVertK k φ)
    (hadj : (hardGraphK k φ hvars).Adj (.outV i) z) (hz : isHeavyK z) :
    z = branchEndK k hk φ i false ∨ z = branchEndK k hk φ i true ∨ z = outSuccK k φ i := by
  have hmem := (mem_hardKNbrs_iff k hk φ hvars (.outV i) z).mpr hadj
  simp only [hardKNbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with (rfl | rfl | rfl) | ⟨l, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · simp [isHeavyK] at hz

private theorem branch_fwd_propagate {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → HardVertK k φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, (hardGraphK k φ hvars).Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_heavy : ∀ i : Fin m, isHeavyK (v i))
    (i : Fin φ.numVars) (b : Bool) (hs0 : ∃ j : Fin m, v j = .brS0 i b) :
    (∀ (q : Fin (occCount φ i b)) (t : Fin (2 * k - 2)),
      ∃ j : Fin m, v j = .brOcc ⟨i, b, q⟩ t) ∧
    (∃ j : Fin m, v j = branchEndK k hk φ i b) ∧
    (∃ j : Fin m, v j = .outV i) := by
  have hafter : ∃ j : Fin m, v j = branchAfterS0K k hk φ i b :=
    (heavy_nbrs_subset_two hvars (heavy_nbrs_brS0 hk hvars i b) hm hv_inj hv_adj hv_heavy hs0).2
  by_cases hr : 0 < occCount φ i b
  · have hpos : ∀ (idx : ℕ) (hidx : idx < occCount φ i b * (2 * k - 2)),
        ∃ j : Fin m, v j = .brOcc ⟨i, b, ⟨idx / (2 * k - 2), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)⟩⟩
          ⟨idx % (2 * k - 2), Nat.mod_lt _ (by omega)⟩ := by
      intro idx
      induction idx with
      | zero =>
        intro _
        simpa [branchAfterS0K, dif_pos hr] using hafter
      | succ idx ih =>
        intro hidx
        have hprev := ih (by omega)
        have hstep := (heavy_nbrs_subset_two hvars
          (heavy_nbrs_brOcc hk hvars _ _) hm hv_inj hv_adj hv_heavy hprev).2
        unfold nextOccK at hstep
        by_cases ht : idx % (2 * k - 2) + 1 < 2 * k - 2
        · rw [dif_pos ht] at hstep
          have hqeq : (idx + 1) / (2 * k - 2) = idx / (2 * k - 2) := by
            have := Nat.div_add_mod idx (2 * k - 2)
            have h1 : idx + 1 = (2 * k - 2) * (idx / (2 * k - 2)) + (idx % (2 * k - 2) + 1) := by omega
            rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht]; omega
          have hteq : (idx + 1) % (2 * k - 2) = idx % (2 * k - 2) + 1 := by
            have := Nat.div_add_mod idx (2 * k - 2)
            have h1 : idx + 1 = (2 * k - 2) * (idx / (2 * k - 2)) + (idx % (2 * k - 2) + 1) := by omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
          rcases hstep with ⟨j, hj⟩
          exact ⟨j, hj.trans (congrArg₂ HardVertK.brOcc
            (eq_occIdx_of_parts rfl rfl (by dsimp; exact hqeq.symm))
            (Fin.ext (by dsimp; exact hteq.symm)))⟩
        · have hmod_end : idx % (2 * k - 2) = 2 * k - 3 := by
            have := Nat.mod_lt idx (show 0 < 2 * k - 2 by omega); omega
          have hdiv_lt : idx / (2 * k - 2) + 1 < occCount φ i b := by
            have := Nat.div_add_mod idx (2 * k - 2)
            have hmul : (idx / (2 * k - 2) + 1) * (2 * k - 2) = idx + 1 := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
            nlinarith
          rw [dif_neg ht, dif_pos hdiv_lt] at hstep
          have hqeq : (idx + 1) / (2 * k - 2) = idx / (2 * k - 2) + 1 := by
            have := Nat.div_add_mod idx (2 * k - 2)
            have h1 : idx + 1 = (2 * k - 2) * (idx / (2 * k - 2) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [h1, Nat.mul_div_right _ (by omega)]
          have hteq : (idx + 1) % (2 * k - 2) = 0 := by
            have := Nat.div_add_mod idx (2 * k - 2)
            have h1 : idx + 1 = (2 * k - 2) * (idx / (2 * k - 2) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [h1, Nat.mul_mod_right]
          rcases hstep with ⟨j, hj⟩
          exact ⟨j, hj.trans (congrArg₂ HardVertK.brOcc
            (eq_occIdx_of_parts rfl rfl (by dsimp; exact hqeq.symm))
            (Fin.ext (by dsimp; exact hteq.symm)))⟩
    have hall : ∀ (q : Fin (occCount φ i b)) (t : Fin (2 * k - 2)),
        ∃ j : Fin m, v j = .brOcc ⟨i, b, q⟩ t := by
      intro q t
      have hidx : q.val * (2 * k - 2) + t.val < occCount φ i b * (2 * k - 2) := by
        have h1 : (q.val + 1) * (2 * k - 2) ≤ occCount φ i b * (2 * k - 2) :=
          Nat.mul_le_mul_right _ q.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h := hpos (q.val * (2 * k - 2) + t.val) hidx
      have hqeq : (q.val * (2 * k - 2) + t.val) / (2 * k - 2) = q.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.isLt]; omega
      have hteq : (q.val * (2 * k - 2) + t.val) % (2 * k - 2) = t.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      rcases h with ⟨j, hj⟩
      exact ⟨j, hj.trans (congrArg₂ HardVertK.brOcc
        (eq_occIdx_of_parts rfl rfl (by dsimp; exact hqeq))
        (Fin.ext (by dsimp; exact hteq)))⟩
    have hend : ∃ j : Fin m, v j = branchEndK k hk φ i b := by
      simp only [branchEndK, dif_pos hr]
      exact hall ⟨occCount φ i b - 1, by omega⟩ ⟨2 * k - 3, by omega⟩
    have hout : ∃ j : Fin m, v j = .outV i := by
      have hlast := hall ⟨occCount φ i b - 1, by omega⟩ ⟨2 * k - 3, by omega⟩
      have hstep := (heavy_nbrs_subset_two hvars
        (heavy_nbrs_brOcc hk hvars _ _) hm hv_inj hv_adj hv_heavy hlast).2
      simpa [nextOccK, show ¬ (2 * k - 3 + 1 < 2 * k - 2) by omega,
        show ¬ (occCount φ i b - 1 + 1 < occCount φ i b) by omega] using hstep
    exact ⟨hall, hend, hout⟩
  · refine ⟨fun q => absurd q.isLt (by omega), ?_, ?_⟩
    · simpa [branchEndK, dif_neg hr] using hs0
    · simpa [branchAfterS0K, dif_neg hr] using hafter

private theorem branch_bwd_propagate {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    {m : ℕ} (hm : 3 ≤ m) {v : Fin m → HardVertK k φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, (hardGraphK k φ hvars).Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_heavy : ∀ i : Fin m, isHeavyK (v i))
    (i : Fin φ.numVars) (b : Bool) (hend : ∃ j : Fin m, v j = branchEndK k hk φ i b) :
    ∃ j : Fin m, v j = .brS0 i b := by
  by_cases hr : 0 < occCount φ i b
  · simp only [branchEndK, dif_pos hr] at hend
    have hstep_bwd : ∀ (idx : ℕ) (hidx : idx < occCount φ i b * (2 * k - 2)),
        (∃ j : Fin m, v j = .brOcc ⟨i, b, ⟨idx / (2 * k - 2), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)⟩⟩
          ⟨idx % (2 * k - 2), Nat.mod_lt _ (by omega)⟩) →
        ∃ j : Fin m, v j = .brS0 i b := by
      intro idx
      induction idx with
      | zero =>
        intro _ h0
        have hprev := (heavy_nbrs_subset_two hvars
          (heavy_nbrs_brOcc hk hvars _ _) hm hv_inj hv_adj hv_heavy h0).1
        simpa [prevOccK] using hprev
      | succ idx ih =>
        intro hidx hcurr
        have hprev := (heavy_nbrs_subset_two hvars
          (heavy_nbrs_brOcc hk hvars _ _) hm hv_inj hv_adj hv_heavy hcurr).1
        refine ih (by omega) ?_
        unfold prevOccK at hprev
        by_cases ht : (idx + 1) % (2 * k - 2) = 0
        · have hdiv_pos : 0 < (idx + 1) / (2 * k - 2) := by
            by_contra h0
            have hq0 : (idx + 1) / (2 * k - 2) = 0 := Nat.eq_zero_of_not_pos h0
            have hdm := Nat.div_add_mod (idx + 1) (2 * k - 2)
            simp [hq0, ht] at hdm
          rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; exact hdiv_pos)] at hprev
          have h2 : idx = (2 * k - 2) * ((idx + 1) / (2 * k - 2) - 1) + (2 * k - 3) := by
            have h1 := Nat.div_add_mod (idx + 1) (2 * k - 2)
            have : (2 * k - 2) * ((idx + 1) / (2 * k - 2) - 1) + (2 * k - 2) =
                (2 * k - 2) * ((idx + 1) / (2 * k - 2)) := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hdiv_pos]
            omega
          have hqeq : idx / (2 * k - 2) = (idx + 1) / (2 * k - 2) - 1 := by
            conv_lhs => rw [h2]
            rw [Nat.mul_add_div (show 0 < 2 * k - 2 by omega),
              Nat.div_eq_of_lt (show 2 * k - 3 < 2 * k - 2 by omega), Nat.add_zero]
          have hteq : idx % (2 * k - 2) = 2 * k - 3 := by
            conv_lhs => rw [h2]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rcases hprev with ⟨j, hj⟩
          exact ⟨j, hj.trans (congrArg₂ HardVertK.brOcc
            (eq_occIdx_of_parts rfl rfl (by dsimp; exact hqeq.symm))
            (Fin.ext (by dsimp; exact hteq.symm)))⟩
        · rw [dif_pos (by dsimp; omega)] at hprev
          have hlt := Nat.mod_lt (idx + 1) (show 0 < 2 * k - 2 by omega)
          have h2 : idx = (2 * k - 2) * ((idx + 1) / (2 * k - 2)) + ((idx + 1) % (2 * k - 2) - 1) := by
            have h1 := Nat.div_add_mod (idx + 1) (2 * k - 2); omega
          have hqeq : idx / (2 * k - 2) = (idx + 1) / (2 * k - 2) := by
            conv_lhs => rw [h2]
            rw [Nat.mul_add_div (show 0 < 2 * k - 2 by omega),
              Nat.div_eq_of_lt (show (idx + 1) % (2 * k - 2) - 1 < 2 * k - 2 by omega), Nat.add_zero]
          have hteq : idx % (2 * k - 2) = (idx + 1) % (2 * k - 2) - 1 := by
            conv_lhs => rw [h2]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rcases hprev with ⟨j, hj⟩
          exact ⟨j, hj.trans (congrArg₂ HardVertK.brOcc
            (eq_occIdx_of_parts rfl rfl (by dsimp; exact hqeq.symm))
            (Fin.ext (by dsimp; exact hteq.symm)))⟩
    have hlast_idx : (occCount φ i b - 1) * (2 * k - 2) + (2 * k - 3) <
        occCount φ i b * (2 * k - 2) := by
      have : (occCount φ i b - 1) * (2 * k - 2) + (2 * k - 2) =
          occCount φ i b * (2 * k - 2) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hr]
      omega
    refine hstep_bwd ((occCount φ i b - 1) * (2 * k - 2) + (2 * k - 3)) hlast_idx ?_
    have hqeq : ((occCount φ i b - 1) * (2 * k - 2) + (2 * k - 3)) / (2 * k - 2) =
        occCount φ i b - 1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
    have hteq : ((occCount φ i b - 1) * (2 * k - 2) + (2 * k - 3)) % (2 * k - 2) = 2 * k - 3 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rcases hend with ⟨j, hj⟩
    exact ⟨j, hj.trans (congrArg₂ HardVertK.brOcc
      (eq_occIdx_of_parts rfl rfl (by dsimp; exact hqeq.symm))
      (Fin.ext (by dsimp; exact hteq.symm)))⟩
  · simpa [branchEndK, dif_neg hr] using hend

private theorem oddCycle_forces_branch {k : ℕ} (hk : 2 ≤ k) {φ : Formula} (hvars : 0 < φ.numVars)
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {v : Fin m → HardVertK k φ}
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, (hardGraphK k φ hvars).Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_ind : ∀ i j : Fin m, (hardGraphK k φ hvars).Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hv_heavy : ∀ i : Fin m, isHeavyK (v i)) :
    ∃ α : Fin φ.numVars → Bool,
      ∀ (i : Fin φ.numVars) (q : Fin (occCount φ i (α i))) (t : Fin (2 * k - 2)),
        ∃ j : Fin m, v j = .brOcc ⟨i, α i, q⟩ t := by
  classical
  -- Step 1: odd cycle in H_k must use the unique monochromatic edge (backV false, backV true).
  obtain ⟨p, hp⟩ := oddCycle_exists_same_color hm hodd v skelColorK
  have hback_true : ∃ j : Fin m, v j = .backV true := by
    have hadj := hv_adj p
    rcases skelColorK_eq_of_adj hk hvars (hv_heavy p) (hv_heavy _) hadj hp with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨⟨(p.val + 1) % m, Nat.mod_lt _ (by omega)⟩, h2⟩
    · exact ⟨p, h1⟩
  have hin0 : ∃ j : Fin m, v j = .inV ⟨0, hvars⟩ :=
    (heavy_nbrs_subset_two hvars (heavy_nbrs_backV_true hk hvars) hm hv_inj hv_adj hv_heavy hback_true).2
  -- Step 2: by induction on i < φ.numVars, both inPredK i and inV i lie on C,
  -- forcing a unique branch b for variable i to lie completely on C.
  have hinv : ∀ (idx : ℕ) (hidx : idx < φ.numVars),
      (∃ j : Fin m, v j = inPredK k φ ⟨idx, hidx⟩) ∧
      (∃ j : Fin m, v j = .inV ⟨idx, hidx⟩) := by
    intro idx
    induction idx with
    | zero =>
      intro _
      exact ⟨by simpa [inPredK] using hback_true, hin0⟩
    | succ idx ih =>
      intro hidx
      rcases ih (by omega) with ⟨hpred, hin⟩
      let i : Fin φ.numVars := ⟨idx, by omega⟩
      -- inV i has 2 distinct heavy neighbors on C among {inPredK i, brS0 i false, brS0 i true},
      -- so at least one of brS0 i false, brS0 i true is on C.
      have hsome_br : (∃ j : Fin m, v j = .brS0 i false) ∨ (∃ j : Fin m, v j = .brS0 i true) := by
        rcases hin with ⟨pi, hpi⟩
        let pprev : Fin m := ⟨(pi.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        let pnext : Fin m := ⟨(pi.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        have hadj_next : (hardGraphK k φ hvars).Adj (.inV i) (v pnext) := by
          rw [← hpi]; exact hv_adj pi
        have hadj_prev : (hardGraphK k φ hvars).Adj (.inV i) (v pprev) := by
          rw [← hpi]
          have hst := hv_adj pprev
          have heq : (⟨(pprev.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = pi := by
            apply Fin.ext; dsimp only [pprev]
            by_cases h0 : pi.val = 0
            · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
            · have : (pi.val + m - 1) % m = pi.val - 1 := by
                rw [show pi.val + m - 1 = (pi.val - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [this, show pi.val - 1 + 1 = pi.val by omega, Nat.mod_eq_of_lt pi.isLt]
          rw [heq] at hst; exact hst.symm
        have hne : v pprev ≠ v pnext := by
          intro heq
          have hv := congrArg Fin.val (hv_inj heq); dsimp only [pprev, pnext] at hv
          by_cases h0 : pi.val = 0
          · rw [h0] at hv; simp only [Nat.zero_add] at hv
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · by_cases hlast : pi.val + 1 = m
            · have : (pi.val + m - 1) % m = m - 2 := by
                rw [show pi.val + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [this, hlast, Nat.mod_self] at hv; omega
            · have : (pi.val + m - 1) % m = pi.val - 1 := by
                rw [show pi.val + m - 1 = (pi.val - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [this, Nat.mod_eq_of_lt (by omega)] at hv; omega
        rcases heavy_nbrs_inV hk hvars i (v pprev) hadj_prev (hv_heavy pprev) with h1 | h1 | h1
        · rcases heavy_nbrs_inV hk hvars i (v pnext) hadj_next (hv_heavy pnext) with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · exact Or.inl ⟨pnext, h2⟩
          · exact Or.inr ⟨pnext, h2⟩
        · exact Or.inl ⟨pprev, h1⟩
        · exact Or.inr ⟨pprev, h1⟩
      -- Both branches cannot be on C, since inV i is adjacent to inPredK i, brS0 i false, brS0 i true.
      have hnot_both : ¬ ((∃ j : Fin m, v j = .brS0 i false) ∧ (∃ j : Fin m, v j = .brS0 i true)) := by
        rintro ⟨hf, ht⟩
        have hadj_pred : (hardGraphK k φ hvars).Adj (.inV i) (inPredK k φ i) := by
          rw [← mem_hardKNbrs_iff k hk φ hvars]; simp [hardKNbrs]
        have hadj_f : (hardGraphK k φ hvars).Adj (.inV i) (.brS0 i false) := by
          rw [← mem_hardKNbrs_iff k hk φ hvars]; simp [hardKNbrs]
        have hadj_t : (hardGraphK k φ hvars).Adj (.inV i) (.brS0 i true) := by
          rw [← mem_hardKNbrs_iff k hk φ hvars]; simp [hardKNbrs]
        have hne_pf : inPredK k φ i ≠ .brS0 i false := by
          unfold inPredK; split_ifs <;> simp
        have hne_pt : inPredK k φ i ≠ .brS0 i true := by
          unfold inPredK; split_ifs <;> simp
        exact not_three_nbrs_on_induced_cycle hm hv_ind hne_pf hne_pt (by simp)
          hin hpred hf ht hadj_pred hadj_f hadj_t
      -- Pick the unique branch b on C; propagate to outV i; rule out branchEndK i (!b); force outSuccK i = linkV idx.
      have hout_succ : ∃ j : Fin m, v j = outSuccK k φ i := by
        obtain ⟨b, hb_on, hnb_off⟩ : ∃ b : Bool,
            (∃ j : Fin m, v j = .brS0 i b) ∧ ¬ (∃ j : Fin m, v j = .brS0 i (!b)) := by
          rcases hsome_br with hf | ht
          · exact ⟨false, hf, fun ht => hnot_both ⟨hf, ht⟩⟩
          · exact ⟨true, ht, fun hf => hnot_both ⟨hf, ht⟩⟩
        have ⟨_, _, hout⟩ := branch_fwd_propagate hk hvars hm hv_inj hv_adj hv_heavy i b hb_on
        have hnot_other_end : ¬ (∃ j : Fin m, v j = branchEndK k hk φ i (!b)) := fun hend =>
          hnb_off (branch_bwd_propagate hk hvars hm hv_inj hv_adj hv_heavy i (!b) hend)
        -- outV i has heavy neighbors {branchEndK i b, branchEndK i (!b), outSuccK i}, and branchEndK i (!b) is off C!
        have hout_spec : ∀ z, (hardGraphK k φ hvars).Adj (.outV i) z → isHeavyK z →
            (∃ j : Fin m, v j = z) → z = branchEndK k hk φ i b ∨ z = outSuccK k φ i := by
          intro z hadj hz hzon
          rcases heavy_nbrs_outV hk hvars i z hadj hz with rfl | rfl | rfl
          · cases b
            · exact Or.inl rfl
            · exact absurd hzon hnot_other_end
          · cases b
            · exact absurd hzon hnot_other_end
            · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hout with ⟨po, hpo⟩
        let pprev : Fin m := ⟨(po.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        let pnext : Fin m := ⟨(po.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        have hadj_next : (hardGraphK k φ hvars).Adj (.outV i) (v pnext) := by
          rw [← hpo]; exact hv_adj po
        have hadj_prev : (hardGraphK k φ hvars).Adj (.outV i) (v pprev) := by
          rw [← hpo]
          have hst := hv_adj pprev
          have heq : (⟨(pprev.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = po := by
            apply Fin.ext; dsimp only [pprev]
            by_cases h0 : po.val = 0
            · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
            · have : (po.val + m - 1) % m = po.val - 1 := by
                rw [show po.val + m - 1 = (po.val - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [this, show po.val - 1 + 1 = po.val by omega, Nat.mod_eq_of_lt po.isLt]
          rw [heq] at hst; exact hst.symm
        have hne : v pprev ≠ v pnext := by
          intro heq
          have hv := congrArg Fin.val (hv_inj heq); dsimp only [pprev, pnext] at hv
          by_cases h0 : po.val = 0
          · rw [h0] at hv; simp only [Nat.zero_add] at hv
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
          · by_cases hlast : po.val + 1 = m
            · have : (po.val + m - 1) % m = m - 2 := by
                rw [show po.val + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [this, hlast, Nat.mod_self] at hv; omega
            · have : (po.val + m - 1) % m = po.val - 1 := by
                rw [show po.val + m - 1 = (po.val - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              rw [this, Nat.mod_eq_of_lt (by omega)] at hv; omega
        rcases hout_spec (v pprev) hadj_prev (hv_heavy pprev) ⟨pprev, rfl⟩ with h1 | h1
        · rcases hout_spec (v pnext) hadj_next (hv_heavy pnext) ⟨pnext, rfl⟩ with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · exact ⟨pnext, h2⟩
        · exact ⟨pprev, h1⟩
      have hlink : ∃ j : Fin m, v j = .linkV ⟨idx, by omega⟩ := by
        simpa [outSuccK, i, show idx + 1 < φ.numVars from hidx] using hout_succ
      have hin_next : ∃ j : Fin m, v j = .inV ⟨idx + 1, hidx⟩ :=
        (heavy_nbrs_subset_two hvars (heavy_nbrs_linkV hk hvars ⟨idx, by omega⟩) hm hv_inj hv_adj hv_heavy hlink).2
      refine ⟨?_, hin_next⟩
      simpa [inPredK] using hlink
  -- Step 3: for every variable i, extract a branch α i on C.
  have hhas_br : ∀ i : Fin φ.numVars, ∃ b : Bool, ∃ j : Fin m, v j = .brS0 i b := by
    intro i
    have hin := (hinv i.val i.isLt).2
    rcases hin with ⟨pi, hpi⟩
    let pprev : Fin m := ⟨(pi.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    let pnext : Fin m := ⟨(pi.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hadj_next : (hardGraphK k φ hvars).Adj (.inV i) (v pnext) := by
      rw [← hpi]; exact hv_adj pi
    have hadj_prev : (hardGraphK k φ hvars).Adj (.inV i) (v pprev) := by
      rw [← hpi]
      have hst := hv_adj pprev
      have heq : (⟨(pprev.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = pi := by
        apply Fin.ext; dsimp only [pprev]
        by_cases h0 : pi.val = 0
        · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
        · have : (pi.val + m - 1) % m = pi.val - 1 := by
            rw [show pi.val + m - 1 = (pi.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [this, show pi.val - 1 + 1 = pi.val by omega, Nat.mod_eq_of_lt pi.isLt]
      rw [heq] at hst; exact hst.symm
    have hne : v pprev ≠ v pnext := by
      intro heq
      have hv := congrArg Fin.val (hv_inj heq); dsimp only [pprev, pnext] at hv
      by_cases h0 : pi.val = 0
      · rw [h0] at hv; simp only [Nat.zero_add] at hv
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · by_cases hlast : pi.val + 1 = m
        · have : (pi.val + m - 1) % m = m - 2 := by
            rw [show pi.val + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [this, hlast, Nat.mod_self] at hv; omega
        · have : (pi.val + m - 1) % m = pi.val - 1 := by
            rw [show pi.val + m - 1 = (pi.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [this, Nat.mod_eq_of_lt (by omega)] at hv; omega
    rcases heavy_nbrs_inV hk hvars i (v pprev) hadj_prev (hv_heavy pprev) with h1 | h1 | h1
    · rcases heavy_nbrs_inV hk hvars i (v pnext) hadj_next (hv_heavy pnext) with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact ⟨false, pnext, h2⟩
      · exact ⟨true, pnext, h2⟩
    · exact ⟨false, pprev, h1⟩
    · exact ⟨true, pprev, h1⟩
  let α : Fin φ.numVars → Bool := fun i => Classical.choose (hhas_br i)
  refine ⟨α, fun i q t => ?_⟩
  exact (branch_fwd_propagate hk hvars hm hv_inj hv_adj hv_heavy i (α i) (Classical.choose_spec (hhas_br i))).1 q t

private theorem card_fin_lt_half_k (k : ℕ) (hk : 2 ≤ k) :
    (Finset.univ.filter fun t : Fin (2 * k - 2) => t.val < k / 2).card = k / 2 := by
  symm
  conv_lhs => rw [← Fintype.card_fin (k / 2), ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin (k / 2)) _ => (⟨i.val, by omega⟩ : Fin (2 * k - 2)))
    ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt
  · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨⟨t.val, ht⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Backward direction of the general-`k` reduction: any cut-cover induced odd cycle in
`hardGraphK k φ hvars` forces `φ` to be satisfiable. -/
theorem satisfiable_of_cutCoverOddCycle_hardGraphK
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (hcc : CutCoverOddCycle (hardGraphK k φ hvars) k) :
    φ.Satisfiable := by
  classical
  rcases hcc with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_deg, M, cutToC, hM_acc, hM_disj,
    hcapC, hcapR⟩
  have hv_heavy : ∀ i : Fin m, isHeavyK (v i) := fun i =>
    (two_mul_le_degree_iff k hk φ hvars (v i)).mp (hv_deg i)
  obtain ⟨α, hα_onC⟩ := oddCycle_forces_branch hk hvars hm hodd hv_inj hv_adj hv_ind hv_heavy
  refine ⟨α, fun c => ?_⟩
  by_contra hbad
  push_neg at hbad
  let x : Fin 3 → OccIdx φ := occIdxOf φ c
  have hx_inj : Function.Injective x := occIdxOf_injective φ c
  have hx_clause : ∀ j : Fin 3, (occPair φ (x j)).1 = c := fun j => by simp [x]
  have hx_onC : ∀ (j : Fin 3) (t : Fin (2 * k - 2)), ∃ p : Fin m, v p = .brOcc (x j) t := by
    intro j t
    have hsp := occPair_spec φ (x j)
    have hp1 : (occPair φ (x j)).1 = c := hx_clause j
    have hp2 : (occPair φ (x j)).2 = j := by simp [x]
    rw [hp1, hp2] at hsp
    have hne := hbad j
    rw [hsp] at hne
    have hbx : (x j).2.1 = α (x j).1 := by
      cases hb : (x j).2.1 <;> simp_all
    have hon := hα_onC (x j).1 ⟨(x j).2.2.val, by rw [← hbx]; exact (x j).2.2.isLt⟩ t
    rcases hon with ⟨p, hp⟩
    refine ⟨p, hp.trans (congrArg₂ HardVertK.brOcc ?_ rfl)⟩
    exact eq_occIdx_of_parts rfl hbx.symm rfl
  -- Helper: any non-heavy vertex whose neighbors are all on C must be fixed by M.
  have hM_fix_of_all_nbrs_onC : ∀ w : HardVertK k φ, ¬ isHeavyK w →
      (∀ u, (hardGraphK k φ hvars).Adj w u → ∃ p : Fin m, v p = u) → M.val w = w := by
    intro w hnh hall
    rcases hM_acc w with hfix | hadj
    · exact hfix
    · obtain ⟨p, hp⟩ := hall (M.val w) hadj
      have hvp : M.val (v p) = w := by rw [hp]; exact M.2 w
      rw [hM_disj p] at hvp
      exact absurd (hvp ▸ hv_heavy p) hnh
  have hnotC_clause : ∀ q : Fin m, v q ≠ .clauseV c := fun q hq =>
    absurd (hq ▸ hv_heavy q) (by simp [isHeavyK])
  have hnotC_drain : ∀ (j : Fin 3) (d : Fin (2 * k - 2)) (q : Fin m), v q ≠ .drain (x j) d :=
    fun j d q hq => absurd (hq ▸ hv_heavy q) (by simp [isHeavyK])
  have hM_clause : M.val (.clauseV c) = .clauseV c := by
    refine hM_fix_of_all_nbrs_onC (.clauseV c) (by simp [isHeavyK]) fun u hadj => ?_
    rcases hadj with hdir | hdir
    · cases u <;> simp [hardAdjKDir] at hdir
    · cases u with
      | brOcc y t =>
        simp only [hardAdjKDir] at hdir
        have hy : y = x (occPair φ y).2 := by
          dsimp only [x]; rw [← hdir.1, occIdxOf_occPair]
        rw [hy]; exact hx_onC (occPair φ y).2 t
      | _ => simp [hardAdjKDir] at hdir
  have hM_drain : ∀ (j : Fin 3) (d : Fin (2 * k - 2)), M.val (.drain (x j) d) = .drain (x j) d := by
    intro j d
    refine hM_fix_of_all_nbrs_onC (.drain (x j) d) (by simp [isHeavyK]) fun u hadj => ?_
    have hmem := (mem_hardKNbrs_iff k hk φ hvars (.drain (x j) d) u).mpr hadj
    simp only [hardKNbrs, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨t, rfl⟩
    exact hx_onC j t
  have hdeg_clause : k ≤ (hardGraphK k φ hvars).degree (.clauseV c) := by
    rw [k_le_degree_iff k hk φ hvars]; simp [isAliveVertK]
  have hdeg_drain : ∀ (j : Fin 3) (d : Fin (2 * k - 2)),
      k ≤ (hardGraphK k φ hvars).degree (.drain (x j) d) := by
    intro j d; rw [k_le_degree_iff k hk φ hvars]; simp [isAliveVertK]
  -- Bound 1: at each u = brOcc (x j) t on C, cutToC edges to drains + clauseV c are ≤ k - 1.
  have hboundC : ∀ (j : Fin 3) (t : Fin (2 * k - 2)),
      (∑ d : Fin (2 * k - 2), if cutToC (.brOcc (x j) t) (.drain (x j) d) then 1 else 0) +
      (if t.val < k / 2 ∧ cutToC (.brOcc (x j) t) (.clauseV c) then 1 else 0) ≤ k - 1 := by
    intro j t
    let u := HardVertK.brOcc (x j) t
    obtain ⟨p, hp⟩ := hx_onC j t
    have hcap := hcapC p
    dsimp only at hcap
    rw [hp] at hcap
    have hdeg_u : (hardGraphK k φ hvars).degree u ≤ 2 * k + 1 :=
      hardGraphK_degree_le k hk φ hvars u
    have hmax : max (k - 1) ((hardGraphK k φ hvars).degree u - 2 * k) ≤ k - 1 := by omega
    let Su := ((hardGraphK k φ hvars).neighborFinset u).filter fun w =>
      (∀ q : Fin m, v q ≠ w) ∧ M.val w = w ∧ k ≤ (hardGraphK k φ hvars).degree w ∧ cutToC u w
    have hSu : Su.card ≤ k - 1 := le_trans hcap hmax
    let Du : Finset (HardVertK k φ) :=
      (Finset.univ.filter fun d : Fin (2 * k - 2) => cutToC u (.drain (x j) d)).image
        (HardVertK.drain (x j))
    let Cu : Finset (HardVertK k φ) :=
      if t.val < k / 2 ∧ cutToC u (.clauseV c) then {.clauseV c} else ∅
    have hDu_sub : Du ⊆ Su := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨d, hd, rfl⟩
      have hcut := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset (hardGraphK k φ hvars) u _).mpr ?_,
        hnotC_drain j d, hM_drain j d, hdeg_drain j d, hcut⟩
      exact Or.inl rfl
    have hCu_sub : Cu ⊆ Su := by
      intro w hw
      dsimp only [Cu] at hw
      split_ifs at hw with htc
      · simp only [Finset.mem_singleton] at hw; subst hw
        refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset (hardGraphK k φ hvars) u _).mpr ?_,
          hnotC_clause, hM_clause, hdeg_clause, htc.2⟩
        exact Or.inl ⟨hx_clause j, htc.1⟩
      · simp at hw
    have hdisj : Disjoint Du Cu := by
      rw [Finset.disjoint_left]
      intro w hwD hwC
      rcases Finset.mem_image.mp hwD with ⟨d, _, rfl⟩
      dsimp only [Cu] at hwC
      split_ifs at hwC <;> simp at hwC
    have hDu_card : Du.card =
        ∑ d : Fin (2 * k - 2), if cutToC u (.drain (x j) d) then 1 else 0 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h),
        Finset.card_filter]
    have hCu_card : Cu.card =
        if t.val < k / 2 ∧ cutToC u (.clauseV c) then 1 else 0 := by
      dsimp only [Cu]; split_ifs <;> simp
    have htot : Du.card + Cu.card ≤ Su.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hDu_sub hCu_sub)
    rw [hDu_card, hCu_card] at htot
    exact le_trans htot hSu
  -- Bound 2: at each drain (x j) d in R_alive, ¬ cutToC edges to brOcc (x j) t are ≤ k - 1.
  have hboundR_drain : ∀ (j : Fin 3) (d : Fin (2 * k - 2)),
      (∑ t : Fin (2 * k - 2), if ¬ cutToC (.brOcc (x j) t) (.drain (x j) d) then 1 else 0) ≤
        k - 1 := by
    intro j d
    let w := HardVertK.drain (x j) d
    have hcap := hcapR w (hnotC_drain j d) (hM_drain j d) (hdeg_drain j d)
    let T : Finset (HardVertK k φ) :=
      (Finset.univ.filter fun t : Fin (2 * k - 2) => ¬ cutToC (.brOcc (x j) t) w).image
        (HardVertK.brOcc (x j))
    have hsub : T ⊆ ((hardGraphK k φ hvars).neighborFinset w).filter fun u =>
        (∃ q : Fin m, v q = u) ∧ ¬ cutToC u w := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
      have hnc := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset (hardGraphK k φ hvars) w _).mpr ?_, hx_onC j t, hnc⟩
      exact Or.inr rfl
    have hcard : T.card =
        ∑ t : Fin (2 * k - 2), if ¬ cutToC (.brOcc (x j) t) w then 1 else 0 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_filter]
    exact le_trans (hcard ▸ Finset.card_le_card hsub) hcap
  -- Bound 3: at clauseV c in R_alive, ¬ cutToC edges to brOcc (x j) t (t < k/2) are ≤ k - 1.
  have hboundR_clause :
      (∑ j : Fin 3, ∑ t : Fin (2 * k - 2),
        if t.val < k / 2 ∧ ¬ cutToC (.brOcc (x j) t) (.clauseV c) then 1 else 0) ≤ k - 1 := by
    have hcap := hcapR (.clauseV c) hnotC_clause hM_clause hdeg_clause
    let P : Finset (Fin 3 × Fin (2 * k - 2)) :=
      Finset.univ.filter fun p => p.2.val < k / 2 ∧ ¬ cutToC (.brOcc (x p.1) p.2) (.clauseV c)
    let T : Finset (HardVertK k φ) := P.image (fun p => HardVertK.brOcc (x p.1) p.2)
    have hsub : T ⊆ ((hardGraphK k φ hvars).neighborFinset (.clauseV c)).filter fun u =>
        (∃ q : Fin m, v q = u) ∧ ¬ cutToC u (.clauseV c) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨j, t⟩, hp, rfl⟩
      have hcond := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset (hardGraphK k φ hvars) (.clauseV c) _).mpr ?_, hx_onC j t, hcond.2⟩
      exact Or.inr ⟨hx_clause j, hcond.1⟩
    have hinjP : Function.Injective (fun p : Fin 3 × Fin (2 * k - 2) => HardVertK.brOcc (x p.1) p.2) := by
      intro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
      injection h with hx ht
      exact Prod.ext (hx_inj hx) ht
    have hcard : T.card = ∑ j : Fin 3, ∑ t : Fin (2 * k - 2),
        if t.val < k / 2 ∧ ¬ cutToC (.brOcc (x j) t) (.clauseV c) then 1 else 0 := by
      rw [Finset.card_image_of_injective _ hinjP, Finset.card_filter, Fintype.sum_prod_type]
    exact le_trans (hcard ▸ Finset.card_le_card hsub) hcap
  -- Combine all bounds by double-counting edges between {brOcc (x j) t} and {drain, clauseV c}.
  let A_drain := ∑ j : Fin 3, ∑ t : Fin (2 * k - 2), ∑ d : Fin (2 * k - 2),
    if cutToC (.brOcc (x j) t) (.drain (x j) d) then 1 else 0
  let A_clause := ∑ j : Fin 3, ∑ t : Fin (2 * k - 2),
    if t.val < k / 2 ∧ cutToC (.brOcc (x j) t) (.clauseV c) then 1 else 0
  let B_drain := ∑ j : Fin 3, ∑ d : Fin (2 * k - 2), ∑ t : Fin (2 * k - 2),
    if ¬ cutToC (.brOcc (x j) t) (.drain (x j) d) then 1 else 0
  let B_clause := ∑ j : Fin 3, ∑ t : Fin (2 * k - 2),
    if t.val < k / 2 ∧ ¬ cutToC (.brOcc (x j) t) (.clauseV c) then 1 else 0
  have hsumA : A_drain + A_clause ≤ 3 * (2 * k - 2) * (k - 1) := by
    have h1 : A_drain + A_clause = ∑ j : Fin 3, ∑ t : Fin (2 * k - 2),
        ((∑ d : Fin (2 * k - 2), if cutToC (.brOcc (x j) t) (.drain (x j) d) then 1 else 0) +
         (if t.val < k / 2 ∧ cutToC (.brOcc (x j) t) (.clauseV c) then 1 else 0)) := by
      simp only [A_drain, A_clause, Finset.sum_add_distrib]
    rw [h1]
    calc _ ≤ ∑ _j : Fin 3, ∑ _t : Fin (2 * k - 2), (k - 1) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ => hboundC j t
      _ = 3 * (2 * k - 2) * (k - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]
  have hsumB_drain : B_drain ≤ 3 * (2 * k - 2) * (k - 1) := by
    calc B_drain ≤ ∑ _j : Fin 3, ∑ _d : Fin (2 * k - 2), (k - 1) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun d _ => hboundR_drain j d
      _ = 3 * (2 * k - 2) * (k - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]
  have htot_drain : A_drain + B_drain = 3 * (2 * k - 2) * (2 * k - 2) := by
    have hswap : B_drain = ∑ j : Fin 3, ∑ t : Fin (2 * k - 2), ∑ d : Fin (2 * k - 2),
        if ¬ cutToC (.brOcc (x j) t) (.drain (x j) d) then 1 else 0 := by
      dsimp only [B_drain]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hswap]
    have hcomb : A_drain + ∑ j : Fin 3, ∑ t : Fin (2 * k - 2), ∑ d : Fin (2 * k - 2),
        (if ¬ cutToC (.brOcc (x j) t) (.drain (x j) d) then 1 else 0) =
        ∑ _j : Fin 3, ∑ _t : Fin (2 * k - 2), ∑ _d : Fin (2 * k - 2), 1 := by
      dsimp only [A_drain]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun d _ => by
          by_cases hc : cutToC (.brOcc (x j) t) (.drain (x j) d)
          · simp only [hc, not_true_eq_false, ↓reduceIte, Nat.add_zero]
          · simp only [hc, not_false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [hcomb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one,
      Nat.mul_assoc]
  have htot_clause : A_clause + B_clause = 3 * (k / 2) := by
    have hcomb : A_clause + B_clause =
        ∑ _j : Fin 3, ∑ t : Fin (2 * k - 2), if t.val < k / 2 then 1 else 0 := by
      dsimp only [A_clause, B_clause]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by
        by_cases hlt : t.val < k / 2
        · by_cases hcut : cutToC (.brOcc (x j) t) (.clauseV c)
          · simp only [hlt, hcut, and_self, not_true_eq_false, and_false, ↓reduceIte, Nat.add_zero]
          · simp only [hlt, hcut, and_false, not_false_eq_true, and_self, ↓reduceIte, Nat.zero_add]
        · simp only [hlt, false_and, ↓reduceIte, Nat.add_zero]
    rw [hcomb]
    have hinner : (∑ t : Fin (2 * k - 2), if t.val < k / 2 then 1 else 0) = k / 2 := by
      rw [← Finset.card_filter]; exact card_fin_lt_half_k k hk
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdouble : 3 * (2 * k - 2) * (k - 1) + 3 * (2 * k - 2) * (k - 1) =
      3 * (2 * k - 2) * (2 * k - 2) := by
    have : (k - 1) + (k - 1) = 2 * k - 2 := by omega
    rw [← Nat.mul_add, this]
  omega

/-! ## Section 5: Main Reduction Equivalences for Every Fixed `k ≥ 2` -/

/-- Exact equivalence between `CutCoverOddCycle (hardGraphK k φ hvars) k` and `φ.Satisfiable`
for every fixed `k ≥ 2` and every 3-CNF formula `φ` with `0 < φ.numVars`. -/
theorem cutCoverOddCycle_hardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverOddCycle (hardGraphK k φ hvars) k ↔ φ.Satisfiable :=
  ⟨satisfiable_of_cutCoverOddCycle_hardGraphK k hk φ hvars,
   cutCoverOddCycle_hardGraphK_of_satisfiable k hk φ hvars⟩

/-- The reduction for weak `k`-convergence, for each `k ≥ 2` (the facts of complexity theory
that make it a hardness proof are not in Lean; see the header):
`hardGraphK k φ hvars` has `∀ v, degree v ≤ 2 * k + 1 < 3 * k`, vertex count
`(10 * k - 7) * n + (12 * k - 11) * m + (2 * k - 1) ≤ 12 * k * (n + m)`, and satisfies
`¬ WeakConvBound (hardGraphK k φ hvars) k ↔ φ.Satisfiable`. -/
theorem not_weakConvBound_hardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (hardGraphK k φ hvars) k ↔ φ.Satisfiable := by
  have hdeg := hardGraphK_degree_lt_three_mul k hk φ hvars
  have hchar := weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul
    (G := hardGraphK k φ hvars) (k := k) (by omega) hdeg
  rw [hchar, not_not]
  exact cutCoverOddCycle_hardGraphK_iff k hk φ hvars

end Roommates.Convergence.WeakHardnessK
