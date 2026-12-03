import RoommatesGraph.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm

/-!
# Convergence of `k`-blocking dynamics: core definitions

Single source of truth for the formalization of Section 2 of A. Fanelli and L. Moscardelli,
*Approximately Stable Matching*, ECAI 2025 (`doi:10.3233/FAIA251234`, HAL `hal-05368668v1`):
* `blockingMove μ i j`: move `m^{{i,j}}` matching `i` and `j`, leaving abandoned partners single.
* Per-agent vector blocking dynamics (`IsVecKBlockingPair`, `IsVecKStable`, `VecKBlockingStep`,
  `VecKReachable`, `IsVecKDynamics`, `VecStrongConverges`, `VecStrongConvergesFromEmpty`,
  `VecWeakConverges`, `VecWeakConvergesFromEmpty`, `VecStrongConvergesIn`).
* Uniform scalar `k`-blocking dynamics (`KBlockingStep`, `KReachable`, `IsKDynamics`,
  `StrongConverges`, `StrongConvergesFromEmpty`, `WeakConverges`, `WeakConvergesFromEmpty`,
  `StrongConvergesIn`), proved equivalent to the constant-vector specialization `fun _ => k`.
* Equivalence with the paper's "no cyclic dynamics" definition (`vecStrongConverges_iff_no_cycle`,
  `strongConverges_iff_no_cycle`, `vecStrongConvergesFromEmpty_iff_no_cycle`,
  `strongConvergesFromEmpty_iff_no_cycle`) and hierarchy implications between convergence notions.
-/

namespace Roommates.Convergence

section Core

variable {α : Type*} [DecidableEq α]

/-- The raw function underlying `blockingMove μ i j`: pairs `i` with `j`, makes any abandoned
former partner of `i` or `j` single, and leaves all other agents unchanged. -/
def blockingMoveFun (μ : Matching α) (i j : α) (x : α) : α :=
  if x = i then j
  else if x = j then i
  else if x = μ.val i ∨ x = μ.val j then x
  else μ.val x

theorem blockingMoveFun_involutive (μ : Matching α) {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    Function.Involutive (blockingMoveFun μ i j) := by
  intro x
  have hinv := μ.2
  have hji : j ≠ i := hij.symm
  have hneq' : μ.val j ≠ i := fun h => hneq (by rw [← h, hinv])
  unfold blockingMoveFun
  by_cases hxi : x = i
  · subst hxi; simp [hji]
  by_cases hxj : x = j
  · subst hxj; simp [hji]
  by_cases hxp : x = μ.val i ∨ x = μ.val j
  · simp [hxi, hxj, hxp]
  · push_neg at hxp
    have hmi : μ.val x ≠ i := fun h => hxp.1 (by rw [← h, hinv])
    have hmj : μ.val x ≠ j := fun h => hxp.2 (by rw [← h, hinv])
    have hmmi : μ.val x ≠ μ.val i := fun h => hxi (μ.val.injective h)
    have hmmj : μ.val x ≠ μ.val j := fun h => hxj (μ.val.injective h)
    simp [hxi, hxj, hxp.1, hxp.2, hmi, hmj, hmmi, hmmj, hinv x]

/-- The matching `m^{{i,j}}` obtained from `μ` when `i` and `j` match and leave their old
partners single. (Defined for any `i ≠ j` with `μ i ≠ j`.) -/
def blockingMove (μ : Matching α) {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j) : Matching α :=
  ⟨(blockingMoveFun_involutive μ hij hneq).toPerm _, blockingMoveFun_involutive μ hij hneq⟩

@[simp] theorem blockingMove_apply_left (μ : Matching α) {i j : α} (hij : i ≠ j)
    (hneq : μ.val i ≠ j) : (blockingMove μ hij hneq).val i = j := by
  simp [blockingMove, blockingMoveFun]

@[simp] theorem blockingMove_apply_right (μ : Matching α) {i j : α} (hij : i ≠ j)
    (hneq : μ.val i ≠ j) : (blockingMove μ hij hneq).val j = i := by
  simp [blockingMove, blockingMoveFun, hij.symm]

theorem blockingMove_apply_other (μ : Matching α) {i j x : α} (hij : i ≠ j) (hneq : μ.val i ≠ j)
    (hxi : x ≠ i) (hxj : x ≠ j) (hmi : x ≠ μ.val i) (hmj : x ≠ μ.val j) :
    (blockingMove μ hij hneq).val x = μ.val x := by
  simp [blockingMove, blockingMoveFun, hxi, hxj, hmi, hmj]

theorem blockingMove_isAcceptable {G : SimpleGraph α} {μ : Matching α}
    (hμ : IsAcceptable G μ) {i j : α} (hadj : G.Adj i j) (hneq : μ.val i ≠ j) :
    IsAcceptable G (blockingMove μ (G.ne_of_adj hadj) hneq) := by
  intro x
  by_cases hxi : x = i
  · subst hxi; right; simpa using hadj
  by_cases hxj : x = j
  · subst hxj; right; simpa using hadj.symm
  by_cases hxp : x = μ.val i ∨ x = μ.val j
  · left; simp [blockingMove, blockingMoveFun, hxi, hxj, hxp]
  · push_neg at hxp
    rw [blockingMove_apply_other μ (G.ne_of_adj hadj) hneq hxi hxj hxp.1 hxp.2]
    exact hμ x

/-! ### Per-agent vector `(k_i, k_j)`-blocking dynamics -/

/-- A pair `{i, j}` is `(k i, k j)`-blocking at `μ` when `i, j` are adjacent, not matched to each
other, and each improves its rank by at least its own threshold `k i` resp. `k j`. -/
def IsVecKBlockingPair (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ)
    (μ : Matching α) (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧
  rank i j + k i ≤ rank i (μ.val i) ∧ rank j i + k j ≤ rank j (μ.val j)

/-- A matching `μ` is `k`-stable for per-agent thresholds `k : α → ℕ` when it is acceptable and
admits no `(k i, k j)`-blocking pair. -/
def IsVecKStable (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ IsVecKBlockingPair G rank k μ i j

/-- One `(k i, k j)`-blocking step from an acceptable matching `μ` to `μ'`. -/
def VecKBlockingStep (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ)
    (μ μ' : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∃ (i j : α) (hb : IsVecKBlockingPair G rank k μ i j),
    μ' = blockingMove μ (G.ne_of_adj hb.1) hb.2.1

theorem VecKBlockingStep.isAcceptable_right {G : SimpleGraph α} {rank : α → α → ℕ} {k : α → ℕ}
    {μ μ' : Matching α} (h : VecKBlockingStep G rank k μ μ') : IsAcceptable G μ' := by
  rcases h with ⟨hμ, i, j, hb, rfl⟩
  exact blockingMove_isAcceptable hμ hb.1 hb.2.1

theorem VecKBlockingStep.ne {G : SimpleGraph α} {rank : α → α → ℕ} {k : α → ℕ}
    {μ μ' : Matching α} (h : VecKBlockingStep G rank k μ μ') : μ ≠ μ' := by
  rcases h with ⟨_, i, j, hb, rfl⟩
  intro heq
  have h1 : (blockingMove μ (G.ne_of_adj hb.1) hb.2.1).val i = j := blockingMove_apply_left _ _ _
  rw [← heq] at h1
  exact hb.2.1 h1

theorem VecKBlockingStep.mono {G : SimpleGraph α} {rank : α → α → ℕ} {k k' : α → ℕ}
    {μ μ' : Matching α} (h : VecKBlockingStep G rank k' μ μ') (hk : ∀ x, k x ≤ k' x) :
    VecKBlockingStep G rank k μ μ' := by
  rcases h with ⟨hμ, i, j, ⟨hadj, hne, hi, hj⟩, rfl⟩
  have hki := hk i; have hkj := hk j
  refine ⟨hμ, i, j, ⟨hadj, hne, by omega, by omega⟩, rfl⟩

/-- Reachability by zero or more vector-`k`-blocking steps. -/
def VecKReachable (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ) :
    Matching α → Matching α → Prop :=
  Relation.ReflTransGen (VecKBlockingStep G rank k)

/-- A finite vector-`k`-dynamics of length `h`: `h + 1` matchings connected by `VecKBlockingStep`. -/
def IsVecKDynamics (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ) {h : ℕ}
    (σ : Fin (h + 1) → Matching α) : Prop :=
  IsAcceptable G (σ 0) ∧ ∀ t : Fin h, VecKBlockingStep G rank k (σ t.castSucc) (σ t.succ)

/-- Strong vector-`k`-convergence (no infinite vector-`k`-dynamics; equivalent to no cyclic
vector-`k`-dynamics on finite graphs, see `vecStrongConverges_iff_no_cycle`). -/
def VecStrongConverges (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ) : Prop :=
  WellFounded (fun μ' μ => VecKBlockingStep G rank k μ μ')

/-- Strong vector-`k`-convergence restricted to matchings reachable from `emptyMatching`. -/
def VecStrongConvergesFromEmpty (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ) : Prop :=
  ∀ μ, VecKReachable G rank k (emptyMatching α) μ →
    Acc (fun μ' μ => VecKBlockingStep G rank k μ μ') μ

/-- Weak vector-`k`-convergence: every acceptable matching can reach a `k`-stable matching. -/
def VecWeakConverges (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ) : Prop :=
  ∀ μ, IsAcceptable G μ → ∃ μ', VecKReachable G rank k μ μ' ∧ IsVecKStable G rank k μ'

/-- Weak vector-`k`-convergence from `emptyMatching`. -/
def VecWeakConvergesFromEmpty (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ) : Prop :=
  ∃ μ', VecKReachable G rank k (emptyMatching α) μ' ∧ IsVecKStable G rank k μ'

/-- Bounded convergence length for vector `k`: every vector-`k`-dynamics has length at most `h`. -/
def VecStrongConvergesIn (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ) (h : ℕ) : Prop :=
  ∀ (len : ℕ) (σ : Fin (len + 1) → Matching α), IsVecKDynamics G rank k σ → len ≤ h

/-! ### Uniform scalar `k`-blocking dynamics -/

/-- One `k`-blocking step from an acceptable matching `μ` to `μ'`. -/
def KBlockingStep (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ) (μ μ' : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∃ (i j : α) (hb : IsKBlockingPair G rank k μ i j),
    μ' = blockingMove μ (G.ne_of_adj hb.1) hb.2.1

omit [DecidableEq α] in
theorem isKBlockingPair_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} {i j : α} :
    IsKBlockingPair G rank k μ i j ↔ IsVecKBlockingPair G rank (fun _ => k) μ i j :=
  Iff.rfl

omit [DecidableEq α] in
theorem isKStable_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ : Matching α} :
    IsKStable G rank k μ ↔ IsVecKStable G rank (fun _ => k) μ :=
  Iff.rfl

theorem kBlockingStep_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ μ' : Matching α} :
    KBlockingStep G rank k μ μ' ↔ VecKBlockingStep G rank (fun _ => k) μ μ' :=
  Iff.rfl

theorem KBlockingStep.isAcceptable_right {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ μ' : Matching α} (h : KBlockingStep G rank k μ μ') : IsAcceptable G μ' :=
  VecKBlockingStep.isAcceptable_right h

theorem KBlockingStep.ne {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ μ' : Matching α} (h : KBlockingStep G rank k μ μ') : μ ≠ μ' :=
  VecKBlockingStep.ne h

theorem KBlockingStep.mono {G : SimpleGraph α} {rank : α → α → ℕ} {k k' : ℕ}
    {μ μ' : Matching α} (h : KBlockingStep G rank k' μ μ') (hk : k ≤ k') :
    KBlockingStep G rank k μ μ' :=
  VecKBlockingStep.mono h (fun _ => hk)

/-- Reachability by zero or more `k`-blocking steps. -/
def KReachable (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ) : Matching α → Matching α → Prop :=
  Relation.ReflTransGen (KBlockingStep G rank k)

theorem kReachable_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ μ' : Matching α} :
    KReachable G rank k μ μ' ↔ VecKReachable G rank (fun _ => k) μ μ' :=
  Iff.rfl

/-- A finite `k`-dynamics of length `h`: `h + 1` matchings connected by `k`-blocking steps. -/
def IsKDynamics (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ) {h : ℕ}
    (σ : Fin (h + 1) → Matching α) : Prop :=
  IsAcceptable G (σ 0) ∧ ∀ t : Fin h, KBlockingStep G rank k (σ t.castSucc) (σ t.succ)

theorem isKDynamics_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ}
    {σ : Fin (h + 1) → Matching α} :
    IsKDynamics G rank k σ ↔ IsVecKDynamics G rank (fun _ => k) σ :=
  Iff.rfl

/-- Strong `k`-convergence (no infinite `k`-dynamics; equivalent to no cyclic `k`-dynamics on
finite graphs, see `strongConverges_iff_no_cycle`). -/
def StrongConverges (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ) : Prop :=
  WellFounded (fun μ' μ => KBlockingStep G rank k μ μ')

theorem strongConverges_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} :
    StrongConverges G rank k ↔ VecStrongConverges G rank (fun _ => k) :=
  Iff.rfl

/-- Strong `k`-convergence restricted to matchings reachable from `emptyMatching`. -/
def StrongConvergesFromEmpty (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ) : Prop :=
  ∀ μ, KReachable G rank k (emptyMatching α) μ →
    Acc (fun μ' μ => KBlockingStep G rank k μ μ') μ

theorem strongConvergesFromEmpty_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} :
    StrongConvergesFromEmpty G rank k ↔ VecStrongConvergesFromEmpty G rank (fun _ => k) :=
  Iff.rfl

/-- Weak `k`-convergence: every acceptable matching can reach a `k`-stable matching. -/
def WeakConverges (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ) : Prop :=
  ∀ μ, IsAcceptable G μ → ∃ μ', KReachable G rank k μ μ' ∧ IsKStable G rank k μ'

theorem weakConverges_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} :
    WeakConverges G rank k ↔ VecWeakConverges G rank (fun _ => k) :=
  Iff.rfl

/-- Weak `k`-convergence from `emptyMatching`. -/
def WeakConvergesFromEmpty (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ) : Prop :=
  ∃ μ', KReachable G rank k (emptyMatching α) μ' ∧ IsKStable G rank k μ'

theorem weakConvergesFromEmpty_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} :
    WeakConvergesFromEmpty G rank k ↔ VecWeakConvergesFromEmpty G rank (fun _ => k) :=
  Iff.rfl

/-- Bounded convergence length: every `k`-dynamics has length at most `h`. -/
def StrongConvergesIn (G : SimpleGraph α) (rank : α → α → ℕ) (k h : ℕ) : Prop :=
  ∀ (len : ℕ) (σ : Fin (len + 1) → Matching α), IsKDynamics G rank k σ → len ≤ h

theorem strongConvergesIn_iff_vec {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ} :
    StrongConvergesIn G rank k h ↔ VecStrongConvergesIn G rank (fun _ => k) h :=
  Iff.rfl

/-! ### Hierarchy lemmas and equivalence with "no cyclic dynamics" -/

theorem VecStrongConverges.toFromEmpty {G : SimpleGraph α} {rank : α → α → ℕ} {k : α → ℕ}
    (h : VecStrongConverges G rank k) : VecStrongConvergesFromEmpty G rank k :=
  fun μ _ => h.apply μ

theorem StrongConverges.toFromEmpty {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    (h : StrongConverges G rank k) : StrongConvergesFromEmpty G rank k :=
  VecStrongConverges.toFromEmpty h

theorem VecStrongConverges.mono {G : SimpleGraph α} {rank : α → α → ℕ} {k k' : α → ℕ}
    (h : VecStrongConverges G rank k) (hk : ∀ x, k x ≤ k' x) :
    VecStrongConverges G rank k' :=
  Subrelation.wf (fun hstep => VecKBlockingStep.mono hstep hk) h

theorem StrongConverges.mono {G : SimpleGraph α} {rank : α → α → ℕ} {k k' : ℕ}
    (h : StrongConverges G rank k) (hk : k ≤ k') : StrongConverges G rank k' :=
  VecStrongConverges.mono h (fun _ => hk)

/-- From any `Acc` acceptable matching, a finite sequence of steps reaches a `k`-stable matching. -/
theorem exists_vecKStable_of_acc {G : SimpleGraph α} {rank : α → α → ℕ} {k : α → ℕ}
    {μ : Matching α} (hacc : Acc (fun μ' μ => VecKBlockingStep G rank k μ μ') μ)
    (hμ : IsAcceptable G μ) :
    ∃ μ', VecKReachable G rank k μ μ' ∧ IsVecKStable G rank k μ' := by
  induction hacc with
  | intro x _ ih =>
    by_cases hst : IsVecKStable G rank k x
    · exact ⟨x, Relation.ReflTransGen.refl, hst⟩
    · have hex : ∃ i j, IsVecKBlockingPair G rank k x i j := by
        by_contra hnone
        push_neg at hnone
        exact hst ⟨hμ, hnone⟩
      obtain ⟨i, j, hb⟩ := hex
      let x' := blockingMove x (G.ne_of_adj hb.1) hb.2.1
      have hstep : VecKBlockingStep G rank k x x' := ⟨hμ, i, j, hb, rfl⟩
      obtain ⟨μ', hreach, hstab⟩ := ih x' hstep hstep.isAcceptable_right
      exact ⟨μ', Relation.ReflTransGen.head hstep hreach, hstab⟩

theorem VecStrongConverges.toWeak {G : SimpleGraph α} {rank : α → α → ℕ} {k : α → ℕ}
    (h : VecStrongConverges G rank k) : VecWeakConverges G rank k :=
  fun μ hμ => exists_vecKStable_of_acc (h.apply μ) hμ

theorem StrongConverges.toWeak {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    (h : StrongConverges G rank k) : WeakConverges G rank k :=
  VecStrongConverges.toWeak h

theorem VecWeakConverges.toFromEmpty {G : SimpleGraph α} {rank : α → α → ℕ} {k : α → ℕ}
    (h : VecWeakConverges G rank k) : VecWeakConvergesFromEmpty G rank k :=
  h (emptyMatching α) (fun _ => Or.inl rfl)

theorem WeakConverges.toFromEmpty {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    (h : WeakConverges G rank k) : WeakConvergesFromEmpty G rank k :=
  VecWeakConverges.toFromEmpty h

theorem VecStrongConvergesFromEmpty.toWeakFromEmpty {G : SimpleGraph α} {rank : α → α → ℕ}
    {k : α → ℕ} (h : VecStrongConvergesFromEmpty G rank k) :
    VecWeakConvergesFromEmpty G rank k :=
  exists_vecKStable_of_acc (h (emptyMatching α) Relation.ReflTransGen.refl) (fun _ => Or.inl rfl)

theorem StrongConvergesFromEmpty.toWeakFromEmpty {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    (h : StrongConvergesFromEmpty G rank k) : WeakConvergesFromEmpty G rank k :=
  VecStrongConvergesFromEmpty.toWeakFromEmpty h

theorem VecWeakConvergesFromEmpty.toExistsStable {G : SimpleGraph α} {rank : α → α → ℕ}
    {k : α → ℕ} (h : VecWeakConvergesFromEmpty G rank k) :
    ∃ μ, IsVecKStable G rank k μ :=
  let ⟨μ, _, hst⟩ := h; ⟨μ, hst⟩

theorem WeakConvergesFromEmpty.toExistsStable {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    (h : WeakConvergesFromEmpty G rank k) : ∃ μ, IsKStable G rank k μ :=
  VecWeakConvergesFromEmpty.toExistsStable h

/-- No vertex of a nonempty finite cycle is accessible in the reverse relation. -/
private theorem not_acc_of_cycle_seq {β : Type*} {r : β → β → Prop} {m : ℕ} (hm : 0 < m)
    (c : Fin m → β)
    (hstep : ∀ i : Fin m, r (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) (c i)) :
    ∀ i : Fin m, ¬ Acc r (c i) := by
  have hmain : ∀ x, Acc r x → ∀ i : Fin m, c i ≠ x := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro i hi
      subst hi
      let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
      exact ih (c j) (hstep i) j rfl
  intro i hacc
  exact hmain (c i) hacc i rfl

/-- From any non-accessible vertex, build an infinite descending sequence of steps. -/
private theorem exists_inf_chain_of_not_acc {β : Type*} {r : β → β → Prop} {x0 : β}
    (h0 : ¬ Acc r x0) :
    ∃ f : ℕ → β, f 0 = x0 ∧ ∀ n : ℕ, r (f (n + 1)) (f n) := by
  have hnext : ∀ x : {y : β // ¬ Acc r y}, ∃ y : {y : β // ¬ Acc r y}, r y.val x.val := by
    intro ⟨x, hx⟩
    by_contra hnone
    push_neg at hnone
    apply hx
    refine Acc.intro x (fun y hy => ?_)
    by_contra hyna
    exact hnone ⟨y, hyna⟩ hy
  let step : {y : β // ¬ Acc r y} → {y : β // ¬ Acc r y} := fun x => Classical.choose (hnext x)
  have hstep : ∀ x, r (step x).val x.val := fun x => Classical.choose_spec (hnext x)
  let seq : ℕ → {y : β // ¬ Acc r y} := fun n => step^[n] ⟨x0, h0⟩
  refine ⟨fun n => (seq n).val, rfl, fun n => ?_⟩
  dsimp only [seq]
  rw [Function.iterate_succ_apply' step n ⟨x0, h0⟩]
  exact hstep (seq n)

/-- Convert a `ReflTransGen` path into a finite sequence of steps. -/
private theorem exists_fin_chain_of_reflTransGen {β : Type*} {s : β → β → Prop} {a b : β}
    (h : Relation.ReflTransGen s a b) :
    ∃ (len : ℕ) (τ : Fin (len + 1) → β),
      τ 0 = a ∧ τ (Fin.last len) = b ∧ ∀ t : Fin len, s (τ t.castSucc) (τ t.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => a, rfl, rfl, fun t => Fin.elim0 t⟩
  | @tail c d _ hcd ih =>
    obtain ⟨len, τ, h0, hlast, hsteps⟩ := ih
    let τ' : Fin (len + 2) → β := fun i =>
      if hi : i.val ≤ len then τ ⟨i.val, by omega⟩ else d
    refine ⟨len + 1, τ', ?_, ?_, ?_⟩
    · simp [τ', h0]
    · simp [τ']
    · intro t
      by_cases hlt : t.val < len
      · have h1 : τ' t.castSucc = τ ⟨t.val, by omega⟩ := by
          simp only [τ', Fin.coe_castSucc]; rw [dif_pos (by omega)]
        have h2 : τ' t.succ = τ ⟨t.val + 1, by omega⟩ := by
          simp only [τ', Fin.val_succ]; rw [dif_pos (by omega)]
        rw [h1, h2]
        exact hsteps ⟨t.val, hlt⟩
      · have heq : t.val = len := by omega
        have h1 : τ' t.castSucc = c := by
          simp only [τ', Fin.coe_castSucc]; rw [dif_pos (by omega)]
          have : (⟨t.val, by omega⟩ : Fin (len + 1)) = Fin.last len := by ext; simp [heq]
          rw [this, hlast]
        have h2 : τ' t.succ = d := by
          simp only [τ', Fin.val_succ]; rw [dif_neg (by omega)]
        rw [h1, h2]
        exact hcd

omit [DecidableEq α] in
private theorem finite_matching [Fintype α] : Finite (Matching α) :=
  Subtype.finite

/-- **Paper-equivalence (vector form):** On any finite vertex set `α`, `VecStrongConverges` is
logically equivalent to Fanelli & Moscardelli's exact definition: *there exists no cyclic
`k`-dynamics* (every finite `k`-dynamics `σ : Fin (h + 1) → Matching α` is injective). -/
theorem vecStrongConverges_iff_no_cycle [Fintype α] {G : SimpleGraph α} {rank : α → α → ℕ}
    {k : α → ℕ} :
    VecStrongConverges G rank k ↔
      ∀ (h : ℕ) (σ : Fin (h + 1) → Matching α), IsVecKDynamics G rank k σ → Function.Injective σ := by
  constructor
  · intro hwf h σ hdyn t1 t2 heq
    by_contra hne
    have hcases : t1.val < t2.val ∨ t2.val < t1.val := by
      have : t1.val ≠ t2.val := fun h' => hne (Fin.ext h')
      omega
    have hcontra : ∀ (a b : Fin (h + 1)), a.val < b.val → σ a = σ b → False := by
      intro a b hlt hab
      let m : ℕ := b.val - a.val
      have hm : 0 < m := by omega
      let c : Fin m → Matching α := fun r => σ ⟨a.val + r.val, by omega⟩
      have hc_step : ∀ r : Fin m,
          VecKBlockingStep G rank k (c r) (c ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩) := by
        intro r
        have hr_lt : a.val + r.val < h := by omega
        have hst := hdyn.2 ⟨a.val + r.val, hr_lt⟩
        by_cases hlast : r.val + 1 < m
        · have hmod : (r.val + 1) % m = r.val + 1 := Nat.mod_eq_of_lt hlast
          have heq_idx : (⟨a.val + (r.val + 1) % m, by omega⟩ : Fin (h + 1)) =
              (⟨a.val + r.val, hr_lt⟩ : Fin h).succ := by
            ext; simp [hmod]; omega
          simpa [c, heq_idx] using hst
        · have hrm : r.val + 1 = m := by omega
          have hmod : (r.val + 1) % m = 0 := by rw [hrm, Nat.mod_self]
          have hsucc : (⟨a.val + r.val, hr_lt⟩ : Fin h).succ = b := by
            ext; simp; omega
          have hzero : (⟨a.val + (r.val + 1) % m, by omega⟩ : Fin (h + 1)) = a := by
            ext; simp [hmod]
          have hst' : VecKBlockingStep G rank k (c r) (σ b) := by
            simpa [c, hsucc] using hst
          rw [← hab] at hst'
          simpa [c, hzero] using hst'
      exact not_acc_of_cycle_seq hm c hc_step ⟨0, hm⟩ (hwf.apply (c ⟨0, hm⟩))
    rcases hcases with hlt | hlt
    · exact hcontra t1 t2 hlt heq
    · exact hcontra t2 t1 hlt heq.symm
  · intro hno
    refine WellFounded.intro fun μ => ?_
    by_contra hna
    obtain ⟨f, _, hfstep⟩ := exists_inf_chain_of_not_acc hna
    haveI : Finite (Matching α) := finite_matching
    letI : Fintype (Matching α) := Fintype.ofFinite (Matching α)
    let N : ℕ := Fintype.card (Matching α)
    let σ : Fin (N + 1) → Matching α := fun t => f t.val
    have hacc0 : IsAcceptable G (σ 0) := (hfstep 0).1
    have hdyn : IsVecKDynamics G rank k σ := ⟨hacc0, fun t => hfstep t.val⟩
    have hinj : Function.Injective σ := hno N σ hdyn
    have hle := Fintype.card_le_of_injective σ hinj
    simp [N] at hle
    omega

/-- **Paper-equivalence (scalar form):** On any finite vertex set `α`, `StrongConverges G rank k`
holds iff no finite `k`-dynamics is cyclic (every finite `k`-dynamics is injective). -/
theorem strongConverges_iff_no_cycle [Fintype α] {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} :
    StrongConverges G rank k ↔
      ∀ (h : ℕ) (σ : Fin (h + 1) → Matching α), IsKDynamics G rank k σ → Function.Injective σ :=
  vecStrongConverges_iff_no_cycle

/-- **Paper-equivalence from empty (vector form):** `VecStrongConvergesFromEmpty` holds iff every
finite vector-`k`-dynamics starting at `emptyMatching α` is acyclic (injective). -/
theorem vecStrongConvergesFromEmpty_iff_no_cycle [Fintype α] {G : SimpleGraph α}
    {rank : α → α → ℕ} {k : α → ℕ} :
    VecStrongConvergesFromEmpty G rank k ↔
      ∀ (h : ℕ) (σ : Fin (h + 1) → Matching α),
        IsVecKDynamics G rank k σ → σ 0 = emptyMatching α → Function.Injective σ := by
  constructor
  · intro hfe h σ hdyn h0 t1 t2 heq
    by_contra hne
    have hcases : t1.val < t2.val ∨ t2.val < t1.val := by
      have : t1.val ≠ t2.val := fun h' => hne (Fin.ext h')
      omega
    have hreach : ∀ s : Fin (h + 1), VecKReachable G rank k (σ 0) (σ s) := by
      intro s
      obtain ⟨j, hj⟩ := s
      induction j with
      | zero => exact Relation.ReflTransGen.refl
      | succ j ih =>
        have hprev := ih (by omega)
        have hst := hdyn.2 ⟨j, by omega⟩
        exact Relation.ReflTransGen.tail hprev hst
    have hcontra : ∀ (a b : Fin (h + 1)), a.val < b.val → σ a = σ b → False := by
      intro a b hlt hab
      have hacc_a : Acc (fun μ' μ => VecKBlockingStep G rank k μ μ') (σ a) := by
        apply hfe (σ a)
        rw [← h0]
        exact hreach a
      let m : ℕ := b.val - a.val
      have hm : 0 < m := by omega
      let c : Fin m → Matching α := fun r => σ ⟨a.val + r.val, by omega⟩
      have hc_step : ∀ r : Fin m,
          VecKBlockingStep G rank k (c r) (c ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩) := by
        intro r
        have hr_lt : a.val + r.val < h := by omega
        have hst := hdyn.2 ⟨a.val + r.val, hr_lt⟩
        by_cases hlast : r.val + 1 < m
        · have hmod : (r.val + 1) % m = r.val + 1 := Nat.mod_eq_of_lt hlast
          have heq_idx : (⟨a.val + (r.val + 1) % m, by omega⟩ : Fin (h + 1)) =
              (⟨a.val + r.val, hr_lt⟩ : Fin h).succ := by
            ext; simp [hmod]; omega
          simpa [c, heq_idx] using hst
        · have hrm : r.val + 1 = m := by omega
          have hmod : (r.val + 1) % m = 0 := by rw [hrm, Nat.mod_self]
          have hsucc : (⟨a.val + r.val, hr_lt⟩ : Fin h).succ = b := by
            ext; simp; omega
          have hzero : (⟨a.val + (r.val + 1) % m, by omega⟩ : Fin (h + 1)) = a := by
            ext; simp [hmod]
          have hst' : VecKBlockingStep G rank k (c r) (σ b) := by
            simpa [c, hsucc] using hst
          rw [← hab] at hst'
          simpa [c, hzero] using hst'
      have hc0 : c ⟨0, hm⟩ = σ a := by simp [c]
      rw [← hc0] at hacc_a
      exact not_acc_of_cycle_seq hm c hc_step ⟨0, hm⟩ hacc_a
    rcases hcases with hlt | hlt
    · exact hcontra t1 t2 hlt heq
    · exact hcontra t2 t1 hlt heq.symm
  · intro hno μ hreach
    by_contra hna
    obtain ⟨len, τ, hτ0, hτlast, hτstep⟩ := exists_fin_chain_of_reflTransGen hreach
    obtain ⟨f, hf0, hfstep⟩ := exists_inf_chain_of_not_acc hna
    haveI : Finite (Matching α) := finite_matching
    letI : Fintype (Matching α) := Fintype.ofFinite (Matching α)
    let N : ℕ := Fintype.card (Matching α)
    let H : ℕ := len + N
    let σ : Fin (H + 1) → Matching α := fun t =>
      if ht : t.val ≤ len then τ ⟨t.val, by omega⟩ else f (t.val - len)
    have hσ0 : σ 0 = emptyMatching α := by
      simp [σ, hτ0]
    have hσ_dyn : IsVecKDynamics G rank k σ := by
      refine ⟨by rw [hσ0]; exact fun _ => Or.inl rfl, fun t => ?_⟩
      by_cases hlt : t.val < len
      · have hleft : σ t.castSucc = τ ⟨t.val, by omega⟩ := by
          simp only [σ, Fin.coe_castSucc]; rw [dif_pos (by omega)]
        have hright : σ t.succ = τ ⟨t.val + 1, by omega⟩ := by
          simp only [σ, Fin.val_succ]; rw [dif_pos (by omega)]
        rw [hleft, hright]
        exact hτstep ⟨t.val, hlt⟩
      · by_cases heq : t.val = len
        · have hleft : σ t.castSucc = μ := by
            simp only [σ, Fin.coe_castSucc]; rw [dif_pos (by omega)]
            have : (⟨t.val, by omega⟩ : Fin (len + 1)) = Fin.last len := by ext; simp [heq]
            rw [this, hτlast]
          have hright : σ t.succ = f 1 := by
            simp only [σ, Fin.val_succ]; rw [dif_neg (by omega)]
            have : t.val + 1 - len = 1 := by omega
            rw [this]
          rw [hleft, hright, ← hf0]
          exact hfstep 0
        · have hleft : σ t.castSucc = f (t.val - len) := by
            simp only [σ, Fin.coe_castSucc]; rw [dif_neg (by omega)]
          have hright : σ t.succ = f ((t.val - len) + 1) := by
            simp only [σ, Fin.val_succ]; rw [dif_neg (by omega)]
            have : t.val + 1 - len = (t.val - len) + 1 := by omega
            rw [this]
          rw [hleft, hright]
          exact hfstep (t.val - len)
    have hinj : Function.Injective σ := hno H σ hσ_dyn hσ0
    have hle := Fintype.card_le_of_injective σ hinj
    simp [H, N] at hle
    omega

/-- **Paper-equivalence from empty (scalar form):** `StrongConvergesFromEmpty G rank k` holds iff
every finite `k`-dynamics starting at `emptyMatching α` is acyclic (injective). -/
theorem strongConvergesFromEmpty_iff_no_cycle [Fintype α] {G : SimpleGraph α} {rank : α → α → ℕ}
    {k : ℕ} :
    StrongConvergesFromEmpty G rank k ↔
      ∀ (h : ℕ) (σ : Fin (h + 1) → Matching α),
        IsKDynamics G rank k σ → σ 0 = emptyMatching α → Function.Injective σ :=
  vecStrongConvergesFromEmpty_iff_no_cycle

/-- Bounded convergence length implies strong convergence (vector form). -/
theorem VecStrongConvergesIn.toStrongConverges [Fintype α] {G : SimpleGraph α} {rank : α → α → ℕ}
    {k : α → ℕ} {h : ℕ} (hb : VecStrongConvergesIn G rank k h) :
    VecStrongConverges G rank k := by
  refine WellFounded.intro fun μ => ?_
  by_contra hna
  obtain ⟨f, _, hfstep⟩ := exists_inf_chain_of_not_acc hna
  let σ : Fin ((h + 1) + 1) → Matching α := fun t => f t.val
  have hdyn : IsVecKDynamics G rank k σ := ⟨(hfstep 0).1, fun t => hfstep t.val⟩
  have hle := hb (h + 1) σ hdyn
  omega

/-- Bounded convergence length implies strong convergence (scalar form). -/
theorem StrongConvergesIn.toStrongConverges [Fintype α] {G : SimpleGraph α} {rank : α → α → ℕ}
    {k h : ℕ} (hb : StrongConvergesIn G rank k h) : StrongConverges G rank k :=
  VecStrongConvergesIn.toStrongConverges hb

end Core

end Roommates.Convergence
