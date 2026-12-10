import Convergence.Defs
import Convergence.SingleInstance

/-
# Core Definitions and Soundness for Target Reachability Below Degree `2k`

Defines the zero-active-jump condition `NoActiveJump`, the changed-vertex predicate `IsNewVert`,
the prerequisite relation `waitDep`, the four-clause reachability condition `ReachBelowCond`,
and the edge-count `newEdgeCount`.

Under `NoActiveJump` (which holds whenever every vertex `v` satisfies `G.degree v < 2 * k v`,
including uniform `k ≥ 1` with maximum degree at most `2 * k - 1`), proves that every active edge
formed during a dynamics stays matched permanently, every dynamics from `μ₀` to `μ` has length
equal to `newEdgeCount μ₀ μ`, and for acceptable `μ₀`, `VecKReachable G p.rank k μ₀ μ` implies
`ReachBelowCond G p.rank k μ₀ μ`.
-/

namespace Roommates.Convergence.ReachTargetBelow

open SimpleGraph Roommates Roommates.Convergence Roommates.Convergence.SingleInstance

section CoreDefs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An instance has no active jump when `activeJumpRel` is empty. -/
def NoActiveJump (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) : Prop :=
  ∀ e₁ e₂ : Sym2 α, ¬ activeJumpRel G rank k e₁ e₂

/-- A vertex `u` is matched in `μ` to a partner different from its `μ₀`-partner. -/
def IsNewVert (μ₀ μ : Matching α) (u : α) : Prop :=
  μ.val u ≠ u ∧ μ.val u ≠ μ₀.val u

/-- Directed prerequisite relation on vertices: firing the `μ`-edge of `x` requires `y`'s
`μ`-edge to fire strictly earlier so that `y` abandons its `μ₀`-partner in `{x, μ.val x}`. -/
def waitDep (rank : α → α → ℕ) (k : α → ℕ) (μ₀ μ : Matching α) (x y : α) : Prop :=
  ∃ z : α, (z = x ∨ z = μ.val x) ∧ IsNewVert μ₀ μ z ∧
    rank z (μ₀.val z) < rank z (μ.val z) + k z ∧ y = μ₀.val z

/-- Four-clause condition characterizing target reachability under `NoActiveJump`:
no stranded initial edge, every endpoint `u` of `μ \ μ₀` satisfies
`rank u (μ.val u) + k u ≤ G.degree u + 1` (active when `μ` is acceptable), every blocked endpoint
has a moving initial partner, and `waitDep` is acyclic. -/
def ReachBelowCond (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) (μ₀ μ : Matching α) : Prop :=
  (∀ u : α, μ₀.val u ≠ u → μ₀.val u ≠ μ.val u → μ.val u ≠ u ∨ μ.val (μ₀.val u) ≠ μ₀.val u) ∧
  (∀ u : α, IsNewVert μ₀ μ u → rank u (μ.val u) + k u ≤ G.degree u + 1) ∧
  (∀ u : α, IsNewVert μ₀ μ u → rank u (μ₀.val u) < rank u (μ.val u) + k u →
    μ.val (μ₀.val u) ≠ μ₀.val u) ∧
  (∀ u : α, ¬ Relation.TransGen (waitDep rank k μ₀ μ) u u)

/-- Number of edges in `μ` that are not in `μ₀`. -/
def newEdgeCount (μ₀ μ : Matching α) : ℕ :=
  (Finset.univ.filter (fun u : α => μ.val u ≠ u ∧ μ.val u ≠ μ₀.val u)).card / 2

omit [DecidableEq α] in
theorem noActiveJump_of_degree_lt_two_mul {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hdeg : ∀ v : α, G.degree v < 2 * k v) :
    NoActiveJump G p.rank k := by
  rintro e₁ e₂ ⟨hact₁, hact₂, x, y₁, y₂, he₁, he₂, hjump⟩
  subst he₁; subst he₂
  have h1 := (isActiveEdge_symm hact₁).2.1
  have h2 := (isActiveEdge_symm hact₂).1
  have hpos := p.rank_pos x y₂ h2
  have hd := hdeg x
  omega

private theorem vecKBlockingStep_preserves_active_edge {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hno : NoActiveJump G p.rank k)
    {μ₁ μ₂ : Matching α} (hstep : VecKBlockingStep G p.rank k μ₁ μ₂)
    {u v : α} (hact : IsActiveEdge G p.rank k s(u, v)) (huv : μ₁.val u = v) :
    μ₂.val u = v := by
  rcases hstep with ⟨hacc, a, b, hb, rfl⟩
  have hact_ab := isActiveEdge_of_vecKBlockingPair p hacc hb
  have hua : u ≠ a := by
    rintro rfl
    apply hno s(u, v) s(u, b)
    exact ⟨hact, hact_ab, u, v, b, rfl, rfl, by simpa [huv] using hb.2.2.1⟩
  have hub : u ≠ b := by
    rintro rfl
    apply hno s(u, v) s(a, u)
    exact ⟨hact, hact_ab, u, v, a, rfl, Sym2.eq_swap, by simpa [huv] using hb.2.2.2⟩
  have hvu : μ₁.val v = u := by rw [← huv, μ₁.2]
  have hva : v ≠ a := by
    rintro rfl
    apply hno s(u, v) s(v, b)
    exact ⟨hact, hact_ab, v, u, b, Sym2.eq_swap, rfl, by simpa [hvu] using hb.2.2.1⟩
  have hvb : v ≠ b := by
    rintro rfl
    apply hno s(u, v) s(a, v)
    exact ⟨hact, hact_ab, v, u, a, Sym2.eq_swap, Sym2.eq_swap, by simpa [hvu] using hb.2.2.2⟩
  have hma : u ≠ μ₁.val a := fun h => hva (by rw [← huv, h, μ₁.2])
  have hmb : u ≠ μ₁.val b := fun h => hvb (by rw [← huv, h, μ₁.2])
  rw [blockingMove_apply_other μ₁ (G.ne_of_adj hb.1) hb.2.1 hua hub hma hmb, huv]

private theorem isVecKDynamics_preserves_active_edge {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hno : NoActiveJump G p.rank k)
    {h : ℕ} {σ : Fin (h + 1) → Matching α} (hdyn : IsVecKDynamics G p.rank k σ)
    {u v : α} (hact : IsActiveEdge G p.rank k s(u, v))
    {t₀ : Fin (h + 1)} (ht₀ : (σ t₀).val u = v) :
    ∀ s : Fin (h + 1), t₀.val ≤ s.val → (σ s).val u = v := by
  intro ⟨s, hs⟩ hle
  simp only at hle
  induction s with
  | zero =>
    have h0 : t₀ = ⟨0, hs⟩ := Fin.ext (by change t₀.val = 0; omega)
    rw [← h0]; exact ht₀
  | succ m ih =>
    by_cases hlt : t₀.val ≤ m
    · have hm : (σ ⟨m, by omega⟩).val u = v := ih (by omega) hlt
      exact vecKBlockingStep_preserves_active_edge p hno (hdyn.2 ⟨m, by omega⟩) hact hm
    · have heq : t₀ = ⟨m + 1, hs⟩ := Fin.ext (by simp; omega)
      rw [← heq]; exact ht₀

omit [Fintype α] [DecidableEq α] in
private theorem exists_change_step {h : ℕ} {σ : Fin (h + 1) → Matching α} {u : α}
    {s₁ s₂ : Fin (h + 1)} (hle : s₁.val ≤ s₂.val)
    (hne : (σ s₁).val u ≠ (σ s₂).val u) :
    ∃ t : Fin h, s₁.val ≤ t.val ∧ t.val < s₂.val ∧
      (σ t.castSucc).val u = (σ s₁).val u ∧ (σ t.succ).val u ≠ (σ s₁).val u := by
  rcases s₂ with ⟨m, hm⟩
  simp only at hle ⊢
  induction m with
  | zero =>
    have : s₁ = ⟨0, hm⟩ := Fin.ext (by change s₁.val = 0; omega)
    exact absurd (by rw [this]) hne
  | succ n ih =>
    by_cases hprev : (σ s₁).val u = (σ ⟨n, by omega⟩).val u
    · refine ⟨⟨n, by omega⟩, ?_, by simp, hprev.symm, ?_⟩
      · change s₁.val ≤ n
        by_contra hgt
        have : s₁ = ⟨n + 1, hm⟩ := Fin.ext (by change s₁.val = n + 1; omega)
        exact hne (by rw [this])
      · simpa [Fin.succ] using hne.symm
    · have hle' : s₁.val ≤ n := by
        by_contra hgt
        have : s₁ = ⟨n + 1, hm⟩ := Fin.ext (by simp; omega)
        exact hne (by rw [this])
      obtain ⟨t, h1, h2, h3, h4⟩ := ih (by omega) hle' hprev
      exact ⟨t, h1, by omega, h3, h4⟩

private theorem step_pair_target_and_new {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hno : NoActiveJump G p.rank k)
    {μ₀ μ : Matching α} {h : ℕ} {σ : Fin (h + 1) → Matching α}
    (hdyn : IsVecKDynamics G p.rank k σ) (h0 : σ 0 = μ₀) (hlast : σ (Fin.last h) = μ)
    {t : Fin h} {a b : α} (hb : IsVecKBlockingPair G p.rank k (σ t.castSucc) a b)
    (hstep : σ t.succ = blockingMove (σ t.castSucc) (G.ne_of_adj hb.1) hb.2.1) :
    IsActiveEdge G p.rank k s(a, b) ∧ μ.val a = b ∧ μ.val b = a ∧
      IsNewVert μ₀ μ a ∧ IsNewVert μ₀ μ b := by
  have hacc_t := (hdyn.2 t).1
  have hact := isActiveEdge_of_vecKBlockingPair p hacc_t hb
  have hab_t : (σ t.succ).val a = b := by rw [hstep]; exact blockingMove_apply_left _ _ _
  have hμa : μ.val a = b := by
    rw [← hlast]; exact isVecKDynamics_preserves_active_edge p hno hdyn hact hab_t (Fin.last h) (by simp; omega)
  have hμb : μ.val b = a := by rw [← hμa, μ.2]
  have hne0 : μ₀.val a ≠ b := by
    intro heq0
    have hneq_t : (σ 0).val a ≠ (σ t.castSucc).val a := by
      rw [h0, heq0]; exact Ne.symm hb.2.1
    obtain ⟨r, _, _, hr1, hr2⟩ := exists_change_step (Nat.zero_le t.castSucc.val) hneq_t
    rw [h0, heq0] at hr1 hr2
    have hrb : (σ r.castSucc).val b = a := by rw [← hr1, (σ r.castSucc).2]
    rcases hdyn.2 r with ⟨hacc_r, c, d, hbr, hstepr⟩
    have hact_r := isActiveEdge_of_vecKBlockingPair p hacc_r hbr
    have hcd_end : μ.val c = d := by
      rw [← hlast]; exact isVecKDynamics_preserves_active_edge p hno hdyn hact_r
        (by rw [hstepr]; exact blockingMove_apply_left _ _ _) (Fin.last h) (by simp; omega)
    have hdc_end : μ.val d = c := by rw [← hcd_end, μ.2]
    by_cases hac : a = c
    · subst hac; exact hbr.2.1 (by rw [hr1, ← hμa, hcd_end])
    by_cases had : a = d
    · subst had; have hcb : c = b := by rw [← hdc_end, hμa]
      exact hbr.2.1 (by rw [hcb, hrb])
    by_cases hbc : b = c
    · subst hbc; exact hbr.2.1 (by rw [hrb, ← hμb, hcd_end])
    by_cases hbd : b = d
    · subst hbd; have hca : c = a := by rw [← hdc_end, hμb]
      exact hbr.2.1 (by rw [hca, hr1])
    have hma : a ≠ (σ r.castSucc).val c := fun hm => hbc (by rw [← hr1, hm, (σ r.castSucc).2])
    have hmb : a ≠ (σ r.castSucc).val d := fun hm => hbd (by rw [← hr1, hm, (σ r.castSucc).2])
    rw [hstepr, blockingMove_apply_other _ (G.ne_of_adj hbr.1) hbr.2.1 hac had hma hmb] at hr2
    exact hr2 hr1
  have hne0' : μ₀.val b ≠ a := fun h => hne0 (by rw [← h, μ₀.2])
  exact ⟨hact, hμa, hμb, ⟨by rw [hμa]; exact (G.ne_of_adj hb.1).symm, by rw [hμa]; exact Ne.symm hne0⟩,
    ⟨by rw [hμb]; exact G.ne_of_adj hb.1, by rw [hμb]; exact Ne.symm hne0'⟩⟩

omit [Fintype α] [DecidableEq α] in
private theorem exists_last_step_to {h : ℕ} {σ : Fin (h + 1) → Matching α} {u v : α}
    (h0 : (σ 0).val u ≠ v) (hlast : (σ (Fin.last h)).val u = v) :
    ∃ t : Fin h, (σ t.castSucc).val u ≠ v ∧ (σ t.succ).val u = v := by
  suffices ∀ (m : ℕ) (hm : m ≤ h), (σ ⟨m, by omega⟩).val u = v →
      ∃ t : Fin h, (σ t.castSucc).val u ≠ v ∧ (σ t.succ).val u = v from
    this h le_rfl (by simpa [Fin.last] using hlast)
  intro m
  induction m with
  | zero => intro _ hz; exact absurd hz h0
  | succ n ih =>
    intro hm hnv
    by_cases hp : (σ ⟨n, by omega⟩).val u = v
    · exact ih (by omega) hp
    · exact ⟨⟨n, by omega⟩, hp, hnv⟩

private theorem step_of_isNewVert {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {μ₀ μ : Matching α}
    {h : ℕ} {σ : Fin (h + 1) → Matching α}
    (h0 : σ 0 = μ₀) (hlast : σ (Fin.last h) = μ)
    {u : α} (hu : IsNewVert μ₀ μ u) :
    ∃ t : Fin h, ∀ (a b : α) (hb : IsVecKBlockingPair G p.rank k (σ t.castSucc) a b),
      σ t.succ = blockingMove (σ t.castSucc) (G.ne_of_adj hb.1) hb.2.1 → u = a ∨ u = b := by
  obtain ⟨t, hpre, hpost⟩ := exists_last_step_to (σ := σ) (u := u) (v := μ.val u)
    (by rw [h0]; exact Ne.symm hu.2) (by rw [hlast])
  refine ⟨t, fun a b hb hstep => ?_⟩
  by_contra hnab
  push_neg at hnab
  have hv : (σ t.succ).val u = blockingMoveFun (σ t.castSucc) a b u := by
    rw [hstep]; rfl
  rw [hpost] at hv
  unfold blockingMoveFun at hv
  rw [if_neg hnab.1, if_neg hnab.2] at hv
  split_ifs at hv with hmid
  · exact hu.1 hv
  · exact hpre hv.symm

private theorem step_unique_vert {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hno : NoActiveJump G p.rank k)
    {μ₀ μ : Matching α} {h : ℕ} {σ : Fin (h + 1) → Matching α}
    (hdyn : IsVecKDynamics G p.rank k σ) (h0 : σ 0 = μ₀) (hlast : σ (Fin.last h) = μ)
    {t₁ t₂ : Fin h} {a₁ b₁ a₂ b₂ : α}
    (hb₁ : IsVecKBlockingPair G p.rank k (σ t₁.castSucc) a₁ b₁)
    (hs₁ : σ t₁.succ = blockingMove (σ t₁.castSucc) (G.ne_of_adj hb₁.1) hb₁.2.1)
    (hb₂ : IsVecKBlockingPair G p.rank k (σ t₂.castSucc) a₂ b₂)
    (hs₂ : σ t₂.succ = blockingMove (σ t₂.castSucc) (G.ne_of_adj hb₂.1) hb₂.2.1)
    {u : α} (hu₁ : u = a₁ ∨ u = b₁) (hu₂ : u = a₂ ∨ u = b₂) :
    t₁ = t₂ := by
  have hlt_contra : ∀ (r₁ r₂ : Fin h) (x₁ y₁ x₂ y₂ : α),
      (hb : IsVecKBlockingPair G p.rank k (σ r₁.castSucc) x₁ y₁) →
      (σ r₁.succ = blockingMove (σ r₁.castSucc) (G.ne_of_adj hb.1) hb.2.1) →
      (hb' : IsVecKBlockingPair G p.rank k (σ r₂.castSucc) x₂ y₂) →
      (σ r₂.succ = blockingMove (σ r₂.castSucc) (G.ne_of_adj hb'.1) hb'.2.1) →
      (u = x₁ ∨ u = y₁) → (u = x₂ ∨ u = y₂) → r₁.val < r₂.val → False := by
    intro r₁ r₂ x₁ y₁ x₂ y₂ hbx hsx hby hsy hux huy hlt
    have hx := step_pair_target_and_new p hno hdyn h0 hlast hbx hsx
    have hy := step_pair_target_and_new p hno hdyn h0 hlast hby hsy
    have hact_u : IsActiveEdge G p.rank k s(u, μ.val u) := by
      rcases hux with rfl | rfl
      · simpa [hx.2.1] using hx.1
      · simpa [hx.2.2.1, Sym2.eq_swap] using hx.1
    have hpost_u : (σ r₁.succ).val u = μ.val u := by
      rcases hux with rfl | rfl
      · rw [hsx, blockingMove_apply_left, hx.2.1]
      · rw [hsx, blockingMove_apply_right, hx.2.2.1]
    have hkeep : (σ r₂.castSucc).val u = μ.val u :=
      isVecKDynamics_preserves_active_edge p hno hdyn hact_u hpost_u r₂.castSucc (by simp; omega)
    rcases huy with rfl | rfl
    · exact hby.2.1 (by rw [hkeep, hy.2.1])
    · exact hby.2.1 (by rw [← hy.2.2.1, ← hkeep, (σ r₂.castSucc).2])
  rcases Nat.lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
  · exact absurd (hlt_contra t₁ t₂ a₁ b₁ a₂ b₂ hb₁ hs₁ hb₂ hs₂ hu₁ hu₂ hlt) id
  · exact Fin.ext heq
  · exact absurd (hlt_contra t₂ t₁ a₂ b₂ a₁ b₁ hb₂ hs₂ hb₁ hs₁ hu₂ hu₁ hgt) id

theorem length_eq_newEdgeCount_of_isVecKDynamics {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hno : NoActiveJump G p.rank k)
    {μ₀ μ : Matching α} {h : ℕ} {σ : Fin (h + 1) → Matching α}
    (hdyn : IsVecKDynamics G p.rank k σ) (h0 : σ 0 = μ₀) (hlast : σ (Fin.last h) = μ) :
    h = newEdgeCount μ₀ μ := by
  classical
  have hstep_ex : ∀ t : Fin h, ∃ a b : α,
      ∃ hb : IsVecKBlockingPair G p.rank k (σ t.castSucc) a b,
      σ t.succ = blockingMove (σ t.castSucc) (G.ne_of_adj hb.1) hb.2.1 := fun t => (hdyn.2 t).2
  let aOf : Fin h → α := fun t => (hstep_ex t).choose
  let bOf : Fin h → α := fun t => (hstep_ex t).choose_spec.choose
  have hspec : ∀ t : Fin h, ∃ hb : IsVecKBlockingPair G p.rank k (σ t.castSucc) (aOf t) (bOf t),
      σ t.succ = blockingMove (σ t.castSucc) (G.ne_of_adj hb.1) hb.2.1 :=
    fun t => (hstep_ex t).choose_spec.choose_spec
  have hVeq : Finset.univ.filter (fun u : α => μ.val u ≠ u ∧ μ.val u ≠ μ₀.val u) =
      (Finset.univ : Finset (Fin h)).biUnion (fun t => ({aOf t, bOf t} : Finset α)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      obtain ⟨t, ht⟩ := step_of_isNewVert p h0 hlast hu
      obtain ⟨hb, hs⟩ := hspec t
      exact ⟨t, ht (aOf t) (bOf t) hb hs⟩
    · rintro ⟨t, hu⟩
      obtain ⟨hb, hs⟩ := hspec t
      have hi := step_pair_target_and_new p hno hdyn h0 hlast hb hs
      rcases hu with rfl | rfl
      · exact hi.2.2.2.1
      · exact hi.2.2.2.2
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin h))
      (fun t => ({aOf t, bOf t} : Finset α)) := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
    obtain ⟨hb₁, hs₁⟩ := hspec t₁
    obtain ⟨hb₂, hs₂⟩ := hspec t₂
    exact hne (step_unique_vert p hno hdyn h0 hlast hb₁ hs₁ hb₂ hs₂ hu₁ hu₂)
  have hcard : (Finset.univ.filter (fun u : α => μ.val u ≠ u ∧ μ.val u ≠ μ₀.val u)).card = 2 * h := by
    rw [hVeq, Finset.card_biUnion hdisj]
    have h2 : ∀ t : Fin h, ({aOf t, bOf t} : Finset α).card = 2 := by
      intro t
      obtain ⟨hb, _⟩ := hspec t
      exact Finset.card_pair (G.ne_of_adj hb.1)
    simp [h2, Nat.mul_comm]
  unfold newEdgeCount
  rw [hcard]
  omega

private theorem blocked_partner_step_lt {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hno : NoActiveJump G p.rank k)
    {μ₀ μ : Matching α} {h : ℕ} {σ : Fin (h + 1) → Matching α}
    (hdyn : IsVecKDynamics G p.rank k σ) (h0 : σ 0 = μ₀) (hlast : σ (Fin.last h) = μ)
    {u : α} {t : Fin h} {a b : α}
    (hb : IsVecKBlockingPair G p.rank k (σ t.castSucc) a b)
    (hs : σ t.succ = blockingMove (σ t.castSucc) (G.ne_of_adj hb.1) hb.2.1)
    (hu : u = a ∨ u = b) (hblk : p.rank u (μ₀.val u) < p.rank u (μ.val u) + k u) :
    ∃ (r : Fin h) (c d : α) (hbr : IsVecKBlockingPair G p.rank k (σ r.castSucc) c d),
      σ r.succ = blockingMove (σ r.castSucc) (G.ne_of_adj hbr.1) hbr.2.1 ∧
      r.val < t.val ∧ (μ₀.val u = c ∨ μ₀.val u = d) := by
  have hi := step_pair_target_and_new p hno hdyn h0 hlast hb hs
  have hgain : p.rank u (μ.val u) + k u ≤ p.rank u ((σ t.castSucc).val u) := by
    rcases hu with rfl | rfl
    · rw [hi.2.1]; exact hb.2.2.1
    · rw [hi.2.2.1]; exact hb.2.2.2
  have hneq : (σ 0).val u ≠ (σ t.castSucc).val u := by
    rw [h0]; intro heq; rw [heq] at hblk; omega
  obtain ⟨r, _, hrt, hr1, hr2⟩ := exists_change_step (σ := σ) (Nat.zero_le t.castSucc.val) hneq
  rw [h0] at hr1 hr2
  rcases hdyn.2 r with ⟨_, c, d, hbr, hsr⟩
  have huc : u ≠ c := fun h => (Nat.ne_of_lt hrt)
    (congrArg Fin.val (step_unique_vert p hno hdyn h0 hlast hbr hsr hb hs (Or.inl h) hu))
  have hud : u ≠ d := fun h => (Nat.ne_of_lt hrt)
    (congrArg Fin.val (step_unique_vert p hno hdyn h0 hlast hbr hsr hb hs (Or.inr h) hu))
  have hhit : μ₀.val u = c ∨ μ₀.val u = d := by
    by_contra hmiss; push_neg at hmiss
    have hmc : u ≠ (σ r.castSucc).val c := fun hm => hmiss.1 (by rw [← hr1, hm, (σ r.castSucc).2])
    have hmd : u ≠ (σ r.castSucc).val d := fun hm => hmiss.2 (by rw [← hr1, hm, (σ r.castSucc).2])
    rw [hsr, blockingMove_apply_other _ (G.ne_of_adj hbr.1) hbr.2.1 huc hud hmc hmd] at hr2
    exact hr2 hr1
  exact ⟨r, c, d, hbr, hsr, hrt, hhit⟩

theorem reachBelowCond_of_isVecKDynamics {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hno : NoActiveJump G p.rank k)
    {μ₀ μ : Matching α} {h : ℕ} {σ : Fin (h + 1) → Matching α}
    (hdyn : IsVecKDynamics G p.rank k σ) (h0 : σ 0 = μ₀) (hlast : σ (Fin.last h) = μ) :
    ReachBelowCond G p.rank k μ₀ μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u _ hne
    by_contra hboth; push_neg at hboth
    have hneq : (σ 0).val u ≠ (σ (Fin.last h)).val u := by rw [h0, hlast]; exact hne
    obtain ⟨r, _, _, hr1, hr2⟩ := exists_change_step (σ := σ) (Nat.zero_le _) hneq
    rw [h0] at hr1 hr2
    rcases hdyn.2 r with ⟨_, c, d, hbr, hsr⟩
    have hi := step_pair_target_and_new p hno hdyn h0 hlast hbr hsr
    have huc : u ≠ c := fun hm => hi.2.2.2.1.1 (by rw [← hm, hboth.1])
    have hud : u ≠ d := fun hm => hi.2.2.2.2.1 (by rw [← hm, hboth.1])
    have hmc : u ≠ (σ r.castSucc).val c := fun hm => by
      have hceq : c = μ₀.val u := by rw [← hr1, hm, (σ r.castSucc).2]
      exact hi.2.2.2.1.1 (by rw [hceq, hboth.2])
    have hmd : u ≠ (σ r.castSucc).val d := fun hm => by
      have hdeq : d = μ₀.val u := by rw [← hr1, hm, (σ r.castSucc).2]
      exact hi.2.2.2.2.1 (by rw [hdeq, hboth.2])
    rw [hsr, blockingMove_apply_other _ (G.ne_of_adj hbr.1) hbr.2.1 huc hud hmc hmd] at hr2
    exact hr2 hr1
  · intro u hu
    obtain ⟨t, ht⟩ := step_of_isNewVert p h0 hlast hu
    rcases hdyn.2 t with ⟨_, a, b, hb, hs⟩
    have hi := step_pair_target_and_new p hno hdyn h0 hlast hb hs
    rcases ht a b hb hs with rfl | rfl
    · rw [hi.2.1]; exact (isActiveEdge_symm hi.1).2.1
    · rw [hi.2.2.1]; exact (isActiveEdge_symm hi.1).2.2
  · intro u hu hblk
    obtain ⟨t, ht⟩ := step_of_isNewVert p h0 hlast hu
    rcases hdyn.2 t with ⟨_, a, b, hb, hs⟩
    obtain ⟨r, c, d, hbr, hsr, _, hhit⟩ :=
      blocked_partner_step_lt p hno hdyn h0 hlast hb hs (ht a b hb hs) hblk
    have hi := step_pair_target_and_new p hno hdyn h0 hlast hbr hsr
    rcases hhit with heq | heq
    · rw [heq]; exact hi.2.2.2.1.1
    · rw [heq]; exact hi.2.2.2.2.1
  · have hdrop : ∀ x y : α, waitDep p.rank k μ₀ μ x y →
        ∀ (tx : Fin h) (ax bx : α) (hbx : IsVecKBlockingPair G p.rank k (σ tx.castSucc) ax bx),
          σ tx.succ = blockingMove (σ tx.castSucc) (G.ne_of_adj hbx.1) hbx.2.1 →
          (x = ax ∨ x = bx) →
        ∃ (ty : Fin h) (ay by' : α) (hby : IsVecKBlockingPair G p.rank k (σ ty.castSucc) ay by'),
          σ ty.succ = blockingMove (σ ty.castSucc) (G.ne_of_adj hby.1) hby.2.1 ∧
          (y = ay ∨ y = by') ∧ ty.val < tx.val := by
      rintro x y ⟨z, hzx, _, hblk, rfl⟩ tx ax bx hbx hsx hxab
      have hi := step_pair_target_and_new p hno hdyn h0 hlast hbx hsx
      have hzab : z = ax ∨ z = bx := by
        rcases hzx with rfl | rfl
        · exact hxab
        · rcases hxab with rfl | rfl
          · exact Or.inr hi.2.1
          · exact Or.inl hi.2.2.1
      obtain ⟨r, c, d, hbr, hsr, hrt, hhit⟩ :=
        blocked_partner_step_lt p hno hdyn h0 hlast hbx hsx hzab hblk
      exact ⟨r, c, d, hbr, hsr, hhit, hrt⟩
    have htg : ∀ x y : α, Relation.TransGen (waitDep p.rank k μ₀ μ) x y →
        ∀ (tx : Fin h) (ax bx : α) (hbx : IsVecKBlockingPair G p.rank k (σ tx.castSucc) ax bx),
          σ tx.succ = blockingMove (σ tx.castSucc) (G.ne_of_adj hbx.1) hbx.2.1 →
          (x = ax ∨ x = bx) →
        ∃ (ty : Fin h) (ay by' : α) (hby : IsVecKBlockingPair G p.rank k (σ ty.castSucc) ay by'),
          σ ty.succ = blockingMove (σ ty.castSucc) (G.ne_of_adj hby.1) hby.2.1 ∧
          (y = ay ∨ y = by') ∧ ty.val < tx.val := by
      intro x y hrel
      induction hrel with
      | single hxy => exact hdrop _ _ hxy
      | tail _ hbc ih =>
        intro tx ax bx hbx hsx hx
        obtain ⟨tb, ab, bb, hbb, hsb, hb_mem, hlt1⟩ := ih tx ax bx hbx hsx hx
        obtain ⟨tc, ac, bc, hbc', hsc, hc_mem, hlt2⟩ := hdrop _ _ hbc tb ab bb hbb hsb hb_mem
        exact ⟨tc, ac, bc, hbc', hsc, hc_mem, Nat.lt_trans hlt2 hlt1⟩
    intro u hcyc
    have hnew_u : IsNewVert μ₀ μ u := by
      cases hcyc with
      | single h =>
        rcases h with ⟨z, hzu, hz, _, _⟩
        rcases hzu with rfl | rfl
        · exact hz
        · exact ⟨fun hm => hz.1 (by rw [hm, hm]), fun hm => hz.2 (by rw [μ.2, hm, μ₀.2])⟩
      | tail _ h =>
        rcases h with ⟨z, _, hz, hblk, hu⟩
        obtain ⟨t, ht⟩ := step_of_isNewVert p h0 hlast hz
        rcases hdyn.2 t with ⟨_, a, b, hb, hs⟩
        obtain ⟨r, c, d, hbr, hsr, _, hhit⟩ :=
          blocked_partner_step_lt p hno hdyn h0 hlast hb hs (ht a b hb hs) hblk
        have hi := step_pair_target_and_new p hno hdyn h0 hlast hbr hsr
        rw [hu]
        rcases hhit with heq | heq
        · rw [heq]; exact hi.2.2.2.1
        · rw [heq]; exact hi.2.2.2.2
    obtain ⟨tu, htu⟩ := step_of_isNewVert p h0 hlast hnew_u
    rcases hdyn.2 tu with ⟨_, au, bu, hbu, hsu⟩
    obtain ⟨tu', au', bu', hbu', hsu', hu', hlt⟩ := htg u u hcyc tu au bu hbu hsu (htu au bu hbu hsu)
    have heq := step_unique_vert p hno hdyn h0 hlast hbu' hsu' hbu hsu hu' (htu au bu hbu hsu)
    omega

theorem reachBelowCond_of_vecKReachable {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hno : NoActiveJump G p.rank k)
    {μ₀ μ : Matching α} (hacc : IsAcceptable G μ₀) (hr : VecKReachable G p.rank k μ₀ μ) :
    ReachBelowCond G p.rank k μ₀ μ := by
  have hex : ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      IsVecKDynamics G p.rank k σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ := by
    induction hr with
    | refl => exact ⟨0, fun _ => μ₀, ⟨hacc, fun t => Fin.elim0 t⟩, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨h, σ, hdyn, h0, hlast⟩ := ih
      let σ' : Fin (h + 2) → Matching α := fun i =>
        if hi : i.val ≤ h then σ ⟨i.val, by omega⟩ else c
      refine ⟨h + 1, σ', ⟨by simpa [σ', h0] using hacc, fun t => ?_⟩, by simp [σ', h0], by simp [σ']⟩
      by_cases hlt : t.val < h
      · have h1 : σ' t.castSucc = σ ⟨t.val, by omega⟩ := by
          simp only [σ', Fin.coe_castSucc]; rw [dif_pos (by omega)]
        have h2 : σ' t.succ = σ ⟨t.val + 1, by omega⟩ := by
          simp only [σ', Fin.val_succ]; rw [dif_pos (by omega)]
        rw [h1, h2]; exact hdyn.2 ⟨t.val, hlt⟩
      · have h1 : σ' t.castSucc = b := by
          simp only [σ', Fin.coe_castSucc]; rw [dif_pos (by omega)]
          have : (⟨t.val, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp; omega)
          rw [this, hlast]
        have h2 : σ' t.succ = c := by simp only [σ', Fin.val_succ]; rw [dif_neg (by omega)]
        rw [h1, h2]; exact hbc
  obtain ⟨h, σ, hdyn, h0, hlast⟩ := hex
  exact reachBelowCond_of_isVecKDynamics p hno hdyn h0 hlast

end CoreDefs

end Roommates.Convergence.ReachTargetBelow
