import Convergence.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-
# Core definitions and lemmas for short `1`-blocking paths from stable submatchings

Provides reachability-in-exact-steps helpers, `μ₁`-invariant vertex subsets and submatchings,
the dependency digraph `dEdgeStep` (lifting the jealousy graph of Hoffman, Moeller, and Paturi,
WINE 2013, to matched vertices on arbitrary graphs) and locked-fragment invariance, and acyclic
`B-W` unraveling.
-/

namespace Roommates.Convergence.BipartiteK1Target

open Roommates Roommates.Convergence

section Core

variable {α : Type*} [DecidableEq α]

/-- Existence of a `k`-dynamics of exact length `h` from `μ` to `μ'`. -/
def KReachableIn (G : SimpleGraph α) (rank : α → α → ℕ) (k h : ℕ)
    (μ μ' : Matching α) : Prop :=
  ∃ σ : Fin (h + 1) → Matching α, IsKDynamics G rank k σ ∧ σ 0 = μ ∧ σ (Fin.last h) = μ'

theorem kReachableIn_refl {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} (hacc : IsAcceptable G μ) :
    KReachableIn G rank k 0 μ μ :=
  ⟨fun _ => μ, ⟨hacc, fun t => Fin.elim0 t⟩, rfl, rfl⟩

theorem kReachableIn_head {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ}
    {μ μ₁ μ' : Matching α} (hstep : KBlockingStep G rank k μ μ₁)
    (hreach : KReachableIn G rank k h μ₁ μ') :
    KReachableIn G rank k (h + 1) μ μ' := by
  rcases hreach with ⟨σ, hdyn, h0, hlast⟩
  refine ⟨Fin.cons μ σ, ⟨hstep.1, fun t => ?_⟩, rfl, ?_⟩
  · refine Fin.cases ?_ ?_ t
    · simpa [h0] using hstep
    · intro i; exact hdyn.2 i
  · simpa [Fin.last] using hlast

theorem kReachableIn_single {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ μ' : Matching α} (hstep : KBlockingStep G rank k μ μ') :
    KReachableIn G rank k 1 μ μ' :=
  kReachableIn_head hstep (kReachableIn_refl hstep.isAcceptable_right)

theorem kReachableIn_trans {G : SimpleGraph α} {rank : α → α → ℕ} {k h₁ h₂ : ℕ}
    {μ μ₁ μ₂ : Matching α}
    (hr₁ : KReachableIn G rank k h₁ μ μ₁) (hr₂ : KReachableIn G rank k h₂ μ₁ μ₂) :
    KReachableIn G rank k (h₁ + h₂) μ μ₂ := by
  induction h₁ generalizing μ with
  | zero =>
    rcases hr₁ with ⟨σ, _, h0, hlast⟩
    have heq : μ = μ₁ := by rw [← h0, ← hlast]; rfl
    subst heq; simpa using hr₂
  | succ h₁ ih =>
    rcases hr₁ with ⟨σ, hdyn, h0, hlast⟩
    have hstep : KBlockingStep G rank k μ (σ 1) := by
      have := hdyn.2 ⟨0, Nat.succ_pos _⟩; simpa [h0] using this
    have htail : KReachableIn G rank k h₁ (σ 1) μ₁ :=
      ⟨fun i => σ i.succ, ⟨hstep.isAcceptable_right, fun t => hdyn.2 t.succ⟩, rfl, hlast⟩
    have hres := kReachableIn_head hstep (ih htail)
    rwa [Nat.succ_add]

theorem kReachable_of_kReachableIn {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ}
    {μ μ' : Matching α} (hr : KReachableIn G rank k h μ μ') :
    KReachable G rank k μ μ' := by
  induction h generalizing μ with
  | zero =>
    rcases hr with ⟨σ, _, h0, hlast⟩
    have heq : μ = μ' := by rw [← h0, ← hlast]; rfl
    subst heq; exact Relation.ReflTransGen.refl
  | succ h ih =>
    rcases hr with ⟨σ, hdyn, h0, hlast⟩
    have hstep : KBlockingStep G rank k μ (σ 1) := by
      have := hdyn.2 ⟨0, Nat.succ_pos _⟩; simpa [h0] using this
    exact Relation.ReflTransGen.head hstep (ih ⟨fun i => σ i.succ,
      ⟨hstep.isAcceptable_right, fun t => hdyn.2 t.succ⟩, rfl, hlast⟩)

/-- `μ₀` is a submatching of `μ₁`: every edge of `μ₀` is an edge of `μ₁`. -/
def IsSubmatching (μ₀ μ₁ : Matching α) : Prop :=
  ∀ u : α, μ₀.val u ≠ u → μ₀.val u = μ₁.val u

/-- A finset `A` of vertices is a union of matched edges of `μ₁`. -/
def IsMatchInv (μ₁ : Matching α) (A : Finset α) : Prop :=
  ∀ x ∈ A, μ₁.val x ≠ x ∧ μ₁.val x ∈ A

private theorem subMatchingFun_involutive {μ₁ : Matching α} {A : Finset α}
    (hA : IsMatchInv μ₁ A) :
    Function.Involutive (fun x => if x ∈ A then x else μ₁.val x) := by
  intro x
  by_cases hx : x ∈ A
  · simp [hx]
  · have hmx : μ₁.val x ∉ A := fun h => hx (by simpa [μ₁.2 x] using (hA _ h).2)
    simp [hx, hmx, μ₁.2 x]

/-- Submatching obtained from `μ₁` by removing all edges whose endpoints lie in `A`. -/
def subMatching (μ₁ : Matching α) {A : Finset α} (hA : IsMatchInv μ₁ A) : Matching α :=
  ⟨(subMatchingFun_involutive hA).toPerm _, subMatchingFun_involutive hA⟩

@[simp] theorem subMatching_apply_mem {μ₁ : Matching α} {A : Finset α} (hA : IsMatchInv μ₁ A)
    {x : α} (hx : x ∈ A) : (subMatching μ₁ hA).val x = x := by
  simp [subMatching, hx]

@[simp] theorem subMatching_apply_not_mem {μ₁ : Matching α} {A : Finset α} (hA : IsMatchInv μ₁ A)
    {x : α} (hx : x ∉ A) : (subMatching μ₁ hA).val x = μ₁.val x := by
  simp [subMatching, hx]

theorem subMatching_isAcceptable {G : SimpleGraph α} {μ₁ : Matching α}
    (hacc : IsAcceptable G μ₁) {A : Finset α} (hA : IsMatchInv μ₁ A) :
    IsAcceptable G (subMatching μ₁ hA) := by
  intro x
  by_cases hx : x ∈ A
  · left; simp [hx]
  · rw [subMatching_apply_not_mem hA hx]; exact hacc x

/-- Vertices matched in `μ₁` that are single in `μ₀`. -/
def missingVerts [Fintype α] (μ₁ μ₀ : Matching α) : Finset α :=
  Finset.univ.filter (fun u => μ₁.val u ≠ u ∧ μ₀.val u = u)

theorem missingVerts_isMatchInv [Fintype α] {μ₀ μ₁ : Matching α}
    (hsub : IsSubmatching μ₀ μ₁) : IsMatchInv μ₁ (missingVerts μ₁ μ₀) := by
  intro x hx
  simp only [missingVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  refine ⟨hx.1, by intro h; exact hx.1 (by rw [← h, μ₁.2 x]), ?_⟩
  by_contra hne
  have h1 := hsub (μ₁.val x) hne
  rw [μ₁.2 x] at h1
  have h2 := μ₀.2 (μ₁.val x)
  rw [h1, hx.2] at h2
  exact hx.1 h2.symm

theorem subMatching_missingVerts [Fintype α] {μ₀ μ₁ : Matching α}
    (hsub : IsSubmatching μ₀ μ₁) :
    subMatching μ₁ (missingVerts_isMatchInv hsub) = μ₀ := by
  apply Subtype.ext; ext x
  by_cases hx : x ∈ missingVerts μ₁ μ₀
  · rw [subMatching_apply_mem _ hx]
    simp only [missingVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx.2.symm
  · rw [subMatching_apply_not_mem _ hx]
    simp only [missingVerts, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
    by_cases h1 : μ₁.val x = x
    · by_cases h0 : μ₀.val x = x
      · rw [h1, h0]
      · exact (hsub x h0).symm
    · exact (hsub x (hx h1)).symm

theorem isMatchInv_even {μ₁ : Matching α} {A : Finset α} (hA : IsMatchInv μ₁ A) :
    2 ∣ A.card := by
  induction hn : A.card using Nat.strongRecOn generalizing A with
  | ind n ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Finset.card_empty] at hn; subst hn; exact dvd_zero 2
    · have hmx_ne : μ₁.val x ≠ x := (hA x hx).1
      have hmx_mem : μ₁.val x ∈ A := (hA x hx).2
      let A' := (A.erase x).erase (μ₁.val x)
      have hA' : IsMatchInv μ₁ A' := by
        intro y hy
        simp only [A', Finset.mem_erase] at hy ⊢
        refine ⟨(hA y hy.2.2).1, ?_, ?_, (hA y hy.2.2).2⟩
        · intro h; exact hy.2.1 (by rw [← μ₁.2 y, h, μ₁.2 x])
        · intro h; exact hy.1 (by rw [← μ₁.2 y, h])
      have hcard : A'.card + 2 = A.card := by
        have h1 : μ₁.val x ∈ A.erase x := Finset.mem_erase.mpr ⟨hmx_ne, hmx_mem⟩
        have h2 : A'.card + 1 = (A.erase x).card := Finset.card_erase_add_one h1
        have h3 : (A.erase x).card + 1 = A.card := Finset.card_erase_add_one hx
        omega
      have hdvd : 2 ∣ A'.card := ih A'.card (by omega) hA' rfl
      omega

/-- Edge-dependency step `D(μ₁)` on matched vertices of `μ₁` (lifting the jealousy graph of
Hoffman, Moeller, and Paturi, WINE 2013, to matched vertices on arbitrary graphs): the edge
`{a, μ₁ a}` points to the distinct edge `{b, μ₁ b}` when some endpoint `u` of `{a, μ₁ a}` is
adjacent to some endpoint `x` of `{b, μ₁ b}` and `x` strictly prefers `u` over `μ₁ x`. -/
def dEdgeStep [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ : Matching α) (a b : α) : Prop :=
  μ₁.val a ≠ a ∧ μ₁.val b ≠ b ∧ b ≠ a ∧ b ≠ μ₁.val a ∧
  ∃ u, (u = a ∨ u = μ₁.val a) ∧ ∃ x, (x = b ∨ x = μ₁.val b) ∧
    G.Adj u x ∧ p.rank x u < p.rank x (μ₁.val x)

/-- Vertices reachable in `D(μ₁)` from a set `A`. -/
def dReach [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ : Matching α) (A : Finset α) (b : α) : Prop :=
  ∃ a ∈ A, Relation.ReflTransGen (dEdgeStep G p μ₁) a b

omit [DecidableEq α] in
theorem dEdgeStep_partner_left [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ : Matching α} {a b : α}
    (h : dEdgeStep G p μ₁ a b) : dEdgeStep G p μ₁ (μ₁.val a) b := by
  rcases h with ⟨ha, hb, hba, hbma, u, hu, x, hx, hadj, hlt⟩
  refine ⟨fun h => ha (by rw [← h, μ₁.2 a]), hb, hbma, by rwa [μ₁.2 a], u, ?_, x, hx, hadj, hlt⟩
  rcases hu with hu | hu
  · right; rw [hu, μ₁.2 a]
  · left; exact hu

omit [DecidableEq α] in
theorem dEdgeStep_partner_right [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ : Matching α} {a b : α}
    (h : dEdgeStep G p μ₁ a b) : dEdgeStep G p μ₁ a (μ₁.val b) := by
  rcases h with ⟨ha, hb, hba, hbma, u, hu, x, hx, hadj, hlt⟩
  refine ⟨ha, fun h => hb (by rw [← h, μ₁.2 b]),
    fun h => hbma (by rw [← h, μ₁.2 b]), fun h => hba (by rw [← μ₁.2 b, h, μ₁.2 a]),
    u, hu, x, ?_, hadj, hlt⟩
  rcases hx with hx | hx
  · right; rw [hx, μ₁.2 b]
  · left; exact hx

omit [DecidableEq α] in
theorem dReach_partner [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ : Matching α} {A : Finset α} (hA : IsMatchInv μ₁ A)
    {b : α} (h : dReach G p μ₁ A b) : dReach G p μ₁ A (μ₁.val b) := by
  rcases h with ⟨a, ha, hrt⟩
  rcases Relation.ReflTransGen.cases_tail hrt with heq | ⟨c, hrc, hstep⟩
  · rw [heq]; exact ⟨μ₁.val a, (hA a ha).2, Relation.ReflTransGen.refl⟩
  · exact ⟨a, ha, Relation.ReflTransGen.tail hrc (dEdgeStep_partner_right hstep)⟩

/-- Locked-fragment invariance: any `1`-blocking step preserves `μ₁` on matched vertices of `μ₁`
not in `dReach A`. -/
theorem locked_step_invariant [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ M M' : Matching α} {A : Finset α}
    (hstab : IsKStable G p.rank 1 μ₁) (hA : IsMatchInv μ₁ A)
    (hstep : KBlockingStep G p.rank 1 M M')
    (hinv : ∀ x, μ₁.val x ≠ x → ¬ dReach G p μ₁ A x → M.val x = μ₁.val x) :
    ∀ x, μ₁.val x ≠ x → ¬ dReach G p μ₁ A x → M'.val x = μ₁.val x := by
  rcases hstep with ⟨_, i, j, hb, rfl⟩
  have hnotS : ∀ {u v : α}, IsKBlockingPair G p.rank 1 M u v →
      μ₁.val u ≠ u → ¬ dReach G p μ₁ A u → False := by
    intro u v huv hu_ne hu_nr
    have hMu : M.val u = μ₁.val u := hinv u hu_ne hu_nr
    have hu_lt : p.rank u v < p.rank u (μ₁.val u) := by
      have h1 := huv.2.2.1; rw [hMu] at h1; omega
    have hμu_ne_v : μ₁.val u ≠ v := fun h => by rw [h] at hu_lt; omega
    have hv_ge : p.rank v (μ₁.val v) ≤ p.rank v u := by
      by_contra hlt; push_neg at hlt
      exact hstab.2 u v ⟨huv.1, hμu_ne_v, by omega, by omega⟩
    have hv_ne : μ₁.val v ≠ v := by
      intro h; have hself := p.rank_lt_self huv.1.symm; rw [h] at hv_ge; omega
    have hv_reach : dReach G p μ₁ A v := by
      by_contra hnr
      have hMv : M.val v = μ₁.val v := hinv v hv_ne hnr
      have h2 := huv.2.2.2; rw [hMv] at h2; omega
    have hstep_vu : dEdgeStep G p μ₁ v u := by
      refine ⟨hv_ne, hu_ne, (G.ne_of_adj huv.1), fun h => hμu_ne_v (by rw [h, μ₁.2 v]),
        v, Or.inl rfl, u, Or.inl rfl, huv.1.symm, hu_lt⟩
    rcases hv_reach with ⟨a, ha, hrt⟩
    exact hu_nr ⟨a, ha, Relation.ReflTransGen.tail hrt hstep_vu⟩
  have hb_sym : IsKBlockingPair G p.rank 1 M j i :=
    ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, M.2 j]), hb.2.2.2, hb.2.2.1⟩
  intro x hx_ne hx_nr
  have hxi : x ≠ i := fun h => hnotS hb (h ▸ hx_ne) (h ▸ hx_nr)
  have hxj : x ≠ j := fun h => hnotS hb_sym (h ▸ hx_ne) (h ▸ hx_nr)
  have hmx_ne : μ₁.val x ≠ x := hx_ne
  have hmx_nr : ¬ dReach G p μ₁ A (μ₁.val x) := fun h =>
    hx_nr (by simpa [μ₁.2 x] using dReach_partner hA h)
  have hmx_self : μ₁.val (μ₁.val x) ≠ μ₁.val x := by rw [μ₁.2 x]; exact hx_ne.symm
  have hMx : M.val x = μ₁.val x := hinv x hx_ne hx_nr
  have hmi : x ≠ M.val i := fun h => by
    have h1 : i = M.val x := by rw [h, M.2 i]
    rw [hMx] at h1
    exact hnotS hb (h1 ▸ hmx_self) (h1 ▸ hmx_nr)
  have hmj : x ≠ M.val j := fun h => by
    have h1 : j = M.val x := by rw [h, M.2 j]
    rw [hMx] at h1
    exact hnotS hb_sym (h1 ▸ hmx_self) (h1 ▸ hmx_nr)
  rw [blockingMove_apply_other M (G.ne_of_adj hb.1) hb.2.1 hxi hxj hmi hmj, hMx]

/-- Necessity of `D(μ₁)` reachability for `KReachable` from `subMatching μ₁ hA` to any matching
`μ` (not necessarily `1`-stable), for matched vertices `x` of `μ₁` with `μ₁.val x ≠ μ.val x`. -/
theorem dReach_of_kReachable [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ : Matching α} {A : Finset α}
    (hstab : IsKStable G p.rank 1 μ₁) (hA : IsMatchInv μ₁ A)
    (hreach : KReachable G p.rank 1 (subMatching μ₁ hA) μ) :
    ∀ x, μ₁.val x ≠ x → μ₁.val x ≠ μ.val x → dReach G p μ₁ A x := by
  have hinv : ∀ M, KReachable G p.rank 1 (subMatching μ₁ hA) M →
      ∀ x, μ₁.val x ≠ x → ¬ dReach G p μ₁ A x → M.val x = μ₁.val x := by
    intro M hM
    induction hM with
    | refl =>
      intro x _ hnr
      have hxA : x ∉ A := fun hx => hnr ⟨x, hx, Relation.ReflTransGen.refl⟩
      exact subMatching_apply_not_mem hA hxA
    | tail _ hstep ih =>
      exact locked_step_invariant hstab hA hstep ih
  intro x hx_ne hdiff
  by_contra hnr
  exact hdiff (hinv μ hreach x hx_ne hnr).symm

/-- Vertices strictly preferring their `μ`-partner over their `M`-partner. -/
def WSet [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (M μ : Matching α) (v : α) : Prop :=
  p.rank v (μ.val v) < p.rank v (M.val v)

/-- Vertices strictly preferring their `M`-partner over their `μ`-partner. -/
def BSet [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (M μ : Matching α) (v : α) : Prop :=
  p.rank v (M.val v) < p.rank v (μ.val v)

/-- One `B-W` alternating step on `WSet`: `u —μ→ μ u ∈ BSet —M→ M (μ u)`. -/
def bwStep [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (M μ : Matching α) (u v : α) : Prop :=
  WSet p M μ u ∧ BSet p M μ (μ.val u) ∧ M.val (μ.val u) = v

/-- Absence of directed `B-W` cycles of `M` relative to `μ`. -/
def NoBWCycle [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (M μ : Matching α) : Prop :=
  ∀ u : α, ¬ Relation.TransGen (bwStep p M μ) u u

omit [DecidableEq α] in
theorem rank_le_self_of_acc [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {M : Matching α} (hacc : IsAcceptable G M) (v : α) :
    p.rank v (M.val v) ≤ p.rank v v := by
  rcases hacc v with h | h
  · rw [h]
  · exact Nat.le_of_lt (p.rank_lt_self h)

omit [DecidableEq α] in
theorem wSet_or_bSet_of_ne [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {M μ : Matching α}
    (hM : IsAcceptable G M) (hμ : IsAcceptable G μ) {v : α} (hne : M.val v ≠ μ.val v) :
    WSet p M μ v ∨ BSet p M μ v := by
  rcases hM v with hMv | hMv
  · left; unfold WSet
    have hμv : G.Adj v (μ.val v) := (hμ v).resolve_left (fun h => hne (by rw [hMv, h]))
    rw [hMv]; exact p.rank_lt_self hμv
  · rcases hμ v with hμv | hμv
    · right; unfold BSet; rw [hμv]; exact p.rank_lt_self hMv
    · have hneq : p.rank v (M.val v) ≠ p.rank v (μ.val v) :=
        fun h => hne (p.rank_inj v _ _ hMv hμv h)
      unfold WSet BSet; omega

omit [DecidableEq α] in
theorem partner_mem_wSet_of_bSet [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {M μ : Matching α}
    (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ) {b : α} (hb : BSet p M μ b) :
    WSet p M μ (M.val b) := by
  have hb_ne_self : M.val b ≠ b := by
    intro h; have h1 := rank_le_self_of_acc p hstab.1 b; unfold BSet at hb; rw [h] at hb; omega
  have hadj : G.Adj b (M.val b) := (hM b).resolve_left hb_ne_self
  have hμb_ne : μ.val b ≠ M.val b := by
    intro h; unfold BSet at hb; rw [h] at hb; omega
  have hle : p.rank (M.val b) (μ.val (M.val b)) ≤ p.rank (M.val b) b := by
    by_contra hlt; push_neg at hlt
    exact hstab.2 b (M.val b) ⟨hadj, hμb_ne, by unfold BSet at hb; omega, by omega⟩
  have hne : μ.val (M.val b) ≠ b := fun h => hμb_ne (by
    calc μ.val b = μ.val (μ.val (M.val b)) := by rw [h]
      _ = M.val b := μ.2 _)
  have hμ_adj : G.Adj (M.val b) (μ.val (M.val b)) := by
    rcases hstab.1 (M.val b) with h | h
    · have hself := p.rank_lt_self hadj.symm; rw [h] at hle; omega
    · exact h
  have hneq : p.rank (M.val b) (μ.val (M.val b)) ≠ p.rank (M.val b) b :=
    fun h => hne (p.rank_inj (M.val b) _ _ hμ_adj hadj.symm h)
  unfold WSet; rw [M.2 b]; omega

private theorem acyclic_unraveling_step [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {M μ : Matching α}
    (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ)
    (hno : NoBWCycle p M μ) (hne : M ≠ μ) :
    ∃ M' : Matching α, KBlockingStep G p.rank 1 M M' ∧ NoBWCycle p M' μ ∧
      (Finset.univ.filter (fun x => M'.val x ≠ μ.val x)).card + 2 ≤
        (Finset.univ.filter (fun x => M.val x ≠ μ.val x)).card := by
  have hexW : ∃ w : α, WSet p M μ w := by
    have hex_ne : ∃ v : α, M.val v ≠ μ.val v := by
      by_contra h; push_neg at h; apply hne; apply Subtype.ext; ext v; exact h v
    rcases hex_ne with ⟨v, hv⟩
    rcases wSet_or_bSet_of_ne p hM hstab.1 hv with hw | hb
    · exact ⟨v, hw⟩
    · exact ⟨M.val v, partner_mem_wSet_of_bSet p hM hstab hb⟩
  let r : α → α → Prop := fun v u => Relation.TransGen (bwStep p M μ) u v
  haveI : IsTrans α r := ⟨fun _ _ _ h1 h2 => Relation.TransGen.trans h2 h1⟩
  haveI : IsIrrefl α r := ⟨fun x => hno x⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  let u := hwf.min {w | WSet p M μ w} hexW
  have huW : WSet p M μ u := hwf.min_mem {w | WSet p M μ w} hexW
  have hu_min : ∀ v, ¬ bwStep p M μ u v := by
    intro v huv
    have hvW : WSet p M μ v := by
      rw [← huv.2.2]; exact partner_mem_wSet_of_bSet p hM hstab huv.2.1
    exact hwf.not_lt_min {w | WSet p M μ w} hexW hvW (Relation.TransGen.single huv)
  set v := μ.val u with hv_def
  have hv_ne_u : v ≠ u := by
    intro h; have h1 := rank_le_self_of_acc p hM u; unfold WSet at huW
    rw [← hv_def, h] at huW; omega
  have hadj : G.Adj u v := (hstab.1 u).resolve_left hv_ne_u
  have hMu_ne_v : M.val u ≠ v := by
    intro h; unfold WSet at huW; rw [← hv_def, h] at huW; omega
  have hv_ne_μ : M.val v ≠ μ.val v := by
    intro h; apply hMu_ne_v; rw [← M.2 v, h, hv_def, μ.2 u]
  have hvW : WSet p M μ v := by
    rcases wSet_or_bSet_of_ne p hM hstab.1 hv_ne_μ with hw | hb
    · exact hw
    · exact False.elim (hu_min (M.val v) ⟨huW, hb, rfl⟩)
  have hbp : IsKBlockingPair G p.rank 1 M u v := by
    refine ⟨hadj, hMu_ne_v, ?_, ?_⟩
    · unfold WSet at huW; rw [← hv_def] at huW; omega
    · unfold WSet at hvW
      have hμv : μ.val v = u := by rw [hv_def, μ.2 u]
      rw [hμv] at hvW; omega
  let M' := blockingMove M (G.ne_of_adj hadj) hMu_ne_v
  have hstep : KBlockingStep G p.rank 1 M M' := ⟨hM, u, v, hbp, rfl⟩
  have hM'u : M'.val u = v := blockingMove_apply_left M (G.ne_of_adj hadj) hMu_ne_v
  have hM'v : M'.val v = u := blockingMove_apply_right M (G.ne_of_adj hadj) hMu_ne_v
  have hM'_eq_of_not : ∀ x, M'.val x ≠ x → x ≠ u → x ≠ v → M'.val x = M.val x := by
    intro x hx_ns hxu hxv
    have hxMu : x ≠ M.val u := fun h => hx_ns (by
      change blockingMoveFun M u v x = x
      rw [blockingMoveFun, if_neg hxu, if_neg hxv, if_pos (Or.inl h)])
    have hxMv : x ≠ M.val v := fun h => hx_ns (by
      change blockingMoveFun M u v x = x
      rw [blockingMoveFun, if_neg hxu, if_neg hxv, if_pos (Or.inr h)])
    exact blockingMove_apply_other M (G.ne_of_adj hadj) hMu_ne_v hxu hxv hxMu hxMv
  have hno' : NoBWCycle p M' μ := by
    intro x hcyc
    have hstep_lift : ∀ {a b : α}, Relation.TransGen (bwStep p M' μ) a a →
        bwStep p M' μ a b → bwStep p M μ a b := by
      intro a b haa hab
      have ha_ns : M'.val a ≠ a := by
        have hfrom : ∀ {c : α}, bwStep p M' μ c a → M'.val a ≠ a := by
          intro c hc
          have h1 := hc.2.1; have h2 := hc.2.2
          have hns : M'.val (μ.val c) ≠ μ.val c := by
            intro h; have hr := rank_le_self_of_acc p hstab.1 (μ.val c)
            unfold BSet at h1; rw [h] at h1; omega
          intro h; apply hns; rw [← h2, M'.2 (μ.val c)] at h; exact h.symm
        cases haa with
        | single hc => exact hfrom hc
        | tail _ hc => exact hfrom hc
      have hau : a ≠ u := fun h => by
        have := hab.1; unfold WSet at this; rw [h, hM'u, ← hv_def] at this; omega
      have hav : a ≠ v := fun h => by
        have := hab.1; unfold WSet at this; rw [h, hM'v, hv_def, μ.2 u] at this; omega
      have hμa_ns : M'.val (μ.val a) ≠ μ.val a := by
        intro h; have hr := rank_le_self_of_acc p hstab.1 (μ.val a)
        have h1 := hab.2.1; unfold BSet at h1; rw [h] at h1; omega
      have hμau : μ.val a ≠ u := fun h => hav (by rw [← μ.2 a, h, hv_def])
      have hμav : μ.val a ≠ v := fun h => hau (by rw [← μ.2 a, h, hv_def, μ.2 u])
      have hMa : M'.val a = M.val a := hM'_eq_of_not a ha_ns hau hav
      have hMμa : M'.val (μ.val a) = M.val (μ.val a) := hM'_eq_of_not (μ.val a) hμa_ns hμau hμav
      refine ⟨?_, ?_, ?_⟩
      · have := hab.1; unfold WSet at this ⊢; rwa [hMa] at this
      · have := hab.2.1; unfold BSet at this ⊢; rwa [hMμa] at this
      · rw [← hMμa]; exact hab.2.2
    have hlift : ∀ {y : α}, Relation.TransGen (bwStep p M' μ) x y →
        Relation.TransGen (bwStep p M' μ) y x → Relation.TransGen (bwStep p M μ) x y := by
      intro y hxy hyx
      induction hxy with
      | single h => exact Relation.TransGen.single (hstep_lift (Relation.TransGen.trans (Relation.TransGen.single h) hyx) h)
      | tail hxz hzy ih =>
        have hzx : Relation.TransGen (bwStep p M' μ) _ x := Relation.TransGen.head hzy hyx
        have hzz : Relation.TransGen (bwStep p M' μ) _ _ := Relation.TransGen.trans hzx hxz
        exact Relation.TransGen.tail (ih hzx) (hstep_lift hzz hzy)
    exact hno x (hlift hcyc hcyc)
  refine ⟨M', hstep, hno', ?_⟩
  set S := Finset.univ.filter (fun x => M.val x ≠ μ.val x)
  set S' := Finset.univ.filter (fun x => M'.val x ≠ μ.val x)
  have hsub : S' ⊆ (S.erase u).erase v := by
    intro x hx
    simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
    have hxu : x ≠ u := fun h => hx (by rw [h, hM'u, ← hv_def])
    have hxv : x ≠ v := fun h => hx (by rw [h, hM'v, hv_def, μ.2 u])
    refine ⟨hxv, hxu, fun hMx => hx ?_⟩
    have hxMu : x ≠ M.val u := fun h => by
      have h1 : μ.val x = u := by rw [← hMx, h, M.2 u]
      exact hMu_ne_v (by rw [← h, hv_def, ← h1, μ.2 x])
    have hxMv : x ≠ M.val v := fun h => by
      have h1 : μ.val x = v := by rw [← hMx, h, M.2 v]
      exact hv_ne_μ (by rw [← h, ← h1, μ.2 x])
    rw [blockingMove_apply_other M (G.ne_of_adj hadj) hMu_ne_v hxu hxv hxMu hxMv, hMx]
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMu_ne_v⟩
  have hvSu : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hv_ne_u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne_μ⟩⟩
  have hcard1 : ((S.erase u).erase v).card + 1 = (S.erase u).card := Finset.card_erase_add_one hvSu
  have hcard2 : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one huS
  have hle := Finset.card_le_card hsub
  omega

/-- Phase 2 (Acyclic Unraveling): any acceptable matching with no `B-W` cycle relative to a
`1`-stable matching `μ` reaches `μ` in at most `Fintype.card α / 2` `1`-blocking moves. -/
theorem acyclic_unraveling [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {M μ : Matching α}
    (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ) (hno : NoBWCycle p M μ) :
    ∃ h : ℕ, h ≤ Fintype.card α / 2 ∧ KReachableIn G p.rank 1 h M μ := by
  have hgen : ∀ (d : ℕ) (M : Matching α),
      (Finset.univ.filter (fun x => M.val x ≠ μ.val x)).card ≤ d →
      IsAcceptable G M → NoBWCycle p M μ →
      ∃ h : ℕ, h ≤ d / 2 ∧ KReachableIn G p.rank 1 h M μ := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro M hd hM hno
      by_cases hEq : M = μ
      · subst hEq; exact ⟨0, Nat.zero_le _, kReachableIn_refl hM⟩
      · obtain ⟨M', hstep, hno', hdrop⟩ := acyclic_unraveling_step p hM hstab hno hEq
        have hd' : (Finset.univ.filter (fun x => M'.val x ≠ μ.val x)).card ≤ d - 2 := by omega
        obtain ⟨h', hh', hreach⟩ := ih (d - 2) (by omega) M' hd' hstep.isAcceptable_right hno'
        exact ⟨h' + 1, by omega, kReachableIn_head hstep hreach⟩
  have hcard : (Finset.univ.filter (fun x => M.val x ≠ μ.val x)).card ≤ Fintype.card α :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact hgen (Fintype.card α) M hcard hM hno

end Core

end Roommates.Convergence.BipartiteK1Target
