import Convergence.BipartiteK1TargetCore
import Convergence.BipartiteK1Target

/-!
# Cycle and static-pair decomposition and spanning forest for TargetUpper

## What is known
- `Convergence.BipartiteK1TargetCore` defines `WSet`, `BSet`, `dEdgeStep`, `dReach`,
  `IsSubmatching`, `subMatching`, and proves `dReach_of_kReachable` and `partner_mem_wSet_of_bSet`.
- E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability in the roommate problem"
  (working paper, revised April 16, 2003; Theorem 1): when a stable matching exists and
  preferences are strict, from any unstable matching there exists a finite sequence of
  blocking-pair moves leading to some stable matching (no path-length bound is stated).

## What is in Lean
- Component decomposition of two `1`-stable matchings `μ₁`, `μ` on any finite simple graph into
  disjoint static pairs and alternating `B-W` cycles (`CycleData`, `Comp`), and existence of a
  pruned spanning forest (`CompTree`, `CompTree.Valid`, `CompForest`, `exists_compForest`)
  covering all vertices where `μ₁` and `μ` differ.

## What is not in Lean
- Move execution and length bounds are in `Convergence.TargetUpperMoves` and
  `Convergence.TargetUpper` (not in this file).
- Whether `(3 / 2) * n - 4` is met for odd `n` or for `n ∈ {6, 8, 10}`.
- Starting matchings that are not submatchings of a `1`-stable matching, weak preferences
  (ties), and higher thresholds `k ≥ 2`.

## Limits
- Applies to finite simple graphs with strict preference profiles (`GraphProfile G`) and
  `1`-stable matchings (`k = 1`).
-/

namespace Roommates.Convergence.TargetUpper

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

section Decomp

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem wSet_iff_bSet_swap {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {M₁ M₂ : Matching α} {x : α} :
    WSet p M₁ M₂ x ↔ BSet p M₂ M₁ x := Iff.rfl

omit [DecidableEq α] in
private theorem mu_mem_bSet_of_wSet {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : WSet p μ₁ μ x) : BSet p μ₁ μ (μ.val x) :=
  partner_mem_wSet_of_bSet p hstab.1 hstab₁ hx

private theorem mu1_mem_bSet_of_wSet {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : WSet p μ₁ μ x) : BSet p μ₁ μ (μ₁.val x) := by
  classical
  let W : Finset α := Finset.univ.filter (fun y => WSet p μ₁ μ y)
  let f : α → α := fun y => μ₁.val (μ.val y)
  have hf_maps : ∀ y ∈ W, f y ∈ W := by
    intro y hy
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact partner_mem_wSet_of_bSet p hstab₁.1 hstab (mu_mem_bSet_of_wSet p hstab₁ hstab hy)
  have hf_inj : Set.InjOn f W := by
    intro a _ b _ hab
    have h1 : μ.val a = μ.val b := by
      calc μ.val a = μ₁.val (μ₁.val (μ.val a)) := (μ₁.2 _).symm
        _ = μ₁.val (μ₁.val (μ.val b)) := congrArg μ₁.val hab
        _ = μ.val b := μ₁.2 _
    calc a = μ.val (μ.val a) := (μ.2 _).symm
      _ = μ.val (μ.val b) := congrArg μ.val h1
      _ = b := μ.2 _
  have hsurj : W.image f = W :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hf_maps)
      (by rw [Finset.card_image_of_injOn hf_inj])
  have hxW : x ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [← hsurj] at hxW
  rcases Finset.mem_image.mp hxW with ⟨y, hyW, hyx⟩
  have hy : WSet p μ₁ μ y := (Finset.mem_filter.mp hyW).2
  have hEq : μ₁.val x = μ.val y := by rw [← hyx]; exact μ₁.2 _
  rw [hEq]
  exact mu_mem_bSet_of_wSet p hstab₁ hstab hy

/-- Every vertex in `BSet p μ₁ μ` has its `μ`-partner in `WSet p μ₁ μ`. -/
private theorem mu_mem_wSet_of_bSet {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : BSet p μ₁ μ x) : WSet p μ₁ μ (μ.val x) :=
  mu1_mem_bSet_of_wSet p hstab hstab₁ hx

/-- Every vertex in `WSet p μ₁ μ` is matched in both `μ₁` and `μ`. -/
theorem matched_of_wSet {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : WSet p μ₁ μ x) : μ₁.val x ≠ x ∧ μ.val x ≠ x := by
  have h1 : μ.val x ≠ x := by
    intro h; have hr := rank_le_self_of_acc p hstab₁.1 x; unfold WSet at hx; rw [h] at hx; omega
  have h2 : μ₁.val x ≠ x := by
    have hb := mu1_mem_bSet_of_wSet p hstab₁ hstab hx
    intro h; have hr := rank_le_self_of_acc p hstab.1 x; unfold BSet at hb; rw [h, h] at hb; omega
  exact ⟨h2, h1⟩

/-- Every vertex in `BSet p μ₁ μ` is matched in both `μ₁` and `μ`. -/
theorem matched_of_bSet {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : BSet p μ₁ μ x) : μ₁.val x ≠ x ∧ μ.val x ≠ x :=
  (matched_of_wSet p hstab hstab₁ hx).symm

/-- Two `1`-stable matchings on a finite graph leave the same vertices unmatched. -/
private theorem mu1_self_iff_mu_self {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (x : α) : μ₁.val x = x ↔ μ.val x = x := by
  by_cases heq : μ₁.val x = μ.val x
  · rw [heq]
  · rcases wSet_or_bSet_of_ne p hstab₁.1 hstab.1 heq with hw | hb
    · have ⟨h1, h2⟩ := matched_of_wSet p hstab₁ hstab hw; exact iff_of_false h1 h2
    · have ⟨h1, h2⟩ := matched_of_bSet p hstab₁ hstab hb; exact iff_of_false h1 h2

/-- One alternating `B-W` cycle of `μ₁` and `μ`, parameterized by its `L ≥ 2` `WSet` vertices. -/
structure CycleData {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ μ : Matching α) where
  L : ℕ
  hL : 2 ≤ L
  m : Fin L → α
  hm_inj : Function.Injective m
  hm_W : ∀ i, WSet p μ₁ μ (m i)
  hstep : ∀ i : Fin L,
    μ.val (μ₁.val (m i)) = m ⟨if i.val + 1 < L then i.val + 1 else 0, by split_ifs <;> omega⟩

namespace CycleData

variable {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α}

/-- Cyclic successor in `Fin C.L`. -/
def next (C : CycleData p μ₁ μ) (i : Fin C.L) : Fin C.L :=
  ⟨if i.val + 1 < C.L then i.val + 1 else 0, by have := C.hL; split_ifs <;> omega⟩

/-- Cyclic predecessor in `Fin C.L`. -/
def prev (C : CycleData p μ₁ μ) (i : Fin C.L) : Fin C.L :=
  ⟨if i.val = 0 then C.L - 1 else i.val - 1, by have := C.hL; split_ifs <;> omega⟩

/-- The `BSet` partner `μ₁ (m i)` of `m i`. -/
def w (C : CycleData p μ₁ μ) (i : Fin C.L) : α := μ₁.val (C.m i)

/-- The `2 * C.L` vertices of the cycle. -/
def verts (C : CycleData p μ₁ μ) : Finset α :=
  Finset.univ.image C.m ∪ Finset.univ.image C.w

/-- Rotate a cycle so index `k` moves to index `0`. -/
private def rotate (C : CycleData p μ₁ μ) (k : Fin C.L) : CycleData p μ₁ μ where
  L := C.L
  hL := C.hL
  m := fun i => C.m ⟨(i.val + k.val) % C.L, Nat.mod_lt _ (by have := C.hL; omega)⟩
  hm_inj := by
    intro a b hab
    have h := congrArg Fin.val (C.hm_inj hab)
    dsimp at h
    have ha := a.isLt; have hb := b.isLt; have hk := k.isLt; have hL := C.hL
    ext
    have h1 : (a.val + k.val) % C.L = (b.val + k.val) % C.L := h
    by_cases ha' : a.val + k.val < C.L <;> by_cases hb' : b.val + k.val < C.L
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1; omega
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hb'] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  hm_W := fun i => C.hm_W _
  hstep := fun i => by
    have h := C.hstep ⟨(i.val + k.val) % C.L, Nat.mod_lt _ (by have := C.hL; omega)⟩
    rw [h]; congr 1; ext; dsimp only
    have hi := i.isLt; have hk := k.isLt; have hL := C.hL
    have hmod : ∀ a < C.L, (if a + 1 < C.L then a + 1 else 0) = (a + 1) % C.L := by
      intro a ha; split_ifs with h1
      · exact (Nat.mod_eq_of_lt h1).symm
      · have he : a + 1 = C.L := by omega
        rw [he, Nat.mod_self]
    rw [hmod _ (Nat.mod_lt _ (by omega)), hmod _ hi, Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega

omit [DecidableEq α] in
/-- `next` and `prev` are mutual inverses. -/
theorem prev_next (C : CycleData p μ₁ μ) (i : Fin C.L) : C.prev (C.next i) = i := by
  have hi := i.isLt; have hL := C.hL; ext
  by_cases h : i.val + 1 < C.L
  · simp [next, prev, h]
  · simp [next, prev, h]; omega

omit [DecidableEq α] in
/-- `next` and `prev` are mutual inverses. -/
private theorem next_prev (C : CycleData p μ₁ μ) (i : Fin C.L) : C.next (C.prev i) = i := by
  have hi := i.isLt; have hL := C.hL; ext; dsimp only [next, prev]; split_ifs <;> omega

/-- `C.w i` lies in `BSet p μ₁ μ`. -/
theorem hw_B (C : CycleData p μ₁ μ) (hstab₁ : IsKStable G p.rank 1 μ₁)
    (hstab : IsKStable G p.rank 1 μ) (i : Fin C.L) : BSet p μ₁ μ (C.w i) :=
  mu1_mem_bSet_of_wSet p hstab₁ hstab (C.hm_W i)

omit [DecidableEq α] in
/-- `C.w` is injective. -/
theorem hw_inj (C : CycleData p μ₁ μ) : Function.Injective C.w := by
  intro a b hab
  exact C.hm_inj (by calc C.m a = μ₁.val (C.w a) := (μ₁.2 _).symm
    _ = μ₁.val (C.w b) := congrArg μ₁.val hab
    _ = C.m b := μ₁.2 _)

/-- `C.m i` and `C.w j` are always distinct. -/
theorem m_ne_w (C : CycleData p μ₁ μ) (hstab₁ : IsKStable G p.rank 1 μ₁)
    (hstab : IsKStable G p.rank 1 μ) (i j : Fin C.L) : C.m i ≠ C.w j := by
  intro h; have hW := C.hm_W i; have hB := C.hw_B hstab₁ hstab j
  rw [h] at hW; unfold WSet at hW; unfold BSet at hB; omega

omit [DecidableEq α] in
/-- `μ (C.w i) = C.m (C.next i)`. -/
theorem mu_w (C : CycleData p μ₁ μ) (i : Fin C.L) : μ.val (C.w i) = C.m (C.next i) :=
  C.hstep i

omit [DecidableEq α] in
/-- `μ (C.m i) = C.w (C.prev i)`. -/
theorem mu_m (C : CycleData p μ₁ μ) (i : Fin C.L) : μ.val (C.m i) = C.w (C.prev i) := by
  have h := C.mu_w (C.prev i)
  rw [C.next_prev i] at h
  calc μ.val (C.m i) = μ.val (μ.val (C.w (C.prev i))) := by rw [← h]
    _ = C.w (C.prev i) := μ.2 _

/-- A cycle has `2 * C.L` vertices. -/
theorem card_verts (C : CycleData p μ₁ μ) (hstab₁ : IsKStable G p.rank 1 μ₁)
    (hstab : IsKStable G p.rank 1 μ) : C.verts.card = 2 * C.L := by
  have hdisj : Disjoint (Finset.univ.image C.m) (Finset.univ.image C.w) := by
    rw [Finset.disjoint_left]; intro x hxm hxw
    rcases Finset.mem_image.mp hxm with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxw with ⟨j, _, hj⟩
    exact C.m_ne_w hstab₁ hstab i j hj.symm
  rw [verts, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ C.hm_inj,
      Finset.card_image_of_injective _ C.hw_inj, Finset.card_fin]
  omega

/-- Rotating a cycle preserves its vertex set. -/
private theorem rotate_verts (C : CycleData p μ₁ μ) (k : Fin C.L) :
    (C.rotate k).verts = C.verts := by
  have hL := C.hL; have hk := k.isLt
  have him : Finset.univ.image (C.rotate k).m = Finset.univ.image C.m := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, rotate]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(j.val + C.L - k.val) % C.L, Nat.mod_lt _ (by omega)⟩, ?_⟩
      congr 1; ext; dsimp only
      rw [Nat.mod_add_mod]
      have hj := j.isLt
      have h1 : j.val + C.L - k.val + k.val = j.val + C.L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hiw : Finset.univ.image (C.rotate k).w = Finset.univ.image C.w := by
    have h1 : Finset.univ.image (C.rotate k).w = (Finset.univ.image (C.rotate k).m).image μ₁.val := by
      ext x; simp [w]
    have h2 : Finset.univ.image C.w = (Finset.univ.image C.m).image μ₁.val := by
      ext x; simp [w]
    rw [h1, h2, him]
  simp only [verts, him, hiw]

end CycleData

/-- Every `WSet` vertex `x` starts a `CycleData` with `C.m 0 = x`. -/
private theorem exists_cycleData_of_wSet {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : WSet p μ₁ μ x) :
    ∃ C : CycleData p μ₁ μ, C.m ⟨0, by have := C.hL; omega⟩ = x := by
  classical
  let g : α → α := fun y => μ.val (μ₁.val y)
  have hg_inj : Function.Injective g := fun a b hab => by
    have h1 : μ₁.val a = μ₁.val b := by
      calc μ₁.val a = μ.val (μ.val (μ₁.val a)) := (μ.2 _).symm
        _ = μ.val (μ.val (μ₁.val b)) := congrArg μ.val hab
        _ = μ₁.val b := μ.2 _
    calc a = μ₁.val (μ₁.val a) := (μ₁.2 _).symm
      _ = μ₁.val (μ₁.val b) := congrArg μ₁.val h1
      _ = b := μ₁.2 _
  have hg_W : ∀ k, WSet p μ₁ μ (g^[k] x) := by
    intro k; induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mu_mem_wSet_of_bSet p hstab₁ hstab (mu1_mem_bSet_of_wSet p hstab₁ hstab ih)
  have hex : ∃ k > 0, g^[k] x = x := by
    have hnot : ¬ Function.Injective (fun i : Fin (Fintype.card α + 1) => g^[i.val] x) := by
      intro hinj; have := Fintype.card_le_of_injective _ hinj; simp at this
    unfold Function.Injective at hnot; push_neg at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm hne.symm (by have := Fin.val_ne_of_ne hne; omega)
    refine ⟨j.val - i.val, by omega, ?_⟩
    have hpow : g^[i.val] (g^[j.val - i.val] x) = g^[i.val] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt)]; exact hij.symm
    exact (Function.Injective.iterate hg_inj i.val) hpow
  let L := Nat.find hex
  have hL_spec : L > 0 ∧ g^[L] x = x := Nat.find_spec hex
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have h1 : g x = x := by simpa [hL1] using hL_spec.2
    have heq : μ₁.val x = μ.val x := by
      calc μ₁.val x = μ.val (μ.val (μ₁.val x)) := (μ.2 _).symm
        _ = μ.val x := congrArg μ.val h1
    unfold WSet at hx; rw [heq] at hx; omega
  refine ⟨⟨L, hL_ge2, fun i => g^[i.val] x, ?_, fun i => hg_W i.val, ?_⟩, rfl⟩
  · intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by have := Fin.val_ne_of_ne hne; omega)
    have hpow : g^[i.val] (g^[j.val - i.val] x) = g^[i.val] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt)]; exact hij.symm
    have hret : g^[j.val - i.val] x = x := (Function.Injective.iterate hg_inj i.val) hpow
    exact Nat.find_min hex (show j.val - i.val < L by omega) ⟨by omega, hret⟩
  · intro i; dsimp only
    have hstep1 : μ.val (μ₁.val (g^[i.val] x)) = g^[i.val + 1] x :=
      (Function.iterate_succ_apply' g i.val x).symm
    rw [hstep1]; split_ifs with hlt
    · rfl
    · have he : i.val + 1 = L := by have := i.isLt; omega
      rw [he, hL_spec.2]; rfl

/-- Component of the decomposition of two `1`-stable matchings: static pair or `B-W` cycle. -/
inductive Comp {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ μ : Matching α) where
  | static (x : α) (hx : μ₁.val x ≠ x) (heq : μ₁.val x = μ.val x)
  | cycle (C : CycleData p μ₁ μ)

/-- Vertex set of a component. -/
def Comp.verts {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α} :
    Comp p μ₁ μ → Finset α
  | .static x _ _ => {x, μ₁.val x}
  | .cycle C => C.verts

/-- Number of matched pairs (`1` for static, `C.L ≥ 2` for cycle). -/
def Comp.len {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α} :
    Comp p μ₁ μ → ℕ
  | .static _ _ _ => 1
  | .cycle C => C.L

/-- Vertex count of a component equals `2 * c.len`. -/
theorem Comp.card_verts {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (c : Comp p μ₁ μ) : c.verts.card = 2 * c.len := by
  cases c with
  | static x hx _ => simp [Comp.verts, Comp.len, Finset.card_pair hx.symm]
  | cycle C => exact C.card_verts hstab₁ hstab

omit [DecidableEq α] in
/-- Every `CycleData` has `m` closed under `g^[k]` for all `k`. -/
private theorem cycleData_iterate_mem {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ : Matching α} (C : CycleData p μ₁ μ)
    (i : Fin C.L) (k : ℕ) :
    (fun y => μ.val (μ₁.val y))^[k] (C.m i) =
      C.m ⟨(i.val + k) % C.L, Nat.mod_lt _ (by have := C.hL; omega)⟩ := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, C.hstep]
    congr 1; ext; dsimp only
    have hL := C.hL
    have hm : (i.val + k) % C.L < C.L := Nat.mod_lt _ (by omega)
    split_ifs with h1
    · rw [← Nat.mod_eq_of_lt h1, Nat.mod_add_mod, Nat.add_assoc]
    · have he : (i.val + k) % C.L + 1 = C.L := by omega
      have h2 : (i.val + (k + 1)) % C.L = ((i.val + k) % C.L + 1) % C.L := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [h2, he, Nat.mod_self]

/-- Two `B-W` cycles sharing any vertex have identical vertex sets. -/
private theorem cycleData_verts_eq_of_mem {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {C₁ C₂ : CycleData p μ₁ μ} {z : α}
    (hz₁ : z ∈ C₁.verts) (hz₂ : z ∈ C₂.verts) : C₁.verts = C₂.verts := by
  have hex : ∃ i j, C₁.m i = C₂.m j := by
    simp only [CycleData.verts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz₁ hz₂
    rcases hz₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hz₂ with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨i, j, hj.symm⟩
    · have := C₁.hm_W i; rw [← hj] at this
      have := C₂.hw_B hstab₁ hstab j; unfold WSet at *; unfold BSet at *; omega
    · have := C₂.hm_W j; rw [hj] at this
      have := C₁.hw_B hstab₁ hstab i; unfold WSet at *; unfold BSet at *; omega
    · exact ⟨i, j, by calc C₁.m i = μ₁.val (C₁.w i) := (μ₁.2 _).symm
        _ = μ₁.val (C₂.w j) := congrArg μ₁.val hj.symm
        _ = C₂.m j := μ₁.2 _⟩
  rcases hex with ⟨i, j, hij⟩
  have hsub : ∀ {A B : CycleData p μ₁ μ} (a : Fin A.L) (b : Fin B.L),
      A.m a = B.m b → A.verts ⊆ B.verts := by
    intro A B a b hab x hx
    have hmem_m : ∀ t : Fin A.L, ∃ s : Fin B.L, A.m t = B.m s := by
      intro t
      let k := (t.val + A.L - a.val) % A.L
      have h1 := cycleData_iterate_mem A a k
      have h2 := cycleData_iterate_mem B b k
      rw [hab] at h1
      have htk : (a.val + k) % A.L = t.val := by
        have ht := t.isLt; have ha := a.isLt; have hAL := A.hL
        dsimp only [k]; rw [Nat.add_mod_mod]
        have heq : a.val + (t.val + A.L - a.val) = t.val + A.L := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      refine ⟨⟨(b.val + k) % B.L, Nat.mod_lt _ (by have := B.hL; omega)⟩, ?_⟩
      have hAt : A.m ⟨(a.val + k) % A.L, Nat.mod_lt _ (by have := A.hL; omega)⟩ = A.m t := by
        congr 1; exact Fin.ext htk
      rw [← hAt, ← h1, h2]
    simp only [CycleData.verts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rcases hmem_m t with ⟨s, hs⟩; exact Or.inl ⟨s, hs.symm⟩
    · rcases hmem_m t with ⟨s, hs⟩; exact Or.inr ⟨s, by simp [CycleData.w, hs]⟩
  exact Finset.Subset.antisymm (hsub i j hij) (hsub j i hij.symm)

/-- Every matched vertex `x` of `μ₁` belongs to a `Comp p μ₁ μ`, rotated so `x` is at pair `0`
if the component is a cycle. -/
private theorem exists_comp_of_matched {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : μ₁.val x ≠ x) :
    ∃ c : Comp p μ₁ μ, x ∈ c.verts ∧
      match c with
      | .static y _ _ => x = y ∨ x = μ₁.val y
      | .cycle C => x = C.m ⟨0, by have := C.hL; omega⟩ ∨ x = C.w ⟨0, by have := C.hL; omega⟩ := by
  by_cases heq : μ₁.val x = μ.val x
  · exact ⟨.static x hx heq, by simp [Comp.verts], Or.inl rfl⟩
  · rcases wSet_or_bSet_of_ne p hstab₁.1 hstab.1 heq with hw | hb
    · obtain ⟨C, hC0⟩ := exists_cycleData_of_wSet p hstab₁ hstab hw
      refine ⟨.cycle C, ?_, Or.inl hC0.symm⟩
      simp only [Comp.verts, CycleData.verts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨⟨0, by have := C.hL; omega⟩, hC0⟩
    · have hw : WSet p μ₁ μ (μ₁.val x) := partner_mem_wSet_of_bSet p hstab₁.1 hstab hb
      obtain ⟨C, hC0⟩ := exists_cycleData_of_wSet p hstab₁ hstab hw
      have hxw : C.w ⟨0, by have := C.hL; omega⟩ = x := by simp [CycleData.w, hC0, μ₁.2 x]
      refine ⟨.cycle C, ?_, Or.inr hxw.symm⟩
      simp only [Comp.verts, CycleData.verts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨⟨0, by have := C.hL; omega⟩, hxw⟩

/-- Two components sharing a vertex have identical vertex sets. -/
private theorem comp_verts_eq_of_mem {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {c₁ c₂ : Comp p μ₁ μ} {z : α} (hz₁ : z ∈ c₁.verts) (hz₂ : z ∈ c₂.verts) :
    c₁.verts = c₂.verts := by
  have hstat : ∀ {x : α} (hx : μ₁.val x ≠ x) (heq : μ₁.val x = μ.val x) {y : α},
      y ∈ ({x, μ₁.val x} : Finset α) → μ₁.val y = μ.val y := by
    intro x _ heq y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact heq
    · rw [μ₁.2 x, heq, μ.2 x]
  have hcyc_ne : ∀ {C : CycleData p μ₁ μ} {y : α}, y ∈ C.verts → μ₁.val y ≠ μ.val y := by
    intro C y hy heq
    simp only [CycleData.verts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := C.hm_W i; unfold WSet at this; rw [heq] at this; omega
    · have := C.hw_B hstab₁ hstab i; unfold BSet at this; rw [heq] at this; omega
  cases c₁ with
  | static x₁ hx₁ heq₁ =>
    cases c₂ with
    | static x₂ hx₂ heq₂ =>
      simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂ ⊢
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | h2
      · rfl
      · ext y; simp only [Finset.mem_insert, Finset.mem_singleton, h2, μ₁.2 x₂]; tauto
      · ext y; simp only [Finset.mem_insert, Finset.mem_singleton, μ₁.2 x₁]; tauto
      · have : x₁ = x₂ := by
          calc x₁ = μ₁.val (μ₁.val x₁) := (μ₁.2 _).symm
            _ = μ₁.val (μ₁.val x₂) := congrArg μ₁.val h2
            _ = x₂ := μ₁.2 _
        rw [this]
    | cycle C₂ => exact False.elim (hcyc_ne hz₂ (hstat hx₁ heq₁ hz₁))
  | cycle C₁ =>
    cases c₂ with
    | static x₂ hx₂ heq₂ => exact False.elim (hcyc_ne hz₁ (hstat hx₂ heq₂ hz₂))
    | cycle C₂ => exact cycleData_verts_eq_of_mem hstab₁ hstab hz₁ hz₂

/-- Components are `μ₁`-invariant and `μ`-invariant. -/
private theorem Comp.mu1_mem {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ μ : Matching α} (c : Comp p μ₁ μ) {x : α} (hx : x ∈ c.verts) :
    μ₁.val x ∈ c.verts := by
  cases c with
  | static y _ _ =>
    simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (μ₁.2 y)
  | cycle C =>
    simp only [Comp.verts, CycleData.verts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i, (μ₁.2 (C.m i)).symm⟩

/-- Components are `μ`-invariant. -/
private theorem Comp.mu_mem {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ μ : Matching α} (c : Comp p μ₁ μ) {x : α} (hx : x ∈ c.verts) :
    μ.val x ∈ c.verts := by
  cases c with
  | static y _ heq =>
    simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr heq.symm
    · exact Or.inl (by rw [heq, μ.2 y])
  | cycle C =>
    simp only [Comp.verts, CycleData.verts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr ⟨C.prev i, (C.mu_m i).symm⟩
    · exact Or.inl ⟨C.next i, (C.mu_w i).symm⟩

/-- Rooted tree of components connected by `dEdgeStep` witness edges `(u, v)`. -/
inductive CompTree {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ μ : Matching α) where
  | node (comp : Comp p μ₁ μ) (children : List (α × α × CompTree p μ₁ μ))

namespace CompTree

variable {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α}

/-- Root component of a `CompTree`. -/
def root : CompTree p μ₁ μ → Comp p μ₁ μ
  | .node c _ => c

/-- Children list of a `CompTree`. -/
def ch : CompTree p μ₁ μ → List (α × α × CompTree p μ₁ μ)
  | .node _ cs => cs

/-- Vertex set of a `CompTree` (and helper for a list of child edges). -/
def verts : CompTree p μ₁ μ → Finset α
  | .node c cs => c.verts ∪ vertsList cs
where
  vertsList : List (α × α × CompTree p μ₁ μ) → Finset α
    | [] => ∅
    | (_, _, t) :: rest => verts t ∪ vertsList rest

/-- Total number of matched pairs in a `CompTree`. -/
def totalLen : CompTree p μ₁ μ → ℕ
  | .node c cs => c.len + lenList cs
where
  lenList : List (α × α × CompTree p μ₁ μ) → ℕ
    | [] => 0
    | (_, _, t) :: rest => totalLen t + lenList rest

/-- Entry condition: `v` lies in `c.verts` and at pair `0` if `c` is a cycle. -/
def IsEntry (c : Comp p μ₁ μ) (v : α) : Prop :=
  match c with
  | .static y _ _ => v = y ∨ v = μ₁.val y
  | .cycle C => v = C.m ⟨0, by have := C.hL; omega⟩ ∨ v = C.w ⟨0, by have := C.hL; omega⟩

/-- Well-formedness of a pruned component tree: leaves are cycles, edges witness `dEdgeStep`
into pair `0`, and all component vertex sets are pairwise disjoint. -/
def Valid : CompTree p μ₁ μ → Prop
  | .node c cs =>
    (cs = [] → ∃ C, c = .cycle C) ∧
    Disjoint c.verts (verts.vertsList cs) ∧
    ValidList c cs
where
  ValidList (c : Comp p μ₁ μ) : List (α × α × CompTree p μ₁ μ) → Prop
    | [] => True
    | (u, v, t) :: rest =>
      u ∈ c.verts ∧ IsEntry t.root v ∧ G.Adj u v ∧
      p.rank v u < p.rank v (μ₁.val v) ∧
      Valid t ∧ Disjoint t.verts (verts.vertsList rest) ∧ ValidList c rest

/-- Total vertex count of a valid `CompTree` equals `2 * T.totalLen`. -/
theorem card_verts (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ) :
    ∀ T : CompTree p μ₁ μ, T.Valid → T.verts.card = 2 * T.totalLen
  | .node c cs, hvalid => by
    simp only [Valid] at hvalid
    rcases hvalid with ⟨_, hdisj, hvl⟩
    simp only [verts, totalLen]
    rw [Finset.card_union_of_disjoint hdisj, c.card_verts hstab₁ hstab,
        card_vertsList hstab₁ hstab c cs hvl]; omega
where
  card_vertsList (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
      (c : Comp p μ₁ μ) :
      ∀ l : List (α × α × CompTree p μ₁ μ), Valid.ValidList c l →
        (verts.vertsList l).card = 2 * totalLen.lenList l
    | [], _ => by simp [verts.vertsList, totalLen.lenList]
    | (_, _, t) :: rest, hl => by
      simp only [Valid.ValidList] at hl
      rcases hl with ⟨_, _, _, _, hvt, hdt, hvr⟩
      simp only [verts.vertsList, totalLen.lenList]
      rw [Finset.card_union_of_disjoint hdt, card_verts hstab₁ hstab t hvt,
          card_vertsList hstab₁ hstab c rest hvr]; omega

/-- Stability properties of a valid tree edge `(u, v)` between disjoint components. -/
theorem edge_props (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {c c' : Comp p μ₁ μ} {u v : α} (hdisj : Disjoint c.verts c'.verts)
    (hu : u ∈ c.verts) (hv : v ∈ c'.verts) (hadj : G.Adj u v)
    (hvu : p.rank v u < p.rank v (μ₁.val v)) :
    p.rank u (μ₁.val u) < p.rank u v ∧
    (p.rank u v < p.rank u (μ.val u) →
      BSet p μ₁ μ u ∧ WSet p μ₁ μ v ∧ p.rank v (μ.val v) < p.rank v u) := by
  have hne₁ : μ₁.val u ≠ v := fun h =>
    Finset.disjoint_left.mp hdisj (c.mu1_mem hu) (h ▸ hv)
  have hu_le : p.rank u (μ₁.val u) ≤ p.rank u v := by
    by_contra hlt; push_neg at hlt
    exact hstab₁.2 u v ⟨hadj, hne₁, by omega, by omega⟩
  have hu_adj₁ : G.Adj u (μ₁.val u) := by
    rcases hstab₁.1 u with h | h
    · have := p.rank_lt_self hadj; rw [h] at hu_le; omega
    · exact h
  have hu_lt₁ : p.rank u (μ₁.val u) < p.rank u v := by
    have hneq : p.rank u (μ₁.val u) ≠ p.rank u v := fun h => hne₁ (p.rank_inj u _ _ hu_adj₁ hadj h)
    omega
  refine ⟨hu_lt₁, fun hlt2 => ?_⟩
  have hne : μ.val u ≠ v := fun h =>
    Finset.disjoint_left.mp hdisj (c.mu_mem hu) (h ▸ hv)
  have hv_le : p.rank v (μ.val v) ≤ p.rank v u := by
    by_contra hlt; push_neg at hlt
    exact hstab.2 u v ⟨hadj, hne, by omega, by omega⟩
  have hv_adj : G.Adj v (μ.val v) := by
    rcases hstab.1 v with h | h
    · have := p.rank_lt_self hadj.symm; rw [h] at hv_le; omega
    · exact h
  have hv_lt : p.rank v (μ.val v) < p.rank v u := by
    have hneq : p.rank v (μ.val v) ≠ p.rank v u :=
      fun h => hne (by have h1 := p.rank_inj v _ _ hv_adj hadj.symm h; calc μ.val u = μ.val (μ.val v) := by rw [h1]
        _ = v := μ.2 v)
    omega
  exact ⟨by unfold BSet; omega, by unfold WSet; omega, hv_lt⟩

end CompTree

/-- Canonical component vertex set containing `x` (or `∅` if `μ₁ x = x`). -/
private noncomputable def compSet {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (x : α) : Finset α :=
  if hx : μ₁.val x ≠ x then (exists_comp_of_matched p hstab₁ hstab hx).choose.verts else ∅

private theorem compSet_eq_verts {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {c : Comp p μ₁ μ} {x : α} (hx : x ∈ c.verts) :
    compSet p hstab₁ hstab x = c.verts := by
  have hne : μ₁.val x ≠ x := by
    cases c with
    | static y hy _ =>
      simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hy
      · rw [μ₁.2 y]; exact hy.symm
    | cycle C =>
      simp only [Comp.verts, CycleData.verts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (matched_of_wSet p hstab₁ hstab (C.hm_W i)).1
      · exact (matched_of_bSet p hstab₁ hstab (C.hw_B hstab₁ hstab i)).1
  simp only [compSet, dif_pos hne]
  exact comp_verts_eq_of_mem hstab₁ hstab (exists_comp_of_matched p hstab₁ hstab hne).choose_spec.1 hx

private theorem mem_compSet_self {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : μ₁.val x ≠ x) : x ∈ compSet p hstab₁ hstab x := by
  simp only [compSet, dif_pos hx]
  exact (exists_comp_of_matched p hstab₁ hstab hx).choose_spec.1

private theorem compSet_disjoint_of_ne {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x y : α} (hx : μ₁.val x ≠ x) (hy : μ₁.val y ≠ y)
    (hne : compSet p hstab₁ hstab x ≠ compSet p hstab₁ hstab y) :
    Disjoint (compSet p hstab₁ hstab x) (compSet p hstab₁ hstab y) := by
  rw [Finset.disjoint_left]; intro z hzx hzy
  simp only [compSet, dif_pos hx, dif_pos hy] at hzx hzy hne
  exact hne (comp_verts_eq_of_mem hstab₁ hstab hzx hzy)

/-- Directed step between distinct component vertex sets. -/
private def CompStep {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (S₁ S₂ : Finset α) : Prop :=
  (∃ x, μ₁.val x ≠ x ∧ S₁ = compSet p hstab₁ hstab x) ∧
  (∃ y, μ₁.val y ≠ y ∧ S₂ = compSet p hstab₁ hstab y) ∧
  S₁ ≠ S₂ ∧ ∃ u ∈ S₁, ∃ v ∈ S₂, G.Adj u v ∧ p.rank v u < p.rank v (μ₁.val v)

/-- `k`-step reachability in `CompStep`. -/
private def CompStepN {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ) :
    ℕ → Finset α → Finset α → Prop
  | 0, S₁, S₂ => S₁ = S₂
  | k + 1, S₁, S₂ => ∃ S', CompStepN p hstab₁ hstab k S₁ S' ∧ CompStep p hstab₁ hstab S' S₂

private theorem compReach_of_dReach {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {A : Finset α} {x : α} (hx : μ₁.val x ≠ x)
    (hd : dReach G p μ₁ A x) :
    ∃ (R : Finset α) (k : ℕ), (∃ a ∈ A, R = compSet p hstab₁ hstab a) ∧
      CompStepN p hstab₁ hstab k R (compSet p hstab₁ hstab x) := by
  rcases hd with ⟨a, ha, hrt⟩
  induction hrt with
  | refl => exact ⟨compSet p hstab₁ hstab a, 0, ⟨a, ha, rfl⟩, rfl⟩
  | @tail b c _ hstep ih =>
    rcases ih hstep.1 with ⟨R, k, hR, hk⟩
    by_cases heq : compSet p hstab₁ hstab b = compSet p hstab₁ hstab c
    · exact ⟨R, k, hR, heq ▸ hk⟩
    · rcases hstep with ⟨hb, hc, _, _, u, hu, v, hv, hadj, hlt⟩
      have huS : u ∈ compSet p hstab₁ hstab b := by
        have hb' := mem_compSet_self hstab₁ hstab hb
        simp only [compSet, dif_pos hb] at hb' ⊢
        rcases hu with rfl | rfl
        · exact hb'
        · exact (exists_comp_of_matched p hstab₁ hstab hb).choose.mu1_mem hb'
      have hvS : v ∈ compSet p hstab₁ hstab c := by
        have hc' := mem_compSet_self hstab₁ hstab hc
        simp only [compSet, dif_pos hc] at hc' ⊢
        rcases hv with rfl | rfl
        · exact hc'
        · exact (exists_comp_of_matched p hstab₁ hstab hc).choose.mu1_mem hc'
      exact ⟨R, k + 1, hR, _, hk, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, heq, u, huS, v, hvS, hadj, hlt⟩

/-- Specification of a pruned component spanning forest for `(μ₁, μ, A)`. -/
structure CompForest {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ μ : Matching α) (A : Finset α) where
  trees : List (CompTree p μ₁ μ)
  hvalid : ∀ T ∈ trees, T.Valid
  hdisj : trees.Pairwise (fun T₁ T₂ => Disjoint T₁.verts T₂.verts)
  hroot_open : ∀ T ∈ trees,
    match T.root with
    | .static x _ _ => x ∈ A
    | .cycle C => C.m ⟨0, by have := C.hL; omega⟩ ∈ A
  hdesc_closed : ∀ T ∈ trees, Disjoint (CompTree.verts.vertsList T.ch) A
  hcover : ∀ x, μ₁.val x ≠ μ.val x → ∃ T ∈ trees, x ∈ T.verts

private theorem compSet_mem_isMatchInv {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : μ₁.val x ≠ x) :
    ∀ y ∈ compSet p hstab₁ hstab x, μ₁.val y ≠ y ∧ compSet p hstab₁ hstab y = compSet p hstab₁ hstab x := by
  intro y hy
  simp only [compSet, dif_pos hx] at hy ⊢
  generalize hc : (exists_comp_of_matched p hstab₁ hstab hx).choose = c at hy
  have hne : μ₁.val y ≠ y := by
    cases c with
    | static z hz _ =>
      simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hz
      · rw [μ₁.2 z]; exact hz.symm
    | cycle C =>
      simp only [Comp.verts, CycleData.verts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (matched_of_wSet p hstab₁ hstab (C.hm_W i)).1
      · exact (matched_of_bSet p hstab₁ hstab (C.hw_B hstab₁ hstab i)).1
  exact ⟨hne, compSet_eq_verts hstab₁ hstab hy⟩

private theorem forest_unique_ancestor {β : Type*} [DecidableEq β]
    {isChild : β → β → Prop} {dist : β → ℕ}
    (hdist : ∀ a b, isChild a b → dist a < dist b)
    (hpar : ∀ a₁ a₂ b, isChild a₁ b → isChild a₂ b → a₁ = a₂) :
    ∀ d X S₁ S₂, dist X = d →
      Relation.ReflTransGen isChild S₁ X →
      Relation.ReflTransGen isChild S₂ X →
      dist S₁ = dist S₂ → S₁ = S₂ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro X S₁ S₂ hd h₁ h₂ hdeq
    have hle : ∀ {a b}, Relation.ReflTransGen isChild a b →
        a = b ∨ dist a < dist b := by
      intro a b hab
      induction hab with
      | refl => exact Or.inl rfl
      | tail _ hce ihc =>
        right
        rcases ihc with rfl | hlt
        · exact hdist _ _ hce
        · exact Nat.lt_trans hlt (hdist _ _ hce)
    rcases Relation.ReflTransGen.cases_tail h₁ with rfl | ⟨P₁, h1', hc1⟩
    · rcases hle h₂ with rfl | hlt
      · rfl
      · omega
    · rcases Relation.ReflTransGen.cases_tail h₂ with rfl | ⟨P₂, h2', hc2⟩
      · rcases hle h₁ with rfl | hlt
        · rfl
        · omega
      · have hP : P₁ = P₂ := hpar P₁ P₂ X hc1 hc2
        subst hP
        exact ih (dist P₁) (by have := hdist P₁ X hc1; omega) P₁ S₁ S₂ rfl h1' h2' hdeq

private theorem build_compTree_of_dag {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (needC : Finset (Finset α)) (dist : Finset α → ℕ)
    (isChild : Finset α → Finset α → Prop) [DecidableRel isChild]
    (edge : Finset α → α × α)
    (hcomp : ∀ S ∈ needC, ∃ x, μ₁.val x ≠ x ∧ S = compSet p hstab₁ hstab x)
    (hdist : ∀ a b, isChild a b → dist a + 1 = dist b)
    (hpar : ∀ a₁ a₂ b, isChild a₁ b → isChild a₂ b → a₁ = a₂)
    (hup : ∀ a b x, a ∈ needC → x ∈ needC → isChild a b → Relation.ReflTransGen isChild b x → b ∈ needC)
    (hedge : ∀ a b, a ∈ needC → b ∈ needC → isChild a b →
      (edge b).1 ∈ a ∧ (edge b).2 ∈ b ∧ G.Adj (edge b).1 (edge b).2 ∧
      p.rank (edge b).2 (edge b).1 < p.rank (edge b).2 (μ₁.val (edge b).2))
    (hleaf : ∀ S ∈ needC, (∀ T ∈ needC, ¬ isChild S T) → ∃ x ∈ S, μ₁.val x ≠ μ.val x) :
    ∀ (m : ℕ) (S : Finset α), S ∈ needC → ∀ (e : α), e ∈ S →
      (needC.filter (fun T => dist S < dist T)).card = m →
      ∃ T : CompTree p μ₁ μ,
        T.Valid ∧ T.root.verts = S ∧ CompTree.IsEntry T.root e ∧
        (∀ z ∈ T.verts, ∃ X ∈ needC, Relation.ReflTransGen isChild S X ∧ z ∈ X) ∧
        (∀ z ∈ CompTree.verts.vertsList T.ch,
          ∃ X ∈ needC, Relation.ReflTransGen isChild S X ∧ X ≠ S ∧ z ∈ X) ∧
        (∀ X ∈ needC, Relation.ReflTransGen isChild S X → X ⊆ T.verts) := by
  have hdist_le : ∀ {a b}, Relation.ReflTransGen isChild a b → dist a ≤ dist b := fun h => by
    induction h with
    | refl => exact Nat.le_refl _
    | tail _ hs ih => have := hdist _ _ hs; omega
  have hcomp_eq : ∀ {X₁ X₂ : Finset α} {z : α}, X₁ ∈ needC → X₂ ∈ needC → z ∈ X₁ → z ∈ X₂ → X₁ = X₂ := by
    intro X₁ X₂ z h1 h2 hz1 hz2
    rcases hcomp X₁ h1 with ⟨a₁, ha₁, rfl⟩; rcases hcomp X₂ h2 with ⟨a₂, ha₂, rfl⟩
    by_contra hne; exact Finset.disjoint_left.mp (compSet_disjoint_of_ne hstab₁ hstab ha₁ ha₂ hne) hz1 hz2
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hS e he hm
    rcases hcomp S hS with ⟨x₀, hx₀, rfl⟩
    have ⟨he_ne, he_cs⟩ := compSet_mem_isMatchInv hstab₁ hstab hx₀ e he
    let c := (exists_comp_of_matched p hstab₁ hstab he_ne).choose
    have hc_spec := (exists_comp_of_matched p hstab₁ hstab he_ne).choose_spec
    have hc_verts : c.verts = compSet p hstab₁ hstab x₀ := by rw [← compSet_eq_verts hstab₁ hstab hc_spec.1, he_cs]
    let csSet := needC.filter (fun T => isChild (compSet p hstab₁ hstab x₀) T)
    have hbuild_list : ∀ (l : List (Finset α)), l.Nodup → (∀ B ∈ l, B ∈ csSet) →
        ∃ cs : List (α × α × CompTree p μ₁ μ), (cs = [] ↔ l = []) ∧ CompTree.Valid.ValidList c cs ∧
          (∀ z ∈ CompTree.verts.vertsList cs, ∃ B ∈ l, ∃ X ∈ needC, Relation.ReflTransGen isChild B X ∧ z ∈ X) ∧
          (∀ B ∈ l, ∀ X ∈ needC, Relation.ReflTransGen isChild B X → X ⊆ CompTree.verts.vertsList cs) := by
      intro l hnd hl; induction l with
      | nil => exact ⟨[], by simp, by simp [CompTree.Valid.ValidList], fun _ h => False.elim (Finset.notMem_empty _ h), fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons B rest ih_l =>
        rw [List.nodup_cons] at hnd
        have hBcs := hl B (List.mem_cons_self ..); have hBneed := (Finset.mem_filter.mp hBcs).1
        have hBch := (Finset.mem_filter.mp hBcs).2; have hBdist := hdist _ _ hBch
        have hcard_lt : (needC.filter (fun T => dist B < dist T)).card < m := by
          rw [← hm]; apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun T hT => by simp only [Finset.mem_filter] at hT ⊢; exact ⟨hT.1, by omega⟩, fun heq => ?_⟩
          have hBm : B ∈ needC.filter (fun T => dist (compSet p hstab₁ hstab x₀) < dist T) :=
            Finset.mem_filter.mpr ⟨hBneed, by omega⟩
          rw [← heq] at hBm; simp only [Finset.mem_filter] at hBm; omega
        have ⟨hu, hv, hadj, hlt⟩ := hedge _ _ hS hBneed hBch
        obtain ⟨tB, htB_val, _, htB_ent, htB_sub, _, htB_cov⟩ := ih _ hcard_lt B hBneed (edge B).2 hv rfl
        obtain ⟨cs_r, _, hvl_r, hsub_r, hcov_r⟩ := ih_l hnd.2 (fun B' hB' => hl B' (List.mem_cons_of_mem B hB'))
        have hdisj_Br : Disjoint tB.verts (CompTree.verts.vertsList cs_r) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases htB_sub z hz1 with ⟨X₁, hX₁n, hBX₁, hzX₁⟩
          rcases hsub_r z hz2 with ⟨B', hB'l, X₂, hX₂n, hB'X₂, hzX₂⟩
          have hXeq := hcomp_eq hX₁n hX₂n hzX₁ hzX₂; subst hXeq
          have hB'cs := hl B' (List.mem_cons_of_mem B hB'l)
          have hBeq := forest_unique_ancestor (fun a b h => by have := hdist a b h; omega) hpar (dist X₁) X₁ B B'
            rfl hBX₁ hB'X₂ (by have := hdist _ _ (Finset.mem_filter.mp hB'cs).2; omega)
          exact hnd.1 (hBeq ▸ hB'l)
        refine ⟨((edge B).1, (edge B).2, tB) :: cs_r, by simp, by simp only [CompTree.Valid.ValidList]; exact ⟨hc_verts.symm ▸ hu, htB_ent, hadj, hlt, htB_val, hdisj_Br, hvl_r⟩, ?_, ?_⟩
        · intro z hz; simp only [CompTree.verts.vertsList, Finset.mem_union] at hz
          rcases hz with h1 | h2
          · rcases htB_sub z h1 with ⟨X, hXn, hBX, hzX⟩; exact ⟨B, List.mem_cons_self .., X, hXn, hBX, hzX⟩
          · rcases hsub_r z h2 with ⟨B', hB'l, X, hXn, hB'X, hzX⟩; exact ⟨B', List.mem_cons_of_mem B hB'l, X, hXn, hB'X, hzX⟩
        · intro B' hB' X hXn hB'X; simp only [CompTree.verts.vertsList]
          rcases List.mem_cons.mp hB' with rfl | hB'r
          · exact Finset.Subset.trans (htB_cov X hXn hB'X) Finset.subset_union_left
          · exact Finset.Subset.trans (hcov_r B' hB'r X hXn hB'X) Finset.subset_union_right
    obtain ⟨cs, hcs_nil, hvl, hsub_cs, hcov_cs⟩ :=
      hbuild_list csSet.toList (Finset.nodup_toList csSet) (fun B hB => Finset.mem_toList.mp hB)
    have hdisj_c : Disjoint c.verts (CompTree.verts.vertsList cs) := by
      rw [Finset.disjoint_left]; intro z hzc hzcs
      rcases hsub_cs z hzcs with ⟨B, hBl, X, hXn, hBX, hzX⟩
      have hSX := hcomp_eq hS hXn (hc_verts ▸ hzc) hzX
      have h1 := hdist _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp hBl)).2; have h2 := hdist_le hBX
      rw [hSX] at h1; omega
    have hleaf_c : cs = [] → ∃ C, c = .cycle C := fun hnil => by
      have hno : ∀ T ∈ needC, ¬ isChild (compSet p hstab₁ hstab x₀) T := fun T hT hch => by
        have hm' : T ∈ csSet.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hT, hch⟩)
        rw [hcs_nil.mp hnil] at hm'; exact List.not_mem_nil hm'
      rcases hleaf _ hS hno with ⟨y, hyS, hyne⟩
      cases hc_eq : c with
      | static z _ heq =>
        rw [← hc_verts, hc_eq] at hyS; simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton] at hyS
        rcases hyS with rfl | rfl
        · exact False.elim (hyne heq)
        · exact False.elim (hyne (by rw [μ₁.2 z, heq, μ.2 z]))
      | cycle C => exact ⟨C, rfl⟩
    refine ⟨.node c cs, by simp only [CompTree.Valid]; exact ⟨hleaf_c, hdisj_c, hvl⟩, hc_verts, hc_spec.2, ?_, ?_, ?_⟩
    · intro z hz; simp only [CompTree.verts, Finset.mem_union] at hz
      rcases hz with h1 | h2
      · exact ⟨compSet p hstab₁ hstab x₀, hS, Relation.ReflTransGen.refl, hc_verts ▸ h1⟩
      · rcases hsub_cs z h2 with ⟨B, hBl, X, hXn, hBX, hzX⟩
        exact ⟨X, hXn, Relation.ReflTransGen.head (Finset.mem_filter.mp (Finset.mem_toList.mp hBl)).2 hBX, hzX⟩
    · intro z hz; rcases hsub_cs z hz with ⟨B, hBl, X, hXn, hBX, hzX⟩
      have hBch := (Finset.mem_filter.mp (Finset.mem_toList.mp hBl)).2
      have h1 := hdist _ _ hBch; have h2 := hdist_le hBX
      exact ⟨X, hXn, Relation.ReflTransGen.head hBch hBX, fun heq => by rw [heq] at h2; omega, hzX⟩
    · intro X hXn hSX; rcases Relation.ReflTransGen.cases_head hSX with rfl | ⟨B, hBch, hBX⟩
      · rw [← hc_verts]; exact Finset.subset_union_left
      · have hBn := hup _ _ _ hS hXn hBch hBX
        exact Finset.Subset.trans (hcov_cs B (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hBn, hBch⟩)) X hXn hBX) Finset.subset_union_right

/-- Every `dReach`-covered pair of `1`-stable matchings admits a pruned component spanning forest. -/
theorem exists_compForest {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {A : Finset α} (hA : IsMatchInv μ₁ A)
    (hreach : ∀ x, μ₁.val x ≠ x → μ₁.val x ≠ μ.val x → dReach G p μ₁ A x) :
    Nonempty (CompForest p μ₁ μ A) := by
  classical
  by_cases hneα : Nonempty α
  swap
  · exact ⟨⟨[], by simp, List.Pairwise.nil, by simp, by simp, fun x => False.elim (hneα ⟨x⟩)⟩⟩
  haveI : Nonempty α := hneα
  let allC : Finset (Finset α) := (Finset.univ.filter (fun x => μ₁.val x ≠ x)).image (compSet p hstab₁ hstab)
  let openC : Finset (Finset α) := allC.filter (fun S => (S ∩ A).Nonempty)
  let cycC : Finset (Finset α) := allC.filter (fun S => ∃ x ∈ S, μ₁.val x ≠ μ.val x)
  let reachP : Finset α → Prop := fun S => ∃ k, ∃ R ∈ openC, CompStepN p hstab₁ hstab k R S
  let reachC : Finset (Finset α) := allC.filter reachP
  let dist : Finset α → ℕ := fun S => if h : reachP S then Nat.find h else 0
  have hdist_open : ∀ S ∈ openC, dist S = 0 := fun S hS => by
    have hr : reachP S := ⟨0, S, hS, rfl⟩
    simp only [dist, dif_pos hr]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' hr ⟨S, hS, rfl⟩)
  have hpar_ex : ∀ S ∈ reachC, S ∉ openC →
      ∃ P ∈ reachC, dist P + 1 = dist S ∧
        ∃ u ∈ P, ∃ v ∈ S, G.Adj u v ∧ p.rank v u < p.rank v (μ₁.val v) := by
    intro S hSr hSo
    have hr : reachP S := (Finset.mem_filter.mp hSr).2
    have hspec := Nat.find_spec hr
    have hpos : 0 < Nat.find hr := by
      by_contra h0; have h0' : Nat.find hr = 0 := by omega
      rw [h0'] at hspec; rcases hspec with ⟨R, hRo, rfl⟩; exact hSo hRo
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find hr ≠ 0)
    rw [hk] at hspec
    rcases hspec with ⟨R, hRo, P, hRP, ⟨⟨x, hx, rfl⟩, _, _, u, hu, v, hv, hadj, hlt⟩⟩
    have hPr : reachP (compSet p hstab₁ hstab x) := ⟨k, R, hRo, hRP⟩
    have hPin : compSet p hstab₁ hstab x ∈ reachC :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩, hPr⟩
    have hd_le : Nat.find hPr ≤ k := Nat.find_min' hPr ⟨R, hRo, hRP⟩
    have hd_ge : k ≤ Nat.find hPr := by
      by_contra hlt'; push_neg at hlt'
      rcases Nat.find_spec hPr with ⟨R', hR'o, hR'P⟩
      have hmin := Nat.find_min hr (show Nat.find hPr + 1 < Nat.find hr by omega)
      exact hmin ⟨R', hR'o, compSet p hstab₁ hstab x, hR'P,
        ⟨⟨x, hx, rfl⟩, by rcases Finset.mem_image.mp (Finset.mem_filter.mp hSr).1 with ⟨y, hy, hyS⟩; exact ⟨y, (Finset.mem_filter.mp hy).2, hyS.symm⟩,
         by intro heq; rw [heq] at hRP; exact Nat.find_min hr (by omega) ⟨R, hRo, hRP⟩, u, hu, v, hv, hadj, hlt⟩⟩
    refine ⟨compSet p hstab₁ hstab x, hPin, ?_, u, hu, v, hv, hadj, hlt⟩
    simp only [dist, dif_pos hPr, dif_pos hr]; omega
  let par : Finset α → Finset α := fun S => if h : S ∈ reachC ∧ S ∉ openC then (hpar_ex S h.1 h.2).choose else ∅
  let edge : Finset α → α × α := fun S =>
    if h : S ∈ reachC ∧ S ∉ openC then
      let h2 := (hpar_ex S h.1 h.2).choose_spec.2.2
      (h2.choose, h2.choose_spec.2.choose)
    else (Classical.arbitrary α, Classical.arbitrary α)
  let isChild : Finset α → Finset α → Prop := fun P S => S ∈ reachC ∧ S ∉ openC ∧ par S = P
  let needC : Finset (Finset α) := reachC.filter (fun S => ∃ C ∈ cycC, Relation.ReflTransGen isChild S C)
  have hdist_ch : ∀ a b, isChild a b → dist a + 1 = dist b := fun a b ⟨hb1, hb2, hbp⟩ => by
    have := (hpar_ex b hb1 hb2).choose_spec.2.1; simp only [par, dif_pos (And.intro hb1 hb2)] at hbp; rw [← hbp]; exact this
  have hpar_ch : ∀ a₁ a₂ b, isChild a₁ b → isChild a₂ b → a₁ = a₂ := fun _ _ _ h1 h2 => h1.2.2.symm.trans h2.2.2
  have hcomp_need : ∀ S ∈ needC, ∃ x, μ₁.val x ≠ x ∧ S = compSet p hstab₁ hstab x := fun S hS => by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1 with ⟨x, hx, rfl⟩
    exact ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩
  have hup_need : ∀ a b x, a ∈ needC → x ∈ needC → isChild a b → Relation.ReflTransGen isChild b x → b ∈ needC := by
    intro _ b x _ hx hch hbx; rcases (Finset.mem_filter.mp hx).2 with ⟨C, hC, hxC⟩
    exact Finset.mem_filter.mpr ⟨hch.1, C, hC, Relation.ReflTransGen.trans hbx hxC⟩
  have hedge_need : ∀ a b, a ∈ needC → b ∈ needC → isChild a b →
      (edge b).1 ∈ a ∧ (edge b).2 ∈ b ∧ G.Adj (edge b).1 (edge b).2 ∧
      p.rank (edge b).2 (edge b).1 < p.rank (edge b).2 (μ₁.val (edge b).2) := by
    intro a b _ _ ⟨hb1, hb2, hbp⟩
    simp only [par, dif_pos (And.intro hb1 hb2)] at hbp
    simp only [edge, dif_pos (And.intro hb1 hb2)]
    have h2 := (hpar_ex b hb1 hb2).choose_spec.2.2
    rw [← hbp]; exact ⟨h2.choose_spec.1, h2.choose_spec.2.choose_spec.1,
      h2.choose_spec.2.choose_spec.2.1, h2.choose_spec.2.choose_spec.2.2⟩
  have hleaf_need : ∀ S ∈ needC, (∀ T ∈ needC, ¬ isChild S T) → ∃ x ∈ S, μ₁.val x ≠ μ.val x := by
    intro S hS hno; rcases (Finset.mem_filter.mp hS).2 with ⟨C, hC, hSC⟩
    rcases Relation.ReflTransGen.cases_head hSC with rfl | ⟨B, hSB, hBC⟩
    · exact (Finset.mem_filter.mp hC).2
    · exact False.elim (hno B (Finset.mem_filter.mpr ⟨hSB.1, C, hC, hBC⟩) hSB)
  have hroot_of_need : ∀ d S, S ∈ needC → dist S = d → ∃ R ∈ openC ∩ needC, Relation.ReflTransGen isChild R S := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro S hS hd
      by_cases hSo : S ∈ openC
      · exact ⟨S, Finset.mem_inter.mpr ⟨hSo, hS⟩, Relation.ReflTransGen.refl⟩
      · have hSr := (Finset.mem_filter.mp hS).1
        have hP_spec := (hpar_ex S hSr hSo).choose_spec
        have hch : isChild (par S) S := ⟨hSr, hSo, rfl⟩
        have hPn : par S ∈ needC := by
          rcases (Finset.mem_filter.mp hS).2 with ⟨C, hC, hSC⟩
          refine Finset.mem_filter.mpr ⟨?_, C, hC, Relation.ReflTransGen.head hch hSC⟩
          simp only [par, dif_pos (And.intro hSr hSo)]; exact hP_spec.1
        have hPd : dist (par S) < d := by have := hdist_ch _ _ hch; omega
        rcases ih (dist (par S)) hPd (par S) hPn rfl with ⟨R, hR, hRP⟩
        exact ⟨R, hR, Relation.ReflTransGen.tail hRP hch⟩
  let roots := openC ∩ needC
  have hbuild_roots : ∀ (l : List (Finset α)), l.Nodup → (∀ R ∈ l, R ∈ roots) →
      ∃ ts : List (CompTree p μ₁ μ),
        (∀ T ∈ ts, T.Valid) ∧ ts.Pairwise (fun T₁ T₂ => Disjoint T₁.verts T₂.verts) ∧
        (∀ T ∈ ts, match T.root with | .static x _ _ => x ∈ A | .cycle C => C.m ⟨0, by have := C.hL; omega⟩ ∈ A) ∧
        (∀ T ∈ ts, Disjoint (CompTree.verts.vertsList T.ch) A) ∧
        (∀ R ∈ l, ∀ X ∈ needC, Relation.ReflTransGen isChild R X → ∃ T ∈ ts, X ⊆ T.verts) ∧
        (∀ T ∈ ts, ∀ z ∈ T.verts, ∃ R ∈ l, ∃ X ∈ needC, Relation.ReflTransGen isChild R X ∧ z ∈ X) := by
    intro l hnd hl; induction l with
    | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp, by simp, by simp⟩
    | cons R rest ih =>
      rw [List.nodup_cons] at hnd
      have hRr := hl R (List.mem_cons_self ..)
      have hRo := (Finset.mem_inter.mp hRr).1; have hRn := (Finset.mem_inter.mp hRr).2
      have hneA : (R ∩ A).Nonempty := (Finset.mem_filter.mp hRo).2
      let e := hneA.choose; have heR : e ∈ R := (Finset.mem_inter.mp hneA.choose_spec).1
      have heA : e ∈ A := (Finset.mem_inter.mp hneA.choose_spec).2
      obtain ⟨tR, htR_val, _, htR_ent, htR_sub, htR_desc, htR_cov⟩ :=
        build_compTree_of_dag hstab₁ hstab needC dist isChild edge hcomp_need hdist_ch hpar_ch hup_need hedge_need hleaf_need
          _ R hRn e heR rfl
      obtain ⟨ts_r, hv_r, hd_r, ho_r, hdesc_r, hcov_r, hsub_r⟩ :=
        ih hnd.2 (fun R' hR' => hl R' (List.mem_cons_of_mem R hR'))
      have hdisj_Rr : ∀ T' ∈ ts_r, Disjoint tR.verts T'.verts := fun T' hT' => by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases htR_sub z hz1 with ⟨X₁, hX₁n, hRX₁, hzX₁⟩
        rcases hsub_r T' hT' z hz2 with ⟨R', hR'l, X₂, hX₂n, hR'X₂, hzX₂⟩
        have hXeq : X₁ = X₂ := by
          rcases hcomp_need X₁ hX₁n with ⟨a₁, ha₁, rfl⟩; rcases hcomp_need X₂ hX₂n with ⟨a₂, ha₂, rfl⟩
          by_contra hne; exact Finset.disjoint_left.mp (compSet_disjoint_of_ne hstab₁ hstab ha₁ ha₂ hne) hzX₁ hzX₂
        subst hXeq
        have hReq := forest_unique_ancestor (fun a b h => by have := hdist_ch a b h; omega) hpar_ch (dist X₁) X₁ R R'
          rfl hRX₁ hR'X₂ (by rw [hdist_open R hRo, hdist_open R' (Finset.mem_inter.mp (hl R' (List.mem_cons_of_mem R hR'l))).1])
        exact hnd.1 (hReq ▸ hR'l)
      have htR_open : match tR.root with | .static x _ _ => x ∈ A | .cycle C => C.m ⟨0, by have := C.hL; omega⟩ ∈ A := by
        cases hrt : tR.root with
        | static x _ _ =>
          dsimp only; simp only [CompTree.IsEntry, hrt] at htR_ent
          rcases htR_ent with heq | heq
          · rw [← heq]; exact heA
          · have h1 := (hA _ heA).2; rw [heq, μ₁.2 x] at h1; exact h1
        | cycle C =>
          dsimp only; simp only [CompTree.IsEntry, hrt] at htR_ent
          rcases htR_ent with heq | heq
          · rw [← heq]; exact heA
          · have h1 := (hA _ heA).2; rw [heq, CycleData.w, μ₁.2] at h1; exact h1
      have htR_dc : Disjoint (CompTree.verts.vertsList tR.ch) A := by
        rw [Finset.disjoint_left]; intro z hz hzA
        rcases htR_desc z hz with ⟨X, hXn, hRX, hXne, hzX⟩
        have hXopen : X ∈ openC := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hXn).1).1, ⟨z, Finset.mem_inter.mpr ⟨hzX, hzA⟩⟩⟩
        have hXd0 := hdist_open X hXopen
        rcases Relation.ReflTransGen.cases_head hRX with rfl | ⟨B, hRB, hBX⟩
        · exact hXne rfl
        · have h1 := hdist_ch R B hRB
          have h2 : dist B ≤ dist X := by
            induction hBX with | refl => exact Nat.le_refl _ | tail _ hs ih' => have := hdist_ch _ _ hs; omega
          omega
      refine ⟨tR :: ts_r, ?_, List.pairwise_cons.mpr ⟨hdisj_Rr, hd_r⟩, ?_, ?_, ?_, ?_⟩
      · intro T hT; rcases List.mem_cons.mp hT with rfl | h; exact htR_val; exact hv_r T h
      · intro T hT; rcases List.mem_cons.mp hT with rfl | h; exact htR_open; exact ho_r T h
      · intro T hT; rcases List.mem_cons.mp hT with rfl | h; exact htR_dc; exact hdesc_r T h
      · intro R' hR' X hXn hR'X; rcases List.mem_cons.mp hR' with rfl | h
        · exact ⟨tR, List.mem_cons_self .., htR_cov X hXn hR'X⟩
        · rcases hcov_r R' h X hXn hR'X with ⟨T', hT', hsub⟩; exact ⟨T', List.mem_cons_of_mem tR hT', hsub⟩
      · intro T hT z hz; rcases List.mem_cons.mp hT with rfl | h
        · rcases htR_sub z hz with ⟨X, hXn, hRX, hzX⟩; exact ⟨R, List.mem_cons_self .., X, hXn, hRX, hzX⟩
        · rcases hsub_r T h z hz with ⟨R', hR'l, X, hXn, hR'X, hzX⟩; exact ⟨R', List.mem_cons_of_mem R hR'l, X, hXn, hR'X, hzX⟩
  obtain ⟨ts, hv, hd, ho, hdc, hcov, _⟩ := hbuild_roots roots.toList (Finset.nodup_toList roots) (fun R hR => Finset.mem_toList.mp hR)
  refine ⟨⟨ts, hv, hd, ho, hdc, fun x hne => ?_⟩⟩
  have hx1 : μ₁.val x ≠ x := fun h => hne (by rw [h, (mu1_self_iff_mu_self p hstab₁ hstab x).mp h])
  have hx_all : compSet p hstab₁ hstab x ∈ allC :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, rfl⟩
  have hx_cyc : compSet p hstab₁ hstab x ∈ cycC :=
    Finset.mem_filter.mpr ⟨hx_all, x, mem_compSet_self hstab₁ hstab hx1, hne⟩
  have hx_reach : compSet p hstab₁ hstab x ∈ reachC := by
    rcases compReach_of_dReach p hstab₁ hstab hx1 (hreach x hx1 hne) with ⟨R, k, ⟨a, haA, rfl⟩, hk⟩
    have ha1 := (hA a haA).1
    have hRo : compSet p hstab₁ hstab a ∈ openC :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩, rfl⟩,
        ⟨a, Finset.mem_inter.mpr ⟨mem_compSet_self hstab₁ hstab ha1, haA⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨hx_all, k, compSet p hstab₁ hstab a, hRo, hk⟩
  have hx_need : compSet p hstab₁ hstab x ∈ needC :=
    Finset.mem_filter.mpr ⟨hx_reach, compSet p hstab₁ hstab x, hx_cyc, Relation.ReflTransGen.refl⟩
  rcases hroot_of_need (dist (compSet p hstab₁ hstab x)) _ hx_need rfl with ⟨R, hRr, hRX⟩
  rcases hcov R (Finset.mem_toList.mpr hRr) _ hx_need hRX with ⟨T, hT, hsub⟩
  exact ⟨T, hT, hsub (mem_compSet_self hstab₁ hstab hx1)⟩

end Decomp

end Roommates.Convergence.TargetUpper
