import Convergence.Defs
import Convergence.StrongChar
import Convergence.BipartiteWeak
import Convergence.WeakThresholds
import Convergence.SingleInstance
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Weak `k`-convergence on general graphs: a sufficient condition, an obstruction, an example

Three results on `WeakConvBound` (each strict profile on `G` converges weakly from each
acceptable matching) and `WeakEmptyConvBound` (from the empty matching). The labels continue
those of `WeakGeneral.lean`.

1. **Theorem 10 (`weakConvBound_of_coreGraph_bipartite`), a sufficient condition.**
   `coreGraph G k` has the edges `{u, v}` of `G` with
   `(2k ≤ deg u ∧ 2k ≤ deg v) ∨ (3k ≤ deg u ∧ k + 1 ≤ deg v) ∨ (3k ≤ deg v ∧ k + 1 ≤ deg u)`.
   If `coreGraph G k` is bipartite and `k ≥ 1`, then `WeakConvBound G k`. The statement has one
   threshold `k` for all agents. The proof uses `subgraph_rvv` (Theorem 3 of
   `BipartiteWeak.lean` on a bipartite subgraph) and
   `kReachable_stable_of_monochromatic_low_deg`. Two corollaries:
   - `weakConvBound_of_maxDegree_lt_three_mul_and_heavy_bipartite`: the vertices of degree at
     least `2k` span a bipartite graph and each degree is below `3k`;
   - `weakConvBound_of_heavy_bipartite_no_ultra_mid`: the vertices of degree at least `2k` span
     a bipartite graph and no edge joins a vertex of degree at least `3k` to a vertex of
     degree in `[k + 1, 2k - 1]`.
   For `k = 1` the edges of `coreGraph G 1` are the edges between vertices of degree at least
   2, this graph is bipartite exactly when `G` is, and the statement is a known one (Roth and
   Vande Vate 1990; `BipartiteWeak.lean`, `WeakGeneral.lean`). The content is `k ≥ 2`.
2. **Theorem 11 (`exists_profile_not_reachable_stable_of_cutCover_oddCycle`,
   `not_weakConvBound_of_cutCover_oddCycle`, `not_weakEmptyConvBound_of_cutCover_oddCycle`), an
   obstruction.** Let `G` have an induced odd cycle `C` of vertices with `2 * k u ≤ deg u`, an
   acceptable matching `M` disjoint from `C`, and an assignment of the cut edges between `C`
   and `R_alive = {w ∉ C ∪ V(M) | k w ≤ deg w}` that gives each `u ∈ C` at most
   `max (k u - 1) (deg u - 2 * k u)` of them and each `w ∈ R_alive` at most `k w - 1`. Then
   some strict profile has no `k`-stable matching that can be reached from `M`. So
   `¬ WeakConvBound G k`, and `¬ WeakEmptyConvBound G k` when `M` is the empty matching. This
   is a sufficient condition for NO weak convergence. It is not a necessary one: `sharpGraph 2`
   of `WeakGeneral.lean` has no weak convergence and no odd cycle of vertices of degree at
   least 4. For `k = 1` each odd cycle gives a profile with no stable matching (Abeledo and
   Isaak 1991), with no condition on the cut.
3. **Theorem 12 (`sep6Graph_thresholds`, `exists_six_vertex_weakEmpty_lt_weak`), an example.**
   `sep6Graph` has 6 vertices, 11 edges and the degrees `[5, 4, 4, 3, 3, 3]`. Its
   weak-from-empty threshold is 2; its weak threshold and its strong threshold are 3.

Not proved in this file (computed for `k = 1, 2, 3` on all graphs with at most 6 vertices; see
`Convergence/README.md`): no graph with at most 5 vertices has a weak-from-empty threshold
below its weak threshold, and `sep6Graph` is the only graph with 6 vertices that has one.
-/

namespace Roommates.Convergence.WeakChar

open Roommates
open Roommates.Convergence
open Roommates.Convergence.BipartiteWeak
open Roommates.Convergence.StrongChar
open Roommates.Convergence.WeakThresholds
open Roommates.Convergence.SingleInstance

section SubgraphRVV

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Vertices of `G` matched in `μ` via an edge NOT in the subgraph `H`. -/
private noncomputable def nonSubVerts (H : SimpleGraph α) (μ : Matching α) : Finset α :=
  open Classical in Finset.univ.filter fun x => μ.val x ≠ x ∧ ¬ H.Adj x (μ.val x)

private theorem nonSubVerts_closed (H : SimpleGraph α) (μ : Matching α) {x : α}
    (hx : x ∈ nonSubVerts H μ) : μ.val x ∈ nonSubVerts H μ := by
  classical
  simp only [nonSubVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  refine ⟨fun h => hx.1 (by rw [← h, μ.2]), fun hadj => hx.2 ?_⟩
  rw [μ.2] at hadj
  exact hadj.symm

/-- Unmatch all non-`H` edges of `μ`, leaving `H`-edges intact. -/
private noncomputable def subPart (H : SimpleGraph α) (μ : Matching α) : Matching α := by
  classical
  let U := nonSubVerts H μ
  let f : α → α := fun x => if x ∈ U then x else μ.val x
  have hinv : Function.Involutive f := by
    intro x
    by_cases hx : x ∈ U
    · simp [f, hx]
    · have hmx : μ.val x ∉ U := fun hm => hx (by simpa [μ.2 x] using nonSubVerts_closed H μ hm)
      simp [f, hx, hmx, μ.2 x]
  exact ⟨hinv.toPerm _, hinv⟩

/-- Merge an `H`-matching `ν` (single on `U = nonSubVerts H μ`) with the non-`H` edges of `μ`. -/
private noncomputable def mergeNonSub (H : SimpleGraph α) (μ ν : Matching α)
    (hU : ∀ x ∈ nonSubVerts H μ, ν.val x = x) : Matching α := by
  classical
  let U := nonSubVerts H μ
  let f : α → α := fun x => if x ∈ U then μ.val x else ν.val x
  have hinv : Function.Involutive f := by
    intro x
    by_cases hx : x ∈ U
    · have hmx : μ.val x ∈ U := nonSubVerts_closed H μ hx
      simp [f, hx, hmx, μ.2 x]
    · have hnx : ν.val x ∉ U := fun hm => by
        have h1 := hU (ν.val x) hm
        rw [ν.2 x] at h1
        exact hx (h1 ▸ hm)
      simp [f, hx, hnx, ν.2 x]
  exact ⟨hinv.toPerm _, hinv⟩

private theorem mergeNonSub_val_of_mem {H : SimpleGraph α} (μ ν : Matching α)
    (hU : ∀ x ∈ nonSubVerts H μ, ν.val x = x) {x : α} (hx : x ∈ nonSubVerts H μ) :
    (mergeNonSub H μ ν hU).val x = μ.val x := by
  classical
  change (if x ∈ nonSubVerts H μ then μ.val x else ν.val x) = μ.val x
  simp [hx]

private theorem mergeNonSub_val_of_notMem {H : SimpleGraph α} (μ ν : Matching α)
    (hU : ∀ x ∈ nonSubVerts H μ, ν.val x = x) {x : α} (hx : x ∉ nonSubVerts H μ) :
    (mergeNonSub H μ ν hU).val x = ν.val x := by
  classical
  change (if x ∈ nonSubVerts H μ then μ.val x else ν.val x) = ν.val x
  simp [hx]

private theorem subPart_isAcceptable (H : SimpleGraph α) (μ : Matching α) :
    IsAcceptable H (subPart H μ) := by
  classical
  intro x
  change (if x ∈ nonSubVerts H μ then x else μ.val x) = x ∨
    H.Adj x (if x ∈ nonSubVerts H μ then x else μ.val x)
  by_cases hx : x ∈ nonSubVerts H μ
  · left; simp [hx]
  · simp only [hx, ↓reduceIte]
    by_cases hfix : μ.val x = x
    · exact Or.inl hfix
    · right
      simp only [nonSubVerts, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        not_not] at hx
      exact hx hfix

private theorem mergeNonSub_subPart {H : SimpleGraph α} (μ : Matching α) :
    mergeNonSub H μ (subPart H μ) (fun x hx => by
      classical
      change (if x ∈ nonSubVerts H μ then x else μ.val x) = x
      simp [hx]) = μ := by
  classical
  ext x
  change (if x ∈ nonSubVerts H μ then μ.val x else
    if x ∈ nonSubVerts H μ then x else μ.val x) = μ.val x
  by_cases hx : x ∈ nonSubVerts H μ <;> simp [hx]

private theorem mergeNonSub_isAcceptable {G H : SimpleGraph α} (hHG : H ≤ G) {μ ν : Matching α}
    (haccG : IsAcceptable G μ) (haccH : IsAcceptable H ν)
    (hU : ∀ x ∈ nonSubVerts H μ, ν.val x = x) :
    IsAcceptable G (mergeNonSub H μ ν hU) := by
  classical
  intro x
  change (if x ∈ nonSubVerts H μ then μ.val x else ν.val x) = x ∨
    G.Adj x (if x ∈ nonSubVerts H μ then μ.val x else ν.val x)
  by_cases hx : x ∈ nonSubVerts H μ
  · simp only [hx, ↓reduceIte]; exact haccG x
  · simp only [hx, ↓reduceIte]
    exact (haccH x).imp id (fun h => hHG h)

private theorem nonSubVerts_card_lt_of_sub_step {H : SimpleGraph α}
    {μ : Matching α} {i j : α} (hij : H.Adj i j) (hneq : μ.val i ≠ j)
    (hUhit : i ∈ nonSubVerts H μ ∨ j ∈ nonSubVerts H μ) :
    (nonSubVerts H (blockingMove μ (H.ne_of_adj hij) hneq)).card < (nonSubVerts H μ).card := by
  classical
  let μ₁ := blockingMove μ (H.ne_of_adj hij) hneq
  have hsub : nonSubVerts H μ₁ ⊆ nonSubVerts H μ := by
    intro x hx
    simp only [nonSubVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hxi : x ≠ i := by
      rintro rfl
      have : μ₁.val x = j := blockingMove_apply_left μ _ _
      rw [this] at hx; exact hx.2 hij
    have hxj : x ≠ j := by
      rintro rfl
      have : μ₁.val x = i := blockingMove_apply_right μ _ _
      rw [this] at hx; exact hx.2 hij.symm
    have hmi : x ≠ μ.val i := by
      rintro rfl
      have : μ₁.val (μ.val i) = μ.val i := by
        change blockingMoveFun μ i j (μ.val i) = μ.val i
        simp [blockingMoveFun, hxi, hxj]
      exact hx.1 this
    have hmj : x ≠ μ.val j := by
      rintro rfl
      have : μ₁.val (μ.val j) = μ.val j := by
        change blockingMoveFun μ i j (μ.val j) = μ.val j
        simp [blockingMoveFun, hxi, hxj]
      exact hx.1 this
    have hval : μ₁.val x = μ.val x := blockingMove_apply_other μ _ _ hxi hxj hmi hmj
    rwa [hval] at hx
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩)
  rcases hUhit with hi | hj
  · rw [← heq] at hi
    simp only [nonSubVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 : μ₁.val i = j := blockingMove_apply_left μ _ _
    rw [h1] at hi; exact hi.2 hij
  · rw [← heq] at hj
    simp only [nonSubVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 : μ₁.val j = i := blockingMove_apply_right μ _ _
    rw [h1] at hj; exact hj.2 hij.symm

/-- **Standalone Subgraph-RVV Lemma**: for ANY finite simple graph `G`, ANY bipartite subgraph
`H ≤ G`, ANY `rank : α → α → ℕ`, ANY `k ≥ 1`, and ANY acceptable matching `μ` of `G`, there exists
a `KReachable` matching `μ'` with NO `k`-blocking pair in `H` (using public
`BipartiteWeak.weakConverges_of_isBipartite` as a black box). -/
theorem subgraph_rvv {G H : SimpleGraph α} (hHG : H ≤ G) (hbip : H.IsBipartite)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m : ℕ) (μ : Matching α),
      (nonSubVerts H μ).card = m → IsAcceptable G μ →
      ∃ μ' : Matching α, KReachable G rank k μ μ' ∧ IsAcceptable G μ' ∧
        ∀ u v, H.Adj u v → ¬ IsKBlockingPair G rank k μ' u v := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro μ hm hacc
    let U := nonSubVerts H μ
    let rTilde : α → α → ℕ := fun x y =>
      if y = x ∧ x ∈ U then rank x (μ.val x) else rank x y
    have hacc_sub : IsAcceptable H (subPart H μ) := subPart_isAcceptable H μ
    obtain ⟨ν_end, hreachH, haccH_end, hstabH_end⟩ :=
      weakConverges_of_isBipartite H hbip rTilde hk (subPart H μ) hacc_sub
    have hwalk : ∀ {ν : Matching α},
        KReachable H rTilde k ν ν_end →
        IsAcceptable H ν →
        ∀ (hUν : ∀ x ∈ U, ν.val x = x),
        ∃ μ' : Matching α,
          KReachable G rank k (mergeNonSub H μ ν hUν) μ' ∧
          IsAcceptable G μ' ∧
          ∀ u v, H.Adj u v → ¬ IsKBlockingPair G rank k μ' u v := by
      intro ν hpath
      refine Relation.ReflTransGen.head_induction_on hpath ?_ ?_
      · intro haccν hUν
        let μ' := mergeNonSub H μ ν_end hUν
        refine ⟨μ', Relation.ReflTransGen.refl, mergeNonSub_isAcceptable hHG hacc haccν hUν, ?_⟩
        intro u v huv hb
        have hmu_u : rTilde u (ν_end.val u) = rank u (μ'.val u) := by
          by_cases hu : u ∈ U
          · rw [mergeNonSub_val_of_mem μ ν_end hUν hu]
            dsimp only [rTilde]; simp [hu, hUν u hu]
          · rw [mergeNonSub_val_of_notMem μ ν_end hUν hu]
            dsimp only [rTilde]; simp [hu]
        have hmu_v : rTilde v (ν_end.val v) = rank v (μ'.val v) := by
          by_cases hv : v ∈ U
          · rw [mergeNonSub_val_of_mem μ ν_end hUν hv]
            dsimp only [rTilde]; simp [hv, hUν v hv]
          · rw [mergeNonSub_val_of_notMem μ ν_end hUν hv]
            dsimp only [rTilde]; simp [hv]
        have hru : rTilde u v = rank u v := by
          dsimp only [rTilde]; rw [if_neg]; rintro ⟨h1, _⟩; exact H.ne_of_adj huv h1.symm
        have hrv : rTilde v u = rank v u := by
          dsimp only [rTilde]; rw [if_neg]; rintro ⟨h1, _⟩; exact H.ne_of_adj huv h1
        have hneq_ν : ν_end.val u ≠ v := by
          intro hvu
          by_cases hu : u ∈ U
          · rw [hUν u hu] at hvu; exact H.ne_of_adj huv hvu
          · apply hb.2.1
            rw [mergeNonSub_val_of_notMem μ ν_end hUν hu, hvu]
        exact hstabH_end u v ⟨huv, hneq_ν, by rw [hru, hmu_u]; exact hb.2.2.1,
          by rw [hrv, hmu_v]; exact hb.2.2.2⟩
      · intro ν ν₁ hstep _ ih_path haccν hUν
        rcases hstep with ⟨_, i, j, hbH, rfl⟩
        have hijH : H.Adj i j := hbH.1
        have hijG : G.Adj i j := hHG hijH
        let μcur := mergeNonSub H μ ν hUν
        have hacc_cur : IsAcceptable G μcur := mergeNonSub_isAcceptable hHG hacc haccν hUν
        have hneq_cur : μcur.val i ≠ j := by
          intro heq
          by_cases hi : i ∈ U
          · rw [mergeNonSub_val_of_mem μ ν hUν hi] at heq
            have hi' := hi
            simp only [U, nonSubVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
            rw [heq] at hi'; exact hi'.2 hijH
          · rw [mergeNonSub_val_of_notMem μ ν hUν hi] at heq
            exact hbH.2.1 heq
        have hmu_i : rTilde i (ν.val i) = rank i (μcur.val i) := by
          by_cases hi : i ∈ U
          · rw [mergeNonSub_val_of_mem μ ν hUν hi]; dsimp only [rTilde]; simp [hi, hUν i hi]
          · rw [mergeNonSub_val_of_notMem μ ν hUν hi]; dsimp only [rTilde]; simp [hi]
        have hmu_j : rTilde j (ν.val j) = rank j (μcur.val j) := by
          by_cases hj : j ∈ U
          · rw [mergeNonSub_val_of_mem μ ν hUν hj]; dsimp only [rTilde]; simp [hj, hUν j hj]
          · rw [mergeNonSub_val_of_notMem μ ν hUν hj]; dsimp only [rTilde]; simp [hj]
        have hri : rTilde i j = rank i j := by
          dsimp only [rTilde]; rw [if_neg]; rintro ⟨h1, _⟩; exact H.ne_of_adj hijH h1.symm
        have hrj : rTilde j i = rank j i := by
          dsimp only [rTilde]; rw [if_neg]; rintro ⟨h1, _⟩; exact H.ne_of_adj hijH h1
        have hbG : IsKBlockingPair G rank k μcur i j :=
          ⟨hijG, hneq_cur, by rw [← hri, ← hmu_i]; exact hbH.2.2.1,
            by rw [← hrj, ← hmu_j]; exact hbH.2.2.2⟩
        let μnext := blockingMove μcur (G.ne_of_adj hijG) hneq_cur
        have hstepG : KBlockingStep G rank k μcur μnext := ⟨hacc_cur, i, j, hbG, rfl⟩
        have hacc_next : IsAcceptable G μnext := blockingMove_isAcceptable hacc_cur hijG hneq_cur
        by_cases hhit : i ∈ U ∨ j ∈ U
        · have hns_eq : nonSubVerts H μcur = U := by
            ext x
            simp only [nonSubVerts, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx : x ∈ U
            · rw [mergeNonSub_val_of_mem μ ν hUν hx]
              have hx' := hx
              simp only [U, nonSubVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
              exact ⟨fun _ => hx, fun _ => hx'⟩
            · rw [mergeNonSub_val_of_notMem μ ν hUν hx]
              refine ⟨fun h => ?_, fun h => absurd h hx⟩
              rcases haccν x with hfix | hadj
              · exact absurd hfix h.1
              · exact absurd hadj h.2
          have hhit_cur : i ∈ nonSubVerts H μcur ∨ j ∈ nonSubVerts H μcur := by rwa [hns_eq]
          have hlt : (nonSubVerts H μnext).card < m := by
            rw [← hm]
            change (nonSubVerts H μnext).card < U.card
            rw [← hns_eq]
            exact nonSubVerts_card_lt_of_sub_step hijH hneq_cur hhit_cur
          obtain ⟨μ', hreach', hacc', hstab'⟩ :=
            ih (nonSubVerts H μnext).card hlt μnext rfl hacc_next
          exact ⟨μ', Relation.ReflTransGen.head hstepG hreach', hacc', hstab'⟩
        · push_neg at hhit
          have hUν₁ : ∀ x ∈ U, (blockingMove ν (H.ne_of_adj hijH) hbH.2.1).val x = x := by
            intro x hx
            have hxi : x ≠ i := fun h => hhit.1 (h ▸ hx)
            have hxj : x ≠ j := fun h => hhit.2 (h ▸ hx)
            have hmi : x ≠ ν.val i := fun h => by
              have h1 := hUν x hx; rw [h, ν.2 i] at h1; exact hhit.1 (h1 ▸ h ▸ hx)
            have hmj : x ≠ ν.val j := fun h => by
              have h1 := hUν x hx; rw [h, ν.2 j] at h1; exact hhit.2 (h1 ▸ h ▸ hx)
            rw [blockingMove_apply_other ν _ _ hxi hxj hmi hmj, hUν x hx]
          have hmerge_eq : mergeNonSub H μ (blockingMove ν (H.ne_of_adj hijH) hbH.2.1) hUν₁ = μnext := by
            ext x
            have hci : μcur.val i = ν.val i := mergeNonSub_val_of_notMem μ ν hUν hhit.1
            have hcj : μcur.val j = ν.val j := mergeNonSub_val_of_notMem μ ν hUν hhit.2
            by_cases hx : x ∈ U
            · rw [mergeNonSub_val_of_mem μ _ hUν₁ hx]
              have hxi : x ≠ i := fun h => hhit.1 (h ▸ hx)
              have hxj : x ≠ j := fun h => hhit.2 (h ▸ hx)
              have hmi : x ≠ μcur.val i := by
                rw [hci]; intro h; have h1 := hUν x hx; rw [h, ν.2 i] at h1; exact hhit.1 (h1 ▸ h ▸ hx)
              have hmj : x ≠ μcur.val j := by
                rw [hcj]; intro h; have h1 := hUν x hx; rw [h, ν.2 j] at h1; exact hhit.2 (h1 ▸ h ▸ hx)
              rw [blockingMove_apply_other μcur _ _ hxi hxj hmi hmj,
                mergeNonSub_val_of_mem μ ν hUν hx]
            · rw [mergeNonSub_val_of_notMem μ _ hUν₁ hx]
              change blockingMoveFun ν i j x = blockingMoveFun μcur i j x
              have hcx : μcur.val x = ν.val x := mergeNonSub_val_of_notMem μ ν hUν hx
              simp [blockingMoveFun, hci, hcj, hcx]
          have haccν₁ : IsAcceptable H (blockingMove ν (H.ne_of_adj hijH) hbH.2.1) :=
            blockingMove_isAcceptable haccν hijH hbH.2.1
          obtain ⟨μ', hreach', hacc', hstab'⟩ := ih_path haccν₁ hUν₁
          rw [hmerge_eq] at hreach'
          exact ⟨μ', Relation.ReflTransGen.head hstepG hreach', hacc', hstab'⟩
    have hU0 : ∀ x ∈ U, (subPart H μ).val x = x := by
      intro x hx; change (if x ∈ U then x else μ.val x) = x; simp [hx]
    obtain ⟨μ', hreach', hacc', hstab'⟩ := hwalk hreachH hacc_sub hU0
    rw [mergeNonSub_subPart μ] at hreach'
    exact ⟨μ', hreach', hacc', hstab'⟩

end SubgraphRVV

section CoreBipartiteEngine

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Vertices matched via an inactive edge in `μ`. -/
private noncomputable def inactVerts (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : ℕ) (μ : Matching α) : Finset α :=
  open Classical in
  Finset.univ.filter fun x =>
    μ.val x ≠ x ∧ ¬ SingleInstance.IsActiveEdge G rank (fun _ => k) s(x, μ.val x)

/-- Vertices matched via a permanently locked edge (`rank x (μ x) ≤ k ∧ rank (μ x) x ≤ k`). -/
private noncomputable def lockedVerts (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : ℕ) (μ : Matching α) : Finset α :=
  open Classical in
  Finset.univ.filter fun x =>
    μ.val x ≠ x ∧ rank x (μ.val x) ≤ k ∧ rank (μ.val x) x ≤ k

private noncomputable def unlockedCount (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : ℕ) (μ : Matching α) : ℕ :=
  Fintype.card α - (lockedVerts G rank k μ).card

private noncomputable def singleCount (μ : Matching α) : ℕ :=
  (Finset.univ.filter fun x => μ.val x = x).card

omit [DecidableEq α] in
private theorem locked_not_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} {μ : Matching α} {x y : α}
    (hlock : p.rank x (μ.val x) ≤ k) :
    ¬ IsKBlockingPair G p.rank k μ x y := by
  intro hb
  have hpos : 1 ≤ p.rank x y := p.rank_pos x y hb.1
  have hlt := hb.2.2.1
  omega

private theorem inactVerts_subset_of_step {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} {μ μ' : Matching α}
    (hstep : KBlockingStep G p.rank k μ μ') :
    inactVerts G p.rank k μ' ⊆ inactVerts G p.rank k μ := by
  classical
  rcases hstep with ⟨hacc, i, j, hb, rfl⟩
  have hact_ij : IsActiveEdge G p.rank (fun _ => k) s(i, j) :=
    isActiveEdge_of_vecKBlockingPair p hacc hb
  intro x hx
  simp only [inactVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have hxi : x ≠ i := by
    rintro rfl; rw [blockingMove_apply_left] at hx; exact hx.2 hact_ij
  have hxj : x ≠ j := by
    rintro rfl; rw [blockingMove_apply_right] at hx
    exact hx.2 (by rwa [Sym2.eq_swap])
  have hmi : x ≠ μ.val i := by
    rintro rfl
    have : (blockingMove μ (G.ne_of_adj hb.1) hb.2.1).val (μ.val i) = μ.val i := by
      change blockingMoveFun μ i j (μ.val i) = μ.val i; simp [blockingMoveFun, hxi, hxj]
    exact hx.1 this
  have hmj : x ≠ μ.val j := by
    rintro rfl
    have : (blockingMove μ (G.ne_of_adj hb.1) hb.2.1).val (μ.val j) = μ.val j := by
      change blockingMoveFun μ i j (μ.val j) = μ.val j; simp [blockingMoveFun, hxi, hxj]
    exact hx.1 this
  rw [blockingMove_apply_other μ _ _ hxi hxj hmi hmj] at hx
  exact hx

private theorem lockedVerts_subset_of_step {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} {μ μ' : Matching α}
    (hstep : KBlockingStep G p.rank k μ μ') :
    lockedVerts G p.rank k μ ⊆ lockedVerts G p.rank k μ' := by
  classical
  rcases hstep with ⟨_, i, j, hb, rfl⟩
  have hbsym : IsKBlockingPair G p.rank k μ j i :=
    ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩
  intro x hx
  simp only [lockedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have hxi : x ≠ i := fun h => locked_not_blocking p (h ▸ hx.2.1) hb
  have hxj : x ≠ j := fun h => locked_not_blocking p (h ▸ hx.2.1) hbsym
  have hmi : x ≠ μ.val i := by
    intro h
    have h1 : p.rank i (μ.val i) ≤ k := by
      have h2 := hx.2.2; rw [h, μ.2 i] at h2; exact h2
    exact locked_not_blocking p h1 hb
  have hmj : x ≠ μ.val j := by
    intro h
    have h1 : p.rank j (μ.val j) ≤ k := by
      have h2 := hx.2.2; rw [h, μ.2 j] at h2; exact h2
    exact locked_not_blocking p h1 hbsym
  rw [blockingMove_apply_other μ _ _ hxi hxj hmi hmj]
  exact hx

private theorem inactVerts_subset_of_reachable {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} {μ μ' : Matching α}
    (hreach : KReachable G p.rank k μ μ') :
    inactVerts G p.rank k μ' ⊆ inactVerts G p.rank k μ := by
  induction hreach with
  | refl => exact Finset.Subset.rfl
  | tail _ hstep ih => exact (inactVerts_subset_of_step p hstep).trans ih

private theorem lockedVerts_subset_of_reachable {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} {μ μ' : Matching α}
    (hreach : KReachable G p.rank k μ μ') :
    lockedVerts G p.rank k μ ⊆ lockedVerts G p.rank k μ' := by
  induction hreach with
  | refl => exact Finset.Subset.rfl
  | tail _ hstep ih => exact ih.trans (lockedVerts_subset_of_step p hstep)

omit [Fintype α] in
private theorem isAcceptable_of_reachable {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ μ' : Matching α} (hacc : IsAcceptable G μ) (hreach : KReachable G rank k μ μ') :
    IsAcceptable G μ' := by
  induction hreach with
  | refl => exact hacc
  | tail _ hstep _ => exact hstep.isAcceptable_right

/-- Core 3-stage weak-convergence engine: starting from `μ₀` (with pre-locked set `L₀ := lockedVerts μ₀`),
if there is a 2-coloring `c : α → Bool` such that every active edge `s(u, v)` disjoint from `L₀`
with `c u = c v` has one endpoint of degree `< 2 * k` and the other of degree `< 3 * k`, then
`μ₀` reaches a `k`-stable matching. -/
theorem kReachable_stable_of_monochromatic_low_deg {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) (c : α → Bool)
    {μ₀ : Matching α} (hacc₀ : IsAcceptable G μ₀)
    (hmono : ∀ u v, u ∉ lockedVerts G p.rank k μ₀ → v ∉ lockedVerts G p.rank k μ₀ →
      SingleInstance.IsActiveEdge G p.rank (fun _ => k) s(u, v) → c u = c v →
      (G.degree u < 2 * k ∧ G.degree v < 3 * k) ∨ (G.degree v < 2 * k ∧ G.degree u < 3 * k)) :
    ∃ μ' : Matching α, KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ' := by
  classical
  -- Bipartite subgraph `H`: bichromatic edges of `G`
  let H : SimpleGraph α := {
    Adj := fun u v => G.Adj u v ∧ c u ≠ c v
    symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
    loopless := fun _ h => h.2 rfl
  }
  have hHG : H ≤ G := fun _ _ h => h.1
  have hbip : H.IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v => if c v then (1 : Fin 2) else 0) fun {u v} huv => by
      have hne := huv.2
      cases hu : c u <;> cases hv : c v <;> simp_all⟩
  -- Strong induction on the combined measure `M(μ) = (inactVerts μ).card + unlockedCount μ`!
  -- Wait: BOTH `inactVerts.card` and `unlockedCount` are globally non-increasing under EVERY step,
  -- so their SUM strictly decreases whenever EITHER one strictly decreases!
  have hmain : ∀ (pot : ℕ) (μ : Matching α),
      (inactVerts G p.rank k μ).card + unlockedCount G p.rank k μ = pot →
      IsAcceptable G μ →
      lockedVerts G p.rank k μ₀ ⊆ lockedVerts G p.rank k μ →
      ∃ μ' : Matching α, KReachable G p.rank k μ μ' ∧ IsKStable G p.rank k μ' := by
    intro pot
    induction pot using Nat.strongRecOn with
    | ind pot ih_pot =>
      intro μ hpot hacc hLsub
      -- Stage 2: run black-box Subgraph-RVV on `H` to eliminate all `H`-blocking pairs
      obtain ⟨μ₂, hreach12, hacc₂, hstabH₂⟩ :=
        subgraph_rvv hHG hbip p.rank hk (nonSubVerts H μ).card μ rfl hacc
      have hLsub₂ : lockedVerts G p.rank k μ₀ ⊆ lockedVerts G p.rank k μ₂ :=
        hLsub.trans (lockedVerts_subset_of_reachable p hreach12)
      have hpot_le : (inactVerts G p.rank k μ₂).card + unlockedCount G p.rank k μ₂ ≤ pot := by
        rw [← hpot]
        have h1 := Finset.card_le_card (inactVerts_subset_of_reachable p hreach12)
        have h2 := Finset.card_le_card (lockedVerts_subset_of_reachable p hreach12)
        unfold unlockedCount; omega
      -- Stage 3: while `H`-stable, peel `E_mid` single-to-single moves (induction on `singleCount`),
      -- restarting `ih_pot` immediately whenever a locked edge or inactive-breaking move occurs!
      have hstage3 : ∀ (sc : ℕ) (ν : Matching α),
          singleCount ν = sc →
          IsAcceptable G ν →
          lockedVerts G p.rank k μ₀ ⊆ lockedVerts G p.rank k ν →
          (inactVerts G p.rank k ν).card + unlockedCount G p.rank k ν ≤ pot →
          (∀ u v, H.Adj u v → ¬ IsKBlockingPair G p.rank k ν u v) →
          ∃ μ' : Matching α, KReachable G p.rank k ν μ' ∧ IsKStable G p.rank k μ' := by
        intro sc
        induction sc using Nat.strongRecOn with
        | ind sc ih_sc =>
          intro ν hsc haccν hLsubν hpotν hstabHν
          by_cases hst : ∀ u v, ¬ IsKBlockingPair G p.rank k ν u v
          · exact ⟨ν, Relation.ReflTransGen.refl, haccν, hst⟩
          · push_neg at hst
            obtain ⟨u, v, hb⟩ := hst
            have hact : SingleInstance.IsActiveEdge G p.rank (fun _ => k) s(u, v) :=
              isActiveEdge_of_vecKBlockingPair p haccν hb
            have hcu_eq_cv : c u = c v := by
              by_contra hne
              exact hstabHν u v ⟨hb.1, hne⟩ hb
            have hu_notL : u ∉ lockedVerts G p.rank k ν := by
              intro huL
              simp only [lockedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at huL
              exact locked_not_blocking p huL.2.1 hb
            have hv_notL : v ∉ lockedVerts G p.rank k ν := by
              intro hvL
              simp only [lockedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hvL
              have hbs : IsKBlockingPair G p.rank k ν v u :=
                ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, ν.2]), hb.2.2.2, hb.2.2.1⟩
              exact locked_not_blocking p hvL.2.1 hbs
            have hdeg_pair := hmono u v (fun h => hu_notL (hLsubν h)) (fun h => hv_notL (hLsubν h))
              hact hcu_eq_cv
            let ν₁ := blockingMove ν (G.ne_of_adj hb.1) hb.2.1
            have hstep : KBlockingStep G p.rank k ν ν₁ := ⟨haccν, u, v, hb, rfl⟩
            have hacc₁ : IsAcceptable G ν₁ := blockingMove_isAcceptable haccν hb.1 hb.2.1
            have hLsub₁ : lockedVerts G p.rank k μ₀ ⊆ lockedVerts G p.rank k ν₁ :=
              hLsubν.trans (lockedVerts_subset_of_step p hstep)
            -- Case 1: `{u, v}` is a permanently locked edge (`rank u v ≤ k ∧ rank v u ≤ k`)
            by_cases hlk : p.rank u v ≤ k ∧ p.rank v u ≤ k
            · have hcard_lt : (lockedVerts G p.rank k ν).card < (lockedVerts G p.rank k ν₁).card := by
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨lockedVerts_subset_of_step p hstep, fun heq => ?_⟩)
                have hu_in : u ∈ lockedVerts G p.rank k ν₁ := by
                  simp only [lockedVerts, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [blockingMove_apply_left]
                  exact ⟨G.ne_of_adj hb.1 |>.symm, hlk.1, hlk.2⟩
                rw [← heq] at hu_in
                exact hu_notL hu_in
              have hcard_le_n : (lockedVerts G p.rank k ν₁).card ≤ Fintype.card α :=
                Finset.card_le_univ _
              have hinact_le := Finset.card_le_card (inactVerts_subset_of_step p hstep)
              have hpot_lt : (inactVerts G p.rank k ν₁).card + unlockedCount G p.rank k ν₁ < pot := by
                unfold unlockedCount at hpotν ⊢; omega
              obtain ⟨μ', hreach', hstab'⟩ := ih_pot _ hpot_lt ν₁ rfl hacc₁ hLsub₁
              exact ⟨μ', Relation.ReflTransGen.head hstep hreach', hstab'⟩
            · -- Case 2: `{u, v}` is in `E_mid`: neither `u` nor `v` can be matched via an active edge!
              have hnot_act_u : ν.val u = u ∨ u ∈ inactVerts G p.rank k ν := by
                by_cases hfix : ν.val u = u
                · exact Or.inl hfix
                · right
                  simp only [inactVerts, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨hfix, fun hact_u => ?_⟩
                  obtain ⟨_, rmu, _⟩ := isActiveEdge_symm hact_u
                  obtain ⟨_, ruv, rvu⟩ := isActiveEdge_symm hact
                  have hbu := hb.2.2.1; have hbv := hb.2.2.2
                  have hp_u := p.rank_pos u v hb.1; have hp_v := p.rank_pos v u hb.1.symm
                  rcases hdeg_pair with ⟨hdu, hdv⟩ | ⟨hdv, hdu⟩
                  · omega
                  · by_cases hru : p.rank u v ≤ k
                    · exact hlk ⟨hru, by omega⟩
                    · omega
              have hnot_act_v : ν.val v = v ∨ v ∈ inactVerts G p.rank k ν := by
                by_cases hfix : ν.val v = v
                · exact Or.inl hfix
                · right
                  simp only [inactVerts, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨hfix, fun hact_v => ?_⟩
                  obtain ⟨_, rmv, _⟩ := isActiveEdge_symm hact_v
                  obtain ⟨_, ruv, rvu⟩ := isActiveEdge_symm hact
                  have hbu := hb.2.2.1; have hbv := hb.2.2.2
                  have hp_u := p.rank_pos u v hb.1; have hp_v := p.rank_pos v u hb.1.symm
                  rcases hdeg_pair with ⟨hdu, hdv⟩ | ⟨hdv, hdu⟩
                  · by_cases hrv : p.rank v u ≤ k
                    · exact hlk ⟨by omega, hrv⟩
                    · omega
                  · omega
              -- Subcase 2a: at least one of `u, v` is in `inactVerts ν` -> `inactVerts` strictly drops!
              by_cases hin : u ∈ inactVerts G p.rank k ν ∨ v ∈ inactVerts G p.rank k ν
              · have hin_lt : (inactVerts G p.rank k ν₁).card < (inactVerts G p.rank k ν).card := by
                  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨inactVerts_subset_of_step p hstep, fun heq => ?_⟩)
                  rcases hin with huI | hvI
                  · rw [← heq] at huI
                    simp only [inactVerts, Finset.mem_filter, Finset.mem_univ, true_and] at huI
                    rw [blockingMove_apply_left] at huI; exact huI.2 hact
                  · rw [← heq] at hvI
                    simp only [inactVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hvI
                    rw [blockingMove_apply_right] at hvI
                    exact hvI.2 (by rwa [Sym2.eq_swap])
                have hlk_le := Finset.card_le_card (lockedVerts_subset_of_step p hstep)
                have hpot_lt : (inactVerts G p.rank k ν₁).card + unlockedCount G p.rank k ν₁ < pot := by
                  unfold unlockedCount at hpotν ⊢; omega
                obtain ⟨μ', hreach', hstab'⟩ := ih_pot _ hpot_lt ν₁ rfl hacc₁ hLsub₁
                exact ⟨μ', Relation.ReflTransGen.head hstep hreach', hstab'⟩
              · -- Subcase 2b: BOTH `u` and `v` are SINGLE in `ν`!
                push_neg at hin
                have hsu : ν.val u = u := hnot_act_u.resolve_right hin.1
                have hsv : ν.val v = v := hnot_act_v.resolve_right hin.2
                -- Every vertex keeps its rank or improves from `ν` to `ν₁`, so `ν₁` stays `H`-stable!
                have hle_rk : ∀ z, p.rank z (ν₁.val z) ≤ p.rank z (ν.val z) := by
                  intro z
                  by_cases hzu : z = u
                  · subst hzu; rw [blockingMove_apply_left]; have := hb.2.2.1; omega
                  by_cases hzv : z = v
                  · subst hzv; rw [blockingMove_apply_right]; have := hb.2.2.2; omega
                  rw [blockingMove_apply_other ν _ _ hzu hzv (by rwa [hsu]) (by rwa [hsv])]
                have hstabH₁ : ∀ x y, H.Adj x y → ¬ IsKBlockingPair G p.rank k ν₁ x y := by
                  intro x y hxy hbx
                  have hneq_old : ν.val x ≠ y := by
                    intro heq
                    have hxu : x ≠ u := fun h => by
                      rw [h, hsu] at heq; exact H.ne_of_adj hxy (h.trans heq)
                    have hxv : x ≠ v := fun h => by
                      rw [h, hsv] at heq; exact H.ne_of_adj hxy (h.trans heq)
                    have hx_val : ν₁.val x = ν.val x :=
                      blockingMove_apply_other ν _ _ hxu hxv (by rwa [hsu]) (by rwa [hsv])
                    exact hbx.2.1 (hx_val.trans heq)
                  exact hstabHν x y hxy
                    ⟨hbx.1, hneq_old, le_trans hbx.2.2.1 (hle_rk x), le_trans hbx.2.2.2 (hle_rk y)⟩
                have hsc_lt : singleCount ν₁ < sc := by
                  rw [← hsc]
                  unfold singleCount
                  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩)
                  · intro z hz
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                    by_cases hzu : z = u
                    · subst hzu; rw [blockingMove_apply_left] at hz; exact absurd hz (G.ne_of_adj hb.1).symm
                    by_cases hzv : z = v
                    · subst hzv; rw [blockingMove_apply_right] at hz; exact absurd hz (G.ne_of_adj hb.1)
                    rwa [blockingMove_apply_other ν _ _ hzu hzv (by rwa [hsu]) (by rwa [hsv])] at hz
                  · have hu_in : u ∈ Finset.univ.filter (fun z => ν.val z = z) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsu⟩
                    rw [← heq] at hu_in
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_in
                    rw [blockingMove_apply_left] at hu_in
                    exact (G.ne_of_adj hb.1).symm hu_in
                have hpot₁ : (inactVerts G p.rank k ν₁).card + unlockedCount G p.rank k ν₁ ≤ pot := by
                  have h1 := Finset.card_le_card (inactVerts_subset_of_step p hstep)
                  have h2 := Finset.card_le_card (lockedVerts_subset_of_step p hstep)
                  unfold unlockedCount at hpotν ⊢; omega
                obtain ⟨μ', hreach', hstab'⟩ := ih_sc (singleCount ν₁) hsc_lt ν₁ rfl hacc₁ hLsub₁ hpot₁ hstabH₁
                exact ⟨μ', Relation.ReflTransGen.head hstep hreach', hstab'⟩
      obtain ⟨μ', hreach23, hstab'⟩ := hstage3 (singleCount μ₂) μ₂ rfl hacc₂ hLsub₂ hpot_le hstabH₂
      exact ⟨μ', hreach12.trans hreach23, hstab'⟩
  exact hmain _ μ₀ rfl hacc₀ Finset.Subset.rfl

end CoreBipartiteEngine

/-! ### Stage 2: Core-Bipartite Sufficient Condition (Theorem 10) -/

section CoreGraphTheorem

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The core-obstruction subgraph `Q_k(G)` of `G` at threshold `k`:
contains every edge `{u, v} ∈ E(G)` that is either a double-heavy edge (`2k ≤ deg u ∧ 2k ≤ deg v`,
i.e., an edge of `H_k(G)`) or an asymmetric ultra-heavy edge joining a vertex of degree `≥ 3k`
to a vertex of degree `≥ k + 1`. -/
def coreGraph (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : SimpleGraph α where
  Adj u v := G.Adj u v ∧
    ((2 * k ≤ G.degree u ∧ 2 * k ≤ G.degree v) ∨
     (3 * k ≤ G.degree u ∧ k + 1 ≤ G.degree v) ∨
     (3 * k ≤ G.degree v ∧ k + 1 ≤ G.degree u))
  symm _ _ h := ⟨h.1.symm, by rcases h.2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> tauto⟩
  loopless u h := G.loopless u h.1

/-- **Theorem 10 (`Q_k(G)`-Bipartite Sufficient Condition)**:
For every `k ≥ 1`, if the core-obstruction subgraph `coreGraph G k` is bipartite, then `G` is
weakly `k`-convergent from every acceptable matching (`WeakConvBound G k`).

For one threshold `k` for all agents this is more general than the active-skeleton (`M_k(G)`)
bipartite condition of `WeakGeneral.weakConvBound_of_multiActive_bipartite`: edges between
`(k, 2k)`-degree vertices and `(2k, 3k)`-degree vertices, as well as edges incident to degree-`k`
vertices (even when adjacent to degree `≥ 3k`), may form arbitrary odd cycles without obstructing
weak `k`-convergence. -/
theorem weakConvBound_of_coreGraph_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hbip : (coreGraph G k).IsBipartite) :
    WeakConvBound G k := by
  classical
  obtain ⟨col⟩ := hbip
  let c : α → Bool := fun v => col v == 0
  have hc_proper : ∀ {u v}, (coreGraph G k).Adj u v → c u ≠ c v := by
    intro u v huv heq
    have hne : col u ≠ col v := col.valid huv
    have h01 : ∀ a b : Fin 2, (a == 0) = (b == 0) → a = b := by decide
    exact hne (h01 (col u) (col v) heq)
  intro p μ₀ hacc₀
  -- Recolor degree-`k` vertices to oppose their unique rank-1 neighbor (if any), eliminating
  -- monochromatic active `(deg = k, deg ≥ 3k)` edges while preserving all `coreGraph` colors.
  let c' : α → Bool := fun v =>
    if h : G.degree v = k ∧ ∃ w, G.Adj v w ∧ p.rank v w = 1 then
      !(c (Classical.choose h.2))
    else
      c v
  have hc'_of_ne : ∀ v, G.degree v ≠ k → c' v = c v := by
    intro v hne; simp [c', hne]
  have hc'_of_eq : ∀ {v w}, G.degree v = k → G.Adj v w → p.rank v w = 1 → c' v = !(c w) := by
    intro v w hdeg hadj hr1
    have hex : ∃ x, G.Adj v x ∧ p.rank v x = 1 := ⟨w, hadj, hr1⟩
    dsimp only [c']
    rw [dif_pos (show G.degree v = k ∧ ∃ x, G.Adj v x ∧ p.rank v x = 1 from ⟨hdeg, hex⟩)]
    have hspec := Classical.choose_spec hex
    have huniq : Classical.choose hex = w :=
      p.rank_inj v (Classical.choose hex) w hspec.1 hadj (hspec.2.trans hr1.symm)
    rw [huniq]
  refine kReachable_stable_of_monochromatic_low_deg p hk c' hacc₀ ?_
  intro u v _ _ hact hceq
  obtain ⟨huv, hru, hrv⟩ := isActiveEdge_symm hact
  have hpu : 1 ≤ p.rank u v := p.rank_pos u v huv
  have hpv : 1 ≤ p.rank v u := p.rank_pos v u huv.symm
  have hdu_ge : k ≤ G.degree u := by omega
  have hdv_ge : k ≤ G.degree v := by omega
  by_cases hdu_eq : G.degree u = k
  · by_cases hdv_eq : G.degree v = k
    · exact Or.inl ⟨by omega, by omega⟩
    · have hr1 : p.rank u v = 1 := by omega
      have h1 : c' u = !(c v) := hc'_of_eq hdu_eq huv hr1
      have h2 : c' v = c v := hc'_of_ne v hdv_eq
      rw [h1, h2] at hceq
      cases c v <;> simp at hceq
  · by_cases hdv_eq : G.degree v = k
    · have hr1 : p.rank v u = 1 := by omega
      have h1 : c' v = !(c u) := hc'_of_eq hdv_eq huv.symm hr1
      have h2 : c' u = c u := hc'_of_ne u hdu_eq
      rw [h1, h2] at hceq
      cases c u <;> simp at hceq
    · have h1 : c' u = c u := hc'_of_ne u hdu_eq
      have h2 : c' v = c v := hc'_of_ne v hdv_eq
      rw [h1, h2] at hceq
      have hnot_core : ¬ (coreGraph G k).Adj u v := fun h => hc_proper h hceq
      simp only [coreGraph, huv, true_and, not_or, not_and_or, not_le] at hnot_core
      omega

/-- Corollary 10a: Whenever every vertex has degree `< 3k` and the double-heavy induced subgraph
`G.induce {v | 2 * k ≤ G.degree v}` (`H_k(G)`) is bipartite, `WeakConvBound G k` holds. -/
theorem weakConvBound_of_maxDegree_lt_three_mul_and_heavy_bipartite
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v < 3 * k)
    (hbip : (G.induce {v : α | 2 * k ≤ G.degree v}).IsBipartite) :
    WeakConvBound G k := by
  classical
  refine weakConvBound_of_coreGraph_bipartite hk ?_
  obtain ⟨col⟩ := hbip
  refine ⟨SimpleGraph.Coloring.mk (fun v => if hv : 2 * k ≤ G.degree v then col ⟨v, hv⟩ else 0)
    fun {u v} huv => ?_⟩
  rcases huv.2 with ⟨hu, hv⟩ | ⟨hu, _⟩ | ⟨hv, _⟩
  · simp only [dif_pos hu, dif_pos hv]
    exact col.valid huv.1
  · exact absurd (hdeg u) (not_lt.mpr hu)
  · exact absurd (hdeg v) (not_lt.mpr hv)

/-- Corollary 10b (No ultra-heavy-to-mid edges):
If no vertex of degree `≥ 3k` is adjacent to any vertex of degree in `[k + 1, 2k - 1]`, then
bipartiteness of `H_k(G) = G.induce {v | 2 * k ≤ G.degree v}` implies `WeakConvBound G k`. -/
theorem weakConvBound_of_heavy_bipartite_no_ultra_mid
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ u v, G.Adj u v → 3 * k ≤ G.degree u → k + 1 ≤ G.degree v → 2 * k ≤ G.degree v)
    (hbip : (G.induce {v : α | 2 * k ≤ G.degree v}).IsBipartite) :
    WeakConvBound G k := by
  classical
  refine weakConvBound_of_coreGraph_bipartite hk ?_
  obtain ⟨col⟩ := hbip
  refine ⟨SimpleGraph.Coloring.mk (fun v => if hv : 2 * k ≤ G.degree v then col ⟨v, hv⟩ else 0)
    fun {u v} huv => ?_⟩
  rcases huv.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
  · simp only [dif_pos hu, dif_pos hv]; exact col.valid huv.1
  · have hu2 : 2 * k ≤ G.degree u := by omega
    have hv2 : 2 * k ≤ G.degree v := hno u v huv.1 hu hv
    simp only [dif_pos hu2, dif_pos hv2]; exact col.valid huv.1
  · have hu2 : 2 * k ≤ G.degree u := hno v u huv.1.symm hv hu
    have hv2 : 2 * k ≤ G.degree v := by omega
    simp only [dif_pos hu2, dif_pos hv2]; exact col.valid huv.1

end CoreGraphTheorem

/-! ### Stage 3: Cut-Cover Induced Odd-Cycle Obstruction (Theorem 11) -/

section CutCoverHelpers

variable {α : Type*} [DecidableEq α]

/-- Every fixed-point-free involution on a finite type forces its cardinality to be even. -/
private theorem even_card_of_fpf_involution {β : Type*} [Fintype β] [DecidableEq β]
    (f : β → β) (hf_inv : Function.Involutive f) (hf_ne : ∀ x, f x ≠ x) :
    Even (Fintype.card β) := by
  classical
  have hfin : ∀ (S : Finset β), (∀ x ∈ S, f x ∈ S) → Even S.card := by
    intro S
    induction hcard : S.card using Nat.strongRecOn generalizing S with
    | ind n ih =>
      intro hclosed
      rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · subst hcard; exact ⟨0, by simp⟩
      · let S' := (S.erase a).erase (f a)
        have hfa : f a ∈ S := hclosed a ha
        have hne : f a ≠ a := hf_ne a
        have hfa_er : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
        have hcard' : S'.card + 2 = S.card := by
          have h1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hfa_er
          have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
          omega
        have hclosed' : ∀ x ∈ S', f x ∈ S' := by
          intro x hx
          simp only [S', Finset.mem_erase] at hx ⊢
          refine ⟨fun h => hx.2.1 (by have := congrArg f h; rwa [hf_inv x, hf_inv a] at this),
                  fun h => hx.1 (by have := congrArg f h; rwa [hf_inv x] at this),
                  hclosed x hx.2.2⟩
        obtain ⟨r, hr⟩ := ih S'.card (by omega) S' rfl hclosed'
        exact ⟨r + 1, by omega⟩
  simpa [Finset.card_univ] using hfin Finset.univ (fun _ _ => Finset.mem_univ _)

/-- Bijection from `N` to `Fin N.card` placing every element of `B ⊆ N` at index `≥ N.card - B.card`. -/
private theorem exists_equiv_tail (N B : Finset α) (hBN : B ⊆ N) :
    ∃ e : {y // y ∈ N} ≃ Fin N.card, ∀ y (hy : y ∈ N), y ∈ B → N.card - B.card ≤ (e ⟨y, hy⟩).val := by
  classical
  let A := N \ B
  have hdisj : Disjoint A B := Finset.sdiff_disjoint
  have hunion : A ∪ B = N := Finset.sdiff_union_of_subset hBN
  have hcard : A.card + B.card = N.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let eA : {y // y ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : {y // y ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let eSplit : {y // y ∈ N} ≃ {y // y ∈ A} ⊕ {y // y ∈ B} := {
    toFun := fun x =>
      if h : x.val ∈ B then Sum.inr ⟨x.val, h⟩
      else Sum.inl ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
    invFun := fun s => match s with
      | Sum.inl a => ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
      | Sum.inr b => ⟨b.val, hBN b.property⟩
    left_inv := fun ⟨x, hx⟩ => by by_cases h : x ∈ B <;> simp [h]
    right_inv := fun s => by
      cases s with
      | inl a =>
        have hnot : a.val ∉ B := (Finset.mem_sdiff.mp a.property).2
        simp [hnot]
      | inr b => simp [b.property]
  }
  let e : {y // y ∈ N} ≃ Fin N.card :=
    ((eSplit.trans (eA.sumCongr eB)).trans finSumFinEquiv).trans (finCongr hcard)
  refine ⟨e, fun y hy hyB => ?_⟩
  have hval : (e ⟨y, hy⟩).val = A.card + (eB ⟨y, hyB⟩).val := by
    simp [e, eSplit, hyB, finSumFinEquiv_apply_right]
  omega

omit [DecidableEq α] in
/-- Bijection from `N` to `Fin N.card` placing a distinguished element `a ∈ N` at index `0`. -/
private theorem exists_equiv_top (N : Finset α) (a : α) (ha : a ∈ N) :
    ∃ e : {y // y ∈ N} ≃ Fin N.card, (e ⟨a, ha⟩).val = 0 := by
  classical
  let e0 : {y // y ∈ N} ≃ Fin N.card := Fintype.equivFinOfCardEq (Fintype.card_coe N)
  have hpos : 0 < N.card := Finset.card_pos.mpr ⟨a, ha⟩
  let z : Fin N.card := ⟨0, hpos⟩
  let e := e0.trans (Equiv.swap (e0 ⟨a, ha⟩) z)
  exact ⟨e, by simp [e, z]⟩

/-- Bijection from `N` to `Fin N.card` placing distinct `a, b ∈ N \ B` at indices `0` and `k`,
and every element of `B ⊆ N` at index `≥ N.card - B.card` (provided `1 ≤ k` and `k < N.card - B.card`). -/
private theorem exists_equiv_two_and_tail (N B : Finset α) (hBN : B ⊆ N)
    {a b : α} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) (haB : a ∉ B) (hbB : b ∉ B)
    {k : ℕ} (hk : 1 ≤ k) (hkA : k < N.card - B.card) :
    ∃ e : {y // y ∈ N} ≃ Fin N.card,
      (e ⟨a, ha⟩).val = 0 ∧ (e ⟨b, hb⟩).val = k ∧
      ∀ y (hy : y ∈ N), y ∈ B → N.card - B.card ≤ (e ⟨y, hy⟩).val := by
  classical
  let A := N \ B
  have hdisj : Disjoint A B := Finset.sdiff_disjoint
  have hunion : A ∪ B = N := Finset.sdiff_union_of_subset hBN
  have hcard : A.card + B.card = N.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hAcard : A.card = N.card - B.card := by omega
  have haA : a ∈ A := Finset.mem_sdiff.mpr ⟨ha, haB⟩
  have hbA : b ∈ A := Finset.mem_sdiff.mpr ⟨hb, hbB⟩
  let eA0 : {y // y ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  have h0A : 0 < A.card := by omega
  have hkA' : k < A.card := by omega
  let i0 : Fin A.card := ⟨0, h0A⟩
  let ik : Fin A.card := ⟨k, hkA'⟩
  have hi0k : i0 ≠ ik := fun h => by have := congrArg Fin.val h; simp [i0, ik] at this; omega
  let p1 : Equiv.Perm (Fin A.card) := Equiv.swap (eA0 ⟨a, haA⟩) i0
  let x1 : Fin A.card := p1 (eA0 ⟨b, hbA⟩)
  have hx1_ne_i0 : x1 ≠ i0 := by
    intro h
    have h1 : p1 (eA0 ⟨b, hbA⟩) = p1 (eA0 ⟨a, haA⟩) := by
      change x1 = p1 (eA0 ⟨a, haA⟩); rw [h]; simp [p1]
    have h2 := eA0.injective (p1.injective h1)
    exact hab (congrArg Subtype.val h2).symm
  let p2 : Equiv.Perm (Fin A.card) := Equiv.swap x1 ik
  let eA : {y // y ∈ A} ≃ Fin A.card := (eA0.trans p1).trans p2
  have heA_a : eA ⟨a, haA⟩ = i0 := by
    change p2 (p1 (eA0 ⟨a, haA⟩)) = i0
    have h1 : p1 (eA0 ⟨a, haA⟩) = i0 := by simp [p1]
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hx1_ne_i0.symm hi0k
  have heA_b : eA ⟨b, hbA⟩ = ik := by
    change p2 x1 = ik
    simp [p2]
  let eB : {y // y ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let eSplit : {y // y ∈ N} ≃ {y // y ∈ A} ⊕ {y // y ∈ B} := {
    toFun := fun x =>
      if h : x.val ∈ B then Sum.inr ⟨x.val, h⟩
      else Sum.inl ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
    invFun := fun s => match s with
      | Sum.inl u => ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩
      | Sum.inr u => ⟨u.val, hBN u.property⟩
    left_inv := fun ⟨x, hx⟩ => by by_cases h : x ∈ B <;> simp [h]
    right_inv := fun s => by
      cases s with
      | inl u =>
        have hnot : u.val ∉ B := (Finset.mem_sdiff.mp u.property).2
        simp [hnot]
      | inr u => simp [u.property]
  }
  let e : {y // y ∈ N} ≃ Fin N.card :=
    ((eSplit.trans (eA.sumCongr eB)).trans finSumFinEquiv).trans (finCongr hcard)
  refine ⟨e, ?_, ?_, fun y hy hyB => ?_⟩
  · simp [e, eSplit, haB, finSumFinEquiv_apply_left, heA_a, i0]
  · simp [e, eSplit, hbB, finSumFinEquiv_apply_left, heA_b, ik]
  · have hval : (e ⟨y, hy⟩).val = A.card + (eB ⟨y, hyB⟩).val := by
      simp [e, eSplit, hyB, finSumFinEquiv_apply_right]
    omega

end CutCoverHelpers

section CutCoverTheorem

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Theorem 11 (Hall-Type Induced Odd-Cycle + Locked-Matching Cut-Cover Obstruction, Vector Form)**:
Suppose `G` contains an induced odd cycle `v : Fin m → α` (`3 ≤ m`, `Odd m`) inside `H_k(G)`
(`∀ i, 2 * k (v i) ≤ G.degree (v i)`), an acceptable matching `M` disjoint from `C = range v`,
and a partition `cutToC : α → α → Prop` of the live cut edges between `C` and
`R_alive = {w ∉ C | M w = w ∧ k w ≤ deg w}` such that:
* every cycle vertex `u = v i` absorbs at most `max (k u - 1) (G.degree u - 2 * k u)` live cut
  neighbors assigned to `C`, and
* every outside live vertex `w ∈ R_alive` absorbs at most `k w - 1` cycle neighbors assigned to `R`.

Then there exists a strict preference profile `p : GraphProfile G` such that NO `k`-stable matching
is reachable from `M` (`∀ μ, VecKReachable G p.rank k M μ → ¬ IsVecKStable G p.rank k μ`).
In particular `¬ VecWeakConverges G p.rank k`, and when `M = emptyMatching α`,
`¬ VecWeakConvergesFromEmpty G p.rank k`. -/
theorem exists_profile_not_reachable_stable_of_cutCover_oddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ} (hk : ∀ x, 1 ≤ k x)
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_induced : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hv_heavy : ∀ i : Fin m, 2 * k (v i) ≤ G.degree (v i))
    (M : Matching α) (hM_acc : IsAcceptable G M) (hM_disj : ∀ i : Fin m, M.val (v i) = v i)
    (cutToC : α → α → Prop)
    (hcapC : ∀ i : Fin m,
      (open Classical in
        ((G.neighborFinset (v i)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k w ≤ G.degree w ∧ cutToC (v i) w).card) ≤
      max (k (v i) - 1) (G.degree (v i) - 2 * k (v i)))
    (hcapR : ∀ w : α, (∀ j : Fin m, v j ≠ w) → M.val w = w → k w ≤ G.degree w →
      (open Classical in
        ((G.neighborFinset w).filter fun u =>
          (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w).card) ≤ k w - 1) :
    ∃ p : GraphProfile G, ∀ μ : Matching α,
      VecKReachable G p.rank k M μ → ¬ IsVecKStable G p.rank k μ := by
  classical
  let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prv : Fin m → Fin m := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have h_nxt_prv : ∀ i : Fin m, nxt (prv i) = i := by
    intro i; ext; dsimp [nxt, prv]
    have hi := i.isLt
    have h1 : (i.val + m - 1) % m + 1 ≡ i.val + m [MOD m] := by
      have : (i.val + m - 1) % m ≡ i.val + m - 1 [MOD m] := Nat.mod_modEq _ _
      have := this.add_right 1
      rwa [show i.val + m - 1 + 1 = i.val + m by omega] at this
    calc ((i.val + m - 1) % m + 1) % m = (i.val + m) % m := h1
      _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have h_prv_nxt : ∀ i : Fin m, prv (nxt i) = i := by
    intro i; ext; dsimp [nxt, prv]
    have hi := i.isLt
    by_cases hlt : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]
      rw [show i.val + 1 + m - 1 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = m := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have h_prv_adj : ∀ i : Fin m, G.Adj (v i) (v (prv i)) := by
    intro i
    have h : G.Adj (v (prv i)) (v (nxt (prv i))) := hv_adj (prv i)
    rw [h_nxt_prv i] at h
    exact h.symm
  have h_nxt_ne_prv : ∀ i : Fin m, nxt i ≠ prv i := by
    intro i heq
    have hv : (i.val + 1) % m = (i.val + m - 1) % m := congrArg Fin.val heq
    have hi := i.isLt
    have h1 : (i.val + 1) % m = if i.val + 1 < m then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show i.val + 1 = m by omega, Nat.mod_self]
    have h2 : (i.val + m - 1) % m = if i.val = 0 then m - 1 else i.val - 1 := by
      split_ifs with h0
      · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hv; split_ifs at hv <;> omega
  -- Helper sets `RC i` (live cut neighbors absorbed at cycle vertex `v i`) and `RR w` (absorbed at `w`)
  let RC : Fin m → Finset α := fun i =>
    (G.neighborFinset (v i)).filter fun w =>
      (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k w ≤ G.degree w ∧ cutToC (v i) w
  let RR : α → Finset α := fun w =>
    (G.neighborFinset w).filter fun u =>
      (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w
  -- For each vertex `x`, choose a neighbor bijection `eAt x : {y // y ∈ G.neighborFinset x} ≃ Fin (G.degree x)`
  have hexAt : ∀ x : α, ∃ e : {y // y ∈ G.neighborFinset x} ≃ Fin (G.degree x),
      (∀ i : Fin m, v i = x →
        (∀ ha : v (nxt i) ∈ G.neighborFinset x, (e ⟨v (nxt i), ha⟩).val = 0) ∧
        (∀ hb : v (prv i) ∈ G.neighborFinset x, (e ⟨v (prv i), hb⟩).val = k x) ∧
        (∀ w (hw : w ∈ G.neighborFinset x), w ∈ RC i →
          min (G.degree x + 1 - k x) (2 * k x) ≤ (e ⟨w, hw⟩).val)) ∧
      ((∀ j : Fin m, v j ≠ x) → M.val x ≠ x →
        ∀ hm : M.val x ∈ G.neighborFinset x, (e ⟨M.val x, hm⟩).val = 0) ∧
      ((∀ j : Fin m, v j ≠ x) → M.val x = x → k x ≤ G.degree x →
        ∀ u (hu : u ∈ G.neighborFinset x), u ∈ RR x →
          G.degree x + 1 - k x ≤ (e ⟨u, hu⟩).val) := by
    intro x
    have hcardN : (G.neighborFinset x).card = G.degree x := SimpleGraph.card_neighborFinset_eq_degree G x
    by_cases hC : ∃ i : Fin m, v i = x
    · obtain ⟨i, hi⟩ := hC
      subst hi
      have hBN : RC i ⊆ G.neighborFinset (v i) := Finset.filter_subset _ _
      have ha : v (nxt i) ∈ G.neighborFinset (v i) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr (hv_adj i)
      have hb : v (prv i) ∈ G.neighborFinset (v i) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr (h_prv_adj i)
      have hab : v (nxt i) ≠ v (prv i) := fun h => h_nxt_ne_prv i (hv_inj h)
      have haB : v (nxt i) ∉ RC i := by
        simp only [RC, Finset.mem_filter]; intro h; exact h.2.1 (nxt i) rfl
      have hbB : v (prv i) ∉ RC i := by
        simp only [RC, Finset.mem_filter]; intro h; exact h.2.1 (prv i) rfl
      have hcap : (RC i).card ≤ max (k (v i) - 1) (G.degree (v i) - 2 * k (v i)) := by
        convert hcapC i
      have hdeg := hv_heavy i
      have hki := hk (v i)
      have hkA : k (v i) < (G.neighborFinset (v i)).card - (RC i).card := by omega
      obtain ⟨e0, he_a, he_b, he_tail⟩ :=
        exists_equiv_two_and_tail (G.neighborFinset (v i)) (RC i) hBN ha hb hab haB hbB hki hkA
      let e := e0.trans (finCongr hcardN)
      refine ⟨e, ?_, fun hnot => absurd rfl (hnot i), fun hnot => absurd rfl (hnot i)⟩
      intro j hj
      have hji : j = i := hv_inj hj
      subst hji
      refine ⟨fun ha' => by simpa [e] using he_a,
              fun hb' => by simpa [e] using he_b,
              fun w hw hwB => ?_⟩
      have h1 := he_tail w hw hwB
      change min (G.degree (v j) + 1 - k (v j)) (2 * k (v j)) ≤ (e0 ⟨w, hw⟩).val
      omega
    · push_neg at hC
      by_cases hM : M.val x ≠ x
      · have hm_adj : G.Adj x (M.val x) := (hM_acc x).resolve_left hM
        have hm_mem : M.val x ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G _ _).mpr hm_adj
        obtain ⟨e0, he_top⟩ := exists_equiv_top (G.neighborFinset x) (M.val x) hm_mem
        let e := e0.trans (finCongr hcardN)
        exact ⟨e, fun i hi => absurd hi (hC i),
               fun _ _ _ => by simpa [e] using he_top,
               fun _ heq => absurd heq hM⟩
      · push_neg at hM
        by_cases hkl : k x ≤ G.degree x
        · have hBN : RR x ⊆ G.neighborFinset x := Finset.filter_subset _ _
          obtain ⟨e0, he_tail⟩ := exists_equiv_tail (G.neighborFinset x) (RR x) hBN
          let e := e0.trans (finCongr hcardN)
          have hcap : (RR x).card ≤ k x - 1 := by convert hcapR x hC hM hkl
          refine ⟨e, fun i hi => absurd hi (hC i), fun _ hne => absurd hM hne,
                  fun _ _ _ u hu huR => ?_⟩
          have h1 := he_tail u hu huR
          change G.degree x + 1 - k x ≤ (e0 ⟨u, hu⟩).val
          omega
        · let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (G.neighborFinset x))).trans
            (finCongr hcardN)
          exact ⟨e, fun i hi => absurd hi (hC i), fun _ hne => absurd hM hne,
                 fun _ _ hle => absurd hle hkl⟩
  let eAt : ∀ x : α, {y // y ∈ G.neighborFinset x} ≃ Fin (G.degree x) :=
    fun x => Classical.choose (hexAt x)
  have heAt : ∀ x : α, _ := fun x => Classical.choose_spec (hexAt x)
  let rk : α → α → ℕ := fun x y =>
    if h : G.Adj x y then (eAt x ⟨y, (SimpleGraph.mem_neighborFinset G _ _).mpr h⟩).val + 1
    else G.degree x + 1
  let p : GraphProfile G := {
    rank := rk
    rank_pos := fun x y h => by simp [rk, h]
    rank_le := fun x y h => by
      simp only [rk, dif_pos h]
      exact (eAt x ⟨y, (SimpleGraph.mem_neighborFinset G _ _).mpr h⟩).isLt
    rank_inj := fun x y y' hy hy' heq => by
      simp only [rk, dif_pos hy, dif_pos hy'] at heq
      have hfin : eAt x ⟨y, _⟩ = eAt x ⟨y', _⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val ((eAt x).injective hfin)
    rank_self := fun x => by simp [rk, SimpleGraph.irrefl]
  }
  -- Extracted ranking properties of `p`
  have hrk_nxt : ∀ i : Fin m, p.rank (v i) (v (nxt i)) = 1 := by
    intro i
    have hadj : G.Adj (v i) (v (nxt i)) := hv_adj i
    change rk (v i) (v (nxt i)) = 1
    dsimp only [rk]; rw [dif_pos hadj]
    have h0 : (eAt (v i) ⟨v (nxt i), (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val = 0 :=
      (heAt (v i)).1 i rfl |>.1 _
    omega
  have hrk_prv : ∀ i : Fin m, p.rank (v i) (v (prv i)) = k (v i) + 1 := by
    intro i
    have hadj : G.Adj (v i) (v (prv i)) := h_prv_adj i
    change rk (v i) (v (prv i)) = k (v i) + 1
    dsimp only [rk]; rw [dif_pos hadj]
    have h0 : (eAt (v i) ⟨v (prv i), (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val = k (v i) :=
      (heAt (v i)).1 i rfl |>.2.1 _
    omega
  have hrk_RC : ∀ (i : Fin m) {w : α}, w ∈ RC i →
      min (G.degree (v i) + 2 - k (v i)) (2 * k (v i) + 1) ≤ p.rank (v i) w := by
    intro i w hw
    have hadj : G.Adj (v i) w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hw).1
    change min _ _ ≤ rk (v i) w
    dsimp only [rk]; rw [dif_pos hadj]
    have h1 : min (G.degree (v i) + 1 - k (v i)) (2 * k (v i)) ≤
        (eAt (v i) ⟨w, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val :=
      (heAt (v i)).1 i rfl |>.2.2 w _ hw
    have := hv_heavy i; have := hk (v i); omega
  have hrk_M : ∀ x : α, M.val x ≠ x → p.rank x (M.val x) = 1 := by
    intro x hne
    have hnotC : ∀ j : Fin m, v j ≠ x := fun j hj => hne (hj ▸ hM_disj j)
    have hadj : G.Adj x (M.val x) := (hM_acc x).resolve_left hne
    change rk x (M.val x) = 1
    dsimp only [rk]; rw [dif_pos hadj]
    have h0 : (eAt x ⟨M.val x, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val = 0 :=
      (heAt x).2.1 hnotC hne _
    omega
  have hrk_RR : ∀ {w u : α}, (∀ j : Fin m, v j ≠ w) → M.val w = w → k w ≤ G.degree w →
      u ∈ RR w → G.degree w + 2 - k w ≤ p.rank w u := by
    intro w u hnotC hMw hkw hu
    have hadj : G.Adj w u := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hu).1
    change G.degree w + 2 - k w ≤ rk w u
    dsimp only [rk]; rw [dif_pos hadj]
    have h1 : G.degree w + 1 - k w ≤
        (eAt w ⟨u, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val :=
      (heAt w).2.2 hnotC hMw hkw u _ hu
    omega
  -- Now prove `∀ μ, VecKReachable G p.rank k M μ → ¬ IsVecKStable G p.rank k μ`
  refine ⟨p, fun μ hreach hstab => ?_⟩
  -- Invariant A & B by induction on `hreach`
  have hinv : (∀ x, M.val x ≠ x → μ.val x = M.val x) ∧
      (∀ x, M.val x = x → μ.val x ≠ x → SingleInstance.IsActiveEdge G p.rank k s(x, μ.val x)) := by
    clear hstab
    induction hreach with
    | refl => exact ⟨fun _ _ => rfl, fun x hx hne => absurd hx hne⟩
    | @tail μcur _ _ hstep ih =>
      rcases hstep with ⟨hacc_cur, a, b, hb, rfl⟩
      have hact_ab : SingleInstance.IsActiveEdge G p.rank k s(a, b) :=
        isActiveEdge_of_vecKBlockingPair p hacc_cur hb
      have ha_M : M.val a = a := by
        by_contra hne
        have hcur : μcur.val a = M.val a := ih.1 a hne
        have hr1 : p.rank a (M.val a) = 1 := hrk_M a hne
        have hpos := p.rank_pos a b hb.1
        have hlt := hb.2.2.1; rw [hcur, hr1] at hlt; have := hk a; omega
      have hb_M : M.val b = b := by
        by_contra hne
        have hcur : μcur.val b = M.val b := ih.1 b hne
        have hr1 : p.rank b (M.val b) = 1 := hrk_M b hne
        have hpos := p.rank_pos b a hb.1.symm
        have hlt := hb.2.2.2; rw [hcur, hr1] at hlt; have := hk b; omega
      refine ⟨fun x hx => ?_, fun x hx hne => ?_⟩
      · have hxa : x ≠ a := fun h => hx (h ▸ ha_M)
        have hxb : x ≠ b := fun h => hx (h ▸ hb_M)
        have hcur_x := ih.1 x hx
        have hma : x ≠ μcur.val a := by
          intro h
          have h1 : M.val x = a := by rw [← hcur_x, h, μcur.2 a]
          have h2 : M.val a = x := by rw [← h1, M.2 x]
          exact hxa (h2.symm.trans ha_M)
        have hmb : x ≠ μcur.val b := by
          intro h
          have h1 : M.val x = b := by rw [← hcur_x, h, μcur.2 b]
          have h2 : M.val b = x := by rw [← h1, M.2 x]
          exact hxb (h2.symm.trans hb_M)
        rw [blockingMove_apply_other μcur _ _ hxa hxb hma hmb]
        exact hcur_x
      · by_cases hxa : x = a
        · subst hxa; rw [blockingMove_apply_left]; exact hact_ab
        by_cases hxb : x = b
        · subst hxb; rw [blockingMove_apply_right]; rwa [Sym2.eq_swap]
        by_cases hma : x = μcur.val a
        · rw [hma] at hne
          have hfx : (blockingMove μcur (G.ne_of_adj hb.1) hb.2.1).val (μcur.val a) = μcur.val a := by
            change blockingMoveFun μcur a b (μcur.val a) = μcur.val a
            simp [blockingMoveFun, hma ▸ hxa, hma ▸ hxb]
          exact absurd hfx hne
        · by_cases hmb : x = μcur.val b
          · rw [hmb] at hne
            have hfx : (blockingMove μcur (G.ne_of_adj hb.1) hb.2.1).val (μcur.val b) = μcur.val b := by
              change blockingMoveFun μcur a b (μcur.val b) = μcur.val b
              simp [blockingMoveFun, hmb ▸ hxa, hmb ▸ hxb]
            exact absurd hfx hne
          · rw [blockingMove_apply_other μcur _ _ hxa hxb hma hmb] at hne ⊢
            exact ih.2 x hx hne
  -- Key consequence: any cycle vertex `v i` not matched to another cycle vertex has rank `≥ 2*k + 1`
  have hout_rk : ∀ i : Fin m, (∀ j : Fin m, j ≠ i → μ.val (v i) ≠ v j) →
      2 * k (v i) + 1 ≤ p.rank (v i) (μ.val (v i)) := by
    intro i hout
    by_cases hfix : μ.val (v i) = v i
    · rw [hfix, p.rank_self]; have := hv_heavy i; omega
    · let w := μ.val (v i)
      have hnotC : ∀ j : Fin m, v j ≠ w := by
        intro j hj
        by_cases hji : j = i
        · exact hfix (hj.symm.trans (congrArg v hji))
        · exact hout j hji hj.symm
      have hact : SingleInstance.IsActiveEdge G p.rank k s(v i, w) :=
        hinv.2 (v i) (hM_disj i) hfix
      obtain ⟨hadj, hru, hrw⟩ := isActiveEdge_symm hact
      have hMw : M.val w = w := by
        by_contra hne
        have h1 : μ.val w = M.val w := hinv.1 w hne
        have h2 : M.val w = v i := by rw [← h1]; exact μ.2 (v i)
        have h3 : M.val (v i) = w := by rw [← h2, M.2 w]
        exact hfix (hM_disj i |>.symm.trans h3 |>.symm)
      have hkw : k w ≤ G.degree w := by
        have := p.rank_pos w (v i) hadj.symm; omega
      have hcut : cutToC (v i) w := by
        by_contra hnc
        have huR : v i ∈ RR w := Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm, ⟨i, rfl⟩, hnc⟩
        have hbad := hrk_RR hnotC hMw hkw huR
        omega
      have hwRC : w ∈ RC i := Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hnotC, hMw, hkw, hcut⟩
      have hbound := hrk_RC i hwRC
      show 2 * k (v i) + 1 ≤ p.rank (v i) w
      omega
  -- Parity: since `m` is odd, some `v i₀` is NOT matched to another cycle vertex
  have hex_out : ∃ i : Fin m, ∀ j : Fin m, j ≠ i → μ.val (v i) ≠ v j := by
    by_contra hall
    push_neg at hall
    let f : Fin m → Fin m := fun i => Classical.choose (hall i)
    have hf_spec : ∀ i : Fin m, f i ≠ i ∧ μ.val (v i) = v (f i) :=
      fun i => Classical.choose_spec (hall i)
    have hf_inv : Function.Involutive f := by
      intro i
      apply hv_inj
      rw [← (hf_spec (f i)).2, ← (hf_spec i).2, μ.2 (v i)]
    have heven : Even (Fintype.card (Fin m)) :=
      even_card_of_fpf_involution f hf_inv (fun i => (hf_spec i).1)
    rw [Fintype.card_fin] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  obtain ⟨i₀, hi₀⟩ := hex_out
  -- One-step contradiction: `(v (prv i₀), v i₀)` is ALWAYS a `k`-blocking pair!
  have hacc_μ : IsAcceptable G μ := by
    clear hstab hinv hout_rk hi₀
    induction hreach with
    | refl => exact hM_acc
    | tail _ hstep _ => exact hstep.isAcceptable_right
  let u := v (prv i₀)
  let w := v i₀
  have hadj_uw : G.Adj u w := by
    have h : G.Adj (v (prv i₀)) (v (nxt (prv i₀))) := hv_adj (prv i₀)
    rwa [h_nxt_prv i₀] at h
  have hneq : μ.val u ≠ w := by
    intro heq
    have h1 : μ.val w = u := by rw [← heq, μ.2 u]
    have hne_idx : prv i₀ ≠ i₀ := fun h => G.ne_of_adj hadj_uw (congrArg v h)
    exact hi₀ (prv i₀) hne_idx h1
  have hbw : p.rank w u + k w ≤ p.rank w (μ.val w) := by
    dsimp only [u, w]
    rw [hrk_prv i₀]
    have := hout_rk i₀ hi₀
    omega
  have hbu : p.rank u w + k u ≤ p.rank u (μ.val u) := by
    have hr1 : p.rank u w = 1 := by
      have h := hrk_nxt (prv i₀); rwa [h_nxt_prv i₀] at h
    rw [hr1]
    by_cases hu_in : ∃ j : Fin m, j ≠ prv i₀ ∧ μ.val u = v j
    · obtain ⟨j, hji, hμu⟩ := hu_in
      have hadj_uj : G.Adj (v (prv i₀)) (v j) := by
        have hne_u : μ.val u ≠ u := by rw [hμu]; exact fun h => hji (hv_inj h)
        simpa [u, hμu] using (hacc_μ u).resolve_left hne_u
      have hind : j = nxt (prv i₀) ∨ j = prv (prv i₀) := hv_induced (prv i₀) j hadj_uj
      rcases hind with hj_nxt | hj_prv
      · rw [h_nxt_prv i₀] at hj_nxt
        exact absurd (hμu.trans (congrArg v hj_nxt)) hneq
      · rw [hμu, hj_prv]
        dsimp only [u]
        rw [hrk_prv (prv i₀)]
        omega
    · push_neg at hu_in
      dsimp only [u]
      have := hout_rk (prv i₀) hu_in
      have := hk (v (prv i₀))
      omega
  exact hstab.2 u w ⟨hadj_uw, hneq, hbu, hbw⟩

/-- Scalar corollary of Theorem 11 for `¬ WeakConvBound G k`. -/
theorem not_weakConvBound_of_cutCover_oddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_induced : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hv_heavy : ∀ i : Fin m, 2 * k ≤ G.degree (v i))
    (M : Matching α) (hM_acc : IsAcceptable G M) (hM_disj : ∀ i : Fin m, M.val (v i) = v i)
    (cutToC : α → α → Prop)
    (hcapC : ∀ i : Fin m,
      (open Classical in
        ((G.neighborFinset (v i)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k ≤ G.degree w ∧ cutToC (v i) w).card) ≤
      max (k - 1) (G.degree (v i) - 2 * k))
    (hcapR : ∀ w : α, (∀ j : Fin m, v j ≠ w) → M.val w = w → k ≤ G.degree w →
      (open Classical in
        ((G.neighborFinset w).filter fun u =>
          (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w).card) ≤ k - 1) :
    ¬ WeakConvBound G k := by
  intro hweak
  obtain ⟨p, hno⟩ := exists_profile_not_reachable_stable_of_cutCover_oddCycle
    (k := fun _ => k) (fun _ => hk) hm hodd v hv_inj hv_adj hv_induced hv_heavy
    M hM_acc hM_disj cutToC hcapC hcapR
  obtain ⟨μ, hreach, hstab⟩ := hweak p M hM_acc
  exact hno μ hreach hstab

/-- Empty-start corollary of Theorem 11 for `¬ WeakEmptyConvBound G k` (taking `M = emptyMatching α`). -/
theorem not_weakEmptyConvBound_of_cutCover_oddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_induced : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hv_heavy : ∀ i : Fin m, 2 * k ≤ G.degree (v i))
    (cutToC : α → α → Prop)
    (hcapC : ∀ i : Fin m,
      (open Classical in
        ((G.neighborFinset (v i)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ k ≤ G.degree w ∧ cutToC (v i) w).card) ≤
      max (k - 1) (G.degree (v i) - 2 * k))
    (hcapR : ∀ w : α, (∀ j : Fin m, v j ≠ w) → k ≤ G.degree w →
      (open Classical in
        ((G.neighborFinset w).filter fun u =>
          (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w).card) ≤ k - 1) :
    ¬ WeakEmptyConvBound G k := by
  intro hweak
  obtain ⟨p, hno⟩ := exists_profile_not_reachable_stable_of_cutCover_oddCycle
    (k := fun _ => k) (fun _ => hk) hm hodd v hv_inj hv_adj hv_induced hv_heavy
    (emptyMatching α) (fun _ => Or.inl rfl) (fun _ => rfl) cutToC
    (fun i => by
      have h1 := hcapC i
      convert h1 using 2
      ext w
      simp [emptyMatching])
    (fun w hnot _ hkw => hcapR w hnot hkw)
  obtain ⟨μ, hreach, hstab⟩ := hweak p
  exact hno μ hreach hstab

end CutCoverTheorem

/-! ### Stage 4: Exact 6-Vertex Separation `weakEmptyConvergenceThreshold < weakConvergenceThreshold` (Theorem 12) -/

section EmptyAllActiveHelper

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Any acceptable matching whose matched edges are all active is reachable from `emptyMatching α`
in disjoint-edge steps (no vertex is ever ditched). -/
theorem kReachable_from_empty_of_all_active {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} {μ : Matching α}
    (hall : ∀ x, μ.val x ≠ x → SingleInstance.IsActiveEdge G p.rank (fun _ => k) s(x, μ.val x)) :
    KReachable G p.rank k (emptyMatching α) μ := by
  classical
  -- Count vertices where `ν` still disagrees with `μ` (subset of matched vertices of `μ`).
  have hmain : ∀ (m : ℕ) (ν : Matching α),
      (Finset.univ.filter fun x => ν.val x ≠ μ.val x).card = m →
      IsAcceptable G ν →
      (∀ x, ν.val x = x ∨ ν.val x = μ.val x) →
      KReachable G p.rank k ν μ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro ν hm haccν hsub
      by_cases hdone : ∀ x, ν.val x = μ.val x
      · have hEq : ν = μ := by ext x; exact hdone x
        rw [hEq]; exact Relation.ReflTransGen.refl
      · push_neg at hdone
        obtain ⟨u, hu⟩ := hdone
        have hνu : ν.val u = u := (hsub u).resolve_right hu
        let v := μ.val u
        have huv_ne : u ≠ v := fun h => hu (hνu.trans h)
        have hμv : μ.val v = u := μ.2 u
        have hνv : ν.val v = v := by
          rcases hsub v with h | h
          · exact h
          · exfalso
            have h1 : ν.val u = v := by rw [← hμv, ← h, ν.2 v]
            exact hu h1
        have hact := hall u (Ne.symm huv_ne)
        obtain ⟨hadj, hru, hrv⟩ := isActiveEdge_symm hact
        have hb : IsKBlockingPair G p.rank k ν u v := by
          refine ⟨hadj, by rw [hνu]; exact huv_ne, ?_, ?_⟩
          · rw [hνu, p.rank_self]; exact hru
          · rw [hνv, p.rank_self]; exact hrv
        let ν' := blockingMove ν (G.ne_of_adj hadj) hb.2.1
        have hstep : KBlockingStep G p.rank k ν ν' := ⟨haccν, u, v, hb, rfl⟩
        have hacc' : IsAcceptable G ν' := blockingMove_isAcceptable haccν hadj hb.2.1
        have hsub' : ∀ x, ν'.val x = x ∨ ν'.val x = μ.val x := by
          intro x
          by_cases hxu : x = u
          · subst hxu; right; rw [blockingMove_apply_left]
          by_cases hxv : x = v
          · subst hxv; right; rw [blockingMove_apply_right]; exact hμv.symm
          rw [blockingMove_apply_other ν _ _ hxu hxv (by rwa [hνu]) (by rwa [hνv])]
          exact hsub x
        have hlt : (Finset.univ.filter fun x => ν'.val x ≠ μ.val x).card < m := by
          rw [← hm]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            by_cases hxu : x = u
            · subst hxu; rw [blockingMove_apply_left] at hx; exact absurd rfl hx
            by_cases hxv : x = v
            · subst hxv; rw [blockingMove_apply_right] at hx; exact absurd hμv.symm hx
            rwa [blockingMove_apply_other ν _ _ hxu hxv (by rwa [hνu]) (by rwa [hνv])] at hx
          · have hu_in : u ∈ Finset.univ.filter (fun x => ν.val x ≠ μ.val x) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
            rw [← heq] at hu_in
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_in
            rw [blockingMove_apply_left] at hu_in
            exact hu_in rfl
        exact Relation.ReflTransGen.head hstep (ih _ hlt ν' rfl hacc' hsub')
  exact hmain _ (emptyMatching α) rfl (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)

end EmptyAllActiveHelper

section Sep6Graph

/-- The 6-vertex, 11-edge graph `sep6Graph` (degree sequence `[5, 4, 4, 3, 3, 3]`,
`H_2(sep6Graph) = K_3` on `{0, 1, 2}`, outside vertices `{3, 4, 5}` with edge `{3, 4}` and
cut edges `{0,3},{0,4},{0,5},{1,4},{1,5},{2,3},{2,5}`).
It has
`weakEmptyConvergenceThreshold sep6Graph = 2 < 3 = weakConvergenceThreshold sep6Graph`. -/
def sep6Adj (u v : Fin 6) : Bool :=
  (u == 0 && v != 0) || (v == 0 && u != 0) ||
  (u == 1 && (v == 2 || v == 4 || v == 5)) || (v == 1 && (u == 2 || u == 4 || u == 5)) ||
  (u == 2 && (v == 3 || v == 5)) || (v == 2 && (u == 3 || u == 5)) ||
  (u == 3 && v == 4) || (v == 3 && u == 4)

def sep6Graph : SimpleGraph (Fin 6) where
  Adj u v := sep6Adj u v = true
  symm := fun u v => by fin_cases u <;> fin_cases v <;> decide
  loopless := fun u => by fin_cases u <;> decide

instance : DecidableRel sep6Graph.Adj := fun u v => inferInstanceAs (Decidable (sep6Adj u v = true))

private theorem sep6_deg_0 : sep6Graph.degree (0 : Fin 6) = 5 := by decide
private theorem sep6_deg_1 : sep6Graph.degree (1 : Fin 6) = 4 := by decide
private theorem sep6_deg_2 : sep6Graph.degree (2 : Fin 6) = 4 := by decide
private theorem sep6_deg_3 : sep6Graph.degree (3 : Fin 6) = 3 := by decide
private theorem sep6_deg_4 : sep6Graph.degree (4 : Fin 6) = 3 := by decide
private theorem sep6_deg_5 : sep6Graph.degree (5 : Fin 6) = 3 := by decide

private theorem sep6_deg_le_5 (v : Fin 6) : sep6Graph.degree v ≤ 5 := by
  fin_cases v <;> decide

/-- `¬ WeakEmptyConvBound sep6Graph 1`, directly from Theorem 11 (`C = (0, 1, 2)`, `M = ∅`,
every cut edge absorbed by `C` via `deg u - 2 ≥ |N(u) \ C|`). -/
theorem not_weakEmptyConvBound_sep6Graph_one : ¬ WeakEmptyConvBound sep6Graph 1 := by
  let v : Fin 3 → Fin 6 := fun i => ⟨i.val, by omega⟩
  refine not_weakEmptyConvBound_of_cutCover_oddCycle (k := 1) (by omega)
    (m := 3) (by omega) ⟨1, rfl⟩ v ?_ ?_ ?_ ?_ (fun _ _ => True) ?_ ?_
  · intro i j h; fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [v, sep6Graph, sep6Adj]
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · dsimp only [v]
      refine le_trans (Finset.card_le_card (t := ({(3 : Fin 6), 4, 5} : Finset (Fin 6))) fun w hw => ?_) ?_
      · simp only [Finset.mem_filter] at hw
        fin_cases w
        · exact absurd rfl (hw.2.1 0)
        · exact absurd rfl (hw.2.1 1)
        · exact absurd rfl (hw.2.1 2)
        · decide
        · decide
        · decide
      · decide
    · dsimp only [v]
      refine le_trans (Finset.card_le_card (t := ({(4 : Fin 6), 5} : Finset (Fin 6))) fun w hw => ?_) ?_
      · simp only [Finset.mem_filter] at hw
        fin_cases w
        · exact absurd rfl (hw.2.1 0)
        · exact absurd rfl (hw.2.1 1)
        · exact absurd rfl (hw.2.1 2)
        · exfalso; exact absurd hw.1 (by decide)
        · decide
        · decide
      · decide
    · dsimp only [v]
      refine le_trans (Finset.card_le_card (t := ({(3 : Fin 6), 5} : Finset (Fin 6))) fun w hw => ?_) ?_
      · simp only [Finset.mem_filter] at hw
        fin_cases w
        · exact absurd rfl (hw.2.1 0)
        · exact absurd rfl (hw.2.1 1)
        · exact absurd rfl (hw.2.1 2)
        · decide
        · exfalso; exact absurd hw.1 (by decide)
        · decide
      · decide
  · intro w _ _
    refine le_trans (Finset.card_le_card (t := (∅ : Finset (Fin 6))) fun u hu => ?_) (by simp)
    simp only [Finset.mem_filter] at hu
    exact absurd trivial hu.2.2

/-- Locked matching `M = {(3, 4)}` on `Fin 6`. -/
private def match34 : Matching (Fin 6) :=
  ⟨Equiv.swap (3 : Fin 6) (4 : Fin 6), fun x => by fin_cases x <;> decide⟩

/-- `¬ WeakConvBound sep6Graph 2`, directly from Theorem 11 (`C = (0, 1, 2)`, locked `M = {(3, 4)}`,
leaving `R_alive = {5}` with `(0, 5), (1, 5)` absorbed by `C` and `(2, 5)` absorbed by `5`). -/
theorem not_weakConvBound_sep6Graph_two : ¬ WeakConvBound sep6Graph 2 := by
  let v : Fin 3 → Fin 6 := fun i => ⟨i.val, by omega⟩
  refine not_weakConvBound_of_cutCover_oddCycle (k := 2) (by omega)
    (m := 3) (by omega) ⟨1, rfl⟩ v ?_ ?_ ?_ ?_ match34 ?_ ?_ (fun u _ => u = 0 ∨ u = 1) ?_ ?_
  · intro i j h; fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [v, sep6Graph, sep6Adj]
  · intro i; fin_cases i <;> decide
  · intro x; fin_cases x <;> simp [match34, Equiv.swap_apply_def, sep6Graph, sep6Adj]
  · intro i; fin_cases i <;> simp [v, match34, Equiv.swap_apply_def]
  · intro i
    fin_cases i
    · dsimp only [v]
      refine le_trans (Finset.card_le_card (t := ({(5 : Fin 6)} : Finset (Fin 6))) fun w hw => ?_) (by simp)
      simp only [Finset.mem_filter, Finset.mem_singleton] at hw ⊢
      fin_cases w
      · exact absurd rfl (hw.2.1 0)
      · exact absurd rfl (hw.2.1 1)
      · exact absurd rfl (hw.2.1 2)
      · exfalso; simp [match34] at hw
      · exfalso; simp [match34] at hw
      · rfl
    · dsimp only [v]
      refine le_trans (Finset.card_le_card (t := ({(5 : Fin 6)} : Finset (Fin 6))) fun w hw => ?_) (by simp)
      simp only [Finset.mem_filter, Finset.mem_singleton] at hw ⊢
      fin_cases w
      · exact absurd rfl (hw.2.1 0)
      · exact absurd rfl (hw.2.1 1)
      · exact absurd rfl (hw.2.1 2)
      · exfalso; simp [match34] at hw
      · exfalso; simp [match34] at hw
      · rfl
    · dsimp only [v]
      refine le_trans (Finset.card_le_card (t := (∅ : Finset (Fin 6))) fun w hw => ?_) (by simp)
      simp only [Finset.mem_filter] at hw
      rcases hw.2.2.2.2 with h0 | h1
      · exact absurd h0 (by decide)
      · exact absurd h1 (by decide)
  · intro w _ _ _
    refine le_trans (Finset.card_le_card (t := ({(2 : Fin 6)} : Finset (Fin 6))) fun u hu => ?_) (by simp)
    simp only [Finset.mem_filter, Finset.mem_singleton] at hu ⊢
    obtain ⟨j, rfl⟩ := hu.2.1
    fin_cases j
    · exact absurd (Or.inl rfl) hu.2.2
    · exact absurd (Or.inr rfl) hu.2.2
    · rfl

/-- `StrongConvBound sep6Graph 3` (since `max deg = 5 < 6 = 2 * 3`, `H_3(sep6Graph)` is empty). -/
theorem strongConvBound_sep6Graph_three : StrongConvBound sep6Graph 3 := by
  intro p
  refine strongConverges_of_highDeg_acyclic sep6Graph p (by omega) ?_
  intro u c hc
  exfalso
  have hu : 6 ≤ sep6Graph.degree u.val := u.property
  have hle := sep6_deg_le_5 u.val
  omega

theorem weakConvBound_sep6Graph_three : WeakConvBound sep6Graph 3 :=
  fun p => (strongConvBound_sep6Graph_three p).toWeak

/-- Surjectivity of `p.rank u` onto `{1, ..., G.degree u}`. -/
private theorem rank_surj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (u : α) :
    ∀ r : ℕ, 1 ≤ r → r ≤ G.degree u → ∃ y, G.Adj u y ∧ p.rank u y = r := by
  classical
  have himg_sub : (G.neighborFinset u).image (p.rank u) ⊆ Finset.Icc 1 (G.degree u) := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    have hadj := (SimpleGraph.mem_neighborFinset G u y).mp hy
    exact Finset.mem_Icc.mpr ⟨p.rank_pos u y hadj, p.rank_le u y hadj⟩
  have hcard_img : ((G.neighborFinset u).image (p.rank u)).card = (Finset.Icc 1 (G.degree u)).card := by
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy =>
          p.rank_inj u x y ((SimpleGraph.mem_neighborFinset G u x).mp hx)
            ((SimpleGraph.mem_neighborFinset G u y).mp hy) hxy),
        SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]
    omega
  have heq : (G.neighborFinset u).image (p.rank u) = Finset.Icc 1 (G.degree u) :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq hcard_img.symm)
  intro r h1 hr
  have hmem : r ∈ (G.neighborFinset u).image (p.rank u) := by
    rw [heq]; exact Finset.mem_Icc.mpr ⟨h1, hr⟩
  obtain ⟨y, hy, hry⟩ := Finset.mem_image.mp hmem
  exact ⟨y, (SimpleGraph.mem_neighborFinset G u y).mp hy, hry⟩

/-- The involutive graph automorphism `σ = (1 ↔ 2)(3 ↔ 4)` of `sep6Graph`. -/
private def sep6Swap (x : Fin 6) : Fin 6 :=
  match x with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 5

private theorem sep6Swap_invol : Function.Involutive sep6Swap := by
  intro x; fin_cases x <;> rfl

private theorem sep6Swap_adj {u v : Fin 6} :
    sep6Graph.Adj (sep6Swap u) (sep6Swap v) ↔ sep6Graph.Adj u v := by
  fin_cases u <;> fin_cases v <;> decide

private theorem sep6Swap_deg (u : Fin 6) :
    sep6Graph.degree (sep6Swap u) = sep6Graph.degree u := by
  fin_cases u <;> decide

/-- Pull back a `GraphProfile sep6Graph` along `sep6Swap`. -/
private def sep6Pullback (p : GraphProfile sep6Graph) : GraphProfile sep6Graph where
  rank u v := p.rank (sep6Swap u) (sep6Swap v)
  rank_pos u v huv := p.rank_pos _ _ (sep6Swap_adj.mpr huv)
  rank_le u v huv := by
    rw [← sep6Swap_deg u]; exact p.rank_le _ _ (sep6Swap_adj.mpr huv)
  rank_inj u v v' hv hv' heq := by
    have h := p.rank_inj _ _ _ (sep6Swap_adj.mpr hv) (sep6Swap_adj.mpr hv') heq
    have := congrArg sep6Swap h
    rwa [sep6Swap_invol v, sep6Swap_invol v'] at this
  rank_self u := by
    rw [← sep6Swap_deg u]; exact p.rank_self (sep6Swap u)

/-- Conjugate a matching on `Fin 6` by `sep6Swap`. -/
private def sep6ConjMatching (μ : Matching (Fin 6)) : Matching (Fin 6) :=
  ⟨⟨fun x => sep6Swap (μ.val (sep6Swap x)),
    fun x => sep6Swap (μ.val (sep6Swap x)),
    fun x => by dsimp only; rw [sep6Swap_invol, μ.2, sep6Swap_invol],
    fun x => by dsimp only; rw [sep6Swap_invol, μ.2, sep6Swap_invol]⟩,
   fun x => by
     change sep6Swap (μ.val (sep6Swap (sep6Swap (μ.val (sep6Swap x))))) = x
     rw [sep6Swap_invol, μ.2, sep6Swap_invol]⟩

/-- 6-slot pigeonhole for Case 3 on `sep6Graph`: if no edge incident to `{0, 1, 2}` is mutually
top-2, then every edge inside `{0, 1, 2}` has exactly one top-2 direction, and every outside vertex
`w ∈ {3, 4, 5}` has a unique neighbor `u ∈ {0, 1, 2}` with `rank u w ≤ 2` (and `rank w u = 3`),
hence every other neighbor `x ≠ u` of `w` satisfies `rank w x ≤ 2`. -/
private theorem sep6_pigeonhole (p : GraphProfile sep6Graph)
    (hnoLock : ∀ u v : Fin 6, sep6Graph.Adj u v → (u = 0 ∨ u = 1 ∨ u = 2) →
      ¬ (p.rank u v ≤ 2 ∧ p.rank v u ≤ 2)) :
    (p.rank 0 1 ≤ 2 ∨ p.rank 1 0 ≤ 2) ∧
    (p.rank 0 2 ≤ 2 ∨ p.rank 2 0 ≤ 2) ∧
    (p.rank 1 2 ≤ 2 ∨ p.rank 2 1 ≤ 2) ∧
    (∀ w : Fin 6, (w = 3 ∨ w = 4 ∨ w = 5) →
      ∃ u : Fin 6, (u = 0 ∨ u = 1 ∨ u = 2) ∧ sep6Graph.Adj u w ∧
        p.rank u w ≤ 2 ∧ p.rank w u = 3 ∧
        ∀ x : Fin 6, sep6Graph.Adj w x → x ≠ u → p.rank w x ≤ 2) := by
  -- Every vertex `u ∈ {0, 1, 2}` has `deg u ≥ 4`, so `#{y : N(u) | rank u y ≤ 2} = 2`.
  have htop2_card : ∀ u : Fin 6, (u = 0 ∨ u = 1 ∨ u = 2) →
      ((sep6Graph.neighborFinset u).filter fun y => p.rank u y ≤ 2).card = 2 := by
    intro u hu
    have hdeg2 : 2 ≤ sep6Graph.degree u := by rcases hu with rfl | rfl | rfl <;> decide
    obtain ⟨y1, hy1, hr1⟩ := rank_surj p u 1 (by omega) (by omega)
    obtain ⟨y2, hy2, hr2⟩ := rank_surj p u 2 (by omega) hdeg2
    have hne : y1 ≠ y2 := fun h => by rw [h] at hr1; omega
    have heq : (sep6Graph.neighborFinset u).filter (fun y => p.rank u y ≤ 2) = {y1, y2} := by
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro ⟨hadj, hle⟩
        have hpos := p.rank_pos u y hadj
        have hcases : p.rank u y = 1 ∨ p.rank u y = 2 := by omega
        rcases hcases with h | h
        · left; exact p.rank_inj u y y1 hadj hy1 (h.trans hr1.symm)
        · right; exact p.rank_inj u y y2 hadj hy2 (h.trans hr2.symm)
      · rintro (rfl | rfl)
        · exact ⟨hy1, by omega⟩
        · exact ⟨hy2, by omega⟩
    rw [heq, Finset.card_pair hne]
  -- Count top-2 indicators: `b u v = 1` iff `Adj u v ∧ rank u v ≤ 2`
  let ind : Fin 6 → Fin 6 → ℕ := fun u v => if sep6Graph.Adj u v ∧ p.rank u v ≤ 2 then 1 else 0
  have hind_sum : ∀ u : Fin 6, (u = 0 ∨ u = 1 ∨ u = 2) →
      ind u 0 + ind u 1 + ind u 2 + ind u 3 + ind u 4 + ind u 5 = 2 := by
    intro u hu
    have hc := htop2_card u hu
    have hsum : ((sep6Graph.neighborFinset u).filter fun y => p.rank u y ≤ 2).card =
        ∑ y : Fin 6, ind u y := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter (s := Finset.univ)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [Fin.sum_univ_six] at hsum
    change ind u 0 + ind u 1 + ind u 2 + ind u 3 + ind u 4 + ind u 5 = 2
    linarith
  have hs0 := hind_sum 0 (Or.inl rfl)
  have hs1 := hind_sum 1 (Or.inr (Or.inl rfl))
  have hs2 := hind_sum 2 (Or.inr (Or.inr rfl))
  -- Self/non-edge indicators are 0
  have h00 : ind 0 0 = 0 := by simp [ind, sep6Graph, sep6Adj]
  have h11 : ind 1 1 = 0 := by simp [ind, sep6Graph, sep6Adj]
  have h22 : ind 2 2 = 0 := by simp [ind, sep6Graph, sep6Adj]
  have h13 : ind 1 3 = 0 := by simp [ind, sep6Graph, sep6Adj]
  have h24 : ind 2 4 = 0 := by simp [ind, sep6Graph, sep6Adj]
  -- Pairwise at most 1 inside `{0, 1, 2}`
  have h01 : ind 0 1 + ind 1 0 ≤ 1 := by
    dsimp [ind]; split_ifs with h1 h2
    · exfalso; exact hnoLock 0 1 h1.1 (Or.inl rfl) ⟨h1.2, h2.2⟩
    all_goals omega
  have h02 : ind 0 2 + ind 2 0 ≤ 1 := by
    dsimp [ind]; split_ifs with h1 h2
    · exfalso; exact hnoLock 0 2 h1.1 (Or.inl rfl) ⟨h1.2, h2.2⟩
    all_goals omega
  have h12 : ind 1 2 + ind 2 1 ≤ 1 := by
    dsimp [ind]; split_ifs with h1 h2
    · exfalso; exact hnoLock 1 2 h1.1 (Or.inr (Or.inl rfl)) ⟨h1.2, h2.2⟩
    all_goals omega
  -- At most 1 into each `w ∈ {3, 4, 5}` (because `deg w = 3`, so at most 1 neighbor has `rank w u ≥ 3`!)
  have hout_le1 : ∀ w : Fin 6, (w = 3 ∨ w = 4 ∨ w = 5) →
      ∀ u₁ u₂ : Fin 6, (u₁ = 0 ∨ u₁ = 1 ∨ u₁ = 2) → (u₂ = 0 ∨ u₂ = 1 ∨ u₂ = 2) → u₁ ≠ u₂ →
      sep6Graph.Adj u₁ w → sep6Graph.Adj u₂ w → p.rank u₁ w ≤ 2 → p.rank u₂ w ≤ 2 → False := by
    intro w hw u₁ u₂ hu₁ hu₂ hne hadj1 hadj2 hr1 hr2
    have hd3 : sep6Graph.degree w = 3 := by rcases hw with rfl | rfl | rfl <;> decide
    have hgt1 : 3 ≤ p.rank w u₁ := by
      have := hnoLock u₁ w hadj1 hu₁; omega
    have hgt2 : 3 ≤ p.rank w u₂ := by
      have := hnoLock u₂ w hadj2 hu₂; omega
    have hle1 : p.rank w u₁ ≤ 3 := hd3 ▸ p.rank_le w u₁ hadj1.symm
    have hle2 : p.rank w u₂ ≤ 3 := hd3 ▸ p.rank_le w u₂ hadj2.symm
    exact hne (p.rank_inj w u₁ u₂ hadj1.symm hadj2.symm (by omega))
  have hw3 : ind 0 3 + ind 2 3 ≤ 1 := by
    dsimp [ind]; split_ifs with h1 h2
    · exact absurd (hout_le1 3 (Or.inl rfl) 0 2 (Or.inl rfl) (Or.inr (Or.inr rfl))
        (by decide) h1.1 h2.1 h1.2 h2.2) id
    all_goals omega
  have hw4 : ind 0 4 + ind 1 4 ≤ 1 := by
    dsimp [ind]; split_ifs with h1 h2
    · exact absurd (hout_le1 4 (Or.inr (Or.inl rfl)) 0 1 (Or.inl rfl) (Or.inr (Or.inl rfl))
        (by decide) h1.1 h2.1 h1.2 h2.2) id
    all_goals omega
  have hind_le1 : ∀ u v, ind u v ≤ 1 := fun u v => by dsimp [ind]; split_ifs <;> omega
  have hw5_01 : ind 0 5 + ind 1 5 ≤ 1 := by
    dsimp [ind]; split_ifs with h1 h2
    · exact absurd (hout_le1 5 (Or.inr (Or.inr rfl)) 0 1 (Or.inl rfl) (Or.inr (Or.inl rfl))
        (by decide) h1.1 h2.1 h1.2 h2.2) id
    all_goals omega
  have hw5_02 : ind 0 5 + ind 2 5 ≤ 1 := by
    dsimp [ind]; split_ifs with h1 h2
    · exact absurd (hout_le1 5 (Or.inr (Or.inr rfl)) 0 2 (Or.inl rfl) (Or.inr (Or.inr rfl))
        (by decide) h1.1 h2.1 h1.2 h2.2) id
    all_goals omega
  have hw5_12 : ind 1 5 + ind 2 5 ≤ 1 := by
    dsimp [ind]; split_ifs with h1 h2
    · exact absurd (hout_le1 5 (Or.inr (Or.inr rfl)) 1 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (by decide) h1.1 h2.1 h1.2 h2.2) id
    all_goals omega
  have hw5 : ind 0 5 + ind 1 5 + ind 2 5 ≤ 1 := by
    have := hind_le1 0 5; have := hind_le1 1 5; have := hind_le1 2 5; omega
  have heq_all : ind 0 1 + ind 1 0 = 1 ∧ ind 0 2 + ind 2 0 = 1 ∧ ind 1 2 + ind 2 1 = 1 ∧
      ind 0 3 + ind 2 3 = 1 ∧ ind 0 4 + ind 1 4 = 1 ∧ ind 0 5 + ind 1 5 + ind 2 5 = 1 := by
    omega
  have hind_iff : ∀ u v, ind u v = 1 → sep6Graph.Adj u v ∧ p.rank u v ≤ 2 := by
    intro u v h; dsimp [ind] at h; split_ifs at h with h'
    exact h'
  have hbot_prop : ∀ w u : Fin 6, (w = 3 ∨ w = 4 ∨ w = 5) → (u = 0 ∨ u = 1 ∨ u = 2) →
      sep6Graph.Adj u w → p.rank u w ≤ 2 →
      p.rank w u = 3 ∧ ∀ x : Fin 6, sep6Graph.Adj w x → x ≠ u → p.rank w x ≤ 2 := by
    intro w u hw hu hadj hr
    have hd3 : sep6Graph.degree w = 3 := by rcases hw with rfl | rfl | rfl <;> decide
    have hgt : 3 ≤ p.rank w u := by have := hnoLock u w hadj hu; omega
    have hle : p.rank w u ≤ 3 := hd3 ▸ p.rank_le w u hadj.symm
    have heq3 : p.rank w u = 3 := by omega
    refine ⟨heq3, fun x hx hne => ?_⟩
    have hxle : p.rank w x ≤ 3 := hd3 ▸ p.rank_le w x hx
    have hxne : p.rank w x ≠ 3 := fun h => hne (p.rank_inj w x u hx hadj.symm (h.trans heq3.symm))
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ind 0 1 = 1 ∨ ind 1 0 = 1 := by have := hind_le1 0 1; have := hind_le1 1 0; omega
    rcases h with h | h
    · exact Or.inl (hind_iff 0 1 h).2
    · exact Or.inr (hind_iff 1 0 h).2
  · have h : ind 0 2 = 1 ∨ ind 2 0 = 1 := by have := hind_le1 0 2; have := hind_le1 2 0; omega
    rcases h with h | h
    · exact Or.inl (hind_iff 0 2 h).2
    · exact Or.inr (hind_iff 2 0 h).2
  · have h : ind 1 2 = 1 ∨ ind 2 1 = 1 := by have := hind_le1 1 2; have := hind_le1 2 1; omega
    rcases h with h | h
    · exact Or.inl (hind_iff 1 2 h).2
    · exact Or.inr (hind_iff 2 1 h).2
  · intro w hw
    rcases hw with rfl | rfl | rfl
    · have h : ind 0 3 = 1 ∨ ind 2 3 = 1 := by have := hind_le1 0 3; have := hind_le1 2 3; omega
      rcases h with h | h
      · obtain ⟨ha, hr⟩ := hind_iff 0 3 h
        obtain ⟨h3, ho⟩ := hbot_prop 3 0 (Or.inl rfl) (Or.inl rfl) ha hr
        exact ⟨0, Or.inl rfl, ha, hr, h3, ho⟩
      · obtain ⟨ha, hr⟩ := hind_iff 2 3 h
        obtain ⟨h3, ho⟩ := hbot_prop 3 2 (Or.inl rfl) (Or.inr (Or.inr rfl)) ha hr
        exact ⟨2, Or.inr (Or.inr rfl), ha, hr, h3, ho⟩
    · have h : ind 0 4 = 1 ∨ ind 1 4 = 1 := by have := hind_le1 0 4; have := hind_le1 1 4; omega
      rcases h with h | h
      · obtain ⟨ha, hr⟩ := hind_iff 0 4 h
        obtain ⟨h3, ho⟩ := hbot_prop 4 0 (Or.inr (Or.inl rfl)) (Or.inl rfl) ha hr
        exact ⟨0, Or.inl rfl, ha, hr, h3, ho⟩
      · obtain ⟨ha, hr⟩ := hind_iff 1 4 h
        obtain ⟨h3, ho⟩ := hbot_prop 4 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) ha hr
        exact ⟨1, Or.inr (Or.inl rfl), ha, hr, h3, ho⟩
    · have h : ind 0 5 = 1 ∨ ind 1 5 = 1 ∨ ind 2 5 = 1 := by
        have := hind_le1 0 5; have := hind_le1 1 5; have := hind_le1 2 5; omega
      rcases h with h | h | h
      · obtain ⟨ha, hr⟩ := hind_iff 0 5 h
        obtain ⟨h3, ho⟩ := hbot_prop 5 0 (Or.inr (Or.inr rfl)) (Or.inl rfl) ha hr
        exact ⟨0, Or.inl rfl, ha, hr, h3, ho⟩
      · obtain ⟨ha, hr⟩ := hind_iff 1 5 h
        obtain ⟨h3, ho⟩ := hbot_prop 5 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) ha hr
        exact ⟨1, Or.inr (Or.inl rfl), ha, hr, h3, ho⟩
      · obtain ⟨ha, hr⟩ := hind_iff 2 5 h
        obtain ⟨h3, ho⟩ := hbot_prop 5 2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) ha hr
        exact ⟨2, Or.inr (Or.inr rfl), ha, hr, h3, ho⟩

private def mkFin6Matching (f : Fin 6 → Fin 6) (h : ∀ x, f (f x) = x) : Matching (Fin 6) :=
  ⟨⟨f, f, h, h⟩, h⟩

private def m01_34 : Matching (Fin 6) :=
  mkFin6Matching (fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5)
    (fun x => by fin_cases x <;> rfl)

private def m03_12 : Matching (Fin 6) :=
  mkFin6Matching (fun | 0 => 3 | 3 => 0 | 1 => 2 | 2 => 1 | 4 => 4 | 5 => 5)
    (fun x => by fin_cases x <;> rfl)

private def m04_12 : Matching (Fin 6) :=
  mkFin6Matching (fun | 0 => 4 | 4 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 5 => 5)
    (fun x => by fin_cases x <;> rfl)

private def m05_12_34 : Matching (Fin 6) :=
  mkFin6Matching (fun | 0 => 5 | 5 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3)
    (fun x => by fin_cases x <;> rfl)

private theorem sep6_isActive_iff (p : GraphProfile sep6Graph) {u v : Fin 6} (huv : sep6Graph.Adj u v) :
    SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(u, v) ↔
      p.rank u v + 2 ≤ sep6Graph.degree u + 1 ∧ p.rank v u + 2 ≤ sep6Graph.degree v + 1 := by
  constructor
  · intro h; exact ⟨(isActiveEdge_symm h).2.1, (isActiveEdge_symm h).2.2⟩
  · intro h; exact ⟨u, v, rfl, huv, h.1, h.2⟩

/-- Case 3 (`p.rank 1 2 ≤ 2`, WLOG): when no edge incident to `{0, 1, 2}` is mutually top-2 and
all three triangle edges `{0, 1}, {0, 2}, {1, 2}` are active, one of the four explicit matchings
`m01_34`, `m03_12`, `m04_12`, `m05_12_34` is all-active and 2-stable. -/
private theorem sep6_case3_of_rk12 (p : GraphProfile sep6Graph)
    (hnoLock : ∀ u v : Fin 6, sep6Graph.Adj u v → (u = 0 ∨ u = 1 ∨ u = 2) →
      ¬ (p.rank u v ≤ 2 ∧ p.rank v u ≤ 2))
    (hact01 : SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(0, 1))
    (hact02 : SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(0, 2))
    (hact12 : SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(1, 2))
    (hr12 : p.rank 1 2 ≤ 2) :
    ∃ μ : Matching (Fin 6),
      (∀ x, μ.val x ≠ x → SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(x, μ.val x)) ∧
      IsKStable sep6Graph p.rank 2 μ := by
  obtain ⟨hp01, _, _, hpout⟩ := sep6_pigeonhole p hnoLock
  obtain ⟨u3, hu3C, ha3, hr_u3, _, ho3⟩ := hpout 3 (Or.inl rfl)
  obtain ⟨u4, hu4C, ha4, hr_u4, _, ho4⟩ := hpout 4 (Or.inr (Or.inl rfl))
  obtain ⟨u5, hu5C, ha5, hr_u5, _, ho5⟩ := hpout 5 (Or.inr (Or.inr rfl))
  have ha01_r := (sep6_isActive_iff p (by decide)).mp hact01
  have ha02_r := (sep6_isActive_iff p (by decide)).mp hact02
  have ha12_r := (sep6_isActive_iff p (by decide)).mp hact12
  rw [sep6_deg_0, sep6_deg_1] at ha01_r
  rw [sep6_deg_0, sep6_deg_2] at ha02_r
  rw [sep6_deg_1, sep6_deg_2] at ha12_r
  have hr34 : p.rank 3 4 ≤ 2 := ho3 4 (by decide) (by rcases hu3C with rfl | rfl | rfl <;> decide)
  have hr43 : p.rank 4 3 ≤ 2 := ho4 3 (by decide) (by rcases hu4C with rfl | rfl | rfl <;> decide)
  have hact34 : SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(3, 4) :=
    (sep6_isActive_iff p (by decide)).mpr (by rw [sep6_deg_3, sep6_deg_4]; omega)
  have hr21_ge3 : 3 ≤ p.rank 2 1 := by
    have := hnoLock 1 2 (by decide) (Or.inr (Or.inl rfl)); omega
  have hr21_eq3 : p.rank 2 1 = 3 := by omega
  have hr20_le2 : p.rank 2 0 ≤ 2 := by
    by_contra h
    have hne : p.rank 2 0 ≠ p.rank 2 1 := fun heq =>
      (by decide : (0 : Fin 6) ≠ 1) (p.rank_inj 2 0 1 (by decide) (by decide) heq)
    omega
  have hr02_ge3 : 3 ≤ p.rank 0 2 := by
    have := hnoLock 0 2 (by decide) (Or.inl rfl); omega
  -- Helper: symmetric blocking-pair rejection helper (if `rank x (μ x) ≤ 2`, `x` never blocks).
  have hlock_l : ∀ (μ : Matching (Fin 6)) (x y : Fin 6), p.rank x (μ.val x) ≤ 2 →
      ¬ IsKBlockingPair sep6Graph p.rank 2 μ x y :=
    fun _ x y hle hb => by have := p.rank_pos x y hb.1; have := hb.2.2.1; omega
  have hlock_r : ∀ (μ : Matching (Fin 6)) (x y : Fin 6), p.rank y (μ.val y) ≤ 2 →
      ¬ IsKBlockingPair sep6Graph p.rank 2 μ x y :=
    fun _ x y hle hb => by have := p.rank_pos y x hb.1.symm; have := hb.2.2.2; omega
  -- Helper: if `x ∈ {0,1,2}` and `y` is adjacent with `rank x y ≤ 2`, then `rank y x ≥ 3`
  have hopp : ∀ {x y : Fin 6}, (x = 0 ∨ x = 1 ∨ x = 2) → sep6Graph.Adj x y →
      p.rank x y ≤ 2 → 3 ≤ p.rank y x :=
    fun {x y} hx hadj hle => by have := hnoLock x y hadj hx; omega
  -- Helper: if `μ.val w = w` (`w ∈ {3, 4, 5}`) and `rank w x ≥ 3`, then `(x, w)` and `(w, x)` cannot block!
  have hsing_w_r : ∀ {μ : Matching (Fin 6)} {x w : Fin 6}, (w = 3 ∨ w = 4 ∨ w = 5) →
      μ.val w = w → 3 ≤ p.rank w x → ¬ IsKBlockingPair sep6Graph p.rank 2 μ x w := by
    intro μ x w hw hfix hge hb
    have hd3 : sep6Graph.degree w = 3 := by rcases hw with rfl | rfl | rfl <;> decide
    have hs : p.rank w (μ.val w) = 4 := by rw [hfix, p.rank_self, hd3]
    have := hb.2.2.2; omega
  have hsing_w_l : ∀ {μ : Matching (Fin 6)} {x w : Fin 6}, (w = 3 ∨ w = 4 ∨ w = 5) →
      μ.val w = w → 3 ≤ p.rank w x → ¬ IsKBlockingPair sep6Graph p.rank 2 μ w x := by
    intro μ x w hw hfix hge hb
    have hd3 : sep6Graph.degree w = 3 := by rcases hw with rfl | rfl | rfl <;> decide
    have hs : p.rank w (μ.val w) = 4 := by rw [hfix, p.rank_self, hd3]
    have := hb.2.2.1; omega
  -- Helper: at `0` matched to `z` with `rank 0 z ≤ 4`, any `y` with `rank 0 y ≥ 3` cannot block with `0`!
  have h0_ge3_l : ∀ {μ : Matching (Fin 6)} {y : Fin 6}, p.rank 0 (μ.val 0) ≤ 4 →
      3 ≤ p.rank 0 y → ¬ IsKBlockingPair sep6Graph p.rank 2 μ 0 y :=
    fun hle hge hb => by have := hb.2.2.1; omega
  have h0_ge3_r : ∀ {μ : Matching (Fin 6)} {y : Fin 6}, p.rank 0 (μ.val 0) ≤ 4 →
      3 ≤ p.rank 0 y → ¬ IsKBlockingPair sep6Graph p.rank 2 μ y 0 :=
    fun hle hge hb => by have := hb.2.2.2; omega
  -- Helper: if `μ.val 2 = 1` and `w ∈ {3, 5}` is single (`μ.val w = w`), `(2, w)` and `(w, 2)` cannot block!
  have h2w_sing : ∀ {μ : Matching (Fin 6)} {w : Fin 6}, μ.val 2 = 1 → μ.val w = w →
      (w = 3 ∨ w = 5) → ¬ IsKBlockingPair sep6Graph p.rank 2 μ 2 w ∧
        ¬ IsKBlockingPair sep6Graph p.rank 2 μ w 2 := by
    intro μ w hμ2 hμw hw
    have hd3 : sep6Graph.degree w = 3 := by rcases hw with rfl | rfl <;> decide
    constructor
    · intro hb
      have h1 : p.rank 2 w ≤ 1 := by have := hb.2.2.1; rw [hμ2, hr21_eq3] at this; omega
      have h2 : 3 ≤ p.rank w 2 := hopp (Or.inr (Or.inr rfl)) hb.1 (by omega)
      have h3 : p.rank w (μ.val w) = 4 := by rw [hμw, p.rank_self, hd3]
      have := hb.2.2.2; omega
    · intro hb
      have h1 : p.rank 2 w ≤ 1 := by have := hb.2.2.2; rw [hμ2, hr21_eq3] at this; omega
      have h2 : 3 ≤ p.rank w 2 := hopp (Or.inr (Or.inr rfl)) hb.1.symm (by omega)
      have h3 : p.rank w (μ.val w) = 4 := by rw [hμw, p.rank_self, hd3]
      have := hb.2.2.1; omega
  by_cases hr01 : p.rank 0 1 ≤ 2
  · -- Subcase 3b: `0 → 1 → 2 → 0`
    have h0_split : (3 ≤ p.rank 0 3 ∧ p.rank 0 3 ≤ 4) ∨
        (3 ≤ p.rank 0 4 ∧ p.rank 0 4 ≤ 4) ∨ (3 ≤ p.rank 0 5 ∧ p.rank 0 5 ≤ 4) := by
      have p3 := p.rank_pos 0 3 (by decide); have l3 := sep6_deg_0 ▸ p.rank_le 0 3 (by decide)
      have p4 := p.rank_pos 0 4 (by decide); have l4 := sep6_deg_0 ▸ p.rank_le 0 4 (by decide)
      have p5 := p.rank_pos 0 5 (by decide); have l5 := sep6_deg_0 ▸ p.rank_le 0 5 (by decide)
      have n34 : p.rank 0 3 ≠ p.rank 0 4 := fun h => (by decide : (3 : Fin 6) ≠ 4) (p.rank_inj 0 3 4 (by decide) (by decide) h)
      have n35 : p.rank 0 3 ≠ p.rank 0 5 := fun h => (by decide : (3 : Fin 6) ≠ 5) (p.rank_inj 0 3 5 (by decide) (by decide) h)
      have n45 : p.rank 0 4 ≠ p.rank 0 5 := fun h => (by decide : (4 : Fin 6) ≠ 5) (p.rank_inj 0 4 5 (by decide) (by decide) h)
      have n13 : p.rank 0 1 ≠ p.rank 0 3 := fun h => (by decide : (1 : Fin 6) ≠ 3) (p.rank_inj 0 1 3 (by decide) (by decide) h)
      have n14 : p.rank 0 1 ≠ p.rank 0 4 := fun h => (by decide : (1 : Fin 6) ≠ 4) (p.rank_inj 0 1 4 (by decide) (by decide) h)
      have n15 : p.rank 0 1 ≠ p.rank 0 5 := fun h => (by decide : (1 : Fin 6) ≠ 5) (p.rank_inj 0 1 5 (by decide) (by decide) h)
      have p1 := p.rank_pos 0 1 (by decide)
      omega
    -- Helper: for `w ∈ {3, 4, 5}`, if `μ.val 0 = w` (`rank 0 w ≤ 4`) and `w' ∈ {3, 4, 5}` is single (`μ.val w' = w'`),
    -- then `(0, w')` and `(w', 0)` cannot block! (Either `rank 0 w' ≤ 2` so `rank w' 0 ≥ 3`, OR `rank 0 w' ≥ 3`!)
    have h0w'_sing : ∀ {μ : Matching (Fin 6)} {w' : Fin 6}, p.rank 0 (μ.val 0) ≤ 4 →
        (w' = 3 ∨ w' = 4 ∨ w' = 5) → μ.val w' = w' →
        ¬ IsKBlockingPair sep6Graph p.rank 2 μ 0 w' ∧ ¬ IsKBlockingPair sep6Graph p.rank 2 μ w' 0 := by
      intro μ w' h0le hw' hfix
      have hadj : sep6Graph.Adj 0 w' := by rcases hw' with rfl | rfl | rfl <;> decide
      by_cases hle2 : p.rank 0 w' ≤ 2
      · have h3 := hopp (Or.inl rfl) hadj hle2
        exact ⟨hsing_w_r hw' hfix h3, hsing_w_l hw' hfix h3⟩
      · exact ⟨h0_ge3_l h0le (by omega), h0_ge3_r h0le (by omega)⟩
    rcases h0_split with ⟨h03_ge, h03_le⟩ | ⟨h04_ge, h04_le⟩ | ⟨h05_ge, h05_le⟩
    · -- Match `m03_12`
      have hr30 : p.rank 3 0 ≤ 2 := ho3 0 (by decide) (fun heq => by rw [← heq] at hr_u3; omega)
      have hact03 : SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(0, 3) :=
        (sep6_isActive_iff p (by decide)).mpr (by rw [sep6_deg_0, sep6_deg_3]; omega)
      refine ⟨m03_12, fun x hx => ?_, ⟨fun x => by fin_cases x <;> decide, fun u v hb => ?_⟩⟩
      · fin_cases x
        · exact hact03
        · exact hact12
        · change SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(2, 1)
          rw [Sym2.eq_swap]; exact hact12
        · change SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(3, 0)
          rw [Sym2.eq_swap]; exact hact03
        · exact absurd rfl hx
        · exact absurd rfl hx
      · fin_cases u
        · fin_cases v
          · exact absurd hb.1 (by decide)
          · exact hlock_r m03_12 0 1 hr12 hb
          · exact h0_ge3_l h03_le hr02_ge3 hb
          · exact absurd rfl hb.2.1
          · exact (h0w'_sing h03_le (Or.inr (Or.inl rfl)) rfl).1 hb
          · exact (h0w'_sing h03_le (Or.inr (Or.inr rfl)) rfl).1 hb
        · exact hlock_l m03_12 1 v hr12 hb
        · fin_cases v
          · exact h0_ge3_r h03_le hr02_ge3 hb
          · exact absurd rfl hb.2.1
          · exact absurd hb.1 (by decide)
          · exact hlock_r m03_12 2 3 hr30 hb
          · exact absurd hb.1 (by decide)
          · exact (h2w_sing rfl rfl (Or.inr rfl)).1 hb
        · exact hlock_l m03_12 3 v hr30 hb
        · fin_cases v
          · exact (h0w'_sing h03_le (Or.inr (Or.inl rfl)) rfl).2 hb
          · exact hlock_r m03_12 4 1 hr12 hb
          · exact absurd hb.1 (by decide)
          · exact hlock_r m03_12 4 3 hr30 hb
          · exact absurd hb.1 (by decide)
          · exact absurd hb.1 (by decide)
        · fin_cases v
          · exact (h0w'_sing h03_le (Or.inr (Or.inr rfl)) rfl).2 hb
          · exact hlock_r m03_12 5 1 hr12 hb
          · exact (h2w_sing rfl rfl (Or.inr rfl)).2 hb
          · exact absurd hb.1 (by decide)
          · exact absurd hb.1 (by decide)
          · exact absurd hb.1 (by decide)
    · -- Match `m04_12`
      have hr40 : p.rank 4 0 ≤ 2 := ho4 0 (by decide) (fun heq => by rw [← heq] at hr_u4; omega)
      have hact04 : SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(0, 4) :=
        (sep6_isActive_iff p (by decide)).mpr (by rw [sep6_deg_0, sep6_deg_4]; omega)
      refine ⟨m04_12, fun x hx => ?_, ⟨fun x => by fin_cases x <;> decide, fun u v hb => ?_⟩⟩
      · fin_cases x
        · exact hact04
        · exact hact12
        · change SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(2, 1)
          rw [Sym2.eq_swap]; exact hact12
        · exact absurd rfl hx
        · change SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(4, 0)
          rw [Sym2.eq_swap]; exact hact04
        · exact absurd rfl hx
      · fin_cases u
        · fin_cases v
          · exact absurd hb.1 (by decide)
          · exact hlock_r m04_12 0 1 hr12 hb
          · exact h0_ge3_l h04_le hr02_ge3 hb
          · exact (h0w'_sing h04_le (Or.inl rfl) rfl).1 hb
          · exact absurd rfl hb.2.1
          · exact (h0w'_sing h04_le (Or.inr (Or.inr rfl)) rfl).1 hb
        · exact hlock_l m04_12 1 v hr12 hb
        · fin_cases v
          · exact h0_ge3_r h04_le hr02_ge3 hb
          · exact absurd rfl hb.2.1
          · exact absurd hb.1 (by decide)
          · exact (h2w_sing rfl rfl (Or.inl rfl)).1 hb
          · exact absurd hb.1 (by decide)
          · exact (h2w_sing rfl rfl (Or.inr rfl)).1 hb
        · fin_cases v
          · exact (h0w'_sing h04_le (Or.inl rfl) rfl).2 hb
          · exact absurd hb.1 (by decide)
          · exact (h2w_sing rfl rfl (Or.inl rfl)).2 hb
          · exact absurd hb.1 (by decide)
          · exact hlock_r m04_12 3 4 hr40 hb
          · exact absurd hb.1 (by decide)
        · exact hlock_l m04_12 4 v hr40 hb
        · fin_cases v
          · exact (h0w'_sing h04_le (Or.inr (Or.inr rfl)) rfl).2 hb
          · exact hlock_r m04_12 5 1 hr12 hb
          · exact (h2w_sing rfl rfl (Or.inr rfl)).2 hb
          · exact absurd hb.1 (by decide)
          · exact absurd hb.1 (by decide)
          · exact absurd hb.1 (by decide)
    · -- Match `m05_12_34`
      have hr50 : p.rank 5 0 ≤ 2 := ho5 0 (by decide) (fun heq => by rw [← heq] at hr_u5; omega)
      have hact05 : SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(0, 5) :=
        (sep6_isActive_iff p (by decide)).mpr (by rw [sep6_deg_0, sep6_deg_5]; omega)
      refine ⟨m05_12_34, fun x hx => ?_, ⟨fun x => by fin_cases x <;> decide, fun u v hb => ?_⟩⟩
      · fin_cases x
        · exact hact05
        · exact hact12
        · change SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(2, 1)
          rw [Sym2.eq_swap]; exact hact12
        · exact hact34
        · change SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(4, 3)
          rw [Sym2.eq_swap]; exact hact34
        · change SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(5, 0)
          rw [Sym2.eq_swap]; exact hact05
      · fin_cases u
        · fin_cases v
          · exact absurd hb.1 (by decide)
          · exact hlock_r m05_12_34 0 1 hr12 hb
          · exact h0_ge3_l h05_le hr02_ge3 hb
          · exact hlock_r m05_12_34 0 3 hr34 hb
          · exact hlock_r m05_12_34 0 4 hr43 hb
          · exact absurd rfl hb.2.1
        · exact hlock_l m05_12_34 1 v hr12 hb
        · fin_cases v
          · exact h0_ge3_r h05_le hr02_ge3 hb
          · exact absurd rfl hb.2.1
          · exact absurd hb.1 (by decide)
          · exact hlock_r m05_12_34 2 3 hr34 hb
          · exact absurd hb.1 (by decide)
          · exact hlock_r m05_12_34 2 5 hr50 hb
        · exact hlock_l m05_12_34 3 v hr34 hb
        · exact hlock_l m05_12_34 4 v hr43 hb
        · exact hlock_l m05_12_34 5 v hr50 hb
  · -- Subcase 3a: `3 ≤ p.rank 0 1` -> `m01_34` ALWAYS works!
    have hr10 : p.rank 1 0 ≤ 2 := hp01.resolve_left hr01
    have h01_le4 : p.rank 0 1 ≤ 4 := by omega
    have h25_no : ¬ IsKBlockingPair sep6Graph p.rank 2 m01_34 2 5 ∧
        ¬ IsKBlockingPair sep6Graph p.rank 2 m01_34 5 2 := by
      by_cases hr25 : p.rank 2 5 ≤ 2
      · have h52 := hopp (Or.inr (Or.inr rfl)) (by decide) hr25
        exact ⟨hsing_w_r (Or.inr (Or.inr rfl)) rfl h52, hsing_w_l (Or.inr (Or.inr rfl)) rfl h52⟩
      · have hr23_le2 : p.rank 2 3 ≤ 2 := by
          by_contra h23
          have hu3_eq0 : u3 = 0 := by
            rcases hu3C with rfl | rfl | rfl
            · rfl
            · exact absurd ha3 (by decide)
            · exact absurd hr_u3 h23
          have hu4_eq0 : u4 = 0 := by
            rcases hu4C with rfl | rfl | rfl
            · rfl
            · exfalso
              have p0 := p.rank_pos 1 0 (by decide); have p2 := p.rank_pos 1 2 (by decide)
              have p4 := p.rank_pos 1 4 (by decide)
              have n02 : p.rank 1 0 ≠ p.rank 1 2 := fun h => (by decide : (0 : Fin 6) ≠ 2) (p.rank_inj 1 0 2 (by decide) (by decide) h)
              have n04 : p.rank 1 0 ≠ p.rank 1 4 := fun h => (by decide : (0 : Fin 6) ≠ 4) (p.rank_inj 1 0 4 (by decide) (by decide) h)
              have n24 : p.rank 1 2 ≠ p.rank 1 4 := fun h => (by decide : (2 : Fin 6) ≠ 4) (p.rank_inj 1 2 4 (by decide) (by decide) h)
              omega
            · exact absurd ha4 (by decide)
          rcases hu5C with rfl | rfl | rfl
          · have p3 := p.rank_pos 0 3 (by decide); have p4 := p.rank_pos 0 4 (by decide)
            have p5 := p.rank_pos 0 5 (by decide)
            have n34 : p.rank 0 3 ≠ p.rank 0 4 := fun h => (by decide : (3 : Fin 6) ≠ 4) (p.rank_inj 0 3 4 (by decide) (by decide) h)
            have n35 : p.rank 0 3 ≠ p.rank 0 5 := fun h => (by decide : (3 : Fin 6) ≠ 5) (p.rank_inj 0 3 5 (by decide) (by decide) h)
            have n45 : p.rank 0 4 ≠ p.rank 0 5 := fun h => (by decide : (4 : Fin 6) ≠ 5) (p.rank_inj 0 4 5 (by decide) (by decide) h)
            rw [hu3_eq0] at hr_u3; rw [hu4_eq0] at hr_u4; omega
          · have p0 := p.rank_pos 1 0 (by decide); have p2 := p.rank_pos 1 2 (by decide)
            have p5 := p.rank_pos 1 5 (by decide)
            have n02 : p.rank 1 0 ≠ p.rank 1 2 := fun h => (by decide : (0 : Fin 6) ≠ 2) (p.rank_inj 1 0 2 (by decide) (by decide) h)
            have n05 : p.rank 1 0 ≠ p.rank 1 5 := fun h => (by decide : (0 : Fin 6) ≠ 5) (p.rank_inj 1 0 5 (by decide) (by decide) h)
            have n25 : p.rank 1 2 ≠ p.rank 1 5 := fun h => (by decide : (2 : Fin 6) ≠ 5) (p.rank_inj 1 2 5 (by decide) (by decide) h)
            omega
          · exact absurd hr_u5 hr25
        have hr25_eq4 : p.rank 2 5 = 4 := by
          have l5 := sep6_deg_2 ▸ p.rank_le 2 5 (by decide)
          have n15 : p.rank 2 1 ≠ p.rank 2 5 := fun h => (by decide : (1 : Fin 6) ≠ 5) (p.rank_inj 2 1 5 (by decide) (by decide) h)
          omega
        constructor
        · intro hb
          have h22 : p.rank 2 (m01_34.val 2) = 5 := by
            change p.rank 2 2 = 5; rw [p.rank_self, sep6_deg_2]
          have := hb.2.2.1; omega
        · intro hb
          have h22 : p.rank 2 (m01_34.val 2) = 5 := by
            change p.rank 2 2 = 5; rw [p.rank_self, sep6_deg_2]
          have := hb.2.2.2; omega
    have h05_no : ¬ IsKBlockingPair sep6Graph p.rank 2 m01_34 0 5 ∧
        ¬ IsKBlockingPair sep6Graph p.rank 2 m01_34 5 0 := by
      by_cases hle2 : p.rank 0 5 ≤ 2
      · have h50 := hopp (Or.inl rfl) (by decide) hle2
        exact ⟨hsing_w_r (Or.inr (Or.inr rfl)) rfl h50, hsing_w_l (Or.inr (Or.inr rfl)) rfl h50⟩
      · exact ⟨h0_ge3_l h01_le4 (by omega), h0_ge3_r h01_le4 (by omega)⟩
    refine ⟨m01_34, fun x hx => ?_, ⟨fun x => by fin_cases x <;> decide, fun u v hb => ?_⟩⟩
    · fin_cases x
      · exact hact01
      · change SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(1, 0)
        rw [Sym2.eq_swap]; exact hact01
      · exact absurd rfl hx
      · exact hact34
      · change SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(4, 3)
        rw [Sym2.eq_swap]; exact hact34
      · exact absurd rfl hx
    · fin_cases u
      · fin_cases v
        · exact absurd hb.1 (by decide)
        · exact absurd rfl hb.2.1
        · exact h0_ge3_l h01_le4 hr02_ge3 hb
        · exact hlock_r m01_34 0 3 hr34 hb
        · exact hlock_r m01_34 0 4 hr43 hb
        · exact h05_no.1 hb
      · exact hlock_l m01_34 1 v hr10 hb
      · fin_cases v
        · exact h0_ge3_r h01_le4 hr02_ge3 hb
        · exact hlock_r m01_34 2 1 hr10 hb
        · exact absurd hb.1 (by decide)
        · exact hlock_r m01_34 2 3 hr34 hb
        · exact absurd hb.1 (by decide)
        · exact h25_no.1 hb
      · exact hlock_l m01_34 3 v hr34 hb
      · exact hlock_l m01_34 4 v hr43 hb
      · fin_cases v
        · exact h05_no.2 hb
        · exact hlock_r m01_34 5 1 hr10 hb
        · exact h25_no.2 hb
        · exact absurd hb.1 (by decide)
        · exact absurd hb.1 (by decide)
        · exact absurd hb.1 (by decide)

/-- **Theorem 12a (`WeakEmptyConvBound sep6Graph 2`)**:
From `emptyMatching`, EVERY strict preference profile on `sep6Graph` reaches a `2`-stable matching.
Proof splits into 3 conceptual cases:
1. Some edge incident to `{0, 1, 2}` is mutually top-2 (`rank ≤ 2` on both ends) → 1 step from
   `emptyMatching` locks it, making the remaining unlocked `H_2` bipartite, then apply
   `kReachable_stable_of_monochromatic_low_deg`.
2. Some edge inside `{0, 1, 2}` is inactive → active edges in `{0, 1, 2}` form a bipartite subgraph,
   apply `kReachable_stable_of_monochromatic_low_deg` directly from `emptyMatching`.
3. Otherwise, by the `sep6Swap = (1 ↔ 2)(3 ↔ 4)` automorphism WLOG `rank 1 2 ≤ 2`, and
   `sep6_case3_of_rk12` exhibits an all-active 2-stable matching, reachable from `emptyMatching`
   in disjoint-edge steps via `kReachable_from_empty_of_all_active`. -/
theorem weakEmptyConvBound_sep6Graph_two : WeakEmptyConvBound sep6Graph 2 := by
  classical
  intro p
  -- Case 1: some edge `{u, v}` incident to `{0, 1, 2}` is mutually top-2
  by_cases hLock : ∃ u v : Fin 6, sep6Graph.Adj u v ∧ (u = 0 ∨ u = 1 ∨ u = 2) ∧
      p.rank u v ≤ 2 ∧ p.rank v u ≤ 2
  · obtain ⟨u, v, huv, huC, hru, hrv⟩ := hLock
    have hdu : 3 ≤ sep6Graph.degree u := by fin_cases u <;> decide
    have hdv : 3 ≤ sep6Graph.degree v := by fin_cases v <;> decide
    have hb0 : IsKBlockingPair sep6Graph p.rank 2 (emptyMatching (Fin 6)) u v := by
      refine ⟨huv, sep6Graph.ne_of_adj huv, ?_, ?_⟩
      · change p.rank u v + 2 ≤ p.rank u u; rw [p.rank_self]; omega
      · change p.rank v u + 2 ≤ p.rank v v; rw [p.rank_self]; omega
    let μ₁ := blockingMove (emptyMatching (Fin 6)) (sep6Graph.ne_of_adj huv) hb0.2.1
    have hstep0 : KBlockingStep sep6Graph p.rank 2 (emptyMatching (Fin 6)) μ₁ :=
      ⟨fun _ => Or.inl rfl, u, v, hb0, rfl⟩
    have hacc₁ : IsAcceptable sep6Graph μ₁ :=
      blockingMove_isAcceptable (fun _ => Or.inl rfl) huv hb0.2.1
    have hu_lock : u ∈ lockedVerts sep6Graph p.rank 2 μ₁ := by
      simp only [lockedVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [blockingMove_apply_left]
      exact ⟨(sep6Graph.ne_of_adj huv).symm, hru, hrv⟩
    -- Color the remaining two vertices of `{0, 1, 2} \ {u}` with opposite colors (`true` / `false`)
    let c : Fin 6 → Bool := fun x =>
      if u = 0 then (x == 1) else if u = 1 then (x == 0) else (x == 0)
    obtain ⟨μ', hreach', hstab'⟩ :=
      kReachable_stable_of_monochromatic_low_deg p (k := 2) (by omega) c hacc₁ fun x y hxL hyL hact hceq => by
        have hxu : x ≠ u := fun h => hxL (h ▸ hu_lock)
        have hyu : y ≠ u := fun h => hyL (h ▸ hu_lock)
        have hxy : x ≠ y := sep6Graph.ne_of_adj (isActiveEdge_symm hact).1
        have hdx : sep6Graph.degree x < 6 := by have := sep6_deg_le_5 x; omega
        have hdy : sep6Graph.degree y < 6 := by have := sep6_deg_le_5 y; omega
        by_cases hx3 : sep6Graph.degree x < 4
        · exact Or.inl ⟨hx3, hdy⟩
        · by_cases hy3 : sep6Graph.degree y < 4
          · exact Or.inr ⟨hy3, hdx⟩
          · exfalso
            have hxC : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp_all [sep6_deg_3, sep6_deg_4, sep6_deg_5]
            have hyC : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp_all [sep6_deg_3, sep6_deg_4, sep6_deg_5]
            rcases huC with rfl | rfl | rfl <;>
              rcases hxC with rfl | rfl | rfl <;>
              rcases hyC with rfl | rfl | rfl <;>
              simp [c] at hceq hxu hyu hxy
    exact ⟨μ', Relation.ReflTransGen.head hstep0 hreach', hstab'⟩
  · have hnoLock : ∀ u v : Fin 6, sep6Graph.Adj u v → (u = 0 ∨ u = 1 ∨ u = 2) →
        ¬ (p.rank u v ≤ 2 ∧ p.rank v u ≤ 2) :=
      fun u v huv hu ⟨h1, h2⟩ => hLock ⟨u, v, huv, hu, h1, h2⟩
    -- Case 2: some edge inside `{0, 1, 2}` is inactive
    by_cases hAllAct : SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(0, 1) ∧
        SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(0, 2) ∧
        SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(1, 2)
    · -- Case 3: WLOG `p.rank 1 2 ≤ 2` via `sep6Swap`
      obtain ⟨hact01, hact02, hact12⟩ := hAllAct
      have hp12 : p.rank 1 2 ≤ 2 ∨ p.rank 2 1 ≤ 2 := (sep6_pigeonhole p hnoLock).2.2.1
      rcases hp12 with hr12 | hr21
      · obtain ⟨μ, hall, hstab⟩ := sep6_case3_of_rk12 p hnoLock hact01 hact02 hact12 hr12
        exact ⟨μ, kReachable_from_empty_of_all_active p hall, hstab⟩
      · let p' := sep6Pullback p
        have hLock' : ∀ u v : Fin 6, sep6Graph.Adj u v → (u = 0 ∨ u = 1 ∨ u = 2) →
            ¬ (p'.rank u v ≤ 2 ∧ p'.rank v u ≤ 2) := by
          intro u v huv huC
          refine hnoLock (sep6Swap u) (sep6Swap v) (sep6Swap_adj.mpr huv) ?_
          rcases huC with rfl | rfl | rfl <;> simp [sep6Swap]
        have hact01' : SingleInstance.IsActiveEdge sep6Graph p'.rank (fun _ => 2) s(0, 1) := by
          rw [sep6_isActive_iff p' (by decide)]
          have h := (sep6_isActive_iff p (by decide)).mp hact02
          simpa [p', sep6Pullback, sep6Swap, sep6_deg_0, sep6_deg_1, sep6_deg_2] using h
        have hact02' : SingleInstance.IsActiveEdge sep6Graph p'.rank (fun _ => 2) s(0, 2) := by
          rw [sep6_isActive_iff p' (by decide)]
          have h := (sep6_isActive_iff p (by decide)).mp hact01
          simpa [p', sep6Pullback, sep6Swap, sep6_deg_0, sep6_deg_1, sep6_deg_2] using h
        have hact12' : SingleInstance.IsActiveEdge sep6Graph p'.rank (fun _ => 2) s(1, 2) := by
          rw [sep6_isActive_iff p' (by decide)]
          have h := (sep6_isActive_iff p (by decide)).mp hact12
          simpa [p', sep6Pullback, sep6Swap, sep6_deg_1, sep6_deg_2] using And.intro h.2 h.1
        have hr12' : p'.rank 1 2 ≤ 2 := hr21
        obtain ⟨μ', hall', hstab'⟩ := sep6_case3_of_rk12 p' hLock' hact01' hact02' hact12' hr12'
        let μ := sep6ConjMatching μ'
        have hall : ∀ x, μ.val x ≠ x → SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(x, μ.val x) := by
          intro x hx
          have hx' : μ'.val (sep6Swap x) ≠ sep6Swap x := fun h => hx (by
            change sep6Swap (μ'.val (sep6Swap x)) = x; rw [h, sep6Swap_invol])
          obtain ⟨hadj', hr1', hr2'⟩ := isActiveEdge_symm (hall' (sep6Swap x) hx')
          refine ⟨x, μ.val x, rfl, ?_, ?_, ?_⟩
          · have h := sep6Swap_adj.mpr hadj'
            rw [sep6Swap_invol x] at h; exact h
          · change p.rank (sep6Swap (sep6Swap x)) (sep6Swap (μ'.val (sep6Swap x))) + 2 ≤
              sep6Graph.degree (sep6Swap x) + 1 at hr1'
            rw [sep6Swap_invol x, sep6Swap_deg x] at hr1'; exact hr1'
          · change p.rank (sep6Swap (μ'.val (sep6Swap x))) (sep6Swap (sep6Swap x)) + 2 ≤
              sep6Graph.degree (μ'.val (sep6Swap x)) + 1 at hr2'
            rw [sep6Swap_invol x, ← sep6Swap_deg (μ'.val (sep6Swap x))] at hr2'; exact hr2'
        have hstab : IsKStable sep6Graph p.rank 2 μ := by
          refine ⟨fun x => ?_, fun u v hb => ?_⟩
          · rcases hstab'.1 (sep6Swap x) with h | h
            · left; change sep6Swap (μ'.val (sep6Swap x)) = x; rw [h, sep6Swap_invol]
            · right; change sep6Graph.Adj x (sep6Swap (μ'.val (sep6Swap x)))
              have := sep6Swap_adj.mpr h; rwa [sep6Swap_invol] at this
          · refine hstab'.2 (sep6Swap u) (sep6Swap v) ⟨sep6Swap_adj.mpr hb.1, ?_, ?_, ?_⟩
            · intro heq; apply hb.2.1
              change sep6Swap (μ'.val (sep6Swap u)) = v; rw [heq, sep6Swap_invol]
            · change p.rank (sep6Swap (sep6Swap u)) (sep6Swap (sep6Swap v)) + 2 ≤
                p.rank (sep6Swap (sep6Swap u)) (sep6Swap (μ'.val (sep6Swap u)))
              rw [sep6Swap_invol u, sep6Swap_invol v]; exact hb.2.2.1
            · change p.rank (sep6Swap (sep6Swap v)) (sep6Swap (sep6Swap u)) + 2 ≤
                p.rank (sep6Swap (sep6Swap v)) (sep6Swap (μ'.val (sep6Swap v)))
              rw [sep6Swap_invol u, sep6Swap_invol v]; exact hb.2.2.2
        exact ⟨μ, kReachable_from_empty_of_all_active p hall, hstab⟩
    · -- Case 2: at least one triangle edge is inactive -> color its endpoints the same, third opposite!
      have hInact : ¬ SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(0, 1) ∨
          ¬ SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(0, 2) ∨
          ¬ SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(1, 2) := by
        tauto
      -- Pick a 2-coloring `c` whose ONLY monochromatic edge inside `{0, 1, 2}` is the inactive one
      have hex_c : ∃ c : Fin 6 → Bool, ∀ x y : Fin 6,
          SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(x, y) → c x = c y →
          (sep6Graph.degree x < 4 ∧ sep6Graph.degree y < 6) ∨
          (sep6Graph.degree y < 4 ∧ sep6Graph.degree x < 6) := by
        have mkCol : ∀ (a b : Fin 6), a ≠ b → (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) →
            ¬ SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(a, b) →
            ∃ c : Fin 6 → Bool, ∀ x y : Fin 6,
              SingleInstance.IsActiveEdge sep6Graph p.rank (fun _ => 2) s(x, y) → c x = c y →
              (sep6Graph.degree x < 4 ∧ sep6Graph.degree y < 6) ∨
              (sep6Graph.degree y < 4 ∧ sep6Graph.degree x < 6) := by
          intro a b hab haC hbC hna
          refine ⟨fun x => (x == a) || (x == b), fun x y hact hceq => ?_⟩
          have hxy : x ≠ y := sep6Graph.ne_of_adj (isActiveEdge_symm hact).1
          have hdx : sep6Graph.degree x < 6 := by have := sep6_deg_le_5 x; omega
          have hdy : sep6Graph.degree y < 6 := by have := sep6_deg_le_5 y; omega
          by_cases hx3 : sep6Graph.degree x < 4
          · exact Or.inl ⟨hx3, hdy⟩
          · by_cases hy3 : sep6Graph.degree y < 4
            · exact Or.inr ⟨hy3, hdx⟩
            · exfalso
              have hxC : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp_all [sep6_deg_3, sep6_deg_4, sep6_deg_5]
              have hyC : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp_all [sep6_deg_3, sep6_deg_4, sep6_deg_5]
              rcases haC with rfl | rfl | rfl <;>
                rcases hbC with rfl | rfl | rfl <;>
                rcases hxC with rfl | rfl | rfl <;>
                rcases hyC with rfl | rfl | rfl
              all_goals first
                | exact hab rfl
                | exact hxy rfl
                | exact hna hact
                | exact hna (by rwa [Sym2.eq_swap])
                | (simp at hceq)
        rcases hInact with h | h | h
        · exact mkCol 0 1 (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) h
        · exact mkCol 0 2 (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl)) h
        · exact mkCol 1 2 (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h
      obtain ⟨c, hc⟩ := hex_c
      exact kReachable_stable_of_monochromatic_low_deg p (k := 2) (by omega) c
        (fun _ => Or.inl rfl) fun u v _ _ hact hceq => hc u v hact hceq

/-- **Theorem 12b (Exact Thresholds of `sep6Graph`)**:
`sep6Graph` has `weakEmptyConvergenceThreshold = 2` and `weakConvergenceThreshold = strongConvergenceThreshold = 3`. -/
theorem sep6Graph_thresholds :
    weakEmptyConvergenceThreshold sep6Graph = 2 ∧
    weakConvergenceThreshold sep6Graph = 3 ∧
    strongConvergenceThreshold sep6Graph = 3 := by
  classical
  have hwe : weakEmptyConvergenceThreshold sep6Graph = 2 := by
    unfold weakEmptyConvergenceThreshold
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, weakEmptyConvBound_sep6Graph_two⟩, fun m hm ⟨hmpos, hbound⟩ => ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    exact not_weakEmptyConvBound_sep6Graph_one hbound
  have hwa : weakConvergenceThreshold sep6Graph = 3 := by
    unfold weakConvergenceThreshold
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, weakConvBound_sep6Graph_three⟩, fun m hm ⟨hmpos, hbound⟩ => ?_⟩
    have hcases : m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl
    · exact not_weakEmptyConvBound_sep6Graph_one (fun p => (hbound p).toFromEmpty)
    · exact not_weakConvBound_sep6Graph_two hbound
  have hst : strongConvergenceThreshold sep6Graph = 3 := by
    unfold strongConvergenceThreshold
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, strongConvBound_sep6Graph_three⟩, fun m hm ⟨hmpos, hbound⟩ => ?_⟩
    have hcases : m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl
    · exact not_weakEmptyConvBound_sep6Graph_one (fun p => (hbound p).toWeak.toFromEmpty)
    · exact not_weakConvBound_sep6Graph_two (fun p => (hbound p).toWeak)
  exact ⟨hwe, hwa, hst⟩

/-- **Theorem 12c (Strict 6-Vertex Separation `weakEmptyConvergenceThreshold < weakConvergenceThreshold`)**:
There exists a 6-vertex graph whose weak-from-empty convergence threshold is strictly smaller
than its weak convergence threshold from arbitrary acceptable matchings. -/
theorem exists_six_vertex_weakEmpty_lt_weak :
    ∃ G : SimpleGraph (Fin 6), ∃ _ : DecidableRel G.Adj,
      weakEmptyConvergenceThreshold G < weakConvergenceThreshold G :=
  ⟨sep6Graph, inferInstance, by
    have ⟨h1, h2, _⟩ := sep6Graph_thresholds; omega⟩

end Sep6Graph

end Roommates.Convergence.WeakChar
