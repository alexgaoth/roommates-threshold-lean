import Convergence.Defs
import Convergence.StrongChar
import Convergence.WeakThresholds
import Convergence.SingleInstance
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Weak `k`-Convergence on General Graphs

This module records a sufficient condition for weak `k`-convergence on general finite simple
graphs, a sharpness family for its degree cutoff, and a minimal 6-vertex separation example:

1. **Theorem 9a (`vecWeakConverges_of_multiActive_bipartite`, `weakConvBound_of_multiActive_bipartite`,
   `weakConvergenceThreshold_le_bipThreshold`)**:
   Define the multi-active subgraph `M_k(G) := G.induce {v | k v + 1 ≤ G.degree v}`.
   Whenever `M_k(G)` is bipartite (admits a proper 2-coloring), **every** strict profile on `G`
   weakly `k`-converges from **every** acceptable matching (`VecWeakConverges G p.rank k`, hence
   `WeakConvBound G k` and `WeakEmptyConvBound G k`). Combined with the already-public inequalities
   `WeakThresholds.weakEmptyConvergenceThreshold_le_weak` and
   `WeakThresholds.weakConvergenceThreshold_le_strong`, this gives
   `weakEmptyConvergenceThreshold G ≤ weakConvergenceThreshold G ≤ min (strongConvergenceThreshold G) (bipThreshold G)`
   (where `weakConvergenceThreshold` is the least `k ≥ 1` via `Nat.find`; because weak convergence
   is non-monotone in `k`, convergence need not hold at every `k` between `weakConvergenceThreshold G`
   and `bipThreshold G`, though `WeakConvBound G k'` holds for all `k' ≥ bipThreshold G`).
   For strict profiles (`GraphProfile G`), scalar Theorem 9a is a short black-box corollary of
   Theorem 3 (`BipartiteWeak.weakConverges_of_isBipartite`) applied to the active-edge subgraph
   `G_act` (with modified diagonal ranks on inactive matched edges and strong induction on
   `|inactiveVerts|`); neither theorem strictly implies the other because Theorem 3 allows
   arbitrary `rank` while Theorem 9a requires strict `GraphProfile G` (failing if ties are allowed
   at degree-`k` vertices).
2. **Theorem 9b (Exact sharpness of the `k + 1` degree cutoff for every `k ≥ 2`)**:
   For every `k ≥ 2`, the explicit graph `sharpGraph k` (5-vertex core `C_4 + triangle` padded
   with degree-1 leaves to degrees `[3k, 3k, 2k, 2k, k + 1]`) has `H_k(G) = G[{v | 2k ≤ deg v}] = C_4`
   bipartite and even `G[{v | k + 2 ≤ deg v}] = C_4` bipartite, yet fails `WeakEmptyConvBound`
   (and `WeakConvBound`). This refutes the conjecture "`H_k(G)` bipartite implies `WeakConvBound G k`"
   and proves that `k + 1` in `M_k(G)` cannot be raised to `k + 2` for any `k ≥ 2`.
3. **Theorem 9c (6-vertex separation `graphThreshold G < weakEmptyConvergenceThreshold G`)**:
   On the 6-vertex, 9-edge graph `sunTriangleGraph` (`K_3` + 3 degree-2 ears, degrees `[4,4,4,2,2,2]`),
   `GraphBound G 2` holds (`graphBound_sunTriangleGraph_two`) while `WeakEmptyConvBound G 2` fails
   (`not_weakEmptyConvBound_sunTriangleGraph_two`), giving
   `graphThreshold = 2 < 3 = weakEmptyConvergenceThreshold = weakConvergenceThreshold = strongConvergenceThreshold`
   (`sunTriangleGraph_thresholds`, `exists_six_vertex_separation`), strictly smaller in vertex count
   than `K_7` from `WeakThresholds.lean`.
-/

namespace Roommates.Convergence.WeakGeneral

open Roommates
open Roommates.Convergence
open Roommates.Convergence.WeakThresholds
open Roommates.Convergence.SingleInstance

section ActiveColoring

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Any vertex `v` with `G.degree v ≤ k v` has at most one active incident edge under a strict
profile `p : GraphProfile G`. -/
theorem active_neighbor_unique_of_deg_le {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {v u₁ u₂ : α}
    (hdeg : G.degree v ≤ k v)
    (h1 : IsActiveEdge G p.rank k s(v, u₁)) (h2 : IsActiveEdge G p.rank k s(v, u₂)) :
    u₁ = u₂ := by
  obtain ⟨hadj1, hr1, _⟩ := isActiveEdge_symm h1
  obtain ⟨hadj2, hr2, _⟩ := isActiveEdge_symm h2
  have hp1 : 1 ≤ p.rank v u₁ := p.rank_pos v u₁ hadj1
  have hp2 : 1 ≤ p.rank v u₂ := p.rank_pos v u₂ hadj2
  have heq : p.rank v u₁ = p.rank v u₂ := by omega
  exact p.rank_inj v u₁ u₂ hadj1 hadj2 heq

omit [DecidableEq α] in
/-- If the multi-active subgraph `G.induce {v | k v + 1 ≤ G.degree v}` admits a proper 2-coloring,
then the entire active-edge relation `IsActiveEdge G p.rank k s(u, v)` admits a proper 2-coloring
`c : α → Bool`. -/
theorem exists_active_two_coloring {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ}
    (cM : {v : α // k v + 1 ≤ G.degree v} → Bool)
    (hcM : ∀ u v : {v : α // k v + 1 ≤ G.degree v}, G.Adj u.1 v.1 → cM u ≠ cM v) :
    ∃ c : α → Bool, ∀ u v : α, IsActiveEdge G p.rank k s(u, v) → c u ≠ c v := by
  classical
  let eFin : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let c : α → Bool := fun v =>
    if hv : k v + 1 ≤ G.degree v then
      cM ⟨v, hv⟩
    else if hM : ∃ u : α, IsActiveEdge G p.rank k s(v, u) ∧ k u + 1 ≤ G.degree u then
      let u := Classical.choose hM
      !(cM ⟨u, (Classical.choose_spec hM).2⟩)
    else if hL : ∃ u : α, IsActiveEdge G p.rank k s(v, u) then
      let u := Classical.choose hL
      decide ((eFin v).val < (eFin u).val)
    else
      false
  refine ⟨c, fun u v huv => ?_⟩
  have hvu : IsActiveEdge G p.rank k s(v, u) := by rwa [Sym2.eq_swap]
  have hadj : G.Adj u v := (isActiveEdge_symm huv).1
  have hne : u ≠ v := G.ne_of_adj hadj
  by_cases hu : k u + 1 ≤ G.degree u <;> by_cases hv : k v + 1 ≤ G.degree v
  · simp only [c, dif_pos hu, dif_pos hv]
    exact hcM ⟨u, hu⟩ ⟨v, hv⟩ hadj
  · have hdeg_v : G.degree v ≤ k v := by omega
    have hMv : ∃ w : α, IsActiveEdge G p.rank k s(v, w) ∧ k w + 1 ≤ G.degree w := ⟨u, hvu, hu⟩
    have hch_v : Classical.choose hMv = u :=
      active_neighbor_unique_of_deg_le p hdeg_v (Classical.choose_spec hMv).1 hvu
    simp only [c, dif_pos hu, dif_neg hv, dif_pos hMv]
    have hsub : (⟨Classical.choose hMv, (Classical.choose_spec hMv).2⟩ : {x // k x + 1 ≤ G.degree x}) =
        ⟨u, hu⟩ := Subtype.ext hch_v
    rw [hsub]
    cases cM ⟨u, hu⟩ <;> decide
  · have hdeg_u : G.degree u ≤ k u := by omega
    have hMu : ∃ w : α, IsActiveEdge G p.rank k s(u, w) ∧ k w + 1 ≤ G.degree w := ⟨v, huv, hv⟩
    have hch_u : Classical.choose hMu = v :=
      active_neighbor_unique_of_deg_le p hdeg_u (Classical.choose_spec hMu).1 huv
    simp only [c, dif_neg hu, dif_pos hMu, dif_pos hv]
    have hsub : (⟨Classical.choose hMu, (Classical.choose_spec hMu).2⟩ : {x // k x + 1 ≤ G.degree x}) =
        ⟨v, hv⟩ := Subtype.ext hch_u
    rw [hsub]
    cases cM ⟨v, hv⟩ <;> decide
  · have hdeg_u : G.degree u ≤ k u := by omega
    have hdeg_v : G.degree v ≤ k v := by omega
    have hMu_neg : ¬ ∃ w : α, IsActiveEdge G p.rank k s(u, w) ∧ k w + 1 ≤ G.degree w := by
      rintro ⟨w, hw, hkw⟩
      have hwu : w = v := active_neighbor_unique_of_deg_le p hdeg_u hw huv
      exact hv (hwu ▸ hkw)
    have hMv_neg : ¬ ∃ w : α, IsActiveEdge G p.rank k s(v, w) ∧ k w + 1 ≤ G.degree w := by
      rintro ⟨w, hw, hkw⟩
      have hwv : w = u := active_neighbor_unique_of_deg_le p hdeg_v hw hvu
      exact hu (hwv ▸ hkw)
    have hLu : ∃ w : α, IsActiveEdge G p.rank k s(u, w) := ⟨v, huv⟩
    have hLv : ∃ w : α, IsActiveEdge G p.rank k s(v, w) := ⟨u, hvu⟩
    have hch_u : Classical.choose hLu = v :=
      active_neighbor_unique_of_deg_le p hdeg_u (Classical.choose_spec hLu) huv
    have hch_v : Classical.choose hLv = u :=
      active_neighbor_unique_of_deg_le p hdeg_v (Classical.choose_spec hLv) hvu
    simp only [c, dif_neg hu, dif_neg hv, dif_neg hMu_neg, dif_neg hMv_neg, dif_pos hLu, dif_pos hLv,
      hch_u, hch_v]
    have hval_ne : (eFin u).val ≠ (eFin v).val := fun h => hne (eFin.injective (Fin.ext h))
    by_cases hlt : (eFin u).val < (eFin v).val
    · have hgt : ¬ (eFin v).val < (eFin u).val := by omega
      simp [hlt, hgt]
    · have hgt : (eFin v).val < (eFin u).val := by omega
      simp [hlt, hgt]

end ActiveColoring

section MultiActiveBipartite

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `μ` is vector-`k`-stable on `S`: acceptable, `S` closed under `μ`, no blocking pair in `S`. -/
private def IsVecKStableOn (G : SimpleGraph α) (rank : α → α → ℕ) (k : α → ℕ)
    (S : Finset α) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧
  (∀ x ∈ S, μ.val x ∈ S) ∧
  (∀ u ∈ S, ∀ v ∈ S, ¬ IsVecKBlockingPair G rank k μ u v)

/-- Number of vertices matched along an inactive edge in `μ`. -/
private noncomputable def inactiveVerts (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) (μ : Matching α) : Finset α :=
  open Classical in
  Finset.univ.filter fun x => μ.val x ≠ x ∧ ¬ IsActiveEdge G rank k s(x, μ.val x)

/-- Every vector-`k`-blocking step never creates inactive matched vertices, and strictly shrinks
`inactiveVerts` if either broken pair was inactive. -/
private theorem inactiveVerts_subset_of_step {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {μ μ₁ : Matching α}
    (hstep : VecKBlockingStep G p.rank k μ μ₁) :
    inactiveVerts G p.rank k μ₁ ⊆ inactiveVerts G p.rank k μ := by
  classical
  rcases hstep with ⟨hacc, i, j, hb, rfl⟩
  have hact_ij : IsActiveEdge G p.rank k s(i, j) := isActiveEdge_of_vecKBlockingPair p hacc hb
  have hij : i ≠ j := G.ne_of_adj hb.1
  intro x hx
  simp only [inactiveVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  by_cases hxi : x = i
  · subst hxi
    have hval : (blockingMove μ hij hb.2.1).val x = j := by
      change blockingMoveFun μ x j x = j; simp [blockingMoveFun]
    rw [hval] at hx
    exact absurd hact_ij hx.2
  by_cases hxj : x = j
  · subst hxj
    have hval : (blockingMove μ hij hb.2.1).val x = i := by
      change blockingMoveFun μ i x x = i; simp [blockingMoveFun, hij.symm]
    rw [hval] at hx
    exact absurd (by rwa [Sym2.eq_swap] : IsActiveEdge G p.rank k s(x, i)) hx.2
  by_cases hxm : x = μ.val i ∨ x = μ.val j
  · have hval : (blockingMove μ hij hb.2.1).val x = x := by
      change blockingMoveFun μ i j x = x
      rw [blockingMoveFun, if_neg hxi, if_neg hxj, if_pos hxm]
    exact absurd hval hx.1
  · have hval : (blockingMove μ hij hb.2.1).val x = μ.val x := by
      change blockingMoveFun μ i j x = μ.val x
      rw [blockingMoveFun, if_neg hxi, if_neg hxj, if_neg hxm]
    rw [hval] at hx
    exact hx

/-- Sum of current partner ranks over vertices of color `≠ col`. -/
private def oppRankSumVec (c : α → Bool) (col : Bool) (rank : α → α → ℕ) (μ : Matching α) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun z => c z ≠ col), rank b (μ.val b)

private theorem bool_eq_of_ne_of_ne {a b d : Bool} (h1 : a ≠ d) (h2 : b ≠ d) : a = b := by
  cases a <;> cases b <;> cases d <;> simp_all

/-- Core RVV step adapted to an active-edge 2-coloring: either `S` grows cleanly, or `a₁ = μ bstar`
is displaced along an active edge (`c a₁ = c x` and `oppRankSumVec` drops), OR `bstar`'s old edge
was inactive, strictly reducing `(inactiveVerts G p.rank k μ).card`! -/
private theorem rvv_one_step_active {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    {c : α → Bool} (hc : ∀ u v, IsActiveEdge G p.rank k s(u, v) → c u ≠ c v)
    {S : Finset α} {μ : Matching α} (hS : IsVecKStableOn G p.rank k S μ)
    {x : α} (hxS : x ∉ S)
    (hblk : ∃ b ∈ S, IsVecKBlockingPair G p.rank k μ x b) :
    ∃ μ₁ : Matching α, VecKBlockingStep G p.rank k μ μ₁ ∧
      ((inactiveVerts G p.rank k μ₁).card < (inactiveVerts G p.rank k μ).card ∨
        IsVecKStableOn G p.rank k (insert x S) μ₁ ∨
        ∃ a₁ ∈ S, μ₁.val a₁ = a₁ ∧ c a₁ = c x ∧
          IsVecKStableOn G p.rank k ((insert x S).erase a₁) μ₁ ∧
          (μ.val x = x → oppRankSumVec c (c x) p.rank μ₁ < oppRankSumVec c (c x) p.rank μ)) := by
  classical
  obtain ⟨hacc, hclosed, hstab⟩ := hS
  let B := S.filter (fun b => IsVecKBlockingPair G p.rank k μ x b)
  have hBne : B.Nonempty := by
    obtain ⟨b, hbS, hbb⟩ := hblk
    exact ⟨b, Finset.mem_filter.mpr ⟨hbS, hbb⟩⟩
  obtain ⟨bstar, hbstar_mem, hbstar_min⟩ := Finset.exists_min_image B (fun b => p.rank x b) hBne
  have hbstar_S : bstar ∈ S := (Finset.mem_filter.mp hbstar_mem).1
  have hbstar_blk : IsVecKBlockingPair G p.rank k μ x bstar := (Finset.mem_filter.mp hbstar_mem).2
  have hadj_xb : G.Adj x bstar := hbstar_blk.1
  have hneq_xb : μ.val x ≠ bstar := hbstar_blk.2.1
  have hxb_ne : x ≠ bstar := G.ne_of_adj hadj_xb
  have hact_xb : IsActiveEdge G p.rank k s(x, bstar) :=
    isActiveEdge_of_vecKBlockingPair p hacc hbstar_blk
  let μ₁ := blockingMove μ hxb_ne hneq_xb
  have hstep : VecKBlockingStep G p.rank k μ μ₁ := ⟨hacc, x, bstar, hbstar_blk, rfl⟩
  have hacc₁ : IsAcceptable G μ₁ := blockingMove_isAcceptable hacc hadj_xb hneq_xb
  have hμx_notS : μ.val x ∉ S := fun hm => hxS (by simpa [μ.2 x] using hclosed (μ.val x) hm)
  have hμ₁_x : μ₁.val x = bstar := by
    change blockingMoveFun μ x bstar x = bstar; simp [blockingMoveFun]
  have hμ₁_bstar : μ₁.val bstar = x := by
    change blockingMoveFun μ x bstar bstar = x; simp [blockingMoveFun, hxb_ne.symm]
  have hμ₁_other : ∀ {w : α}, w ∈ S → w ≠ bstar → w ≠ μ.val bstar → μ₁.val w = μ.val w := by
    intro w hwS hwb hwm
    have hwx : w ≠ x := fun h => hxS (h ▸ hwS)
    have hwmx : w ≠ μ.val x := fun h => hμx_notS (h ▸ hwS)
    change blockingMoveFun μ x bstar w = μ.val w
    rw [blockingMoveFun, if_neg hwx, if_neg hwb,
      if_neg (by rintro (h | h); exact hwmx h; exact hwm h)]
  have hstab_sub : ∀ {S₁ : Finset α}, S₁ ⊆ insert x S → x ∈ S₁ → bstar ∈ S₁ →
      (∀ w ∈ S₁, w ≠ x → w ≠ bstar → w ≠ μ.val bstar) →
      (∀ w ∈ S₁, μ₁.val w ∈ S₁) → IsVecKStableOn G p.rank k S₁ μ₁ := by
    intro S₁ hsub hx1 hb1 hno_old hcl1
    refine ⟨hacc₁, hcl1, fun u hu v hv huv => ?_⟩
    have hno_x_blk : ∀ {v' : α}, v' ∈ S₁ → ¬ IsVecKBlockingPair G p.rank k μ₁ x v' := by
      intro v' hv' hblk'
      have hv'_ne_x : v' ≠ x := (G.ne_of_adj hblk'.1).symm
      have hv'_S : v' ∈ S := (Finset.mem_insert.mp (hsub hv')).resolve_left hv'_ne_x
      have hv'_ne_b : v' ≠ bstar := fun h => hblk'.2.1 (by rw [hμ₁_x, h])
      have hv'_ne_mb : v' ≠ μ.val bstar := hno_old v' hv' hv'_ne_x hv'_ne_b
      have hμ₁_v' : μ₁.val v' = μ.val v' := hμ₁_other hv'_S hv'_ne_b hv'_ne_mb
      have hμx_ne_v' : μ.val x ≠ v' := fun h => hμx_notS (h ▸ hv'_S)
      have hxv_imp : p.rank x v' + k x ≤ p.rank x (μ.val x) := by
        have h1 := hblk'.2.2.1; rw [hμ₁_x] at h1
        have h2 := hbstar_blk.2.2.1; have := hk x; omega
      have hvx_imp : p.rank v' x + k v' ≤ p.rank v' (μ.val v') := by
        have h1 := hblk'.2.2.2; rwa [hμ₁_v'] at h1
      have hblk_old : IsVecKBlockingPair G p.rank k μ x v' := ⟨hblk'.1, hμx_ne_v', hxv_imp, hvx_imp⟩
      have hmin := hbstar_min v' (Finset.mem_filter.mpr ⟨hv'_S, hblk_old⟩)
      have h1 := hblk'.2.2.1; rw [hμ₁_x] at h1; have := hk x; omega
    by_cases hux : u = x
    · subst hux; exact hno_x_blk hv huv
    by_cases hvx : v = x
    · subst hvx
      have hsym : IsVecKBlockingPair G p.rank k μ₁ v u :=
        ⟨huv.1.symm, fun h => huv.2.1 (by rw [← h, μ₁.2]), huv.2.2.2, huv.2.2.1⟩
      exact hno_x_blk hu hsym
    have huS : u ∈ S := (Finset.mem_insert.mp (hsub hu)).resolve_left hux
    have hvS : v ∈ S := (Finset.mem_insert.mp (hsub hv)).resolve_left hvx
    have hle_u : p.rank u (μ₁.val u) ≤ p.rank u (μ.val u) := by
      by_cases hub : u = bstar
      · subst hub; rw [hμ₁_bstar]; have := hbstar_blk.2.2.2; omega
      · rw [hμ₁_other huS hub (hno_old u hu hux hub)]
    have hle_v : p.rank v (μ₁.val v) ≤ p.rank v (μ.val v) := by
      by_cases hvb : v = bstar
      · subst hvb; rw [hμ₁_bstar]; have := hbstar_blk.2.2.2; omega
      · rw [hμ₁_other hvS hvb (hno_old v hv hvx hvb)]
    have hneq_old : μ.val u ≠ v := by
      intro heq
      by_cases hub : u = bstar
      · subst hub; exact hno_old v hv hvx (G.ne_of_adj huv.1).symm heq.symm
      · rw [← hμ₁_other huS hub (hno_old u hu hux hub)] at heq; exact huv.2.1 heq
    exact hstab u huS v hvS
      ⟨huv.1, hneq_old, le_trans huv.2.2.1 hle_u, le_trans huv.2.2.2 hle_v⟩
  refine ⟨μ₁, hstep, ?_⟩
  by_cases hbs : μ.val bstar = bstar
  · right; left
    refine hstab_sub Finset.Subset.rfl (Finset.mem_insert_self x S)
      (Finset.mem_insert_of_mem hbstar_S) (fun w _ _ hwb => by rwa [hbs]) ?_
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · rw [hμ₁_x]; exact Finset.mem_insert_of_mem hbstar_S
    · by_cases hwb : w = bstar
      · subst hwb; rw [hμ₁_bstar]; exact Finset.mem_insert_self x S
      · rw [hμ₁_other hwS hwb (by rwa [hbs])]
        exact Finset.mem_insert_of_mem (hclosed w hwS)
  · let a₁ := μ.val bstar
    by_cases hact_ba : IsActiveEdge G p.rank k s(bstar, a₁)
    · right; right
      have ha₁_S : a₁ ∈ S := hclosed bstar hbstar_S
      have ha₁_ne_b : a₁ ≠ bstar := hbs
      have ha₁_ne_x : a₁ ≠ x := fun h => hxS (h ▸ ha₁_S)
      have hμ₁_a₁ : μ₁.val a₁ = a₁ := by
        change blockingMoveFun μ x bstar a₁ = a₁
        rw [blockingMoveFun, if_neg ha₁_ne_x, if_neg ha₁_ne_b, if_pos (Or.inr rfl)]
      have hca₁ : c a₁ = c x :=
        bool_eq_of_ne_of_ne (hc bstar a₁ hact_ba).symm (hc x bstar hact_xb)
      have hcl_er : ∀ w ∈ (insert x S).erase a₁, μ₁.val w ∈ (insert x S).erase a₁ := by
        intro w hw
        have hwa₁ : w ≠ a₁ := (Finset.mem_erase.mp hw).1
        have hw_ins := (Finset.mem_erase.mp hw).2
        rcases Finset.mem_insert.mp hw_ins with rfl | hwS
        · rw [hμ₁_x]
          exact Finset.mem_erase.mpr ⟨ha₁_ne_b.symm, Finset.mem_insert_of_mem hbstar_S⟩
        · by_cases hwb : w = bstar
          · subst hwb; rw [hμ₁_bstar]
            exact Finset.mem_erase.mpr ⟨ha₁_ne_x.symm, Finset.mem_insert_self x S⟩
          · rw [hμ₁_other hwS hwb hwa₁]
            refine Finset.mem_erase.mpr ⟨fun h => hwb (μ.1.injective h),
              Finset.mem_insert_of_mem (hclosed w hwS)⟩
      have hstab_er : IsVecKStableOn G p.rank k ((insert x S).erase a₁) μ₁ :=
        hstab_sub (Finset.erase_subset a₁ _)
          (Finset.mem_erase.mpr ⟨ha₁_ne_x.symm, Finset.mem_insert_self x S⟩)
          (Finset.mem_erase.mpr ⟨ha₁_ne_b.symm, Finset.mem_insert_of_mem hbstar_S⟩)
          (fun w hw _ _ => (Finset.mem_erase.mp hw).1) hcl_er
      refine ⟨a₁, ha₁_S, hμ₁_a₁, hca₁, hstab_er, fun hxsing => ?_⟩
      unfold oppRankSumVec
      have hb_in : bstar ∈ Finset.univ.filter (fun z => c z ≠ c x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc x bstar hact_xb).symm⟩
      refine Finset.sum_lt_sum (fun b hb => ?_) ⟨bstar, hb_in, ?_⟩
      · have hcb : c b ≠ c x := (Finset.mem_filter.mp hb).2
        by_cases hbb : b = bstar
        · subst hbb; rw [hμ₁_bstar]; have := hbstar_blk.2.2.2; have := hk b; omega
        · have hbx : b ≠ x := fun h => hcb (congrArg c h)
          have hba₁ : b ≠ a₁ := fun h => hcb (by rw [h, hca₁])
          have hval : μ₁.val b = μ.val b := by
            change blockingMoveFun μ x bstar b = μ.val b
            rw [blockingMoveFun, if_neg hbx, if_neg hbb,
              if_neg (by rintro (h | h); exact hbx (h.trans hxsing); exact hba₁ h)]
          rw [hval]
      · rw [hμ₁_bstar]; have := hbstar_blk.2.2.2; have := hk bstar; omega
    · -- `s(bstar, a₁)` was an inactive matched edge and was broken! So `inactiveVerts` strictly shrinks!
      left
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨inactiveVerts_subset_of_step p hstep, fun heq => ?_⟩)
      have hb_in : bstar ∈ inactiveVerts G p.rank k μ := by
        simp only [inactiveVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hbs, hact_ba⟩
      rw [← heq] at hb_in
      simp only [inactiveVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hb_in
      rw [hμ₁_bstar] at hb_in
      exact hb_in.2 (by rwa [Sym2.eq_swap])

/-- Inner RVV loop with inactive-edge escape: adding a single vertex `x ∉ S` either reaches a
matching `μ'` with strictly fewer inactive matched vertices, OR reaches a matching stable on
`insert x S`. -/
private theorem rvv_add_single_active {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    {c : α → Bool} (hc : ∀ u v, IsActiveEdge G p.rank k s(u, v) → c u ≠ c v) :
    ∀ (m : ℕ) (S : Finset α) (μ : Matching α) (x : α),
      oppRankSumVec c (c x) p.rank μ = m →
      IsVecKStableOn G p.rank k S μ → x ∉ S → μ.val x = x →
      ∃ μ' : Matching α, VecKReachable G p.rank k μ μ' ∧
        ((inactiveVerts G p.rank k μ').card < (inactiveVerts G p.rank k μ).card ∨
          IsVecKStableOn G p.rank k (insert x S) μ') := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S μ x hm hS hxS hxsing
    by_cases hblk : ∃ b ∈ S, IsVecKBlockingPair G p.rank k μ x b
    · obtain ⟨μ₁, hstep, hcase⟩ := rvv_one_step_active p hk hc hS hxS hblk
      rcases hcase with hdec_inact | hdone | ⟨a₁, ha₁S, ha₁sing, hca₁, hS₁, hdec⟩
      · exact ⟨μ₁, Relation.ReflTransGen.single hstep, Or.inl hdec_inact⟩
      · exact ⟨μ₁, Relation.ReflTransGen.single hstep, Or.inr hdone⟩
      · have hm₁ : oppRankSumVec c (c a₁) p.rank μ₁ < m := by rw [hca₁, ← hm]; exact hdec hxsing
        have ha₁_not : a₁ ∉ (insert x S).erase a₁ := Finset.notMem_erase a₁ _
        obtain ⟨μ', hreach, hres⟩ :=
          ih (oppRankSumVec c (c a₁) p.rank μ₁) hm₁ ((insert x S).erase a₁) μ₁ a₁ rfl hS₁ ha₁_not ha₁sing
        have hle_inact : (inactiveVerts G p.rank k μ₁).card ≤ (inactiveVerts G p.rank k μ).card :=
          Finset.card_le_card (inactiveVerts_subset_of_step p hstep)
        rcases hres with hlt' | hstab'
        · exact ⟨μ', Relation.ReflTransGen.head hstep hreach, Or.inl (lt_of_lt_of_le hlt' hle_inact)⟩
        · rw [Finset.insert_erase (Finset.mem_insert_of_mem ha₁S)] at hstab'
          exact ⟨μ', Relation.ReflTransGen.head hstep hreach, Or.inr hstab'⟩
    · refine ⟨μ, Relation.ReflTransGen.refl, Or.inr ⟨hS.1, ?_, ?_⟩⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · rw [hxsing]; exact Finset.mem_insert_self w S
        · exact Finset.mem_insert_of_mem (hS.2.1 w hwS)
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | huS
        · rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact G.loopless v huv.1
          · exact hblk ⟨v, hvS, huv⟩
        · rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact hblk ⟨u, huS, ⟨huv.1.symm, fun h => huv.2.1 (by rw [← h, μ.2]), huv.2.2.2, huv.2.2.1⟩⟩
          · exact hS.2.2 u huS v hvS huv

/-- Extending `S` by `x ∉ S`: either `inactiveVerts` strictly shrinks or `S` strictly grows. -/
private theorem rvv_extend_active {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    {c : α → Bool} (hc : ∀ u v, IsActiveEdge G p.rank k s(u, v) → c u ≠ c v)
    {S : Finset α} {μ : Matching α} (hS : IsVecKStableOn G p.rank k S μ)
    {x : α} (hxS : x ∉ S) :
    ∃ μ' : Matching α, VecKReachable G p.rank k μ μ' ∧
      ((inactiveVerts G p.rank k μ').card < (inactiveVerts G p.rank k μ).card ∨
        ∃ S' : Finset α, S.card < S'.card ∧ IsVecKStableOn G p.rank k S' μ') := by
  by_cases hxsing : μ.val x = x
  · obtain ⟨μ', hreach, hres⟩ := rvv_add_single_active p hk hc _ S μ x rfl hS hxS hxsing
    rcases hres with hlt | hstab'
    · exact ⟨μ', hreach, Or.inl hlt⟩
    · exact ⟨μ', hreach, Or.inr ⟨insert x S, by rw [Finset.card_insert_of_notMem hxS]; omega, hstab'⟩⟩
  · let y := μ.val x
    have hyS : y ∉ S := fun hm => hxS (by simpa [y, μ.2 x] using hS.2.1 y hm)
    by_cases hblk_x : ∃ b ∈ S, IsVecKBlockingPair G p.rank k μ x b
    · obtain ⟨μ₁, hstep, hcase⟩ := rvv_one_step_active p hk hc hS hxS hblk_x
      have hle_in := Finset.card_le_card (inactiveVerts_subset_of_step p hstep)
      rcases hcase with hlt | hdone | ⟨a₁, ha₁S, ha₁sing, _, hS₁, _⟩
      · exact ⟨μ₁, Relation.ReflTransGen.single hstep, Or.inl hlt⟩
      · exact ⟨μ₁, Relation.ReflTransGen.single hstep,
          Or.inr ⟨insert x S, by rw [Finset.card_insert_of_notMem hxS]; omega, hdone⟩⟩
      · obtain ⟨μ', hreach, hres⟩ :=
          rvv_add_single_active p hk hc _ ((insert x S).erase a₁) μ₁ a₁ rfl hS₁
            (Finset.notMem_erase a₁ _) ha₁sing
        rcases hres with hlt' | hstab'
        · exact ⟨μ', Relation.ReflTransGen.head hstep hreach, Or.inl (lt_of_lt_of_le hlt' hle_in)⟩
        · rw [Finset.insert_erase (Finset.mem_insert_of_mem ha₁S)] at hstab'
          exact ⟨μ', Relation.ReflTransGen.head hstep hreach,
            Or.inr ⟨insert x S, by rw [Finset.card_insert_of_notMem hxS]; omega, hstab'⟩⟩
    · by_cases hblk_y : ∃ a ∈ S, IsVecKBlockingPair G p.rank k μ y a
      · obtain ⟨μ₁, hstep, hcase⟩ := rvv_one_step_active p hk hc hS hyS hblk_y
        have hle_in := Finset.card_le_card (inactiveVerts_subset_of_step p hstep)
        rcases hcase with hlt | hdone | ⟨b₁, hb₁S, hb₁sing, _, hS₁, _⟩
        · exact ⟨μ₁, Relation.ReflTransGen.single hstep, Or.inl hlt⟩
        · exact ⟨μ₁, Relation.ReflTransGen.single hstep,
            Or.inr ⟨insert y S, by rw [Finset.card_insert_of_notMem hyS]; omega, hdone⟩⟩
        · obtain ⟨μ', hreach, hres⟩ :=
            rvv_add_single_active p hk hc _ ((insert y S).erase b₁) μ₁ b₁ rfl hS₁
              (Finset.notMem_erase b₁ _) hb₁sing
          rcases hres with hlt' | hstab'
          · exact ⟨μ', Relation.ReflTransGen.head hstep hreach, Or.inl (lt_of_lt_of_le hlt' hle_in)⟩
          · rw [Finset.insert_erase (Finset.mem_insert_of_mem hb₁S)] at hstab'
            exact ⟨μ', Relation.ReflTransGen.head hstep hreach,
              Or.inr ⟨insert y S, by rw [Finset.card_insert_of_notMem hyS]; omega, hstab'⟩⟩
      · let S' := insert x (insert y S)
        have hcard : S.card < S'.card :=
          lt_of_lt_of_le (by rw [Finset.card_insert_of_notMem hyS]; omega)
            (Finset.card_le_card (Finset.subset_insert x _))
        refine ⟨μ, Relation.ReflTransGen.refl, Or.inr ⟨S', hcard, hS.1, ?_, ?_⟩⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw1
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self y S)
          · rcases Finset.mem_insert.mp hw1 with rfl | hwS
            · change μ.val (μ.val x) ∈ S'; rw [μ.2 x]; exact Finset.mem_insert_self x _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS.2.1 w hwS))
        · intro u hu v hv huv
          have hsym : ∀ {a b}, IsVecKBlockingPair G p.rank k μ a b →
              IsVecKBlockingPair G p.rank k μ b a :=
            fun h => ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, μ.2]), h.2.2.2, h.2.2.1⟩
          rcases Finset.mem_insert.mp hu with rfl | hu1
          · rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact G.loopless v huv.1
            · rcases Finset.mem_insert.mp hv1 with rfl | hvS
              · exact huv.2.1 rfl
              · exact hblk_x ⟨v, hvS, huv⟩
          · rcases Finset.mem_insert.mp hu1 with rfl | huS
            · rcases Finset.mem_insert.mp hv with rfl | hv1
              · exact huv.2.1 (μ.2 v)
              · rcases Finset.mem_insert.mp hv1 with rfl | hvS
                · exact G.loopless _ huv.1
                · exact hblk_y ⟨v, hvS, huv⟩
            · rcases Finset.mem_insert.mp hv with rfl | hv1
              · exact hblk_x ⟨u, huS, hsym huv⟩
              · rcases Finset.mem_insert.mp hv1 with rfl | hvS
                · exact hblk_y ⟨u, huS, hsym huv⟩
                · exact hS.2.2 u huS v hvS huv

/-- If the active-edge graph admits a proper 2-coloring `c : α → Bool`, then `VecWeakConverges`
holds from every acceptable matching (via strong induction on `inactiveVerts.card`, with RVV
inner induction on `|V| - |S|`). -/
theorem vecWeakConverges_of_active_two_coloring {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (c : α → Bool) (hc : ∀ u v, IsActiveEdge G p.rank k s(u, v) → c u ≠ c v) :
    VecWeakConverges G p.rank k := by
  have houter : ∀ (q : ℕ) (μ : Matching α),
      (inactiveVerts G p.rank k μ).card = q → IsAcceptable G μ →
      ∃ μ' : Matching α, VecKReachable G p.rank k μ μ' ∧ IsVecKStable G p.rank k μ' := by
    intro q
    induction q using Nat.strongRecOn with
    | ind q ihq =>
      have hinner : ∀ (r : ℕ) (S : Finset α) (μ : Matching α),
          Fintype.card α - S.card = r →
          (inactiveVerts G p.rank k μ).card = q →
          IsVecKStableOn G p.rank k S μ →
          ∃ μ' : Matching α, VecKReachable G p.rank k μ μ' ∧ IsVecKStable G p.rank k μ' := by
        intro r
        induction r using Nat.strongRecOn with
        | ind r ihr =>
          intro S μ hr hq hS
          by_cases hall : S = Finset.univ
          · refine ⟨μ, Relation.ReflTransGen.refl, hS.1, fun u v => ?_⟩
            exact hS.2.2 u (hall ▸ Finset.mem_univ u) v (hall ▸ Finset.mem_univ v)
          · have hne : (Finset.univ \ S).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
              exact hall (Finset.eq_univ_iff_forall.mpr fun z => hempty (Finset.mem_univ z))
            obtain ⟨x, hx⟩ := hne
            have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
            obtain ⟨μ₁, hreach1, hres⟩ := rvv_extend_active p hk hc hS hxS
            have hacc₁ : IsAcceptable G μ₁ := by
              have : ∀ {a b : Matching α}, VecKReachable G p.rank k a b → IsAcceptable G a → IsAcceptable G b := by
                intro a b h; induction h with
                | refl => intro ha; exact ha
                | tail _ hst ih => intro ha; exact hst.isAcceptable_right
              exact this hreach1 hS.1
            rcases hres with hlt_inact | ⟨S', hcard_lt, hS'⟩
            · obtain ⟨μ', hreach2, hstab'⟩ :=
                ihq (inactiveVerts G p.rank k μ₁).card (hq ▸ hlt_inact) μ₁ rfl hacc₁
              exact ⟨μ', hreach1.trans hreach2, hstab'⟩
            · have hle_inact : (inactiveVerts G p.rank k μ₁).card ≤ (inactiveVerts G p.rank k μ).card := by
                have : ∀ {a b : Matching α}, VecKReachable G p.rank k a b →
                    inactiveVerts G p.rank k b ⊆ inactiveVerts G p.rank k a := by
                  intro a b h; induction h with
                  | refl => exact Finset.Subset.rfl
                  | tail _ hst ih => exact Finset.Subset.trans (inactiveVerts_subset_of_step p hst) ih
                exact Finset.card_le_card (this hreach1)
              by_cases hlt_in : (inactiveVerts G p.rank k μ₁).card < q
              · obtain ⟨μ', hreach2, hstab'⟩ := ihq _ hlt_in μ₁ rfl hacc₁
                exact ⟨μ', hreach1.trans hreach2, hstab'⟩
              · have heq_in : (inactiveVerts G p.rank k μ₁).card = q := by omega
                have hleS : S'.card ≤ Fintype.card α := Finset.card_le_univ S'
                have hr' : Fintype.card α - S'.card < r := by omega
                obtain ⟨μ', hreach2, hstab'⟩ := ihr _ hr' S' μ₁ rfl heq_in hS'
                exact ⟨μ', hreach1.trans hreach2, hstab'⟩
      intro μ hq hacc
      exact hinner (Fintype.card α) ∅ μ (by simp) hq
        ⟨hacc, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  intro μ hacc
  exact houter _ μ rfl hacc

/-- **Theorem 9a (Vector `M_k`-Bipartite Weak Convergence)**:
If the multi-active induced subgraph `M_k(G) = G.induce {v | k v + 1 ≤ G.degree v}` is bipartite,
then every strict profile `p : GraphProfile G` weakly vector-`k`-converges from every acceptable
initial matching. -/
theorem vecWeakConverges_of_multiActive_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hbip : (G.induce {v : α | k v + 1 ≤ G.degree v}).IsBipartite) :
    VecWeakConverges G p.rank k := by
  obtain ⟨col⟩ := hbip
  have hcM : ∀ u v : {v : α // k v + 1 ≤ G.degree v}, G.Adj u.1 v.1 →
      decide ((col u).val = 1) ≠ decide ((col v).val = 1) := by
    intro u v hadj hceq
    have hne : col u ≠ col v := col.valid hadj
    have hu := (col u).isLt; have hv := (col v).isLt
    apply hne; apply Fin.ext
    have hiff : (col u).val = 1 ↔ (col v).val = 1 := by
      have := congrArg (fun b => b = true) hceq
      simpa [decide_eq_true_eq] using this
    by_cases h1 : (col u).val = 1
    · have := hiff.mp h1; omega
    · have : (col v).val ≠ 1 := fun h => h1 (hiff.mpr h); omega
  obtain ⟨c, hc⟩ := exists_active_two_coloring p (fun u => decide ((col u).val = 1)) hcM
  exact vecWeakConverges_of_active_two_coloring p hk c hc

/-- **Theorem 9a (Scalar form)**: if `G.induce {v | k + 1 ≤ G.degree v}` is bipartite (`k ≥ 1`),
then `WeakConvBound G k` (and hence `WeakEmptyConvBound G k`) holds. -/
theorem weakConvBound_of_multiActive_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hbip : (G.induce {v : α | k + 1 ≤ G.degree v}).IsBipartite) :
    WeakConvBound G k :=
  fun p => vecWeakConverges_of_multiActive_bipartite p (k := fun _ => k) (fun _ => hk) hbip

theorem weakEmptyConvBound_of_multiActive_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hbip : (G.induce {v : α | k + 1 ≤ G.degree v}).IsBipartite) :
    WeakEmptyConvBound G k :=
  fun p => (weakConvBound_of_multiActive_bipartite hk hbip p).toFromEmpty

omit [DecidableEq α] in
theorem exists_multiActive_bipartite (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ k : ℕ, 1 ≤ k ∧ (G.induce {v : α | k + 1 ≤ G.degree v}).IsBipartite := by
  refine ⟨Fintype.card α + 1, by omega, ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, by omega⟩) ?_⟩⟩
  intro u v _
  exfalso
  have hu : Fintype.card α + 1 + 1 ≤ G.degree u.1 := u.2
  have hle : G.degree u.1 ≤ Fintype.card α := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _
  omega

/-- The **multi-active bipartiteness threshold** `bipThreshold G`: the least `k ≥ 1` such that
`G.induce {v | k + 1 ≤ G.degree v}` is bipartite. Because `M_{k'}(G)` is an induced subgraph of
`M_k(G)` for `k' ≥ k`, `WeakConvBound G k'` holds for every `k' ≥ bipThreshold G`. -/
noncomputable def bipThreshold (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  open Classical in Nat.find (exists_multiActive_bipartite G)

/-- Upper bound on the least weakly convergent threshold `weakConvergenceThreshold G` (defined via
`Nat.find`; note weak convergence is non-monotone in `k`, so `WeakConvBound` need not hold at
intermediate values strictly below `bipThreshold G`). -/
theorem weakConvergenceThreshold_le_bipThreshold (G : SimpleGraph α) [DecidableRel G.Adj] :
    weakConvergenceThreshold G ≤ bipThreshold G := by
  classical
  have hspec := Nat.find_spec (exists_multiActive_bipartite G)
  exact Nat.find_min' (exists_weakConvBound G)
    ⟨hspec.1, weakConvBound_of_multiActive_bipartite hspec.1 hspec.2⟩

/-- **Combined threshold upper bound** on the least weakly convergent threshold
`weakConvergenceThreshold G` (`Nat.find`), combining `weakConvergenceThreshold_le_bipThreshold`
with the already-public `WeakThresholds.weakConvergenceThreshold_le_strong` (and see
`WeakThresholds.weakEmptyConvergenceThreshold_le_weak` for `weakEmptyConvergenceThreshold`). -/
theorem weakConvergenceThreshold_le_min (G : SimpleGraph α) [DecidableRel G.Adj] :
    weakConvergenceThreshold G ≤ min (StrongChar.strongConvergenceThreshold G) (bipThreshold G) :=
  le_min (weakConvergenceThreshold_le_strong G) (weakConvergenceThreshold_le_bipThreshold G)

end MultiActiveBipartite

section SharpThreshold

/-- Vertex type of the sharp family `sharpGraph k` (`k ≥ 2`): a 5-vertex core (`C_4` on `0,1,2,3`
plus vertex `4` adjacent to `0,1`) padded with pendant leaves so core degrees are
`3k, 3k, 2k, 2k, k + 1` and every leaf has degree `1`. -/
inductive SharpVert (k : ℕ) where
  | core : Fin 5 → SharpVert k
  | leaf0 : Fin (3 * k - 3) → SharpVert k
  | leaf1 : Fin (3 * k - 3) → SharpVert k
  | leaf2 : Fin (2 * k - 2) → SharpVert k
  | leaf3 : Fin (2 * k - 2) → SharpVert k
  | leaf4 : Fin (k - 1) → SharpVert k
  deriving DecidableEq

private def sharpVertEquiv (k : ℕ) :
    SharpVert k ≃
      (Fin 5 ⊕ (Fin (3 * k - 3) ⊕ (Fin (3 * k - 3) ⊕
        (Fin (2 * k - 2) ⊕ (Fin (2 * k - 2) ⊕ Fin (k - 1)))))) where
  toFun
    | .core i => Sum.inl i
    | .leaf0 j => Sum.inr (Sum.inl j)
    | .leaf1 j => Sum.inr (Sum.inr (Sum.inl j))
    | .leaf2 j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .leaf3 j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    | .leaf4 j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
  invFun
    | Sum.inl i => .core i
    | Sum.inr (Sum.inl j) => .leaf0 j
    | Sum.inr (Sum.inr (Sum.inl j)) => .leaf1 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .leaf2 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => .leaf3 j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) => .leaf4 j
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with i | (j | (j | (j | (j | j)))) <;> rfl

instance instFintypeSharpVert (k : ℕ) : Fintype (SharpVert k) :=
  Fintype.ofEquiv _ (sharpVertEquiv k).symm

/-- Core adjacency on `Fin 5`: `C_4 = (0,1,2,3)` plus triangle edges `(0,4), (1,4)`. -/
private def sharpCoreAdj (a b : Fin 5) : Bool :=
  (a.val == 0 && (b.val == 1 || b.val == 3 || b.val == 4)) ||
  (a.val == 1 && (b.val == 0 || b.val == 2 || b.val == 4)) ||
  (a.val == 2 && (b.val == 1 || b.val == 3)) ||
  (a.val == 3 && (b.val == 0 || b.val == 2)) ||
  (a.val == 4 && (b.val == 0 || b.val == 1))

private def sharpAdjBool {k : ℕ} : SharpVert k → SharpVert k → Bool
  | .core a, .core b => sharpCoreAdj a b
  | .core a, .leaf0 _ => a.val == 0
  | .leaf0 _, .core b => b.val == 0
  | .core a, .leaf1 _ => a.val == 1
  | .leaf1 _, .core b => b.val == 1
  | .core a, .leaf2 _ => a.val == 2
  | .leaf2 _, .core b => b.val == 2
  | .core a, .leaf3 _ => a.val == 3
  | .leaf3 _, .core b => b.val == 3
  | .core a, .leaf4 _ => a.val == 4
  | .leaf4 _, .core b => b.val == 4
  | _, _ => false

/-- The sharp graph `sharpGraph k` (`k ≥ 2`). -/
def sharpGraph (k : ℕ) : SimpleGraph (SharpVert k) where
  Adj u v := sharpAdjBool u v = true
  symm := by
    intro u v h
    cases u <;> cases v <;> simp only [sharpAdjBool] at h ⊢
    · rename_i a b; fin_cases a <;> fin_cases b <;> revert h <;> decide
    all_goals exact h
  loopless := by
    intro u h
    cases u <;> simp only [sharpAdjBool] at h
    · rename_i a; fin_cases a <;> revert h <;> decide
    all_goals exact Bool.false_ne_true h

instance instDecidableRelSharpGraph (k : ℕ) : DecidableRel (sharpGraph k).Adj :=
  fun u v => inferInstanceAs (Decidable (sharpAdjBool u v = true))

private theorem sharpGraph_neighborFinset_core0 (k : ℕ) :
    (sharpGraph k).neighborFinset (.core 0) =
      ({.core 1, .core 3, .core 4} : Finset (SharpVert k)) ∪
        Finset.univ.image SharpVert.leaf0 := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  cases v with
  | core b =>
    change sharpCoreAdj 0 b = true ↔ _
    fin_cases b <;> simp [sharpCoreAdj]
  | leaf0 j => simp [sharpGraph, sharpAdjBool]
  | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => simp [sharpGraph, sharpAdjBool]

private theorem sharpGraph_neighborFinset_core1 (k : ℕ) :
    (sharpGraph k).neighborFinset (.core 1) =
      ({.core 0, .core 2, .core 4} : Finset (SharpVert k)) ∪
        Finset.univ.image SharpVert.leaf1 := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  cases v with
  | core b =>
    change sharpCoreAdj 1 b = true ↔ _
    fin_cases b <;> simp [sharpCoreAdj]
  | leaf1 j => simp [sharpGraph, sharpAdjBool]
  | leaf0 _ | leaf2 _ | leaf3 _ | leaf4 _ => simp [sharpGraph, sharpAdjBool]

private theorem sharpGraph_neighborFinset_core2 (k : ℕ) :
    (sharpGraph k).neighborFinset (.core 2) =
      ({.core 1, .core 3} : Finset (SharpVert k)) ∪
        Finset.univ.image SharpVert.leaf2 := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  cases v with
  | core b =>
    change sharpCoreAdj 2 b = true ↔ _
    fin_cases b <;> simp [sharpCoreAdj]
  | leaf2 j => simp [sharpGraph, sharpAdjBool]
  | leaf0 _ | leaf1 _ | leaf3 _ | leaf4 _ => simp [sharpGraph, sharpAdjBool]

private theorem sharpGraph_neighborFinset_core3 (k : ℕ) :
    (sharpGraph k).neighborFinset (.core 3) =
      ({.core 0, .core 2} : Finset (SharpVert k)) ∪
        Finset.univ.image SharpVert.leaf3 := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  cases v with
  | core b =>
    change sharpCoreAdj 3 b = true ↔ _
    fin_cases b <;> simp [sharpCoreAdj]
  | leaf3 j => simp [sharpGraph, sharpAdjBool]
  | leaf0 _ | leaf1 _ | leaf2 _ | leaf4 _ => simp [sharpGraph, sharpAdjBool]

private theorem sharpGraph_neighborFinset_core4 (k : ℕ) :
    (sharpGraph k).neighborFinset (.core 4) =
      ({.core 0, .core 1} : Finset (SharpVert k)) ∪
        Finset.univ.image SharpVert.leaf4 := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  cases v with
  | core b =>
    change sharpCoreAdj 4 b = true ↔ _
    fin_cases b <;> simp [sharpCoreAdj]
  | leaf4 j => simp [sharpGraph, sharpAdjBool]
  | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ => simp [sharpGraph, sharpAdjBool]

private theorem sharpGraph_degree_core0 {k : ℕ} (hk : 2 ≤ k) :
    (sharpGraph k).degree (.core 0) = 3 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, sharpGraph_neighborFinset_core0,
    Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => SharpVert.leaf0.inj h)]
  · simp; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx2
    rcases hx2 with ⟨j, rfl⟩
    simp at hx1

private theorem sharpGraph_degree_core1 {k : ℕ} (hk : 2 ≤ k) :
    (sharpGraph k).degree (.core 1) = 3 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, sharpGraph_neighborFinset_core1,
    Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => SharpVert.leaf1.inj h)]
  · simp; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx2
    rcases hx2 with ⟨j, rfl⟩
    simp at hx1

private theorem sharpGraph_degree_core2 {k : ℕ} (hk : 2 ≤ k) :
    (sharpGraph k).degree (.core 2) = 2 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, sharpGraph_neighborFinset_core2,
    Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => SharpVert.leaf2.inj h)]
  · simp; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx2
    rcases hx2 with ⟨j, rfl⟩
    simp at hx1

private theorem sharpGraph_degree_core3 {k : ℕ} (hk : 2 ≤ k) :
    (sharpGraph k).degree (.core 3) = 2 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, sharpGraph_neighborFinset_core3,
    Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => SharpVert.leaf3.inj h)]
  · simp; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx2
    rcases hx2 with ⟨j, rfl⟩
    simp at hx1

private theorem sharpGraph_degree_core4 {k : ℕ} (hk : 2 ≤ k) :
    (sharpGraph k).degree (.core 4) = k + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, sharpGraph_neighborFinset_core4,
    Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => SharpVert.leaf4.inj h)]
  · simp; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx2
    rcases hx2 with ⟨j, rfl⟩
    simp at hx1

private theorem sharpGraph_degree_leaf {k : ℕ} {v : SharpVert k}
    (hleaf : ∀ i : Fin 5, v ≠ .core i) : (sharpGraph k).degree v = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | core i => exact absurd rfl (hleaf i)
  | leaf0 j =>
    have : (sharpGraph k).neighborFinset (.leaf0 j) = {.core 0} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases w with
      | core b => fin_cases b <;> simp [sharpGraph, sharpAdjBool]
      | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => simp [sharpGraph, sharpAdjBool]
    rw [this, Finset.card_singleton]
  | leaf1 j =>
    have : (sharpGraph k).neighborFinset (.leaf1 j) = {.core 1} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases w with
      | core b => fin_cases b <;> simp [sharpGraph, sharpAdjBool]
      | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => simp [sharpGraph, sharpAdjBool]
    rw [this, Finset.card_singleton]
  | leaf2 j =>
    have : (sharpGraph k).neighborFinset (.leaf2 j) = {.core 2} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases w with
      | core b => fin_cases b <;> simp [sharpGraph, sharpAdjBool]
      | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => simp [sharpGraph, sharpAdjBool]
    rw [this, Finset.card_singleton]
  | leaf3 j =>
    have : (sharpGraph k).neighborFinset (.leaf3 j) = {.core 3} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases w with
      | core b => fin_cases b <;> simp [sharpGraph, sharpAdjBool]
      | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => simp [sharpGraph, sharpAdjBool]
    rw [this, Finset.card_singleton]
  | leaf4 j =>
    have : (sharpGraph k).neighborFinset (.leaf4 j) = {.core 4} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      cases w with
      | core b => fin_cases b <;> simp [sharpGraph, sharpAdjBool]
      | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => simp [sharpGraph, sharpAdjBool]
    rw [this, Finset.card_singleton]

/-- On `sharpGraph k` (`k ≥ 2`), the induced subgraph on `{v | k + 2 ≤ deg v}` (and hence also
`H_k(sharpGraph k) = G[{v | 2 * k ≤ deg v}]`) is `C_4`, hence bipartite! -/
theorem sharpGraph_cutoff_plus_two_bipartite {k : ℕ} (hk : 2 ≤ k) :
    ((sharpGraph k).induce {v : SharpVert k | k + 2 ≤ (sharpGraph k).degree v}).IsBipartite := by
  let col : {v : SharpVert k // k + 2 ≤ (sharpGraph k).degree v} → Fin 2 := fun v =>
    match v.1 with
    | .core i => if i.val == 0 || i.val == 2 then 0 else 1
    | _ => 0
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v hadj
  have hu : k + 2 ≤ (sharpGraph k).degree u.1 := u.2
  have hv : k + 2 ≤ (sharpGraph k).degree v.1 := v.2
  cases hu1 : u.1 with
  | core a =>
    cases hv1 : v.1 with
    | core b =>
      have hadj' : sharpCoreAdj a b = true := by
        have : (sharpGraph k).Adj u.1 v.1 := hadj
        rw [hu1, hv1] at this; exact this
      have ha4 : a ≠ 4 := by
        intro h; rw [h] at hu1; rw [hu1, sharpGraph_degree_core4 hk] at hu; omega
      have hb4 : b ≠ 4 := by
        intro h; rw [h] at hv1; rw [hv1, sharpGraph_degree_core4 hk] at hv; omega
      simp only [col, hu1, hv1]
      fin_cases a <;> fin_cases b <;> simp_all [sharpCoreAdj]
    | leaf0 j | leaf1 j | leaf2 j | leaf3 j | leaf4 j =>
      exfalso; rw [hv1, sharpGraph_degree_leaf (by intro i; simp)] at hv; omega
  | leaf0 j | leaf1 j | leaf2 j | leaf3 j | leaf4 j =>
    exfalso; rw [hu1, sharpGraph_degree_leaf (by intro i; simp)] at hu; omega

theorem sharpGraph_highDeg_bipartite {k : ℕ} (hk : 2 ≤ k) :
    ((sharpGraph k).induce {v : SharpVert k | 2 * k ≤ (sharpGraph k).degree v}).IsBipartite := by
  obtain ⟨col⟩ := sharpGraph_cutoff_plus_two_bipartite hk
  refine ⟨SimpleGraph.Coloring.mk (fun u => col ⟨u.1, by change k + 2 ≤ (sharpGraph k).degree u.1; have hu : 2 * k ≤ (sharpGraph k).degree u.1 := u.2; omega⟩) ?_⟩
  intro u v hadj
  exact col.valid hadj

/-- Explicit strict profile on `sharpGraph k` (`k ≥ 2`) with NO `k`-stable matching reachable from
`emptyMatching`. Core ranks:
- `0`: `1 ↦ 1`, `4 ↦ k + 1`, `3 ↦ 2k + 1` (leaves fill the remaining `3k - 3` ranks in `{1..3k}`)
- `1`: `2 ↦ 1`, `4 ↦ k + 1`, `0 ↦ 2k + 1`
- `2`: `3 ↦ 1`, `1 ↦ k + 1`
- `3`: `0 ↦ 1`, `2 ↦ k + 1`
- `4`: `0 ↦ 1`, `1 ↦ 2` (leaves fill `{3..k+1}`)
- every leaf: parent `↦ 1`, self `↦ 2`. -/
private def leafRank3 (k m : ℕ) : ℕ :=
  if m < k - 1 then m + 2
  else if m < 2 * k - 2 then m + 3
  else m + 4

private def leafRank2 (k m : ℕ) : ℕ :=
  if m < k - 1 then m + 2 else m + 3

private def sharpRankCore (k : ℕ) (a b : Fin 5) : ℕ :=
  match a.val, b.val with
  | 0, 0 => 3 * k + 1 | 0, 1 => 1 | 0, 4 => k + 1 | 0, 3 => 2 * k + 1
  | 1, 1 => 3 * k + 1 | 1, 2 => 1 | 1, 4 => k + 1 | 1, 0 => 2 * k + 1
  | 2, 2 => 2 * k + 1 | 2, 3 => 1 | 2, 1 => k + 1
  | 3, 3 => 2 * k + 1 | 3, 0 => 1 | 3, 2 => k + 1
  | 4, 4 => k + 2     | 4, 0 => 1 | 4, 1 => 2
  | _, _ => 0

private def sharpRank (k : ℕ) : SharpVert k → SharpVert k → ℕ
  | .core a, .core b => sharpRankCore k a b
  | .core a, .leaf0 j => if a.val == 0 then leafRank3 k j.val else 0
  | .core a, .leaf1 j => if a.val == 1 then leafRank3 k j.val else 0
  | .core a, .leaf2 j => if a.val == 2 then leafRank2 k j.val else 0
  | .core a, .leaf3 j => if a.val == 3 then leafRank2 k j.val else 0
  | .core a, .leaf4 j => if a.val == 4 then j.val + 3 else 0
  | .leaf0 _, .core b => if b.val == 0 then 1 else 0
  | .leaf0 _, .leaf0 _ => 2
  | .leaf1 _, .core b => if b.val == 1 then 1 else 0
  | .leaf1 _, .leaf1 _ => 2
  | .leaf2 _, .core b => if b.val == 2 then 1 else 0
  | .leaf2 _, .leaf2 _ => 2
  | .leaf3 _, .core b => if b.val == 3 then 1 else 0
  | .leaf3 _, .leaf3 _ => 2
  | .leaf4 _, .core b => if b.val == 4 then 1 else 0
  | .leaf4 _, .leaf4 _ => 2
  | _, _ => 0

private theorem leafRank3_bounds {k m : ℕ} (hk : 2 ≤ k) (hm : m < 3 * k - 3) :
    1 ≤ leafRank3 k m ∧ leafRank3 k m ≤ 3 * k ∧
    leafRank3 k m ≠ 1 ∧ leafRank3 k m ≠ k + 1 ∧ leafRank3 k m ≠ 2 * k + 1 := by
  unfold leafRank3; split_ifs <;> omega

private theorem leafRank3_inj {k m₁ m₂ : ℕ} (h : leafRank3 k m₁ = leafRank3 k m₂) : m₁ = m₂ := by
  unfold leafRank3 at h; split_ifs at h <;> omega

private theorem leafRank2_bounds {k m : ℕ} (hk : 2 ≤ k) (hm : m < 2 * k - 2) :
    1 ≤ leafRank2 k m ∧ leafRank2 k m ≤ 2 * k ∧
    leafRank2 k m ≠ 1 ∧ leafRank2 k m ≠ k + 1 := by
  unfold leafRank2; split_ifs <;> omega

private theorem leafRank2_inj {k m₁ m₂ : ℕ} (h : leafRank2 k m₁ = leafRank2 k m₂) : m₁ = m₂ := by
  unfold leafRank2 at h; split_ifs at h <;> omega

private theorem sharpRankCore_pos {k : ℕ} (a b : Fin 5) (h : sharpCoreAdj a b = true) :
    1 ≤ sharpRankCore k a b := by
  fin_cases a <;> fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at h ⊢

private theorem sharpRankCore_le {k : ℕ} (hk : 2 ≤ k) (a b : Fin 5) (h : sharpCoreAdj a b = true) :
    sharpRankCore k a b ≤ (sharpGraph k).degree (.core a) := by
  fin_cases a <;> dsimp only
  · change sharpRankCore k 0 b ≤ (sharpGraph k).degree (.core 0); rw [sharpGraph_degree_core0 hk]
    fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at h ⊢ <;> omega
  · change sharpRankCore k 1 b ≤ (sharpGraph k).degree (.core 1); rw [sharpGraph_degree_core1 hk]
    fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at h ⊢ <;> omega
  · change sharpRankCore k 2 b ≤ (sharpGraph k).degree (.core 2); rw [sharpGraph_degree_core2 hk]
    fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at h ⊢ <;> omega
  · change sharpRankCore k 3 b ≤ (sharpGraph k).degree (.core 3); rw [sharpGraph_degree_core3 hk]
    fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at h ⊢ <;> omega
  · change sharpRankCore k 4 b ≤ (sharpGraph k).degree (.core 4); rw [sharpGraph_degree_core4 hk]
    fin_cases b <;> (simp [sharpCoreAdj, sharpRankCore] at h ⊢; try omega)

private theorem sharpRankCore_inj {k : ℕ} (hk : 2 ≤ k) (a b₁ b₂ : Fin 5)
    (h1 : sharpCoreAdj a b₁ = true) (h2 : sharpCoreAdj a b₂ = true)
    (heq : sharpRankCore k a b₁ = sharpRankCore k a b₂) : b₁ = b₂ := by
  fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> (simp [sharpCoreAdj, sharpRankCore] at h1 h2 heq ⊢; try omega)

private theorem sharpRankCore_ne_leaf {k : ℕ} (hk : 2 ≤ k) (a b : Fin 5)
    (h : sharpCoreAdj a b = true) :
    (a.val = 0 → ∀ m < 3 * k - 3, sharpRankCore k a b ≠ leafRank3 k m) ∧
    (a.val = 1 → ∀ m < 3 * k - 3, sharpRankCore k a b ≠ leafRank3 k m) ∧
    (a.val = 2 → ∀ m < 2 * k - 2, sharpRankCore k a b ≠ leafRank2 k m) ∧
    (a.val = 3 → ∀ m < 2 * k - 2, sharpRankCore k a b ≠ leafRank2 k m) ∧
    (a.val = 4 → ∀ m < k - 1, sharpRankCore k a b ≠ m + 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ha m hm; have hb := leafRank3_bounds hk hm
    fin_cases a <;> fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at ha h ⊢ <;> omega
  · intro ha m hm; have hb := leafRank3_bounds hk hm
    fin_cases a <;> fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at ha h ⊢ <;> omega
  · intro ha m hm; have hb := leafRank2_bounds hk hm
    fin_cases a <;> fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at ha h ⊢ <;> omega
  · intro ha m hm; have hb := leafRank2_bounds hk hm
    fin_cases a <;> fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at ha h ⊢ <;> omega
  · intro ha m hm
    fin_cases a <;> fin_cases b <;> simp [sharpCoreAdj, sharpRankCore] at ha h ⊢

private def sharpProfile {k : ℕ} (hk : 2 ≤ k) : GraphProfile (sharpGraph k) where
  rank := sharpRank k
  rank_self := by
    intro v
    cases v with
    | core i =>
      fin_cases i
      · change sharpRank k (.core 0) (.core 0) = (sharpGraph k).degree (.core 0) + 1; rw [sharpGraph_degree_core0 hk]; rfl
      · change sharpRank k (.core 1) (.core 1) = (sharpGraph k).degree (.core 1) + 1; rw [sharpGraph_degree_core1 hk]; rfl
      · change sharpRank k (.core 2) (.core 2) = (sharpGraph k).degree (.core 2) + 1; rw [sharpGraph_degree_core2 hk]; rfl
      · change sharpRank k (.core 3) (.core 3) = (sharpGraph k).degree (.core 3) + 1; rw [sharpGraph_degree_core3 hk]; rfl
      · change sharpRank k (.core 4) (.core 4) = (sharpGraph k).degree (.core 4) + 1; rw [sharpGraph_degree_core4 hk]; rfl
    | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ =>
      rw [sharpGraph_degree_leaf (by intro i; simp)]; rfl
  rank_pos := by
    intro u v hadj
    cases u with
    | core a =>
      cases v with
      | core b => exact sharpRankCore_pos a b hadj
      | leaf0 j => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; rw [hadj]; exact (leafRank3_bounds hk j.isLt).1
      | leaf1 j => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; rw [hadj]; exact (leafRank3_bounds hk j.isLt).1
      | leaf2 j => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; rw [hadj]; exact (leafRank2_bounds hk j.isLt).1
      | leaf3 j => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; rw [hadj]; exact (leafRank2_bounds hk j.isLt).1
      | leaf4 j => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj]
    | leaf0 _ => cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
    | leaf1 _ => cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
    | leaf2 _ => cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
    | leaf3 _ => cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
    | leaf4 _ => cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
  rank_le := by
    intro u v hadj
    cases u with
    | core a =>
      cases v with
      | core b => exact sharpRankCore_le hk a b hadj
      | leaf0 j =>
        have ha : a = 0 := Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hadj)
        subst ha; rw [sharpGraph_degree_core0 hk]; simp [sharpRank]; exact (leafRank3_bounds hk j.isLt).2.1
      | leaf1 j =>
        have ha : a = 1 := Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hadj)
        subst ha; rw [sharpGraph_degree_core1 hk]; simp [sharpRank]; exact (leafRank3_bounds hk j.isLt).2.1
      | leaf2 j =>
        have ha : a = 2 := Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hadj)
        subst ha; rw [sharpGraph_degree_core2 hk]; simp [sharpRank]; exact (leafRank2_bounds hk j.isLt).2.1
      | leaf3 j =>
        have ha : a = 3 := Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hadj)
        subst ha; rw [sharpGraph_degree_core3 hk]; simp [sharpRank]; exact (leafRank2_bounds hk j.isLt).2.1
      | leaf4 j =>
        have ha : a = 4 := Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hadj)
        subst ha; rw [sharpGraph_degree_core4 hk]; simp [sharpRank]; have := j.isLt; omega
    | leaf0 _ =>
      rw [sharpGraph_degree_leaf (by intro i; simp)]
      cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
    | leaf1 _ =>
      rw [sharpGraph_degree_leaf (by intro i; simp)]
      cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
    | leaf2 _ =>
      rw [sharpGraph_degree_leaf (by intro i; simp)]
      cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
    | leaf3 _ =>
      rw [sharpGraph_degree_leaf (by intro i; simp)]
      cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
    | leaf4 _ =>
      rw [sharpGraph_degree_leaf (by intro i; simp)]
      cases v with | core b => simp [sharpGraph, sharpAdjBool, sharpRank] at hadj ⊢; simp [hadj] | _ => exact absurd hadj (by simp [sharpGraph, sharpAdjBool])
  rank_inj := by
    intro u v₁ v₂ h1 h2 heq
    cases u with
    | core a =>
      cases v₁ with
      | core b₁ =>
        cases v₂ with
        | core b₂ => exact congrArg SharpVert.core (sharpRankCore_inj hk a b₁ b₂ h1 h2 heq)
        | leaf0 j =>
          have ha : a.val = 0 := by simpa [sharpGraph, sharpAdjBool] using h2
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq ((sharpRankCore_ne_leaf hk a b₁ h1).1 ha j.val j.isLt)
        | leaf1 j =>
          have ha : a.val = 1 := by simpa [sharpGraph, sharpAdjBool] using h2
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq ((sharpRankCore_ne_leaf hk a b₁ h1).2.1 ha j.val j.isLt)
        | leaf2 j =>
          have ha : a.val = 2 := by simpa [sharpGraph, sharpAdjBool] using h2
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq ((sharpRankCore_ne_leaf hk a b₁ h1).2.2.1 ha j.val j.isLt)
        | leaf3 j =>
          have ha : a.val = 3 := by simpa [sharpGraph, sharpAdjBool] using h2
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq ((sharpRankCore_ne_leaf hk a b₁ h1).2.2.2.1 ha j.val j.isLt)
        | leaf4 j =>
          have ha : a.val = 4 := by simpa [sharpGraph, sharpAdjBool] using h2
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq ((sharpRankCore_ne_leaf hk a b₁ h1).2.2.2.2 ha j.val j.isLt)
      | leaf0 j₁ =>
        have ha : a.val = 0 := by simpa [sharpGraph, sharpAdjBool] using h1
        cases v₂ with
        | core b₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq.symm ((sharpRankCore_ne_leaf hk a b₂ h2).1 ha j₁.val j₁.isLt)
        | leaf0 j₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact congrArg SharpVert.leaf0 (Fin.ext (leafRank3_inj heq))
        | _ => simp [sharpGraph, sharpAdjBool, ha] at h2
      | leaf1 j₁ =>
        have ha : a.val = 1 := by simpa [sharpGraph, sharpAdjBool] using h1
        cases v₂ with
        | core b₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq.symm ((sharpRankCore_ne_leaf hk a b₂ h2).2.1 ha j₁.val j₁.isLt)
        | leaf1 j₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact congrArg SharpVert.leaf1 (Fin.ext (leafRank3_inj heq))
        | _ => simp [sharpGraph, sharpAdjBool, ha] at h2
      | leaf2 j₁ =>
        have ha : a.val = 2 := by simpa [sharpGraph, sharpAdjBool] using h1
        cases v₂ with
        | core b₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq.symm ((sharpRankCore_ne_leaf hk a b₂ h2).2.2.1 ha j₁.val j₁.isLt)
        | leaf2 j₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact congrArg SharpVert.leaf2 (Fin.ext (leafRank2_inj heq))
        | _ => simp [sharpGraph, sharpAdjBool, ha] at h2
      | leaf3 j₁ =>
        have ha : a.val = 3 := by simpa [sharpGraph, sharpAdjBool] using h1
        cases v₂ with
        | core b₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq.symm ((sharpRankCore_ne_leaf hk a b₂ h2).2.2.2.1 ha j₁.val j₁.isLt)
        | leaf3 j₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact congrArg SharpVert.leaf3 (Fin.ext (leafRank2_inj heq))
        | _ => simp [sharpGraph, sharpAdjBool, ha] at h2
      | leaf4 j₁ =>
        have ha : a.val = 4 := by simpa [sharpGraph, sharpAdjBool] using h1
        cases v₂ with
        | core b₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact absurd heq.symm ((sharpRankCore_ne_leaf hk a b₂ h2).2.2.2.2 ha j₁.val j₁.isLt)
        | leaf4 j₂ =>
          simp only [sharpRank, ha, beq_self_eq_true, ↓reduceIte] at heq
          exact congrArg SharpVert.leaf4 (Fin.ext (by omega))
        | _ => simp [sharpGraph, sharpAdjBool, ha] at h2
    | leaf0 j =>
      have f : ∀ v, (sharpGraph k).Adj (.leaf0 j) v → v = .core 0 := fun v hv => by
        cases v with | core b => exact congrArg SharpVert.core (Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hv)) | _ => exact absurd hv (by simp [sharpGraph, sharpAdjBool])
      rw [f v₁ h1, f v₂ h2]
    | leaf1 j =>
      have f : ∀ v, (sharpGraph k).Adj (.leaf1 j) v → v = .core 1 := fun v hv => by
        cases v with | core b => exact congrArg SharpVert.core (Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hv)) | _ => exact absurd hv (by simp [sharpGraph, sharpAdjBool])
      rw [f v₁ h1, f v₂ h2]
    | leaf2 j =>
      have f : ∀ v, (sharpGraph k).Adj (.leaf2 j) v → v = .core 2 := fun v hv => by
        cases v with | core b => exact congrArg SharpVert.core (Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hv)) | _ => exact absurd hv (by simp [sharpGraph, sharpAdjBool])
      rw [f v₁ h1, f v₂ h2]
    | leaf3 j =>
      have f : ∀ v, (sharpGraph k).Adj (.leaf3 j) v → v = .core 3 := fun v hv => by
        cases v with | core b => exact congrArg SharpVert.core (Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hv)) | _ => exact absurd hv (by simp [sharpGraph, sharpAdjBool])
      rw [f v₁ h1, f v₂ h2]
    | leaf4 j =>
      have f : ∀ v, (sharpGraph k).Adj (.leaf4 j) v → v = .core 4 := fun v hv => by
        cases v with | core b => exact congrArg SharpVert.core (Fin.ext (by simpa [sharpGraph, sharpAdjBool] using hv)) | _ => exact absurd hv (by simp [sharpGraph, sharpAdjBool])
      rw [f v₁ h1, f v₂ h2]
/-- Any vertex `v` of degree `< k` in `G` never participates in a `k`-blocking pair, so starting
from `emptyMatching α` it remains permanently unmatched! -/
private theorem unmatched_of_reachable_from_empty_of_deg_lt {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ}
    {v : α} (hdeg : G.degree v < k) {μ : Matching α}
    (hreach : KReachable G p.rank k (emptyMatching α) μ) : μ.val v = v := by
  induction hreach with
  | refl => rfl
  | @tail μ₀ μ₁ _ hstep ih =>
    rcases hstep with ⟨hacc, i, j, hb, rfl⟩
    have hv_ne_i : v ≠ i := by
      rintro rfl
      have h1 := p.rank_pos v j hb.1
      have h2 : p.rank v (μ₀.val v) ≤ G.degree v + 1 := by
        rcases hacc v with hself | hadj
        · rw [hself, p.rank_self]
        · have := p.rank_le v _ hadj; omega
      have h3 := hb.2.2.1; omega
    have hv_ne_j : v ≠ j := by
      rintro rfl
      have h1 := p.rank_pos v i hb.1.symm
      have h2 : p.rank v (μ₀.val v) ≤ G.degree v + 1 := by
        rcases hacc v with hself | hadj
        · rw [hself, p.rank_self]
        · have := p.rank_le v _ hadj; omega
      have h3 := hb.2.2.2; omega
    change blockingMoveFun μ₀ i j v = v
    rw [blockingMoveFun, if_neg hv_ne_i, if_neg hv_ne_j]
    split_ifs <;> [rfl; exact ih]
/-- **Theorem 9b (Exact Sharpness of `k + 1` Cutoff for Every `k ≥ 2`)**:
On `sharpGraph k` (`k ≥ 2`), `WeakEmptyConvBound (sharpGraph k) k` (and hence `WeakConvBound`)
FAILS, even though `G[{v | k + 2 ≤ deg v}] = H_k(G) = C_4` is bipartite! -/
theorem not_weakEmptyConvBound_sharpGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬ WeakEmptyConvBound (sharpGraph k) k := by
  intro hwe
  obtain ⟨μ, hreach, hacc, hstab⟩ := hwe (sharpProfile hk)
  have hleaf : ∀ v : SharpVert k, (∀ i : Fin 5, v ≠ .core i) → μ.val v = v := fun v hv =>
    unmatched_of_reachable_from_empty_of_deg_lt (sharpProfile hk)
      (by rw [sharpGraph_degree_leaf hv]; omega) hreach
  have hcore_only : ∀ i : Fin 5, ∃ j : Fin 5, μ.val (.core i) = .core j := by
    intro i
    cases h : μ.val (.core i) with
    | core j => exact ⟨j, rfl⟩
    | leaf0 l | leaf1 l | leaf2 l | leaf3 l | leaf4 l =>
      exfalso
      have hfix := hleaf (μ.val (.core i)) (by rw [h]; intro a; simp)
      rw [μ.2 (.core i)] at hfix
      rw [h] at hfix
      exact SharpVert.noConfusion hfix
  -- Extract core partners for each of 0, 1, 2, 3, 4
  have hadj_or_eq : ∀ i j : Fin 5, μ.val (.core i) = .core j → j = i ∨ sharpCoreAdj i j = true := by
    intro i j hij
    rcases hacc (.core i) with hself | hadj
    · left; rw [hij] at hself; exact SharpVert.core.inj hself
    · right; rw [hij] at hadj; exact hadj
  obtain ⟨p0, hp0⟩ := hcore_only 0
  obtain ⟨p1, hp1⟩ := hcore_only 1
  obtain ⟨p2, hp2⟩ := hcore_only 2
  obtain ⟨p3, hp3⟩ := hcore_only 3
  obtain ⟨p4, hp4⟩ := hcore_only 4
  have h4 := hadj_or_eq 4 p4 hp4
  have h0 := hadj_or_eq 0 p0 hp0
  have h1 := hadj_or_eq 1 p1 hp1
  have h2 := hadj_or_eq 2 p2 hp2
  have h3 := hadj_or_eq 3 p3 hp3
  -- Helper: check blocking pair `(core a, core b)`
  have hno : ∀ a b : Fin 5, sharpCoreAdj a b = true → μ.val (.core a) ≠ .core b →
      ¬ (sharpRank k (.core a) (.core b) + k ≤ sharpRank k (.core a) (μ.val (.core a)) ∧
         sharpRank k (.core b) (.core a) + k ≤ sharpRank k (.core b) (μ.val (.core b))) := by
    intro a b hab hne ⟨ha, hb⟩
    exact hstab (.core a) (.core b) ⟨hab, hne, ha, hb⟩
  have h01 := hno 0 1 (by decide)
  have h12 := hno 1 2 (by decide)
  have h23 := hno 2 3 (by decide)
  have h30 := hno 3 0 (by decide)
  have h04 := hno 0 4 (by decide)
  have h14 := hno 1 4 (by decide)
  -- Symmetries from μ.2
  have hsym : ∀ a b : Fin 5, μ.val (.core a) = .core b → μ.val (.core b) = .core a := by
    intro a b hab; rw [← hab, μ.2]
  rw [hp0] at h01 h04; rw [hp1] at h01 h12 h14; rw [hp2] at h12 h23; rw [hp3] at h23 h30; rw [hp0] at h30
  rw [hp4] at h04 h14
  -- Case split on p4 ∈ {4, 0, 1}
  fin_cases p4 <;> simp [sharpCoreAdj] at h4
  · -- p4 = 0, so μ 0 = 4
    have hp0_eq : p0 = 4 := SharpVert.core.inj (hp0.symm.trans (hsym 4 0 hp4))
    subst hp0_eq
    fin_cases p1 <;> simp [sharpCoreAdj] at h1
    · exfalso; have := hsym 1 0 hp1; rw [hp0] at this; exact absurd (SharpVert.core.inj this) (by decide)
    · -- p1 = 1 (single)
      fin_cases p2 <;> simp [sharpCoreAdj] at h2
      · exfalso; have := hsym 2 1 hp2; rw [hp1] at this; exact absurd (SharpVert.core.inj this) (by decide)
      · -- p2 = 2: (1, 2) blocks!
        exact h12 (by simp) ⟨by simp [sharpRank, sharpRankCore]; omega, by simp [sharpRank, sharpRankCore]; omega⟩
      · -- p2 = 3: (0, 1) blocks!
        exact h01 (by simp) ⟨by simp [sharpRank, sharpRankCore]; omega, by simp [sharpRank, sharpRankCore]; omega⟩
    · -- p1 = 2, so μ 2 = 1 and μ 3 = 3: (2, 3) blocks!
      have hp2_eq : p2 = 1 := SharpVert.core.inj (hp2.symm.trans (hsym 1 2 hp1))
      subst hp2_eq
      fin_cases p3 <;> simp [sharpCoreAdj] at h3
      · exfalso; have := hsym 3 0 hp3; rw [hp0] at this; exact absurd (SharpVert.core.inj this) (by decide)
      · exfalso; have := hsym 3 2 hp3; rw [hp2] at this; exact absurd (SharpVert.core.inj this) (by decide)
      · exact h23 (by simp) ⟨by simp [sharpRank, sharpRankCore]; omega, by simp [sharpRank, sharpRankCore]; omega⟩
    · exfalso; have := hsym 1 4 hp1; rw [hp4] at this; exact absurd (SharpVert.core.inj this) (by decide)
  · -- p4 = 1, so μ 1 = 4
    have hp1_eq : p1 = 4 := SharpVert.core.inj (hp1.symm.trans (hsym 4 1 hp4))
    subst hp1_eq
    fin_cases p0 <;> simp [sharpCoreAdj] at h0
    · -- p0 = 0 (single)
      fin_cases p2 <;> simp [sharpCoreAdj] at h2
      · exfalso; have := hsym 2 1 hp2; rw [hp1] at this; exact absurd (SharpVert.core.inj this) (by decide)
      · -- p2 = 2: (1, 2) blocks!
        exact h12 (by simp) ⟨by simp [sharpRank, sharpRankCore]; omega, by simp [sharpRank, sharpRankCore]; omega⟩
      · -- p2 = 3, so μ 3 = 2: (3, 0) blocks!
        have hp3_eq : p3 = 2 := SharpVert.core.inj (hp3.symm.trans (hsym 2 3 hp2))
        subst hp3_eq
        exact h30 (by simp) ⟨by simp [sharpRank, sharpRankCore]; omega, by simp [sharpRank, sharpRankCore]; omega⟩
    · exfalso; have := hsym 0 1 hp0; rw [hp1] at this; exact absurd (SharpVert.core.inj this) (by decide)
    · -- p0 = 3, so μ 3 = 0 and μ 2 = 2: (1, 2) blocks!
      have hp3_eq : p3 = 0 := SharpVert.core.inj (hp3.symm.trans (hsym 0 3 hp0))
      subst hp3_eq
      fin_cases p2 <;> simp [sharpCoreAdj] at h2
      · exfalso; have := hsym 2 1 hp2; rw [hp1] at this; exact absurd (SharpVert.core.inj this) (by decide)
      · exact h12 (by simp) ⟨by simp [sharpRank, sharpRankCore]; omega, by simp [sharpRank, sharpRankCore]; omega⟩
      · exfalso; have := hsym 2 3 hp2; rw [hp3] at this; exact absurd (SharpVert.core.inj this) (by decide)
    · exfalso; have := hsym 0 4 hp0; rw [hp4] at this; exact absurd (SharpVert.core.inj this) (by decide)
  · -- p4 = 4 (single)
    fin_cases p0 <;> simp [sharpCoreAdj] at h0
    · -- p0 = 0: (0, 4) blocks!
      exact h04 (by simp) ⟨by simp [sharpRank, sharpRankCore]; omega, by simp [sharpRank, sharpRankCore]; omega⟩
    · -- p0 = 1, so μ 1 = 0: (1, 4) blocks!
      have hp1_eq : p1 = 0 := SharpVert.core.inj (hp1.symm.trans (hsym 0 1 hp0))
      subst hp1_eq
      exact h14 (by simp) ⟨by simp [sharpRank, sharpRankCore]; omega, by simp [sharpRank, sharpRankCore]; omega⟩
    · -- p0 = 3: (0, 4) blocks!
      exact h04 (by simp) ⟨by simp [sharpRank, sharpRankCore]; omega, by simp [sharpRank, sharpRankCore]; omega⟩
    · exfalso; have := hsym 0 4 hp0; rw [hp4] at this; exact absurd (SharpVert.core.inj this) (by decide)

theorem not_weakConvBound_sharpGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬ WeakConvBound (sharpGraph k) k :=
  fun h => not_weakEmptyConvBound_sharpGraph hk (fun p => (h p).toFromEmpty)

/-- Combined sharpness corollary: for every `k ≥ 2`, there exists a finite graph `G` such that
`G.induce {v | k + 2 ≤ G.degree v}` (and `H_k(G) = G.induce {v | 2 * k ≤ G.degree v}`) is
bipartite, yet `¬ WeakEmptyConvBound G k` (and `WeakConvBound G (k + 1)` holds by Theorem 9a!). -/
theorem sharpGraph_summary {k : ℕ} (hk : 2 ≤ k) :
    ((sharpGraph k).induce {v : SharpVert k | k + 2 ≤ (sharpGraph k).degree v}).IsBipartite ∧
    ((sharpGraph k).induce {v : SharpVert k | 2 * k ≤ (sharpGraph k).degree v}).IsBipartite ∧
    ¬ WeakEmptyConvBound (sharpGraph k) k ∧
    WeakConvBound (sharpGraph k) (k + 1) :=
  ⟨sharpGraph_cutoff_plus_two_bipartite hk,
   sharpGraph_highDeg_bipartite hk,
   not_weakEmptyConvBound_sharpGraph hk,
   weakConvBound_of_multiActive_bipartite (by omega) (sharpGraph_cutoff_plus_two_bipartite hk)⟩

end SharpThreshold

section SixVertexSeparation

/-- The 6-vertex, 9-edge "sun-triangle" graph (`K_3` on `{0,1,2}` plus three degree-2 ears:
`3` adjacent to `{1,2}`, `4` adjacent to `{0,2}`, `5` adjacent to `{0,1}`).
Degrees are `[4, 4, 4, 2, 2, 2]`. -/
private def sunAdjBool (a b : Fin 6) : Bool :=
  (a.val == 0 && (b.val == 1 || b.val == 2 || b.val == 4 || b.val == 5)) ||
  (a.val == 1 && (b.val == 0 || b.val == 2 || b.val == 3 || b.val == 5)) ||
  (a.val == 2 && (b.val == 0 || b.val == 1 || b.val == 3 || b.val == 4)) ||
  (a.val == 3 && (b.val == 1 || b.val == 2)) ||
  (a.val == 4 && (b.val == 0 || b.val == 2)) ||
  (a.val == 5 && (b.val == 0 || b.val == 1))

def sunTriangleGraph : SimpleGraph (Fin 6) where
  Adj u v := sunAdjBool u v = true
  symm := by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide
  loopless := by intro u h; fin_cases u <;> revert h <;> decide

instance instDecidableRelSunTriangleGraph : DecidableRel sunTriangleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (sunAdjBool u v = true))

private theorem sunTriangleGraph_deg (v : Fin 6) :
    sunTriangleGraph.degree v = if v.val < 3 then 4 else 2 := by
  fin_cases v <;> decide

private theorem sunTriangleGraph_ear_indep (x y : Fin 6) (hx : 3 ≤ x.val) (hy : 3 ≤ y.val) :
    ¬ sunTriangleGraph.Adj x y := by
  fin_cases x <;> fin_cases y <;> revert hx hy <;> decide

/-- Helper: any 2-edge matching `{(u, v), (w, e)}` on `sunTriangleGraph` where `{u, v, w} = {0, 1, 2}`,
`rank u v ≤ 2`, `rank v u ≤ 2`, and `e` is `w`'s better-ranked ear is 2-stable! -/
private theorem sun_two_edge_stable (p : GraphProfile sunTriangleGraph)
    (u v w e e' : Fin 6)
    (huv : sunTriangleGraph.Adj u v) (hwe : sunTriangleGraph.Adj w e)
    (hdist : u ≠ v ∧ u ≠ w ∧ u ≠ e ∧ v ≠ w ∧ v ≠ e ∧ w ≠ e)
    (hcore_cov : ∀ z : Fin 6, z.val < 3 → z = u ∨ z = v ∨ z = w)
    (hu_le : p.rank u v ≤ 2) (hv_le : p.rank v u ≤ 2)
    (hother : ∀ z : Fin 6, sunTriangleGraph.Adj w z → z = u ∨ z = v ∨ z = e ∨ z = e')
    (he_best : p.rank w e ≤ p.rank w e') :
    ∃ μ : Matching (Fin 6), IsKStable sunTriangleGraph p.rank 2 μ := by
  let f : Fin 6 → Fin 6 := fun x =>
    if x = u then v else if x = v then u else if x = w then e else if x = e then w else x
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdist
  have hfu : f u = v := by simp [f]
  have hfv : f v = u := by simp [f, h1.symm]
  have hfw : f w = e := by simp [f, h2.symm, h4.symm]
  have hfe : f e = w := by simp [f, h3.symm, h5.symm, h6.symm]
  have hinv : Function.Involutive f := by
    intro x
    by_cases xu : x = u
    · subst xu; rw [hfu, hfv]
    by_cases xv : x = v
    · subst xv; rw [hfv, hfu]
    by_cases xw : x = w
    · subst xw; rw [hfw, hfe]
    by_cases xe : x = e
    · subst xe; rw [hfe, hfw]
    · have hfx : f x = x := by simp [f, xu, xv, xw, xe]
      rw [hfx, hfx]
  let μ : Matching (Fin 6) := ⟨⟨f, f, hinv, hinv⟩, hinv⟩
  have hμu : μ.val u = v := hfu
  have hμv : μ.val v = u := hfv
  have hμw : μ.val w = e := hfw
  have hμe : μ.val e = w := hfe
  refine ⟨μ, ?_, ?_⟩
  · intro x
    by_cases xu : x = u
    · subst xu; right; rw [hμu]; exact huv
    by_cases xv : x = v
    · subst xv; right; rw [hμv]; exact huv.symm
    by_cases xw : x = w
    · subst xw; right; rw [hμw]; exact hwe
    by_cases xe : x = e
    · subst xe; right; rw [hμe]; exact hwe.symm
    · left; change f x = x; simp [f, xu, xv, xw, xe]
  · intro x y ⟨hxy, hneq, hrx, hry⟩
    have hxu : x ≠ u := by rintro rfl; rw [hμu] at hrx; have := p.rank_pos x y hxy; omega
    have hxv : x ≠ v := by rintro rfl; rw [hμv] at hrx; have := p.rank_pos x y hxy; omega
    have hyu : y ≠ u := by rintro rfl; rw [hμu] at hry; have := p.rank_pos y x hxy.symm; omega
    have hyv : y ≠ v := by rintro rfl; rw [hμv] at hry; have := p.rank_pos y x hxy.symm; omega
    by_cases hxw : x = w
    · subst hxw
      rw [hμw] at hrx hneq
      rcases hother y hxy with rfl | rfl | rfl | rfl
      · exact hyu rfl
      · exact hyv rfl
      · exact hneq rfl
      · omega
    by_cases hyw : y = w
    · subst hyw
      rw [hμw] at hry
      have hneq' : e ≠ x := fun h => hneq (by rw [← h, hμe])
      rcases hother x hxy.symm with rfl | rfl | rfl | rfl
      · exact hxu rfl
      · exact hxv rfl
      · exact hneq' rfl
      · omega
    · have hx3 : 3 ≤ x.val := by
        by_contra h; rcases hcore_cov x (by omega) with rfl | rfl | rfl <;> contradiction
      have hy3 : 3 ≤ y.val := by
        by_contra h; rcases hcore_cov y (by omega) with rfl | rfl | rfl <;> contradiction
      exact sunTriangleGraph_ear_indep x y hx3 hy3 hxy

/-- **Existence of a 2-stable matching on `sunTriangleGraph` for EVERY strict profile**
(`GraphBound sunTriangleGraph 2`):
Either `M_A = {(0,5),(1,3),(2,4)}` is 2-stable, or some `K_3`-edge `(u,v)` blocks `M_A`, giving
`rank u v ≤ 2` and `rank v u ≤ 2`, in which case `{(u,v), (w, best_ear w)}` is 2-stable! -/
theorem graphBound_sunTriangleGraph_two : GraphBound sunTriangleGraph 2 := by
  intro p
  let fA : Fin 6 → Fin 6 := ![5, 3, 4, 1, 2, 0]
  have hfA : Function.Involutive fA := by intro x; fin_cases x <;> decide
  let MA : Matching (Fin 6) := ⟨⟨fA, fA, hfA, hfA⟩, hfA⟩
  have haccA : IsAcceptable sunTriangleGraph MA := by
    intro x; right; change sunTriangleGraph.Adj x (fA x); fin_cases x <;> decide
  by_cases hstabA : IsKStable sunTriangleGraph p.rank 2 MA
  · exact ⟨MA, hstabA⟩
  · have hblk : ∃ u v : Fin 6, IsKBlockingPair sunTriangleGraph p.rank 2 MA u v := by
      by_contra hno
      push_neg at hno
      exact hstabA ⟨haccA, hno⟩
    obtain ⟨u, v, huv, _, hru, hrv⟩ := hblk
    have hdeg_le : ∀ x : Fin 6, p.rank x (MA.val x) ≤ sunTriangleGraph.degree x :=
      fun x => p.rank_le x (MA.val x)
        ((haccA x).resolve_left (by change fA x ≠ x; fin_cases x <;> decide))
    have hu_core : u.val < 3 := by
      by_contra h
      have h1 := hdeg_le u; rw [sunTriangleGraph_deg u, if_neg h] at h1
      have h2 := p.rank_pos u v huv; omega
    have hv_core : v.val < 3 := by
      by_contra h
      have h1 := hdeg_le v; rw [sunTriangleGraph_deg v, if_neg h] at h1
      have h2 := p.rank_pos v u huv.symm; omega
    have hu_le2 : p.rank u v ≤ 2 := by
      have h1 := hdeg_le u; rw [sunTriangleGraph_deg u, if_pos hu_core] at h1; omega
    have hv_le2 : p.rank v u ≤ 2 := by
      have h1 := hdeg_le v; rw [sunTriangleGraph_deg v, if_pos hv_core] at h1; omega
    have hne_uv : u ≠ v := sunTriangleGraph.ne_of_adj huv
    have hcov012 : ∀ z : Fin 6, z.val < 3 → z = 0 ∨ z = 1 ∨ z = 2 := by
      intro z hz; fin_cases z <;> revert hz <;> decide
    have hcov120 : ∀ z : Fin 6, z.val < 3 → z = 1 ∨ z = 2 ∨ z = 0 := by
      intro z hz; fin_cases z <;> revert hz <;> decide
    have hcov201 : ∀ z : Fin 6, z.val < 3 → z = 2 ∨ z = 0 ∨ z = 1 := by
      intro z hz; fin_cases z <;> revert hz <;> decide
    have h01 : p.rank 0 1 ≤ 2 → p.rank 1 0 ≤ 2 →
        ∃ μ : Matching (Fin 6), IsKStable sunTriangleGraph p.rank 2 μ := by
      intro h0 h1
      by_cases h34 : p.rank 2 3 ≤ p.rank 2 4
      · exact sun_two_edge_stable p 0 1 2 3 4 (by decide) (by decide) (by decide) hcov012 h0 h1
          (fun z hz => by fin_cases z <;> revert hz <;> decide) h34
      · exact sun_two_edge_stable p 0 1 2 4 3 (by decide) (by decide) (by decide) hcov012 h0 h1
          (fun z hz => by fin_cases z <;> revert hz <;> decide) (by omega)
    have h12 : p.rank 1 2 ≤ 2 → p.rank 2 1 ≤ 2 →
        ∃ μ : Matching (Fin 6), IsKStable sunTriangleGraph p.rank 2 μ := by
      intro h1 h2
      by_cases h45 : p.rank 0 4 ≤ p.rank 0 5
      · exact sun_two_edge_stable p 1 2 0 4 5 (by decide) (by decide) (by decide) hcov120 h1 h2
          (fun z hz => by fin_cases z <;> revert hz <;> decide) h45
      · exact sun_two_edge_stable p 1 2 0 5 4 (by decide) (by decide) (by decide) hcov120 h1 h2
          (fun z hz => by fin_cases z <;> revert hz <;> decide) (by omega)
    have h20 : p.rank 2 0 ≤ 2 → p.rank 0 2 ≤ 2 →
        ∃ μ : Matching (Fin 6), IsKStable sunTriangleGraph p.rank 2 μ := by
      intro h2 h0
      by_cases h35 : p.rank 1 3 ≤ p.rank 1 5
      · exact sun_two_edge_stable p 2 0 1 3 5 (by decide) (by decide) (by decide) hcov201 h2 h0
          (fun z hz => by fin_cases z <;> revert hz <;> decide) h35
      · exact sun_two_edge_stable p 2 0 1 5 3 (by decide) (by decide) (by decide) hcov201 h2 h0
          (fun z hz => by fin_cases z <;> revert hz <;> decide) (by omega)
    fin_cases u <;> fin_cases v <;> dsimp only at hu_core hv_core hu_le2 hv_le2 hne_uv
    all_goals first
      | (exfalso; omega)
      | exact h01 hu_le2 hv_le2
      | exact h01 hv_le2 hu_le2
      | exact h12 hu_le2 hv_le2
      | exact h12 hv_le2 hu_le2
      | exact h20 hu_le2 hv_le2
      | exact h20 hv_le2 hu_le2

/-- Explicit strict profile on `sunTriangleGraph` where NO ear edge is 2-active (`0:[1,5,2,4]`,
`1:[2,3,0,5]`, `2:[0,4,1,3]`, `3:[2,1]`, `4:[0,2]`, `5:[1,0]`), trapping `emptyMatching` inside
the 4 core-only matchings on `K_3`, none of which is 2-stable! -/
private def sunTrapRank : Fin 6 → Fin 6 → ℕ
  | 0, 0 => 5 | 0, 1 => 1 | 0, 5 => 2 | 0, 2 => 3 | 0, 4 => 4
  | 1, 1 => 5 | 1, 2 => 1 | 1, 3 => 2 | 1, 0 => 3 | 1, 5 => 4
  | 2, 2 => 5 | 2, 0 => 1 | 2, 4 => 2 | 2, 1 => 3 | 2, 3 => 4
  | 3, 3 => 3 | 3, 2 => 1 | 3, 1 => 2
  | 4, 4 => 3 | 4, 0 => 1 | 4, 2 => 2
  | 5, 5 => 3 | 5, 1 => 1 | 5, 0 => 2
  | _, _ => 0

private def sunTrapProfile : GraphProfile sunTriangleGraph where
  rank := sunTrapRank
  rank_self := by intro v; fin_cases v <;> decide
  rank_pos := by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide
  rank_le := by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide
  rank_inj := by intro u v₁ v₂ h1 h2 heq; fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> revert h1 h2 heq <;> decide

/-- Under `sunTrapProfile`, NO 2-blocking pair ever involves an ear vertex `e ∈ {3, 4, 5}`! -/
private theorem sunTrap_no_ear_blocking {μ : Matching (Fin 6)} (hacc : IsAcceptable sunTriangleGraph μ)
    {u v : Fin 6} (hb : IsKBlockingPair sunTriangleGraph sunTrapProfile.rank 2 μ u v) :
    u.val < 3 ∧ v.val < 3 := by
  have h1 : sunTrapRank u v + 2 ≤ sunTriangleGraph.degree u + 1 := by
    have hle : sunTrapRank u (μ.val u) ≤ sunTriangleGraph.degree u + 1 := by
      rcases hacc u with hself | hadj
      · rw [hself]; exact le_of_eq (sunTrapProfile.rank_self u)
      · exact le_trans (sunTrapProfile.rank_le u _ hadj) (Nat.le_succ _)
    exact le_trans hb.2.2.1 hle
  have h2 : sunTrapRank v u + 2 ≤ sunTriangleGraph.degree v + 1 := by
    have hle : sunTrapRank v (μ.val v) ≤ sunTriangleGraph.degree v + 1 := by
      rcases hacc v with hself | hadj
      · rw [hself]; exact le_of_eq (sunTrapProfile.rank_self v)
      · exact le_trans (sunTrapProfile.rank_le v _ hadj) (Nat.le_succ _)
    exact le_trans hb.2.2.2 hle
  have hadj := hb.1
  fin_cases u <;> fin_cases v <;> revert hadj h1 h2 <;> decide

private theorem sunTrap_ears_unmatched {μ : Matching (Fin 6)}
    (hreach : KReachable sunTriangleGraph sunTrapProfile.rank 2 (emptyMatching (Fin 6)) μ) :
    ∀ e : Fin 6, 3 ≤ e.val → μ.val e = e := by
  induction hreach with
  | refl => intro e _; rfl
  | @tail μ₀ μ₁ _ hstep ih =>
    rcases hstep with ⟨hacc₀, i, j, hb, rfl⟩
    have ⟨hi, hj⟩ := sunTrap_no_ear_blocking hacc₀ hb
    intro e he
    have hei : e ≠ i := fun h => by subst h; omega
    have hej : e ≠ j := fun h => by subst h; omega
    change blockingMoveFun μ₀ i j e = e
    rw [blockingMoveFun, if_neg hei, if_neg hej]
    split_ifs <;> [rfl; exact ih e he]

/-- **Theorem 9c (`¬ WeakEmptyConvBound sunTriangleGraph 2`)**:
Every matching reachable from `emptyMatching` under `sunTrapProfile` leaves all ears `{3,4,5}`
unmatched, and all 4 core matchings on `{0,1,2}` are 2-blocked! -/
theorem not_weakEmptyConvBound_sunTriangleGraph_two :
    ¬ WeakEmptyConvBound sunTriangleGraph 2 := by
  intro hwe
  obtain ⟨μ, hreach, _, hstab⟩ := hwe sunTrapProfile
  have hears := sunTrap_ears_unmatched hreach
  have hcore : ∀ c : Fin 6, c.val < 3 → (μ.val c).val < 3 := by
    intro c hc
    by_contra h
    have hfix := hears (μ.val c) (by omega)
    rw [μ.2 c] at hfix
    omega
  have h0 := hcore 0 (by decide)
  have h1 := hcore 1 (by decide)
  have h2 := hcore 2 (by decide)
  have hno01 : μ.val 0 ≠ 1 → ¬ (sunTrapRank 0 1 + 2 ≤ sunTrapRank 0 (μ.val 0) ∧
      sunTrapRank 1 0 + 2 ≤ sunTrapRank 1 (μ.val 1)) :=
    fun hne ⟨a, b⟩ => hstab 0 1 ⟨by decide, hne, a, b⟩
  have hno12 : μ.val 1 ≠ 2 → ¬ (sunTrapRank 1 2 + 2 ≤ sunTrapRank 1 (μ.val 1) ∧
      sunTrapRank 2 1 + 2 ≤ sunTrapRank 2 (μ.val 2)) :=
    fun hne ⟨a, b⟩ => hstab 1 2 ⟨by decide, hne, a, b⟩
  have hno20 : μ.val 2 ≠ 0 → ¬ (sunTrapRank 2 0 + 2 ≤ sunTrapRank 2 (μ.val 2) ∧
      sunTrapRank 0 2 + 2 ≤ sunTrapRank 0 (μ.val 0)) :=
    fun hne ⟨a, b⟩ => hstab 2 0 ⟨by decide, hne, a, b⟩
  have hsym01 : μ.val 0 = 1 → μ.val 1 = 0 := fun h => by rw [← h, μ.2]
  have hsym02 : μ.val 0 = 2 → μ.val 2 = 0 := fun h => by rw [← h, μ.2]
  have hsym12 : μ.val 1 = 2 → μ.val 2 = 1 := fun h => by rw [← h, μ.2]
  have hsym10 : μ.val 1 = 0 → μ.val 0 = 1 := fun h => by rw [← h, μ.2]
  have hsym20 : μ.val 2 = 0 → μ.val 0 = 2 := fun h => by rw [← h, μ.2]
  have hsym21 : μ.val 2 = 1 → μ.val 1 = 2 := fun h => by rw [← h, μ.2]
  generalize μ.val 0 = p0 at h0 hno01 hno20 hsym01 hsym02 hsym10 hsym20
  generalize μ.val 1 = p1 at h1 hno01 hno12 hsym01 hsym12 hsym10 hsym21
  generalize μ.val 2 = p2 at h2 hno12 hno20 hsym02 hsym12 hsym20 hsym21
  fin_cases p0 <;> fin_cases p1 <;> fin_cases p2 <;> dsimp only at h0 h1 h2 hno01 hno12 hno20 hsym01 hsym02 hsym12 hsym10 hsym20 hsym21
  all_goals first
    | omega
    | exact absurd (hsym01 rfl) (by decide)
    | exact absurd (hsym02 rfl) (by decide)
    | exact absurd (hsym12 rfl) (by decide)
    | exact absurd (hsym10 rfl) (by decide)
    | exact absurd (hsym20 rfl) (by decide)
    | exact absurd (hsym21 rfl) (by decide)
    | exact hno01 (by decide) ⟨by decide, by decide⟩
    | exact hno12 (by decide) ⟨by decide, by decide⟩
    | exact hno20 (by decide) ⟨by decide, by decide⟩

private def sunK3TopRank : Fin 6 → Fin 6 → ℕ
  | 0, 0 => 5 | 0, 1 => 1 | 0, 2 => 2 | 0, 4 => 3 | 0, 5 => 4
  | 1, 1 => 5 | 1, 2 => 1 | 1, 0 => 2 | 1, 3 => 3 | 1, 5 => 4
  | 2, 2 => 5 | 2, 0 => 1 | 2, 1 => 2 | 2, 3 => 3 | 2, 4 => 4
  | 3, 3 => 3 | 3, 1 => 1 | 3, 2 => 2
  | 4, 4 => 3 | 4, 0 => 1 | 4, 2 => 2
  | 5, 5 => 3 | 5, 0 => 1 | 5, 1 => 2
  | _, _ => 0

private def sunK3TopProfile : GraphProfile sunTriangleGraph where
  rank := sunK3TopRank
  rank_self := by intro v; fin_cases v <;> decide
  rank_pos := by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide
  rank_le := by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide
  rank_inj := by intro u v₁ v₂ h1 h2 heq; fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> revert h1 h2 heq <;> decide

private theorem not_graphBound_sunTriangleGraph_one : ¬ GraphBound sunTriangleGraph 1 := by
  intro hgb1
  obtain ⟨μ, hacc, hstab⟩ := hgb1 sunK3TopProfile
  have ha0 : μ.val 0 = 0 ∨ sunTriangleGraph.Adj 0 (μ.val 0) := hacc 0
  have ha1 : μ.val 1 = 1 ∨ sunTriangleGraph.Adj 1 (μ.val 1) := hacc 1
  have ha2 : μ.val 2 = 2 ∨ sunTriangleGraph.Adj 2 (μ.val 2) := hacc 2
  have hno01 : μ.val 0 ≠ 1 → ¬ (sunK3TopRank 0 1 + 1 ≤ sunK3TopRank 0 (μ.val 0) ∧
      sunK3TopRank 1 0 + 1 ≤ sunK3TopRank 1 (μ.val 1)) :=
    fun hne ⟨a, b⟩ => hstab 0 1 ⟨by decide, hne, a, b⟩
  have hno12 : μ.val 1 ≠ 2 → ¬ (sunK3TopRank 1 2 + 1 ≤ sunK3TopRank 1 (μ.val 1) ∧
      sunK3TopRank 2 1 + 1 ≤ sunK3TopRank 2 (μ.val 2)) :=
    fun hne ⟨a, b⟩ => hstab 1 2 ⟨by decide, hne, a, b⟩
  have hno20 : μ.val 2 ≠ 0 → ¬ (sunK3TopRank 2 0 + 1 ≤ sunK3TopRank 2 (μ.val 2) ∧
      sunK3TopRank 0 2 + 1 ≤ sunK3TopRank 0 (μ.val 0)) :=
    fun hne ⟨a, b⟩ => hstab 2 0 ⟨by decide, hne, a, b⟩
  have hsym01 : μ.val 0 = 1 → μ.val 1 = 0 := fun h => by rw [← h, μ.2]
  have hsym02 : μ.val 0 = 2 → μ.val 2 = 0 := fun h => by rw [← h, μ.2]
  have hsym12 : μ.val 1 = 2 → μ.val 2 = 1 := fun h => by rw [← h, μ.2]
  have hsym10 : μ.val 1 = 0 → μ.val 0 = 1 := fun h => by rw [← h, μ.2]
  have hsym20 : μ.val 2 = 0 → μ.val 0 = 2 := fun h => by rw [← h, μ.2]
  have hsym21 : μ.val 2 = 1 → μ.val 1 = 2 := fun h => by rw [← h, μ.2]
  generalize μ.val 0 = p0 at ha0 hno01 hno20 hsym01 hsym02 hsym10 hsym20
  generalize μ.val 1 = p1 at ha1 hno01 hno12 hsym01 hsym12 hsym10 hsym21
  generalize μ.val 2 = p2 at ha2 hno12 hno20 hsym02 hsym12 hsym20 hsym21
  fin_cases p0 <;> fin_cases p1 <;> fin_cases p2
  all_goals first
    | exact absurd ha0 (by decide)
    | exact absurd ha1 (by decide)
    | exact absurd ha2 (by decide)
    | exact absurd (hsym01 rfl) (by decide)
    | exact absurd (hsym02 rfl) (by decide)
    | exact absurd (hsym12 rfl) (by decide)
    | exact absurd (hsym10 rfl) (by decide)
    | exact absurd (hsym20 rfl) (by decide)
    | exact absurd (hsym21 rfl) (by decide)
    | exact hno01 (by decide) ⟨by decide, by decide⟩
    | exact hno12 (by decide) ⟨by decide, by decide⟩
    | exact hno20 (by decide) ⟨by decide, by decide⟩

/-- **Strict 6-vertex separation between existence (`graphThreshold`) and weak convergence from
empty (`weakEmptyConvergenceThreshold`)**:
On the 6-vertex, 9-edge graph `sunTriangleGraph`,
`graphThreshold = 2 < 3 = weakEmptyConvergenceThreshold = weakConvergenceThreshold = strongConvergenceThreshold`
(strictly smaller than the 7-vertex complete graph `K_7` from `WeakThresholds.lean`)! -/
theorem sunTriangleGraph_thresholds :
    graphThreshold sunTriangleGraph = 2 ∧
    weakEmptyConvergenceThreshold sunTriangleGraph = 3 ∧
    weakConvergenceThreshold sunTriangleGraph = 3 ∧
    StrongChar.strongConvergenceThreshold sunTriangleGraph = 3 := by
  classical
  have hstr3 : StrongChar.StrongConvBound sunTriangleGraph 3 := by
    rw [StrongChar.StrongConvBound, StrongChar.strongConvBound_iff_highDeg_acyclic sunTriangleGraph (by omega)]
    intro u c _
    have hu : 2 * 3 ≤ sunTriangleGraph.degree u.1 := u.2
    rw [sunTriangleGraph_deg u.1] at hu
    split_ifs at hu <;> omega
  have hstr_le3 : StrongChar.strongConvergenceThreshold sunTriangleGraph ≤ 3 :=
    Nat.find_min' (StrongChar.exists_strongConvBound sunTriangleGraph) ⟨by omega, hstr3⟩
  have hgb_eq2 : graphThreshold sunTriangleGraph = 2 := by
    have hle : graphThreshold sunTriangleGraph ≤ 2 :=
      graphThreshold_le (by omega) graphBound_sunTriangleGraph_two
    have hspec := graphThreshold_spec sunTriangleGraph
    have hge : 2 ≤ graphThreshold sunTriangleGraph := by
      by_contra hlt
      have h1 : graphThreshold sunTriangleGraph = 1 := by omega
      exact not_graphBound_sunTriangleGraph_one (h1 ▸ hspec.2)
    omega
  have hwe_ge3 : 3 ≤ weakEmptyConvergenceThreshold sunTriangleGraph := by
    have hspec := Nat.find_spec (exists_weakEmptyConvBound sunTriangleGraph)
    have hpos : 1 ≤ weakEmptyConvergenceThreshold sunTriangleGraph := hspec.1
    have hwb : WeakEmptyConvBound sunTriangleGraph (weakEmptyConvergenceThreshold sunTriangleGraph) :=
      hspec.2
    by_contra hlt
    have h12 : weakEmptyConvergenceThreshold sunTriangleGraph = 1 ∨
        weakEmptyConvergenceThreshold sunTriangleGraph = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1] at hwb
      have hgb1 : GraphBound sunTriangleGraph 1 := fun p =>
        let ⟨μ, _, hst⟩ := hwb p; ⟨μ, hst⟩
      exact not_graphBound_sunTriangleGraph_one hgb1
    · rw [h2] at hwb
      exact not_weakEmptyConvBound_sunTriangleGraph_two hwb
  have hle1 := weakEmptyConvergenceThreshold_le_weak sunTriangleGraph
  have hle2 := weakConvergenceThreshold_le_strong sunTriangleGraph
  refine ⟨hgb_eq2, by omega, by omega, by omega⟩

theorem exists_six_vertex_separation :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      graphThreshold G < weakEmptyConvergenceThreshold G :=
  ⟨sunTriangleGraph, instDecidableRelSunTriangleGraph, by
    have h := sunTriangleGraph_thresholds; omega⟩

end SixVertexSeparation

end Roommates.Convergence.WeakGeneral
