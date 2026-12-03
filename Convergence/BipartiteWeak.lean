import Convergence.Defs
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Weak `k`-convergence on bipartite graphs (Theorem 3 — Generalized `k`-Roth–Vande Vate)

For every finite bipartite simple graph `G`, every preference function `rank : α → α → ℕ`,
and every `k ≥ 1`, every acceptable matching `μ` can reach a `k`-stable matching via a finite
sequence of `k`-blocking moves (`WeakConverges G rank k`, hence also `WeakConvergesFromEmpty`).

This generalizes the classic Roth–Vande Vate (1990) theorem (`k = 1`) to arbitrary `k ≥ 1`.
Imports all core convergence definitions directly from `Convergence.Defs`.
-/

namespace Roommates.Convergence.BipartiteWeak

private theorem isAcceptable_blockingMove {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {μ : Matching α} (hacc : IsAcceptable G μ) {i j : α} (hadj : G.Adj i j) (hneq : μ.val i ≠ j) :
    IsAcceptable G (blockingMove μ (G.ne_of_adj hadj) hneq) :=
  blockingMove_isAcceptable hacc hadj hneq

section GeneralizedRVV

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `μ` is `k`-stable on `S`: `μ` is acceptable, `S` is closed under `μ`, and no pair inside
`S` is `k`-blocking at `μ`. -/
private def IsKStableOn (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (S : Finset α) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧
  (∀ x ∈ S, μ.val x ∈ S) ∧
  (∀ u ∈ S, ∀ v ∈ S, ¬ IsKBlockingPair G rank k μ u v)

/-- Sum of current partner ranks over the side of color `≠ col`. -/
private def oppRankSum (c : α → Bool) (col : Bool) (rank : α → α → ℕ) (μ : Matching α) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun z => c z ≠ col), rank b (μ.val b)

private theorem bool_eq_of_ne_of_ne {a b d : Bool} (h1 : a ≠ d) (h2 : b ≠ d) : a = b := by
  cases a <;> cases b <;> cases d <;> simp_all

/-- Core RVV step: given `IsKStableOn G rank k S μ`, a vertex `x ∉ S`, and at least one
`k`-blocking partner of `x` in `S`, executing `{x, b*}` for `b* ∈ S` minimizing `rank x b`
either achieves `IsKStableOn` on `insert x S` immediately (if `b*` was single), or leaves
`a₁ := μ b* ∈ S` single with `IsKStableOn` on `(insert x S).erase a₁` and `c a₁ = c x`
(and if `x` was single, strictly decreases `oppRankSum c (c x) rank`). -/
private theorem rvv_one_step {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {S : Finset α} {μ : Matching α} (hS : IsKStableOn G rank k S μ)
    {x : α} (hxS : x ∉ S)
    (hblk : ∃ b ∈ S, IsKBlockingPair G rank k μ x b) :
    ∃ μ₁ : Matching α, KBlockingStep G rank k μ μ₁ ∧
      (IsKStableOn G rank k (insert x S) μ₁ ∨
        ∃ a₁ ∈ S, μ₁.val a₁ = a₁ ∧ c a₁ = c x ∧
          IsKStableOn G rank k ((insert x S).erase a₁) μ₁ ∧
          (μ.val x = x → oppRankSum c (c x) rank μ₁ < oppRankSum c (c x) rank μ)) := by
  classical
  obtain ⟨hacc, hclosed, hstab⟩ := hS
  -- Pick `b* ∈ S` minimizing `rank x b` among `k`-blocking partners of `x` in `S`
  let B := S.filter (fun b => IsKBlockingPair G rank k μ x b)
  have hBne : B.Nonempty := by
    obtain ⟨b, hbS, hbb⟩ := hblk
    exact ⟨b, Finset.mem_filter.mpr ⟨hbS, hbb⟩⟩
  obtain ⟨bstar, hbstar_mem, hbstar_min⟩ := Finset.exists_min_image B (fun b => rank x b) hBne
  have hbstar_S : bstar ∈ S := (Finset.mem_filter.mp hbstar_mem).1
  have hbstar_blk : IsKBlockingPair G rank k μ x bstar := (Finset.mem_filter.mp hbstar_mem).2
  have hadj_xb : G.Adj x bstar := hbstar_blk.1
  have hneq_xb : μ.val x ≠ bstar := hbstar_blk.2.1
  have hxb_ne : x ≠ bstar := G.ne_of_adj hadj_xb
  let μ₁ := blockingMove μ hxb_ne hneq_xb
  have hstep : KBlockingStep G rank k μ μ₁ := ⟨hacc, x, bstar, hbstar_blk, rfl⟩
  have hacc₁ : IsAcceptable G μ₁ := isAcceptable_blockingMove hacc hadj_xb hneq_xb
  have hμx_notS : μ.val x ∉ S := fun hm => hxS (by simpa [μ.2 x] using hclosed (μ.val x) hm)
  have hμ₁_x : μ₁.val x = bstar := by
    change blockingMoveFun μ x bstar x = bstar
    simp [blockingMoveFun]
  have hμ₁_bstar : μ₁.val bstar = x := by
    change blockingMoveFun μ x bstar bstar = x
    simp [blockingMoveFun, hxb_ne.symm]
  -- Helper: any `w ∈ S` with `w ≠ bstar` and `w ≠ μ.val bstar` keeps its partner in `μ₁`
  have hμ₁_other : ∀ {w : α}, w ∈ S → w ≠ bstar → w ≠ μ.val bstar → μ₁.val w = μ.val w := by
    intro w hwS hwb hwm
    have hwx : w ≠ x := fun h => hxS (h ▸ hwS)
    have hwmx : w ≠ μ.val x := fun h => hμx_notS (h ▸ hwS)
    change blockingMoveFun μ x bstar w = μ.val w
    rw [blockingMoveFun, if_neg hwx, if_neg hwb,
      if_neg (by rintro (h | h); exact hwmx h; exact hwm h)]
  -- Helper: `IsKStableOn` on any `S₁ ⊆ insert x S` containing `x, bstar` and excluding `μ bstar` (when matched)
  have hstab_sub : ∀ {S₁ : Finset α}, S₁ ⊆ insert x S → x ∈ S₁ → bstar ∈ S₁ →
      (∀ w ∈ S₁, w ≠ x → w ≠ bstar → w ≠ μ.val bstar) →
      (∀ w ∈ S₁, μ₁.val w ∈ S₁) → IsKStableOn G rank k S₁ μ₁ := by
    intro S₁ hsub hx1 hb1 hno_old hcl1
    refine ⟨hacc₁, hcl1, fun u hu v hv huv => ?_⟩
    have hno_x_blk : ∀ {v' : α}, v' ∈ S₁ → ¬ IsKBlockingPair G rank k μ₁ x v' := by
      intro v' hv' hblk'
      have hv'_ne_x : v' ≠ x := (G.ne_of_adj hblk'.1).symm
      have hv'_S : v' ∈ S := (Finset.mem_insert.mp (hsub hv')).resolve_left hv'_ne_x
      have hv'_ne_b : v' ≠ bstar := fun h => hblk'.2.1 (by rw [hμ₁_x, h])
      have hv'_ne_mb : v' ≠ μ.val bstar := hno_old v' hv' hv'_ne_x hv'_ne_b
      have hμ₁_v' : μ₁.val v' = μ.val v' := hμ₁_other hv'_S hv'_ne_b hv'_ne_mb
      have hμx_ne_v' : μ.val x ≠ v' := fun h => hμx_notS (h ▸ hv'_S)
      have hxv_imp : rank x v' + k ≤ rank x (μ.val x) := by
        have h1 := hblk'.2.2.1; rw [hμ₁_x] at h1
        have h2 := hbstar_blk.2.2.1
        omega
      have hvx_imp : rank v' x + k ≤ rank v' (μ.val v') := by
        have h1 := hblk'.2.2.2; rwa [hμ₁_v'] at h1
      have hblk_old : IsKBlockingPair G rank k μ x v' := ⟨hblk'.1, hμx_ne_v', hxv_imp, hvx_imp⟩
      have hmin := hbstar_min v' (Finset.mem_filter.mpr ⟨hv'_S, hblk_old⟩)
      have h1 := hblk'.2.2.1; rw [hμ₁_x] at h1
      omega
    by_cases hux : u = x
    · subst hux; exact hno_x_blk hv huv
    by_cases hvx : v = x
    · subst hvx
      have hsym : IsKBlockingPair G rank k μ₁ v u :=
        ⟨huv.1.symm, fun h => huv.2.1 (by rw [← h, μ₁.2]), huv.2.2.2, huv.2.2.1⟩
      exact hno_x_blk hu hsym
    -- Both `u, v ∈ S`, and neither got worse from `μ` to `μ₁`
    have huS : u ∈ S := (Finset.mem_insert.mp (hsub hu)).resolve_left hux
    have hvS : v ∈ S := (Finset.mem_insert.mp (hsub hv)).resolve_left hvx
    have hle_u : rank u (μ₁.val u) ≤ rank u (μ.val u) := by
      by_cases hub : u = bstar
      · subst hub; rw [hμ₁_bstar]; have := hbstar_blk.2.2.2; omega
      · rw [hμ₁_other huS hub (hno_old u hu hux hub)]
    have hle_v : rank v (μ₁.val v) ≤ rank v (μ.val v) := by
      by_cases hvb : v = bstar
      · subst hvb; rw [hμ₁_bstar]; have := hbstar_blk.2.2.2; omega
      · rw [hμ₁_other hvS hvb (hno_old v hv hvx hvb)]
    have hneq_old : μ.val u ≠ v := by
      intro heq
      by_cases hub : u = bstar
      · subst hub
        have hvb : v ≠ u := (G.ne_of_adj huv.1).symm
        exact hno_old v hv hvx hvb heq.symm
      · rw [← hμ₁_other huS hub (hno_old u hu hux hub)] at heq
        exact huv.2.1 heq
    exact hstab u huS v hvS
      ⟨huv.1, hneq_old, le_trans huv.2.2.1 hle_u, le_trans huv.2.2.2 hle_v⟩
  -- Split on whether `bstar` was single or matched in `μ`
  refine ⟨μ₁, hstep, ?_⟩
  by_cases hbs : μ.val bstar = bstar
  · left
    refine hstab_sub Finset.Subset.rfl (Finset.mem_insert_self x S)
      (Finset.mem_insert_of_mem hbstar_S) (fun w _ _ hwb => by rwa [hbs]) ?_
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · rw [hμ₁_x]; exact Finset.mem_insert_of_mem hbstar_S
    · by_cases hwb : w = bstar
      · subst hwb; rw [hμ₁_bstar]; exact Finset.mem_insert_self x S
      · rw [hμ₁_other hwS hwb (by rwa [hbs])]
        exact Finset.mem_insert_of_mem (hclosed w hwS)
  · right
    let a₁ := μ.val bstar
    have ha₁_S : a₁ ∈ S := hclosed bstar hbstar_S
    have ha₁_ne_b : a₁ ≠ bstar := hbs
    have ha₁_ne_x : a₁ ≠ x := fun h => hxS (h ▸ ha₁_S)
    have hμ₁_a₁ : μ₁.val a₁ = a₁ := by
      change blockingMoveFun μ x bstar a₁ = a₁
      rw [blockingMoveFun, if_neg ha₁_ne_x, if_neg ha₁_ne_b, if_pos (Or.inr rfl)]
    have hadj_ba : G.Adj bstar a₁ := (hacc bstar).resolve_left hbs
    have hca₁ : c a₁ = c x := bool_eq_of_ne_of_ne (hc bstar a₁ hadj_ba).symm (hc x bstar hadj_xb)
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
    have hstab_er : IsKStableOn G rank k ((insert x S).erase a₁) μ₁ :=
      hstab_sub (Finset.erase_subset a₁ _)
        (Finset.mem_erase.mpr ⟨ha₁_ne_x.symm, Finset.mem_insert_self x S⟩)
        (Finset.mem_erase.mpr ⟨ha₁_ne_b.symm, Finset.mem_insert_of_mem hbstar_S⟩)
        (fun w hw _ _ => (Finset.mem_erase.mp hw).1)
        hcl_er
    refine ⟨a₁, ha₁_S, hμ₁_a₁, hca₁, hstab_er, fun hxsing => ?_⟩
    -- When `μ.val x = x`, `oppRankSum c (c x) rank` strictly decreases!
    unfold oppRankSum
    have hb_in : bstar ∈ Finset.univ.filter (fun z => c z ≠ c x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc x bstar hadj_xb).symm⟩
    refine Finset.sum_lt_sum (fun b hb => ?_) ⟨bstar, hb_in, ?_⟩
    · have hcb : c b ≠ c x := (Finset.mem_filter.mp hb).2
      by_cases hbb : b = bstar
      · subst hbb; rw [hμ₁_bstar]; have := hbstar_blk.2.2.2; omega
      · have hbx : b ≠ x := fun h => hcb (congrArg c h)
        have hba₁ : b ≠ a₁ := fun h => hcb (by rw [h, hca₁])
        have hval : μ₁.val b = μ.val b := by
          change blockingMoveFun μ x bstar b = μ.val b
          rw [blockingMoveFun, if_neg hbx, if_neg hbb,
            if_neg (by rintro (h | h); exact hbx (h.trans hxsing); exact hba₁ h)]
        rw [hval]
    · rw [hμ₁_bstar]; have := hbstar_blk.2.2.2; omega

/-- Inner RVV loop: adding a SINGLE vertex `x ∉ S` reaches a matching `k`-stable on `insert x S`. -/
private theorem rvv_add_single {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    ∀ (m : ℕ) (S : Finset α) (μ : Matching α) (x : α),
      oppRankSum c (c x) rank μ = m →
      IsKStableOn G rank k S μ → x ∉ S → μ.val x = x →
      ∃ μ' : Matching α, KReachable G rank k μ μ' ∧ IsKStableOn G rank k (insert x S) μ' := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S μ x hm hS hxS hxsing
    by_cases hblk : ∃ b ∈ S, IsKBlockingPair G rank k μ x b
    · obtain ⟨μ₁, hstep, hcase⟩ := rvv_one_step hk hc hS hxS hblk
      rcases hcase with hdone | ⟨a₁, ha₁S, ha₁sing, hca₁, hS₁, hdec⟩
      · exact ⟨μ₁, Relation.ReflTransGen.single hstep, hdone⟩
      · have hm₁ : oppRankSum c (c a₁) rank μ₁ < m := by
          rw [hca₁, ← hm]; exact hdec hxsing
        have ha₁_not : a₁ ∉ (insert x S).erase a₁ := Finset.notMem_erase a₁ _
        obtain ⟨μ', hreach, hstab'⟩ :=
          ih (oppRankSum c (c a₁) rank μ₁) hm₁ ((insert x S).erase a₁) μ₁ a₁ rfl hS₁ ha₁_not ha₁sing
        have hins : insert a₁ ((insert x S).erase a₁) = insert x S :=
          Finset.insert_erase (Finset.mem_insert_of_mem ha₁S)
        rw [hins] at hstab'
        exact ⟨μ', Relation.ReflTransGen.head hstep hreach, hstab'⟩
    · -- `x` has no `k`-blocking partner in `S`, so `μ` is already `k`-stable on `insert x S`!
      refine ⟨μ, Relation.ReflTransGen.refl, hS.1, ?_, ?_⟩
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
          · have hsym : IsKBlockingPair G rank k μ v u :=
              ⟨huv.1.symm, fun h => huv.2.1 (by rw [← h, μ.2]), huv.2.2.2, huv.2.2.1⟩
            exact hblk ⟨u, huS, hsym⟩
          · exact hS.2.2 u huS v hvS huv

/-- Outer RVV step: given `IsKStableOn G rank k S μ` with `x ∉ S`, reach a matching `k`-stable
on a strictly larger set `S'` (`S.card < S'.card`). -/
private theorem rvv_extend {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {S : Finset α} {μ : Matching α} (hS : IsKStableOn G rank k S μ)
    {x : α} (hxS : x ∉ S) :
    ∃ (S' : Finset α) (μ' : Matching α),
      S.card < S'.card ∧ KReachable G rank k μ μ' ∧ IsKStableOn G rank k S' μ' := by
  by_cases hxsing : μ.val x = x
  · obtain ⟨μ', hreach, hstab'⟩ := rvv_add_single hk hc _ S μ x rfl hS hxS hxsing
    exact ⟨insert x S, μ', by rw [Finset.card_insert_of_notMem hxS]; omega, hreach, hstab'⟩
  · -- `x` is matched to `y := μ.val x ∉ S`
    let y := μ.val x
    have hyS : y ∉ S := fun hm => hxS (by simpa [y, μ.2 x] using hS.2.1 y hm)
    by_cases hblk_x : ∃ b ∈ S, IsKBlockingPair G rank k μ x b
    · obtain ⟨μ₁, hstep, hcase⟩ := rvv_one_step hk hc hS hxS hblk_x
      rcases hcase with hdone | ⟨a₁, ha₁S, ha₁sing, _, hS₁, _⟩
      · exact ⟨insert x S, μ₁, by rw [Finset.card_insert_of_notMem hxS]; omega,
          Relation.ReflTransGen.single hstep, hdone⟩
      · obtain ⟨μ', hreach, hstab'⟩ :=
          rvv_add_single hk hc _ ((insert x S).erase a₁) μ₁ a₁ rfl hS₁
            (Finset.notMem_erase a₁ _) ha₁sing
        rw [Finset.insert_erase (Finset.mem_insert_of_mem ha₁S)] at hstab'
        exact ⟨insert x S, μ', by rw [Finset.card_insert_of_notMem hxS]; omega,
          Relation.ReflTransGen.head hstep hreach, hstab'⟩
    · by_cases hblk_y : ∃ a ∈ S, IsKBlockingPair G rank k μ y a
      · obtain ⟨μ₁, hstep, hcase⟩ := rvv_one_step hk hc hS hyS hblk_y
        rcases hcase with hdone | ⟨b₁, hb₁S, hb₁sing, _, hS₁, _⟩
        · exact ⟨insert y S, μ₁, by rw [Finset.card_insert_of_notMem hyS]; omega,
            Relation.ReflTransGen.single hstep, hdone⟩
        · obtain ⟨μ', hreach, hstab'⟩ :=
            rvv_add_single hk hc _ ((insert y S).erase b₁) μ₁ b₁ rfl hS₁
              (Finset.notMem_erase b₁ _) hb₁sing
          rw [Finset.insert_erase (Finset.mem_insert_of_mem hb₁S)] at hstab'
          exact ⟨insert y S, μ', by rw [Finset.card_insert_of_notMem hyS]; omega,
            Relation.ReflTransGen.head hstep hreach, hstab'⟩
      · -- Neither `x` nor `y` has a `k`-blocking partner in `S`, and `μ x = y`, so `S ∪ {x, y}` is already `k`-stable!
        let S' := insert x (insert y S)
        have hcard : S.card < S'.card := by
          have hsub : insert y S ⊆ S' := Finset.subset_insert x _
          have h1 : S.card < (insert y S).card := by rw [Finset.card_insert_of_notMem hyS]; omega
          exact lt_of_lt_of_le h1 (Finset.card_le_card hsub)
        refine ⟨S', μ, hcard, Relation.ReflTransGen.refl, hS.1, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw1
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self y S)
          · rcases Finset.mem_insert.mp hw1 with rfl | hwS
            · change μ.val (μ.val x) ∈ S'
              rw [μ.2 x]; exact Finset.mem_insert_self x _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS.2.1 w hwS))
        · intro u hu v hv huv
          have hsym : ∀ {a b}, IsKBlockingPair G rank k μ a b → IsKBlockingPair G rank k μ b a :=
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

/-- **Theorem 3 (Generalized `k`-Roth–Vande Vate, 2-coloring form):**
For every finite simple graph `G` admitting a proper 2-coloring `c : α → Bool`, every
preference function `rank : α → α → ℕ`, and every `k ≥ 1`, `G` weakly `k`-converges from
every acceptable matching. -/
theorem weakConverges_of_two_coloring (G : SimpleGraph α) (rank : α → α → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (c : α → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    WeakConverges G rank k := by
  have hind : ∀ (r : ℕ) (S : Finset α) (μ : Matching α),
      Fintype.card α - S.card = r → IsKStableOn G rank k S μ →
      ∃ μ' : Matching α, KReachable G rank k μ μ' ∧ IsKStable G rank k μ' := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro S μ hr hS
      by_cases hall : S = Finset.univ
      · refine ⟨μ, Relation.ReflTransGen.refl, hS.1, fun u v => ?_⟩
        exact hS.2.2 u (hall ▸ Finset.mem_univ u) v (hall ▸ Finset.mem_univ v)
      · have hne : (Finset.univ \ S).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hall (Finset.eq_univ_iff_forall.mpr fun z => hempty (Finset.mem_univ z))
        obtain ⟨x, hx⟩ := hne
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        obtain ⟨S', μ₁, hcard_lt, hreach1, hS'⟩ := rvv_extend hk hc hS hxS
        have hle : S'.card ≤ Fintype.card α := Finset.card_le_univ S'
        have hr' : Fintype.card α - S'.card < r := by omega
        obtain ⟨μ', hreach2, hstab'⟩ := ih (Fintype.card α - S'.card) hr' S' μ₁ rfl hS'
        exact ⟨μ', hreach1.trans hreach2, hstab'⟩
  intro μ hacc
  exact hind (Fintype.card α) ∅ μ (by simp) ⟨hacc, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩

/-- **Theorem 3 (Generalized `k`-Roth–Vande Vate, `SimpleGraph.IsBipartite` form):**
For every finite bipartite graph `G` (`G.IsBipartite`, i.e., `G.Colorable 2`), every preference
function `rank`, and every `k ≥ 1`, `WeakConverges G rank k` holds. -/
theorem weakConverges_of_isBipartite (G : SimpleGraph α) (hbip : G.IsBipartite)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    WeakConverges G rank k := by
  obtain ⟨col⟩ := hbip
  refine weakConverges_of_two_coloring G rank hk (fun v => decide ((col v).val = 1)) fun u v hadj => ?_
  have hne : col u ≠ col v := col.valid hadj
  have hu := (col u).isLt
  have hv := (col v).isLt
  intro hceq
  apply hne
  apply Fin.ext
  have hiff : (col u).val = 1 ↔ (col v).val = 1 := by
    have := congrArg (fun b => b = true) hceq
    simpa [decide_eq_true_eq] using this
  by_cases h1 : (col u).val = 1
  · have h2 := hiff.mp h1; omega
  · have h2 : (col v).val ≠ 1 := fun h => h1 (hiff.mpr h)
    omega

/-- **Corollary (Weak `k`-convergence from `emptyMatching` on bipartite graphs):** -/
theorem weakConvergesFromEmpty_of_isBipartite (G : SimpleGraph α) (hbip : G.IsBipartite)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    WeakConvergesFromEmpty G rank k :=
  weakConverges_of_isBipartite G hbip rank hk (emptyMatching α) (isAcceptable_emptyMatching G)

end GeneralizedRVV

end Roommates.Convergence.BipartiteWeak
