import Convergence.FragmentBestCore
import Convergence.BipartiteK1TargetCore
import Convergence.FragmentGenConv

/-!
# Best-blocking escapes and dReach transfers on 2-colored graphs

## What is known
- K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`): a blocking pair is a best blocking
  pair for an agent when the agent likes its partner in it more than each other partner with
  whom it could form a blocking pair; the paper says before its Theorem 1 that the theorem
  holds also when only best blocking pairs move (same number of firms and workers, complete
  lists).
- `Convergence.FragmentBestCore`: defines `IsBestBlockingFor`, `IsBestBlockingPair`,
  `BestBlockingStep`, `BestReachable`.
- `Convergence.BipartiteK1TargetCore`: defines `dEdgeStep` and `dReach`.
- `Convergence.FragmentGenSound` (`breakPairMatching`) and `Convergence.FragmentGenConv`
  (`stable_matched_iff`): the matching with one pair broken, and the statement that all
  `1`-stable matchings have the same matched agents.
- The breakmarriage step with best blocking pairs is in `Convergence.FragmentBestMarriage`.

## What is in Lean
- `pred_bestReach_breakPair_of_not_guarded`: if no non-trivial guarded fragment exists and
  `μ₁ ≠ μ₂` are `1`-stable, any `1`-blocking predecessor of `μ₁` reaches `breakPairMatching μ₁ v`
  for some matched `v` via `BestReachable` (using the private helper `two_step_escape_best`).
- `breakPair_bestReach_of_dReach`: transfers a broken pair along any `dReach` path using two
  `BestBlockingStep`s per `dEdgeStep` (via `two_step_escape_best`).

## What is not in Lean
- No explicit bound on the number of best-blocking steps along a `dReach` transfer is proved in
  Lean.

## Limits
- Applies to finite 2-colored simple graphs with strict profiles (`GraphProfile G`) and `k = 1`.
-/

namespace Roommates.Convergence.FragmentBest

open Roommates
open Roommates.Convergence
open Roommates.Convergence.BipartiteK1Target
open Roommates.Convergence.FragmentGen
open Roommates.Convergence.FragmentGenConv

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private theorem blockingMove_apply_old_of_ne {μ : Matching α} {i j x : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (hxi : x ≠ i) (hxj : x ≠ j)
    (hold : x = μ.val i ∨ x = μ.val j) :
    (blockingMove μ hij hneq).val x = x := by
  change blockingMoveFun μ i j x = x
  simp [blockingMoveFun, hxi, hxj, hold]

omit [Fintype α] in
private theorem blockingMove_symm (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2 j])) := by
  apply Subtype.ext; ext x
  change blockingMoveFun μ i j x = blockingMoveFun μ j i x
  unfold blockingMoveFun
  by_cases hxi : x = i
  · subst hxi; simp [hij]
  by_cases hxj : x = j
  · subst hxj; simp [hij.symm]
  simp [hxi, hxj, or_comm]

omit [Fintype α] [DecidableEq α] in
private theorem isKBlockingPair_symm {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} {i j : α} (hb : IsKBlockingPair G rank k μ i j) :
    IsKBlockingPair G rank k μ j i :=
  ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2 j]), hb.2.2.2, hb.2.2.1⟩

omit [Fintype α] in
private theorem breakPairMatching_partner (μ : Matching α) (v : α) :
    breakPairMatching μ (μ.val v) = breakPairMatching μ v := by
  apply Subtype.ext; ext x
  change breakPairFun μ (μ.val v) x = breakPairFun μ v x
  simp [breakPairFun, μ.2 v, or_comm]

private theorem two_step_escape_best {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {μ₁ M_prev : Matching α} {a b v : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hacc : IsAcceptable G M_prev)
    (hb : IsKBlockingPair G p.rank 1 M_prev a b)
    (hμ₁ : μ₁ = blockingMove M_prev (G.ne_of_adj hb.1) hb.2.1)
    (hv_m : μ₁.val v ≠ v) (hva : v ≠ a) (hvb : v ≠ b) (hadv : G.Adj v b)
    (hrv : p.rank v b < p.rank v (μ₁.val v))
    (hgb : M_prev.val b = b ∨ p.rank b v < p.rank b (M_prev.val b)) :
    BestReachable G p.rank M_prev (breakPairMatching μ₁ v) := by
  have hab : a ≠ b := G.ne_of_adj hb.1
  have hnm : M_prev.val a ≠ b := hb.2.1
  have hμ₁_a : μ₁.val a = b := by rw [hμ₁]; exact blockingMove_apply_left M_prev hab hnm
  have hμ₁_b : μ₁.val b = a := by rw [hμ₁]; exact blockingMove_apply_right M_prev hab hnm
  have hv_ne_ma : v ≠ M_prev.val a := fun h => hv_m (by
    rw [hμ₁]; exact blockingMove_apply_old_of_ne hab hnm hva hvb (Or.inl h))
  have hv_ne_mb : v ≠ M_prev.val b := fun h => hv_m (by
    rw [hμ₁]; exact blockingMove_apply_old_of_ne hab hnm hva hvb (Or.inr h))
  have hMp_v : M_prev.val v = μ₁.val v := by
    rw [hμ₁, blockingMove_apply_other M_prev hab hnm hva hvb hv_ne_ma hv_ne_mb]
  have hμ₁_v_ne_b : μ₁.val v ≠ b := fun h => hva (by rw [← hμ₁_b, ← h, μ₁.2 v])
  have hμ₁_v_ne_a : μ₁.val v ≠ a := fun h => hvb (by rw [← hμ₁_a, ← h, μ₁.2 v])
  have hb1 : IsKBlockingPair G p.rank 1 M_prev v b := by
    refine ⟨hadv, by rw [hMp_v]; exact hμ₁_v_ne_b, by rw [hMp_v]; omega, ?_⟩
    rcases hgb with h | h
    · rw [h]; have := p.rank_lt_self hadv.symm; omega
    · omega
  have hbest1 : IsBestBlockingFor G p.rank M_prev v b := by
    refine ⟨hb1, fun x hbx => ?_⟩
    by_cases hxb : x = b
    · subst x; exact le_rfl
    · exfalso
      have hcx_cb : c x = c b := by
        have h1 := hc v x hbx.1; have h2 := hc v b hadv
        cases hx : c x <;> cases hb' : c b <;> cases hv' : c v <;> simp_all
      have hxa : x ≠ a := fun h => by
        have := hc a b hb.1; rw [← h, hcx_cb] at this; exact this rfl
      have hx_ne_mb : x ≠ M_prev.val b := by
        intro h
        by_cases hmb : M_prev.val b = b
        · exact hxb (h.trans hmb)
        · have hadj_b := (hacc b).resolve_left hmb
          have := hc b (M_prev.val b) hadj_b; rw [← h, hcx_cb] at this; exact this rfl
      by_cases hx_ma : x = M_prev.val a
      · have hμ₁_x : μ₁.val x = x := by
          rw [hμ₁]; exact blockingMove_apply_old_of_ne hab hnm hxa hxb (Or.inl hx_ma)
        have hne_vx : μ₁.val v ≠ x := fun h => (G.ne_of_adj hbx.1) (by rw [← hμ₁_x, ← h, μ₁.2 v])
        have hlt_x : p.rank x v < p.rank x (μ₁.val x) := by rw [hμ₁_x]; exact p.rank_lt_self hbx.1.symm
        exact hstab₁.2 v x ⟨hbx.1, hne_vx, by rw [← hMp_v]; exact hbx.2.2.1, by omega⟩
      · have hMp_x : M_prev.val x = μ₁.val x := by
          rw [hμ₁, blockingMove_apply_other M_prev hab hnm hxa hxb hx_ma hx_ne_mb]
        exact hstab₁.2 v x ⟨hbx.1, by rw [← hMp_v]; exact hbx.2.1,
          by rw [← hMp_v]; exact hbx.2.2.1, by rw [← hMp_x]; exact hbx.2.2.2⟩
  let M₁ := blockingMove M_prev (G.ne_of_adj hb1.1) hb1.2.1
  have hstep1 : BestBlockingStep G p.rank M_prev M₁ := ⟨hacc, v, b, Or.inl hbest1, rfl⟩
  have hM1_b : M₁.val b = v := blockingMove_apply_right M_prev (G.ne_of_adj hb1.1) hb1.2.1
  have ha_ne_mv : a ≠ M_prev.val v := fun h => hμ₁_v_ne_a (hMp_v ▸ h.symm)
  have ha_ne_mb : a ≠ M_prev.val b := fun h => hnm (by rw [h, M_prev.2 b])
  have hM1_a : M₁.val a = M_prev.val a :=
    blockingMove_apply_other M_prev (G.ne_of_adj hb1.1) hb1.2.1 hva.symm hab ha_ne_mv ha_ne_mb
  have hba_lt_bv : p.rank b a < p.rank b v := by
    have hle : p.rank b a ≤ p.rank b v := by
      by_contra hgt; push_neg at hgt
      exact hstab₁.2 v b ⟨hadv, hμ₁_v_ne_b, by omega, by rw [hμ₁_b]; omega⟩
    have hne_rk : p.rank b a ≠ p.rank b v :=
      fun h => hva.symm (p.rank_inj b a v hb.1.symm hadv.symm h)
    omega
  have hb2 : IsKBlockingPair G p.rank 1 M₁ a b :=
    ⟨hb.1, by rw [hM1_a]; exact hnm, by rw [hM1_a]; exact hb.2.2.1, by rw [hM1_b]; omega⟩
  have hbest2 : IsBestBlockingFor G p.rank M₁ b a := by
    refine ⟨isKBlockingPair_symm hb2, fun y hby => ?_⟩
    by_cases hya : y = a
    · subst y; exact le_rfl
    · have hyb : y ≠ b := G.ne_of_adj hby.1.symm
      have hyv : y ≠ v := fun h => hby.2.1 (by rw [hM1_b, h])
      have hy_ne_mb : y ≠ M_prev.val b := by
        intro h
        rcases hgb with hmb | hlt
        · exact hyb (h.trans hmb)
        · have h1 := hby.2.2.1; rw [hM1_b, h] at h1; omega
      have hcy_ca : c y = c a := by
        have h1 := hc b y hby.1; have h2 := hc a b hb.1
        cases hy : c y <;> cases ha' : c a <;> cases hb' : c b <;> simp_all
      have hy_ne_mv : y ≠ M_prev.val v := by
        rw [hMp_v]; intro h
        have hadj_v := (hstab₁.1 v).resolve_left hv_m
        have h1 := hc v (μ₁.val v) hadj_v; have h2 := hc v b hadv; have h3 := hc b y hby.1
        rw [← h] at h1; cases hy : c y <;> cases hv' : c v <;> cases hb' : c b <;> simp_all
      have hy_ne_ma : y ≠ M_prev.val a := by
        intro h
        by_cases hma : M_prev.val a = a
        · exact hya (h.trans hma)
        · have hadj_a := (hacc a).resolve_left hma
          have := hc a (M_prev.val a) hadj_a; rw [← h, hcy_ca] at this; exact this rfl
      have hM1_y : M₁.val y = μ₁.val y := by
        rw [blockingMove_apply_other M_prev (G.ne_of_adj hb1.1) hb1.2.1 hyv hyb hy_ne_mv hy_ne_mb,
          hμ₁, blockingMove_apply_other M_prev hab hnm hya hyb hy_ne_ma hy_ne_mb]
      by_contra hgt; push_neg at hgt
      exact hstab₁.2 b y ⟨hby.1, by rw [hμ₁_b]; exact fun h => hya h.symm,
        by rw [hμ₁_b]; omega, by rw [← hM1_y]; exact hby.2.2.2⟩
  let M₂ := blockingMove M₁ hab hb2.2.1
  have hstep2 : BestBlockingStep G p.rank M₁ M₂ := ⟨hstep1.isAcceptable_right, a, b, Or.inr hbest2, rfl⟩
  have hM2_eq : M₂ = breakPairMatching μ₁ v := by
    apply Subtype.ext; ext x
    change M₂.val x = breakPairFun μ₁ v x
    unfold breakPairFun
    by_cases hxv : x = v
    · subst x; simp [M₂, blockingMove_apply_old_of_ne hab hb2.2.1 hva hvb (Or.inr hM1_b.symm)]
    by_cases hxmv : x = μ₁.val v
    · subst x
      have hM1_mv : M₁.val (μ₁.val v) = μ₁.val v :=
        blockingMove_apply_old_of_ne (G.ne_of_adj hb1.1) hb1.2.1 hv_m
          hμ₁_v_ne_b (Or.inl hMp_v.symm)
      have hne1 : μ₁.val v ≠ M₁.val a := by
        rw [hM1_a]; intro h
        have hfix : μ₁.val (μ₁.val v) = μ₁.val v := by
          have h0 := blockingMove_apply_old_of_ne hab hnm hμ₁_v_ne_a hμ₁_v_ne_b (Or.inl h)
          rwa [← hμ₁] at h0
        rw [μ₁.2 v] at hfix; exact hv_m hfix.symm
      have hne2 : μ₁.val v ≠ M₁.val b := by rw [hM1_b]; exact hv_m
      simp [M₂, blockingMove_apply_other M₁ hab hb2.2.1 hμ₁_v_ne_a hμ₁_v_ne_b hne1 hne2, hM1_mv]
    simp only [hxv, hxmv, or_self, ↓reduceIte]
    by_cases hxa : x = a
    · subst x; rw [hμ₁_a]; exact blockingMove_apply_left M₁ hab hb2.2.1
    by_cases hxb : x = b
    · subst x; rw [hμ₁_b]; exact blockingMove_apply_right M₁ hab hb2.2.1
    by_cases hx_ma : x = M_prev.val a
    · rw [hμ₁, blockingMove_apply_old_of_ne hab hnm hxa hxb (Or.inl hx_ma)]
      exact blockingMove_apply_old_of_ne hab hb2.2.1 hxa hxb (Or.inl (hM1_a.symm ▸ hx_ma))
    by_cases hx_mb : x = M_prev.val b
    · have hM1_x : M₁.val x = x :=
        blockingMove_apply_old_of_ne (G.ne_of_adj hb1.1) hb1.2.1 hxv hxb (Or.inr hx_mb)
      have hne_m1a : x ≠ M₁.val a := by rwa [hM1_a]
      have hne_m1b : x ≠ M₁.val b := by rwa [hM1_b]
      rw [hμ₁, blockingMove_apply_old_of_ne hab hnm hxa hxb (Or.inr hx_mb),
        blockingMove_apply_other M₁ hab hb2.2.1 hxa hxb hne_m1a hne_m1b, hM1_x]
    have hne_m1a : x ≠ M₁.val a := by rwa [hM1_a]
    have hne_m1b : x ≠ M₁.val b := by rwa [hM1_b]
    have hne_mv : x ≠ M_prev.val v := by rwa [hMp_v]
    rw [blockingMove_apply_other M₁ hab hb2.2.1 hxa hxb hne_m1a hne_m1b,
      blockingMove_apply_other M_prev (G.ne_of_adj hb1.1) hb1.2.1 hxv hxb hne_mv hx_mb,
      hμ₁, blockingMove_apply_other M_prev hab hnm hxa hxb hx_ma hx_mb]
  rw [← hM2_eq]
  exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2)

omit [DecidableEq α] in
private theorem exists_other_diff_firm {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {μ₁ μ₂ : Matching α}
    (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂) (hne : μ₁ ≠ μ₂)
    {fStar : α} (hfStar : fStar ∈ firms c) (hmf : μ₁.val fStar ≠ fStar) :
    ∃ f ∈ firms c, μ₁.val f ≠ f ∧ f ≠ fStar ∧ μ₂.val f ≠ μ₁.val f := by
  by_contra hall; push_neg at hall
  have hsame := stable_matched_iff h1 h2
  have hagree_fStar : μ₂.val fStar = μ₁.val fStar := by
    by_contra hdiff
    have hm2f : μ₂.val fStar ≠ fStar := (hsame fStar).mp hmf
    set w := μ₂.val fStar
    have hm2w : μ₂.val w ≠ w := fun h => hm2f (by rw [← h, μ₂.2 fStar])
    have hm1w : μ₁.val w ≠ w := (hsame w).mpr hm2w
    set f := μ₁.val w
    have hadj_wf : G.Adj w f := (h1.1 w).resolve_left hm1w
    have hadj_fw2 : G.Adj fStar w := (h2.1 fStar).resolve_left hm2f
    have hcw : c w = false := by have := hc fStar w hadj_fw2; have := mem_firms.mp hfStar; cases hw : c w <;> simp_all
    have hcf : f ∈ firms c := by have := hc w f hadj_wf; exact mem_firms.mpr (by cases hf : c f <;> simp_all)
    have hfn : f ≠ fStar := fun h => hdiff (by rw [← h, μ₁.2 w])
    have heq := hall f hcf (fun h => hm1w (by rw [← h, μ₁.2 w])) hfn
    rw [μ₁.2 w] at heq; exact hfn (by rw [← μ₂.2 f, heq, μ₂.2 fStar])
  have hagree_firms : ∀ f ∈ firms c, μ₂.val f = μ₁.val f := by
    intro f hf
    by_cases hfix : μ₁.val f = f
    · have hfix2 : μ₂.val f = f := by by_contra hm2; exact ((hsame f).mpr hm2) hfix
      rw [hfix, hfix2]
    · by_cases heq : f = fStar
      · subst heq; exact hagree_fStar
      · exact hall f hf hfix heq
  apply hne; apply Subtype.ext; ext x
  cases hcx : c x
  · by_cases hfix : μ₁.val x = x
    · have hfix2 : μ₂.val x = x := by by_contra hm2; exact ((hsame x).mpr hm2) hfix
      rw [hfix, hfix2]
    · have hadj : G.Adj x (μ₁.val x) := (h1.1 x).resolve_left hfix
      have hfm : μ₁.val x ∈ firms c := by
        have := hc x (μ₁.val x) hadj; exact mem_firms.mpr (by cases hf : c (μ₁.val x) <;> simp_all)
      have h := hagree_firms (μ₁.val x) hfm; rw [μ₁.2 x] at h
      calc μ₁.val x = μ₂.val (μ₂.val (μ₁.val x)) := (μ₂.2 (μ₁.val x)).symm
        _ = μ₂.val x := by rw [h]
  · exact (hagree_firms x (mem_firms.mpr hcx)).symm

/-- From any `1`-blocking predecessor `M_prev` of a `1`-stable matching `μ₁` (when another
`1`-stable matching `μ₂ ≠ μ₁` exists and there is no non-trivial guarded fragment), two
best-blocking steps reach `breakPairMatching μ₁ v` for some matched vertex `v`. -/
theorem pred_bestReach_breakPair_of_not_guarded {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    (hnoG : ¬ HasNontrivialGuardedFragment G c p)
    {μ₁ μ₂ M_prev : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab₂ : IsKStable G p.rank 1 μ₂) (hne : μ₁ ≠ μ₂)
    (hstep : KBlockingStep G p.rank 1 M_prev μ₁) :
    ∃ v : α, μ₁.val v ≠ v ∧ BestReachable G p.rank M_prev (breakPairMatching μ₁ v) := by
  rcases hstep with ⟨hacc, i, j, hb, hμ₁⟩
  have horient : ∃ fStar wStar : α, fStar ∈ firms c ∧ wStar ∈ workers c ∧
      ∃ hbf : IsKBlockingPair G p.rank 1 M_prev fStar wStar,
        μ₁ = blockingMove M_prev (G.ne_of_adj hbf.1) hbf.2.1 := by
    cases hci : c i
    · have hcj : c j = true := by have := hc i j hb.1; cases h : c j <;> simp_all
      exact ⟨j, i, mem_firms.mpr hcj, mem_workers.mpr hci, isKBlockingPair_symm hb,
        hμ₁.trans (blockingMove_symm M_prev (G.ne_of_adj hb.1) hb.2.1)⟩
    · have hcj : c j = false := by have := hc i j hb.1; cases h : c j <;> simp_all
      exact ⟨i, j, mem_firms.mpr hci, mem_workers.mpr hcj, hb, hμ₁⟩
  rcases horient with ⟨fStar, wStar, hfStar, hwStar, hbf, hμ₁f⟩
  have hfw : fStar ≠ wStar := G.ne_of_adj hbf.1
  have hμ₁_f : μ₁.val fStar = wStar := by rw [hμ₁f]; exact blockingMove_apply_left M_prev hfw hbf.2.1
  have hμ₁_w : μ₁.val wStar = fStar := by rw [hμ₁f]; exact blockingMove_apply_right M_prev hfw hbf.2.1
  obtain ⟨f₀, hf₀, hmf₀, hfn₀, hdiff₀⟩ :=
    exists_other_diff_firm hc hstab₁ hstab₂ hne hfStar (by rw [hμ₁_f]; exact hfw.symm)
  set uW := M_prev.val fStar
  set uF := M_prev.val wStar
  have huF_g : uF = wStar ∨ (uF ∈ firms c ∧ μ₁.val uF = uF ∧ G.Adj uF wStar) := by
    by_cases h : uF = wStar
    · exact Or.inl h
    · right
      have hadj : G.Adj wStar uF := (hacc wStar).resolve_left h
      have hcf : uF ∈ firms c := by
        have := hc wStar uF hadj; have := mem_workers.mp hwStar
        exact mem_firms.mpr (by cases hx : c uF <;> simp_all)
      have huF_ne_f : uF ≠ fStar := fun heq => hbf.2.1 (by rw [← heq, M_prev.2 wStar])
      have hfix : μ₁.val uF = uF := by
        rw [hμ₁f]; exact blockingMove_apply_old_of_ne hfw hbf.2.1 huF_ne_f h (Or.inr rfl)
      exact ⟨hcf, hfix, hadj.symm⟩
  have huW_g : uW = fStar ∨ (uW ∈ workers c ∧ μ₁.val uW = uW ∧ G.Adj fStar uW) := by
    by_cases h : uW = fStar
    · exact Or.inl h
    · right
      have hadj : G.Adj fStar uW := (hacc fStar).resolve_left h
      have hcw : uW ∈ workers c := by
        have := hc fStar uW hadj; have := mem_firms.mp hfStar
        exact mem_workers.mpr (by cases hx : c uW <;> simp_all)
      have hfix : μ₁.val uW = uW := by
        rw [hμ₁f]; exact blockingMove_apply_old_of_ne hfw hbf.2.1 h hbf.2.1 (Or.inl rfl)
      exact ⟨hcw, hfix, hadj⟩
  have hnotG : ¬ IsGuardedFragment G c p μ₁ fStar wStar uF uW := fun hG =>
    hnoG ⟨μ₁, μ₂, fStar, wStar, uF, uW, hG, hstab₂, f₀, hf₀, hmf₀, hfn₀, hdiff₀⟩
  by_cases hfg : ∀ f ∈ firms c, μ₁.val f ≠ f → f ≠ fStar → G.Adj f wStar →
      p.rank f wStar < p.rank f (μ₁.val f) → uF ≠ wStar ∧ p.rank wStar uF < p.rank wStar f
  · have hnotw : ¬ ∀ w ∈ workers c, μ₁.val w ≠ w → w ≠ wStar → G.Adj fStar w →
        p.rank w fStar < p.rank w (μ₁.val w) → uW ≠ fStar ∧ p.rank fStar uW < p.rank fStar w :=
      fun hwg => hnotG ⟨hstab₁, hfStar, hwStar, hμ₁_f, ⟨f₀, hf₀, hmf₀, hfn₀⟩, huF_g, huW_g, hfg, hwg⟩
    push_neg at hnotw
    rcases hnotw with ⟨w, _, hmw, hwn, hadj, hrw, hfail⟩
    have hgb : M_prev.val fStar = fStar ∨ p.rank fStar w < p.rank fStar (M_prev.val fStar) := by
      rcases huW_g with h | ⟨_, hfix, hadj_u⟩
      · exact Or.inl h
      · right
        have hne_wu : w ≠ uW := fun heq => hmw (heq ▸ hfix)
        have hle := hfail (fun heq => by rw [heq] at hfix; exact hfw.symm (hμ₁_f.symm.trans hfix))
        have hrne : p.rank fStar w ≠ p.rank fStar uW :=
          fun heq => hne_wu (p.rank_inj fStar w uW hadj hadj_u heq)
        change p.rank fStar w < p.rank fStar uW; omega
    exact ⟨w, hmw, two_step_escape_best hc hstab₁ hacc (isKBlockingPair_symm hbf)
      (hμ₁f.trans (blockingMove_symm M_prev hfw hbf.2.1))
      hmw hwn (G.ne_of_adj hadj).symm hadj.symm hrw hgb⟩
  · push_neg at hfg
    rcases hfg with ⟨f, _, hmf, hfn, hadj, hrf, hfail⟩
    have hgb : M_prev.val wStar = wStar ∨ p.rank wStar f < p.rank wStar (M_prev.val wStar) := by
      rcases huF_g with h | ⟨_, hfix, hadj_u⟩
      · exact Or.inl h
      · right
        have hne_fu : f ≠ uF := fun heq => hmf (heq ▸ hfix)
        have hle := hfail (fun heq => by rw [heq] at hfix; exact hfw (hμ₁_w.symm.trans hfix))
        have hrne : p.rank wStar f ≠ p.rank wStar uF :=
          fun heq => hne_fu (p.rank_inj wStar f uF hadj.symm hadj_u.symm heq)
        change p.rank wStar f < p.rank wStar uF; omega
    exact ⟨f, hmf, two_step_escape_best hc hstab₁ hacc hbf hμ₁f
      hmf hfn (G.ne_of_adj hadj) hadj hrf hgb⟩

/-- Moving a broken pair across one `dEdgeStep` takes two best-blocking steps. -/
private theorem breakPair_dEdgeStep_best {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    {μ₁ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁)
    {y z : α} (hstep : dEdgeStep G p μ₁ y z) :
    BestReachable G p.rank (breakPairMatching μ₁ y) (breakPairMatching μ₁ z) := by
  rcases hstep with ⟨hy, hz, hzy, hzmy, b, hb_or, u, hu_or, hadj, hlt⟩
  have hby : breakPairMatching μ₁ y = breakPairMatching μ₁ b := by
    rcases hb_or with rfl | rfl
    · rfl
    · exact (breakPairMatching_partner μ₁ y).symm
  have huz : breakPairMatching μ₁ z = breakPairMatching μ₁ u := by
    rcases hu_or with rfl | rfl
    · rfl
    · exact (breakPairMatching_partner μ₁ z).symm
  rw [hby, huz]
  have hbm : μ₁.val b ≠ b := by
    rcases hb_or with rfl | rfl
    · exact hy
    · exact fun h => hy (by rw [← h, μ₁.2 y])
  have hum : μ₁.val u ≠ u := by
    rcases hu_or with rfl | rfl
    · exact hz
    · exact fun h => hz (by rw [← h, μ₁.2 z])
  set a := μ₁.val b
  set M_prev := breakPairMatching μ₁ b
  have hacc : IsAcceptable G M_prev := by
    intro x; change breakPairFun μ₁ b x = x ∨ G.Adj x (breakPairFun μ₁ b x)
    unfold breakPairFun; split_ifs
    · exact Or.inl rfl
    · exact hstab₁.1 x
  have hadj_ab : G.Adj a b := ((hstab₁.1 b).resolve_left hbm).symm
  have hMa : M_prev.val a = a := by change breakPairFun μ₁ b a = a; simp [breakPairFun, a]
  have hMb : M_prev.val b = b := by change breakPairFun μ₁ b b = b; simp [breakPairFun]
  have hb_bp : IsKBlockingPair G p.rank 1 M_prev a b := by
    refine ⟨hadj_ab, by rw [hMa]; exact G.ne_of_adj hadj_ab, ?_, ?_⟩
    · rw [hMa]; have := p.rank_lt_self hadj_ab; omega
    · rw [hMb]; have := p.rank_lt_self hadj_ab.symm; omega
  have hμ₁_eq : μ₁ = blockingMove M_prev (G.ne_of_adj hb_bp.1) hb_bp.2.1 := by
    apply Subtype.ext; ext x
    change μ₁.val x = blockingMoveFun M_prev a b x
    unfold blockingMoveFun
    by_cases hxa : x = a
    · subst x; simp [a, μ₁.2 b]
    by_cases hxb : x = b
    · subst x; simp [a, G.ne_of_adj hadj_ab.symm]
    have hx_ne : ¬ (x = b ∨ x = a) := by tauto
    have hMx : M_prev.val x = μ₁.val x := by
      change breakPairFun μ₁ b x = μ₁.val x; simp [breakPairFun, a, hxb, hxa]
    simp [hxa, hxb, hMa, hMb, hMx]
  have hub : u ≠ b := G.ne_of_adj hadj.symm
  have hua : u ≠ a := by
    change u ≠ μ₁.val b
    rcases hb_or with rfl | rfl <;> rcases hu_or with rfl | rfl
    · exact hzmy
    · intro h; exact hzy (by rw [← μ₁.2 z, h, μ₁.2 b])
    · simpa [μ₁.2 y] using hzy
    · intro h; exact hzmy (by rw [← μ₁.2 z, h, μ₁.2 y])
  exact two_step_escape_best hc hstab₁ hacc hb_bp hμ₁_eq hum hua hub hadj.symm hlt (Or.inl hMb)

/-- Moving a broken pair along any `dReach` path uses only best-blocking steps. -/
theorem breakPair_bestReach_of_dReach {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    {μ₁ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁)
    {v x : α} (hreach : dReach G p μ₁ {v, μ₁.val v} x) :
    BestReachable G p.rank (breakPairMatching μ₁ v) (breakPairMatching μ₁ x) := by
  rcases hreach with ⟨a, ha, hrt⟩
  have hstart : breakPairMatching μ₁ v = breakPairMatching μ₁ a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · rfl
    · exact (breakPairMatching_partner μ₁ v).symm
  rw [hstart]
  induction hrt with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (breakPair_dEdgeStep_best hc hstab₁ hstep)

end Roommates.Convergence.FragmentBest
