import Convergence.RoommatesAnyCore
import Convergence.RoommatesAnySound
import Convergence.BipartiteK1Target
import Convergence.NearestStable
import Convergence.FragmentGenConv

/-!
# Completeness of Roommates Fragments for Universal 1-Blocking Reachability

Proves that on any finite simple graph `G` with strict preference profile `p`, if
`¬ HasRoommatesFragment G p`, then every acceptable unstable matching reaches every
`1`-stable matching in at most `Fintype.card α ^ 2 / 4 + 2 * Fintype.card α + 2`
`1`-blocking moves. Rests on `Convergence.NearestStable`, `Convergence.BipartiteK1Target`,
and `stable_matched_iff`.
-/

namespace Roommates.Convergence.RoommatesAny

open Roommates
open Roommates.Convergence
open Roommates.Convergence.BipartiteK1Target
open Roommates.Convergence.FragmentGenConv

section Completeness

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem exists_other_diff_vert {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ₂ : Matching α}
    (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂) (hne : μ₁ ≠ μ₂)
    {a b : α} (hab : a ≠ b) (hμab : μ₁.val a = b) :
    ∃ x : α, μ₁.val x ≠ x ∧ x ≠ a ∧ x ≠ b ∧ μ₂.val x ≠ μ₁.val x := by
  by_contra hall
  push_neg at hall
  have hsame := stable_matched_iff h1 h2
  have hμba : μ₁.val b = a := by rw [← hμab, μ₁.2 a]
  have hagree_a : μ₂.val a = b := by
    have hm2a : μ₂.val a ≠ a := (hsame a).mp (by rw [hμab]; exact hab.symm)
    by_contra hdiff
    set y := μ₂.val a
    have hm2y : μ₂.val y ≠ y := fun h => hm2a (by rw [← h, μ₂.2 a])
    have hm1y : μ₁.val y ≠ y := (hsame y).mpr hm2y
    have hya : y ≠ a := hm2a
    have hyb : y ≠ b := hdiff
    have heq := hall y hm1y hya hyb
    rw [show μ₂.val y = a from μ₂.2 a] at heq
    exact hyb (by rw [← hμab, heq, μ₁.2 y])
  have hagree_b : μ₂.val b = a := by rw [← hagree_a, μ₂.2 a]
  apply hne; apply Subtype.ext; ext x
  by_cases hxa : x = a
  · subst x; rw [hμab, hagree_a]
  by_cases hxb : x = b
  · subst x; rw [hμba, hagree_b]
  by_cases hfix : μ₁.val x = x
  · have hfix2 : μ₂.val x = x := by by_contra hm2; exact ((hsame x).mpr hm2) hfix
    rw [hfix, hfix2]
  · exact (hall x hfix hxa hxb).symm

omit [Fintype α] in
private theorem blockingMove_apply_old_of_ne {μ : Matching α} {i j x : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (hxi : x ≠ i) (hxj : x ≠ j)
    (hold : x = μ.val i ∨ x = μ.val j) :
    (blockingMove μ hij hneq).val x = x := by
  simp [blockingMove, blockingMoveFun, hxi, hxj, hold]

omit [Fintype α] in
private theorem blockingMove_symm (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2 j])) := by
  apply Subtype.ext; ext x
  change blockingMoveFun μ i j x = blockingMoveFun μ j i x
  unfold blockingMoveFun
  by_cases hxi : x = i
  · subst x; simp [hij]
  by_cases hxj : x = j
  · subst x; simp [hij.symm]
  simp [hxi, hxj, or_comm]

omit [Fintype α] [DecidableEq α] in
private theorem isKBlockingPair_symm {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} {i j : α} (hb : IsKBlockingPair G rank k μ i j) :
    IsKBlockingPair G rank k μ j i :=
  ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2 j]), hb.2.2.2, hb.2.2.1⟩

private theorem two_step_escape_to_submatching {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ M_prev : Matching α} {a b v : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hacc : IsAcceptable G M_prev)
    (hb : IsKBlockingPair G p.rank 1 M_prev a b)
    (hμ₁ : μ₁ = blockingMove M_prev (G.ne_of_adj hb.1) hb.2.1)
    (hv_m : μ₁.val v ≠ v) (hva : v ≠ a) (hvb : v ≠ b) (hadv : G.Adj v b)
    (hrv : p.rank v b < p.rank v (μ₁.val v))
    (hgb : M_prev.val b = b ∨ p.rank b v < p.rank b (M_prev.val b)) :
    ∃ M₂ : Matching α,
      KReachableIn G p.rank 1 2 M_prev M₂ ∧
      IsSubmatching M₂ μ₁ ∧ (missingVerts μ₁ M₂).Nonempty := by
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
  have hb1 : IsKBlockingPair G p.rank 1 M_prev v b := by
    refine ⟨hadv, by rw [hMp_v]; exact hμ₁_v_ne_b, by rw [hMp_v]; omega, ?_⟩
    rcases hgb with h | h
    · rw [h]; have := p.rank_lt_self hadv.symm; omega
    · omega
  let M₁ := blockingMove M_prev (G.ne_of_adj hb1.1) hb1.2.1
  have hstep1 : KBlockingStep G p.rank 1 M_prev M₁ := ⟨hacc, v, b, hb1, rfl⟩
  have hM1_b : M₁.val b = v := blockingMove_apply_right M_prev (G.ne_of_adj hb1.1) hb1.2.1
  have hM1_a : M₁.val a = M_prev.val a := by
    have ha_ne_mv : a ≠ M_prev.val v := fun h => hvb (by rw [hMp_v] at h; rw [← hμ₁_a, h, μ₁.2 v])
    have ha_ne_mb : a ≠ M_prev.val b := fun h => hnm (by rw [h, M_prev.2 b])
    exact blockingMove_apply_other M_prev (G.ne_of_adj hb1.1) hb1.2.1
      hva.symm hab ha_ne_mv ha_ne_mb
  have hba_lt_bv : p.rank b a < p.rank b v := by
    have hle : p.rank b a ≤ p.rank b v := by
      by_contra hgt; push_neg at hgt
      exact hstab₁.2 v b ⟨hadv, hμ₁_v_ne_b, by omega, by rw [hμ₁_b]; omega⟩
    have hne_rk : p.rank b a ≠ p.rank b v :=
      fun h => hva.symm (p.rank_inj b a v hb.1.symm hadv.symm h)
    omega
  have hb2 : IsKBlockingPair G p.rank 1 M₁ a b :=
    ⟨hb.1, by rw [hM1_a]; exact hnm, by rw [hM1_a]; exact hb.2.2.1, by rw [hM1_b]; omega⟩
  let M₂ := blockingMove M₁ (G.ne_of_adj hb2.1) hb2.2.1
  have hstep2 : KBlockingStep G p.rank 1 M₁ M₂ := ⟨hstep1.isAcceptable_right, a, b, hb2, rfl⟩
  have hM2_v : M₂.val v = v :=
    blockingMove_apply_old_of_ne hab hb2.2.1 hva hvb (Or.inr hM1_b.symm)
  refine ⟨M₂, kReachableIn_head hstep1 (kReachableIn_single hstep2), ?_,
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_m, hM2_v⟩⟩⟩
  intro x hx
  by_cases hxa : x = a
  · subst x; rw [hμ₁_a]; exact blockingMove_apply_left M₁ hab hb2.2.1
  by_cases hxb : x = b
  · subst x; rw [hμ₁_b]; exact blockingMove_apply_right M₁ hab hb2.2.1
  have hx_ne_m1a : x ≠ M₁.val a := fun h =>
    hx (blockingMove_apply_old_of_ne hab hb2.2.1 hxa hxb (Or.inl h))
  have hx_ne_m1b : x ≠ M₁.val b := fun h =>
    hx (blockingMove_apply_old_of_ne hab hb2.2.1 hxa hxb (Or.inr h))
  have hM2_x : M₂.val x = M₁.val x :=
    blockingMove_apply_other M₁ hab hb2.2.1 hxa hxb hx_ne_m1a hx_ne_m1b
  have hx_ne_v : x ≠ v := by rwa [hM1_b] at hx_ne_m1b
  have hx_ne_ma : x ≠ M_prev.val a := by rwa [hM1_a] at hx_ne_m1a
  have hM1_x_ne : M₁.val x ≠ x := by rwa [← hM2_x]
  have hx_ne_mv : x ≠ M_prev.val v := fun h =>
    hM1_x_ne (blockingMove_apply_old_of_ne (G.ne_of_adj hb1.1) hb1.2.1 hx_ne_v hxb (Or.inl h))
  have hx_ne_mb : x ≠ M_prev.val b := fun h =>
    hM1_x_ne (blockingMove_apply_old_of_ne (G.ne_of_adj hb1.1) hb1.2.1 hx_ne_v hxb (Or.inr h))
  rw [hM2_x, blockingMove_apply_other M_prev (G.ne_of_adj hb1.1) hb1.2.1 hx_ne_v hxb hx_ne_mv hx_ne_mb,
    hμ₁, blockingMove_apply_other M_prev hab hnm hxa hxb hx_ne_ma hx_ne_mb]


private theorem pred_escape_of_tri_ok {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} (hnoG : ¬ HasNontrivialGuardedRoommatesFragment G p)
    {μ₁ μ₂ M_prev : Matching α} {a b : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab₂ : IsKStable G p.rank 1 μ₂) (hne : μ₁ ≠ μ₂)
    (hacc : IsAcceptable G M_prev) (hb : IsKBlockingPair G p.rank 1 M_prev a b)
    (hμ₁ : μ₁ = blockingMove M_prev (G.ne_of_adj hb.1) hb.2.1)
    (hTriA : M_prev.val a ≠ a → G.Adj (M_prev.val a) b → p.rank (M_prev.val a) b < p.rank (M_prev.val a) a →
      M_prev.val b ≠ b ∧ p.rank b (M_prev.val b) < p.rank b (M_prev.val a))
    (hTriB : M_prev.val b ≠ b → G.Adj (M_prev.val b) a → p.rank (M_prev.val b) a < p.rank (M_prev.val b) b →
      M_prev.val a ≠ a ∧ p.rank a (M_prev.val a) < p.rank a (M_prev.val b)) :
    ∃ M₂ : Matching α,
      KReachableIn G p.rank 1 2 M_prev M₂ ∧
      IsSubmatching M₂ μ₁ ∧ (missingVerts μ₁ M₂).Nonempty := by
  have hab : a ≠ b := G.ne_of_adj hb.1
  have hμ₁_a : μ₁.val a = b := by rw [hμ₁]; exact blockingMove_apply_left M_prev hab hb.2.1
  have hμ₁_b : μ₁.val b = a := by rw [hμ₁]; exact blockingMove_apply_right M_prev hab hb.2.1
  obtain ⟨x₀, hmx₀, hx₀a, hx₀b, hdiff₀⟩ := exists_other_diff_vert hstab₁ hstab₂ hne hab hμ₁_a
  set uA := M_prev.val a
  set uB := M_prev.val b
  have huA_g : uA = a ∨ (μ₁.val uA = uA ∧ G.Adj a uA) := by
    by_cases h : uA = a
    · exact Or.inl h
    · right
      have hadj := (hacc a).resolve_left h
      have hfix : μ₁.val uA = uA := by
        rw [hμ₁]; exact blockingMove_apply_old_of_ne hab hb.2.1 h hb.2.1 (Or.inl rfl)
      exact ⟨hfix, hadj⟩
  have huB_g : uB = b ∨ (μ₁.val uB = uB ∧ G.Adj b uB) := by
    by_cases h : uB = b
    · exact Or.inl h
    · right
      have hadj := (hacc b).resolve_left h
      have huB_ne_a : uB ≠ a := fun heq => hb.2.1 (by rw [← heq, M_prev.2 b])
      have hfix : μ₁.val uB = uB := by
        rw [hμ₁]; exact blockingMove_apply_old_of_ne hab hb.2.1 huB_ne_a h (Or.inr rfl)
      exact ⟨hfix, hadj⟩
  have hguards_ne : uA ≠ a → uB ≠ b → uA ≠ uB := fun _ _ heq =>
    hab (by rw [← M_prev.2 a, show M_prev.val a = uB from heq, M_prev.2 b])
  have hnotG : ¬ IsGuardedRoommatesFragment G p μ₁ a b uA uB := fun hG =>
    hnoG ⟨μ₁, μ₂, a, b, uA, uB, hG, hstab₂, x₀, hmx₀, hx₀a, hx₀b, hdiff₀⟩
  by_cases hbg : ∀ x : α, μ₁.val x ≠ x → x ≠ a → x ≠ b → G.Adj x b →
      p.rank x b < p.rank x (μ₁.val x) → uB ≠ b ∧ p.rank b uB < p.rank b x
  · have hnota : ¬ ∀ x : α, μ₁.val x ≠ x → x ≠ a → x ≠ b → G.Adj x a →
        p.rank x a < p.rank x (μ₁.val x) → uA ≠ a ∧ p.rank a uA < p.rank a x :=
      fun hag => hnotG ⟨hstab₁, hab, hμ₁_a, ⟨x₀, hmx₀, hx₀a, hx₀b⟩, huA_g, huB_g, hguards_ne,
        hag, hbg, hTriA, hTriB⟩
    push_neg at hnota
    rcases hnota with ⟨v, hmv, hva, hvb, hadj, hrv, hfail⟩
    have hga : M_prev.val a = a ∨ p.rank a v < p.rank a (M_prev.val a) := by
      rcases huA_g with h | ⟨hfix, hadj_u⟩
      · exact Or.inl h
      · right
        have hne_vu : v ≠ uA := fun heq => hmv (heq ▸ hfix)
        have hle := hfail (fun heq => by rw [heq, hμ₁_a] at hfix; exact hab.symm hfix)
        have hrne : p.rank a v ≠ p.rank a uA :=
          fun heq => hne_vu (p.rank_inj a v uA hadj.symm hadj_u heq)
        change p.rank a v < p.rank a uA; omega
    exact two_step_escape_to_submatching hstab₁ hacc (isKBlockingPair_symm hb)
      (hμ₁.trans (blockingMove_symm M_prev hab hb.2.1)) hmv hvb hva hadj hrv hga
  · push_neg at hbg
    rcases hbg with ⟨v, hmv, hva, hvb, hadj, hrv, hfail⟩
    have hgb : M_prev.val b = b ∨ p.rank b v < p.rank b (M_prev.val b) := by
      rcases huB_g with h | ⟨hfix, hadj_u⟩
      · exact Or.inl h
      · right
        have hne_vu : v ≠ uB := fun heq => hmv (heq ▸ hfix)
        have hle := hfail (fun heq => by rw [heq, hμ₁_b] at hfix; exact hab hfix)
        have hrne : p.rank b v ≠ p.rank b uB :=
          fun heq => hne_vu (p.rank_inj b v uB hadj.symm hadj_u heq)
        change p.rank b v < p.rank b uB; omega
    exact two_step_escape_to_submatching hstab₁ hacc hb hμ₁ hmv hva hvb hadj hrv hgb

private theorem triangle_step_to_pred {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ M_prev : Matching α} {a b : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hacc : IsAcceptable G M_prev)
    (hb : IsKBlockingPair G p.rank 1 M_prev a b)
    (hμ₁ : μ₁ = blockingMove M_prev (G.ne_of_adj hb.1) hb.2.1)
    (huAa : M_prev.val a ≠ a) (hadj_ub : G.Adj (M_prev.val a) b)
    (hlt_u : p.rank (M_prev.val a) b < p.rank (M_prev.val a) a)
    (hfail : M_prev.val b ≠ b → p.rank b (M_prev.val a) ≤ p.rank b (M_prev.val b)) :
    ∃ M₁' : Matching α,
      KBlockingStep G p.rank 1 M_prev M₁' ∧
      (∃ hb' : IsKBlockingPair G p.rank 1 M₁' a b,
        μ₁ = blockingMove M₁' (G.ne_of_adj hb'.1) hb'.2.1) ∧
      M₁'.val a = a ∧ M₁'.val b = M_prev.val a := by
  set uA := M_prev.val a
  set uB := M_prev.val b
  have hab : a ≠ b := G.ne_of_adj hb.1
  have huA_b : uA ≠ b := hb.2.1
  have hMp_uA : M_prev.val uA = a := M_prev.2 a
  have hμ₁_uA : μ₁.val uA = uA := by
    rw [hμ₁]; exact blockingMove_apply_old_of_ne hab hb.2.1 huAa huA_b (Or.inl rfl)
  have hμ₁_b : μ₁.val b = a := by rw [hμ₁]; exact blockingMove_apply_right M_prev hab hb.2.1
  have hlt_b : p.rank b uA < p.rank b uB := by
    by_cases huBb : uB = b
    · rw [huBb]; exact p.rank_lt_self hadj_ub.symm
    · have hle := hfail huBb
      have hne_u : uA ≠ uB := fun heq => hab (by rw [← M_prev.2 a, show M_prev.val a = uB from heq, M_prev.2 b])
      have hadj_uB := (hacc b).resolve_left huBb
      have hne_rk : p.rank b uA ≠ p.rank b uB := fun h => hne_u (p.rank_inj b uA uB hadj_ub.symm hadj_uB h)
      omega
  have hb_step : IsKBlockingPair G p.rank 1 M_prev uA b :=
    ⟨hadj_ub, by rw [hMp_uA]; exact hab, by rw [hMp_uA]; omega, by change p.rank b uA + 1 ≤ p.rank b uB; omega⟩
  let M₁' := blockingMove M_prev (G.ne_of_adj hb_step.1) hb_step.2.1
  have hstep1 : KBlockingStep G p.rank 1 M_prev M₁' := ⟨hacc, uA, b, hb_step, rfl⟩
  have hM1_b : M₁'.val b = uA := blockingMove_apply_right M_prev (G.ne_of_adj hb_step.1) hb_step.2.1
  have hM1_a : M₁'.val a = a :=
    blockingMove_apply_old_of_ne (G.ne_of_adj hb_step.1) hb_step.2.1 huAa.symm hab (Or.inl hMp_uA.symm)
  have hba_lt_bu : p.rank b a < p.rank b uA := by
    by_contra hge; push_neg at hge
    have hne_rk : p.rank b uA ≠ p.rank b a :=
      fun h => huAa (p.rank_inj b uA a hadj_ub.symm hb.1.symm h)
    exact hstab₁.2 uA b ⟨hadj_ub, by rw [hμ₁_uA]; exact huA_b,
      by rw [hμ₁_uA]; have := p.rank_lt_self hadj_ub; omega, by rw [hμ₁_b]; omega⟩
  have hb' : IsKBlockingPair G p.rank 1 M₁' a b :=
    ⟨hb.1, by rw [hM1_a]; exact hab,
      by rw [hM1_a]; have := p.rank_lt_self hb.1; omega, by rw [hM1_b]; omega⟩
  refine ⟨M₁', hstep1, ⟨hb', ?_⟩, hM1_a, hM1_b⟩
  apply Subtype.ext; ext x
  rw [hμ₁]
  by_cases hxa : x = a
  · subst x; rw [blockingMove_apply_left, blockingMove_apply_left]
  by_cases hxb : x = b
  · subst x; rw [blockingMove_apply_right, blockingMove_apply_right]
  by_cases hxuA : x = uA
  · subst x
    rw [blockingMove_apply_old_of_ne hab hb.2.1 hxa hxb (Or.inl rfl),
      blockingMove_apply_old_of_ne hab hb'.2.1 hxa hxb (Or.inr hM1_b.symm)]
  by_cases hxuB : x = uB
  · subst x
    have hM1_uB : M₁'.val uB = uB :=
      blockingMove_apply_old_of_ne (G.ne_of_adj hb_step.1) hb_step.2.1 hxuA hxb (Or.inr rfl)
    rw [blockingMove_apply_old_of_ne hab hb.2.1 hxa hxb (Or.inr rfl),
      blockingMove_apply_other M₁' hab hb'.2.1 hxa hxb (by rw [hM1_a]; exact hxa) (by rw [hM1_b]; exact hxuA),
      hM1_uB]
  · rw [blockingMove_apply_other M_prev hab hb.2.1 hxa hxb hxuA hxuB,
      blockingMove_apply_other M₁' hab hb'.2.1 hxa hxb (by rw [hM1_a]; exact hxa) (by rw [hM1_b]; exact hxuA),
      blockingMove_apply_other M_prev (G.ne_of_adj hb_step.1) hb_step.2.1 hxuA hxb (by rw [hMp_uA]; exact hxa) hxuB]


private theorem pred_reach_submatching_of_not_guarded {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} (hnoG : ¬ HasNontrivialGuardedRoommatesFragment G p)
    {μ₁ μ₂ M_prev : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab₂ : IsKStable G p.rank 1 μ₂) (hne : μ₁ ≠ μ₂)
    (hstep : KBlockingStep G p.rank 1 M_prev μ₁) :
    ∃ d : ℕ, d ≤ 3 ∧ ∃ M₂ : Matching α,
      KReachableIn G p.rank 1 d M_prev M₂ ∧
      IsSubmatching M₂ μ₁ ∧ (missingVerts μ₁ M₂).Nonempty := by
  rcases hstep with ⟨hacc, a, b, hb, hμ₁⟩
  by_cases hTriA : M_prev.val a ≠ a → G.Adj (M_prev.val a) b →
      p.rank (M_prev.val a) b < p.rank (M_prev.val a) a →
      M_prev.val b ≠ b ∧ p.rank b (M_prev.val b) < p.rank b (M_prev.val a)
  · by_cases hTriB : M_prev.val b ≠ b → G.Adj (M_prev.val b) a →
        p.rank (M_prev.val b) a < p.rank (M_prev.val b) b →
        M_prev.val a ≠ a ∧ p.rank a (M_prev.val a) < p.rank a (M_prev.val b)
    · obtain ⟨M₂, hkr, hsub, hAne⟩ :=
        pred_escape_of_tri_ok hnoG hstab₁ hstab₂ hne hacc hb hμ₁ hTriA hTriB
      exact ⟨2, by omega, M₂, hkr, hsub, hAne⟩
    · push_neg at hTriB
      rcases hTriB with ⟨huBb, hadj_ua, hlt_u, hfail⟩
      obtain ⟨M₁', hstep1, ⟨hb', hμ₁'⟩, hM1_b, hM1_a⟩ :=
        triangle_step_to_pred hstab₁ hacc (isKBlockingPair_symm hb)
          (hμ₁.trans (blockingMove_symm M_prev (G.ne_of_adj hb.1) hb.2.1))
          huBb hadj_ua hlt_u hfail
      have hTriA' : M₁'.val b ≠ b → G.Adj (M₁'.val b) a →
          p.rank (M₁'.val b) a < p.rank (M₁'.val b) b →
          M₁'.val a ≠ a ∧ p.rank a (M₁'.val a) < p.rank a (M₁'.val b) :=
        fun h => False.elim (h hM1_b)
      have hTriB' : M₁'.val a ≠ a → G.Adj (M₁'.val a) b →
          p.rank (M₁'.val a) b < p.rank (M₁'.val a) a →
          M₁'.val b ≠ b ∧ p.rank b (M₁'.val b) < p.rank b (M₁'.val a) :=
        fun _ _ hlt' => by rw [hM1_a] at hlt'; omega
      obtain ⟨M₂, hkr2, hsub, hAne⟩ :=
        pred_escape_of_tri_ok hnoG hstab₁ hstab₂ hne hstep1.isAcceptable_right hb' hμ₁' hTriA' hTriB'
      exact ⟨3, by omega, M₂, kReachableIn_head hstep1 hkr2, hsub, hAne⟩
  · push_neg at hTriA
    rcases hTriA with ⟨huAa, hadj_ub, hlt_u, hfail⟩
    obtain ⟨M₁', hstep1, ⟨hb', hμ₁'⟩, hM1_a, hM1_b⟩ :=
      triangle_step_to_pred hstab₁ hacc hb hμ₁ huAa hadj_ub hlt_u hfail
    have hTriA' : M₁'.val a ≠ a → G.Adj (M₁'.val a) b →
        p.rank (M₁'.val a) b < p.rank (M₁'.val a) a →
        M₁'.val b ≠ b ∧ p.rank b (M₁'.val b) < p.rank b (M₁'.val a) :=
      fun h => False.elim (h hM1_a)
    have hTriB' : M₁'.val b ≠ b → G.Adj (M₁'.val b) a →
        p.rank (M₁'.val b) a < p.rank (M₁'.val b) b →
        M₁'.val a ≠ a ∧ p.rank a (M₁'.val a) < p.rank a (M₁'.val b) :=
      fun _ _ hlt' => by rw [hM1_b] at hlt'; omega
    obtain ⟨M₂, hkr2, hsub, hAne⟩ :=
      pred_escape_of_tri_ok hnoG hstab₁ hstab₂ hne hstep1.isAcceptable_right hb' hμ₁' hTriA' hTriB'
    exact ⟨3, by omega, M₂, kReachableIn_head hstep1 hkr2, hsub, hAne⟩

private theorem not_dReach_dom {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ : Matching α} {A : Finset α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hA : IsMatchInv μ₁ A)
    {u v : α} (hu_m : μ₁.val u ≠ u) (hu_nd : ¬ dReach G p μ₁ A u)
    (hadj : G.Adj u v) (hv_out : μ₁.val v = v ∨ dReach G p μ₁ A v) :
    p.rank u (μ₁.val u) < p.rank u v := by
  have hne_v : v ≠ μ₁.val u := by
    intro heq
    rcases hv_out with hfix | hvr
    · subst heq; rw [μ₁.2 u] at hfix; exact hu_m hfix.symm
    · exact hu_nd (by simpa [heq, μ₁.2 u] using dReach_partner hA hvr)
  have hadj_um : G.Adj u (μ₁.val u) := (hstab₁.1 u).resolve_left hu_m
  have hne_rk : p.rank u (μ₁.val u) ≠ p.rank u v :=
    fun h => hne_v (p.rank_inj u (μ₁.val u) v hadj_um hadj h).symm
  rcases lt_or_gt_of_ne hne_rk with hlt | hgt
  · exact hlt
  · exfalso
    by_cases hmv : μ₁.val v = v
    · exact hstab₁.2 u v ⟨hadj, hne_v.symm, by omega, by
        rw [hmv]; have := p.rank_lt_self hadj.symm; omega⟩
    · have hvr : dReach G p μ₁ A v := hv_out.resolve_left hmv
      rcases hvr with ⟨a, ha, hrt⟩
      exact hu_nd ⟨a, ha, Relation.ReflTransGen.tail hrt
        ⟨hmv, hu_m, G.ne_of_adj hadj, fun heq => hne_v (by rw [heq, μ₁.2 v]),
          v, Or.inl rfl, u, Or.inl rfl, hadj.symm, hgt⟩⟩

private theorem dReach_of_not_hasNontrivialStrictRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (hnoS : ¬ HasNontrivialStrictRoommatesFragment G p)
    {μ₁ mu : Matching α} {A : Finset α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 mu)
    (hA : IsMatchInv μ₁ A) (hAne : A.Nonempty) :
    ∀ x : α, μ₁.val x ≠ x → μ₁.val x ≠ mu.val x → dReach G p μ₁ A x := by
  intro x hx_m hdiff
  by_contra hnotx
  classical
  set S := Finset.univ.filter (fun u => μ₁.val u ≠ u ∧ ¬ dReach G p μ₁ A u)
  have hS : IsStrictRoommatesFragmentInducedBy G p S μ₁ := by
    refine ⟨hstab₁, ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_m, hnotx⟩⟩, ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hAne
      exact ⟨a, (hA a ha).1, fun h => (Finset.mem_filter.mp h).2.2 ⟨a, ha, .refl⟩⟩
    · intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      refine ⟨hu'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hu'.1 (by rw [← h, μ₁.2 u]),
        fun h => hu'.2 (by simpa [μ₁.2 u] using dReach_partner hA h)⟩⟩
    · intro u hu v hadj hv_not
      have hu' := (Finset.mem_filter.mp hu).2
      have hv_out : μ₁.val v = v ∨ dReach G p μ₁ A v := by
        by_contra h; push_neg at h
        exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩)
      exact not_dReach_dom hstab₁ hA hu'.1 hu'.2 hadj hv_out
  apply hnoS
  refine ⟨S, ⟨μ₁, hS⟩, fun htriv => hdiff ?_⟩
  exact htriv μ₁ mu hstab₁ hstab x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_m, hnotx⟩)

/-- On any finite simple graph with strict profile and no roommates fragment, every acceptable
unstable matching reaches every `1`-stable matching in at most
`Fintype.card α ^ 2 / 4 + 2 * Fintype.card α + 2` `1`-blocking moves. -/
theorem kReachable_short_of_not_hasRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (hno : ¬ HasRoommatesFragment G p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ^ 2 / 4 + 2 * Fintype.card α + 2 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu := by
  have hnoS : ¬ HasNontrivialStrictRoommatesFragment G p := fun h => hno (Or.inl h)
  have hnoG : ¬ HasNontrivialGuardedRoommatesFragment G p := fun h => hno (Or.inr h)
  obtain ⟨h₁, σ₁, hh₁, hdyn₁, h0₁, hstab₁⟩ :=
    NearestStable.k1Stable_reached_linear G p hstab hacc
  by_cases heq : σ₁ (Fin.last h₁) = mu
  · exact ⟨h₁, σ₁, by omega, hdyn₁, h0₁, heq⟩
  · cases h₁ with
    | zero =>
      have h0eq : σ₁ (Fin.last 0) = lam := by simpa [Fin.last] using h0₁
      rw [h0eq] at hstab₁
      exact False.elim (hunstab hstab₁)
    | succ h₁' =>
      let M_prev := σ₁ (Fin.last h₁').castSucc
      let μ₁ := σ₁ (Fin.last (h₁' + 1))
      have hstep_last : KBlockingStep G p.rank 1 M_prev μ₁ := by
        have := hdyn₁.2 (Fin.last h₁')
        simpa [M_prev, μ₁, Fin.succ_last] using this
      have hpref : KReachableIn G p.rank 1 h₁' lam M_prev :=
        ⟨fun i => σ₁ i.castSucc, ⟨hdyn₁.1, fun t => hdyn₁.2 t.castSucc⟩, h0₁, rfl⟩
      obtain ⟨d, hd_le, M₂, hkr_esc, hsub, hAne⟩ :=
        pred_reach_submatching_of_not_guarded hnoG hstab₁ hstab heq hstep_last
      have hd := dReach_of_not_hasNontrivialStrictRoommatesFragment p hnoS hstab₁ hstab
        (missingVerts_isMatchInv hsub) hAne
      have hreach₂ : KReachable G p.rank 1 M₂ mu :=
        (kReachable_iff_dReach_of_submatching_kStable G p hstab₁ hstab hsub).mpr hd
      obtain ⟨h₂, σ₂, hh₂, hdyn₂, h0₂, hlast₂⟩ :=
        kReachable_short_of_submatching_kStable G p hstab₁ hstab hsub hreach₂
      have hkr_to_M₂ : KReachableIn G p.rank 1 (h₁' + d) lam M₂ :=
        kReachableIn_trans hpref hkr_esc
      rcases kReachableIn_trans hkr_to_M₂ ⟨σ₂, hdyn₂, h0₂, hlast₂⟩ with ⟨σ, hdyn, h0, hlast⟩
      exact ⟨h₁' + d + h₂, σ, by omega, hdyn, h0, hlast⟩

/-- Completeness: on any finite simple graph with strict profile and no roommates fragment,
every acceptable unstable matching reaches every `1`-stable matching by `1`-blocking moves. -/
theorem kReachable_of_not_hasRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (hno : ¬ HasRoommatesFragment G p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    KReachable G p.rank 1 lam mu := by
  obtain ⟨h, σ, _, hdyn, h0, hlast⟩ :=
    kReachable_short_of_not_hasRoommatesFragment p hno hacc hunstab hstab
  exact kReachable_of_kReachableIn ⟨σ, hdyn, h0, hlast⟩

/-- Equivalence for universal `1`-blocking reachability (ANY) on any finite simple graph
with strict preference lists (complete or incomplete, bipartite or non-bipartite):
every acceptable unstable matching reaches every `1`-stable matching if and only if no
roommates fragment (strict or guarded co-singleton) exists. -/
theorem all_stable_reached_iff_not_hasRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ¬ HasRoommatesFragment G p := by
  constructor
  · intro hall hR
    obtain ⟨M₀, μ₂, hacc, hunstab, hstab, hnot⟩ := not_any_of_hasRoommatesFragment hR
    exact hnot (hall M₀ μ₂ hacc hunstab hstab)
  · intro hno lam mu hacc hunstab hstab
    exact kReachable_of_not_hasRoommatesFragment p hno hacc hunstab hstab

end Completeness

end Roommates.Convergence.RoommatesAny
