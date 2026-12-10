import Convergence.RoommatesAnyCore
import Convergence.BipartiteK1TargetCore
import Convergence.FragmentGenConv

/-!
# Soundness of Roommates Fragment Obstructions

Proves that any non-trivial strict roommates fragment or non-trivial guarded co-singleton
roommates fragment yields an acceptable unstable matching `M₀` and a `1`-stable matching `μ₂`
such that `¬ KReachable G p.rank 1 M₀ μ₂`, using `FragmentGen.IsFloorSet`,
`FragmentGen.not_kReachable_of_isFloorSet`, and `stable_matched_iff`.
-/

namespace Roommates.Convergence.RoommatesAny

open Roommates
open Roommates.Convergence
open Roommates.Convergence.BipartiteK1Target
open Roommates.Convergence.FragmentGen
open Roommates.Convergence.FragmentGenConv

section StrictSound

variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem strict_worse_of_diff {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {μ μ₂ : Matching α}
    (hS : IsStrictRoommatesFragmentInducedBy G p S μ) (h2 : IsKStable G p.rank 1 μ₂)
    {x : α} (hx : x ∈ S) (hdiff : μ₂.val x ≠ μ.val x) :
    ∃ y ∈ S, p.rank y (μ.val y) < p.rank y (μ₂.val y) := by
  by_contra hall
  push_neg at hall
  have hmx : μ.val x ≠ x := (hS.maps_closed x hx).1
  have hm2x : μ₂.val x ≠ x := (stable_matched_iff hS.stable h2 x).mp hmx
  have hadj1 : G.Adj x (μ.val x) := (hS.stable.1 x).resolve_left hmx
  have hadj2 : G.Adj x (μ₂.val x) := (h2.1 x).resolve_left hm2x
  have hne_rk : p.rank x (μ₂.val x) ≠ p.rank x (μ.val x) :=
    fun h => hdiff (p.rank_inj x (μ₂.val x) (μ.val x) hadj2 hadj1 h)
  have hle_x := hall x hx
  have hlt_x : p.rank x (μ₂.val x) < p.rank x (μ.val x) := by omega
  set y := μ₂.val x
  have hyS : y ∈ S := by
    by_contra hy_not
    have := hS.dom x hx y hadj2 hy_not; omega
  have hmy_ne_x : μ.val y ≠ x := fun h => hdiff (by rw [← h, μ.2 y])
  have hmy_ne_y : μ.val y ≠ y := (hS.maps_closed y hyS).1
  have hadj_my : G.Adj y (μ.val y) := (hS.stable.1 y).resolve_left hmy_ne_y
  have hy_le : p.rank y (μ.val y) ≤ p.rank y x := by
    by_contra hgt; push_neg at hgt
    exact hS.stable.2 x y ⟨hadj2, hdiff.symm, by omega, by omega⟩
  have hne_y : p.rank y (μ.val y) ≠ p.rank y x :=
    fun h => hmy_ne_x (p.rank_inj y (μ.val y) x hadj_my hadj2.symm h)
  have := hall y hyS
  rw [show μ₂.val y = x from μ₂.2 x] at this
  omega

/-- Soundness for a non-trivial strict roommates fragment on any finite simple graph. -/
theorem not_any_of_hasNontrivialStrictRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    (hS : HasNontrivialStrictRoommatesFragment G p) :
    ∃ M₀ μ₂ : Matching α, IsAcceptable G M₀ ∧ ¬ IsKStable G p.rank 1 M₀ ∧
      IsKStable G p.rank 1 μ₂ ∧ ¬ KReachable G p.rank 1 M₀ μ₂ := by
  rcases hS with ⟨S, ⟨μ, hInd⟩, hnt⟩
  have hdiff_ex : ∃ μ₂ : Matching α, IsKStable G p.rank 1 μ₂ ∧ ∃ x ∈ S, μ₂.val x ≠ μ.val x := by
    by_contra hall; push_neg at hall
    apply hnt; intro μ₁ μ₂ h1 h2 x hx
    rw [hall μ₁ h1 x hx, hall μ₂ h2 x hx]
  rcases hdiff_ex with ⟨μ₂, hstab₂, x₀, hx₀, hdiff₀⟩
  let A := Finset.univ.filter (fun u => μ.val u ≠ u ∧ u ∉ S)
  have hA : IsMatchInv μ A := by
    intro u hu
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨hu.1, fun h => hu.1 (by rw [← h, μ.2 u]), fun h => hu.2 ?_⟩
    simpa [μ.2 u] using (hInd.maps_closed _ h).2
  let M₀ := subMatching μ hA
  have hM₀_onS : ∀ u ∈ S, M₀.val u = μ.val u := fun u hu =>
    subMatching_apply_not_mem hA (by simp [A, hu])
  have hF : IsFloorSet G p S M₀ := by
    refine ⟨fun u hu => by rw [hM₀_onS u hu]; exact (hInd.maps_closed u hu).1, ?_⟩
    intro u hu v hadj hle
    rw [hM₀_onS u hu] at hle
    have hvS : v ∈ S := by
      by_contra hv_not; have := hInd.dom u hu v hadj hv_not; omega
    by_cases hveq : v = μ.val u
    · right; intro w hadj_vw hlt_vw
      have hmv : μ.val v = u := by rw [hveq, μ.2 u]
      have hwS : w ∈ S := by
        by_contra hw_not; have := hInd.dom v hvS w hadj_vw hw_not; rw [hmv] at this; omega
      refine ⟨hwS, ?_⟩
      rw [hM₀_onS w hwS]
      by_contra hgt; push_neg at hgt
      have hne_w : μ.val v ≠ w := fun h => by rw [hmv] at h; rw [h] at hlt_vw; exact lt_irrefl _ hlt_vw
      exact hInd.stable.2 v w ⟨hadj_vw, hne_w, by rw [hmv]; omega, by omega⟩
    · left; refine ⟨hvS, ?_⟩
      rw [hM₀_onS v hvS]
      have hadj_u := (hInd.stable.1 u).resolve_left (hInd.maps_closed u hu).1
      have hlt_u : p.rank u v < p.rank u (μ.val u) := by
        have hne_rk : p.rank u v ≠ p.rank u (μ.val u) :=
          fun h => hveq (p.rank_inj u v (μ.val u) hadj hadj_u h)
        omega
      have hv_le : p.rank v (μ.val v) ≤ p.rank v u := by
        by_contra hgt; push_neg at hgt
        exact hInd.stable.2 u v ⟨hadj, fun h => hveq h.symm, by omega, by omega⟩
      have hadj_v := (hInd.stable.1 v).resolve_left (hInd.maps_closed v hvS).1
      have hne_rk : p.rank v (μ.val v) ≠ p.rank v u :=
        fun h => hveq (by rw [← p.rank_inj v (μ.val v) u hadj_v hadj.symm h, μ.2 v])
      omega
  obtain ⟨y₀, hy₀_m, hy₀_not⟩ := hInd.proper_matched
  have hy₀A : y₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀_m, hy₀_not⟩
  have hmy₀A : μ.val y₀ ∈ A := (hA y₀ hy₀A).2
  have hunstab : ¬ IsKStable G p.rank 1 M₀ := fun hst => by
    have hadj_y := (hInd.stable.1 y₀).resolve_left hy₀_m
    refine hst.2 y₀ (μ.val y₀) ⟨hadj_y, ?_, ?_, ?_⟩
    · rw [subMatching_apply_mem hA hy₀A]; exact hy₀_m.symm
    · rw [subMatching_apply_mem hA hy₀A]; have := p.rank_lt_self hadj_y; omega
    · rw [subMatching_apply_mem hA hmy₀A]; have := p.rank_lt_self hadj_y.symm; omega
  obtain ⟨w, hwS, hw_lt⟩ := strict_worse_of_diff hInd hstab₂ hx₀ hdiff₀
  exact ⟨M₀, μ₂, subMatching_isAcceptable hInd.stable.1 hA, hunstab, hstab₂,
    not_kReachable_of_isFloorSet hF ⟨w, hwS, by rw [hM₀_onS w hwS]; exact hw_lt⟩⟩

end StrictSound

section GuardedSound

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
private theorem exists_min_guarded {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    ∃ uA' uB' : α, IsGuardedRoommatesFragment G p μ a b uA' uB' ∧
      ∀ vA vB : α, IsGuardedRoommatesFragment G p μ a b vA vB →
        p.rank a uA' + p.rank b uB' ≤ p.rank a vA + p.rank b vB := by
  classical
  let T := (Finset.univ : Finset (α × α)).filter
    (fun q => IsGuardedRoommatesFragment G p μ a b q.1 q.2)
  have hne : T.Nonempty := ⟨(uA, uB), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩⟩
  obtain ⟨⟨uA', uB'⟩, hmem, hmin⟩ :=
    Finset.exists_min_image T (fun q => p.rank a q.1 + p.rank b q.2) hne
  exact ⟨uA', uB', (Finset.mem_filter.mp hmem).2,
    fun vA vB hV => hmin (vA, vB) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩)⟩

private def guardedFun (μ : Matching α) (a b uA uB x : α) : α :=
  if x = a then uA
  else if x = b then uB
  else if x = uA then a
  else if x = uB then b
  else μ.val x

omit [DecidableEq α] in
private theorem guarded_uA_ne_b {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) : uA ≠ b := by
  rcases hG.uA_guard with rfl | ⟨hfix, _⟩
  · exact hG.ne_pair
  · intro heq; rw [heq] at hfix; have hba : μ.val b = a := by rw [← hG.matched, μ.2 a]
    exact hG.ne_pair (hba.symm.trans hfix)

omit [DecidableEq α] in
private theorem guarded_uB_ne_a {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) : uB ≠ a :=
  guarded_uA_ne_b hG.symm

private theorem guardedFun_involutive {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    Function.Involutive (guardedFun μ a b uA uB) := by
  have hab := hG.ne_pair
  have huAb := guarded_uA_ne_b hG
  have huBa := guarded_uB_ne_a hG
  have huAB : uA ≠ uB := by
    by_cases h1 : uA = a
    · subst h1; exact huBa.symm
    · by_cases h2 : uB = b
      · subst h2; exact huAb
      · exact hG.guards_ne h1 h2
  intro x
  unfold guardedFun
  by_cases hxa : x = a
  · subst x; by_cases huAa : uA = a <;> simp [huAa, huAb]
  by_cases hxb : x = b
  · subst x; by_cases huBb : uB = b <;> simp [hab.symm, huBb, huBa, huAB.symm]
  by_cases hxuA : x = uA
  · subst hxuA; simp [hxa, hxb]
  by_cases hxuB : x = uB
  · subst hxuB; simp [hxa, hxb, hxuA, hab.symm]
  have hmx_a : μ.val x ≠ a := fun h => hxb (by rw [← hG.matched, ← h, μ.2 x])
  have hmx_b : μ.val x ≠ b := fun h => hxa (by rw [← hG.matched] at h; exact (μ.2 x).symm.trans (by rw [h, μ.2 a]))
  have hmx_uA : μ.val x ≠ uA := by
    rcases hG.uA_guard with rfl | ⟨hfix, _⟩
    · exact hmx_a
    · intro h; exact hxuA (by rw [← μ.2 x, h, hfix])
  have hmx_uB : μ.val x ≠ uB := by
    rcases hG.uB_guard with rfl | ⟨hfix, _⟩
    · exact hmx_b
    · intro h; exact hxuB (by rw [← μ.2 x, h, hfix])
  simp [hxa, hxb, hxuA, hxuB, hmx_a, hmx_b, hmx_uA, hmx_uB, μ.2 x]

private def guardedMatching {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) : Matching α :=
  ⟨(guardedFun_involutive hG).toPerm _, guardedFun_involutive hG⟩

private theorem guardedMatching_isAcceptable {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    IsAcceptable G (guardedMatching hG) := by
  intro x
  change guardedFun μ a b uA uB x = x ∨ G.Adj x (guardedFun μ a b uA uB x)
  unfold guardedFun
  by_cases hxa : x = a
  · subst hxa; simp only [ite_true]
    rcases hG.uA_guard with rfl | ⟨_, hadj⟩
    · exact Or.inl rfl
    · exact Or.inr hadj
  by_cases hxb : x = b
  · subst hxb; simp only [hxa, ite_false, ite_true]
    rcases hG.uB_guard with rfl | ⟨_, hadj⟩
    · exact Or.inl rfl
    · exact Or.inr hadj
  by_cases hxuA : x = uA
  · subst hxuA; simp only [hxa, hxb, ite_false, ite_true]
    rcases hG.uA_guard with h | ⟨_, hadj⟩
    · exact False.elim (hxa h)
    · exact Or.inr hadj.symm
  by_cases hxuB : x = uB
  · subst hxuB; simp only [hxa, hxb, hxuA, ite_false, ite_true]
    rcases hG.uB_guard with h | ⟨_, hadj⟩
    · exact False.elim (hxb h)
    · exact Or.inr hadj.symm
  simp only [hxa, hxb, hxuA, hxuB, ite_false]
  exact hG.stable.1 x


private def guardedFloorSet (μ : Matching α) (a b uA uB : α) : Finset α :=
  Finset.univ.filter (fun u =>
    (μ.val u ≠ u ∧ u ≠ a ∧ u ≠ b) ∨ (u = a ∧ uA ≠ a) ∨ (u = b ∧ uB ≠ b))

private theorem guardedMatching_apply_a {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    (guardedMatching hG).val a = uA := by
  change guardedFun μ a b uA uB a = uA; simp [guardedFun]

private theorem guardedMatching_apply_b {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    (guardedMatching hG).val b = uB := by
  change guardedFun μ a b uA uB b = uB; simp [guardedFun, hG.ne_pair.symm]

private theorem guardedMatching_apply_other {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB x : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB)
    (hmx : μ.val x ≠ x) (hxa : x ≠ a) (hxb : x ≠ b) :
    (guardedMatching hG).val x = μ.val x := by
  have hxuA : x ≠ uA := by
    rcases hG.uA_guard with rfl | ⟨hfix, _⟩
    · exact hxa
    · intro h; exact hmx (h ▸ hfix)
  have hxuB : x ≠ uB := by
    rcases hG.uB_guard with rfl | ⟨hfix, _⟩
    · exact hxb
    · intro h; exact hmx (h ▸ hfix)
  change guardedFun μ a b uA uB x = μ.val x
  simp [guardedFun, hxa, hxb, hxuA, hxuB]

private theorem guarded_floor_at_a {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB)
    (hmin : ∀ vA vB : α, IsGuardedRoommatesFragment G p μ a b vA vB →
      p.rank a uA + p.rank b uB ≤ p.rank a vA + p.rank b vB)
    (huAa : uA ≠ a) {v : α} (hadj : G.Adj a v)
    (hle : p.rank a v ≤ p.rank a ((guardedMatching hG).val a)) :
    (v ∈ guardedFloorSet μ a b uA uB ∧
      p.rank v ((guardedMatching hG).val v) < p.rank v a) ∨
    (∀ w, G.Adj v w → p.rank v w < p.rank v a →
      w ∈ guardedFloorSet μ a b uA uB ∧
      p.rank w ((guardedMatching hG).val w) ≤ p.rank w v) := by
  rw [guardedMatching_apply_a hG] at hle
  obtain ⟨hfix_uA, hadj_uA⟩ := hG.uA_guard.resolve_left huAa
  have hμb : μ.val b = a := by rw [← hG.matched, μ.2 a]
  by_cases hvuA : v = uA
  · subst hvuA; right; intro w hadj_w hlt_w
    have hwa : w ≠ a := fun h => by rw [h] at hlt_w; exact lt_irrefl _ hlt_w
    have hmw : μ.val w ≠ w := fun hfix => hG.stable.2 v w ⟨hadj_w, by rw [hfix_uA]; exact G.ne_of_adj hadj_w,
      by rw [hfix_uA]; have := p.rank_lt_self hadj_w; omega,
      by rw [hfix]; have := p.rank_lt_self hadj_w.symm; omega⟩
    have hw_le : p.rank w (μ.val w) ≤ p.rank w v := by
      by_contra hgt; push_neg at hgt
      exact hG.stable.2 v w ⟨hadj_w, by rw [hfix_uA]; exact G.ne_of_adj hadj_w,
        by rw [hfix_uA]; have := p.rank_lt_self hadj_w; omega, by omega⟩
    by_cases hwb : w = b
    · subst hwb
      obtain ⟨huBb, hlt_b⟩ := hG.uA_tri huAa hadj_w hlt_w
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨rfl, huBb⟩)⟩, ?_⟩
      rw [guardedMatching_apply_b hG]; omega
    · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hmw, hwa, hwb⟩⟩, ?_⟩
      rw [guardedMatching_apply_other hG hmw hwa hwb]; exact hw_le
  by_cases hvb : v = b
  · subst v; right; intro w hadj_w hlt_w
    have hwa : w ≠ a := fun h => by rw [h] at hlt_w; exact lt_irrefl _ hlt_w
    have hwb : w ≠ b := (G.ne_of_adj hadj_w).symm
    have hmw : μ.val w ≠ w := fun hfix =>
      hG.stable.2 b w ⟨hadj_w, by rw [hμb]; exact hwa.symm, by rw [hμb]; omega,
        by rw [hfix]; have := p.rank_lt_self hadj_w.symm; omega⟩
    have hw_le : p.rank w (μ.val w) ≤ p.rank w b := by
      by_contra hgt; push_neg at hgt
      exact hG.stable.2 b w ⟨hadj_w, by rw [hμb]; exact hwa.symm, by rw [hμb]; omega, by omega⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hmw, hwa, hwb⟩⟩, ?_⟩
    rw [guardedMatching_apply_other hG hmw hwa hwb]; exact hw_le
  by_cases hmv : μ.val v = v
  · right; intro w hadj_w hlt_w
    have hwa : w ≠ a := fun h => by rw [h] at hlt_w; exact lt_irrefl _ hlt_w
    have hmw : μ.val w ≠ w := fun hfix => hG.stable.2 v w ⟨hadj_w, by rw [hmv]; exact G.ne_of_adj hadj_w,
      by rw [hmv]; have := p.rank_lt_self hadj_w; omega,
      by rw [hfix]; have := p.rank_lt_self hadj_w.symm; omega⟩
    have hw_le : p.rank w (μ.val w) ≤ p.rank w v := by
      by_contra hgt; push_neg at hgt
      exact hG.stable.2 v w ⟨hadj_w, by rw [hmv]; exact G.ne_of_adj hadj_w,
        by rw [hmv]; have := p.rank_lt_self hadj_w; omega, by omega⟩
    by_cases hwb : w = b
    · subst w
      by_cases hvuB : v = uB
      · subst hvuB
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨rfl, hvb⟩)⟩, ?_⟩
        rw [guardedMatching_apply_b hG]
      · by_contra hbad
        have hbv_lt : p.rank b v < p.rank b uB := by
          rcases hG.uB_guard with rfl | ⟨_, hadj_uB⟩
          · exact p.rank_lt_self hadj_w.symm
          · have hb_in : b ∈ guardedFloorSet μ a b uA uB :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨rfl, (guarded_uB_ne_a hG |> fun _ => by intro heq; exact hvuB (by rw [heq] at hadj_uB; exact absurd hadj_uB (G.loopless b)))⟩)⟩
            have hle_b : ¬ p.rank b uB ≤ p.rank b v := fun h =>
              hbad ⟨hb_in, by rw [guardedMatching_apply_b hG]; exact h⟩
            omega
        have hnew : IsGuardedRoommatesFragment G p μ a b uA v :=
          ⟨hG.stable, hG.ne_pair, hG.matched, hG.other_matched, hG.uA_guard,
            Or.inr ⟨hmv, hadj_w.symm⟩, fun _ _ => fun heq => hvuA heq.symm, hG.a_guarded,
            fun x hmx hxa hxb hxadj hxlt => by
              obtain ⟨_, hbuB⟩ := hG.b_guarded x hmx hxa hxb hxadj hxlt
              exact ⟨hvb, by omega⟩,
            fun hua h1 h2 => by
              obtain ⟨_, hbuB⟩ := hG.uA_tri hua h1 h2
              exact ⟨hvb, by omega⟩,
            fun _ _ hlt_va => by omega⟩
        have hle_sum := hmin uA v hnew
        omega
    · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hmw, hwa, hwb⟩⟩, ?_⟩
      rw [guardedMatching_apply_other hG hmw hwa hwb]; exact hw_le
  · left
    have hva : v ≠ a := (G.ne_of_adj hadj).symm
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hmv, hva, hvb⟩⟩, ?_⟩
    rw [guardedMatching_apply_other hG hmv hva hvb]
    have hlt_a : p.rank a v < p.rank a uA := by
      have hne_rk : p.rank a v ≠ p.rank a uA := fun h => hvuA (p.rank_inj a v uA hadj hadj_uA h)
      omega
    have hv_not_lt : ¬ p.rank v a < p.rank v (μ.val v) := fun h => by
      have := (hG.a_guarded v hmv hva hvb hadj.symm h).2; omega
    have hmv_ne_a : μ.val v ≠ a := fun h => hvb (by rw [← hG.matched, ← h, μ.2 v])
    have hadj_v := (hG.stable.1 v).resolve_left hmv
    have hne_rk : p.rank v (μ.val v) ≠ p.rank v a := fun h => hmv_ne_a (p.rank_inj v (μ.val v) a hadj_v hadj.symm h)
    omega


private theorem guardedMatching_symm_apply {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB x : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB) :
    (guardedMatching hG.symm).val x = (guardedMatching hG).val x := by
  have hab := hG.ne_pair
  have huAb := guarded_uA_ne_b hG
  have huBa := guarded_uB_ne_a hG
  have huAB : uA ≠ uB := by
    by_cases h1 : uA = a
    · subst h1; exact huBa.symm
    · by_cases h2 : uB = b
      · subst h2; exact huAb
      · exact hG.guards_ne h1 h2
  change guardedFun μ b a uB uA x = guardedFun μ a b uA uB x
  unfold guardedFun
  by_cases hxa : x = a
  · subst x; simp [hab]
  by_cases hxb : x = b
  · subst x; simp [hab.symm]
  by_cases hxuA : x = uA
  · subst x; simp [hxa, hxb, huAB]
  by_cases hxuB : x = uB
  · subst x; simp [hxa, hxb, hxuA]
  simp [hxa, hxb, hxuA, hxuB]

private theorem guardedFloorSet_symm (μ : Matching α) (a b uA uB : α) :
    guardedFloorSet μ b a uB uA = guardedFloorSet μ a b uA uB := by
  ext x; simp only [guardedFloorSet, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private theorem guarded_isFloorSet {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} {a b uA uB : α}
    (hG : IsGuardedRoommatesFragment G p μ a b uA uB)
    (hmin : ∀ vA vB : α, IsGuardedRoommatesFragment G p μ a b vA vB →
      p.rank a uA + p.rank b uB ≤ p.rank a vA + p.rank b vB) :
    IsFloorSet G p (guardedFloorSet μ a b uA uB) (guardedMatching hG) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hmu, hua, hub⟩ | ⟨rfl, huAa⟩ | ⟨rfl, huBb⟩
    · rw [guardedMatching_apply_other hG hmu hua hub]; exact hmu
    · rw [guardedMatching_apply_a hG]; exact huAa
    · rw [guardedMatching_apply_b hG]; exact huBb
  · intro u hu v hadj hle
    rcases (Finset.mem_filter.mp hu).2 with ⟨hmu, hua, hub⟩ | ⟨hu_eq, huAa⟩ | ⟨hu_eq, huBb⟩
    · rw [guardedMatching_apply_other hG hmu hua hub] at hle
      have hdom : ∀ {x y : α}, μ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x y →
          p.rank x y < p.rank x (μ.val x) →
          y ∈ guardedFloorSet μ a b uA uB ∧ p.rank y ((guardedMatching hG).val y) < p.rank y x := by
        intro x y hmx hxa hxb hxy hlt
        have hmy : μ.val y ≠ y := fun hfix => hG.stable.2 x y ⟨hxy,
          fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt, by omega,
          by rw [hfix]; have := p.rank_lt_self hxy.symm; omega⟩
        by_cases hya : y = a
        · subst y
          obtain ⟨huAa, hra⟩ := hG.a_guarded x hmx hxa hxb hxy hlt
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨rfl, huAa⟩)⟩,
            by rw [guardedMatching_apply_a hG]; exact hra⟩
        by_cases hyb : y = b
        · subst y
          obtain ⟨huBb, hrb⟩ := hG.b_guarded x hmx hxa hxb hxy hlt
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨rfl, huBb⟩)⟩,
            by rw [guardedMatching_apply_b hG]; exact hrb⟩
        · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hmy, hya, hyb⟩⟩, ?_⟩
          rw [guardedMatching_apply_other hG hmy hya hyb]
          have hy_le : p.rank y (μ.val y) ≤ p.rank y x := by
            by_contra hgt; push_neg at hgt
            exact hG.stable.2 x y ⟨hxy, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt, by omega, by omega⟩
          have hadj_y := (hG.stable.1 y).resolve_left hmy
          have hmy_ne_x : μ.val y ≠ x := fun h => by
            have : μ.val x = y := by rw [← h, μ.2 y]
            rw [this] at hlt; exact lt_irrefl _ hlt
          have hne_rk : p.rank y (μ.val y) ≠ p.rank y x :=
            fun h => hmy_ne_x (p.rank_inj y (μ.val y) x hadj_y hxy.symm h)
          omega
      by_cases hveq : v = μ.val u
      · right; intro w hadj_w hlt_w
        have hmv : μ.val v ≠ v := by rw [hveq]; exact fun h => hmu (by rw [← h, μ.2 u])
        have hva : v ≠ a := fun h => hub (by rw [← hG.matched, ← h, hveq, μ.2 u])
        have hvb : v ≠ b := fun h => hua (by rw [← hG.matched] at h; exact (μ.2 u).symm.trans (by rw [← hveq, h, μ.2 a]))
        have hlt_v : p.rank v w < p.rank v (μ.val v) := by rw [show μ.val v = u by rw [hveq, μ.2 u]]; exact hlt_w
        have ⟨hwS, hw_lt⟩ := hdom hmv hva hvb hadj_w hlt_v
        exact ⟨hwS, le_of_lt hw_lt⟩
      · left
        have hadj_u := (hG.stable.1 u).resolve_left hmu
        have hne_rk : p.rank u v ≠ p.rank u (μ.val u) :=
          fun h => hveq (p.rank_inj u v (μ.val u) hadj hadj_u h)
        exact hdom hmu hua hub hadj (by omega)
    · subst u; exact guarded_floor_at_a hG hmin huAa hadj hle
    · subst u
      have hmin' : ∀ vB vA : α, IsGuardedRoommatesFragment G p μ b a vB vA →
          p.rank b uB + p.rank a uA ≤ p.rank b vB + p.rank a vA := fun vB vA hV => by
        have := hmin vA vB hV.symm; omega
      have hres := guarded_floor_at_a hG.symm hmin' huBb hadj
        (by rw [guardedMatching_symm_apply hG]; exact hle)
      rw [guardedFloorSet_symm] at hres
      rcases hres with ⟨hvS, hv_lt⟩ | hbr
      · left; exact ⟨hvS, by rw [guardedMatching_symm_apply hG] at hv_lt; exact hv_lt⟩
      · right; intro w hadj_w hlt_w
        have ⟨hwS, hw_le⟩ := hbr w hadj_w hlt_w
        exact ⟨hwS, by rw [guardedMatching_symm_apply hG] at hw_le; exact hw_le⟩

/-- Soundness for a non-trivial guarded co-singleton roommates fragment on any finite simple graph. -/
theorem not_any_of_hasNontrivialGuardedRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    (hGex : HasNontrivialGuardedRoommatesFragment G p) :
    ∃ M₀ μ₂ : Matching α, IsAcceptable G M₀ ∧ ¬ IsKStable G p.rank 1 M₀ ∧
      IsKStable G p.rank 1 μ₂ ∧ ¬ KReachable G p.rank 1 M₀ μ₂ := by
  rcases hGex with ⟨μ, μ₂, a, b, uA₀, uB₀, hG₀, hstab₂, x₀, hmx₀, hx₀a, hx₀b, hdiff₀⟩
  obtain ⟨uA, uB, hG, hmin⟩ := exists_min_guarded hG₀
  let M₀ := guardedMatching hG
  let S := guardedFloorSet μ a b uA uB
  have hF : IsFloorSet G p S M₀ := guarded_isFloorSet hG hmin
  have hadj_ab : G.Adj a b := by
    have := (hG.stable.1 a).resolve_left (by rw [hG.matched]; exact hG.ne_pair.symm)
    rwa [hG.matched] at this
  have hμb : μ.val b = a := by rw [← hG.matched, μ.2 a]
  have hunstab : ¬ IsKStable G p.rank 1 M₀ := fun hst => by
    refine hst.2 a b ⟨hadj_ab, ?_, ?_, ?_⟩
    · rw [guardedMatching_apply_a hG]; exact guarded_uA_ne_b hG
    · rw [guardedMatching_apply_a hG]
      rcases hG.uA_guard with rfl | ⟨hfix, hadj_u⟩
      · have := p.rank_lt_self hadj_ab; omega
      · by_contra hge; push_neg at hge
        have hlt_a : p.rank a uA < p.rank a b := by
          have hne_rk : p.rank a uA ≠ p.rank a b :=
            fun h => guarded_uA_ne_b hG (p.rank_inj a uA b hadj_u hadj_ab h)
          omega
        exact hG.stable.2 a uA ⟨hadj_u, by rw [hG.matched]; exact (guarded_uA_ne_b hG).symm,
          by rw [hG.matched]; omega, by rw [hfix]; have := p.rank_lt_self hadj_u.symm; omega⟩
    · rw [guardedMatching_apply_b hG]
      rcases hG.uB_guard with rfl | ⟨hfix, hadj_u⟩
      · have := p.rank_lt_self hadj_ab.symm; omega
      · by_contra hge; push_neg at hge
        have hlt_b : p.rank b uB < p.rank b a := by
          have hne_rk : p.rank b uB ≠ p.rank b a :=
            fun h => guarded_uB_ne_a hG (p.rank_inj b uB a hadj_u hadj_ab.symm h)
          omega
        exact hG.stable.2 b uB ⟨hadj_u, by rw [hμb]; exact (guarded_uB_ne_a hG).symm,
          by rw [hμb]; omega, by rw [hfix]; have := p.rank_lt_self hadj_u.symm; omega⟩
  have hworse : ∃ w ∈ S, p.rank w (M₀.val w) < p.rank w (μ₂.val w) := by
    by_contra hall; push_neg at hall
    have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hmx₀, hx₀a, hx₀b⟩⟩
    have hle_x := hall x₀ hx₀S
    rw [guardedMatching_apply_other hG hmx₀ hx₀a hx₀b] at hle_x
    have hm2x : μ₂.val x₀ ≠ x₀ := (stable_matched_iff hG.stable hstab₂ x₀).mp hmx₀
    have hadj1 := (hG.stable.1 x₀).resolve_left hmx₀
    have hadj2 := (hstab₂.1 x₀).resolve_left hm2x
    have hne_rk : p.rank x₀ (μ₂.val x₀) ≠ p.rank x₀ (μ.val x₀) :=
      fun h => hdiff₀ (p.rank_inj x₀ (μ₂.val x₀) (μ.val x₀) hadj2 hadj1 h)
    have hlt_x : p.rank x₀ (μ₂.val x₀) < p.rank x₀ (μ.val x₀) := by omega
    set y := μ₂.val x₀
    have hmy : μ.val y ≠ y := (stable_matched_iff hG.stable hstab₂ y).mpr
      (fun h => hm2x (by rw [← h, μ₂.2 x₀]))
    have hμ₂y : μ₂.val y = x₀ := μ₂.2 x₀
    by_cases hya : y = a
    · rw [hya] at hadj2 hlt_x hμ₂y
      obtain ⟨huAa, hra⟩ := hG.a_guarded x₀ hmx₀ hx₀a hx₀b hadj2 hlt_x
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨rfl, huAa⟩)⟩
      have := hall a haS; rw [guardedMatching_apply_a hG, hμ₂y] at this; omega
    by_cases hyb : y = b
    · rw [hyb] at hadj2 hlt_x hμ₂y
      obtain ⟨huBb, hrb⟩ := hG.b_guarded x₀ hmx₀ hx₀a hx₀b hadj2 hlt_x
      have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨rfl, huBb⟩)⟩
      have := hall b hbS; rw [guardedMatching_apply_b hG, hμ₂y] at this; omega
    · have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hmy, hya, hyb⟩⟩
      have hle_y := hall y hyS
      rw [guardedMatching_apply_other hG hmy hya hyb, hμ₂y] at hle_y
      have hmy_ne_x : μ.val y ≠ x₀ := fun h => hdiff₀ (by rw [← h, μ.2 y])
      have hadj_y := (hG.stable.1 y).resolve_left hmy
      have hne_y : p.rank y (μ.val y) ≠ p.rank y x₀ :=
        fun h => hmy_ne_x (p.rank_inj y (μ.val y) x₀ hadj_y hadj2.symm h)
      have hy_le : p.rank y (μ.val y) ≤ p.rank y x₀ := by
        by_contra hgt; push_neg at hgt
        exact hG.stable.2 x₀ y ⟨hadj2, hdiff₀.symm, by omega, by omega⟩
      omega
  exact ⟨M₀, μ₂, guardedMatching_isAcceptable hG, hunstab, hstab₂,
    not_kReachable_of_isFloorSet hF hworse⟩

/-- Full soundness: if a finite simple graph with strict profile admits a roommates fragment
(strict or guarded), then universal `1`-blocking reachability (ANY) fails. -/
theorem not_any_of_hasRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    (hR : HasRoommatesFragment G p) :
    ∃ M₀ μ₂ : Matching α, IsAcceptable G M₀ ∧ ¬ IsKStable G p.rank 1 M₀ ∧
      IsKStable G p.rank 1 μ₂ ∧ ¬ KReachable G p.rank 1 M₀ μ₂ :=
  hR.elim not_any_of_hasNontrivialStrictRoommatesFragment
    not_any_of_hasNontrivialGuardedRoommatesFragment

end GuardedSound
end Roommates.Convergence.RoommatesAny
