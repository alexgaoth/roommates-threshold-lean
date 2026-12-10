import Convergence.BipartiteK1TargetCore

/-!
# Locked sets and safe `L`-matched steps on one-sided degree-at-most-2 bipartite graphs

Defines the locked-set obstruction `IsLocked` for bipartite `k = 1` blocking-pair dynamics relative
to a target matching `μ`, proves its step invariance and necessity (`not_isLocked_of_kReachable`,
requiring no degree bound and no stability hypothesis on `μ`), proves that any `1`-stable target
`μ` bijects `M(W)` onto `W` on any locked set (`bijective_target_on_locked`, requiring no degree
bound), and proves under one-sided degree at most 2 that no `L`-matched step creates a locked set
(`not_isLocked_of_lMatched_step`).

Prior work note:
- `IsLocked` extends the notion of a *fragment* from Kirill Rudov, "Fragile Stable Matchings"
  (working paper, arXiv:2403.12183 / Aug 2024, Section 3.1) from balanced complete markets to
  arbitrary incomplete bipartite graphs and a fixed target matching `μ`.
- `bijective_target_on_locked` corresponds to Rudov's Lemma 1, and `not_isLocked_of_kReachable`
  corresponds to the necessity direction of Rudov's Theorem 1.
-/

namespace Roommates.Convergence.K1ShortPath

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

section Deg2LCore

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A `μ`-locked set of `R`-vertices in `M`: every `w ∈ W` lies on side `false` and is matched
in `M`, `M` differs from `μ` on `W`, every `w ∈ W` has all preferred neighbors matched inside `W`,
and every `M w` prefers no neighbor outside `W` and loses to `M w'` at any preferred `w' ∈ W`. -/
def IsLocked (G : SimpleGraph α) [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (M μ : Matching α) (W : Finset α) : Prop :=
  (∀ w ∈ W, c w = false ∧ M.val w ≠ w) ∧
  (∃ w ∈ W, M.val w ≠ μ.val w) ∧
  (∀ w ∈ W, ∀ u, G.Adj w u → p.rank w u < p.rank w (M.val w) → M.val u ≠ u ∧ M.val u ∈ W) ∧
  (∀ w ∈ W, ∀ w', G.Adj (M.val w) w' → p.rank (M.val w) w' < p.rank (M.val w) w →
      w' ∈ W ∧ p.rank w' (M.val w') < p.rank w' (M.val w))

omit [DecidableEq α] in
/-- If `G.degree u ≤ 2`, any third neighbor of `u` equals one of two distinct neighbors. -/
theorem adj_eq_or_eq_of_deg_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {u w₁ w₂ w₃ : α} (hdeg : G.degree u ≤ 2)
    (h1 : G.Adj u w₁) (h2 : G.Adj u w₂) (h3 : G.Adj u w₃) (hne : w₁ ≠ w₂) :
    w₃ = w₁ ∨ w₃ = w₂ := by
  have hr1 : 1 ≤ p.rank u w₁ ∧ p.rank u w₁ ≤ 2 :=
    ⟨p.rank_pos u w₁ h1, le_trans (p.rank_le u w₁ h1) hdeg⟩
  have hr2 : 1 ≤ p.rank u w₂ ∧ p.rank u w₂ ≤ 2 :=
    ⟨p.rank_pos u w₂ h2, le_trans (p.rank_le u w₂ h2) hdeg⟩
  have hr3 : 1 ≤ p.rank u w₃ ∧ p.rank u w₃ ≤ 2 :=
    ⟨p.rank_pos u w₃ h3, le_trans (p.rank_le u w₃ h3) hdeg⟩
  have hrne : p.rank u w₁ ≠ p.rank u w₂ := fun h => hne (p.rank_inj u w₁ w₂ h1 h2 h)
  have hor : p.rank u w₃ = p.rank u w₁ ∨ p.rank u w₃ = p.rank u w₂ := by omega
  rcases hor with h | h
  · left; exact p.rank_inj u w₃ w₁ h3 h1 h
  · right; exact p.rank_inj u w₃ w₂ h3 h2 h

omit [DecidableEq α] in
/-- If `G.degree u ≤ 2` and `u` strictly prefers neighbor `w₁` to neighbor `w₂`, then
`p.rank u w₁ = 1` and `p.rank u w₂ = 2`. -/
theorem rank_eq_one_two_of_lt {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {u w₁ w₂ : α} (hdeg : G.degree u ≤ 2)
    (h1 : G.Adj u w₁) (h2 : G.Adj u w₂) (hlt : p.rank u w₁ < p.rank u w₂) :
    p.rank u w₁ = 1 ∧ p.rank u w₂ = 2 := by
  have hr1 := p.rank_pos u w₁ h1
  have hr2 := le_trans (p.rank_le u w₂ h2) hdeg
  omega

omit [DecidableEq α] [Fintype α] in
/-- Helper: in a bipartite graph, if `M` is acceptable and `M.val x ≠ x`, then `G.Adj x (M.val x)`. -/
theorem adj_partner_of_ne {G : SimpleGraph α} {M : Matching α}
    (hM : IsAcceptable G M) {x : α} (hx : M.val x ≠ x) : G.Adj x (M.val x) := by
  rcases hM x with h | h
  · exact False.elim (hx h)
  · exact h

omit [DecidableEq α] in
/-- Helper: if `w ∈ W` in `IsLocked`, then `M.val w` has color `true`. -/
theorem color_partner_of_isLocked {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M μ : Matching α} {W : Finset α}
    (hM : IsAcceptable G M) (hL : IsLocked G c p M μ W) {w : α} (hw : w ∈ W) :
    c (M.val w) = true := by
  have ⟨hcw, hmw⟩ := hL.1 w hw
  have hadj := adj_partner_of_ne hM hmw
  have hne := hc w (M.val w) hadj
  cases h : c (M.val w)
  · rw [hcw, h] at hne; exact False.elim (hne rfl)
  · rfl

/-- Necessity step: a `k = 1` blocking step never modifies any vertex in `W`, so `IsLocked`
is preserved along every `1`-blocking step on any bipartite graph. -/
theorem isLocked_step_invariant {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M M' μ : Matching α} {W : Finset α}
    (hL : IsLocked G c p M μ W) (hstep : KBlockingStep G p.rank 1 M M') :
    (∀ w ∈ W, M'.val w = M.val w) ∧ IsLocked G c p M' μ W := by
  rcases hstep with ⟨hM, i, j, hb, rfl⟩
  have hcol_ne : c i ≠ c j := hc i j hb.1
  -- Symmetrize so `a` has color `true` and `b` has color `false`.
  have hmain : ∀ {a b : α}, G.Adj a b → M.val a ≠ b →
      p.rank a b < p.rank a (M.val a) → p.rank b a < p.rank b (M.val b) →
      c a = true → c b = false →
      b ∉ W ∧ M.val a ∉ W := by
    intro a b hab _ hra hrb _ _
    have hbW : b ∉ W := by
      intro hmem
      have ⟨hma, hmaW⟩ := hL.2.2.1 b hmem a hab.symm hrb
      have hpa : M.val (M.val a) = a := M.2 a
      have h4 := hL.2.2.2 (M.val a) hmaW b (by rwa [hpa]) (by rwa [hpa])
      rw [hpa] at h4
      omega
    have hmaW : M.val a ∉ W := by
      intro hmem
      have hpa : M.val (M.val a) = a := M.2 a
      have h4 := hL.2.2.2 (M.val a) hmem b (by rwa [hpa]) (by rwa [hpa])
      exact hbW h4.1
    exact ⟨hbW, hmaW⟩
  have hbi := hb.2.2.1
  have hbj := hb.2.2.2
  have hdisj : i ∉ W ∧ j ∉ W ∧ M.val i ∉ W ∧ M.val j ∉ W := by
    cases hci : c i <;> cases hcj : c j
    · exact False.elim (hcol_ne (by rw [hci, hcj]))
    · have ⟨hiW, hmjW⟩ := hmain hb.1.symm
        (fun h => hb.2.1 (by rw [← h, M.2])) (by omega) (by omega) hcj hci
      have hjW : j ∉ W := fun h => by have := (hL.1 j h).1; rw [hcj] at this; exact Bool.noConfusion this
      have hmiW : M.val i ∉ W := fun h => by
        have := color_partner_of_isLocked hc hM hL h
        rw [M.2] at this; rw [hci] at this; exact Bool.noConfusion this
      exact ⟨hiW, hjW, hmiW, hmjW⟩
    · have ⟨hjW, hmiW⟩ := hmain hb.1 hb.2.1 (by omega) (by omega) hci hcj
      have hiW : i ∉ W := fun h => by have := (hL.1 i h).1; rw [hci] at this; exact Bool.noConfusion this
      have hmjW : M.val j ∉ W := fun h => by
        have := color_partner_of_isLocked hc hM hL h
        rw [M.2] at this; rw [hcj] at this; exact Bool.noConfusion this
      exact ⟨hiW, hjW, hmiW, hmjW⟩
    · exact False.elim (hcol_ne (by rw [hci, hcj]))
  have hag : ∀ w ∈ W, (blockingMove M (G.ne_of_adj hb.1) hb.2.1).val w = M.val w := by
    intro w hw
    exact blockingMove_apply_other M (G.ne_of_adj hb.1) hb.2.1
      (fun h => hdisj.1 (h ▸ hw)) (fun h => hdisj.2.1 (h ▸ hw))
      (fun h => hdisj.2.2.1 (h ▸ hw)) (fun h => hdisj.2.2.2 (h ▸ hw))
  have hag_u : ∀ w ∈ W, (blockingMove M (G.ne_of_adj hb.1) hb.2.1).val (M.val w) = w := by
    intro w hw
    rw [← hag w hw, (blockingMove M (G.ne_of_adj hb.1) hb.2.1).2]
  refine ⟨hag, ?_, ?_, ?_, ?_⟩
  · intro w hw; rw [hag w hw]; exact hL.1 w hw
  · rcases hL.2.1 with ⟨w, hw, hne⟩; exact ⟨w, hw, by rw [hag w hw]; exact hne⟩
  · intro w hw u hadj hlt
    rw [hag w hw] at hlt
    have ⟨hmu, hmuW⟩ := hL.2.2.1 w hw u hadj hlt
    have hu_eq : (blockingMove M (G.ne_of_adj hb.1) hb.2.1).val u = M.val u := by
      have h1 := hag_u (M.val u) hmuW
      rwa [M.2] at h1
    rw [hu_eq]; exact ⟨hmu, hmuW⟩
  · intro w hw w' hadj hlt
    rw [hag w hw] at hadj hlt ⊢
    have ⟨hw'W, hlt'⟩ := hL.2.2.2 w hw w' hadj hlt
    rw [hag w' hw'W]
    exact ⟨hw'W, hlt'⟩

/-- Necessity: if `M` reaches `μ` by `1`-blocking steps, then `M` has no `μ`-locked set. -/
theorem not_isLocked_of_kReachable {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M μ : Matching α}
    (hreach : KReachable G p.rank 1 M μ) :
    ∀ W : Finset α, ¬ IsLocked G c p M μ W := by
  intro W hL
  have hinv : ∀ M', KReachable G p.rank 1 M M' → IsLocked G c p M' μ W := by
    intro M' hr
    induction hr with
    | refl => exact hL
    | tail _ hstep ih => exact (isLocked_step_invariant hc ih hstep).2
  rcases (hinv μ hreach).2.1 with ⟨w, _, hne⟩
  exact hne rfl

omit [DecidableEq α] in
/-- Helper: for any `1`-stable matching `μ`, if `G.Adj x y` and `p.rank x y < p.rank x (μ.val x)`,
then `p.rank y (μ.val y) < p.rank y x`. -/
theorem rank_lt_of_kStable_of_lt {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ : Matching α} (hstab : IsKStable G p.rank 1 μ)
    {x y : α} (hadj : G.Adj x y) (hlt : p.rank x y < p.rank x (μ.val x)) :
    p.rank y (μ.val y) < p.rank y x := by
  have hneq : μ.val x ≠ y := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hnot : ¬ IsKBlockingPair G p.rank 1 μ x y := hstab.2 x y
  have hle : p.rank y (μ.val y) ≤ p.rank y x := by
    by_contra hgt; push_neg at hgt
    exact hnot ⟨hadj, hneq, by omega, by omega⟩
  have hne_rank : p.rank y (μ.val y) ≠ p.rank y x := by
    intro heq
    have hy_adj : G.Adj y (μ.val y) := by
      rcases hstab.1 y with h | h
      · rw [h] at heq; have := p.rank_lt_self hadj.symm; omega
      · exact h
    have hy_eq : μ.val y = x := p.rank_inj y (μ.val y) x hy_adj hadj.symm heq
    exact hneq (by rw [← hy_eq, μ.2])
  omega

/-- On any `μ`-locked set `W`, the `1`-stable target `μ` maps every `u = M.val w` (`w ∈ W`) into `W`
and every `w ∈ W` into `M(W)`. -/
theorem bijective_target_on_locked {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M μ : Matching α} {W : Finset α}
    (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ) (hL : IsLocked G c p M μ W) :
    (∀ w ∈ W, μ.val (M.val w) ∈ W) ∧ (∀ w ∈ W, μ.val w ≠ w ∧ M.val (μ.val w) ∈ W) := by
  have hL_to_W : ∀ w₀ ∈ W, μ.val (M.val w₀) ∈ W := by
    intro w₀ hw₀
    by_contra hnotW
    -- Step function inside `W`: given `w ∈ W` with `p.rank (M w) w < p.rank (M w) (μ (M w))`,
    -- `1`-stability gives `p.rank w (μ w) < p.rank w (M w)` and lockedness gives `M (μ w) ∈ W`.
    have hstep : ∀ w ∈ W, p.rank (M.val w) w < p.rank (M.val w) (μ.val (M.val w)) →
        M.val (μ.val w) ∈ W ∧
        p.rank (μ.val w) (M.val (μ.val w)) < p.rank (μ.val w) w := by
      intro w hw hlt
      have hadj : G.Adj (M.val w) w := (adj_partner_of_ne hM (hL.1 w hw).2).symm
      have hrb : p.rank w (μ.val w) < p.rank w (M.val w) :=
        rank_lt_of_kStable_of_lt hstab hadj hlt
      have hμw_ne : μ.val w ≠ w := by
        intro h; rw [h] at hrb
        have := p.rank_lt_self hadj.symm; omega
      have hμw_adj : G.Adj w (μ.val w) := adj_partner_of_ne hstab.1 hμw_ne
      have ⟨hmu_ne, hmuW⟩ := hL.2.2.1 w hw (μ.val w) hμw_adj hrb
      refine ⟨hmuW, ?_⟩
      set w' := M.val (μ.val w)
      have hne_w : w' ≠ w := by
        intro h
        have h' : M.val (μ.val w) = w := h
        have hEq : μ.val w = M.val w := (M.2 (μ.val w)).symm.trans (congrArg M.val h')
        rw [hEq] at hrb; exact lt_irrefl _ hrb
      have hnot_lt : ¬ p.rank (μ.val w) w < p.rank (μ.val w) w' := by
        intro hlt'
        have hpa : M.val w' = μ.val w := M.2 (μ.val w)
        have h4 := hL.2.2.2 w' hmuW w (by rw [hpa]; exact hμw_adj.symm) (by rw [hpa]; exact hlt')
        rw [hpa] at h4; omega
      have hne_r : p.rank (μ.val w) w' ≠ p.rank (μ.val w) w := by
        intro heq
        have hadj' : G.Adj (μ.val w) w' := adj_partner_of_ne hM hmu_ne
        exact hne_w (p.rank_inj (μ.val w) w' w hadj' hμw_adj.symm heq)
      omega
    have hinit : p.rank (M.val w₀) w₀ < p.rank (M.val w₀) (μ.val (M.val w₀)) := by
      set u₀ := M.val w₀
      have hadj₀ : G.Adj u₀ w₀ := (adj_partner_of_ne hM (hL.1 w₀ hw₀).2).symm
      by_cases hsing : μ.val u₀ = u₀
      · rw [hsing]; exact p.rank_lt_self hadj₀
      · have hadjμ : G.Adj u₀ (μ.val u₀) := adj_partner_of_ne hstab.1 hsing
        have hne : μ.val u₀ ≠ w₀ := fun h => hnotW (h ▸ hw₀)
        have hnot_lt : ¬ p.rank u₀ (μ.val u₀) < p.rank u₀ w₀ := by
          intro hlt
          exact hnotW (hL.2.2.2 w₀ hw₀ (μ.val u₀) hadjμ hlt).1
        have hne_r : p.rank u₀ w₀ ≠ p.rank u₀ (μ.val u₀) :=
          fun h => hne (p.rank_inj u₀ w₀ (μ.val u₀) hadj₀ hadjμ h).symm
        omega
    -- Iterate `f w = M (μ w)` starting from `w₀`.
    let f : α → α := fun w => M.val (μ.val w)
    have hf_inv : ∀ k : ℕ, f^[k] w₀ ∈ W ∧
        p.rank (M.val (f^[k] w₀)) (f^[k] w₀) <
          p.rank (M.val (f^[k] w₀)) (μ.val (M.val (f^[k] w₀))) := by
      intro k
      induction k with
      | zero => exact ⟨hw₀, hinit⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have ⟨hW', hlt'⟩ := hstep (f^[k] w₀) ih.1 ih.2
        have hpa : M.val (f (f^[k] w₀)) = μ.val (f^[k] w₀) := M.2 _
        have hμpa : μ.val (M.val (f (f^[k] w₀))) = f^[k] w₀ := by rw [hpa, μ.2]
        refine ⟨hW', ?_⟩
        rw [hμpa, hpa]; exact hlt'
    -- `k ↦ f^[k] w₀` is injective into `W`, contradicting finiteness.
    have hinj : Function.Injective (fun k : ℕ => f^[k] w₀) := by
      intro a b hab
      by_contra hne
      have hpair : ∀ {x y : ℕ}, x < y → f^[x] w₀ ≠ f^[y] w₀ := by
        intro x
        induction x with
        | zero =>
          intro y hy heq
          cases y with
          | zero => omega
          | succ y' =>
            rw [Function.iterate_zero_apply, Function.iterate_succ_apply'] at heq
            have h1 : M.val w₀ = μ.val (f^[y'] w₀) :=
              (congrArg M.val heq).trans (M.2 (μ.val (f^[y'] w₀)))
            have h2 : μ.val (M.val w₀) = f^[y'] w₀ := by rw [h1, μ.2]
            exact hnotW (h2 ▸ (hf_inv y').1)
        | succ x' ihx =>
          intro y hy heq
          cases y with
          | zero => omega
          | succ y' =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
            have h1 : f^[x'] w₀ = f^[y'] w₀ := μ.val.injective (M.val.injective heq)
            exact ihx (by omega) h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair hlt hab
      · exact hpair hgt hab.symm
    have hcard : ∀ k : ℕ, (Finset.image (fun i : ℕ => f^[i] w₀) (Finset.range k)).card ≤ W.card := by
      intro k
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (hf_inv i).1
    have hbig := hcard (W.card + 1)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hbig
    omega
  refine ⟨hL_to_W, ?_⟩
  -- `w ↦ μ (M w)` is an injection `W → W`, hence surjective onto `W`.
  have hmap : Finset.image (fun w => μ.val (M.val w)) W = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      exact hL_to_W w hw
    · rw [Finset.card_image_of_injective W (fun a b h => M.val.injective (μ.val.injective h))]
  intro w hw
  have hw_im : w ∈ Finset.image (fun w' => μ.val (M.val w')) W := hmap.symm ▸ hw
  rcases Finset.mem_image.mp hw_im with ⟨w', hw', hw_eq⟩
  have hμw : μ.val w = M.val w' := by rw [← hw_eq, μ.2]
  have hMμ : M.val (μ.val w) = w' := by rw [hμw, M.2]
  have hne : μ.val w ≠ w := by
    intro h
    have h1 : M.val w' = w := hμw.symm.trans h
    have hc1 : c (M.val w') = true := color_partner_of_isLocked hc hM hL hw'
    rw [h1, (hL.1 w hw).1] at hc1
    exact Bool.noConfusion hc1
  exact ⟨hne, hMμ ▸ hw'⟩

/-- Peeling lemma under one-sided degree `≤ 2`: if `IsLocked G c p M' μ W`, `b ∈ W`, and
`M'.val b = μ.val b`, then the backward-dependency set `D ⊆ W` of `b` agrees with `μ`,
and `W \ D` satisfies Clauses (1), (2), (4) of `IsLocked` plus Clause (3) except possibly
at `u = M'.val b`. -/
theorem peel_D_of_eq_target {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {M' μ : Matching α} {W : Finset α}
    (hM' : IsAcceptable G M') (hstab : IsKStable G p.rank 1 μ) (hL : IsLocked G c p M' μ W)
    {b : α} (hbW : b ∈ W) (hb_eq : M'.val b = μ.val b) :
    ∃ Wrem : Finset α, Wrem ⊆ W ∧ b ∉ Wrem ∧
      (∃ w ∈ Wrem, M'.val w ≠ μ.val w) ∧
      (∀ w ∈ Wrem, ∀ w', G.Adj (M'.val w) w' → p.rank (M'.val w) w' < p.rank (M'.val w) w →
          w' ∈ Wrem ∧ p.rank w' (M'.val w') < p.rank w' (M'.val w)) ∧
      (∀ w ∈ Wrem, ∀ u, G.Adj w u → p.rank w u < p.rank w (M'.val w) →
          (M'.val u ≠ u ∧ M'.val u ∈ Wrem) ∨ u = M'.val b) := by
  let dep : α → α → Prop := fun w₁ w₂ =>
    w₁ ∈ W ∧ w₂ ∈ W ∧ G.Adj (M'.val w₁) w₂ ∧ p.rank (M'.val w₁) w₂ < p.rank (M'.val w₁) w₁
  letI : DecidablePred (fun w => Relation.ReflTransGen dep w b) := Classical.decPred _
  let D : Finset α := W.filter (fun w => Relation.ReflTransGen dep w b)
  have hbij := (bijective_target_on_locked hc hM' hstab hL).1
  have hD_eq : ∀ w ∈ W, Relation.ReflTransGen dep w b → M'.val w = μ.val w := by
    intro w hw hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact hb_eq
    | @head w₁ w₂ hdep htail ih =>
      have hw₂_eq : M'.val w₂ = μ.val w₂ := ih hdep.2.1
      set u₁ := M'.val w₁
      have hcu₁ : c u₁ = true := color_partner_of_isLocked hc hM' hL hdep.1
      have hdeg₁ : G.degree u₁ ≤ 2 := hdegL u₁ hcu₁
      have hadj1 : G.Adj u₁ w₁ := (adj_partner_of_ne hM' (hL.1 w₁ hdep.1).2).symm
      have hadj2 : G.Adj u₁ w₂ := hdep.2.2.1
      have hne12 : w₁ ≠ w₂ := fun h => by
        have hlt := hdep.2.2.2; rw [h] at hlt; exact lt_irrefl _ hlt
      have hμW : μ.val u₁ ∈ W := hbij w₁ hdep.1
      have hμne : μ.val u₁ ≠ u₁ := fun h => by
        have hcW := (hL.1 (μ.val u₁) hμW).1
        rw [h, hcu₁] at hcW; exact Bool.noConfusion hcW
      have hadjμ : G.Adj u₁ (μ.val u₁) := adj_partner_of_ne hstab.1 hμne
      have hor := adj_eq_or_eq_of_deg_le_two p hdeg₁ hadj1 hadj2 hadjμ hne12
      rcases hor with h1 | h2
      · exact (μ.2 u₁).symm.trans (congrArg μ.val h1)
      · exfalso
        have hu₁_eq : u₁ = μ.val w₂ := (μ.2 u₁).symm.trans (congrArg μ.val h2)
        have hu₁_eq' : M'.val w₁ = M'.val w₂ := hu₁_eq.trans hw₂_eq.symm
        exact hne12 (M'.val.injective hu₁_eq')
  let Wrem : Finset α := W \ D
  have hWrem_sub : Wrem ⊆ W := Finset.sdiff_subset
  have hbD : b ∈ D := Finset.mem_filter.mpr ⟨hbW, Relation.ReflTransGen.refl⟩
  have hb_not : b ∉ Wrem := fun h => (Finset.mem_sdiff.mp h).2 hbD
  refine ⟨Wrem, hWrem_sub, hb_not, ?_, ?_, ?_⟩
  · rcases hL.2.1 with ⟨w, hwW, hne⟩
    refine ⟨w, Finset.mem_sdiff.mpr ⟨hwW, ?_⟩, hne⟩
    intro hwD
    exact hne (hD_eq w hwW (Finset.mem_filter.mp hwD).2)
  · intro w hw w' hadj hlt
    have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
    have hw_nD : w ∉ D := (Finset.mem_sdiff.mp hw).2
    have ⟨hw'W, hlt'⟩ := hL.2.2.2 w hwW w' hadj hlt
    refine ⟨Finset.mem_sdiff.mpr ⟨hw'W, ?_⟩, hlt'⟩
    intro hw'D
    have hdep : dep w w' := ⟨hwW, hw'W, hadj, hlt⟩
    exact hw_nD (Finset.mem_filter.mpr ⟨hwW, Relation.ReflTransGen.head hdep (Finset.mem_filter.mp hw'D).2⟩)
  · intro w hw u hadj hlt
    have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
    have hw_nD : w ∉ D := (Finset.mem_sdiff.mp hw).2
    have ⟨hmu_ne, hmuW⟩ := hL.2.2.1 w hwW u hadj hlt
    by_cases hmemD : M'.val u ∈ D
    · by_cases hEqb : M'.val u = b
      · right; rw [← hEqb, M'.2]
      · exfalso
        have hrt : Relation.ReflTransGen dep (M'.val u) b := (Finset.mem_filter.mp hmemD).2
        rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨w_next, hdep, htail⟩
        · exact hEqb heq
        · have hpa : M'.val (M'.val u) = u := M'.2 u
          have hcu : c u = true := by rw [← hpa]; exact color_partner_of_isLocked hc hM' hL hmuW
          have hadj1 : G.Adj u (M'.val u) := adj_partner_of_ne hM' hmu_ne
          have hadj2 : G.Adj u w_next := by
            have h := hdep.2.2.1; rwa [hpa] at h
          have hne12 : M'.val u ≠ w_next := fun h => by
            have hlt := hdep.2.2.2; rw [h] at hlt; exact lt_irrefl _ hlt
          have hor := adj_eq_or_eq_of_deg_le_two p (hdegL u hcu) hadj1 hadj2 hadj.symm hne12
          rcases hor with h1 | h2
          · exact hw_nD (h1 ▸ hmemD)
          · exact hw_nD (h2 ▸ Finset.mem_filter.mpr ⟨hdep.2.1, htail⟩)
    · left; exact ⟨hmu_ne, Finset.mem_sdiff.mpr ⟨hmuW, hmemD⟩⟩

/-- Lemma A (Safe `L`-matched step): under one-sided degree `≤ 2`, if `M` has no `μ`-locked set
and `M ->_{a, b} M'` is a `1`-blocking step with `c a = true` and `M.val a ≠ a` (an `UP` or
`R`-FLAT move), then `M'` also has no `μ`-locked set. -/
theorem not_isLocked_of_lMatched_step {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {M μ : Matching α}
    (hM : IsAcceptable G M) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W, ¬ IsLocked G c p M μ W)
    {a b : α} (hca : c a = true) (hMa : M.val a ≠ a)
    (hb : IsKBlockingPair G p.rank 1 M a b) :
    ∀ W, ¬ IsLocked G c p (blockingMove M (G.ne_of_adj hb.1) hb.2.1) μ W := by
  set M' := blockingMove M (G.ne_of_adj hb.1) hb.2.1
  have hM' : IsAcceptable G M' := blockingMove_isAcceptable hM hb.1 hb.2.1
  have hMa_adj : G.Adj a (M.val a) := adj_partner_of_ne hM hMa
  have hne_bw : b ≠ M.val a := hb.2.1.symm
  have hM'w0 : M'.val (M.val a) = M.val a := by
    have h1 : M.val a ≠ a := hMa
    have h2 : M.val a ≠ b := hb.2.1
    simp [M', blockingMove, blockingMoveFun, h1, h2]
  have hag_of_not_b : ∀ {W : Finset α}, b ∉ W → (∀ w ∈ W, c w = false ∧ M'.val w ≠ w) →
      ∀ w ∈ W, M'.val w = M.val w := by
    intro W hbW hW1 w hw
    have hwi : w ≠ a := fun h => by
      have := (hW1 w hw).1; rw [h, hca] at this; exact Bool.noConfusion this
    have hwj : w ≠ b := fun h => hbW (h ▸ hw)
    have hwmi : w ≠ M.val a := fun h => (hW1 w hw).2 (by rw [h, hM'w0])
    have hwmj : w ≠ M.val b := fun h => by
      have hcb : c b = false := by
        have := hc a b hb.1; rw [hca] at this; cases hcb' : c b <;> simp_all
      by_cases hMb : M.val b = b
      · exact hwj (h.trans hMb)
      · have hcm : c (M.val b) = true := by
          have := hc b (M.val b) (adj_partner_of_ne hM hMb)
          rw [hcb] at this; cases hcm' : c (M.val b) <;> simp_all
        have := (hW1 w hw).1; rw [h, hcm] at this; exact Bool.noConfusion this
    exact blockingMove_apply_other M (G.ne_of_adj hb.1) hb.2.1 hwi hwj hwmi hwmj
  intro W hL
  by_cases hbW : b ∈ W
  · -- `b ∈ W`, so `M'.val b = a`, and `μ.val a ∈ W` forces `μ.val a = b`.
    have hM'b : M'.val b = a := blockingMove_apply_right M (G.ne_of_adj hb.1) hb.2.1
    have hμaW : μ.val a ∈ W := by
      have h1 := (bijective_target_on_locked hc hM' hstab hL).1 b hbW
      rwa [hM'b] at h1
    have hμa_ne : μ.val a ≠ a := fun h => by
      have := (hL.1 (μ.val a) hμaW).1; rw [h, hca] at this; exact Bool.noConfusion this
    have hμa_adj : G.Adj a (μ.val a) := adj_partner_of_ne hstab.1 hμa_ne
    have hor := adj_eq_or_eq_of_deg_le_two p (hdegL a hca) hb.1 hMa_adj hμa_adj hne_bw
    have hμa_eq_b : μ.val a = b := by
      rcases hor with h1 | h2
      · exact h1
      · exfalso; exact (hL.1 (M.val a) (h2 ▸ hμaW)).2 hM'w0
    have hb_eq : M'.val b = μ.val b := by rw [hM'b, ← hμa_eq_b, μ.2]
    obtain ⟨Wrem, hsub, hb_not, hdiff, hcl4, hcl3⟩ :=
      peel_D_of_eq_target hc hdegL hM' hstab hL hbW hb_eq
    have hW1 : ∀ w ∈ Wrem, c w = false ∧ M'.val w ≠ w := fun w hw => hL.1 w (hsub hw)
    have hag := hag_of_not_b hb_not hW1
    apply hno Wrem
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw; rw [← hag w hw]; exact hW1 w hw
    · rcases hdiff with ⟨w, hw, hne⟩; exact ⟨w, hw, by rw [← hag w hw]; exact hne⟩
    · intro w hw u hadj hlt
      rw [← hag w hw] at hlt
      rcases hcl3 w hw u hadj hlt with ⟨hmu_ne, hmuW⟩ | hu_eq
      · have hu_eqM : M'.val u = M.val u := by
          have h1 := hag (M'.val u) hmuW
          rw [M'.2] at h1
          exact (M.2 (M'.val u)).symm.trans (congrArg M.val h1.symm)
        rw [← hu_eqM]; exact ⟨hmu_ne, hmuW⟩
      · exfalso
        rw [hu_eq, hM'b] at hadj
        have hor' := adj_eq_or_eq_of_deg_le_two p (hdegL a hca) hb.1 hMa_adj hadj.symm hne_bw
        rcases hor' with h1 | h2
        · exact hb_not (h1 ▸ hw)
        · exact (hW1 w hw).2 (by rw [h2, hM'w0])
    · intro w hw w' hadj hlt
      rw [← hag w hw] at hadj hlt ⊢
      have ⟨hw'W, hlt'⟩ := hcl4 w hw w' hadj hlt
      rw [← hag w' hw'W]
      exact ⟨hw'W, hlt'⟩
  · -- `b ∉ W`: `M'` agrees with `M` on `W`, contradicting `hno W`.
    have hag := hag_of_not_b hbW hL.1
    apply hno W
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw; rw [← hag w hw]; exact hL.1 w hw
    · rcases hL.2.1 with ⟨w, hw, hne⟩; exact ⟨w, hw, by rw [← hag w hw]; exact hne⟩
    · intro w hw u hadj hlt
      rw [← hag w hw] at hlt
      have ⟨hmu_ne, hmuW⟩ := hL.2.2.1 w hw u hadj hlt
      have hu_eqM : M'.val u = M.val u := by
        have h1 := hag (M'.val u) hmuW
        rw [M'.2] at h1
        exact (M.2 (M'.val u)).symm.trans (congrArg M.val h1.symm)
      rw [← hu_eqM]; exact ⟨hmu_ne, hmuW⟩
    · intro w hw w' hadj hlt
      rw [← hag w hw] at hadj hlt ⊢
      have ⟨hw'W, hlt'⟩ := hL.2.2.2 w hw w' hadj hlt
      rw [← hag w' hw'W]
      exact ⟨hw'W, hlt'⟩

end Deg2LCore

end Roommates.Convergence.K1ShortPath
