import Convergence.Fragment
import Convergence.BipartiteK1Target
import Convergence.NearestStable

/-!
# Dynamics characterization of non-trivial fragments in balanced complete marriage markets

## What is known
- K. Rudov, "Fragile Stable Matchings" (`arXiv:2403.12183`, August 5, 2024), Section 3 (Theorem 1,
  Section 3.1, Lemma 1), Appendices A and B, and Online Appendix (Lemma 4): in a balanced marriage
  market with complete strict lists, each unstable matching reaches each stable matching by
  (best) blocking-pair moves iff each almost-stable matching reaches each stable matching iff
  there is no non-trivial fragment.
- Another proof route, and a bound: the paper proves the hard direction by induction on the
  size of the market, with its Lemma 2, its Lemma 3 and the breakmarriage operation of McVitie
  and Wilson; its Theorem 1 states no bound on the number of moves. This file takes another
  route, through the library modules below, and proves ordinary `1`-blocking reachability with
  an upper bound of `n ^ 2 / 4 + 2 * n` moves (where `n = Fintype.card α`, twice the number of
  firms). That bound is the sum of two bounds of the library; in tests the least number of
  moves is far below it (computed, not in Lean).
- Earlier work underlying the imported public modules (see `Convergence/README.md`):
  - `Convergence.Fragment` (`FragmentDefs`, `FragmentGS`, `FragmentCore`): fragments and Lemma 1
    (Rudov 2024, Section 3.1 and Lemma 1), equivalence between fragments and closed sets of a
    stable matching (Rudov 2024, Online Appendix Lemma 4; compare M. Hoffman, D. Moeller, and
    R. Paturi, "Jealousy graphs", Lemmas 16 to 18), and the computable Boolean test
    `hasNontrivialFragmentBool` with `hasNontrivialFragment_iff_algo`.
  - `Convergence.BipartiteK1Target` (`BipartiteK1TargetCore`): the directed jealousy graph
    `dEdgeStep` / `dReach` (after Hoffman, Moeller, and Paturi, Definition 10 and Lemma 16)
    and this library's submatching-to-target firing theorems
    (`kReachable_iff_dReach_of_submatching_kStable`, `kReachable_short_of_submatching_kStable`,
    move bound `n ^ 2 / 4 + n`).
  - `Convergence.NearestStable`: reaching some `1`-stable matching in at most `n` moves
    (`k1Stable_reached_linear_of_two_coloring`): a known theorem with a count; the header of
    that file names its source.

## What is in Lean
- `IsAlmostStable`: one `k`-blocking step leads to a `k`-stable matching.
- `exists_almostStable_unreachable_of_hasNontrivialFragment` and
  `exists_unstable_unreachable_of_hasNontrivialFragment`: from a non-trivial fragment, construct
  an acceptable almost-stable (hence unstable) start keeping the fragment fixed (including when
  only one firm and one worker lie outside) and a `1`-stable target unreachable from it.
- `kReachable_short_of_not_hasNontrivialFragment` and `kReachable_of_not_hasNontrivialFragment`:
  when no non-trivial fragment exists, each acceptable unstable matching reaches each `1`-stable
  matching in at most `Fintype.card α ^ 2 / 4 + 2 * Fintype.card α` `1`-blocking moves
  (an upper bound).
- `all_stable_reached_iff_not_hasNontrivialFragment`, `all_stable_reached_iff_almostStable`, and
  `all_stable_reached_iff_algo_false`: equivalences joining universal reachability from unstable
  matchings, universal reachability from almost-stable matchings, absence of a non-trivial
  fragment, and `hasNontrivialFragmentBool hM p = false`.

## What is not in Lean
- A running time bound for `hasNontrivialFragmentBool`.
- The restriction to best blocking pairs in Theorem 1 of Rudov (2024); this file proves ordinary
  `1`-blocking moves `KBlockingStep G p.rank 1`.
- A lower bound for the number of moves (the bound above is far from the least number of
  moves seen in tests).

## Limits
- Complete strict preference lists and equal numbers of firms and workers (`IsMarriageMarket G c`);
  ordinary stability (`IsKStable G p.rank 1`). No statement is proved for incomplete lists or
  for sides of different sizes (computed, not in Lean: there the word-by-word form of the
  fragment definition does not match "each stable matching is reached").
-/

namespace Roommates.Convergence.FragmentDyn

open Roommates
open Roommates.Convergence
open Roommates.Convergence.BipartiteK1Target

section EndStatements

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A matching is almost `k`-stable if one `k`-blocking step leads from it to a `k`-stable matching. -/
def IsAlmostStable (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ) (lam : Matching α) : Prop :=
  ∃ μ₁ : Matching α, KBlockingStep G rank k lam μ₁ ∧ IsKStable G rank k μ₁

private theorem fragment_step_invariant {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) {p : GraphProfile G} {F' W' : Finset α} {μbar M M' : Matching α}
    (hbar : IsFragmentInducedBy G c p F' W' μbar)
    (hstep : KBlockingStep G p.rank 1 M M')
    (hagree : ∀ x, x ∈ F' ∨ x ∈ W' → M.val x = μbar.val x) :
    ∀ x, x ∈ F' ∨ x ∈ W' → M'.val x = μbar.val x := by
  rcases hstep with ⟨_, i, j, hb, rfl⟩
  have hnot_mem : ∀ u v : α, IsKBlockingPair G p.rank 1 M u v → u ∉ F' ∧ u ∉ W' := by
    intro u v ⟨hadj, hne, hru, hrv⟩
    have hcol := (hM.complete u v).mp hadj
    refine ⟨fun huF => ?_, fun huW => ?_⟩
    · have hcu : c u = true := mem_firms.mp (hbar.sub_firms huF)
      have hv_w : v ∈ workers c := mem_workers.mpr (by cases h : c v <;> simp_all)
      have hMu : M.val u = μbar.val u := hagree u (Or.inl huF)
      rw [hMu] at hne hru
      by_cases hvW : v ∈ W'
      · have hMv : M.val v = μbar.val v := hagree v (Or.inr hvW)
        rw [hMv] at hrv
        exact hbar.internal_stable u huF v hvW hne ⟨by omega, by omega⟩
      · have := hbar.firm_dom u huF v hv_w hvW; omega
    · have hcu : c u = false := mem_workers.mp (hbar.sub_workers huW)
      have hv_f : v ∈ firms c := mem_firms.mpr (by cases h : c v <;> simp_all)
      have hMu : M.val u = μbar.val u := hagree u (Or.inr huW)
      rw [hMu] at hru
      by_cases hvF : v ∈ F'
      · have hMv : M.val v = μbar.val v := hagree v (Or.inl hvF)
        rw [hMv] at hrv
        have hne' : μbar.val v ≠ u := fun h => hne (by rw [hMu, ← h, μbar.2 v])
        exact hbar.internal_stable v hvF u huW hne' ⟨by omega, by omega⟩
      · have := hbar.worker_dom u huW v hv_f hvF; omega
  have hi := hnot_mem i j hb
  have hj := hnot_mem j i ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, M.2 j]), hb.2.2.2, hb.2.2.1⟩
  have hmem_partner : ∀ x, x ∈ F' ∨ x ∈ W' → M.val x ∈ F' ∨ M.val x ∈ W' := by
    intro x hx
    rw [hagree x hx]
    rcases hx with hf | hw
    · exact Or.inr (hbar.maps_firms x hf)
    · exact Or.inl (hbar.maps_workers x hw)
  intro x hx
  have hxi : x ≠ i := fun h => by subst h; rcases hx with h | h <;> [exact hi.1 h; exact hi.2 h]
  have hxj : x ≠ j := fun h => by subst h; rcases hx with h | h <;> [exact hj.1 h; exact hj.2 h]
  have hxmi : x ≠ M.val i := fun h => by
    have hMx : M.val x = i := by rw [h, M.2 i]
    rcases hmem_partner x hx with h' | h' <;> rw [hMx] at h' <;> [exact hi.1 h'; exact hi.2 h']
  have hxmj : x ≠ M.val j := fun h => by
    have hMx : M.val x = j := by rw [h, M.2 j]
    rcases hmem_partner x hx with h' | h' <;> rw [hMx] at h' <;> [exact hj.1 h'; exact hj.2 h']
  rw [blockingMove_apply_other M (G.ne_of_adj hb.1) hb.2.1 hxi hxj hxmi hxmj]
  exact hagree x hx

private theorem fragment_reachable_invariant {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) {p : GraphProfile G} {F' W' : Finset α} {μbar lam mu : Matching α}
    (hbar : IsFragmentInducedBy G c p F' W' μbar)
    (hreach : KReachable G p.rank 1 lam mu)
    (hagree : ∀ x, x ∈ F' ∨ x ∈ W' → lam.val x = μbar.val x) :
    ∀ x, x ∈ F' ∨ x ∈ W' → mu.val x = μbar.val x := by
  induction hreach with
  | refl => exact hagree
  | tail _ hstep ih => exact fragment_step_invariant hM hbar hstep ih

/-- Easy direction: a non-trivial fragment yields an acceptable almost-stable (hence unstable)
matching and a 1-stable matching that is not reachable from it by 1-blocking steps. -/
theorem exists_almostStable_unreachable_of_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (hfrag : HasNontrivialFragment G c p) :
    ∃ lam mu : Matching α, IsAcceptable G lam ∧ IsAlmostStable G p.rank 1 lam ∧
      ¬ IsKStable G p.rank 1 lam ∧ IsKStable G p.rank 1 mu ∧
      ¬ KReachable G p.rank 1 lam mu := by
  rcases hfrag with ⟨F', W', ⟨μbar, hbar⟩, hnt⟩
  have hF := firmOptimal_isKStable hM p
  set μs := spliceMatching hbar.maps_firms hbar.maps_workers
    (rudov_lemma1 hM ⟨μbar, hbar⟩ hF).1 (rudov_lemma1 hM ⟨μbar, hbar⟩ hF).2
  have hμs : IsKStable G p.rank 1 μs := splice_stable hM hbar hF
  have hss : F' ⊂ firms c := Finset.ssubset_iff_subset_ne.mpr
    ⟨hbar.sub_firms, fun heq => by rw [heq] at hbar; exact lt_irrefl _ hbar.proper⟩
  obtain ⟨f₀, hf₀F, hf₀not⟩ := Finset.exists_of_ssubset hss
  set w₀ := μs.val f₀
  have hw₀W : w₀ ∈ workers c := hM.stable_maps_firms hμs hf₀F
  have hw₀not : w₀ ∉ W' := fun hw => hf₀not (by
    have h1 := (rudov_lemma1 hM ⟨μbar, hbar⟩ hμs).2 w₀ hw
    simpa [w₀, μs.2 f₀] using h1)
  have hf₀notW : f₀ ∉ W' := fun h => by
    have a := mem_firms.mp hf₀F; have b := mem_workers.mp (hbar.sub_workers h); simp_all
  have hw₀notF : w₀ ∉ F' := fun h => by
    have a := mem_workers.mp hw₀W; have b := mem_firms.mp (hbar.sub_firms h); simp_all
  have hadj : G.Adj f₀ w₀ := (hM.complete f₀ w₀).mpr (by
    simp [mem_firms.mp hf₀F, mem_workers.mp hw₀W])
  have hne_fw : f₀ ≠ w₀ := G.ne_of_adj hadj
  have hA : IsMatchInv μs ({f₀, w₀} : Finset α) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact ⟨hne_fw.symm, Or.inr rfl⟩
    · refine ⟨?_, Or.inl (μs.2 f₀)⟩
      rw [μs.2 f₀]; exact hne_fw
  set lam := subMatching μs hA
  have hacc_lam : IsAcceptable G lam := subMatching_isAcceptable hμs.1 hA
  have hlam_f : lam.val f₀ = f₀ := subMatching_apply_mem hA (by simp)
  have hlam_w : lam.val w₀ = w₀ := subMatching_apply_mem hA (by simp)
  have hb : IsKBlockingPair G p.rank 1 lam f₀ w₀ := by
    refine ⟨hadj, by rw [hlam_f]; exact hne_fw, ?_, ?_⟩
    · rw [hlam_f]; have := p.rank_lt_self hadj; omega
    · rw [hlam_w]; have := p.rank_lt_self hadj.symm; omega
  have hstep : KBlockingStep G p.rank 1 lam μs := by
    refine ⟨hacc_lam, f₀, w₀, hb, ?_⟩
    apply Subtype.ext; apply Equiv.ext; intro x
    by_cases hxf : x = f₀
    · subst hxf; simp [blockingMove, blockingMoveFun, w₀]
    · by_cases hxw : x = w₀
      · subst hxw; simp [blockingMove, blockingMoveFun, hne_fw.symm, w₀, μs.2 f₀]
      · have hxnot : x ∉ ({f₀, w₀} : Finset α) := by simp [hxf, hxw]
        rw [blockingMove_apply_other lam hne_fw hb.2.1 hxf hxw
          (by rwa [hlam_f]) (by rwa [hlam_w]), subMatching_apply_not_mem hA hxnot]
  have hagree : ∀ x, x ∈ F' ∨ x ∈ W' → lam.val x = μbar.val x := by
    intro x hx
    have hxnot : x ∉ ({f₀, w₀} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> rcases hx with h' | h'
      · exact hf₀not h'
      · exact hf₀notW h'
      · exact hw₀notF h'
      · exact hw₀not h'
    rw [subMatching_apply_not_mem hA hxnot]
    show (if x ∈ F' ∨ x ∈ W' then μbar.val x else _) = μbar.val x
    simp [hx]
  have hbad : ∃ mu : Matching α, IsKStable G p.rank 1 mu ∧
      ∃ x, (x ∈ F' ∨ x ∈ W') ∧ mu.val x ≠ μbar.val x := by
    by_contra hall; push_neg at hall
    apply hnt
    intro μ₁ μ₂ h1 h2
    exact ⟨fun f hf => (hall μ₁ h1 f (Or.inl hf)).trans (hall μ₂ h2 f (Or.inl hf)).symm,
      fun w hw => (hall μ₁ h1 w (Or.inr hw)).trans (hall μ₂ h2 w (Or.inr hw)).symm⟩
  obtain ⟨mu, hmu, x, hx, hdiff⟩ := hbad
  exact ⟨lam, mu, hacc_lam, ⟨μs, hstep, hμs⟩, fun hst => hst.2 f₀ w₀ hb, hmu,
    fun hreach => hdiff (fragment_reachable_invariant hM hbar hreach hagree x hx)⟩

/-- Easy direction (unstable form): a non-trivial fragment yields an acceptable unstable
matching and a 1-stable matching not reachable from it by 1-blocking steps. -/
theorem exists_unstable_unreachable_of_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (hfrag : HasNontrivialFragment G c p) :
    ∃ lam mu : Matching α, IsAcceptable G lam ∧ ¬ IsKStable G p.rank 1 lam ∧
      IsKStable G p.rank 1 mu ∧ ¬ KReachable G p.rank 1 lam mu := by
  obtain ⟨lam, mu, hacc, _, hunstab, hstab, hunreach⟩ :=
    exists_almostStable_unreachable_of_hasNontrivialFragment hM p hfrag
  exact ⟨lam, mu, hacc, hunstab, hstab, hunreach⟩

private theorem pred_isSubmatching_of_perfect {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {M μ₁ : Matching α}
    (hstep : KBlockingStep G p.rank 1 M μ₁) (hperf : ∀ u, μ₁.val u ≠ u) :
    IsSubmatching M μ₁ ∧ (missingVerts μ₁ M).Nonempty := by
  rcases hstep with ⟨_, i, j, hb, rfl⟩
  have hij : i ≠ j := G.ne_of_adj hb.1
  have hMi : M.val i = i := by
    by_contra hne
    apply hperf (M.val i)
    change blockingMoveFun M i j (M.val i) = M.val i
    rw [blockingMoveFun, if_neg hne, if_neg hb.2.1, if_pos (Or.inl rfl)]
  have hMj : M.val j = j := by
    by_contra hne
    have hneq_i : M.val j ≠ i := fun h => hb.2.1 (by rw [← h, M.2 j])
    apply hperf (M.val j)
    change blockingMoveFun M i j (M.val j) = M.val j
    rw [blockingMoveFun, if_neg hneq_i, if_neg hne, if_pos (Or.inr rfl)]
  refine ⟨fun x hx => ?_, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperf i, hMi⟩⟩⟩
  have hxi : x ≠ i := fun h => hx (h ▸ hMi)
  have hxj : x ≠ j := fun h => hx (h ▸ hMj)
  rw [blockingMove_apply_other M hij hb.2.1 hxi hxj (by rwa [hMi]) (by rwa [hMj])]

private theorem dReach_of_not_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (hno : ¬ HasNontrivialFragment G c p)
    {μ₁ mu : Matching α} {A : Finset α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 mu)
    (hA : IsMatchInv μ₁ A) (hAne : A.Nonempty) :
    ∀ x : α, μ₁.val x ≠ x → μ₁.val x ≠ mu.val x → dReach G p μ₁ A x := by
  intro x _ hdiff
  by_contra hnotx
  classical
  set F' := (firms c).filter (fun f => ¬ dReach G p μ₁ A f)
  set W' := (workers c).filter (fun w => ¬ dReach G p μ₁ A w)
  have hmapsF : ∀ f ∈ F', μ₁.val f ∈ W' := fun f hf => by
    have hf' := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨hM.stable_maps_firms hstab₁ hf'.1,
      fun h => hf'.2 (by simpa [μ₁.2 f] using dReach_partner hA h)⟩
  have hmapsW : ∀ w ∈ W', μ₁.val w ∈ F' := fun w hw => by
    have hw' := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hM.stable_maps_workers hstab₁ hw'.1,
      fun h => hw'.2 (by simpa [μ₁.2 w] using dReach_partner hA h)⟩
  have hclosed : IsMuClosed G c p μ₁ F' W' := by
    refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, hmapsF, hmapsW, ?_, ?_⟩
    · intro f hf w hw hw_not
      have hf' := Finset.mem_filter.mp hf
      have hw_r : dReach G p μ₁ A w := by
        by_contra h; exact hw_not (Finset.mem_filter.mpr ⟨hw, h⟩)
      have hne_w : w ≠ μ₁.val f := fun h => hw_not (h ▸ hmapsF f hf)
      have hadj_fw : G.Adj f w :=
        (hM.complete f w).mpr (by simp [mem_firms.mp hf'.1, mem_workers.mp hw])
      have hadj_fm : G.Adj f (μ₁.val f) := (hM.complete f (μ₁.val f)).mpr (by
        simp [mem_firms.mp hf'.1, mem_workers.mp (hM.stable_maps_firms hstab₁ hf'.1)])
      have hne_rk : p.rank f (μ₁.val f) ≠ p.rank f w :=
        fun h => hne_w (p.rank_inj f (μ₁.val f) w hadj_fm hadj_fw h).symm
      rcases lt_or_gt_of_ne hne_rk with hlt | hgt
      · exact hlt
      · exfalso; apply hf'.2
        rcases hw_r with ⟨a, ha, hrt⟩
        refine ⟨a, ha, Relation.ReflTransGen.tail hrt
          ⟨hM.stable_isPerfect hstab₁ w, hM.stable_isPerfect hstab₁ f, G.ne_of_adj hadj_fw,
            fun heq => hf'.2 (heq ▸ dReach_partner hA ⟨a, ha, hrt⟩),
            w, Or.inl rfl, f, Or.inl rfl, hadj_fw.symm, hgt⟩⟩
    · intro w hw f hf hf_not
      have hw' := Finset.mem_filter.mp hw
      have hf_r : dReach G p μ₁ A f := by
        by_contra h; exact hf_not (Finset.mem_filter.mpr ⟨hf, h⟩)
      have hne_f : f ≠ μ₁.val w := fun h => hf_not (h ▸ hmapsW w hw)
      have hadj_wf : G.Adj w f :=
        (hM.complete w f).mpr (by simp [mem_workers.mp hw'.1, mem_firms.mp hf])
      have hadj_wm : G.Adj w (μ₁.val w) := (hM.complete w (μ₁.val w)).mpr (by
        simp [mem_workers.mp hw'.1, mem_firms.mp (hM.stable_maps_workers hstab₁ hw'.1)])
      have hne_rk : p.rank w (μ₁.val w) ≠ p.rank w f :=
        fun h => hne_f (p.rank_inj w (μ₁.val w) f hadj_wm hadj_wf h).symm
      rcases lt_or_gt_of_ne hne_rk with hlt | hgt
      · exact hlt
      · exfalso; apply hw'.2
        rcases hf_r with ⟨a, ha, hrt⟩
        refine ⟨a, ha, Relation.ReflTransGen.tail hrt
          ⟨hM.stable_isPerfect hstab₁ f, hM.stable_isPerfect hstab₁ w, G.ne_of_adj hadj_wf,
            fun heq => hw'.2 (heq ▸ dReach_partner hA ⟨a, ha, hrt⟩),
            f, Or.inl rfl, w, Or.inl rfl, hadj_wf.symm, hgt⟩⟩
  have hFne : F'.Nonempty := by
    cases hcx : c x
    · exact ⟨μ₁.val x, hmapsW x (Finset.mem_filter.mpr ⟨mem_workers.mpr hcx, hnotx⟩)⟩
    · exact ⟨x, Finset.mem_filter.mpr ⟨mem_firms.mpr hcx, hnotx⟩⟩
  have hFprop : F'.card < (firms c).card := by
    obtain ⟨a, ha⟩ := hAne
    have hf0 : ∃ f₀ ∈ firms c, dReach G p μ₁ A f₀ := by
      cases hca : c a
      · exact ⟨μ₁.val a, hM.stable_maps_workers hstab₁ (mem_workers.mpr hca),
          ⟨μ₁.val a, (hA a ha).2, .refl⟩⟩
      · exact ⟨a, mem_firms.mpr hca, ⟨a, ha, .refl⟩⟩
    obtain ⟨f₀, hf₀F, hf₀r⟩ := hf0
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hclosed.sub_firms, fun heq => ?_⟩)
    have hf₀in : f₀ ∈ F' := heq ▸ hf₀F
    exact (Finset.mem_filter.mp hf₀in).2 hf₀r
  have hfrag : IsFragment G c p F' W' :=
    (isFragment_iff_exists_stable_closed hM p F' W').mpr ⟨hFne, hFprop, μ₁, hstab₁, hclosed⟩
  apply hno
  refine ⟨F', W', hfrag, fun htriv => hdiff ?_⟩
  have hagree := htriv μ₁ mu hstab₁ hstab
  cases hcx : c x
  · exact hagree.2 x (Finset.mem_filter.mpr ⟨mem_workers.mpr hcx, hnotx⟩)
  · exact hagree.1 x (Finset.mem_filter.mpr ⟨mem_firms.mpr hcx, hnotx⟩)

/-- Hard direction with a quadratic upper bound: when no non-trivial fragment exists, each
acceptable unstable matching reaches each 1-stable matching in at most `n ^ 2 / 4 + 2 * n` moves,
where `n = Fintype.card α` (twice the number of firms). -/
theorem kReachable_short_of_not_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (hno : ¬ HasNontrivialFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ^ 2 / 4 + 2 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu := by
  obtain ⟨h₁, σ₁, hh₁, hdyn₁, h0₁, hstab₁⟩ :=
    NearestStable.k1Stable_reached_linear_of_two_coloring G p c (fun u v h => (hM.complete u v).mp h) hacc
  cases h₁ with
  | zero =>
    have heq : σ₁ (Fin.last 0) = lam := by simpa [Fin.last] using h0₁
    rw [heq] at hstab₁
    exact False.elim (hunstab hstab₁)
  | succ h₁' =>
    let M_prev := σ₁ (Fin.last h₁').castSucc
    let μ₁ := σ₁ (Fin.last (h₁' + 1))
    have hstep_last : KBlockingStep G p.rank 1 M_prev μ₁ := by
      have := hdyn₁.2 (Fin.last h₁')
      simpa [M_prev, μ₁, Fin.succ_last] using this
    have hpref : KReachableIn G p.rank 1 h₁' lam M_prev :=
      ⟨fun i => σ₁ i.castSucc, ⟨hdyn₁.1, fun t => hdyn₁.2 t.castSucc⟩, h0₁, rfl⟩
    obtain ⟨hsub, hAne⟩ := pred_isSubmatching_of_perfect hstep_last (hM.stable_isPerfect hstab₁)
    have hd := dReach_of_not_hasNontrivialFragment hM p hno hstab₁ hstab
      (missingVerts_isMatchInv hsub) hAne
    have hreach_prev : KReachable G p.rank 1 M_prev mu :=
      (kReachable_iff_dReach_of_submatching_kStable G p hstab₁ hstab hsub).mpr hd
    obtain ⟨h₂, σ₂, hh₂, hdyn₂, h0₂, hlast₂⟩ :=
      kReachable_short_of_submatching_kStable G p hstab₁ hstab hsub hreach_prev
    rcases kReachableIn_trans hpref ⟨σ₂, hdyn₂, h0₂, hlast₂⟩ with ⟨σ, hdyn, h0, hlast⟩
    exact ⟨h₁' + h₂, σ, by omega, hdyn, h0, hlast⟩

/-- Hard direction: when no non-trivial fragment exists, each acceptable unstable matching
reaches each 1-stable matching by 1-blocking steps. -/
theorem kReachable_of_not_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (hno : ¬ HasNontrivialFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    KReachable G p.rank 1 lam mu := by
  obtain ⟨_, σ, _, hdyn, h0, hlast⟩ :=
    kReachable_short_of_not_hasNontrivialFragment hM p hno hacc hunstab hstab
  exact kReachable_of_kReachableIn ⟨σ, hdyn, h0, hlast⟩

/-- Equivalence, structural form (Theorem 1, parts (i) and (iii) of Rudov 2024): each acceptable
unstable matching reaches each 1-stable matching iff there is no non-trivial fragment. -/
theorem all_stable_reached_iff_not_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
    ¬ HasNontrivialFragment G c p := by
  constructor
  · intro hall hfrag
    obtain ⟨lam, mu, hacc, hunstab, hstab, hunreach⟩ :=
      exists_unstable_unreachable_of_hasNontrivialFragment hM p hfrag
    exact hunreach (hall lam mu hacc hunstab hstab)
  · intro hno lam mu hacc hunstab hstab
    exact kReachable_of_not_hasNontrivialFragment hM p hno hacc hunstab hstab

/-- Equivalence, almost-stable form (Theorem 1, parts (i) and (ii) of Rudov 2024). -/
theorem all_stable_reached_iff_almostStable
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
    (∀ lam mu : Matching α, IsAcceptable G lam → IsAlmostStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) := by
  constructor
  · intro hall lam mu hacc ⟨_, hstep, _⟩ hstab
    rcases hstep with ⟨_, i, j, hb, _⟩
    exact hall lam mu hacc (fun hs => hs.2 i j hb) hstab
  · intro halmost
    rw [all_stable_reached_iff_not_hasNontrivialFragment hM p]
    intro hfrag
    obtain ⟨lam, mu, hacc, halm, _, hstab, hunreach⟩ :=
      exists_almostStable_unreachable_of_hasNontrivialFragment hM p hfrag
    exact hunreach (halmost lam mu hacc halm hstab)

/-- Equivalence, computable test: each acceptable unstable matching reaches each 1-stable
matching iff `hasNontrivialFragmentBool hM p = false`. -/
theorem all_stable_reached_iff_algo_false
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
    hasNontrivialFragmentBool hM p = false := by
  rw [all_stable_reached_iff_not_hasNontrivialFragment hM p, hasNontrivialFragment_iff_algo hM p]
  cases hasNontrivialFragmentBool hM p <;> simp

end EndStatements

end Roommates.Convergence.FragmentDyn
