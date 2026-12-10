import Convergence.BipartiteK1TargetCore

/-
# Hole-cloning `Fire` step and `B-W` cycle covering (Phase 1)

Implements the star-sweep chain (`starSweep`), the `(T.card / 2 + 1)`-move hole-cloning step
`fire_step` on `D(μ₁)`, and Phase 1 covering all `B-W` cycles of `μ₁` relative to `μ` in at
most `Fintype.card α ^ 2 / 4 + Fintype.card α / 2` moves.
-/

namespace Roommates.Convergence.BipartiteK1Target

open Roommates Roommates.Convergence

section Fire

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Sweep a vertex `s` through a list `L` of distinct disjoint matched edges, strictly decreasing
in `p.rank s ·`, taking exactly `L.length` `1`-blocking moves. -/
private theorem starSweep {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (s : α) : ∀ (L : List α) (M : Matching α),
    IsAcceptable G M → L.Nodup → s ∉ L →
    (∀ z ∈ L, M.val z ≠ z ∧ M.val z ≠ s ∧ M.val z ∉ L) →
    (∀ z ∈ L, G.Adj s z ∧ p.rank z s < p.rank z (M.val z)) →
    (M.val s = s ∨ (M.val s ∉ L ∧ ∀ z ∈ L, M.val s ≠ M.val z ∧ p.rank s z < p.rank s (M.val s))) →
    L.Pairwise (fun a b => p.rank s b < p.rank s a) →
    ∃ M' : Matching α, KReachableIn G p.rank 1 L.length M M' ∧
      (L = [] → M' = M) ∧
      (∀ z_last, L.getLast? = some z_last →
        M'.val s = z_last ∧ M'.val z_last = s ∧
        (M.val s ≠ s → M'.val (M.val s) = M.val s) ∧
        (∀ z ∈ L, z ≠ z_last → M'.val z = z) ∧
        (∀ z ∈ L, M'.val (M.val z) = M.val z) ∧
        (∀ x, x ≠ s → x ≠ M.val s → x ∉ L → (∀ z ∈ L, x ≠ M.val z) → M'.val x = M.val x)) := by
  intro L
  induction L with
  | nil =>
    intro M hM _ _ _ _ _ _
    exact ⟨M, kReachableIn_refl hM, fun _ => rfl, fun _ h => by simp at h⟩
  | cons z rest ih =>
    intro M hM hnd hsL hdisj hadj hcur hdec
    have hz_in : z ∈ z :: rest := List.mem_cons_self
    have hz_disj := hdisj z hz_in
    have hz_adj := hadj z hz_in
    have hsz : s ≠ z := G.ne_of_adj hz_adj.1
    have hMs_ne_z : M.val s ≠ z := by
      rcases hcur with hMs | ⟨hMsL, _⟩
      · rw [hMs]; exact hsz
      · exact fun h => hMsL (h ▸ hz_in)
    have hs_imp : p.rank s z < p.rank s (M.val s) := by
      rcases hcur with hMs | ⟨_, hrank⟩
      · rw [hMs]; exact p.rank_lt_self hz_adj.1
      · exact (hrank z hz_in).2
    have hbp : IsKBlockingPair G p.rank 1 M s z :=
      ⟨hz_adj.1, hMs_ne_z, by omega, by omega⟩
    let M₁ := blockingMove M hsz hMs_ne_z
    have hstep : KBlockingStep G p.rank 1 M M₁ := ⟨hM, s, z, hbp, rfl⟩
    have hM₁_s : M₁.val s = z := blockingMove_apply_left M hsz hMs_ne_z
    have hM₁_z : M₁.val z = s := blockingMove_apply_right M hsz hMs_ne_z
    have hM₁_Ms : M.val s ≠ s → M₁.val (M.val s) = M.val s := by
      intro hne
      change blockingMoveFun M s z (M.val s) = M.val s
      rw [blockingMoveFun, if_neg hne, if_neg hMs_ne_z, if_pos (Or.inl rfl)]
    have hM₁_Mz : M₁.val (M.val z) = M.val z := by
      change blockingMoveFun M s z (M.val z) = M.val z
      rw [blockingMoveFun, if_neg hz_disj.2.1, if_neg hz_disj.1, if_pos (Or.inr rfl)]
    have hM₁_other : ∀ x, x ≠ s → x ≠ z → x ≠ M.val s → x ≠ M.val z → M₁.val x = M.val x :=
      fun x h1 h2 h3 h4 => blockingMove_apply_other M hsz hMs_ne_z h1 h2 h3 h4
    cases rest with
    | nil =>
      refine ⟨M₁, kReachableIn_single hstep, (fun h => by cases h), fun zl hzl => ?_⟩
      simp at hzl; subst hzl
      refine ⟨hM₁_s, hM₁_z, hM₁_Ms, ?_, ?_, ?_⟩
      · intro w hw hne; simp at hw; exact False.elim (hne hw)
      · intro w hw; simp at hw; subst hw; exact hM₁_Mz
      · intro x hxs hxMs hxL hxM
        have hxz : x ≠ z := fun h => hxL (by simp [h])
        have hxMz : x ≠ M.val z := hxM z hz_in
        exact hM₁_other x hxs hxz hxMs hxMz
    | cons z' rest' =>
      set L' := z' :: rest'
      have hnd_cons := List.nodup_cons.mp hnd
      have hz_notin : z ∉ L' := hnd_cons.1
      have hdec_cons := List.pairwise_cons.mp hdec
      have hM₁_on_L' : ∀ w ∈ L', M₁.val w = M.val w := by
        intro w hw
        have hw_in : w ∈ z :: L' := List.mem_cons_of_mem z hw
        have hws : w ≠ s := fun h => hsL (h ▸ hw_in)
        have hwz : w ≠ z := fun h => hz_notin (h ▸ hw)
        have hwMs : w ≠ M.val s := by
          rcases hcur with hMs | ⟨hMsL, _⟩
          · rw [hMs]; exact hws
          · exact fun h => hMsL (h ▸ hw_in)
        have hwMz : w ≠ M.val z := fun h => hz_disj.2.2 (h ▸ hw_in)
        exact hM₁_other w hws hwz hwMs hwMz
      have hcur' : M₁.val s = s ∨ (M₁.val s ∉ L' ∧
          ∀ w ∈ L', M₁.val s ≠ M₁.val w ∧ p.rank s w < p.rank s (M₁.val s)) := by
        right; rw [hM₁_s]; refine ⟨hz_notin, fun w hw => ?_⟩
        rw [hM₁_on_L' w hw]
        refine ⟨fun h => (hdisj w (List.mem_cons_of_mem z hw)).2.2 (h ▸ hz_in), hdec_cons.1 w hw⟩
      have hdisj' : ∀ w ∈ L', M₁.val w ≠ w ∧ M₁.val w ≠ s ∧ M₁.val w ∉ L' := by
        intro w hw
        rw [hM₁_on_L' w hw]
        have hd := hdisj w (List.mem_cons_of_mem z hw)
        exact ⟨hd.1, hd.2.1, fun h => hd.2.2 (List.mem_cons_of_mem z h)⟩
      have hadj' : ∀ w ∈ L', G.Adj s w ∧ p.rank w s < p.rank w (M₁.val w) := by
        intro w hw; rw [hM₁_on_L' w hw]; exact hadj w (List.mem_cons_of_mem z hw)
      obtain ⟨M', hreach', _, hpost'⟩ := ih M₁ hstep.isAcceptable_right hnd_cons.2
        (fun h => hsL (List.mem_cons_of_mem z h)) hdisj' hadj' hcur' hdec_cons.2
      refine ⟨M', kReachableIn_head hstep hreach', (fun h => by cases h), fun zl hzl => ?_⟩
      have hzl' : L'.getLast? = some zl := by simpa [L'] using hzl
      obtain ⟨hM's, hM'zl, hM'Ms₁, hM'z, hM'Mz, hM'oth⟩ := hpost' zl hzl'
      have hM'z_single : M'.val z = z := by
        have := hM'Ms₁ (by rw [hM₁_s]; exact hsz.symm)
        rwa [hM₁_s] at this
      have hM'Mz_single : M'.val (M.val z) = M.val z := by
        have h1 : M.val z ≠ s := hz_disj.2.1
        have h2 : M.val z ≠ M₁.val s := by rw [hM₁_s]; exact hz_disj.1
        have h3 : M.val z ∉ L' := fun h => hz_disj.2.2 (List.mem_cons_of_mem z h)
        have h4 : ∀ w ∈ L', M.val z ≠ M₁.val w := by
          intro w hw; rw [hM₁_on_L' w hw]
          intro h; exact hz_notin (by rw [← M.2 z, h, M.2 w]; exact hw)
        rw [hM'oth (M.val z) h1 h2 h3 h4, hM₁_Mz]
      have hM'Ms_single : M.val s ≠ s → M'.val (M.val s) = M.val s := by
        intro hne
        have hMs_in : M.val s ∉ z :: L' := by
          rcases hcur with h0 | ⟨h0, _⟩
          · exact False.elim (hne h0)
          · exact h0
        have h1 : M.val s ≠ s := hne
        have h2 : M.val s ≠ M₁.val s := by rw [hM₁_s]; exact hMs_ne_z
        have h3 : M.val s ∉ L' := fun h => hMs_in (List.mem_cons_of_mem z h)
        have h4 : ∀ w ∈ L', M.val s ≠ M₁.val w := by
          intro w hw; rw [hM₁_on_L' w hw]
          rcases hcur with h0 | ⟨_, hr⟩
          · exact False.elim (hne h0)
          · exact (hr w (List.mem_cons_of_mem z hw)).1
        rw [hM'oth (M.val s) h1 h2 h3 h4, hM₁_Ms hne]
      refine ⟨hM's, hM'zl, hM'Ms_single, ?_, ?_, ?_⟩
      · intro w hw hne
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hM'z_single
        · exact hM'z w hw' hne
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hM'Mz_single
        · rw [← hM₁_on_L' w hw']; exact hM'Mz w hw'
      · intro x hxs hxMs hxL hxM
        have hxz : x ≠ z := fun h => hxL (by simp [h])
        have hxL' : x ∉ L' := fun h => hxL (List.mem_cons_of_mem z h)
        have hxM' : ∀ w ∈ L', x ≠ M₁.val w := by
          intro w hw; rw [hM₁_on_L' w hw]; exact hxM w (List.mem_cons_of_mem z hw)
        rw [hM'oth x hxs (by rw [hM₁_s]; exact hxz) hxL' hxM']
        exact hM₁_other x hxs hxz hxMs (hxM z hz_in)

/-- Sort a finset of neighbors of `s` into a duplicate-free list strictly decreasing in `p.rank s ·`. -/
private theorem exists_sorted_desc {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (s : α) (S : Finset α) (hadj : ∀ z ∈ S, G.Adj s z) :
    ∃ L : List α, L.Nodup ∧ (∀ z, z ∈ L ↔ z ∈ S) ∧ L.length = S.card ∧
      L.Pairwise (fun a b => p.rank s b < p.rank s a) := by
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.card_empty] at hn; subst hn
      exact ⟨[], List.nodup_nil, fun z => by simp, by simp, List.Pairwise.nil⟩
    · obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S (fun z => p.rank s z) hne
      let S' := S.erase m
      have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one hmS
      have hadj' : ∀ z ∈ S', G.Adj s z := fun z hz => hadj z (Finset.mem_of_mem_erase hz)
      obtain ⟨rest, hnd, hmem, hlen, hpw⟩ := ih S'.card (by omega) S' hadj' rfl
      have hm_notin : m ∉ rest := fun h => (Finset.notMem_erase m S) ((hmem m).mp h)
      refine ⟨m :: rest, List.nodup_cons.mpr ⟨hm_notin, hnd⟩, fun z => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, hmem, S', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hz⟩); exact hmS; exact hz
        · intro hz
          by_cases hzm : z = m
          · left; exact hzm
          · right; exact ⟨hzm, hz⟩
      · simp [hlen]; omega
      · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, hpw⟩
        have hw' := (hmem w).mp hw
        have hwm : w ≠ m := (Finset.mem_erase.mp hw').1
        have hwS : w ∈ S := Finset.mem_of_mem_erase hw'
        have hle := hmax w hwS
        have hne_r : p.rank s w ≠ p.rank s m :=
          fun h => hwm (p.rank_inj s w m (hadj w hwS) (hadj m hmS) h)
        omega

/-- Pick one witness endpoint per `μ₁`-edge in `T`, splitting into those attracted to `a` (`Sa`)
and those attracted to `μ₁ a` (`Sb`). -/
private theorem splitTargets {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ : Matching α} {a : α} {T : Finset α}
    (hT : IsMatchInv μ₁ T) (hd : ∀ x ∈ T, dEdgeStep G p μ₁ a x) :
    ∃ Sa Sb : Finset α,
      Sa ⊆ T ∧ Sb ⊆ T ∧ Disjoint Sa Sb ∧
      Sa.card + Sb.card = T.card / 2 ∧
      (∀ z ∈ Sa, μ₁.val z ∉ Sa ∧ μ₁.val z ∉ Sb ∧ G.Adj a z ∧ p.rank z a < p.rank z (μ₁.val z)) ∧
      (∀ z ∈ Sb, μ₁.val z ∉ Sa ∧ μ₁.val z ∉ Sb ∧
        G.Adj (μ₁.val a) z ∧ p.rank z (μ₁.val a) < p.rank z (μ₁.val z)) ∧
      (∀ x ∈ T, x ∈ Sa ∨ μ₁.val x ∈ Sa ∨ x ∈ Sb ∨ μ₁.val x ∈ Sb) := by
  induction hn : T.card using Nat.strongRecOn generalizing T with
  | ind n ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Finset.card_empty] at hn; subst hn
      refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
        by simp, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
    · have hmx_ne : μ₁.val x ≠ x := (hT x hx).1
      have hmx_T : μ₁.val x ∈ T := (hT x hx).2
      set T' := (T.erase x).erase (μ₁.val x)
      have hT'_sub : T' ⊆ T := fun y hy => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hT' : IsMatchInv μ₁ T' := by
        intro y hy
        simp only [T', Finset.mem_erase] at hy ⊢
        refine ⟨(hT y hy.2.2).1, ?_, ?_, (hT y hy.2.2).2⟩
        · intro h; exact hy.2.1 (by rw [← μ₁.2 y, h, μ₁.2 x])
        · intro h; exact hy.1 (by rw [← μ₁.2 y, h])
      have hcard : T'.card + 2 = T.card := by
        have h1 : μ₁.val x ∈ T.erase x := Finset.mem_erase.mpr ⟨hmx_ne, hmx_T⟩
        have h2 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one h1
        have h3 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
        omega
      obtain ⟨Sa', Sb', hSa'T, hSb'T, hdisj', hsum', hPa', hPb', hcov'⟩ :=
        ih T'.card (by omega) hT' (fun y hy => hd y (hT'_sub hy)) rfl
      rcases hd x hx with ⟨_, _, _, _, u, hu, z, hz, hadj_uz, hlt_uz⟩
      have hz_T : z ∈ T := by rcases hz with rfl | rfl; exact hx; exact hmx_T
      have hmz_pair : z = x ∧ μ₁.val z = μ₁.val x ∨ z = μ₁.val x ∧ μ₁.val z = x := by
        rcases hz with rfl | rfl
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, μ₁.2 x⟩
      have hz_not_T' : z ∉ T' := by
        simp only [T', Finset.mem_erase, not_and]
        rcases hz with rfl | rfl
        · intro _ h; exact False.elim (h rfl)
        · intro h; exact False.elim (h rfl)
      have hmz_not_T' : μ₁.val z ∉ T' := by
        simp only [T', Finset.mem_erase, not_and]
        rcases hmz_pair with ⟨_, hmz⟩ | ⟨_, hmz⟩
        · rw [hmz]; intro h; exact False.elim (h rfl)
        · rw [hmz]; intro _ h; exact False.elim (h rfl)
      have hmz_ne_z : μ₁.val z ≠ z := (hT z hz_T).1
      have hcov_step : ∀ y ∈ T, y = z ∨ μ₁.val y = z ∨ y ∈ T' := by
        intro y hy
        by_cases hyx : y = x
        · rcases hmz_pair with ⟨h1, _⟩ | ⟨_, h2⟩
          · left; rw [hyx, h1]
          · right; left; rw [hyx, ← h2, μ₁.2 z]
        · by_cases hymx : y = μ₁.val x
          · rcases hmz_pair with ⟨_, h2⟩ | ⟨h1, _⟩
            · right; left; rw [hymx, ← h2, μ₁.2 z]
            · left; rw [hymx, h1]
          · right; right; exact Finset.mem_erase.mpr ⟨hymx, Finset.mem_erase.mpr ⟨hyx, hy⟩⟩
      rcases hu with rfl | rfl
      · refine ⟨insert z Sa', Sb', Finset.insert_subset hz_T (hSa'T.trans hT'_sub),
          hSb'T.trans hT'_sub,
          Finset.disjoint_insert_left.mpr ⟨fun h => hz_not_T' (hSb'T h), hdisj'⟩, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (fun h => hz_not_T' (hSa'T h))]; omega
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact ⟨fun h => by
              rcases Finset.mem_insert.mp h with h1 | h1
              · exact hmz_ne_z h1
              · exact hmz_not_T' (hSa'T h1),
              fun h => hmz_not_T' (hSb'T h), hadj_uz, hlt_uz⟩
          · have hP := hPa' w hw'
            refine ⟨fun h => ?_, hP.2.1, hP.2.2.1, hP.2.2.2⟩
            rcases Finset.mem_insert.mp h with h1 | h1
            · exact hmz_not_T' (by rw [← h1, μ₁.2 w]; exact hSa'T hw')
            · exact hP.1 h1
        · intro w hw
          have hP := hPb' w hw
          refine ⟨fun h => ?_, hP.2.1, hP.2.2.1, hP.2.2.2⟩
          rcases Finset.mem_insert.mp h with h1 | h1
          · exact hmz_not_T' (by rw [← h1, μ₁.2 w]; exact hSb'T hw)
          · exact hP.1 h1
        · intro y hy
          rcases hcov_step y hy with rfl | hmy | hy'
          · left; exact Finset.mem_insert_self _ _
          · right; left; rw [hmy]; exact Finset.mem_insert_self _ _
          · rcases hcov' y hy' with h1 | h2 | h3 | h4
            · left; exact Finset.mem_insert_of_mem h1
            · right; left; exact Finset.mem_insert_of_mem h2
            · right; right; left; exact h3
            · right; right; right; exact h4
      · refine ⟨Sa', insert z Sb', hSa'T.trans hT'_sub,
          Finset.insert_subset hz_T (hSb'T.trans hT'_sub),
          Finset.disjoint_insert_right.mpr ⟨fun h => hz_not_T' (hSa'T h), hdisj'⟩, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (fun h => hz_not_T' (hSb'T h))]; omega
        · intro w hw
          have hP := hPa' w hw
          refine ⟨hP.1, fun h => ?_, hP.2.2.1, hP.2.2.2⟩
          rcases Finset.mem_insert.mp h with h1 | h1
          · exact hmz_not_T' (by rw [← h1, μ₁.2 w]; exact hSa'T hw)
          · exact hP.2.1 h1
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact ⟨fun h => hmz_not_T' (hSa'T h), fun h => by
              rcases Finset.mem_insert.mp h with h1 | h1
              · exact hmz_ne_z h1
              · exact hmz_not_T' (hSb'T h1),
              hadj_uz, hlt_uz⟩
          · have hP := hPb' w hw'
            refine ⟨hP.1, fun h => ?_, hP.2.2.1, hP.2.2.2⟩
            rcases Finset.mem_insert.mp h with h1 | h1
            · exact hmz_not_T' (by rw [← h1, μ₁.2 w]; exact hSb'T hw')
            · exact hP.2.1 h1
        · intro y hy
          rcases hcov_step y hy with rfl | hmy | hy'
          · right; right; left; exact Finset.mem_insert_self _ _
          · right; right; right; rw [hmy]; exact Finset.mem_insert_self _ _
          · rcases hcov' y hy' with h1 | h2 | h3 | h4
            · left; exact h1
            · right; left; exact h2
            · right; right; left; exact Finset.mem_insert_of_mem h3
            · right; right; right; exact Finset.mem_insert_of_mem h4

/-- The `Fire(a, T)` hole-cloning step: given `a ∈ A` (`b = μ₁ a`) and a `μ₁`-invariant target
set `T` disjoint from `A` with `dEdgeStep a x` for all `x ∈ T`, `subMatching μ₁ A` reaches
`subMatching μ₁ (((A.erase a).erase (μ₁ a)) ∪ T)` in `T.card / 2 + 1` `1`-blocking moves. -/
theorem fire_step {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ : Matching α} {A T : Finset α} {a : α}
    (hstab : IsKStable G p.rank 1 μ₁)
    (hA : IsMatchInv μ₁ A) (haA : a ∈ A)
    (hT : IsMatchInv μ₁ T) (hdisj : Disjoint A T)
    (hd : ∀ x ∈ T, dEdgeStep G p μ₁ a x) :
    ∃ (hA' : IsMatchInv μ₁ (((A.erase a).erase (μ₁.val a)) ∪ T)),
      KReachableIn G p.rank 1 (T.card / 2 + 1) (subMatching μ₁ hA) (subMatching μ₁ hA') := by
  set b := μ₁.val a with hb_def
  have hab : a ≠ b := (hA a haA).1.symm
  have hbA : b ∈ A := (hA a haA).2
  have hmb : μ₁.val b = a := by rw [hb_def, μ₁.2 a]
  have hA' : IsMatchInv μ₁ (((A.erase a).erase b) ∪ T) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxT
    · simp only [Finset.mem_erase] at hxA
      refine ⟨(hA x hxA.2.2).1, Finset.mem_union_left T ?_⟩
      simp only [Finset.mem_erase]
      refine ⟨fun h => hxA.2.1 (by rw [← μ₁.2 x, h, hmb]),
        fun h => hxA.1 (by rw [← μ₁.2 x, h, hb_def]), (hA x hxA.2.2).2⟩
    · exact ⟨(hT x hxT).1, Finset.mem_union_right _ (hT x hxT).2⟩
  refine ⟨hA', ?_⟩
  obtain ⟨Sa, Sb, hSaT, hSbT, hdisj_ab, hsum, hPa, hPb, hcov⟩ := splitTargets p hT hd
  obtain ⟨La, hLa_nd, hLa_mem, hLa_len, hLa_pw⟩ :=
    exists_sorted_desc p a Sa (fun z hz => (hPa z hz).2.2.1)
  obtain ⟨Lb, hLb_nd, hLb_mem, hLb_len, hLb_pw⟩ :=
    exists_sorted_desc p b Sb (fun z hz => (hPb z hz).2.2.1)
  let M₀ := subMatching μ₁ hA
  have hM₀_acc : IsAcceptable G M₀ := subMatching_isAcceptable hstab.1 hA
  have hnotA_of_T : ∀ x ∈ T, x ∉ A := fun x hx hxA => Finset.disjoint_left.mp hdisj hxA hx
  have hM₀_on_T : ∀ x ∈ T, M₀.val x = μ₁.val x := fun x hx => subMatching_apply_not_mem hA (hnotA_of_T x hx)
  have hM₀_a : M₀.val a = a := subMatching_apply_mem hA haA
  have hM₀_b : M₀.val b = b := subMatching_apply_mem hA hbA
  have ha_not_T : a ∉ T := fun h => hnotA_of_T a h haA
  have hb_not_T : b ∉ T := fun h => hnotA_of_T b h hbA
  have hgl : ∀ {L : List α} (hne : L ≠ []), ∃ zl, L.getLast? = some zl := fun hne => Option.ne_none_iff_exists'.mp (by simpa [List.getLast?_eq_none_iff] using hne)
  obtain ⟨M₁, hr₁, hM₁_nil, hM₁_last⟩ := starSweep p a La M₀ hM₀_acc hLa_nd
    (fun h => ha_not_T (hSaT ((hLa_mem a).mp h)))
    (fun z hz => by
      have hzS : z ∈ Sa := (hLa_mem z).mp hz
      rw [hM₀_on_T z (hSaT hzS)]
      exact ⟨(hT z (hSaT hzS)).1, fun h => ha_not_T (h ▸ (hT z (hSaT hzS)).2),
        fun h => (hPa z hzS).1 ((hLa_mem _).mp h)⟩)
    (fun z hz => by
      have hzS : z ∈ Sa := (hLa_mem z).mp hz
      rw [hM₀_on_T z (hSaT hzS)]; exact (hPa z hzS).2.2)
    (Or.inl hM₀_a) hLa_pw
  have hM₁_acc : IsAcceptable G M₁ := by
    have hkr := kReachable_of_kReachableIn hr₁
    induction hkr with
    | refl => exact hM₀_acc
    | tail _ hs _ => exact hs.isAcceptable_right
  have hM₁_other_all : ∀ x, x ≠ a → x ∉ Sa → (∀ z ∈ Sa, x ≠ μ₁.val z) → M₁.val x = M₀.val x := by
    intro x hxa hxSa hxMSa
    cases hLa_eq : La with
    | nil => rw [hM₁_nil hLa_eq]
    | cons _ _ =>
      have hne : La ≠ [] := by rw [hLa_eq]; exact List.cons_ne_nil _ _
      obtain ⟨zl, hzl⟩ := hgl hne
      have hpost := (hM₁_last zl hzl).2.2.2.2.2
      refine hpost x hxa (by rw [hM₀_a]; exact hxa) (fun h => hxSa ((hLa_mem x).mp h)) ?_
      intro z hz; rw [hM₀_on_T z (hSaT ((hLa_mem z).mp hz))]; exact hxMSa z ((hLa_mem z).mp hz)
  have hM₁_b : M₁.val b = b := by
    rw [hM₁_other_all b hab.symm (fun h => hb_not_T (hSaT h))
      (fun z hz h => hb_not_T (h ▸ (hT z (hSaT hz)).2)), hM₀_b]
  have hM₁_on_Sb : ∀ z ∈ Sb, M₁.val z = μ₁.val z := by
    intro z hz
    rw [hM₁_other_all z (fun h => ha_not_T (h ▸ hSbT hz))
      (fun h => Finset.disjoint_left.mp hdisj_ab h hz)
      (fun w hw h => (hPa w hw).2.1 (h ▸ hz)), hM₀_on_T z (hSbT hz)]
  obtain ⟨M₂, hr₂, hM₂_nil, hM₂_last⟩ := starSweep p b Lb M₁ hM₁_acc hLb_nd
    (fun h => hb_not_T (hSbT ((hLb_mem b).mp h)))
    (fun z hz => by
      have hzS : z ∈ Sb := (hLb_mem z).mp hz
      rw [hM₁_on_Sb z hzS]
      exact ⟨(hT z (hSbT hzS)).1, fun h => by
        have := (hT z (hSbT hzS)).2; rw [h] at this; exact hb_not_T this,
        fun h => (hPb z hzS).2.1 ((hLb_mem _).mp h)⟩)
    (fun z hz => by
      have hzS : z ∈ Sb := (hLb_mem z).mp hz
      rw [hM₁_on_Sb z hzS]; exact (hPb z hzS).2.2)
    (Or.inl hM₁_b) hLb_pw
  have hM₂_acc : IsAcceptable G M₂ := by
    have hkr := kReachable_of_kReachableIn hr₂
    induction hkr with
    | refl => exact hM₁_acc
    | tail _ hs _ => exact hs.isAcceptable_right
  have hM₂_other_all : ∀ x, x ≠ b → x ∉ Sb → (∀ z ∈ Sb, x ≠ μ₁.val z) → M₂.val x = M₁.val x := by
    intro x hxb hxSb hxMSb
    cases hLb_eq : Lb with
    | nil => rw [hM₂_nil hLb_eq]
    | cons _ _ =>
      have hne : Lb ≠ [] := by rw [hLb_eq]; exact List.cons_ne_nil _ _
      obtain ⟨zl, hzl⟩ := hgl hne
      have hpost := (hM₂_last zl hzl).2.2.2.2.2
      refine hpost x hxb (by rw [hM₁_b]; exact hxb) (fun h => hxSb ((hLb_mem x).mp h)) ?_
      intro z hz; rw [hM₁_on_Sb z ((hLb_mem z).mp hz)]; exact hxMSb z ((hLb_mem z).mp hz)
  have hM₂_a : M₂.val a = M₁.val a :=
    hM₂_other_all a hab (fun h => ha_not_T (hSbT h))
      (fun z hz h => ha_not_T (h ▸ (hT z (hSbT hz)).2))
  have hadj_ab : G.Adj a b := (hstab.1 a).resolve_left hab.symm
  have hM₂a_prop : M₂.val a = a ∨ (M₂.val a ∈ Sa ∧ p.rank a b < p.rank a (M₂.val a)) := by
    rw [hM₂_a]
    cases hLa_eq : La with
    | nil => left; rw [hM₁_nil hLa_eq, hM₀_a]
    | cons _ _ =>
      right
      have hne : La ≠ [] := by rw [hLa_eq]; exact List.cons_ne_nil _ _
      obtain ⟨zl, hzl⟩ := hgl hne
      have h1 := (hM₁_last zl hzl).1
      have hzl_in : zl ∈ Sa := (hLa_mem zl).mp (List.mem_of_getLast? hzl)
      rw [h1]; refine ⟨hzl_in, ?_⟩
      have hP := hPa zl hzl_in
      have hzl_ne_b : zl ≠ b := fun h => hb_not_T (h ▸ hSaT hzl_in)
      have hle : p.rank a b ≤ p.rank a zl := by
        by_contra hlt; push_neg at hlt
        exact hstab.2 a zl ⟨hP.2.2.1, fun h => hzl_ne_b (by rw [← h, hb_def]),
          by rw [← hb_def]; omega, by omega⟩
      have hne_r : p.rank a b ≠ p.rank a zl :=
        fun h => hzl_ne_b.symm (p.rank_inj a b zl hadj_ab hP.2.2.1 h)
      omega
  have hM₂b_prop : M₂.val b = b ∨ (M₂.val b ∈ Sb ∧ p.rank b a < p.rank b (M₂.val b)) := by
    cases hLb_eq : Lb with
    | nil => left; rw [hM₂_nil hLb_eq, hM₁_b]
    | cons _ _ =>
      right
      have hne : Lb ≠ [] := by rw [hLb_eq]; exact List.cons_ne_nil _ _
      obtain ⟨zl, hzl⟩ := hgl hne
      have h1 := (hM₂_last zl hzl).1
      have hzl_in : zl ∈ Sb := (hLb_mem zl).mp (List.mem_of_getLast? hzl)
      rw [h1]; refine ⟨hzl_in, ?_⟩
      have hP := hPb zl hzl_in
      have hzl_ne_a : zl ≠ a := fun h => ha_not_T (h ▸ hSbT hzl_in)
      have hle : p.rank b a ≤ p.rank b zl := by
        by_contra hlt; push_neg at hlt
        have hP2 := hP.2.2.2; rw [← hb_def] at hP2
        exact hstab.2 b zl ⟨hP.2.2.1, fun h => hzl_ne_a (by rw [← h, hmb]),
          by rw [hmb]; omega, by omega⟩
      have hne_r : p.rank b a ≠ p.rank b zl :=
        fun h => hzl_ne_a.symm (p.rank_inj b a zl hadj_ab.symm hP.2.2.1 h)
      omega
  have hM₂a_ne_b : M₂.val a ≠ b := by
    rcases hM₂a_prop with h | ⟨h, _⟩
    · rw [h]; exact hab
    · exact fun he => hb_not_T (he ▸ hSaT h)
  have hbp : IsKBlockingPair G p.rank 1 M₂ a b := by
    refine ⟨hadj_ab, hM₂a_ne_b, ?_, ?_⟩
    · rcases hM₂a_prop with h | ⟨_, h⟩
      · rw [h]; have := p.rank_lt_self hadj_ab; omega
      · omega
    · rcases hM₂b_prop with h | ⟨_, h⟩
      · rw [h]; have := p.rank_lt_self hadj_ab.symm; omega
      · omega
  let M₃ := blockingMove M₂ hab hM₂a_ne_b
  have hstep3 : KBlockingStep G p.rank 1 M₂ M₃ := ⟨hM₂_acc, a, b, hbp, rfl⟩
  have hM₃_eq : M₃ = subMatching μ₁ hA' := by
    apply Subtype.ext; ext x
    by_cases hxa : x = a
    · subst hxa
      rw [blockingMove_apply_left M₂ hab hM₂a_ne_b, subMatching_apply_not_mem hA']
      simp [ha_not_T]
    by_cases hxb : x = b
    · subst hxb
      rw [blockingMove_apply_right M₂ hab hM₂a_ne_b, subMatching_apply_not_mem hA', hmb]
      simp [hb_not_T]
    by_cases hxT : x ∈ T
    · rw [subMatching_apply_mem hA' (Finset.mem_union_right _ hxT)]
      by_cases hxMa : x = M₂.val a
      · change blockingMoveFun M₂ a b x = x
        rw [blockingMoveFun, if_neg hxa, if_neg hxb, if_pos (Or.inl hxMa)]
      by_cases hxMb : x = M₂.val b
      · change blockingMoveFun M₂ a b x = x
        rw [blockingMoveFun, if_neg hxa, if_neg hxb, if_pos (Or.inr hxMb)]
      rw [blockingMove_apply_other M₂ hab hM₂a_ne_b hxa hxb hxMa hxMb]
      rcases hcov x hxT with hxSa | hmxSa | hxSb | hmxSb
      · rw [hM₂_other_all x hxb (fun h => Finset.disjoint_left.mp hdisj_ab hxSa h)
          (fun z hz h => (hPb z hz).1 (h ▸ hxSa))]
        have hLa_ne : La ≠ [] := fun h => by have := (hLa_mem x).mpr hxSa; rw [h] at this; simp at this
        obtain ⟨zl, hzl⟩ := hgl hLa_ne
        have hx_ne_zl : x ≠ zl := fun h => hxMa (by rw [hM₂_a, (hM₁_last zl hzl).1, h])
        exact (hM₁_last zl hzl).2.2.2.1 x ((hLa_mem x).mpr hxSa) hx_ne_zl
      · rw [hM₂_other_all x hxb (fun h => (hPa (μ₁.val x) hmxSa).2.1 (by simpa [μ₁.2 x] using h))
          (fun z hz h => Finset.disjoint_left.mp hdisj_ab hmxSa (by rw [h, μ₁.2 z]; exact hz))]
        have hLa_ne : La ≠ [] := fun h => by
          have := (hLa_mem (μ₁.val x)).mpr hmxSa; rw [h] at this; simp at this
        obtain ⟨zl, hzl⟩ := hgl hLa_ne
        have h1 := (hM₁_last zl hzl).2.2.2.2.1 (μ₁.val x) ((hLa_mem _).mpr hmxSa)
        rw [hM₀_on_T (μ₁.val x) (hSaT hmxSa), μ₁.2 x] at h1; exact h1
      · have hLb_ne : Lb ≠ [] := fun h => by have := (hLb_mem x).mpr hxSb; rw [h] at this; simp at this
        obtain ⟨zl, hzl⟩ := hgl hLb_ne
        have hx_ne_zl : x ≠ zl := fun h => hxMb (by rw [(hM₂_last zl hzl).1, h])
        exact (hM₂_last zl hzl).2.2.2.1 x ((hLb_mem x).mpr hxSb) hx_ne_zl
      · have hLb_ne : Lb ≠ [] := fun h => by
          have := (hLb_mem (μ₁.val x)).mpr hmxSb; rw [h] at this; simp at this
        obtain ⟨zl, hzl⟩ := hgl hLb_ne
        have h1 := (hM₂_last zl hzl).2.2.2.2.1 (μ₁.val x) ((hLb_mem _).mpr hmxSb)
        rw [hM₁_on_Sb (μ₁.val x) hmxSb, μ₁.2 x] at h1; exact h1
    · have hxMa : x ≠ M₂.val a := by
        rcases hM₂a_prop with h | ⟨h, _⟩
        · rw [h]; exact hxa
        · exact fun he => hxT (he ▸ hSaT h)
      have hxMb : x ≠ M₂.val b := by
        rcases hM₂b_prop with h | ⟨h, _⟩
        · rw [h]; exact hxb
        · exact fun he => hxT (he ▸ hSbT h)
      rw [blockingMove_apply_other M₂ hab hM₂a_ne_b hxa hxb hxMa hxMb]
      rw [hM₂_other_all x hxb (fun h => hxT (hSbT h)) (fun z hz h => hxT (h ▸ (hT z (hSbT hz)).2))]
      rw [hM₁_other_all x hxa (fun h => hxT (hSaT h)) (fun z hz h => hxT (h ▸ (hT z (hSaT hz)).2))]
      by_cases hxA : x ∈ A
      · have hxA' : x ∈ ((A.erase a).erase b) ∪ T :=
          Finset.mem_union_left T (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxA⟩⟩)
        rw [subMatching_apply_mem hA hxA, subMatching_apply_mem hA' hxA']
      · have hxA' : x ∉ ((A.erase a).erase b) ∪ T := by
          simp only [Finset.mem_union, Finset.mem_erase, not_or]; exact ⟨fun h => hxA h.2.2, hxT⟩
        rw [subMatching_apply_not_mem hA hxA, subMatching_apply_not_mem hA' hxA']
  have htot := kReachableIn_trans (kReachableIn_trans hr₁ hr₂) (kReachableIn_single hstep3)
  rw [hM₃_eq, hLa_len, hLb_len, hsum] at htot
  exact htot

open Classical in
/-- Set of `WSet` vertices lying on a `B-W` cycle of `M` relative to `μ`. -/
private noncomputable def bwCycleVerts {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (M μ : Matching α) : Finset α :=
  Finset.univ.filter (fun u => Relation.TransGen (bwStep p M μ) u u)

omit [DecidableEq α] in
private theorem bwCycle_matched {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {M μ : Matching α} (hstab : IsKStable G p.rank 1 μ) {u : α}
    (hu : Relation.TransGen (bwStep p M μ) u u) :
    M.val u ≠ u ∧ M.val u ≠ μ.val u ∧ WSet p M μ u := by
  have hW : WSet p M μ u := by
    cases hu using Relation.TransGen.head_induction_on with
    | single h => exact h.1
    | head h _ _ => exact h.1
  have hne : M.val u ≠ μ.val u := by
    intro h; unfold WSet at hW; rw [h] at hW; omega
  have hfrom : ∀ {c : α}, bwStep p M μ c u → M.val u ≠ u := by
    intro c hc
    have h1 := hc.2.1; have h2 := hc.2.2
    have hns : M.val (μ.val c) ≠ μ.val c := by
      intro h; have hr := rank_le_self_of_acc p hstab.1 (μ.val c)
      unfold BSet at h1; rw [h] at h1; omega
    intro h; apply hns; rw [← h2, M.2 (μ.val c)] at h; exact h.symm
  have hns : M.val u ≠ u := by
    cases hu with
    | single hc => exact hfrom hc
    | tail _ hc => exact hfrom hc
  exact ⟨hns, hne, hW⟩

omit [DecidableEq α] in
private theorem bwStep_rev_dEdgeStep {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hacc₁ : IsAcceptable G μ₁) (hstab : IsKStable G p.rank 1 μ)
    {a b : α} (hab : bwStep p μ₁ μ a b) (ha_ns : μ₁.val a ≠ a) :
    dEdgeStep G p μ₁ b a := by
  have hb_ns : μ₁.val (μ.val a) ≠ μ.val a := by
    intro h; have hr := rank_le_self_of_acc p hstab.1 (μ.val a)
    have h1 := hab.2.1; unfold BSet at h1; rw [h] at h1; omega
  have hb_self : μ₁.val b ≠ b := by
    rw [← hab.2.2, μ₁.2 (μ.val a)]; exact hb_ns.symm
  have hmb : μ₁.val b = μ.val a := by rw [← hab.2.2, μ₁.2 (μ.val a)]
  have ha_ne_b : a ≠ b := by
    intro h; subst h; have h1 := hab.1; unfold WSet at h1; rw [hmb] at h1; omega
  have ha_ne_mb : a ≠ μ₁.val b := by
    rw [hmb]; intro h
    have hr := rank_le_self_of_acc p hacc₁ a
    have h1 := hab.1; unfold WSet at h1; rw [← h] at h1; omega
  have hadj : G.Adj (μ.val a) a := ((hstab.1 a).resolve_left (by rw [← hmb]; exact ha_ne_mb.symm)).symm
  exact ⟨hb_self, ha_ns, ha_ne_b, ha_ne_mb, μ.val a, Or.inr hmb.symm, a, Or.inl rfl, hadj, hab.1⟩

omit [DecidableEq α] in
private theorem bwCycle_has_dStep_back {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hacc₁ : IsAcceptable G μ₁) (hstab : IsKStable G p.rank 1 μ)
    {u : α} (hu : Relation.TransGen (bwStep p μ₁ μ) u u) :
    ∃ c : α, dEdgeStep G p μ₁ u c ∧ Relation.ReflTransGen (dEdgeStep G p μ₁) c u ∧
      Relation.TransGen (bwStep p μ₁ μ) c c ∧ bwStep p μ₁ μ c u := by
  have hrev : ∀ {x y : α}, Relation.TransGen (bwStep p μ₁ μ) x y →
      Relation.TransGen (bwStep p μ₁ μ) y x →
      Relation.ReflTransGen (dEdgeStep G p μ₁) y x := by
    intro x y hxy hyx
    induction hxy with
    | single h =>
      have hx_ns := (bwCycle_matched p hstab (Relation.TransGen.trans (Relation.TransGen.single h) hyx)).1
      exact Relation.ReflTransGen.single (bwStep_rev_dEdgeStep p hacc₁ hstab h hx_ns)
    | tail hxz hzy ih =>
      have hzx : Relation.TransGen (bwStep p μ₁ μ) _ x := Relation.TransGen.head hzy hyx
      have hz_ns := (bwCycle_matched p hstab (Relation.TransGen.trans hzx hxz)).1
      exact Relation.ReflTransGen.head (bwStep_rev_dEdgeStep p hacc₁ hstab hzy hz_ns) (ih hzx)
  cases hu with
  | single h =>
    have hu_ns := (bwCycle_matched p hstab (Relation.TransGen.single h)).1
    have hds := bwStep_rev_dEdgeStep p hacc₁ hstab h hu_ns
    exact False.elim (hds.2.2.1 rfl)
  | tail huc hcu =>
    have hc_cyc : Relation.TransGen (bwStep p μ₁ μ) _ _ := Relation.TransGen.head hcu huc
    have hc_ns := (bwCycle_matched p hstab hc_cyc).1
    exact ⟨_, bwStep_rev_dEdgeStep p hacc₁ hstab hcu hc_ns,
      hrev huc (Relation.TransGen.single hcu), hc_cyc, hcu⟩

private theorem bwCycle_subMatching_lift {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} {A : Finset α} (hA : IsMatchInv μ₁ A) (hstab : IsKStable G p.rank 1 μ)
    {u : α} (hu : Relation.TransGen (bwStep p (subMatching μ₁ hA) μ) u u) :
    u ∉ A ∧ μ₁.val u ∉ A ∧ Relation.TransGen (bwStep p μ₁ μ) u u := by
  let M := subMatching μ₁ hA
  have hnotA : ∀ {x : α}, Relation.TransGen (bwStep p M μ) x x → x ∉ A := by
    intro x hx hxA
    have hns := (bwCycle_matched p hstab hx).1
    exact hns (subMatching_apply_mem hA hxA)
  have hstep : ∀ {x y : α}, Relation.TransGen (bwStep p M μ) x x →
      bwStep p M μ x y → bwStep p μ₁ μ x y := by
    intro x y hxx hxy
    have hxA : x ∉ A := hnotA hxx
    have hμxA : μ.val x ∉ A := by
      intro hmem
      have h1 := hxy.2.1
      have hr := rank_le_self_of_acc p hstab.1 (μ.val x)
      unfold BSet at h1; rw [subMatching_apply_mem hA hmem] at h1; omega
    refine ⟨?_, ?_, ?_⟩
    · have := hxy.1; unfold WSet at this ⊢; rwa [subMatching_apply_not_mem hA hxA] at this
    · have := hxy.2.1; unfold BSet at this ⊢; rwa [subMatching_apply_not_mem hA hμxA] at this
    · rw [← subMatching_apply_not_mem hA hμxA]; exact hxy.2.2
  have hlift : ∀ {y : α}, Relation.TransGen (bwStep p M μ) u y →
      Relation.TransGen (bwStep p M μ) y u → Relation.TransGen (bwStep p μ₁ μ) u y := by
    intro y huy hyu
    induction huy with
    | single h => exact Relation.TransGen.single (hstep (Relation.TransGen.trans (Relation.TransGen.single h) hyu) h)
    | tail huz hzy ih =>
      have hzu := Relation.TransGen.head hzy hyu
      exact Relation.TransGen.tail (ih hzu) (hstep (Relation.TransGen.trans hzu huz) hzy)
  have huA := hnotA hu
  exact ⟨huA, fun h => huA (by simpa [μ₁.2 u] using (hA _ h).2), hlift hu hu⟩

private theorem bwCycleVerts_card_le {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {M μ : Matching α} (hstab : IsKStable G p.rank 1 μ) :
    (bwCycleVerts p M μ).card ≤ Fintype.card α / 2 := by
  set S := bwCycleVerts p M μ
  have hdisj : Disjoint S (S.image μ.val) := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    rcases Finset.mem_image.mp hxi with ⟨y, hy, rfl⟩
    simp only [S, bwCycleVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hW : WSet p M μ (μ.val y) := (bwCycle_matched p hstab hx).2.2
    have hB : BSet p M μ (μ.val y) := by
      cases hy using Relation.TransGen.head_induction_on with
      | single h => exact h.2.1
      | head h _ _ => exact h.2.1
    unfold WSet at hW; unfold BSet at hB; omega
  have hcard_img : (S.image μ.val).card = S.card :=
    Finset.card_image_of_injective S μ.val.injective
  have hle : (S ∪ S.image μ.val).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hle
  omega

open Classical in
/-- Firing at `a ∈ A` with all outside `D(μ₁)`-neighbors `T` preserves `D(μ₁)`-reachability of
all `B-W` cycle vertices of `μ₁` and does not enlarge `bwCycleVerts`. -/
private theorem fire_preserves {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} {A : Finset α} {a : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hA : IsMatchInv μ₁ A) (haA : a ∈ A)
    (hreach : ∀ z ∈ bwCycleVerts p μ₁ μ, dReach G p μ₁ A z) :
    let T := Finset.univ.filter (fun x => μ₁.val x ≠ x ∧ x ∉ A ∧ dEdgeStep G p μ₁ a x)
    ∃ (hA' : IsMatchInv μ₁ (((A.erase a).erase (μ₁.val a)) ∪ T)),
      KReachableIn G p.rank 1 (T.card / 2 + 1) (subMatching μ₁ hA) (subMatching μ₁ hA') ∧
      ((((A.erase a).erase (μ₁.val a)) ∪ T).card + 2 = A.card + T.card) ∧
      (∀ z ∈ bwCycleVerts p μ₁ μ, dReach G p μ₁ (((A.erase a).erase (μ₁.val a)) ∪ T) z) ∧
      (bwCycleVerts p (subMatching μ₁ hA') μ ⊆ bwCycleVerts p (subMatching μ₁ hA) μ) := by
  classical
  set b := μ₁.val a with hb_def
  set T := Finset.univ.filter (fun x => μ₁.val x ≠ x ∧ x ∉ A ∧ dEdgeStep G p μ₁ a x)
  have hab : a ≠ b := (hA a haA).1.symm
  have hbA : b ∈ A := (hA a haA).2
  have hT : IsMatchInv μ₁ T := by
    intro x hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, fun h => hx.1 (by rw [← h, μ₁.2 x]),
      fun h => hx.2.1 (by simpa [μ₁.2 x] using (hA _ h).2), dEdgeStep_partner_right hx.2.2⟩
  have hdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro x hxA hxT
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT
    exact hxT.2.1 hxA
  have hd : ∀ x ∈ T, dEdgeStep G p μ₁ a x := by
    intro x hx; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.2.2
  obtain ⟨hA', hkr⟩ := fire_step p hstab₁ hA haA hT hdisj hd
  set A' := ((A.erase a).erase b) ∪ T
  have hmemA'_of_dStep : ∀ c, dEdgeStep G p μ₁ a c → c ∈ A' := by
    intro c hc
    by_cases hcA : c ∈ A
    · exact Finset.mem_union_left T (Finset.mem_erase.mpr
        ⟨hc.2.2.2.1, Finset.mem_erase.mpr ⟨hc.2.2.1, hcA⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.1, hcA, hc⟩)
  have hcard : A'.card + 2 = A.card + T.card := by
    have hdisj' : Disjoint ((A.erase a).erase b) T :=
      Disjoint.mono_left (fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) hdisj
    have h1 : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbA⟩
    have h2 : ((A.erase a).erase b).card + 1 = (A.erase a).card := Finset.card_erase_add_one h1
    have h3 : (A.erase a).card + 1 = A.card := Finset.card_erase_add_one haA
    rw [Finset.card_union_of_disjoint hdisj']; omega
  have hreach' : ∀ z ∈ bwCycleVerts p μ₁ μ, dReach G p μ₁ A' z := by
    intro z hz
    obtain ⟨a₀, ha₀A, hrt⟩ := hreach z hz
    have haux : ∀ x, Relation.ReflTransGen (dEdgeStep G p μ₁) x z → x ∈ A → dReach G p μ₁ A' z := by
      intro x hxz
      induction hxz using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hzA
        by_cases hzab : z = a ∨ z = b
        · have hz_cyc : Relation.TransGen (bwStep p μ₁ μ) z z := by
            simpa [bwCycleVerts] using hz
          obtain ⟨c, hzc, hcz, _, _⟩ := bwCycle_has_dStep_back p hstab₁.1 hstab hz_cyc
          have hac : dEdgeStep G p μ₁ a c := by
            rcases hzab with rfl | rfl
            · exact hzc
            · simpa [hb_def, μ₁.2 a] using dEdgeStep_partner_left hzc
          exact ⟨c, hmemA'_of_dStep c hac, hcz⟩
        · push_neg at hzab
          exact ⟨z, Finset.mem_union_left T (Finset.mem_erase.mpr
            ⟨hzab.2, Finset.mem_erase.mpr ⟨hzab.1, hzA⟩⟩), Relation.ReflTransGen.refl⟩
      | @head x y hxy hyz ih =>
        intro hxA
        by_cases hyA : y ∈ A
        · exact ih hyA
        · by_cases hxab : x = a ∨ x = b
          · have hay : dEdgeStep G p μ₁ a y := by
              rcases hxab with rfl | rfl
              · exact hxy
              · simpa [hb_def, μ₁.2 a] using dEdgeStep_partner_left hxy
            exact ⟨y, hmemA'_of_dStep y hay, hyz⟩
          · push_neg at hxab
            exact ⟨x, Finset.mem_union_left T (Finset.mem_erase.mpr
              ⟨hxab.2, Finset.mem_erase.mpr ⟨hxab.1, hxA⟩⟩), Relation.ReflTransGen.head hxy hyz⟩
    exact haux a₀ hrt ha₀A
  have hsub_cyc : bwCycleVerts p (subMatching μ₁ hA') μ ⊆ bwCycleVerts p (subMatching μ₁ hA) μ := by
    intro u hu
    simp only [bwCycleVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    let M' := subMatching μ₁ hA'
    have hnotA_cyc : ∀ {y : α}, Relation.TransGen (bwStep p M' μ) y y → y ∉ A := by
      intro y hy hyA
      have hy_notA' := (bwCycle_subMatching_lift p hA' hstab hy).1
      have hyab : y = a ∨ y = b := by
        by_contra h; push_neg at h
        exact hy_notA' (Finset.mem_union_left T (Finset.mem_erase.mpr
          ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hyA⟩⟩))
      have hfrom : ∀ {c : α}, Relation.TransGen (bwStep p M' μ) c c → bwStep p M' μ c y → False := by
        intro c hcc hcy
        have hc_notA' := (bwCycle_subMatching_lift p hA' hstab hcc).1
        have hμc_notA' : μ.val c ∉ A' := by
          intro hmem; have h1 := hcy.2.1; have hr := rank_le_self_of_acc p hstab.1 (μ.val c)
          unfold BSet at h1; rw [subMatching_apply_mem hA' hmem] at h1; omega
        have hcy_mu1 : bwStep p μ₁ μ c y := by
          refine ⟨?_, ?_, ?_⟩
          · have := hcy.1; unfold WSet at this ⊢; rwa [subMatching_apply_not_mem hA' hc_notA'] at this
          · have := hcy.2.1; unfold BSet at this ⊢; rwa [subMatching_apply_not_mem hA' hμc_notA'] at this
          · rw [← subMatching_apply_not_mem hA' hμc_notA']; exact hcy.2.2
        have hc_ns := (bwCycle_matched p hstab (bwCycle_subMatching_lift p hA' hstab hcc).2.2).1
        have hyc : dEdgeStep G p μ₁ y c := bwStep_rev_dEdgeStep p hstab₁.1 hstab hcy_mu1 hc_ns
        have hac : dEdgeStep G p μ₁ a c := by
          rcases hyab with rfl | rfl
          · exact hyc
          · simpa [hb_def, μ₁.2 a] using dEdgeStep_partner_left hyc
        exact hc_notA' (hmemA'_of_dStep c hac)
      cases hy with
      | single h => exact hfrom (Relation.TransGen.single h) h
      | tail hyc hcy => exact hfrom (Relation.TransGen.head hcy hyc) hcy
    have hstep_to_A : ∀ {x y : α}, Relation.TransGen (bwStep p M' μ) x x →
        Relation.TransGen (bwStep p M' μ) y y →
        bwStep p M' μ x y → bwStep p (subMatching μ₁ hA) μ x y := by
      intro x y hxx hyy hxy
      have hx_notA : x ∉ A := hnotA_cyc hxx
      have hy_notA : y ∉ A := hnotA_cyc hyy
      have hx_notA' := (bwCycle_subMatching_lift p hA' hstab hxx).1
      have hμx_notA' : μ.val x ∉ A' := by
        intro hmem; have h1 := hxy.2.1; have hr := rank_le_self_of_acc p hstab.1 (μ.val x)
        unfold BSet at h1; rw [subMatching_apply_mem hA' hmem] at h1; omega
      have hμx_eq : μ₁.val (μ.val x) = y := by
        rw [← subMatching_apply_not_mem hA' hμx_notA']; exact hxy.2.2
      have hμx_notA : μ.val x ∉ A := fun h => hy_notA (hμx_eq ▸ (hA _ h).2)
      refine ⟨?_, ?_, ?_⟩
      · have := hxy.1; unfold WSet at this ⊢
        rwa [subMatching_apply_not_mem hA' hx_notA', ← subMatching_apply_not_mem hA hx_notA] at this
      · have := hxy.2.1; unfold BSet at this ⊢
        rwa [subMatching_apply_not_mem hA' hμx_notA', ← subMatching_apply_not_mem hA hμx_notA] at this
      · rw [subMatching_apply_not_mem hA hμx_notA, hμx_eq]
    have hlift : ∀ {y : α}, Relation.TransGen (bwStep p M' μ) u y →
        Relation.TransGen (bwStep p M' μ) y u →
        Relation.TransGen (bwStep p (subMatching μ₁ hA) μ) u y := by
      intro y huy hyu
      induction huy with
      | single h =>
        exact Relation.TransGen.single (hstep_to_A hu (Relation.TransGen.trans hyu (Relation.TransGen.single h)) h)
      | tail huz hzy ih =>
        have hzu := Relation.TransGen.head hzy hyu
        exact Relation.TransGen.tail (ih hzu)
          (hstep_to_A (Relation.TransGen.trans hzu huz) (Relation.TransGen.trans hyu (Relation.TransGen.tail huz hzy)) hzy)
    exact hlift hu hu
  exact ⟨hA', hkr, hcard, hreach', hsub_cyc⟩

/-- Directed walk of exact length `d` in `D(μ₁)`. -/
private inductive DWalk {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ : Matching α) : ℕ → α → α → Prop
  | nil (x : α) : DWalk p μ₁ 0 x x
  | cons {d : ℕ} {x y z : α} : dEdgeStep G p μ₁ x y → DWalk p μ₁ d y z → DWalk p μ₁ (d + 1) x z

omit [DecidableEq α] in
private theorem dWalk_vertex {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ : Matching α} : ∀ {d : ℕ} {x z : α}, DWalk p μ₁ d x z →
    ∃ f : Fin (d + 1) → α, f 0 = x ∧ f (Fin.last d) = z ∧
      ∀ i : Fin d, dEdgeStep G p μ₁ (f i.castSucc) (f i.succ)
  | 0, x, _, .nil _ => ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
  | d + 1, x, z, .cons hxy hrest => by
    obtain ⟨f, h0, hlast, hstep⟩ := dWalk_vertex hrest
    refine ⟨Fin.cons x f, rfl, by simpa [Fin.last] using hlast, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa [h0] using hxy
    · intro j; exact hstep j

omit [DecidableEq α] in
private theorem dWalk_of_fn {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ : Matching α} : ∀ {d : ℕ} (f : Fin (d + 1) → α),
    (∀ i : Fin d, dEdgeStep G p μ₁ (f i.castSucc) (f i.succ)) →
    DWalk p μ₁ d (f 0) (f (Fin.last d))
  | 0, f, _ => DWalk.nil (f 0)
  | _ + 1, f, hstep =>
    DWalk.cons (hstep ⟨0, Nat.succ_pos _⟩)
      (dWalk_of_fn (fun i => f i.succ) (fun j => hstep j.succ))

omit [DecidableEq α] in
private theorem exists_dWalk_of_reflTransGen {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ : Matching α} {a b : α}
    (h : Relation.ReflTransGen (dEdgeStep G p μ₁) a b) : ∃ d, DWalk p μ₁ d a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, DWalk.nil _⟩
  | head hxy _ ih =>
    rcases ih with ⟨d, hw⟩; exact ⟨d + 1, DWalk.cons hxy hw⟩

omit [DecidableEq α] in
private theorem exists_short_dWalk_from_set {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₁ : Matching α} {A : Finset α} {w : α}
    (hA : IsMatchInv μ₁ A) (hr : dReach G p μ₁ A w) :
    ∃ d : ℕ, 2 * d ≤ Fintype.card α ∧ ∃ a ∈ A, DWalk p μ₁ d a w := by
  classical
  have hex : ∃ d, ∃ a ∈ A, DWalk p μ₁ d a w := by
    rcases hr with ⟨a, ha, hrt⟩
    obtain ⟨d, hw⟩ := exists_dWalk_of_reflTransGen hrt
    exact ⟨d, a, ha, hw⟩
  generalize hd_eq : Nat.find hex = d
  have hspec : ∃ a ∈ A, DWalk p μ₁ d a w := hd_eq ▸ Nat.find_spec hex
  have hmin : ∀ d' < d, ¬ ∃ a' ∈ A, DWalk p μ₁ d' a' w := fun d' hd' =>
    Nat.find_min hex (hd_eq.symm ▸ hd')
  obtain ⟨a, haA, hwalk⟩ := hspec
  refine ⟨d, ?_, a, haA, hwalk⟩
  by_cases hd0 : d = 0
  · omega
  obtain ⟨f, hf0, hflast, hfstep⟩ := dWalk_vertex hwalk
  have hf_ns : ∀ i : Fin (d + 1), μ₁.val (f i) ≠ f i := by
    intro i
    by_cases hi : i.val < d
    · exact (hfstep ⟨i.val, hi⟩).1
    · have hid : i = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
      subst hid
      have := (hfstep ⟨d - 1, by omega⟩).2.1
      have heq : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
      rwa [heq] at this
  have hcut : ∀ {i j : Fin (d + 1)}, i.val < j.val →
      (f j = f i ∨ f j = μ₁.val (f i)) → False := by
    intro i j hij heq
    by_cases hi0 : i.val = 0
    · have hfi : f i = a := (congrArg f (Fin.ext hi0)).trans hf0
      have hfjA : f j ∈ A := by
        rcases heq with h | h
        · rw [h, hfi]; exact haA
        · rw [h, hfi]; exact (hA a haA).2
      let d' := d - j.val
      have hd'_lt : d' < d := by omega
      let g : Fin (d' + 1) → α := fun k => f ⟨j.val + k.val, by omega⟩
      have hgstep : ∀ k : Fin d', dEdgeStep G p μ₁ (g k.castSucc) (g k.succ) := by
        intro k
        have hidx1 : (⟨j.val + k.val, by omega⟩ : Fin (d + 1)) = (⟨j.val + k.val, by omega⟩ : Fin d).castSucc := rfl
        have hidx2 : (⟨j.val + (k.val + 1), by omega⟩ : Fin (d + 1)) = (⟨j.val + k.val, by omega⟩ : Fin d).succ :=
          Fin.ext (by simp; omega)
        change dEdgeStep G p μ₁ (f ⟨j.val + k.val, _⟩) (f ⟨j.val + (k.val + 1), _⟩)
        rw [hidx1, hidx2]; exact hfstep ⟨j.val + k.val, by omega⟩
      have hg0 : g 0 = f j := congrArg f (Fin.ext (by simp))
      have hglast : g (Fin.last d') = w :=
        (congrArg f (Fin.ext (by simp [Fin.last, d']; omega))).trans hflast
      have hw' := dWalk_of_fn g hgstep
      rw [hg0, hglast] at hw'
      exact hmin d' hd'_lt ⟨f j, hfjA, hw'⟩
    · let d' := i.val + (d - j.val)
      have hd'_lt : d' < d := by omega
      let g : Fin (d' + 1) → α := fun k =>
        if hk : k.val < i.val then f ⟨k.val, by omega⟩ else f ⟨k.val + (j.val - i.val), by omega⟩
      have hgstep : ∀ k : Fin d', dEdgeStep G p μ₁ (g k.castSucc) (g k.succ) := by
        intro k
        have hcs : k.castSucc.val = k.val := rfl
        have hsc : k.succ.val = k.val + 1 := rfl
        by_cases hk1 : k.val + 1 < i.val
        · have h1 : k.val < i.val := by omega
          change dEdgeStep G p μ₁ (if _ : k.castSucc.val < i.val then _ else _)
            (if _ : k.succ.val < i.val then _ else _)
          rw [dif_pos (by omega), dif_pos (by omega)]
          exact hfstep ⟨k.val, by omega⟩
        · by_cases hk2 : k.val < i.val
          · change dEdgeStep G p μ₁ (if _ : k.castSucc.val < i.val then _ else _)
              (if _ : k.succ.val < i.val then _ else _)
            rw [dif_pos (by omega), dif_neg (by omega)]
            have hstep_i := hfstep ⟨k.val, by omega⟩
            have hsucc : (⟨k.val, by omega⟩ : Fin d).succ = i := Fin.ext (by simp; omega)
            rw [hsucc] at hstep_i
            have hfj : f ⟨k.succ.val + (j.val - i.val), by omega⟩ = f j :=
              congrArg f (Fin.ext (by simp; omega))
            rw [hfj]
            rcases heq with h | h
            · rw [h]; exact hstep_i
            · rw [h]; exact dEdgeStep_partner_right hstep_i
          · change dEdgeStep G p μ₁ (if _ : k.castSucc.val < i.val then _ else _)
              (if _ : k.succ.val < i.val then _ else _)
            rw [dif_neg (by omega), dif_neg (by omega)]
            have hidx1 : (⟨k.castSucc.val + (j.val - i.val), by omega⟩ : Fin (d + 1)) =
                (⟨k.val + (j.val - i.val), by omega⟩ : Fin d).castSucc := Fin.ext (by simp)
            have hidx2 : (⟨k.succ.val + (j.val - i.val), by omega⟩ : Fin (d + 1)) =
                (⟨k.val + (j.val - i.val), by omega⟩ : Fin d).succ := Fin.ext (by simp; omega)
            rw [hidx1, hidx2]; exact hfstep ⟨k.val + (j.val - i.val), by omega⟩
      have hg0 : g 0 = a := by
        have h0i : (0 : ℕ) < i.val := Nat.pos_of_ne_zero hi0
        change (if _ : (0 : Fin (d' + 1)).val < i.val then _ else _) = a
        rw [dif_pos (by simpa using h0i)]
        exact (congrArg f (Fin.ext rfl)).trans hf0
      have hglast : g (Fin.last d') = w := by
        have hnot : ¬ ((Fin.last d').val < i.val) := by simp [Fin.last, d']
        change (if _ : (Fin.last d').val < i.val then _ else _) = w
        rw [dif_neg hnot]
        exact (congrArg f (Fin.ext (by simp [Fin.last, d']; omega))).trans hflast
      have hw' := dWalk_of_fn g hgstep
      rw [hg0, hglast] at hw'
      exact hmin d' hd'_lt ⟨a, haA, hw'⟩
  let emb : Fin (d + 1) × Bool → α := fun p => if p.2 then μ₁.val (f p.1) else f p.1
  have hinj : Function.Injective emb := by
    rintro ⟨i, bi⟩ ⟨j, bj⟩ heq
    have hneq_ij : ∀ {i j : Fin (d + 1)}, i.val < j.val →
        ∀ bi bj : Bool, emb (i, bi) ≠ emb (j, bj) := by
      intro i j hij bi bj h
      cases bi <;> cases bj <;> simp only [emb, Bool.false_eq_true, ↓reduceIte] at h
      · exact hcut hij (Or.inl h.symm)
      · exact hcut hij (Or.inr (by rw [← μ₁.2 (f j), ← h]))
      · exact hcut hij (Or.inr h.symm)
      · exact hcut hij (Or.inl (μ₁.val.injective h.symm))
    by_cases hlt : i.val < j.val
    · exact False.elim (hneq_ij hlt bi bj heq)
    by_cases hgt : j.val < i.val
    · exact False.elim (hneq_ij hgt bj bi heq.symm)
    have hij : i = j := Fin.ext (by omega)
    subst hij
    cases bi <;> cases bj
    · rfl
    · simp only [emb, Bool.false_eq_true, ↓reduceIte] at heq; exact False.elim (hf_ns i heq.symm)
    · simp only [emb, Bool.false_eq_true, ↓reduceIte] at heq; exact False.elim (hf_ns i heq)
    · rfl
  have hle := Fintype.card_le_of_injective emb hinj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
  omega

/-- Eliminate at least one `B-W` cycle (reducing `bwCycleVerts` by at least 2) by firing along
a shortest `D(μ₁)`-walk of length `d` (`2 * d ≤ n`), telescoping hole growth. -/
private theorem cover_one_cycle {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {A : Finset α} (hA : IsMatchInv μ₁ A)
    (hreach : ∀ z ∈ bwCycleVerts p μ₁ μ, dReach G p μ₁ A z)
    {w : α} (hw : w ∈ bwCycleVerts p (subMatching μ₁ hA) μ) :
    ∃ (A_end : Finset α) (hA_end : IsMatchInv μ₁ A_end) (h : ℕ),
      KReachableIn G p.rank 1 h (subMatching μ₁ hA) (subMatching μ₁ hA_end) ∧
      A.card ≤ A_end.card ∧
      2 * h ≤ (A_end.card - A.card) + 2 * Fintype.card α ∧
      (∀ z ∈ bwCycleVerts p μ₁ μ, dReach G p μ₁ A_end z) ∧
      (bwCycleVerts p (subMatching μ₁ hA_end) μ).card + 2 ≤
        (bwCycleVerts p (subMatching μ₁ hA) μ).card := by
  classical
  have hw_cyc : Relation.TransGen (bwStep p (subMatching μ₁ hA) μ) w w := by
    simpa [bwCycleVerts] using hw
  have hw_mu1 : w ∈ bwCycleVerts p μ₁ μ := by
    simp only [bwCycleVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (bwCycle_subMatching_lift p hA hstab hw_cyc).2.2
  have hstep_drop2 : ∀ {A₁ A₂ : Finset α} (hA₁ : IsMatchInv μ₁ A₁) (hA₂ : IsMatchInv μ₁ A₂),
      bwCycleVerts p (subMatching μ₁ hA₂) μ ⊆ bwCycleVerts p (subMatching μ₁ hA₁) μ →
      w ∈ bwCycleVerts p (subMatching μ₁ hA₁) μ →
      w ∉ bwCycleVerts p (subMatching μ₁ hA₂) μ →
      (bwCycleVerts p (subMatching μ₁ hA₂) μ).card + 2 ≤
        (bwCycleVerts p (subMatching μ₁ hA₁) μ).card := by
    intro A₁ A₂ hA₁ hA₂ hsub hw₁ hw₂
    have hw₁_cyc : Relation.TransGen (bwStep p (subMatching μ₁ hA₁) μ) w w := by
      simpa [bwCycleVerts] using hw₁
    obtain ⟨c, hdc, _, hc_cyc, hcw⟩ :=
      bwCycle_has_dStep_back p (subMatching_isAcceptable hstab₁.1 hA₁) hstab hw₁_cyc
    have hcw_ne : c ≠ w := hdc.2.2.1
    have hc₁ : c ∈ bwCycleVerts p (subMatching μ₁ hA₁) μ := by
      simpa [bwCycleVerts] using hc_cyc
    have hc₂ : c ∉ bwCycleVerts p (subMatching μ₁ hA₂) μ := by
      intro hc_in
      have hc₂_cyc : Relation.TransGen (bwStep p (subMatching μ₁ hA₂) μ) c c := by
        simpa [bwCycleVerts] using hc_in
      have hc_notA₂ := (bwCycle_subMatching_lift p hA₂ hstab hc₂_cyc).1
      have hc_notA₁ := (bwCycle_subMatching_lift p hA₁ hstab hc_cyc).1
      have hμc_notA₂ : μ.val c ∉ A₂ := by
        have hstep_out : ∃ y, bwStep p (subMatching μ₁ hA₂) μ c y := by
          cases hc₂_cyc using Relation.TransGen.head_induction_on with
          | single h => exact ⟨_, h⟩
          | head h _ _ => exact ⟨_, h⟩
        rcases hstep_out with ⟨_, hy⟩
        intro hmem; have h1 := hy.2.1; have hr := rank_le_self_of_acc p hstab.1 (μ.val c)
        unfold BSet at h1; rw [subMatching_apply_mem hA₂ hmem] at h1; omega
      have hμc_notA₁ : μ.val c ∉ A₁ := by
        intro hmem; have h1 := hcw.2.1; have hr := rank_le_self_of_acc p hstab.1 (μ.val c)
        unfold BSet at h1; rw [subMatching_apply_mem hA₁ hmem] at h1; omega
      have hcw₂ : bwStep p (subMatching μ₁ hA₂) μ c w := by
        refine ⟨?_, ?_, ?_⟩
        · have := hcw.1; unfold WSet at this ⊢
          rwa [subMatching_apply_not_mem hA₁ hc_notA₁, ← subMatching_apply_not_mem hA₂ hc_notA₂] at this
        · have := hcw.2.1; unfold BSet at this ⊢
          rwa [subMatching_apply_not_mem hA₁ hμc_notA₁, ← subMatching_apply_not_mem hA₂ hμc_notA₂] at this
        · rw [subMatching_apply_not_mem hA₂ hμc_notA₂, ← subMatching_apply_not_mem hA₁ hμc_notA₁]
          exact hcw.2.2
      have hstep_det : ∀ {x y : α}, bwStep p (subMatching μ₁ hA₂) μ c x →
          bwStep p (subMatching μ₁ hA₂) μ c y → x = y := fun h1 h2 => by rw [← h1.2.2, h2.2.2]
      have hwc₂ : Relation.TransGen (bwStep p (subMatching μ₁ hA₂) μ) w c := by
        cases hc₂_cyc using Relation.TransGen.head_induction_on with
        | single h =>
          have := hstep_det h hcw₂; exact False.elim (hcw_ne this)
        | head h hrest =>
          have := hstep_det h hcw₂; rwa [← this]
      exact hw₂ (by simpa [bwCycleVerts] using Relation.TransGen.tail hwc₂ hcw₂)
    set S₁ := bwCycleVerts p (subMatching μ₁ hA₁) μ
    set S₂ := bwCycleVerts p (subMatching μ₁ hA₂) μ
    have hsub' : S₂ ⊆ (S₁.erase w).erase c := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h => hc₂ (h ▸ hx),
        Finset.mem_erase.mpr ⟨fun h => hw₂ (h ▸ hx), hsub hx⟩⟩
    have hc_in_er : c ∈ S₁.erase w := Finset.mem_erase.mpr ⟨hcw_ne, hc₁⟩
    have h1 : ((S₁.erase w).erase c).card + 1 = (S₁.erase w).card := Finset.card_erase_add_one hc_in_er
    have h2 : (S₁.erase w).card + 1 = S₁.card := Finset.card_erase_add_one hw₁
    have hle := Finset.card_le_card hsub'
    omega
  have hind : ∀ (d : ℕ) (A : Finset α) (hA : IsMatchInv μ₁ A),
      (∀ z ∈ bwCycleVerts p μ₁ μ, dReach G p μ₁ A z) →
      w ∈ bwCycleVerts p (subMatching μ₁ hA) μ →
      (∃ a ∈ A, DWalk p μ₁ d a w) →
      ∃ (A_end : Finset α) (hA_end : IsMatchInv μ₁ A_end) (h : ℕ),
        KReachableIn G p.rank 1 h (subMatching μ₁ hA) (subMatching μ₁ hA_end) ∧
        A.card ≤ A_end.card ∧
        2 * h ≤ (A_end.card - A.card) + 4 * d ∧
        (∀ z ∈ bwCycleVerts p μ₁ μ, dReach G p μ₁ A_end z) ∧
        (bwCycleVerts p (subMatching μ₁ hA_end) μ).card + 2 ≤
          (bwCycleVerts p (subMatching μ₁ hA) μ).card := by
    intro d
    induction d with
    | zero =>
      intro A hA _ hwA ⟨a, haA, hwk⟩
      cases hwk
      have hwA_cyc : Relation.TransGen (bwStep p (subMatching μ₁ hA) μ) w w := by
        simpa [bwCycleVerts] using hwA
      exact False.elim ((bwCycle_subMatching_lift p hA hstab hwA_cyc).1 haA)
    | succ d ih =>
      intro A hA hreachA hwA ⟨a, haA, hwk⟩
      cases hwk with
      | @cons _ _ y _ hay hyw =>
        by_cases hyA : y ∈ A
        · obtain ⟨A_end, hA_end, h, hkr, hleA, hbd, hr', hdrop⟩ := ih A hA hreachA hwA ⟨y, hyA, hyw⟩
          exact ⟨A_end, hA_end, h, hkr, hleA, by omega, hr', hdrop⟩
        · obtain ⟨hA', hkr1, hcard', hr', hsub'⟩ := fire_preserves p hstab₁ hstab hA haA hreachA
          set T := Finset.univ.filter (fun x => μ₁.val x ≠ x ∧ x ∉ A ∧ dEdgeStep G p μ₁ a x)
          set A' := ((A.erase a).erase (μ₁.val a)) ∪ T
          have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay.2.1, hyA, hay⟩
          have hT_inv : IsMatchInv μ₁ T := by
            intro x hx
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            refine ⟨hx.1, fun h => hx.1 (by rw [← h, μ₁.2 x]),
              fun h => hx.2.1 (by simpa [μ₁.2 x] using (hA _ h).2), dEdgeStep_partner_right hx.2.2⟩
          have hT_even : 2 ∣ T.card := isMatchInv_even hT_inv
          have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨y, hyT⟩
          have hT_ge2 : 2 ≤ T.card := by omega
          have hA_le_A' : A.card ≤ A'.card := by omega
          have hstep_cost : 2 * (T.card / 2 + 1) = (A'.card - A.card) + 4 := by omega
          by_cases hwA' : w ∈ bwCycleVerts p (subMatching μ₁ hA') μ
          · have hyA' : y ∈ A' := Finset.mem_union_right _ hyT
            obtain ⟨A_end, hA_end, h2, hkr2, hleA2, hbd2, hr2, hdrop2⟩ :=
              ih A' hA' hr' hwA' ⟨y, hyA', hyw⟩
            have hdrop_tot : (bwCycleVerts p (subMatching μ₁ hA_end) μ).card + 2 ≤
                (bwCycleVerts p (subMatching μ₁ hA) μ).card :=
              le_trans hdrop2 (Finset.card_le_card hsub')
            exact ⟨A_end, hA_end, (T.card / 2 + 1) + h2, kReachableIn_trans hkr1 hkr2,
              le_trans hA_le_A' hleA2, by omega, hr2, hdrop_tot⟩
          · exact ⟨A', hA', T.card / 2 + 1, hkr1, hA_le_A', by omega, hr',
              hstep_drop2 hA hA' hsub' hwA hwA'⟩
  obtain ⟨d, hd_le, a, haA, hwk⟩ := exists_short_dWalk_from_set p hA (hreach w hw_mu1)
  obtain ⟨A_end, hA_end, h, hkr, hleA, hbd, hr', hdrop⟩ := hind d A hA hreach hw ⟨a, haA, hwk⟩
  exact ⟨A_end, hA_end, h, hkr, hleA, by omega, hr', hdrop⟩

/-- Phase 1 (Cycle Covering): given a `μ₁`-invariant hole set `A` reaching all `B-W` cycle
vertices of `μ₁` in `D(μ₁)`, `subMatching μ₁ A` reaches a `B-W`-acyclic submatching
`subMatching μ₁ A_fin` in at most `Fintype.card α ^ 2 / 4 + Fintype.card α / 2` moves. -/
private theorem phase1_cover_cycles {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {A : Finset α} (hA : IsMatchInv μ₁ A)
    (hreach : ∀ z ∈ bwCycleVerts p μ₁ μ, dReach G p μ₁ A z) :
    ∃ (A_fin : Finset α) (hA_fin : IsMatchInv μ₁ A_fin) (h : ℕ),
      h ≤ Fintype.card α ^ 2 / 4 + Fintype.card α / 2 ∧
      KReachableIn G p.rank 1 h (subMatching μ₁ hA) (subMatching μ₁ hA_fin) ∧
      NoBWCycle p (subMatching μ₁ hA_fin) μ := by
  classical
  have hgen : ∀ (c : ℕ) (A : Finset α) (hA : IsMatchInv μ₁ A),
      (bwCycleVerts p (subMatching μ₁ hA) μ).card ≤ c →
      (∀ z ∈ bwCycleVerts p μ₁ μ, dReach G p μ₁ A z) →
      ∃ (A_fin : Finset α) (hA_fin : IsMatchInv μ₁ A_fin) (h : ℕ),
        A.card ≤ A_fin.card ∧
        2 * h ≤ (A_fin.card - A.card) + (c / 2) * (2 * Fintype.card α) ∧
        KReachableIn G p.rank 1 h (subMatching μ₁ hA) (subMatching μ₁ hA_fin) ∧
        NoBWCycle p (subMatching μ₁ hA_fin) μ := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro A hA hc hreachA
      by_cases hemp : (bwCycleVerts p (subMatching μ₁ hA) μ).Nonempty
      · rcases hemp with ⟨w, hw⟩
        obtain ⟨A₁, hA₁, h₁, hkr₁, hle₁, hbd₁, hr₁, hdrop₁⟩ :=
          cover_one_cycle p hstab₁ hstab hA hreachA hw
        have hc₁ : (bwCycleVerts p (subMatching μ₁ hA₁) μ).card ≤ c - 2 := by omega
        have hlt : c - 2 < c := by
          have : 2 ≤ (bwCycleVerts p (subMatching μ₁ hA) μ).card := by omega
          omega
        obtain ⟨A_fin, hA_fin, h₂, hle₂, hbd₂, hkr₂, hno⟩ := ih (c - 2) hlt A₁ hA₁ hc₁ hr₁
        have hdiv : (c - 2) / 2 + 1 = c / 2 := by omega
        refine ⟨A_fin, hA_fin, h₁ + h₂, le_trans hle₁ hle₂, ?_,
          kReachableIn_trans hkr₁ hkr₂, hno⟩
        have hmul : ((c - 2) / 2) * (2 * Fintype.card α) + 2 * Fintype.card α =
            (c / 2) * (2 * Fintype.card α) := by
          rw [← hdiv]; ring
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hno : NoBWCycle p (subMatching μ₁ hA) μ := by
          intro u hu
          have : u ∈ bwCycleVerts p (subMatching μ₁ hA) μ := by simpa [bwCycleVerts] using hu
          rw [hemp] at this; exact Finset.notMem_empty u this
        exact ⟨A, hA, 0, le_refl _, by omega,
          kReachableIn_refl (subMatching_isAcceptable hstab₁.1 hA), hno⟩
  have hc0 : (bwCycleVerts p (subMatching μ₁ hA) μ).card ≤ Fintype.card α / 2 :=
    bwCycleVerts_card_le p hstab
  obtain ⟨A_fin, hA_fin, h, _, hbd, hkr, hno⟩ := hgen (Fintype.card α / 2) A hA hc0 hreach
  have hAfin_le : A_fin.card ≤ Fintype.card α := Finset.card_le_univ _
  set n := Fintype.card α
  have hq : n / 2 / 2 = n / 4 := by omega
  have hquad : (n / 4) * n ≤ n ^ 2 / 4 := by
    have h1 : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
    have h2 : (n / 4) * n * 4 ≤ n ^ 2 := by
      calc (n / 4) * n * 4 = (4 * (n / 4)) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n h1
        _ = n ^ 2 := by ring
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
  have hh_le : h ≤ n ^ 2 / 4 + n / 2 := by
    rw [hq] at hbd
    have hbd' : 2 * h ≤ n + 2 * ((n / 4) * n) := by
      have hmul : (n / 4) * (2 * n) = 2 * ((n / 4) * n) := by ring
      omega
    omega
  exact ⟨A_fin, hA_fin, h, hh_le, hkr, hno⟩

/-- Wrapper for `phase1_cover_cycles` stated directly in terms of `D(μ₁)` reachability of all
matched vertices `x` of `μ₁` with `μ₁.val x ≠ μ.val x`. -/
theorem phase1_cover_cycles_of_diff {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {A : Finset α} (hA : IsMatchInv μ₁ A)
    (hreach : ∀ x, μ₁.val x ≠ x → μ₁.val x ≠ μ.val x → dReach G p μ₁ A x) :
    ∃ (A_fin : Finset α) (hA_fin : IsMatchInv μ₁ A_fin) (h : ℕ),
      h ≤ Fintype.card α ^ 2 / 4 + Fintype.card α / 2 ∧
      KReachableIn G p.rank 1 h (subMatching μ₁ hA) (subMatching μ₁ hA_fin) ∧
      NoBWCycle p (subMatching μ₁ hA_fin) μ := by
  refine phase1_cover_cycles p hstab₁ hstab hA (fun z hz => ?_)
  have hcyc : Relation.TransGen (bwStep p μ₁ μ) z z := by simpa [bwCycleVerts] using hz
  have hm := bwCycle_matched p hstab hcyc
  exact hreach z hm.1 hm.2.1

end Fire

end Roommates.Convergence.BipartiteK1Target
