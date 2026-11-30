import RoommatesGraph.MaxDegBound
import RoommatesGraph.Tri3Bound
import Mathlib.Data.Finset.Card

/-!
# Dense bounded-degree graphs: even-order `|V| - 3` bound and near-perfect shielding

Continuing `RoommatesGraph.MaxDegBound` and `RoommatesGraph.Tri3Bound`, we prove:
* `exists_pm_of_minDeg_sub_three`: every finite simple graph on an even set `S` of size `|S| ≥ 6`
  where every vertex misses at most `2` vertices of `S \ {v}` admits a perfect matching on `S`.
* `graphBound_of_even_minDeg_sub_three` and `graphThreshold_le_of_even_minDeg_sub_three`:
  for every `k ≥ 1`, every even-order graph `G` with `|V(G)| - 3 ≤ d_G(v) ≤ 2 * k` satisfies
  `K(G) ≤ k` (strictly extending `graphThreshold_le_of_even_minDegree_sub_two`).
* `isKStable_union_nearPerfect` and `no_stable_nearPerfect_blocker`:
  general near-perfect shielding theorem for maximal mutual-top-`k` matchings under `Δ(G) ≤ 2 * k`.
-/

namespace Roommates

section DenseBound

variable {α : Type*} [Fintype α]

/-- Single-edge matching swapping `a` and `b`. -/
private def mkEdge [DecidableEq α] (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩

omit [Fintype α] in
private lemma isAcceptable_mkEdge [DecidableEq α] {G : SimpleGraph α} {a b : α}
    (hab : G.Adj a b) : IsAcceptable G (mkEdge a b) := by
  intro x
  by_cases hxa : x = a
  · subst hxa; right; rw [mkEdge, Equiv.swap_apply_left]; exact hab
  by_cases hxb : x = b
  · subst hxb; right; rw [mkEdge, Equiv.swap_apply_right]; exact hab.symm
  · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

omit [Fintype α] in
/-- Two-edge matching on 4 distinct vertices. -/
private lemma exists_pm_four_of_edges [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} {u1 u2 v1 v2 : α}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ v1) (h14 : u1 ≠ v2)
    (h23 : u2 ≠ v1) (h24 : u2 ≠ v2) (h34 : v1 ≠ v2)
    (hpart : ∀ x, x ∈ S ↔ x = u1 ∨ x = u2 ∨ x = v1 ∨ x = v2)
    (hadj1 : G.Adj u1 u2) (hadj2 : G.Adj v1 v2) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  have hdisj : ∀ x, (mkEdge v1 v2).val x ≠ x → (mkEdge u1 u2).val x = x := by
    intro x hx
    by_cases hx1 : x = v1
    · subst hx1; exact Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm
    by_cases hx2 : x = v2
    · subst hx2; exact Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm
    · exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne hx1 hx2)
  refine ⟨unionDisjoint (mkEdge u1 u2) (mkEdge v1 v2) hdisj,
    isAcceptable_unionDisjoint hdisj (isAcceptable_mkEdge hadj1) (isAcceptable_mkEdge hadj2),
    fun x ↦ ?_⟩
  rw [hpart x]
  by_cases hx1 : x = u1
  · rw [hx1]
    have hm : (mkEdge u1 u2).val u1 ≠ u1 := by rw [mkEdge, Equiv.swap_apply_left]; exact h12.symm
    rw [unionDisjoint_apply_of_moved hdisj hm]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hm⟩
  by_cases hx2 : x = u2
  · rw [hx2]
    have hm : (mkEdge u1 u2).val u2 ≠ u2 := by rw [mkEdge, Equiv.swap_apply_right]; exact h12
    rw [unionDisjoint_apply_of_moved hdisj hm]
    exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hm⟩
  have hfix : (mkEdge u1 u2).val x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
  rw [unionDisjoint_apply_of_fixed hdisj hfix]
  by_cases hx3 : x = v1
  · rw [hx3]
    have hm : (mkEdge v1 v2).val v1 ≠ v1 := by rw [mkEdge, Equiv.swap_apply_left]; exact h34.symm
    exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ hm⟩
  by_cases hx4 : x = v2
  · rw [hx4]
    have hm : (mkEdge v1 v2).val v2 ≠ v2 := by rw [mkEdge, Equiv.swap_apply_right]; exact h34
    exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)), fun _ ↦ hm⟩
  have hfix2 : (mkEdge v1 v2).val x = x := Equiv.swap_apply_of_ne_of_ne hx3 hx4
  simp [hfix2, hx1, hx2, hx3, hx4]

omit [Fintype α] in
/-- Extend a matching on `S' = (S.erase a).erase v` by the edge `{a, v}`. -/
private lemma extend_pm_edge [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} {a v : α} (ha : a ∈ S) (hv : v ∈ S) (hva : v ≠ a) (hav : G.Adj a v)
    {ν' : Matching α} (hacc : IsAcceptable G ν')
    (hsupp : ∀ x, ν'.val x ≠ x ↔ x ∈ (S.erase a).erase v) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  have hdisj : ∀ x, (mkEdge a v).val x ≠ x → ν'.val x = x := by
    intro x hx
    by_contra hxm
    have hx' := (hsupp x).mp hxm
    have hxv : x ≠ v := (Finset.mem_erase.mp hx').1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx')).1
    exact hx (Equiv.swap_apply_of_ne_of_ne hxa hxv)
  refine ⟨unionDisjoint ν' (mkEdge a v) hdisj,
    isAcceptable_unionDisjoint hdisj hacc (isAcceptable_mkEdge hav), fun x ↦ ?_⟩
  by_cases hxa : x = a
  · rw [hxa]
    have hfix : ν'.val a = a := by
      by_contra hne; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((hsupp a).mp hne))).1 rfl
    rw [unionDisjoint_apply_of_fixed hdisj hfix]
    have hm : (mkEdge a v).val a ≠ a := by rw [mkEdge, Equiv.swap_apply_left]; exact hva
    exact ⟨fun _ ↦ ha, fun _ ↦ hm⟩
  by_cases hxv : x = v
  · rw [hxv]
    have hfix : ν'.val v = v := by
      by_contra hne; exact (Finset.mem_erase.mp ((hsupp v).mp hne)).1 rfl
    rw [unionDisjoint_apply_of_fixed hdisj hfix]
    have hm : (mkEdge a v).val v ≠ v := by rw [mkEdge, Equiv.swap_apply_right]; exact hva.symm
    exact ⟨fun _ ↦ hv, fun _ ↦ hm⟩
  · have hfix_e : (mkEdge a v).val x = x := Equiv.swap_apply_of_ne_of_ne hxa hxv
    by_cases hxm : ν'.val x ≠ x
    · rw [unionDisjoint_apply_of_moved hdisj hxm]
      have hx' := (hsupp x).mp hxm
      exact ⟨fun _ ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'), fun _ ↦ hxm⟩
    · push_neg at hxm
      rw [unionDisjoint_apply_of_fixed hdisj hxm, hfix_e]
      refine ⟨fun h ↦ absurd rfl h, fun hxS ↦ ?_⟩
      have hx' : x ∈ (S.erase a).erase v :=
        Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxa, hxS⟩⟩
      exact absurd hxm ((hsupp x).mpr hx')

omit [Fintype α] in
/-- On a 4-vertex set `S` where every vertex misses at most `2` vertices of `S \ {v}`,
either `G[S]` has a perfect matching, or `S` contains 3 pairwise non-adjacent vertices. -/
private lemma four_pm_or_nonAdj_triangle [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {S : Finset α} (hcard : S.card = 4)
    (hnon : ∀ u ∈ S, (S.filter fun v ↦ v ≠ u ∧ ¬G.Adj u v).card ≤ 2) :
    (∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S)) ∨
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      ¬G.Adj x y ∧ ¬G.Adj y z ∧ ¬G.Adj z x) := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let S1 := S.erase a
  have hS1 : S1.card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
  let S2 := S1.erase b
  have hS2 : S2.card = 2 := by rw [Finset.card_erase_of_mem hb, hS1]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
  let S3 := S2.erase c
  have hS3 : S3.card = 1 := by rw [Finset.card_erase_of_mem hc, hS2]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hS3
  have hd_mem : d ∈ S3 := by rw [hd]; exact Finset.mem_singleton_self d
  have hb_S : b ∈ S := Finset.mem_of_mem_erase hb
  have hc_S : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  have hd_S : d ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem))
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
  have hdc : d ≠ c := (Finset.mem_erase.mp hd_mem).1
  have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd_mem)).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem))).1
  have hmem : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    constructor
    · intro hx
      by_cases hxa : x = a; · exact Or.inl hxa
      by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
      by_cases hxc : x = c; · exact Or.inr (Or.inr (Or.inl hxc))
      have hx3 : x ∈ S3 := Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
      rw [hd, Finset.mem_singleton] at hx3
      exact Or.inr (Or.inr (Or.inr hx3))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have no_three_non : ∀ u v1 v2 v3 : α, u ∈ S → v1 ∈ S → v2 ∈ S → v3 ∈ S →
      v1 ≠ u → v2 ≠ u → v3 ≠ u → v1 ≠ v2 → v2 ≠ v3 → v3 ≠ v1 →
      ¬G.Adj u v1 → ¬G.Adj u v2 → ¬G.Adj u v3 → False := by
    intro u v1 v2 v3 hu hv1 hv2 hv3 h1u h2u h3u h12 h23 h31 hn1 hn2 hn3
    have hsub : ({v1, v2, v3} : Finset α) ⊆ S.filter fun v ↦ v ≠ u ∧ ¬G.Adj u v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl | rfl
      · exact ⟨hv1, h1u, hn1⟩
      · exact ⟨hv2, h2u, hn2⟩
      · exact ⟨hv3, h3u, hn3⟩
    have h3 : ({v1, v2, v3} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h31.symm]
    have := Finset.card_le_card hsub
    have := hnon u hu
    omega
  -- Check the three perfect matchings directly:
  by_cases h1 : G.Adj a b ∧ G.Adj c d
  · exact Or.inl (exists_pm_four_of_edges hba.symm hca.symm hda.symm hcb.symm hdb.symm hdc.symm hmem h1.1 h1.2)
  by_cases h2 : G.Adj a c ∧ G.Adj b d
  · exact Or.inl (exists_pm_four_of_edges hca.symm hba.symm hda.symm hcb hdc.symm hdb.symm
      (fun x ↦ by rw [hmem]; tauto) h2.1 h2.2)
  by_cases h3 : G.Adj a d ∧ G.Adj b c
  · exact Or.inl (exists_pm_four_of_edges hda.symm hba.symm hca.symm hdb hdc hcb.symm
      (fun x ↦ by rw [hmem]; tauto) h3.1 h3.2)
  rw [not_and_or] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exfalso; exact no_three_non a b c d ha hb_S hc_S hd_S hba hca hda hcb.symm hdc.symm hdb h1 h2 h3
  · exact Or.inr ⟨a, ha, b, hb_S, c, hc_S, hba.symm, hcb.symm, hca, h1, h3, fun h ↦ h2 h.symm⟩
  · exact Or.inr ⟨a, ha, b, hb_S, d, hd_S, hba.symm, hdb.symm, hda, h1, h2, fun h ↦ h3 h.symm⟩
  · exfalso; exact no_three_non b a c d hb_S ha hc_S hd_S hba.symm hcb hdb hca.symm hdc.symm hda
      (fun h ↦ h1 h.symm) h3 h2
  · exact Or.inr ⟨a, ha, c, hc_S, d, hd_S, hca.symm, hdc.symm, hda, h2, h1, fun h ↦ h3 h.symm⟩
  · exfalso; exact no_three_non c a b d hc_S ha hb_S hd_S hca.symm hcb.symm hdc hba.symm hdb.symm hda
      (fun h ↦ h2 h.symm) (fun h ↦ h3 h.symm) h1
  · exfalso; exact no_three_non d a b c hd_S ha hb_S hc_S hda.symm hdb.symm hdc.symm hba.symm hcb.symm hca
      (fun h ↦ h3 h.symm) (fun h ↦ h2 h.symm) (fun h ↦ h1 h.symm)
  · exact Or.inr ⟨b, hb_S, c, hc_S, d, hd_S, hcb.symm, hdc.symm, hdb, h3, h1, fun h ↦ h2 h.symm⟩

omit [Fintype α] in
/-- Every finite set `S` of even size `2 * m ≥ 6` where every vertex misses at most `2` vertices
of `S \ {v}` admits an acceptable perfect matching covering `S`. -/
private lemma exists_pm_of_atMostTwo_nonAdj [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (m : ℕ) (hm : 3 ≤ m) :
    ∀ S : Finset α, S.card = 2 * m →
      (∀ u ∈ S, (S.filter fun v ↦ v ≠ u ∧ ¬G.Adj u v).card ≤ 2) →
      ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro S hcard hnon
    have h6 : S.card = 6 := by omega
    -- Case 1: there is a non-edge triangle {x, y, z} in S.
    by_cases htri : ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
        ¬G.Adj x y ∧ ¬G.Adj y z ∧ ¬G.Adj z x
    · obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hzx, hnxy, hnyz, hnzx⟩ := htri
      -- Every vertex in {x, y, z} already has 2 non-neighbours in {x, y, z},
      -- so it is adjacent to EVERY vertex of S \ {x, y, z}!
      have hadj_out : ∀ a ∈ ({x, y, z} : Finset α), ∀ w ∈ S, w ≠ x → w ≠ y → w ≠ z → G.Adj a w := by
        intro a ha w hw hwx hwy hwz
        by_contra hnw
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        have hbad : ∀ u v1 v2 : α, u ∈ S → v1 ∈ S → v2 ∈ S →
            v1 ≠ u → v2 ≠ u → w ≠ u → v1 ≠ v2 → v2 ≠ w → w ≠ v1 →
            ¬G.Adj u v1 → ¬G.Adj u v2 → ¬G.Adj u w → False := by
          intro u v1 v2 hu hv1 hv2 h1u h2u hwu h12 h2w hw1 hn1 hn2 hnuw
          have hsub : ({v1, v2, w} : Finset α) ⊆ S.filter fun v ↦ v ≠ u ∧ ¬G.Adj u v := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rw [Finset.mem_filter]
            rcases hq with rfl | rfl | rfl
            · exact ⟨hv1, h1u, hn1⟩
            · exact ⟨hv2, h2u, hn2⟩
            · exact ⟨hw, hwu, hnuw⟩
          have h3 : ({v1, v2, w} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [h2w]
            · simp [h12, hw1.symm]
          have := Finset.card_le_card hsub; have := hnon u hu; omega
        rcases ha with ha_eq | ha_eq | ha_eq
        · rw [ha_eq] at hnw; exact hbad x y z hx hy hz hxy.symm hzx hwx hyz hwz.symm hwy hnxy (fun h ↦ hnzx h.symm) hnw
        · rw [ha_eq] at hnw; exact hbad y x z hy hx hz hxy hyz.symm hwy hzx.symm hwz.symm hwx (fun h ↦ hnxy h.symm) hnyz hnw
        · rw [ha_eq] at hnw; exact hbad z x y hz hx hy hzx.symm hyz hwz hxy hwy.symm hwx hnzx (fun h ↦ hnyz h.symm) hnw
      let T := ((S.erase x).erase y).erase z
      have hy1 : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      have hz2 : z ∈ (S.erase x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
      have hT : T.card = 3 := by
        rw [Finset.card_erase_of_mem hz2, Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem hx, h6]
      obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hT1 : (T.erase p1).card = 2 := by rw [Finset.card_erase_of_mem hp1, hT]
      obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase p1).card)
      have hT2 : ((T.erase p1).erase p2).card = 1 := by rw [Finset.card_erase_of_mem hp2, hT1]
      obtain ⟨p3, hp3⟩ := Finset.card_eq_one.mp hT2
      have hp3_mem : p3 ∈ (T.erase p1).erase p2 := by rw [hp3]; exact Finset.mem_singleton_self p3
      have hp2_T : p2 ∈ T := Finset.mem_of_mem_erase hp2
      have hp3_T : p3 ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3_mem)
      have hp1_info : p1 ∈ S ∧ p1 ≠ x ∧ p1 ≠ y ∧ p1 ≠ z := by
        have h1 := Finset.mem_erase.mp hp1
        have h2 := Finset.mem_erase.mp h1.2
        have h3 := Finset.mem_erase.mp h2.2
        exact ⟨h3.2, h3.1, h2.1, h1.1⟩
      have hp2_info : p2 ∈ S ∧ p2 ≠ x ∧ p2 ≠ y ∧ p2 ≠ z := by
        have h1 := Finset.mem_erase.mp hp2_T
        have h2 := Finset.mem_erase.mp h1.2
        have h3 := Finset.mem_erase.mp h2.2
        exact ⟨h3.2, h3.1, h2.1, h1.1⟩
      have hp3_info : p3 ∈ S ∧ p3 ≠ x ∧ p3 ≠ y ∧ p3 ≠ z := by
        have h1 := Finset.mem_erase.mp hp3_T
        have h2 := Finset.mem_erase.mp h1.2
        have h3 := Finset.mem_erase.mp h2.2
        exact ⟨h3.2, h3.1, h2.1, h1.1⟩
      have hp21 : p2 ≠ p1 := (Finset.mem_erase.mp hp2).1
      have hp32 : p3 ≠ p2 := (Finset.mem_erase.mp hp3_mem).1
      have hp31 : p3 ≠ p1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp3_mem)).1
      have hxp1 : G.Adj x p1 := hadj_out x (by simp) p1 hp1_info.1 hp1_info.2.1 hp1_info.2.2.1 hp1_info.2.2.2
      have hyp2 : G.Adj y p2 := hadj_out y (by simp) p2 hp2_info.1 hp2_info.2.1 hp2_info.2.2.1 hp2_info.2.2.2
      have hzp3 : G.Adj z p3 := hadj_out z (by simp) p3 hp3_info.1 hp3_info.2.1 hp3_info.2.2.1 hp3_info.2.2.2
      -- Build 4-matching on {y, p2, z, p3} = (S.erase x).erase p1, then extend by {x, p1}!
      have hS'_part : ∀ w, w ∈ (S.erase x).erase p1 ↔ w = y ∨ w = p2 ∨ w = z ∨ w = p3 := by
        intro w
        constructor
        · intro hw
          have hwp1 : w ≠ p1 := (Finset.mem_erase.mp hw).1
          have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
          have hwS : w ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
          by_cases hwy : w = y; · exact Or.inl hwy
          by_cases hwz : w = z; · exact Or.inr (Or.inr (Or.inl hwz))
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hwS⟩⟩⟩
          by_cases hwp2 : w = p2; · exact Or.inr (Or.inl hwp2)
          have hw3 : w ∈ (T.erase p1).erase p2 := Finset.mem_erase.mpr ⟨hwp2, Finset.mem_erase.mpr ⟨hwp1, hwT⟩⟩
          rw [hp3, Finset.mem_singleton] at hw3
          exact Or.inr (Or.inr (Or.inr hw3))
        · rintro (rfl | rfl | rfl | rfl)
          · exact Finset.mem_erase.mpr ⟨hp1_info.2.2.1.symm, Finset.mem_erase.mpr ⟨hxy.symm, hy⟩⟩
          · exact Finset.mem_erase.mpr ⟨hp21, Finset.mem_erase.mpr ⟨hp2_info.2.1, hp2_info.1⟩⟩
          · exact Finset.mem_erase.mpr ⟨hp1_info.2.2.2.symm, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
          · exact Finset.mem_erase.mpr ⟨hp31, Finset.mem_erase.mpr ⟨hp3_info.2.1, hp3_info.1⟩⟩
      obtain ⟨ν', hν'_acc, hν'_supp⟩ := exists_pm_four_of_edges hp2_info.2.2.1.symm hyz hp3_info.2.2.1.symm
        hp2_info.2.2.2 hp32.symm hp3_info.2.2.2.symm hS'_part hyp2 hzp3
      exact extend_pm_edge hx hp1_info.1 hp1_info.2.1 hxp1 hν'_acc hν'_supp
    · -- Case 2: S has NO non-edge triangle! Pick any vertex a and any neighbour v ∈ S;
      -- then S' = (S.erase a).erase v has size 4 and no non-edge triangle, so has a PM!
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hex_v : ∃ v ∈ S, v ≠ a ∧ G.Adj a v := by
        by_contra hno_v
        push_neg at hno_v
        have hsub : S.erase a ⊆ S.filter fun v ↦ v ≠ a ∧ ¬G.Adj a v := by
          intro v hv
          rw [Finset.mem_filter]
          have h1 := Finset.mem_erase.mp hv
          exact ⟨h1.2, h1.1, hno_v v h1.2 h1.1⟩
        have := Finset.card_le_card hsub
        have := Finset.card_erase_of_mem ha
        have := hnon a ha
        omega
      obtain ⟨v, hv, hva, hav⟩ := hex_v
      let S' := (S.erase a).erase v
      have hv1 : v ∈ S.erase a := Finset.mem_erase.mpr ⟨hva, hv⟩
      have hS'_card : S'.card = 4 := by rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem ha, h6]
      have hS'_sub : S' ⊆ S := (Finset.erase_subset v _).trans (Finset.erase_subset a S)
      have hS'_non : ∀ u ∈ S', (S'.filter fun w ↦ w ≠ u ∧ ¬G.Adj u w).card ≤ 2 := by
        intro u hu
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)).trans (hnon u (hS'_sub hu))
      rcases four_pm_or_nonAdj_triangle hS'_card hS'_non with ⟨ν', hacc', hsupp'⟩ | ⟨x, hx', y, hy', z, hz', hrest⟩
      · exact extend_pm_edge ha hv hva hav hacc' hsupp'
      · exfalso; exact htri ⟨x, hS'_sub hx', y, hS'_sub hy', z, hS'_sub hz', hrest⟩
  | succ m hm ih =>
    intro S hcard hnon
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hex_v : ∃ v ∈ S, v ≠ a ∧ G.Adj a v := by
      by_contra hno_v
      push_neg at hno_v
      have hsub : S.erase a ⊆ S.filter fun v ↦ v ≠ a ∧ ¬G.Adj a v := by
        intro v hv
        rw [Finset.mem_filter]
        have h1 := Finset.mem_erase.mp hv
        exact ⟨h1.2, h1.1, hno_v v h1.2 h1.1⟩
      have := Finset.card_le_card hsub
      have := Finset.card_erase_of_mem ha
      have := hnon a ha
      omega
    obtain ⟨v, hv, hva, hav⟩ := hex_v
    let S' := (S.erase a).erase v
    have hv1 : v ∈ S.erase a := Finset.mem_erase.mpr ⟨hva, hv⟩
    have hS'_card : S'.card = 2 * m := by
      rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem ha, hcard]; omega
    have hS'_sub : S' ⊆ S := (Finset.erase_subset v _).trans (Finset.erase_subset a S)
    obtain ⟨ν', hacc', hsupp'⟩ := ih S' hS'_card (fun u hu ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)).trans (hnon u (hS'_sub hu)))
    exact extend_pm_edge ha hv hva hav hacc' hsupp'

/-- From `Fintype.card α - 3 ≤ G.degree u`, every subset `S ⊆ univ` has at most `2` non-neighbours
of `u` in `S \ {u}`. -/
private lemma card_nonAdj_le_two [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (hmin : ∀ v, Fintype.card α - 3 ≤ G.degree v) (S : Finset α) (u : α) :
    (S.filter fun v ↦ v ≠ u ∧ ¬G.Adj u v).card ≤ 2 := by
  have hsub : (S.filter fun v ↦ v ≠ u ∧ ¬G.Adj u v) ⊆
      (Finset.univ.erase u).filter fun v ↦ ¬G.Adj u v := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_erase.mpr ⟨hv.2.1, Finset.mem_univ v⟩, hv.2.2⟩
  have hle := Finset.card_le_card hsub
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ.erase u) (p := G.Adj u)
  have hdeg_eq : ((Finset.univ.erase u).filter (G.Adj u)).card = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
  have herase : (Finset.univ.erase u).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hm := hmin u
  omega

/-- Pure graph-theoretic perfect-matching lemma: on any even-sized subset `S` of size `≥ 6`
in a graph with `|V| - 3 ≤ d_G(v)` for all `v`, `G[S]` admits a perfect matching. -/
theorem exists_pm_of_minDeg_sub_three [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (hmin : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    {S : Finset α} (heven : 2 ∣ S.card) (h6 : 6 ≤ S.card) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  obtain ⟨m, hm⟩ := heven
  exact exists_pm_of_atMostTwo_nonAdj m (by omega) S hm (fun u _ ↦ card_nonAdj_le_two hmin S u)

/-- Even-order dense graph bound (`|V| - 3 ≤ d_G(v) ≤ 2k`): every even-order finite simple graph
with `|V(G)| - 3 ≤ d_G(v) ≤ 2 * k` for all `v` satisfies `GraphBound G k` (strictly extending
`graphBound_of_even_minDegree_sub_two`). -/
theorem graphBound_of_even_minDeg_sub_three {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (heven : 2 ∣ Fintype.card α)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v) :
    GraphBound G k := by
  classical
  intro p
  by_contra hno
  push_neg at hno
  obtain ⟨μ₀, hmax⟩ := exists_max_good_matching G p k
  have ⟨hU_ge4, hU_even⟩ := no_isKStable_even_card_unmatched_ge_four p heven hmaxdeg hno hmax
  let U := Finset.univ.filter fun x ↦ μ₀.val x = x
  by_cases h6 : 6 ≤ U.card
  · obtain ⟨ν, hν_acc, hν_supp⟩ := exists_pm_of_minDeg_sub_three hmindeg hU_even h6
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ (Finset.mem_filter.mp ((hν_supp x).mp hx)).2
    have hstab := isKStable_union_of_covers_highDeg p hmaxdeg hmax hν_acc hdisj
      (fun u hfu hνu _ _ _ ↦ absurd ((hν_supp u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))
        (not_not.mpr hνu))
    exact hno _ hstab
  · have hU4 : U.card = 4 := by
      change 4 ≤ U.card at hU_ge4
      change 2 ∣ U.card at hU_even
      obtain ⟨m, hm⟩ := hU_even; omega
    rcases four_pm_or_nonAdj_triangle hU4 (fun u _ ↦ card_nonAdj_le_two hmindeg U u) with
      ⟨ν, hν_acc, hν_supp⟩ | ⟨x, hx, y, hy, z, hz, hxy, hyz, hzx, hnxy, hnyz, hnzx⟩
    · have hdisj : ∀ a, ν.val a ≠ a → μ₀.val a = a := fun a ha ↦ (Finset.mem_filter.mp ((hν_supp a).mp ha)).2
      have hstab := isKStable_union_of_covers_highDeg p hmaxdeg hmax hν_acc hdisj
        (fun u hfu hνu _ _ _ ↦ absurd ((hν_supp u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))
          (not_not.mpr hνu))
      exact hno _ hstab
    · -- U = {x, y, z, w} where {x, y, z} is an independent set in G!
      let T := ((U.erase x).erase y).erase z
      have hy1 : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      have hz2 : z ∈ (U.erase x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
      have hT1 : T.card = 1 := by
        rw [Finset.card_erase_of_mem hz2, Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem hx, hU4]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hT1
      have hw_T : w ∈ T := by rw [hw_eq]; exact Finset.mem_singleton_self w
      have hwz : w ≠ z := (Finset.mem_erase.mp hw_T).1
      have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw_T)).1
      have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_T))).1
      have hwU : w ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_T))
      have hU_mem : ∀ a, μ₀.val a = a → a = x ∨ a = y ∨ a = z ∨ a = w := by
        intro a hfa
        have haU : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hfa⟩
        by_cases hax : a = x; · exact Or.inl hax
        by_cases hay : a = y; · exact Or.inr (Or.inl hay)
        by_cases haz : a = z; · exact Or.inr (Or.inr (Or.inl haz))
        have haT : a ∈ T := Finset.mem_erase.mpr ⟨haz, Finset.mem_erase.mpr ⟨hay, Finset.mem_erase.mpr ⟨hax, haU⟩⟩⟩
        rw [hw_eq, Finset.mem_singleton] at haT
        exact Or.inr (Or.inr (Or.inr haT))
      have hfx : μ₀.val x = x := (Finset.mem_filter.mp hx).2
      have hfy : μ₀.val y = y := (Finset.mem_filter.mp hy).2
      have hfz : μ₀.val z = z := (Finset.mem_filter.mp hz).2
      have hfw : μ₀.val w = w := (Finset.mem_filter.mp hwU).2
      -- Look at w's neighbours in U; if none, μ₀ itself is k-stable; else match w to its best neighbour in U!
      let Nw := ({x, y, z} : Finset α).filter (G.Adj w)
      by_cases hNw : Nw.Nonempty
      · obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image Nw (fun v ↦ p.rank w v) hNw
        have ht_xyz : t ∈ ({x, y, z} : Finset α) := (Finset.mem_filter.mp ht_mem).1
        have hwt_adj : G.Adj w t := (Finset.mem_filter.mp ht_mem).2
        have hft : μ₀.val t = t := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht_xyz
          rcases ht_xyz with rfl | rfl | rfl <;> assumption
        have hdisj : ∀ a, (mkEdge w t).val a ≠ a → μ₀.val a = a := by
          intro a ha
          by_cases haw : a = w; · rw [haw]; exact hfw
          by_cases hat : a = t; · rw [hat]; exact hft
          · exfalso; exact ha (Equiv.swap_apply_of_ne_of_ne haw hat)
        let μ := unionDisjoint μ₀ (mkEdge w t) hdisj
        have hacc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj hmax.1 (isAcceptable_mkEdge hwt_adj)
        refine hno μ ⟨hacc, fun a b hblk ↦ ?_⟩
        obtain ⟨hadj, hne_m, ha_gain, hb_gain⟩ := hblk
        have hfa : μ₀.val a = a := by
          by_contra hm
          rw [unionDisjoint_apply_of_moved hdisj hm] at ha_gain
          have := hmax.2.1 a hm; have := p.rank_pos a b hadj; omega
        have hfb : μ₀.val b = b := by
          by_contra hm
          rw [unionDisjoint_apply_of_moved hdisj hm] at hb_gain
          have := hmax.2.1 b hm; have := p.rank_pos b a hadj.symm; omega
        have hμw : μ.val w = t := by rw [unionDisjoint_apply_of_fixed hdisj hfw]; exact Equiv.swap_apply_left w t
        have hnot_xyz : ∀ u ∈ ({x, y, z} : Finset α), ∀ v ∈ ({x, y, z} : Finset α), ¬G.Adj u v := by
          intro u hu v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact G.loopless _
          · exact hnxy
          · exact fun h ↦ hnzx h.symm
          · exact fun h ↦ hnxy h.symm
          · exact G.loopless _
          · exact hnyz
          · exact hnzx
          · exact fun h ↦ hnyz h.symm
          · exact G.loopless _
        -- So one of a, b must be w and the other in {x, y, z}!
        have hnot_both_xyz : ∀ u ∈ ({x, y, z} : Finset α), ∀ v ∈ ({x, y, z} : Finset α), ¬G.Adj u v := hnot_xyz
        have hw_vs_xyz : ∀ q ∈ ({x, y, z} : Finset α), G.Adj w q → μ.val w ≠ q →
            ¬(p.rank w q + k ≤ p.rank w (μ.val w)) := by
          intro q hq hadjq hneq hgain
          rw [hμw] at hgain hneq
          have hqNw : q ∈ Nw := Finset.mem_filter.mpr ⟨hq, hadjq⟩
          have hle := ht_min q hqNw
          have hlt : p.rank w t < p.rank w q :=
            lt_of_le_of_ne hle (fun heq ↦ hneq (p.rank_inj w t q hwt_adj hadjq heq))
          omega
        by_cases haw : a = w
        · subst haw
          have hb_xyz : b ∈ ({x, y, z} : Finset α) := by
            rcases hU_mem b hfb with hb | hb | hb | hb
            · simp [hb]
            · simp [hb]
            · simp [hb]
            · rw [hb] at hadj; exact absurd hadj (G.loopless _)
          exact hw_vs_xyz b hb_xyz hadj hne_m ha_gain
        · have ha_xyz : a ∈ ({x, y, z} : Finset α) := by
            rcases hU_mem a hfa with ha | ha | ha | ha
            · simp [ha]
            · simp [ha]
            · simp [ha]
            · exact absurd ha haw
          by_cases hbw : b = w
          · subst hbw
            have hne_b : μ.val b ≠ a := fun heq ↦ hne_m (by rw [← heq, μ.property b])
            exact hw_vs_xyz a ha_xyz hadj.symm hne_b hb_gain
          · have hb_xyz : b ∈ ({x, y, z} : Finset α) := by
              rcases hU_mem b hfb with hb | hb | hb | hb
              · simp [hb]
              · simp [hb]
              · simp [hb]
              · exact absurd hb hbw
            exact hnot_both_xyz a ha_xyz b hb_xyz hadj
      · -- Nw is empty, so U is an independent set in G! Thus μ₀ itself is k-stable!
        rw [Finset.not_nonempty_iff_eq_empty] at hNw
        have hdisj : ∀ a, (emptyMatching α).val a ≠ a → μ₀.val a = a := fun _ h ↦ absurd rfl h
        have hmemNw : ∀ q ∈ ({x, y, z} : Finset α), ¬G.Adj w q := fun q hq hadjq ↦ by
          have : q ∈ Nw := Finset.mem_filter.mpr ⟨hq, hadjq⟩
          rw [hNw] at this; exact Finset.notMem_empty q this
        have hstab := isKStable_union_of_covers_highDeg p hmaxdeg hmax (isAcceptable_emptyMatching G) hdisj
          (fun u hfu _ _ v hfv huv ↦ by
            by_cases huw : u = w
            · rw [huw] at huv
              rcases hU_mem v hfv with hv | hv | hv | hv
              · exact hmemNw x (by simp) (hv ▸ huv)
              · exact hmemNw y (by simp) (hv ▸ huv)
              · exact hmemNw z (by simp) (hv ▸ huv)
              · exact G.loopless w (hv ▸ huv)
            · have hu_xyz : u ∈ ({x, y, z} : Finset α) := by
                rcases hU_mem u hfu with hu | hu | hu | hu
                · simp [hu]
                · simp [hu]
                · simp [hu]
                · exact absurd hu huw
              by_cases hvw : v = w
              · exact hmemNw u hu_xyz (hvw ▸ huv.symm)
              · have hv_xyz : v ∈ ({x, y, z} : Finset α) := by
                  rcases hU_mem v hfv with hv | hv | hv | hv
                  · simp [hv]
                  · simp [hv]
                  · simp [hv]
                  · exact absurd hv hvw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu_xyz hv_xyz
                rcases hu_xyz with hu | hu | hu <;> rcases hv_xyz with hv | hv | hv <;> rw [hu, hv] at huv
                · exact G.loopless _ huv
                · exact hnxy huv
                · exact hnzx huv.symm
                · exact hnxy huv.symm
                · exact G.loopless _ huv
                · exact hnyz huv
                · exact hnzx huv
                · exact hnyz huv.symm
                · exact G.loopless _ huv)
        exact hno _ hstab

/-- Threshold form of `graphBound_of_even_minDeg_sub_three`: for every `k ≥ 1`, every even-order
graph with `|V(G)| - 3 ≤ d_G(v) ≤ 2 * k` satisfies `graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_even_minDeg_sub_three {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_even_minDeg_sub_three heven hmaxdeg hmindeg)

/-- Corollary for `2`-factor complements and `(2k-1)`-to-`2k` degree graphs on `2k + 2` vertices:
every graph on `2 * k + 2` vertices with `2 * k - 1 ≤ d_G(v) ≤ 2 * k` for all `v` — equivalently,
every graph `K_{2k+2} - H` where `H` is a spanning subgraph with `1 ≤ d_H(v) ≤ 2` for every vertex
(such as `K_{2k+2} - C_{2k+2}` or any `2`-factor complement on `2k + 2` vertices) — satisfies
`graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_order_twoK_add_two {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k + 2)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, 2 * k - 1 ≤ G.degree v) :
    graphThreshold G ≤ k :=
  graphThreshold_le_of_even_minDeg_sub_three hk ⟨k + 1, by omega⟩ hmaxdeg
    (fun v ↦ by have := hmindeg v; omega)

/-- The 6-vertex graph `K_3 ⊔ K_3` (disjoint union of two triangles): `2`-regular on `6` vertices,
showing that `|V| - 3` in `graphBound_of_even_minDeg_sub_three` cannot be weakened to `|V| - 4`. -/
def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj i j := i.val / 3 = j.val / 3 ∧ i ≠ j
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.2 rfl

instance : DecidableRel twoTrianglesGraph.Adj := fun i j ↦ by
  unfold twoTrianglesGraph; infer_instance

/-- Sharpness of `|V| - 3`: `twoTrianglesGraph` (`K_3 ⊔ K_3`) has even order `6`, satisfies
`|V| - 4 = 2 = d_G(v) = 2 * 1` for every vertex, and has `¬GraphBound twoTrianglesGraph 1`
(hence `2 ≤ graphThreshold twoTrianglesGraph`). -/
theorem not_graphBound_twoTrianglesGraph_one :
    (∀ v : Fin 6, Fintype.card (Fin 6) - 4 ≤ twoTrianglesGraph.degree v ∧
      twoTrianglesGraph.degree v ≤ 2 * 1) ∧
    ¬GraphBound twoTrianglesGraph 1 := by
  constructor
  · decide
  · intro hbd
    let r : Fin 6 → Fin 6 → ℕ := fun i j ↦
      if i = j then 3
      else if i.val / 3 = j.val / 3 then
        if j.val % 3 = (i.val % 3 + 1) % 3 then 1 else 2
      else 0
    have hself : ∀ i : Fin 6, r i i = twoTrianglesGraph.degree i + 1 := by decide
    have hpos : ∀ i j : Fin 6, twoTrianglesGraph.Adj i j → 1 ≤ r i j := by decide
    have hle : ∀ i j : Fin 6, twoTrianglesGraph.Adj i j → r i j ≤ twoTrianglesGraph.degree i := by decide
    have hinj : ∀ i j₁ j₂ : Fin 6, twoTrianglesGraph.Adj i j₁ → twoTrianglesGraph.Adj i j₂ →
        r i j₁ = r i j₂ → j₁ = j₂ := by decide
    let p : GraphProfile twoTrianglesGraph :=
      { rank := r, rank_self := hself, rank_pos := hpos, rank_le := hle, rank_inj := hinj }
    obtain ⟨μ, hacc, hnostab⟩ := hbd p
    have htri : ∀ x : Fin 6, x.val < 3 → μ.val x = 0 ∨ μ.val x = 1 ∨ μ.val x = 2 := by
      intro x hx
      rcases hacc x with h | h
      · rw [h]
        have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
        rcases this with h0 | h1 | h2
        · left; exact Fin.ext h0
        · right; left; exact Fin.ext h1
        · right; right; exact Fin.ext h2
      · have hdiv : x.val / 3 = (μ.val x).val / 3 := h.1
        have hv : (μ.val x).val < 3 := by omega
        have : (μ.val x).val = 0 ∨ (μ.val x).val = 1 ∨ (μ.val x).val = 2 := by omega
        rcases this with h0 | h1 | h2
        · left; exact Fin.ext h0
        · right; left; exact Fin.ext h1
        · right; right; exact Fin.ext h2
    have h0 := htri 0 (by decide)
    have h1 := htri 1 (by decide)
    have h2 := htri 2 (by decide)
    rcases h0 with h0 | h0 | h0
    · rcases h1 with h1 | h1 | h1
      · have := μ.property 1; rw [h1, h0] at this; exact absurd this (by decide)
      · exact hnostab 0 1 ⟨by decide, by rw [h0]; decide,
          by rw [h0]; dsimp [p, r]; decide, by rw [h1]; dsimp [p, r]; decide⟩
      · have h2eq : μ.val 2 = 1 := by have := μ.property 1; rw [h1] at this; exact this
        exact hnostab 2 0 ⟨by decide, by rw [h2eq]; decide,
          by rw [h2eq]; dsimp [p, r]; decide, by rw [h0]; dsimp [p, r]; decide⟩
    · have h1eq : μ.val 1 = 0 := by have := μ.property 0; rw [h0] at this; exact this
      rcases h2 with h2 | h2 | h2
      · have := μ.property 2; rw [h2, h0] at this; exact absurd this (by decide)
      · have := μ.property 2; rw [h2, h1eq] at this; exact absurd this (by decide)
      · exact hnostab 1 2 ⟨by decide, by rw [h1eq]; decide,
          by rw [h1eq]; dsimp [p, r]; decide, by rw [h2]; dsimp [p, r]; decide⟩
    · have h2eq : μ.val 2 = 0 := by have := μ.property 0; rw [h0] at this; exact this
      rcases h1 with h1 | h1 | h1
      · have := μ.property 1; rw [h1, h0] at this; exact absurd this (by decide)
      · exact hnostab 0 1 ⟨by decide, by rw [h0]; decide,
          by rw [h0]; dsimp [p, r]; decide, by rw [h1]; dsimp [p, r]; decide⟩
      · have := μ.property 1; rw [h1, h2eq] at this; exact absurd this (by decide)

/-- Threshold sharpness corollary: `2 ≤ graphThreshold twoTrianglesGraph`. -/
theorem two_le_graphThreshold_twoTrianglesGraph :
    2 ≤ graphThreshold twoTrianglesGraph :=
  le_graphThreshold fun j hj hgb ↦ by
    by_contra hlt
    have hj1 : j = 1 := by omega
    subst hj1
    exact not_graphBound_twoTrianglesGraph_one.2 hgb

/-- General near-perfect shielding theorem: if `μ₀` is a maximal good matching with unmatched set
`U`, `u ∈ U`, and `ν` is an acceptable matching supported on `U \ {u}` covering every vertex of
`U \ {u}` such that no `v ∈ U \ {u}` with `rank u v = k + 1` and `rank v u ≤ k` has
`rank v u + k ≤ rank v (ν v)`, then `μ₀ ∪ ν` is `k`-stable. -/
theorem isKStable_union_nearPerfect {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    {μ₀ ν : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    (hacc_ν : IsAcceptable G ν)
    {u : α} (_hfu : μ₀.val u = u)
    (hsupp : ∀ x, ν.val x ≠ x ↔ μ₀.val x = x ∧ x ≠ u)
    (hshield : ∀ v, μ₀.val v = v → v ≠ u → G.Adj u v →
      p.rank u v = k + 1 → p.rank v u ≤ k → p.rank v (ν.val v) < p.rank v u + k) :
    IsKStable G p.rank k (unionDisjoint μ₀ ν (fun x hx ↦ ((hsupp x).mp hx).1)) := by
  have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ ((hsupp x).mp hx).1
  refine ⟨isAcceptable_unionDisjoint hdisj hmax.1 hacc_ν, fun i j hblk ↦ ?_⟩
  obtain ⟨hadj, hne_m, hi_gain, hj_gain⟩ := hblk
  have hfi : μ₀.val i = i := by
    by_contra hm
    rw [unionDisjoint_apply_of_moved hdisj hm] at hi_gain
    have := hmax.2.1 i hm; have := p.rank_pos i j hadj; omega
  have hfj : μ₀.val j = j := by
    by_contra hm
    rw [unionDisjoint_apply_of_moved hdisj hm] at hj_gain
    have := hmax.2.1 j hm; have := p.rank_pos j i hadj.symm; omega
  rw [unionDisjoint_apply_of_fixed hdisj hfi] at hi_gain
  rw [unionDisjoint_apply_of_fixed hdisj hfj] at hj_gain
  have hnot_mk := hmax.2.2 i j hfi hfj hadj
  have hνu_f : ν.val u = u := by by_contra hm; exact ((hsupp u).mp hm).2 rfl
  by_cases hiu : i = u
  · rw [hiu] at hi_gain hj_gain hadj hnot_mk
    have hju : j ≠ u := (G.ne_of_adj hadj).symm
    have hνj_m : ν.val j ≠ j := (hsupp j).mpr ⟨hfj, hju⟩
    have hνj_adj : G.Adj j (ν.val j) := (hacc_ν j).resolve_left hνj_m
    rw [hνu_f] at hi_gain
    have hr_j := p.rank_le j (ν.val j) hνj_adj
    have hd_j := hdeg j
    have hs_u := p.rank_self u
    have hd_u := hdeg u
    have hrju : p.rank j u ≤ k := by omega
    have hruj : p.rank u j = k + 1 := by
      have : ¬(p.rank u j ≤ k) := fun h ↦ hnot_mk ⟨h, hrju⟩
      omega
    have hlt := hshield j hfj hju hadj hruj hrju
    omega
  · by_cases hju : j = u
    · rw [hju] at hi_gain hj_gain hadj hnot_mk
      have hνi_m : ν.val i ≠ i := (hsupp i).mpr ⟨hfi, hiu⟩
      have hνi_adj : G.Adj i (ν.val i) := (hacc_ν i).resolve_left hνi_m
      rw [hνu_f] at hj_gain
      have hr_i := p.rank_le i (ν.val i) hνi_adj
      have hd_i := hdeg i
      have hs_u := p.rank_self u
      have hd_u := hdeg u
      have hriu : p.rank i u ≤ k := by omega
      have hrui : p.rank u i = k + 1 := by
        have : ¬(p.rank u i ≤ k) := fun h ↦ hnot_mk ⟨hriu, h⟩
        omega
      have hlt := hshield i hfi hiu hadj.symm hrui hriu
      omega
    · have hνi_m : ν.val i ≠ i := (hsupp i).mpr ⟨hfi, hiu⟩
      have hνj_m : ν.val j ≠ j := (hsupp j).mpr ⟨hfj, hju⟩
      have hr_i := p.rank_le i (ν.val i) ((hacc_ν i).resolve_left hνi_m)
      have hr_j := p.rank_le j (ν.val j) ((hacc_ν j).resolve_left hνj_m)
      have hd_i := hdeg i; have hd_j := hdeg j
      exact hnot_mk ⟨by omega, by omega⟩

/-- Forced blocker theorem: if `p` has no `k`-stable matching, `μ₀` is a maximal good matching,
`u ∈ U`, and `G[U \ {u}]` admits a perfect matching, then `d_G(u) = 2 * k`, there is a unique
`v ∈ U \ {u}` with `G.Adj u v`, `rank u v = k + 1`, and `rank v u ≤ k`, and for every
`w ∈ U \ {u, v}` with `G.Adj v w` and `rank v w < rank v u + k`, `G[U \ {u, v, w}]` admits
no perfect matching. -/
theorem no_stable_nearPerfect_blocker [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {u : α} (hfu : μ₀.val u = u)
    (hpm : ∃ ν : Matching α, IsAcceptable G ν ∧ ∀ x, ν.val x ≠ x ↔ μ₀.val x = x ∧ x ≠ u) :
    G.degree u = 2 * k ∧
    ∃ v, μ₀.val v = v ∧ v ≠ u ∧ G.Adj u v ∧ p.rank u v = k + 1 ∧ p.rank v u ≤ k ∧
      (∀ v', μ₀.val v' = v' → v' ≠ u → G.Adj u v' → p.rank u v' = k + 1 → v' = v) ∧
      ∀ w, μ₀.val w = w → w ≠ u → w ≠ v → G.Adj v w → p.rank v w < p.rank v u + k →
        ¬∃ ν' : Matching α, IsAcceptable G ν' ∧
          ∀ x, ν'.val x ≠ x ↔ μ₀.val x = x ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w := by
  obtain ⟨ν, hacc_ν, hsupp_ν⟩ := hpm
  have hex : ∃ v, μ₀.val v = v ∧ v ≠ u ∧ G.Adj u v ∧ p.rank u v = k + 1 ∧ p.rank v u ≤ k := by
    by_contra hnone
    push_neg at hnone
    refine hno _ (isKStable_union_nearPerfect p hdeg hmax hacc_ν hfu hsupp_ν ?_)
    intro v hfv hvu huv hruv hrvu
    have := hnone v hfv hvu huv hruv
    omega
  obtain ⟨v, hfv, hvu, huv, hruv, hrvu⟩ := hex
  have hdegu : G.degree u = 2 * k := by
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ ((hsupp_ν x).mp hx).1
    have hnot := hno (unionDisjoint μ₀ ν hdisj)
    unfold IsKStable at hnot; push_neg at hnot
    obtain ⟨i, j, hadj, _, hi_g, hj_g⟩ := hnot (isAcceptable_unionDisjoint hdisj hmax.1 hacc_ν)
    have hfi : μ₀.val i = i := by
      by_contra hm; rw [unionDisjoint_apply_of_moved hdisj hm] at hi_g
      have := hmax.2.1 i hm; have := p.rank_pos i j hadj; omega
    have hfj : μ₀.val j = j := by
      by_contra hm; rw [unionDisjoint_apply_of_moved hdisj hm] at hj_g
      have := hmax.2.1 j hm; have := p.rank_pos j i hadj.symm; omega
    rw [unionDisjoint_apply_of_fixed hdisj hfi] at hi_g
    rw [unionDisjoint_apply_of_fixed hdisj hfj] at hj_g
    have hνu_f : ν.val u = u := by by_contra hm; exact ((hsupp_ν u).mp hm).2 rfl
    have hnot_mk := hmax.2.2 i j hfi hfj hadj
    by_cases hiu : i = u
    · rw [hiu] at hi_g hj_g hadj hnot_mk
      rw [hνu_f] at hi_g
      have hju : j ≠ u := (G.ne_of_adj hadj).symm
      have hrj := p.rank_le j (ν.val j) ((hacc_ν j).resolve_left ((hsupp_ν j).mpr ⟨hfj, hju⟩))
      have := hdeg j; have := hdeg u; have := p.rank_self u
      have hrju : p.rank j u ≤ k := by omega
      have hruj : ¬(p.rank u j ≤ k) := fun h ↦ hnot_mk ⟨h, hrju⟩
      omega
    · by_cases hju : j = u
      · rw [hju] at hi_g hj_g hadj hnot_mk
        rw [hνu_f] at hj_g
        have hri := p.rank_le i (ν.val i) ((hacc_ν i).resolve_left ((hsupp_ν i).mpr ⟨hfi, hiu⟩))
        have := hdeg i; have := hdeg u; have := p.rank_self u
        have hriu : p.rank i u ≤ k := by omega
        have hrui : ¬(p.rank u i ≤ k) := fun h ↦ hnot_mk ⟨hriu, h⟩
        omega
      · have hri := p.rank_le i (ν.val i) ((hacc_ν i).resolve_left ((hsupp_ν i).mpr ⟨hfi, hiu⟩))
        have hrj := p.rank_le j (ν.val j) ((hacc_ν j).resolve_left ((hsupp_ν j).mpr ⟨hfj, hju⟩))
        have := hdeg i; have := hdeg j
        exact absurd ⟨by omega, by omega⟩ hnot_mk
  refine ⟨hdegu, v, hfv, hvu, huv, hruv, hrvu, ?_, ?_⟩
  · intro v' _ _ huv' hruv'
    exact p.rank_inj u v' v huv' huv (hruv'.trans hruv.symm)
  · intro w hfw hwu hwv hvw hrank_lt ⟨ν', hacc', hsupp'⟩
    have hdisj_vw : ∀ x, (mkEdge v w).val x ≠ x → ν'.val x = x := by
      intro x hx
      by_contra hxm
      have hx' := (hsupp' x).mp hxm
      exact hx (Equiv.swap_apply_of_ne_of_ne hx'.2.2.1 hx'.2.2.2)
    let ν1 := unionDisjoint ν' (mkEdge v w) hdisj_vw
    have hacc1 : IsAcceptable G ν1 := isAcceptable_unionDisjoint hdisj_vw hacc' (isAcceptable_mkEdge hvw)
    have hfix_v : ν'.val v = v := by by_contra hm; exact ((hsupp' v).mp hm).2.2.1 rfl
    have hfix_w : ν'.val w = w := by by_contra hm; exact ((hsupp' w).mp hm).2.2.2 rfl
    have hsupp1 : ∀ x, ν1.val x ≠ x ↔ μ₀.val x = x ∧ x ≠ u := by
      intro x
      by_cases hxv : x = v
      · rw [hxv, unionDisjoint_apply_of_fixed hdisj_vw hfix_v, mkEdge, Equiv.swap_apply_left]
        exact ⟨fun _ ↦ ⟨hfv, hvu⟩, fun _ ↦ hwv⟩
      by_cases hxw : x = w
      · rw [hxw, unionDisjoint_apply_of_fixed hdisj_vw hfix_w, mkEdge, Equiv.swap_apply_right]
        exact ⟨fun _ ↦ ⟨hfw, hwu⟩, fun _ ↦ hwv.symm⟩
      · have hfix_e : (mkEdge v w).val x = x := Equiv.swap_apply_of_ne_of_ne hxv hxw
        by_cases hxm : ν'.val x ≠ x
        · rw [unionDisjoint_apply_of_moved hdisj_vw hxm]
          have hx' := (hsupp' x).mp hxm
          exact ⟨fun _ ↦ ⟨hx'.1, hx'.2.1⟩, fun _ ↦ hxm⟩
        · push_neg at hxm
          rw [unionDisjoint_apply_of_fixed hdisj_vw hxm, hfix_e]
          exact ⟨fun h ↦ absurd rfl h, fun ⟨hfx, hxu⟩ ↦ absurd hxm ((hsupp' x).mpr ⟨hfx, hxu, hxv, hxw⟩)⟩
    have hν1_v : ν1.val v = w := by
      rw [unionDisjoint_apply_of_fixed hdisj_vw hfix_v, mkEdge, Equiv.swap_apply_left]
    refine hno _ (isKStable_union_nearPerfect p hdeg hmax hacc1 hfu hsupp1 ?_)
    intro v' _ _ huv' hruv' _
    have hvv' : v' = v := p.rank_inj u v' v huv' huv (hruv'.trans hruv.symm)
    rw [hvv', hν1_v]
    exact hrank_lt

end DenseBound

end Roommates
