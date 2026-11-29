import RoommatesGraph.Defs

/-!
# Vertex-cover bound: `τ(G) ≤ 3` implies `K(G) ≤ 2`

If a finite simple graph `G` admits a vertex cover `S` of size at most `3` (so `V \ S` is an
independent set), then every preference profile on `G` has a `2`-stable matching (`K(G) ≤ 2`).
This bound is sharp: `K_5` (and `K_{1,3,3}`) have vertex cover size `4` and `K = 3`.
-/

namespace Roommates

section AddPair

variable {α : Type*}

/-- Add a single disjoint pair `(x, y)` to a matching `μ` fixing `x` and `y`. -/
private noncomputable def addPair (μ : Matching α) (x y : α)
    (hx : μ.val x = x) (hy : μ.val y = y) : Matching α := by
  classical
  let ν : Equiv.Perm α := Equiv.swap x y * μ.val
  have hinv : ∀ z, μ.val (μ.val z) = z := μ.2
  have hne' : ∀ z, z ≠ x → z ≠ y → μ.val z ≠ x ∧ μ.val z ≠ y := by
    intro z hzx hzy
    refine ⟨fun h ↦ hzx ?_, fun h ↦ hzy ?_⟩
    · have := hinv z; rw [h, hx] at this; exact this.symm
    · have := hinv z; rw [h, hy] at this; exact this.symm
  have hνx : ν x = y := by show Equiv.swap x y (μ.val x) = y; rw [hx, Equiv.swap_apply_left]
  have hνy : ν y = x := by show Equiv.swap x y (μ.val y) = x; rw [hy, Equiv.swap_apply_right]
  have hνz : ∀ z, z ≠ x → z ≠ y → ν z = μ.val z := fun z hzx hzy ↦
    Equiv.swap_apply_of_ne_of_ne (hne' z hzx hzy).1 (hne' z hzx hzy).2
  refine ⟨ν, fun z ↦ ?_⟩
  by_cases hzx : z = x
  · rw [hzx, hνx, hνy]
  by_cases hzy : z = y
  · rw [hzy, hνy, hνx]
  rw [hνz z hzx hzy, hνz _ (hne' z hzx hzy).1 (hne' z hzx hzy).2, hinv]

private theorem addPair_left (μ : Matching α) (x y : α)
    (hx : μ.val x = x) (hy : μ.val y = y) :
    (addPair μ x y hx hy).val x = y := by
  classical
  show Equiv.swap x y (μ.val x) = y
  rw [hx, Equiv.swap_apply_left]

private theorem addPair_right (μ : Matching α) (x y : α)
    (hx : μ.val x = x) (hy : μ.val y = y) :
    (addPair μ x y hx hy).val y = x := by
  classical
  show Equiv.swap x y (μ.val y) = x
  rw [hy, Equiv.swap_apply_right]

private theorem addPair_of_ne (μ : Matching α) (x y : α)
    (hx : μ.val x = x) (hy : μ.val y = y) {z : α} (hzx : z ≠ x) (hzy : z ≠ y) :
    (addPair μ x y hx hy).val z = μ.val z := by
  classical
  have hinv : ∀ w, μ.val (μ.val w) = w := μ.2
  have h1 : μ.val z ≠ x := fun h ↦ hzx (by have := hinv z; rw [h, hx] at this; exact this.symm)
  have h2 : μ.val z ≠ y := fun h ↦ hzy (by have := hinv z; rw [h, hy] at this; exact this.symm)
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private theorem isAcceptable_addPair {G : SimpleGraph α} (μ : Matching α)
    (hacc : IsAcceptable G μ) (x y : α) (hadj : G.Adj x y) (hx : μ.val x = x) (hy : μ.val y = y) :
    IsAcceptable G (addPair μ x y hx hy) := by
  intro z
  by_cases hzx : z = x
  · subst hzx; right; rw [addPair_left]; exact hadj
  by_cases hzy : z = y
  · subst hzy; right; rw [addPair_right]; exact hadj.symm
  rw [addPair_of_ne _ _ _ _ _ hzx hzy]
  exact hacc z

end AddPair

section Helpers

variable {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- Match `x` to its best neighbour in `T` (or leave `x` fixed if none), assuming `μ` fixes `x`
and every vertex of `T`. -/
private theorem exists_matchBest (p : GraphProfile G) (μ : Matching α) (hacc : IsAcceptable G μ)
    (x : α) (T : Finset α) (hx : μ.val x = x) (hT : ∀ z ∈ T, μ.val z = z) :
    ∃ ν : Matching α, IsAcceptable G ν ∧
      (∀ z, z ≠ x → z ∉ T → ν.val z = μ.val z) ∧
      (ν.val x = x ∨ (ν.val x ∈ T ∧ G.Adj x (ν.val x))) ∧
      (∀ z ∈ T, G.Adj x z → p.rank x (ν.val x) ≤ p.rank x z) := by
  classical
  let N := T.filter fun z ↦ G.Adj x z
  by_cases hne : N.Nonempty
  · obtain ⟨w, hwN, hwmin⟩ := Finset.exists_min_image N (fun z ↦ p.rank x z) hne
    obtain ⟨hwT, hadj⟩ := Finset.mem_filter.1 hwN
    let ν := addPair μ x w hx (hT w hwT)
    refine ⟨ν, isAcceptable_addPair μ hacc x w hadj hx (hT w hwT), ?_, ?_, ?_⟩
    · intro z hzx hzT
      exact addPair_of_ne μ x w hx (hT w hwT) hzx (fun h ↦ hzT (h ▸ hwT))
    · right
      rw [addPair_left]
      exact ⟨hwT, hadj⟩
    · intro z hzT hadjz
      rw [addPair_left]
      exact hwmin z (Finset.mem_filter.2 ⟨hzT, hadjz⟩)
  · refine ⟨μ, hacc, fun _ _ _ ↦ rfl, Or.inl hx, fun z hzT hadjz ↦ ?_⟩
    exact absurd ⟨z, Finset.mem_filter.2 ⟨hzT, hadjz⟩⟩ hne

/-- An agent matched (or single) at rank `≤ 2` cannot participate in any `2`-blocking edge. -/
private theorem not_blocking_of_rank_le_two (p : GraphProfile G) (μ : Matching α) {i j : α}
    (h : p.rank i (μ.val i) ≤ 2) : ¬ IsKBlockingPair G p.rank 2 μ i j := by
  rintro ⟨hadj, -, hri, -⟩
  have h1 := p.rank_pos i j hadj
  omega

/-- **Size-2 cover lemma with degree-at-most-3 independent set.**
Given a partition `B ⊔ S' ⊔ I'` where `I'` is independent with all degrees `≤ 3`, `|S'| ≤ 2`,
and `μ0` is an acceptable matching supported on `B` giving every `v ∈ B` rank `≤ 2`, there
exists a `2`-stable matching of `G`. -/
private theorem exists_isKStable_two_of_cover_le_two (p : GraphProfile G)
    (B S' I' : Finset α)
    (hpart : ∀ v, v ∈ B ∨ v ∈ S' ∨ v ∈ I')
    (hBS : Disjoint B S') (hBI : Disjoint B I') (hSI : Disjoint S' I')
    (hI_indep : ∀ u ∈ I', ∀ v ∈ I', ¬ G.Adj u v)
    (hI_deg : ∀ u ∈ I', G.degree u ≤ 3)
    (hS_card : S'.card ≤ 2)
    (μ0 : Matching α) (hμ0_acc : IsAcceptable G μ0)
    (hμ0_fix : ∀ v, v ∉ B → μ0.val v = v)
    (hμ0_safe : ∀ v ∈ B, p.rank v (μ0.val v) ≤ 2) :
    ∃ μ : Matching α, IsKStable G p.rank 2 μ := by
  classical
  -- Helper: any matching agreeing with `μ0` on `B` has no `2`-blocking edge touching `B`.
  have hnoB : ∀ (μ : Matching α), (∀ v ∈ B, μ.val v = μ0.val v) →
      ∀ i j, (i ∈ B ∨ j ∈ B) → ¬ IsKBlockingPair G p.rank 2 μ i j := by
    intro μ hagree i j hij hb
    rcases hij with hiB | hjB
    · exact not_blocking_of_rank_le_two p μ (by rw [hagree i hiB]; exact hμ0_safe i hiB) hb
    · exact not_blocking_of_rank_le_two p μ (by rw [hagree j hjB]; exact hμ0_safe j hjB)
        ⟨hb.1.symm, fun h ↦ hb.2.1 (by have := μ.2 j; rw [h] at this; exact this),
          hb.2.2.2, hb.2.2.1⟩
  have hS_notB : ∀ v ∈ S', v ∉ B := fun v hv ↦ Finset.disjoint_right.1 hBS hv
  have hI_notB : ∀ v ∈ I', v ∉ B := fun v hv ↦ Finset.disjoint_right.1 hBI hv
  have hS_notI : ∀ v ∈ S', v ∉ I' := fun v hv ↦ Finset.disjoint_left.1 hSI hv
  -- Case split on `S'.card ∈ {0, 1, 2}`.
  have hcard_cases : S'.card = 0 ∨ S'.card = 1 ∨ S'.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · -- `S' = ∅`: `μ0` itself is `2`-stable.
    have hSe : S' = ∅ := Finset.card_eq_zero.1 h0
    refine ⟨μ0, hμ0_acc, fun i j hb ↦ ?_⟩
    by_cases hijB : i ∈ B ∨ j ∈ B
    · exact hnoB μ0 (fun _ _ ↦ rfl) i j hijB hb
    · push_neg at hijB
      have hiI : i ∈ I' := by rcases hpart i with h | h | h; exact absurd h hijB.1; simp [hSe] at h; exact h
      have hjI : j ∈ I' := by rcases hpart j with h | h | h; exact absurd h hijB.2; simp [hSe] at h; exact h
      exact hI_indep i hiI j hjI hb.1
  · -- `S' = {b}`: match `b` to its best neighbour in `I'`.
    obtain ⟨b, hbS⟩ := Finset.card_eq_one.1 h1
    have hb_mem : b ∈ S' := by rw [hbS]; simp
    obtain ⟨ν, hacc, hfix, -, hbest⟩ := exists_matchBest p μ0 hμ0_acc b I'
      (hμ0_fix b (hS_notB b hb_mem)) (fun z hz ↦ hμ0_fix z (hI_notB z hz))
    have hagree : ∀ v ∈ B, ν.val v = μ0.val v := fun v hv ↦
      hfix v (fun h ↦ hS_notB b hb_mem (h ▸ hv)) (Finset.disjoint_left.1 hBI hv)
    refine ⟨ν, hacc, fun i j hb ↦ ?_⟩
    by_cases hijB : i ∈ B ∨ j ∈ B
    · exact hnoB ν hagree i j hijB hb
    · push_neg at hijB
      have hiSI : i = b ∨ i ∈ I' := by
        rcases hpart i with h | h | h
        · exact absurd h hijB.1
        · rw [hbS, Finset.mem_singleton] at h; exact Or.inl h
        · exact Or.inr h
      have hjSI : j = b ∨ j ∈ I' := by
        rcases hpart j with h | h | h
        · exact absurd h hijB.2
        · rw [hbS, Finset.mem_singleton] at h; exact Or.inl h
        · exact Or.inr h
      rcases hiSI with rfl | hiI <;> rcases hjSI with rfl | hjI
      · exact G.loopless _ hb.1
      · have := hbest j hjI hb.1; have := hb.2.2.1; omega
      · have := hbest i hiI hb.1.symm; have := hb.2.2.2; omega
      · exact hI_indep i hiI j hjI hb.1
  · -- `S' = {b, c}` with `b ≠ c`.
    obtain ⟨b, c, hbc, hSbc⟩ := Finset.card_eq_two.1 h2
    have hb_mem : b ∈ S' := by rw [hSbc]; simp
    have hc_mem : c ∈ S' := by rw [hSbc]; simp
    -- Step 1: construct a `1`-stable matching `μ1` of `G[{b, c}, I']` extending `μ0`.
    have hex_mu1 : ∃ μ1 : Matching α, IsAcceptable G μ1 ∧
        (∀ v ∈ B, μ1.val v = μ0.val v) ∧
        (∀ x, x = b ∨ x = c → ∀ z ∈ I', G.Adj x z →
          p.rank x z < p.rank x (μ1.val x) →
          μ1.val z = (if x = b then c else b) ∧ p.rank z (μ1.val z) < p.rank z x) := by
      -- Pick best neighbours `wb` of `b` in `I'` and `wc` of `c` in `I'`.
      let Nb := I'.filter fun z ↦ G.Adj b z
      let Nc := I'.filter fun z ↦ G.Adj c z
      by_cases hNb : Nb.Nonempty
      · obtain ⟨wb, hwbN, hwb_min⟩ := Finset.exists_min_image Nb (fun z ↦ p.rank b z) hNb
        obtain ⟨hwbI, hadj_b⟩ := Finset.mem_filter.1 hwbN
        by_cases hNc : Nc.Nonempty
        · obtain ⟨wc, hwcN, hwc_min⟩ := Finset.exists_min_image Nc (fun z ↦ p.rank c z) hNc
          obtain ⟨hwcI, hadj_c⟩ := Finset.mem_filter.1 hwcN
          by_cases hsame : wb = wc
          · subst hsame
            by_cases hpref : p.rank wb b < p.rank wb c
            · -- Match `(b, wb)` and match `c` to its best in `I' \ {wb}`.
              let μb := addPair μ0 b wb
                (hμ0_fix b (hS_notB b hb_mem)) (hμ0_fix wb (hI_notB wb hwbI))
              have hμb_acc := isAcceptable_addPair μ0 hμ0_acc b wb hadj_b
                (hμ0_fix b (hS_notB b hb_mem)) (hμ0_fix wb (hI_notB wb hwbI))
              have hμb_c : μb.val c = c := by
                rw [addPair_of_ne _ _ _ _ _ hbc.symm (fun h ↦ hS_notI c hc_mem (h ▸ hwbI))]
                exact hμ0_fix c (hS_notB c hc_mem)
              have hμb_I : ∀ z ∈ I'.erase wb, μb.val z = z := fun z hz ↦ by
                have hzI := Finset.mem_of_mem_erase hz
                have hzw := Finset.ne_of_mem_erase hz
                rw [addPair_of_ne μ0 b wb _ _ (fun h ↦ hS_notI b hb_mem (h ▸ hzI)) hzw]
                exact hμ0_fix z (hI_notB z hzI)
              obtain ⟨μ1, h1acc, h1fix, -, h1best⟩ := exists_matchBest p μb hμb_acc c (I'.erase wb)
                hμb_c hμb_I
              refine ⟨μ1, h1acc, ?_, ?_⟩
              · intro v hvB
                rw [h1fix v (fun h ↦ hS_notB c hc_mem (h.symm ▸ hvB))
                  (fun h ↦ hI_notB v (Finset.mem_of_mem_erase h) hvB)]
                exact addPair_of_ne _ _ _ _ _ (fun h ↦ hS_notB b hb_mem (h.symm ▸ hvB))
                  (fun h ↦ hI_notB wb hwbI (h.symm ▸ hvB))
              · intro x hx z hzI hadj hlt
                rcases hx with hx | hx
                · subst x
                  have hμ1b : μ1.val b = wb := by
                    rw [h1fix b hbc (fun h ↦ hS_notI b hb_mem (Finset.mem_of_mem_erase h)), addPair_left]
                  rw [hμ1b] at hlt
                  exact absurd (hwb_min z (Finset.mem_filter.2 ⟨hzI, hadj⟩)) (not_le.2 hlt)
                · subst x
                  rw [if_neg hbc.symm]
                  by_cases hzw : z = wb
                  · subst z
                    have hmz : μ1.val wb = b := by
                      rw [h1fix wb (fun h ↦ hS_notI c hc_mem (h.symm ▸ hwbI)) (Finset.notMem_erase _ _),
                        addPair_right]
                    exact ⟨hmz, by rw [hmz]; exact hpref⟩
                  · exfalso
                    exact absurd (h1best z (Finset.mem_erase.2 ⟨hzw, hzI⟩) hadj) (not_le.2 hlt)
            · -- Match `(c, wb)` and match `b` to its best in `I' \ {wb}`.
              let μc := addPair μ0 c wb
                (hμ0_fix c (hS_notB c hc_mem)) (hμ0_fix wb (hI_notB wb hwbI))
              have hμc_acc := isAcceptable_addPair μ0 hμ0_acc c wb hadj_c
                (hμ0_fix c (hS_notB c hc_mem)) (hμ0_fix wb (hI_notB wb hwbI))
              have hμc_b : μc.val b = b := by
                rw [addPair_of_ne _ _ _ _ _ hbc (fun h ↦ hS_notI b hb_mem (h ▸ hwbI))]
                exact hμ0_fix b (hS_notB b hb_mem)
              have hμc_I : ∀ z ∈ I'.erase wb, μc.val z = z := fun z hz ↦ by
                have hzI := Finset.mem_of_mem_erase hz
                have hzw := Finset.ne_of_mem_erase hz
                rw [addPair_of_ne μ0 c wb _ _ (fun h ↦ hS_notI c hc_mem (h ▸ hzI)) hzw]
                exact hμ0_fix z (hI_notB z hzI)
              obtain ⟨μ1, h1acc, h1fix, -, h1best⟩ := exists_matchBest p μc hμc_acc b (I'.erase wb)
                hμc_b hμc_I
              refine ⟨μ1, h1acc, ?_, ?_⟩
              · intro v hvB
                rw [h1fix v (fun h ↦ hS_notB b hb_mem (h.symm ▸ hvB))
                  (fun h ↦ hI_notB v (Finset.mem_of_mem_erase h) hvB)]
                exact addPair_of_ne _ _ _ _ _ (fun h ↦ hS_notB c hc_mem (h.symm ▸ hvB))
                  (fun h ↦ hI_notB wb hwbI (h.symm ▸ hvB))
              · intro x hx z hzI hadj hlt
                rcases hx with hx | hx
                · subst x
                  rw [if_pos rfl]
                  by_cases hzw : z = wb
                  · subst z
                    have hmz : μ1.val wb = c := by
                      rw [h1fix wb (fun h ↦ hS_notI b hb_mem (h.symm ▸ hwbI)) (Finset.notMem_erase _ _),
                        addPair_right]
                    have hne_rk : p.rank wb b ≠ p.rank wb c := fun h ↦
                      hbc (p.rank_inj wb b c hadj_b.symm hadj_c.symm h)
                    exact ⟨hmz, by rw [hmz]; omega⟩
                  · exfalso
                    exact absurd (h1best z (Finset.mem_erase.2 ⟨hzw, hzI⟩) hadj) (not_le.2 hlt)
                · subst x
                  have hμ1c : μ1.val c = wb := by
                    rw [h1fix c hbc.symm (fun h ↦ hS_notI c hc_mem (Finset.mem_of_mem_erase h)), addPair_left]
                  rw [hμ1c] at hlt
                  exact absurd (hwc_min z (Finset.mem_filter.2 ⟨hzI, hadj⟩)) (not_le.2 hlt)
          · -- `wb ≠ wc`: match `(b, wb)` and `(c, wc)`.
            let μb := addPair μ0 b wb
              (hμ0_fix b (hS_notB b hb_mem)) (hμ0_fix wb (hI_notB wb hwbI))
            have hμb_acc := isAcceptable_addPair μ0 hμ0_acc b wb hadj_b
              (hμ0_fix b (hS_notB b hb_mem)) (hμ0_fix wb (hI_notB wb hwbI))
            have hμb_c : μb.val c = c := by
              rw [addPair_of_ne _ _ _ _ _ hbc.symm (fun h ↦ hS_notI c hc_mem (h ▸ hwbI))]
              exact hμ0_fix c (hS_notB c hc_mem)
            have hμb_wc : μb.val wc = wc := by
              rw [addPair_of_ne μ0 b wb _ _ (fun h ↦ hS_notI b hb_mem (h ▸ hwcI)) (Ne.symm hsame)]
              exact hμ0_fix wc (hI_notB wc hwcI)
            let μ1 := addPair μb c wc hμb_c hμb_wc
            refine ⟨μ1, isAcceptable_addPair μb hμb_acc c wc hadj_c hμb_c hμb_wc, ?_, ?_⟩
            · intro v hvB
              rw [addPair_of_ne μb c wc _ _ (fun h ↦ hS_notB c hc_mem (h ▸ hvB))
                (fun h ↦ hI_notB wc hwcI (h ▸ hvB))]
              exact addPair_of_ne μ0 b wb _ _ (fun h ↦ hS_notB b hb_mem (h ▸ hvB))
                (fun h ↦ hI_notB wb hwbI (h ▸ hvB))
            · intro x hx z hzI hadj hlt
              rcases hx with hx | hx
              · subst x
                have hμ1b : μ1.val b = wb := by
                  rw [addPair_of_ne _ _ _ _ _ hbc (fun h ↦ hS_notI b hb_mem (h ▸ hwcI)), addPair_left]
                rw [hμ1b] at hlt
                exact absurd (hwb_min z (Finset.mem_filter.2 ⟨hzI, hadj⟩)) (not_le.2 hlt)
              · subst x
                rw [addPair_left] at hlt
                exact absurd (hwc_min z (Finset.mem_filter.2 ⟨hzI, hadj⟩)) (not_le.2 hlt)
        · -- `Nb` nonempty, `Nc` empty: match `(b, wb)`.
          let μ1 := addPair μ0 b wb
            (hμ0_fix b (hS_notB b hb_mem)) (hμ0_fix wb (hI_notB wb hwbI))
          refine ⟨μ1, isAcceptable_addPair μ0 hμ0_acc b wb hadj_b
            (hμ0_fix b (hS_notB b hb_mem)) (hμ0_fix wb (hI_notB wb hwbI)), ?_, ?_⟩
          · intro v hvB
            exact addPair_of_ne _ _ _ _ _ (fun h ↦ hS_notB b hb_mem (h.symm ▸ hvB))
              (fun h ↦ hI_notB wb hwbI (h.symm ▸ hvB))
          · intro x hx z hzI hadj hlt
            rcases hx with hx | hx
            · subst x
              rw [addPair_left] at hlt
              exact absurd (hwb_min z (Finset.mem_filter.2 ⟨hzI, hadj⟩)) (not_le.2 hlt)
            · subst x
              exact absurd ⟨z, Finset.mem_filter.2 ⟨hzI, hadj⟩⟩ hNc
      · -- `Nb` empty: match `c` to its best in `I'`.
        obtain ⟨μ1, h1acc, h1fix, -, h1best⟩ := exists_matchBest p μ0 hμ0_acc c I'
          (hμ0_fix c (hS_notB c hc_mem)) (fun z hz ↦ hμ0_fix z (hI_notB z hz))
        refine ⟨μ1, h1acc, ?_, ?_⟩
        · intro v hvB
          exact h1fix v (fun h ↦ hS_notB c hc_mem (h.symm ▸ hvB)) (Finset.disjoint_left.1 hBI hvB)
        · intro x hx z hzI hadj hlt
          rcases hx with hx | hx
          · subst x
            exact absurd ⟨z, Finset.mem_filter.2 ⟨hzI, hadj⟩⟩ hNb
          · subst x
            exact absurd (h1best z hzI hadj) (not_le.2 hlt)
    obtain ⟨μ1, h1acc, h1B, h1stab⟩ := hex_mu1
    -- Step 2: check if `μ1` is `2`-stable.
    by_cases h1ok : IsKStable G p.rank 2 μ1
    · exact ⟨μ1, h1ok⟩
    -- Extract a `2`-blocking edge of `μ1`: it must be `{b, c}`.
    have hbc_block : G.Adj b c ∧
        p.rank b c + 2 ≤ p.rank b (μ1.val b) ∧ p.rank c b + 2 ≤ p.rank c (μ1.val c) := by
      have hnb : ¬ ∀ i j, ¬ IsKBlockingPair G p.rank 2 μ1 i j := fun h ↦ h1ok ⟨h1acc, h⟩
      push_neg at hnb
      obtain ⟨i, j, hb⟩ := hnb
      have hi_notB : i ∉ B := fun h ↦ hnoB μ1 h1B i j (Or.inl h) hb
      have hj_notB : j ∉ B := fun h ↦ hnoB μ1 h1B i j (Or.inr h) hb
      have hiSI : i = b ∨ i = c ∨ i ∈ I' := by
        rcases hpart i with h | h | h
        · exact absurd h hi_notB
        · rw [hSbc, Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp
        · exact Or.inr (Or.inr h)
      have hjSI : j = b ∨ j = c ∨ j ∈ I' := by
        rcases hpart j with h | h | h
        · exact absurd h hj_notB
        · rw [hSbc, Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp
        · exact Or.inr (Or.inr h)
      rcases hiSI with hi | hi | hiI <;> rcases hjSI with hj | hj | hjI
      · subst i j; exact absurd hb.1 (G.loopless _)
      · subst i j; exact ⟨hb.1, hb.2.2.1, hb.2.2.2⟩
      · subst i; exfalso
        have hlt : p.rank b j < p.rank b (μ1.val b) := by have := hb.2.2.1; omega
        have := (h1stab b (Or.inl rfl) j hjI hb.1 hlt).2
        have := hb.2.2.2; omega
      · subst i j; exact ⟨hb.1.symm, hb.2.2.2, hb.2.2.1⟩
      · subst i j; exact absurd hb.1 (G.loopless _)
      · subst i; exfalso
        have hlt : p.rank c j < p.rank c (μ1.val c) := by have := hb.2.2.1; omega
        have := (h1stab c (Or.inr rfl) j hjI hb.1 hlt).2
        have := hb.2.2.2; omega
      · subst j; exfalso
        have hlt : p.rank b i < p.rank b (μ1.val b) := by have := hb.2.2.2; omega
        have := (h1stab b (Or.inl rfl) i hiI hb.1.symm hlt).2
        have := hb.2.2.1; omega
      · subst j; exfalso
        have hlt : p.rank c i < p.rank c (μ1.val c) := by have := hb.2.2.2; omega
        have := (h1stab c (Or.inr rfl) i hiI hb.1.symm hlt).2
        have := hb.2.2.1; omega
      · exact absurd hb.1 (hI_indep i hiI j hjI)
    -- Step 3: try `ν = addPair μ0 b c`.
    let ν := addPair μ0 b c (hμ0_fix b (hS_notB b hb_mem)) (hμ0_fix c (hS_notB c hc_mem))
    have hνacc : IsAcceptable G ν := isAcceptable_addPair μ0 hμ0_acc b c hbc_block.1
      (hμ0_fix b (hS_notB b hb_mem)) (hμ0_fix c (hS_notB c hc_mem))
    have hνB : ∀ v ∈ B, ν.val v = μ0.val v := fun v hv ↦
      addPair_of_ne _ _ _ _ _ (fun h ↦ hS_notB b hb_mem (h.symm ▸ hv))
        (fun h ↦ hS_notB c hc_mem (h.symm ▸ hv))
    by_cases hνok : IsKStable G p.rank 2 ν
    · exact ⟨ν, hνok⟩
    -- Step 4: extract a `2`-blocking edge `{x, w}` (`x ∈ {b, c}`, `w ∈ I'`) of `ν`, then build `σ`.
    have hstep4 : ∀ x y : α, (x = b ∧ y = c) ∨ (x = c ∧ y = b) →
        ∀ w ∈ I', G.Adj x w →
        p.rank x w + 2 ≤ p.rank x y → p.rank w x + 2 ≤ p.rank w w →
        ∃ σ : Matching α, IsKStable G p.rank 2 σ := by
      intro x y hxy w hwI hadj_xw hrx hrw
      have hxy_ne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hbc; exact hbc.symm
      have hxS : x ∈ S' := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb_mem; exact hc_mem
      have hyS : y ∈ S' := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hc_mem; exact hb_mem
      have hwx_le2 : p.rank w x ≤ 2 := by
        have h1 := p.rank_self w
        have h2 := hI_deg w hwI
        omega
      have hlt_x : p.rank x w < p.rank x (μ1.val x) := by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · subst x y; have := hbc_block.2.1; omega
        · subst x y; have := hbc_block.2.2; omega
      have hμ1w : μ1.val w = y := by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · subst x y; have := (h1stab b (Or.inl rfl) w hwI hadj_xw hlt_x).1; simpa using this
        · subst x y; have := (h1stab c (Or.inr rfl) w hwI hadj_xw hlt_x).1; simpa [hbc.symm] using this
      let μx := addPair μ0 x w
        (hμ0_fix x (hS_notB x hxS)) (hμ0_fix w (hI_notB w hwI))
      have hμx_acc := isAcceptable_addPair μ0 hμ0_acc x w hadj_xw
        (hμ0_fix x (hS_notB x hxS)) (hμ0_fix w (hI_notB w hwI))
      have hμx_y : μx.val y = y := by
        rw [addPair_of_ne _ _ _ _ _ hxy_ne.symm (fun h ↦ hS_notI y hyS (h ▸ hwI))]
        exact hμ0_fix y (hS_notB y hyS)
      have hμx_I : ∀ z ∈ I'.erase w, μx.val z = z := fun z hz ↦ by
        rw [addPair_of_ne μ0 x w _ _
          (fun h ↦ hS_notI x hxS (h ▸ Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz)]
        exact hμ0_fix z (hI_notB z (Finset.mem_of_mem_erase hz))
      obtain ⟨σ, hσacc, hσfix, -, hσbest⟩ := exists_matchBest p μx hμx_acc y (I'.erase w)
        hμx_y hμx_I
      have hσB : ∀ v ∈ B, σ.val v = μ0.val v := fun v hv ↦ by
        rw [hσfix v (fun h ↦ hS_notB y hyS (h.symm ▸ hv))
          (fun h ↦ hI_notB v (Finset.mem_of_mem_erase h) hv)]
        exact addPair_of_ne _ _ _ _ _ (fun h ↦ hS_notB x hxS (h.symm ▸ hv))
          (fun h ↦ hI_notB w hwI (h.symm ▸ hv))
      have hσx : σ.val x = w := by
        rw [hσfix x hxy_ne (fun h ↦ hS_notI x hxS (Finset.mem_of_mem_erase h)), addPair_left]
      have hσw : σ.val w = x := by
        rw [hσfix w (fun h ↦ hS_notI y hyS (h.symm ▸ hwI)) (Finset.notMem_erase _ _), addPair_right]
      have hxz_ok : ∀ z ∈ I', G.Adj x z → p.rank x w ≤ p.rank x z := by
        intro z hzI hadj_xz
        by_cases hzw : z = w
        · subst z; exact le_rfl
        · by_contra hlt
          push_neg at hlt
          have hlt2 : p.rank x z < p.rank x (μ1.val x) := lt_trans hlt hlt_x
          have hμ1z : μ1.val z = y := by
            rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [hx] at hadj_xz hlt2; rw [hy]
              have := (h1stab b (Or.inl rfl) z hzI hadj_xz hlt2).1; simpa using this
            · rw [hx] at hadj_xz hlt2; rw [hy]
              have := (h1stab c (Or.inr rfl) z hzI hadj_xz hlt2).1; simpa [hbc.symm] using this
          exact hzw (μ1.val.injective (hμ1z.trans hμ1w.symm))
      refine ⟨σ, hσacc, fun i j hb ↦ ?_⟩
      by_cases hijB : i ∈ B ∨ j ∈ B
      · exact hnoB σ hσB i j hijB hb
      push_neg at hijB
      have hiSI : i = x ∨ i = y ∨ i ∈ I' := by
        rcases hpart i with h | h | h
        · exact absurd h hijB.1
        · rw [hSbc, Finset.mem_insert, Finset.mem_singleton] at h
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with rfl | rfl <;> simp
        · exact Or.inr (Or.inr h)
      have hjSI : j = x ∨ j = y ∨ j ∈ I' := by
        rcases hpart j with h | h | h
        · exact absurd h hijB.2
        · rw [hSbc, Finset.mem_insert, Finset.mem_singleton] at h
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with rfl | rfl <;> simp
        · exact Or.inr (Or.inr h)
      rcases hiSI with hi | hi | hiI <;> rcases hjSI with hj | hj | hjI
      · subst i j; exact G.loopless _ hb.1
      · subst i j; have := hb.2.2.1; rw [hσx] at this; omega
      · subst i; have := hxz_ok j hjI hb.1; have := hb.2.2.1; rw [hσx] at this; omega
      · subst i j; have := hb.2.2.2; rw [hσx] at this; omega
      · subst i j; exact G.loopless _ hb.1
      · subst i
        by_cases hjw : j = w
        · subst j
          exact not_blocking_of_rank_le_two p σ (by rw [hσw]; exact hwx_le2)
            ⟨hb.1.symm, fun h ↦ hb.2.1 (by have := σ.2 w; rw [h] at this; exact this),
              hb.2.2.2, hb.2.2.1⟩
        · have := hσbest j (Finset.mem_erase.2 ⟨hjw, hjI⟩) hb.1; have := hb.2.2.1; omega
      · subst j; have := hxz_ok i hiI hb.1.symm; have := hb.2.2.2; rw [hσx] at this; omega
      · subst j
        by_cases hiw : i = w
        · subst i
          exact not_blocking_of_rank_le_two p σ (by rw [hσw]; exact hwx_le2) hb
        · have := hσbest i (Finset.mem_erase.2 ⟨hiw, hiI⟩) hb.1.symm; have := hb.2.2.2; omega
      · exact hI_indep i hiI j hjI hb.1
    have hnb : ¬ ∀ i j, ¬ IsKBlockingPair G p.rank 2 ν i j := fun h ↦ hνok ⟨hνacc, h⟩
    push_neg at hnb
    obtain ⟨i, j, hb⟩ := hnb
    have hi_notB : i ∉ B := fun h ↦ hnoB ν hνB i j (Or.inl h) hb
    have hj_notB : j ∉ B := fun h ↦ hnoB ν hνB i j (Or.inr h) hb
    have hiSI : i = b ∨ i = c ∨ i ∈ I' := by
      rcases hpart i with h | h | h
      · exact absurd h hi_notB
      · rw [hSbc, Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp
      · exact Or.inr (Or.inr h)
    have hjSI : j = b ∨ j = c ∨ j ∈ I' := by
      rcases hpart j with h | h | h
      · exact absurd h hj_notB
      · rw [hSbc, Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp
      · exact Or.inr (Or.inr h)
    have hνb : ν.val b = c := addPair_left _ _ _ _ _
    have hνc : ν.val c = b := addPair_right _ _ _ _ _
    have hνI : ∀ z ∈ I', ν.val z = z := fun z hz ↦ by
      rw [addPair_of_ne μ0 b c _ _ (fun h ↦ hS_notI b hb_mem (h ▸ hz))
        (fun h ↦ hS_notI c hc_mem (h ▸ hz))]
      exact hμ0_fix z (hI_notB z hz)
    rcases hiSI with hi | hi | hiI <;> rcases hjSI with hj | hj | hjI
    · subst i j; exact absurd hb.1 (G.loopless _)
    · subst i j; exact absurd hνb hb.2.1
    · subst i
      exact hstep4 b c (Or.inl ⟨rfl, rfl⟩) j hjI hb.1
        (by have := hb.2.2.1; rwa [hνb] at this) (by have := hb.2.2.2; rwa [hνI j hjI] at this)
    · subst i j; exact absurd hνc hb.2.1
    · subst i j; exact absurd hb.1 (G.loopless _)
    · subst i
      exact hstep4 c b (Or.inr ⟨rfl, rfl⟩) j hjI hb.1
        (by have := hb.2.2.1; rwa [hνc] at this) (by have := hb.2.2.2; rwa [hνI j hjI] at this)
    · subst j
      exact hstep4 b c (Or.inl ⟨rfl, rfl⟩) i hiI hb.1.symm
        (by have := hb.2.2.2; rwa [hνb] at this) (by have := hb.2.2.1; rwa [hνI i hiI] at this)
    · subst j
      exact hstep4 c b (Or.inr ⟨rfl, rfl⟩) i hiI hb.1.symm
        (by have := hb.2.2.2; rwa [hνc] at this) (by have := hb.2.2.1; rwa [hνI i hiI] at this)
    · exact absurd hb.1 (hI_indep i hiI j hjI)

private theorem no_shared_top2 {α : Type*} [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {x y u : α} (hxy : x ≠ y) (hdeg : G.degree u ≤ 3)
    (hno_good : ∀ a b, G.Adj a b → ¬(p.rank a b ≤ 2 ∧ p.rank b a ≤ 2))
    (hxu : G.Adj x u) (hyu : G.Adj y u)
    (hrx : p.rank x u ≤ 2) (hry : p.rank y u ≤ 2) : False := by
  have hux1 := p.rank_pos u x hxu.symm
  have hux2 := p.rank_le u x hxu.symm
  have huy1 := p.rank_pos u y hyu.symm
  have huy2 := p.rank_le u y hyu.symm
  have hne : p.rank u x ≠ p.rank u y := fun h ↦ hxy (p.rank_inj u x y hxu.symm hyu.symm h)
  have hle : p.rank u x ≤ 2 ∨ p.rank u y ≤ 2 := by omega
  rcases hle with hx | hy
  · exact hno_good x u hxu ⟨hrx, hx⟩
  · exact hno_good y u hyu ⟨hry, hy⟩

private theorem subcase_2_2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {a b c : α} {I : Finset α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpart : ∀ v, v = a ∨ v = b ∨ v = c ∨ v ∈ I)
    (haI : a ∉ I) (hbI : b ∉ I) (hcI : c ∉ I)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v)
    (hI_deg : ∀ u ∈ I, G.degree u ≤ 3)
    (hno_good : ∀ x y, G.Adj x y → ¬(p.rank x y ≤ 2 ∧ p.rank y x ≤ 2))
    (hdeg_a : 2 ≤ G.degree a) (hdeg_b : 2 ≤ G.degree b) (hdeg_c : 2 ≤ G.degree c)
    (ha_noI : ∀ u ∈ I, G.Adj a u → 2 < p.rank a u)
    (hb_notc : G.Adj b c → 2 < p.rank b c) :
    ∃ μ : Matching α, IsKStable G p.rank 2 μ := by
  -- Step 1: a's top 2 neighbours must be b and c.
  obtain ⟨v1, hadj_a1, hr_a1⟩ := p.exists_rank_eq a (r := 1) (by omega) (by omega)
  obtain ⟨v2, hadj_a2, hr_a2⟩ := p.exists_rank_eq a (r := 2) (by omega) (by omega)
  have hv12 : v1 ≠ v2 := fun h ↦ by rw [h, hr_a2] at hr_a1; omega
  have hv1_bc : v1 = b ∨ v1 = c := by
    rcases hpart v1 with rfl | rfl | rfl | hI
    · exact absurd hadj_a1 (G.loopless _)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have := ha_noI v1 hI hadj_a1; omega
  have hv2_bc : v2 = b ∨ v2 = c := by
    rcases hpart v2 with rfl | rfl | rfl | hI
    · exact absurd hadj_a2 (G.loopless _)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have := ha_noI v2 hI hadj_a2; omega
  have hadj_ab : G.Adj a b ∧ p.rank a b ≤ 2 := by
    rcases hv1_bc with rfl | rfl <;> rcases hv2_bc with rfl | rfl
    · exact absurd rfl hv12
    · exact ⟨hadj_a1, by omega⟩
    · exact ⟨hadj_a2, by omega⟩
    · exact absurd rfl hv12
  have hadj_ac : G.Adj a c ∧ p.rank a c ≤ 2 := by
    rcases hv1_bc with rfl | rfl <;> rcases hv2_bc with rfl | rfl
    · exact absurd rfl hv12
    · exact ⟨hadj_a2, by omega⟩
    · exact ⟨hadj_a1, by omega⟩
    · exact absurd rfl hv12
  have hba_gt : 2 < p.rank b a := by
    by_contra h; exact hno_good a b hadj_ab.1 ⟨hadj_ab.2, by omega⟩
  have hca_gt : 2 < p.rank c a := by
    by_contra h; exact hno_good a c hadj_ac.1 ⟨hadj_ac.2, by omega⟩
  -- Step 2: b's top 2 neighbours u1, u2 both lie in I.
  obtain ⟨u1, hadj_b1, hr_b1⟩ := p.exists_rank_eq b (r := 1) (by omega) (by omega)
  obtain ⟨u2, hadj_b2, hr_b2⟩ := p.exists_rank_eq b (r := 2) (by omega) (by omega)
  have hu12 : u1 ≠ u2 := fun h ↦ by rw [h, hr_b2] at hr_b1; omega
  have hu1I : u1 ∈ I := by
    rcases hpart u1 with rfl | rfl | rfl | hI
    · omega
    · exact absurd hadj_b1 (G.loopless _)
    · have := hb_notc hadj_b1; omega
    · exact hI
  have hu2I : u2 ∈ I := by
    rcases hpart u2 with rfl | rfl | rfl | hI
    · omega
    · exact absurd hadj_b2 (G.loopless _)
    · have := hb_notc hadj_b2; omega
    · exact hI
  -- Step 3: c has a top-2 neighbour uc ∈ I.
  obtain ⟨w1, hadj_c1, hr_c1⟩ := p.exists_rank_eq c (r := 1) (by omega) (by omega)
  obtain ⟨w2, hadj_c2, hr_c2⟩ := p.exists_rank_eq c (r := 2) (by omega) (by omega)
  have hw12 : w1 ≠ w2 := fun h ↦ by rw [h, hr_c2] at hr_c1; omega
  obtain ⟨uc, hucI, hadj_cuc, hr_cuc⟩ : ∃ uc ∈ I, G.Adj c uc ∧ p.rank c uc ≤ 2 := by
    rcases hpart w1 with rfl | rfl | rfl | hI1
    · omega
    · rcases hpart w2 with rfl | rfl | rfl | hI2
      · omega
      · exact absurd rfl hw12
      · exact absurd hadj_c2 (G.loopless _)
      · exact ⟨w2, hI2, hadj_c2, by omega⟩
    · exact absurd hadj_c1 (G.loopless _)
    · exact ⟨w1, hI1, hadj_c1, by omega⟩
  have huc_ne1 : uc ≠ u1 := fun h ↦ by
    subst h
    exact no_shared_top2 p hbc (hI_deg uc hucI) hno_good hadj_b1 hadj_cuc (by omega) hr_cuc
  have huc_ne2 : uc ≠ u2 := fun h ↦ by
    subst h
    exact no_shared_top2 p hbc (hI_deg uc hucI) hno_good hadj_b2 hadj_cuc (by omega) hr_cuc
  -- Step 4: Label {u1, u2} = {vp, vq} with eff vq ≤ eff vp.
  let eff : α → ℕ := fun w ↦ if G.Adj a w then p.rank a w else G.degree a + 1
  obtain ⟨vp, vq, hvpI, hvqI, hvpq, hvp_uc, hvq_uc, hadj_bvp, hr_bvp, heff⟩ :
      ∃ vp vq, vp ∈ I ∧ vq ∈ I ∧ vp ≠ vq ∧ vp ≠ uc ∧ vq ≠ uc ∧
        G.Adj b vp ∧ p.rank b vp ≤ 2 ∧ eff vq ≤ eff vp := by
    by_cases hle : eff u2 ≤ eff u1
    · exact ⟨u1, u2, hu1I, hu2I, hu12, huc_ne1.symm, huc_ne2.symm, hadj_b1, by omega, hle⟩
    · exact ⟨u2, u1, hu2I, hu1I, hu12.symm, huc_ne2.symm, huc_ne1.symm, hadj_b2, by omega, by omega⟩
  have hvq_of_vp : G.Adj a vp → G.Adj a vq ∧ p.rank a vq < p.rank a vp := by
    intro hadj_avp
    have h1 : eff vp = p.rank a vp := if_pos hadj_avp
    have h2 : p.rank a vp ≤ G.degree a := p.rank_le a vp hadj_avp
    have hadj_avq : G.Adj a vq := by
      by_contra hno
      have h3 : eff vq = G.degree a + 1 := if_neg hno
      omega
    have h3 : eff vq = p.rank a vq := if_pos hadj_avq
    have hne : p.rank a vq ≠ p.rank a vp := fun h ↦ hvpq (p.rank_inj a vp vq hadj_avp hadj_avq h.symm)
    exact ⟨hadj_avq, by omega⟩
  -- Step 5: Match {b, vp}, {c, uc}, and a with its best neighbour in I \ {vp, uc}.
  let μb := addPair (emptyMatching α) b vp rfl rfl
  have hμb_acc : IsAcceptable G μb :=
    isAcceptable_addPair (emptyMatching α) (fun _ ↦ Or.inl rfl) b vp hadj_bvp rfl rfl
  have hμb_c : μb.val c = c :=
    addPair_of_ne (emptyMatching α) b vp rfl rfl hbc.symm (fun h ↦ hcI (h ▸ hvpI))
  have hμb_uc : μb.val uc = uc :=
    addPair_of_ne (emptyMatching α) b vp rfl rfl (fun h ↦ hbI (h ▸ hucI)) hvp_uc.symm
  let μbc := addPair μb c uc hμb_c hμb_uc
  have hμbc_acc : IsAcceptable G μbc :=
    isAcceptable_addPair μb hμb_acc c uc hadj_cuc hμb_c hμb_uc
  have hμbc_a : μbc.val a = a := by
    rw [addPair_of_ne μb c uc hμb_c hμb_uc hac (fun h ↦ haI (h ▸ hucI))]
    exact addPair_of_ne (emptyMatching α) b vp rfl rfl hab (fun h ↦ haI (h ▸ hvpI))
  let Ia : Finset α := (I.erase vp).erase uc
  have hμbc_Ia : ∀ z ∈ Ia, μbc.val z = z := fun z hz ↦ by
    have hz_uc : z ≠ uc := Finset.ne_of_mem_erase hz
    have hz' := Finset.mem_of_mem_erase hz
    have hz_vp : z ≠ vp := Finset.ne_of_mem_erase hz'
    have hzI : z ∈ I := Finset.mem_of_mem_erase hz'
    rw [addPair_of_ne μb c uc hμb_c hμb_uc (fun h ↦ hcI (h ▸ hzI)) hz_uc]
    exact addPair_of_ne (emptyMatching α) b vp rfl rfl (fun h ↦ hbI (h ▸ hzI)) hz_vp
  obtain ⟨μ, hμ_acc, hμ_other, _, hμ_best⟩ :=
    exists_matchBest p μbc hμbc_acc a Ia hμbc_a hμbc_Ia
  have hμb_val : μ.val b = vp := by
    rw [hμ_other b hab.symm (fun h ↦ hbI (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))]
    rw [addPair_of_ne μb c uc hμb_c hμb_uc hbc (fun h ↦ hbI (h ▸ hucI))]
    exact addPair_left (emptyMatching α) b vp rfl rfl
  have hμc_val : μ.val c = uc := by
    rw [hμ_other c hac.symm (fun h ↦ hcI (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))]
    exact addPair_left μb c uc hμb_c hμb_uc
  have ha_le : p.rank a (μ.val a) ≤ G.degree a + 1 := by
    rcases hμ_acc a with hself | hadj
    · rw [hself, p.rank_self]
    · have := p.rank_le a (μ.val a) hadj; omega
  have hvq_Ia : vq ∈ Ia :=
    Finset.mem_erase.mpr ⟨hvq_uc, Finset.mem_erase.mpr ⟨hvpq.symm, hvqI⟩⟩
  -- Step 6: Verify 2-stability of μ.
  refine ⟨μ, hμ_acc, fun i j hb ↦ ?_⟩
  have hno_b : i ≠ b ∧ j ≠ b := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; exact not_blocking_of_rank_le_two p μ (by rw [hμb_val]; exact hr_bvp) hb
    · subst h; exact not_blocking_of_rank_le_two p μ (by rw [hμb_val]; exact hr_bvp)
        ⟨hb.1.symm, fun heq ↦ hb.2.1 (by rw [← heq, μ.prop]), hb.2.2.2, hb.2.2.1⟩
  have hno_c : i ≠ c ∧ j ≠ c := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; exact not_blocking_of_rank_le_two p μ (by rw [hμc_val]; exact hr_cuc) hb
    · subst h; exact not_blocking_of_rank_le_two p μ (by rw [hμc_val]; exact hr_cuc)
        ⟨hb.1.symm, fun heq ↦ hb.2.1 (by rw [← heq, μ.prop]), hb.2.2.2, hb.2.2.1⟩
  have ha_block : ∀ w ∈ I, G.Adj a w → p.rank a w + 2 ≤ p.rank a (μ.val a) → False := by
    intro w hwI hadj_aw hgap
    by_cases hw_uc : w = uc
    · subst w
      let r := p.rank a uc + 1
      have hr1 : 1 ≤ r := by have := p.rank_pos a uc hadj_aw; omega
      have hr2 : r ≤ G.degree a := by omega
      obtain ⟨v, hadj_av, hr_av⟩ := p.exists_rank_eq a hr1 hr2
      have huc_gt2 : 2 < p.rank a uc := ha_noI uc hwI hadj_aw
      have hv_ne_b : v ≠ b := fun h ↦ by subst h; omega
      have hv_ne_c : v ≠ c := fun h ↦ by subst h; omega
      have hv_ne_a : v ≠ a := fun h ↦ G.loopless a (h ▸ hadj_av)
      have hv_ne_uc : v ≠ uc := fun h ↦ by subst h; omega
      have hvI : v ∈ I := by
        rcases hpart v with h | h | h | hI
        · exact absurd h hv_ne_a
        · exact absurd h hv_ne_b
        · exact absurd h hv_ne_c
        · exact hI
      by_cases hv_vp : v = vp
      · subst hv_vp
        obtain ⟨hadj_avq, hlt_q⟩ := hvq_of_vp hadj_av
        have hbest := hμ_best vq hvq_Ia hadj_avq
        omega
      · have hv_Ia : v ∈ Ia :=
          Finset.mem_erase.mpr ⟨hv_ne_uc, Finset.mem_erase.mpr ⟨hv_vp, hvI⟩⟩
        have hbest := hμ_best v hv_Ia hadj_av
        omega
    · by_cases hw_vp : w = vp
      · subst hw_vp
        obtain ⟨hadj_avq, hlt_q⟩ := hvq_of_vp hadj_aw
        have hbest := hμ_best vq hvq_Ia hadj_avq
        omega
      · have hw_Ia : w ∈ Ia :=
          Finset.mem_erase.mpr ⟨hw_uc, Finset.mem_erase.mpr ⟨hw_vp, hwI⟩⟩
        have hbest := hμ_best w hw_Ia hadj_aw
        omega
  rcases hpart i with rfl | rfl | rfl | hiI <;> rcases hpart j with rfl | rfl | rfl | hjI
  · exact G.loopless _ hb.1
  · exact hno_b.2 rfl
  · exact hno_c.2 rfl
  · exact ha_block j hjI hb.1 hb.2.2.1
  · exact hno_b.1 rfl
  · exact hno_b.1 rfl
  · exact hno_b.1 rfl
  · exact hno_b.1 rfl
  · exact hno_c.1 rfl
  · exact hno_c.1 rfl
  · exact hno_c.1 rfl
  · exact hno_c.1 rfl
  · exact ha_block i hiI hb.1.symm hb.2.2.2
  · exact hno_b.2 rfl
  · exact hno_c.2 rfl
  · exact hI_indep i hiI j hjI hb.1

private theorem subcase_2_2_sym {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {a b c : α} {I : Finset α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpart : ∀ v, v = a ∨ v = b ∨ v = c ∨ v ∈ I)
    (haI : a ∉ I) (hbI : b ∉ I) (hcI : c ∉ I)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v)
    (hI_deg : ∀ u ∈ I, G.degree u ≤ 3)
    (hno_good : ∀ x y, G.Adj x y → ¬(p.rank x y ≤ 2 ∧ p.rank y x ≤ 2))
    (hdeg_a : 2 ≤ G.degree a) (hdeg_b : 2 ≤ G.degree b) (hdeg_c : 2 ≤ G.degree c)
    (ha_noI : ∀ u ∈ I, G.Adj a u → 2 < p.rank a u) :
    ∃ μ : Matching α, IsKStable G p.rank 2 μ := by
  by_cases hbc_top : G.Adj b c → 2 < p.rank b c
  · exact subcase_2_2 p hab hac hbc hpart haI hbI hcI hI_indep hI_deg hno_good
      hdeg_a hdeg_b hdeg_c ha_noI hbc_top
  · push_neg at hbc_top
    have hcb_gt : G.Adj c b → 2 < p.rank c b := fun hcb ↦ by
      by_contra h; exact hno_good b c hbc_top.1 ⟨hbc_top.2, by omega⟩
    exact subcase_2_2 p hac hab hbc.symm
      (fun v ↦ by rcases hpart v with h | h | h | h <;> simp [h])
      haI hcI hbI hI_indep hI_deg hno_good hdeg_a hdeg_c hdeg_b ha_noI hcb_gt

end Helpers

/-- **Vertex cover at most 3 implies threshold at most 2.** If a finite simple graph `G` has a
vertex cover `S` with `|S| ≤ 3`, then every preference profile on `G` has a `2`-stable matching. -/
theorem graphBound_two_of_vertexCover_le_three {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) (hS_cover : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) (hS_card : S.card ≤ 3) :
    GraphBound G 2 := by
  classical
  intro p
  let I : Finset α := Finset.univ \ S
  have hSI : Disjoint S I := Finset.disjoint_sdiff
  have hpart_SI : ∀ v, v ∈ S ∨ v ∈ I := fun v ↦ by
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v := fun u hu v hv hadj ↦ by
    rcases hS_cover u v hadj with h | h
    · exact (Finset.mem_sdiff.mp hu).2 h
    · exact (Finset.mem_sdiff.mp hv).2 h
  have hI_deg : ∀ u ∈ I, G.degree u ≤ 3 := fun u hu ↦ by
    have hsub : G.neighborFinset u ⊆ S := fun v hv ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hS_cover u v hv with h | h
      · exact absurd h (Finset.mem_sdiff.mp hu).2
      · exact h
    calc G.degree u = (G.neighborFinset u).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ 3 := hS_card
  -- Base case: |S| ≤ 2.
  by_cases hle2 : S.card ≤ 2
  · exact exists_isKStable_two_of_cover_le_two p ∅ S I
      (fun v ↦ Or.inr (hpart_SI v)) (Finset.disjoint_empty_left S) (Finset.disjoint_empty_left I) hSI
      hI_indep hI_deg hle2 (emptyMatching α) (fun _ ↦ Or.inl rfl) (fun _ _ ↦ rfl)
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
  -- Now |S| = 3.
  have hcard3 : S.card = 3 := by omega
  -- Case 0: some x ∈ S has degree ≤ 1.
  by_cases hcase0 : ∃ x ∈ S, G.degree x ≤ 1
  · obtain ⟨x, hxS, hdegx⟩ := hcase0
    have hS'_card : (S.erase x).card ≤ 2 := by rw [Finset.card_erase_of_mem hxS]; omega
    exact exists_isKStable_two_of_cover_le_two p {x} (S.erase x) I
      (fun v ↦ by
        by_cases hv : v = x
        · exact Or.inl (Finset.mem_singleton.mpr hv)
        · rcases hpart_SI v with hS | hI
          · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hv, hS⟩))
          · exact Or.inr (Or.inr hI))
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x S))
      (Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hSI hxS))
      (hSI.mono_left (Finset.erase_subset x S))
      hI_indep hI_deg hS'_card (emptyMatching α) (fun _ ↦ Or.inl rfl)
      (fun _ _ ↦ rfl)
      (fun v hv ↦ by
        rw [Finset.mem_singleton.mp hv]; show p.rank x x ≤ 2; rw [p.rank_self]; omega)
  push_neg at hcase0
  -- Case 1: some edge {x, y} is good (rank_x(y) ≤ 2 and rank_y(x) ≤ 2).
  by_cases hcase1 : ∃ x y, G.Adj x y ∧ p.rank x y ≤ 2 ∧ p.rank y x ≤ 2
  · obtain ⟨x, y, hadj, hxy, hyx⟩ := hcase1
    let B : Finset α := {x, y}
    let S' : Finset α := S \ B
    let I' : Finset α := I \ B
    have hS'_card : S'.card ≤ 2 := by
      rcases hS_cover x y hadj with hxS | hyS
      · have hsub : S' ⊆ S.erase x := fun v hv ↦ by
          rw [Finset.mem_sdiff] at hv
          exact Finset.mem_erase.mpr ⟨fun h ↦ hv.2 (by simp [B, h]), hv.1⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hxS] at this; omega
      · have hsub : S' ⊆ S.erase y := fun v hv ↦ by
          rw [Finset.mem_sdiff] at hv
          exact Finset.mem_erase.mpr ⟨fun h ↦ hv.2 (by simp [B, h]), hv.1⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hyS] at this; omega
    let μ0 := addPair (emptyMatching α) x y rfl rfl
    have hμ0_acc : IsAcceptable G μ0 :=
      isAcceptable_addPair (emptyMatching α) (fun _ ↦ Or.inl rfl) x y hadj rfl rfl
    exact exists_isKStable_two_of_cover_le_two p B S' I'
      (fun v ↦ by
        by_cases hvB : v ∈ B
        · exact Or.inl hvB
        · rcases hpart_SI v with hS | hI
          · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hS, hvB⟩))
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hI, hvB⟩)))
      Finset.disjoint_sdiff Finset.disjoint_sdiff
      (hSI.mono Finset.sdiff_subset Finset.sdiff_subset)
      (fun u hu v hv ↦ hI_indep u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
      (fun u hu ↦ hI_deg u (Finset.mem_sdiff.mp hu).1)
      hS'_card μ0 hμ0_acc
      (fun v hvB ↦ by
        have hvx : v ≠ x := fun h ↦ hvB (by simp [B, h])
        have hvy : v ≠ y := fun h ↦ hvB (by simp [B, h])
        exact addPair_of_ne (emptyMatching α) x y rfl rfl hvx hvy)
      (fun v hvB ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton] at hvB
        rcases hvB with h | h
        · rw [h, addPair_left (emptyMatching α) x y rfl rfl]; exact hxy
        · rw [h, addPair_right (emptyMatching α) x y rfl rfl]; exact hyx)
  push_neg at hcase1
  have hno_good : ∀ x y, G.Adj x y → ¬(p.rank x y ≤ 2 ∧ p.rank y x ≤ 2) := fun x y hadj h ↦ by
    have := hcase1 x y hadj h.1; omega
  -- Case 2: write S = {a, b, c}.
  obtain ⟨a, b, c, hab, hac, hbc, hSabc⟩ := Finset.card_eq_three.mp hcard3
  have haS : a ∈ S := by simp [hSabc]
  have hbS : b ∈ S := by simp [hSabc]
  have hcS : c ∈ S := by simp [hSabc]
  have haI : a ∉ I := Finset.disjoint_left.mp hSI haS
  have hbI : b ∉ I := Finset.disjoint_left.mp hSI hbS
  have hcI : c ∉ I := Finset.disjoint_left.mp hSI hcS
  have hpart : ∀ v, v = a ∨ v = b ∨ v = c ∨ v ∈ I := fun v ↦ by
    rcases hpart_SI v with hS | hI
    · rw [hSabc] at hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> simp
    · exact Or.inr (Or.inr (Or.inr hI))
  have hdeg_a : 2 ≤ G.degree a := hcase0 a haS
  have hdeg_b : 2 ≤ G.degree b := hcase0 b hbS
  have hdeg_c : 2 ≤ G.degree c := hcase0 c hcS
  -- Subcase 2.1: every x ∈ S has a top-2 neighbour in I.
  by_cases hsub21 : ∀ x ∈ S, ∃ u ∈ I, G.Adj x u ∧ p.rank x u ≤ 2
  · obtain ⟨ua, huaI, hadj_a, hr_a⟩ := hsub21 a haS
    obtain ⟨ub, hubI, hadj_b, hr_b⟩ := hsub21 b hbS
    obtain ⟨uc, hucI, hadj_c, hr_c⟩ := hsub21 c hcS
    have huab : ua ≠ ub := fun h ↦ by
      subst h; exact no_shared_top2 p hab (hI_deg ua huaI) hno_good hadj_a hadj_b hr_a hr_b
    have huac : ua ≠ uc := fun h ↦ by
      subst h; exact no_shared_top2 p hac (hI_deg ua huaI) hno_good hadj_a hadj_c hr_a hr_c
    have hubc : ub ≠ uc := fun h ↦ by
      subst h; exact no_shared_top2 p hbc (hI_deg ub hubI) hno_good hadj_b hadj_c hr_b hr_c
    let μ1 := addPair (emptyMatching α) a ua rfl rfl
    have hμ1_acc : IsAcceptable G μ1 :=
      isAcceptable_addPair (emptyMatching α) (fun _ ↦ Or.inl rfl) a ua hadj_a rfl rfl
    have hμ1_b : μ1.val b = b :=
      addPair_of_ne (emptyMatching α) a ua rfl rfl hab.symm (fun h ↦ hbI (h ▸ huaI))
    have hμ1_ub : μ1.val ub = ub :=
      addPair_of_ne (emptyMatching α) a ua rfl rfl (fun h ↦ haI (h ▸ hubI)) huab.symm
    let μ2 := addPair μ1 b ub hμ1_b hμ1_ub
    have hμ2_acc : IsAcceptable G μ2 :=
      isAcceptable_addPair μ1 hμ1_acc b ub hadj_b hμ1_b hμ1_ub
    have hμ2_c : μ2.val c = c := by
      rw [addPair_of_ne μ1 b ub hμ1_b hμ1_ub hbc.symm (fun h ↦ hcI (h ▸ hubI))]
      exact addPair_of_ne (emptyMatching α) a ua rfl rfl hac.symm (fun h ↦ hcI (h ▸ huaI))
    have hμ2_uc : μ2.val uc = uc := by
      rw [addPair_of_ne μ1 b ub hμ1_b hμ1_ub (fun h ↦ hbI (h ▸ hucI)) hubc.symm]
      exact addPair_of_ne (emptyMatching α) a ua rfl rfl (fun h ↦ haI (h ▸ hucI)) huac.symm
    let μ := addPair μ2 c uc hμ2_c hμ2_uc
    have hμ_acc : IsAcceptable G μ :=
      isAcceptable_addPair μ2 hμ2_acc c uc hadj_c hμ2_c hμ2_uc
    have hμa : μ.val a = ua := by
      rw [addPair_of_ne μ2 c uc hμ2_c hμ2_uc hac (fun h ↦ haI (h ▸ hucI))]
      rw [addPair_of_ne μ1 b ub hμ1_b hμ1_ub hab (fun h ↦ haI (h ▸ hubI))]
      exact addPair_left (emptyMatching α) a ua rfl rfl
    have hμb : μ.val b = ub := by
      rw [addPair_of_ne μ2 c uc hμ2_c hμ2_uc hbc (fun h ↦ hbI (h ▸ hucI))]
      exact addPair_left μ1 b ub hμ1_b hμ1_ub
    have hμc : μ.val c = uc := addPair_left μ2 c uc hμ2_c hμ2_uc
    have hS_safe : ∀ v ∈ S, p.rank v (μ.val v) ≤ 2 := fun v hv ↦ by
      rw [hSabc] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · rwa [hμa]
      · rwa [hμb]
      · rwa [hμc]
    refine ⟨μ, hμ_acc, fun i j hb ↦ ?_⟩
    rcases hS_cover i j hb.1 with hi | hj
    · exact not_blocking_of_rank_le_two p μ (hS_safe i hi) hb
    · exact not_blocking_of_rank_le_two p μ (hS_safe j hj)
        ⟨hb.1.symm, fun heq ↦ hb.2.1 (by rw [← heq, μ.prop]), hb.2.2.2, hb.2.2.1⟩
  -- Subcase 2.2: some x ∈ S has no top-2 neighbour in I.
  push_neg at hsub21
  obtain ⟨x, hxS, hx_noI⟩ := hsub21
  rw [hSabc] at hxS; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
  rcases hxS with rfl | rfl | rfl
  · exact subcase_2_2_sym p hab hac hbc hpart haI hbI hcI hI_indep hI_deg hno_good
      hdeg_a hdeg_b hdeg_c hx_noI
  · exact subcase_2_2_sym p hab.symm hbc hac
      (fun v ↦ by rcases hpart v with h | h | h | h <;> simp [h])
      hbI haI hcI hI_indep hI_deg hno_good hdeg_b hdeg_a hdeg_c hx_noI
  · exact subcase_2_2_sym p hac.symm hbc.symm hab
      (fun v ↦ by rcases hpart v with h | h | h | h <;> simp [h])
      hcI haI hbI hI_indep hI_deg hno_good hdeg_c hdeg_a hdeg_b hx_noI

/-- A finite simple graph with a vertex cover of size at most `3` has stability threshold at most
`2`. -/
theorem graphThreshold_le_two_of_vertexCover_le_three {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) (hS_cover : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) (hS_card : S.card ≤ 3) :
    graphThreshold G ≤ 2 :=
  graphThreshold_le (by omega) (graphBound_two_of_vertexCover_le_three G S hS_cover hS_card)

end Roommates
