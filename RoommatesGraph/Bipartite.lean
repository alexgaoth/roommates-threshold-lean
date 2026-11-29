import RoommatesGraph.Defs

/-!
# Bipartite graphs have threshold 1 (Gale–Shapley)

Every bipartite simple graph admits a `1`-stable (ordinary stable) matching for every strict
preference profile, by the deferred-acceptance theorem of D. Gale and L. S. Shapley,
*College Admissions and the Stability of Marriage*, Amer. Math. Monthly 69 (1962), 9–15,
in the graph-acceptability setting of H. Abeledo and G. Isaak (1991).

We prove `Roommates.graphBound_one_of_bipartite` and `Roommates.graphThreshold_eq_one_of_bipartite`
by well-founded induction on the total number of unrejected proposals from one side of the
bipartition.
-/

namespace Roommates

section Bipartite

variable {α : Type*} [Fintype α]

open Classical in
/-- Given a remaining-neighbour map `avail` for the `col = false` side, `bestChoice p avail u`
returns `some v` where `v ∈ avail u` minimizes `p.rank u v`, or `none` if `avail u = ∅`. -/
private noncomputable def bestChoice {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (avail : α → Finset α) (u : α) : Option α :=
  if h : (avail u).Nonempty then
    some (Classical.choose (Finset.exists_min_image (avail u) (p.rank u) h))
  else none

private theorem bestChoice_mem {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (avail : α → Finset α) {u v : α}
    (hv : bestChoice p avail u = some v) : v ∈ avail u := by
  unfold bestChoice at hv
  split_ifs at hv with h
  injection hv with hv'
  rw [← hv']
  exact (Classical.choose_spec (Finset.exists_min_image (avail u) (p.rank u) h)).1

private theorem bestChoice_le {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (avail : α → Finset α) {u v w : α}
    (hv : bestChoice p avail u = some v) (hw : w ∈ avail u) :
    p.rank u v ≤ p.rank u w := by
  unfold bestChoice at hv
  split_ifs at hv with h
  injection hv with hv'
  rw [← hv']
  exact (Classical.choose_spec (Finset.exists_min_image (avail u) (p.rank u) h)).2 w hw

private theorem bestChoice_isSome_of_mem {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (avail : α → Finset α) {u w : α} (hw : w ∈ avail u) :
    ∃ v, bestChoice p avail u = some v := by
  have h : (avail u).Nonempty := ⟨w, hw⟩
  refine ⟨Classical.choose (Finset.exists_min_image (avail u) (p.rank u) h), ?_⟩
  unfold bestChoice
  simp [h]

private theorem bestChoice_congr {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {avail avail' : α → Finset α} {u : α}
    (h : avail u = avail' u) : bestChoice p avail u = bestChoice p avail' u := by
  unfold bestChoice
  simp [h]

/-- Deferred-acceptance loop: from any valid `avail` state satisfying the rejection invariant,
there exists a `1`-stable matching of `G` under `p`. -/
private theorem exists_one_stable_of_avail {G : SimpleGraph α} [DecidableRel G.Adj]
    (col : α → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v)
    (p : GraphProfile G) :
    ∀ n : ℕ, ∀ avail : α → Finset α,
      (∑ u ∈ Finset.univ.filter (fun x ↦ col x = false), (avail u).card) = n →
      (∀ u, col u = false → avail u ⊆ G.neighborFinset u) →
      (∀ u v, col u = false → G.Adj u v → v ∉ avail u →
        ∃ w, col w = false ∧ bestChoice p avail w = some v ∧ p.rank v w < p.rank v u) →
      ∃ μ : Matching α, IsKStable G p.rank 1 μ := by
  intro n
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro avail hsum hsub hinv
    by_cases hcoll : ∃ u₁ u₂ v,
        col u₁ = false ∧ col u₂ = false ∧ u₁ ≠ u₂ ∧
        bestChoice p avail u₁ = some v ∧ bestChoice p avail u₂ = some v
    · rcases hcoll with ⟨u₁, u₂, v, hc1, hc2, hne, hb1, hb2⟩
      have hv1 : v ∈ avail u₁ := bestChoice_mem p avail hb1
      have hv2 : v ∈ avail u₂ := bestChoice_mem p avail hb2
      have hadj1 : G.Adj u₁ v := (SimpleGraph.mem_neighborFinset G u₁ v).mp (hsub u₁ hc1 hv1)
      have hadj2 : G.Adj u₂ v := (SimpleGraph.mem_neighborFinset G u₂ v).mp (hsub u₂ hc2 hv2)
      have hrne : p.rank v u₁ ≠ p.rank v u₂ := fun h ↦
        hne (p.rank_inj v u₁ u₂ hadj1.symm hadj2.symm h)
      -- Pick the worse proposer `u` to reject and the better proposer `w` to keep.
      obtain ⟨w, u, hcw, hcu, hwu, hbw, hbu, hrlt⟩ :
          ∃ w u, col w = false ∧ col u = false ∧ w ≠ u ∧
            bestChoice p avail w = some v ∧ bestChoice p avail u = some v ∧
            p.rank v w < p.rank v u := by
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · exact ⟨u₁, u₂, hc1, hc2, hne, hb1, hb2, hlt⟩
        · exact ⟨u₂, u₁, hc2, hc1, hne.symm, hb2, hb1, hgt⟩
      let avail' : α → Finset α := Function.update avail u ((avail u).erase v)
      have hvu : v ∈ avail u := bestChoice_mem p avail hbu
      have hupd_ne : ∀ x, x ≠ u → avail' x = avail x := fun x hx ↦
        Function.update_of_ne hx _ avail
      have hupd_eq : avail' u = (avail u).erase v := Function.update_self u _ avail
      have hsum_lt : (∑ x ∈ Finset.univ.filter (fun x ↦ col x = false), (avail' x).card) < n := by
        rw [← hsum]
        let S := Finset.univ.filter (fun x ↦ col x = false)
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩
        have hsplit1 : (avail' u).card + ∑ x ∈ S.erase u, (avail' x).card =
            ∑ x ∈ S, (avail' x).card := Finset.add_sum_erase S (fun x ↦ (avail' x).card) huS
        have hsplit2 : (avail u).card + ∑ x ∈ S.erase u, (avail x).card =
            ∑ x ∈ S, (avail x).card := Finset.add_sum_erase S (fun x ↦ (avail x).card) huS
        have hrest : ∑ x ∈ S.erase u, (avail' x).card = ∑ x ∈ S.erase u, (avail x).card :=
          Finset.sum_congr rfl fun x hx ↦ by rw [hupd_ne x (Finset.ne_of_mem_erase hx)]
        have hlt_u : (avail' u).card < (avail u).card := by
          rw [hupd_eq]
          exact Finset.card_erase_lt_of_mem hvu
        change ∑ x ∈ S, (avail' x).card < ∑ x ∈ S, (avail x).card
        rw [← hsplit1, ← hsplit2, hrest]
        exact Nat.add_lt_add_right hlt_u _
      refine ih _ hsum_lt avail' rfl ?_ ?_
      · intro x hcx
        by_cases hxu : x = u
        · subst hxu
          rw [hupd_eq]
          exact (Finset.erase_subset v (avail x)).trans (hsub x hcx)
        · rw [hupd_ne x hxu]
          exact hsub x hcx
      · intro x y hcx hadj hnotmem
        have hbw' : bestChoice p avail' w = some v := by
          rw [bestChoice_congr p (hupd_ne w hwu)]
          exact hbw
        by_cases hxy : x = u ∧ y = v
        · rcases hxy with ⟨rfl, rfl⟩
          exact ⟨w, hcw, hbw', hrlt⟩
        · have hnotold : y ∉ avail x := by
            intro hmem
            by_cases hxu : x = u
            · subst hxu
              have hyv : y ≠ v := fun h ↦ hxy ⟨rfl, h⟩
              rw [hupd_eq] at hnotmem
              exact hnotmem (Finset.mem_erase.mpr ⟨hyv, hmem⟩)
            · rw [hupd_ne x hxu] at hnotmem
              exact hnotmem hmem
          obtain ⟨w₀, hcw₀, hbw₀, hr₀⟩ := hinv x y hcx hadj hnotold
          by_cases hw₀u : w₀ = u
          · subst hw₀u
            have hyv : y = v := by
              rw [hbu] at hbw₀
              exact Option.some.inj hbw₀.symm
            subst hyv
            exact ⟨w, hcw, hbw', lt_trans hrlt hr₀⟩
          · refine ⟨w₀, hcw₀, ?_, hr₀⟩
            rw [bestChoice_congr p (hupd_ne w₀ hw₀u)]
            exact hbw₀
    · -- No receiver has two distinct proposers: build the matching directly.
      push_neg at hcoll
      classical
      let f : α → α := fun x ↦
        if col x = false then
          match bestChoice p avail x with
          | some y => y
          | none => x
        else
          if h : ∃ u, col u = false ∧ bestChoice p avail u = some x then
            Classical.choose h
          else x
      have hf_false_some : ∀ u v, col u = false → bestChoice p avail u = some v → f u = v := by
        intro u v hcu hbu
        simp [f, hcu, hbu]
      have hf_false_none : ∀ u, col u = false → bestChoice p avail u = none → f u = u := by
        intro u hcu hbu
        simp [f, hcu, hbu]
      have hf_true_some : ∀ u v, col u = false → bestChoice p avail u = some v → f v = u := by
        intro u v hcu hbu
        have hvmem : v ∈ avail u := bestChoice_mem p avail hbu
        have hadj : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp (hsub u hcu hvmem)
        have hcv : col v ≠ false := by
          have := hcol u v hadj
          rw [hcu] at this
          exact this.symm
        have hex : ∃ u', col u' = false ∧ bestChoice p avail u' = some v := ⟨u, hcu, hbu⟩
        have hspec := Classical.choose_spec hex
        have heq : Classical.choose hex = u := by
          by_contra hne
          exact hcoll (Classical.choose hex) u v hspec.1 hcu hne hspec.2 hbu
        simp only [f, hcv, hex]
        exact heq
      have hfinv : Function.Involutive f := by
        intro x
        by_cases hcx : col x = false
        · cases hbx : bestChoice p avail x with
          | none =>
            rw [hf_false_none x hcx hbx, hf_false_none x hcx hbx]
          | some y =>
            rw [hf_false_some x y hcx hbx, hf_true_some x y hcx hbx]
        · by_cases hex : ∃ u, col u = false ∧ bestChoice p avail u = some x
          · rcases hex with ⟨u, hcu, hbu⟩
            rw [hf_true_some u x hcu hbu, hf_false_some u x hcu hbu]
          · have hfx : f x = x := by simp [f, hcx, hex]
            rw [hfx, hfx]
      let μ : Matching α := ⟨Equiv.ofBijective f hfinv.bijective, hfinv⟩
      have hμ_apply : ∀ x, μ.val x = f x := fun _ ↦ rfl
      have hacc : IsAcceptable G μ := by
        intro x
        rw [hμ_apply]
        by_cases hcx : col x = false
        · cases hbx : bestChoice p avail x with
          | none =>
            left
            exact hf_false_none x hcx hbx
          | some y =>
            right
            rw [hf_false_some x y hcx hbx]
            exact (SimpleGraph.mem_neighborFinset G x y).mp
              (hsub x hcx (bestChoice_mem p avail hbx))
        · by_cases hex : ∃ u, col u = false ∧ bestChoice p avail u = some x
          · rcases hex with ⟨u, hcu, hbu⟩
            right
            rw [hf_true_some u x hcu hbu]
            exact ((SimpleGraph.mem_neighborFinset G u x).mp
              (hsub u hcu (bestChoice_mem p avail hbu))).symm
          · left
            simp [f, hcx, hex]
      -- Verify 1-stability.
      have hblk_aux : ∀ u v, col u = false → ¬IsKBlockingPair G p.rank 1 μ u v := by
        intro u v hcu hb
        rcases hb with ⟨hadj, _, hu_gain, hv_gain⟩
        by_cases hvm : v ∈ avail u
        · obtain ⟨y, hby⟩ := bestChoice_isSome_of_mem p avail hvm
          have hμu : μ.val u = y := by
            rw [hμ_apply]
            exact hf_false_some u y hcu hby
          have hle := bestChoice_le p avail hby hvm
          rw [hμu] at hu_gain
          omega
        · obtain ⟨w, hcw, hbw, hrlt⟩ := hinv u v hcu hadj hvm
          have hμv : μ.val v = w := by
            rw [hμ_apply]
            exact hf_true_some w v hcw hbw
          rw [hμv] at hv_gain
          omega
      refine ⟨μ, hacc, fun i j hb ↦ ?_⟩
      have hci_ne_j := hcol i j hb.1
      cases hci : col i
      · exact hblk_aux i j hci hb
      · have hcj : col j = false := by
          cases h : col j
          · rfl
          · rw [hci, h] at hci_ne_j
            exact absurd rfl hci_ne_j
        exact hblk_aux j i hcj ⟨hb.1.symm, fun h ↦ hb.2.1 (by
          have := μ.2 j
          rw [h] at this
          exact this), hb.2.2.2, hb.2.2.1⟩

/-- **Gale–Shapley theorem on bipartite acceptability graphs.** If `G` admits a proper
`2`-coloring `col : α → Bool`, then every strict preference profile on `G` admits a `1`-stable
matching (`GraphBound G 1`). -/
theorem graphBound_one_of_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    (col : α → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    GraphBound G 1 := by
  intro p
  let avail0 : α → Finset α := fun u ↦ G.neighborFinset u
  refine exists_one_stable_of_avail col hcol p
    (∑ u ∈ Finset.univ.filter (fun x ↦ col x = false), (avail0 u).card) avail0 rfl ?_ ?_
  · intro u _
    exact Finset.Subset.refl _
  · intro u v _ hadj hnotmem
    exact absurd ((SimpleGraph.mem_neighborFinset G u v).mpr hadj) hnotmem

/-- Every bipartite graph `G` has stability threshold `graphThreshold G = 1`. -/
theorem graphThreshold_eq_one_of_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    (col : α → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    graphThreshold G = 1 := by
  have hle : graphThreshold G ≤ 1 :=
    graphThreshold_le (by omega) (graphBound_one_of_bipartite col hcol)
  have hpos : 0 < graphThreshold G := (graphThreshold_spec G).1
  omega

end Bipartite

end Roommates
