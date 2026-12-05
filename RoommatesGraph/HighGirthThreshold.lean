import RoommatesGraph.Defs
import RoommatesGraph.Upper
import RoommatesGraph.Bipartite
import RoommatesGraph.Mono
import RoommatesGraph.Transport
import RoommatesGraph.RelaxedOrientation
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring

/-!
# Odd-Cycle Obstructions, High-Girth Regular Extremals, and Infinitude of Minimal Forbidden Subgraphs (Theorem 45)

This module establishes five structural results for the graph stability threshold `K(G)`:
1. **General Odd-Cycle (`C_{2s+1}`) Relaxed Obstruction & Pad-Matching Hakimi-Cut Theorem**
   (`not_isKStable_of_oddCycle_relaxed`, `not_graphBound_of_oddCycle_pad_matching_cut`,
   `graphThreshold_ge_of_oddCycle_pad_matching_cut`): generalizes Relaxed Lemma O (Theorem 43.0)
   from triangles (`Fin 3`) to arbitrary odd cycles `C_{2s+1}` (`s ≥ 1`) with arbitrary party
   chords and arbitrary extra non-pad vertices.
2. **Explicit Triangle-Free `2k`-Regular Extremal Family on `10k - 5` Vertices**
   (`exists_connected_triangleFree_regular_threshold_eq`,
   `exists_connected_triangleFree_attains_degreeThreshold`): for every `k ≥ 1`, a connected,
   triangle-free, `2k`-regular graph on `Fin (10 * k - 5)` achieving `K(G) = k + 1`, and full
   attainment of `degreeThreshold Δ` by connected triangle-free graphs for every `Δ : ℕ`.
3. **Universal `Z_2^E` Girth-Doubling Lift**
   (`exists_connected_regular_bipartite_matching_of_girth_ge`): iterated edge-flip covering graphs
   preserve exact degrees, bipartiteness, and perfect matchings while doubling extended girth,
   yielding finite connected `d`-regular bipartite graphs with a perfect matching and `egirth ≥ g`
   for all `d ≥ 1` and `g : ℕ`.
4. **Arbitrary-Girth Full Degree-Threshold Attainment on `3`-Colorable `2k`-Regular Graphs**
   (`exists_connected_regular_highGirth_threeColorable_threshold_eq`,
   `exists_connected_highGirth_threeColorable_attains_degreeThreshold`): for every `k ≥ 1` and
   `g ≥ 3`, a finite connected, `3`-colorable, `2k`-regular graph with `egirth ≥ g`, `girth ≥ g`,
   and `K(G) = k + 1` (and full attainment of `degreeThreshold Δ` for every `Δ ≥ 2, g ≥ 3`).
5. **Minimal Forbidden Subgraphs of Arbitrary Girth & Non-Existence of Finite Characterizations**
   (`exists_minimal_forbidden_subgraph_girth_ge`, `no_finite_forbidden_subgraph_characterization`,
   `no_finite_forbidden_induced_subgraph_characterization`): for every `k ≥ 1` and `g ≥ 3`, there
   exists a connected, `3`-colorable, edge- and vertex-minimal forbidden subgraph `H` for
   `GraphBound · k` with `egirth ≥ g`, `girth ≥ g`, `Δ(H) ≤ 2k`, and `K(H) = k + 1`; hence
   `{G : K(G) ≤ k}` admits neither a finite forbidden-subgraph characterization nor a finite
   forbidden-induced-subgraph characterization.
-/

namespace Roommates

/-- Local degree upper bound helper (avoids circular import with `RoommatesGraph.Main`). -/
private lemma hg_graphThreshold_le_of_degree {α : Type*} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {Δ : ℕ} (h : ∀ v, G.degree v ≤ Δ) :
    graphThreshold G ≤ (Δ + 2) / 2 := by
  refine graphThreshold_le (by omega) fun p ↦ ?_
  refine exists_isKStable_of_rank_self_le G p.rank _ p.rank_pos fun i ↦ ?_
  have h1 := p.rank_self i
  have h2 := h i
  omega

/-- Local upper bound `degreeThreshold Δ ≤ (Δ + 2) / 2` (avoids circular import with `Main`). -/
private lemma hg_degreeThreshold_le (Δ : ℕ) : degreeThreshold Δ ≤ (Δ + 2) / 2 := by
  refine degreeThreshold_le (by omega) fun α _ G _ p hΔ ↦
    exists_isKStable_of_rank_self_le G p.rank ((Δ + 2) / 2)
      (fun _ _ h ↦ p.rank_pos _ _ h) fun v ↦ ?_
  have h1 := p.rank_self v
  have h2 := hΔ v
  omega

section OddCycleRelaxed

variable {α : Type*} [Fintype α]

/-- Cyclic successor on `Fin (2 * s + 1)`. -/
private def cycNext {s : ℕ} (r : Fin (2 * s + 1)) : Fin (2 * s + 1) :=
  ⟨(r.val + 1) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor on `Fin (2 * s + 1)`. -/
private def cycPrev {s : ℕ} (r : Fin (2 * s + 1)) : Fin (2 * s + 1) :=
  ⟨(r.val + 2 * s) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩

private lemma cycNext_cycPrev {s : ℕ} (r : Fin (2 * s + 1)) : cycNext (cycPrev r) = r := by
  ext
  simp only [cycNext, cycPrev]
  have hr := r.isLt
  by_cases h0 : r.val = 0
  · simp [h0]
  · have h1 : (r.val + 2 * s) % (2 * s + 1) = r.val - 1 := by
      have : r.val + 2 * s = (r.val - 1) + (2 * s + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : r.val - 1 + 1 = r.val := by omega
    rw [this, Nat.mod_eq_of_lt hr]

private lemma cycPrev_cycNext {s : ℕ} (r : Fin (2 * s + 1)) : cycPrev (cycNext r) = r := by
  ext
  simp only [cycNext, cycPrev]
  have hr := r.isLt
  by_cases hlast : r.val = 2 * s
  · have h1 : (2 * s + 1) % (2 * s + 1) = 0 := Nat.mod_self _
    simp [hlast, h1]
  · have h1 : (r.val + 1) % (2 * s + 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : r.val + 1 + 2 * s = r.val + (2 * s + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma cycPrev_injective {s : ℕ} : Function.Injective (@cycPrev s) := by
  intro r₁ r₂ h
  have := congrArg cycNext h
  rwa [cycNext_cycPrev, cycNext_cycPrev] at this

private lemma cycNext_ne_self {s : ℕ} (hs : 1 ≤ s) (r : Fin (2 * s + 1)) : cycNext r ≠ r := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext] at hv
  have hr := r.isLt
  by_cases hlast : r.val = 2 * s
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma cycPrev_ne_self {s : ℕ} (hs : 1 ≤ s) (r : Fin (2 * s + 1)) : cycPrev r ≠ r := by
  intro h
  have := congrArg cycNext h
  rw [cycNext_cycPrev] at this
  exact cycNext_ne_self hs r this.symm

private lemma cycNext_ne_cycPrev {s : ℕ} (hs : 1 ≤ s) (r : Fin (2 * s + 1)) : cycNext r ≠ cycPrev r := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext, cycPrev] at hv
  have hr := r.isLt
  have h1 : (r.val + 1) % (2 * s + 1) = if r.val = 2 * s then 0 else r.val + 1 := by
    split_ifs with hl
    · rw [hl, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have h2 : (r.val + 2 * s) % (2 * s + 1) = if r.val = 0 then 2 * s else r.val - 1 := by
    split_ifs with h0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · have : r.val + 2 * s = (r.val - 1) + (2 * s + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at hv
  split_ifs at hv <;> omega

/-- A fixed-point-free involution on a finite set has even cardinality. -/
private lemma even_card_of_fpf_invol {β : Type*} [DecidableEq β] (S : Finset β) (f : β → β)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hfpf : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hE : S.Nonempty
    · obtain ⟨x, hx⟩ := hE
      have hfx : f x ∈ S := hmem x hx
      have hne : f x ≠ x := hfpf x hx
      let S' : Finset β := (S.erase x).erase (f x)
      have hcard : S.card = S'.card + 2 := by
        have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx'
        have h2 := Finset.card_erase_add_one hx
        omega
      have hev' : Even S'.card := by
        refine ih S'.card (by omega) S' ?_ ?_ ?_ rfl
        · intro y hy
          have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          refine Finset.mem_erase.mpr ⟨fun h ↦ hy2 ?_, Finset.mem_erase.mpr ⟨fun h ↦ hy1 ?_, hmem y hyS⟩⟩
          · have := congrArg f h; rw [hinv y hyS, hinv x hx] at this; exact this
          · have := congrArg f h; rw [hinv y hyS] at this; exact this
        · intro y hy
          exact hinv y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        · intro y hy
          exact hfpf y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      rw [← hn, hcard]
      exact hev'.add even_two
    · rw [← hn, Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty]
      exact ⟨0, rfl⟩

/-- **General Odd-Cycle (`C_{2s+1}`) Relaxed Obstruction Lemma.**
Generalizes `not_isKStable_of_party_relaxed` from triangles (`Fin 3`) to arbitrary odd cycles
`C_{2s+1}` (`s ≥ 1`), allowing chords among party vertices (ranked `≥ rank (b r) (b (cycPrev r)) + k`),
pad donations to party vertices, and arbitrary extra non-pad vertices outside `b` (ranked `> k` by pads). -/
private theorem not_isKStable_of_oddCycle_relaxed_aux (G : SimpleGraph α) (rank : α → α → ℕ)
    {s : ℕ} (hs : 1 ≤ s) (k : ℕ)
    (b : Fin (2 * s + 1) → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (hbb : ∀ r, G.Adj (b r) (b (cycNext r)))
    (hb1 : ∀ r, rank (b r) (b (cycNext r)) + k ≤ rank (b r) (b (cycPrev r)))
    (hb2 : ∀ r, rank (b r) (b (cycPrev r)) + k ≤ rank (b r) (b r))
    (hb_chord : ∀ r t, G.Adj (b r) (b t) → t ≠ cycNext r → t ≠ cycPrev r →
      rank (b r) (b (cycPrev r)) + k ≤ rank (b r) (b t))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ t, y = b t) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < rank x x)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → rank x y ≤ k →
      (pad y ∧ k < rank y x) ∨ (∃ r, y = b r ∧ rank (b r) (b (cycPrev r)) + k ≤ rank (b r) x))
    (μ : Matching α) : ¬ IsKStable G rank k μ := by
  classical
  rintro ⟨hacc, hnb⟩
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.property
  have hbb_prev : ∀ r, G.Adj (b r) (b (cycPrev r)) := fun r ↦ by
    have := (hbb (cycPrev r)).symm
    rwa [cycNext_cycPrev] at this
  let W : Finset α := Finset.univ.filter fun x ↦ pad x ∧ μ.val x ≠ mate x
  let H : Finset α := W.filter fun x ↦ rank x (μ.val x) ≤ k
  let HP : Finset α := H.filter fun x ↦ pad (μ.val x)
  let Bbad : Finset (Fin (2 * s + 1)) := Finset.univ.filter fun r ↦ μ.val (b r) ∈ H
  let Bgood : Finset (Fin (2 * s + 1)) := Finset.univ.filter fun r ↦ pad (μ.val (b r)) ∧ μ.val (b r) ∉ H
  let Bself : Finset (Fin (2 * s + 1)) := Finset.univ.filter fun r ↦ μ.val (b r) = b r
  let Bint : Finset (Fin (2 * s + 1)) := Finset.univ.filter fun r ↦ ∃ t, t ≠ r ∧ μ.val (b r) = b t
  have hHW : H ⊆ W := Finset.filter_subset _ _
  have hHPH : HP ⊆ H := Finset.filter_subset _ _
  -- (a) `W.card ≤ 2 * H.card`.
  have ha : ∀ x ∈ W, mate x ∈ W := by
    intro x hx
    obtain ⟨hp, hne⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hpm, hmm, -, -⟩ := hm x hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm, fun h ↦ hne ?_⟩
    rw [hmm] at h
    have h' : μ.val (μ.val (mate x)) = μ.val x := by rw [h]
    rw [hinv] at h'; exact h'.symm
  have hbk : ∀ x ∈ W, x ∈ H ∨ mate x ∈ H := by
    intro x hx
    by_contra hcon; push_neg at hcon
    obtain ⟨hxH, hmH⟩ := hcon
    have hmx := ha x hx
    obtain ⟨hp, hne⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hpm, hmm, hadj, hr1⟩ := hm x hp
    obtain ⟨-, -, -, hr2⟩ := hm (mate x) hpm
    rw [hmm] at hr2
    have h1 : k < rank x (μ.val x) := by
      by_contra h; exact hxH (Finset.mem_filter.mpr ⟨hx, not_lt.mp h⟩)
    have h2 : k < rank (mate x) (μ.val (mate x)) := by
      by_contra h; exact hmH (Finset.mem_filter.mpr ⟨hmx, not_lt.mp h⟩)
    exact hnb x (mate x) ⟨hadj, hne, by omega, by omega⟩
  have hcard1 : W.card ≤ 2 * H.card := by
    have hsub : W ⊆ H ∪ H.image mate := by
      intro x hx
      rcases hbk x hx with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨mate x, h, (hm x (Finset.mem_filter.mp hx).2.1).2.1⟩)
    calc W.card ≤ (H ∪ H.image mate).card := Finset.card_le_card hsub
      _ ≤ H.card + (H.image mate).card := Finset.card_union_le _ _
      _ ≤ H.card + H.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * H.card := by omega
  -- Helper: every `x ∈ H` satisfies `hlow x (μ x)`.
  have hH_low : ∀ x ∈ H,
      (pad (μ.val x) ∧ k < rank (μ.val x) x) ∨
      (∃ r, μ.val x = b r ∧ rank (b r) (b (cycPrev r)) + k ≤ rank (b r) x) := by
    intro x hx
    obtain ⟨hxW, hrk⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp, hne⟩ := (Finset.mem_filter.mp hxW).2
    have hadj : G.Adj x (μ.val x) := by
      rcases hacc x with h | h
      · have := hself x hp; rw [h] at hrk; omega
      · exact h
    exact hlow x (μ.val x) hp hadj hne hrk
  -- (b) `H.card = HP.card + Bbad.card`.
  have hH_eq : H.card = HP.card + Bbad.card := by
    let HB : Finset α := H.filter fun x ↦ ¬ pad (μ.val x)
    have hpart : H.card = HP.card + HB.card := (Finset.filter_card_add_filter_neg_card_eq_card _).symm
    have hbij : Bbad.card = HB.card := by
      refine Finset.card_bij (fun r _ ↦ μ.val (b r)) ?_ ?_ ?_
      · intro r hr
        have hxH : μ.val (b r) ∈ H := (Finset.mem_filter.mp hr).2
        refine Finset.mem_filter.mpr ⟨hxH, ?_⟩
        rw [hinv]
        intro hp; exact hpb (b r) r hp rfl
      · intro r₁ _ r₂ _ heq
        exact hb (μ.val.injective heq)
      · intro x hx
        obtain ⟨hxH, hnp⟩ := Finset.mem_filter.mp hx
        rcases hH_low x hxH with ⟨hp, _⟩ | ⟨r, hxr, _⟩
        · exact absurd hp hnp
        · refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [← hxr, hinv]; exact hxH
          · dsimp only; rw [← hxr, hinv]
    omega
  -- (c) For `x ∈ HP`, `μ x ∈ W \ H`.
  have hHP_map : ∀ x ∈ HP, μ.val x ∈ W ∧ μ.val x ∉ H := by
    intro x hx
    obtain ⟨hxH, hpm⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxW, _⟩ := Finset.mem_filter.mp hxH
    obtain ⟨hpx, hne⟩ := (Finset.mem_filter.mp hxW).2
    rcases hH_low x hxH with ⟨_, hgt⟩ | ⟨r, hxr, _⟩
    · have hmuW : μ.val x ∈ W := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm, fun h ↦ hne ?_⟩
        rw [hinv] at h
        have := congrArg mate h
        rw [(hm (μ.val x) hpm).2.1] at this
        exact this.symm
      refine ⟨hmuW, fun hH ↦ ?_⟩
      have hle := (Finset.mem_filter.mp hH).2
      rw [hinv] at hle; omega
    · exact absurd (hxr ▸ hpm) (fun h ↦ hpb (b r) r h rfl)
  -- (d) Key predecessor map: for every `r ∈ Bbad ∪ Bself`, `cycPrev r ∈ Bgood`.
  have hpred : ∀ r ∈ Bbad ∪ Bself, cycPrev r ∈ Bgood := by
    intro r hr
    have hwant : rank (b r) (b (cycPrev r)) + k ≤ rank (b r) (μ.val (b r)) := by
      rcases Finset.mem_union.mp hr with hbad | hslf
      · have hxH : μ.val (b r) ∈ H := (Finset.mem_filter.mp hbad).2
        rcases hH_low (μ.val (b r)) hxH with ⟨hp, _⟩ | ⟨r', hr', hle⟩
        · rw [hinv] at hp; exact absurd hp (fun h ↦ hpb (b r) r h rfl)
        · rw [hinv] at hr'
          have hrr : r = r' := hb hr'
          subst hrr; exact hle
      · rw [(Finset.mem_filter.mp hslf).2]; exact hb2 r
    have hne_prev : μ.val (b (cycPrev r)) ≠ b r := by
      intro heq
      have hrev : μ.val (b r) = b (cycPrev r) := by
        have := congrArg μ.val heq; rw [hinv] at this; exact this.symm
      rcases Finset.mem_union.mp hr with hbad | hslf
      · have hp : pad (μ.val (b r)) := (Finset.mem_filter.mp (hHW (Finset.mem_filter.mp hbad).2)).2.1
        rw [hrev] at hp
        exact hpb (b (cycPrev r)) (cycPrev r) hp rfl
      · have heq2 : b r = b (cycPrev r) := by rw [← (Finset.mem_filter.mp hslf).2, hrev]
        exact (cycPrev_ne_self hs r).symm (hb heq2)
    have hlt_prev : rank (b (cycPrev r)) (μ.val (b (cycPrev r))) <
        rank (b (cycPrev r)) (b r) + k := by
      by_contra hge
      push_neg at hge
      exact hnb (b (cycPrev r)) (b r) ⟨(hbb_prev r).symm, hne_prev, hge, hwant⟩
    have hb1_p := hb1 (cycPrev r)
    have hb2_p := hb2 (cycPrev r)
    rw [cycNext_cycPrev] at hb1_p
    -- Rule out `μ (b (cycPrev r)) = b t` for any `t`.
    have hnot_b : ∀ t, μ.val (b (cycPrev r)) ≠ b t := by
      intro t ht
      by_cases ht1 : t = cycPrev r
      · subst ht1; rw [ht] at hlt_prev; omega
      · by_cases ht2 : t = r
        · subst ht2; exact hne_prev ht
        · by_cases ht3 : t = cycPrev (cycPrev r)
          · subst ht3; rw [ht] at hlt_prev; omega
          · have hadj_bt : G.Adj (b (cycPrev r)) (b t) := by
              rcases hacc (b (cycPrev r)) with h | h
              · exact absurd (hb (ht.symm.trans h)) ht1
              · rwa [ht] at h
            have hch := hb_chord (cycPrev r) t hadj_bt
              (by rwa [cycNext_cycPrev]) ht3
            rw [ht] at hlt_prev; omega
    -- Hence `pad (μ (b (cycPrev r)))` and `μ (b (cycPrev r)) ∉ H`.
    have hpad_prev : pad (μ.val (b (cycPrev r))) := by
      rcases hacc (b (cycPrev r)) with h | h
      · exact absurd h (hnot_b (cycPrev r))
      · rcases hbn (cycPrev r) _ h with ⟨t, ht⟩ | hp
        · exact absurd ht (hnot_b t)
        · exact hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpad_prev, fun hH ↦ ?_⟩
    rcases hH_low (μ.val (b (cycPrev r))) hH with ⟨hp, _⟩ | ⟨r', hr', hle⟩
    · rw [hinv] at hp; exact hpb (b (cycPrev r)) (cycPrev r) hp rfl
    · rw [hinv] at hr'
      have hrr : cycPrev r = r' := hb hr'
      subst hrr; omega
  -- (e) Parity gives `Bbad.card + 1 ≤ Bgood.card`.
  have hBbad_lt : Bbad.card + 1 ≤ Bgood.card := by
    have hd_bs : Disjoint Bbad Bself := by
      rw [Finset.disjoint_left]
      intro r hbad hslf
      have hp : pad (μ.val (b r)) := (Finset.mem_filter.mp (hHW (Finset.mem_filter.mp hbad).2)).2.1
      rw [(Finset.mem_filter.mp hslf).2] at hp
      exact hpb (b r) r hp rfl
    have hle_good : Bbad.card + Bself.card ≤ Bgood.card := by
      have hsub : (Bbad ∪ Bself).image cycPrev ⊆ Bgood := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
        exact hpred r hr
      calc Bbad.card + Bself.card
          = (Bbad ∪ Bself).card := (Finset.card_union_of_disjoint hd_bs).symm
        _ = ((Bbad ∪ Bself).image cycPrev).card :=
            (Finset.card_image_of_injective _ cycPrev_injective).symm
        _ ≤ Bgood.card := Finset.card_le_card hsub
    -- Partition of `Fin (2 * s + 1)` into `Bbad ⊔ Bself ⊔ Bgood ⊔ Bint`.
    have hd_bg : Disjoint (Bbad ∪ Bself) Bgood := by
      rw [Finset.disjoint_left]
      intro r hr hg
      rcases Finset.mem_union.mp hr with hbad | hslf
      · exact (Finset.mem_filter.mp hg).2.2 (Finset.mem_filter.mp hbad).2
      · have hp : pad (μ.val (b r)) := (Finset.mem_filter.mp hg).2.1
        rw [(Finset.mem_filter.mp hslf).2] at hp
        exact hpb (b r) r hp rfl
    have hd_int : Disjoint (Bbad ∪ Bself ∪ Bgood) Bint := by
      rw [Finset.disjoint_left]
      intro r hr hint
      obtain ⟨t, htr, hrt⟩ := (Finset.mem_filter.mp hint).2
      rcases Finset.mem_union.mp hr with hbs | hg
      · rcases Finset.mem_union.mp hbs with hbad | hslf
        · have hp : pad (μ.val (b r)) := (Finset.mem_filter.mp (hHW (Finset.mem_filter.mp hbad).2)).2.1
          rw [hrt] at hp; exact hpb (b t) t hp rfl
        · exact htr (hb (hrt.symm.trans (Finset.mem_filter.mp hslf).2))
      · have hp : pad (μ.val (b r)) := (Finset.mem_filter.mp hg).2.1
        rw [hrt] at hp; exact hpb (b t) t hp rfl
    have huniv : Bbad ∪ Bself ∪ Bgood ∪ Bint = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hH : μ.val (b r) ∈ H
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩)))
      · rcases hacc (b r) with h | h
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        · rcases hbn r _ h with ⟨t, ht⟩ | hp
          · by_cases htr : t = r
            · subst htr
              exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)))
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htr, ht⟩)
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hH⟩))
    have hsum : Bbad.card + Bself.card + Bgood.card + Bint.card = 2 * s + 1 := by
      have htot : (Bbad ∪ Bself ∪ Bgood ∪ Bint).card = 2 * s + 1 := by
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hd_int, Finset.card_union_of_disjoint hd_bg,
          Finset.card_union_of_disjoint hd_bs] at htot
      exact htot
    -- `Bint.card` is even via the matching involution.
    have hBint_even : Even Bint.card := by
      let σ : Fin (2 * s + 1) → Fin (2 * s + 1) := fun r ↦
        if h : ∃ t, μ.val (b r) = b t then Classical.choose h else r
      refine even_card_of_fpf_invol Bint σ ?_ ?_ ?_
      · intro r hr
        obtain ⟨t, htr, hrt⟩ := (Finset.mem_filter.mp hr).2
        have hex : ∃ t', μ.val (b r) = b t' := ⟨t, hrt⟩
        have hσ : σ r = t := by
          simp only [σ, dif_pos hex]
          exact hb ((Classical.choose_spec hex).symm.trans hrt)
        rw [hσ]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, htr.symm, ?_⟩
        rw [← hrt, hinv]
      · intro r hr
        obtain ⟨t, _, hrt⟩ := (Finset.mem_filter.mp hr).2
        have hex1 : ∃ t', μ.val (b r) = b t' := ⟨t, hrt⟩
        have hσ1 : σ r = t := by
          simp only [σ, dif_pos hex1]
          exact hb ((Classical.choose_spec hex1).symm.trans hrt)
        have htr' : μ.val (b t) = b r := by rw [← hrt, hinv]
        have hex2 : ∃ t', μ.val (b t) = b t' := ⟨r, htr'⟩
        rw [hσ1]
        simp only [σ, dif_pos hex2]
        exact hb ((Classical.choose_spec hex2).symm.trans htr')
      · intro r hr
        obtain ⟨t, htr, hrt⟩ := (Finset.mem_filter.mp hr).2
        have hex : ∃ t', μ.val (b r) = b t' := ⟨t, hrt⟩
        have hσ : σ r = t := by
          simp only [σ, dif_pos hex]
          exact hb ((Classical.choose_spec hex).symm.trans hrt)
        rw [hσ]; exact htr
    rcases hBint_even with ⟨m, hm_eq⟩
    omega
  -- (f) `H`, `HP.image μ`, and `Bgood.image (fun r ↦ μ (b r))` are pairwise disjoint subsets of `W`.
  let I₁ : Finset α := HP.image fun x ↦ μ.val x
  let I₂ : Finset α := Bgood.image fun r ↦ μ.val (b r)
  have hI₁_sub : I₁ ⊆ W := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (hHP_map x hx).1
  have hI₂_sub : I₂ ⊆ W := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    have hp : pad (μ.val (b r)) := (Finset.mem_filter.mp hr).2.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, fun h ↦ ?_⟩
    have hm1 := (hm _ hp).1
    rw [← h, hinv] at hm1
    exact hpb (b r) r hm1 rfl
  have hd_HI₁ : Disjoint H I₁ := by
    rw [Finset.disjoint_left]
    intro y hyH hyI₁
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyI₁
    exact (hHP_map x hx).2 hyH
  have hd_HI₂ : Disjoint H I₂ := by
    rw [Finset.disjoint_left]
    intro y hyH hyI₂
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hyI₂
    exact (Finset.mem_filter.mp hr).2.2 hyH
  have hd_I₁I₂ : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨r, _, hreq⟩ := Finset.mem_image.mp hy2
    have hxb : x = b r := μ.val.injective hreq.symm
    exact hpb x r (Finset.mem_filter.mp (hHW (hHPH hx))).2.1 hxb
  have hcard2 : H.card + HP.card + Bgood.card ≤ W.card := by
    have hsub : H ∪ I₁ ∪ I₂ ⊆ W :=
      Finset.union_subset (Finset.union_subset hHW hI₁_sub) hI₂_sub
    have h1 : (H ∪ I₁ ∪ I₂).card = H.card + I₁.card + I₂.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_HI₂, hd_I₁I₂⟩),
        Finset.card_union_of_disjoint hd_HI₁]
    have h2 : I₁.card = HP.card := Finset.card_image_of_injective HP μ.val.injective
    have h3 : I₂.card = Bgood.card := Finset.card_image_of_injective Bgood (μ.val.injective.comp hb)
    have hle := Finset.card_le_card hsub
    omega
  omega

private lemma cycNext_eq_add_one {s : ℕ} (r : Fin (2 * s + 1)) : cycNext r = r + 1 := by
  ext
  simp only [cycNext, Fin.val_add, Fin.val_one']
  by_cases hs : s = 0
  · subst hs; fin_cases r; rfl
  · rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * s + 1)]

private lemma cycPrev_eq_sub_one {s : ℕ} (r : Fin (2 * s + 1)) : cycPrev r = r - 1 := by
  apply eq_sub_of_add_eq
  rw [← cycNext_eq_add_one, cycNext_cycPrev]

private lemma fin_odd_add1_ne_sub1 {s : ℕ} (hs : 1 ≤ s) (r : Fin (2 * s + 1)) :
    r + 1 ≠ r - 1 := by
  rw [← cycNext_eq_add_one, ← cycPrev_eq_sub_one]
  exact cycNext_ne_cycPrev hs r

/-- **General Odd-Cycle (`C_{2s+1}`) Relaxed Obstruction Lemma.**
Generalizes `not_isKStable_of_party_relaxed` from triangles (`Fin 3`) to arbitrary odd cycles
`C_{2s+1}` (`s ≥ 1`), allowing chords among party vertices (ranked `≥ rank (b r) (b (r - 1)) + k`),
pad donations to party vertices, and arbitrary extra non-pad vertices outside `b` (ranked `> k` by pads). -/
theorem not_isKStable_of_oddCycle_relaxed (G : SimpleGraph α) (rank : α → α → ℕ)
    {s : ℕ} (hs : 1 ≤ s) (k : ℕ)
    (b : Fin (2 * s + 1) → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, rank (b r) (b (r + 1)) + k ≤ rank (b r) (b (r - 1)))
    (hb2 : ∀ r, rank (b r) (b (r - 1)) + k ≤ rank (b r) (b r))
    (hb_chord : ∀ r t, G.Adj (b r) (b t) → t ≠ r + 1 → t ≠ r - 1 →
      rank (b r) (b (r - 1)) + k ≤ rank (b r) (b t))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ t, y = b t) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < rank x x)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → rank x y ≤ k →
      (pad y ∧ k < rank y x) ∨ (∃ r, y = b r ∧ rank (b r) (b (r - 1)) + k ≤ rank (b r) x))
    (μ : Matching α) : ¬ IsKStable G rank k μ := by
  refine not_isKStable_of_oddCycle_relaxed_aux G rank hs k b hb pad mate
    (fun r ↦ by rw [cycNext_eq_add_one]; exact hbb r)
    (fun r ↦ by rw [cycNext_eq_add_one, cycPrev_eq_sub_one]; exact hb1 r)
    (fun r ↦ by rw [cycPrev_eq_sub_one]; exact hb2 r)
    (fun r t hadj h1 h2 ↦ by
      rw [cycPrev_eq_sub_one]
      exact hb_chord r t hadj (by rwa [← cycNext_eq_add_one]) (by rwa [← cycPrev_eq_sub_one]))
    hbn hpb hm hself
    (fun x y hp hadj hne hrk ↦ by
      rcases hlow x y hp hadj hne hrk with h | ⟨r, rfl, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, rfl, by rw [cycPrev_eq_sub_one]; exact hle⟩)
    μ

omit [Fintype α] in
private lemma exists_fiveBlock_ranking_hg [DecidableEq α] {N B₁ B₂ B₃ B₄ B₅ : Finset α}
    (h12 : Disjoint B₁ B₂) (h13 : Disjoint B₁ B₃) (h14 : Disjoint B₁ B₄) (h15 : Disjoint B₁ B₅)
    (h23 : Disjoint B₂ B₃) (h24 : Disjoint B₂ B₄) (h25 : Disjoint B₂ B₅)
    (h34 : Disjoint B₃ B₄) (h35 : Disjoint B₃ B₅) (h45 : Disjoint B₄ B₅)
    (hun : B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ = N) :
    ∃ r : α → ℕ,
      (∀ x ∈ N, 1 ≤ r x ∧ r x ≤ N.card) ∧
      (∀ x ∉ N, r x = N.card + 1) ∧
      (∀ x ∈ N, ∀ y ∈ N, r x = r y → x = y) ∧
      (∀ x ∈ B₁, 1 ≤ r x ∧ r x ≤ B₁.card) ∧
      (∀ x ∈ B₂, B₁.card + 1 ≤ r x ∧ r x ≤ B₁.card + B₂.card) ∧
      (∀ x ∈ B₃, B₁.card + B₂.card + 1 ≤ r x ∧ r x ≤ B₁.card + B₂.card + B₃.card) ∧
      (∀ x ∈ B₄, B₁.card + B₂.card + B₃.card + 1 ≤ r x ∧
                 r x ≤ B₁.card + B₂.card + B₃.card + B₄.card) ∧
      (∀ x ∈ B₅, B₁.card + B₂.card + B₃.card + B₄.card + 1 ≤ r x ∧ r x ≤ N.card) := by
  classical
  let e₁ : B₁ ≃ Fin B₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₁)
  let e₂ : B₂ ≃ Fin B₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₂)
  let e₃ : B₃ ≃ Fin B₃.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₃)
  let e₄ : B₄ ≃ Fin B₄.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₄)
  let e₅ : B₅ ≃ Fin B₅.card := Fintype.equivFinOfCardEq (Fintype.card_coe B₅)
  have hcard : B₁.card + B₂.card + B₃.card + B₄.card + B₅.card = N.card := by
    rw [← hun,
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨h15, h25⟩, h35⟩, h45⟩),
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]
  let r : α → ℕ := fun x ↦
    if h1 : x ∈ B₁ then (e₁ ⟨x, h1⟩).val + 1
    else if h2 : x ∈ B₂ then B₁.card + (e₂ ⟨x, h2⟩).val + 1
    else if h3 : x ∈ B₃ then B₁.card + B₂.card + (e₃ ⟨x, h3⟩).val + 1
    else if h4 : x ∈ B₄ then B₁.card + B₂.card + B₃.card + (e₄ ⟨x, h4⟩).val + 1
    else if h5 : x ∈ B₅ then B₁.card + B₂.card + B₃.card + B₄.card + (e₅ ⟨x, h5⟩).val + 1
    else N.card + 1
  have hr1 : ∀ x ∈ B₁, 1 ≤ r x ∧ r x ≤ B₁.card := fun x hx ↦ by
    simp only [r, dif_pos hx]; have := (e₁ ⟨x, hx⟩).isLt; omega
  have hr2 : ∀ x ∈ B₂, B₁.card + 1 ≤ r x ∧ r x ≤ B₁.card + B₂.card := fun x hx ↦ by
    have h1 : x ∉ B₁ := Finset.disjoint_right.mp h12 hx
    simp only [r, dif_neg h1, dif_pos hx]; have := (e₂ ⟨x, hx⟩).isLt; omega
  have hr3 : ∀ x ∈ B₃, B₁.card + B₂.card + 1 ≤ r x ∧ r x ≤ B₁.card + B₂.card + B₃.card := fun x hx ↦ by
    have h1 : x ∉ B₁ := Finset.disjoint_right.mp h13 hx
    have h2 : x ∉ B₂ := Finset.disjoint_right.mp h23 hx
    simp only [r, dif_neg h1, dif_neg h2, dif_pos hx]; have := (e₃ ⟨x, hx⟩).isLt; omega
  have hr4 : ∀ x ∈ B₄, B₁.card + B₂.card + B₃.card + 1 ≤ r x ∧
      r x ≤ B₁.card + B₂.card + B₃.card + B₄.card := fun x hx ↦ by
    have h1 : x ∉ B₁ := Finset.disjoint_right.mp h14 hx
    have h2 : x ∉ B₂ := Finset.disjoint_right.mp h24 hx
    have h3 : x ∉ B₃ := Finset.disjoint_right.mp h34 hx
    simp only [r, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos hx]; have := (e₄ ⟨x, hx⟩).isLt; omega
  have hr5 : ∀ x ∈ B₅, B₁.card + B₂.card + B₃.card + B₄.card + 1 ≤ r x ∧ r x ≤ N.card := fun x hx ↦ by
    have h1 : x ∉ B₁ := Finset.disjoint_right.mp h15 hx
    have h2 : x ∉ B₂ := Finset.disjoint_right.mp h25 hx
    have h3 : x ∉ B₃ := Finset.disjoint_right.mp h35 hx
    have h4 : x ∉ B₄ := Finset.disjoint_right.mp h45 hx
    simp only [r, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos hx]
    have := (e₅ ⟨x, hx⟩).isLt; omega
  refine ⟨r, ?_, ?_, ?_, hr1, hr2, hr3, hr4, hr5⟩
  · intro x hx; rw [← hun] at hx; simp only [Finset.mem_union] at hx
    rcases hx with (((h | h) | h) | h) | h
    · have := hr1 x h; omega
    · have := hr2 x h; omega
    · have := hr3 x h; omega
    · have := hr4 x h; omega
    · have := hr5 x h; omega
  · intro x hx; rw [← hun] at hx; simp only [Finset.mem_union, not_or] at hx
    rcases hx with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    simp only [r, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5]
  · intro x hx y hy hxy; rw [← hun] at hx hy; simp only [Finset.mem_union] at hx hy
    rcases hx with (((hx1 | hx2) | hx3) | hx4) | hx5 <;>
    rcases hy with (((hy1 | hy2) | hy3) | hy4) | hy5
    · simp only [r, dif_pos hx1, dif_pos hy1] at hxy
      have hv : (e₁ ⟨x, hx1⟩).val = (e₁ ⟨y, hy1⟩).val := by omega
      exact congrArg Subtype.val (e₁.injective (Fin.ext hv))
    · have := hr1 x hx1; have := hr2 y hy2; omega
    · have := hr1 x hx1; have := hr3 y hy3; omega
    · have := hr1 x hx1; have := hr4 y hy4; omega
    · have := hr1 x hx1; have := hr5 y hy5; omega
    · have := hr2 x hx2; have := hr1 y hy1; omega
    · have h1x := Finset.disjoint_right.mp h12 hx2; have h1y := Finset.disjoint_right.mp h12 hy2
      simp only [r, dif_neg h1x, dif_pos hx2, dif_neg h1y, dif_pos hy2] at hxy
      have hv : (e₂ ⟨x, hx2⟩).val = (e₂ ⟨y, hy2⟩).val := by omega
      exact congrArg Subtype.val (e₂.injective (Fin.ext hv))
    · have := hr2 x hx2; have := hr3 y hy3; omega
    · have := hr2 x hx2; have := hr4 y hy4; omega
    · have := hr2 x hx2; have := hr5 y hy5; omega
    · have := hr3 x hx3; have := hr1 y hy1; omega
    · have := hr3 x hx3; have := hr2 y hy2; omega
    · have h1x := Finset.disjoint_right.mp h13 hx3; have h2x := Finset.disjoint_right.mp h23 hx3
      have h1y := Finset.disjoint_right.mp h13 hy3; have h2y := Finset.disjoint_right.mp h23 hy3
      simp only [r, dif_neg h1x, dif_neg h2x, dif_pos hx3, dif_neg h1y, dif_neg h2y, dif_pos hy3] at hxy
      have hv : (e₃ ⟨x, hx3⟩).val = (e₃ ⟨y, hy3⟩).val := by omega
      exact congrArg Subtype.val (e₃.injective (Fin.ext hv))
    · have := hr3 x hx3; have := hr4 y hy4; omega
    · have := hr3 x hx3; have := hr5 y hy5; omega
    · have := hr4 x hx4; have := hr1 y hy1; omega
    · have := hr4 x hx4; have := hr2 y hy2; omega
    · have := hr4 x hx4; have := hr3 y hy3; omega
    · have h1x := Finset.disjoint_right.mp h14 hx4; have h2x := Finset.disjoint_right.mp h24 hx4
      have h3x := Finset.disjoint_right.mp h34 hx4
      have h1y := Finset.disjoint_right.mp h14 hy4; have h2y := Finset.disjoint_right.mp h24 hy4
      have h3y := Finset.disjoint_right.mp h34 hy4
      simp only [r, dif_neg h1x, dif_neg h2x, dif_neg h3x, dif_pos hx4,
        dif_neg h1y, dif_neg h2y, dif_neg h3y, dif_pos hy4] at hxy
      have hv : (e₄ ⟨x, hx4⟩).val = (e₄ ⟨y, hy4⟩).val := by omega
      exact congrArg Subtype.val (e₄.injective (Fin.ext hv))
    · have := hr4 x hx4; have := hr5 y hy5; omega
    · have := hr5 x hx5; have := hr1 y hy1; omega
    · have := hr5 x hx5; have := hr2 y hy2; omega
    · have := hr5 x hx5; have := hr3 y hy3; omega
    · have := hr5 x hx5; have := hr4 y hy4; omega
    · have h1x := Finset.disjoint_right.mp h15 hx5; have h2x := Finset.disjoint_right.mp h25 hx5
      have h3x := Finset.disjoint_right.mp h35 hx5; have h4x := Finset.disjoint_right.mp h45 hx5
      have h1y := Finset.disjoint_right.mp h15 hy5; have h2y := Finset.disjoint_right.mp h25 hy5
      have h3y := Finset.disjoint_right.mp h35 hy5; have h4y := Finset.disjoint_right.mp h45 hy5
      simp only [r, dif_neg h1x, dif_neg h2x, dif_neg h3x, dif_neg h4x, dif_pos hx5,
        dif_neg h1y, dif_neg h2y, dif_neg h3y, dif_neg h4y, dif_pos hy5] at hxy
      have hv : (e₅ ⟨x, hx5⟩).val = (e₅ ⟨y, hy5⟩).val := by omega
      exact congrArg Subtype.val (e₅.injective (Fin.ext hv))

/-- **Odd-Cycle (`C_{2s+1}`) Relaxed Pad-Matching Hakimi-Cut Theorem.**
Generalizes `not_graphBound_of_triangle_pad_matching_cut` from triangles (`Fin 3`) to arbitrary odd
cycles `b : Fin (2 * s + 1) → α` (`s ≥ 1`) with arbitrary party chords. Each party vertex `b r`
has `padDeg r` pad neighbors (at least `2 * k - 2`), giving donation capacity
`padDeg r - (2 * k - 2)`; any chords among party vertices are ranked `≥ 2 * k + 1`. -/
theorem not_graphBound_of_oddCycle_pad_matching_cut [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (b : Fin (2 * s + 1) → α) (hb_inj : Function.Injective b)
    (hb_adj : ∀ r : Fin (2 * s + 1), G.Adj (b r) (b (r + 1)))
    (hb_padDeg : ∀ r : Fin (2 * s + 1),
      2 * k - 2 ≤ (Finset.univ.filter fun x ↦ (∀ t, x ≠ b t) ∧ G.Adj (b r) x).card)
    (mate : α → α)
    (hm_pad : ∀ x, (∀ r, x ≠ b r) → ∀ r, mate x ≠ b r)
    (hm_inv : ∀ x, (∀ r, x ≠ b r) → mate (mate x) = x)
    (hm_adj : ∀ x, (∀ r, x ≠ b r) → G.Adj x (mate x))
    (hcut : ∀ S : Finset α, (∀ x ∈ S, ∀ r : Fin (2 * s + 1), x ≠ b r) →
      S.card * (k - 1) ≤
        touchEdges
          { Adj := fun x y ↦ (∀ r, x ≠ b r) ∧ (∀ r, y ≠ b r) ∧ G.Adj x y ∧ y ≠ mate x
            symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
              ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
            loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj } S +
        ∑ r : Fin (2 * s + 1),
          min ((Finset.univ.filter fun x ↦ (∀ t, x ≠ b t) ∧ G.Adj (b r) x).card - (2 * k - 2))
              (S.filter fun x ↦ G.Adj (b r) x).card) :
    ¬ GraphBound G k := by
  classical
  have hb_adj_prev : ∀ r : Fin (2 * s + 1), G.Adj (b r) (b (r - 1)) := fun r ↦ by
    have := (hb_adj (r - 1)).symm; rwa [sub_add_cancel] at this
  let isPad : α → Prop := fun x ↦ ∀ r : Fin (2 * s + 1), x ≠ b r
  let H : SimpleGraph α :=
    { Adj := fun x y ↦ isPad x ∧ isPad y ∧ G.Adj x y ∧ y ≠ mate x
      symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
        ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
      loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj }
  let cap : Fin (2 * s + 1) → ℕ :=
    fun r ↦ (Finset.univ.filter fun x ↦ isPad x ∧ G.Adj (b r) x).card - (2 * k - 2)
  let canDonate : Fin (2 * s + 1) → α → Prop := fun r x ↦ isPad x ∧ G.Adj (b r) x
  let tgt : α → ℕ := fun x ↦ if isPad x then k - 1 else 0
  have hcut_all : ∀ S : Finset α,
      ∑ x ∈ S, tgt x ≤ touchEdges H S +
        ∑ r : Fin (2 * s + 1), min (cap r) (S.filter fun x ↦ canDonate r x).card := by
    intro S
    let S' : Finset α := S.filter isPad
    have hsum_eq : ∑ x ∈ S, tgt x = S'.card * (k - 1) := by
      have : ∑ x ∈ S, tgt x = ∑ x ∈ S', (k - 1) := (Finset.sum_filter isPad (fun _ ↦ k - 1)).symm
      rw [this, Finset.sum_const, smul_eq_mul]
    have htouch_mono : touchEdges H S' ≤ touchEdges H S := by
      unfold touchEdges
      refine Finset.card_le_card fun e he ↦ ?_
      rw [Finset.mem_filter] at he ⊢
      obtain ⟨heE, v, hvS', hve⟩ := he
      exact ⟨heE, v, (Finset.mem_filter.mp hvS').1, hve⟩
    have hfilt_eq : ∀ r : Fin (2 * s + 1),
        (S'.filter fun x ↦ G.Adj (b r) x) = (S.filter fun x ↦ canDonate r x) := by
      intro r; ext x; simp [S', canDonate, and_assoc]
    have hcS' := hcut S' (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    rw [hsum_eq]
    calc S'.card * (k - 1)
        ≤ touchEdges H S' +
            ∑ r : Fin (2 * s + 1), min (cap r) (S'.filter fun x ↦ G.Adj (b r) x).card := hcS'
      _ ≤ touchEdges H S +
            ∑ r : Fin (2 * s + 1), min (cap r) (S.filter fun x ↦ canDonate r x).card := by
          refine Nat.add_le_add htouch_mono (Finset.sum_le_sum fun r _ ↦ ?_)
          rw [hfilt_eq r]
  obtain ⟨dir, don, hdir_adj, hdir_asym, _, hdon_can, hdon_cap, hsup⟩ :=
    exists_relaxed_orientation_of_cut H cap canDonate tgt hcut_all
  have hrank_ex : ∀ u : α, ∃ r : α → ℕ,
      (∀ w, G.Adj u w → 1 ≤ r w ∧ r w ≤ G.degree u) ∧
      (∀ w, ¬ G.Adj u w → r w = G.degree u + 1) ∧
      (∀ w₁ w₂, G.Adj u w₁ → G.Adj u w₂ → r w₁ = r w₂ → w₁ = w₂) ∧
      (∀ q : Fin (2 * s + 1), u = b q →
        r (b (q + 1)) = 1 ∧ r (b (q - 1)) = k + 1 ∧ 2 * k ≤ G.degree (b q) ∧
        (∀ x, don q x = true → 2 * k + 1 ≤ r x) ∧
        (∀ t, G.Adj (b q) (b t) → t ≠ q + 1 → t ≠ q - 1 → 2 * k + 1 ≤ r (b t))) ∧
      (isPad u →
        r (mate u) = 1 ∧ k < G.degree u + 1 ∧
        ∀ w, G.Adj u w → w ≠ mate u → r w ≤ k →
          dir u w = true ∨ ∃ q : Fin (2 * s + 1), w = b q ∧ don q u = true) := by
    intro u
    by_cases hpu : isPad u
    · let outsH : Finset α := Finset.univ.filter fun w ↦ dir u w = true
      let outsB : Finset α := (Finset.univ.filter fun q : Fin (2 * s + 1) ↦ don q u = true).image b
      have hdisj_HB : Disjoint outsH outsB := by
        rw [Finset.disjoint_left]; intro w h1 h2
        have hpw : isPad w := (hdir_adj u w (Finset.mem_filter.mp h1).2).2.1
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2
        exact hpw q rfl
      let outs : Finset α := outsH ∪ outsB
      have houts_card : k - 1 ≤ outs.card := by
        have h1 : k - 1 ≤ (Finset.univ.filter fun y ↦ dir u y = true).card +
            (Finset.univ.filter fun q : Fin (2 * s + 1) ↦ don q u = true).card := by
          have hs' := hsup u; simp only [tgt, if_pos hpu] at hs'; exact hs'
        rw [Finset.card_union_of_disjoint hdisj_HB, Finset.card_image_of_injective _ hb_inj]
        exact h1
      obtain ⟨B₂, hB₂_sub, hB₂_card⟩ := Finset.exists_subset_card_eq houts_card
      let N := G.neighborFinset u
      let B₁ : Finset α := {mate u}
      have hB₁_sub : B₁ ⊆ N := by
        intro w hw; rw [Finset.mem_singleton.mp hw]
        exact (SimpleGraph.mem_neighborFinset G u _).mpr (hm_adj u hpu)
      have hB₂_subN : B₂ ⊆ N := by
        intro w hw; have hwm := hB₂_sub hw; rw [Finset.mem_union] at hwm
        rcases hwm with h1 | h2
        · exact (SimpleGraph.mem_neighborFinset G u w).mpr
            (hdir_adj u w (Finset.mem_filter.mp h1).2).2.2.1
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
          exact (SimpleGraph.mem_neighborFinset G u _).mpr
            (hdon_can q u (Finset.mem_filter.mp hq).2).2.symm
      have h12 : Disjoint B₁ B₂ := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rw [Finset.mem_singleton.mp hw1] at hw2
        have hwm := hB₂_sub hw2; rw [Finset.mem_union] at hwm
        rcases hwm with h1 | h2
        · exact (hdir_adj u (mate u) (Finset.mem_filter.mp h1).2).2.2.2 rfl
        · obtain ⟨q, _, hqeq⟩ := Finset.mem_image.mp h2
          exact hm_pad u hpu q hqeq.symm
      let B₅ : Finset α := N \ (B₁ ∪ B₂)
      have hun : B₁ ∪ B₂ ∪ ∅ ∪ ∅ ∪ B₅ = N := by
        simp only [B₅, Finset.union_empty]
        exact Finset.union_sdiff_of_subset (Finset.union_subset hB₁_sub hB₂_subN)
      obtain ⟨r, hr_mem, hr_nmem, hr_inj, hb1, _, _, _, hb5⟩ :=
        exists_fiveBlock_ranking_hg h12 (Finset.disjoint_empty_right _)
          (Finset.disjoint_empty_right _)
          (Finset.disjoint_sdiff.mono_left Finset.subset_union_left)
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
          (Finset.disjoint_sdiff.mono_left Finset.subset_union_right)
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _)
          (Finset.disjoint_empty_left _) hun
      have hNcard : N.card = G.degree u := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := u)
      have hdeg_ge : k ≤ G.degree u := by
        rw [← hNcard]
        have hle := Finset.card_le_card (Finset.union_subset hB₁_sub hB₂_subN)
        rw [Finset.card_union_of_disjoint h12, Finset.card_singleton, hB₂_card] at hle; omega
      refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; rw [← hNcard]; exact hr_mem w ((SimpleGraph.mem_neighborFinset G u w).mpr hw)
      · intro w hw; rw [← hNcard]
        exact hr_nmem w (fun h ↦ hw ((SimpleGraph.mem_neighborFinset G u w).mp h))
      · intro w₁ w₂ h1 h2 heq
        exact hr_inj w₁ ((SimpleGraph.mem_neighborFinset G u w₁).mpr h1)
          w₂ ((SimpleGraph.mem_neighborFinset G u w₂).mpr h2) heq
      · intro q hq; exact absurd hq (hpu q)
      · intro _
        refine ⟨?_, by omega, ?_⟩
        · have := hb1 (mate u) (Finset.mem_singleton_self _)
          simp only [B₁, Finset.card_singleton] at this; omega
        · intro w hadj hne hle
          have hwN : w ∈ N := (SimpleGraph.mem_neighborFinset G u w).mpr hadj
          by_cases hwB₂ : w ∈ B₂
          · have hwm := hB₂_sub hwB₂; rw [Finset.mem_union] at hwm
            rcases hwm with h1 | h2
            · left; exact (Finset.mem_filter.mp h1).2
            · right; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
              exact ⟨q, rfl, (Finset.mem_filter.mp hq).2⟩
          · exfalso
            have hwB₅ : w ∈ B₅ := by
              simp only [B₅, Finset.mem_sdiff, Finset.mem_union, B₁, Finset.mem_singleton]
              exact ⟨hwN, fun h ↦ h.elim hne hwB₂⟩
            have := hb5 w hwB₅
            simp only [B₁, Finset.card_singleton, hB₂_card, Finset.card_empty] at this; omega
    · have hexq : ∃ q₀ : Fin (2 * s + 1), u = b q₀ := by
        by_contra hno; push_neg at hno; exact hpu hno
      obtain ⟨q₀, rfl⟩ := hexq
      let N := G.neighborFinset (b q₀)
      let B₁ : Finset α := {b (q₀ + 1)}
      let B₃ : Finset α := {b (q₀ - 1)}
      let PadN : Finset α := Finset.univ.filter fun x ↦ isPad x ∧ G.Adj (b q₀) x
      let DonN : Finset α := Finset.univ.filter fun x ↦ don q₀ x = true
      have hDon_sub : DonN ⊆ PadN := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdon_can q₀ x (Finset.mem_filter.mp hx).2⟩
      let Avail : Finset α := PadN \ DonN
      have hAvail_card : 2 * k - 2 ≤ Avail.card := by
        have hsd := Finset.card_sdiff_add_card_eq_card hDon_sub
        have hcap := hdon_cap q₀
        have hpd : 2 * k - 2 ≤ PadN.card := hb_padDeg q₀
        change DonN.card ≤ PadN.card - (2 * k - 2) at hcap
        have hsd' : Avail.card + DonN.card = PadN.card := hsd
        have hcap' : DonN.card + (2 * k - 2) ≤ PadN.card := by
          have := Nat.add_le_add_right hcap (2 * k - 2)
          rwa [Nat.sub_add_cancel hpd] at this
        omega
      obtain ⟨B₂, hB₂_sub, hB₂_card⟩ := Finset.exists_subset_card_eq (show k - 1 ≤ Avail.card by omega)
      have hrem_card : k - 1 ≤ (Avail \ B₂).card := by
        have := Finset.card_sdiff_add_card_eq_card hB₂_sub; omega
      obtain ⟨B₄, hB₄_sub, hB₄_card⟩ := Finset.exists_subset_card_eq hrem_card
      let B₅ : Finset α := N \ (B₁ ∪ B₂ ∪ B₃ ∪ B₄)
      have hB₁_sub : B₁ ⊆ N := fun w hw ↦ by
        rw [Finset.mem_singleton.mp hw]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hb_adj q₀)
      have hB₃_sub : B₃ ⊆ N := fun w hw ↦ by
        rw [Finset.mem_singleton.mp hw]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (hb_adj_prev q₀)
      have hPadN_sub : PadN ⊆ N := fun w hw ↦
        (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hw).2.2
      have hB₂_subP : B₂ ⊆ PadN := hB₂_sub.trans Finset.sdiff_subset
      have hB₄_subP : B₄ ⊆ PadN := (hB₄_sub.trans Finset.sdiff_subset).trans Finset.sdiff_subset
      have hB₂_subN : B₂ ⊆ N := hB₂_subP.trans hPadN_sub
      have hB₄_subN : B₄ ⊆ N := hB₄_subP.trans hPadN_sub
      have h13 : Disjoint B₁ B₃ := by
        rw [Finset.disjoint_singleton]; exact fun h ↦ fin_odd_add1_ne_sub1 hs q₀ (hb_inj h)
      have h1P : Disjoint B₁ PadN := by
        rw [Finset.disjoint_left]; intro w h1 hP
        rw [Finset.mem_singleton.mp h1] at hP
        exact (Finset.mem_filter.mp hP).2.1 (q₀ + 1) rfl
      have h3P : Disjoint B₃ PadN := by
        rw [Finset.disjoint_left]; intro w h3 hP
        rw [Finset.mem_singleton.mp h3] at hP
        exact (Finset.mem_filter.mp hP).2.1 (q₀ - 1) rfl
      have h12 : Disjoint B₁ B₂ := h1P.mono_right hB₂_subP
      have h14 : Disjoint B₁ B₄ := h1P.mono_right hB₄_subP
      have h23 : Disjoint B₂ B₃ := (h3P.mono_right hB₂_subP).symm
      have h24 : Disjoint B₂ B₄ := Finset.disjoint_sdiff.mono_right hB₄_sub
      have h34 : Disjoint B₃ B₄ := h3P.mono_right hB₄_subP
      have h15 : Disjoint B₁ B₅ := Finset.disjoint_sdiff.mono_left
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      have h25 : Disjoint B₂ B₅ := Finset.disjoint_sdiff.mono_left
        (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      have h35 : Disjoint B₃ B₅ := Finset.disjoint_sdiff.mono_left
        (Finset.subset_union_right.trans Finset.subset_union_left)
      have h45 : Disjoint B₄ B₅ := Finset.disjoint_sdiff.mono_left Finset.subset_union_right
      have hun : B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ = N :=
        Finset.union_sdiff_of_subset
          (Finset.union_subset (Finset.union_subset (Finset.union_subset hB₁_sub hB₂_subN) hB₃_sub) hB₄_subN)
      obtain ⟨r, hr_mem, hr_nmem, hr_inj, hb1, _, hb3, _, hb5⟩ :=
        exists_fiveBlock_ranking_hg h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hun
      have hNcard : N.card = G.degree (b q₀) := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := b q₀)
      have hdeg_ge : 2 * k ≤ G.degree (b q₀) := by
        rw [← hNcard]
        have hsub : B₁ ∪ B₃ ∪ PadN ⊆ N := Finset.union_subset (Finset.union_subset hB₁_sub hB₃_sub) hPadN_sub
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h1P, h3P⟩),
          Finset.card_union_of_disjoint h13, Finset.card_singleton, Finset.card_singleton] at hle
        have : 2 * k - 2 ≤ PadN.card := hb_padDeg q₀; omega
      refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; rw [← hNcard]; exact hr_mem w ((SimpleGraph.mem_neighborFinset G _ w).mpr hw)
      · intro w hw; rw [← hNcard]
        exact hr_nmem w (fun h ↦ hw ((SimpleGraph.mem_neighborFinset G _ w).mp h))
      · intro w₁ w₂ h1 h2 heq
        exact hr_inj w₁ ((SimpleGraph.mem_neighborFinset G _ w₁).mpr h1)
          w₂ ((SimpleGraph.mem_neighborFinset G _ w₂).mpr h2) heq
      · intro q hq
        have hqq : q₀ = q := hb_inj hq; subst hqq
        refine ⟨?_, ?_, hdeg_ge, ?_, ?_⟩
        · have := hb1 (b (q₀ + 1)) (Finset.mem_singleton_self _)
          simp only [B₁, Finset.card_singleton] at this; omega
        · have := hb3 (b (q₀ - 1)) (Finset.mem_singleton_self _)
          simp only [B₁, B₃, Finset.card_singleton, hB₂_card] at this; omega
        · intro x hx
          have hxD : x ∈ DonN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          have hxN : x ∈ N := hPadN_sub (hDon_sub hxD)
          have hxB₅ : x ∈ B₅ := by
            refine Finset.mem_sdiff.mpr ⟨hxN, fun hu ↦ ?_⟩
            simp only [Finset.mem_union] at hu
            rcases hu with ((h1 | h2) | h3) | h4
            · exact Finset.disjoint_left.mp h1P h1 (hDon_sub hxD)
            · exact (Finset.mem_sdiff.mp (hB₂_sub h2)).2 hxD
            · exact Finset.disjoint_left.mp h3P h3 (hDon_sub hxD)
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hB₄_sub h4)).1).2 hxD
          have := hb5 x hxB₅
          simp only [B₁, B₃, Finset.card_singleton, hB₂_card, hB₄_card] at this; omega
        · intro t hadj ht1 ht2
          have htN : b t ∈ N := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
          have htB₅ : b t ∈ B₅ := by
            refine Finset.mem_sdiff.mpr ⟨htN, fun hu ↦ ?_⟩
            simp only [Finset.mem_union] at hu
            rcases hu with ((h1 | h2) | h3) | h4
            · exact ht1 (hb_inj (Finset.mem_singleton.mp h1))
            · exact (Finset.mem_filter.mp (hB₂_subP h2)).2.1 t rfl
            · exact ht2 (hb_inj (Finset.mem_singleton.mp h3))
            · exact (Finset.mem_filter.mp (hB₄_subP h4)).2.1 t rfl
          have := hb5 (b t) htB₅
          simp only [B₁, B₃, Finset.card_singleton, hB₂_card, hB₄_card] at this; omega
      · intro hp; exact absurd rfl (hp q₀)
  choose rank hrank using hrank_ex
  let prof : GraphProfile G :=
    { rank := rank
      rank_pos := fun u w hw ↦ ((hrank u).1 w hw).1
      rank_le := fun u w hw ↦ ((hrank u).1 w hw).2
      rank_self := fun u ↦ (hrank u).2.1 u (G.loopless u)
      rank_inj := fun u w₁ w₂ h1 h2 heq ↦ (hrank u).2.2.1 w₁ w₂ h1 h2 heq }
  intro hbound
  obtain ⟨μ, hμ⟩ := hbound prof
  refine not_isKStable_of_oddCycle_relaxed G prof.rank hs k b hb_inj isPad mate hb_adj
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ μ hμ
  · intro q
    have ⟨h1, h2, _, _, _⟩ := (hrank (b q)).2.2.2.1 q rfl
    show rank (b q) (b (q + 1)) + k ≤ rank (b q) (b (q - 1)); omega
  · intro q
    have ⟨_, h2, hdeg, _, _⟩ := (hrank (b q)).2.2.2.1 q rfl
    have hself : rank (b q) (b q) = G.degree (b q) + 1 := (hrank (b q)).2.1 (b q) (G.loopless _)
    show rank (b q) (b (q - 1)) + k ≤ rank (b q) (b q); omega
  · intro q t hadj ht1 ht2
    have ⟨_, h2, _, _, hch⟩ := (hrank (b q)).2.2.2.1 q rfl
    have := hch t hadj ht1 ht2
    show rank (b q) (b (q - 1)) + k ≤ rank (b q) (b t); omega
  · intro q y _
    by_cases hp : isPad y
    · exact Or.inr hp
    · left; by_contra hno; push_neg at hno; exact hp hno
  · intro x q hp; exact hp q
  · intro x hp
    exact ⟨hm_pad x hp, hm_inv x hp, hm_adj x hp, ((hrank x).2.2.2.2 hp).1⟩
  · intro x hp
    have hself : rank x x = G.degree x + 1 := (hrank x).2.1 x (G.loopless x)
    have := ((hrank x).2.2.2.2 hp).2.1
    show k < rank x x; omega
  · intro x y hp hadj hne hrk
    rcases ((hrank x).2.2.2.2 hp).2.2 y hadj hne hrk with hdir | ⟨q, rfl, hdon⟩
    · left
      have hpy : isPad y := (hdir_adj x y hdir).2.1
      refine ⟨hpy, ?_⟩
      by_contra hle; push_neg at hle
      have hnex : x ≠ mate y := fun h ↦ (hdir_adj x y hdir).2.2.2 (by rw [h, hm_inv y hpy])
      rcases ((hrank y).2.2.2.2 hpy).2.2 x hadj.symm hnex hle with hdyx | ⟨q, hxq, _⟩
      · have := hdir_asym x y hdir; rw [hdyx] at this; exact Bool.noConfusion this
      · exact hp q hxq
    · right
      refine ⟨q, rfl, ?_⟩
      have ⟨_, h2, _, hdon_rk, _⟩ := (hrank (b q)).2.2.2.1 q rfl
      have hge := hdon_rk x hdon
      show rank (b q) (b (q - 1)) + k ≤ rank (b q) x; omega

/-- Threshold form of `not_graphBound_of_oddCycle_pad_matching_cut`. -/
theorem graphThreshold_ge_of_oddCycle_pad_matching_cut [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (b : Fin (2 * s + 1) → α) (hb_inj : Function.Injective b)
    (hb_adj : ∀ r : Fin (2 * s + 1), G.Adj (b r) (b (r + 1)))
    (hb_padDeg : ∀ r : Fin (2 * s + 1),
      2 * k - 2 ≤ (Finset.univ.filter fun x ↦ (∀ t, x ≠ b t) ∧ G.Adj (b r) x).card)
    (mate : α → α)
    (hm_pad : ∀ x, (∀ r, x ≠ b r) → ∀ r, mate x ≠ b r)
    (hm_inv : ∀ x, (∀ r, x ≠ b r) → mate (mate x) = x)
    (hm_adj : ∀ x, (∀ r, x ≠ b r) → G.Adj x (mate x))
    (hcut : ∀ S : Finset α, (∀ x ∈ S, ∀ r : Fin (2 * s + 1), x ≠ b r) →
      S.card * (k - 1) ≤
        touchEdges
          { Adj := fun x y ↦ (∀ r, x ≠ b r) ∧ (∀ r, y ≠ b r) ∧ G.Adj x y ∧ y ≠ mate x
            symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
              ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
            loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj } S +
        ∑ r : Fin (2 * s + 1),
          min ((Finset.univ.filter fun x ↦ (∀ t, x ≠ b t) ∧ G.Adj (b r) x).card - (2 * k - 2))
              (S.filter fun x ↦ G.Adj (b r) x).card) :
    k + 1 ≤ graphThreshold G := by
  have hnot := not_graphBound_of_oddCycle_pad_matching_cut hs hk b hb_inj hb_adj hb_padDeg
    mate hm_pad hm_inv hm_adj hcut
  by_contra hlt; push_neg at hlt
  exact hnot ((graphThreshold_spec G).2.of_le (by omega))

/-- Double-counting bound: for any simple graph `H` and vertex subset `S`,
`∑ x ∈ S, H.degree x ≤ 2 * touchEdges H S`. -/
private lemma sum_degree_le_two_mul_touchEdges [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj] (S : Finset α) :
    ∑ x ∈ S, H.degree x ≤ 2 * touchEdges H S := by
  classical
  let E_S : Finset (Sym2 α) := H.edgeFinset.filter fun e ↦ ∃ v ∈ S, v ∈ e
  let P : Finset (α × α) := (S ×ˢ Finset.univ).filter fun p ↦ H.Adj p.1 p.2
  have hP_card : P.card = ∑ x ∈ S, H.degree x := by
    have hfib : P.card = ∑ x ∈ S, (P.filter fun p ↦ p.1 = x).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [hfib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      have hp1 := (Finset.mem_filter.mp hp).2
      have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rw [hp1] at hadj
      exact (SimpleGraph.mem_neighborFinset H x p.2).mpr hadj
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h2.symm) heq
    · intro y hy
      exact ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_univ y⟩,
          (SimpleGraph.mem_neighborFinset H x y).mp hy⟩, rfl⟩, rfl⟩
  have hmap : ∀ p ∈ P, s(p.1, p.2) ∈ E_S := by
    intro p hp
    have hx := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hadj := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, p.1, hx, Sym2.mem_mk_left _ _⟩
  have hfib_le : ∀ e ∈ E_S, (P.filter fun p ↦ s(p.1, p.2) = e).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : (P.filter fun p ↦ s(p.1, p.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
        intro p hp
        have heq := (Finset.mem_filter.mp hp).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hle : P.card ≤ ∑ e ∈ E_S, 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    exact Finset.sum_le_sum hfib_le
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
  change ∑ x ∈ S, H.degree x ≤ 2 * E_S.card
  omega

/-- Minimum-degree corollary of `not_graphBound_of_oddCycle_pad_matching_cut`:
whenever every pad vertex has at least `2 * (k - 1)` non-mate pad neighbors, the cut condition
holds automatically with zero donations. -/
private lemma not_graphBound_of_oddCycle_pad_matching_minDeg [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (b : Fin (2 * s + 1) → α) (hb_inj : Function.Injective b)
    (hb_adj : ∀ r : Fin (2 * s + 1), G.Adj (b r) (b (r + 1)))
    (hb_padDeg : ∀ r : Fin (2 * s + 1),
      2 * k - 2 ≤ (Finset.univ.filter fun x ↦ (∀ t, x ≠ b t) ∧ G.Adj (b r) x).card)
    (mate : α → α)
    (hm_pad : ∀ x, (∀ r, x ≠ b r) → ∀ r, mate x ≠ b r)
    (hm_inv : ∀ x, (∀ r, x ≠ b r) → mate (mate x) = x)
    (hm_adj : ∀ x, (∀ r, x ≠ b r) → G.Adj x (mate x))
    (hminDeg : ∀ x, (∀ r, x ≠ b r) →
      2 * (k - 1) ≤ (Finset.univ.filter fun y ↦ (∀ r, y ≠ b r) ∧ G.Adj x y ∧ y ≠ mate x).card) :
    ¬ GraphBound G k := by
  classical
  refine not_graphBound_of_oddCycle_pad_matching_cut hs hk b hb_inj hb_adj hb_padDeg
    mate hm_pad hm_inv hm_adj (fun S hS ↦ ?_)
  let H : SimpleGraph α :=
    { Adj := fun x y ↦ (∀ r, x ≠ b r) ∧ (∀ r, y ≠ b r) ∧ G.Adj x y ∧ y ≠ mate x
      symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
        ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
      loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj }
  have h1 : S.card * (2 * (k - 1)) ≤ ∑ x ∈ S, H.degree x := by
    calc S.card * (2 * (k - 1)) = ∑ _x ∈ S, (2 * (k - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, H.degree x := Finset.sum_le_sum fun x hx ↦ by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hpx := hS x hx
          have heq : H.neighborFinset x =
              Finset.univ.filter fun y ↦ (∀ r, y ≠ b r) ∧ G.Adj x y ∧ y ≠ mate x := by
            ext y; simp [H, hpx]
          rw [heq]; exact hminDeg x hpx
  have h2 := sum_degree_le_two_mul_touchEdges H S
  have hmul : S.card * (2 * (k - 1)) = 2 * (S.card * (k - 1)) := by ring
  have h3 : S.card * (k - 1) ≤ touchEdges H S := by omega
  exact le_trans h3 (Nat.le_add_right _ _)

end OddCycleRelaxed

section TriangleFreeRegular

/-- Vertex type for the explicit triangle-free `2k`-regular extremal family on `10k - 5` vertices:
a `5`-cycle `B` (`Fin 5`), left pads `L` (`Fin 5 × Fin (k - 1)`), and right pads `R`
(`Fin 5 × Fin (k - 1)`). When `k = 1`, `Fin 0` is empty and the graph reduces to `C_5`. -/
private abbrev TFVert (k : ℕ) :=
  Fin 5 ⊕ (Fin 5 × Fin (k - 1)) ⊕ (Fin 5 × Fin (k - 1))

private def tfAdj (k : ℕ) : TFVert k → TFVert k → Prop
  | Sum.inl r₁, Sum.inl r₂ => r₂ = r₁ + 1 ∨ r₁ = r₂ + 1
  | Sum.inl r, Sum.inr (Sum.inl (s, _)) => r = s
  | Sum.inl r, Sum.inr (Sum.inr (s, _)) => r = s
  | Sum.inr (Sum.inl (s, _)), Sum.inl r => r = s
  | Sum.inr (Sum.inr (s, _)), Sum.inl r => r = s
  | Sum.inr (Sum.inl (r, i)), Sum.inr (Sum.inr (s, j)) =>
      (s = r + 1 ∧ i = j) ∨ s = r + 2 ∨ s = r + 3
  | Sum.inr (Sum.inr (s, j)), Sum.inr (Sum.inl (r, i)) =>
      (s = r + 1 ∧ i = j) ∨ s = r + 2 ∨ s = r + 3
  | _, _ => False

private lemma fin5_ne_add1 (r : Fin 5) : r ≠ r + 1 := by revert r; decide
private lemma fin5_add1_ne_sub1 (r : Fin 5) : r + 1 ≠ r - 1 := by revert r; decide
private lemma fin5_no_tri (a b c : Fin 5) :
    (b = a + 1 ∨ a = b + 1) → (c = a + 1 ∨ a = c + 1) → ¬ (c = b + 1 ∨ b = c + 1) := by
  revert a b c; decide
private lemma fin5_not_add123 (r : Fin 5) : ¬ (r = r + 1 ∨ r = r + 2 ∨ r = r + 3) := by
  revert r; decide
private lemma fin5_add123_disj (r : Fin 5) :
    r + 1 ≠ r + 2 ∧ r + 1 ≠ r + 3 ∧ r + 2 ≠ r + 3 := by revert r; decide
private lemma fin5_sub123_disj (s : Fin 5) :
    s - 1 ≠ s - 2 ∧ s - 1 ≠ s - 3 ∧ s - 2 ≠ s - 3 := by revert s; decide

private def tfGraph (k : ℕ) : SimpleGraph (TFVert k) where
  Adj := tfAdj k
  symm := by
    intro u v h
    rcases u with r₁ | ⟨r₁, i₁⟩ | ⟨r₁, i₁⟩ <;> rcases v with r₂ | ⟨r₂, i₂⟩ | ⟨r₂, i₂⟩ <;>
      simp only [tfAdj] at h ⊢
    · exact h.symm
    all_goals exact h
  loopless := by
    intro u h
    rcases u with r | ⟨r, i⟩ | ⟨r, i⟩ <;> simp only [tfAdj] at h
    · rcases h with h | h
      · exact fin5_ne_add1 r h
      · exact fin5_ne_add1 r h

private instance tfGraph_decRel (k : ℕ) : DecidableRel (tfGraph k).Adj := by
  intro u v
  rcases u with r₁ | ⟨r₁, i₁⟩ | ⟨r₁, i₁⟩ <;> rcases v with r₂ | ⟨r₂, i₂⟩ | ⟨r₂, i₂⟩ <;>
    dsimp [tfGraph, tfAdj] <;> infer_instance

private lemma tfGraph_card {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (TFVert k) = 10 * k - 5 := by
  simp only [TFVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

private lemma tfGraph_connected (k : ℕ) : (tfGraph k).Connected := by
  haveI : Nonempty (TFVert k) := ⟨Sum.inl 0⟩
  have hB : ∀ r : Fin 5, (tfGraph k).Reachable (Sum.inl 0) (Sum.inl r) := by
    intro r
    have hstep : ∀ n : Fin 5, (tfGraph k).Adj (Sum.inl n) (Sum.inl (n + 1)) := fun n ↦ Or.inl rfl
    fin_cases r
    · exact SimpleGraph.Reachable.refl _
    · exact (hstep 0).reachable
    · exact (hstep 0).reachable.trans (hstep 1).reachable
    · exact (hstep 0).reachable.trans ((hstep 1).reachable.trans (hstep 2).reachable)
    · exact (SimpleGraph.Adj.symm (hstep 4)).reachable
  have h0 : ∀ v : TFVert k, (tfGraph k).Reachable (Sum.inl 0) v := by
    intro v
    rcases v with r | ⟨r, i⟩ | ⟨r, i⟩
    · exact hB r
    · exact (hB r).trans (SimpleGraph.Adj.reachable (show (tfGraph k).Adj (Sum.inl r) _ from rfl))
    · exact (hB r).trans (SimpleGraph.Adj.reachable (show (tfGraph k).Adj (Sum.inl r) _ from rfl))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private lemma tfGraph_no_triangle (k : ℕ) (a b c : TFVert k)
    (hab : (tfGraph k).Adj a b) (hac : (tfGraph k).Adj a c) : ¬ (tfGraph k).Adj b c := by
  rcases a with ra | ⟨ra, ia⟩ | ⟨ra, ia⟩ <;>
  rcases b with rb | ⟨rb, ib⟩ | ⟨rb, ib⟩ <;>
  rcases c with rc | ⟨rc, ic⟩ | ⟨rc, ic⟩ <;>
  simp only [tfGraph, tfAdj] at hab hac ⊢ <;>
  try exact id
  · exact fin5_no_tri ra rb rc hab hac
  · rintro rfl; subst hac
    rcases hab with h | h <;> exact fin5_ne_add1 _ h
  · rintro rfl; subst hac
    rcases hab with h | h <;> exact fin5_ne_add1 _ h
  · rintro rfl; subst hab
    rcases hac with h | h <;> exact fin5_ne_add1 _ h
  · subst hab hac
    rintro (⟨h, _⟩ | h | h) <;> exact fin5_not_add123 _ (by tauto)
  · rintro rfl; subst hab
    rcases hac with h | h <;> exact fin5_ne_add1 _ h
  · subst hab hac
    rintro (⟨h, _⟩ | h | h) <;> exact fin5_not_add123 _ (by tauto)
  · subst hab hac
    rintro (h | h) <;> exact fin5_ne_add1 _ h
  · subst hab; rintro rfl
    rcases hac with ⟨h, _⟩ | h | h <;> exact fin5_not_add123 _ (by tauto)
  · subst hac; rintro rfl
    rcases hab with ⟨h, _⟩ | h | h <;> exact fin5_not_add123 _ (by tauto)
  · subst hab hac
    rintro (h | h) <;> exact fin5_ne_add1 _ h
  · subst hab; rintro rfl
    rcases hac with ⟨h, _⟩ | h | h <;> exact fin5_not_add123 _ (by tauto)
  · subst hac; rintro rfl
    rcases hab with ⟨h, _⟩ | h | h <;> exact fin5_not_add123 _ (by tauto)

private lemma tfGraph_cliqueFree (k : ℕ) : (tfGraph k).CliqueFree 3 := by
  intro t ⟨hcl, hcard⟩
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
  have h1 := hcl (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)) hab
  have h2 := hcl (Finset.mem_insert_self a _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))) hac
  have h3 := hcl (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))) hbc
  exact tfGraph_no_triangle k a b c h1 h2 h3

private lemma tfGraph_degree {k : ℕ} (hk : 1 ≤ k) (v : TFVert k) :
    (tfGraph k).degree v = 2 * k := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases v with r | ⟨r, i⟩ | ⟨s, j⟩
  · let A : Finset (TFVert k) := {Sum.inl (r + 1), Sum.inl (r - 1)}
    let B : Finset (TFVert k) := Finset.univ.image fun i : Fin (k - 1) ↦ Sum.inr (Sum.inl (r, i))
    let C : Finset (TFVert k) := Finset.univ.image fun i : Fin (k - 1) ↦ Sum.inr (Sum.inr (r, i))
    have heq : (tfGraph k).neighborFinset (Sum.inl r) = A ∪ B ∪ C := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, C,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      rcases u with r' | ⟨s', i'⟩ | ⟨s', i'⟩
      · simp only [tfGraph, tfAdj, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
        constructor
        · rintro (rfl | h); exact Or.inl rfl; exact Or.inr (eq_sub_of_add_eq h.symm)
        · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr (sub_add_cancel r 1).symm
      · simp only [tfGraph, tfAdj, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
          false_or, or_false, exists_false]
        exact ⟨fun h ↦ ⟨i', h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
      · simp only [tfGraph, tfAdj, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          false_or, exists_false]
        exact ⟨fun h ↦ ⟨i', h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; rcases h1 with h | h <;> cases h
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; rcases h1 with h | h <;> cases h
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    have hA : A.card = 2 := Finset.card_pair (fun h ↦ fin5_add1_ne_sub1 r (Sum.inl.inj h))
    have hB : B.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)]
      simp
    have hC : C.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)]
      simp
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB, hA, hB, hC]; omega
  · let A : Finset (TFVert k) := {Sum.inl r, Sum.inr (Sum.inr (r + 1, i))}
    let B : Finset (TFVert k) := Finset.univ.image fun j : Fin (k - 1) ↦ Sum.inr (Sum.inr (r + 2, j))
    let C : Finset (TFVert k) := Finset.univ.image fun j : Fin (k - 1) ↦ Sum.inr (Sum.inr (r + 3, j))
    have ⟨hd12, hd13, hd23⟩ := fin5_add123_disj r
    have heq : (tfGraph k).neighborFinset (Sum.inr (Sum.inl (r, i))) = A ∪ B ∪ C := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, C,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      rcases u with r' | ⟨s', i'⟩ | ⟨s', j'⟩
      · simp [tfGraph, tfAdj, eq_comm]
      · simp [tfGraph, tfAdj]
      · simp only [tfGraph, tfAdj, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
        constructor
        · rintro (⟨h1, h2⟩ | h | h)
          · exact Or.inl (Or.inl ⟨h1, h2.symm⟩)
          · exact Or.inl (Or.inr ⟨j', h.symm, rfl⟩)
          · exact Or.inr ⟨j', h.symm, rfl⟩
        · rintro ((⟨h1, h2⟩ | ⟨_, h, _⟩) | ⟨_, h, _⟩)
          · exact Or.inl ⟨h1, h2.symm⟩
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr h.symm)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h
      · cases h
      · exact hd12 (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1.symm
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h
      · cases h
      · exact hd13 (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1.symm
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      exact hd23 (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1.symm
    have hA : A.card = 2 := Finset.card_pair (by intro h; cases h)
    have hB : B.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)]
      simp
    have hC : C.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)]
      simp
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB, hA, hB, hC]; omega
  · let A : Finset (TFVert k) := {Sum.inl s, Sum.inr (Sum.inl (s - 1, j))}
    let B : Finset (TFVert k) := Finset.univ.image fun i : Fin (k - 1) ↦ Sum.inr (Sum.inl (s - 2, i))
    let C : Finset (TFVert k) := Finset.univ.image fun i : Fin (k - 1) ↦ Sum.inr (Sum.inl (s - 3, i))
    have ⟨hd12, hd13, hd23⟩ := fin5_sub123_disj s
    have heq : (tfGraph k).neighborFinset (Sum.inr (Sum.inr (s, j))) = A ∪ B ∪ C := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, C,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      rcases u with r' | ⟨r', i'⟩ | ⟨s', j'⟩
      · simp [tfGraph, tfAdj, eq_comm]
      · simp only [tfGraph, tfAdj, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, false_or]
        constructor
        · rintro (⟨h1, h2⟩ | h | h)
          · exact Or.inl (Or.inl ⟨eq_sub_of_add_eq h1.symm, h2⟩)
          · exact Or.inl (Or.inr ⟨i', (eq_sub_of_add_eq h.symm).symm, rfl⟩)
          · exact Or.inr ⟨i', (eq_sub_of_add_eq h.symm).symm, rfl⟩
        · rintro ((⟨h1, h2⟩ | ⟨_, h, _⟩) | ⟨_, h, _⟩)
          · exact Or.inl ⟨sub_eq_iff_eq_add.mp h1.symm, h2⟩
          · exact Or.inr (Or.inl (sub_eq_iff_eq_add.mp h))
          · exact Or.inr (Or.inr (sub_eq_iff_eq_add.mp h))
      · simp [tfGraph, tfAdj]
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h
      · cases h
      · exact hd12 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h
      · cases h
      · exact hd13 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      exact hd23 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm
    have hA : A.card = 2 := Finset.card_pair (by intro h; cases h)
    have hB : B.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)]
      simp
    have hC : C.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)]
      simp
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB, hA, hB, hC]; omega

private def tfMate (k : ℕ) : TFVert k → TFVert k
  | Sum.inl r => Sum.inl r
  | Sum.inr (Sum.inl (r, i)) => Sum.inr (Sum.inr (r + 1, i))
  | Sum.inr (Sum.inr (s, j)) => Sum.inr (Sum.inl (s - 1, j))

private lemma tfGraph_not_bound {k : ℕ} (hk : 1 ≤ k) : ¬ GraphBound (tfGraph k) k := by
  classical
  refine not_graphBound_of_oddCycle_pad_matching_minDeg (s := 2) (by omega) hk
    Sum.inl (fun _ _ h ↦ Sum.inl.inj h) (fun r ↦ Or.inl rfl) ?_ (tfMate k) ?_ ?_ ?_ ?_
  · intro r
    let Lr : Finset (TFVert k) := Finset.univ.image fun i : Fin (k - 1) ↦ Sum.inr (Sum.inl (r, i))
    let Rr : Finset (TFVert k) := Finset.univ.image fun i : Fin (k - 1) ↦ Sum.inr (Sum.inr (r, i))
    have hsub : Lr ∪ Rr ⊆ Finset.univ.filter fun x ↦
        (∀ t : Fin (2 * 2 + 1), x ≠ Sum.inl t) ∧ (tfGraph k).Adj (Sum.inl r) x := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hx with hL | hR
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
        exact ⟨fun _ h ↦ Sum.noConfusion h, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
        exact ⟨fun _ h ↦ Sum.noConfusion h, rfl⟩
    have hdisj : Disjoint Lr Rr := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    have hLc : Lr.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)]; simp
    have hRc : Rr.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)]; simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hLc, hRc] at hle; omega
  · intro x hx r
    rcases x with t | ⟨r', i⟩ | ⟨s', j⟩
    · exact absurd rfl (hx t)
    · intro h; cases h
    · intro h; cases h
  · intro x hx
    rcases x with t | ⟨r', i⟩ | ⟨s', j⟩
    · exact absurd rfl (hx t)
    · simp [tfMate]
    · simp [tfMate]
  · intro x hx
    rcases x with t | ⟨r', i⟩ | ⟨s', j⟩
    · exact absurd rfl (hx t)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨(sub_add_cancel s' 1).symm, rfl⟩
  · intro x hx
    rcases x with t | ⟨r, i⟩ | ⟨s, j⟩
    · exact absurd rfl (hx t)
    · let B : Finset (TFVert k) := Finset.univ.image fun j : Fin (k - 1) ↦ Sum.inr (Sum.inr (r + 2, j))
      let C : Finset (TFVert k) := Finset.univ.image fun j : Fin (k - 1) ↦ Sum.inr (Sum.inr (r + 3, j))
      have ⟨hd12, hd13, hd23⟩ := fin5_add123_disj r
      have hsub : B ∪ C ⊆ Finset.univ.filter fun y ↦
          (∀ t : Fin (2 * 2 + 1), y ≠ Sum.inl t) ∧ (tfGraph k).Adj (Sum.inr (Sum.inl (r, i))) y ∧
          y ≠ tfMate k (Sum.inr (Sum.inl (r, i))) := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hy with hB | hC
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
          exact ⟨fun _ h ↦ Sum.noConfusion h, Or.inr (Or.inl rfl),
            fun h ↦ hd12 (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1.symm⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
          exact ⟨fun _ h ↦ Sum.noConfusion h, Or.inr (Or.inr rfl),
            fun h ↦ hd13 (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1.symm⟩
      have hdisj : Disjoint B C := by
        rw [Finset.disjoint_left]; intro y h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        exact hd23 (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1.symm
      have hBc : B.card = k - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)]; simp
      have hCc : C.card = k - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2)]; simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hBc, hCc] at hle; omega
    · let B : Finset (TFVert k) := Finset.univ.image fun i : Fin (k - 1) ↦ Sum.inr (Sum.inl (s - 2, i))
      let C : Finset (TFVert k) := Finset.univ.image fun i : Fin (k - 1) ↦ Sum.inr (Sum.inl (s - 3, i))
      have ⟨hd12, hd13, hd23⟩ := fin5_sub123_disj s
      have hsub : B ∪ C ⊆ Finset.univ.filter fun y ↦
          (∀ t : Fin (2 * 2 + 1), y ≠ Sum.inl t) ∧ (tfGraph k).Adj (Sum.inr (Sum.inr (s, j))) y ∧
          y ≠ tfMate k (Sum.inr (Sum.inr (s, j))) := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hy with hB | hC
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
          exact ⟨fun _ h ↦ Sum.noConfusion h, Or.inr (Or.inl (sub_add_cancel s 2).symm),
            fun h ↦ hd12 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
          exact ⟨fun _ h ↦ Sum.noConfusion h, Or.inr (Or.inr (sub_add_cancel s 3).symm),
            fun h ↦ hd13 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm⟩
      have hdisj : Disjoint B C := by
        rw [Finset.disjoint_left]; intro y h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        exact hd23 (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm
      have hBc : B.card = k - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)]; simp
      have hCc : C.card = k - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)]; simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hBc, hCc] at hle; omega

private lemma tfGraph_threshold {k : ℕ} (hk : 1 ≤ k) :
    graphThreshold (tfGraph k) = k + 1 := by
  have hle : graphThreshold (tfGraph k) ≤ k + 1 := by
    have h1 := hg_graphThreshold_le_of_degree (tfGraph k) (Δ := 2 * k)
      (fun v ↦ le_of_eq (tfGraph_degree hk v))
    omega
  have hge : k + 1 ≤ graphThreshold (tfGraph k) := by
    by_contra hlt; push_neg at hlt
    exact tfGraph_not_bound hk ((graphThreshold_spec (tfGraph k)).2.of_le (by omega))
  omega

/-- **Explicit Triangle-Free `2k`-Regular Extremal Family on `10k - 5` Vertices.**
For every `k ≥ 1`, there exists a connected, triangle-free, `2k`-regular simple graph on
`Fin (10 * k - 5)` whose stability threshold equals `k + 1 = degreeThreshold (2 * k)`. -/
theorem exists_connected_triangleFree_regular_threshold_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (G : SimpleGraph (Fin (10 * k - 5))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.CliqueFree 3 ∧ (∀ v, G.degree v = 2 * k) ∧
      graphThreshold G = k + 1 := by
  classical
  let e : TFVert k ≃ Fin (10 * k - 5) := Fintype.equivFinOfCardEq (tfGraph_card hk)
  let G : SimpleGraph (Fin (10 * k - 5)) := SimpleGraph.comap e.symm (tfGraph k)
  let iso : tfGraph k ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [G] }
  refine ⟨G, inferInstance, iso.connected_iff.mp (tfGraph_connected k), ?_, ?_, ?_⟩
  · intro t ⟨hcl, hcard⟩
    let s : Finset (TFVert k) := t.map e.symm.toEmbedding
    refine tfGraph_cliqueFree k s ⟨?_, by simp [s, hcard]⟩
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact hcl ha hb (fun h ↦ huv (by rw [h]))
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← tfGraph_degree hk (e.symm v),
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
    · intro w hw
      exact (SimpleGraph.mem_neighborFinset (tfGraph k) (e.symm v) (e.symm w)).mpr
        ((SimpleGraph.mem_neighborFinset G v w).mp hw)
    · intro w₁ _ w₂ _ h; exact e.symm.injective h
    · intro w hw
      refine ⟨e w, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, e.symm_apply_apply w⟩
      show (tfGraph k).Adj (e.symm v) (e.symm (e w))
      rw [e.symm_apply_apply]; exact (SimpleGraph.mem_neighborFinset _ _ _).mp hw
  · have h1 : graphThreshold G ≤ graphThreshold (tfGraph k) :=
      graphThreshold_le (graphThreshold_spec _).1
        ((graphThreshold_spec (tfGraph k)).2.of_equiv e.symm (fun _ _ ↦ Iff.rfl))
    have h2 : graphThreshold (tfGraph k) ≤ graphThreshold G :=
      graphThreshold_le (graphThreshold_spec _).1
        ((graphThreshold_spec G).2.of_equiv e (fun a b ↦ by simp [G]))
    rw [tfGraph_threshold hk] at h1 h2; omega

/-- **Triangle-free connected graphs attain `degreeThreshold Δ` for every `Δ : ℕ`.** -/
theorem exists_connected_triangleFree_attains_degreeThreshold (Δ : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.CliqueFree 3 ∧ (∀ v, G.degree v ≤ Δ) ∧
      graphThreshold G = degreeThreshold Δ := by
  by_cases hΔ2 : 2 ≤ Δ
  · obtain ⟨G, hdec, hconn, htf, hdeg, hK⟩ :=
      exists_connected_triangleFree_regular_threshold_eq (k := Δ / 2) (by omega)
    refine ⟨10 * (Δ / 2) - 5, G, hdec, hconn, htf, fun v ↦ by rw [hdeg v]; omega, ?_⟩
    have hdt_le := hg_degreeThreshold_le Δ
    have hspec := degreeThreshold_spec Δ
    have hle : graphThreshold G ≤ degreeThreshold Δ :=
      graphThreshold_le hspec.1 (fun p ↦ hspec.2 _ G p (fun v ↦ by rw [hdeg v]; omega))
    omega
  · refine ⟨1, ⊥, inferInstance, ?_, ?_, fun v ↦ by simp, ?_⟩
    · refine ⟨fun a b ↦ ?_⟩; fin_cases a; fin_cases b; exact SimpleGraph.Reachable.refl _
    · intro t ⟨_, hcard⟩
      have hle : t.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ t
      simp at hle; omega
    · have hdt_le := hg_degreeThreshold_le Δ
      have hspec := degreeThreshold_spec Δ
      have hdt : degreeThreshold Δ = 1 := by omega
      rw [hdt]
      exact graphThreshold_eq_one_of_bipartite (fun _ ↦ false) (fun _ _ h ↦ False.elim h)

end TriangleFreeRegular

section GirthDoublingLift

/-- Vertex type of the universal `ℤ₂`-edge-flip covering graph: `(v, φ)` where `φ` assigns a
parity bit to every unordered pair `s(u, w) : Sym2 V`. -/
private abbrev LiftV (V : Type*) := V × (Sym2 V → Bool)

/-- Flip the parity bit at edge `e`. -/
private def flipBit {V : Type*} [DecidableEq V] (φ : Sym2 V → Bool) (e : Sym2 V) : Sym2 V → Bool :=
  Function.update φ e (!φ e)

private lemma flipBit_invol {V : Type*} [DecidableEq V] (φ : Sym2 V → Bool) (e : Sym2 V) :
    flipBit (flipBit φ e) e = φ := by
  ext e'
  by_cases h : e' = e
  · subst h; simp [flipBit]
  · simp [flipBit, h]

private lemma flipBit_apply_eq {V : Type*} [DecidableEq V] (φ : Sym2 V → Bool) (e : Sym2 V) :
    flipBit φ e e = !φ e := by simp [flipBit]

private lemma flipBit_apply_ne {V : Type*} [DecidableEq V] (φ : Sym2 V → Bool) {e e' : Sym2 V}
    (h : e' ≠ e) : flipBit φ e e' = φ e' := by simp [flipBit, h]

/-- Universal `ℤ₂`-edge-flip lift of a simple graph `G`: `(u, φ)` is adjacent to `(v, ψ)` iff
`G.Adj u v` and `ψ` flips exactly the coordinate `s(u, v)` of `φ`. -/
private def edgeFlipLift {V : Type*} [DecidableEq V] (G : SimpleGraph V) : SimpleGraph (LiftV V) where
  Adj x y := G.Adj x.1 y.1 ∧ y.2 = flipBit x.2 s(x.1, y.1)
  symm x y := by
    rintro ⟨hadj, hφ⟩
    refine ⟨hadj.symm, ?_⟩
    rw [hφ, Sym2.eq_swap, flipBit_invol]
  loopless x := fun ⟨hadj, _⟩ ↦ G.loopless x.1 hadj

private def liftProj {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    edgeFlipLift G →g G where
  toFun := Prod.fst
  map_rel' h := h.1

private lemma edgeFlipLift_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (edgeFlipLift G).Adj] (x : LiftV V) :
    (edgeFlipLift G).degree x = G.degree x.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
  · intro y hy
    exact (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr
      ((SimpleGraph.mem_neighborFinset (edgeFlipLift G) x y).mp hy).1
  · intro y₁ hy₁ y₂ hy₂ heq
    dsimp only at heq
    have h1 := ((SimpleGraph.mem_neighborFinset (edgeFlipLift G) x y₁).mp hy₁).2
    have h2 := ((SimpleGraph.mem_neighborFinset (edgeFlipLift G) x y₂).mp hy₂).2
    exact Prod.ext heq (by rw [h1, h2, heq])
  · intro v hv
    have hadj : G.Adj x.1 v := (SimpleGraph.mem_neighborFinset G x.1 v).mp hv
    exact ⟨(v, flipBit x.2 s(x.1, v)),
      (SimpleGraph.mem_neighborFinset (edgeFlipLift G) x _).mpr ⟨hadj, rfl⟩, rfl⟩

private lemma edgeFlipLift_colorable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c : ℕ}
    (hc : G.Colorable c) : (edgeFlipLift G).Colorable c := by
  obtain ⟨col⟩ := hc
  exact ⟨col.comp (liftProj G)⟩

private lemma edgeFlipLift_matching {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (mate : V → V) (hinv : ∀ v, mate (mate v) = v) (hadj : ∀ v, G.Adj v (mate v)) :
    ∃ lmate : LiftV V → LiftV V,
      (∀ x, lmate (lmate x) = x) ∧ (∀ x, (edgeFlipLift G).Adj x (lmate x)) := by
  refine ⟨fun x ↦ (mate x.1, flipBit x.2 s(x.1, mate x.1)), ?_, ?_⟩
  · intro ⟨u, φ⟩
    dsimp only
    rw [hinv u, Sym2.eq_swap, flipBit_invol]
  · intro ⟨u, φ⟩
    exact ⟨hadj u, rfl⟩

/-- Walk parity invariant in `edgeFlipLift G`: every edge `e` flips `φ e` once per traversal. -/
private lemma edgeFlipLift_walk_parity {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x y : LiftV V} (W : (edgeFlipLift G).Walk x y) (e : Sym2 V) :
    y.2 e = xor (x.2 e) (decide (Odd ((W.map (liftProj G)).edges.count e))) := by
  induction W with
  | nil => simp
  | @cons u v w hadj W' ih =>
    rw [ih]
    have hstep : v.2 e = if e = s(u.1, v.1) then !u.2 e else u.2 e := by
      rw [hadj.2]
      by_cases he : e = s(u.1, v.1)
      · subst he; simp [flipBit_apply_eq]
      · simp [flipBit_apply_ne _ he, he]
    have hedg : ((SimpleGraph.Walk.cons hadj W').map (liftProj G)).edges =
        s(u.1, v.1) :: (W'.map (liftProj G)).edges := rfl
    rw [hedg, List.count_cons, hstep]
    by_cases he : e = s(u.1, v.1)
    · subst he
      simp only [beq_self_eq_true, ite_true]
      generalize hcnt : (W'.map (liftProj G)).edges.count s(u.1, v.1) = m
      have hodd_succ : decide (Odd (m + 1)) = !(decide (Odd m)) := by
        by_cases hm : Odd m
        · have hnot : ¬ Odd (m + 1) := by rcases hm with ⟨t, rfl⟩; intro ⟨t', ht'⟩; omega
          simp [hm, hnot]
        · have hodd' : Odd (m + 1) := by
            rcases Nat.not_odd_iff_even.mp hm with ⟨t, rfl⟩; exact ⟨t, by omega⟩
          simp [hm, hodd']
      rw [hodd_succ]
      cases u.2 s(u.1, v.1) <;> cases decide (Odd m) <;> rfl
    · have hbeq : (s(u.1, v.1) == e) = false := beq_false_of_ne (Ne.symm he)
      simp [he, hbeq]

private lemma edgeFlipLift_closed_walk_even_count {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x : LiftV V} (W : (edgeFlipLift G).Walk x x) (e : Sym2 V) :
    Even ((W.map (liftProj G)).edges.count e) := by
  have h := edgeFlipLift_walk_parity W e
  by_contra hnot
  have hodd : Odd ((W.map (liftProj G)).edges.count e) := Nat.not_even_iff_odd.mp hnot
  rw [decide_eq_true hodd] at h
  cases hx : x.2 e <;> simp [hx] at h

/-- Every finite graph with at least one edge where every non-isolated vertex has degree `≥ 2`
contains a cycle (`¬ H.IsAcyclic`). -/
private lemma not_isAcyclic_of_minDeg_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hne : ∃ a b, H.Adj a b)
    (hdeg : ∀ v, (∃ u, H.Adj v u) → 2 ≤ H.degree v) :
    ¬ H.IsAcyclic := by
  classical
  intro hAcyc
  obtain ⟨a, b, hab⟩ := hne
  let c : H.ConnectedComponent := H.connectedComponentMk a
  have hTree : c.toSimpleGraph.IsTree := hAcyc.isTree_connectedComponent c
  have hb_mem : b ∈ c.supp := by
    change H.connectedComponentMk b = H.connectedComponentMk a
    exact (SimpleGraph.ConnectedComponent.eq.mpr hab.symm.reachable)
  haveI : Nontrivial c.supp := ⟨⟨⟨a, rfl⟩, ⟨b, hb_mem⟩, fun h ↦ H.ne_of_adj hab (congrArg Subtype.val h)⟩⟩
  obtain ⟨v, hv1⟩ := hTree.exists_vert_degree_one_of_nontrivial
  have hdeg_eq : c.toSimpleGraph.degree v = H.degree v.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      exact (SimpleGraph.mem_neighborFinset H v.1 w.1).mpr
        ((SimpleGraph.mem_neighborFinset c.toSimpleGraph v w).mp hw)
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro u hu
      have hadj : H.Adj v.1 u := (SimpleGraph.mem_neighborFinset H v.1 u).mp hu
      have hu_mem : u ∈ c.supp := by
        change H.connectedComponentMk u = c
        rw [← v.2]
        exact SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable
      exact ⟨⟨u, hu_mem⟩, (SimpleGraph.mem_neighborFinset c.toSimpleGraph v _).mpr hadj, rfl⟩
  have hv_deg : H.degree v.1 = 1 := by omega
  have hv_adj : ∃ u, H.Adj v.1 u := by
    have hpos : 0 < (H.neighborFinset v.1).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (SimpleGraph.mem_neighborFinset H v.1 u).mp hu⟩
  have := hdeg v.1 hv_adj
  omega

/-- First and last step of any cycle `W` at its basepoint give two distinct neighbors in the base
graph `G` (since equal base neighbors would force equal flipped fibers, contradicting `W.edges.Nodup`). -/
private lemma edgeFlipLift_cycle_two_base_neighbors {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x : LiftV V} (W : (edgeFlipLift G).Walk x x) (hW : W.IsCycle) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧
      s(x.1, u₁) ∈ (W.map (liftProj G)).edges ∧
      s(x.1, u₂) ∈ (W.map (liftProj G)).edges := by
  cases W with
  | nil => exact absurd hW (SimpleGraph.Walk.IsCycle.not_of_nil)
  | @cons _ y₁ _ h₁ p =>
    -- Obtain the last step `y₂ → x` by inspecting `W.reverse`.
    have hrev_cyc : (SimpleGraph.Walk.cons h₁ p).reverse.IsCycle := hW.reverse
    cases hrev : (SimpleGraph.Walk.cons h₁ p).reverse with
    | nil => rw [hrev] at hrev_cyc; exact absurd hrev_cyc SimpleGraph.Walk.IsCycle.not_of_nil
    | @cons _ y₂ _ h₂ q =>
      have hlen : 3 ≤ (SimpleGraph.Walk.cons h₁ p).length := hW.three_le_length
      have hnodup : (SimpleGraph.Walk.cons h₁ p).edges.Nodup := hW.edges_nodup
      have hfirst : s(x, y₁) = (SimpleGraph.Walk.cons h₁ p).edges.head (by simp) := rfl
      have hne_edge : s(x, y₁) ≠ s(x, y₂) := by
        intro heq
        have hrev_edges : (SimpleGraph.Walk.cons h₁ p).edges.reverse = s(x, y₂) :: q.edges := by
          rw [← SimpleGraph.Walk.edges_reverse, hrev]; rfl
        have hlenE : 3 ≤ (SimpleGraph.Walk.cons h₁ p).edges.length := by
          rw [SimpleGraph.Walk.length_edges]; exact hlen
        have hlast : (SimpleGraph.Walk.cons h₁ p).edges.getLast (by simp) = s(x, y₂) := by
          have h3 : (SimpleGraph.Walk.cons h₁ p).edges.reverse.head? = (s(x, y₂) :: q.edges).head? :=
            congrArg List.head? hrev_edges
          rw [List.head?_reverse, List.head?_cons, List.getLast?_eq_some_getLast (by simp)] at h3
          exact Option.some.inj h3
        have hidx : (⟨0, by omega⟩ : Fin (SimpleGraph.Walk.cons h₁ p).edges.length) =
            ⟨(SimpleGraph.Walk.cons h₁ p).edges.length - 1, by omega⟩ := by
          apply (List.nodup_iff_injective_getElem.mp hnodup)
          change (SimpleGraph.Walk.cons h₁ p).edges[0] =
            (SimpleGraph.Walk.cons h₁ p).edges[(SimpleGraph.Walk.cons h₁ p).edges.length - 1]
          rw [← List.getLast_eq_getElem (by simp), hlast]
          exact heq
        have hval : 0 = (SimpleGraph.Walk.cons h₁ p).edges.length - 1 := congrArg Fin.val hidx
        omega
      have hne_base : y₁.1 ≠ y₂.1 := by
        intro heq
        have hy_eq : y₁ = y₂ := Prod.ext heq (by rw [h₁.2, h₂.2, heq])
        exact hne_edge (by rw [hy_eq])
      refine ⟨y₁.1, y₂.1, hne_base, ?_, ?_⟩
      · simp [liftProj]
      · have hmem_rev : s(x, y₂) ∈ (SimpleGraph.Walk.cons h₁ p).reverse.edges := by
          rw [hrev]; simp
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev
        have hmap := List.mem_map_of_mem (f := Sym2.map (liftProj G)) hmem_rev
        simpa [SimpleGraph.Walk.edges_map, liftProj] using hmap

/-- **Universal Girth-Doubling Theorem for `edgeFlipLift`.**
For every finite simple graph `G` and `g : ℕ`, if `(g : ℕ∞) ≤ G.egirth`, then
`((2 * g : ℕ) : ℕ∞) ≤ (edgeFlipLift G).egirth`. -/
private lemma edgeFlipLift_egirth_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) :
    ((2 * g : ℕ) : ℕ∞) ≤ (edgeFlipLift G).egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro x W hW
  let w : G.Walk x.1 x.1 := W.map (liftProj G)
  let SE : Finset (Sym2 V) := w.edges.toFinset
  let Hw : SimpleGraph V :=
    { Adj := fun u v ↦ s(u, v) ∈ SE
      symm := fun u v h ↦ by dsimp only at h ⊢; rwa [Sym2.eq_swap]
      loopless := fun u h ↦ by
        have hm : s(u, u) ∈ w.edges := List.mem_toFinset.mp h
        exact G.loopless u (w.adj_of_mem_edges hm) }
  have hHw_le : Hw ≤ G := fun u v h ↦ w.adj_of_mem_edges (List.mem_toFinset.mp h)
  -- (1) `Hw` has at least one edge.
  have hHw_ne : ∃ a b, Hw.Adj a b := by
    obtain ⟨u₁, _, _, hm₁, _⟩ := edgeFlipLift_cycle_two_base_neighbors W hW
    exact ⟨x.1, u₁, List.mem_toFinset.mpr hm₁⟩
  -- (2) Every non-isolated vertex of `Hw` has degree `≥ 2`.
  have hHw_deg : ∀ v, (∃ u, Hw.Adj v u) → 2 ≤ Hw.degree v := by
    intro v ⟨u, hvu⟩
    have hm : s(v, u) ∈ w.edges := List.mem_toFinset.mp hvu
    have hv_supp : v ∈ w.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges w hm
    have hv_map : v ∈ W.support.map (liftProj G) := by
      rwa [← SimpleGraph.Walk.support_map]
    obtain ⟨z, hz_supp, hz_fst⟩ := List.mem_map.mp hv_map
    let W' := W.rotate hz_supp
    have hW'_cyc : W'.IsCycle := hW.rotate hz_supp
    obtain ⟨u₁, u₂, hne, hm₁, hm₂⟩ := edgeFlipLift_cycle_two_base_neighbors W' hW'_cyc
    have hperm : W'.edges.Perm W.edges := (SimpleGraph.Walk.rotate_edges W hz_supp).perm
    have hperm_w : (W'.map (liftProj G)).edges.Perm w.edges := by
      simpa only [SimpleGraph.Walk.edges_map, w] using hperm.map (Sym2.map (liftProj G))
    have h1 : s(v, u₁) ∈ SE := List.mem_toFinset.mpr (hperm_w.subset (by rw [← hz_fst]; exact hm₁))
    have h2 : s(v, u₂) ∈ SE := List.mem_toFinset.mpr (hperm_w.subset (by rw [← hz_fst]; exact hm₂))
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({u₁, u₂} : Finset V) ⊆ Hw.neighborFinset v := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset Hw v y).mpr h1
      · exact (SimpleGraph.mem_neighborFinset Hw v y).mpr h2
    calc 2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ (Hw.neighborFinset v).card := Finset.card_le_card hsub
  -- (3) `Hw` contains a cycle `c`, whose edge count gives `g ≤ c.length ≤ SE.card`.
  have hnotAcyc : ¬ Hw.IsAcyclic := not_isAcyclic_of_minDeg_two Hw hHw_ne hHw_deg
  obtain ⟨v₀, c, hc⟩ := by unfold SimpleGraph.IsAcyclic at hnotAcyc; push_neg at hnotAcyc; exact hnotAcyc
  have hcG : (c.mapLe hHw_le).IsCycle := hc.mapLe hHw_le
  have hg_le_c : g ≤ c.length := by
    have h1 : (g : ℕ∞) ≤ (c.mapLe hHw_le).length := SimpleGraph.le_egirth.mp hg v₀ (c.mapLe hHw_le) hcG
    simpa using h1
  have hc_le_SE : c.length ≤ SE.card := by
    have hsub : c.edges.toFinset ⊆ SE := by
      intro e he
      have hm := List.mem_toFinset.mp he
      induction e using Sym2.ind with
      | _ a b => exact c.adj_of_mem_edges hm
    have hcard : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
    rw [← hcard]
    exact Finset.card_le_card hsub
  -- (4) Every `e ∈ SE` appears an even positive number of times (`≥ 2`) in `w.edges`.
  have h2SE_le : 2 * SE.card ≤ w.edges.length := by
    have hsum : ∑ e ∈ SE, w.edges.count e = w.edges.length := by
      rw [← List.sum_toFinset_count_eq_length w.edges]
    have hge2 : ∀ e ∈ SE, 2 ≤ w.edges.count e := by
      intro e he
      have hpos : 0 < w.edges.count e := List.count_pos_iff.mpr (List.mem_toFinset.mp he)
      have heven : Even (w.edges.count e) := edgeFlipLift_closed_walk_even_count W e
      rcases heven with ⟨m, hm⟩; omega
    calc 2 * SE.card = ∑ _e ∈ SE, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ SE, w.edges.count e := Finset.sum_le_sum hge2
      _ = w.edges.length := hsum
  have hwlen : w.edges.length = W.length := by
    simp [w]
  exact_mod_cast (show 2 * g ≤ W.length by omega)


/-- Base complete bipartite graph `K_{d, d}` on `Bool × Fin d`, which is `d`-regular,
`2`-colorable, and admits the explicit perfect matching `(b, i) ↦ (!b, i)`. -/
private def completeBipartiteDD (d : ℕ) : SimpleGraph (Bool × Fin d) where
  Adj u v := u.1 ≠ v.1
  symm _ _ h := h.symm
  loopless _ h := h rfl

private instance completeBipartiteDD_decRel (d : ℕ) : DecidableRel (completeBipartiteDD d).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

private lemma completeBipartiteDD_degree (d : ℕ) (u : Bool × Fin d) :
    (completeBipartiteDD d).degree u = d := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin d))) (fun v _ ↦ v.2) ?_ ?_ ?_).trans (by simp)
  · intro _ _; exact Finset.mem_univ _
  · intro v₁ hv₁ v₂ hv₂ h
    have h1 : u.1 ≠ v₁.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hv₁
    have h2 : u.1 ≠ v₂.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hv₂
    have hb : v₁.1 = v₂.1 := by cases hu : u.1 <;> cases h1' : v₁.1 <;> cases h2' : v₂.1 <;> simp_all
    exact Prod.ext hb h
  · intro i _
    refine ⟨(!u.1, i), (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
    rcases u with ⟨b, j⟩; cases b <;> simp [completeBipartiteDD]

/-- Induction step: for any `t : ℕ` and `d ≥ 1`, there exists a finite nonempty `d`-regular
bipartite graph with a perfect matching and extended girth `≥ 3 * 2 ^ t`. -/
private lemma exists_regular_bipartite_matching_egirth_pow (d : ℕ) (hd : 1 ≤ d) :
    ∀ t : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      (∀ v, G.degree v = d) ∧
      (∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v) ∧
      (∃ mate : V → V, (∀ v, mate (mate v) = v) ∧ (∀ v, G.Adj v (mate v))) ∧
      ((3 * 2 ^ t : ℕ) : ℕ∞) ≤ G.egirth := by
  intro t
  induction t with
  | zero =>
    haveI : Nonempty (Bool × Fin d) := ⟨(false, ⟨0, by omega⟩)⟩
    refine ⟨Bool × Fin d, inferInstance, inferInstance, inferInstance,
      completeBipartiteDD d, inferInstance, completeBipartiteDD_degree d,
      ⟨Prod.fst, fun _ _ h ↦ h⟩,
      ⟨fun u ↦ (!u.1, u.2), fun ⟨b, i⟩ ↦ by cases b <;> rfl, fun ⟨b, i⟩ ↦ by cases b <;> simp [completeBipartiteDD]⟩, ?_⟩
    simpa using (SimpleGraph.three_le_egirth (G := completeBipartiteDD d))
  | succ t ih =>
    classical
    obtain ⟨V, _, _, hne, G, _, hdeg, ⟨col, hcol⟩, ⟨mate, hinv, hadj⟩, hg⟩ := ih
    obtain ⟨v₀⟩ := hne
    haveI : Nonempty (LiftV V) := ⟨(v₀, fun _ ↦ false)⟩
    obtain ⟨lmate, hlinv, hladj⟩ := edgeFlipLift_matching mate hinv hadj
    refine ⟨LiftV V, inferInstance, inferInstance, inferInstance,
      edgeFlipLift G, inferInstance,
      fun x ↦ by rw [edgeFlipLift_degree]; exact hdeg x.1,
      ⟨fun x ↦ col x.1, fun x y h ↦ hcol x.1 y.1 h.1⟩,
      ⟨lmate, hlinv, hladj⟩, ?_⟩
    have h2 := edgeFlipLift_egirth_ge G hg
    have heq : 2 * (3 * 2 ^ t) = 3 * 2 ^ (t + 1) := by ring
    rwa [heq] at h2

/-- Connected component extraction: for every `d ≥ 1` and `g : ℕ`, there exists a finite,
connected, `d`-regular, bipartite graph with a perfect matching and extended girth `≥ g`. -/
theorem exists_connected_regular_bipartite_matching_of_girth_ge (d : ℕ) (hd : 1 ≤ d) (g : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v = d) ∧
      (∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v) ∧
      (∃ mate : V → V, (∀ v, mate (mate v) = v) ∧ (∀ v, G.Adj v (mate v))) ∧
      (g : ℕ∞) ≤ G.egirth := by
  classical
  have hpow : g ≤ 3 * 2 ^ g := by
    have : g < 2 ^ g := Nat.lt_two_pow_self
    omega
  obtain ⟨V, _, _, ⟨v₀⟩, G, _, hdeg, ⟨col, hcol⟩, ⟨mate, hinv, hadj⟩, hg⟩ :=
    exists_regular_bipartite_matching_egirth_pow d hd g
  let c : G.ConnectedComponent := G.connectedComponentMk v₀
  let C : SimpleGraph c.supp := c.toSimpleGraph
  have hmem_adj : ∀ {u : c.supp} {w : V}, G.Adj u.1 w → w ∈ c.supp := by
    intro u w huw
    change G.connectedComponentMk w = c
    rw [← u.2]
    exact SimpleGraph.ConnectedComponent.eq.mpr huw.symm.reachable
  refine ⟨c.supp, inferInstance, inferInstance, C, inferInstance, c.connected_toSimpleGraph, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hdeg u.1, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      exact (SimpleGraph.mem_neighborFinset G u.1 w.1).mpr
        ((SimpleGraph.mem_neighborFinset C u w).mp hw)
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro w hw
      have huw : G.Adj u.1 w := (SimpleGraph.mem_neighborFinset G u.1 w).mp hw
      exact ⟨⟨w, hmem_adj huw⟩, (SimpleGraph.mem_neighborFinset C u _).mpr huw, rfl⟩
  · exact ⟨fun u ↦ col u.1, fun u v h ↦ hcol u.1 v.1 h⟩
  · refine ⟨fun u ↦ ⟨mate u.1, hmem_adj (hadj u.1)⟩, ?_, fun u ↦ hadj u.1⟩
    intro u; exact Subtype.ext (hinv u.1)
  · rw [SimpleGraph.le_egirth]
    intro u W hW
    have hW' : (W.map c.toSimpleGraph_hom).IsCycle :=
      (SimpleGraph.Walk.map_isCycle_iff_of_injective Subtype.val_injective).mpr hW
    have h1 := SimpleGraph.le_egirth.mp hg u.1 (W.map c.toSimpleGraph_hom) hW'
    have h2 : (g : ℕ∞) ≤ ((3 * 2 ^ g : ℕ) : ℕ∞) := by exact_mod_cast hpow
    simpa using le_trans h2 h1

end GirthDoublingLift

section HighGirthExtremals

/-- The odd cycle `C_{2s+1}` on `Fin (2 * s + 1)`. -/
private def oddCycleGraph (s : ℕ) : SimpleGraph (Fin (2 * s + 1)) where
  Adj a b := a ≠ b ∧ (b = a + 1 ∨ a = b + 1)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

private instance oddCycleGraph_decRel (s : ℕ) : DecidableRel (oddCycleGraph s).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ (b = a + 1 ∨ a = b + 1)))

private lemma oddCycleGraph_connected (s : ℕ) : (oddCycleGraph s).Connected := by
  haveI : Nonempty (Fin (2 * s + 1)) := ⟨0⟩
  have hreach : ∀ n : ℕ, (hn : n < 2 * s + 1) →
      (oddCycleGraph s).Reachable 0 ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hadj : (oddCycleGraph s).Adj ⟨n, by omega⟩ ⟨n + 1, hn⟩ := by
        refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, Or.inl ?_⟩
        ext
        simp only [Fin.val_add, Fin.val_one']
        by_cases hs : s = 0
        · omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * s + 1), Nat.mod_eq_of_lt hn]
      exact hprev.trans hadj.reachable
  exact ⟨fun a b ↦ (hreach a.val a.isLt).symm.trans (hreach b.val b.isLt)⟩

private lemma oddCycleGraph_degree {s : ℕ} (hs : 1 ≤ s) (a : Fin (2 * s + 1)) :
    (oddCycleGraph s).degree a = 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (oddCycleGraph s).neighborFinset a = {a + 1, a - 1} := by
    ext b
    simp only [SimpleGraph.mem_neighborFinset, oddCycleGraph, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | h⟩; exact Or.inl rfl; exact Or.inr (eq_sub_of_add_eq h.symm)
    · rintro (rfl | rfl)
      · exact ⟨fun h ↦ cycNext_ne_self hs a (by rw [cycNext_eq_add_one]; exact h.symm), Or.inl rfl⟩
      · exact ⟨fun h ↦ cycPrev_ne_self hs a (by rw [cycPrev_eq_sub_one]; exact h.symm),
          Or.inr (sub_add_cancel a 1).symm⟩
  rw [heq]
  exact Finset.card_pair (fin_odd_add1_ne_sub1 hs a)

private lemma oddCycleGraph_colorable3 {s : ℕ} (hs : 1 ≤ s) :
    (oddCycleGraph s).Colorable 3 := by
  let col : Fin (2 * s + 1) → Fin 3 := fun r ↦
    if r.val = 2 * s then 2 else if r.val % 2 = 0 then 0 else 1
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro a b hab
  have hstep : ∀ x y : Fin (2 * s + 1), y = x + 1 → col x ≠ col y := by
    intro x y hy
    have h1lt : 1 < 2 * s + 1 := by omega
    have hyval : y.val = (x.val + 1) % (2 * s + 1) := by
      have := congrArg Fin.val hy
      simpa [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt] using this
    by_cases hxlast : x.val = 2 * s
    · have hy0 : y.val = 0 := by rw [hyval, hxlast, Nat.mod_self]
      have hne : (0 : ℕ) ≠ 2 * s := by omega
      simp [col, hxlast, hy0, hne]
    · have hys : y.val = x.val + 1 := by rw [hyval, Nat.mod_eq_of_lt (by omega)]
      by_cases hylast : y.val = 2 * s
      · simp [col, hxlast, hylast]; split_ifs <;> decide
      · simp only [col, if_neg hxlast, if_neg hylast]
        by_cases hp : x.val % 2 = 0
        · have hp' : y.val % 2 ≠ 0 := by omega
          simp [hp, hp']
        · have hp' : y.val % 2 = 0 := by omega
          simp [hp, hp']
  rcases hab.2 with h | h
  · exact hstep a b h
  · exact (hstep b a h).symm

/-- Every cycle in a connected `2`-regular graph visits all vertices, so `C_{2s+1}` has
extended girth `≥ 2s + 1`. -/
private lemma oddCycleGraph_egirth_ge {s : ℕ} (hs : 1 ≤ s) :
    ((2 * s + 1 : ℕ) : ℕ∞) ≤ (oddCycleGraph s).egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro a W hW
  let S : Finset (Fin (2 * s + 1)) := W.support.toFinset
  have hS_closed : ∀ u ∈ S, ∀ v, (oddCycleGraph s).Adj u v → v ∈ S := by
    intro u hu v huv
    have hu_supp : u ∈ W.support := List.mem_toFinset.mp hu
    let W' := W.rotate hu_supp
    have hW' : W'.IsCycle := hW.rotate hu_supp
    cases hW'_eq : W' with
    | nil => rw [hW'_eq] at hW'; exact absurd hW' SimpleGraph.Walk.IsCycle.not_of_nil
    | @cons _ y₁ _ h₁ p =>
      have hrev_cyc : (SimpleGraph.Walk.cons h₁ p).reverse.IsCycle := by
        rw [← hW'_eq]; exact hW'.reverse
      cases hrev : (SimpleGraph.Walk.cons h₁ p).reverse with
      | nil => rw [hrev] at hrev_cyc; exact absurd hrev_cyc SimpleGraph.Walk.IsCycle.not_of_nil
      | @cons _ y₂ _ h₂ q =>
        have hlen : 3 ≤ (SimpleGraph.Walk.cons h₁ p).length := by
          rw [← hW'_eq]; exact hW'.three_le_length
        have hnodup : (SimpleGraph.Walk.cons h₁ p).edges.Nodup := by
          rw [← hW'_eq]; exact hW'.edges_nodup
        have hne12 : y₁ ≠ y₂ := by
          intro heq
          have hrev_edges : (SimpleGraph.Walk.cons h₁ p).edges.reverse = s(u, y₂) :: q.edges := by
            rw [← SimpleGraph.Walk.edges_reverse, hrev]; rfl
          have hlenE : 3 ≤ (SimpleGraph.Walk.cons h₁ p).edges.length := by
            rw [SimpleGraph.Walk.length_edges]; exact hlen
          have hlast : (SimpleGraph.Walk.cons h₁ p).edges.getLast (by simp) = s(u, y₂) := by
            have h3 : (SimpleGraph.Walk.cons h₁ p).edges.reverse.head? = (s(u, y₂) :: q.edges).head? :=
              congrArg List.head? hrev_edges
            rw [List.head?_reverse, List.head?_cons, List.getLast?_eq_some_getLast (by simp)] at h3
            exact Option.some.inj h3
          have hidx : (⟨0, by omega⟩ : Fin (SimpleGraph.Walk.cons h₁ p).edges.length) =
              ⟨(SimpleGraph.Walk.cons h₁ p).edges.length - 1, by omega⟩ := by
            apply (List.nodup_iff_injective_getElem.mp hnodup)
            change (SimpleGraph.Walk.cons h₁ p).edges[0] =
              (SimpleGraph.Walk.cons h₁ p).edges[(SimpleGraph.Walk.cons h₁ p).edges.length - 1]
            rw [← List.getLast_eq_getElem (by simp), hlast]
            exact congrArg (fun z ↦ s(u, z)) heq
          have hval : 0 = (SimpleGraph.Walk.cons h₁ p).edges.length - 1 := congrArg Fin.val hidx
          omega
        -- Since `deg(u) = 2`, `{y₁, y₂}` exhausts `neighborFinset u`, so `v = y₁ ∨ v = y₂`.
        have hsub : ({y₁, y₂} : Finset (Fin (2 * s + 1))) ⊆ (oddCycleGraph s).neighborFinset u := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h₁
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h₂
        have heq_nb : ({y₁, y₂} : Finset (Fin (2 * s + 1))) = (oddCycleGraph s).neighborFinset u := by
          refine Finset.eq_of_subset_of_card_le hsub ?_
          rw [SimpleGraph.card_neighborFinset_eq_degree, oddCycleGraph_degree hs u,
            Finset.card_pair hne12]
        have hv_mem : v ∈ ({y₁, y₂} : Finset (Fin (2 * s + 1))) := by
          rw [heq_nb]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
        have hperm := (SimpleGraph.Walk.rotate_edges W hu_supp).perm
        have hmem_W : ∀ z, s(u, z) ∈ W'.edges → z ∈ S := by
          intro z hz
          have hm : s(u, z) ∈ W.edges := hperm.subset hz
          exact List.mem_toFinset.mpr (W.snd_mem_support_of_mem_edges hm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact hmem_W v (by rw [hW'_eq]; simp)
        · have hy2 : s(u, v) ∈ (SimpleGraph.Walk.cons h₁ p).reverse.edges := by rw [hrev]; simp
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hy2
          exact hmem_W v (by rw [hW'_eq]; exact hy2)
  have hS_univ : S = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hreach : (oddCycleGraph s).Reachable a x := (oddCycleGraph_connected s) a x
    obtain ⟨p⟩ := hreach
    have hstep : ∀ {u w : Fin (2 * s + 1)}, (oddCycleGraph s).Walk u w → u ∈ S → w ∈ S := by
      intro u w q
      induction q with
      | nil => exact id
      | @cons x₁ y₁ z₁ hxy _ ih => intro hx; exact ih (hS_closed x₁ hx y₁ hxy)
    exact hstep p (List.mem_toFinset.mpr W.start_mem_support)
  have htail_sub : S ⊆ W.support.tail.toFinset := by
    intro x hx
    have hxm : x ∈ W.support := List.mem_toFinset.mp hx
    cases W with
    | nil => exact absurd hW SimpleGraph.Walk.IsCycle.not_of_nil
    | @cons _ b _ h p =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hxm
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_toFinset]
      rcases hxm with rfl | hp
      · exact p.end_mem_support
      · exact hp
  have hle : 2 * s + 1 ≤ W.length := by
    calc 2 * s + 1 = Fintype.card (Fin (2 * s + 1)) := (Fintype.card_fin _).symm
      _ = S.card := by rw [hS_univ, Finset.card_univ]
      _ ≤ W.support.tail.toFinset.card := Finset.card_le_card htail_sub
      _ ≤ W.support.tail.length := List.toFinset_card_le _
      _ = W.length := by simp [SimpleGraph.Walk.length_support]
  exact_mod_cast hle

private lemma oddCycleGraph_threshold {s : ℕ} (hs : 1 ≤ s) :
    graphThreshold (oddCycleGraph s) = 2 := by
  have hle : graphThreshold (oddCycleGraph s) ≤ 2 := by
    have h1 := hg_graphThreshold_le_of_degree (oddCycleGraph s) (Δ := 2)
      (fun v ↦ le_of_eq (oddCycleGraph_degree hs v))
    omega
  have hnot : ¬ GraphBound (oddCycleGraph s) 1 := by
    refine not_graphBound_of_oddCycle_pad_matching_minDeg hs (by omega)
      id Function.injective_id (fun r ↦ ⟨fun h ↦ cycNext_ne_self hs r (by rw [cycNext_eq_add_one]; exact h.symm), Or.inl rfl⟩)
      (fun _ ↦ by simp) id
      (fun x hx ↦ absurd rfl (hx x))
      (fun x hx ↦ absurd rfl (hx x))
      (fun x hx ↦ absurd rfl (hx x))
      (fun x hx ↦ absurd rfl (hx x))
  have hge : 2 ≤ graphThreshold (oddCycleGraph s) := by
    by_contra hlt; push_neg at hlt
    exact hnot ((graphThreshold_spec (oddCycleGraph s)).2.of_le (by omega))
  omega

/-- Deleting one edge from a connected `d`-regular bipartite graph (`d ≥ 2`) preserves
connectedness (by bipartite handshaking modulo `d`). -/
private lemma deleteOneEdge_connected_of_regular_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hconn : D.Connected) (hdeg : ∀ v, D.degree v = d)
    (col : V → Bool) (hcol : ∀ u v, D.Adj u v → col u ≠ col v)
    (u₀ v₀ : V) (huv : D.Adj u₀ v₀) :
    (D.deleteEdges {s(u₀, v₀)}).Connected := by
  classical
  let D₀ := D.deleteEdges {s(u₀, v₀)}
  haveI : Nonempty V := ⟨u₀⟩
  -- It suffices to show `D₀.Reachable u₀ v₀`, since any `D`-walk can replace edge `{u₀, v₀}` by that path.
  have hreach_uv : D₀.Reachable u₀ v₀ := by
    by_contra hnot
    let U : Finset V := Finset.univ.filter fun x ↦ D₀.Reachable u₀ x
    have hu₀_U : u₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    have hv₀_nU : v₀ ∉ U := fun h ↦ hnot (Finset.mem_filter.mp h).2
    let A : Finset V := U.filter fun x ↦ col x = col u₀
    let B : Finset V := U.filter fun x ↦ col x ≠ col u₀
    -- Every `D₀`-edge with one endpoint in `U` has both endpoints in `U` and connects `A` to `B`.
    have hU_closed : ∀ x ∈ U, ∀ y, D₀.Adj x y → y ∈ U := fun x hx y hxy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hxy.reachable⟩
    -- Count ordered `D₀`-edges from `A` to `B` vs from `B` to `A`: they are equal!
    have hsum_eq : ∑ x ∈ A, D₀.degree x = ∑ y ∈ B, D₀.degree y := by
      let EAB : Finset (V × V) := (A ×ˢ B).filter fun p ↦ D₀.Adj p.1 p.2
      let EBA : Finset (V × V) := (B ×ˢ A).filter fun p ↦ D₀.Adj p.1 p.2
      have hAB_card : EAB.card = ∑ x ∈ A, D₀.degree x := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
          (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          have hp1 := (Finset.mem_filter.mp hp).2
          have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          rw [hp1] at hadj; exact (SimpleGraph.mem_neighborFinset D₀ x p.2).mpr hadj
        · intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
        · intro y hy
          have hxy : D₀.Adj x y := (SimpleGraph.mem_neighborFinset D₀ x y).mp hy
          have hyU : y ∈ U := hU_closed x (Finset.mem_filter.mp hx).1 y hxy
          have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hyU, fun h ↦
            hcol x y hxy.1 ((Finset.mem_filter.mp hx).2.trans h.symm)⟩
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hx, hyB⟩, hxy⟩, rfl⟩, rfl⟩
      have hBA_card : EBA.card = ∑ y ∈ B, D₀.degree y := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := B)
          (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          have hp1 := (Finset.mem_filter.mp hp).2
          have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          rw [hp1] at hadj; exact (SimpleGraph.mem_neighborFinset D₀ y p.2).mpr hadj
        · intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
        · intro x hx
          have hyx : D₀.Adj y x := (SimpleGraph.mem_neighborFinset D₀ y x).mp hx
          have hxU : x ∈ U := hU_closed y (Finset.mem_filter.mp hy).1 x hyx
          have hxA : x ∈ A := by
            refine Finset.mem_filter.mpr ⟨hxU, ?_⟩
            have hc1 : col y ≠ col u₀ := (Finset.mem_filter.mp hy).2
            have hc2 : col y ≠ col x := hcol y x hyx.1
            cases hcu : col u₀ <;> cases hcy : col y <;> cases hcx : col x <;> simp_all
          exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hy, hxA⟩, hyx⟩, rfl⟩, rfl⟩
      have hswap : EAB.card = EBA.card := by
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, (Finset.mem_filter.mp hp).2.symm⟩
        · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p hp
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          exact ⟨(p.2, p.1), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, (Finset.mem_filter.mp hp).2.symm⟩, rfl⟩
      omega
    -- Compute `D₀.degree` on `A` and `B`: `u₀ ∈ A` has degree `d - 1`, every other vertex in `U` has degree `d`.
    have hdeg_other : ∀ x ∈ U, x ≠ u₀ → D₀.degree x = d := by
      intro x hx hxu
      have hxv : x ≠ v₀ := fun h ↦ hv₀_nU (h ▸ hx)
      rw [← hdeg x, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [SimpleGraph.mem_neighborFinset, D₀, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff, and_iff_left_iff_imp]
      intro _; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hxu rfl
      · exact hxv rfl
    have hdeg_u₀ : D₀.degree u₀ = d - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : D₀.neighborFinset u₀ = (D.neighborFinset u₀).erase v₀ := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, D₀,
          SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨hadj, hne⟩
          exact ⟨fun hw ↦ hne (Or.inl ⟨trivial, hw⟩), hadj⟩
        · rintro ⟨hne, hadj⟩
          exact ⟨hadj, fun h ↦ h.elim (fun h' ↦ hne h'.2) (fun h' ↦ D.ne_of_adj huv h'.1)⟩
      rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset D u₀ v₀).mpr huv),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg u₀]
    have hsumA : ∑ x ∈ A, D₀.degree x = A.card * d - 1 := by
      have hu₀_A : u₀ ∈ A := Finset.mem_filter.mpr ⟨hu₀_U, rfl⟩
      rw [← Finset.add_sum_erase _ _ hu₀_A, hdeg_u₀]
      have hrest : ∑ x ∈ A.erase u₀, D₀.degree x = (A.erase u₀).card * d := by
        calc ∑ x ∈ A.erase u₀, D₀.degree x
            = ∑ _x ∈ A.erase u₀, d := Finset.sum_congr rfl fun x hx ↦
                hdeg_other x (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
          _ = (A.erase u₀).card * d := by rw [Finset.sum_const, smul_eq_mul]
      rw [hrest, Finset.card_erase_of_mem hu₀_A]
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u₀, hu₀_A⟩
      have hmul : (A.card - 1) * d + d = A.card * d := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos]
      omega
    have hsumB : ∑ y ∈ B, D₀.degree y = B.card * d := by
      calc ∑ y ∈ B, D₀.degree y
          = ∑ _y ∈ B, d := Finset.sum_congr rfl fun y hy ↦
              hdeg_other y (Finset.mem_filter.mp hy).1 (fun h ↦ (Finset.mem_filter.mp hy).2 (by rw [h]))
        _ = B.card * d := by rw [Finset.sum_const, smul_eq_mul]
    have hmod : (A.card * d - 1) % d = (B.card * d) % d := by rw [← hsumA, ← hsumB, hsum_eq]
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀_U, rfl⟩⟩
    have h1 : (A.card * d - 1) % d = d - 1 := by
      have heq : A.card * d - 1 = (A.card - 1) * d + (d - 1) := by
        have : (A.card - 1) * d + d = A.card * d := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hApos]
        omega
      rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.mul_mod_left] at hmod
    omega
  -- Now lift any `D`-walk to `D₀.Reachable`.
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨p⟩ := hconn a b
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    have hstep : D₀.Reachable x y := by
      by_cases he : s(x, y) = s(u₀, v₀)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach_uv
        · exact hreach_uv.symm
      · exact SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩)
    exact hstep.trans ih


/-- Vertex type for the arbitrary-girth connected `2k`-regular `3`-colorable extremal graph (`k ≥ 2`):
an odd cycle `Fin (2 * s + 1)` of party vertices, plus `(2 * s + 1) * (k - 1)` vertex-disjoint copies
of `D - {u₀, v₀}`. -/
private abbrev HGVert (s k : ℕ) (V : Type*) :=
  Fin (2 * s + 1) ⊕ (Fin (2 * s + 1) × Fin (k - 1) × V)

private def hgAdj (s k : ℕ) {V : Type*} [DecidableEq V] (D : SimpleGraph V) (u₀ v₀ : V) :
    HGVert s k V → HGVert s k V → Prop
  | Sum.inl r₁, Sum.inl r₂ => (oddCycleGraph s).Adj r₁ r₂
  | Sum.inl r, Sum.inr (r', _, x) => r = r' ∧ (x = u₀ ∨ x = v₀)
  | Sum.inr (r', _, x), Sum.inl r => r = r' ∧ (x = u₀ ∨ x = v₀)
  | Sum.inr (r₁, j₁, x), Sum.inr (r₂, j₂, y) =>
      r₁ = r₂ ∧ j₁ = j₂ ∧ (D.deleteEdges {s(u₀, v₀)}).Adj x y

private def hgGraph (s k : ℕ) {V : Type*} [DecidableEq V] (D : SimpleGraph V) (u₀ v₀ : V) :
    SimpleGraph (HGVert s k V) where
  Adj := hgAdj s k D u₀ v₀
  symm u v h := by
    rcases u with r₁ | ⟨r₁, j₁, x₁⟩ <;> rcases v with r₂ | ⟨r₂, j₂, x₂⟩ <;> simp only [hgAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  loopless u h := by
    rcases u with r | ⟨r, j, x⟩ <;> simp only [hgAdj] at h
    · exact (oddCycleGraph s).loopless r h
    · exact (D.deleteEdges {s(u₀, v₀)}).loopless x h.2.2

private lemma hgGraph_connected {s k : ℕ} {V : Type*} [DecidableEq V]
    (D : SimpleGraph V) (u₀ v₀ : V) (hD₀ : (D.deleteEdges {s(u₀, v₀)}).Connected) :
    (hgGraph s k D u₀ v₀).Connected := by
  haveI : Nonempty (HGVert s k V) := ⟨Sum.inl 0⟩
  have hB : ∀ r : Fin (2 * s + 1), (hgGraph s k D u₀ v₀).Reachable (Sum.inl 0) (Sum.inl r) := by
    intro r
    obtain ⟨p⟩ := oddCycleGraph_connected s 0 r
    refine ⟨p.map ⟨Sum.inl, fun h ↦ h⟩⟩
  have h0 : ∀ v : HGVert s k V, (hgGraph s k D u₀ v₀).Reachable (Sum.inl 0) v := by
    intro v
    rcases v with r | ⟨r, j, x⟩
    · exact hB r
    · have h1 : (hgGraph s k D u₀ v₀).Adj (Sum.inl r) (Sum.inr (r, j, u₀)) := ⟨rfl, Or.inl rfl⟩
      obtain ⟨q⟩ := hD₀ u₀ x
      let emb : D.deleteEdges {s(u₀, v₀)} →g hgGraph s k D u₀ v₀ :=
        ⟨fun y ↦ Sum.inr (r, j, y), fun h ↦ ⟨rfl, rfl, h⟩⟩
      have h2 : (hgGraph s k D u₀ v₀).Reachable (Sum.inr (r, j, u₀)) (Sum.inr (r, j, x)) :=
        ⟨q.map emb⟩
      exact (hB r).trans (h1.reachable.trans h2)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private lemma hgGraph_colorable3 {s k : ℕ} (hs : 1 ≤ s) {V : Type*} [DecidableEq V]
    (D : SimpleGraph V) (u₀ v₀ : V)
    (col : V → Bool) (hcol : ∀ x y, D.Adj x y → col x ≠ col y) :
    (hgGraph s k D u₀ v₀).Colorable 3 := by
  obtain ⟨cB⟩ := oddCycleGraph_colorable3 hs
  let f : HGVert s k V → Fin 3 := fun
    | Sum.inl r => cB r
    | Sum.inr (r, _, x) => if col x then cB r + 1 else cB r + 2
  have hne1 : ∀ c : Fin 3, c ≠ c + 1 := by decide
  have hne2 : ∀ c : Fin 3, c ≠ c + 2 := by decide
  have hne12 : ∀ c : Fin 3, c + 1 ≠ c + 2 := by decide
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro u v huv
  rcases u with r₁ | ⟨r₁, j₁, x₁⟩ <;> rcases v with r₂ | ⟨r₂, j₂, x₂⟩ <;> simp only [hgGraph, hgAdj] at huv
  · exact cB.valid huv
  · rcases huv with ⟨rfl, _⟩
    dsimp only [f]; split_ifs
    · exact hne1 (cB r₁)
    · exact hne2 (cB r₁)
  · rcases huv with ⟨rfl, _⟩
    dsimp only [f]; split_ifs
    · exact (hne1 (cB r₂)).symm
    · exact (hne2 (cB r₂)).symm
  · rcases huv with ⟨rfl, rfl, hadj⟩
    have hc := hcol x₁ x₂ hadj.1
    dsimp only [f]
    cases h1 : col x₁ <;> cases h2 : col x₂ <;> simp_all

private lemma hgGraph_degree {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj] (u₀ v₀ : V) (huv : D.Adj u₀ v₀)
    (hdeg : ∀ x, D.degree x = 2 * k) [DecidableRel (hgGraph s k D u₀ v₀).Adj]
    (w : HGVert s k V) :
    (hgGraph s k D u₀ v₀).degree w = 2 * k := by
  classical
  let D₀ := D.deleteEdges {s(u₀, v₀)}
  have hne_uv : u₀ ≠ v₀ := D.ne_of_adj huv
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases w with r | ⟨r, j, x⟩
  · let A : Finset (HGVert s k V) := {Sum.inl (r + 1), Sum.inl (r - 1)}
    let B : Finset (HGVert s k V) := Finset.univ.image fun j : Fin (k - 1) ↦ Sum.inr (r, j, u₀)
    let C : Finset (HGVert s k V) := Finset.univ.image fun j : Fin (k - 1) ↦ Sum.inr (r, j, v₀)
    have heq : (hgGraph s k D u₀ v₀).neighborFinset (Sum.inl r) = A ∪ B ∪ C := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, C,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      rcases y with r' | ⟨r', j', x'⟩
      · simp only [hgGraph, hgAdj, oddCycleGraph, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
        constructor
        · rintro ⟨_, rfl | h⟩; exact Or.inl rfl; exact Or.inr (eq_sub_of_add_eq h.symm)
        · rintro (rfl | rfl)
          · exact ⟨fun h ↦ cycNext_ne_self hs r (by rw [cycNext_eq_add_one]; exact h.symm), Or.inl rfl⟩
          · exact ⟨fun h ↦ cycPrev_ne_self hs r (by rw [cycPrev_eq_sub_one]; exact h.symm),
              Or.inr (sub_add_cancel r 1).symm⟩
      · simp only [hgGraph, hgAdj, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
        constructor
        · rintro ⟨rfl, rfl | rfl⟩
          · exact Or.inl ⟨j', rfl, rfl, rfl⟩
          · exact Or.inr ⟨j', rfl, rfl, rfl⟩
        · rintro (⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩)
          · exact ⟨rfl, Or.inl rfl⟩
          · exact ⟨rfl, Or.inr rfl⟩
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro y h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h <;> cases h
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro y h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h <;> cases h
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro y h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      exact hne_uv (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2.symm
    have hA : A.card = 2 := Finset.card_pair (fun h ↦ fin_odd_add1_ne_sub1 hs r (Sum.inl.inj h))
    have hB : B.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1)]
      simp
    have hC : C.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1)]
      simp
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB, hA, hB, hC]; omega
  · let inner : Finset (HGVert s k V) :=
      (D₀.neighborFinset x).image fun y ↦ Sum.inr (r, j, y)
    have hinner_card : inner.card = D₀.degree x := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2),
        SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hxu : x = u₀ ∨ x = v₀
    · have hD₀_deg : D₀.degree x = 2 * k - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        rcases hxu with rfl | rfl
        · have heq : D₀.neighborFinset x = (D.neighborFinset x).erase v₀ := by
            ext y
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, D₀,
              SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
            constructor
            · rintro ⟨hadj, hne⟩; exact ⟨fun hy ↦ hne (Or.inl ⟨trivial, hy⟩), hadj⟩
            · rintro ⟨hne, hadj⟩
              exact ⟨hadj, fun h ↦ h.elim (fun h' ↦ hne h'.2) (fun h' ↦ hne_uv h'.1)⟩
          rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset D x v₀).mpr huv),
            SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
        · have heq : D₀.neighborFinset x = (D.neighborFinset x).erase u₀ := by
            ext y
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, D₀,
              SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
            constructor
            · rintro ⟨hadj, hne⟩; exact ⟨fun hy ↦ hne (Or.inr ⟨trivial, hy⟩), hadj⟩
            · rintro ⟨hne, hadj⟩
              exact ⟨hadj, fun h ↦ h.elim (fun h' ↦ hne_uv.symm h'.1) (fun h' ↦ hne h'.2)⟩
          rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset D x u₀).mpr huv.symm),
            SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
      have heq : (hgGraph s k D u₀ v₀).neighborFinset (Sum.inr (r, j, x)) = insert (Sum.inl r) inner := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, inner, Finset.mem_image]
        rcases y with r' | ⟨r', j', y'⟩
        · simp only [hgGraph, hgAdj, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hxu⟩⟩
        · simp only [hgGraph, hgAdj, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
          constructor
          · rintro ⟨rfl, rfl, hadj⟩; exact ⟨y', hadj, rfl, rfl, rfl⟩
          · rintro ⟨y₁, hy₁, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hy₁⟩
      have hnmem : Sum.inl r ∉ inner := by
        intro h; obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases h'
      rw [heq, Finset.card_insert_of_notMem hnmem, hinner_card, hD₀_deg]; omega
    · have hD₀_deg : D₀.degree x = 2 * k := by
        rw [← hdeg x, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext y
        simp only [SimpleGraph.mem_neighborFinset, D₀, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
        intro _; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hxu (Or.inl rfl)
        · exact hxu (Or.inr rfl)
      have heq : (hgGraph s k D u₀ v₀).neighborFinset (Sum.inr (r, j, x)) = inner := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, inner, Finset.mem_image]
        rcases y with r' | ⟨r', j', y'⟩
        · simp only [hgGraph, hgAdj, reduceCtorEq, and_false, exists_false, iff_false]
          intro h; exact hxu h.2
        · simp only [hgGraph, hgAdj, Sum.inr.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, hadj⟩; exact ⟨y', hadj, rfl, rfl, rfl⟩
          · rintro ⟨y₁, hy₁, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hy₁⟩
      rw [heq, hinner_card, hD₀_deg]

private lemma hgGraph_not_bound {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj] (u₀ v₀ : V) (huv : D.Adj u₀ v₀)
    (hdeg : ∀ x, D.degree x = 2 * k)
    (mate : V → V) (hinv : ∀ x, mate (mate x) = x) (hadj : ∀ x, D.Adj x (mate x))
    (hne_mate : v₀ ≠ mate u₀) [DecidableRel (hgGraph s k D u₀ v₀).Adj] :
    ¬ GraphBound (hgGraph s k D u₀ v₀) k := by
  classical
  let G := hgGraph s k D u₀ v₀
  let D₀ := D.deleteEdges {s(u₀, v₀)}
  have hmate_D₀ : ∀ x, D₀.Adj x (mate x) := by
    intro x
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj x, fun h ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact hne_mate hm.symm
    · have := congrArg mate hm; rw [hinv x] at this; exact hne_mate this
  let lmate : HGVert s k V → HGVert s k V := fun
    | Sum.inl r => Sum.inl r
    | Sum.inr (r, j, x) => Sum.inr (r, j, mate x)
  refine not_graphBound_of_oddCycle_pad_matching_minDeg (G := G) hs (by omega)
    Sum.inl (fun _ _ h ↦ Sum.inl.inj h)
    (fun r ↦ ⟨fun h ↦ cycNext_ne_self hs r (by rw [cycNext_eq_add_one]; exact h.symm), Or.inl rfl⟩)
    ?_ lmate ?_ ?_ ?_ ?_
  · intro r
    let B : Finset (HGVert s k V) := Finset.univ.image fun j : Fin (k - 1) ↦ Sum.inr (r, j, u₀)
    let C : Finset (HGVert s k V) := Finset.univ.image fun j : Fin (k - 1) ↦ Sum.inr (r, j, v₀)
    have hsub : B ∪ C ⊆ Finset.univ.filter fun x ↦ (∀ t, x ≠ Sum.inl t) ∧ G.Adj (Sum.inl r) x := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hx with hB | hC
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
        exact ⟨fun _ h ↦ Sum.noConfusion h, ⟨rfl, Or.inl rfl⟩⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
        exact ⟨fun _ h ↦ Sum.noConfusion h, ⟨rfl, Or.inr rfl⟩⟩
    have hdisj : Disjoint B C := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      exact D.ne_of_adj huv (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2.symm
    have hBc : B.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1)]; simp
    have hCc : C.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1)]; simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hBc, hCc] at hle; omega
  · intro x hx r
    rcases x with t | ⟨r', j', y⟩
    · exact absurd rfl (hx t)
    · exact Sum.noConfusion
  · intro x hx
    rcases x with t | ⟨r', j', y⟩
    · exact absurd rfl (hx t)
    · dsimp only [lmate]; rw [hinv y]
  · intro x hx
    rcases x with t | ⟨r', j', y⟩
    · exact absurd rfl (hx t)
    · exact ⟨rfl, rfl, hmate_D₀ y⟩
  · intro x hx
    rcases x with t | ⟨r, j, y⟩
    · exact absurd rfl (hx t)
    · let S : Finset (HGVert s k V) :=
        ((D₀.neighborFinset y).erase (mate y)).image fun z ↦ Sum.inr (r, j, z)
      have hsub : S ⊆ Finset.univ.filter fun z ↦
          (∀ t, z ≠ Sum.inl t) ∧ G.Adj (Sum.inr (r, j, y)) z ∧ z ≠ lmate (Sum.inr (r, j, y)) := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hne, hadjw⟩ := Finset.mem_erase.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h ↦ Sum.noConfusion h,
          ⟨rfl, rfl, (SimpleGraph.mem_neighborFinset D₀ y w).mp hadjw⟩, ?_⟩
        intro h; exact hne (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
      have hScard : S.card = D₀.degree y - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2),
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset D₀ y (mate y)).mpr (hmate_D₀ y)),
          SimpleGraph.card_neighborFinset_eq_degree]
      have hD₀_ge : 2 * k - 1 ≤ D₀.degree y := by
        have hsub2 : (D.neighborFinset y).erase (if y = u₀ then v₀ else u₀) ⊆ D₀.neighborFinset y := by
          intro w hw
          obtain ⟨hne, hadjw⟩ := Finset.mem_erase.mp hw
          refine (SimpleGraph.mem_neighborFinset D₀ y w).mpr (SimpleGraph.deleteEdges_adj.mpr ?_)
          refine ⟨(SimpleGraph.mem_neighborFinset D y w).mp hadjw, fun h ↦ ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
          rcases h with ⟨hyu, hwv⟩ | ⟨hyv, hwu⟩
          · subst hyu; simp only [ite_true] at hne; exact hne hwv
          · subst hyv; simp only [D.ne_of_adj huv.symm, ite_false] at hne; exact hne hwu
        have hle := Finset.card_le_card hsub2
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
        have her := Finset.pred_card_le_card_erase (s := D.neighborFinset y) (a := if y = u₀ then v₀ else u₀)
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg y] at her
        omega
      have hle := Finset.card_le_card hsub
      rw [hScard] at hle; omega


/-- Any walk in `hgGraph` whose support contains only `Sum.inl` vertices lifts to `oddCycleGraph s`. -/
private lemma hgGraph_liftWalk_B {s k : ℕ} {V : Type*} [DecidableEq V]
    {D : SimpleGraph V} {u₀ v₀ : V} {u v : HGVert s k V}
    (p : (hgGraph s k D u₀ v₀).Walk u v)
    (hp : ∀ z ∈ p.support, ∃ r, z = Sum.inl r)
    {a b : Fin (2 * s + 1)} (hu : u = Sum.inl a) (hv : v = Sum.inl b) :
    ∃ q : (oddCycleGraph s).Walk a b, q.length = p.length ∧
      q.map (⟨Sum.inl, fun h ↦ h⟩ : oddCycleGraph s →g hgGraph s k D u₀ v₀) =
        p.copy hu hv := by
  induction p generalizing a b with
  | nil =>
    subst hu
    cases Sum.inl.inj hv
    exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
  | @cons x y z hxy p' ih =>
    subst hu hv
    obtain ⟨r, rfl⟩ := hp y (by simp)
    obtain ⟨q', hlen, hmap⟩ := ih (fun w hw ↦ hp w (by simp [hw])) rfl rfl
    refine ⟨SimpleGraph.Walk.cons hxy q', by simp [hlen], ?_⟩
    simpa [SimpleGraph.Walk.map_cons] using hmap

/-- Any walk in `hgGraph` starting in block `(r₀, j₀)` that avoids `Sum.inl r₀` stays inside block
`(r₀, j₀)` and lifts to `D.deleteEdges {s(u₀, v₀)}`. -/
private lemma hgGraph_walk_in_block {s k : ℕ} {V : Type*} [DecidableEq V]
    {D : SimpleGraph V} {u₀ v₀ : V} (r₀ : Fin (2 * s + 1)) (j₀ : Fin (k - 1))
    {u v : HGVert s k V} (p : (hgGraph s k D u₀ v₀).Walk u v)
    (hu : ∃ x, u = Sum.inr (r₀, j₀, x))
    (havoid : Sum.inl r₀ ∉ p.support) :
    ∀ z ∈ p.support, ∃ x, z = Sum.inr (r₀, j₀, x) := by
  induction p with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact hu
  | @cons a b c hab p' ih =>
    obtain ⟨x, rfl⟩ := hu
    have hnb : b ≠ Sum.inl r₀ := fun h ↦ by
      subst h; exact havoid (by simp [p'.start_mem_support])
    have hb : ∃ y, b = Sum.inr (r₀, j₀, y) := by
      rcases b with r' | ⟨r', j', y⟩
      · exfalso; exact hnb (congrArg Sum.inl hab.1)
      · exact ⟨y, by rcases hab with ⟨rfl, rfl, _⟩; rfl⟩
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨x, rfl⟩
    · exact ih hb (fun h ↦ havoid (by simp [h])) z hz'

private lemma hgGraph_liftWalk_D0 {s k : ℕ} {V : Type*} [DecidableEq V]
    {D : SimpleGraph V} {u₀ v₀ : V} (r₀ : Fin (2 * s + 1)) (j₀ : Fin (k - 1))
    {u v : HGVert s k V} (p : (hgGraph s k D u₀ v₀).Walk u v)
    (hp : ∀ z ∈ p.support, ∃ x, z = Sum.inr (r₀, j₀, x))
    {a b : V} (hu : u = Sum.inr (r₀, j₀, a)) (hv : v = Sum.inr (r₀, j₀, b)) :
    ∃ q : (D.deleteEdges {s(u₀, v₀)}).Walk a b, q.length = p.length ∧
      q.map (⟨fun y ↦ Sum.inr (r₀, j₀, y), fun h ↦ ⟨rfl, rfl, h⟩⟩ :
        D.deleteEdges {s(u₀, v₀)} →g hgGraph s k D u₀ v₀) = p.copy hu hv := by
  induction p generalizing a b with
  | nil =>
    subst hu
    have hab : a = b := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hv)).2).2
    subst hab
    exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
  | @cons x y z hxy p' ih =>
    subst hu hv
    obtain ⟨c, rfl⟩ := hp y (by simp)
    obtain ⟨q', hlen, hmap⟩ := ih (fun w hw ↦ hp w (by simp [hw])) rfl rfl
    refine ⟨SimpleGraph.Walk.cons hxy.2.2 q', by simp [hlen], ?_⟩
    simpa [SimpleGraph.Walk.map_cons] using hmap

/-- Girth preservation of `hgGraph`: if `g ≤ 2 * s + 1` and `(g : ℕ∞) ≤ D.egirth`,
then `(g : ℕ∞) ≤ (hgGraph s k D u₀ v₀).egirth`. -/
private lemma hgGraph_egirth_ge {s k g : ℕ} (hs : 1 ≤ s) (hgs : g ≤ 2 * s + 1)
    {V : Type*} [DecidableEq V] (D : SimpleGraph V) (u₀ v₀ : V) (huv : D.Adj u₀ v₀)
    (hDg : (g : ℕ∞) ≤ D.egirth) :
    (g : ℕ∞) ≤ (hgGraph s k D u₀ v₀).egirth := by
  classical
  let G := hgGraph s k D u₀ v₀
  let D₀ := D.deleteEdges {s(u₀, v₀)}
  rw [SimpleGraph.le_egirth]
  intro a W hW
  by_cases hallB : ∀ z ∈ W.support, ∃ r, z = Sum.inl r
  · obtain ⟨r₀, rfl⟩ := hallB a W.start_mem_support
    obtain ⟨q, hlen, hmap⟩ := hgGraph_liftWalk_B W hallB rfl rfl
    have hq_cyc : q.IsCycle :=
      (SimpleGraph.Walk.map_isCycle_iff_of_injective (f := ⟨Sum.inl, fun h ↦ h⟩)
        (fun _ _ h ↦ Sum.inl.inj h)).mp (by rwa [hmap])
    have hle := SimpleGraph.le_egirth.mp (oddCycleGraph_egirth_ge hs) r₀ q hq_cyc
    have hg' : (g : ℕ∞) ≤ ((2 * s + 1 : ℕ) : ℕ∞) := by exact_mod_cast hgs
    rw [← hlen]; exact le_trans hg' hle
  · push_neg at hallB
    obtain ⟨z₀, hz₀_supp, hz₀_nB⟩ := hallB
    have hz₀_R : ∃ r₀ j₀ x₀, z₀ = Sum.inr (r₀, j₀, x₀) := by
      rcases z₀ with r | ⟨r, j, x⟩
      · exact absurd rfl (hz₀_nB r)
      · exact ⟨r, j, x, rfl⟩
    obtain ⟨r₀, j₀, x₀, rfl⟩ := hz₀_R
    let W₁ := W.rotate hz₀_supp
    have hW₁_cyc : W₁.IsCycle := hW.rotate hz₀_supp
    have hW₁_len : W₁.length = W.length := by rw [← SimpleGraph.Walk.length_edges, ← SimpleGraph.Walk.length_edges]; exact (SimpleGraph.Walk.rotate_edges W hz₀_supp).perm.length_eq
    by_cases hhit : Sum.inl r₀ ∈ W₁.support
    · -- Rotate `W₁` to start at `Sum.inl r₀`; the cycle enters and exits block `(r₀, j₀)` through `{u₀, v₀}`.
      let C := W₁.rotate hhit
      have hC_cyc : C.IsCycle := hW₁_cyc.rotate hhit
      have hC_len : C.length = W.length := by rw [← hW₁_len, ← SimpleGraph.Walk.length_edges, ← SimpleGraph.Walk.length_edges]; exact (SimpleGraph.Walk.rotate_edges W₁ hhit).perm.length_eq
      have hz₀_C : Sum.inr (r₀, j₀, x₀) ∈ C.support := by
        have hperm := (SimpleGraph.Walk.rotate_edges W₁ hhit).perm
        cases hW₁_eq : W₁ with
        | nil => rw [hW₁_eq] at hW₁_cyc; exact absurd hW₁_cyc SimpleGraph.Walk.IsCycle.not_of_nil
        | @cons _ y₁ _ h₁ _ =>
          have hm : s(Sum.inr (r₀, j₀, x₀), y₁) ∈ C.edges := hperm.symm.subset (by rw [hW₁_eq]; simp)
          exact C.fst_mem_support_of_mem_edges hm
      -- Decompose `C = cons h₁ C_rest`, and `C_rest.reverse = cons h₂ R_rev`.
      cases hC_eq : C with
      | nil => rw [hC_eq] at hC_cyc; exact absurd hC_cyc SimpleGraph.Walk.IsCycle.not_of_nil
      | @cons _ y₁ _ h₁ C_rest =>
        have hC_rest_nodup : C_rest.support.Nodup := by
          have := hC_cyc.support_nodup; rw [hC_eq] at this; exact this
        have hlen3 : 3 ≤ C.length := hC_cyc.three_le_length
        have hlen3' : 3 ≤ (SimpleGraph.Walk.cons h₁ C_rest).length := by rw [← hC_eq]; exact hlen3
        cases hrev : C_rest.reverse with
        | nil =>
          have : C_rest.length = 0 := by
            have := congrArg SimpleGraph.Walk.length hrev
            simpa using this
          simp at hlen3'; omega
        | @cons _ y₂ _ h₂ R_rev =>
          let R : G.Walk y₁ y₂ := R_rev.reverse
          have hC_rest_eq : C_rest = R.concat h₂.symm := by
            have h1 := congrArg SimpleGraph.Walk.reverse hrev
            rw [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons] at h1
            exact h1
          have hR_len : R.length + 2 = W.length := by
            have h1 : C_rest.length = R.length + 1 := by rw [hC_rest_eq]; simp
            have h2 : C.length = C_rest.length + 1 := by rw [hC_eq]; rfl
            omega
          have hR_nodup : (R.support ++ [Sum.inl r₀]).Nodup := by
            have hsup : C_rest.support = R.support ++ [Sum.inl r₀] := by
              rw [hC_rest_eq, SimpleGraph.Walk.support_concat, List.concat_eq_append]
            rwa [← hsup]
          have hR_path : R.IsPath :=
            SimpleGraph.Walk.IsPath.mk' (List.nodup_append.mp hR_nodup).1
          have hR_avoid : Sum.inl r₀ ∉ R.support := by
            intro hmem
            exact (List.nodup_append.mp hR_nodup).2.2 (Sum.inl r₀) hmem (Sum.inl r₀) (by simp) rfl
          have hz₀_R_supp : Sum.inr (r₀, j₀, x₀) ∈ R.support := by
            have hzC : Sum.inr (r₀, j₀, x₀) ∈ Sum.inl r₀ :: (R.support ++ [Sum.inl r₀]) := by
              have h1 : C.support = Sum.inl r₀ :: (R.support ++ [Sum.inl r₀]) := by
                rw [hC_eq, SimpleGraph.Walk.support_cons, hC_rest_eq, SimpleGraph.Walk.support_concat, List.concat_eq_append]
              rwa [← h1]
            simp only [List.mem_cons, List.mem_append] at hzC
            rcases hzC with h | h | h | h
            · cases h
            · exact h
            · cases h
            · cases h
          -- Every vertex of `R` lies in block `(r₀, j₀)` (split `R` at `z₀`).
          have hR_block : ∀ z ∈ R.support, ∃ x, z = Sum.inr (r₀, j₀, x) := by
            let P₁ := R.takeUntil (Sum.inr (r₀, j₀, x₀)) hz₀_R_supp
            let P₂ := R.dropUntil (Sum.inr (r₀, j₀, x₀)) hz₀_R_supp
            have hP_eq : P₁.append P₂ = R := SimpleGraph.Walk.take_spec R hz₀_R_supp
            have hP₁_avoid : Sum.inl r₀ ∉ P₁.reverse.support := by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
              intro h; exact hR_avoid (SimpleGraph.Walk.support_takeUntil_subset R hz₀_R_supp h)
            have hP₂_avoid : Sum.inl r₀ ∉ P₂.support := fun h ↦
              hR_avoid (SimpleGraph.Walk.support_dropUntil_subset R hz₀_R_supp h)
            have h1 := hgGraph_walk_in_block r₀ j₀ P₁.reverse ⟨x₀, rfl⟩ hP₁_avoid
            have h2 := hgGraph_walk_in_block r₀ j₀ P₂ ⟨x₀, rfl⟩ hP₂_avoid
            intro z hz
            rw [← hP_eq] at hz
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
            rcases hz with hz1 | hz2
            · exact h1 z (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse])
            · exact h2 z (List.mem_of_mem_tail hz2)
          obtain ⟨a₁, rfl⟩ := hR_block y₁ R.start_mem_support
          obtain ⟨a₂, rfl⟩ := hR_block y₂ R.end_mem_support
          obtain ⟨qD₀, hq_len, hq_map⟩ := hgGraph_liftWalk_D0 r₀ j₀ R hR_block rfl rfl
          have ha₁_uv : a₁ = u₀ ∨ a₁ = v₀ := h₁.2
          have ha₂_uv : a₂ = u₀ ∨ a₂ = v₀ := h₂.2
          have hne_a : a₁ ≠ a₂ := by
            intro heq; subst heq
            have hnil : R = SimpleGraph.Walk.nil := (SimpleGraph.Walk.isPath_iff_eq_nil R).mp hR_path
            have : R.length = 0 := by rw [hnil]; rfl
            omega
          have hD_adj : D.Adj a₂ a₁ := by
            rcases ha₁_uv with rfl | rfl <;> rcases ha₂_uv with rfl | rfl
            · exact absurd rfl hne_a
            · exact huv.symm
            · exact huv
            · exact absurd rfl hne_a
          have hD₀_le : D₀ ≤ D := SimpleGraph.deleteEdges_le _
          let qD : D.Walk a₁ a₂ := qD₀.mapLe hD₀_le
          have hqD_path : qD.IsPath := by
            have hq₀_path : qD₀.IsPath := by
              have hinj : Function.Injective (fun y : V ↦ (Sum.inr (r₀, j₀, y) : HGVert s k V)) :=
                fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
              rw [SimpleGraph.Walk.isPath_def]
              have hnod : (qD₀.map (⟨fun y ↦ Sum.inr (r₀, j₀, y), fun h ↦ ⟨rfl, rfl, h⟩⟩ :
                  D₀ →g G)).support.Nodup := by rw [hq_map]; exact hR_path.support_nodup
              rw [SimpleGraph.Walk.support_map] at hnod
              exact List.Nodup.of_map _ hnod
            exact hq₀_path.mapLe hD₀_le
          have hnot_mem_edge : s(a₂, a₁) ∉ qD.edges := by
            intro hm
            have hm₀ : s(a₂, a₁) ∈ qD₀.edges := by simpa [qD] using hm
            have hadj₀ : D₀.Adj a₂ a₁ := qD₀.adj_of_mem_edges hm₀
            have hne_del := (SimpleGraph.deleteEdges_adj.mp hadj₀).2
            apply hne_del
            rw [Set.mem_singleton_iff]
            rcases ha₁_uv with rfl | rfl <;> rcases ha₂_uv with rfl | rfl
            · exact absurd rfl hne_a
            · exact Sym2.eq_swap
            · rfl
            · exact absurd rfl hne_a
          let cycD : D.Walk a₂ a₂ := SimpleGraph.Walk.cons hD_adj qD
          have hcycD : cycD.IsCycle :=
            ⟨⟨⟨by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]; exact ⟨hnot_mem_edge, hqD_path.edges_nodup⟩⟩, ne_of_apply_ne SimpleGraph.Walk.length (by simp [cycD])⟩, by simpa [cycD] using hqD_path.support_nodup⟩
          have hle := SimpleGraph.le_egirth.mp hDg a₂ cycD hcycD
          have hlen_cyc : cycD.length = R.length + 1 := by simp [cycD, qD, hq_len]
          have hle_nat : g ≤ R.length + 1 := by
            rw [hlen_cyc] at hle; exact_mod_cast hle
          exact_mod_cast (show g ≤ W.length by omega)
    · -- `W₁` avoids `Sum.inl r₀`, so all vertices of `W₁` lie in block `(r₀, j₀)`.
      have hblock := hgGraph_walk_in_block r₀ j₀ W₁ ⟨x₀, rfl⟩ hhit
      obtain ⟨qD₀, hq_len, hq_map⟩ := hgGraph_liftWalk_D0 r₀ j₀ W₁ hblock rfl rfl
      have hq₀_cyc : qD₀.IsCycle :=
        (SimpleGraph.Walk.map_isCycle_iff_of_injective
          (f := (⟨fun y ↦ Sum.inr (r₀, j₀, y), fun h ↦ ⟨rfl, rfl, h⟩⟩ : D₀ →g G))
          (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2)).mp (by rwa [hq_map])
      have hD₀_le : D₀ ≤ D := SimpleGraph.deleteEdges_le _
      have hqD_cyc : (qD₀.mapLe hD₀_le).IsCycle := hq₀_cyc.mapLe hD₀_le
      have hle := SimpleGraph.le_egirth.mp hDg x₀ (qD₀.mapLe hD₀_le) hqD_cyc
      have hlen_eq : (qD₀.mapLe hD₀_le).length = W.length := by simp [hq_len, hW₁_len]
      rwa [hlen_eq] at hle

/-- **Arbitrary-Girth Full Degree-Threshold Attainment on Connected `3`-Colorable `2k`-Regular Graphs.**
For every `k ≥ 1` and `g ≥ 3`, there exists a finite connected, `3`-colorable, `2k`-regular simple
graph `G` on `Fin n` with `(g : ℕ∞) ≤ G.egirth`, `g ≤ G.girth`, and
`graphThreshold G = k + 1 = degreeThreshold (2 * k)`. -/
theorem exists_connected_regular_highGirth_threeColorable_threshold_eq {k g : ℕ}
    (hk : 1 ≤ k) (hg : 3 ≤ g) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth ∧ g ≤ G.girth ∧
      (∀ v, G.degree v = 2 * k) ∧ graphThreshold G = k + 1 := by
  classical
  -- Helper: transport all desired properties from any finite graph `H` to `SimpleGraph (Fin n)`.
  suffices h : ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (H : SimpleGraph α) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.Colorable 3 ∧ (g : ℕ∞) ≤ H.egirth ∧ (∀ v, H.degree v = 2 * k) ∧
      graphThreshold H = k + 1 by
    obtain ⟨α, _, _, H, _, hconn, hcol, heg, hdeg, hK⟩ := h
    let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    let G : SimpleGraph (Fin (Fintype.card α)) := SimpleGraph.comap e.symm H
    let iso : H ≃g G := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [G] }
    have hegG : (g : ℕ∞) ≤ G.egirth := by
      rw [SimpleGraph.le_egirth]
      intro a W hW
      have hW' : (W.map iso.symm.toHom).IsCycle :=
        (SimpleGraph.Walk.map_isCycle_iff_of_injective iso.symm.injective).mpr hW
      simpa using SimpleGraph.le_egirth.mp heg (iso.symm a) (W.map iso.symm.toHom) hW'
    have hdegG : ∀ v, G.degree v = 2 * k := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hdeg (e.symm v),
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
      · intro w hw
        exact (SimpleGraph.mem_neighborFinset H (e.symm v) (e.symm w)).mpr
          ((SimpleGraph.mem_neighborFinset G v w).mp hw)
      · intro _ _ _ _ h'; exact e.symm.injective h'
      · intro w hw
        refine ⟨e w, (SimpleGraph.mem_neighborFinset G v (e w)).mpr ?_, e.symm_apply_apply w⟩
        show H.Adj (e.symm v) (e.symm (e w))
        rw [e.symm_apply_apply]; exact (SimpleGraph.mem_neighborFinset H (e.symm v) w).mp hw
    have hKG : graphThreshold G = k + 1 := by
      have h1 : graphThreshold G ≤ graphThreshold H :=
        graphThreshold_le (graphThreshold_spec _).1
          ((graphThreshold_spec H).2.of_equiv e.symm (fun _ _ ↦ Iff.rfl))
      have h2 : graphThreshold H ≤ graphThreshold G :=
        graphThreshold_le (graphThreshold_spec _).1
          ((graphThreshold_spec G).2.of_equiv e (fun a b ↦ by simp [G]))
      omega
    have hnotAcyc : ¬ G.IsAcyclic := by
      obtain ⟨v₀⟩ := (iso.connected_iff.mp hconn).nonempty
      have hpos : 0 < (G.neighborFinset v₀).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdegG v₀]; omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
      exact not_isAcyclic_of_minDeg_two G ⟨v₀, w₀, (SimpleGraph.mem_neighborFinset G v₀ w₀).mp hw₀⟩
        (fun v _ ↦ by rw [hdegG v]; omega)
    have hgirG : g ≤ G.girth := by
      obtain ⟨a, c, hc, heq⟩ := SimpleGraph.exists_girth_eq_length.mpr hnotAcyc
      have hle := SimpleGraph.le_egirth.mp hegG a c hc
      rw [heq]; exact_mod_cast hle
    exact ⟨Fintype.card α, G, inferInstance, iso.connected_iff.mp hconn,
      let ⟨cH⟩ := hcol; ⟨cH.comp iso.symm.toHom⟩, hegG, hgirG, hdegG, hKG⟩
  by_cases hk2 : 2 ≤ k
  · obtain ⟨V, _, _, D, _, hDconn, hDdeg, ⟨col, hcol⟩, ⟨mate, hinv, hadj⟩, hDg⟩ :=
      exists_connected_regular_bipartite_matching_of_girth_ge (2 * k) (by omega) g
    obtain ⟨u₀⟩ := hDconn.nonempty
    have hcard_er : 0 < ((D.neighborFinset u₀).erase (mate u₀)).card := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset D u₀ (mate u₀)).mpr (hadj u₀)),
        SimpleGraph.card_neighborFinset_eq_degree, hDdeg u₀]
      omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hcard_er
    obtain ⟨hne_mate, huv_mem⟩ := Finset.mem_erase.mp hv₀
    have huv : D.Adj u₀ v₀ := (SimpleGraph.mem_neighborFinset D u₀ v₀).mp huv_mem
    have hD₀_conn := deleteOneEdge_connected_of_regular_bipartite D (by omega) hDconn hDdeg col hcol u₀ v₀ huv
    let G := hgGraph g k D u₀ v₀
    have hK_le : graphThreshold G ≤ k + 1 := by
      have h1 := hg_graphThreshold_le_of_degree G (Δ := 2 * k)
        (fun w ↦ le_of_eq (hgGraph_degree (by omega) hk2 D u₀ v₀ huv hDdeg w))
      omega
    have hnot := hgGraph_not_bound (s := g) (by omega) hk2 D u₀ v₀ huv hDdeg mate hinv hadj hne_mate
    have hK_ge : k + 1 ≤ graphThreshold G := by
      by_contra hlt; push_neg at hlt
      exact hnot ((graphThreshold_spec G).2.of_le (by omega))
    exact ⟨HGVert g k V, inferInstance, inferInstance, G, inferInstance,
      hgGraph_connected D u₀ v₀ hD₀_conn,
      hgGraph_colorable3 (by omega) D u₀ v₀ col hcol,
      hgGraph_egirth_ge (by omega) (by omega) D u₀ v₀ huv hDg,
      hgGraph_degree (by omega) hk2 D u₀ v₀ huv hDdeg,
      by omega⟩
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨Fin (2 * g + 1), inferInstance, inferInstance, oddCycleGraph g, inferInstance,
      oddCycleGraph_connected g,
      oddCycleGraph_colorable3 (by omega),
      le_trans (by exact_mod_cast (show g ≤ 2 * g + 1 by omega)) (oddCycleGraph_egirth_ge (by omega)),
      oddCycleGraph_degree (by omega),
      oddCycleGraph_threshold (by omega)⟩

/-- **Arbitrary-Girth `3`-Colorable Attainment of `degreeThreshold Δ` (`Δ ≥ 2, g ≥ 3`).** -/
theorem exists_connected_highGirth_threeColorable_attains_degreeThreshold {Δ g : ℕ}
    (hΔ : 2 ≤ Δ) (hg : 3 ≤ g) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth ∧ g ≤ G.girth ∧
      (∀ v, G.degree v ≤ Δ) ∧ graphThreshold G = degreeThreshold Δ := by
  obtain ⟨n, G, hdec, hconn, hcol, heg, hgir, hdeg, hK⟩ :=
    exists_connected_regular_highGirth_threeColorable_threshold_eq (k := Δ / 2) (by omega) hg
  refine ⟨n, G, hdec, hconn, hcol, heg, hgir, fun v ↦ by rw [hdeg v]; omega, ?_⟩
  have hdt_le := hg_degreeThreshold_le Δ
  have hspec := degreeThreshold_spec Δ
  have hle : graphThreshold G ≤ degreeThreshold Δ :=
    graphThreshold_le hspec.1 (fun p ↦ hspec.2 _ G p (fun v ↦ by rw [hdeg v]; omega))
  omega


/-- Every finite acyclic graph has a vertex of degree at most `1` inside any nonempty vertex subset
`U` (immediate from `not_isAcyclic_of_minDeg_two` applied to `G.induce U`). -/
private lemma hg_exists_deg_le_one_of_isAcyclic {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (U : Finset α)
    (hne : U.Nonempty) :
    ∃ v ∈ U, (U.filter (fun u ↦ G.Adj v u)).card ≤ 1 := by
  classical
  by_contra hall
  push_neg at hall
  let H : SimpleGraph U := G.induce (U : Set α)
  have hH_acyc : H.IsAcyclic := hacyc.induce (U : Set α)
  have hdeg : ∀ v : U, 2 ≤ H.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (H.neighborFinset v).card = (U.filter (fun u ↦ G.Adj v.1 u)).card := by
      refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_filter.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset H v w).mp hw⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro u hu
        obtain ⟨huU, huv⟩ := Finset.mem_filter.mp hu
        exact ⟨⟨u, huU⟩, (SimpleGraph.mem_neighborFinset H v ⟨u, huU⟩).mpr huv, rfl⟩
    rw [hbij]; exact hall v.1 v.2
  obtain ⟨v₀, hv₀⟩ := hne
  have hpos : 0 < (H.neighborFinset ⟨v₀, hv₀⟩).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg ⟨v₀, hv₀⟩; omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
  exact not_isAcyclic_of_minDeg_two H
    ⟨⟨v₀, hv₀⟩, w₀, (SimpleGraph.mem_neighborFinset H ⟨v₀, hv₀⟩ w₀).mp hw₀⟩
    (fun v _ ↦ hdeg v) hH_acyc

/-- Every finite acyclic graph is bipartite (`2`-colorable), hence has `graphThreshold G = 1`. -/
private lemma hg_graphThreshold_eq_one_of_isAcyclic {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hacyc : G.IsAcyclic) :
    graphThreshold G = 1 := by
  classical
  have hsub : ∀ n : ℕ, ∀ U : Finset α, U.card = n →
      ∃ col : α → Bool, ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → col u ≠ col v := by
    intro n
    induction n with
    | zero =>
      intro U hU
      exact ⟨fun _ ↦ false, fun u hu ↦ absurd (Finset.card_eq_zero.mp hU ▸ hu) (by simp)⟩
    | succ n ih =>
      intro U hU
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvU, hvdeg⟩ := hg_exists_deg_le_one_of_isAcyclic hacyc U hne
      obtain ⟨col', hcol'⟩ := ih (U.erase v) (by rw [Finset.card_erase_of_mem hvU, hU]; omega)
      let col : α → Bool := fun x ↦
        if x = v then !(if h : ∃ u ∈ U, G.Adj v u then col' h.choose else false) else col' x
      refine ⟨col, fun x hx y hy hxy ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := (G.ne_of_adj hxy).symm
        have hex : ∃ u ∈ U, G.Adj x u := ⟨y, hy, hxy⟩
        have huniq : hex.choose = y := Finset.card_le_one.mp hvdeg
          hex.choose (Finset.mem_filter.mpr hex.choose_spec) y (Finset.mem_filter.mpr ⟨hy, hxy⟩)
        simp [col, hyv, hex, huniq]
      · by_cases hyv : y = v
        · subst hyv
          have hex : ∃ u ∈ U, G.Adj y u := ⟨x, hx, hxy.symm⟩
          have huniq : hex.choose = x := Finset.card_le_one.mp hvdeg
            hex.choose (Finset.mem_filter.mpr hex.choose_spec) x (Finset.mem_filter.mpr ⟨hx, hxy.symm⟩)
          simp [col, hxv, hex, huniq]
        · simp only [col, if_neg hxv, if_neg hyv]
          exact hcol' x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
  obtain ⟨col, hcol⟩ := hsub (Fintype.card α) Finset.univ rfl
  exact graphThreshold_eq_one_of_bipartite col (fun u v h ↦ hcol u (Finset.mem_univ u) v (Finset.mem_univ v) h)

/-! ### Part 5: Minimal Forbidden Subgraphs and Non-Existence of Finite Characterizations

For every `k ≥ 1`, we show that the subgraph-closed class `{G : graphThreshold G ≤ k}` has
connected `3`-colorable edge-minimal and vertex-minimal forbidden subgraphs of arbitrarily large
girth (and maximum degree at most `2k`), and therefore admits neither a finite forbidden-subgraph
characterization nor a finite forbidden-induced-subgraph characterization. -/

/-- If `H` is a finite simple graph with `¬ GraphBound H k` (`k ≥ 1`), then `H` has a connected
induced subgraph `H.induce S` with `¬ GraphBound (H.induce S) k` whose vertices form a connected
component (no edge of `H` crosses between `S` and `Sᶜ`). -/
private lemma exists_connected_component_not_graphBound {α : Type} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] {k : ℕ} (hk : 1 ≤ k) (hnot : ¬ GraphBound H k) :
    ∃ (S : Set α) (_ : DecidablePred (· ∈ S)),
      (H.induce S).Connected ∧ ¬ GraphBound (H.induce S) k := by
  classical
  -- Strong induction on `n = Fintype.card α`.
  suffices ∀ n : ℕ, ∀ (β : Type) [Fintype β] [DecidableEq β] (G : SimpleGraph β)
      [DecidableRel G.Adj], Fintype.card β = n → ¬ GraphBound G k →
      ∃ (S : Set β) (_ : DecidablePred (· ∈ S)),
        (G.induce S).Connected ∧ ¬ GraphBound (G.induce S) k by
    exact this (Fintype.card α) α H rfl hnot
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β _ _ G _ hcard hGnot
    have hne : Nonempty β := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hacyc : G.IsAcyclic := fun v c hc ↦ (hempty.false v).elim
      have hK1 : graphThreshold G = 1 := hg_graphThreshold_eq_one_of_isAcyclic hacyc
      have hgb : GraphBound G k := by
        have h1 : GraphBound G 1 := hK1 ▸ (graphThreshold_spec G).2
        exact h1.of_le hk
      exact hGnot hgb
    haveI : Nonempty β := hne
    by_cases hconn : G.Connected
    · let iso : G ≃g G.induce (Set.univ : Set β) :=
        { toFun := fun v ↦ ⟨v, trivial⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      refine ⟨Set.univ, inferInstance, iso.connected_iff.mp hconn, ?_⟩
      intro hgb
      exact hGnot (@GraphBound.of_equiv β (Set.univ : Set β) _ (Subtype.fintype _) G (G.induce Set.univ) _ _ iso.toEquiv (fun _ _ ↦ Iff.rfl) k hgb)
    · -- Split `β` into one reachability class `S` and its nonempty complement `Sᶜ`.
      obtain ⟨v₀⟩ := hne
      let S : Set β := {v : β | G.Reachable v₀ v}
      have hS_ne : Nonempty S := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
      have hSc_ne : Nonempty (Sᶜ : Set β) := by
        by_contra hnone
        rw [not_nonempty_iff] at hnone
        apply hconn
        refine SimpleGraph.Connected.mk fun a b ↦ ?_
        have ha : G.Reachable v₀ a := by
          by_contra hna; exact hnone.false ⟨a, hna⟩
        have hb : G.Reachable v₀ b := by
          by_contra hnb; exact hnone.false ⟨b, hnb⟩
        exact ha.symm.trans hb
      -- `G.induce S` is connected.
      have hS_conn : (G.induce S).Connected := by
        haveI : Nonempty S := hS_ne
        have hreach : ∀ x : S, (G.induce S).Reachable ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ x := by
          intro ⟨x, hx⟩
          obtain ⟨p⟩ := hx
          have hlift : ∀ {a b : β} (q : G.Walk a b) (ha : G.Reachable v₀ a),
              ∃ q' : (G.induce S).Walk ⟨a, ha⟩ ⟨b, ha.trans q.reachable⟩, True := by
            intro a b q
            induction q with
            | nil => intro ha; exact ⟨SimpleGraph.Walk.nil, trivial⟩
            | @cons x y z hxy q' ihq =>
              intro hx
              have hy : G.Reachable v₀ y := hx.trans hxy.reachable
              obtain ⟨q'', _⟩ := ihq hy
              exact ⟨SimpleGraph.Walk.cons (show (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) q'', trivial⟩
          obtain ⟨q', _⟩ := hlift p (SimpleGraph.Reachable.refl v₀)
          exact ⟨q'⟩
        exact SimpleGraph.Connected.mk fun a b ↦ (hreach a).symm.trans (hreach b)
      -- No edge crosses between `S` and `Sᶜ`, so `G ≃g disjointUnion (G.induce S) (G.induce Sᶜ)`.
      let e : β ≃ (S ⊕ (Sᶜ : Set β)) :=
        { toFun := fun v ↦ if hv : v ∈ S then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
          invFun := fun s ↦ s.elim Subtype.val Subtype.val
          left_inv := fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]
          right_inv := by
            rintro (⟨v, hv⟩ | ⟨v, hv⟩)
            · simp [hv]
            · have hv' : v ∉ S := hv; simp [hv'] }
      have he_adj : ∀ a b, G.Adj a b ↔
          (Roommates.disjointUnion (G.induce S) (G.induce (Sᶜ : Set β))).Adj (e a) (e b) := by
        intro a b
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · simp [e, ha, hb, Roommates.disjointUnion]
        · constructor
          · intro hab; exact absurd (ha.trans hab.reachable) hb
          · simp [e, ha, hb, Roommates.disjointUnion]
        · constructor
          · intro hab; exact absurd (hb.trans hab.symm.reachable) ha
          · simp [e, ha, hb, Roommates.disjointUnion]
        · simp [e, ha, hb, Roommates.disjointUnion]
      by_cases hS_not : ¬ GraphBound (G.induce S) k
      · exact ⟨S, inferInstance, hS_conn, hS_not⟩
      · push_neg at hS_not
        have hSc_not : ¬ GraphBound (G.induce (Sᶜ : Set β)) k := by
          intro hSc_gb
          have hdu := GraphBound.disjointUnion hS_not hSc_gb
          exact hGnot (hdu.of_equiv e he_adj)
        have hcard_lt : Fintype.card (Sᶜ : Set β) < n := by
          have hsum : Fintype.card S + Fintype.card (Sᶜ : Set β) = Fintype.card β := by
            simpa [Fintype.card_sum] using (Fintype.card_congr e).symm
          have hpos : 0 < Fintype.card S := Fintype.card_pos
          omega
        obtain ⟨T, _, hT_conn, hT_not⟩ := ih (Fintype.card (Sᶜ : Set β)) hcard_lt
          (Sᶜ : Set β) (G.induce (Sᶜ : Set β)) rfl hSc_not
        let U : Set β := {v | ∃ hv : v ∈ (Sᶜ : Set β), (⟨v, hv⟩ : (Sᶜ : Set β)) ∈ T}
        let isoTU : ((G.induce (Sᶜ : Set β)).induce T) ≃g (G.induce U) :=
          { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        refine ⟨U, inferInstance, isoTU.connected_iff.mp hT_conn, ?_⟩
        intro hU_gb
        exact hT_not (hU_gb.of_equiv isoTU.toEquiv (fun _ _ ↦ isoTU.map_rel_iff.symm))

/-- **Arbitrary-Girth Connected `3`-Colorable Edge- and Vertex-Minimal Forbidden Subgraphs.**
For every `k ≥ 1` and `g ≥ 3`, there exists a finite connected `3`-colorable graph `H` on `Fin m`
with `(g : ℕ∞) ≤ H.egirth`, `g ≤ H.girth`, `∀ v, H.degree v ≤ 2 * k`, `graphThreshold H = k + 1`
(hence `¬ GraphBound H k`), which is both edge-minimal (`∀ H' < H, GraphBound H' k`) and
vertex-minimal (`∀ v, GraphBound (H.induce {w | w ≠ v}) k`) among graphs failing `GraphBound · k`. -/
theorem exists_minimal_forbidden_subgraph_girth_ge {k g : ℕ} (hk : 1 ≤ k) (hg : 3 ≤ g) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.Colorable 3 ∧ (g : ℕ∞) ≤ H.egirth ∧ g ≤ H.girth ∧
      (∀ v, H.degree v ≤ 2 * k) ∧ graphThreshold H = k + 1 ∧ ¬ GraphBound H k ∧
      (∀ (H' : SimpleGraph (Fin m)) [DecidableRel H'.Adj], H' < H → GraphBound H' k) ∧
      (∀ v : Fin m, GraphBound (H.induce {w | w ≠ v}) k) := by
  classical
  obtain ⟨n, G, _, _, hGcol, hGeg, _, hGdeg, hGK⟩ :=
    exists_connected_regular_highGirth_threeColorable_threshold_eq hk hg
  have hGnot : ¬ GraphBound G k := by
    intro hgb
    have := graphThreshold_le hk hgb
    omega
  -- Choose a subgraph `H₁ ≤ G` on `Fin n` with minimum `edgeFinset.card` failing `GraphBound · k`.
  have hex_card : ∃ c : ℕ, ∃ (H₁ : SimpleGraph (Fin n)) (_ : DecidableRel H₁.Adj),
      H₁ ≤ G ∧ ¬ GraphBound H₁ k ∧ H₁.edgeFinset.card = c :=
    ⟨G.edgeFinset.card, G, inferInstance, le_rfl, hGnot, rfl⟩
  let cmin := Nat.find hex_card
  obtain ⟨H₁, _, hH₁_le, hH₁_not, hH₁_card⟩ := Nat.find_spec hex_card
  have hH₁_min : ∀ (H₂ : SimpleGraph (Fin n)) [DecidableRel H₂.Adj],
      H₂ ≤ H₁ → H₂.edgeFinset.card < H₁.edgeFinset.card → GraphBound H₂ k := by
    intro H₂ _ hle hlt
    by_contra hnot₂
    have hge := Nat.find_min' hex_card ⟨H₂, inferInstance, hle.trans hH₁_le, hnot₂, rfl⟩
    omega
  -- Extract a connected induced subgraph `H₀ := H₁.induce S` with `¬ GraphBound H₀ k`.
  obtain ⟨S, _, hS_conn, hS_not⟩ := exists_connected_component_not_graphBound H₁ hk hH₁_not
  let H₀ := H₁.induce S
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let H : SimpleGraph (Fin (Fintype.card S)) := SimpleGraph.comap e.symm H₀
  let iso : H₀ ≃g H := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [H] }
  -- Map `H →g G` via `e.symm` followed by `Subtype.val`.
  let emb : H →g G :=
    { toFun := fun v ↦ (e.symm v).1
      map_rel' := fun {a b} hab ↦ hH₁_le hab }
  have hemb_inj : Function.Injective emb :=
    Subtype.val_injective.comp e.symm.injective
  have hH_conn : H.Connected := iso.connected_iff.mp hS_conn
  have hH_col : H.Colorable 3 := let ⟨cG⟩ := hGcol; ⟨cG.comp emb⟩
  have hH_eg : (g : ℕ∞) ≤ H.egirth := by
    rw [SimpleGraph.le_egirth]
    intro a W hW
    have hW' : (W.map emb).IsCycle :=
      (SimpleGraph.Walk.map_isCycle_iff_of_injective hemb_inj).mpr hW
    simpa using SimpleGraph.le_egirth.mp hGeg (emb a) (W.map emb) hW'
  have hH_not : ¬ GraphBound H k := by
    intro hgb
    exact hS_not (hgb.of_equiv iso.toEquiv (fun _ _ ↦ iso.map_rel_iff.symm))
  have hH_notAcyc : ¬ H.IsAcyclic := by
    intro hacyc
    have hK1 : graphThreshold H = 1 := hg_graphThreshold_eq_one_of_isAcyclic hacyc
    have hgb : GraphBound H k := (hK1 ▸ (graphThreshold_spec H).2).of_le hk
    exact hH_not hgb
  have hH_gir : g ≤ H.girth := by
    obtain ⟨a, c, hc, heq⟩ := SimpleGraph.exists_girth_eq_length.mpr hH_notAcyc
    have hle := SimpleGraph.le_egirth.mp hH_eg a c hc
    rw [heq]; exact_mod_cast hle
  have hH_deg : ∀ v, H.degree v ≤ 2 * k := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hGdeg (emb v),
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn emb ?_ ?_
    · intro w hw
      exact (SimpleGraph.mem_neighborFinset G (emb v) (emb w)).mpr
        (emb.map_rel ((SimpleGraph.mem_neighborFinset H v w).mp hw))
    · intro a _ b _ h; exact hemb_inj h
  have hH_K : graphThreshold H = k + 1 := by
    have hle : graphThreshold H ≤ k + 1 := by
      have h1 := hg_graphThreshold_le_of_degree H (Δ := 2 * k) hH_deg
      omega
    have hge : k + 1 ≤ graphThreshold H := by
      by_contra hlt; push_neg at hlt
      exact hH_not ((graphThreshold_spec H).2.of_le (by omega))
    omega
  -- Edge-minimality of `H`: any `H' < H` pushes forward to a subgraph `H₂ ≤ H₁` with fewer edges.
  have hH_edgeMin : ∀ (H' : SimpleGraph (Fin (Fintype.card S))) [DecidableRel H'.Adj],
      H' < H → GraphBound H' k := by
    intro H' _ hlt
    have hle' : H' ≤ H := le_of_lt hlt
    have hne' : H' ≠ H := ne_of_lt hlt
    obtain ⟨u, v, huvH, huvH'⟩ : ∃ u v, H.Adj u v ∧ ¬ H'.Adj u v := by
      by_contra hall; push_neg at hall
      apply hne'
      exact le_antisymm hle' (fun a b hab ↦ hall a b hab)
    let H₂ : SimpleGraph (Fin n) :=
      { Adj := fun x y ↦ ∃ a b : Fin (Fintype.card S), emb a = x ∧ emb b = y ∧ H'.Adj a b
        symm := by rintro x y ⟨a, b, rfl, rfl, hab⟩; exact ⟨b, a, rfl, rfl, hab.symm⟩
        loopless := by
          rintro x ⟨a, b, ha, hb, hab⟩
          have : a = b := hemb_inj (ha.trans hb.symm)
          subst this; exact H'.loopless a hab }
    have hH₂_le : H₂ ≤ H₁ := by
      rintro x y ⟨a, b, rfl, rfl, hab⟩
      exact hle' hab
    have hsub : H₂.edgeFinset ⊂ H₁.edgeFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro e' he'
        rw [SimpleGraph.mem_edgeFinset] at he' ⊢
        exact SimpleGraph.edgeSet_mono hH₂_le he'
      · intro heq
        have hmem1 : s(emb u, emb v) ∈ H₁.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset]; exact huvH
        rw [← heq, SimpleGraph.mem_edgeFinset] at hmem1
        rcases hmem1 with ⟨a, b, ha, hb, hab⟩
        have h1 : a = u := hemb_inj ha
        have h2 : b = v := hemb_inj hb
        subst h1 h2
        exact huvH' hab
    have hH₂_gb : GraphBound H₂ k := hH₁_min H₂ hH₂_le (Finset.card_lt_card hsub)
    exact GraphBound.of_injective (H := H₂) emb hemb_inj (fun a b hab ↦ ⟨a, b, rfl, rfl, hab⟩) hH₂_gb
  -- Vertex-minimality of `H`: every vertex `v` has a neighbor `w`, so deleting `v` embeds in `H - vw`.
  have hH_vertMin : ∀ v : Fin (Fintype.card S), GraphBound (H.induce {w | w ≠ v}) k := by
    intro v
    have hex_edge : ∃ w, H.Adj v w := by
      -- Since `¬ H.IsAcyclic`, `H` has at least two vertices; connectedness gives a neighbor of `v`.
      obtain ⟨a, c, hc, _⟩ := SimpleGraph.exists_girth_eq_length.mpr hH_notAcyc
      cases hc_eq : c with
      | nil => rw [hc_eq] at hc; exact absurd hc SimpleGraph.Walk.IsCycle.not_of_nil
      | @cons _ b _ hab _ =>
        have hne_ab : a ≠ b := H.ne_of_adj hab
        have hex_ne : ∃ u, u ≠ v := by
          by_cases hav : a = v
          · exact ⟨b, by rw [← hav]; exact hne_ab.symm⟩
          · exact ⟨a, hav⟩
        obtain ⟨u, huv⟩ := hex_ne
        obtain ⟨p⟩ := hH_conn v u
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ w _ hvw _ => exact ⟨w, hvw⟩
    obtain ⟨w, hvw⟩ := hex_edge
    let H' := H.deleteEdges {s(v, w)}
    have hlt : H' < H := by
      refine lt_of_le_of_ne (SimpleGraph.deleteEdges_le _) ?_
      intro heq
      have : H'.Adj v w := heq.symm ▸ hvw
      exact (SimpleGraph.deleteEdges_adj.mp this).2 (Set.mem_singleton _)
    have hgb' : GraphBound H' k := hH_edgeMin H' hlt
    refine GraphBound.of_injective (Subtype.val : {x | x ≠ v} → Fin (Fintype.card S))
      Subtype.val_injective ?_ hgb'
    intro a b hab
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hab, ?_⟩
    rw [Set.mem_singleton_iff]
    intro heq
    have hmem : v ∈ s(a.1, b.1) := by rw [heq]; exact Sym2.mem_mk_left v w
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact a.2 h.symm
    · exact b.2 h.symm
  exact ⟨Fintype.card S, H, inferInstance, hH_conn, hH_col, hH_eg, hH_gir, hH_deg,
    hH_K, hH_not, hH_edgeMin, hH_vertMin⟩

/-- **No Finite Forbidden-Subgraph Characterization for `graphThreshold G ≤ k` (`k ≥ 1`).**
For every `k ≥ 1` and every finite family `ℱ` of finite graphs failing `GraphBound · k`,
there exists a finite connected `3`-colorable `2k`-regular graph `G` with `graphThreshold G = k + 1`
(hence `¬ GraphBound G k`) that contains no member of `ℱ` as a subgraph. -/
theorem no_finite_forbidden_subgraph_characterization {k t : ℕ} (hk : 1 ≤ k)
    (ℱ : Fin t → Σ n : ℕ, SimpleGraph (Fin n))
    (hℱ : ∀ i, ∀ [DecidableRel (ℱ i).2.Adj], ¬ GraphBound (ℱ i).2 k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.Colorable 3 ∧ (∀ v, G.degree v = 2 * k) ∧
      graphThreshold G = k + 1 ∧ ¬ GraphBound G k ∧
      ∀ i : Fin t, ∀ f : (ℱ i).2 →g G, ¬ Function.Injective f := by
  classical
  let g : ℕ := max 3 (1 + Finset.univ.sup (fun i : Fin t ↦ (ℱ i).2.girth))
  obtain ⟨n, G, hdec, hconn, hcol, heg, _, hdeg, hK⟩ :=
    exists_connected_regular_highGirth_threeColorable_threshold_eq hk (le_max_left 3 _)
  have hGnot : ¬ GraphBound G k := by
    intro hgb
    have := graphThreshold_le hk hgb
    omega
  refine ⟨n, G, hdec, hconn, hcol, hdeg, hK, hGnot, ?_⟩
  intro i f hfinj
  have hnotAcyc : ¬ (ℱ i).2.IsAcyclic := by
    intro hacyc
    have hK1 : graphThreshold (ℱ i).2 = 1 := hg_graphThreshold_eq_one_of_isAcyclic hacyc
    have hgb : GraphBound (ℱ i).2 k := (hK1 ▸ (graphThreshold_spec (ℱ i).2).2).of_le hk
    exact hℱ i hgb
  obtain ⟨a, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hnotAcyc
  have hcycG : (c.map f).IsCycle := (SimpleGraph.Walk.map_isCycle_iff_of_injective hfinj).mpr hc
  have hle : (g : ℕ∞) ≤ ((c.map f).length : ℕ∞) := SimpleGraph.le_egirth.mp heg (f a) (c.map f) hcycG
  have hle_nat : g ≤ c.length := by simpa using hle
  have hsup : (ℱ i).2.girth ≤ Finset.univ.sup (fun j : Fin t ↦ (ℱ j).2.girth) :=
    Finset.le_sup (f := fun j : Fin t ↦ (ℱ j).2.girth) (Finset.mem_univ i)
  have hg_gt : (ℱ i).2.girth < g := by
    have : 1 + Finset.univ.sup (fun j : Fin t ↦ (ℱ j).2.girth) ≤ g := le_max_right _ _
    omega
  omega

/-- **No Finite Forbidden-Induced-Subgraph Characterization for `graphThreshold G ≤ k` (`k ≥ 1`).**
Immediate strengthening: no finite family of graphs failing `GraphBound · k` characterizes
`{G : graphThreshold G ≤ k}` even by forbidden induced subgraphs. -/
theorem no_finite_forbidden_induced_subgraph_characterization {k t : ℕ} (hk : 1 ≤ k)
    (ℱ : Fin t → Σ n : ℕ, SimpleGraph (Fin n))
    (hℱ : ∀ i, ∀ [DecidableRel (ℱ i).2.Adj], ¬ GraphBound (ℱ i).2 k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.Colorable 3 ∧ (∀ v, G.degree v = 2 * k) ∧
      graphThreshold G = k + 1 ∧ ¬ GraphBound G k ∧
      ∀ i : Fin t, IsEmpty ((ℱ i).2 ↪g G) := by
  obtain ⟨n, G, hdec, hconn, hcol, hdeg, hK, hnot, hno⟩ :=
    no_finite_forbidden_subgraph_characterization hk ℱ hℱ
  exact ⟨n, G, hdec, hconn, hcol, hdeg, hK, hnot,
    fun i ↦ ⟨fun emb ↦ hno i emb.toHom emb.injective⟩⟩

end HighGirthExtremals

end Roommates
