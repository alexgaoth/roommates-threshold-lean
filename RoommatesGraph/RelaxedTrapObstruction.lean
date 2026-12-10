import RoommatesGraph.Defs
import RoommatesGraph.Upper
import RoommatesGraph.RelaxedOrientation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Combined Relaxed-Donation and Interlocking Multi-Trap Obstruction, and Complete `K_{3, b, c}` Classification (Theorem 62)

Unifies the two main lower-bound obstruction mechanisms of this repository on neighborhood-closed
instances (`hpn : N(M) ⊆ B ∪ M`):

1. **Relaxed party donations** (`RoommatesGraph.RelaxedOrientation`, Theorem 43.1): party vertex
   `b r` may donate low-rank slots `w ∈ Don r` satisfying `rank (b r) (b (r + 2)) + k ≤ rank (b r) w`,
   which require no trap.
2. **Interlocking multi-traps** (`RoommatesGraph.TrapObstruction`, Theorem 60.1): party vertex
   `b r` may accept mid-rank slots `w ∈ R r` (`rank (b r) (b (r + 1)) + k ≤ rank (b r) w`)
   protected by a closed trap `T r` containing `mate w`.

In addition, we strictly weaken the pairwise-disjointness hypothesis `Disjoint (T r) (T s)` of
`not_isKStable_of_interlocking_traps` to `∀ r s, r ≠ s → ∀ w ∈ R r, mate w ∉ T s`, proving the
trap pigeonhole bound directly on the union `U_NG = ⋃_{r ∈ ActTrapNG} T r` of active traps whose
`R`-partner's mate is not in `Good`.

Applying this unified obstruction to an explicit `13`-vertex preference profile on `K_{3, 5, 5}`
at `k = 4` (with `|T 0| = 3`, `|R 0| = 1`, `|Don 0| = 2`, `T 1 = T 2 = R 1 = R 2 = Don 1 = Don 2 = ∅`,
where `hT_no_hijack` holds vacuously because `T 0` lies inside color class `1` and has no edges to
`b 1`) yields pure-Lean proofs of:

* `Roommates.not_isKStable_of_relaxed_interlocking_traps` and
  `Roommates.not_graphBound_of_relaxed_interlocking_traps`: unified obstruction lemma.
* `Roommates.not_graphBound_completeTripartite_three_five_five_four`: `¬ GraphBound K_{3, 5, 5} 4`.
* `Roommates.graphThreshold_completeTripartite_three_five_five`: `K(K_{3, 5, 5}) = 5`.
* `Roommates.graphThreshold_completeTripartite_three_five_six`: `K(K_{3, 5, 6}) = 5`.
* `Roommates.graphThreshold_completeTripartite_three_eq` and
  `Roommates.graphThreshold_completeTripartite_three_eq_all`: complete zero-exception
  classification of `K(K_{3, b, c})` for every `b, c ≥ 1` (closing the sole two remaining
  `a = 3` exceptions of Theorem 43j).
* `Roommates.graphThreshold_completeTripartite_eq_except_seven_lines_ge_five` and
  `Roommates.graphThreshold_completeTripartite_le_four_eq`: sharpening Theorem 43g so all seven
  remaining open complete tripartite lines have `a ≥ 5`, and settling every `K_{a, b, c}` with
  `1 ≤ a ≤ b ≤ c` and `a ≤ 4` with zero exceptions.
-/

namespace Roommates

section UnifiedObstruction

private theorem fin3_add_two_add_one' (r : Fin 3) : r + 2 + 1 = r := by revert r; decide
private theorem fin3_add_two_add_two' (r : Fin 3) : r + 2 + 2 = r + 1 := by revert r; decide
private theorem fin3_add_one_add_one' (r : Fin 3) : r + 1 + 1 = r + 2 := by revert r; decide
private theorem fin3_add_one_add_two' (r : Fin 3) : r + 1 + 2 = r := by revert r; decide
private theorem fin3_add_two_ne'' (r : Fin 3) : r + 2 ≠ r := by revert r; decide
private theorem fin3_add_one_ne'' (r : Fin 3) : r + 1 ≠ r := by revert r; decide
private theorem fin3_add_one_ne_add_two' (r : Fin 3) : r + 1 ≠ r + 2 := by revert r; decide
private theorem fin3_cases' (r s : Fin 3) : s = r ∨ s = r + 1 ∨ s = r + 2 := by
  revert r s; decide

/-- A fixed-point-free involution on a finite set forces even cardinality. -/
private theorem even_card_of_fpf_invol' {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : ∃ m, S.card = 2 * m := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hE : S = ∅
    · subst hE; simp at hn; exact ⟨0, by omega⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hfx : f x ∈ S := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let S' := (S.erase x).erase (f x)
      have hsub : S' ⊆ S := fun y hy =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hcard_S' : S'.card + 2 = S.card := by
        have h1 : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
        have hc1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one h1
        have hc2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy_ne_fx : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy1 : y ∈ S.erase x := (Finset.mem_erase.mp hy).2
        have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy1).1
        have hyS : y ∈ S := (Finset.mem_erase.mp hy1).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
        · intro h
          apply hy_ne_x
          have := congrArg f h
          rw [hinv y hyS, hinv x hx] at this
          exact this
        · intro h
          apply hy_ne_fx
          have := congrArg f h
          rw [hinv y hyS] at this
          exact this
      obtain ⟨m, hm⟩ :=
        ih S'.card (by omega) S' hmem' (fun y hy => hinv y (hsub hy))
          (fun y hy => hne y (hsub hy)) rfl
      exact ⟨m + 1, by omega⟩

/-- **Unified Relaxed-Donation and Interlocking Multi-Trap Obstruction Lemma (Theorem 62a).**
Strictly generalizes `not_isKStable_of_interlocking_traps` (Theorem 60.1, taking `Don = ∅` and
weakening `Disjoint (T r) (T s)` to `∀ w ∈ R r, mate w ∉ T s`), and generalizes
`not_isKStable_of_party_relaxed` (Theorem 43.1, `T = R = ∅`) when `hpn` (`N(M) ⊆ B ∪ M`) holds. -/
theorem not_isKStable_of_relaxed_interlocking_traps {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (b : Fin 3 → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (T R Don : Fin 3 → Finset α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, rank (b r) (b (r + 1)) + k ≤ rank (b r) (b (r + 2)))
    (hb2 : ∀ r, rank (b r) (b (r + 2)) + k ≤ rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpn : ∀ x y, pad x → G.Adj x y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x →
      pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < rank x x)
    (hT_pad : ∀ r, ∀ a ∈ T r, pad a)
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_mate_disj : ∀ r s, r ≠ s → ∀ w ∈ R r, mate w ∉ T s)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ rank w (b r) ≤ k)
    (hR_low : ∀ r, ∀ w ∈ R r, rank (b r) (b (r + 1)) + k ≤ rank (b r) w)
    (hDon_pad : ∀ r, ∀ w ∈ Don r, pad w)
    (hDon_low : ∀ r, ∀ w ∈ Don r, rank (b r) (b (r + 2)) + k ≤ rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → rank x y ≤ k →
      (pad y ∧ k < rank y x) ∨ (∃ r : Fin 3, y = b r ∧ (x ∈ R r ∨ x ∈ Don r)))
    (hT_block : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r,
      G.Adj (b r) a ∧ rank (b r) a + k ≤ rank (b r) w ∧ rank a (b r) + k ≤ rank a a)
    (hT_closed : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → rank y a ≤ k →
      mate y ∈ T r ∨ y = mate w)
    (hT_no_hijack : ∀ r, ∀ a ∈ T r, G.Adj (b (r + 1)) a →
      rank (b (r + 1)) (b (r + 2)) + k ≤ rank (b (r + 1)) a)
    (μ : Matching α) : ¬ IsKStable G rank k μ := by
  classical
  rintro ⟨hacc, hnb⟩
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.property
  have hmate_ne : ∀ x, pad x → mate x ≠ x := by
    intro x hp h
    have hadj := (hm x hp).2.2.1
    rw [h] at hadj
    exact G.loopless x hadj
  -- Displaced pads and 5-part partition of `D`.
  let D : Finset α := Finset.univ.filter (fun x => pad x ∧ μ.val x ≠ mate x)
  let Good : Finset α := D.filter (fun x => rank x (μ.val x) ≤ k)
  let Both : Finset α := D.filter (fun x => x ∈ Good ∧ mate x ∈ Good)
  let SD : Finset α := D.filter (fun x => μ.val x = x)
  let DR : Finset α := Good.filter (fun x => ∃ r : Fin 3, μ.val x = b r)
  let D0 : Finset α := D.filter (fun x => (∃ r : Fin 3, μ.val x = b r) ∧ x ∉ Good)
  let E0 : Finset α := D.filter (fun x => μ.val x ≠ x ∧ μ.val x ∈ D ∧ x ∉ Good ∧ μ.val x ∉ Good)
  let E1 : Finset α := D.filter (fun x => μ.val x ∈ D ∧ (x ∈ Good ∨ μ.val x ∈ Good))
  -- Party index partitions on `Fin 3`.
  let ActDon : Finset (Fin 3) := Finset.univ.filter (fun r => μ.val (b r) ∈ Don r)
  let ActDonG : Finset (Fin 3) :=
    Finset.univ.filter (fun r => μ.val (b r) ∈ Don r ∧ μ.val (b r) ∈ Good)
  let ActTrap : Finset (Fin 3) :=
    Finset.univ.filter (fun r => μ.val (b r) ∈ R r ∧ μ.val (b r) ∉ Don r)
  let NonR : Finset (Fin 3) :=
    Finset.univ.filter (fun r => pad (μ.val (b r)) ∧ μ.val (b r) ∉ Don r ∧ μ.val (b r) ∉ R r)
  let Vuln : Finset (Fin 3) :=
    Finset.univ.filter (fun r => μ.val (b r) = b r ∨ μ.val (b r) ∈ Don r)
  -- Basic closure properties of `D`.
  have hD_pad : ∀ x ∈ D, pad x := fun x hx => (Finset.mem_filter.mp hx).2.1
  have hD_ne_mate : ∀ x ∈ D, μ.val x ≠ mate x := fun x hx => (Finset.mem_filter.mp hx).2.2
  have hD_mate : ∀ x ∈ D, mate x ∈ D := by
    intro x hx
    obtain ⟨hp, hne⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hpm, hmm, -, -⟩ := hm x hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm, fun h => hne ?_⟩
    rw [hmm] at h
    have h' : μ.val (μ.val (mate x)) = μ.val x := by rw [h]
    rw [hinv] at h'
    exact h'.symm
  have hD_of_party : ∀ r : Fin 3, pad (μ.val (b r)) → μ.val (b r) ∈ D := by
    intro r hpw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw, fun h => ?_⟩
    rw [hinv] at h
    exact hpb (mate (μ.val (b r))) r (hm _ hpw).1 h.symm
  -- Every mate pair in `D` has at least one endpoint in `Good`.
  have hD_pair_good : ∀ x ∈ D, x ∈ Good ∨ mate x ∈ Good := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    obtain ⟨hxG, hmG⟩ := hcon
    have hmx := hD_mate x hx
    have hpx := hD_pad x hx
    have hne := hD_ne_mate x hx
    obtain ⟨hpm, hmm, hadj, hr1⟩ := hm x hpx
    obtain ⟨-, -, -, hr2⟩ := hm (mate x) hpm
    rw [hmm] at hr2
    have h1 : k < rank x (μ.val x) := by
      by_contra h; exact hxG (Finset.mem_filter.mpr ⟨hx, not_lt.mp h⟩)
    have h2 : k < rank (mate x) (μ.val (mate x)) := by
      by_contra h; exact hmG (Finset.mem_filter.mpr ⟨hmx, not_lt.mp h⟩)
    exact hnb x (mate x) ⟨hadj, hne, by omega, by omega⟩
  -- Every `x ∈ D` is unmatched, matched to some `b r`, or matched inside `D`.
  have hD_partner : ∀ x ∈ D, μ.val x = x ∨ (∃ r : Fin 3, μ.val x = b r) ∨ μ.val x ∈ D := by
    intro x hx
    have hpx := hD_pad x hx
    have hne := hD_ne_mate x hx
    rcases hacc x with hfix | hadj
    · exact Or.inl hfix
    · rcases hpn x (μ.val x) hpx hadj with ⟨r, hr⟩ | hpy
      · exact Or.inr (Or.inl ⟨r, hr⟩)
      · right; right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpy, fun h => hne ?_⟩
        have h' : μ.val (μ.val x) = mate (μ.val x) := h
        rw [hinv] at h'
        have := congrArg mate h'
        rw [(hm (μ.val x) hpy).2.1] at this
        exact this.symm
  have hGood_adj : ∀ x ∈ Good, G.Adj x (μ.val x) := by
    intro x hx
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hle : rank x (μ.val x) ≤ k := (Finset.mem_filter.mp hx).2
    rcases hacc x with hfix | hadj
    · have hs := hself x (hD_pad x hxD); rw [hfix] at hle; omega
    · exact hadj
  have hGood_dich : ∀ x ∈ Good, (x ∈ DR) ∨ (μ.val x ∈ D ∧ μ.val x ∉ Good) := by
    intro x hx
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hle : rank x (μ.val x) ≤ k := (Finset.mem_filter.mp hx).2
    have hadj := hGood_adj x hx
    rcases hlow x (μ.val x) (hD_pad x hxD) hadj (hD_ne_mate x hxD) hle with
      ⟨hpy, hgt⟩ | ⟨r, hr, _⟩
    · right
      have hyD : μ.val x ∈ D := by
        rcases hD_partner x hxD with hfix | ⟨r, hr⟩ | hyD
        · exfalso; rw [hfix] at hadj; exact G.loopless x hadj
        · exfalso; exact hpb (μ.val x) r hpy hr
        · exact hyD
      refine ⟨hyD, fun hyG => ?_⟩
      have hyle : rank (μ.val x) (μ.val (μ.val x)) ≤ k := (Finset.mem_filter.mp hyG).2
      rw [hinv] at hyle; omega
    · left; exact Finset.mem_filter.mpr ⟨hx, r, hr⟩
  have hDR_sub_Good : DR ⊆ Good := Finset.filter_subset _ _
  have hDR_sub_D : DR ⊆ D := hDR_sub_Good.trans (Finset.filter_subset _ _)
  -- Identity 1: `2 * Good.card = D.card + Both.card`.
  have hid1 : 2 * Good.card = D.card + Both.card := by
    have hbij : (D.filter (fun x => x ∉ Good)).card = (Good.filter (fun x => mate x ∉ Good)).card := by
      refine Finset.card_bij (fun x _ => mate x) ?_ ?_ ?_
      · intro x hx
        have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
        have hxNG : x ∉ Good := (Finset.mem_filter.mp hx).2
        have hmG : mate x ∈ Good := (hD_pair_good x hxD).resolve_left hxNG
        refine Finset.mem_filter.mpr ⟨hmG, ?_⟩
        rw [(hm x (hD_pad x hxD)).2.1]; exact hxNG
      · intro x hx y hy hxy
        have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
        have hyD : y ∈ D := (Finset.mem_filter.mp hy).1
        have := congrArg mate hxy
        rwa [(hm x (hD_pad x hxD)).2.1, (hm y (hD_pad y hyD)).2.1] at this
      · intro y hy
        have hyG : y ∈ Good := (Finset.mem_filter.mp hy).1
        have hyD : y ∈ D := (Finset.mem_filter.mp hyG).1
        have hmyNG : mate y ∉ Good := (Finset.mem_filter.mp hy).2
        exact ⟨mate y, Finset.mem_filter.mpr ⟨hD_mate y hyD, hmyNG⟩, (hm y (hD_pad y hyD)).2.1⟩
    have hD_split : D.card = Good.card + (D.filter (fun x => x ∉ Good)).card := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := D) (p := fun x => x ∈ Good)
      have hEq : D.filter (fun x => x ∈ Good) = Good := by
        ext x; simp only [Finset.mem_filter, Good]; tauto
      rw [hEq] at h1; omega
    have hG_split : Good.card = Both.card + (Good.filter (fun x => mate x ∉ Good)).card := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := Good) (p := fun x => mate x ∈ Good)
      have hEq : Good.filter (fun x => mate x ∈ Good) = Both := by
        ext x; simp only [Finset.mem_filter, Both, Good]; tauto
      rw [hEq] at h1; omega
    omega
  -- Identity 2: `E1.card = 2 * (E1 ∩ Good).card`.
  have hid2 : E1.card = 2 * (E1.filter (fun x => x ∈ Good)).card := by
    have hbij : (E1.filter (fun x => x ∈ Good)).card = (E1.filter (fun x => x ∉ Good)).card := by
      refine Finset.card_bij (fun x _ => μ.val x) ?_ ?_ ?_
      · intro x hx
        have hxE1 : x ∈ E1 := (Finset.mem_filter.mp hx).1
        have hxG : x ∈ Good := (Finset.mem_filter.mp hx).2
        have hxD : x ∈ D := (Finset.mem_filter.mp hxE1).1
        have hyD : μ.val x ∈ D := (Finset.mem_filter.mp hxE1).2.1
        have hyNG : μ.val x ∉ Good := by
          rcases hGood_dich x hxG with hxDR | ⟨-, hyNG⟩
          · obtain ⟨-, r, hr⟩ := Finset.mem_filter.mp hxDR
            exact absurd hr (hpb _ r (hD_pad _ hyD))
          · exact hyNG
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyD, ?_, Or.inr ?_⟩, hyNG⟩
        · rw [hinv]; exact hxD
        · rw [hinv]; exact hxG
      · intro x _ y _ hxy
        have := congrArg μ.val hxy
        rwa [hinv, hinv] at this
      · intro y hy
        have hyE1 : y ∈ E1 := (Finset.mem_filter.mp hy).1
        have hyNG : y ∉ Good := (Finset.mem_filter.mp hy).2
        have hyD : y ∈ D := (Finset.mem_filter.mp hyE1).1
        have hxD : μ.val y ∈ D := (Finset.mem_filter.mp hyE1).2.1
        have hxG : μ.val y ∈ Good := (Finset.mem_filter.mp hyE1).2.2.resolve_left hyNG
        refine ⟨μ.val y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxD, ?_, Or.inl hxG⟩, hxG⟩, hinv y⟩
        rw [hinv]; exact hyD
    have hsp := Finset.filter_card_add_filter_neg_card_eq_card (s := E1) (p := fun x => x ∈ Good)
    omega
  -- Identity 3: `Good.card = (E1 ∩ Good).card + DR.card`.
  have hid3 : Good.card = (E1.filter (fun x => x ∈ Good)).card + DR.card := by
    have hdisj : Disjoint (E1.filter (fun x => x ∈ Good)) DR := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hyD : μ.val x ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.1
      obtain ⟨-, r, hr⟩ := Finset.mem_filter.mp hx2
      exact hpb (μ.val x) r (hD_pad _ hyD) hr
    have hunion : Good = E1.filter (fun x => x ∈ Good) ∪ DR := by
      ext x; simp only [Finset.mem_union]; constructor
      · intro hxG
        rcases hGood_dich x hxG with hxDR | ⟨hyD, -⟩
        · exact Or.inr hxDR
        · left
          have hxD : x ∈ D := (Finset.mem_filter.mp hxG).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxD, hyD, Or.inl hxG⟩, hxG⟩
      · rintro (hx1 | hx2)
        · exact (Finset.mem_filter.mp hx1).2
        · exact hDR_sub_Good hx2
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj]
  -- Identity 4: 5-part disjoint partition `D = SD ∪ DR ∪ D0 ∪ E0 ∪ E1`.
  have hid4 : D.card = SD.card + DR.card + D0.card + E0.card + E1.card := by
    have hsub_SD : SD ⊆ D := Finset.filter_subset _ _
    have hsub_D0 : D0 ⊆ D := Finset.filter_subset _ _
    have hsub_E0 : E0 ⊆ D := Finset.filter_subset _ _
    have hsub_E1 : E1 ⊆ D := Finset.filter_subset _ _
    have hd_SD_DR : Disjoint SD DR := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hfix : μ.val x = x := (Finset.mem_filter.mp hx1).2
      obtain ⟨-, r, hr⟩ := Finset.mem_filter.mp hx2
      exact hpb x r (hD_pad x (hsub_SD hx1)) (hfix.symm.trans hr)
    have hd_SD_D0 : Disjoint SD D0 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hfix : μ.val x = x := (Finset.mem_filter.mp hx1).2
      obtain ⟨-, ⟨r, hr⟩, -⟩ := Finset.mem_filter.mp hx2
      exact hpb x r (hD_pad x (hsub_SD hx1)) (hfix.symm.trans hr)
    have hd_DR_D0 : Disjoint DR D0 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2.2 (hDR_sub_Good hx1)
    have hd_E0_E1 : Disjoint E0 E1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, -, -, h1, h2⟩ := Finset.mem_filter.mp hx1
      rcases (Finset.mem_filter.mp hx2).2.2 with h | h
      · exact h1 h
      · exact h2 h
    have hd_SD_E0 : Disjoint SD E0 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2.1 (Finset.mem_filter.mp hx1).2
    have hd_SD_E1 : Disjoint SD E1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hfix : μ.val x = x := (Finset.mem_filter.mp hx1).2
      have hself_x : k < rank x x := hself x (hD_pad x (hsub_SD hx1))
      have hxNG : x ∉ Good := by
        intro hxG; have hle := (Finset.mem_filter.mp hxG).2; rw [hfix] at hle; omega
      rcases (Finset.mem_filter.mp hx2).2.2 with h | h
      · exact hxNG h
      · rw [hfix] at h; exact hxNG h
    have hd_DR_E0 : Disjoint DR E0 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, r, hr⟩ := Finset.mem_filter.mp hx1
      exact hpb _ r (hD_pad _ (Finset.mem_filter.mp hx2).2.2.1) hr
    have hd_DR_E1 : Disjoint DR E1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, r, hr⟩ := Finset.mem_filter.mp hx1
      exact hpb _ r (hD_pad _ (Finset.mem_filter.mp hx2).2.1) hr
    have hd_D0_E0 : Disjoint D0 E0 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, ⟨r, hr⟩, -⟩ := Finset.mem_filter.mp hx1
      exact hpb _ r (hD_pad _ (Finset.mem_filter.mp hx2).2.2.1) hr
    have hd_D0_E1 : Disjoint D0 E1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, ⟨r, hr⟩, -⟩ := Finset.mem_filter.mp hx1
      exact hpb _ r (hD_pad _ (Finset.mem_filter.mp hx2).2.1) hr
    have hunion : D = SD ∪ DR ∪ D0 ∪ E0 ∪ E1 := by
      ext x; simp only [Finset.mem_union]; constructor
      · intro hxD
        rcases hD_partner x hxD with hfix | ⟨r, hr⟩ | hyD
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hxD, hfix⟩))))
        · by_cases hxG : x ∈ Good
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hxG, r, hr⟩))))
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hxD, ⟨r, hr⟩, hxG⟩)))
        · by_cases hfix : μ.val x = x
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hxD, hfix⟩))))
          · by_cases hG : x ∈ Good ∨ μ.val x ∈ Good
            · exact Or.inr (Finset.mem_filter.mpr ⟨hxD, hyD, hG⟩)
            · push_neg at hG
              exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hxD, hfix, hyD, hG.1, hG.2⟩))
      · rintro ((((h | h) | h) | h) | h)
        · exact hsub_SD h
        · exact hDR_sub_D h
        · exact hsub_D0 h
        · exact hsub_E0 h
        · exact hsub_E1 h
    rw [hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hd_SD_DR
    · simp only [Finset.disjoint_union_left]; exact ⟨hd_SD_D0, hd_DR_D0⟩
    · simp only [Finset.disjoint_union_left]; exact ⟨⟨hd_SD_E0, hd_DR_E0⟩, hd_D0_E0⟩
    · simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨hd_SD_E1, hd_DR_E1⟩, hd_D0_E1⟩, hd_E0_E1⟩
  -- Golden balance equation: `SD.card + D0.card + E0.card + Both.card = DR.card`.
  have hgolden : SD.card + D0.card + E0.card + Both.card = DR.card := by omega
  -- Every `r ∈ ActTrap` has `μ.val (b r) ∈ Good`.
  have hActTrap_Good : ∀ r ∈ ActTrap, μ.val (b r) ∈ Good := by
    intro r hr
    have hwR : μ.val (b r) ∈ R r := (Finset.mem_filter.mp hr).2.1
    refine Finset.mem_filter.mpr ⟨hD_of_party r (hR_sub r _ hwR).1, ?_⟩
    rw [hinv]; exact (hR_good r _ hwR).2
  -- Every `r ∈ NonR` has `μ.val (b r) ∈ D0` (hence `∉ Good`).
  have hNonR_D0 : ∀ r ∈ NonR, μ.val (b r) ∈ D0 := by
    intro r hr
    obtain ⟨hpw, hwnD, hwnR⟩ := (Finset.mem_filter.mp hr).2
    have hwD := hD_of_party r hpw
    refine Finset.mem_filter.mpr ⟨hwD, ⟨r, hinv (b r)⟩, fun hwG => ?_⟩
    have hadj := hGood_adj _ hwG
    have hle := (Finset.mem_filter.mp hwG).2
    rw [hinv] at hadj hle
    rcases hlow _ (b r) hpw hadj (fun h => hD_ne_mate _ hwD (by rw [hinv]; exact h)) hle with
      ⟨hpb', -⟩ | ⟨s, hs, hmem⟩
    · exact hpb (b r) r hpb' rfl
    · have hrs : r = s := hb hs
      subst hrs
      rcases hmem with hR | hDon
      · exact hwnR hR
      · exact hwnD hDon
  -- Bijection `ActDonG ∪ ActTrap ≃ DR` via `r ↦ μ.val (b r)`.
  have hdisj_ADG_AT : Disjoint ActDonG ActTrap := by
    rw [Finset.disjoint_left]; intro r h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.1
  have hDR_card : ActDonG.card + ActTrap.card = DR.card := by
    rw [← Finset.card_union_of_disjoint hdisj_ADG_AT]
    refine Finset.card_bij (fun r _ => μ.val (b r)) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_union.mp hr with hD' | hT'
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hD').2.2, r, hinv (b r)⟩
      · exact Finset.mem_filter.mpr ⟨hActTrap_Good r hT', r, hinv (b r)⟩
    · intro r1 _ r2 _ h
      have := congrArg μ.val h; rw [hinv, hinv] at this; exact hb this
    · intro x hx
      obtain ⟨hxG, r, hr⟩ := Finset.mem_filter.mp hx
      have hbr : μ.val (b r) = x := by rw [← hr, hinv]
      have hxD : x ∈ D := (Finset.mem_filter.mp hxG).1
      have hadj := hGood_adj x hxG
      have hle := (Finset.mem_filter.mp hxG).2
      rw [hr] at hadj hle
      rcases hlow x (b r) (hD_pad x hxD) hadj (by rw [← hr]; exact hD_ne_mate x hxD) hle with
        ⟨hpb', -⟩ | ⟨s, hs, hmem⟩
      · exact absurd rfl (hpb (b r) r hpb')
      · have hrs : r = s := hb hs; subst hrs
        by_cases hxDon : x ∈ Don r
        · exact ⟨r, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr ▸ hxDon, hbr ▸ hxG⟩), hbr⟩
        · have hxR : x ∈ R r := hmem.resolve_right hxDon
          exact ⟨r, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr ▸ hxR, hbr ▸ hxDon⟩), hbr⟩
  -- Bijection `NonR ∪ (ActDon \ ActDonG) ≃ D0` via `r ↦ μ.val (b r)`.
  let ActDonNG : Finset (Fin 3) :=
    Finset.univ.filter (fun r => μ.val (b r) ∈ Don r ∧ μ.val (b r) ∉ Good)
  have hdisj_NR_ADNG : Disjoint NonR ActDonNG := by
    rw [Finset.disjoint_left]; intro r h1 h2
    exact (Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.1
  have hD0_card : NonR.card + ActDonNG.card = D0.card := by
    rw [← Finset.card_union_of_disjoint hdisj_NR_ADNG]
    refine Finset.card_bij (fun r _ => μ.val (b r)) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_union.mp hr with hN | hD'
      · exact hNonR_D0 r hN
      · obtain ⟨hwDon, hwNG⟩ := (Finset.mem_filter.mp hD').2
        exact Finset.mem_filter.mpr ⟨hD_of_party r (hDon_pad r _ hwDon), ⟨r, hinv (b r)⟩, hwNG⟩
    · intro r1 _ r2 _ h
      have := congrArg μ.val h; rw [hinv, hinv] at this; exact hb this
    · intro x hx
      obtain ⟨hxD, ⟨r, hr⟩, hxNG⟩ := Finset.mem_filter.mp hx
      have hbr : μ.val (b r) = x := by rw [← hr, hinv]
      by_cases hxDon : x ∈ Don r
      · exact ⟨r, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr ▸ hxDon, hbr ▸ hxNG⟩), hbr⟩
      · have hxNR : x ∉ R r := by
          intro hxR
          have : r ∈ ActTrap := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr ▸ hxR, hbr ▸ hxDon⟩
          have := hActTrap_Good r this
          rw [hbr] at this
          exact hxNG this
        exact ⟨r, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr ▸ hD_pad x hxD, hbr ▸ hxDon, hbr ▸ hxNR⟩), hbr⟩
  -- Union-trap pigeonhole bound on `ActTrap` (WITHOUT `hT_disj`, using only `hR_mate_disj`!).
  let ActTrapG : Finset (Fin 3) := ActTrap.filter (fun r => mate (μ.val (b r)) ∈ Good)
  let ActTrapNG : Finset (Fin 3) := ActTrap.filter (fun r => mate (μ.val (b r)) ∉ Good)
  have hActTrap_split : ActTrap.card = ActTrapG.card + ActTrapNG.card :=
    (Finset.filter_card_add_filter_neg_card_eq_card (s := ActTrap)
      (p := fun r => mate (μ.val (b r)) ∈ Good)).symm
  let U_NG : Finset α := ActTrapNG.biUnion T
  let A_NG : Finset α := D ∩ U_NG
  let W_NG : Finset α := D.filter (fun y => mate y ∈ U_NG)
  -- `B_act = {mate (μ (b r)) : r ∈ ActTrapG} ⊆ Both` has size `ActTrapG.card` and is disjoint from `U_NG`.
  let B_act : Finset α := ActTrapG.image (fun r => mate (μ.val (b r)))
  have hB_act_card : B_act.card = ActTrapG.card := by
    refine Finset.card_image_of_injOn ?_
    intro r1 hr1 r2 hr2 h
    have hr1T : r1 ∈ ActTrap := (Finset.mem_filter.mp hr1).1
    have hr2T : r2 ∈ ActTrap := (Finset.mem_filter.mp hr2).1
    have hp1 : pad (μ.val (b r1)) := (hR_sub r1 _ (Finset.mem_filter.mp hr1T).2.1).1
    have hp2 : pad (μ.val (b r2)) := (hR_sub r2 _ (Finset.mem_filter.mp hr2T).2.1).1
    have h' := congrArg mate h
    rw [(hm _ hp1).2.1, (hm _ hp2).2.1] at h'
    have h'' := congrArg μ.val h'
    rw [hinv, hinv] at h''
    exact hb h''
  have hB_act_sub_Both : B_act ⊆ Both := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    have hrT : r ∈ ActTrap := (Finset.mem_filter.mp hr).1
    have hmwG : mate (μ.val (b r)) ∈ Good := (Finset.mem_filter.mp hr).2
    have hwG : μ.val (b r) ∈ Good := hActTrap_Good r hrT
    have hpw : pad (μ.val (b r)) := (hR_sub r _ (Finset.mem_filter.mp hrT).2.1).1
    have hmwD : mate (μ.val (b r)) ∈ D := hD_mate _ (hD_of_party r hpw)
    refine Finset.mem_filter.mpr ⟨hmwD, hmwG, ?_⟩
    rw [(hm _ hpw).2.1]; exact hwG
  have hB_act_disj_UNG : Disjoint B_act U_NG := by
    rw [Finset.disjoint_left]
    intro a haB haU
    obtain ⟨r, hrG, rfl⟩ := Finset.mem_image.mp haB
    obtain ⟨s, hsNG, haTs⟩ := Finset.mem_biUnion.mp haU
    have hrT : r ∈ ActTrap := (Finset.mem_filter.mp hrG).1
    have hwR : μ.val (b r) ∈ R r := (Finset.mem_filter.mp hrT).2.1
    have hrs : r ≠ s := by
      intro heq; subst heq
      exact (Finset.mem_filter.mp hsNG).2 (Finset.mem_filter.mp hrG).2
    exact hR_mate_disj r s hrs _ hwR haTs
  -- Pair identity on `A_NG` and `W_NG`.
  have hpair_UNG : (A_NG ∩ Good).card + (W_NG ∩ Good).card = A_NG.card + (A_NG ∩ Both).card := by
    have hW_eq : (W_NG ∩ Good).card = (A_NG.filter (fun a => mate a ∈ Good)).card := by
      refine Finset.card_bij (fun y _ => mate y) ?_ ?_ ?_
      · intro y hy
        have hyW : y ∈ W_NG := (Finset.mem_inter.mp hy).1
        have hyG : y ∈ Good := (Finset.mem_inter.mp hy).2
        have hyD : y ∈ D := (Finset.mem_filter.mp hyW).1
        have hmyU : mate y ∈ U_NG := (Finset.mem_filter.mp hyW).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hD_mate y hyD, hmyU⟩, ?_⟩
        rw [(hm y (hD_pad y hyD)).2.1]; exact hyG
      · intro y1 hy1 y2 hy2 h
        have hy1D : y1 ∈ D := (Finset.mem_filter.mp (Finset.mem_inter.mp hy1).1).1
        have hy2D : y2 ∈ D := (Finset.mem_filter.mp (Finset.mem_inter.mp hy2).1).1
        have := congrArg mate h
        rwa [(hm y1 (hD_pad y1 hy1D)).2.1, (hm y2 (hD_pad y2 hy2D)).2.1] at this
      · intro a ha
        have haA : a ∈ A_NG := (Finset.mem_filter.mp ha).1
        have haD : a ∈ D := (Finset.mem_inter.mp haA).1
        have haU : a ∈ U_NG := (Finset.mem_inter.mp haA).2
        have hmaG : mate a ∈ Good := (Finset.mem_filter.mp ha).2
        refine ⟨mate a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hD_mate a haD, ?_⟩, hmaG⟩,
          (hm a (hD_pad a haD)).2.1⟩
        rw [(hm a (hD_pad a haD)).2.1]; exact haU
    rw [hW_eq]
    have h1 : A_NG.card = (A_NG.filter (fun a => a ∈ Good)).card + (A_NG.filter (fun a => a ∉ Good)).card :=
      (Finset.filter_card_add_filter_neg_card_eq_card (s := A_NG) (p := fun a => a ∈ Good)).symm
    have h2 : (A_NG.filter (fun a => mate a ∈ Good)).card =
        (A_NG.filter (fun a => mate a ∈ Good ∧ a ∈ Good)).card +
        (A_NG.filter (fun a => mate a ∈ Good ∧ a ∉ Good)).card := by
      have := (Finset.filter_card_add_filter_neg_card_eq_card
        (s := A_NG.filter (fun a => mate a ∈ Good)) (p := fun a => a ∈ Good)).symm
      simpa only [Finset.filter_filter] using this
    have hAG_eq : A_NG.filter (fun a => a ∈ Good) = A_NG ∩ Good := by
      ext a; simp only [Finset.mem_filter, Finset.mem_inter]
    have hAB_eq : A_NG.filter (fun a => mate a ∈ Good ∧ a ∈ Good) = A_NG ∩ Both := by
      ext a; simp only [Finset.mem_filter, Finset.mem_inter, Both, A_NG]; tauto
    have hAN_eq : A_NG.filter (fun a => mate a ∈ Good ∧ a ∉ Good) = A_NG.filter (fun a => a ∉ Good) := by
      ext a; simp only [Finset.mem_filter]; constructor
      · rintro ⟨ha, -, haNG⟩; exact ⟨ha, haNG⟩
      · rintro ⟨ha, haNG⟩
        exact ⟨ha, (hD_pair_good a (Finset.mem_inter.mp ha).1).resolve_left haNG, haNG⟩
    rw [hAG_eq] at h1; rw [hAB_eq, hAN_eq] at h2; omega
  -- No `a ∈ A_NG` is unmatched (`a ∉ SD`).
  have hANG_no_SD : ∀ a ∈ A_NG, a ∉ SD := by
    intro a ha haSD
    have haU : a ∈ U_NG := (Finset.mem_inter.mp ha).2
    obtain ⟨r, hrNG, haTr⟩ := Finset.mem_biUnion.mp haU
    have hrT : r ∈ ActTrap := (Finset.mem_filter.mp hrNG).1
    have hwR : μ.val (b r) ∈ R r := (Finset.mem_filter.mp hrT).2.1
    have hfix : μ.val a = a := (Finset.mem_filter.mp haSD).2
    obtain ⟨hadj, hbr_gain, ha_gain⟩ := hT_block r (μ.val (b r)) hwR a haTr
    have hne : μ.val (b r) ≠ a := by
      intro h
      have h' : b r = a := by rw [← hinv (b r), h, hfix]
      exact hpb a r (hT_pad r a haTr) h'.symm
    exact hnb (b r) a ⟨hadj, hne, hbr_gain, by rw [hfix]; exact ha_gain⟩
  -- `W_act_NG = {μ (b r) : r ∈ ActTrapNG} ⊆ W_NG ∩ Good` has size `ActTrapNG.card`.
  let W_act_NG : Finset α := ActTrapNG.image (fun r => μ.val (b r))
  have hW_act_card : W_act_NG.card = ActTrapNG.card := by
    refine Finset.card_image_of_injOn ?_
    intro r1 _ r2 _ h
    have := congrArg μ.val h; rw [hinv, hinv] at this; exact hb this
  have hW_act_sub : W_act_NG ⊆ W_NG ∩ Good := by
    intro w hw
    obtain ⟨r, hrNG, rfl⟩ := Finset.mem_image.mp hw
    have hrT : r ∈ ActTrap := (Finset.mem_filter.mp hrNG).1
    have hwR : μ.val (b r) ∈ R r := (Finset.mem_filter.mp hrT).2.1
    have hwG : μ.val (b r) ∈ Good := hActTrap_Good r hrT
    have hwD : μ.val (b r) ∈ D := (Finset.mem_filter.mp hwG).1
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hwD, ?_⟩, hwG⟩
    exact Finset.mem_biUnion.mpr ⟨r, hrNG, (hR_sub r _ hwR).2⟩
  -- Every `a ∈ A_NG ∩ (E1 \ Good)` injects via `μ.val` into `(W_NG ∩ Good) \ W_act_NG`.
  let ANG_E1NG : Finset α := A_NG.filter (fun a => a ∈ E1 ∧ a ∉ Good)
  have hinj_E1_UNG : ANG_E1NG.card ≤ ((W_NG ∩ Good) \ W_act_NG).card := by
    refine Finset.card_le_card_of_injOn μ.val ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe] at ha ⊢
      have haA : a ∈ A_NG := (Finset.mem_filter.mp ha).1
      have haE1 : a ∈ E1 := (Finset.mem_filter.mp ha).2.1
      have haNG : a ∉ Good := (Finset.mem_filter.mp ha).2.2
      have haD : a ∈ D := (Finset.mem_inter.mp haA).1
      have haU : a ∈ U_NG := (Finset.mem_inter.mp haA).2
      obtain ⟨r, hrNG, haTr⟩ := Finset.mem_biUnion.mp haU
      have hrT : r ∈ ActTrap := (Finset.mem_filter.mp hrNG).1
      have hwR : μ.val (b r) ∈ R r := (Finset.mem_filter.mp hrT).2.1
      have hmwNG : mate (μ.val (b r)) ∉ Good := (Finset.mem_filter.mp hrNG).2
      have hyD : μ.val a ∈ D := (Finset.mem_filter.mp haE1).2.1
      have hyG : μ.val a ∈ Good := (Finset.mem_filter.mp haE1).2.2.resolve_left haNG
      have hy_not_Wact : μ.val a ∉ W_act_NG := by
        intro hmem
        obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hmem
        have h' : b s = a := by
          have := congrArg μ.val hs; rwa [hinv, hinv] at this
        exact hpb a s (hD_pad a haD) h'.symm
      have hy_adj : G.Adj (μ.val a) a := by
        have := hGood_adj (μ.val a) hyG; rwa [hinv] at this
      have hy_le : rank (μ.val a) a ≤ k := by
        have := (Finset.mem_filter.mp hyG).2; rwa [hinv] at this
      have hmyU : mate (μ.val a) ∈ U_NG := by
        rcases hT_closed r (μ.val (b r)) hwR a haTr (μ.val a) (hD_pad _ hyD) (hD_ne_mate a haD)
          hy_adj hy_le with h | h
        · exact Finset.mem_biUnion.mpr ⟨r, hrNG, h⟩
        · exact absurd (h ▸ hyG) hmwNG
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hyD, hmyU⟩, hyG⟩,
        hy_not_Wact⟩
    · intro a1 _ a2 _ h
      have := congrArg μ.val h; rwa [hinv, hinv] at this
  have hcard_sdiff_UNG : ((W_NG ∩ Good) \ W_act_NG).card + ActTrapNG.card = (W_NG ∩ Good).card := by
    rw [← hW_act_card, Finset.card_sdiff_add_card_eq_card hW_act_sub]
  -- Cover `A_NG ⊆ (A_NG ∩ Good) ∪ ANG_E1NG ∪ (A_NG ∩ E0) ∪ (A_NG ∩ D0)`.
  have hcover_ANG : A_NG ⊆ (A_NG ∩ Good) ∪ ANG_E1NG ∪ (A_NG ∩ E0) ∪ (A_NG ∩ D0) := by
    intro a ha
    have haD : a ∈ D := (Finset.mem_inter.mp ha).1
    by_cases haG : a ∈ Good
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨ha, haG⟩)))
    · rcases hD_partner a haD with hfix | ⟨s, hs⟩ | hyD
      · exact absurd (show a ∈ SD from Finset.mem_filter.mpr ⟨haD, hfix⟩) (hANG_no_SD a ha)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨ha, Finset.mem_filter.mpr ⟨haD, ⟨s, hs⟩, haG⟩⟩)
      · by_cases hfix : μ.val a = a
        · exact absurd (show a ∈ SD from Finset.mem_filter.mpr ⟨haD, hfix⟩) (hANG_no_SD a ha)
        · by_cases hyG : μ.val a ∈ Good
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨ha, Finset.mem_filter.mpr ⟨haD, hyD, Or.inr hyG⟩, haG⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨haD, hfix, hyD, haG, hyG⟩⟩))
  have hcard_ANG_le :
      A_NG.card ≤ (A_NG ∩ Good).card + ANG_E1NG.card + (A_NG ∩ E0).card + (A_NG ∩ D0).card := by
    calc A_NG.card
        ≤ ((A_NG ∩ Good) ∪ ANG_E1NG ∪ (A_NG ∩ E0) ∪ (A_NG ∩ D0)).card := Finset.card_le_card hcover_ANG
      _ ≤ ((A_NG ∩ Good) ∪ ANG_E1NG ∪ (A_NG ∩ E0)).card + (A_NG ∩ D0).card := Finset.card_union_le _ _
      _ ≤ ((A_NG ∩ Good) ∪ ANG_E1NG).card + (A_NG ∩ E0).card + (A_NG ∩ D0).card := by
          have := Finset.card_union_le ((A_NG ∩ Good) ∪ ANG_E1NG) (A_NG ∩ E0); omega
      _ ≤ (A_NG ∩ Good).card + ANG_E1NG.card + (A_NG ∩ E0).card + (A_NG ∩ D0).card := by
          have := Finset.card_union_le (A_NG ∩ Good) ANG_E1NG; omega
  have hActTrapNG_bound :
      ActTrapNG.card ≤ (A_NG ∩ Both).card + (A_NG ∩ E0).card + (A_NG ∩ D0).card := by omega
  have hBoth_union : ActTrapG.card + (A_NG ∩ Both).card ≤ Both.card := by
    rw [← hB_act_card]
    have hdisj_B : Disjoint B_act (A_NG ∩ Both) :=
      hB_act_disj_UNG.mono_right (Finset.inter_subset_left.trans Finset.inter_subset_right)
    rw [← Finset.card_union_of_disjoint hdisj_B]
    exact Finset.card_le_card (Finset.union_subset hB_act_sub_Both Finset.inter_subset_right)
  have hE0_sub : (A_NG ∩ E0).card ≤ E0.card := Finset.card_le_card Finset.inter_subset_right
  have hD0_sub : (A_NG ∩ D0).card ≤ D0.card := Finset.card_le_card Finset.inter_subset_right
  have hActTrap_bound : ActTrap.card ≤ Both.card + E0.card + (A_NG ∩ D0).card := by omega
  -- Even cardinalities: `D`, `E0`, `E1`, and `Both` are all even!
  have hD_even : ∃ m, D.card = 2 * m :=
    even_card_of_fpf_invol' D mate hD_mate
      (fun x hx => (hm x (hD_pad x hx)).2.1) (fun x hx => hmate_ne x (hD_pad x hx))
  have hE0_even : ∃ m, E0.card = 2 * m := by
    refine even_card_of_fpf_invol' E0 μ.val ?_ (fun x _ => hinv x) (fun x hx => (Finset.mem_filter.mp hx).2.1)
    intro x hx
    obtain ⟨hxD, hne, hyD, hxNG, hyNG⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hyD, ?_, ?_, hyNG, ?_⟩
    · intro h; apply hne; rw [hinv] at h; exact h.symm
    · rw [hinv]; exact hxD
    · rw [hinv]; exact hxNG
  have hE1_even : ∃ m, E1.card = 2 * m := ⟨(E1.filter (fun x => x ∈ Good)).card, by omega⟩
  have hBoth_even : ∃ m, Both.card = 2 * m := by
    refine even_card_of_fpf_invol' Both mate ?_ (fun x hx => (hm x (hD_pad x (Finset.mem_filter.mp hx).1)).2.1)
      (fun x hx => hmate_ne x (hD_pad x (Finset.mem_filter.mp hx).1))
    intro x hx
    obtain ⟨hxD, hxG, hmxG⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hD_mate x hxD, hmxG, ?_⟩
    rw [(hm x (hD_pad x hxD)).2.1]; exact hxG
  -- Vulnerability key lemma: if `r ∈ Vuln`, then `r + 2 ∈ NonR` AND `μ (b (r + 2)) ∉ T (r + 1)`!
  have hVuln_gain : ∀ r ∈ Vuln, rank (b r) (b (r + 2)) + k ≤ rank (b r) (μ.val (b r)) := by
    intro r hr
    rcases (Finset.mem_filter.mp hr).2 with hfix | hDon
    · rw [hfix]; exact hb2 r
    · exact hDon_low r _ hDon
  have hVuln_pred : ∀ r ∈ Vuln,
      r + 2 ∈ NonR ∧ μ.val (b (r + 2)) ∉ T (r + 1) := by
    intro r hr
    have hadj_b : G.Adj (b (r + 2)) (b r) := by
      have := hbb (r + 2); rwa [fin3_add_two_add_one'] at this
    have hne_b : μ.val (b (r + 2)) ≠ b r := by
      intro h
      have h' : μ.val (b r) = b (r + 2) := by rw [← h, hinv]
      rcases (Finset.mem_filter.mp hr).2 with hfix | hDon
      · rw [hfix] at h'; exact fin3_add_two_ne'' r (hb h'.symm)
      · exact hpb _ (r + 2) (hDon_pad r _ hDon) h'
    have hlt_b : rank (b (r + 2)) (μ.val (b (r + 2))) < rank (b (r + 2)) (b r) + k := by
      by_contra hge
      push_neg at hge
      exact hnb (b (r + 2)) (b r) ⟨hadj_b, hne_b, hge, hVuln_gain r hr⟩
    -- `μ (b (r + 2))` must be a pad (cannot be `b (r + 2)`, `b (r + 1)`, or `b r`).
    have h1 := hb1 (r + 2)
    have h2 := hb2 (r + 2)
    rw [fin3_add_two_add_one', fin3_add_two_add_two'] at h1
    rw [fin3_add_two_add_two'] at h2
    have hpad_r2 : pad (μ.val (b (r + 2))) := by
      rcases hacc (b (r + 2)) with hfix | hadj
      · rw [hfix] at hlt_b; omega
      · rcases hbn (r + 2) _ hadj with ⟨s, hs⟩ | hp
        · exfalso
          rcases fin3_cases' r s with rfl | rfl | rfl
          · exact hne_b hs
          · rw [hs] at hlt_b; omega
          · rw [hs] at hlt_b; omega
        · exact hp
    have hnotDon_r2 : μ.val (b (r + 2)) ∉ Don (r + 2) := by
      intro hDon
      have hdl := hDon_low (r + 2) _ hDon
      rw [fin3_add_two_add_two'] at hdl
      omega
    have hnotR_r2 : μ.val (b (r + 2)) ∉ R (r + 2) := by
      intro hR
      have hrl := hR_low (r + 2) _ hR
      rw [fin3_add_two_add_one'] at hrl
      omega
    have hnotT_r1 : μ.val (b (r + 2)) ∉ T (r + 1) := by
      intro hT
      have hadj_r2 : G.Adj (b (r + 2)) (μ.val (b (r + 2))) := by
        rcases hacc (b (r + 2)) with hfix | hadj
        · exfalso; rw [hfix] at hpad_r2; exact hpb _ (r + 2) hpad_r2 rfl
        · exact hadj
      have hnh := hT_no_hijack (r + 1) _ hT (by rwa [fin3_add_one_add_one'])
      rw [fin3_add_one_add_one', fin3_add_one_add_two'] at hnh
      omega
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpad_r2, hnotDon_r2, hnotR_r2⟩, hnotT_r1⟩
  -- `Vuln` and `NonR` are disjoint, and `r ↦ r + 2` injects `Vuln` into `NonR`, so `Vuln.card ≤ 1`!
  have hdisj_VN : Disjoint Vuln NonR := by
    rw [Finset.disjoint_left]; intro r hV hN
    obtain ⟨hp, hnD, -⟩ := (Finset.mem_filter.mp hN).2
    rcases (Finset.mem_filter.mp hV).2 with hfix | hDon
    · rw [hfix] at hp; exact hpb (b r) r hp rfl
    · exact hnD hDon
  have hVuln_le_NonR : Vuln.card ≤ NonR.card := by
    refine Finset.card_le_card_of_injOn (fun r : Fin 3 => r + 2) ?_ ?_
    · intro r hr; exact (hVuln_pred r hr).1
    · intro r1 _ r2 _ h
      have := congrArg (fun x : Fin 3 => x + 1) h
      simpa only [fin3_add_two_add_one'] using this
  have hVuln_le_one : Vuln.card ≤ 1 := by
    have h1 := Finset.card_le_univ (Vuln ∪ NonR)
    rw [Finset.card_union_of_disjoint hdisj_VN, Fintype.card_fin] at h1
    omega
  -- Split into `Vuln.card = 0` vs `Vuln.card = 1`.
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hVuln_le_one with hV0 | hV1
  · -- Case 1 (`Vuln = ∅`): no `b r` is unmatched or in `ActDon`.
    have hV_empty : Vuln = ∅ := Finset.card_eq_zero.mp hV0
    have hnot_fix : ∀ r : Fin 3, μ.val (b r) ≠ b r := by
      intro r hfix
      have : r ∈ Vuln := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hfix⟩
      rw [hV_empty] at this; exact Finset.notMem_empty r this
    have hnot_Don : ∀ r : Fin 3, μ.val (b r) ∉ Don r := by
      intro r hDon
      have : r ∈ Vuln := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hDon⟩
      rw [hV_empty] at this; exact Finset.notMem_empty r this
    have hADG0 : ActDonG.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro r hr; exact hnot_Don r (Finset.mem_filter.mp hr).2.1
    have hADNG0 : ActDonNG.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro r hr; exact hnot_Don r (Finset.mem_filter.mp hr).2.1
    have hSD0 : SD.card = 0 := by omega
    -- `DR.card + D0.card = ActTrap.card + NonR.card` is even.
    have hDRD0_even : ∃ m, ActTrap.card + NonR.card = 2 * m := by
      obtain ⟨d, hd⟩ := hD_even; obtain ⟨e0, he0⟩ := hE0_even; obtain ⟨e1, he1⟩ := hE1_even
      exact ⟨d - e0 - e1, by omega⟩
    -- Meanwhile `InB = univ \ (ActTrap ∪ NonR)` has a fixed-point-free involution `μ`, hence even!
    have hdisj_AT_NR : Disjoint ActTrap NonR := by
      rw [Finset.disjoint_left]; intro r h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.1
    let InB : Finset (Fin 3) := Finset.univ \ (ActTrap ∪ NonR)
    have hInB_map : ∀ r ∈ InB, ∃ s ∈ InB, s ≠ r ∧ μ.val (b r) = b s := by
      intro r hr
      have hr_not_U : r ∉ ActTrap ∪ NonR := (Finset.mem_sdiff.mp hr).2
      have hnot_pad : ¬ pad (μ.val (b r)) := by
        intro hp
        by_cases hR : μ.val (b r) ∈ R r
        · exact hr_not_U (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR, hnot_Don r⟩))
        · exact hr_not_U (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hnot_Don r, hR⟩))
      rcases hacc (b r) with hfix | hadj
      · exact absurd hfix (hnot_fix r)
      · rcases hbn r _ hadj with ⟨s, hs⟩ | hp
        · have hne : s ≠ r := fun h => hnot_fix r (by rwa [h] at hs)
          have hsInB : s ∈ InB := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hsU => ?_⟩
            have hms : μ.val (b s) = b r := by rw [← hs, hinv]
            rcases Finset.mem_union.mp hsU with hsT | hsN
            · have hp' := (hR_sub s _ (Finset.mem_filter.mp hsT).2.1).1
              rw [hms] at hp'; exact hpb (b r) r hp' rfl
            · have hp' := (Finset.mem_filter.mp hsN).2.1
              rw [hms] at hp'; exact hpb (b r) r hp' rfl
          exact ⟨s, hsInB, hne, hs⟩
        · exact absurd hp hnot_pad
    let σ : Fin 3 → Fin 3 := fun r =>
      if h : r ∈ InB then (hInB_map r h).choose else r
    have hInB_even : ∃ m, InB.card = 2 * m := by
      refine even_card_of_fpf_invol' InB σ ?_ ?_ ?_
      · intro r hr; dsimp only [σ]; rw [dif_pos hr]; exact (hInB_map r hr).choose_spec.1
      · intro r hr
        dsimp only [σ]
        have hs : (hInB_map r hr).choose ∈ InB := (hInB_map r hr).choose_spec.1
        have hsr : μ.val (b r) = b ((hInB_map r hr).choose) := (hInB_map r hr).choose_spec.2.2
        rw [dif_pos hr, dif_pos hs]
        have hss : μ.val (b ((hInB_map r hr).choose)) =
            b ((hInB_map ((hInB_map r hr).choose) hs).choose) :=
          (hInB_map ((hInB_map r hr).choose) hs).choose_spec.2.2
        have hback : μ.val (b ((hInB_map r hr).choose)) = b r := by rw [← hsr, hinv]
        exact hb (hback.symm.trans hss).symm
      · intro r hr; dsimp only [σ]; rw [dif_pos hr]; exact (hInB_map r hr).choose_spec.2.1
    have hsum3 : InB.card + (ActTrap.card + NonR.card) = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj_AT_NR]
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (ActTrap ∪ NonR))
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    obtain ⟨m1, hm1⟩ := hDRD0_even
    obtain ⟨m2, hm2⟩ := hInB_even
    omega
  · -- Case 2 (`Vuln = {t}`): unique vulnerable vertex `t`.
    obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hV1
    have htV : t ∈ Vuln := by rw [ht_eq]; exact Finset.mem_singleton_self t
    have hVuln_only : ∀ s : Fin 3, s ∈ Vuln → s = t := by
      intro s hs; rw [ht_eq] at hs; exact Finset.mem_singleton.mp hs
    obtain ⟨ht2_NR, ht2_notT⟩ := hVuln_pred t htV
    have ht1_notV : t + 1 ∉ Vuln := fun h => fin3_add_one_ne'' t (hVuln_only _ h)
    have ht2_notV : t + 2 ∉ Vuln := fun h => fin3_add_two_ne'' t (hVuln_only _ h)
    have ht1_notFix : μ.val (b (t + 1)) ≠ b (t + 1) :=
      fun h => ht1_notV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have ht1_notDon : μ.val (b (t + 1)) ∉ Don (t + 1) :=
      fun h => ht1_notV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
    -- `μ (b (t + 1))` must be a pad!
    have ht1_pad : pad (μ.val (b (t + 1))) := by
      rcases hacc (b (t + 1)) with hfix | hadj
      · exact absurd hfix ht1_notFix
      · rcases hbn (t + 1) _ hadj with ⟨s, hs⟩ | hp
        · exfalso
          rcases fin3_cases' t s with hs_eq | hs_eq | hs_eq
          · rw [hs_eq] at hs
            have hmt : μ.val (b t) = b (t + 1) := by rw [← hs, hinv]
            rcases (Finset.mem_filter.mp htV).2 with hfix | hDon
            · rw [hfix] at hmt; exact fin3_add_one_ne'' t (hb hmt.symm)
            · exact hpb _ (t + 1) (hDon_pad t _ hDon) hmt
          · rw [hs_eq] at hs; exact ht1_notFix hs
          · rw [hs_eq] at hs
            have hm2 : μ.val (b (t + 2)) = b (t + 1) := by rw [← hs, hinv]
            have hp2 : pad (μ.val (b (t + 2))) := (Finset.mem_filter.mp ht2_NR).2.1
            rw [hm2] at hp2; exact hpb (b (t + 1)) (t + 1) hp2 rfl
        · exact hp
    -- Every `s ∈ ActDonG` or `s ∈ ActDonNG` must equal `t`.
    have hADG_sub : ActDonG ⊆ {t} := by
      intro s hs
      exact Finset.mem_singleton.mpr (hVuln_only s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hs).2.1⟩))
    have hADNG_sub : ActDonNG ⊆ {t} := by
      intro s hs
      exact Finset.mem_singleton.mpr (hVuln_only s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hs).2.1⟩))
    have hADG_le1 : ActDonG.card ≤ 1 := by
      have := Finset.card_le_card hADG_sub; simp at this; exact this
    -- Neither `t` nor `t + 2` lies in `ActTrap`.
    have ht_notAT : t ∉ ActTrap := by
      intro htAT
      obtain ⟨hwR, hwnD⟩ := (Finset.mem_filter.mp htAT).2
      rcases (Finset.mem_filter.mp htV).2 with hfix | hDon
      · have hp := (hR_sub t _ hwR).1; rw [hfix] at hp; exact hpb (b t) t hp rfl
      · exact hwnD hDon
    have ht2_notAT : t + 2 ∉ ActTrap := by
      intro ht2AT
      exact (Finset.mem_filter.mp ht2_NR).2.2.2 (Finset.mem_filter.mp ht2AT).2.1
    -- Split on whether `t + 1 ∈ ActTrap` or `t + 1 ∈ NonR`!
    by_cases ht1_R : μ.val (b (t + 1)) ∈ R (t + 1)
    · -- Subcase 2b: `ActTrap = {t + 1}`, `NonR = {t + 2}`!
      have ht1_AT : t + 1 ∈ ActTrap :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_R, ht1_notDon⟩
      have hAT_eq : ActTrap = {t + 1} := by
        ext s; simp only [Finset.mem_singleton]; constructor
        · intro hs
          rcases fin3_cases' t s with rfl | rfl | rfl
          · exact absurd hs ht_notAT
          · rfl
          · exact absurd hs ht2_notAT
        · rintro rfl; exact ht1_AT
      have hNR_eq : NonR = {t + 2} := by
        ext s; simp only [Finset.mem_singleton]; constructor
        · intro hs
          rcases fin3_cases' t s with rfl | rfl | rfl
          · exact absurd hs (Finset.disjoint_left.mp hdisj_VN htV)
          · exact absurd ht1_R (Finset.mem_filter.mp hs).2.2.2
          · rfl
        · rintro rfl; exact ht2_NR
      have hAT_card : ActTrap.card = 1 := by rw [hAT_eq]; simp
      have hNR_card : NonR.card = 1 := by rw [hNR_eq]; simp
      -- Check `ActDonNG = ∅` (if `t ∈ ActDonNG`, then `t ∉ ActDonG`, so `D0 = 2 > 1 = DR`!).
      have hADNG0 : ActDonNG.card = 0 := by
        by_contra hne
        have hpos : 0 < ActDonNG.card := Nat.pos_of_ne_zero hne
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
        have hst : s = t := Finset.mem_singleton.mp (hADNG_sub hs)
        rw [hst] at hs
        have ht_notADG : t ∉ ActDonG := fun h =>
          (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp h).2.2
        have hADG0 : ActDonG.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro r hr
          have := Finset.mem_singleton.mp (hADG_sub hr)
          subst this; exact ht_notADG hr
        omega
      -- Now `D0.card = 1`, `DR.card = ActDonG.card + 1 ≤ 2`, so `E0.card + Both.card ≤ 1`!
      -- Since both `E0.card` and `Both.card` are even, `E0.card = 0` and `Both.card = 0`!
      obtain ⟨e0, he0⟩ := hE0_even
      obtain ⟨b0, hb0⟩ := hBoth_even
      have hE0_zero : E0.card = 0 := by omega
      have hBoth_zero : Both.card = 0 := by omega
      -- Since `Both = ∅`, `ActTrapG = ∅` and `ActTrapNG = {t + 1}`, so `U_NG = T (t + 1)`!
      have hATG_zero : ActTrapG.card = 0 := by omega
      have hATNG_card : ActTrapNG.card = 1 := by omega
      have hATNG_eq : ActTrapNG = {t + 1} := by
        have hsub : ActTrapNG ⊆ {t + 1} := hAT_eq ▸ Finset.filter_subset _ _
        exact Finset.eq_of_subset_of_card_le hsub (by simp [hATNG_card])
      have hUNG_eq : U_NG = T (t + 1) := by
        dsimp only [U_NG]; rw [hATNG_eq]; simp
      -- From `hActTrapNG_bound`, `1 ≤ (A_NG ∩ D0).card`!
      have hANG_D0_pos : 0 < (A_NG ∩ D0).card := by
        have hAB0 : (A_NG ∩ Both).card = 0 := by
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A_NG) (s₂ := Both)); omega
        have hAE0 : (A_NG ∩ E0).card = 0 := by
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A_NG) (s₂ := E0)); omega
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hANG_D0_pos
      have haD0 : a ∈ D0 := (Finset.mem_inter.mp ha).2
      have haU : a ∈ U_NG := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2
      rw [hUNG_eq] at haU
      -- Since `D0 = {μ (b (t + 2))}`, `a = μ (b (t + 2))`, contradicting `ht2_notT`!
      have hmem_t2 : μ.val (b (t + 2)) ∈ D0 := hNonR_D0 (t + 2) ht2_NR
      have hD0_sing : D0 = {μ.val (b (t + 2))} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem_t2) (by simp; omega)).symm
      rw [hD0_sing] at haD0
      have ha_eq : a = μ.val (b (t + 2)) := Finset.mem_singleton.mp haD0
      rw [ha_eq] at haU
      exact ht2_notT haU
    · -- Subcase 2a: `t + 1 ∈ NonR`, so `ActTrap = ∅` and `NonR.card ≥ 2`, contradicting `D0 ≤ DR ≤ 1`!
      have ht1_NR : t + 1 ∈ NonR :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_pad, ht1_notDon, ht1_R⟩
      have hAT_zero : ActTrap.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        rcases fin3_cases' t s with rfl | rfl | rfl
        · exact ht_notAT hs
        · exact ht1_R (Finset.mem_filter.mp hs).2.1
        · exact ht2_notAT hs
      have hNR_ge2 : 2 ≤ NonR.card := by
        have hsub : ({t + 1, t + 2} : Finset (Fin 3)) ⊆ NonR := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact ht1_NR
          · rw [Finset.mem_singleton.mp hx2]; exact ht2_NR
        have hne12 : t + 1 ≠ t + 2 := fin3_add_one_ne_add_two' t
        have hcard2 : ({t + 1, t + 2} : Finset (Fin 3)).card = 2 := Finset.card_pair hne12
        have := Finset.card_le_card hsub
        omega
      omega

/-- Direct `GraphBound` corollary of `not_isKStable_of_relaxed_interlocking_traps`. -/
theorem not_graphBound_of_relaxed_interlocking_traps {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (k : ℕ)
    (b : Fin 3 → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (T R Don : Fin 3 → Finset α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) (b (r + 2)))
    (hb2 : ∀ r, p.rank (b r) (b (r + 2)) + k ≤ p.rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpn : ∀ x y, pad x → G.Adj x y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x →
      pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ p.rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < p.rank x x)
    (hT_pad : ∀ r, ∀ a ∈ T r, pad a)
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_mate_disj : ∀ r s, r ≠ s → ∀ w ∈ R r, mate w ∉ T s)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ p.rank w (b r) ≤ k)
    (hR_low : ∀ r, ∀ w ∈ R r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) w)
    (hDon_pad : ∀ r, ∀ w ∈ Don r, pad w)
    (hDon_low : ∀ r, ∀ w ∈ Don r, p.rank (b r) (b (r + 2)) + k ≤ p.rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → p.rank x y ≤ k →
      (pad y ∧ k < p.rank y x) ∨ (∃ r : Fin 3, y = b r ∧ (x ∈ R r ∨ x ∈ Don r)))
    (hT_block : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r,
      G.Adj (b r) a ∧ p.rank (b r) a + k ≤ p.rank (b r) w ∧ p.rank a (b r) + k ≤ p.rank a a)
    (hT_closed : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → p.rank y a ≤ k →
      mate y ∈ T r ∨ y = mate w)
    (hT_no_hijack : ∀ r, ∀ a ∈ T r, G.Adj (b (r + 1)) a →
      p.rank (b (r + 1)) (b (r + 2)) + k ≤ p.rank (b (r + 1)) a) :
    ¬ GraphBound G k := by
  intro hgb
  obtain ⟨μ, hμ⟩ := hgb p
  exact not_isKStable_of_relaxed_interlocking_traps G p.rank k b hb pad mate T R Don
    hbb hb1 hb2 hbn hpn hpb hm hself hT_pad hR_sub hR_mate_disj hR_good hR_low
    hDon_pad hDon_low hlow hT_block hT_closed hT_no_hijack μ hμ

end UnifiedObstruction

section CompleteTripartiteThreeFiveFive

/-- Color classes of `K_{3, 5, 5}` on `Fin 13`:
* part `0` (size `3`): `{0, 3, 4}` (`b 0 = 0`, pads `3, 4`);
* part `1` (size `5`): `{1, 5, 6, 7, 8}` (`b 1 = 1`, pads `5, 6, 7, 8`);
* part `2` (size `5`): `{2, 9, 10, 11, 12}` (`b 2 = 2`, pads `9, 10, 11, 12`). -/
private def k355Col : Fin 13 → Fin 3
  | ⟨0, _⟩ => 0 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 0
  | ⟨1, _⟩ => 1 | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 1
  | ⟨2, _⟩ => 2 | ⟨9, _⟩ => 2 | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 2 | ⟨12, _⟩ => 2

/-- The complete tripartite graph `K_{3, 5, 5}` on `Fin 13`. -/
private def k355Graph : SimpleGraph (Fin 13) where
  Adj u v := k355Col u ≠ k355Col v
  symm _ _ h := h.symm
  loopless _ h := h rfl

private instance : DecidableRel k355Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (k355Col u ≠ k355Col v))

/-- Explicit neighbor preference lists on `Fin 13` witnessing `¬ GraphBound K_{3, 5, 5} 4` via
`not_graphBound_of_relaxed_interlocking_traps` with:
* party `b 0 = 0, b 1 = 1, b 2 = 2`,
* pad mating `(3, 5), (4, 9), (6, 10), (7, 11), (8, 12)`,
* single trap `T 0 = {6, 7, 8}` (in part `1`, hence non-adjacent to `b 1 = 1`),
* `R 0 = {10}`, `Don 0 = {5, 9}`, and `T 1 = T 2 = R 1 = R 2 = Don 1 = Don 2 = ∅`. -/
private def k355List : Fin 13 → List (Fin 13)
  | ⟨0, _⟩  => [1, 6, 7, 8, 2, 11, 12, 10, 5, 9]
  | ⟨1, _⟩  => [2, 3, 4, 9, 0, 10, 11, 12]
  | ⟨2, _⟩  => [0, 3, 4, 5, 1, 6, 7, 8]
  | ⟨3, _⟩  => [5, 10, 11, 12, 1, 2, 6, 7, 8, 9]
  | ⟨4, _⟩  => [9, 5, 10, 11, 1, 2, 6, 7, 8, 12]
  | ⟨5, _⟩  => [3, 0, 10, 12, 2, 4, 9, 11]
  | ⟨6, _⟩  => [10, 3, 4, 9, 0, 2, 11, 12]
  | ⟨7, _⟩  => [11, 3, 4, 9, 0, 2, 10, 12]
  | ⟨8, _⟩  => [12, 3, 4, 9, 0, 2, 10, 11]
  | ⟨9, _⟩  => [4, 0, 3, 5, 1, 6, 7, 8]
  | ⟨10, _⟩ => [6, 0, 7, 8, 1, 3, 4, 5]
  | ⟨11, _⟩ => [7, 5, 6, 8, 0, 1, 3, 4]
  | ⟨12, _⟩ => [8, 4, 6, 7, 0, 1, 3, 5]

/-- 1-based rank extracted from `k355List`: `i`'s neighbors take ranks `1 .. deg i`,
`i` itself takes `deg i + 1`, and non-neighbors take `0`. -/
private def k355Rank (u v : Fin 13) : ℕ :=
  if u = v then (k355List u).length + 1
  else if k355Graph.Adj u v then (k355List u).idxOf v + 1
  else 0

private theorem k355_deg_eq_len (u : Fin 13) : k355Graph.degree u = (k355List u).length := by
  have h : ∀ i : Fin 13, (Finset.univ.filter (fun j : Fin 13 => k355Graph.Adj i j)).card =
      (k355List i).length := by decide
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  convert h u using 2
  ext j; simp [SimpleGraph.mem_neighborFinset]

private def k355Profile : GraphProfile k355Graph where
  rank := k355Rank
  rank_pos := by decide
  rank_le := by
    intro u v hadj
    rw [k355_deg_eq_len u]
    revert u v hadj
    decide
  rank_inj := by decide
  rank_self := by
    intro u
    rw [k355_deg_eq_len u]
    revert u
    decide

private def k355B : Fin 3 → Fin 13
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2

private def k355Pad (x : Fin 13) : Prop := 3 ≤ x.val

private instance (x : Fin 13) : Decidable (k355Pad x) :=
  inferInstanceAs (Decidable (3 ≤ x.val))

private def k355Mate : Fin 13 → Fin 13
  | ⟨3, _⟩  => 5  | ⟨5, _⟩  => 3
  | ⟨4, _⟩  => 9  | ⟨9, _⟩  => 4
  | ⟨6, _⟩  => 10 | ⟨10, _⟩ => 6
  | ⟨7, _⟩  => 11 | ⟨11, _⟩ => 7
  | ⟨8, _⟩  => 12 | ⟨12, _⟩ => 8
  | x => x

private def k355T : Fin 3 → Finset (Fin 13)
  | ⟨0, _⟩ => {6, 7, 8}
  | ⟨1, _⟩ => ∅
  | ⟨2, _⟩ => ∅

private def k355R : Fin 3 → Finset (Fin 13)
  | ⟨0, _⟩ => {10}
  | ⟨1, _⟩ => ∅
  | ⟨2, _⟩ => ∅

private def k355Don : Fin 3 → Finset (Fin 13)
  | ⟨0, _⟩ => {5, 9}
  | ⟨1, _⟩ => ∅
  | ⟨2, _⟩ => ∅

private theorem not_graphBound_k355Graph_four : ¬ GraphBound k355Graph 4 := by
  refine not_graphBound_of_relaxed_interlocking_traps k355Graph k355Profile 4
    k355B (by decide) k355Pad k355Mate k355T k355R k355Don
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Part-size function for `K_{3, 5, 5}`. -/
private abbrev tri355Sizes : Fin 3 → ℕ :=
  fun i => match i.val with | 0 => 3 | 1 => 5 | _ => 5

/-- Explicit vertex embedding `Fin 13 → Σ i : Fin 3, Fin (tri355Sizes i)` preserving adjacency. -/
private def k355ToMultipartite : Fin 13 → (i : Fin 3) × Fin (tri355Sizes i)
  | ⟨0, _⟩  => ⟨0, ⟨0, by decide⟩⟩
  | ⟨3, _⟩  => ⟨0, ⟨1, by decide⟩⟩
  | ⟨4, _⟩  => ⟨0, ⟨2, by decide⟩⟩
  | ⟨1, _⟩  => ⟨1, ⟨0, by decide⟩⟩
  | ⟨5, _⟩  => ⟨1, ⟨1, by decide⟩⟩
  | ⟨6, _⟩  => ⟨1, ⟨2, by decide⟩⟩
  | ⟨7, _⟩  => ⟨1, ⟨3, by decide⟩⟩
  | ⟨8, _⟩  => ⟨1, ⟨4, by decide⟩⟩
  | ⟨2, _⟩  => ⟨2, ⟨0, by decide⟩⟩
  | ⟨9, _⟩  => ⟨2, ⟨1, by decide⟩⟩
  | ⟨10, _⟩ => ⟨2, ⟨2, by decide⟩⟩
  | ⟨11, _⟩ => ⟨2, ⟨3, by decide⟩⟩
  | ⟨12, _⟩ => ⟨2, ⟨4, by decide⟩⟩

private theorem k355ToMultipartite_inj : Function.Injective k355ToMultipartite := by
  decide

private theorem k355ToMultipartite_adj :
    ∀ u v : Fin 13, k355Graph.Adj u v →
      (completeMultipartite tri355Sizes).Adj (k355ToMultipartite u) (k355ToMultipartite v) := by
  decide

/-- **Theorem 62b (`K_{3, 5, 5}` is not `4`-stable).**
`¬ GraphBound K_{3, 5, 5} 4`, witnessed by the combined relaxed-donation + single-trap profile
`k355Profile`. -/
theorem not_graphBound_completeTripartite_three_five_five_four :
    ¬ GraphBound (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 3 | 1 => 5 | _ => 5)) 4 := by
  intro hgb
  exact not_graphBound_k355Graph_four
    (hgb.of_injective k355ToMultipartite k355ToMultipartite_inj k355ToMultipartite_adj)

/-- **Theorem 62c (exact threshold of `K_{3, 5, 5}`).**
`graphThreshold (K_{3, 5, 5}) = 5`. -/
theorem graphThreshold_completeTripartite_three_five_five :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 3 | 1 => 5 | _ => 5)) = 5 := by
  apply le_antisymm
  · exact graphThreshold_completeTripartite_le_sum 3 5 5
  · by_contra hlt
    push_neg at hlt
    have h4 : GraphBound (completeMultipartite (fun i : Fin 3 ↦
        match i.val with | 0 => 3 | 1 => 5 | _ => 5)) 4 := by
      intro p
      obtain ⟨μ, hacc, hnb⟩ := (graphThreshold_spec (completeMultipartite (fun i : Fin 3 ↦
        match i.val with | 0 => 3 | 1 => 5 | _ => 5))).2 p
      exact ⟨μ, hacc, fun i j ⟨hadj, hne, h1, h2⟩ => hnb i j ⟨hadj, hne, by omega, by omega⟩⟩
    exact not_graphBound_completeTripartite_three_five_five_four h4

/-- **Theorem 62d (exact threshold of `K_{3, 5, 6}`).**
`graphThreshold (K_{3, 5, 6}) = 5`. -/
theorem graphThreshold_completeTripartite_three_five_six :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 3 | 1 => 5 | _ => 6)) = 5 := by
  apply le_antisymm
  · exact graphThreshold_completeTripartite_le_sum 3 5 6
  · let a1 : Fin 3 → ℕ := fun i => match i.val with | 0 => 3 | 1 => 5 | _ => 5
    let a2 : Fin 3 → ℕ := fun i => match i.val with | 0 => 3 | 1 => 5 | _ => 6
    have hle : ∀ i : Fin 3, a1 i ≤ a2 i := by decide
    let f : ((i : Fin 3) × Fin (a1 i)) → ((i : Fin 3) × Fin (a2 i)) :=
      fun x => ⟨x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt (hle x.1)⟩⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨i₁, ⟨j₁, hj₁⟩⟩ ⟨i₂, ⟨j₂, hj₂⟩⟩ h
      have hi : i₁ = i₂ := congrArg Sigma.fst h
      subst hi
      have hval : j₁ = j₂ := by
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        exact congrArg Fin.val h2
      subst hval; rfl
    have hmono : graphThreshold (completeMultipartite a1) ≤ graphThreshold (completeMultipartite a2) :=
      graphThreshold_le (graphThreshold_spec _).1
        ((graphThreshold_spec _).2.of_injective f hf_inj fun _ _ hadj => hadj)
    rw [graphThreshold_completeTripartite_three_five_five] at hmono
    exact hmono

end CompleteTripartiteThreeFiveFive

section CompleteTripartiteClassificationRefined

private lemma tri_swap_bc' (a b c : ℕ) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => c | _ => b)) := by
  let f1 : Fin 3 → ℕ := fun i => match i.val with | 0 => a | 1 => b | _ => c
  let f2 : Fin 3 → ℕ := fun i => match i.val with | 0 => a | 1 => c | _ => b
  let swap : Fin 3 → Fin 3 := fun i =>
    match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | _ => ⟨1, by omega⟩
  have hswap_inj : Function.Injective swap := by decide
  have hsz1 : ∀ i : Fin 3, f1 i = f2 (swap i) := by
    rintro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have hsz2 : ∀ i : Fin 3, f2 i = f1 (swap i) := by
    rintro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  let emb1 : ((i : Fin 3) × Fin (f1 i)) → ((i : Fin 3) × Fin (f2 i)) :=
    fun x => ⟨swap x.1, Fin.cast (hsz1 x.1) x.2⟩
  let emb2 : ((i : Fin 3) × Fin (f2 i)) → ((i : Fin 3) × Fin (f1 i)) :=
    fun x => ⟨swap x.1, Fin.cast (hsz2 x.1) x.2⟩
  have hemb1_inj : Function.Injective emb1 := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hi : i₁ = i₂ := hswap_inj (congrArg Sigma.fst h)
    subst hi
    have hj : Fin.cast (hsz1 i₁) j₁ = Fin.cast (hsz1 i₁) j₂ := eq_of_heq (Sigma.mk.inj h).2
    have hval : j₁.val = j₂.val := by simpa using congrArg Fin.val hj
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
  have hemb2_inj : Function.Injective emb2 := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hi : i₁ = i₂ := hswap_inj (congrArg Sigma.fst h)
    subst hi
    have hj : Fin.cast (hsz2 i₁) j₁ = Fin.cast (hsz2 i₁) j₂ := eq_of_heq (Sigma.mk.inj h).2
    have hval : j₁.val = j₂.val := by simpa using congrArg Fin.val hj
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
  apply le_antisymm
  · exact graphThreshold_le (graphThreshold_spec (completeMultipartite f2)).1
      (GraphBound.of_injective (G := completeMultipartite f1) (H := completeMultipartite f2)
        emb1 hemb1_inj (fun _ _ hadj h => hadj (hswap_inj h))
        (graphThreshold_spec (completeMultipartite f2)).2)
  · exact graphThreshold_le (graphThreshold_spec (completeMultipartite f1)).1
      (GraphBound.of_injective (G := completeMultipartite f2) (H := completeMultipartite f1)
        emb2 hemb2_inj (fun _ _ hadj h => hadj (hswap_inj h))
        (graphThreshold_spec (completeMultipartite f1)).2)

private lemma tri_swap_ab' (a b c : ℕ) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => b | 1 => a | _ => c)) := by
  let f1 : Fin 3 → ℕ := fun i => match i.val with | 0 => a | 1 => b | _ => c
  let f2 : Fin 3 → ℕ := fun i => match i.val with | 0 => b | 1 => a | _ => c
  let swap : Fin 3 → Fin 3 := fun i =>
    match i.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨0, by omega⟩ | _ => ⟨2, by omega⟩
  have hswap_inj : Function.Injective swap := by decide
  have hsz1 : ∀ i : Fin 3, f1 i = f2 (swap i) := by
    rintro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have hsz2 : ∀ i : Fin 3, f2 i = f1 (swap i) := by
    rintro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  let emb1 : ((i : Fin 3) × Fin (f1 i)) → ((i : Fin 3) × Fin (f2 i)) :=
    fun x => ⟨swap x.1, Fin.cast (hsz1 x.1) x.2⟩
  let emb2 : ((i : Fin 3) × Fin (f2 i)) → ((i : Fin 3) × Fin (f1 i)) :=
    fun x => ⟨swap x.1, Fin.cast (hsz2 x.1) x.2⟩
  have hemb1_inj : Function.Injective emb1 := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hi : i₁ = i₂ := hswap_inj (congrArg Sigma.fst h)
    subst hi
    have hj : Fin.cast (hsz1 i₁) j₁ = Fin.cast (hsz1 i₁) j₂ := eq_of_heq (Sigma.mk.inj h).2
    have hval : j₁.val = j₂.val := by simpa using congrArg Fin.val hj
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
  have hemb2_inj : Function.Injective emb2 := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hi : i₁ = i₂ := hswap_inj (congrArg Sigma.fst h)
    subst hi
    have hj : Fin.cast (hsz2 i₁) j₁ = Fin.cast (hsz2 i₁) j₂ := eq_of_heq (Sigma.mk.inj h).2
    have hval : j₁.val = j₂.val := by simpa using congrArg Fin.val hj
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
  apply le_antisymm
  · exact graphThreshold_le (graphThreshold_spec (completeMultipartite f2)).1
      (GraphBound.of_injective (G := completeMultipartite f1) (H := completeMultipartite f2)
        emb1 hemb1_inj (fun _ _ hadj h => hadj (hswap_inj h))
        (graphThreshold_spec (completeMultipartite f2)).2)
  · exact graphThreshold_le (graphThreshold_spec (completeMultipartite f1)).1
      (GraphBound.of_injective (G := completeMultipartite f2) (H := completeMultipartite f1)
        emb2 hemb2_inj (fun _ _ hadj h => hadj (hswap_inj h))
        (graphThreshold_spec (completeMultipartite f1)).2)

/-- **Theorem 62e (complete zero-exception classification of `K_{3, b, c}` for all `b, c ≥ 3`).**
For EVERY `3 ≤ b` and `3 ≤ c`,
`graphThreshold (K_{3, b, c}) = (min b c + 5) / 2`.
Closes the last two `a = 3` exceptions `(3, 5, 5)` and `(3, 5, 6)` of Theorem 43j. -/
theorem graphThreshold_completeTripartite_three_eq {b c : ℕ} (hb : 3 ≤ b) (hc : 3 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 3 | 1 => b | _ => c)) = (min b c + 5) / 2 := by
  have hord : ∀ b' c' : ℕ, 3 ≤ b' → b' ≤ c' →
      graphThreshold (completeMultipartite (fun i : Fin 3 ↦
        match i.val with | 0 => 3 | 1 => b' | _ => c')) = (b' + 5) / 2 := by
    intro b' c' hb' hbc'
    by_cases h55 : b' = 5 ∧ c' = 5
    · rcases h55 with ⟨rfl, rfl⟩
      exact graphThreshold_completeTripartite_three_five_five
    · by_cases h56 : b' = 5 ∧ c' = 6
      · rcases h56 with ⟨rfl, rfl⟩
        exact graphThreshold_completeTripartite_three_five_six
      · exact graphThreshold_completeTripartite_three_eq_of_ne hb' hbc' h55 h56
  by_cases hbc : b ≤ c
  · rw [hord b c hb hbc, min_eq_left hbc]
  · rw [tri_swap_bc' 3 b c, hord c b hc (by omega), min_eq_right (by omega)]

/-- **Theorem 62f (complete zero-exception classification of `K_{3, b, c}` for ALL `b, c ≥ 1`).**
For EVERY `1 ≤ b` and `1 ≤ c`,
`graphThreshold (K_{3, b, c}) = (3 + b + c - max 3 (max b c) + 2) / 2`. -/
theorem graphThreshold_completeTripartite_three_eq_all {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 3 | 1 => b | _ => c)) =
      (3 + b + c - max 3 (max b c) + 2) / 2 := by
  have hord : ∀ b' c' : ℕ, 1 ≤ b' → b' ≤ c' →
      graphThreshold (completeMultipartite (fun i : Fin 3 ↦
        match i.val with | 0 => 3 | 1 => b' | _ => c')) =
        (3 + b' + c' - max 3 c' + 2) / 2 := by
    intro b' c' hb' hbc'
    by_cases hb1 : b' = 1
    · subst hb1
      rw [tri_swap_ab' 3 1 c']
      have h1 := graphThreshold_completeTripartite_one_eq (b := 3) (c := c') (by omega) (by omega)
      have harith : (min 3 c' + 3) / 2 = (3 + 1 + c' - max 3 c' + 2) / 2 := by omega
      rw [← harith]
      convert h1
    · by_cases hb2 : b' = 2
      · subst hb2
        rw [tri_swap_ab' 3 2 c']
        have h2 := graphThreshold_completeTripartite_two_eq_all_sym (b := 3) (c := c')
          (by omega) (by omega)
        have hneg : ¬ (3 = c' ∧ 2 ∣ 3) := fun ⟨_, ⟨q, hq⟩⟩ => by omega
        rw [if_neg hneg] at h2
        have harith : (min 3 c' + 4) / 2 = (3 + 2 + c' - max 3 c' + 2) / 2 := by omega
        rw [← harith]
        convert h2
      · have h3 := graphThreshold_completeTripartite_three_eq (b := b') (c := c')
          (by omega) (by omega)
        rw [h3, min_eq_left hbc']; omega
  by_cases hbc : b ≤ c
  · rw [hord b c hb hbc, max_eq_right hbc]
  · rw [tri_swap_bc' 3 b c, hord c b hc (by omega), max_eq_left (show c ≤ b by omega)]
    omega

/-- **Theorem 62g (sharpened complete tripartite classification: all seven open lines have `a ≥ 5`).**
Refines Theorem 43g (`graphThreshold_completeTripartite_eq_except_seven_lines`) by closing
`(3, 5, 5)` and `(3, 5, 6)`, raising the lower bound on line `hL4` from `3 ≤ a` to `5 ≤ a`. -/
theorem graphThreshold_completeTripartite_eq_except_seven_lines_ge_five {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hL1 : ¬ (¬ 2 ∣ a ∧ 5 ≤ a ∧ b = a ∧ (c = a ∨ c = a + 1)))
    (hL2 : ¬ (2 ∣ a ∧ 6 ≤ a ∧ b = a ∧ (c = a + 1 ∨ c = a + 2)))
    (hL3 : ¬ (2 ∣ a ∧ 6 ≤ a ∧ b = a + 1 ∧ c = a + 1))
    (hL4 : ¬ (¬ 2 ∣ a ∧ 5 ≤ a ∧ b = a + 2 ∧ (c = a + 2 ∨ c = a + 3))) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
      if 2 ∣ a ∧ 2 ∣ b ∧ b = c then (a + b) / 2 else (a + b + 2) / 2 := by
  by_cases ha3 : a = 3
  · subst ha3
    have hneg : ¬ (2 ∣ 3 ∧ 2 ∣ b ∧ b = c) := fun ⟨⟨q, hq⟩, _⟩ => by omega
    rw [if_neg hneg, graphThreshold_completeTripartite_three_eq hab (by omega), min_eq_left hbc]
    omega
  · exact graphThreshold_completeTripartite_eq_except_seven_lines ha hab hbc hL1 hL2 hL3
      (fun ⟨hodd, ha3', hba, hc⟩ => hL4 ⟨hodd, by
        rcases Nat.even_or_odd a with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact absurd ⟨q, by omega⟩ hodd
        · omega, hba, hc⟩)

/-- **Theorem 62h (complete zero-exception classification of `K_{a, b, c}` for all `1 ≤ a ≤ 4`).**
For EVERY `1 ≤ a ≤ b ≤ c` with `a ≤ 4`,
`graphThreshold (K_{a, b, c}) = if 2 ∣ a ∧ 2 ∣ b ∧ b = c then (a + b) / 2 else (a + b + 2) / 2`. -/
theorem graphThreshold_completeTripartite_le_four_eq {a b c : ℕ}
    (ha : 1 ≤ a) (ha4 : a ≤ 4) (hab : a ≤ b) (hbc : b ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
      if 2 ∣ a ∧ 2 ∣ b ∧ b = c then (a + b) / 2 else (a + b + 2) / 2 :=
  graphThreshold_completeTripartite_eq_except_seven_lines_ge_five ha hab hbc
    (by omega) (by omega) (by omega) (by omega)

end CompleteTripartiteClassificationRefined

end Roommates
