import RoommatesGraph.Defs
import RoommatesGraph.Upper
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multi-trap obstruction to `k`-stability (generalizing Lemma O to `R ≠ ∅`)

In `RoommatesGraph.Obstruction` (Lemma O), no pad may rank a party agent in its top `k` (`R = ∅`),
forcing every `2k`-regular realization to have at least `6k - 3` vertices (`ObstructionMin.lean`).

Here we generalize Lemma O to allow sets `R r` (`r : Fin 3`) of pads that rank party agent `b r`
in their top `k`, provided the mates of `R r` sit inside three pairwise disjoint closed traps
`T 0, T 1, T 2` of pads:

* every `a ∈ T r` is adjacent to `b r` with `rank (b r) a + k ≤ rank (b r) w` for all `w ∈ R r`
  and `rank a (b r) + k ≤ rank a a` (so `a` cannot be unmatched when `μ(b r) ∈ R r`),
* every top-`k` non-mate pad in-neighbour `y` of `a ∈ T r` has its mate `mate y ∈ T r`
  (trap closure),
* no `a ∈ T r` is ranked high enough by `b (r + 1)` to prevent `{b (r + 1), b (r + 2)}` from
  `k`-blocking when `b (r + 2)` is unmatched,
* every neighbour of a pad is a party vertex or a pad (necessary when `R ≠ ∅`: an un-mated vertex
  attached to `a ∈ T r` could otherwise absorb the displaced mate of `w ∈ R r`).

The proof combines one exact balance identity (`|SD| + |D0| + |E0| + |Both| = |Active|`) with a
per-trap pigeonhole cancellation (`1 ≤ |A_r ∩ Both| + |A_r ∩ E0| + |A_r ∩ D0|` for each active
trap `r`) to force `SD = ∅`, `Both = ∅`, and `|Active| + |NonR|` even, reducing every case to a
party blocker inside `{b 0, b 1, b 2}`.

With `|R| = 3` (`|R 0| = 1`, `|R 2| = 2`), this lemma yields an explicit `2k`-regular family on
`6k - 9` vertices for all `k ≥ 4` (`RoommatesGraph.SmallTight`).
-/

namespace Roommates

private theorem fin3_invol_fixed' :
    ∀ σ : Fin 3 → Fin 3, (∀ r, σ (σ r) = r) → ∃ r, σ r = r := by
  decide

private theorem fin3_add_two_add_one (r : Fin 3) : r + 2 + 1 = r := by revert r; decide
private theorem fin3_add_two_add_two (r : Fin 3) : r + 2 + 2 = r + 1 := by revert r; decide
private theorem fin3_add_one_add_one (r : Fin 3) : r + 1 + 1 = r + 2 := by revert r; decide
private theorem fin3_add_one_add_two (r : Fin 3) : r + 1 + 2 = r := by revert r; decide
private theorem fin3_add_two_ne' (r : Fin 3) : r + 2 ≠ r := by revert r; decide
private theorem fin3_add_one_ne' (r : Fin 3) : r + 1 ≠ r := by revert r; decide
private theorem fin3_cases (r s : Fin 3) : s = r ∨ s = r + 1 ∨ s = r + 2 := by
  revert r s; decide

/-- A fixed-point-free involution on a finite set forces even cardinality. -/
private theorem even_card_of_fpf_invol {α : Type*} [DecidableEq α] (S : Finset α)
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

/-- **Interlocking multi-trap obstruction lemma.**
Generalizes `not_isKStable_of_traps` (Theorem 22) in two ways:
1. Mate pairs may straddle distinct traps `T r, T s` (no `hT_disj_mate` hypothesis).
2. Trap closure allows a top-`k` incoming pad arc `y → a` (`a ∈ T r`) from `y = mate w`
   (`w ∈ R r`): if `mate w ∈ Good` when `μ(b r) = w`, then `mate w ∈ D ∩ T r ∩ Both`
   immediately supplies the required `1` unit for trap `r`; otherwise `mate w ∉ Good`
   excludes `μ(a) = mate w` for every `a ∈ Ar_E1NG`. -/
theorem not_isKStable_of_interlocking_traps {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (b : Fin 3 → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (T R : Fin 3 → Finset α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, rank (b r) (b (r + 1)) + k ≤ rank (b r) (b (r + 2)))
    (hb2 : ∀ r, rank (b r) (b (r + 2)) + k ≤ rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpn : ∀ x y, pad x → G.Adj x y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < rank x x)
    (hT_pad : ∀ r, ∀ a ∈ T r, pad a)
    (hT_disj : ∀ r s, r ≠ s → Disjoint (T r) (T s))
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ rank w (b r) ≤ k)
    (hR_low : ∀ r, ∀ w ∈ R r, rank (b r) (b (r + 1)) + k ≤ rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → rank x y ≤ k →
      (pad y ∧ k < rank y x) ∨ (∃ r : Fin 3, y = b r ∧ x ∈ R r))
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
  -- Helper: if `b r` is unmatched and `b (r + 2)` prefers `b r` by at least `k` over its partner,
  -- then `{b (r + 2), b r}` k-blocks `μ`.
  have party_block_of_unmatched :
      ∀ r : Fin 3, μ.val (b r) = b r →
        rank (b (r + 2)) (b r) + k ≤ rank (b (r + 2)) (μ.val (b (r + 2))) → False := by
    intro r hfix hgain
    have hadj : G.Adj (b (r + 2)) (b r) := by
      have := hbb (r + 2)
      rwa [fin3_add_two_add_one] at this
    have hne : μ.val (b (r + 2)) ≠ b r := by
      intro h
      have h' : b (r + 2) = b r := by rw [← hinv (b (r + 2)), h, hfix]
      exact fin3_add_two_ne' r (hb h')
    have hd : rank (b r) (b (r + 2)) + k ≤ rank (b r) (μ.val (b r)) := by
      rw [hfix]
      exact hb2 r
    exact hnb _ _ ⟨hadj, hne, hgain, hd⟩
  -- Define displaced pads `D`, `Good`, `Both`, and the 5-part partition of `D`.
  let D : Finset α := Finset.univ.filter (fun x => pad x ∧ μ.val x ≠ mate x)
  let Good : Finset α := D.filter (fun x => rank x (μ.val x) ≤ k)
  let Both : Finset α := D.filter (fun x => x ∈ Good ∧ mate x ∈ Good)
  let SD : Finset α := D.filter (fun x => μ.val x = x)
  let DR : Finset α := D.filter (fun x => ∃ r : Fin 3, μ.val x = b r ∧ x ∈ R r)
  let D0 : Finset α := D.filter (fun x => ∃ r : Fin 3, μ.val x = b r ∧ x ∉ R r)
  let E0 : Finset α := D.filter (fun x => μ.val x ≠ x ∧ μ.val x ∈ D ∧ x ∉ Good ∧ μ.val x ∉ Good)
  let E1 : Finset α := D.filter (fun x => μ.val x ∈ D ∧ (x ∈ Good ∨ μ.val x ∈ Good))
  let Active : Finset (Fin 3) := Finset.univ.filter (fun r => μ.val (b r) ∈ R r)
  let NonR : Finset (Fin 3) := Finset.univ.filter (fun r => pad (μ.val (b r)) ∧ μ.val (b r) ∉ R r)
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
      by_contra h
      exact hxG (Finset.mem_filter.mpr ⟨hx, not_lt.mp h⟩)
    have h2 : k < rank (mate x) (μ.val (mate x)) := by
      by_contra h
      exact hmG (Finset.mem_filter.mpr ⟨hmx, not_lt.mp h⟩)
    exact hnb x (mate x) ⟨hadj, hne, by omega, by omega⟩
  -- Every `x ∈ D` is either unmatched, matched to some `b r`, or matched inside `D`.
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
  -- If `x ∈ Good`, then `x` is matched (not `μ.val x = x`), adjacent to `μ.val x`.
  have hGood_adj : ∀ x ∈ Good, G.Adj x (μ.val x) := by
    intro x hx
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hle : rank x (μ.val x) ≤ k := (Finset.mem_filter.mp hx).2
    rcases hacc x with hfix | hadj
    · have hs := hself x (hD_pad x hxD)
      rw [hfix] at hle
      omega
    · exact hadj
  -- Every `x ∈ Good` is either in `DR` or in `E1 ∩ Good` with `μ.val x ∈ E1 \ Good`.
  have hGood_dich : ∀ x ∈ Good,
      (x ∈ DR) ∨ (μ.val x ∈ D ∧ μ.val x ∉ Good) := by
    intro x hx
    have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
    have hle : rank x (μ.val x) ≤ k := (Finset.mem_filter.mp hx).2
    have hadj := hGood_adj x hx
    rcases hlow x (μ.val x) (hD_pad x hxD) hadj (hD_ne_mate x hxD) hle with
      ⟨hpy, hgt⟩ | ⟨r, hr, hxR⟩
    · right
      have hyD : μ.val x ∈ D := by
        rcases hD_partner x hxD with hfix | ⟨r, hr⟩ | hyD
        · exfalso; rw [hfix] at hadj; exact G.loopless x hadj
        · exfalso; exact hpb (μ.val x) r hpy hr
        · exact hyD
      refine ⟨hyD, fun hyG => ?_⟩
      have hyle : rank (μ.val x) (μ.val (μ.val x)) ≤ k := (Finset.mem_filter.mp hyG).2
      rw [hinv] at hyle
      omega
    · left
      exact Finset.mem_filter.mpr ⟨hxD, r, hr, hxR⟩
  -- `DR ⊆ Good`.
  have hDR_sub_Good : DR ⊆ Good := by
    intro x hx
    obtain ⟨hxD, r, hr, hxR⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxD, ?_⟩
    rw [hr]
    exact (hR_good r x hxR).2
  -- `D0` is disjoint from `Good`.
  have hD0_not_Good : ∀ x ∈ D0, x ∉ Good := by
    intro x hx hxG
    obtain ⟨hxD, r, hr, hxnotR⟩ := Finset.mem_filter.mp hx
    rcases hGood_dich x hxG with hxDR | ⟨hyD, -⟩
    · obtain ⟨-, r', hr', hxR'⟩ := Finset.mem_filter.mp hxDR
      have hrr : r = r' := hb (hr.symm.trans hr')
      subst hrr
      exact hxnotR hxR'
    · exact hpb (μ.val x) r (hD_pad _ hyD) hr
  -- Identity 1: `2 * Good.card = D.card + Both.card`.
  have hid1 : 2 * Good.card = D.card + Both.card := by
    have hbij : (D.filter (fun x => x ∉ Good)).card = (Good.filter (fun x => mate x ∉ Good)).card := by
      refine Finset.card_bij (fun x _ => mate x) ?_ ?_ ?_
      · intro x hx
        have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
        have hxNG : x ∉ Good := (Finset.mem_filter.mp hx).2
        have hmG : mate x ∈ Good := (hD_pair_good x hxD).resolve_left hxNG
        refine Finset.mem_filter.mpr ⟨hmG, ?_⟩
        rw [(hm x (hD_pad x hxD)).2.1]
        exact hxNG
      · intro x hx y hy hxy
        have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
        have hyD : y ∈ D := (Finset.mem_filter.mp hy).1
        have := congrArg mate hxy
        rw [(hm x (hD_pad x hxD)).2.1, (hm y (hD_pad y hyD)).2.1] at this
        exact this
      · intro y hy
        have hyG : y ∈ Good := (Finset.mem_filter.mp hy).1
        have hyD : y ∈ D := (Finset.mem_filter.mp hyG).1
        have hmyNG : mate y ∉ Good := (Finset.mem_filter.mp hy).2
        refine ⟨mate y, Finset.mem_filter.mpr ⟨hD_mate y hyD, hmyNG⟩, ?_⟩
        exact (hm y (hD_pad y hyD)).2.1
    have hD_split : D.card = Good.card + (D.filter (fun x => x ∉ Good)).card := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := D) (p := fun x => x ∈ Good)
      have hEq : D.filter (fun x => x ∈ Good) = Good := by
        ext x; simp only [Finset.mem_filter, Good]; tauto
      rw [hEq] at h1
      omega
    have hG_split : Good.card = Both.card + (Good.filter (fun x => mate x ∉ Good)).card := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := Good) (p := fun x => mate x ∈ Good)
      have hEq : Good.filter (fun x => mate x ∈ Good) = Both := by
        ext x; simp only [Finset.mem_filter, Both, Good]; tauto
      rw [hEq] at h1
      omega
    omega
  -- Identity 2: `E1.card = 2 * (E1 ∩ Good).card` (via `μ.val`).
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
          · obtain ⟨-, r, hr, -⟩ := Finset.mem_filter.mp hxDR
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
  -- Identity 3: `Good.card = (E1.filter (fun x => x ∈ Good)).card + DR.card`.
  have hid3 : Good.card = (E1.filter (fun x => x ∈ Good)).card + DR.card := by
    have hdisj : Disjoint (E1.filter (fun x => x ∈ Good)) DR := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hyD : μ.val x ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.1
      obtain ⟨-, r, hr, -⟩ := Finset.mem_filter.mp hx2
      exact hpb (μ.val x) r (hD_pad _ hyD) hr
    have hunion : Good = E1.filter (fun x => x ∈ Good) ∪ DR := by
      ext x
      simp only [Finset.mem_union]
      constructor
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
  -- Identity 4: 5-part disjoint partition of `D = SD ∪ DR ∪ D0 ∪ E0 ∪ E1`.
  have hid4 : D.card = SD.card + DR.card + D0.card + E0.card + E1.card := by
    have hsub_SD : SD ⊆ D := Finset.filter_subset _ _
    have hsub_DR : DR ⊆ D := Finset.filter_subset _ _
    have hsub_D0 : D0 ⊆ D := Finset.filter_subset _ _
    have hsub_E0 : E0 ⊆ D := Finset.filter_subset _ _
    have hsub_E1 : E1 ⊆ D := Finset.filter_subset _ _
    have hd_SD_DR : Disjoint SD DR := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hfix : μ.val x = x := (Finset.mem_filter.mp hx1).2
      obtain ⟨hxD, r, hr, -⟩ := Finset.mem_filter.mp hx2
      exact hpb x r (hD_pad x hxD) (hfix.symm.trans hr)
    have hd_SD_D0 : Disjoint SD D0 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hfix : μ.val x = x := (Finset.mem_filter.mp hx1).2
      obtain ⟨hxD, r, hr, -⟩ := Finset.mem_filter.mp hx2
      exact hpb x r (hD_pad x hxD) (hfix.symm.trans hr)
    have hd_DR_D0 : Disjoint DR D0 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, r1, hr1, hxR⟩ := Finset.mem_filter.mp hx1
      obtain ⟨-, r2, hr2, hxnR⟩ := Finset.mem_filter.mp hx2
      have hrr : r1 = r2 := hb (hr1.symm.trans hr2)
      subst hrr; exact hxnR hxR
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
      have hxD : x ∈ D := hsub_SD hx1
      have hself_x : k < rank x x := hself x (hD_pad x hxD)
      have hxNG : x ∉ Good := by
        intro hxG
        have hle := (Finset.mem_filter.mp hxG).2
        rw [hfix] at hle; omega
      rcases (Finset.mem_filter.mp hx2).2.2 with h | h
      · exact hxNG h
      · rw [hfix] at h; exact hxNG h
    have hd_DR_E0 : Disjoint DR E0 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, r, hr, -⟩ := Finset.mem_filter.mp hx1
      exact hpb _ r (hD_pad _ (Finset.mem_filter.mp hx2).2.2.1) hr
    have hd_DR_E1 : Disjoint DR E1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, r, hr, -⟩ := Finset.mem_filter.mp hx1
      exact hpb _ r (hD_pad _ (Finset.mem_filter.mp hx2).2.1) hr
    have hd_D0_E0 : Disjoint D0 E0 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, r, hr, -⟩ := Finset.mem_filter.mp hx1
      exact hpb _ r (hD_pad _ (Finset.mem_filter.mp hx2).2.2.1) hr
    have hd_D0_E1 : Disjoint D0 E1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨-, r, hr, -⟩ := Finset.mem_filter.mp hx1
      exact hpb _ r (hD_pad _ (Finset.mem_filter.mp hx2).2.1) hr
    have hunion : D = SD ∪ DR ∪ D0 ∪ E0 ∪ E1 := by
      ext x
      simp only [Finset.mem_union]
      constructor
      · intro hxD
        rcases hD_partner x hxD with hfix | ⟨r, hr⟩ | hyD
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hxD, hfix⟩))))
        · by_cases hxR : x ∈ R r
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hxD, r, hr, hxR⟩))))
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hxD, r, hr, hxR⟩)))
        · by_cases hfix : μ.val x = x
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hxD, hfix⟩))))
          · by_cases hG : x ∈ Good ∨ μ.val x ∈ Good
            · exact Or.inr (Finset.mem_filter.mpr ⟨hxD, hyD, hG⟩)
            · push_neg at hG
              exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hxD, hfix, hyD, hG.1, hG.2⟩))
      · rintro ((((h | h) | h) | h) | h)
        · exact hsub_SD h
        · exact hsub_DR h
        · exact hsub_D0 h
        · exact hsub_E0 h
        · exact hsub_E1 h
    rw [hunion]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hd_SD_DR
    · simp only [Finset.disjoint_union_left]; exact ⟨hd_SD_D0, hd_DR_D0⟩
    · simp only [Finset.disjoint_union_left]; exact ⟨⟨hd_SD_E0, hd_DR_E0⟩, hd_D0_E0⟩
    · simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨hd_SD_E1, hd_DR_E1⟩, hd_D0_E1⟩, hd_E0_E1⟩
  -- Golden balance equation: `SD.card + D0.card + E0.card + Both.card = DR.card`.
  have hgolden : SD.card + D0.card + E0.card + Both.card = DR.card := by omega
  -- Bijections `Active.card = DR.card` and `NonR.card = D0.card` via `r ↦ μ.val (b r)`.
  have hActive_card : Active.card = DR.card := by
    refine Finset.card_bij (fun r _ => μ.val (b r)) ?_ ?_ ?_
    · intro r hr
      have hwR : μ.val (b r) ∈ R r := (Finset.mem_filter.mp hr).2
      have hpw : pad (μ.val (b r)) := (hR_sub r _ hwR).1
      have hwD : μ.val (b r) ∈ D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw, fun h => ?_⟩
        rw [hinv] at h
        exact hpb (mate (μ.val (b r))) r (hm _ hpw).1 h.symm
      exact Finset.mem_filter.mpr ⟨hwD, r, hinv (b r), hwR⟩
    · intro r1 _ r2 _ h
      have := congrArg μ.val h
      rw [hinv, hinv] at this
      exact hb this
    · intro x hx
      obtain ⟨hxD, r, hr, hxR⟩ := Finset.mem_filter.mp hx
      have hbr : μ.val (b r) = x := by rw [← hr, hinv]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hbr⟩
      rw [hbr]; exact hxR
  have hNonR_card : NonR.card = D0.card := by
    refine Finset.card_bij (fun r _ => μ.val (b r)) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hpw, hwnR⟩ := (Finset.mem_filter.mp hr).2
      have hwD : μ.val (b r) ∈ D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw, fun h => ?_⟩
        rw [hinv] at h
        exact hpb (mate (μ.val (b r))) r (hm _ hpw).1 h.symm
      exact Finset.mem_filter.mpr ⟨hwD, r, hinv (b r), hwnR⟩
    · intro r1 _ r2 _ h
      have := congrArg μ.val h
      rw [hinv, hinv] at this
      exact hb this
    · intro x hx
      obtain ⟨hxD, r, hr, hxnR⟩ := Finset.mem_filter.mp hx
      have hbr : μ.val (b r) = x := by rw [← hr, hinv]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hbr⟩
      · rw [hbr]; exact hD_pad x hxD
      · rw [hbr]; exact hxnR
  -- Per-trap pigeonhole cancellation for each active trap `r ∈ Active`.
  have htrap : ∀ r ∈ Active,
      1 ≤ (D ∩ T r ∩ Both).card + (D ∩ T r ∩ E0).card + (D ∩ T r ∩ D0).card := by
    intro r hr
    have hwR : μ.val (b r) ∈ R r := (Finset.mem_filter.mp hr).2
    let w := μ.val (b r)
    have hpw : pad w := (hR_sub r w hwR).1
    have hmwT : mate w ∈ T r := (hR_sub r w hwR).2
    have hwD : w ∈ D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw, fun h => ?_⟩
      change μ.val (μ.val (b r)) = mate w at h
      rw [hinv] at h
      exact hpb (mate w) r (hm w hpw).1 h.symm
    have hwG : w ∈ Good := by
      refine Finset.mem_filter.mpr ⟨hwD, ?_⟩
      change rank w (μ.val (μ.val (b r))) ≤ k
      rw [hinv]
      exact (hR_good r w hwR).2
    -- Fast path: if `mate w ∈ Good`, then `mate w ∈ D ∩ T r ∩ Both` directly supplies `1`!
    by_cases hmwG : mate w ∈ Good
    · have hmw_mem : mate w ∈ D ∩ T r ∩ Both := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hD_mate w hwD, hmwT⟩,
          Finset.mem_filter.mpr ⟨hD_mate w hwD, hmwG, ?_⟩⟩
        rw [(hm w hpw).2.1]; exact hwG
      have hpos : 0 < (D ∩ T r ∩ Both).card := Finset.card_pos.mpr ⟨mate w, hmw_mem⟩
      omega
    -- Otherwise `mate w ∉ Good`, so no `y ∈ Good` can equal `mate w`, and trap closure forces `mate y ∈ T r`.
    let Ar : Finset α := D ∩ T r
    let Wr : Finset α := D.filter (fun y => mate y ∈ T r)
    -- `w ∈ Wr ∩ Good`.
    have hw_WrG : w ∈ Wr ∩ Good :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hwD, hmwT⟩, hwG⟩
    -- Pair identity: `(Ar ∩ Good).card + (Wr ∩ Good).card = Ar.card + (Ar ∩ Both).card`.
    have hpair_trap : (Ar ∩ Good).card + (Wr ∩ Good).card = Ar.card + (Ar ∩ Both).card := by
      have hW_eq : (Wr ∩ Good).card = (Ar.filter (fun a => mate a ∈ Good)).card := by
        refine Finset.card_bij (fun y _ => mate y) ?_ ?_ ?_
        · intro y hy
          have hyWr : y ∈ Wr := (Finset.mem_inter.mp hy).1
          have hyG : y ∈ Good := (Finset.mem_inter.mp hy).2
          have hyD : y ∈ D := (Finset.mem_filter.mp hyWr).1
          have hmyT : mate y ∈ T r := (Finset.mem_filter.mp hyWr).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hD_mate y hyD, hmyT⟩, ?_⟩
          rw [(hm y (hD_pad y hyD)).2.1]; exact hyG
        · intro y1 hy1 y2 hy2 h
          have hy1D : y1 ∈ D := (Finset.mem_filter.mp (Finset.mem_inter.mp hy1).1).1
          have hy2D : y2 ∈ D := (Finset.mem_filter.mp (Finset.mem_inter.mp hy2).1).1
          have := congrArg mate h
          rwa [(hm y1 (hD_pad y1 hy1D)).2.1, (hm y2 (hD_pad y2 hy2D)).2.1] at this
        · intro a ha
          have haAr : a ∈ Ar := (Finset.mem_filter.mp ha).1
          have haD : a ∈ D := (Finset.mem_inter.mp haAr).1
          have haT : a ∈ T r := (Finset.mem_inter.mp haAr).2
          have hmaG : mate a ∈ Good := (Finset.mem_filter.mp ha).2
          refine ⟨mate a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hD_mate a haD, ?_⟩, hmaG⟩,
            (hm a (hD_pad a haD)).2.1⟩
          rw [(hm a (hD_pad a haD)).2.1]; exact haT
      rw [hW_eq]
      have h1 : Ar.card = (Ar.filter (fun a => a ∈ Good)).card + (Ar.filter (fun a => a ∉ Good)).card :=
        (Finset.filter_card_add_filter_neg_card_eq_card (s := Ar) (p := fun a => a ∈ Good)).symm
      have h2 : (Ar.filter (fun a => mate a ∈ Good)).card =
          (Ar.filter (fun a => mate a ∈ Good ∧ a ∈ Good)).card +
          (Ar.filter (fun a => mate a ∈ Good ∧ a ∉ Good)).card := by
        have := (Finset.filter_card_add_filter_neg_card_eq_card
          (s := Ar.filter (fun a => mate a ∈ Good)) (p := fun a => a ∈ Good)).symm
        simpa only [Finset.filter_filter] using this
      have hAG_eq : Ar.filter (fun a => a ∈ Good) = Ar ∩ Good := by
        ext a; simp only [Finset.mem_filter, Finset.mem_inter]
      have hAB_eq : Ar.filter (fun a => mate a ∈ Good ∧ a ∈ Good) = Ar ∩ Both := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_inter, Both, Ar]
        tauto
      have hAN_eq : Ar.filter (fun a => mate a ∈ Good ∧ a ∉ Good) = Ar.filter (fun a => a ∉ Good) := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, -, haNG⟩; exact ⟨ha, haNG⟩
        · rintro ⟨ha, haNG⟩
          exact ⟨ha, (hD_pair_good a (Finset.mem_inter.mp ha).1).resolve_left haNG, haNG⟩
      rw [hAG_eq] at h1
      rw [hAB_eq, hAN_eq] at h2
      omega
    -- No `a ∈ Ar` is unmatched (`a ∉ SD`).
    have hAr_no_SD : ∀ a ∈ Ar, a ∉ SD := by
      intro a ha haSD
      have haT : a ∈ T r := (Finset.mem_inter.mp ha).2
      have hfix : μ.val a = a := (Finset.mem_filter.mp haSD).2
      obtain ⟨hadj, hbr_gain, ha_gain⟩ := hT_block r w hwR a haT
      have hne : μ.val (b r) ≠ a := by
        intro h
        have h' : b r = a := by rw [← hinv (b r), h, hfix]
        exact hpb a r (hT_pad r a haT) h'.symm
      exact hnb (b r) a ⟨hadj, hne, hbr_gain, by rw [hfix]; exact ha_gain⟩
    -- Every `a ∈ Ar ∩ (E1 \ Good)` maps via `μ.val` into `(Wr ∩ Good).erase w`!
    let Ar_E1NG : Finset α := Ar.filter (fun a => a ∈ E1 ∧ a ∉ Good)
    have hinj_E1 : Ar_E1NG.card ≤ ((Wr ∩ Good).erase w).card := by
      refine Finset.card_le_card_of_injOn μ.val ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe] at ha ⊢
        have haAr : a ∈ Ar := (Finset.mem_filter.mp ha).1
        have haE1 : a ∈ E1 := (Finset.mem_filter.mp ha).2.1
        have haNG : a ∉ Good := (Finset.mem_filter.mp ha).2.2
        have haD : a ∈ D := (Finset.mem_inter.mp haAr).1
        have haT : a ∈ T r := (Finset.mem_inter.mp haAr).2
        have hyD : μ.val a ∈ D := (Finset.mem_filter.mp haE1).2.1
        have hyG : μ.val a ∈ Good := (Finset.mem_filter.mp haE1).2.2.resolve_left haNG
        have hy_ne_w : μ.val a ≠ w := by
          intro h
          have h' : a = b r := by
            have := congrArg μ.val h
            rwa [hinv, hinv] at this
          exact hpb a r (hT_pad r a haT) h'
        have hy_adj : G.Adj (μ.val a) a := by
          have := hGood_adj (μ.val a) hyG
          rwa [hinv] at this
        have hy_le : rank (μ.val a) a ≤ k := by
          have := (Finset.mem_filter.mp hyG).2
          rwa [hinv] at this
        have hmyT : mate (μ.val a) ∈ T r := by
          rcases hT_closed r w hwR a haT (μ.val a) (hD_pad _ hyD) (hD_ne_mate a haD) hy_adj hy_le with h | h
          · exact h
          · exact absurd (h ▸ hyG) hmwG
        exact Finset.mem_erase.mpr ⟨hy_ne_w, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hyD, hmyT⟩, hyG⟩⟩
      · intro a1 _ a2 _ h
        have := congrArg μ.val h
        rwa [hinv, hinv] at this
    have hcard_erase : ((Wr ∩ Good).erase w).card + 1 = (Wr ∩ Good).card :=
      Finset.card_erase_add_one hw_WrG
    -- Every `a ∈ Ar` lies in `(Ar ∩ Good) ∪ Ar_E1NG ∪ (Ar ∩ E0) ∪ (Ar ∩ D0)`.
    have hcover_Ar : Ar ⊆ (Ar ∩ Good) ∪ Ar_E1NG ∪ (Ar ∩ E0) ∪ (Ar ∩ D0) := by
      intro a ha
      have haD : a ∈ D := (Finset.mem_inter.mp ha).1
      by_cases haG : a ∈ Good
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨ha, haG⟩)))
      · rcases hD_partner a haD with hfix | ⟨s, hs⟩ | hyD
        · exact absurd (show a ∈ SD from Finset.mem_filter.mpr ⟨haD, hfix⟩) (hAr_no_SD a ha)
        · by_cases haRs : a ∈ R s
          · exact absurd (hDR_sub_Good (Finset.mem_filter.mpr ⟨haD, s, hs, haRs⟩)) haG
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
              ⟨ha, Finset.mem_filter.mpr ⟨haD, s, hs, haRs⟩⟩)
        · by_cases hfix : μ.val a = a
          · exact absurd (show a ∈ SD from Finset.mem_filter.mpr ⟨haD, hfix⟩) (hAr_no_SD a ha)
          · by_cases hyG : μ.val a ∈ Good
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨ha, Finset.mem_filter.mpr ⟨haD, hyD, Or.inr hyG⟩, haG⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨haD, hfix, hyD, haG, hyG⟩⟩))
    have hcard_Ar_le : Ar.card ≤ (Ar ∩ Good).card + Ar_E1NG.card + (Ar ∩ E0).card + (Ar ∩ D0).card := by
      calc Ar.card
          ≤ ((Ar ∩ Good) ∪ Ar_E1NG ∪ (Ar ∩ E0) ∪ (Ar ∩ D0)).card := Finset.card_le_card hcover_Ar
        _ ≤ ((Ar ∩ Good) ∪ Ar_E1NG ∪ (Ar ∩ E0)).card + (Ar ∩ D0).card := Finset.card_union_le _ _
        _ ≤ ((Ar ∩ Good) ∪ Ar_E1NG).card + (Ar ∩ E0).card + (Ar ∩ D0).card := by
            have := Finset.card_union_le ((Ar ∩ Good) ∪ Ar_E1NG) (Ar ∩ E0); omega
        _ ≤ (Ar ∩ Good).card + Ar_E1NG.card + (Ar ∩ E0).card + (Ar ∩ D0).card := by
            have := Finset.card_union_le (Ar ∩ Good) Ar_E1NG; omega
    dsimp only [Ar] at hcard_Ar_le hpair_trap
    omega
  -- Sum the per-trap inequality over all `r ∈ Active`.
  have hsum_active : Active.card ≤
      Active.sum (fun r => (D ∩ T r ∩ Both).card) +
      Active.sum (fun r => (D ∩ T r ∩ E0).card) +
      Active.sum (fun r => (D ∩ T r ∩ D0).card) := by
    have h1 : Active.card = Active.sum (fun _ => (1 : ℕ)) := by simp
    rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum htrap
  -- Bound each of the three disjoint sums!
  have hsum_E0 : Active.sum (fun r => (D ∩ T r ∩ E0).card) ≤ E0.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun r _ => Finset.inter_subset_right)
    · intro r _ s _ hrs
      exact ((hT_disj r s hrs).mono Finset.inter_subset_right Finset.inter_subset_right).mono
        Finset.inter_subset_left Finset.inter_subset_left
  let D0_hit : Finset α := Active.biUnion (fun r => D ∩ T r ∩ D0)
  have hsum_D0 : Active.sum (fun r => (D ∩ T r ∩ D0).card) = D0_hit.card := by
    symm
    refine Finset.card_biUnion fun r _ s _ hrs => ?_
    exact ((hT_disj r s hrs).mono Finset.inter_subset_right Finset.inter_subset_right).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hD0_hit_sub : D0_hit ⊆ D0 := Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
  have hD0_hit_le : D0_hit.card ≤ D0.card := Finset.card_le_card hD0_hit_sub
  -- `∑_{r ∈ Active} (D ∩ T r ∩ Both).card ≤ Both.card` using only pairwise disjointness of `T r`.
  have hsum_Both : Active.sum (fun r => (D ∩ T r ∩ Both).card) ≤ Both.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    · intro r _ s _ hrs
      exact ((hT_disj r s hrs).mono Finset.inter_subset_right Finset.inter_subset_right).mono
        Finset.inter_subset_left Finset.inter_subset_left
  -- Combine golden equation with the summed per-trap bound!
  have hSD_zero : SD.card = 0 := by omega
  have hD0_hit_eq : D0_hit.card = D0.card := by omega
  have hD0_eq : D0_hit = D0 := Finset.eq_of_subset_of_card_le hD0_hit_sub (by omega)
  -- Parity: `D.card`, `E0.card`, `E1.card` are all even, and `SD.card = 0`, so `DR.card + D0.card` is even!
  have hD_even : ∃ m, D.card = 2 * m :=
    even_card_of_fpf_invol D mate hD_mate
      (fun x hx => (hm x (hD_pad x hx)).2.1)
      (fun x hx => hmate_ne x (hD_pad x hx))
  have hE0_even : ∃ m, E0.card = 2 * m := by
    refine even_card_of_fpf_invol E0 μ.val ?_ (fun x _ => hinv x) (fun x hx => (Finset.mem_filter.mp hx).2.1)
    intro x hx
    obtain ⟨hxD, hne, hyD, hxNG, hyNG⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hyD, ?_, ?_, hyNG, ?_⟩
    · intro h; apply hne; rw [hinv] at h; exact h.symm
    · rw [hinv]; exact hxD
    · rw [hinv]; exact hxNG
  have hE1_even : ∃ m, E1.card = 2 * m := ⟨(E1.filter (fun x => x ∈ Good)).card, by omega⟩
  have hc_even : ∃ m, Active.card + NonR.card = 2 * m := by
    obtain ⟨a, ha⟩ := hD_even
    obtain ⟨e0, he0⟩ := hE0_even
    obtain ⟨e1, he1⟩ := hE1_even
    refine ⟨a - e0 - e1, ?_⟩
    omega
  -- `Active ∪ NonR ⊆ Finset.univ` (`Fin 3`, card 3) and `Active, NonR` are disjoint.
  have hdisj_AN : Disjoint Active NonR := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    exact (Finset.mem_filter.mp hr2).2.2 (Finset.mem_filter.mp hr1).2
  have hle3 : Active.card + NonR.card ≤ 3 := by
    have h1 := Finset.card_le_univ (Active ∪ NonR)
    rw [Finset.card_union_of_disjoint hdisj_AN, Fintype.card_fin] at h1
    exact h1
  -- So `Active.card + NonR.card` is either `0` or `2`!
  obtain ⟨m, hm_eq⟩ := hc_even
  have hm_cases : Active.card + NonR.card = 0 ∨ Active.card + NonR.card = 2 := by omega
  rcases hm_cases with hc0 | hc2
  · -- Case `c = 0`: no party vertex is matched to a pad, so `B` is closed under `μ.val`.
    have hcl : ∀ r : Fin 3, ∃ s : Fin 3, μ.val (b r) = b s := by
      intro r
      rcases hacc (b r) with hfix | hadj
      · exact ⟨r, hfix⟩
      · rcases hbn r _ hadj with ⟨s, hs⟩ | hp
        · exact ⟨s, hs⟩
        · exfalso
          by_cases hrR : μ.val (b r) ∈ R r
          · have : r ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrR⟩
            have := Finset.card_pos.mpr ⟨r, this⟩
            omega
          · have : r ∈ NonR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hrR⟩
            have := Finset.card_pos.mpr ⟨r, this⟩
            omega
    choose σ hσ using hcl
    have hσσ : ∀ r, σ (σ r) = r := by
      intro r; apply hb; rw [← hσ (σ r), ← hσ r, hinv]
    obtain ⟨r, hr⟩ := fin3_invol_fixed' σ hσσ
    have hfix : μ.val (b r) = b r := by rw [hσ r, hr]
    have h1 := hb1 (r + 2)
    have h2 := hb2 (r + 2)
    rw [fin3_add_two_add_one, fin3_add_two_add_two] at h1
    rw [fin3_add_two_add_two] at h2
    have hgain : rank (b (r + 2)) (b r) + k ≤ rank (b (r + 2)) (μ.val (b (r + 2))) := by
      rcases fin3_cases r (σ (r + 2)) with hs | hs | hs
      · exfalso
        have h' : μ.val (b (r + 2)) = b r := by rw [hσ, hs]
        have h'' : b (r + 2) = b r := by rw [← hinv (b (r + 2)), h', hfix]
        exact fin3_add_two_ne' r (hb h'')
      · rw [hσ, hs]; exact h1
      · rw [hσ, hs]; omega
    exact party_block_of_unmatched r hfix hgain
  · -- Case `c = 2`: exactly one party vertex `b t` is NOT in `Active ∪ NonR`, hence unmatched!
    have hex : ∃ t : Fin 3, t ∉ Active ∪ NonR := by
      by_contra hall
      push_neg at hall
      have hU : Active ∪ NonR = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have hcard := congrArg Finset.card hU
      rw [Finset.card_union_of_disjoint hdisj_AN, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨t, ht⟩ := hex
    have ht_not_pad : ¬ pad (μ.val (b t)) := by
      intro hp
      by_cases hR : μ.val (b t) ∈ R t
      · exact ht (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩))
      · exact ht (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hR⟩))
    -- Any party vertex `s ≠ t` IS in `Active ∪ NonR` (hence matched to a pad).
    have hother_in : ∀ s : Fin 3, s ≠ t → s ∈ Active ∪ NonR := by
      intro s hst
      by_contra hs
      have hsub : Active ∪ NonR ⊆ (Finset.univ.erase t).erase s := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨fun h => hs (h ▸ hx), Finset.mem_erase.mpr ⟨fun h => ht (h ▸ hx), Finset.mem_univ _⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_AN] at hc
      have h1 : s ∈ (Finset.univ : Finset (Fin 3)).erase t := Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩
      have h2 := Finset.card_erase_add_one h1
      have h3 := Finset.card_erase_add_one (Finset.mem_univ t)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      omega
    -- Therefore `b t` cannot be matched to `b s` (`s ≠ t`), so `b t` is unmatched!
    have ht_fix : μ.val (b t) = b t := by
      rcases hacc (b t) with hfix | hadj
      · exact hfix
      · rcases hbn t _ hadj with ⟨s, hs⟩ | hp
        · by_cases hst : s = t
          · rw [hs, hst]
          · exfalso
            have hs_in := hother_in s hst
            have hms : μ.val (b s) = b t := by rw [← hs, hinv]
            rcases Finset.mem_union.mp hs_in with hsA | hsN
            · have hp' : pad (μ.val (b s)) := (hR_sub s _ (Finset.mem_filter.mp hsA).2).1
              rw [hms] at hp'; exact hpb (b t) t hp' rfl
            · have hp' : pad (μ.val (b s)) := (Finset.mem_filter.mp hsN).2.1
              rw [hms] at hp'; exact hpb (b t) t hp' rfl
        · exact absurd hp ht_not_pad
    -- Now examine `b (t + 2)` (`t + 2 ≠ t`, so `t + 2 ∈ Active ∪ NonR`)!
    have ht2_in : t + 2 ∈ Active ∪ NonR := hother_in (t + 2) (fin3_add_two_ne' t)
    rcases Finset.mem_union.mp ht2_in with ht2A | ht2N
    · -- `t + 2 ∈ Active`: `μ.val (b (t + 2)) ∈ R (t + 2)`, so `{b (t + 2), b t}` k-blocks by `hR_low`!
      have hwR : μ.val (b (t + 2)) ∈ R (t + 2) := (Finset.mem_filter.mp ht2A).2
      have hgain := hR_low (t + 2) (μ.val (b (t + 2))) hwR
      rw [fin3_add_two_add_one] at hgain
      exact party_block_of_unmatched t ht_fix hgain
    · -- `t + 2 ∈ NonR`: then `a := μ.val (b (t + 2)) ∈ D0 = D0_hit`!
      obtain ⟨hpa, hanR⟩ := (Finset.mem_filter.mp ht2N).2
      have haD : μ.val (b (t + 2)) ∈ D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa, fun h => ?_⟩
        rw [hinv] at h
        exact hpb (mate (μ.val (b (t + 2)))) (t + 2) (hm _ hpa).1 h.symm
      have haD0 : μ.val (b (t + 2)) ∈ D0 :=
        Finset.mem_filter.mpr ⟨haD, t + 2, hinv (b (t + 2)), hanR⟩
      rw [← hD0_eq] at haD0
      obtain ⟨r, hrA, har⟩ := Finset.mem_biUnion.mp haD0
      have haTr : μ.val (b (t + 2)) ∈ T r := (Finset.mem_inter.mp (Finset.mem_inter.mp har).1).2
      -- Which `r ∈ Active` can this be? Since `t ∉ Active` and `t + 2 ∈ NonR` (disjoint from `Active`), `r = t + 1`!
      have hr_eq : r = t + 1 := by
        rcases fin3_cases t r with h | h | h
        · exfalso; exact ht (Finset.mem_union_left _ (h ▸ hrA))
        · exact h
        · exfalso; exact Finset.disjoint_left.mp hdisj_AN (h ▸ hrA) ht2N
      subst hr_eq
      -- Apply `hT_no_hijack` at `r = t + 1` (so `r + 1 = t + 2`, `r + 2 = t`)!
      have hadj_t2 : G.Adj (b (t + 2)) (μ.val (b (t + 2))) := by
        rcases hacc (b (t + 2)) with hfix | hadj
        · exfalso; rw [hfix] at hpa; exact hpb (b (t + 2)) (t + 2) hpa rfl
        · exact hadj
      have hgain := hT_no_hijack (t + 1) (μ.val (b (t + 2))) haTr
        (by rwa [fin3_add_one_add_one])
      rw [fin3_add_one_add_one, fin3_add_one_add_two] at hgain
      exact party_block_of_unmatched t ht_fix hgain

/-- Direct `GraphBound` corollary of the interlocking multi-trap obstruction lemma. -/
theorem not_graphBound_of_interlocking_traps {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (k : ℕ)
    (b : Fin 3 → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (T R : Fin 3 → Finset α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) (b (r + 2)))
    (hb2 : ∀ r, p.rank (b r) (b (r + 2)) + k ≤ p.rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpn : ∀ x y, pad x → G.Adj x y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ p.rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < p.rank x x)
    (hT_pad : ∀ r, ∀ a ∈ T r, pad a)
    (hT_disj : ∀ r s, r ≠ s → Disjoint (T r) (T s))
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ p.rank w (b r) ≤ k)
    (hR_low : ∀ r, ∀ w ∈ R r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → p.rank x y ≤ k →
      (pad y ∧ k < p.rank y x) ∨ (∃ r : Fin 3, y = b r ∧ x ∈ R r))
    (hT_block : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r,
      G.Adj (b r) a ∧ p.rank (b r) a + k ≤ p.rank (b r) w ∧ p.rank a (b r) + k ≤ p.rank a a)
    (hT_closed : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → p.rank y a ≤ k →
      mate y ∈ T r ∨ y = mate w)
    (hT_no_hijack : ∀ r, ∀ a ∈ T r, G.Adj (b (r + 1)) a →
      p.rank (b (r + 1)) (b (r + 2)) + k ≤ p.rank (b (r + 1)) a) :
    ¬ GraphBound G k := by
  intro hgb
  obtain ⟨μ, hμ⟩ := hgb p
  exact not_isKStable_of_interlocking_traps G p.rank k b hb pad mate T R hbb hb1 hb2 hbn hpn hpb
    hm hself hT_pad hT_disj hR_sub hR_good hR_low hlow hT_block hT_closed hT_no_hijack μ hμ

/-- **Multi-trap obstruction lemma (Theorem 22).**
A cyclic 3-party with mated pads and three pairwise disjoint closed traps `T 0, T 1, T 2`
protecting the `R`-sets `R 0, R 1, R 2` admits no `k`-stable matching. -/
theorem not_isKStable_of_traps {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (b : Fin 3 → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (T R : Fin 3 → Finset α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, rank (b r) (b (r + 1)) + k ≤ rank (b r) (b (r + 2)))
    (hb2 : ∀ r, rank (b r) (b (r + 2)) + k ≤ rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpn : ∀ x y, pad x → G.Adj x y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < rank x x)
    (hT_pad : ∀ r, ∀ a ∈ T r, pad a)
    (hT_disj : ∀ r s, r ≠ s → Disjoint (T r) (T s))
    (_hT_disj_mate : ∀ r s, ∀ a ∈ T r, mate a ∉ T s)
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ rank w (b r) ≤ k)
    (hR_low : ∀ r, ∀ w ∈ R r, rank (b r) (b (r + 1)) + k ≤ rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → rank x y ≤ k →
      (pad y ∧ k < rank y x) ∨ (∃ r : Fin 3, y = b r ∧ x ∈ R r))
    (hT_block : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r,
      G.Adj (b r) a ∧ rank (b r) a + k ≤ rank (b r) w ∧ rank a (b r) + k ≤ rank a a)
    (hT_closed : ∀ r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → rank y a ≤ k →
      mate y ∈ T r)
    (hT_no_hijack : ∀ r, ∀ a ∈ T r, G.Adj (b (r + 1)) a →
      rank (b (r + 1)) (b (r + 2)) + k ≤ rank (b (r + 1)) a)
    (μ : Matching α) : ¬ IsKStable G rank k μ :=
  not_isKStable_of_interlocking_traps G rank k b hb pad mate T R hbb hb1 hb2 hbn hpn hpb hm hself
    hT_pad hT_disj hR_sub hR_good hR_low hlow hT_block
    (fun r _ _ a ha y hy hne hadj hle => Or.inl (hT_closed r a ha y hy hne hadj hle))
    hT_no_hijack μ

/-- Direct `GraphBound` corollary of the multi-trap obstruction lemma. -/
theorem not_graphBound_of_traps {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (k : ℕ)
    (b : Fin 3 → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (T R : Fin 3 → Finset α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) (b (r + 2)))
    (hb2 : ∀ r, p.rank (b r) (b (r + 2)) + k ≤ p.rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpn : ∀ x y, pad x → G.Adj x y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ p.rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < p.rank x x)
    (hT_pad : ∀ r, ∀ a ∈ T r, pad a)
    (hT_disj : ∀ r s, r ≠ s → Disjoint (T r) (T s))
    (hT_disj_mate : ∀ r s, ∀ a ∈ T r, mate a ∉ T s)
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ p.rank w (b r) ≤ k)
    (hR_low : ∀ r, ∀ w ∈ R r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → p.rank x y ≤ k →
      (pad y ∧ k < p.rank y x) ∨ (∃ r : Fin 3, y = b r ∧ x ∈ R r))
    (hT_block : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r,
      G.Adj (b r) a ∧ p.rank (b r) a + k ≤ p.rank (b r) w ∧ p.rank a (b r) + k ≤ p.rank a a)
    (hT_closed : ∀ r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → p.rank y a ≤ k →
      mate y ∈ T r)
    (hT_no_hijack : ∀ r, ∀ a ∈ T r, G.Adj (b (r + 1)) a →
      p.rank (b (r + 1)) (b (r + 2)) + k ≤ p.rank (b (r + 1)) a) :
    ¬ GraphBound G k := by
  intro hgb
  obtain ⟨μ, hμ⟩ := hgb p
  exact not_isKStable_of_traps G p.rank k b hb pad mate T R hbb hb1 hb2 hbn hpn hpb hm hself
    hT_pad hT_disj hT_disj_mate hR_sub hR_good hR_low hlow hT_block hT_closed hT_no_hijack μ hμ

/-- Exact threshold equality for any graph of maximum degree at most `2 * k` admitting a
multi-trap obstruction profile of parameter `k`. -/
theorem graphThreshold_eq_of_traps {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ 2 * k) (hnb : ¬ GraphBound G k) :
    graphThreshold G = k + 1 := by
  apply le_antisymm
  · refine graphThreshold_le (by omega) fun p => ?_
    refine exists_isKStable_of_rank_self_le G p.rank (k + 1) p.rank_pos fun i => ?_
    have h1 := p.rank_self i
    have h2 := hdeg i
    omega
  · by_contra hlt
    obtain ⟨_, hbound⟩ := graphThreshold_spec G
    exact hnb (hbound.of_le (by omega))

end Roommates


