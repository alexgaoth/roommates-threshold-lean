import RoommatesGraph.MaxDegBound
import RoommatesGraph.Bipartite
import RoommatesGraph.Card
import RoommatesGraph.CompleteLower
import RoommatesGraph.Mono
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Matching-number bounds and high-degree + residual-matching stability threshold (Theorem 46)

This file develops matching-number bounds for the `k`-stability threshold `K(G) = graphThreshold G`
with **no maximum-degree cap** and **no vertex-order cap**:

1. **Master High-Degree + Residual-Matching Bound** (`graphBound_of_highDeg_residualMatching_le_add_one`):
   For every `k ≥ 1`, every finite simple graph `G`, and every subset `X ⊆ V` containing all
   vertices of degree `≥ 2 * k`, if `|X| + ν(G - X) ≤ k + 1`, then `K(G) ≤ k`.
2. **Tutte–Berge Formula** (`exists_tutteBerge_barrier`, `matchingNumber_le_barrier`):
   Derived directly from Mathlib's `SimpleGraph.tutte`: for every finite simple graph `G`,
   `ν(G) = min_{X ⊆ V} (|X| + ∑_{C ∈ comp(G - X)} ⌊|C| / 2⌋)`.
3. **Complete Exact Matching-Number Extremal Theorem** (`graphThreshold_le_matchingNumber`,
   `graphThreshold_le_of_matchingNumber`, `exists_matchingNumber_graphThreshold_eq`):
   For every `m : ℕ`,
   `max { K(G) : ν(G) ≤ m } = if m ≤ 2 then m + 1 else m` (`1, 2, 3, 3, 4, 5, ...`),
   attained universally by `K_{2m + 1}` for every `m ≥ 0`.
4. **Exact Small-Matching-Number Characterizations**:
   * `ν(G) = 0 ⇒ K(G) = 1`,
   * `ν(G) ≤ 1 ⇒ (K(G) = 2 ↔ ¬ G.CliqueFree 3)` (and `K(G) = 1` for every connected `G` with `|V| ≥ 4`),
   * `ν(G) ≤ 2 ⇒ (K(G) = 3 ↔ ¬ G.CliqueFree 5)` (and `K(G) ≤ 2` for every connected `G` with `|V| ≥ 6`).
-/

namespace Roommates

section MatchingNumberDef

open Classical in
/-- The number of matched pairs (edges) in a matching `μ`. -/
noncomputable def Matching.edgeCount {α : Type*} [Fintype α] (μ : Matching α) : ℕ := by
  classical
  exact (Finset.univ.filter fun x ↦ μ.val x ≠ x).card / 2

/-- Any finite set closed under a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_invol_no_fixed {α : Type*} [DecidableEq α] (f : α → α)
    (hinv : ∀ x, f (f x) = x) :
    ∀ (s : Finset α), (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f x ≠ x) → Even s.card := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hclosed hnofix
    by_cases hne : s.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hfa : f a ∈ s := hclosed a ha
      have hne_a : f a ≠ a := hnofix a ha
      let s' : Finset α := (s.erase a).erase (f a)
      have hs'_sub : s' ⊂ s := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨a, ha, fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl⟩
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hcard_s : s.card = s'.card + 2 := by
        have hmem1 : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
        have h1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        have h2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hmem1
        omega
      have hs'_closed : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed x hx2.2⟩⟩
        · intro h; apply hx2.1; rw [← hinv x, h, hinv a]
        · intro h; apply hx1.1; rw [← hinv x, h]
      have hs'_nofix : ∀ x ∈ s', f x ≠ x := fun x hx ↦
        hnofix x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx))
      obtain ⟨m, hm⟩ := ih s' hs'_sub hs'_closed hs'_nofix
      exact ⟨m + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨0, rfl⟩

/-- Twice `μ.edgeCount` equals the number of matched vertices of `μ`. -/
theorem Matching.two_mul_edgeCount {α : Type*} [Fintype α] [DecidableEq α] (μ : Matching α) :
    2 * μ.edgeCount = (Finset.univ.filter fun x ↦ μ.val x ≠ x).card := by
  have heven : Even (Finset.univ.filter fun x ↦ μ.val x ≠ x).card := by
    refine even_card_of_invol_no_fixed μ.val μ.2 _ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, fun h ↦ hx.2 ?_⟩
      rw [μ.2 x] at h
      exact h.symm
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  rcases heven with ⟨m, hm⟩
  unfold Matching.edgeCount
  have h0 : 2 * ((Finset.univ.filter fun x ↦ μ.val x ≠ x).card / 2) =
      (Finset.univ.filter fun x ↦ μ.val x ≠ x).card := by omega
  convert h0 using 3
  congr 1; ext x; simp

/-- The matching number `ν(G)`: the maximum number of edges in an acceptable matching of `G`. -/
noncomputable def matchingNumber {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Matching α)).filter (IsAcceptable G)).sup Matching.edgeCount

theorem edgeCount_le_matchingNumber {α : Type*} [Fintype α]
    {G : SimpleGraph α} {μ : Matching α} (hacc : IsAcceptable G μ) :
    μ.edgeCount ≤ matchingNumber G := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Matching.edgeCount)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hacc⟩)

theorem exists_acceptable_edgeCount_eq_matchingNumber {α : Type*} [Fintype α]
    (G : SimpleGraph α) :
    ∃ μ : Matching α, IsAcceptable G μ ∧ μ.edgeCount = matchingNumber G := by
  classical
  have hne : ((Finset.univ : Finset (Matching α)).filter (IsAcceptable G)).Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAcceptable_emptyMatching G⟩⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ :=
    Finset.exists_mem_eq_sup _ hne Matching.edgeCount
  exact ⟨μ, (Finset.mem_filter.mp hμ_mem).2, hμ_eq.symm⟩

theorem matchingNumber_le_iff {α : Type*} [Fintype α]
    {G : SimpleGraph α} {m : ℕ} :
    matchingNumber G ≤ m ↔ ∀ μ : Matching α, IsAcceptable G μ → μ.edgeCount ≤ m := by
  constructor
  · intro h μ hacc
    exact (edgeCount_le_matchingNumber hacc).trans h
  · intro h
    obtain ⟨μ, hacc, heq⟩ := exists_acceptable_edgeCount_eq_matchingNumber G
    rw [← heq]
    exact h μ hacc

theorem matchingNumber_mono {α : Type*} [Fintype α] {G H : SimpleGraph α} (hGH : G ≤ H) :
    matchingNumber G ≤ matchingNumber H := by
  classical
  rw [matchingNumber_le_iff]
  intro μ hacc
  exact edgeCount_le_matchingNumber fun x ↦ (hacc x).imp_right (fun hadj ↦ hGH hadj)

theorem matchingNumber_le_half_card {α : Type*} [Fintype α] (G : SimpleGraph α) :
    matchingNumber G ≤ Fintype.card α / 2 := by
  classical
  obtain ⟨μ, _, heq⟩ := exists_acceptable_edgeCount_eq_matchingNumber G
  have h2 := μ.two_mul_edgeCount
  have hle : (Finset.univ.filter fun x ↦ μ.val x ≠ x).card ≤ Fintype.card α := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  omega

/-- The matching number of the complete graph `K_n` is `⌊n / 2⌋`. -/
theorem matchingNumber_top (n : ℕ) :
    matchingNumber (⊤ : SimpleGraph (Fin n)) = n / 2 := by
  apply le_antisymm
  · have h := matchingNumber_le_half_card (⊤ : SimpleGraph (Fin n))
    rwa [Fintype.card_fin] at h
  · let f : Fin n → Fin n := fun i ↦
      if h : i.val % 2 = 0 ∧ i.val + 1 < n then ⟨i.val + 1, h.2⟩
      else if h2 : i.val % 2 = 1 then ⟨i.val - 1, by omega⟩
      else i
    have hinv : Function.Involutive f := by
      intro i
      dsimp only [f]
      by_cases h1 : i.val % 2 = 0 ∧ i.val + 1 < n
      · rw [dif_pos h1]
        have h1' : ¬ ((i.val + 1) % 2 = 0 ∧ (i.val + 1) + 1 < n) := by omega
        have h2' : (i.val + 1) % 2 = 1 := by omega
        rw [dif_neg h1', dif_pos h2']
        apply Fin.ext; dsimp only; omega
      · rw [dif_neg h1]
        by_cases h2 : i.val % 2 = 1
        · rw [dif_pos h2]
          have h1' : (i.val - 1) % 2 = 0 ∧ (i.val - 1) + 1 < n := by omega
          rw [dif_pos h1']
          apply Fin.ext; dsimp only; omega
        · rw [dif_neg h2, dif_neg h1, dif_neg h2]
    let μ : Matching (Fin n) := ⟨hinv.toPerm f, hinv⟩
    have hacc : IsAcceptable (⊤ : SimpleGraph (Fin n)) μ := by
      intro i
      by_cases hfix : μ.val i = i
      · exact Or.inl hfix
      · exact Or.inr ((SimpleGraph.top_adj i (μ.val i)).2 (Ne.symm hfix))
    have hcard_ge : 2 * (n / 2) ≤ (Finset.univ.filter fun x : Fin n ↦ μ.val x ≠ x).card := by
      have hsub : (Finset.univ.filter fun x : Fin n ↦ x.val < 2 * (n / 2)) ⊆
          (Finset.univ.filter fun x : Fin n ↦ μ.val x ≠ x) := by
        intro i hi
        have hilt : i.val < 2 * (n / 2) := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        show f i ≠ i
        dsimp only [f]
        by_cases h1 : i.val % 2 = 0
        · have h1' : i.val % 2 = 0 ∧ i.val + 1 < n := ⟨h1, by omega⟩
          rw [dif_pos h1']
          intro heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        · have h2 : i.val % 2 = 1 := by omega
          have h1' : ¬ (i.val % 2 = 0 ∧ i.val + 1 < n) := by omega
          rw [dif_neg h1', dif_pos h2]
          intro heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
      have hcard_lt : (Finset.univ.filter fun x : Fin n ↦ x.val < 2 * (n / 2)).card =
          2 * (n / 2) := by
        refine Finset.card_eq_of_bijective (fun k hk ↦ ⟨k, by omega⟩) ?_ ?_ ?_
        · intro i hi
          exact ⟨i.val, (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩
        · intro k hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        · intro a b _ _ h
          exact congrArg Fin.val h
      exact hcard_lt ▸ Finset.card_le_card hsub
    have h2 := μ.two_mul_edgeCount
    have hle := edgeCount_le_matchingNumber hacc
    omega

/-- The matching number is at most the size of any vertex cover. -/
theorem matchingNumber_le_of_vertexCover {α : Type*} [Fintype α] {G : SimpleGraph α}
    (S : Finset α) (hvc : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    matchingNumber G ≤ S.card := by
  classical
  rw [matchingNumber_le_iff]
  intro μ hacc
  set M := Finset.univ.filter fun x ↦ μ.val x ≠ x
  have hpart : M.card = (M.filter fun x ↦ x ∈ S).card + (M.filter fun x ↦ x ∉ S).card :=
    (Finset.filter_card_add_filter_neg_card_eq_card _).symm
  have h1 : (M.filter fun x ↦ x ∈ S).card ≤ S.card :=
    Finset.card_le_card (fun x hx ↦ (Finset.mem_filter.mp hx).2)
  have h2 : (M.filter fun x ↦ x ∉ S).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn μ.val ?_ ?_
    · intro x hx
      have hxM := (Finset.mem_filter.mp hx).1
      have hxS := (Finset.mem_filter.mp hx).2
      have hne : μ.val x ≠ x := (Finset.mem_filter.mp hxM).2
      have hadj : G.Adj x (μ.val x) := (hacc x).resolve_left hne
      exact (hvc x (μ.val x) hadj).resolve_left hxS
    · intro a _ b _ hab
      exact μ.val.injective hab
  have htwo : 2 * μ.edgeCount = M.card := μ.two_mul_edgeCount
  omega

/-- A graph has matching number `0` if and only if it has no edges. -/
theorem matchingNumber_eq_zero_iff {α : Type*} [Fintype α] (G : SimpleGraph α) :
    matchingNumber G = 0 ↔ ∀ u v, ¬ G.Adj u v := by
  classical
  constructor
  · intro h0 u v huv
    let μ : Matching α := ⟨Equiv.swap u v, fun x ↦ Equiv.swap_apply_self u v x⟩
    have hacc : IsAcceptable G μ := by
      intro x
      by_cases hxu : x = u
      · subst hxu; right; simpa [μ] using huv
      · by_cases hxv : x = v
        · subst hxv; right; simpa [μ] using huv.symm
        · left; exact Equiv.swap_apply_of_ne_of_ne hxu hxv
    have hne : u ≠ v := G.ne_of_adj huv
    have hmem : u ∈ Finset.univ.filter (fun x ↦ μ.val x ≠ x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [μ] using hne.symm⟩
    have hpos : 0 < (Finset.univ.filter fun x ↦ μ.val x ≠ x).card := Finset.card_pos.mpr ⟨u, hmem⟩
    have h2 := μ.two_mul_edgeCount
    have hle := edgeCount_le_matchingNumber hacc
    omega
  · intro hno
    apply Nat.le_zero.mp
    rw [matchingNumber_le_iff]
    intro μ hacc
    have hemp : (Finset.univ.filter fun x ↦ μ.val x ≠ x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      rcases hacc x with hfix | hadj
      · exact hfix
      · exact (hno x (μ.val x) hadj).elim
    have h2 := μ.two_mul_edgeCount
    rw [hemp] at h2
    simp only [Finset.card_empty] at h2
    omega

end MatchingNumberDef

/-! ### Section 2: Master High-Degree + Residual-Matching Bound -/

section HighDegResidualMatching

variable {α : Type*} [Fintype α]

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `B ≤ G`, preserving strict preferences on
`B`-neighbours. -/
private def restrictProfileMN {G B : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel B.Adj]
    (hBG : B ≤ G) (p : GraphProfile G) : GraphProfile B where
  rank i j :=
    if B.Adj i j then
      ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i j).card
    else
      B.degree i + 1
  rank_pos i j h := by
    rw [if_pos h]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset B i j).mpr h, le_rfl⟩⟩
  rank_le i j h := by
    rw [if_pos h, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rank_inj i j₁ j₂ h₁ h₂ heq := by
    rw [if_pos h₁, if_pos h₂] at heq
    have hlt : ∀ a b, B.Adj i a → B.Adj i b → p.rank i a < p.rank i b →
        ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i a).card <
        ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i b).card := by
      intro a b ha hb hab
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
        intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
      · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt hab)⟩
    rcases lt_trichotomy (p.rank i j₁) (p.rank i j₂) with hlt12 | hEq | hgt12
    · exact absurd heq (ne_of_lt (hlt j₁ j₂ h₁ h₂ hlt12))
    · exact p.rank_inj i j₁ j₂ (hBG h₁) (hBG h₂) hEq
    · exact absurd heq.symm (ne_of_lt (hlt j₂ j₁ h₂ h₁ hgt12))
  rank_self i := by
    rw [if_neg (B.loopless i)]

open Classical in
private lemma restrictProfileMN_rank_lt {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfileMN hBG p).rank i a < (restrictProfileMN hBG p).rank i b := by
  show (if B.Adj i a then _ else _) < (if B.Adj i b then _ else _)
  rw [if_pos ha, if_pos hb]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
    intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
  · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt hlt)⟩

/-- If `ν` is `1`-stable on `B ≤ G` under `restrictProfileMN hBG p`, then for every `B`-edge
`(x, y)` with `p.rank x y < p.rank x (ν.val x)`, `y` is matched in `ν` (`ν.val y ≠ y`) and
`p.rank y (ν.val y) ≤ p.rank y x`. -/
private lemma oneStable_partner_of_prefers_MN {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G)
    {ν : Matching α} (hν_acc : IsAcceptable B ν)
    (hν_stab : IsKStable B (restrictProfileMN hBG p).rank 1 ν)
    {x y : α} (hBxy : B.Adj x y) (hpref : p.rank x y < p.rank x (ν.val x)) :
    ν.val y ≠ y ∧ p.rank y (ν.val y) ≤ p.rank y x := by
  have hne : ν.val x ≠ y := fun h ↦ by rw [h] at hpref; omega
  have h1x : (restrictProfileMN hBG p).rank x y + 1 ≤
      (restrictProfileMN hBG p).rank x (ν.val x) := by
    by_cases hfx : ν.val x = x
    · rw [hfx, (restrictProfileMN hBG p).rank_self]
      have := (restrictProfileMN hBG p).rank_le x y hBxy; omega
    · have hlt := restrictProfileMN_rank_lt hBG p hBxy ((hν_acc x).resolve_left hfx) hpref
      omega
  have hny : ν.val y ≠ y := by
    intro hfy
    apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
    rw [hfy, (restrictProfileMN hBG p).rank_self]
    have := (restrictProfileMN hBG p).rank_le y x hBxy.symm; omega
  refine ⟨hny, ?_⟩
  by_contra hgt
  push_neg at hgt
  apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
  have hlt := restrictProfileMN_rank_lt hBG p hBxy.symm ((hν_acc y).resolve_left hny) hgt
  omega

/-- For any acceptable matching `μ` and any vertex `s`, `p.rank s (μ.val s)` is at most
`1 + |{x ∈ N_G(s) | p.rank s x < p.rank s (μ.val s)}|`. -/
private lemma rank_le_card_better_add_one_MN [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ : Matching α} (hacc : IsAcceptable G μ) (s : α) :
    p.rank s (μ.val s) ≤
      ((G.neighborFinset s).filter fun x ↦ p.rank s x < p.rank s (μ.val s)).card + 1 := by
  rcases hacc s with hfix | hadj
  · rw [hfix, p.rank_self]
    have heq : (G.neighborFinset s).filter (fun x ↦ p.rank s x < G.degree s + 1) =
        G.neighborFinset s := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      have := p.rank_le s x ((SimpleGraph.mem_neighborFinset G s x).mp hx)
      omega
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
  · set r := p.rank s (μ.val s)
    have hr_pos : 1 ≤ r := p.rank_pos s (μ.val s) hadj
    have hr_le : r ≤ G.degree s := p.rank_le s (μ.val s) hadj
    have himg_eq : (G.neighborFinset s).image (p.rank s) = Finset.Icc 1 (G.degree s) := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        have hxadj := (SimpleGraph.mem_neighborFinset G s x).mp hx
        exact Finset.mem_Icc.mpr ⟨p.rank_pos s x hxadj, p.rank_le s x hxadj⟩
      · rw [Finset.card_image_of_injOn]
        · rw [SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]; omega
        · intro x hx y hy hxy
          exact p.rank_inj s x y ((SimpleGraph.mem_neighborFinset G s x).mp hx)
            ((SimpleGraph.mem_neighborFinset G s y).mp hy) hxy
    have hsub : Finset.Ico 1 r ⊆
        ((G.neighborFinset s).filter fun x ↦ p.rank s x < r).image (p.rank s) := by
      intro t ht
      have ⟨ht1, htr⟩ := Finset.mem_Ico.mp ht
      have ht_mem : t ∈ (G.neighborFinset s).image (p.rank s) := by
        rw [himg_eq]; exact Finset.mem_Icc.mpr ⟨ht1, by omega⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht_mem
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, htr⟩, rfl⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Ico] at hcard
    omega

/-- Existence of a maximal mutual-top-`k` matching on the full graph `G`. -/
private lemma exists_max_mutual_top_k {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) :
    ∃ ν : Matching α,
      IsAcceptable G ν ∧
      (∀ x, ν.val x ≠ x → p.rank x (ν.val x) ≤ k) ∧
      (∀ u v, ν.val u = u → ν.val v = v → G.Adj u v →
        ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k)) := by
  classical
  let isGood (ν : Matching α) : Prop :=
    IsAcceptable G ν ∧ ∀ x, ν.val x ≠ x → p.rank x (ν.val x) ≤ k
  let goods : Finset (Matching α) := Finset.univ.filter isGood
  have hne : goods.Nonempty := ⟨emptyMatching α, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨ν, hν_mem, hν_max⟩ :=
    Finset.exists_max_image goods (fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card) hne
  obtain ⟨hacc, hgood⟩ := (Finset.mem_filter.mp hν_mem).2
  refine ⟨ν, hacc, hgood, fun u v hfu hfv huv ⟨hruv, hrvu⟩ ↦ ?_⟩
  let e : Matching α := ⟨Equiv.swap u v, fun x ↦ Equiv.swap_apply_self u v x⟩
  have hdisj : ∀ x, e.val x ≠ x → ν.val x = x := by
    intro x hx
    by_cases hxu : x = u
    · exact hxu ▸ hfu
    · by_cases hxv : x = v
      · exact hxv ▸ hfv
      · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxv) hx
  have he_acc : IsAcceptable G e := by
    intro x
    by_cases hxu : x = u
    · subst hxu; right; simpa [e] using huv
    · by_cases hxv : x = v
      · subst hxv; right; simpa [e] using huv.symm
      · left; exact Equiv.swap_apply_of_ne_of_ne hxu hxv
  let ν' := unionDisjoint ν e hdisj
  have hgood' : isGood ν' := by
    refine ⟨isAcceptable_unionDisjoint hdisj hacc he_acc, fun x hx ↦ ?_⟩
    by_cases hfx : ν.val x = x
    · rw [unionDisjoint_apply_of_fixed hdisj hfx] at hx ⊢
      by_cases hxu : x = u
      · subst hxu; simpa [e] using hruv
      · by_cases hxv : x = v
        · subst hxv; simpa [e] using hrvu
        · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxv) hx
    · rw [unionDisjoint_apply_of_moved hdisj hfx]
      exact hgood x hfx
  have hle := hν_max ν' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)
  have hss : (Finset.univ.filter fun x ↦ ν.val x ≠ x) ⊂
      (Finset.univ.filter fun x ↦ ν'.val x ≠ x) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [unionDisjoint_apply_of_fixed hdisj hfu]
        simpa [e] using (G.ne_of_adj huv).symm
      · simp [hfu]
    · intro x hx
      have hfx : ν.val x ≠ x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [unionDisjoint_apply_of_moved hdisj hfx]; exact hfx⟩
  exact absurd (Finset.card_lt_card hss) (not_lt.mpr hle)

/-- Counting lemma for `ν₀` relative to a vertex set `X`:
`|V(ν₀)| + 2 * |X \ V(ν₀)| ≤ 2 * (|X| + ν(G - X))`. -/
private lemma card_support_add_two_mul_unmatched_le [DecidableEq α]
    {G : SimpleGraph α} (X : Finset α) {ν₀ : Matching α} (hacc : IsAcceptable G ν₀) :
    (Finset.univ.filter fun x ↦ ν₀.val x ≠ x).card +
      2 * (X.filter fun x ↦ ν₀.val x = x).card ≤
      2 * (X.card + matchingNumber (G.induce {v : α | v ∉ X})) := by
  classical
  set M := Finset.univ.filter fun x ↦ ν₀.val x ≠ x
  set MX := M.filter fun x ↦ x ∈ X
  set MR := M.filter fun x ↦ x ∉ X
  set MRX := MR.filter fun x ↦ ν₀.val x ∈ X
  set MRR := MR.filter fun x ↦ ν₀.val x ∉ X
  set T := X.filter fun x ↦ ν₀.val x = x
  have hM_part : M.card = MX.card + MR.card :=
    (Finset.filter_card_add_filter_neg_card_eq_card _).symm
  have hMR_part : MR.card = MRX.card + MRR.card :=
    (Finset.filter_card_add_filter_neg_card_eq_card _).symm
  have hX_part : X.card = MX.card + T.card := by
    have hMX_eq : MX = X.filter fun x ↦ ¬ (ν₀.val x = x) := by
      ext x; simp [MX, M, and_comm]
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := X) (fun x ↦ ν₀.val x = x)
    change T.card + (X.filter fun x ↦ ¬ (ν₀.val x = x)).card = X.card at h
    rw [← hMX_eq] at h
    omega
  have hMRX_le : MRX.card ≤ MX.card := by
    refine Finset.card_le_card_of_injOn ν₀.val ?_ ?_
    · intro x hx
      have hxMR := (Finset.mem_filter.mp hx).1
      have hνxX := (Finset.mem_filter.mp hx).2
      have hxM := (Finset.mem_filter.mp hxMR).1
      have hne : ν₀.val x ≠ x := (Finset.mem_filter.mp hxM).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hνxX⟩
      intro hfix; rw [ν₀.2 x] at hfix; exact hne hfix.symm
    · intro a _ b _ hab
      exact ν₀.val.injective hab
  -- Restrict `ν₀` to `MRR` as an acceptable matching on `G.induce {v | v ∉ X}`.
  have hMRR_le : MRR.card ≤ 2 * matchingNumber (G.induce {v : α | v ∉ X}) := by
    let f : {v : α // v ∉ X} → {v : α // v ∉ X} := fun v ↦
      if h : ν₀.val v.val ∉ X then ⟨ν₀.val v.val, h⟩ else v
    have hinv : Function.Involutive f := by
      intro v
      dsimp only [f]
      by_cases h : ν₀.val v.val ∉ X
      · rw [dif_pos h]
        have h2 : ν₀.val (ν₀.val v.val) ∉ X := by rw [ν₀.2 v.val]; exact v.property
        rw [dif_pos h2]
        exact Subtype.ext (ν₀.2 v.val)
      · rw [dif_neg h, dif_neg h]
    let μR : Matching {v : α // v ∉ X} := ⟨hinv.toPerm f, hinv⟩
    have hμR_acc : IsAcceptable (G.induce {v : α | v ∉ X}) μR := by
      intro v
      show f v = v ∨ G.Adj v.val (f v).val
      dsimp only [f]
      by_cases h : ν₀.val v.val ∉ X
      · rw [dif_pos h]
        rcases hacc v.val with hfix | hadj
        · left; exact Subtype.ext hfix
        · right; exact hadj
      · left; rw [dif_neg h]
    have hcard_le : MRR.card ≤
        (Finset.univ.filter fun v : {v : α // v ∉ X} ↦ μR.val v ≠ v).card := by
      let Sβ : Finset {v : α // v ∉ X} := Finset.univ.filter fun v ↦ μR.val v ≠ v
      have hsub : MRR ⊆ Sβ.image Subtype.val := by
        intro x hx
        have hxMR := (Finset.mem_filter.mp hx).1
        have hνx := (Finset.mem_filter.mp hx).2
        have hxM := (Finset.mem_filter.mp hxMR).1
        have hxX := (Finset.mem_filter.mp hxMR).2
        have hne : ν₀.val x ≠ x := (Finset.mem_filter.mp hxM).2
        refine Finset.mem_image.mpr ⟨⟨x, hxX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        show f ⟨x, hxX⟩ ≠ ⟨x, hxX⟩
        dsimp only [f]
        rw [dif_pos hνx]
        intro h
        exact hne (congrArg Subtype.val h)
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 := μR.two_mul_edgeCount
    have hle : μR.edgeCount ≤ matchingNumber (G.induce {v : α | v ∉ X}) :=
      edgeCount_le_matchingNumber hμR_acc
    omega
  omega

/-- Given a maximal mutual-top-`k` matching `ν₀` on `G`, a set `X`, a subset `T' ⊆ T = X \ V(ν₀)`
with complement `P = T \ T'`, and a matching `μ` agreeing with `ν₀` on `V(ν₀)`, matching `P` into `P`,
and agreeing on `T' ∪ R` with a `1`-stable matching `μ_B` of `G[T', R]`, every `u ∈ T'` has rank at
most `2 * (|X| + ν(G - X)) - |P| - 1`. -/
private lemma rank_bound_on_T'_MN [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (X T' : Finset α)
    {ν₀ μ_B μ : Matching α}
    (hν₀_acc : IsAcceptable G ν₀)
    (hT'_sub : T' ⊆ X.filter fun x ↦ ν₀.val x = x)
    (hμ_acc : IsAcceptable G μ)
    (hμ_on_T' : ∀ u ∈ T', μ.val u = μ_B.val u)
    (hB_stab : ∀ u ∈ T', ∀ r, r ∉ X → ν₀.val r = r → G.Adj u r →
      p.rank u r < p.rank u (μ_B.val u) →
      μ_B.val r ∈ T' ∧ μ_B.val r ≠ u) :
    ∀ u ∈ T',
      p.rank u (μ.val u) + ((X.filter fun x ↦ ν₀.val x = x) \ T').card + 1 ≤
        2 * (X.card + matchingNumber (G.induce {v : α | v ∉ X})) := by
  intro u hu
  set M := Finset.univ.filter fun x ↦ ν₀.val x ≠ x
  set T := X.filter fun x ↦ ν₀.val x = x
  set P := T \ T'
  set R := Finset.univ.filter fun x ↦ x ∉ X ∧ ν₀.val x = x
  set A := (G.neighborFinset u).filter fun w ↦ p.rank u w < p.rank u (μ.val u)
  have hrank : p.rank u (μ.val u) ≤ A.card + 1 := rank_le_card_better_add_one_MN p hμ_acc u
  have hA_sub : A ⊆ M ∪ P ∪ (T'.erase u) ∪ (A ∩ R) := by
    intro w hw
    have hwN : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_filter.mp hw).1
    have hwu : w ≠ u := (G.ne_of_adj hwN).symm
    by_cases hM : ν₀.val w ≠ w
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)))
    · push_neg at hM
      by_cases hwX : w ∈ X
      · have hwT : w ∈ T := Finset.mem_filter.mpr ⟨hwX, hM⟩
        by_cases hwT' : w ∈ T'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hwu, hwT'⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hwT, hwT'⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX, hM⟩⟩)
  have hAR_le : (A ∩ R).card ≤ (T'.erase u).card := by
    refine Finset.card_le_card_of_injOn μ_B.val ?_ ?_
    · intro w hw
      have hwA := (Finset.mem_inter.mp hw).1
      have hwR := (Finset.mem_inter.mp hw).2
      have hG := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_filter.mp hwA).1
      have hlt : p.rank u w < p.rank u (μ_B.val u) := by
        rw [← hμ_on_T' u hu]; exact (Finset.mem_filter.mp hwA).2
      have ⟨hwX, hwf⟩ := (Finset.mem_filter.mp hwR).2
      have ⟨hmem, hne⟩ := hB_stab u hu w hwX hwf hG hlt
      exact Finset.mem_erase.mpr ⟨hne, hmem⟩
    · intro a _ b _ hab
      exact μ_B.val.injective hab
  have hA_card : A.card ≤ M.card + P.card + (T'.erase u).card + (A ∩ R).card := by
    calc A.card ≤ (M ∪ P ∪ T'.erase u ∪ (A ∩ R)).card := Finset.card_le_card hA_sub
      _ ≤ (M ∪ P ∪ T'.erase u).card + (A ∩ R).card := Finset.card_union_le _ _
      _ ≤ (M ∪ P).card + (T'.erase u).card + (A ∩ R).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ M.card + P.card + (T'.erase u).card + (A ∩ R).card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hT'_erase : (T'.erase u).card + 1 = T'.card := Finset.card_erase_add_one hu
  have hTP : T'.card + P.card = T.card := by
    have h : P.card + T'.card = T.card := Finset.card_sdiff_add_card_eq_card hT'_sub
    omega
  have hcnt := card_support_add_two_mul_unmatched_le X hν₀_acc
  change M.card + 2 * T.card ≤ 2 * (X.card + matchingNumber (G.induce {v : α | v ∉ X})) at hcnt
  change p.rank u (μ.val u) + P.card + 1 ≤ _
  omega

/-- Construct a `1`-stable matching `μ_B` on the bipartite subgraph `G[T', R]` (edges of `G` with
one endpoint in `T'` and the other in `R`), where `T'` and `R` are disjoint. -/
private lemma exists_bipartite_oneStable_MN [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (T' R : Finset α) (hdisj : Disjoint T' R) :
    ∃ μ_B : Matching α,
      IsAcceptable G μ_B ∧
      (∀ x, μ_B.val x ≠ x → (x ∈ T' ∧ μ_B.val x ∈ R) ∨ (x ∈ R ∧ μ_B.val x ∈ T')) ∧
      (∀ u ∈ T', ∀ r ∈ R, G.Adj u r → p.rank u r < p.rank u (μ_B.val u) →
        μ_B.val r ∈ T' ∧ μ_B.val r ≠ u) ∧
      (∀ u ∈ T', ∀ r ∈ R, G.Adj u r →
        ¬ (p.rank u r < p.rank u (μ_B.val u) ∧ p.rank r u < p.rank r (μ_B.val r))) := by
  classical
  let B : SimpleGraph α :=
    { Adj := fun x y ↦ G.Adj x y ∧ ((x ∈ T' ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ T'))
      symm := fun _ _ ⟨h, htr⟩ ↦ ⟨h.symm, htr.symm.imp And.symm And.symm⟩
      loopless := fun x ⟨h, _⟩ ↦ G.loopless x h }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  let col : α → Bool := fun x ↦ decide (x ∈ T')
  have hcol : ∀ x y, B.Adj x y → col x ≠ col y := by
    intro x y ⟨_, htr⟩
    rcases htr with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hyT : y ∉ T' := Finset.disjoint_right.mp hdisj hy
      simp [col, hx, hyT]
    · have hxT : x ∉ T' := Finset.disjoint_right.mp hdisj hx
      simp [col, hxT, hy]
  obtain ⟨μ_B, hμB_acc, hμB_stab⟩ :=
    graphBound_one_of_bipartite (G := B) col hcol (restrictProfileMN hBG p)
  have hμB_accG : IsAcceptable G μ_B := fun x ↦ (hμB_acc x).imp_right fun h ↦ hBG h
  have hμB_sup : ∀ x, μ_B.val x ≠ x → (x ∈ T' ∧ μ_B.val x ∈ R) ∨ (x ∈ R ∧ μ_B.val x ∈ T') := by
    intro x hx
    exact ((hμB_acc x).resolve_left hx).2
  refine ⟨μ_B, hμB_accG, hμB_sup, ?_, ?_⟩
  · intro u hu r hr hG hlt
    have hBur : B.Adj u r := ⟨hG, Or.inl ⟨hu, hr⟩⟩
    obtain ⟨hnr, _⟩ := oneStable_partner_of_prefers_MN hBG p hμB_acc ⟨hμB_acc, hμB_stab⟩ hBur hlt
    have hmem : μ_B.val r ∈ T' := by
      rcases hμB_sup r hnr with ⟨hrT, _⟩ | ⟨_, hmT⟩
      · exact absurd hrT (Finset.disjoint_right.mp hdisj hr)
      · exact hmT
    refine ⟨hmem, fun heq ↦ ?_⟩
    have hru : μ_B.val u = r := by rw [← heq, μ_B.2 r]
    rw [hru] at hlt
    omega
  · intro u hu r hr hG ⟨hltu, hltr⟩
    have hBur : B.Adj u r := ⟨hG, Or.inl ⟨hu, hr⟩⟩
    obtain ⟨_, hle⟩ := oneStable_partner_of_prefers_MN hBG p hμB_acc ⟨hμB_acc, hμB_stab⟩ hBur hltu
    omega

open Classical in
/-- **Master High-Degree + Residual-Matching Bound:**
For every `k ≥ 1`, every finite simple graph `G`, and every vertex subset `X ⊆ V` containing all
vertices of degree `≥ 2 * k`, if `|X| + ν(G - X) ≤ k + 1`, then every strict profile on `G` admits
a `k`-stable matching (`GraphBound G k`). -/
theorem graphBound_of_highDeg_residualMatching_le_add_one
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (X : Finset α)
    (hdeg : ∀ v, v ∉ X → G.degree v ≤ 2 * k - 1)
    (hsum : X.card + matchingNumber (G.induce {v : α | v ∉ X}) ≤ k + 1) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨ν₀, hν₀_acc, hν₀_rk, hν₀_max⟩ := exists_max_mutual_top_k p k
  set T := X.filter fun x ↦ ν₀.val x = x
  set R := Finset.univ.filter fun x ↦ x ∉ X ∧ ν₀.val x = x
  have hTR_disj : Disjoint T R := by
    rw [Finset.disjoint_left]
    intro x hxT hxR
    exact (Finset.mem_filter.mp hxR).2.1 (Finset.mem_filter.mp hxT).1
  -- Helper: any vertex in `R` has rank at most `2 * k` under any acceptable matching.
  have hrank_R : ∀ (μ : Matching α), IsAcceptable G μ → ∀ v ∈ R, p.rank v (μ.val v) ≤ 2 * k := by
    intro μ hacc v hv
    have hvX : v ∉ X := (Finset.mem_filter.mp hv).2.1
    have hdv := hdeg v hvX
    rcases hacc v with hfix | hadj
    · rw [hfix, p.rank_self]; omega
    · have := p.rank_le v (μ.val v) hadj; omega
  -- Helper: no vertex matched by `ν₀` can participate in a `k`-blocking pair if `μ` agrees with `ν₀`.
  have hno_blk_ν₀ : ∀ (μ : Matching α), (∀ x, ν₀.val x ≠ x → μ.val x = ν₀.val x) →
      ∀ x y, ν₀.val x ≠ x → ¬ IsKBlockingPair G p.rank k μ x y := by
    intro μ hagree x y hxm ⟨hadj, _, hxgain, _⟩
    rw [hagree x hxm] at hxgain
    have h1 := p.rank_pos x y hadj
    have h2 := hν₀_rk x hxm
    omega
  -- Helper: if every `v` fixed by `ν₀` has rank `≤ 2 * k`, and `μ` agrees with `ν₀`, then `μ` is `k`-stable.
  have hstable_of_rank_le : ∀ (μ : Matching α), IsAcceptable G μ →
      (∀ x, ν₀.val x ≠ x → μ.val x = ν₀.val x) →
      (∀ x, ν₀.val x = x → p.rank x (μ.val x) ≤ 2 * k) →
      IsKStable G p.rank k μ := by
    intro μ hacc hagree hrk
    refine ⟨hacc, fun i j hb ↦ ?_⟩
    by_cases hi : ν₀.val i ≠ i
    · exact hno_blk_ν₀ μ hagree i j hi hb
    by_cases hj : ν₀.val j ≠ j
    · exact hno_blk_ν₀ μ hagree j i hj
        ⟨hb.1.symm, fun h ↦ hb.2.1 (by have := μ.2 j; rw [h] at this; exact this),
         hb.2.2.2, hb.2.2.1⟩
    push_neg at hi hj
    have hri := hrk i hi
    have hrj := hrk j hj
    have hb1 := hb.2.2.1
    have hb2 := hb.2.2.2
    exact hν₀_max i j hi hj hb.1 ⟨by omega, by omega⟩
  -- Step 1: Gale–Shapley `μ_B` on `G[T, R]`, combined with `ν₀`.
  obtain ⟨μ_B, hμB_acc, hμB_sup, hμB_part, hμB_noblock⟩ :=
    exists_bipartite_oneStable_MN p T R hTR_disj
  have hdisj1 : ∀ x, μ_B.val x ≠ x → ν₀.val x = x := by
    intro x hx
    rcases hμB_sup x hx with ⟨hxT, _⟩ | ⟨hxR, _⟩
    · exact (Finset.mem_filter.mp hxT).2
    · exact (Finset.mem_filter.mp hxR).2.2
  let μ₁ := unionDisjoint ν₀ μ_B hdisj1
  have hμ₁_acc : IsAcceptable G μ₁ := isAcceptable_unionDisjoint hdisj1 hν₀_acc hμB_acc
  have hμ₁_agree : ∀ x, ν₀.val x ≠ x → μ₁.val x = ν₀.val x :=
    fun x hx ↦ unionDisjoint_apply_of_moved hdisj1 hx
  have hμ₁_on_T : ∀ u ∈ T, μ₁.val u = μ_B.val u :=
    fun u hu ↦ unionDisjoint_apply_of_fixed hdisj1 (Finset.mem_filter.mp hu).2
  have hμ₁_on_R : ∀ r ∈ R, μ₁.val r = μ_B.val r :=
    fun r hr ↦ unionDisjoint_apply_of_fixed hdisj1 (Finset.mem_filter.mp hr).2.2
  -- If `μ₁` is already `k`-stable, we are done.
  by_cases hstab1 : IsKStable G p.rank k μ₁
  · exact ⟨μ₁, hstab1⟩
  -- Otherwise `μ₁` has a `k`-blocking pair `(u₁, u₂)`.
  have hex_blk : ∃ u₁ u₂, IsKBlockingPair G p.rank k μ₁ u₁ u₂ := by
    by_contra hno
    push_neg at hno
    exact hstab1 ⟨hμ₁_acc, hno⟩
  obtain ⟨u₁, u₂, hb⟩ := hex_blk
  -- Show `u₁ ∈ T` and `u₂ ∈ T`.
  have hu₁_fix : ν₀.val u₁ = u₁ := by
    by_contra hm; exact hno_blk_ν₀ μ₁ hμ₁_agree u₁ u₂ hm hb
  have hu₂_fix : ν₀.val u₂ = u₂ := by
    by_contra hm
    exact hno_blk_ν₀ μ₁ hμ₁_agree u₂ u₁ hm
      ⟨hb.1.symm, fun h ↦ hb.2.1 (by have := μ₁.2 u₂; rw [h] at this; exact this),
       hb.2.2.2, hb.2.2.1⟩
  have hu₁_T : u₁ ∈ T := by
    by_contra hu₁nT
    have hu₁R : u₁ ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun hX ↦ hu₁nT (Finset.mem_filter.mpr ⟨hX, hu₁_fix⟩), hu₁_fix⟩
    by_cases hu₂T : u₂ ∈ T
    · apply hμB_noblock u₂ hu₂T u₁ hu₁R hb.1.symm
      rw [← hμ₁_on_T u₂ hu₂T, ← hμ₁_on_R u₁ hu₁R]
      have hb1 := hb.2.2.1; have hb2 := hb.2.2.2
      exact ⟨by omega, by omega⟩
    · have hu₂R : u₂ ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hX ↦ hu₂T (Finset.mem_filter.mpr ⟨hX, hu₂_fix⟩), hu₂_fix⟩
      have h1 := hrank_R μ₁ hμ₁_acc u₁ hu₁R
      have h2 := hrank_R μ₁ hμ₁_acc u₂ hu₂R
      have hb1 := hb.2.2.1; have hb2 := hb.2.2.2
      exact hν₀_max u₁ u₂ hu₁_fix hu₂_fix hb.1 ⟨by omega, by omega⟩
  have hu₂_T : u₂ ∈ T := by
    by_contra hu₂nT
    have hu₂R : u₂ ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun hX ↦ hu₂nT (Finset.mem_filter.mpr ⟨hX, hu₂_fix⟩), hu₂_fix⟩
    apply hμB_noblock u₁ hu₁_T u₂ hu₂R hb.1
    rw [← hμ₁_on_T u₁ hu₁_T, ← hμ₁_on_R u₂ hu₂R]
    have hb1 := hb.2.2.1; have hb2 := hb.2.2.2
    exact ⟨by omega, by omega⟩
  -- Rank bound on `T` under `μ₁`: `p.rank u (μ₁ u) ≤ 2 * k + 1`.
  have hT_rk1 : ∀ u ∈ T, p.rank u (μ₁.val u) ≤ 2 * k + 1 := by
    intro u hu
    have h := rank_bound_on_T'_MN p X T hν₀_acc (Finset.Subset.refl T) hμ₁_acc hμ₁_on_T
      (fun w hw r hrX hrf hG hlt ↦
        hμB_part w hw r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrX, hrf⟩) hG hlt) u hu
    omega
  have hu₁_rk : p.rank u₁ u₂ ≤ 2 * k := by
    have := hT_rk1 u₁ hu₁_T; have := hb.2.2.1; omega
  have hu₂_rk : p.rank u₂ u₁ ≤ 2 * k := by
    have := hT_rk1 u₂ hu₂_T; have := hb.2.2.2; omega
  -- Step 2: remove `{u₁, u₂}` from `T`, match `(u₁, u₂)` directly, and run Gale–Shapley on `T' = T \ {u₁, u₂}` vs `R`.
  have hu₁₂_ne : u₁ ≠ u₂ := G.ne_of_adj hb.1
  let P : Finset α := {u₁, u₂}
  let T' : Finset α := T \ P
  have hT'_sub : T' ⊆ T := Finset.sdiff_subset
  have hP_sub : P ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hu₁_T
    · rw [Finset.mem_singleton.mp hx2]; exact hu₂_T
  have hP_card : (T \ T').card = 2 := by
    have hEq : T \ T' = P := by
      ext x
      simp only [T', Finset.mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨hxT, h⟩ ↦ h hxT, fun hxP ↦ ⟨hP_sub hxP, fun _ ↦ hxP⟩⟩
    rw [hEq]
    exact Finset.card_pair hu₁₂_ne
  obtain ⟨μ_B2, hμB2_acc, hμB2_sup, hμB2_part, _⟩ :=
    exists_bipartite_oneStable_MN p T' R (Finset.disjoint_of_subset_left hT'_sub hTR_disj)
  let e12 : Matching α := ⟨Equiv.swap u₁ u₂, fun x ↦ Equiv.swap_apply_self u₁ u₂ x⟩
  have he12_acc : IsAcceptable G e12 := by
    intro x
    by_cases h1 : x = u₁
    · subst h1; right; simpa [e12] using hb.1
    · by_cases h2 : x = u₂
      · subst h2; right; simpa [e12] using hb.1.symm
      · left; exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hdisj_e : ∀ x, e12.val x ≠ x → ν₀.val x = x := by
    intro x hx
    by_cases h1 : x = u₁
    · exact h1 ▸ hu₁_fix
    · by_cases h2 : x = u₂
      · exact h2 ▸ hu₂_fix
      · exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
  let ν₁ := unionDisjoint ν₀ e12 hdisj_e
  have hν₁_acc : IsAcceptable G ν₁ := isAcceptable_unionDisjoint hdisj_e hν₀_acc he12_acc
  have hdisj2 : ∀ x, μ_B2.val x ≠ x → ν₁.val x = x := by
    intro x hx
    have hfx_ν₀ : ν₀.val x = x := by
      rcases hμB2_sup x hx with ⟨hxT', _⟩ | ⟨hxR, _⟩
      · exact (Finset.mem_filter.mp (hT'_sub hxT')).2
      · exact (Finset.mem_filter.mp hxR).2.2
    have hxnP : x ∉ P := by
      rcases hμB2_sup x hx with ⟨hxT', _⟩ | ⟨hxR, _⟩
      · exact (Finset.mem_sdiff.mp hxT').2
      · intro hxP; exact Finset.disjoint_left.mp hTR_disj (hP_sub hxP) hxR
    have hne1 : x ≠ u₁ := fun h ↦ hxnP (by simp [P, h])
    have hne2 : x ≠ u₂ := fun h ↦ hxnP (by simp [P, h])
    rw [unionDisjoint_apply_of_fixed hdisj_e hfx_ν₀]
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  let μ₂ := unionDisjoint ν₁ μ_B2 hdisj2
  have hμ₂_acc : IsAcceptable G μ₂ := isAcceptable_unionDisjoint hdisj2 hν₁_acc hμB2_acc
  have hμ₂_agree : ∀ x, ν₀.val x ≠ x → μ₂.val x = ν₀.val x := by
    intro x hx
    have hν₁x : ν₁.val x = ν₀.val x := unionDisjoint_apply_of_moved hdisj_e hx
    rw [unionDisjoint_apply_of_moved hdisj2 (by rw [hν₁x]; exact hx), hν₁x]
  have hμ₂_u₁ : μ₂.val u₁ = u₂ := by
    have hν₁u₁ : ν₁.val u₁ = u₂ := by
      rw [unionDisjoint_apply_of_fixed hdisj_e hu₁_fix]; simp [e12]
    rw [unionDisjoint_apply_of_moved hdisj2 (by rw [hν₁u₁]; exact hu₁₂_ne.symm), hν₁u₁]
  have hμ₂_u₂ : μ₂.val u₂ = u₁ := by
    have hν₁u₂ : ν₁.val u₂ = u₁ := by
      rw [unionDisjoint_apply_of_fixed hdisj_e hu₂_fix]; simp [e12]
    rw [unionDisjoint_apply_of_moved hdisj2 (by rw [hν₁u₂]; exact hu₁₂_ne), hν₁u₂]
  have hμ₂_on_T' : ∀ u ∈ T', μ₂.val u = μ_B2.val u := by
    intro u hu
    have hfu : ν₀.val u = u := (Finset.mem_filter.mp (hT'_sub hu)).2
    have hunP : u ∉ P := (Finset.mem_sdiff.mp hu).2
    have hne1 : u ≠ u₁ := fun h ↦ hunP (by simp [P, h])
    have hne2 : u ≠ u₂ := fun h ↦ hunP (by simp [P, h])
    have hν₁u : ν₁.val u = u := by
      rw [unionDisjoint_apply_of_fixed hdisj_e hfu]
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    exact unionDisjoint_apply_of_fixed hdisj2 hν₁u
  refine ⟨μ₂, hstable_of_rank_le μ₂ hμ₂_acc hμ₂_agree ?_⟩
  intro x hfx
  by_cases hxX : x ∈ X
  · have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxX, hfx⟩
    by_cases h1 : x = u₁
    · subst h1; rw [hμ₂_u₁]; exact hu₁_rk
    · by_cases h2 : x = u₂
      · subst h2; rw [hμ₂_u₂]; exact hu₂_rk
      · have hxT' : x ∈ T' := Finset.mem_sdiff.mpr ⟨hxT, by simp [P, h1, h2]⟩
        have h := rank_bound_on_T'_MN p X T' hν₀_acc hT'_sub hμ₂_acc hμ₂_on_T'
          (fun w hw r hrX hrf hG hlt ↦
            hμB2_part w hw r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrX, hrf⟩) hG hlt) x hxT'
        change p.rank x (μ₂.val x) + (T \ T').card + 1 ≤ _ at h
        omega
  · exact hrank_R μ₂ hμ₂_acc x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX, hfx⟩)

open Classical in
/-- **Master High-Degree + Residual-Matching Threshold Bound:**
If `X` contains all vertices of degree `≥ 2 * k` (`k ≥ 1`) and `|X| + ν(G - X) ≤ k + 1`, then
`graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_highDeg_residualMatching
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (X : Finset α)
    (hdeg : ∀ v, v ∉ X → G.degree v ≤ 2 * k - 1)
    (hsum : X.card + matchingNumber (G.induce {v : α | v ∉ X}) ≤ k + 1) :
    graphThreshold G ≤ k :=
  graphThreshold_le (by omega) (graphBound_of_highDeg_residualMatching_le_add_one G hk X hdeg hsum)

open Classical in
/-- **Canonical High-Degree + Residual-Matching Bound:**
Let `H = {v : G.degree v ≥ 2 * k}` (`k ≥ 1`). If `|H| + ν(G - H) ≤ k + 1`, then
`graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_highDegVerts_residualMatching
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hsum : (Finset.univ.filter fun v ↦ 2 * k ≤ G.degree v).card +
      matchingNumber (G.induce {v : α | v ∉ Finset.univ.filter fun w ↦ 2 * k ≤ G.degree w}) ≤
      k + 1) :
    graphThreshold G ≤ k := by
  refine graphThreshold_le_of_highDeg_residualMatching G hk
    (Finset.univ.filter fun v ↦ 2 * k ≤ G.degree v) ?_ hsum
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
  omega

end HighDegResidualMatching

/-! ### Section 3: The Tutte–Berge Formula (via `SimpleGraph.tutte`) -/

section TutteBerge

variable {α : Type*} [Fintype α]

open Classical in
/-- Sum of component orders equals the total vertex count. -/
private lemma sum_ncard_connectedComponent_supp {β : Type*} [Fintype β] (H : SimpleGraph β) :
    ∑ C : H.ConnectedComponent, C.supp.ncard = Fintype.card β := by
  have h1 : (∑ C : H.ConnectedComponent,
      (Finset.univ.filter fun v : β ↦ H.connectedComponentMk v = C).card) =
      (Finset.univ : Finset β).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  rw [Finset.card_univ] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card']
  congr 1; ext v
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff]

open Classical in
/-- Sum of `2 * (|C| / 2)` plus the number of odd components equals the total vertex count. -/
private lemma two_mul_sum_half_add_oddComponents {β : Type*} [Fintype β] (H : SimpleGraph β) :
    2 * (∑ᶠ C : H.ConnectedComponent, C.supp.ncard / 2) + H.oddComponents.ncard =
      Fintype.card β := by
  rw [finsum_eq_sum_of_fintype]
  have hodd_eq : H.oddComponents.ncard =
      ∑ C : H.ConnectedComponent, if Odd C.supp.ncard then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', Finset.sum_boole, Nat.cast_id]
    congr 1; ext C
    simp [SimpleGraph.oddComponents]
  rw [hodd_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← sum_ncard_connectedComponent_supp H]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases h : Odd C.supp.ncard
  · rw [if_pos h]
    rcases h with ⟨m, hm⟩
    omega
  · rw [if_neg h]
    have heven : Even C.supp.ncard := Nat.not_odd_iff_even.mp h
    rcases heven with ⟨m, hm⟩
    omega

open Classical in
/-- Easy side of the Tutte–Berge formula: for every barrier `X : Finset α`,
`matchingNumber G ≤ |X| + ∑_{C ∈ comp(G - X)} ⌊|C| / 2⌋`. -/
theorem matchingNumber_le_barrier (G : SimpleGraph α) (X : Finset α) :
    matchingNumber G ≤
      X.card + ∑ᶠ C : (G.induce {v : α | v ∉ X}).ConnectedComponent, C.supp.ncard / 2 := by
  classical
  rw [finsum_eq_sum_of_fintype]
  rw [matchingNumber_le_iff]
  intro μ hacc
  set M := Finset.univ.filter fun x ↦ μ.val x ≠ x
  set MX := M.filter fun x ↦ x ∈ X
  set MR := M.filter fun x ↦ x ∉ X
  set MRX := MR.filter fun x ↦ μ.val x ∈ X
  set MRR := MR.filter fun x ↦ μ.val x ∉ X
  have hM_part : M.card = MX.card + MR.card :=
    (Finset.filter_card_add_filter_neg_card_eq_card _).symm
  have hMR_part : MR.card = MRX.card + MRR.card :=
    (Finset.filter_card_add_filter_neg_card_eq_card _).symm
  have hMX_le : MX.card ≤ X.card :=
    Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hMRX_le : MRX.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn μ.val ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro a _ b _ hab; exact μ.val.injective hab
  -- Bound `MRR.card` component-by-component in `G.induce {v | v ∉ X}`.
  have hMRR_le : MRR.card ≤
      2 * ∑ C : (G.induce {v : α | v ∉ X}).ConnectedComponent, C.supp.ncard / 2 := by
    let Sβ : Finset ↑({v : α | v ∉ X} : Set α) :=
      Finset.univ.filter fun v ↦ μ.val v.val ≠ v.val ∧ μ.val v.val ∉ X
    have hMRR_eq : MRR.card ≤ Sβ.card := by
      have hsub : MRR ⊆ Sβ.image Subtype.val := by
        intro x hx
        have hxMR := (Finset.mem_filter.mp hx).1
        have hμxX := (Finset.mem_filter.mp hx).2
        have hxM := (Finset.mem_filter.mp hxMR).1
        have hxX := (Finset.mem_filter.mp hxMR).2
        have hne : μ.val x ≠ x := (Finset.mem_filter.mp hxM).2
        exact Finset.mem_image.mpr ⟨⟨x, hxX⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hμxX⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hSβ_sum : Sβ.card = ∑ C : (G.induce {v : α | v ∉ X}).ConnectedComponent,
        (Sβ.filter fun v ↦ (G.induce {v : α | v ∉ X}).connectedComponentMk v = C).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp
      · intro C₁ _ C₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    rw [Finset.mul_sum]
    refine hMRR_eq.trans (hSβ_sum ▸ Finset.sum_le_sum fun C _ ↦ ?_)
    set SC := Sβ.filter fun v ↦ (G.induce {v : α | v ∉ X}).connectedComponentMk v = C
    let g : ↑({v : α | v ∉ X} : Set α) → ↑({v : α | v ∉ X} : Set α) := fun v ↦
      if h : μ.val v.val ∉ X then ⟨μ.val v.val, h⟩ else v
    have hg_inv : ∀ v, g (g v) = v := by
      intro v
      dsimp only [g]
      by_cases h : μ.val v.val ∉ X
      · rw [dif_pos h]
        have h2 : μ.val (μ.val v.val) ∉ X := by rw [μ.2 v.val]; exact v.property
        rw [dif_pos h2]
        exact Subtype.ext (μ.2 v.val)
      · rw [dif_neg h, dif_neg h]
    have hSC_even : Even SC.card := by
      refine even_card_of_invol_no_fixed g hg_inv SC ?_ ?_
      · intro v hv
        have hvSβ := (Finset.mem_filter.mp hv).1
        have hvC := (Finset.mem_filter.mp hv).2
        have ⟨hne, hμX⟩ := (Finset.mem_filter.mp hvSβ).2
        have hgv : g v = ⟨μ.val v.val, hμX⟩ := dif_pos hμX
        rw [hgv]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro hfix; rw [μ.2 v.val] at hfix; exact hne hfix.symm
        · rw [μ.2 v.val]; exact v.property
        · have hadj : (G.induce {v : α | v ∉ X}).Adj v ⟨μ.val v.val, hμX⟩ :=
            (hacc v.val).resolve_left hne
          rw [← hvC]
          exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
      · intro v hv
        have hvSβ := (Finset.mem_filter.mp hv).1
        have ⟨hne, hμX⟩ := (Finset.mem_filter.mp hvSβ).2
        have hgv : g v = ⟨μ.val v.val, hμX⟩ := dif_pos hμX
        rw [hgv]
        intro heq
        exact hne (congrArg Subtype.val heq)
    have hSC_le : SC.card ≤ C.supp.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_le_card fun v hv ↦ ?_
      simp only [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (Finset.mem_filter.mp hv).2
    rcases hSC_even with ⟨t, ht⟩
    omega
  have htwo : 2 * μ.edgeCount = M.card := μ.two_mul_edgeCount
  omega

/-- Auxiliary: an isomorphism of finite simple graphs preserves `oddComponents.ncard`. -/
private lemma ncard_oddComponents_of_iso {β γ : Type*} [Fintype β] [Fintype γ]
    {H₁ : SimpleGraph β} {H₂ : SimpleGraph γ} (e : H₁ ≃g H₂) :
    H₁.oddComponents.ncard = H₂.oddComponents.ncard := by
  classical
  let f : H₁.ConnectedComponent → H₂.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map e.toHom
  let g : H₂.ConnectedComponent → H₁.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map e.symm.toHom
  have hfg : ∀ c, f (g c) = c := fun c ↦ by
    dsimp only [f, g]
    rw [SimpleGraph.ConnectedComponent.map_comp]
    have heq : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by
      ext x; exact e.apply_symm_apply x
    rw [heq, SimpleGraph.ConnectedComponent.map_id]
  have hgf : ∀ c, g (f c) = c := fun c ↦ by
    dsimp only [f, g]
    rw [SimpleGraph.ConnectedComponent.map_comp]
    have heq : e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id := by
      ext x; exact e.symm_apply_apply x
    rw [heq, SimpleGraph.ConnectedComponent.map_id]
  have hsupp : ∀ c : H₁.ConnectedComponent, (f c).supp = e '' c.supp := by
    intro c
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy ⊢
      have := congrArg g hy
      simpa [f, g, hgf, SimpleGraph.ConnectedComponent.map_mk] using this
    · rintro ⟨x, hx, rfl⟩
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
      rw [← hx]
      rfl
  have hmem : ∀ c : H₁.ConnectedComponent, c ∈ H₁.oddComponents ↔ f c ∈ H₂.oddComponents := by
    intro c
    simp only [SimpleGraph.oddComponents, Set.mem_setOf_eq, hsupp c,
      Set.ncard_image_of_injective _ e.injective]
  have himg : H₂.oddComponents = f '' H₁.oddComponents := by
    ext d
    constructor
    · intro hd
      exact ⟨g d, (hmem (g d)).mpr (by rwa [hfg d]), hfg d⟩
    · rintro ⟨c, hc, rfl⟩
      exact (hmem c).mp hc
  rw [himg, Set.ncard_image_of_injective _ (Function.LeftInverse.injective hgf)]

open Classical in
/-- **Tutte–Berge Formula** (derived from Mathlib's `SimpleGraph.tutte`):
Every finite simple graph `G` admits a Tutte–Berge barrier `X : Finset α` satisfying
`|X| + ∑_{C ∈ comp(G - X)} ⌊|C| / 2⌋ = matchingNumber G`. -/
theorem exists_tutteBerge_barrier (G : SimpleGraph α) :
    ∃ X : Finset α,
      X.card + ∑ᶠ C : (G.induce {v : α | v ∉ X}).ConnectedComponent, C.supp.ncard / 2 =
        matchingNumber G := by
  suffices hle : ∃ X : Finset α,
      X.card + ∑ᶠ C : (G.induce {v : α | v ∉ X}).ConnectedComponent, C.supp.ncard / 2 ≤
        matchingNumber G by
    obtain ⟨X, hX⟩ := hle
    exact ⟨X, le_antisymm hX (matchingNumber_le_barrier G X)⟩
  set m := matchingNumber G
  by_cases hsmall : Fintype.card α ≤ 2 * m + 1
  · refine ⟨∅, ?_⟩
    simp only [Finset.card_empty, zero_add]
    have hsum := two_mul_sum_half_add_oddComponents (G.induce {v : α | v ∉ (∅ : Finset α)})
    have hcard : Fintype.card ↑({v : α | v ∉ (∅ : Finset α)} : Set α) = Fintype.card α := by
      rw [Fintype.card_subtype]
      simp
    rw [hcard] at hsum
    omega
  -- Large case: `2 * (m + 1) ≤ Fintype.card α`.
  -- Form the join `G' = G + K_d` with `d = |V| - 2 * (m + 1)` universal vertices.
  set d := Fintype.card α - 2 * (m + 1)
  let G' : SimpleGraph (α ⊕ Fin d) :=
    { Adj
        | .inl a, .inl b => G.Adj a b
        | .inl _, .inr _ => True
        | .inr _, .inl _ => True
        | .inr i, .inr j => i ≠ j
      symm := by
        rintro (a | i) (b | j) h
        · exact h.symm
        · trivial
        · trivial
        · exact h.symm
      loopless := by
        rintro (a | i) h
        · exact G.loopless a h
        · exact h rfl }
  have hcardG' : Fintype.card (α ⊕ Fin d) = Fintype.card α + d := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hG'_even : Even (Nat.card (α ⊕ Fin d)) := by
    rw [Nat.card_eq_fintype_card, hcardG']
    exact ⟨Fintype.card α - (m + 1), by omega⟩
  -- `G'` has no perfect matching.
  have hno_pm : ¬ ∃ M : G'.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    let mate : α ⊕ Fin d → α ⊕ Fin d := fun v ↦ (hM.1 (hM.2 v)).choose
    have hmate_adj : ∀ v, M.Adj v (mate v) := fun v ↦ (hM.1 (hM.2 v)).choose_spec.1
    have hmate_inv : ∀ v, mate (mate v) = v := fun v ↦
      ((hM.1 (hM.2 (mate v))).choose_spec.2 v (M.symm (hmate_adj v))).symm
    have hmate_ne : ∀ v, mate v ≠ v := fun v h ↦ M.loopless v (by
      have hadj := hmate_adj v
      rwa [h] at hadj)
    let fG : α → α := fun a ↦
      match mate (.inl a) with
      | .inl b => b
      | .inr _ => a
    have hfG_inv : Function.Involutive fG := by
      intro a
      dsimp only [fG]
      cases hm : mate (.inl a) with
      | inl b =>
        have hmb : mate (.inl b) = .inl a := by rw [← hm, hmate_inv]
        simp [hmb]
      | inr j =>
        simp [hm]
    let μG : Matching α := ⟨hfG_inv.toPerm fG, hfG_inv⟩
    have hμG_acc : IsAcceptable G μG := by
      intro a
      show fG a = a ∨ G.Adj a (fG a)
      dsimp only [fG]
      cases hm : mate (.inl a) with
      | inl b =>
        right
        have hadj' : G'.Adj (.inl a) (.inl b) := hm ▸ M.adj_sub (hmate_adj (.inl a))
        exact hadj'
      | inr _ => exact Or.inl rfl
    set SG := Finset.univ.filter fun a : α ↦ μG.val a ≠ a
    have hSG_le : SG.card ≤ 2 * m := by
      have h2 : 2 * μG.edgeCount = SG.card := μG.two_mul_edgeCount
      have hle : μG.edgeCount ≤ m := edgeCount_le_matchingNumber hμG_acc
      omega
    set SC := Finset.univ.filter fun a : α ↦ μG.val a = a
    have hSC_le : SC.card ≤ d := by
      by_cases hne : SC.Nonempty
      · have hex : ∀ a ∈ SC, ∃ i : Fin d, mate (.inl a) = .inr i := by
          intro a ha
          have hfix : fG a = a := (Finset.mem_filter.mp ha).2
          cases hm : mate (.inl a) with
          | inl b =>
            exfalso
            have hba : b = a := by simpa [fG, hm] using hfix
            exact hmate_ne (.inl a) (by rw [hm, hba])
          | inr i => exact ⟨i, rfl⟩
        obtain ⟨a₀, ha₀⟩ := hne
        obtain ⟨i₀, _⟩ := hex a₀ ha₀
        have hcard_fin : d = (Finset.univ : Finset (Fin d)).card := by simp
        rw [hcard_fin]
        refine Finset.card_le_card_of_injOn (fun a ↦
          if h : a ∈ SC then (hex a h).choose else i₀) ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          dsimp only at hab
          have ha' : a ∈ SC := Finset.mem_coe.mp ha
          have hb' : b ∈ SC := Finset.mem_coe.mp hb
          rw [dif_pos ha', dif_pos hb'] at hab
          have h1 : mate (.inl a) = .inr (hex a ha).choose := (hex a ha).choose_spec
          have h2 : mate (.inl b) = .inr (hex b hb).choose := (hex b hb).choose_spec
          have heq : mate (.inl a) = mate (.inl b) := by rw [h1, h2, hab]
          have heq2 : (.inl a : α ⊕ Fin d) = .inl b := by
            rw [← hmate_inv (.inl a), ← hmate_inv (.inl b), heq]
          exact Sum.inl.inj heq2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le d
    have hpart : SC.card + SG.card = Fintype.card α := by
      have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
        (fun a : α ↦ μG.val a = a)
      simpa [SC, SG, Finset.card_univ] using h
    omega
  -- Apply Mathlib's Tutte's Theorem to `G'`.
  have hviol : ∃ U : Set (α ⊕ Fin d), G'.IsTutteViolator U := by
    by_contra hno
    push_neg at hno
    exact hno_pm (SimpleGraph.tutte.mpr hno)
  obtain ⟨U, hU⟩ := hviol
  -- Every universal vertex `.inr i` must belong to `U`.
  have hinr_mem : ∀ i : Fin d, Sum.inr i ∈ U := by
    intro i₀
    by_contra hi₀
    let Hdel := ((⊤ : G'.Subgraph).deleteVerts U).coe
    have hconn : ∀ v w : ((⊤ : G'.Subgraph).deleteVerts U).verts, Hdel.Reachable v w := by
      have hv0 : Sum.inr i₀ ∈ ((⊤ : G'.Subgraph).deleteVerts U).verts := by
        simp [SimpleGraph.Subgraph.deleteVerts, hi₀]
      let v₀ : ((⊤ : G'.Subgraph).deleteVerts U).verts := ⟨Sum.inr i₀, hv0⟩
      have hreach : ∀ v, Hdel.Reachable v₀ v := by
        intro v
        by_cases heq : v = v₀
        · rw [heq]
        · refine SimpleGraph.Adj.reachable ?_
          have hvU : v.val ∉ U := by
            have := v.property
            simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
              Set.mem_diff, Set.mem_univ, true_and] at this
            exact this
          simp only [Hdel, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
            SimpleGraph.Subgraph.top_adj, SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and,
            hi₀, hvU, not_false_eq_true, v₀]
          cases hv : v.val with
          | inl a => trivial
          | inr j =>
            intro hij
            apply heq
            exact Subtype.ext (show v.val = Sum.inr i₀ by rw [hv, hij])
      intro v w
      exact (hreach v).symm.trans (hreach w)
    have hsub : Subsingleton Hdel.ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind₂ fun v w ↦
        SimpleGraph.ConnectedComponent.sound (hconn v w)⟩
    have hodd_le_one : Hdel.oddComponents.ncard ≤ 1 := by
      calc Hdel.oddComponents.ncard ≤ (Set.univ : Set Hdel.ConnectedComponent).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = Nat.card Hdel.ConnectedComponent := Set.ncard_univ _
        _ = Fintype.card Hdel.ConnectedComponent := Nat.card_eq_fintype_card
        _ ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ Subsingleton.elim a b
    have hU_lt : U.ncard < Hdel.oddComponents.ncard := hU
    have hU_zero : U.ncard = 0 := by omega
    have hodd_one : Hdel.oddComponents.ncard = 1 := by omega
    have hU_empty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU_zero
    have hodd_verts : Odd (Nat.card ((⊤ : G'.Subgraph).deleteVerts U).verts) :=
      (SimpleGraph.odd_ncard_oddComponents (G := Hdel)).mp (by rw [hodd_one]; exact odd_one)
    have hverts_eq : Nat.card ((⊤ : G'.Subgraph).deleteVerts U).verts = Nat.card (α ⊕ Fin d) := by
      have hset : ((⊤ : G'.Subgraph).deleteVerts U).verts = Set.univ := by
        simp [SimpleGraph.Subgraph.deleteVerts, hU_empty]
      rw [hset, Nat.card_coe_set_eq, Set.ncard_univ]
    rw [hverts_eq] at hodd_verts
    exact (Nat.not_odd_iff_even.mpr hG'_even) hodd_verts
  -- Define `X := {a : α | Sum.inl a ∈ U}`.
  let X : Finset α := Finset.univ.filter fun a ↦ Sum.inl a ∈ U
  have hU_card : U.ncard = X.card + d := by
    rw [Set.ncard_eq_toFinset_card']
    have hbij : U.toFinset = X.image Sum.inl ∪ Finset.univ.image Sum.inr := by
      ext x
      cases x with
      | inl a => simp [X]
      | inr i => simp [hinr_mem i]
    rw [hbij, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨i, _, h⟩ := Finset.mem_image.mp hx2
      exact Sum.noConfusion h
  -- Graph isomorphism between `((⊤ : G'.Subgraph).deleteVerts U).coe` and `G.induce {v | v ∉ X}`.
  have hIso : Nonempty (((⊤ : G'.Subgraph).deleteVerts U).coe ≃g G.induce {v : α | v ∉ X}) := by
    have hinl_only : ∀ v : ((⊤ : G'.Subgraph).deleteVerts U).verts,
        ∃ a : α, v.val = Sum.inl a ∧ a ∉ X := by
      intro ⟨x, hx⟩
      have hxU : x ∉ U := by simpa [SimpleGraph.Subgraph.deleteVerts] using hx
      cases x with
      | inl a => exact ⟨a, rfl, fun haX ↦ hxU (Finset.mem_filter.mp haX).2⟩
      | inr i => exact (hxU (hinr_mem i)).elim
    let toF : ((⊤ : G'.Subgraph).deleteVerts U).verts → ↑({v : α | v ∉ X} : Set α) :=
      fun v ↦ ⟨(hinl_only v).choose, (hinl_only v).choose_spec.2⟩
    let invF : ↑({v : α | v ∉ X} : Set α) → ((⊤ : G'.Subgraph).deleteVerts U).verts :=
      fun v ↦ ⟨Sum.inl v.val, by
        simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
          Set.mem_diff, Set.mem_univ, true_and]
        intro hmem
        exact v.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
    have hleft : Function.LeftInverse invF toF := fun v ↦ by
      apply Subtype.ext
      exact (hinl_only v).choose_spec.1.symm
    have hright : Function.RightInverse invF toF := fun v ↦ by
      apply Subtype.ext
      have h := (hinl_only (invF v)).choose_spec.1
      exact Sum.inl.inj h.symm
    refine ⟨{ toEquiv := ⟨toF, invF, hleft, hright⟩, map_rel_iff' := ?_ }⟩
    intro v w
    have hvU : v.val ∉ U := by
      have := v.property
      simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
        Set.mem_diff, Set.mem_univ, true_and] at this
      exact this
    have hwU : w.val ∉ U := by
      have := w.property
      simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
        Set.mem_diff, Set.mem_univ, true_and] at this
      exact this
    have hv : v.val = Sum.inl (toF v).val := (hinl_only v).choose_spec.1
    have hw : w.val = Sum.inl (toF w).val := (hinl_only w).choose_spec.1
    simp only [Equiv.coe_fn_mk, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
      SimpleGraph.Subgraph.top_adj, SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and,
      hvU, hwU, not_false_eq_true]
    change G.Adj (toF v).val (toF w).val ↔ G'.Adj v.val w.val
    rw [hv, hw]
  obtain ⟨iso⟩ := hIso
  have hodd_eq : ((⊤ : G'.Subgraph).deleteVerts U).coe.oddComponents.ncard =
      (G.induce {v : α | v ∉ X}).oddComponents.ncard := ncard_oddComponents_of_iso iso
  have hlt : X.card + d < (G.induce {v : α | v ∉ X}).oddComponents.ncard := by
    have h1 : U.ncard < ((⊤ : G'.Subgraph).deleteVerts U).coe.oddComponents.ncard := hU
    omega
  have hcard_compl : Fintype.card ↑({v : α | v ∉ X} : Set α) = Fintype.card α - X.card := by
    rw [Fintype.card_subtype]
    have hEq : (Finset.univ.filter fun v : α ↦ v ∈ ({w : α | w ∉ X} : Set α)) = Xᶜ := by
      ext v; simp
    rw [hEq, Finset.card_compl]
  have hsum := two_mul_sum_half_add_oddComponents (G.induce {v : α | v ∉ X})
  rw [hcard_compl] at hsum
  have hpar : Odd (G.induce {v : α | v ∉ X}).oddComponents.ncard ↔ Odd (Fintype.card α - X.card) := by
    have h := SimpleGraph.odd_ncard_oddComponents (G := G.induce {v : α | v ∉ X})
    rwa [Nat.card_eq_fintype_card, hcard_compl] at h
  have hX_le : X.card ≤ Fintype.card α := Finset.card_le_univ X
  have hle_odd : X.card + d + 2 ≤ (G.induce {v : α | v ∉ X}).oddComponents.ncard := by
    by_cases hp : Odd (Fintype.card α - X.card)
    · have hp1 := hpar.mpr hp
      rcases hp with ⟨r, hr⟩
      rcases hp1 with ⟨s, hs⟩
      omega
    · have he1 : Even (Fintype.card α - X.card) := Nat.not_odd_iff_even.mp hp
      have he2 : Even (G.induce {v : α | v ∉ X}).oddComponents.ncard :=
        Nat.not_odd_iff_even.mp (mt hpar.mp hp)
      rcases he1 with ⟨r, hr⟩
      rcases he2 with ⟨s, hs⟩
      omega
  exact ⟨X, by omega⟩

end TutteBerge
/-! ### Section 4: Connected-Component Decomposition of `GraphBound` -/

section ConnectedComponents

variable {α : Type*} [Fintype α]

open Classical in
/-- If every connected component `C` of `G` satisfies `GraphBound (G.induce C.supp) k`, then
`GraphBound G k`. -/
theorem graphBound_of_connectedComponents (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (hcomp : ∀ C : G.ConnectedComponent, GraphBound (G.induce C.supp) k) :
    GraphBound G k := by
  classical
  intro p
  -- On each connected component `C`, every vertex keeps its full `G`-neighbourhood inside `C.supp`.
  have hdeg_eq : ∀ (C : G.ConnectedComponent) (v : C.supp),
      (G.induce C.supp).degree v = G.degree v.val := by
    intro C v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ heq
      exact Subtype.ext heq
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      have huC : u ∈ C.supp := by
        have hvC : G.connectedComponentMk v.val = C := v.property
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hvC]
        exact SimpleGraph.ConnectedComponent.sound hu.symm.reachable
      exact ⟨⟨u, huC⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu, rfl⟩
  let pC (C : G.ConnectedComponent) : GraphProfile (G.induce C.supp) :=
    { rank := fun u v ↦ p.rank u.val v.val
      rank_pos := fun u v h ↦ p.rank_pos u.val v.val h
      rank_le := fun u v h ↦ by rw [hdeg_eq C u]; exact p.rank_le u.val v.val h
      rank_inj := fun u v₁ v₂ h₁ h₂ heq ↦ Subtype.ext (p.rank_inj u.val v₁.val v₂.val h₁ h₂ heq)
      rank_self := fun u ↦ by rw [hdeg_eq C u]; exact p.rank_self u.val }
  choose μC hμC_acc hμC_stab using fun C ↦ hcomp C (pC C)
  let f : α → α := fun x ↦ (μC (G.connectedComponentMk x) |>.val ⟨x, rfl⟩).val
  have hf_comp : ∀ x, G.connectedComponentMk (f x) = G.connectedComponentMk x :=
    fun x ↦ (μC (G.connectedComponentMk x) |>.val ⟨x, rfl⟩).property
  have hf_inv : Function.Involutive f := by
    intro x
    set C := G.connectedComponentMk x
    have hfx : G.connectedComponentMk (f x) = C := hf_comp x
    have hsub : (⟨f x, hfx⟩ : C.supp) = (μC C).val ⟨x, rfl⟩ := rfl
    show ((μC (G.connectedComponentMk (f x))).val ⟨f x, rfl⟩).val = x
    have hcast : ∀ (C' : G.ConnectedComponent) (h : C' = C) (y : C'.supp),
        ((μC C').val y).val = ((μC C).val ⟨y.val, h ▸ y.property⟩).val := by
      rintro _ rfl _; rfl
    rw [hcast _ hfx ⟨f x, rfl⟩]
    have heq : (⟨f x, hfx⟩ : C.supp) = (μC C).val ⟨x, rfl⟩ := rfl
    rw [heq, (μC C).2 ⟨x, rfl⟩]
  let μ : Matching α := ⟨hf_inv.toPerm f, hf_inv⟩
  refine ⟨μ, ?_, ?_⟩
  · intro x
    show f x = x ∨ G.Adj x (f x)
    rcases hμC_acc (G.connectedComponentMk x) ⟨x, rfl⟩ with hfix | hadj
    · left; exact congrArg Subtype.val hfix
    · right; exact hadj
  · intro i j ⟨hadj, hne, h1, h2⟩
    set C := G.connectedComponentMk i
    have hjC : G.connectedComponentMk j = C := SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
    have hcast : ∀ (C' : G.ConnectedComponent) (h : C' = C) (y : C'.supp),
        ((μC C').val y).val = ((μC C).val ⟨y.val, h ▸ y.property⟩).val := by
      rintro _ rfl _; rfl
    have hμi : μ.val i = ((μC C).val ⟨i, rfl⟩).val := rfl
    have hμj : μ.val j = ((μC C).val ⟨j, hjC⟩).val := by
      show ((μC (G.connectedComponentMk j)).val ⟨j, rfl⟩).val = _
      exact hcast _ hjC ⟨j, rfl⟩
    refine hμC_stab C ⟨i, rfl⟩ ⟨j, hjC⟩ ⟨hadj, ?_, ?_, ?_⟩
    · intro heq; exact hne (hμi.trans (congrArg Subtype.val heq))
    · change p.rank i j + k ≤ p.rank i ((μC C).val ⟨i, rfl⟩).val
      rwa [← hμi]
    · change p.rank j i + k ≤ p.rank j ((μC C).val ⟨j, hjC⟩).val
      rwa [← hμj]

end ConnectedComponents

/-! ### Section 5: Complete Exact Matching-Number Threshold Theory -/

section MatchingNumberBounds

variable {α : Type*} [Fintype α]

open Classical in
/-- Auxiliary: for any graph `H`, `matchingNumber H ≤ ∑ C : H.ConnectedComponent, C.supp.ncard / 2`. -/
private lemma matchingNumber_le_sum_comp_half {β : Type*} [Fintype β]
    (H : SimpleGraph β) :
    matchingNumber H ≤ ∑ᶠ C : H.ConnectedComponent, C.supp.ncard / 2 := by
  have hbar := matchingNumber_le_barrier H ∅
  simp only [Finset.card_empty, zero_add] at hbar
  rw [finsum_eq_sum_of_fintype] at hbar ⊢
  -- `H.induce {v | v ∉ ∅}` is isomorphic to `H`.
  let e : H.induce {v : β | v ∉ (∅ : Finset β)} ≃g H :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, by simp⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  let f : (H.induce {v : β | v ∉ (∅ : Finset β)}).ConnectedComponent → H.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map e.toHom
  let g : H.ConnectedComponent → (H.induce {v : β | v ∉ (∅ : Finset β)}).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map e.symm.toHom
  have hfg : ∀ c, f (g c) = c := fun c ↦ by
    dsimp only [f, g]; rw [SimpleGraph.ConnectedComponent.map_comp]
    have heq : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by ext x; rfl
    rw [heq, SimpleGraph.ConnectedComponent.map_id]
  have hgf : ∀ c, g (f c) = c := fun c ↦ by
    dsimp only [f, g]; rw [SimpleGraph.ConnectedComponent.map_comp]
    have heq : e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id := by ext x; rfl
    rw [heq, SimpleGraph.ConnectedComponent.map_id]
  have hsupp : ∀ c, (f c).supp.ncard = c.supp.ncard := fun c ↦ by
    have hs : (f c).supp = e '' c.supp := by
      ext y; constructor
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy ⊢
        have := congrArg g hy
        simpa [f, g, hgf, SimpleGraph.ConnectedComponent.map_mk] using this
      · rintro ⟨x, hx, rfl⟩
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
        rw [← hx]; rfl
    rw [hs, Set.ncard_image_of_injective _ e.injective]
  have hsum_eq :
      (∑ C : (H.induce {v : β | v ∉ (∅ : Finset β)}).ConnectedComponent, C.supp.ncard / 2) =
      ∑ C : H.ConnectedComponent, C.supp.ncard / 2 := by
    refine Fintype.sum_equiv ⟨f, g, hgf, hfg⟩ _ _ fun c ↦ ?_
    exact congrArg (· / 2) (hsupp c).symm
  exact hbar.trans_eq hsum_eq

open Classical in
/-- Core nonempty-barrier reduction: if `1 ≤ k` and `X` is a nonempty barrier with
`|X| + ∑_{C ∈ comp(G - X)} ⌊|C| / 2⌋ ≤ k`, then `GraphBound G k`. -/
private lemma graphBound_of_nonempty_barrier (G : SimpleGraph α)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (X : Finset α) (hXne : X.Nonempty)
    (hsum : X.card + ∑ᶠ C : (G.induce {v : α | v ∉ X}).ConnectedComponent, C.supp.ncard / 2 ≤ k) :
    GraphBound G k := by
  have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
  -- Every `v ∉ X` has degree at most `2 * k - 1`.
  have hdeg : ∀ v, v ∉ X → G.degree v ≤ 2 * k - 1 := by
    intro v hvX
    let C := (G.induce {w : α | w ∉ X}).connectedComponentMk ⟨v, hvX⟩
    have hC_le : C.supp.ncard / 2 ≤
        ∑ᶠ D : (G.induce {w : α | w ∉ X}).ConnectedComponent, D.supp.ncard / 2 := by
      rw [finsum_eq_sum_of_fintype]
      exact Finset.single_le_sum (f := fun D ↦ D.supp.ncard / 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C)
    have hC_card_le : C.supp.ncard ≤ 2 * (k - X.card) + 1 := by omega
    -- Every `G`-neighbour of `v` lies in `X` or in `(Subtype.val '' C.supp) \ {v}`.
    have hnbr_sub : G.neighborFinset v ⊆
        X ∪ (C.supp.toFinset.image Subtype.val |>.erase v) := by
      intro w hw
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      by_cases hwX : w ∈ X
      · exact Finset.mem_union_left _ hwX
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, ?_⟩)
        refine Finset.mem_image.mpr ⟨⟨w, hwX⟩, ?_, rfl⟩
        rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hadjH : (G.induce {u : α | u ∉ X}).Adj ⟨v, hvX⟩ ⟨w, hwX⟩ := hadj
        exact SimpleGraph.ConnectedComponent.sound hadjH.symm.reachable
    have hv_in : v ∈ C.supp.toFinset.image Subtype.val :=
      Finset.mem_image.mpr ⟨⟨v, hvX⟩, by simp [C, SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩
    have hdeg_le : G.degree v ≤ X.card + (C.supp.ncard - 1) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have h1 := (Finset.card_le_card hnbr_sub).trans (Finset.card_union_le _ _)
      have h2 : (C.supp.toFinset.image Subtype.val |>.erase v).card + 1 =
          (C.supp.toFinset.image Subtype.val).card := Finset.card_erase_add_one hv_in
      have h3 : (C.supp.toFinset.image Subtype.val).card = C.supp.ncard := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
      omega
    omega
  -- Residual matching number bound: `|X| + ν(G - X) ≤ k ≤ k + 1`.
  have hres : X.card + matchingNumber (G.induce {v : α | v ∉ X}) ≤ k + 1 := by
    have h1 := matchingNumber_le_sum_comp_half (G.induce {v : α | v ∉ X})
    omega
  exact graphBound_of_highDeg_residualMatching_le_add_one G hk X hdeg hres

open Classical in
/-- Helper: when the Tutte–Berge barrier is empty (`X = ∅`), every connected component of `G` has
order at most `2 * matchingNumber G + 1`. -/
private lemma card_comp_le_of_empty_barrier (G : SimpleGraph α)
    (hempty : (∅ : Finset α).card +
      ∑ᶠ C : (G.induce {v : α | v ∉ (∅ : Finset α)}).ConnectedComponent, C.supp.ncard / 2 =
        matchingNumber G) :
    ∀ C : G.ConnectedComponent, C.supp.ncard ≤ 2 * matchingNumber G + 1 := by
  intro C
  simp only [Finset.card_empty, zero_add] at hempty
  let e : G.induce {v : α | v ∉ (∅ : Finset α)} ≃g G :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, by simp⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  let D : (G.induce {v : α | v ∉ (∅ : Finset α)}).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map e.symm.toHom C
  have hD_le : D.supp.ncard / 2 ≤ matchingNumber G := by
    rw [← hempty, finsum_eq_sum_of_fintype]
    exact Finset.single_le_sum (f := fun D' ↦ D'.supp.ncard / 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ D)
  have hcard_eq : C.supp.ncard = D.supp.ncard := by
    have hs : D.supp = e.symm '' C.supp := by
      ext y; constructor
      · intro hy
        refine ⟨e y, ?_, e.symm_apply_apply y⟩
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy ⊢
        have := congrArg (SimpleGraph.ConnectedComponent.map e.toHom) hy
        have hcomp : SimpleGraph.ConnectedComponent.map e.toHom
            (SimpleGraph.ConnectedComponent.map e.symm.toHom C) = C := by
          rw [SimpleGraph.ConnectedComponent.map_comp]
          have heq : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by ext x; rfl
          rw [heq, SimpleGraph.ConnectedComponent.map_id]
        simpa [D, hcomp, SimpleGraph.ConnectedComponent.map_mk] using this
      · rintro ⟨x, hx, rfl⟩
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
        change SimpleGraph.ConnectedComponent.map e.symm.toHom (G.connectedComponentMk x) =
          SimpleGraph.ConnectedComponent.map e.symm.toHom C
        rw [hx]
    rw [hs, Set.ncard_image_of_injective _ e.symm.injective]
  omega

/-- **Matching-Number Stability Bound (`ν(G) ≤ k`, `k ≥ 3`):**
For every `k ≥ 3` and every finite simple graph `G` with `matchingNumber G ≤ k` (with **no**
maximum-degree cap and **no** vertex-order cap), every strict profile on `G` admits a `k`-stable
matching (`GraphBound G k`). -/
theorem graphBound_of_matchingNumber_le (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hν : matchingNumber G ≤ k) : GraphBound G k := by
  classical
  obtain ⟨X, hX⟩ := exists_tutteBerge_barrier G
  by_cases hXne : X.Nonempty
  · exact graphBound_of_nonempty_barrier G (by omega) X hXne (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne
    subst hXne
    refine graphBound_of_connectedComponents G fun C ↦ ?_
    have hC_le : Fintype.card C.supp ≤ 2 * k + 1 := by
      have h1 := card_comp_le_of_empty_barrier G hX C
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at h1
      omega
    by_cases h7 : 7 ≤ Fintype.card C.supp
    · exact (graphBound_of_card (G.induce C.supp) h7).of_le (by omega)
    · intro p
      refine exists_isKStable_of_rank_self_le (G.induce C.supp) p.rank k p.rank_pos fun v ↦ ?_
      have h1 := p.rank_self v
      have h2 := (G.induce C.supp).degree_lt_card_verts v
      omega

/-- **Matching-Number Threshold Bound (`ν(G) ≥ 3`):**
Every finite simple graph `G` with `3 ≤ matchingNumber G` satisfies
`graphThreshold G ≤ matchingNumber G`. -/
theorem graphThreshold_le_matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj]
    (hν : 3 ≤ matchingNumber G) : graphThreshold G ≤ matchingNumber G :=
  graphThreshold_le (by omega) (graphBound_of_matchingNumber_le G hν le_rfl)

/-- **Matching Number `0`:** every edgeless graph has threshold `1`. -/
theorem graphThreshold_eq_one_of_matchingNumber_eq_zero (G : SimpleGraph α) [DecidableRel G.Adj]
    (hν : matchingNumber G = 0) : graphThreshold G = 1 := by
  have hno := (matchingNumber_eq_zero_iff G).mp hν
  refine le_antisymm ?_ (graphThreshold_spec G).1
  refine graphThreshold_le (by omega) fun p ↦ ?_
  refine exists_isKStable_of_rank_self_le G p.rank 1 p.rank_pos fun v ↦ ?_
  have hdeg : G.degree v = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext w; simp [hno v w]
  have h1 := p.rank_self v
  omega

/-- **Unified Matching-Number Threshold Bound (all `ν(G) ≥ 0`):**
For every finite simple graph `G`,
`graphThreshold G ≤ if matchingNumber G ≤ 2 then matchingNumber G + 1 else matchingNumber G`. -/
theorem graphThreshold_le_of_matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] :
    graphThreshold G ≤
      if matchingNumber G ≤ 2 then matchingNumber G + 1 else matchingNumber G := by
  classical
  split_ifs with h2
  · by_cases h0 : matchingNumber G = 0
    · rw [h0, graphThreshold_eq_one_of_matchingNumber_eq_zero G h0]
    obtain ⟨X, hX⟩ := exists_tutteBerge_barrier G
    by_cases hXne : X.Nonempty
    · have hb := graphBound_of_nonempty_barrier G (by omega) X hXne (le_of_eq hX)
      exact graphThreshold_le (by omega) (hb.of_le (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty] at hXne
      subst hXne
      refine graphThreshold_le (by omega) (graphBound_of_connectedComponents G fun C ↦ ?_)
      have hC_le : Fintype.card C.supp ≤ 2 * matchingNumber G + 1 := by
        have h1 := card_comp_le_of_empty_barrier G hX C
        rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at h1
      intro p
      refine exists_isKStable_of_rank_self_le (G.induce C.supp) p.rank (matchingNumber G + 1)
        p.rank_pos fun v ↦ ?_
      have h1 := p.rank_self v
      have h2' := (G.induce C.supp).degree_lt_card_verts v
      omega
  · exact graphThreshold_le_matchingNumber G (by omega)

/-- **Exact `ν(G) ≤ 1` Triangle-Free Bound:**
Every triangle-free graph with `matchingNumber G ≤ 1` has `graphThreshold G = 1`. -/
theorem graphThreshold_eq_one_of_matchingNumber_le_one_of_cliqueFree (G : SimpleGraph α)
    [DecidableRel G.Adj] (hν : matchingNumber G ≤ 1) (htri : G.CliqueFree 3) :
    graphThreshold G = 1 := by
  classical
  refine le_antisymm ?_ (graphThreshold_spec G).1
  refine graphThreshold_le (by omega) ?_
  obtain ⟨X, hX⟩ := exists_tutteBerge_barrier G
  by_cases hXne : X.Nonempty
  · exact graphBound_of_nonempty_barrier G (by omega) X hXne (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne
    subst hXne
    refine graphBound_of_connectedComponents G fun C ↦ ?_
    have hC_le : Fintype.card C.supp ≤ 3 := by
      have h1 := card_comp_le_of_empty_barrier G hX C
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at h1
      omega
    by_cases h2 : Fintype.card C.supp ≤ 2
    · intro p
      refine exists_isKStable_of_rank_self_le (G.induce C.supp) p.rank 1 p.rank_pos fun v ↦ ?_
      have h1 := p.rank_self v
      have hdeg := (G.induce C.supp).degree_lt_card_verts v
      omega
    · have hC3 : Fintype.card C.supp = 3 := by omega
      have hnonadj : ∃ u v : C.supp, u ≠ v ∧ ¬ (G.induce C.supp).Adj u v := by
        by_contra hall
        push_neg at hall
        let s : Finset α := C.supp.toFinset
        have hs_card : s.card = 3 := by rwa [Set.toFinset_card]
        have hs_clique : G.IsNClique 3 s := by
          refine ⟨?_, hs_card⟩
          intro a ha b hb hab
          have ha' : a ∈ C.supp := Set.mem_toFinset.mp ha
          have hb' : b ∈ C.supp := Set.mem_toFinset.mp hb
          exact hall ⟨a, ha'⟩ ⟨b, hb'⟩ (fun h ↦ hab (congrArg Subtype.val h))
        exact htri s hs_clique
      obtain ⟨u, v, huv, hnuv⟩ := hnonadj
      let col : C.supp → Bool := fun w ↦ decide (w = u ∨ w = v)
      have hcol : ∀ a b : C.supp, (G.induce C.supp).Adj a b → col a ≠ col b := by
        intro a b hab
        have hne : a ≠ b := (G.induce C.supp).ne_of_adj hab
        by_cases ha : a = u ∨ a = v
        · have hb : ¬ (b = u ∨ b = v) := by
            rintro (rfl | rfl)
            · rcases ha with rfl | rfl
              · exact hne rfl
              · exact hnuv hab.symm
            · rcases ha with rfl | rfl
              · exact hnuv hab
              · exact hne rfl
          rw [show col a = true from decide_eq_true ha, show col b = false from decide_eq_false hb]
          decide
        · have hb : b = u ∨ b = v := by
            by_contra hbn
            have h4 : ({u, v, a, b} : Finset C.supp).card = 4 := by
              have h1 : u ∉ ({v, a, b} : Finset C.supp) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨huv, fun h ↦ ha (Or.inl h.symm), fun h ↦ hbn (Or.inl h.symm)⟩
              have h2' : v ∉ ({a, b} : Finset C.supp) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h ↦ ha (Or.inr h.symm), fun h ↦ hbn (Or.inr h.symm)⟩
              have h3 : a ∉ ({b} : Finset C.supp) := by simp [hne]
              rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2',
                Finset.card_insert_of_notMem h3, Finset.card_singleton]
            have hle := Finset.card_le_univ ({u, v, a, b} : Finset C.supp)
            omega
          rw [show col a = false from decide_eq_false ha, show col b = true from decide_eq_true hb]
          decide
      exact graphBound_one_of_bipartite col hcol

/-- **Complete Dichotomy for `ν(G) ≤ 1`:**
If `matchingNumber G ≤ 1`, then `graphThreshold G = 2 ↔ ¬ G.CliqueFree 3`. -/
theorem graphThreshold_eq_two_iff_of_matchingNumber_le_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (hν : matchingNumber G ≤ 1) :
    graphThreshold G = 2 ↔ ¬ G.CliqueFree 3 := by
  classical
  constructor
  · intro h2 htri
    have h1 := graphThreshold_eq_one_of_matchingNumber_le_one_of_cliqueFree G hν htri
    omega
  · intro hntri
    have hle : graphThreshold G ≤ 2 := by
      have h := graphThreshold_le_of_matchingNumber G
      rw [if_pos (by omega)] at h
      omega
    have hge : 2 ≤ graphThreshold G := by
      unfold SimpleGraph.CliqueFree at hntri
      push_neg at hntri
      obtain ⟨s, hs⟩ := hntri
      let e : Fin 3 ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs.2])).symm
      have hf_inj : Function.Injective (fun i : Fin 3 ↦ (e i).val) :=
        Subtype.val_injective.comp e.injective
      have hf_adj : ∀ a b : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj a b →
          G.Adj (e a).val (e b).val := fun a b hab ↦
        hs.1 (e a).property (e b).property (hf_inj.ne ((SimpleGraph.top_adj a b).mp hab))
      have hmono : graphThreshold (⊤ : SimpleGraph (Fin 3)) ≤ graphThreshold G :=
        graphThreshold_le (graphThreshold_spec G).1
          ((graphThreshold_spec G).2.of_injective _ hf_inj hf_adj)
      have hk3 : graphThreshold (⊤ : SimpleGraph (Fin 3)) = 2 := by
        rw [graphThreshold_top, stabilityThreshold_three]
      omega
    omega

/-- **Exact `ν(G) ≤ 2`, `K_5`-Free Bound:**
Every `K_5`-free graph with `matchingNumber G ≤ 2` has `graphThreshold G ≤ 2`. -/
theorem graphThreshold_le_two_of_matchingNumber_le_two_of_cliqueFree (G : SimpleGraph α)
    [DecidableRel G.Adj] (hν : matchingNumber G ≤ 2) (hk5 : G.CliqueFree 5) :
    graphThreshold G ≤ 2 := by
  classical
  refine graphThreshold_le (by omega) ?_
  obtain ⟨X, hX⟩ := exists_tutteBerge_barrier G
  by_cases hXne : X.Nonempty
  · exact graphBound_of_nonempty_barrier G (by omega) X hXne (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne
    subst hXne
    refine graphBound_of_connectedComponents G fun C ↦ ?_
    have hC_le : Fintype.card C.supp ≤ 5 := by
      have h1 := card_comp_le_of_empty_barrier G hX C
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at h1
      omega
    by_cases h4 : Fintype.card C.supp ≤ 4
    · intro p
      refine exists_isKStable_of_rank_self_le (G.induce C.supp) p.rank 2 p.rank_pos fun v ↦ ?_
      have h1 := p.rank_self v
      have hdeg := (G.induce C.supp).degree_lt_card_verts v
      omega
    · have hC5 : Fintype.card C.supp = 5 := by omega
      have hnonadj : ∃ u v : C.supp, u ≠ v ∧ ¬ (G.induce C.supp).Adj u v := by
        by_contra hall
        push_neg at hall
        let s : Finset α := C.supp.toFinset
        have hs_card : s.card = 5 := by rwa [Set.toFinset_card]
        have hs_clique : G.IsNClique 5 s := by
          refine ⟨?_, hs_card⟩
          intro a ha b hb hab
          have ha' : a ∈ C.supp := Set.mem_toFinset.mp ha
          have hb' : b ∈ C.supp := Set.mem_toFinset.mp hb
          exact hall ⟨a, ha'⟩ ⟨b, hb'⟩ (fun h ↦ hab (congrArg Subtype.val h))
        exact hk5 s hs_clique
      obtain ⟨u, v, huv, hnuv⟩ := hnonadj
      let S : Finset C.supp := (Finset.univ.erase u).erase v
      have hS_card : S.card = 3 := by
        have hv_mem : v ∈ (Finset.univ : Finset C.supp).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
        have h1 : ((Finset.univ : Finset C.supp).erase u).card + 1 = Fintype.card C.supp := by
          rw [← Finset.card_univ]; exact Finset.card_erase_add_one (Finset.mem_univ u)
        have h2 : S.card + 1 = ((Finset.univ : Finset C.supp).erase u).card :=
          Finset.card_erase_add_one hv_mem
        omega
      have hnotS : ∀ w : C.supp, w ∉ S → w = u ∨ w = v := by
        intro w hw
        by_contra hne
        push_neg at hne
        exact hw (Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, Finset.mem_univ w⟩⟩)
      have hdegS : ∀ w : C.supp, w ∉ S → (G.induce C.supp).degree w ≤ 2 * 2 - 1 := by
        intro w hw
        have hsub : (G.induce C.supp).neighborFinset w ⊆ S := by
          intro z hz
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
          by_contra hzS
          rcases hnotS w hw with hwu | hwv <;> rcases hnotS z hzS with hzu | hzv
          · rw [hwu, hzu] at hadj; exact (G.induce C.supp).loopless u hadj
          · rw [hwu, hzv] at hadj; exact hnuv hadj
          · rw [hwv, hzu] at hadj; exact hnuv hadj.symm
          · rw [hwv, hzv] at hadj; exact (G.induce C.supp).loopless v hadj
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have := Finset.card_le_card hsub
        omega
      refine graphBound_of_highDeg_residualMatching_le_add_one (G.induce C.supp) (by omega) S
        hdegS ?_
      rw [hS_card]
      refine le_of_eq ((congrArg (3 + ·) (?_ : _ = 0)).trans rfl)
      refine (congrArg (fun inst ↦ @matchingNumber _ inst _) (Subsingleton.elim _ _)).trans
        ((matchingNumber_eq_zero_iff _).mpr ?_)
      intro a b hab
      change (G.induce C.supp).Adj a.val b.val at hab
      rcases hnotS a.val a.property with ha | ha <;> rcases hnotS b.val b.property with hb | hb
      · rw [ha, hb] at hab; exact (G.induce C.supp).loopless u hab
      · rw [ha, hb] at hab; exact hnuv hab
      · rw [ha, hb] at hab; exact hnuv hab.symm
      · rw [ha, hb] at hab; exact (G.induce C.supp).loopless v hab

/-- **Complete Dichotomy for `ν(G) ≤ 2`:**
If `matchingNumber G ≤ 2`, then `graphThreshold G = 3 ↔ ¬ G.CliqueFree 5`. -/
theorem graphThreshold_eq_three_iff_of_matchingNumber_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (hν : matchingNumber G ≤ 2) :
    graphThreshold G = 3 ↔ ¬ G.CliqueFree 5 := by
  classical
  constructor
  · intro h3 hk5
    have h2 := graphThreshold_le_two_of_matchingNumber_le_two_of_cliqueFree G hν hk5
    omega
  · intro hnk5
    have hle : graphThreshold G ≤ 3 := by
      have h := graphThreshold_le_of_matchingNumber G
      rw [if_pos hν] at h
      omega
    have hge : 3 ≤ graphThreshold G := by
      unfold SimpleGraph.CliqueFree at hnk5
      push_neg at hnk5
      obtain ⟨s, hs⟩ := hnk5
      let e : Fin 5 ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs.2])).symm
      have hf_inj : Function.Injective (fun i : Fin 5 ↦ (e i).val) :=
        Subtype.val_injective.comp e.injective
      have hf_adj : ∀ a b : Fin 5, (⊤ : SimpleGraph (Fin 5)).Adj a b →
          G.Adj (e a).val (e b).val := fun a b hab ↦
        hs.1 (e a).property (e b).property (hf_inj.ne ((SimpleGraph.top_adj a b).mp hab))
      have hmono : graphThreshold (⊤ : SimpleGraph (Fin 5)) ≤ graphThreshold G :=
        graphThreshold_le (graphThreshold_spec G).1
          ((graphThreshold_spec G).2.of_injective _ hf_inj hf_adj)
      have hk5 : graphThreshold (⊤ : SimpleGraph (Fin 5)) = 3 := by
        rw [graphThreshold_top, stabilityThreshold_five]
      omega
    omega

/-- **Connected Large-Order Sharpening (`ν(G) ≤ 1`):**
Every connected graph with `matchingNumber G ≤ 1` and at least `4` vertices has
`graphThreshold G = 1`. -/
theorem graphThreshold_eq_one_of_connected_matchingNumber_le_one (G : SimpleGraph α)
    [DecidableRel G.Adj] (hconn : G.Connected) (hν : matchingNumber G ≤ 1)
    (hcard : 4 ≤ Fintype.card α) : graphThreshold G = 1 := by
  classical
  refine le_antisymm ?_ (graphThreshold_spec G).1
  refine graphThreshold_le (by omega) ?_
  obtain ⟨X, hX⟩ := exists_tutteBerge_barrier G
  by_cases hXne : X.Nonempty
  · exact graphBound_of_nonempty_barrier G (by omega) X hXne (by omega)
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hXne
    subst hXne
    obtain ⟨v₀⟩ := hconn.nonempty
    let C := G.connectedComponentMk v₀
    have hC_univ : C.supp = Set.univ := by
      ext v
      simp only [C, SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact SimpleGraph.ConnectedComponent.sound (hconn v v₀)
    have hC_card : C.supp.ncard = Fintype.card α := by
      rw [hC_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hle := card_comp_le_of_empty_barrier G hX C
    omega

/-- **Connected Large-Order Sharpening (`ν(G) ≤ 2`):**
Every connected graph with `matchingNumber G ≤ 2` and at least `6` vertices has
`graphThreshold G ≤ 2`. -/
theorem graphThreshold_le_two_of_connected_matchingNumber_le_two (G : SimpleGraph α)
    [DecidableRel G.Adj] (hconn : G.Connected) (hν : matchingNumber G ≤ 2)
    (hcard : 6 ≤ Fintype.card α) : graphThreshold G ≤ 2 := by
  classical
  refine graphThreshold_le (by omega) ?_
  obtain ⟨X, hX⟩ := exists_tutteBerge_barrier G
  by_cases hXne : X.Nonempty
  · exact graphBound_of_nonempty_barrier G (by omega) X hXne (by omega)
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hXne
    subst hXne
    obtain ⟨v₀⟩ := hconn.nonempty
    let C := G.connectedComponentMk v₀
    have hC_univ : C.supp = Set.univ := by
      ext v
      simp only [C, SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact SimpleGraph.ConnectedComponent.sound (hconn v v₀)
    have hC_card : C.supp.ncard = Fintype.card α := by
      rw [hC_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hle := card_comp_le_of_empty_barrier G hX C
    omega

/-- **Complete Exact Matching-Number Extremal Theorem (all `m : ℕ`):**
For every `m : ℕ`, the universal extremal graph `K_{2m + 1}` has matching number `m` and stability
threshold `if m ≤ 2 then m + 1 else m`, matching `graphThreshold_le_of_matchingNumber` with zero
gap across all `m ≥ 0`. -/
theorem exists_matchingNumber_graphThreshold_eq (m : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      matchingNumber G = m ∧
      graphThreshold G = if m ≤ 2 then m + 1 else m := by
  refine ⟨2 * m + 1, ⊤, inferInstance, ?_, ?_⟩
  · rw [matchingNumber_top]; omega
  · rw [graphThreshold_top_eq (by omega)]
    split_ifs <;> omega

end MatchingNumberBounds

end Roommates
