import RoommatesGraph.Defs
import RoommatesGraph.Upper
import RoommatesGraph.CompleteLower
import RoommatesGraph.MaxDegBound
import RoommatesGraph.TwoHighDeg
import RoommatesGraph.Bipartite
import RoommatesGraph.FeedbackEdgeThreshold
import RoommatesGraph.OddTripartiteThree
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sharp Two-Tier Degree-Exceedance Bounds, Exact `K(G)^2 ≤ |E(G)|` Edge-Count Law, and Shared-Blocker Extremals (Theorem 56)

This file substantially sharpens the degree-exceedance and edge-count theory of Theorem 51
(`RoommatesGraph.FeedbackEdgeThreshold`), with **no cap on `Δ(G)` or `|V(G)|`**:

1. **Master Local & Global Two-Tier Degree-Exceedance Bounds (Section 1):**
   For every `k ≥ 1`, let `S = {v : k < G.degree v}` and `H = {v : 2 * k ≤ G.degree v} ⊆ S`.
   Combining a maximal mutual-top-`k` matching inside `S`, an `H₁`-proposing Gale–Shapley matching
   between `H₁` and `V \ S`, and a maximal mutual-top-`k` matching on the residual vertices proves:
   * **Local form (`graphBound_of_highDeg_degInGt_add_card`):** if every `u ∈ H` satisfies
     `(S.filter (G.Adj u)).card + H.card ≤ 2 * k`, then `GraphBound G k` (`K(G) ≤ k`), with no
     restriction on `|S|` outside the neighborhoods of `H`.
   * **Global two-tier form (`graphBound_of_card_deg_gt_add_highDeg`):** if `|S| + |H| ≤ 2 * k + 1`,
     then `GraphBound G k`.
   * **Pure `|S|` form (`graphBound_of_card_deg_gt_le`):** if `|S| ≤ k`, then `GraphBound G k`
     (raising Theorem 51a's `3 * |S| ≤ 2 * k + 2` asymptotic constant by `1.5×` from `2 / 3` to
     `1`, strictly improving Theorem 51a for every `k ≥ 3`, and up to `3×` when `|H|` is small;
     at `k = 2`, the separate theorem below raises `2` to `3`).
   * **Small-`k` sharpenings:** `D(1) = 3` (`|{v : 1 < G.degree v}| ≤ 2 → K(G) = 1`, sharp at `K_3`)
     and `|{v : 2 < G.degree v}| ≤ 3 → K(G) ≤ 2` (`graphBound_two_of_card_deg_gt_two_le_three`),
     narrowing `D(2) = min { |{v : 2 < G.degree v}| : K(G) > 2 }` to `{4, 5}`.

2. **Exact `K(G)^2 ≤ |E(G)|` Edge-Count Law & `[1/√2, 1]` Asymptotic Constant (Section 2):**
   Combining the two-tier bound `|S| + |H| ≥ 2 * k + 2` and `|H| ≥ 3` (Theorem 8) with the
   split degree-sum inequality `2 * |E(G)| ≥ (k + 1) * |S| + (3 * k - |S|) * |H|` gives:
   * For every `k ≥ 2`, `|E(G)| < (k + 1) ^ 2 → GraphBound G k` (in particular, `|E(G)| ≤ 15 → K(G) ≤ 3`,
     tripling Theorem 51b's `|E(G)| ≤ 5`).
   * For every graph with `3 ≤ K(G)`, **`K(G) ^ 2 ≤ |E(G)|`** (`3×` sharper in `|E(G)|` than
     Theorem 51b's `K(G)^2 < 3 * |E(G)|`).
   * Unconditionally for every finite simple graph `G`: **`K(G) ^ 2 ≤ |E(G)| + 1`** (attained with
     exact equality at `K_1` and `K_3`) and **`K(G) * (K(G) - 1) ≤ |E(G)|`**.
   * Matching connected lower bound (`exists_connected_card_edgeFinset_le_two_mul_sq`): for every
     `m ≥ 3`, there exists a connected graph (`K_3`, `K_5`, `K_{3,3,3}` with `27` edges and `K = 4`,
     or `K_{2r+1}`) with `|E(G)| ≤ m` and `m < 2 * K(G)^2 + 5 * K(G) + 3`, shrinking the asymptotic
     constant `max { K(G) : |E(G)| ≤ m } / √m` from `[1/2, √3]` to `[1/√2, 1]`.

3. **Explicit Connected Shared-Blocker Family `DegExc.G k` (Section 3):**
   For every `k ≥ 2`, an explicit connected graph on `3 + (2k - 2)(3k - 1)` vertices with
   `|{v : k < G.degree v}| = |{v : 2 * k ≤ G.degree v}| = 2 * k + 1` and exact threshold
   `K(DegExc.G k) = k + 1` (strictly beating `K_{2k+3}`'s `2k + 3` for every `k ≥ 2`), establishing
   `k + 1 ≤ D(k) ≤ 2 * k + 1` for all `k ≥ 1`.
-/

namespace Roommates

/-! ### Section 1: Master Local & Global Two-Tier Degree-Exceedance Bounds -/

section TwoTierDegExceedance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restricted preference profile on a spanning subgraph `B ≤ G`. -/
private def restrictProfileDE {G B : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel B.Adj]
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

omit [DecidableEq V] in
private lemma restrictProfileDE_rank_lt {G B : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : V}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfileDE hBG p).rank i a < (restrictProfileDE hBG p).rank i b := by
  show (if B.Adj i a then _ else _) < (if B.Adj i b then _ else _)
  rw [if_pos ha, if_pos hb]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
    intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
  · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt hlt)⟩

private lemma oneStable_partner_of_prefers_de {G B : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G)
    {ν : Matching V} (hν_acc : IsAcceptable B ν)
    (hν_stab : IsKStable B (restrictProfileDE hBG p).rank 1 ν)
    {x y : V} (hBxy : B.Adj x y) (hpref : p.rank x y < p.rank x (ν.val x)) :
    ν.val y ≠ y ∧ p.rank y (ν.val y) ≤ p.rank y x := by
  have hne : ν.val x ≠ y := fun h ↦ by rw [h] at hpref; omega
  have h1x : (restrictProfileDE hBG p).rank x y + 1 ≤
      (restrictProfileDE hBG p).rank x (ν.val x) := by
    by_cases hfx : ν.val x = x
    · rw [hfx, (restrictProfileDE hBG p).rank_self]
      have := (restrictProfileDE hBG p).rank_le x y hBxy; omega
    · have hlt := restrictProfileDE_rank_lt hBG p hBxy ((hν_acc x).resolve_left hfx) hpref
      omega
  have hny : ν.val y ≠ y := by
    intro hfy
    apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
    rw [hfy, (restrictProfileDE hBG p).rank_self]
    have := (restrictProfileDE hBG p).rank_le y x hBxy.symm; omega
  refine ⟨hny, ?_⟩
  by_contra hgt
  push_neg at hgt
  apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
  have hlt := restrictProfileDE_rank_lt hBG p hBxy.symm ((hν_acc y).resolve_left hny) hgt
  omega

/-- Generic `1`-stable bipartite matching between disjoint sets `T` and `J` in `G`. -/
private lemma exists_bipartite_matching_de {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (T J : Finset V) (hdisj : Disjoint T J) :
    ∃ μB : Matching V,
      IsAcceptable G μB ∧
      (∀ x, μB.val x ≠ x → (x ∈ T ∧ μB.val x ∈ J) ∨ (x ∈ J ∧ μB.val x ∈ T)) ∧
      (∀ u ∈ T, ∀ v ∈ J, G.Adj u v → p.rank u v < p.rank u (μB.val u) →
        μB.val v ∈ T.erase u ∧ p.rank v (μB.val v) ≤ p.rank v u) := by
  classical
  let B : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ T ∧ v ∈ J) ∨ (v ∈ T ∧ u ∈ J))
      symm := fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩
      loopless := fun u ⟨h, _⟩ ↦ G.loopless u h }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  have hBcol : ∀ u v, B.Adj u v → decide (u ∈ T) ≠ decide (v ∈ T) := by
    intro u v ⟨_, hc⟩
    rcases hc with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hv' : v ∉ T := Finset.disjoint_right.mp hdisj hv
      simp [hu, hv']
    · have hu' : u ∉ T := Finset.disjoint_right.mp hdisj hu
      simp [hu', hv]
  obtain ⟨μB, hμB_acc, hμB_stab⟩ :=
    graphBound_one_of_bipartite (G := B) (fun x ↦ decide (x ∈ T)) hBcol (restrictProfileDE hBG p)
  have hμB_accG : IsAcceptable G μB := fun x ↦ (hμB_acc x).imp id (fun h ↦ hBG h)
  refine ⟨μB, hμB_accG, ?_, ?_⟩
  · intro x hx
    rcases ((hμB_acc x).resolve_left hx).2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩
  · intro u hu v hv hadj hpref
    have hBuv : B.Adj u v := ⟨hadj, Or.inl ⟨hu, hv⟩⟩
    obtain ⟨hmv, hle⟩ :=
      oneStable_partner_of_prefers_de hBG p hμB_acc ⟨hμB_acc, hμB_stab⟩ hBuv hpref
    have hBvm : B.Adj v (μB.val v) := (hμB_acc v).resolve_left hmv
    have hmvT : μB.val v ∈ T := by
      rcases hBvm.2 with ⟨hvT, _⟩ | ⟨hmvT, _⟩
      · exact absurd hvT (Finset.disjoint_right.mp hdisj hv)
      · exact hmvT
    have hmv_ne : μB.val v ≠ u := by
      intro hEq
      have : μB.val u = v := by rw [← hEq, μB.2 v]
      rw [this] at hpref; omega
    exact ⟨Finset.mem_erase.mpr ⟨hmv_ne, hmvT⟩, hle⟩

omit [DecidableEq V] in
/-- Exact count of neighbors strictly better than `μ s`: `p.rank s (μ s) = |Better| + 1`. -/
private lemma rank_eq_card_better_add_one_de {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ : Matching V} (hacc : IsAcceptable G μ) (s : V) :
    p.rank s (μ.val s) =
      ((G.neighborFinset s).filter fun x ↦ p.rank s x < p.rank s (μ.val s)).card + 1 := by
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
    have himg : ((G.neighborFinset s).filter fun x ↦ p.rank s x < r).image (p.rank s) =
        Finset.Ico 1 r := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨x, ⟨hxN, hxr⟩, rfl⟩
        exact ⟨p.rank_pos s x ((SimpleGraph.mem_neighborFinset G s x).mp hxN), hxr⟩
      · rintro ⟨ht1, htr⟩
        have ht_mem : t ∈ (G.neighborFinset s).image (p.rank s) := by
          rw [himg_eq]; exact Finset.mem_Icc.mpr ⟨ht1, by omega⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht_mem
        exact ⟨x, ⟨hx, htr⟩, rfl⟩
    have hcard : ((G.neighborFinset s).filter fun x ↦ p.rank s x < r).card =
        (Finset.Ico 1 r).card := by
      rw [← himg, Finset.card_image_of_injOn]
      intro x hx y hy hxy
      exact p.rank_inj s x y
        ((SimpleGraph.mem_neighborFinset G s x).mp (Finset.mem_filter.mp hx).1)
        ((SimpleGraph.mem_neighborFinset G s y).mp (Finset.mem_filter.mp hy).1) hxy
    rw [hcard, Nat.card_Ico]; omega

/-- Existence of a maximal mutual-top-`k` matching supported inside a vertex set `A`. -/
private lemma exists_max_mutual_topK_in_de {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (A : Finset V) :
    ∃ μ₀ : Matching V,
      IsAcceptable G μ₀ ∧
      (∀ x, μ₀.val x ≠ x → x ∈ A) ∧
      (∀ x, μ₀.val x ≠ x → p.rank x (μ₀.val x) ≤ k) ∧
      (∀ u ∈ A, ∀ v ∈ A, μ₀.val u = u → μ₀.val v = v → G.Adj u v →
        ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k)) := by
  classical
  let Good : Matching V → Prop := fun μ ↦
    IsAcceptable G μ ∧ (∀ x, μ.val x ≠ x → x ∈ A) ∧ (∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k)
  let f : Matching V → ℕ := fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching V)).filter Good).Nonempty :=
    ⟨emptyMatching V, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := Finset.exists_max_image _ f hne
  have hgood := (Finset.mem_filter.mp hμ₀_mem).2
  refine ⟨μ₀, hgood.1, hgood.2.1, hgood.2.2, ?_⟩
  intro u huA v hvA hfu hfv huv ⟨hru, hrv⟩
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hother : ∀ x, x ≠ u → x ≠ v → μ₀.val x ≠ u ∧ μ₀.val x ≠ v := by
    intro x hxu hxv
    refine ⟨fun h ↦ hxu ?_, fun h ↦ hxv ?_⟩
    · have := μ₀.2 x; rw [h, hfu] at this; exact this.symm
    · have := μ₀.2 x; rw [h, hfv] at this; exact this.symm
  let ν : Equiv.Perm V := Equiv.swap u v * μ₀.val
  have hνu : ν u = v := by show Equiv.swap u v (μ₀.val u) = v; rw [hfu, Equiv.swap_apply_left]
  have hνv : ν v = u := by show Equiv.swap u v (μ₀.val v) = u; rw [hfv, Equiv.swap_apply_right]
  have hνx : ∀ x, x ≠ u → x ≠ v → ν x = μ₀.val x := fun x hxu hxv ↦ by
    show Equiv.swap u v (μ₀.val x) = μ₀.val x
    exact Equiv.swap_apply_of_ne_of_ne (hother x hxu hxv).1 (hother x hxu hxv).2
  have hνinv : Function.Involutive ν := by
    intro x
    by_cases hxu : x = u
    · rw [hxu, hνu, hνv]
    by_cases hxv : x = v
    · rw [hxv, hνv, hνu]
    rw [hνx x hxu hxv, hνx _ (hother x hxu hxv).1 (hother x hxu hxv).2, μ₀.2]
  let μ' : Matching V := ⟨ν, hνinv⟩
  have hgood' : Good μ' := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · show ν x = x ∨ G.Adj x (ν x)
      by_cases hxu : x = u
      · right; rw [hxu, hνu]; exact huv
      by_cases hxv : x = v
      · right; rw [hxv, hνv]; exact huv.symm
      rw [hνx x hxu hxv]; exact hgood.1 x
    · by_cases hxu : x = u
      · exact hxu ▸ huA
      by_cases hxv : x = v
      · exact hxv ▸ hvA
      change ν x ≠ x at hx; rw [hνx x hxu hxv] at hx
      exact hgood.2.1 x hx
    · by_cases hxu : x = u
      · show p.rank x (ν x) ≤ k; rw [hxu, hνu]; exact hru
      by_cases hxv : x = v
      · show p.rank x (ν x) ≤ k; rw [hxv, hνv]; exact hrv
      change ν x ≠ x at hx; rw [hνx x hxu hxv] at hx
      show p.rank x (ν x) ≤ k; rw [hνx x hxu hxv]; exact hgood.2.2 x hx
  have hsub : (Finset.univ.filter fun x ↦ μ₀.val x ≠ x) ⊂
      (Finset.univ.filter fun x ↦ μ'.val x ≠ x) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show ν u ≠ u; rw [hνu]; exact hne_uv.symm⟩,
        fun h ↦ (Finset.mem_filter.mp h).2 hfu⟩
    · intro x hx
      have hxm := (Finset.mem_filter.mp hx).2
      have hxu : x ≠ u := fun h ↦ hxm (h ▸ hfu)
      have hxv : x ≠ v := fun h ↦ hxm (h ▸ hfv)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show ν x ≠ x; rw [hνx x hxu hxv]; exact hxm
  have hlt := Finset.card_lt_card hsub
  have hle : (Finset.univ.filter fun x ↦ μ'.val x ≠ x).card ≤
      (Finset.univ.filter fun x ↦ μ₀.val x ≠ x).card :=
    hμ₀_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)
  omega

/-- Core rank bound for Gale–Shapley `μB` between `T ⊆ S` and `J = V \ S`:
every `u ∈ T` satisfies `p.rank u (μB u) ≤ (S.filter (G.Adj u)).card + T.card`. -/
private lemma rank_le_degInS_add_card_de {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {S T : Finset V}
    {μB : Matching V} (hμB_acc : IsAcceptable G μB)
    (hμB_pref : ∀ u ∈ T, ∀ v ∈ Finset.univ \ S, G.Adj u v → p.rank u v < p.rank u (μB.val u) →
      μB.val v ∈ T.erase u ∧ p.rank v (μB.val v) ≤ p.rank v u)
    {u : V} (huT : u ∈ T) :
    p.rank u (μB.val u) ≤ (S.filter (G.Adj u)).card + T.card := by
  classical
  let Better : Finset V := (G.neighborFinset u).filter fun x ↦ p.rank u x < p.rank u (μB.val u)
  have hrk : p.rank u (μB.val u) = Better.card + 1 :=
    rank_eq_card_better_add_one_de p hμB_acc u
  let B_in : Finset V := Better.filter fun x ↦ x ∈ S
  let B_out : Finset V := Better.filter fun x ↦ x ∉ S
  have hB_split : Better.card = B_in.card + B_out.card := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := Better) (p := fun x ↦ x ∈ S)
    exact this.symm
  have hB_in_le : B_in.card ≤ (S.filter (G.Adj u)).card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    have hxB := (Finset.mem_filter.mp hx).1
    have hxS := (Finset.mem_filter.mp hx).2
    have hxAdj := (SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_filter.mp hxB).1
    exact Finset.mem_filter.mpr ⟨hxS, hxAdj⟩
  have hB_out_le : B_out.card ≤ (T.erase u).card := by
    have himg : B_out.image μB.val ⊆ T.erase u := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      have hvB := (Finset.mem_filter.mp hv).1
      have hvnotS := (Finset.mem_filter.mp hv).2
      have hvAdj := (SimpleGraph.mem_neighborFinset G u v).mp (Finset.mem_filter.mp hvB).1
      have hvPref := (Finset.mem_filter.mp hvB).2
      exact (hμB_pref u huT v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnotS⟩) hvAdj hvPref).1
    have hinj : Function.Injective μB.val := μB.val.injective
    have hcard_eq : (B_out.image μB.val).card = B_out.card :=
      Finset.card_image_of_injective B_out hinj
    rw [← hcard_eq]
    exact Finset.card_le_card himg
  have her : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem huT
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, huT⟩
  omega

/-- **Core Three-Stage Construction:** given `k ≥ 1`, `S = {v : k < G.degree v}`,
`H = {v : 2 * k ≤ G.degree v}`, a maximal `M_k`-matching `ν₁` inside `S`, and a Gale–Shapley
matching `μB` between `H₁ = {u ∈ H : ν₁ u = u}` and `V \ S`: if every `u ∈ H₁` satisfies
`p.rank u (μB u) ≤ 2 * k`, then extending `ν₁ ∪ μB` by a maximal `M_k`-matching on the residual
vertices produces a `k`-stable matching on `G`. -/
private lemma exists_kStable_of_bipartite_rank_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    {ν₁ μB : Matching V}
    (hν₁_acc : IsAcceptable G ν₁)
    (hν₁_supp : ∀ x, ν₁.val x ≠ x → k < G.degree x)
    (hν₁_rk : ∀ x, ν₁.val x ≠ x → p.rank x (ν₁.val x) ≤ k)
    (hν₁_max : ∀ u v, k < G.degree u → k < G.degree v → ν₁.val u = u → ν₁.val v = v →
      G.Adj u v → ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k))
    (hμB_acc : IsAcceptable G μB)
    (hμB_supp : ∀ x, μB.val x ≠ x →
      ((2 * k ≤ G.degree x ∧ ν₁.val x = x) ∧ G.degree (μB.val x) ≤ k) ∨
      (G.degree x ≤ k ∧ (2 * k ≤ G.degree (μB.val x) ∧ ν₁.val (μB.val x) = μB.val x)))
    (hμB_pref : ∀ u v, 2 * k ≤ G.degree u → ν₁.val u = u → G.degree v ≤ k → G.Adj u v →
      p.rank u v < p.rank u (μB.val u) → μB.val v ≠ v ∧ p.rank v (μB.val v) ≤ p.rank v u)
    (hμB_rk : ∀ u, 2 * k ≤ G.degree u → ν₁.val u = u → p.rank u (μB.val u) ≤ 2 * k) :
    ∃ μ : Matching V, IsKStable G p.rank k μ := by
  classical
  have hdisj1 : ∀ x, μB.val x ≠ x → ν₁.val x = x := by
    intro x hx
    rcases hμB_supp x hx with ⟨⟨_, hfix⟩, _⟩ | ⟨hdeg, _⟩
    · exact hfix
    · by_contra hmv
      have := hν₁_supp x hmv
      omega
  let μ₁ : Matching V := unionDisjoint ν₁ μB hdisj1
  have hμ₁_acc : IsAcceptable G μ₁ := isAcceptable_unionDisjoint hdisj1 hν₁_acc hμB_acc
  -- Residual set `R`: all vertices fixed by `ν₁` that are NOT in `H₁` and NOT moved by `μB`.
  let R : Finset V := Finset.univ.filter fun x ↦
    ν₁.val x = x ∧ μB.val x = x ∧ G.degree x < 2 * k
  obtain ⟨ν₂, hν₂_acc, hν₂_supp, hν₂_rk, hν₂_max⟩ := exists_max_mutual_topK_in_de p k R
  have hdisj2 : ∀ x, ν₂.val x ≠ x → μ₁.val x = x := by
    intro x hx
    have hxR := Finset.mem_filter.mp (hν₂_supp x hx)
    rw [unionDisjoint_apply_of_fixed hdisj1 hxR.2.1]
    exact hxR.2.2.1
  let μ : Matching V := unionDisjoint μ₁ ν₂ hdisj2
  have hμ_acc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj2 hμ₁_acc hν₂_acc
  refine ⟨μ, hμ_acc, ?_⟩
  intro x y ⟨hxy, hne, hrx, hry⟩
  -- Helper: any vertex with `p.rank v (μ v) ≤ k` cannot `k`-block.
  have hno_le_k : ∀ u v, G.Adj u v → p.rank u (μ.val u) ≤ k →
      ¬ (p.rank u v + k ≤ p.rank u (μ.val u)) := by
    intro u v huv hle hblk
    have := p.rank_pos u v huv
    omega
  -- Check if either endpoint was matched by `ν₁` (`rank ≤ k`).
  by_cases hx1 : ν₁.val x ≠ x
  · have hμx : μ.val x = ν₁.val x := by
      have hμ₁x : μ₁.val x = ν₁.val x := unionDisjoint_apply_of_moved hdisj1 hx1
      rw [unionDisjoint_apply_of_moved hdisj2 (by rw [hμ₁x]; exact hx1), hμ₁x]
    exact hno_le_k x y hxy (by rw [hμx]; exact hν₁_rk x hx1) hrx
  by_cases hy1 : ν₁.val y ≠ y
  · have hμy : μ.val y = ν₁.val y := by
      have hμ₁y : μ₁.val y = ν₁.val y := unionDisjoint_apply_of_moved hdisj1 hy1
      rw [unionDisjoint_apply_of_moved hdisj2 (by rw [hμ₁y]; exact hy1), hμ₁y]
    exact hno_le_k y x hxy.symm (by rw [hμy]; exact hν₁_rk y hy1) hry
  push_neg at hx1 hy1
  -- Check if either endpoint was matched by `ν₂` (`rank ≤ k`).
  by_cases hx2 : ν₂.val x ≠ x
  · have hμx : μ.val x = ν₂.val x :=
      unionDisjoint_apply_of_fixed hdisj2 (hdisj2 x hx2)
    exact hno_le_k x y hxy (by rw [hμx]; exact hν₂_rk x hx2) hrx
  by_cases hy2 : ν₂.val y ≠ y
  · have hμy : μ.val y = ν₂.val y :=
      unionDisjoint_apply_of_fixed hdisj2 (hdisj2 y hy2)
    exact hno_le_k y x hxy.symm (by rw [hμy]; exact hν₂_rk y hy2) hry
  push_neg at hx2 hy2
  -- Check if either endpoint has `G.degree ≤ k` AND is moved by `μB` (`rank ≤ deg ≤ k`).
  have hμ_eq_μB : ∀ v, ν₁.val v = v → ν₂.val v = v → μ.val v = μB.val v := by
    intro v hv1 hv2
    have hμ₁v : μ₁.val v = μB.val v := unionDisjoint_apply_of_fixed hdisj1 hv1
    by_cases hmv : μ₁.val v = v
    · rw [unionDisjoint_apply_of_fixed hdisj2 hmv, hv2, ← hμ₁v, hmv]
    · rw [unionDisjoint_apply_of_moved hdisj2 hmv, hμ₁v]
  have hμx : μ.val x = μB.val x := hμ_eq_μB x hx1 hx2
  have hμy : μ.val y = μB.val y := hμ_eq_μB y hy1 hy2
  by_cases hxmL : G.degree x ≤ k ∧ μB.val x ≠ x
  · have hadj : G.Adj x (μ.val x) := (hμ_acc x).resolve_left (by rw [hμx]; exact hxmL.2)
    exact hno_le_k x y hxy (le_trans (p.rank_le x (μ.val x) hadj) hxmL.1) hrx
  by_cases hymL : G.degree y ≤ k ∧ μB.val y ≠ y
  · have hadj : G.Adj y (μ.val y) := (hμ_acc y).resolve_left (by rw [hμy]; exact hymL.2)
    exact hno_le_k y x hxy.symm (le_trans (p.rank_le y (μ.val y) hadj) hymL.1) hry
  -- Every remaining vertex `v ∈ {x, y}` has `p.rank v (μ v) ≤ 2 * k`.
  have hrank_le_2k : ∀ v, ν₁.val v = v → μ.val v = μB.val v →
      ¬ (G.degree v ≤ k ∧ μB.val v ≠ v) → p.rank v (μ.val v) ≤ 2 * k := by
    intro v hv1 hμv hnot
    by_cases hhi : 2 * k ≤ G.degree v
    · rw [hμv]; exact hμB_rk v hhi hv1
    · push_neg at hhi
      have hfix : μB.val v = v := by
        by_contra hmv
        rcases hμB_supp v hmv with ⟨⟨h2k, _⟩, _⟩ | ⟨hdeg, _⟩
        · omega
        · exact hnot ⟨hdeg, hmv⟩
      rw [hμv, hfix, p.rank_self]
      omega
  have hrx2k : p.rank x (μ.val x) ≤ 2 * k := hrank_le_2k x hx1 hμx hxmL
  have hry2k : p.rank y (μ.val y) ≤ 2 * k := hrank_le_2k y hy1 hμy hymL
  -- Now split on whether `x, y` lie in `S` (`k < degree`) or `V \ S` (`degree ≤ k`).
  by_cases hxS : k < G.degree x
  · by_cases hyS : k < G.degree y
    · -- Both `x, y ∈ S`, fixed by `ν₁`, and both have `rank ≤ 2 * k`.
      exact hν₁_max x y hxS hyS hx1 hy1 hxy ⟨by omega, by omega⟩
    · -- `x ∈ S`, `y ∈ V \ S` (hence `μB y = y`).
      push_neg at hyS
      have hyB : μB.val y = y := by
        by_contra hmv; exact hymL ⟨hyS, hmv⟩
      have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy1, hyB, by omega⟩
      by_cases hxH : 2 * k ≤ G.degree x
      · -- `x ∈ H₁` and `y ∈ V \ S` is fixed by `μB`: contradicts Gale–Shapley `hμB_pref`!
        have hlt : p.rank x y < p.rank x (μB.val x) := by rw [← hμx]; omega
        have hmv := (hμB_pref x y hxH hx1 hyS hxy hlt).1
        exact hmv hyB
      · -- `x ∈ S \ H` (so `μB x = x`), hence `x, y ∈ R` and both fixed by `ν₂`!
        push_neg at hxH
        have hxB : μB.val x = x := by
          by_contra hmv
          rcases hμB_supp x hmv with ⟨⟨h2k, _⟩, _⟩ | ⟨hdeg, _⟩ <;> omega
        have hxR : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, hxB, hxH⟩
        exact hν₂_max x hxR y hyR hx2 hy2 hxy ⟨by omega, by omega⟩
  · push_neg at hxS
    have hxB : μB.val x = x := by
      by_contra hmv; exact hxmL ⟨hxS, hmv⟩
    have hxR : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1, hxB, by omega⟩
    by_cases hyS : k < G.degree y
    · by_cases hyH : 2 * k ≤ G.degree y
      · have hlt : p.rank y x < p.rank y (μB.val y) := by rw [← hμy]; omega
        have hmv := (hμB_pref y x hyH hy1 hxS hxy.symm hlt).1
        exact hmv hxB
      · push_neg at hyH
        have hyB : μB.val y = y := by
          by_contra hmv
          rcases hμB_supp y hmv with ⟨⟨h2k, _⟩, _⟩ | ⟨hdeg, _⟩ <;> omega
        have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy1, hyB, hyH⟩
        exact hν₂_max x hxR y hyR hx2 hy2 hxy ⟨by omega, by omega⟩
    · push_neg at hyS
      have hyB : μB.val y = y := by
        by_contra hmv; exact hymL ⟨hyS, hmv⟩
      have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy1, hyB, by omega⟩
      exact hν₂_max x hxR y hyR hx2 hy2 hxy ⟨by omega, by omega⟩

/-- **Master Local Two-Tier Degree-Exceedance Bound (Theorem 56a):**
for `k ≥ 1`, let `S = {v : k < G.degree v}` and `H = {v : 2 * k ≤ G.degree v}`. If every
high-degree vertex `u ∈ H` has `(S.filter (G.Adj u)).card + H.card ≤ 2 * k`, then `GraphBound G k`
(with no cap on `Δ(G)`, `|V(G)|`, or `|S|`). -/
theorem graphBound_of_highDeg_degInGt_add_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hloc : ∀ u : V, 2 * k ≤ G.degree u →
      ((Finset.univ.filter fun v : V ↦ k < G.degree v).filter (G.Adj u)).card +
        (Finset.univ.filter fun v : V ↦ 2 * k ≤ G.degree v).card ≤ 2 * k) :
    GraphBound G k := by
  classical
  intro p
  let S : Finset V := Finset.univ.filter fun v ↦ k < G.degree v
  let H : Finset V := Finset.univ.filter fun v ↦ 2 * k ≤ G.degree v
  obtain ⟨ν₁, hν₁_acc, hν₁_supp, hν₁_rk, hν₁_max⟩ := exists_max_mutual_topK_in_de p k S
  let H₁ : Finset V := H.filter fun u ↦ ν₁.val u = u
  have hH₁_sub_H : H₁ ⊆ H := Finset.filter_subset _ _
  have hH₁_sub_S : H₁ ⊆ S := fun u hu ↦ by
    have huH := hH₁_sub_H hu
    have hdeg := (Finset.mem_filter.mp huH).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
  have hdisj : Disjoint H₁ (Finset.univ \ S) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (hH₁_sub_S hx1)
  obtain ⟨μB, hμB_acc, hμB_supp, hμB_pref⟩ :=
    exists_bipartite_matching_de p H₁ (Finset.univ \ S) hdisj
  refine exists_kStable_of_bipartite_rank_le p hk hν₁_acc
    (fun x hx ↦ (Finset.mem_filter.mp (hν₁_supp x hx)).2)
    hν₁_rk
    (fun u v hu hv hfu hfv huv ↦
      hν₁_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
              v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩) hfu hfv huv)
    hμB_acc ?_ ?_ ?_
  · intro x hx
    rcases hμB_supp x hx with ⟨hxH₁, hmx⟩ | ⟨hxout, hmxH₁⟩
    · left
      have hxH := Finset.mem_filter.mp hxH₁
      have hdeg := (Finset.mem_filter.mp hxH.1).2
      have hnotS := (Finset.mem_sdiff.mp hmx).2
      have hdegm : G.degree (μB.val x) ≤ k := by
        by_contra hgt; push_neg at hgt
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact ⟨⟨hdeg, hxH.2⟩, hdegm⟩
    · right
      have hnotS := (Finset.mem_sdiff.mp hxout).2
      have hdegx : G.degree x ≤ k := by
        by_contra hgt; push_neg at hgt
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have hmH := Finset.mem_filter.mp hmxH₁
      exact ⟨hdegx, (Finset.mem_filter.mp hmH.1).2, hmH.2⟩
  · intro u v hu2k hfu hvdeg huv hlt
    have huH₁ : u ∈ H₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu2k⟩, hfu⟩
    have hvout : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h ↦ by
      have := (Finset.mem_filter.mp h).2; omega⟩
    obtain ⟨hmv, hle⟩ := hμB_pref u huH₁ v hvout huv hlt
    have hmv_ne : μB.val v ≠ v := by
      intro heq
      rw [heq] at hmv
      have hvH₁ := (Finset.mem_erase.mp hmv).2
      exact (Finset.mem_sdiff.mp hvout).2 (hH₁_sub_S hvH₁)
    exact ⟨hmv_ne, hle⟩
  · intro u hu2k hfu
    have huH₁ : u ∈ H₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu2k⟩, hfu⟩
    have h1 := rank_le_degInS_add_card_de p hμB_acc hμB_pref huH₁
    have h2 : H₁.card ≤ H.card := Finset.card_le_card hH₁_sub_H
    have h3 : (S.filter (G.Adj u)).card + H.card ≤ 2 * k := hloc u hu2k
    omega

/-- Threshold form of `graphBound_of_highDeg_degInGt_add_card`. -/
theorem graphThreshold_le_of_highDeg_degInGt_add_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hloc : ∀ u : V, 2 * k ≤ G.degree u →
      ((Finset.univ.filter fun v : V ↦ k < G.degree v).filter (G.Adj u)).card +
        (Finset.univ.filter fun v : V ↦ 2 * k ≤ G.degree v).card ≤ 2 * k) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_highDeg_degInGt_add_card hk hloc)

/-- **Master Global Two-Tier Degree-Exceedance Bound (Theorem 56a):**
for `k ≥ 1`, if `|{v : k < G.degree v}| + |{v : 2 * k ≤ G.degree v}| ≤ 2 * k + 1`, then
`GraphBound G k` (strictly improving Theorem 51a's `3 * |S| ≤ 2 * k + 2`). -/
theorem graphBound_of_card_deg_gt_add_highDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hsum : (Finset.univ.filter fun v : V ↦ k < G.degree v).card +
        (Finset.univ.filter fun v : V ↦ 2 * k ≤ G.degree v).card ≤ 2 * k + 1) :
    GraphBound G k := by
  refine graphBound_of_highDeg_degInGt_add_card hk fun u hu2k ↦ ?_
  let S : Finset V := Finset.univ.filter fun v ↦ k < G.degree v
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩
  have hsub : S.filter (G.Adj u) ⊆ S.erase u := fun v hv ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hv).2).symm, (Finset.mem_filter.mp hv).1⟩
  have hle : (S.filter (G.Adj u)).card ≤ S.card - 1 := by
    simpa [Finset.card_erase_of_mem huS] using Finset.card_le_card hsub
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
  change (S.filter (G.Adj u)).card + (Finset.univ.filter fun v : V ↦ 2 * k ≤ G.degree v).card ≤ 2 * k
  change S.card + (Finset.univ.filter fun v : V ↦ 2 * k ≤ G.degree v).card ≤ 2 * k + 1 at hsum
  omega

/-- Threshold form of `graphBound_of_card_deg_gt_add_highDeg`. -/
theorem graphThreshold_le_of_card_deg_gt_add_highDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hsum : (Finset.univ.filter fun v : V ↦ k < G.degree v).card +
        (Finset.univ.filter fun v : V ↦ 2 * k ≤ G.degree v).card ≤ 2 * k + 1) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_card_deg_gt_add_highDeg hk hsum)

/-- **Improved Pure Degree-Exceedance Bound (Theorem 56a):**
for every `k ≥ 1`, if at most `k` vertices have degree `> k`, then `GraphBound G k`
(raising Theorem 51a's asymptotic constant from `2 / 3` to `1` — a factor of `3 / 2`
asymptotically, strictly improving Theorem 51a for every `k ≥ 3`; at `k = 2`,
`graphBound_two_of_card_deg_gt_two_le_three` separately raises `2` to `3`). -/
theorem graphBound_of_card_deg_gt_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hcard : (Finset.univ.filter fun v : V ↦ k < G.degree v).card ≤ k) :
    GraphBound G k := by
  refine graphBound_of_card_deg_gt_add_highDeg hk ?_
  have hsub : (Finset.univ.filter fun v : V ↦ 2 * k ≤ G.degree v) ⊆
      (Finset.univ.filter fun v : V ↦ k < G.degree v) := fun v hv ↦ by
    have := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
  have hHle := Finset.card_le_card hsub
  omega

/-- Threshold form of `graphBound_of_card_deg_gt_le`. -/
theorem graphThreshold_le_of_card_deg_gt_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hcard : (Finset.univ.filter fun v : V ↦ k < G.degree v).card ≤ k) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_card_deg_gt_le hk hcard)

omit [DecidableEq V] in
/-- **Exact `k = 1` degree-exceedance threshold (`D(1) = 3`):**
if at most `2` vertices have degree `> 1`, then `graphThreshold G = 1` (sharp at `K_3`). -/
theorem graphThreshold_eq_one_of_card_deg_gt_one_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : (Finset.univ.filter fun v : V ↦ 1 < G.degree v).card ≤ 2) :
    graphThreshold G = 1 := by
  have hgb : GraphBound G 1 := by
    refine graphBound_of_two_high_degree (le_refl 1)
      (Finset.univ.filter fun v : V ↦ 1 < G.degree v) hcard fun v hv ↦ ?_
    have : ¬ 1 < G.degree v := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    omega
  exact le_antisymm (graphThreshold_le (le_refl 1) hgb) (Nat.succ_le_of_lt (graphThreshold_spec G).1)

/-- **Sharp `k = 2` degree-exceedance bound (`D(2) ≥ 4`):**
if at most `3` vertices have degree `> 2`, then `GraphBound G 2` (with no cap on `Δ(G)` or `|V(G)|`).
Combined with `K_5` (and `DegExc.G 2`), this narrows `D(2)` from `[3, 5]` to `{4, 5}`. -/
theorem graphBound_two_of_card_deg_gt_two_le_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : (Finset.univ.filter fun v : V ↦ 2 < G.degree v).card ≤ 3) :
    GraphBound G 2 := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ 2 < G.degree v
  let H : Finset V := Finset.univ.filter fun v ↦ 4 ≤ G.degree v
  have hH_sub_S : H ⊆ S := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, by have := (Finset.mem_filter.mp hv).2; omega⟩
  by_cases hH2 : H.card ≤ 2
  · refine graphBound_of_two_high_degree (by omega) H hH2 fun v hv ↦ ?_
    have : ¬ 4 ≤ G.degree v := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    omega
  -- Now `H.card = 3`, `S.card = 3`, so `H = S`.
  have hS_le3 : S.card ≤ 3 := hcard
  have hH_le_S : H.card ≤ S.card := Finset.card_le_card hH_sub_S
  have hS3 : S.card = 3 := by omega
  have hH_eq_S : H = S := Finset.eq_of_subset_of_card_le hH_sub_S (by omega)
  have hnotS_deg2 : ∀ x, x ∉ S → G.degree x ≤ 2 := fun x hx ↦ by
    have : ¬ 2 < G.degree x := fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    omega
  intro p
  obtain ⟨ν₁, hν₁_acc, hν₁_supp, hν₁_rk, hν₁_max⟩ := exists_max_mutual_topK_in_de p 2 S
  let H₁ : Finset V := H.filter fun u ↦ ν₁.val u = u
  have hH₁_sub_S : H₁ ⊆ S := fun u hu ↦ hH_sub_S (Finset.filter_subset _ _ hu)
  have hdisj : Disjoint H₁ (Finset.univ \ S) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (hH₁_sub_S hx1)
  obtain ⟨μB, hμB_acc, hμB_supp, hμB_pref⟩ :=
    exists_bipartite_matching_de p H₁ (Finset.univ \ S) hdisj
  -- If every `u ∈ H₁` already has `p.rank u (μB u) ≤ 4`, done immediately!
  by_cases hall4 : ∀ u ∈ H₁, p.rank u (μB.val u) ≤ 4
  · refine exists_kStable_of_bipartite_rank_le p (k := 2) (by omega) hν₁_acc
      (fun x hx ↦ (Finset.mem_filter.mp (hν₁_supp x hx)).2)
      hν₁_rk
      (fun u v hu hv hfu hfv huv ↦
        hν₁_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
                v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩) hfu hfv huv)
      hμB_acc ?_ ?_ ?_
    · intro x hx
      rcases hμB_supp x hx with ⟨hxH₁, hmx⟩ | ⟨hxout, hmxH₁⟩
      · left
        have hxH := Finset.mem_filter.mp hxH₁
        exact ⟨⟨(Finset.mem_filter.mp hxH.1).2, hxH.2⟩, hnotS_deg2 _ (Finset.mem_sdiff.mp hmx).2⟩
      · right
        have hmH := Finset.mem_filter.mp hmxH₁
        exact ⟨hnotS_deg2 x (Finset.mem_sdiff.mp hxout).2, (Finset.mem_filter.mp hmH.1).2, hmH.2⟩
    · intro u v hu4 hfu hvdeg huv hlt
      have huH₁ : u ∈ H₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu4⟩, hfu⟩
      have hvout : v ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h ↦ by have := (Finset.mem_filter.mp h).2; omega⟩
      obtain ⟨hmv, hle⟩ := hμB_pref u huH₁ v hvout huv hlt
      have hmv_ne : μB.val v ≠ v := by
        intro heq; rw [heq] at hmv
        exact (Finset.mem_sdiff.mp hvout).2 (hH₁_sub_S (Finset.mem_erase.mp hmv).2)
      exact ⟨hmv_ne, hle⟩
    · intro u hu4 hfu
      exact hall4 u (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu4⟩, hfu⟩)
  -- Otherwise some `u ∈ H₁` has `p.rank u (μB u) ≥ 5`, forcing `H₁ = S` (`ν₁ = id`) and
  -- `p.rank u (μB u) = 5`, with `u` adjacent to both other vertices `v, w ∈ S` AND to `μB v, μB w`.
  push_neg at hall4
  obtain ⟨u, huH₁, hu_gt4⟩ := hall4
  have huS : u ∈ S := hH₁_sub_S huH₁
  have hrk_u_le : p.rank u (μB.val u) ≤ (S.filter (G.Adj u)).card + H₁.card :=
    rank_le_degInS_add_card_de p hμB_acc hμB_pref huH₁
  have hdegS_u_le : (S.filter (G.Adj u)).card ≤ 2 := by
    have hsub : S.filter (G.Adj u) ⊆ S.erase u := fun x hx ↦
      Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hx).2).symm, (Finset.mem_filter.mp hx).1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem huS, hS3] at this
    exact this
  have hH₁_le3 : H₁.card ≤ 3 := le_trans (Finset.card_le_card hH₁_sub_S) (by omega)
  have hH₁_eq3 : H₁.card = 3 := by omega
  have hH₁_eq_S : H₁ = S := Finset.eq_of_subset_of_card_le hH₁_sub_S (by omega)
  have hν₁_fix_S : ∀ x ∈ S, ν₁.val x = x := fun x hx ↦ by
    have hx' : x ∈ H₁ := hH₁_eq_S.symm ▸ hx
    exact (Finset.mem_filter.mp hx').2
  have hno_M2_S : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ¬ (p.rank a b ≤ 2 ∧ p.rank b a ≤ 2) :=
    fun a ha b hb hab ↦ hν₁_max a ha b hb (hν₁_fix_S a ha) (hν₁_fix_S b hb) hab
  have hu_eq5 : p.rank u (μB.val u) = 5 := by omega
  -- Enumerate `S \ {u} = {v, w}`.
  have her_card : (S.erase u).card = 2 := by rw [Finset.card_erase_of_mem huS, hS3]
  obtain ⟨v, w, hvw_ne, hSer⟩ := Finset.card_eq_two.mp her_card
  have hvS : v ∈ S := Finset.mem_of_mem_erase (hSer ▸ Finset.mem_insert_self v {w})
  have hwS : w ∈ S := Finset.mem_of_mem_erase (hSer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have huv_ne : u ≠ v := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_self v {w})).1.symm
  have huw_ne : u ≠ w := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1.symm
  have hS_mem : ∀ x ∈ S, x = u ∨ x = v ∨ x = w := by
    intro x hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · have hxe : x ∈ ({v, w} : Finset V) := hSer ▸ Finset.mem_erase.mpr ⟨hxu, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      exact Or.inr hxe
  -- From `p.rank u (μB u) = 5`, `B_out(u)` has size `2`, so `μB v` and `μB w` are BOTH in
  -- `Finset.univ \ S` and BOTH strictly better than `μB u` for `u` (hence adjacent to `u`)!
  let Better_u : Finset V := (G.neighborFinset u).filter fun x ↦ p.rank u x < 5
  have hBu_card : Better_u.card = 4 := by
    have h1 := rank_eq_card_better_add_one_de p hμB_acc u
    rw [hu_eq5] at h1
    change 5 = Better_u.card + 1 at h1
    omega
  let Bu_in : Finset V := Better_u.filter fun x ↦ x ∈ S
  let Bu_out : Finset V := Better_u.filter fun x ↦ x ∉ S
  have hBu_split : Better_u.card = Bu_in.card + Bu_out.card :=
    (Finset.filter_card_add_filter_neg_card_eq_card (s := Better_u) (p := fun x ↦ x ∈ S)).symm
  have hBu_in_le : Bu_in.card ≤ 2 := by
    have hsub : Bu_in ⊆ S.filter (G.Adj u) := fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2,
        (SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1⟩
    exact le_trans (Finset.card_le_card hsub) hdegS_u_le
  have hBu_out_img : Bu_out.image μB.val ⊆ ({v, w} : Finset V) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxB := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
    have hxnotS := (Finset.mem_filter.mp hx).2
    have hxAdj := (SimpleGraph.mem_neighborFinset G u x).mp hxB.1
    have hxPref : p.rank u x < p.rank u (μB.val u) := by rw [hu_eq5]; exact hxB.2
    have hmem := (hμB_pref u huH₁ x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnotS⟩) hxAdj hxPref).1
    rw [hH₁_eq_S, hSer] at hmem
    exact hmem
  have hBu_out_le : Bu_out.card ≤ 2 := by
    have h1 : (Bu_out.image μB.val).card = Bu_out.card :=
      Finset.card_image_of_injective Bu_out μB.val.injective
    have h2 := Finset.card_le_card hBu_out_img
    rw [h1, Finset.card_pair hvw_ne] at h2
    exact h2
  have hBu_out_eq2 : Bu_out.card = 2 := by omega
  have hBu_out_img_eq : Bu_out.image μB.val = {v, w} := by
    refine Finset.eq_of_subset_of_card_le hBu_out_img ?_
    rw [Finset.card_image_of_injective Bu_out μB.val.injective, Finset.card_pair hvw_ne, hBu_out_eq2]
  -- Extract `μB v ∈ Bu_out` and `μB w ∈ Bu_out`.
  have hmv_in_Bu : μB.val v ∈ Bu_out := by
    have hv_mem : v ∈ Bu_out.image μB.val := by rw [hBu_out_img_eq]; simp
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hv_mem
    have : μB.val v = x := by rw [← hxv, μB.2 x]
    rwa [this]
  have hmw_in_Bu : μB.val w ∈ Bu_out := by
    have hw_mem : w ∈ Bu_out.image μB.val := by rw [hBu_out_img_eq]; simp
    obtain ⟨x, hx, hxw⟩ := Finset.mem_image.mp hw_mem
    have : μB.val w = x := by rw [← hxw, μB.2 x]
    rwa [this]
  have hmv_notS : μB.val v ∉ S := (Finset.mem_filter.mp hmv_in_Bu).2
  have hmw_notS : μB.val w ∉ S := (Finset.mem_filter.mp hmw_in_Bu).2
  have hmv_adj_u : G.Adj u (μB.val v) :=
    (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmv_in_Bu).1).1
  have hmw_adj_u : G.Adj u (μB.val w) :=
    (SimpleGraph.mem_neighborFinset G u _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmw_in_Bu).1).1
  have hmv_ne_v : μB.val v ≠ v := by intro h; rw [h] at hmv_notS; exact hmv_notS hvS
  have hmw_ne_w : μB.val w ≠ w := by intro h; rw [h] at hmw_notS; exact hmw_notS hwS
  have hmv_adj_v : G.Adj v (μB.val v) := (hμB_acc v).resolve_left hmv_ne_v
  have hmw_adj_w : G.Adj w (μB.val w) := (hμB_acc w).resolve_left hmw_ne_w
  -- Since `deg(μB v) ≤ 2` and `μB v` is adjacent to distinct `u, v`, `μB v` is NOT adjacent to `w`!
  -- Similarly `μB w` is NOT adjacent to `v`!
  have hdeg2_only : ∀ z a b c : V, G.degree z ≤ 2 → a ≠ b → G.Adj z a → G.Adj z b →
      G.Adj z c → c = a ∨ c = b := by
    intro z a b c hdeg hab hza hzb hzc
    by_contra hneither
    push_neg at hneither
    have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset z := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G z _).mpr (by assumption)
    have hcard3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hneither.2.symm]
      simp [hab, hneither.1.symm]
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hcard3] at hle
    omega
  have hmv_nadj_w : ¬ G.Adj w (μB.val v) := by
    intro hadj
    rcases hdeg2_only (μB.val v) u v w (hnotS_deg2 _ hmv_notS) huv_ne hmv_adj_u.symm hmv_adj_v.symm hadj.symm with
      h | h
    · exact huw_ne h.symm
    · exact hvw_ne h.symm
  have hmw_nadj_v : ¬ G.Adj v (μB.val w) := by
    intro hadj
    rcases hdeg2_only (μB.val w) u w v (hnotS_deg2 _ hmw_notS) huw_ne hmw_adj_u.symm hmw_adj_w.symm hadj.symm with
      h | h
    · exact huv_ne h.symm
    · exact hvw_ne h
  -- Therefore BOTH `v` and `w` have `p.rank · (μB ·) ≤ 4`!
  have hrk_le4_of_nadj : ∀ a b : V, a ∈ S → b ∈ S → a ≠ b → a ≠ u → b ≠ u →
      ¬ G.Adj a (μB.val b) → p.rank a (μB.val a) ≤ 4 := by
    intro a b haS hbS hab hau hbu hnadj
    let Ba := (G.neighborFinset a).filter fun x ↦ p.rank a x < p.rank a (μB.val a)
    have hrk_a : p.rank a (μB.val a) = Ba.card + 1 := rank_eq_card_better_add_one_de p hμB_acc a
    let Ba_in := Ba.filter fun x ↦ x ∈ S
    let Ba_out := Ba.filter fun x ↦ x ∉ S
    have hsp : Ba.card = Ba_in.card + Ba_out.card :=
      (Finset.filter_card_add_filter_neg_card_eq_card (s := Ba) (p := fun x ↦ x ∈ S)).symm
    have hin_le : Ba_in.card ≤ 2 := by
      have hsub : Ba_in ⊆ S.erase a := fun x hx ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a x).mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).symm, (Finset.mem_filter.mp hx).2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem haS, hS3] at this
      exact this
    have hout_sub : Ba_out.image μB.val ⊆ {u} := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hxB := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
      have hxnotS := (Finset.mem_filter.mp hx).2
      have hxAdj := (SimpleGraph.mem_neighborFinset G a x).mp hxB.1
      have haH₁ : a ∈ H₁ := hH₁_eq_S.symm ▸ haS
      have hmem := (hμB_pref a haH₁ x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnotS⟩) hxAdj hxB.2).1
      rw [hH₁_eq_S] at hmem
      have hmx_ne_a := (Finset.mem_erase.mp hmem).1
      have hmxS := (Finset.mem_erase.mp hmem).2
      have hmx_ne_b : μB.val x ≠ b := by
        intro heq
        have : x = μB.val b := by rw [← heq, μB.2 x]
        exact hnadj (this ▸ hxAdj)
      rcases hS_mem (μB.val x) hmxS with h1 | h1 | h1
      · exact Finset.mem_singleton.mpr h1
      · rcases hS_mem a haS with rfl | rfl | rfl
        · exact absurd rfl hau
        · exact absurd h1 hmx_ne_a
        · rcases hS_mem b hbS with rfl | rfl | rfl
          · exact absurd rfl hbu
          · exact absurd h1 hmx_ne_b
          · exact absurd rfl hab
      · rcases hS_mem a haS with rfl | rfl | rfl
        · exact absurd rfl hau
        · rcases hS_mem b hbS with rfl | rfl | rfl
          · exact absurd rfl hbu
          · exact absurd rfl hab
          · exact absurd h1 hmx_ne_b
        · exact absurd h1 hmx_ne_a
    have hout_le : Ba_out.card ≤ 1 := by
      have h1 : (Ba_out.image μB.val).card = Ba_out.card :=
        Finset.card_image_of_injective Ba_out μB.val.injective
      have h2 := Finset.card_le_card hout_sub
      rw [h1, Finset.card_singleton] at h2
      exact h2
    omega
  have hrk_v_le4 : p.rank v (μB.val v) ≤ 4 :=
    hrk_le4_of_nadj v w hvS hwS hvw_ne huv_ne.symm huw_ne.symm hmw_nadj_v
  have hrk_w_le4 : p.rank w (μB.val w) ≤ 4 :=
    hrk_le4_of_nadj w v hwS hvS hvw_ne.symm huw_ne.symm huv_ne.symm hmv_nadj_w
  -- Split on whether either `v` or `w` forms a `(rank 3, rank ≤ 2)` edge with `u`.
  by_cases hswap : (G.Adj u v ∧ p.rank u v = 3 ∧ p.rank v u ≤ 2) ∨
      (G.Adj u w ∧ p.rank u w = 3 ∧ p.rank w u ≤ 2)
  · -- Match `u` with `y` (`p.rank u y = 3`, `p.rank y u ≤ 2`), match the remaining `z ∈ {v, w} \ {y}`
    -- into `V \ S` via `μB'`, and extend by a maximal mutual-top-`2` matching `ν₂'` on `R'`.
    have hbuild : ∀ y z : V, y ∈ S → z ∈ S → y ≠ u → z ≠ u → y ≠ z →
        G.Adj u y → p.rank u y = 3 → p.rank y u ≤ 2 →
        ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
      intro y z hyS hzS hyu hzu hyz huy hruy hryu
      have hS_eq : ∀ x ∈ S, x = u ∨ x = y ∨ x = z := by
        intro x hx
        rcases hS_mem x hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · rcases hS_mem y hyS with rfl | rfl | rfl
          · exact absurd rfl hyu
          · exact Or.inr (Or.inl rfl)
          · rcases hS_mem z hzS with rfl | rfl | rfl
            · exact absurd rfl hzu
            · exact Or.inr (Or.inr rfl)
            · exact absurd rfl hyz
        · rcases hS_mem y hyS with rfl | rfl | rfl
          · exact absurd rfl hyu
          · rcases hS_mem z hzS with rfl | rfl | rfl
            · exact absurd rfl hzu
            · exact absurd rfl hyz
            · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
      let ν₁' : Matching V := ⟨Equiv.swap u y, fun x ↦ Equiv.swap_apply_self u y x⟩
      have hν₁'_acc : IsAcceptable G ν₁' := fun x ↦ by
        show Equiv.swap u y x = x ∨ G.Adj x (Equiv.swap u y x)
        by_cases hxu : x = u
        · right; rw [hxu, Equiv.swap_apply_left]; exact huy
        by_cases hxy : x = y
        · right; rw [hxy, Equiv.swap_apply_right]; exact huy.symm
        left; exact Equiv.swap_apply_of_ne_of_ne hxu hxy
      have hdisj' : Disjoint ({z} : Finset V) (Finset.univ \ S) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_singleton.mp hx1] at hx2
        exact (Finset.mem_sdiff.mp hx2).2 hzS
      obtain ⟨μB', hμB'_acc, hμB'_supp, hμB'_pref⟩ :=
        exists_bipartite_matching_de p {z} (Finset.univ \ S) hdisj'
      have hμB'_rk_z : p.rank z (μB'.val z) ≤ 3 := by
        have h1 := rank_le_degInS_add_card_de p hμB'_acc hμB'_pref (Finset.mem_singleton_self z)
        have hdeg_z : (S.filter (G.Adj z)).card ≤ 2 := by
          have hs : S.filter (G.Adj z) ⊆ S.erase z := fun x hx ↦
            Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hx).2).symm, (Finset.mem_filter.mp hx).1⟩
          have := Finset.card_le_card hs
          rw [Finset.card_erase_of_mem hzS, hS3] at this
          exact this
        rw [Finset.card_singleton] at h1
        omega
      have hdisj1' : ∀ x, μB'.val x ≠ x → ν₁'.val x = x := by
        intro x hx
        have hne_u : x ≠ u := by
          intro hxu
          rw [hxu] at hx
          rcases hμB'_supp u hx with ⟨hu1, _⟩ | ⟨huout, _⟩
          · exact hzu (Finset.mem_singleton.mp hu1).symm
          · exact (Finset.mem_sdiff.mp huout).2 huS
        have hne_y : x ≠ y := by
          intro hxy
          rw [hxy] at hx
          rcases hμB'_supp y hx with ⟨hy1, _⟩ | ⟨hyout, _⟩
          · exact hyz (Finset.mem_singleton.mp hy1)
          · exact (Finset.mem_sdiff.mp hyout).2 hyS
        exact Equiv.swap_apply_of_ne_of_ne hne_u hne_y
      let μ₁' : Matching V := unionDisjoint ν₁' μB' hdisj1'
      have hμ₁'_acc : IsAcceptable G μ₁' := isAcceptable_unionDisjoint hdisj1' hν₁'_acc hμB'_acc
      let R' : Finset V := Finset.univ.filter fun x ↦ x ∉ S ∧ μB'.val x = x
      obtain ⟨ν₂', hν₂'_acc, hν₂'_supp, hν₂'_rk, hν₂'_max⟩ := exists_max_mutual_topK_in_de p 2 R'
      have hdisj2' : ∀ x, ν₂'.val x ≠ x → μ₁'.val x = x := by
        intro x hx
        have hxR := Finset.mem_filter.mp (hν₂'_supp x hx)
        have hfix1 : ν₁'.val x = x := by
          have hxu : x ≠ u := fun h ↦ hxR.2.1 (h ▸ huS)
          have hxy : x ≠ y := fun h ↦ hxR.2.1 (h ▸ hyS)
          exact Equiv.swap_apply_of_ne_of_ne hxu hxy
        rw [unionDisjoint_apply_of_fixed hdisj1' hfix1]
        exact hxR.2.2
      let μ' : Matching V := unionDisjoint μ₁' ν₂' hdisj2'
      have hμ'_acc : IsAcceptable G μ' := isAcceptable_unionDisjoint hdisj2' hμ₁'_acc hν₂'_acc
      refine ⟨μ', hμ'_acc, ?_⟩
      intro a b ⟨hab, hne, hra, hrb⟩
      have hno2 : ∀ q r, G.Adj q r → p.rank q (μ'.val q) ≤ 2 →
          ¬ (p.rank q r + 2 ≤ p.rank q (μ'.val q)) := by
        intro q r hqr hle hblk; have := p.rank_pos q r hqr; omega
      -- Compute `μ'` on `u`, `y`, `z`, and `x ∉ S`.
      have hμ'_u : μ'.val u = y := by
        have hνu : ν₁'.val u = y := Equiv.swap_apply_left u y
        have hμ₁u : μ₁'.val u = y := by
          rw [unionDisjoint_apply_of_moved hdisj1' (by rw [hνu]; exact hyu), hνu]
        rw [unionDisjoint_apply_of_moved hdisj2' (by rw [hμ₁u]; exact hyu), hμ₁u]
      have hμ'_y : μ'.val y = u := by
        have hνy : ν₁'.val y = u := Equiv.swap_apply_right u y
        have hμ₁y : μ₁'.val y = u := by
          rw [unionDisjoint_apply_of_moved hdisj1' (by rw [hνy]; exact hyu.symm), hνy]
        rw [unionDisjoint_apply_of_moved hdisj2' (by rw [hμ₁y]; exact hyu.symm), hμ₁y]
      have hμ'_z : μ'.val z = μB'.val z := by
        have hνz : ν₁'.val z = z := Equiv.swap_apply_of_ne_of_ne hzu hyz.symm
        have hμ₁z : μ₁'.val z = μB'.val z := unionDisjoint_apply_of_fixed hdisj1' hνz
        have hν₂z : ν₂'.val z = z := by
          by_contra hmv; exact (Finset.mem_filter.mp (hν₂'_supp z hmv)).2.1 hzS
        by_cases hm : μ₁'.val z = z
        · rw [unionDisjoint_apply_of_fixed hdisj2' hm, hν₂z, ← hμ₁z, hm]
        · rw [unionDisjoint_apply_of_moved hdisj2' hm, hμ₁z]
      -- Neither `a` nor `b` can be `y` (`rank ≤ 2`), nor matched by `ν₂'` (`rank ≤ 2`), nor `∉ S` matched by `μB'` (`rank ≤ deg ≤ 2`).
      have hnot_y : ∀ q r, G.Adj q r → q = y → ¬ (p.rank q r + 2 ≤ p.rank q (μ'.val q)) := by
        intro q r hqr hqy; rw [hqy] at hqr ⊢; exact hno2 y r hqr (by rw [hμ'_y]; exact hryu)
      have hnot_ν₂ : ∀ q r, G.Adj q r → ν₂'.val q ≠ q → ¬ (p.rank q r + 2 ≤ p.rank q (μ'.val q)) := by
        intro q r hqr hmv
        have hμq : μ'.val q = ν₂'.val q := unionDisjoint_apply_of_fixed hdisj2' (hdisj2' q hmv)
        exact hno2 q r hqr (by rw [hμq]; exact hν₂'_rk q hmv)
      have hnot_out_B : ∀ q r, G.Adj q r → q ∉ S → μB'.val q ≠ q →
          ¬ (p.rank q r + 2 ≤ p.rank q (μ'.val q)) := by
        intro q r hqr hqnotS hmv
        have hμ₁q : μ₁'.val q = μB'.val q := unionDisjoint_apply_of_fixed hdisj1' (hdisj1' q hmv)
        have hμq : μ'.val q = μB'.val q :=
          unionDisjoint_apply_of_moved hdisj2' (by rw [hμ₁q]; exact hmv) ▸ hμ₁q
        have hadjq : G.Adj q (μ'.val q) := (hμ'_acc q).resolve_left (by rw [hμq]; exact hmv)
        exact hno2 q r hqr (le_trans (p.rank_le q (μ'.val q) hadjq) (hnotS_deg2 q hqnotS))
      -- Helper: if `q ∉ S` is fixed by `μB'` and `ν₂'`, then `μ' q = q` and `p.rank q (μ' q) ≤ 3`.
      have hfix_out : ∀ q, q ∉ S → μB'.val q = q → ν₂'.val q = q →
          μ'.val q = q ∧ p.rank q (μ'.val q) ≤ 3 := by
        intro q hqnotS hqB hq2
        have hνq : ν₁'.val q = q :=
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hqnotS (h ▸ huS)) (fun h ↦ hqnotS (h ▸ hyS))
        have hμ₁q : μ₁'.val q = q := by rw [unionDisjoint_apply_of_fixed hdisj1' hνq, hqB]
        have hμq : μ'.val q = q := by rw [unionDisjoint_apply_of_fixed hdisj2' hμ₁q, hq2]
        refine ⟨hμq, ?_⟩
        rw [hμq, p.rank_self]
        have := hnotS_deg2 q hqnotS; omega
      -- Helper: no blocking pair `{u, q}` with `q ∉ S` fixed by `μB'` and `ν₂'`.
      have hno_u_out : ∀ q, q ∉ S → μB'.val q = q → ν₂'.val q = q → G.Adj u q →
          ¬ (p.rank u q + 2 ≤ p.rank u (μ'.val u) ∧ p.rank q u + 2 ≤ p.rank q (μ'.val q)) := by
        intro q hqnotS hqB hq2 huq ⟨hruq, hrqu⟩
        have hruq1 : p.rank u q = 1 := by
          rw [hμ'_u, hruy] at hruq
          have := p.rank_pos u q huq; omega
        have hrqu1 : p.rank q u = 1 := by
          have hle3 := (hfix_out q hqnotS hqB hq2).2
          have := p.rank_pos q u huq.symm; omega
        -- Use 1-stability of the ORIGINAL `μB`! Since `p.rank u q = 1 < 5 = p.rank u (μB u)`,
        -- `μB q ∈ S.erase u` and `p.rank q (μB q) ≤ p.rank q u = 1`, contradicting `μB q ≠ u`!
        have hpref_orig : p.rank u q < p.rank u (μB.val u) := by rw [hu_eq5, hruq1]; omega
        obtain ⟨hmq_mem, hmq_le⟩ :=
          hμB_pref u huH₁ q (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqnotS⟩) huq hpref_orig
        have hmq_ne_u : μB.val q ≠ u := (Finset.mem_erase.mp hmq_mem).1
        have hmq_in_S : μB.val q ∈ S := hH₁_sub_S (Finset.mem_erase.mp hmq_mem).2
        have hmq_ne_q : μB.val q ≠ q := fun h ↦ hqnotS (h ▸ hmq_in_S)
        have hmq_adj : G.Adj q (μB.val q) := (hμB_acc q).resolve_left hmq_ne_q
        have hmq_pos : 1 ≤ p.rank q (μB.val q) := p.rank_pos q (μB.val q) hmq_adj
        have hmq_eq_rk : p.rank q (μB.val q) = p.rank q u := by omega
        exact hmq_ne_u (p.rank_inj q (μB.val q) u hmq_adj huq.symm hmq_eq_rk)
      -- Helper: no blocking pair `{z, q}` with `q ∉ S` fixed by `μB'` and `ν₂'`.
      have hno_z_out : ∀ q, q ∉ S → μB'.val q = q → G.Adj z q →
          ¬ (p.rank z q + 2 ≤ p.rank z (μ'.val z)) := by
        intro q hqnotS hqB hzq hrzq
        rw [hμ'_z] at hrzq
        have hlt : p.rank z q < p.rank z (μB'.val z) := by omega
        have hmem := (hμB'_pref z (Finset.mem_singleton_self z) q
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqnotS⟩) hzq hlt).1
        simp at hmem
      -- Helper: no blocking pair `{u, z}`.
      have hno_u_z : G.Adj u z →
          ¬ (p.rank u z + 2 ≤ p.rank u (μ'.val u) ∧ p.rank z u + 2 ≤ p.rank z (μ'.val z)) := by
        intro huz ⟨hruz, hrzu⟩
        rw [hμ'_u, hruy] at hruz
        rw [hμ'_z] at hrzu
        exact hno_M2_S u huS z hzS huz ⟨by omega, by omega⟩
      -- Case split on `a` and `b`!
      by_cases haS : a ∈ S
      · by_cases hbS : b ∈ S
        · rcases hS_eq a haS with ha | ha | ha <;> subst a
          · rcases hS_eq b hbS with hb | hb | hb <;> subst b
            · exact G.loopless u hab
            · exact hnot_y y u hab.symm rfl hrb
            · exact hno_u_z hab ⟨hra, hrb⟩
          · exact hnot_y y b hab rfl hra
          · rcases hS_eq b hbS with hb | hb | hb <;> subst b
            · exact hno_u_z hab.symm ⟨hrb, hra⟩
            · exact hnot_y y z hab.symm rfl hrb
            · exact G.loopless z hab
        · by_cases hbB : μB'.val b ≠ b
          · exact hnot_out_B b a hab.symm hbS hbB hrb
          by_cases hb2 : ν₂'.val b ≠ b
          · exact hnot_ν₂ b a hab.symm hb2 hrb
          push_neg at hbB hb2
          rcases hS_eq a haS with ha | ha | ha <;> subst a
          · exact hno_u_out b hbS hbB hb2 hab ⟨hra, hrb⟩
          · exact hnot_y y b hab rfl hra
          · exact hno_z_out b hbS hbB hab hra
      · by_cases haB : μB'.val a ≠ a
        · exact hnot_out_B a b hab haS haB hra
        by_cases ha2 : ν₂'.val a ≠ a
        · exact hnot_ν₂ a b hab ha2 hra
        push_neg at haB ha2
        by_cases hbS : b ∈ S
        · rcases hS_eq b hbS with hb | hb | hb <;> subst b
          · exact hno_u_out a haS haB ha2 hab.symm ⟨hrb, hra⟩
          · exact hnot_y y a hab.symm rfl hrb
          · exact hno_z_out a haS haB hab.symm hrb
        · by_cases hbB : μB'.val b ≠ b
          · exact hnot_out_B b a hab.symm hbS hbB hrb
          by_cases hb2 : ν₂'.val b ≠ b
          · exact hnot_ν₂ b a hab.symm hb2 hrb
          push_neg at hbB hb2
          have haR : a ∈ R' := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS, haB⟩
          have hbR : b ∈ R' := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbS, hbB⟩
          have ha3 := (hfix_out a haS haB ha2).2
          have hb3 := (hfix_out b hbS hbB hb2).2
          exact hν₂'_max a haR b hbR ha2 hb2 hab ⟨by omega, by omega⟩
    rcases hswap with ⟨huv, hruv, hrvu⟩ | ⟨huw, hruw, hrwu⟩
    · exact hbuild v w hvS hwS huv_ne.symm huw_ne.symm hvw_ne huv hruv hrvu
    · exact hbuild w v hwS hvS huw_ne.symm huv_ne.symm hvw_ne.symm huw hruw hrwu
  · -- Neither `v` nor `w` forms a `(rank 3, rank ≤ 2)` edge with `u`:
    -- then `μ = μB ∪ ν₂` (where `ν₂` is a maximal `M_2`-matching on `R = {x ∉ S : μB x = x}`)
    -- is ALREADY `2`-stable!
    push_neg at hswap
    let R : Finset V := Finset.univ.filter fun x ↦ x ∉ S ∧ μB.val x = x
    obtain ⟨ν₂, hν₂_acc, hν₂_supp, hν₂_rk, hν₂_max⟩ := exists_max_mutual_topK_in_de p 2 R
    have hdisj2 : ∀ x, ν₂.val x ≠ x → μB.val x = x := fun x hx ↦
      (Finset.mem_filter.mp (hν₂_supp x hx)).2.2
    let μ : Matching V := unionDisjoint μB ν₂ hdisj2
    have hμ_acc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj2 hμB_acc hν₂_acc
    refine ⟨μ, hμ_acc, ?_⟩
    intro a b ⟨hab, hne, hra, hrb⟩
    have hno2 : ∀ q r, G.Adj q r → p.rank q (μ.val q) ≤ 2 →
        ¬ (p.rank q r + 2 ≤ p.rank q (μ.val q)) := by
      intro q r hqr hle hblk; have := p.rank_pos q r hqr; omega
    have hμ_inS : ∀ q ∈ S, μ.val q = μB.val q := by
      intro q hqS
      have hq2 : ν₂.val q = q := by
        by_contra hmv; exact (Finset.mem_filter.mp (hν₂_supp q hmv)).2.1 hqS
      by_cases hm : μB.val q = q
      · rw [unionDisjoint_apply_of_fixed hdisj2 hm, hq2, hm]
      · exact unionDisjoint_apply_of_moved hdisj2 hm
    have hnot_ν₂ : ∀ q r, G.Adj q r → ν₂.val q ≠ q → ¬ (p.rank q r + 2 ≤ p.rank q (μ.val q)) := by
      intro q r hqr hmv
      have hμq : μ.val q = ν₂.val q := unionDisjoint_apply_of_fixed hdisj2 (hdisj2 q hmv)
      exact hno2 q r hqr (by rw [hμq]; exact hν₂_rk q hmv)
    have hnot_out_B : ∀ q r, G.Adj q r → q ∉ S → μB.val q ≠ q →
        ¬ (p.rank q r + 2 ≤ p.rank q (μ.val q)) := by
      intro q r hqr hqnotS hmv
      have hμq : μ.val q = μB.val q := unionDisjoint_apply_of_moved hdisj2 hmv
      have hadjq : G.Adj q (μ.val q) := (hμ_acc q).resolve_left (by rw [hμq]; exact hmv)
      exact hno2 q r hqr (le_trans (p.rank_le q (μ.val q) hadjq) (hnotS_deg2 q hqnotS))
    have hno_S_out : ∀ q r, q ∈ S → r ∉ S → μB.val r = r → G.Adj q r →
        ¬ (p.rank q r + 2 ≤ p.rank q (μ.val q)) := by
      intro q r hqS hrnotS hrB hqr hrqr
      rw [hμ_inS q hqS] at hrqr
      have hqH₁ : q ∈ H₁ := hH₁_eq_S.symm ▸ hqS
      have hmem := (hμB_pref q hqH₁ r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrnotS⟩)
        hqr (by omega)).1
      rw [hrB] at hmem
      exact hrnotS (hH₁_sub_S (Finset.mem_erase.mp hmem).2)
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · rw [hμ_inS a haS] at hra
        rw [hμ_inS b hbS] at hrb
        rcases hS_mem a haS with ha | ha | ha <;> subst a
        · rcases hS_mem b hbS with hb | hb | hb <;> subst b
          · exact G.loopless u hab
          · have h1 : p.rank u v ≤ 3 := by omega
            have h2 : p.rank v u ≤ 2 := by omega
            have h3 : p.rank u v = 3 := by
              by_contra hne3; exact hno_M2_S u huS v hvS hab ⟨by omega, h2⟩
            have := hswap.1 hab h3; omega
          · have h1 : p.rank u w ≤ 3 := by omega
            have h2 : p.rank w u ≤ 2 := by omega
            have h3 : p.rank u w = 3 := by
              by_contra hne3; exact hno_M2_S u huS w hwS hab ⟨by omega, h2⟩
            have := hswap.2 hab h3; omega
        · rcases hS_mem b hbS with hb | hb | hb <;> subst b
          · have h1 : p.rank u v ≤ 3 := by omega
            have h2 : p.rank v u ≤ 2 := by omega
            have h3 : p.rank u v = 3 := by
              by_contra hne3; exact hno_M2_S u huS v hvS hab.symm ⟨by omega, h2⟩
            have := hswap.1 hab.symm h3; omega
          · exact G.loopless v hab
          · exact hno_M2_S v hvS w hwS hab ⟨by omega, by omega⟩
        · rcases hS_mem b hbS with hb | hb | hb <;> subst b
          · have h1 : p.rank u w ≤ 3 := by omega
            have h2 : p.rank w u ≤ 2 := by omega
            have h3 : p.rank u w = 3 := by
              by_contra hne3; exact hno_M2_S u huS w hwS hab.symm ⟨by omega, h2⟩
            have := hswap.2 hab.symm h3; omega
          · exact hno_M2_S w hwS v hvS hab ⟨by omega, by omega⟩
          · exact G.loopless w hab
      · by_cases hbB : μB.val b ≠ b
        · exact hnot_out_B b a hab.symm hbS hbB hrb
        push_neg at hbB
        exact hno_S_out a b haS hbS hbB hab hra
    · by_cases haB : μB.val a ≠ a
      · exact hnot_out_B a b hab haS haB hra
      push_neg at haB
      by_cases hbS : b ∈ S
      · exact hno_S_out b a hbS haS haB hab.symm hrb
      · by_cases hbB : μB.val b ≠ b
        · exact hnot_out_B b a hab.symm hbS hbB hrb
        by_cases ha2 : ν₂.val a ≠ a
        · exact hnot_ν₂ a b hab ha2 hra
        by_cases hb2 : ν₂.val b ≠ b
        · exact hnot_ν₂ b a hab.symm hb2 hrb
        push_neg at hbB ha2 hb2
        have haR : a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS, haB⟩
        have hbR : b ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbS, hbB⟩
        have hμa : μ.val a = a := by rw [unionDisjoint_apply_of_fixed hdisj2 haB, ha2]
        have hμb : μ.val b = b := by rw [unionDisjoint_apply_of_fixed hdisj2 hbB, hb2]
        rw [hμa, p.rank_self] at hra
        rw [hμb, p.rank_self] at hrb
        have hda := hnotS_deg2 a haS
        have hdb := hnotS_deg2 b hbS
        exact hν₂_max a haR b hbR ha2 hb2 hab ⟨by omega, by omega⟩

/-- Threshold form of `graphBound_two_of_card_deg_gt_two_le_three`. -/
theorem graphThreshold_le_two_of_card_deg_gt_two_le_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : (Finset.univ.filter fun v : V ↦ 2 < G.degree v).card ≤ 3) :
    graphThreshold G ≤ 2 :=
  graphThreshold_le (by omega) (graphBound_two_of_card_deg_gt_two_le_three hcard)

end TwoTierDegExceedance

/-! ### Section 2: Exact `K(G)^2 ≤ |E(G)|` Edge-Count Law & `[1/√2, 1]` Asymptotic Constant -/

section EdgeCountSharp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sharp quadratic edge-count threshold bound (Theorem 56b):**
for every `k ≥ 2`, if `|E(G)| < (k + 1) ^ 2`, then `GraphBound G k` (in particular,
`|E(G)| ≤ 15 → GraphBound G 3`, tripling Theorem 51b's `|E(G)| ≤ 5`). -/
theorem graphBound_of_card_edgeFinset_lt_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k)
    (hedge : G.edgeFinset.card < (k + 1) ^ 2) :
    GraphBound G k := by
  classical
  by_contra hnb
  let S : Finset V := Finset.univ.filter fun v ↦ k < G.degree v
  let H : Finset V := Finset.univ.filter fun v ↦ 2 * k ≤ G.degree v
  let O : Finset V := Finset.univ \ S
  have hH_sub_S : H ⊆ S := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, by have := (Finset.mem_filter.mp hv).2; omega⟩
  -- Theorem 8 (`graphBound_of_two_high_degree`): `H.card ≥ 3`.
  have hH3 : 3 ≤ H.card := by
    by_contra hlt
    apply hnb
    refine graphBound_of_two_high_degree (by omega) H (by omega) fun v hv ↦ ?_
    have : ¬ 2 * k ≤ G.degree v := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    omega
  -- Theorem 56a (`graphBound_of_card_deg_gt_add_highDeg`): `S.card + H.card ≥ 2 * k + 2`.
  have hSH : 2 * k + 2 ≤ S.card + H.card := by
    by_contra hlt
    exact hnb (graphBound_of_card_deg_gt_add_highDeg (by omega)
      (show S.card + H.card ≤ 2 * k + 1 by omega))
  have hH_le_S : H.card ≤ S.card := Finset.card_le_card hH_sub_S
  -- Split `2 * |E(G)| = ∑_{H} deg + ∑_{S \ H} deg + ∑_{O} deg`.
  have hsum_split : (∑ v ∈ H, G.degree v) + (∑ v ∈ S \ H, G.degree v) + (∑ v ∈ O, G.degree v) =
      2 * G.edgeFinset.card := by
    have h1 : (∑ v ∈ H, G.degree v) + (∑ v ∈ S \ H, G.degree v) = ∑ v ∈ S, G.degree v := by
      rw [add_comm, Finset.sum_sdiff hH_sub_S]
    have h2 : (∑ v ∈ S, G.degree v) + (∑ v ∈ O, G.degree v) = ∑ v : V, G.degree v := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    rw [h1, h2, G.sum_degrees_eq_twice_card_edges]
  have hsum_H : H.card * (2 * k) ≤ ∑ v ∈ H, G.degree v := by
    calc H.card * (2 * k) = ∑ _v ∈ H, (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ H, G.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hcard_SH : (S \ H).card + H.card = S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub_S]; omega
  have hsum_SH : (S \ H).card * (k + 1) ≤ ∑ v ∈ S \ H, G.degree v := by
    calc (S \ H).card * (k + 1) = ∑ _v ∈ S \ H, (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S \ H, G.degree v := Finset.sum_le_sum fun v hv ↦
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  -- Case 1: `S.card ≥ 2 * k + 1` (the sum over `S` alone already gives `≥ 2 * (k + 1) ^ 2`).
  by_cases hSbig : 2 * k + 1 ≤ S.card
  · have hbound : H.card * (2 * k) + (S \ H).card * (k + 1) ≤ 2 * G.edgeFinset.card := by omega
    nlinarith
  -- Case 2: `S.card ≤ 2 * k`: also count edges leaving `H` into `O = V \ S`.
  push_neg at hSbig
  have hsum_O : ∑ u ∈ H, (O.filter (G.Adj u)).card ≤ ∑ v ∈ O, G.degree v := by
    have hswap : ∑ u ∈ H, (O.filter (G.Adj u)).card =
        ∑ v ∈ O, (H.filter fun u ↦ G.Adj u v).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun u hu ↦
      (SimpleGraph.mem_neighborFinset G v u).mpr (Finset.mem_filter.mp hu).2.symm
  have hdeg_out : ∀ u ∈ H, 2 * k + 1 - S.card ≤ (O.filter (G.Adj u)).card := by
    intro u hu
    have huS : u ∈ S := hH_sub_S hu
    have hdeg_u : 2 * k ≤ G.degree u := (Finset.mem_filter.mp hu).2
    have hsplit_u : G.degree u =
        ((G.neighborFinset u).filter fun x ↦ x ∈ S).card +
        ((G.neighborFinset u).filter fun x ↦ x ∉ S).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.filter_card_add_filter_neg_card_eq_card
        (s := G.neighborFinset u) (p := fun x ↦ x ∈ S)).symm
    have hin_le : ((G.neighborFinset u).filter fun x ↦ x ∈ S).card ≤ S.card - 1 := by
      have hsub : (G.neighborFinset u).filter (fun x ↦ x ∈ S) ⊆ S.erase u := fun x hx ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u x).mp
          (Finset.mem_filter.mp hx).1)).symm, (Finset.mem_filter.mp hx).2⟩
      simpa [Finset.card_erase_of_mem huS] using Finset.card_le_card hsub
    have hout_eq : ((G.neighborFinset u).filter fun x ↦ x ∉ S).card =
        (O.filter (G.Adj u)).card := by
      congr 1
      ext x
      simp [O, SimpleGraph.mem_neighborFinset, and_comm]
    omega
  have hO_lb : H.card * (2 * k + 1 - S.card) ≤ ∑ v ∈ O, G.degree v := by
    calc H.card * (2 * k + 1 - S.card)
        = ∑ _u ∈ H, (2 * k + 1 - S.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ H, (O.filter (G.Adj u)).card := Finset.sum_le_sum hdeg_out
      _ ≤ ∑ v ∈ O, G.degree v := hsum_O
  set s := S.card
  set h := H.card
  set d := 2 * k + 1 - s
  have hd_eq : s + d = 2 * k + 1 := by omega
  have hbound : h * (2 * k) + (S \ H).card * (k + 1) + h * d ≤ 2 * G.edgeFinset.card := by omega
  -- Either `s = 2 * k` (`h ≥ 3`, `d = 1`) or `s ≤ 2 * k - 1` (`h ≥ 2 * k + 2 - s = d + 1`).
  by_cases hs2k : s = 2 * k
  · nlinarith
  · have h_ge_d1 : d + 1 ≤ h := by omega
    have hmul : (3 * k - s) * (d + 1) ≤ (3 * k - s) * h := Nat.mul_le_mul_left _ h_ge_d1
    have hd_ge2 : 2 ≤ d := by omega
    nlinarith

/-- Threshold form of `graphBound_of_card_edgeFinset_lt_sq`. -/
theorem graphThreshold_le_of_card_edgeFinset_lt_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k)
    (hedge : G.edgeFinset.card < (k + 1) ^ 2) :
    graphThreshold G ≤ k :=
  graphThreshold_le (by omega) (graphBound_of_card_edgeFinset_lt_sq hk hedge)

/-- **Exact `K(G)^2 ≤ |E(G)|` Edge-Count Law (Theorem 56b):**
every finite simple graph `G` with `3 ≤ graphThreshold G` satisfies `(graphThreshold G) ^ 2 ≤ |E(G)|`
(tripling the edge-count constant of Theorem 51b's `K(G)^2 < 3 * |E(G)|`). -/
theorem graphThreshold_sq_le_card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK : 3 ≤ graphThreshold G) :
    (graphThreshold G) ^ 2 ≤ G.edgeFinset.card := by
  by_contra hlt
  push_neg at hlt
  let k := graphThreshold G - 1
  have hk2 : 2 ≤ k := by omega
  have hK_eq : graphThreshold G = k + 1 := by omega
  rw [hK_eq] at hlt
  have hle : graphThreshold G ≤ k := graphThreshold_le_of_card_edgeFinset_lt_sq hk2 hlt
  omega

/-- **Unconditional exact edge-count law:** every finite simple graph `G` satisfies
`(graphThreshold G) ^ 2 ≤ |E(G)| + 1`, with equality attained at `K_1` (`1 = 0 + 1`) and `K_3` (`4 = 3 + 1`). -/
theorem graphThreshold_sq_le_card_edgeFinset_add_one {G : SimpleGraph V} [DecidableRel G.Adj] :
    (graphThreshold G) ^ 2 ≤ G.edgeFinset.card + 1 := by
  have hpos : 1 ≤ graphThreshold G := Nat.succ_le_of_lt (graphThreshold_spec G).1
  by_cases h1 : graphThreshold G = 1
  · rw [h1]; omega
  by_cases h2 : graphThreshold G = 2
  · have h3 : 3 ≤ G.edgeFinset.card := by
      by_contra hle
      have := graphThreshold_eq_one_of_card_edgeFinset_le_two (G := G) (by omega)
      omega
    rw [h2]; omega
  have h3 := graphThreshold_sq_le_card_edgeFinset (G := G) (by omega)
  omega

/-- **Unconditional product form:** every finite simple graph `G` satisfies
`graphThreshold G * (graphThreshold G - 1) ≤ |E(G)|`. -/
theorem graphThreshold_mul_pred_le_card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj] :
    graphThreshold G * (graphThreshold G - 1) ≤ G.edgeFinset.card := by
  have hpos : 1 ≤ graphThreshold G := Nat.succ_le_of_lt (graphThreshold_spec G).1
  by_cases h1 : graphThreshold G = 1
  · rw [h1]; omega
  by_cases h2 : graphThreshold G = 2
  · have h3 : 3 ≤ G.edgeFinset.card := by
      by_contra hle
      have := graphThreshold_eq_one_of_card_edgeFinset_le_two (G := G) (by omega)
      omega
    rw [h2]; omega
  have h3 := graphThreshold_sq_le_card_edgeFinset (G := G) (by omega)
  have hle : graphThreshold G * (graphThreshold G - 1) ≤ (graphThreshold G) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

/-- Exact edge count of `K_{3,3,3}` (`completeTripartite 3`): `27` edges (with `K(K_{3,3,3}) = 4`,
strictly beating `K_9`'s `36` edges and bounding `16 ≤ e(4) ≤ 27`). -/
theorem card_edgeFinset_completeTripartite_three :
    (completeTripartite 3).edgeFinset.card = 27 := by
  have h2 := (completeTripartite 3).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin 3 × Fin 3, (completeTripartite 3).degree v = 6 := fun v ↦ by
    simpa using completeTripartite_degree 3 v
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at h2
  omega

private lemma card_edgeFinset_top_fin_de (N : ℕ) :
    (⊤ : SimpleGraph (Fin N)).edgeFinset.card = N * (N - 1) / 2 := by
  have h2 := (⊤ : SimpleGraph (Fin N)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin N, (⊤ : SimpleGraph (Fin N)).degree v = N - 1 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : (⊤ : SimpleGraph (Fin N)).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [SimpleGraph.mem_neighborFinset, ne_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

private lemma connected_top_fin_de {N : ℕ} (hN : 1 ≤ N) :
    (⊤ : SimpleGraph (Fin N)).Connected := by
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable huv

private lemma connected_completeTripartite_three :
    (completeTripartite 3).Connected := by
  haveI : Nonempty (Fin 3 × Fin 3) := ⟨(0, 0)⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases h : u.1 ≠ v.1
  · exact SimpleGraph.Adj.reachable h
  · push_neg at h
    have hex : ∃ c : Fin 3, c ≠ u.1 := by
      by_cases h0 : u.1 = 0
      · exact ⟨1, by rw [h0]; decide⟩
      · exact ⟨0, Ne.symm h0⟩
    obtain ⟨c, hc⟩ := hex
    have h1 : (completeTripartite 3).Adj u (c, 0) := hc.symm
    have h2 : (completeTripartite 3).Adj (c, 0) v := by change c ≠ v.1; rw [← h]; exact hc
    exact h1.reachable.trans h2.reachable

/-- **Sharpened `[1/√2, 1]` connected edge-count lower bound (Theorem 56b):**
for every `m ≥ 3`, there exists a connected graph `G` (`K_3`, `K_5`, `K_{3,3,3}`, or `K_{2r+1}`)
with `|E(G)| ≤ m` and `m < 2 * (graphThreshold G)^2 + 5 * graphThreshold G + 3`.
Together with `graphThreshold_sq_le_card_edgeFinset`, this shrinks the asymptotic constant
`max { K(G) : |E(G)| ≤ m } / √m` from `[1/2, √3]` (Theorem 51) to `[1/√2, 1]`. -/
theorem exists_connected_card_edgeFinset_le_two_mul_sq {m : ℕ} (hm : 3 ≤ m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card ≤ m ∧
        m < 2 * (graphThreshold G) ^ 2 + 5 * graphThreshold G + 3 := by
  by_cases hm10 : m < 10
  · refine ⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance,
      connected_top_fin_de (by omega), ?_, ?_⟩
    · rw [card_edgeFinset_top_fin_de]; omega
    · rw [graphThreshold_top_eq (by omega)]; norm_num; omega
  by_cases hm27 : m < 27
  · refine ⟨Fin 5, inferInstance, inferInstance, ⊤, inferInstance,
      connected_top_fin_de (by omega), ?_, ?_⟩
    · rw [card_edgeFinset_top_fin_de]; omega
    · rw [graphThreshold_top_eq (by omega)]; norm_num; omega
  by_cases hm55 : m < 55
  · refine ⟨Fin 3 × Fin 3, inferInstance, inferInstance, completeTripartite 3, inferInstance,
      connected_completeTripartite_three, ?_, ?_⟩
    · rw [card_edgeFinset_completeTripartite_three]; omega
    · rw [graphThreshold_completeTripartite_three]; norm_num; omega
  -- `m ≥ 55`: choose largest `r ≥ 5` such that `r * (2 * r + 1) ≤ m`, and take `K_{2r+1}`.
  have hex : ∃ r : ℕ, 5 ≤ r ∧ r * (2 * r + 1) ≤ m ∧ m < (r + 1) * (2 * (r + 1) + 1) := by
    let S : Finset ℕ := (Finset.range (m + 1)).filter fun r ↦ r * (2 * r + 1) ≤ m
    have h5 : 5 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    let r := S.max' ⟨5, h5⟩
    have hrS : r ∈ S := Finset.max'_mem S ⟨5, h5⟩
    have hr5 : 5 ≤ r := Finset.le_max' S 5 h5
    have hrm : r * (2 * r + 1) ≤ m := (Finset.mem_filter.mp hrS).2
    have hrm1 : m < (r + 1) * (2 * (r + 1) + 1) := by
      by_contra hle
      push_neg at hle
      have hlt : r + 1 < m + 1 := by nlinarith
      have hmem : r + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩
      have := Finset.le_max' S (r + 1) hmem
      omega
    exact ⟨r, hr5, hrm, hrm1⟩
  obtain ⟨r, hr5, hrm, hrm1⟩ := hex
  refine ⟨Fin (2 * r + 1), inferInstance, inferInstance, ⊤, inferInstance,
    connected_top_fin_de (by omega), ?_, ?_⟩
  · rw [card_edgeFinset_top_fin_de]
    have hcalc : (2 * r + 1) * (2 * r + 1 - 1) / 2 = r * (2 * r + 1) := by
      have hsub : 2 * r + 1 - 1 = 2 * r := by omega
      rw [hsub]
      have hmul : (2 * r + 1) * (2 * r) = 2 * (r * (2 * r + 1)) := by ring
      omega
    omega
  · rw [graphThreshold_top_eq (by omega)]
    have hnot6 : ¬ 2 * r + 1 ≤ 6 := by omega
    rw [if_neg hnot6]
    have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
    rw [hdiv]
    nlinarith

end EdgeCountSharp

/-! ### Section 3: Explicit Connected Shared-Blocker Family `DegExc.G k` (`|S| = |H| = 2k + 1`, `K = k + 1`) -/

namespace DegExc

/-- Vertices of the connected shared-blocker graph `DegExc.G k` (for `k ≥ 2`):
* `core c` (`c : Fin 3`): the `K_3` core (each of degree `2 * k`),
* `hub m` (`m : Fin (2 * k - 2)`): shared blocker hubs adjacent to all `3` core vertices
  (each of degree `2 * k + 2`),
* `bi m i`, `di m j`: a `K_{k, k-1}` gadget attached to `hub m` (`deg = k`),
* `leaf m r`: `k - 1` rank-padding leaves attached to `hub m` (`deg = 1`). -/
inductive V (k : ℕ) where
  | core : Fin 3 → V k
  | hub : Fin (2 * k - 2) → V k
  | bi : Fin (2 * k - 2) → Fin k → V k
  | di : Fin (2 * k - 2) → Fin (k - 1) → V k
  | leaf : Fin (2 * k - 2) → Fin (k - 1) → V k
  deriving DecidableEq

/-- Equivalence of `V k` with an explicit sum of finite products for `Fintype`. -/
def vEquiv (k : ℕ) :
    V k ≃
      (Fin 3 ⊕ Fin (2 * k - 2) ⊕ (Fin (2 * k - 2) × Fin k) ⊕
        (Fin (2 * k - 2) × Fin (k - 1)) ⊕ (Fin (2 * k - 2) × Fin (k - 1))) where
  toFun
    | .core c => Sum.inl c
    | .hub m => Sum.inr (Sum.inl m)
    | .bi m i => Sum.inr (Sum.inr (Sum.inl (m, i)))
    | .di m j => Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, j))))
    | .leaf m r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, r))))
  invFun
    | Sum.inl c => .core c
    | Sum.inr (Sum.inl m) => .hub m
    | Sum.inr (Sum.inr (Sum.inl (m, i))) => .bi m i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, j)))) => .di m j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, r)))) => .leaf m r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance (k : ℕ) : Fintype (V k) := Fintype.ofEquiv _ (vEquiv k).symm

/-- Adjacency relation of `DegExc.G k`. -/
def adj (k : ℕ) : V k → V k → Prop
  | .core c₁, .core c₂ => c₁ ≠ c₂
  | .core _, .hub _ => True
  | .hub _, .core _ => True
  | .hub m₁, .bi m₂ _ => m₁ = m₂
  | .bi m₁ _, .hub m₂ => m₁ = m₂
  | .hub m₁, .leaf m₂ _ => m₁ = m₂
  | .leaf m₁ _, .hub m₂ => m₁ = m₂
  | .bi m₁ _, .di m₂ _ => m₁ = m₂
  | .di m₁ _, .bi m₂ _ => m₁ = m₂
  | _, _ => False

instance (k : ℕ) : DecidableRel (adj k) := fun u v ↦ by
  cases u <;> cases v <;> simp only [adj] <;> infer_instance

/-- The connected shared-blocker graph `DegExc.G k`. -/
def G (k : ℕ) : SimpleGraph (V k) where
  Adj := adj k
  symm u v h := by
    cases u <;> cases v <;> simp only [adj] at h ⊢
    all_goals exact h.symm
  loopless u h := by
    cases u <;> simp only [adj] at h
    exact h rfl

instance (k : ℕ) : DecidableRel (G k).Adj := inferInstanceAs (DecidableRel (adj k))

/-- `DegExc.G k` is connected for every `k ≥ 2`. -/
lemma connected_G {k : ℕ} (hk : 2 ≤ k) : (G k).Connected := by
  haveI : Nonempty (V k) := ⟨.core 0⟩
  have hreach : ∀ v : V k, (G k).Reachable v (.core 0) := by
    intro v
    cases v with
    | core c =>
      by_cases hc : c = 0
      · subst hc; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (show (G k).Adj (.core c) (.core 0) from hc)
    | hub m =>
      exact SimpleGraph.Adj.reachable (show (G k).Adj (.hub m) (.core 0) from trivial)
    | bi m i =>
      have h1 : (G k).Adj (.bi m i) (.hub m) := rfl
      have h2 : (G k).Adj (.hub m) (.core 0) := trivial
      exact h1.reachable.trans h2.reachable
    | di m j =>
      have h1 : (G k).Adj (.di m j) (.bi m ⟨0, by omega⟩) := rfl
      have h2 : (G k).Adj (.bi m ⟨0, by omega⟩) (.hub m) := rfl
      have h3 : (G k).Adj (.hub m) (.core 0) := trivial
      exact (h1.reachable.trans h2.reachable).trans h3.reachable
    | leaf m r =>
      have h1 : (G k).Adj (.leaf m r) (.hub m) := rfl
      have h2 : (G k).Adj (.hub m) (.core 0) := trivial
      exact h1.reachable.trans h2.reachable
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).trans (hreach v).symm

/-- Exact degree of `core c`: `2 * k` (for `k ≥ 2`). -/
lemma degree_core {k : ℕ} (hk : 2 ≤ k) (c : Fin 3) :
    (G k).degree (.core c) = 2 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset (V k) := (Finset.univ.erase c).image V.core
  let B : Finset (V k) := Finset.univ.image V.hub
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨m, _, h⟩ := Finset.mem_image.mp hxB
    exact V.noConfusion h
  have heq : (G k).neighborFinset (.core c) = A ∪ B := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    cases x with
    | core c' =>
      constructor
      · intro h; left; exact ⟨c', h.symm, rfl⟩
      · rintro (⟨c'', hc'', h⟩ | ⟨m, h⟩)
        · cases h; exact hc''.symm
        · exact V.noConfusion h
    | hub m =>
      constructor
      · intro _; right; exact ⟨m, rfl⟩
      · intro _; trivial
    | bi m i =>
      constructor
      · intro h; exact False.elim h
      · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact V.noConfusion h
    | di m j =>
      constructor
      · intro h; exact False.elim h
      · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact V.noConfusion h
    | leaf m r =>
      constructor
      · intro h; exact False.elim h
      · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact V.noConfusion h
  rw [heq, Finset.card_union_of_disjoint hdisj]
  have hA : A.card = 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  have hB : B.card = 2 * k - 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  rw [hA, hB]
  omega

/-- Exact degree of `hub m`: `2 * k + 2` (for `k ≥ 2`). -/
lemma degree_hub {k : ℕ} (hk : 2 ≤ k) (m : Fin (2 * k - 2)) :
    (G k).degree (.hub m) = 2 * k + 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset (V k) := Finset.univ.image V.core
  let B : Finset (V k) := Finset.univ.image (V.bi m)
  let C : Finset (V k) := Finset.univ.image (V.leaf m)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hxB
    exact V.noConfusion h
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hxC
    exact V.noConfusion h
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro x hxB hxC
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxB
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hxC
    exact V.noConfusion h
  have heq : (G k).neighborFinset (.hub m) = (A ∪ B) ∪ C := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, C, Finset.mem_image,
      Finset.mem_univ, true_and]
    cases x with
    | core c =>
      constructor
      · intro _; left; left; exact ⟨c, rfl⟩
      · intro _; trivial
    | hub m' =>
      constructor
      · intro h; exact False.elim h
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact V.noConfusion h
    | bi m' i =>
      constructor
      · intro h; change m = m' at h; subst h; left; right; exact ⟨i, rfl⟩
      · rintro ((⟨_, h⟩ | ⟨i', h⟩) | ⟨_, h⟩)
        · exact V.noConfusion h
        · cases h; rfl
        · exact V.noConfusion h
    | di m' j =>
      constructor
      · intro h; exact False.elim h
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact V.noConfusion h
    | leaf m' r =>
      constructor
      · intro h; change m = m' at h; subst h; right; exact ⟨r, rfl⟩
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨r', h⟩)
        · exact V.noConfusion h
        · exact V.noConfusion h
        · cases h; rfl
  rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB]
  have hA : A.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  have hB : B.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  have hC : C.card = k - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  rw [hA, hB, hC]
  omega

/-- Exact degree of `bi m i`: `k` (for `k ≥ 2`). -/
lemma degree_bi {k : ℕ} (hk : 2 ≤ k) (m : Fin (2 * k - 2)) (i : Fin k) :
    (G k).degree (.bi m i) = k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset (V k) := {V.hub m}
  let B : Finset (V k) := Finset.univ.image (V.di m)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    rw [Finset.mem_singleton.mp hxA] at hxB
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hxB
    exact V.noConfusion h
  have heq : (G k).neighborFinset (.bi m i) = A ∪ B := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    cases x with
    | core _ =>
      constructor
      · intro h; exact False.elim h
      · rintro (h | ⟨_, h⟩) <;> exact V.noConfusion h
    | hub m' =>
      constructor
      · intro h; change m = m' at h; subst h; left; rfl
      · rintro (h | ⟨_, h⟩)
        · cases h; rfl
        · exact V.noConfusion h
    | bi _ _ =>
      constructor
      · intro h; exact False.elim h
      · rintro (h | ⟨_, h⟩) <;> exact V.noConfusion h
    | di m' j =>
      constructor
      · intro h; change m = m' at h; subst h; right; exact ⟨j, rfl⟩
      · rintro (h | ⟨_, h⟩)
        · exact V.noConfusion h
        · cases h; rfl
    | leaf _ _ =>
      constructor
      · intro h; exact False.elim h
      · rintro (h | ⟨_, h⟩) <;> exact V.noConfusion h
  rw [heq, Finset.card_union_of_disjoint hAB, Finset.card_singleton,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Exact degree of `di m j`: `k`. -/
lemma degree_di (k : ℕ) (m : Fin (2 * k - 2)) (j : Fin (k - 1)) :
    (G k).degree (.di m j) = k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (G k).neighborFinset (.di m j) = Finset.univ.image (V.bi m) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    cases x with
    | bi m' i =>
      constructor
      · intro h; change m = m' at h; subst h; exact ⟨i, rfl⟩
      · rintro ⟨_, h⟩; cases h; rfl
    | core _ | hub _ | di _ _ | leaf _ _ =>
      constructor
      · intro h; exact False.elim h
      · rintro ⟨_, h⟩; exact V.noConfusion h
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]

/-- Exact degree of `leaf m r`: `1`. -/
lemma degree_leaf (k : ℕ) (m : Fin (2 * k - 2)) (r : Fin (k - 1)) :
    (G k).degree (.leaf m r) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (G k).neighborFinset (.leaf m r) = {V.hub m} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases x with
    | hub m' =>
      constructor
      · intro h; change m = m' at h; subst h; rfl
      · intro h; cases h; rfl
    | core _ | bi _ _ | di _ _ | leaf _ _ =>
      constructor
      · intro h; exact False.elim h
      · intro h; exact V.noConfusion h
  rw [heq, Finset.card_singleton]

/-- Exact count of vertices with degree `> k`: `2 * k + 1` (the `3` core vertices and `2k - 2` hubs). -/
lemma card_deg_gt {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun v : V k ↦ k < (G k).degree v).card = 2 * k + 1 := by
  let A : Finset (V k) := Finset.univ.image V.core
  let B : Finset (V k) := Finset.univ.image V.hub
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hxB
    exact V.noConfusion h
  have heq : (Finset.univ.filter fun v : V k ↦ k < (G k).degree v) = A ∪ B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B,
      Finset.mem_image]
    cases x with
    | core c =>
      rw [degree_core hk c]
      constructor
      · intro _; left; exact ⟨c, rfl⟩
      · intro _; omega
    | hub m =>
      rw [degree_hub hk m]
      constructor
      · intro _; right; exact ⟨m, rfl⟩
      · intro _; omega
    | bi m i =>
      rw [degree_bi hk m i]
      constructor
      · intro h; omega
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact V.noConfusion h
    | di m j =>
      rw [degree_di k m j]
      constructor
      · intro h; omega
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact V.noConfusion h
    | leaf m r =>
      rw [degree_leaf k m r]
      constructor
      · intro h; omega
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact V.noConfusion h
  rw [heq, Finset.card_union_of_disjoint hAB,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Exact count of vertices with degree `≥ 2 * k`: also `2 * k + 1`. -/
lemma card_deg_ge_two_mul {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun v : V k ↦ 2 * k ≤ (G k).degree v).card = 2 * k + 1 := by
  have heq : (Finset.univ.filter fun v : V k ↦ 2 * k ≤ (G k).degree v) =
      (Finset.univ.filter fun v : V k ↦ k < (G k).degree v) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases x with
    | core c => rw [degree_core hk c]; omega
    | hub m => rw [degree_hub hk m]; omega
    | bi m i => rw [degree_bi hk m i]; omega
    | di m j => rw [degree_di k m j]; omega
    | leaf m r => rw [degree_leaf k m r]; omega
  rw [heq, card_deg_gt hk]

private lemma fin3_ne_cases (c₁ c₂ : Fin 3) (hne : c₁ ≠ c₂) :
    c₂ = c₁ + 1 ∨ c₂ = c₁ + 2 := by
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all

private lemma fin3_add1_ne_add2 (c : Fin 3) : c + 1 ≠ c + 2 := by
  fin_cases c <;> decide

private lemma fin3_add1_ne_self (c : Fin 3) : c + 1 ≠ c := by
  fin_cases c <;> decide

private lemma fin3_add2_ne_self (c : Fin 3) : c + 2 ≠ c := by
  fin_cases c <;> decide

/-- Valid strict preference profile on `DegExc.G k` (`k ≥ 2`). -/
def profile {k : ℕ} (hk : 2 ≤ k) : GraphProfile (G k) where
  rank u v :=
    if (G k).Adj u v then
      match u, v with
      | .core c₁, .core c₂ => if c₂ = c₁ + 1 then 1 else k + 1
      | .core _, .hub m => if m.val < k - 1 then m.val + 2 else m.val + 3
      | .hub _, .bi _ i => i.val + 1
      | .hub _, .leaf _ r => k + 1 + r.val
      | .hub _, .core c => 2 * k + c.val
      | .bi _ _, .hub _ => 1
      | .bi _ _, .di _ j => j.val + 2
      | .di _ _, .bi _ i => i.val + 1
      | .leaf _ _, .hub _ => 1
      | _, _ => 0
    else (G k).degree u + 1
  rank_pos u v huv := by
    rw [if_pos huv]
    cases u <;> cases v <;> simp only [G, adj] at huv ⊢
    all_goals first | omega | (split_ifs <;> omega)
  rank_le u v huv := by
    rw [if_pos huv]
    cases u with
    | core c₁ =>
      rw [degree_core hk c₁]
      cases v with
      | core c₂ => dsimp only; split_ifs <;> omega
      | hub m => dsimp only; split_ifs <;> omega
      | bi _ _ | di _ _ | leaf _ _ => exact False.elim huv
    | hub m₁ =>
      rw [degree_hub hk m₁]
      cases v with
      | core c => dsimp only; omega
      | bi _ i => dsimp only; omega
      | leaf _ r => dsimp only; omega
      | hub _ | di _ _ => exact False.elim huv
    | bi m₁ i₁ =>
      rw [degree_bi hk m₁ i₁]
      cases v with
      | hub _ => dsimp only; omega
      | di _ j => dsimp only; omega
      | core _ | bi _ _ | leaf _ _ => exact False.elim huv
    | di m₁ j₁ =>
      rw [degree_di k m₁ j₁]
      cases v with
      | bi _ i => dsimp only; omega
      | core _ | hub _ | di _ _ | leaf _ _ => exact False.elim huv
    | leaf m₁ r₁ =>
      rw [degree_leaf k m₁ r₁]
      cases v with
      | hub _ => dsimp only; omega
      | core _ | bi _ _ | di _ _ | leaf _ _ => exact False.elim huv
  rank_inj u v₁ v₂ h₁ h₂ heq := by
    rw [if_pos h₁, if_pos h₂] at heq
    cases u with
    | core c =>
      cases v₁ with
      | core c₁ =>
        cases v₂ with
        | core c₂ =>
          dsimp only at heq
          rcases fin3_ne_cases c c₁ h₁ with rfl | rfl <;>
          rcases fin3_ne_cases c c₂ h₂ with rfl | rfl
          · rfl
          · rw [if_pos rfl, if_neg (fin3_add1_ne_add2 c).symm] at heq; omega
          · rw [if_neg (fin3_add1_ne_add2 c).symm, if_pos rfl] at heq; omega
          · rfl
        | hub m =>
          dsimp only at heq; split_ifs at heq <;> omega
        | bi _ _ | di _ _ | leaf _ _ => exact False.elim h₂
      | hub m₁ =>
        cases v₂ with
        | core c₂ =>
          dsimp only at heq; split_ifs at heq <;> omega
        | hub m₂ =>
          dsimp only at heq
          congr 1; apply Fin.ext
          split_ifs at heq <;> omega
        | bi _ _ | di _ _ | leaf _ _ => exact False.elim h₂
      | bi _ _ | di _ _ | leaf _ _ => exact False.elim h₁
    | hub m =>
      cases v₁ with
      | core c₁ =>
        cases v₂ with
        | core c₂ => dsimp only at heq; congr 1; apply Fin.ext; omega
        | bi _ _ => dsimp only at heq; omega
        | leaf _ _ => dsimp only at heq; omega
        | hub _ | di _ _ => exact False.elim h₂
      | bi m₁ i₁ =>
        change m = m₁ at h₁; subst h₁
        cases v₂ with
        | core _ => dsimp only at heq; omega
        | bi m₂ i₂ =>
          change m = m₂ at h₂; subst h₂
          dsimp only at heq; congr 1; apply Fin.ext; omega
        | leaf _ _ => dsimp only at heq; omega
        | hub _ | di _ _ => exact False.elim h₂
      | leaf m₁ r₁ =>
        change m = m₁ at h₁; subst h₁
        cases v₂ with
        | core _ => dsimp only at heq; omega
        | bi _ _ => dsimp only at heq; omega
        | leaf m₂ r₂ =>
          change m = m₂ at h₂; subst h₂
          dsimp only at heq; congr 1; apply Fin.ext; omega
        | hub _ | di _ _ => exact False.elim h₂
      | hub _ | di _ _ => exact False.elim h₁
    | bi m i =>
      cases v₁ with
      | hub m₁ =>
        change m = m₁ at h₁; subst h₁
        cases v₂ with
        | hub m₂ => change m = m₂ at h₂; subst h₂; rfl
        | di _ _ => dsimp only at heq; omega
        | core _ | bi _ _ | leaf _ _ => exact False.elim h₂
      | di m₁ j₁ =>
        change m = m₁ at h₁; subst h₁
        cases v₂ with
        | hub _ => dsimp only at heq; omega
        | di m₂ j₂ =>
          change m = m₂ at h₂; subst h₂
          dsimp only at heq; congr 1; apply Fin.ext; omega
        | core _ | bi _ _ | leaf _ _ => exact False.elim h₂
      | core _ | bi _ _ | leaf _ _ => exact False.elim h₁
    | di m j =>
      cases v₁ with
      | bi m₁ i₁ =>
        change m = m₁ at h₁; subst h₁
        cases v₂ with
        | bi m₂ i₂ =>
          change m = m₂ at h₂; subst h₂
          dsimp only at heq; congr 1; apply Fin.ext; omega
        | core _ | hub _ | di _ _ | leaf _ _ => exact False.elim h₂
      | core _ | hub _ | di _ _ | leaf _ _ => exact False.elim h₁
    | leaf m r =>
      cases v₁ with
      | hub m₁ =>
        change m = m₁ at h₁; subst h₁
        cases v₂ with
        | hub m₂ => change m = m₂ at h₂; subst h₂; rfl
        | core _ | bi _ _ | di _ _ | leaf _ _ => exact False.elim h₂
      | core _ | bi _ _ | di _ _ | leaf _ _ => exact False.elim h₁
  rank_self u := by rw [if_neg ((G k).loopless u)]

/-- **Core obstruction theorem:** `DegExc.G k` admits NO `k`-stable matching under `profile hk`
(`k ≥ 2`), proving `¬ GraphBound (DegExc.G k) k`. -/
lemma not_graphBound_G {k : ℕ} (hk : 2 ≤ k) : ¬ GraphBound (G k) k := by
  intro hgb
  obtain ⟨μ, hμ_acc, hμ_stab⟩ := hgb (profile hk)
  -- Claim 1: no `hub m` can be matched to any `core c` (by pigeonhole on `bi m i ↦ di m j`).
  have hno_hub_core : ∀ (m : Fin (2 * k - 2)) (c : Fin 3), μ.val (.hub m) ≠ .core c := by
    intro m c hmc
    -- Every `bi m i` must be matched to some `di m j`.
    have hbi_to_di : ∀ i : Fin k, ∃ j : Fin (k - 1), μ.val (.bi m i) = .di m j := by
      intro i
      have hadj : (G k).Adj (.hub m) (.bi m i) := rfl
      have hne_hb : μ.val (.hub m) ≠ .bi m i := by rw [hmc]; intro h; exact V.noConfusion h
      have hrk_hub : (profile hk).rank (.hub m) (.bi m i) + k ≤
          (profile hk).rank (.hub m) (μ.val (.hub m)) := by
        rw [hmc]
        have h1 : (profile hk).rank (.hub m) (.bi m i) = i.val + 1 := by
          simp [profile, G, adj]
        have h2 : (profile hk).rank (.hub m) (.core c) = 2 * k + c.val := by
          simp [profile, G, adj]
        omega
      have hbi_not_blk : ¬ ((profile hk).rank (.bi m i) (.hub m) + k ≤
          (profile hk).rank (.bi m i) (μ.val (.bi m i))) := fun h ↦
        hμ_stab (.hub m) (.bi m i) ⟨hadj, hne_hb, hrk_hub, h⟩
      have hbi_rk1 : (profile hk).rank (.bi m i) (.hub m) = 1 := by
        simp [profile, G, adj]
      have hbi_moved : μ.val (.bi m i) ≠ .bi m i := by
        intro hfix
        apply hbi_not_blk
        rw [hfix, (profile hk).rank_self, degree_bi hk m i, hbi_rk1]
        omega
      have hbi_adj : (G k).Adj (.bi m i) (μ.val (.bi m i)) := (hμ_acc (.bi m i)).resolve_left hbi_moved
      cases hmv : μ.val (.bi m i) with
      | hub m' =>
        rw [hmv] at hbi_adj
        change m = m' at hbi_adj; subst hbi_adj
        have := μ.2 (.bi m i)
        rw [hmv, hmc] at this
        exact V.noConfusion this
      | di m' j =>
        rw [hmv] at hbi_adj
        change m = m' at hbi_adj; subst hbi_adj
        exact ⟨j, rfl⟩
      | core _ | bi _ _ | leaf _ _ =>
        rw [hmv] at hbi_adj
        exact False.elim hbi_adj
    -- Pigeonhole: `Fin k` injects into `Fin (k - 1)` via `μ`.
    choose f hf using hbi_to_di
    have hfinj : Function.Injective f := by
      intro i₁ i₂ hfeq
      have h1 : μ.val (.bi m i₁) = μ.val (.bi m i₂) := by rw [hf i₁, hf i₂, hfeq]
      have h2 := μ.val.injective h1
      cases h2; rfl
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at hcard
    omega
  -- Claim 2: every `core c` is mapped into `{core 0, core 1, core 2}`.
  have hcore_in : ∀ c : Fin 3, ∃ c' : Fin 3, μ.val (.core c) = .core c' := by
    intro c
    rcases hμ_acc (.core c) with hfix | hadj
    · exact ⟨c, hfix⟩
    · cases hmv : μ.val (.core c) with
      | core c' => exact ⟨c', rfl⟩
      | hub m =>
        have hmc : μ.val (.hub m) = .core c := by rw [← hmv, μ.2 (.core c)]
        exact False.elim (hno_hub_core m c hmc)
      | bi _ _ | di _ _ | leaf _ _ =>
        rw [hmv] at hadj; exact False.elim hadj
  -- An involution on `Fin 3` has a fixed point `c₀`.
  have hfix_ex : ∃ c₀ : Fin 3, μ.val (.core c₀) = .core c₀ := by
    obtain ⟨c0, hc0⟩ := hcore_in 0
    obtain ⟨c1, hc1⟩ := hcore_in 1
    obtain ⟨c2, hc2⟩ := hcore_in 2
    by_cases h0 : c0 = 0
    · exact ⟨0, by rw [hc0, h0]⟩
    by_cases h1 : c1 = 1
    · exact ⟨1, by rw [hc1, h1]⟩
    by_cases h2 : c2 = 2
    · exact ⟨2, by rw [hc2, h2]⟩
    -- Otherwise `c0 ∈ {1, 2}`: if `c0 = 1`, then `μ (core 1) = core 0`, forcing `c2 = 2` (since `μ` is injective).
    have hinj : ∀ a b : Fin 3, μ.val (.core a) = μ.val (.core b) → a = b := by
      intro a b h; exact V.core.inj (μ.val.injective h)
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro x; fin_cases x <;> simp
    rcases hfin3 c0 with rfl | rfl | rfl
    · exact absurd rfl h0
    · have h10 : μ.val (.core 1) = .core 0 := by rw [← hc0, μ.2 (.core 0)]
      rcases hfin3 c2 with rfl | rfl | rfl
      · exact absurd (hinj 2 1 (hc2.trans h10.symm)) (by decide)
      · exact absurd (hinj 2 0 (hc2.trans hc0.symm)) (by decide)
      · exact absurd rfl h2
    · have h20 : μ.val (.core 2) = .core 0 := by rw [← hc0, μ.2 (.core 0)]
      rcases hfin3 c1 with rfl | rfl | rfl
      · exact absurd (hinj 1 2 (hc1.trans h20.symm)) (by decide)
      · exact absurd rfl h1
      · exact absurd (hinj 1 0 (hc1.trans hc0.symm)) (by decide)
  obtain ⟨c₀, hc₀⟩ := hfix_ex
  have hrk_c0 : (profile hk).rank (.core c₀) (μ.val (.core c₀)) = 2 * k + 1 := by
    rw [hc₀, (profile hk).rank_self, degree_core hk c₀]
  obtain ⟨c', hc'⟩ := hcore_in (c₀ + 1)
  have hc'_ne0 : c' ≠ c₀ := by
    intro heq
    have h1 := V.core.inj (μ.val.injective (hc'.trans ((congrArg V.core heq).trans hc₀.symm)))
    exact fin3_add1_ne_self c₀ h1
  rcases fin3_ne_cases c₀ c' hc'_ne0.symm with rfl | rfl
  · -- `μ (core (c₀ + 1)) = core (c₀ + 1)` (fixed): `{core c₀, core (c₀ + 1)}` `k`-blocks!
    have hadj : (G k).Adj (.core c₀) (.core (c₀ + 1)) := (fin3_add1_ne_self c₀).symm
    have hne : μ.val (.core c₀) ≠ .core (c₀ + 1) := by
      rw [hc₀]; intro h; exact fin3_add1_ne_self c₀ (V.core.inj h).symm
    have h1 : (profile hk).rank (.core c₀) (.core (c₀ + 1)) = 1 := by
      show (if (G k).Adj _ _ then _ else _) = 1
      rw [if_pos hadj]; simp
    have h2 : (profile hk).rank (.core (c₀ + 1)) (.core c₀) = k + 1 := by
      have hne1 : c₀ ≠ (c₀ + 1) + 1 := by fin_cases c₀ <;> decide
      have hadj' : (G k).Adj (.core (c₀ + 1)) (.core c₀) := fin3_add1_ne_self c₀
      show (if (G k).Adj _ _ then (if c₀ = (c₀ + 1) + 1 then 1 else k + 1) else _) = k + 1
      rw [if_pos hadj', if_neg hne1]
    have h3 : (profile hk).rank (.core (c₀ + 1)) (μ.val (.core (c₀ + 1))) = 2 * k + 1 := by
      rw [hc', (profile hk).rank_self, degree_core hk (c₀ + 1)]
    exact hμ_stab (.core c₀) (.core (c₀ + 1)) ⟨hadj, hne, by omega, by omega⟩
  · -- `μ (core (c₀ + 1)) = core (c₀ + 2)`, so `μ (core (c₀ + 2)) = core (c₀ + 1)`:
    -- `{core (c₀ + 2), core c₀}` `k`-blocks!
    have hμ2 : μ.val (.core (c₀ + 2)) = .core (c₀ + 1) := by
      rw [← hc', μ.2 (.core (c₀ + 1))]
    have hadj : (G k).Adj (.core (c₀ + 2)) (.core c₀) := fin3_add2_ne_self c₀
    have hne : μ.val (.core (c₀ + 2)) ≠ .core c₀ := by
      rw [hμ2]; intro h; exact fin3_add1_ne_self c₀ (V.core.inj h)
    have h20 : (profile hk).rank (.core (c₀ + 2)) (.core c₀) = 1 := by
      have heq : c₀ = (c₀ + 2) + 1 := by fin_cases c₀ <;> decide
      show (if (G k).Adj _ _ then (if c₀ = (c₀ + 2) + 1 then 1 else k + 1) else _) = 1
      rw [if_pos hadj, if_pos heq]
    have h21 : (profile hk).rank (.core (c₀ + 2)) (.core (c₀ + 1)) = k + 1 := by
      have hadj21 : (G k).Adj (.core (c₀ + 2)) (.core (c₀ + 1)) := (fin3_add1_ne_add2 c₀).symm
      have hne21 : c₀ + 1 ≠ (c₀ + 2) + 1 := by fin_cases c₀ <;> decide
      show (if (G k).Adj _ _ then (if c₀ + 1 = (c₀ + 2) + 1 then 1 else k + 1) else _) = k + 1
      rw [if_pos hadj21, if_neg hne21]
    have h02 : (profile hk).rank (.core c₀) (.core (c₀ + 2)) = k + 1 := by
      have hadj02 : (G k).Adj (.core c₀) (.core (c₀ + 2)) := (fin3_add2_ne_self c₀).symm
      have hne02 : c₀ + 2 ≠ c₀ + 1 := (fin3_add1_ne_add2 c₀).symm
      show (if (G k).Adj _ _ then (if c₀ + 2 = c₀ + 1 then 1 else k + 1) else _) = k + 1
      rw [if_pos hadj02, if_neg hne02]
    exact hμ_stab (.core (c₀ + 2)) (.core c₀)
      ⟨hadj, hne, by rw [hμ2, h20, h21]; omega, by rw [h02, hrk_c0]; omega⟩

/-- **Exact threshold of `DegExc.G k` (`k ≥ 2`):** `graphThreshold (DegExc.G k) = k + 1`.
The upper bound is a 10-line corollary of our own Master Local Theorem 56a
(`graphThreshold_le_of_highDeg_degInGt_add_card`) at threshold `k + 1`! -/
lemma graphThreshold_G_eq {k : ℕ} (hk : 2 ≤ k) :
    graphThreshold (G k) = k + 1 := by
  apply le_antisymm
  · refine graphThreshold_le_of_highDeg_degInGt_add_card (k := k + 1) (by omega) ?_
    intro u hu
    -- Only `hub m` has degree `≥ 2 * (k + 1) = 2 * k + 2`.
    have hH_le : (Finset.univ.filter fun v : V k ↦ 2 * (k + 1) ≤ (G k).degree v).card ≤ 2 * k - 2 := by
      have hsub : (Finset.univ.filter fun v : V k ↦ 2 * (k + 1) ≤ (G k).degree v) ⊆
          Finset.univ.image V.hub := by
        intro v hv
        have hd := (Finset.mem_filter.mp hv).2
        cases v with
        | hub m => exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
        | core c => rw [degree_core hk c] at hd; omega
        | bi m i => rw [degree_bi hk m i] at hd; omega
        | di m j => rw [degree_di k m j] at hd; omega
        | leaf m r => rw [degree_leaf k m r] at hd; omega
      calc (Finset.univ.filter fun v : V k ↦ 2 * (k + 1) ≤ (G k).degree v).card
          ≤ (Finset.univ.image (V.hub (k := k))).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (2 * k - 2))).card := Finset.card_image_le
        _ = 2 * k - 2 := by simp
    cases u with
    | hub m =>
      have hS_adj_le : ((Finset.univ.filter fun v : V k ↦ k + 1 < (G k).degree v).filter
          ((G k).Adj (.hub m))).card ≤ 3 := by
        have hsub : ((Finset.univ.filter fun v : V k ↦ k + 1 < (G k).degree v).filter
            ((G k).Adj (.hub m))) ⊆ Finset.univ.image V.core := by
          intro v hv
          have hv1 := Finset.mem_filter.mp hv
          have hd := (Finset.mem_filter.mp hv1.1).2
          have hadj := hv1.2
          cases v with
          | core c => exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
          | bi m' i => rw [degree_bi hk m' i] at hd; omega
          | leaf m' r => rw [degree_leaf k m' r] at hd; omega
          | hub _ | di _ _ => exact False.elim hadj
        calc ((Finset.univ.filter fun v : V k ↦ k + 1 < (G k).degree v).filter
              ((G k).Adj (.hub m))).card
            ≤ (Finset.univ.image (V.core (k := k))).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
          _ = 3 := by simp
      omega
    | core c => rw [degree_core hk c] at hu; omega
    | bi m i => rw [degree_bi hk m i] at hu; omega
    | di m j => rw [degree_di k m j] at hu; omega
    | leaf m r => rw [degree_leaf k m r] at hu; omega
  · by_contra hlt
    exact not_graphBound_G hk ((graphThreshold_spec (G k)).2.of_le (by omega))

end DegExc

/-- **Explicit Connected Shared-Blocker Extremals (Theorem 56c):**
for every `k ≥ 1`, there exists a connected finite simple graph `G` with exactly `2 * k + 1`
vertices of degree `> k`, exactly `2 * k + 1` vertices of degree `≥ 2 * k`, and exact threshold
`graphThreshold G = k + 1` (`K_3` for `k = 1`, `DegExc.G k` for `k ≥ 2`, strictly beating `K_{2k+3}`'s
`2 * k + 3` for every `k ≥ 2`). Together with `graphThreshold_le_of_card_deg_gt_le`, this pins
`D(k) = min { |{v : k < deg(v)}| : K(G) > k }` inside `[k + 1, 2 * k + 1]` for all `k ≥ 1`. -/
theorem exists_connected_card_deg_gt_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (Finset.univ.filter fun v : W ↦ k < G.degree v).card = 2 * k + 1 ∧
      (Finset.univ.filter fun v : W ↦ 2 * k ≤ G.degree v).card = 2 * k + 1 ∧
      graphThreshold G = k + 1 := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance,
      connected_top_fin_de (by omega), ?_, ?_, ?_⟩
    · have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := fun v ↦ by
        fin_cases v <;> decide
      have heq : (Finset.univ.filter fun v : Fin 3 ↦ 1 < (⊤ : SimpleGraph (Fin 3)).degree v) =
          Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; rw [hdeg v]; omega
      rw [heq, Finset.card_univ, Fintype.card_fin]
    · have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := fun v ↦ by
        fin_cases v <;> decide
      have heq : (Finset.univ.filter fun v : Fin 3 ↦ 2 * 1 ≤ (⊤ : SimpleGraph (Fin 3)).degree v) =
          Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; rw [hdeg v]
      rw [heq, Finset.card_univ, Fintype.card_fin]
    · rw [graphThreshold_top_eq (by omega)]; norm_num
  · have hk2 : 2 ≤ k := by omega
    exact ⟨DegExc.V k, inferInstance, inferInstance, DegExc.G k, inferInstance,
      DegExc.connected_G hk2, DegExc.card_deg_gt hk2, DegExc.card_deg_ge_two_mul hk2,
      DegExc.graphThreshold_G_eq hk2⟩

end Roommates
