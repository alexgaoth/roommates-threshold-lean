import RoommatesGraph.EvenDense5
import RoommatesGraph.OddDenseBound
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local `3`-factor-critical unmatched-set bounds and Ore/Dirac perfect-matching criteria

This module generalizes the odd-order dense structural bounds of `RoommatesGraph.OddDenseBound`
from global minimum degree `|V| - 3 ≤ d_G(v)` to arbitrary finite simple graphs `G` with
`Δ(G) ≤ 2 * k`, requiring only a local `3`-factor-criticality hypothesis on the unmatched set `U`
of a maximal (or maximum-cardinality) mutual-top-`k` matching `μ₀`.

## Main results

1. **Pure graph theory (`exists_pm_of_ore_subset`, `locally3FC_of_minDeg_subset`):**
   * `Roommates.exists_pm_of_ore_subset`: Ore's sufficient condition for a perfect matching on an
     induced subgraph `G[S]` (`2 ∣ |S|` and `|S| ≤ deg_{G[S]}(u) + deg_{G[S]}(v)` for every
     non-adjacent pair `u, v ∈ S` implies `HasPMOn G S`).
   * `Roommates.locally3FC_of_minDeg_subset`: any odd subset `U` with
     `|U| + 3 ≤ 2 * deg_{G[U]}(v)` for every `v ∈ U` is locally `3`-factor-critical.

2. **Local `3`-factor-critical unmatched-set structure (`locally3FC_unmatched_bijection`,
   `locally3FC_unmatched_deg_le`):**
   * `Roommates.locally3FC_unmatched_bijection`: if `Δ(G) ≤ 2 * k`, `p` has no `k`-stable matching,
     and `μ₀` is a maximal `M_k`-matching whose unmatched set `U` is locally `3`-factor-critical,
     then there is a bijection `f : α ≃ α` preserving `U` such that every `v ∈ U` satisfies
     `G.degree v = 2 * k`, `p.rank v (f.symm v) = 1`, `p.rank v (f v) = k + 1`, and
     `k + 1 ≤ p.rank v w` for all `w ∈ U \ {f.symm v}` adjacent to `v`.
   * `Roommates.locally3FC_unmatched_deg_le`: consequently, every `v ∈ U` satisfies
     `G.degree v = 2 * k`, `deg_{G[U]}(v) ≤ k + 1`, and `k - 1 ≤ |N_G(v) \ U|` (hence
     `k - 1 ≤ |V| - |U|`).

3. **1-swap no-cross-`M_k` and cardinality bound (`locally3FC_swap_unmatched_card_bound`):**
   * `Roommates.locally3FC_swap_unmatched_card_bound`: if `μ₀` is a maximum-cardinality
     `M_k`-matching and both `U` and every 1-swap unmatched set `insert (μ₀.val x) (U.erase u)`
     (`u ∈ U`, `x ∉ U`, `G.Adj u x`) are locally `3`-factor-critical, then no cross-`M_k` edge
     connects `U` to `V \ U`, and unconditionally `|U| * (2 * k - 1) ≤ k * |V|`.

4. **Nonemptiness of `M_k(p)` under Dirac degree (`exists_goodEdge_of_dirac`):**
   * `Roommates.exists_goodEdge_of_dirac`: for any counterexample profile `p` on a graph `G` with
     `Δ(G) ≤ 2 * k`, if either `|V|` is even and `∀ v, |V| ≤ 2 * G.degree v`, or `|V|` is odd,
     `2 ≤ k`, and `∀ v, |V| + 3 ≤ 2 * G.degree v`, then `M_k(p)` is nonempty.

5. **Pure graph-theoretic pruning end statement (`graphThreshold_le_of_locally3FC_prune`):**
   * `Roommates.graphBound_of_locally3FC_prune` / `Roommates.graphThreshold_le_of_locally3FC_prune`:
     combines `MaxDegBound` (matching in `G[U]` covering non-isolated degree-`2 * k` vertices,
     which subsumes both a PM on `U` and a near-PM leaving a low-degree vertex unmatched),
     `EvenDense5` (bipartite cover on `U`), and the new local `3`-factor-critical degree-cap
     and 1-swap cardinality criteria into a single pure graph-only condition implying `K(G) ≤ k`.
-/

namespace Roommates

section FactorCriticalBound

variable {α : Type*} [Fintype α]

/-- The induced subgraph `G[S]` admits a perfect matching. -/
def HasPMOn (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∃ ν : Matching α, IsAcceptable G ν ∧ ∀ x, ν.val x ≠ x ↔ x ∈ S

/-- A subset `U` is **locally `3`-factor-critical** in `G` if `|U|` is odd, deleting any single
vertex `u ∈ U` leaves a perfect matching in `G`, and deleting any `2`-path `u - v - w` inside
`G[U]` leaves a perfect matching in `G`. -/
def IsLocallyThreeFactorCritical [DecidableEq α] (G : SimpleGraph α) (U : Finset α) : Prop :=
  ¬(2 ∣ U.card) ∧
  (∀ u ∈ U, HasPMOn G (U.erase u)) ∧
  (∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U,
    u ≠ v → v ≠ w → u ≠ w → G.Adj u v → G.Adj v w →
    HasPMOn G (((U.erase u).erase v).erase w))

/-! ### Part 1: Ore's and Dirac's perfect-matching theorems on induced subgraphs -/

/-- The support `{x | ν x ≠ x}` of any involution `ν : Matching α` has even cardinality. -/
private lemma even_card_support_matching [DecidableEq α] (ν : Matching α) :
    2 ∣ (Finset.univ.filter fun x : α ↦ ν.val x ≠ x).card := by
  classical
  -- Prove `2 ∣ s.card` for any `ν`-invariant finset `s` of moved points by strong induction on `s.card`.
  have haux : ∀ n : ℕ, ∀ s : Finset α, s.card = n →
      (∀ x ∈ s, ν.val x ≠ x ∧ ν.val x ∈ s) → 2 ∣ s.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hcard hinv
      by_cases hne : s.Nonempty
      · obtain ⟨a, ha⟩ := hne
        have ⟨hnea, hfa_mem⟩ := hinv a ha
        set b := ν.val a with hb_def
        have hba : b ≠ a := hnea
        have hb_mem_erase : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hba, hfa_mem⟩
        let s' := (s.erase a).erase b
        have hcard' : s'.card + 2 = s.card := by
          have h1 := Finset.card_erase_of_mem ha
          have h2 : s'.card = (s.erase a).card - 1 := Finset.card_erase_of_mem hb_mem_erase
          have hpos : 2 ≤ s.card := by
            have hsub : ({a, b} : Finset α) ⊆ s := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact ha
              · rw [Finset.mem_singleton.mp hz']; exact hfa_mem
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hba.symm] at this
            exact this
          omega
        have hinv' : ∀ x ∈ s', ν.val x ≠ x ∧ ν.val x ∈ s' := by
          intro x hx
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hxs : x ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          refine ⟨(hinv x hxs).1, ?_⟩
          have hfxa : ν.val x ≠ a := fun h ↦ hxb (by rw [hb_def, ← h, ν.2 x])
          have hfxb : ν.val x ≠ b := fun h ↦ hxa (by rw [← ν.2 x, h, hb_def, ν.2 a])
          exact Finset.mem_erase.mpr ⟨hfxb, Finset.mem_erase.mpr ⟨hfxa, (hinv x hxs).2⟩⟩
        have hdvd := ih s'.card (by omega) s' rfl hinv'
        obtain ⟨m, hm⟩ := hdvd
        exact ⟨m + 1, by omega⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact ⟨0, rfl⟩
  refine haux _ _ rfl fun x hx ↦ ?_
  have hne : ν.val x ≠ x := (Finset.mem_filter.mp hx).2
  refine ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro h
  exact hne (h.symm.trans (ν.2 x))

/-- Add a single unmatched edge `{u, w}` to an acceptable matching `ν`. -/
private def addEdgeMatching [DecidableEq α] (ν : Matching α) (u w : α)
    (huw : u ≠ w) (hfu : ν.val u = u) (hfw : ν.val w = w) : Matching α := by
  have hinv := ν.2
  have hne : ∀ x, x ≠ u → x ≠ w → ν.val x ≠ u ∧ ν.val x ≠ w := by
    intro x hxu hxw
    refine ⟨fun h ↦ hxu (by rw [← hinv x, h, hfu]), fun h ↦ hxw (by rw [← hinv x, h, hfw])⟩
  let f : α → α := fun x ↦ if x = u then w else if x = w then u else ν.val x
  have hff : ∀ x, f (f x) = x := by
    intro x
    by_cases hxu : x = u
    · subst hxu; simp [f, huw.symm]
    by_cases hxw : x = w
    · subst hxw; simp [f]
    · have ⟨h1, h2⟩ := hne x hxu hxw
      simp [f, hxu, hxw, h1, h2, hinv x]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

/-- Augment an acceptable matching `ν` along a length-3 alternating path `u - x - y - v`, where
`u, v` are distinct unmatched vertices and `y = ν.val x ≠ x`. -/
private def augmentPath3 [DecidableEq α] (ν : Matching α) (u v x : α)
    (huv : u ≠ v) (hfu : ν.val u = u) (hfv : ν.val v = v) (hx : ν.val x ≠ x) : Matching α := by
  set y := ν.val x with hy_def
  have hinv := ν.2
  have hxy : x ≠ y := hx.symm
  have hxu : x ≠ u := fun h ↦ hx (by rw [hy_def, h, hfu])
  have hxv : x ≠ v := fun h ↦ hx (by rw [hy_def, h, hfv])
  have hyu : y ≠ u := fun h ↦ hxu (by rw [← hinv x, ← hy_def, h, hfu])
  have hyv : y ≠ v := fun h ↦ hxv (by rw [← hinv x, ← hy_def, h, hfv])
  let f : α → α := fun z ↦
    if z = u then x
    else if z = x then u
    else if z = v then y
    else if z = y then v
    else ν.val z
  have hff : ∀ z, f (f z) = z := by
    intro z
    by_cases hzu : z = u
    · subst hzu; simp [f, hxu]
    by_cases hzx : z = x
    · subst hzx; simp [f, hxu]
    by_cases hzv : z = v
    · subst hzv; simp [f, huv.symm, hxv.symm, hyu, hxy.symm, hyv]
    by_cases hzy : z = y
    · subst hzy; simp [f, huv.symm, hxv.symm, hyu, hxy.symm, hyv]
    · have h1 : ν.val z ≠ u := fun h ↦ hzu (by rw [← hinv z, h, hfu])
      have h2 : ν.val z ≠ x := fun h ↦ hzy (by rw [← hinv z, h])
      have h3 : ν.val z ≠ v := fun h ↦ hzv (by rw [← hinv z, h, hfv])
      have h4 : ν.val z ≠ y := fun h ↦ hzx (by rw [← hinv z, h, hy_def, hinv x])
      simp [f, hzu, hzx, hzv, hzy, h1, h2, h3, h4, hinv z]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

/-- **Ore's perfect-matching theorem on an induced subgraph:**
if `S` has even cardinality and every pair of distinct non-adjacent vertices `u, v ∈ S` satisfies
`S.card ≤ deg_{G[S]}(u) + deg_{G[S]}(v)`, then `G[S]` has a perfect matching. -/
theorem exists_pm_of_ore_subset [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (heven : 2 ∣ S.card)
    (hore : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬G.Adj u v →
      S.card ≤ (S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card) :
    HasPMOn G S := by
  classical
  let Good : Matching α → Prop := fun ν ↦ IsAcceptable G ν ∧ ∀ x, ν.val x ≠ x → x ∈ S
  let sz : Matching α → ℕ := fun ν ↦ (Finset.univ.filter fun x ↦ ν.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching α)).filter Good).Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAcceptable_emptyMatching G,
      fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨ν, hν_mem, hν_max⟩ := Finset.exists_max_image _ sz hne
  obtain ⟨hacc, hsub⟩ := (Finset.mem_filter.mp hν_mem).2
  set M := Finset.univ.filter fun x : α ↦ ν.val x ≠ x with hM_def
  have hMS : M ⊆ S := fun x hx ↦ hsub x (Finset.mem_filter.mp hx).2
  set R := S \ M with hR_def
  by_cases hR_empty : R = ∅
  · refine ⟨ν, hacc, fun x ↦ ⟨hsub x, fun hxS ↦ ?_⟩⟩
    by_contra hfx
    have : x ∈ R := Finset.mem_sdiff.mpr ⟨hxS, fun hm ↦ (Finset.mem_filter.mp hm).2 hfx⟩
    rw [hR_empty] at this
    exact Finset.notMem_empty x this
  · exfalso
    have hR_pos : 0 < R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR_empty)
    have hM_even : 2 ∣ M.card := even_card_support_matching ν
    have hRM_card : R.card + M.card = S.card := Finset.card_sdiff_add_card_eq_card hMS
    have hR_ge2 : 2 ≤ R.card := by
      obtain ⟨a, ha⟩ := heven
      obtain ⟨b, hb⟩ := hM_even
      omega
    obtain ⟨u, huR, v, hvR, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have huS : u ∈ S := (Finset.mem_sdiff.mp huR).1
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hvR).1
    have hfu : ν.val u = u := by
      by_contra h
      exact (Finset.mem_sdiff.mp huR).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    have hfv : ν.val v = v := by
      by_contra h
      exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    -- Helper: no two distinct vertices in `R` are adjacent in `G`.
    have hR_indep : ∀ a ∈ R, ∀ b ∈ R, ¬G.Adj a b := by
      intro a ha b hb hab
      have hab_ne : a ≠ b := G.ne_of_adj hab
      have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
      have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
      have hfa : ν.val a = a := by
        by_contra h; exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
      have hfb : ν.val b = b := by
        by_contra h; exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
      let ν' := addEdgeMatching ν a b hab_ne hfa hfb
      have hacc' : IsAcceptable G ν' := by
        intro z
        show (if z = a then b else if z = b then a else ν.val z) = z ∨
          G.Adj z (if z = a then b else if z = b then a else ν.val z)
        by_cases hza : z = a; · right; subst hza; simpa using hab
        by_cases hzb : z = b; · right; subst hzb; simpa [hab_ne.symm] using hab.symm
        simpa [hza, hzb] using hacc z
      have hsub' : ∀ z, ν'.val z ≠ z → z ∈ S := by
        intro z hz
        by_cases hza : z = a; · exact hza ▸ haS
        by_cases hzb : z = b; · exact hzb ▸ hbS
        have hz' : ν.val z ≠ z := by
          change (if z = a then b else if z = b then a else ν.val z) ≠ z at hz
          simpa [hza, hzb] using hz
        exact hsub z hz'
      have hlt : sz ν < sz ν' := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩,
            fun hm ↦ (Finset.mem_filter.mp hm).2 hfa⟩
          show (if a = a then b else if a = b then a else ν.val a) ≠ a
          simp [hab_ne.symm]
        · intro z hz
          have hz_ne : ν.val z ≠ z := (Finset.mem_filter.mp hz).2
          have hza : z ≠ a := fun h ↦ hz_ne (by rw [h, hfa])
          have hzb : z ≠ b := fun h ↦ hz_ne (by rw [h, hfb])
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
          show (if z = a then b else if z = b then a else ν.val z) ≠ z
          simpa [hza, hzb] using hz_ne
      exact absurd (hν_max ν' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc', hsub'⟩))
        (not_le.mpr hlt)
    have hnot_uv : ¬G.Adj u v := hR_indep u huR v hvR
    -- Every `S`-neighbour of `u` or `v` belongs to `M`.
    set Nu := S.filter (G.Adj u)
    set Nv := S.filter (G.Adj v)
    have hNuM : Nu ⊆ M := by
      intro x hx
      have ⟨hxS, hux⟩ := Finset.mem_filter.mp hx
      by_contra hxM
      exact hR_indep u huR x (Finset.mem_sdiff.mpr ⟨hxS, hxM⟩) hux
    have hNvM : Nv ⊆ M := by
      intro x hx
      have ⟨hxS, hvx⟩ := Finset.mem_filter.mp hx
      by_contra hxM
      exact hR_indep v hvR x (Finset.mem_sdiff.mpr ⟨hxS, hxM⟩) hvx
    -- `ν.val` injects `Nu` into `M \ Nv` (else `u - x - ν(x) - v` is a 3-edge augmenting path!).
    have hNu_le : Nu.card ≤ (M \ Nv).card := by
      refine Finset.card_le_card_of_injOn ν.val ?_ ?_
      · intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hux : G.Adj u x := (Finset.mem_filter.mp hx).2
        have hxM : x ∈ M := hNuM hx
        have hx_ne : ν.val x ≠ x := (Finset.mem_filter.mp hxM).2
        have hyM : ν.val x ∈ M := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro h; exact hx_ne (h.symm.trans (ν.2 x))
        refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hyM, ?_⟩)
        intro hyNv
        have hvy : G.Adj v (ν.val x) := (Finset.mem_filter.mp hyNv).2
        let ν' := augmentPath3 ν u v x huv hfu hfv hx_ne
        set y := ν.val x with hy_def
        have hxy : x ≠ y := hx_ne.symm
        have hxu : x ≠ u := fun h ↦ hx_ne (by rw [hy_def, h, hfu])
        have hxv : x ≠ v := fun h ↦ hx_ne (by rw [hy_def, h, hfv])
        have hyu : y ≠ u := fun h ↦ hxu (by rw [← ν.2 x, ← hy_def, h, hfu])
        have hyv : y ≠ v := fun h ↦ hxv (by rw [← ν.2 x, ← hy_def, h, hfv])
        have hacc' : IsAcceptable G ν' := by
          intro z
          show (if z = u then x else if z = x then u else if z = v then y else if z = y then v else ν.val z) = z ∨
            G.Adj z (if z = u then x else if z = x then u else if z = v then y else if z = y then v else ν.val z)
          by_cases hzu : z = u; · right; subst hzu; simpa using hux
          by_cases hzx : z = x; · right; subst hzx; simpa [hxu] using hux.symm
          by_cases hzv : z = v; · right; subst hzv; simpa [huv.symm, hxv.symm] using hvy
          by_cases hzy : z = y; · right; subst hzy; simpa [hyu, hxy.symm, hyv] using hvy.symm
          simpa [hzu, hzx, hzv, hzy] using hacc z
        have hsub' : ∀ z, ν'.val z ≠ z → z ∈ S := by
          intro z hz
          by_cases hzu : z = u; · exact hzu ▸ huS
          by_cases hzx : z = x; · exact hzx ▸ hxS
          by_cases hzv : z = v; · exact hzv ▸ hvS
          by_cases hzy : z = y; · exact hzy ▸ hMS hyM
          have hz' : ν.val z ≠ z := by
            change (if z = u then x else if z = x then u else if z = v then y else if z = y then v else ν.val z) ≠ z at hz
            simpa [hzu, hzx, hzv, hzy] using hz
          exact hsub z hz'
        have hlt : sz ν < sz ν' := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩,
              fun hm ↦ (Finset.mem_filter.mp hm).2 hfu⟩
            show (if u = u then x else if u = x then u else if u = v then y else if u = y then v else ν.val u) ≠ u
            simp [hxu]
          · intro z hz
            have hz_ne : ν.val z ≠ z := (Finset.mem_filter.mp hz).2
            have hzu : z ≠ u := fun h ↦ hz_ne (by rw [h, hfu])
            have hzv : z ≠ v := fun h ↦ hz_ne (by rw [h, hfv])
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
            show (if z = u then x else if z = x then u else if z = v then y else if z = y then v else ν.val z) ≠ z
            by_cases hzx : z = x; · subst hzx; simp [hxu, hxu.symm]
            by_cases hzy : z = y; · subst hzy; simp [hyu, hxy.symm, hyv, hyv.symm]
            simpa [hzu, hzx, hzv, hzy] using hz_ne
        exact absurd (hν_max ν' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc', hsub'⟩))
          (not_le.mpr hlt)
      · intro x₁ _ x₂ _ h
        exact ν.val.injective h
    have hdiff : (M \ Nv).card + Nv.card = M.card := Finset.card_sdiff_add_card_eq_card hNvM
    have hore_uv : S.card ≤ Nu.card + Nv.card := hore u huS v hvS huv hnot_uv
    omega

/-- **Dirac condition for local `3`-factor-criticality:**
any odd subset `U` in which every vertex has at least `(|U| + 3) / 2` neighbours inside `U` is
locally `3`-factor-critical. -/
theorem locally3FC_of_minDeg_subset [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (U : Finset α) (hodd : ¬(2 ∣ U.card))
    (hmindeg : ∀ v ∈ U, U.card + 3 ≤ 2 * (U.filter (G.Adj v)).card) :
    IsLocallyThreeFactorCritical G U := by
  refine ⟨hodd, ?_, ?_⟩
  · intro u hu
    have hcard : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem hu
    have heven : 2 ∣ (U.erase u).card := by omega
    refine exists_pm_of_ore_subset (U.erase u) heven fun a ha b hb _ _ ↦ ?_
    have haU : a ∈ U := Finset.mem_of_mem_erase ha
    have hbU : b ∈ U := Finset.mem_of_mem_erase hb
    have hda : (U.filter (G.Adj a)).card - 1 ≤ ((U.erase u).filter (G.Adj a)).card := by
      have hsub : (U.filter (G.Adj a)).erase u ⊆ (U.erase u).filter (G.Adj a) := by
        intro x hx
        rw [Finset.mem_erase, Finset.mem_filter] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩, hx.2.2⟩
      have hle := Finset.card_le_card hsub
      have her := Finset.card_erase_le (s := U.filter (G.Adj a)) (a := u)
      by_cases hmem : u ∈ U.filter (G.Adj a)
      · rw [Finset.card_erase_of_mem hmem] at hle; exact hle
      · rw [Finset.erase_eq_of_notMem hmem] at hle; omega
    have hdb : (U.filter (G.Adj b)).card - 1 ≤ ((U.erase u).filter (G.Adj b)).card := by
      have hsub : (U.filter (G.Adj b)).erase u ⊆ (U.erase u).filter (G.Adj b) := by
        intro x hx
        rw [Finset.mem_erase, Finset.mem_filter] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩, hx.2.2⟩
      have hle := Finset.card_le_card hsub
      by_cases hmem : u ∈ U.filter (G.Adj b)
      · rw [Finset.card_erase_of_mem hmem] at hle; exact hle
      · rw [Finset.erase_eq_of_notMem hmem] at hle; omega
    have hma := hmindeg a haU
    have hmb := hmindeg b hbU
    omega
  · intro u hu v hv w hw huv hvw huw _ _
    set S := ((U.erase u).erase v).erase w
    have hv1 : v ∈ U.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hw2 : w ∈ (U.erase u).erase v :=
      Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_erase.mpr ⟨huw.symm, hw⟩⟩
    have hcard : S.card = U.card - 3 := by
      rw [Finset.card_erase_of_mem hw2, Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hu]
      omega
    have heven : 2 ∣ S.card := by omega
    refine exists_pm_of_ore_subset S heven fun a ha b hb _ _ ↦ ?_
    have hS_sub : S ⊆ U :=
      (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hdrop : ∀ x ∈ U, (U.filter (G.Adj x)).card - 3 ≤ (S.filter (G.Adj x)).card := by
      intro x _
      have hsub : (U.filter (G.Adj x)) \ {u, v, w} ⊆ S.filter (G.Adj x) := by
        intro z hz
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton] at hz
        push_neg at hz
        refine Finset.mem_filter.mpr ⟨?_, hz.1.2⟩
        exact Finset.mem_erase.mpr ⟨hz.2.2.2,
          Finset.mem_erase.mpr ⟨hz.2.2.1, Finset.mem_erase.mpr ⟨hz.2.1, hz.1.1⟩⟩⟩
      have hle := Finset.card_le_card hsub
      have hsdiff : (U.filter (G.Adj x)).card - ({u, v, w} : Finset α).card ≤
          ((U.filter (G.Adj x)) \ {u, v, w}).card := Finset.le_card_sdiff _ _
      have h3 : ({u, v, w} : Finset α).card ≤ 3 := by
        calc ({u, v, w} : Finset α).card
            ≤ ({v, w} : Finset α).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({w} : Finset α).card + 1 + 1 := by
              have := Finset.card_insert_le v ({w} : Finset α); omega
          _ = 3 := by simp
      omega
    have hda := hdrop a (hS_sub ha)
    have hdb := hdrop b (hS_sub hb)
    have hma := hmindeg a (hS_sub ha)
    have hmb := hmindeg b (hS_sub hb)
    omega

/-! ### Part 2: Local `3`-factor-critical unmatched-set bijection and degree cap -/

/-- **Local `3`-factor-critical unmatched-set bijection:**
for any finite simple graph `G` with `Δ(G) ≤ 2 * k`, any counterexample profile `p`, and any
maximal `M_k`-matching `μ₀` whose unmatched set `U` is locally `3`-factor-critical, there is a
bijection `f : α ≃ α` preserving `U` (fixing `V \ U` pointwise) such that every `v ∈ U` has
`G.degree v = 2 * k`, `p.rank v (f.symm v) = 1`, `p.rank v (f v) = k + 1`, and
`k + 1 ≤ p.rank v w` for all `w ∈ U \ {f.symm v}` adjacent to `v`. -/
theorem locally3FC_unmatched_bijection [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    (hfc : IsLocallyThreeFactorCritical G (Finset.univ.filter fun x ↦ μ₀.val x = x)) :
    ∃ f : α ≃ α,
      (∀ v, μ₀.val v = v → μ₀.val (f v) = f v ∧ G.degree v = 2 * k ∧
        G.Adj v (f v) ∧ p.rank v (f v) = k + 1 ∧
        G.Adj v (f.symm v) ∧ p.rank v (f.symm v) = 1 ∧
        ∀ w, μ₀.val w = w → w ≠ f.symm v → G.Adj v w → k + 1 ≤ p.rank v w) ∧
      (∀ v, μ₀.val v ≠ v → f v = v) := by
  classical
  set U := Finset.univ.filter fun x ↦ μ₀.val x = x
  obtain ⟨_, hpm1, hpm3⟩ := hfc
  have hstep : ∀ u : α, μ₀.val u = u →
      G.degree u = 2 * k ∧
      ∃ v : α, μ₀.val v = v ∧ v ≠ u ∧ G.Adj u v ∧ p.rank u v = k + 1 ∧ p.rank v u ≤ k ∧
        ∀ w : α, μ₀.val w = w → w ≠ u → w ≠ v → G.Adj v w → p.rank v u + k ≤ p.rank v w := by
    intro u hfu
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩
    obtain ⟨ν, hacc, hsupp⟩ := hpm1 u huU
    have hsupp' : ∀ x, ν.val x ≠ x ↔ μ₀.val x = x ∧ x ≠ u := by
      intro x
      rw [hsupp x, Finset.mem_erase, Finset.mem_filter]
      simp [and_comm]
    obtain ⟨hdegu, v, hfv, hvu, huv, hruv, hrvu, _, hno_w⟩ :=
      no_stable_nearPerfect_blocker p hmaxdeg hno hmax hfu ⟨ν, hacc, hsupp'⟩
    refine ⟨hdegu, v, hfv, hvu, huv, hruv, hrvu, ?_⟩
    intro w hfw hwu hwv hvw
    by_contra hlt
    push_neg at hlt
    have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfv⟩
    have hwU : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hfw⟩
    obtain ⟨ν', hacc', hsupp3⟩ := hpm3 u huU v hvU w hwU hvu.symm hwv.symm hwu.symm huv hvw
    refine hno_w w hfw hwu hwv hvw hlt ⟨ν', hacc', ?_⟩
    intro x
    rw [hsupp3 x]
    simp only [Finset.mem_erase, U, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  let g : α → α := fun u ↦
    if h : μ₀.val u = u then Classical.choose (hstep u h).2 else u
  have hg_spec : ∀ u (h : μ₀.val u = u),
      μ₀.val (g u) = g u ∧ g u ≠ u ∧ G.Adj u (g u) ∧ p.rank u (g u) = k + 1 ∧
      p.rank (g u) u ≤ k ∧
      ∀ w, μ₀.val w = w → w ≠ u → w ≠ g u → G.Adj (g u) w →
        p.rank (g u) u + k ≤ p.rank (g u) w := by
    intro u h
    have hdef : g u = Classical.choose (hstep u h).2 := dif_pos h
    rw [hdef]
    exact Classical.choose_spec (hstep u h).2
  have hg_fixed : ∀ u, μ₀.val u ≠ u → g u = u := fun u h ↦ dif_neg h
  have hginj : Function.Injective g := by
    intro u₁ u₂ heq
    by_cases h1 : μ₀.val u₁ = u₁
    · by_cases h2 : μ₀.val u₂ = u₂
      · obtain ⟨_, hne1, hadj1, _, hr1, hbound1⟩ := hg_spec u₁ h1
        obtain ⟨_, hne2, hadj2, _, hr2, _⟩ := hg_spec u₂ h2
        by_contra h12
        rw [← heq] at hne2 hadj2 hr2
        have hge := hbound1 u₂ h2 (Ne.symm h12) hne2.symm hadj2.symm
        have hpos := p.rank_pos (g u₁) u₁ hadj1.symm
        omega
      · have hs1 := (hg_spec u₁ h1).1
        rw [heq, hg_fixed u₂ h2] at hs1
        exact absurd hs1 h2
    · by_cases h2 : μ₀.val u₂ = u₂
      · have hs2 := (hg_spec u₂ h2).1
        rw [← heq, hg_fixed u₁ h1] at hs2
        exact absurd hs2 h1
      · rw [hg_fixed u₁ h1, hg_fixed u₂ h2] at heq; exact heq
  let f : α ≃ α := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hf_eq : ∀ u, f u = g u := fun _ ↦ rfl
  refine ⟨f, ?_, fun v hv ↦ hg_fixed v hv⟩
  intro v hfv
  have hdegv : G.degree v = 2 * k := (hstep v hfv).1
  obtain ⟨hffv, _, hadj_vf, hrvf, _, _⟩ := hg_spec v hfv
  set u := f.symm v with hu_def
  have hfu_eq : f u = v := f.apply_symm_apply v
  have hfu_fix : μ₀.val u = u := by
    by_contra hm
    have := hg_fixed u hm
    rw [← hf_eq, hfu_eq] at this
    exact hm (this.symm ▸ hfv)
  obtain ⟨_, hne_vu, hadj_uv, _, hrvu, hbound_v⟩ := hg_spec u hfu_fix
  rw [← hf_eq, hfu_eq] at hne_vu hadj_uv hrvu hbound_v
  have hfv_ne_u : f v ≠ u := by
    intro h
    rw [← hf_eq, h] at hrvf
    omega
  have hfv_ne_v : f v ≠ v := (hg_spec v hfv).2.1
  have hge_fv := hbound_v (f v) hffv hfv_ne_u hfv_ne_v hadj_vf
  have hpos_vu := p.rank_pos v u hadj_uv.symm
  rw [← hf_eq] at hrvf
  have hrvu_one : p.rank v u = 1 := by omega
  refine ⟨hffv, hdegv, hadj_vf, hrvf, hadj_uv.symm, hrvu_one, ?_⟩
  intro w hfw hwu hadj_vw
  have hwv : w ≠ v := (G.ne_of_adj hadj_vw).symm
  have hge := hbound_v w hfw hwu hwv hadj_vw
  omega

/-- **Local `3`-factor-critical induced-degree cap and outside-degree lower bound:**
under `Δ(G) ≤ 2 * k`, if `μ₀` is a maximal `M_k`-matching of a counterexample profile `p` whose
unmatched set `U` is locally `3`-factor-critical, then every `v ∈ U` satisfies:
1. `G.degree v = 2 * k`,
2. `(U.filter (G.Adj v)).card ≤ k + 1` (at most `k + 1` neighbours inside `U`), and
3. `k - 1 ≤ ((Finset.univ \ U).filter (G.Adj v)).card` (at least `k - 1` neighbours outside `U`). -/
theorem locally3FC_unmatched_deg_le [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    (hfc : IsLocallyThreeFactorCritical G (Finset.univ.filter fun x ↦ μ₀.val x = x)) :
    let U := Finset.univ.filter fun x ↦ μ₀.val x = x
    ∀ v ∈ U, G.degree v = 2 * k ∧
      (U.filter (G.Adj v)).card ≤ k + 1 ∧
      k - 1 ≤ ((Finset.univ \ U).filter (G.Adj v)).card := by
  intro U v hv
  obtain ⟨f, hf_U, hf_fix⟩ := locally3FC_unmatched_bijection p hmaxdeg hno hmax hfc
  have hfv : μ₀.val v = v := (Finset.mem_filter.mp hv).2
  obtain ⟨_, hdegv, _, _, hadj_pre, _, hother⟩ := hf_U v hfv
  have hpre_fix : μ₀.val (f.symm v) = f.symm v := by
    by_contra hm
    have hv_eq : v = f.symm v := (f.apply_symm_apply v).symm.trans (hf_fix _ hm)
    exact (G.ne_of_adj hadj_pre) hv_eq
  have hpre_mem : f.symm v ∈ U.filter (G.Adj v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre_fix⟩, hadj_pre⟩
  have herase_le : ((U.filter (G.Adj v)).erase (f.symm v)).card ≤ k := by
    have hbij : ((U.filter (G.Adj v)).erase (f.symm v)).card ≤ (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun w ↦ p.rank v w - (k + 1)) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_filter] at hw
        rcases hw with ⟨hwne, ⟨⟨_, hfw⟩, hadj_vw⟩⟩
        have hge := hother w hfw hwne hadj_vw
        have hle := p.rank_le v w hadj_vw
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_filter] at hw₁ hw₂
        have hge1 := hother w₁ hw₁.2.1.2 hw₁.1 hw₁.2.2
        have hge2 := hother w₂ hw₂.2.1.2 hw₂.1 hw₂.2.2
        dsimp only at heq
        exact p.rank_inj v w₁ w₂ hw₁.2.2 hw₂.2.2 (by omega)
    simpa using hbij
  have hU_le : (U.filter (G.Adj v)).card ≤ k + 1 := by
    have hcard := Finset.card_erase_of_mem hpre_mem
    have hpos := Finset.card_pos.mpr ⟨f.symm v, hpre_mem⟩
    omega
  have hsplit : (U.filter (G.Adj v)).card + ((Finset.univ \ U).filter (G.Adj v)).card =
      G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (U.filter (G.Adj v)) ((Finset.univ \ U).filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    tauto
  refine ⟨hdegv, hU_le, by omega⟩

/-! ### Part 3: 1-swap no-cross-`M_k` and unconditional cardinality bound -/

/-- Local copy of 1-edge swap: replace `{x, μ₀ x}` by `{u, x}`, moving `μ₀ x` into `U`. -/
private def swapOneEdgeFC [DecidableEq α] (μ₀ : Matching α) (u x : α)
    (hfu : μ₀.val u = u) (hx : μ₀.val x ≠ x) : Matching α := by
  set y := μ₀.val x with hy_def
  have hinv : ∀ z, μ₀.val (μ₀.val z) = z := μ₀.2
  have hxy : x ≠ y := hx.symm
  have hxu : x ≠ u := fun h ↦ hx (by rw [hy_def, h, hfu])
  have hyu : y ≠ u := fun h ↦ hxu (by rw [← hinv x, ← hy_def, h, hfu])
  let f : α → α := fun z ↦
    if z = u then x
    else if z = x then u
    else if z = y then y
    else μ₀.val z
  have hff : ∀ z, f (f z) = z := by
    intro z
    by_cases hzu : z = u; · subst hzu; simp [f, hxu]
    by_cases hzx : z = x; · subst hzx; simp [f, hxu]
    by_cases hzy : z = y; · subst hzy; simp [f, hyu, hxy.symm]
    · have h1 : μ₀.val z ≠ u := fun h ↦ hzu (by rw [← hinv z, h, hfu])
      have h2 : μ₀.val z ≠ x := fun h ↦ hzy (by rw [← hinv z, h])
      have h3 : μ₀.val z ≠ y := fun h ↦ hzx (by rw [← hinv z, h, hy_def, hinv x])
      simp [f, hzu, hzx, hzy, h1, h2, h3, hinv z]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

/-- **1-swap no-cross-`M_k` and unconditional cardinality bound:**
for a maximum-cardinality `M_k`-matching `μ₀` of a counterexample profile `p` under `Δ(G) ≤ 2 * k`,
if both `U` and every 1-swap unmatched set `insert (μ₀.val x) (U.erase u)` (`u ∈ U`, `x ∉ U`,
`G.Adj u x`) are locally `3`-factor-critical, then:
1. no cross-`M_k` edge connects `U` to `V \ U`, and
2. unconditionally (for arbitrary `Q`), `U.card * (2 * k - 1) ≤ k * Fintype.card α`. -/
theorem locally3FC_swap_unmatched_card_bound [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀)
    (hfc : IsLocallyThreeFactorCritical G (Finset.univ.filter fun x ↦ μ₀.val x = x))
    (hfc_swap : ∀ u x : α, μ₀.val u = u → μ₀.val x ≠ x → G.Adj u x →
      IsLocallyThreeFactorCritical G
        (insert (μ₀.val x) ((Finset.univ.filter fun z ↦ μ₀.val z = z).erase u))) :
    let U := Finset.univ.filter fun x : α ↦ μ₀.val x = x
    (∀ u x : α, μ₀.val u = u → μ₀.val x ≠ x → G.Adj u x →
      ¬(p.rank u x ≤ k ∧ p.rank x u ≤ k)) ∧
    U.card * (2 * k - 1) ≤ k * Fintype.card α := by
  intro U
  obtain ⟨f, hf_U, hf_fix⟩ := locally3FC_unmatched_bijection p hmaxdeg hno hmax.toMaxGood hfc
  have hnocross : ∀ u x : α, μ₀.val u = u → μ₀.val x ≠ x → G.Adj u x →
      ¬(p.rank u x ≤ k ∧ p.rank x u ≤ k) := by
    intro u x hfu hx hadj_ux ⟨hrux, hrxu⟩
    set y := μ₀.val x with hy_def
    have hinv : ∀ z, μ₀.val (μ₀.val z) = z := μ₀.2
    have hxy : x ≠ y := hx.symm
    have hxu : x ≠ u := fun h ↦ hx (by rw [hy_def, h, hfu])
    have hyu : y ≠ u := fun h ↦ hxu (by rw [← hinv x, ← hy_def, h, hfu])
    let μ' := swapOneEdgeFC μ₀ u x hfu hx
    have hμ'_u : μ'.val u = x := by simp [μ', swapOneEdgeFC]
    have hμ'_x : μ'.val x = u := by simp [μ', swapOneEdgeFC, hxu]
    have hμ'_y : μ'.val y = y := by
      show (if y = u then x else if y = x then u else if y = μ₀.val x then μ₀.val x else μ₀.val y) = y
      rw [if_neg hyu, if_neg hxy.symm, if_pos hy_def]
    have hμ'_other : ∀ z, z ≠ u → z ≠ x → z ≠ y → μ'.val z = μ₀.val z := by
      intro z h1 h2 h3
      show (if z = u then x else if z = x then u else if z = μ₀.val x then μ₀.val x else μ₀.val z) = μ₀.val z
      rw [if_neg h1, if_neg h2, if_neg (by rwa [← hy_def])]
    have hacc' : IsAcceptable G μ' := by
      intro z
      by_cases hzu : z = u; · right; rw [hzu, hμ'_u]; exact hadj_ux
      by_cases hzx : z = x; · right; rw [hzx, hμ'_x]; exact hadj_ux.symm
      by_cases hzy : z = y; · left; rw [hzy, hμ'_y]
      rw [hμ'_other z hzu hzx hzy]; exact hmax.1 z
    have hrank' : ∀ z, μ'.val z ≠ z → p.rank z (μ'.val z) ≤ k := by
      intro z hz
      by_cases hzu : z = u; · subst hzu; rw [hμ'_u]; exact hrux
      by_cases hzx : z = x; · subst hzx; rw [hμ'_x]; exact hrxu
      by_cases hzy : z = y; · subst hzy; exact absurd hμ'_y hz
      rw [hμ'_other z hzu hzx hzy] at hz ⊢
      exact hmax.2.1 z hz
    have hU'_eq : (Finset.univ.filter fun z ↦ μ'.val z = z) = insert y (U.erase u) := by
      ext z
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      by_cases hzy : z = y
      · subst hzy; simp [hμ'_y]
      by_cases hzu : z = u
      · subst hzu; simp [hμ'_u, hxu, hyu.symm]
      by_cases hzx : z = x
      · subst hzx
        have hmz : μ₀.val z ≠ z := by rw [← hy_def]; exact hx
        simp [hμ'_x, hxu.symm, hmz, hxy]
      · rw [hμ'_other z hzu hzx hzy]; simp [hzy, hzu]
    have hy_not_in : y ∉ U.erase u := by
      intro h
      have hyf := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
      have : μ₀.val y = x := by rw [hy_def, hinv x]
      exact hxy (this.symm.trans hyf)
    have hu_in : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩
    have hU'_card : (Finset.univ.filter fun z ↦ μ'.val z = z).card = U.card := by
      rw [hU'_eq, Finset.card_insert_of_notMem hy_not_in, Finset.card_erase_of_mem hu_in]
      have := Finset.card_pos.mpr ⟨u, hu_in⟩
      omega
    have hmax' : IsMaximumGoodMatching G p k μ' := by
      refine ⟨hacc', hrank', fun μ'' hacc'' hrank'' ↦ ?_⟩
      have hle := hmax.2.2 μ'' hacc'' hrank''
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
        (p := fun z ↦ μ'.val z = z)
      have h2 := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
        (p := fun z ↦ μ₀.val z = z)
      have hU'_card' : (Finset.univ.filter fun z ↦ μ'.val z = z).card =
          (Finset.univ.filter fun z ↦ μ₀.val z = z).card := hU'_card
      have hcard_eq : (Finset.univ.filter fun z ↦ μ'.val z ≠ z).card =
          (Finset.univ.filter fun z ↦ μ₀.val z ≠ z).card := by
        have heq1 : (Finset.univ.filter fun z ↦ μ'.val z ≠ z) =
            (Finset.univ.filter fun z ↦ ¬μ'.val z = z) := by ext; simp
        have heq2 : (Finset.univ.filter fun z ↦ μ₀.val z ≠ z) =
            (Finset.univ.filter fun z ↦ ¬μ₀.val z = z) := by ext; simp
        rw [heq1, heq2]; omega
      refine hle.trans_eq ?_
      trans (Finset.univ.filter fun z ↦ μ₀.val z ≠ z).card
      · congr 1; ext; simp
      · rw [← hcard_eq]; congr 1; ext; simp
    have hfc' : IsLocallyThreeFactorCritical G (Finset.univ.filter fun z ↦ μ'.val z = z) := by
      rw [hU'_eq]
      exact hfc_swap u x hfu hx hadj_ux
    obtain ⟨f', hf'_U, hf'_fix⟩ :=
      locally3FC_unmatched_bijection p hmaxdeg hno hmax'.toMaxGood hfc'
    set v := f u
    have hfv : μ₀.val v = v := (hf_U u hfu).1
    have hvu : v ≠ u := (G.ne_of_adj (hf_U u hfu).2.2.1).symm
    have hv_fix' : μ'.val v = v := by
      have hmem : v ∈ Finset.univ.filter fun z ↦ μ'.val z = z := by
        rw [hU'_eq]
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hvu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfv⟩⟩)
      exact (Finset.mem_filter.mp hmem).2
    have hv_u_adj : G.Adj v u := (hf_U u hfu).2.2.1.symm
    have hv_u_rank : p.rank v u = 1 := by
      have hspec := (hf_U v hfv).2.2.2.2.2.1
      simpa [v] using hspec
    set u' := f'.symm v
    have hspec' := hf'_U v hv_fix'
    have hu'_fix' : μ'.val u' = u' := by
      by_contra hm
      have h1 : f' u' = v := f'.apply_symm_apply v
      have : v = u' := h1.symm.trans (hf'_fix u' hm)
      exact hm (this ▸ hv_fix')
    have hv_u'_adj : G.Adj v u' := hspec'.2.2.2.2.1
    have hv_u'_rank : p.rank v u' = 1 := hspec'.2.2.2.2.2.1
    have heq : u' = u := p.rank_inj v u' u hv_u'_adj hv_u_adj (hv_u'_rank.trans hv_u_rank.symm)
    rw [heq, hμ'_u] at hu'_fix'
    exact hxu hu'_fix'
  refine ⟨hnocross, ?_⟩
  set P := Finset.univ.filter fun x : α ↦ μ₀.val x ≠ x
  have hPU_card : P.card + U.card = Fintype.card α := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun v : α ↦ μ₀.val v = v)
    have hP_eq : P = Finset.univ.filter (fun v : α ↦ ¬μ₀.val v = v) := by ext; simp [P]
    rw [Finset.card_univ] at this
    change U.card + (Finset.univ.filter (fun v : α ↦ ¬μ₀.val v = v)).card = Fintype.card α at this
    rw [hP_eq]; omega
  have hU_pos : 0 < U.card := by
    have hodd := hfc.1
    by_contra h0
    have : U.card = 0 := by omega
    exact hodd (by rw [this]; exact ⟨0, rfl⟩)
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hU_pos
  have hu0_fix : μ₀.val u0 = u0 := (Finset.mem_filter.mp hu0).2
  have hk_pos : 1 ≤ k := by
    have hdeg0 := (hf_U u0 hu0_fix).2.1
    have hadj0 := (hf_U u0 hu0_fix).2.2.1
    have hpos := p.rank_pos u0 (f u0) hadj0
    have hle := p.rank_le u0 (f u0) hadj0
    omega
  have htop_card : ∀ x : α,
      ((G.neighborFinset x).filter fun y ↦ p.rank x y ≤ k).card = min k (G.degree x) := by
    intro x
    have hbij : ((G.neighborFinset x).filter fun y ↦ p.rank x y ≤ k).card =
        (Finset.range (min k (G.degree x))).card := by
      refine Finset.card_bij (fun y _ ↦ p.rank x y - 1) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
        have hpos := p.rank_pos x y hy.1
        have hle := p.rank_le x y hy.1
        exact Finset.mem_range.mpr (by dsimp only; omega)
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        have h1 := p.rank_pos x y₁ hy₁.1
        have h2 := p.rank_pos x y₂ hy₂.1
        dsimp only at heq
        exact p.rank_inj x y₁ y₂ hy₁.1 hy₂.1 (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        obtain ⟨y, hadj_xy, hr_eq⟩ := p.exists_rank_eq x (r := r + 1) (by omega) (by omega)
        exact ⟨y, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_xy, by omega⟩,
          by dsimp only; omega⟩
    simpa using hbij
  have hbot_le : ∀ x : α,
      ((G.neighborFinset x).filter fun y ↦ k + 1 ≤ p.rank x y).card ≤ k := by
    intro x
    have hbij : ((G.neighborFinset x).filter fun y ↦ k + 1 ≤ p.rank x y).card ≤
        (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun y ↦ p.rank x y - (k + 1)) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
        have hle := p.rank_le x y hy.1
        have hdegx := hmaxdeg x
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        dsimp only at heq
        exact p.rank_inj x y₁ y₂ hy₁.1 hy₂.1 (by omega)
    simpa using hbij
  have hdouble : ∀ (s t : Finset α) (q : α → α → Prop) [∀ x y, Decidable (q x y)],
      ∑ x ∈ s, (t.filter (fun y ↦ q x y)).card =
        ((s ×ˢ t).filter (fun e ↦ q e.1 e.2)).card := by
    intro s t q _
    simp only [Finset.card_filter, Finset.sum_product]
  set A := (U ×ˢ P).filter fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k
  have hA_eq : A.card = U.card * (k - 1) := by
    rw [← hdouble U P (fun v x ↦ G.Adj v x ∧ p.rank v x ≤ k)]
    have hrow : ∀ v ∈ U, (P.filter fun x ↦ G.Adj v x ∧ p.rank v x ≤ k).card = k - 1 := by
      intro v hv
      have hfv : μ₀.val v = v := (Finset.mem_filter.mp hv).2
      obtain ⟨_, hdegv, _, _, hadj_pre, hr_pre, hother⟩ := hf_U v hfv
      let S := (G.neighborFinset v).filter fun y ↦ p.rank v y ≤ k
      have hS_card : S.card = k := by
        rw [htop_card v, hdegv]; exact Nat.min_eq_left (by omega)
      have hpre_mem : f.symm v ∈ S :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_pre, by omega⟩
      have hfilt_eq : (P.filter fun x ↦ G.Adj v x ∧ p.rank v x ≤ k) = S.erase (f.symm v) := by
        ext x
        simp only [P, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hmx, hadj_vx, hrvx⟩
          refine ⟨?_, hadj_vx, hrvx⟩
          intro hxeq
          have hpre_fix : μ₀.val (f.symm v) = f.symm v := by
            by_contra hm
            have hv_eq : v = f.symm v := (f.apply_symm_apply v).symm.trans (hf_fix _ hm)
            exact (G.ne_of_adj hadj_pre) hv_eq
          exact hmx (hxeq.symm ▸ hpre_fix)
        · rintro ⟨hxne, hadj_vx, hrvx⟩
          refine ⟨?_, hadj_vx, hrvx⟩
          intro hfx
          have hge := hother x hfx hxne hadj_vx
          omega
      rw [hfilt_eq, Finset.card_erase_of_mem hpre_mem, hS_card]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
  have hA_le_Pk : A.card ≤ P.card * k := by
    have hflip : A.card ≤ ((P ×ˢ Finset.univ).filter fun e ↦ G.Adj e.1 e.2 ∧ k + 1 ≤ p.rank e.1 e.2).card := by
      refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at he
        rcases he with ⟨⟨hvU, hxP⟩, hadj_vx, hrvx⟩
        have hfv : μ₀.val e.1 = e.1 := (Finset.mem_filter.mp hvU).2
        have hmx : μ₀.val e.2 ≠ e.2 := (Finset.mem_filter.mp hxP).2
        have hnc := hnocross e.1 e.2 hfv hmx hadj_vx
        have hrxv : k + 1 ≤ p.rank e.2 e.1 := by by_contra hlt; push_neg at hlt; exact hnc ⟨hrvx, by omega⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hxP, Finset.mem_univ _⟩, hadj_vx.symm, hrxv⟩)
      · intro e₁ _ e₂ _ h; exact Prod.swap_injective h
    rw [← hdouble P Finset.univ (fun x y ↦ G.Adj x y ∧ k + 1 ≤ p.rank x y)] at hflip
    have hsum_le : ∑ x ∈ P, (Finset.univ.filter fun y ↦ G.Adj x y ∧ k + 1 ≤ p.rank x y).card ≤
        ∑ _x ∈ P, k := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have heq : (Finset.univ.filter fun y ↦ G.Adj x y ∧ k + 1 ≤ p.rank x y) =
          (G.neighborFinset x).filter fun y ↦ k + 1 ≤ p.rank x y := by
        ext y; simp [SimpleGraph.mem_neighborFinset]
      rw [heq]; exact hbot_le x
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    exact hflip.trans hsum_le
  have h1 : U.card * (k - 1) ≤ P.card * k := hA_eq ▸ hA_le_Pk
  have h2 : U.card * (2 * k - 1) + U.card = U.card * (2 * k) := by
    rw [← mul_add_one]; congr 1; omega
  have h2b : U.card * (2 * k) = U.card * k + U.card * k := by
    rw [two_mul, mul_add]
  have h3 : U.card * (k - 1) + U.card = U.card * k := by
    rw [← mul_add_one]; congr 1; omega
  have h4 : k * Fintype.card α = P.card * k + U.card * k := by
    rw [← hPU_card, mul_add, mul_comm k P.card, mul_comm k U.card]
  omega

/-! ### Part 4: Nonemptiness of `M_k(p)` under Dirac degree -/

/-- **Nonemptiness of `M_k(p)` under Dirac degree (even and odd orders):**
for any counterexample profile `p` on a graph `G` with `Δ(G) ≤ 2 * k`, if either:
* `2 ∣ |V|` and `∀ v, |V| ≤ 2 * G.degree v`, or
* `¬(2 ∣ |V|)`, `2 ≤ k`, and `∀ v, |V| + 3 ≤ 2 * G.degree v`,
then `M_k(p)` is nonempty (there exists an edge `{u, v}` mutually ranked `≤ k`). -/
theorem exists_goodEdge_of_dirac [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    (hdirac :
      (2 ∣ Fintype.card α ∧ ∀ v, Fintype.card α ≤ 2 * G.degree v) ∨
      (¬(2 ∣ Fintype.card α) ∧ 2 ≤ k ∧ ∀ v, Fintype.card α + 3 ≤ 2 * G.degree v)) :
    ∃ u v : α, G.Adj u v ∧ p.rank u v ≤ k ∧ p.rank v u ≤ k := by
  by_contra hempty
  push_neg at hempty
  have hmax_empty : IsMaxGoodMatching G p k (emptyMatching α) := by
    refine ⟨isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h, fun u v _ _ hadj ⟨hu, hv⟩ ↦ ?_⟩
    exact absurd hv (not_le.mpr (hempty u v hadj hu))
  have hU_univ : (Finset.univ.filter fun x : α ↦ (emptyMatching α).val x = x) = Finset.univ := by
    ext x; simp [emptyMatching]
  have hdeg_univ : ∀ v : α, (Finset.univ.filter (G.Adj v)).card = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
  rcases hdirac with ⟨heven, hd⟩ | ⟨hodd, hk2, hd⟩
  · have hpm : HasPMOn G Finset.univ :=
      exists_pm_of_ore_subset Finset.univ (by simpa using heven) fun u _ v _ _ _ ↦ by
        rw [Finset.card_univ, hdeg_univ u, hdeg_univ v]
        have := hd u; have := hd v; omega
    obtain ⟨ν, hacc, hsupp⟩ := hpm
    have hdisj : ∀ x, ν.val x ≠ x → (emptyMatching α).val x = x := fun _ _ ↦ rfl
    exact hno _ (isKStable_union_of_covers_highDeg p hmaxdeg hmax_empty hacc hdisj
      fun u _ hνu _ _ _ ↦ absurd ((hsupp u).mpr (Finset.mem_univ u)) (not_not.mpr hνu))
  · have hfc : IsLocallyThreeFactorCritical G
        (Finset.univ.filter fun x : α ↦ (emptyMatching α).val x = x) := by
      rw [hU_univ]
      refine locally3FC_of_minDeg_subset Finset.univ (by simpa using hodd) fun v _ ↦ ?_
      rw [Finset.card_univ, hdeg_univ v]
      exact hd v
    have hpos : 0 < Fintype.card α := by
      by_contra h0
      have : Fintype.card α = 0 := by omega
      exact hodd (by rw [this]; exact ⟨0, rfl⟩)
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    have hbound := locally3FC_unmatched_deg_le p hmaxdeg hno hmax_empty hfc v
      (by rw [hU_univ]; exact Finset.mem_univ v)
    rw [hU_univ, hdeg_univ v] at hbound
    omega

/-! ### Part 5: Pure graph-theoretic certification pruning theorem -/

/-- **Pure graph-theoretic pruning theorem (`GraphBound`):**
for `k ≥ 1` and a finite simple graph `G` with `Δ(G) ≤ 2 * k`, if every subset `U : Finset α`
whose complement `V \ U` admits a perfect matching in `G` satisfies at least one of:
1. `G[U]` admits a matching `ν` leaving no degree-`2 * k` vertex with a `U`-neighbour unmatched
   (`MaxDegBound`; subsumes both a PM on `U` and a near-PM leaving a degree-`< 2 * k` vertex
   unmatched),
2. `U` admits a bipartite cover `A ⊆ U` (`U \ A` independent in `G`, every `a ∈ A` of degree
   `2 * k` with a neighbour in `A` having at least `|A|` neighbours in `U \ A`, `EvenDense5`),
3. `U` is locally `3`-factor-critical and some `v ∈ U` has `G.degree v < 2 * k` or
   `k + 2 ≤ deg_{G[U]}(v)` (`locally3FC_unmatched_deg_le`), or
4. `U` is locally `3`-factor-critical, every graph-possible 1-swap `insert y (U.erase u)` (`u ∈ U`,
   `y ∉ U`, `∃ x ∉ U, x ≠ y ∧ G.Adj u x ∧ G.Adj x y`) is locally `3`-factor-critical, and
   `k * |V| < |U| * (2 * k - 1)` (`locally3FC_swap_unmatched_card_bound`),
then `GraphBound G k`. -/
theorem graphBound_of_locally3FC_prune [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hprune : ∀ U : Finset α, HasPMOn G (Finset.univ \ U) →
      (∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ U) ∧
        ∀ u ∈ U, ν.val u = u → G.degree u = 2 * k → ∀ w ∈ U, ¬G.Adj u w) ∨
      (∃ A : Finset α, A ⊆ U ∧
        (∀ x ∈ U, ∀ y ∈ U, x ∉ A → y ∉ A → ¬G.Adj x y) ∧
        (∀ a ∈ A, G.degree a = 2 * k → (∃ a' ∈ A, G.Adj a a') →
          A.card ≤ ((U \ A).filter (G.Adj a)).card)) ∨
      (IsLocallyThreeFactorCritical G U ∧
        ∃ v ∈ U, G.degree v < 2 * k ∨ k + 2 ≤ (U.filter (G.Adj v)).card) ∨
      (IsLocallyThreeFactorCritical G U ∧
        (∀ u ∈ U, ∀ y ∉ U, (∃ x ∉ U, x ≠ y ∧ G.Adj u x ∧ G.Adj x y) →
          IsLocallyThreeFactorCritical G (insert y (U.erase u))) ∧
        k * Fintype.card α < U.card * (2 * k - 1))) :
    GraphBound G k := by
  intro p
  by_contra hno
  push_neg at hno
  obtain ⟨μ₀, hmax⟩ := exists_maximum_good_matching G p k
  set U := Finset.univ.filter fun x : α ↦ μ₀.val x = x with hU_def
  have hcomp_pm : HasPMOn G (Finset.univ \ U) := by
    refine ⟨μ₀, hmax.1, fun x ↦ ?_⟩
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
  rcases hprune U hcomp_pm with ⟨ν, hacc, hsupp, hcov⟩ | ⟨A, hAU, hBind, hAcov⟩ | ⟨hfc, v, hv, hviol⟩ | ⟨hfc, hswap, hcard⟩
  · have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦
      (Finset.mem_filter.mp (hsupp x hx)).2
    exact hno _ (isKStable_union_of_covers_highDeg p hmaxdeg hmax.toMaxGood hacc hdisj
      fun u hfu hνu hdegu w hfw ↦
        hcov u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩) hνu hdegu w
          (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hfw⟩))
  · obtain ⟨μ, hμ⟩ := isKStable_union_of_bipartite_cover_edges p hk hmax.toMaxGood A
      (fun a ha ↦ (Finset.mem_filter.mp (hAU ha)).2)
      (fun x y hfx hfy hxA hyA ↦
        hBind x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)
          y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hfy⟩) hxA hyA)
      (fun a _ _ ↦ hmaxdeg a)
      (fun a ha hdega hna ↦ by
        have hle := hAcov a ha hdega hna
        have heq : (Finset.univ.filter fun b ↦ μ₀.val b = b ∧ b ∉ A ∧ G.Adj a b) =
            (U \ A).filter (G.Adj a) := by
          ext b
          simp only [U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        rw [heq]; exact hle)
    exact hno μ hμ
  · have hbound : G.degree v = 2 * k ∧ (U.filter (G.Adj v)).card ≤ k + 1 ∧
        k - 1 ≤ ((Finset.univ \ U).filter (G.Adj v)).card :=
      locally3FC_unmatched_deg_le p hmaxdeg hno hmax.toMaxGood hfc v hv
    rcases hviol with hlt | hgt <;> omega
  · have hfc_swap : ∀ u x : α, μ₀.val u = u → μ₀.val x ≠ x → G.Adj u x →
        IsLocallyThreeFactorCritical G (insert (μ₀.val x) (U.erase u)) := by
      intro u x hfu hx hadj_ux
      have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩
      have hxU : x ∉ U := fun h ↦ hx (Finset.mem_filter.mp h).2
      have hyU : μ₀.val x ∉ U := by
        intro h
        have hyf := (Finset.mem_filter.mp h).2
        exact hx (hyf.symm.trans (μ₀.2 x))
      have hxy : x ≠ μ₀.val x := hx.symm
      have hadj_xy : G.Adj x (μ₀.val x) := (hmax.1 x).resolve_left hx
      exact hswap u huU (μ₀.val x) hyU ⟨x, hxU, hxy, hadj_ux, hadj_xy⟩
    have hlin : U.card * (2 * k - 1) ≤ k * Fintype.card α :=
      (locally3FC_swap_unmatched_card_bound p hmaxdeg hno hmax hfc hfc_swap).2
    omega

/-- **Pure graph-theoretic pruning theorem (`graphThreshold G ≤ k`):**
threshold wrapper for `graphBound_of_locally3FC_prune`. -/
theorem graphThreshold_le_of_locally3FC_prune [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hprune : ∀ U : Finset α, HasPMOn G (Finset.univ \ U) →
      (∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ U) ∧
        ∀ u ∈ U, ν.val u = u → G.degree u = 2 * k → ∀ w ∈ U, ¬G.Adj u w) ∨
      (∃ A : Finset α, A ⊆ U ∧
        (∀ x ∈ U, ∀ y ∈ U, x ∉ A → y ∉ A → ¬G.Adj x y) ∧
        (∀ a ∈ A, G.degree a = 2 * k → (∃ a' ∈ A, G.Adj a a') →
          A.card ≤ ((U \ A).filter (G.Adj a)).card)) ∨
      (IsLocallyThreeFactorCritical G U ∧
        ∃ v ∈ U, G.degree v < 2 * k ∨ k + 2 ≤ (U.filter (G.Adj v)).card) ∨
      (IsLocallyThreeFactorCritical G U ∧
        (∀ u ∈ U, ∀ y ∉ U, (∃ x ∉ U, x ≠ y ∧ G.Adj u x ∧ G.Adj x y) →
          IsLocallyThreeFactorCritical G (insert y (U.erase u))) ∧
        k * Fintype.card α < U.card * (2 * k - 1))) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_locally3FC_prune hk hmaxdeg hprune)

end FactorCriticalBound

end Roommates
