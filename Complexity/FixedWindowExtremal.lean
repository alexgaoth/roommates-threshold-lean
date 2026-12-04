import Complexity.FixedWindow
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Extremal Uniqueness of `K_{k, k}` in the Fixed-Offset Top Window (`t = 1` on `K_{2k + 3}`)

For complete strict preference profiles on `K_{2k + 3}` (`b = 2`, offset `t = 1` below the
always-YES threshold `K(K_{2k + 3}) = k + 1` for `k ≥ 2`, i.e. `2k + 3 ≥ 7`; see
`RoommatesGraph/CompleteLower.lean` and `RoommatesEven/Main.lean`), `Complexity/FixedWindow.lean`
proves that every asymptotically large NO-instance satisfies `3 ≤ |W| < (δ / (δ - 1)) * k` for
every maximal matching `μ₀` of the mutual top-`k` graph `G_k` with unmatched set `W`.

At the minimum uncovered size `|W| = 3`, the matched core `M = V \ W` has `|M| = 2k`, and every
vertex of `M` has at most `k` mutual top-`k` neighbors in `M` (so `|E(G_k[M])| ≤ k^2`, with
equality if and only if `G_k[M]` is `k`-regular). By contrast, Y. Chen's `K_{2k + 3}` obstruction
in `RoommatesGraph/CompleteLower.lean` has `G_k[M] ≅ k · K_2` (`|E(G_k[M])| = k`, minimum degree `1`).
This module proves an exact extremal uniqueness dichotomy at the opposite (maximum-edge,
`k`-regular) boundary of `|W| = 3`:

1. **Section 1 — a lemma on `k`-regular graphs on `2k` vertices**
   (`kRegular_hasIndep_iff_completeBipartite`, `kRegular_delete_two_hasPerfectMatching`):
   A `k`-regular simple graph `G` on `2k` vertices is `K_{k, k}` exactly when it has an
   independent set of size `k`; and if it is not `K_{k, k}`, deleting any two distinct vertices
   `x ≠ y` leaves a perfect matching (`G` is bicritical in the sense of Lovász & Plummer,
   *Matching Theory*, 1986). This is an elementary counting corollary of Tutte's theorem
   (Mathlib's `SimpleGraph.tutte`); it is a lemma for Section 2 and not a new result. The two
   cases exclude each other for `k ≥ 2` (`K_{1, 1} = K_2` is bicritical too).
2. **Section 2 — Template-S Escape Theorem for `k ≥ 6`**
   (`exists_isKStable_of_kRegular_not_completeBipartite`):
   In any complete profile on `K_{2k + 3}` (`k ≥ 6`, i.e. `N ≥ 15`) with a `2k`-vertex subset `M`
   whose mutual top-`k` induced subgraph `G_k[M]` is `k`-regular and NOT isomorphic to `K_{k, k}`,
   `p` ALWAYS admits a `k`-stable matching. The bound `k ≥ 6` comes from a counting step of this
   proof and is not claimed to be necessary. The hypothesis is strong: `G_k[M]` is `k`-regular
   only if no agent of `M` has an agent outside `M` among its first `k` choices and each of
   these choices is returned.
3. **Section 3 — Exact `K_{k, k}` NO-Instance Family and Extremal Uniqueness Dichotomy**
   (`bipartiteChenProfile`, `bipartiteChenProfile_kRegular_Kkk`,
   `bipartiteChenProfile_no_isKStable`, `kRegular_t1_uniqueness_dichotomy`):
   The explicit `K_{k, k} + C_3` profile `bipartiteChenProfile` (`k ≥ 1`) has `G_k[M] ≅ K_{k, k}`
   and admits NO `k`-stable matching (proved via a bipartite unmatched-count balance and modular
   circle-distance contradiction). Combined with Section 2, for `k ≥ 6` a `k`-regular graph `G` on
   `2k` vertices occurs (up to isomorphism) as `G_k[M]` in a NO-instance on `K_{2k + 3}` if and
   only if `G ≅ K_{k, k}`.

The theorems of this file say nothing on profiles whose `G_k[M]` is not `k`-regular; for
`k ≥ 2` the profile of Y. Chen is one of them. Deciding `k`-stability on `K_{2k + 3}` in the
non-`k`-regular `|W| = 3` regime and for general fixed `t ≥ 1` remains open.
-/

namespace Roommates.Complexity.FixedWindowExtremal

open Roommates
open Roommates.Complexity.CompleteWindow
open Roommates.Complexity.FixedWindow

/-! ## Section 1: Bicriticality of Non-`K_{k, k}` `k`-Regular Graphs on `2k` Vertices -/

/-- A simple graph `G` on `V` is a balanced complete bipartite graph `K_{k, k}` if `V` partitions
into two disjoint `k`-element sets `A, B` such that `G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)`. -/
def IsCompleteBipartiteKK {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A.card = k ∧ B.card = k ∧
    ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- For a `k`-regular simple graph `G` on `2k` vertices, `G` is `K_{k, k}` if and only if it has
an independent set of size `k`. -/
theorem kRegular_hasIndep_iff_completeBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hV : Fintype.card V = 2 * k)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = k) :
    (∃ I : Finset V, I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) ↔
      IsCompleteBipartiteKK G k := by
  constructor
  · rintro ⟨I, hIcard, hIind⟩
    let J : Finset V := Finset.univ \ I
    have hdisj : Disjoint I J := disjoint_sdiff_self_right
    have hJcard : J.card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hV, hIcard]; omega
    have hIJ : ∀ u ∈ I, ∀ v ∈ J, G.Adj u v := by
      intro u hu
      have hsub : Finset.univ.filter (G.Adj u) ⊆ J := by
        intro v hv
        have hadj : G.Adj u v := (Finset.mem_filter.mp hv).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvI => hIind u hu v hvI hadj⟩
      have heq : Finset.univ.filter (G.Adj u) = J :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hreg u, hJcard])
      intro v hv
      rw [← heq] at hv
      exact (Finset.mem_filter.mp hv).2
    have hJind : ∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v := by
      intro u hu
      have hsub : I ⊆ Finset.univ.filter (G.Adj u) := by
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (hIJ w hw u hu).symm⟩
      have heq : I = Finset.univ.filter (G.Adj u) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hreg u, hIcard])
      intro v hv hadj
      have hvI : v ∈ I := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩
      exact Finset.disjoint_left.mp hdisj hvI hv
    refine ⟨I, J, hdisj, hIcard, hJcard, fun u v => ?_⟩
    constructor
    · intro hadj
      by_cases huI : u ∈ I
      · left; exact ⟨huI, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvI => hIind u huI v hvI hadj⟩⟩
      · have huJ : u ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huI⟩
        right; refine ⟨huJ, ?_⟩
        by_contra hvI
        exact hJind u huJ v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvI⟩) hadj
    · rintro (⟨huI, hvJ⟩ | ⟨huJ, hvI⟩)
      · exact hIJ u huI v hvJ
      · exact (hIJ v hvI u huJ).symm
  · rintro ⟨A, B, hdisj, hAcard, _, hiff⟩
    refine ⟨A, hAcard, fun u hu v hv hadj => ?_⟩
    rcases (hiff u v).mp hadj with ⟨_, hvB⟩ | ⟨huB, _⟩
    · exact Finset.disjoint_left.mp hdisj hv hvB
    · exact Finset.disjoint_left.mp hdisj hu huB

/-- Every `k`-regular simple graph `G` on `2k` vertices (`k ≥ 2`) that is not `K_{k, k}` is
**bicritical**: deleting any two distinct vertices `x ≠ y` leaves a perfect matching. -/
theorem kRegular_delete_two_hasPerfectMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hV : Fintype.card V = 2 * k)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = k)
    (hnotKkk : ¬ IsCompleteBipartiteKK G k)
    {x y : V} (hxy : x ≠ y) :
    ∃ f : V → V, (∀ z, f (f z) = z) ∧ f x = x ∧ f y = y ∧
      ∀ z, z ≠ x → z ≠ y → G.Adj z (f z) := by
  classical
  have hnoIndep : ∀ I : Finset V, I.card = k → ∃ u ∈ I, ∃ v ∈ I, G.Adj u v := by
    intro I hI
    by_contra h
    push_neg at h
    exact hnotKkk ((kRegular_hasIndep_iff_completeBipartite G hV hreg).mp ⟨I, hI, h⟩)
  let S : Set V := ({x, y} : Set V)ᶜ
  let H : SimpleGraph S := G.induce S
  have hS_fin : Fintype.card S = 2 * k - 2 := by
    have hpair : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
    have hSc : (Finset.univ \ ({x, y} : Finset V)).card = 2 * k - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hpair]
    have hcard_eq : Fintype.card S = (Finset.univ \ ({x, y} : Finset V)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext z; simp [S]
    rw [hcard_eq, hSc]
  have hk_ge2 : 2 ≤ k := by
    have hx_mem : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
    have hy_mem : y ∈ (Finset.univ : Finset V) := Finset.mem_univ y
    have h2le : 2 ≤ Fintype.card V := by
      calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card V := Finset.card_univ
    by_cases hk1 : k = 1
    · exfalso; subst hk1
      exact hnotKkk ((kRegular_hasIndep_iff_completeBipartite G hV hreg).mp
        ⟨{x}, Finset.card_singleton x, fun u hu v hv => by
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]; exact G.loopless x⟩)
    · omega
  -- Step 1: Show `H` has no Tutte violator, hence admits a perfect matching by `SimpleGraph.tutte`.
  have hnoTutte : ∀ u : Set S, ¬ H.IsTutteViolator u := by
    intro u hviol
    let Hsub := (⊤ : H.Subgraph).deleteVerts u
    let H' : SimpleGraph Hsub.verts := Hsub.coe
    set t : ℕ := u.ncard
    set q : ℕ := H'.oddComponents.ncard
    have htq : t < q := hviol
    -- Parity: `q` and `t` have the same parity since `|Hsub.verts| = (2k - 2) - t`.
    have hH'_card : Nat.card Hsub.verts = 2 * k - 2 - t := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hu_fin : u.toFinset.card = t := by rw [← Set.ncard_eq_toFinset_card']
      have hfilt : (Finset.univ.filter fun s : S => s ∈ Hsub.verts) = Finset.univ \ u.toFinset := by
        ext s; simp [Hsub, SimpleGraph.Subgraph.deleteVerts]
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS_fin, hu_fin]
    have ht_le : t ≤ 2 * k - 2 := by
      rw [show t = u.toFinset.card from Set.ncard_eq_toFinset_card' u]
      exact le_trans (Finset.card_le_univ _) (by rw [hS_fin])
    have hq_parity : Odd q ↔ Odd t := by
      have h1 := SimpleGraph.odd_ncard_oddComponents (G := H')
      rw [hH'_card] at h1
      change Odd q ↔ Odd (2 * k - 2 - t) at h1
      rw [h1]
      have h2k : Even (2 * k - 2) := ⟨k - 1, by omega⟩
      constructor
      · intro hodd
        rcases hodd with ⟨m, hm⟩
        rcases h2k with ⟨r, hr⟩
        exact ⟨r - m - 1, by omega⟩
      · intro hodd
        rcases hodd with ⟨m, hm⟩
        rcases h2k with ⟨r, hr⟩
        exact ⟨r - m - 1, by omega⟩
    have ht2_le_q : t + 2 ≤ q := by
      by_contra hlt
      have hqe : q = t + 1 := by omega
      rw [hqe] at hq_parity
      rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hodd_q : Odd (t + 1) := ⟨m, by omega⟩
        obtain ⟨r, hr⟩ := hq_parity.mp hodd_q
        omega
      · have heven_q : Even (t + 1) := ⟨m + 1, by omega⟩
        have hodd_q : Odd (t + 1) := hq_parity.mpr ⟨m, hm⟩
        rcases heven_q with ⟨a, ha⟩; rcases hodd_q with ⟨b, hb⟩; omega
    -- Every odd component is nonempty; picking one vertex per odd component gives an independent set of size `q`.
    let OC : Finset H'.ConnectedComponent := H'.oddComponents.toFinset
    have hOC_card : OC.card = q := by rw [← Set.ncard_eq_toFinset_card']
    have hOC_nonempty : ∀ c ∈ OC, c.supp.Nonempty := fun c _ => c.nonempty_supp
    choose rep hrep using hOC_nonempty
    let repV : ∀ c ∈ OC, V := fun c hc => (rep c hc).val.val
    -- No edge in `G` between representatives of distinct odd components.
    have hrep_nadj : ∀ c₁ (hc₁ : c₁ ∈ OC) c₂ (hc₂ : c₂ ∈ OC), c₁ ≠ c₂ →
        ¬ G.Adj (repV c₁ hc₁) (repV c₂ hc₂) := by
      intro c₁ hc₁ c₂ hc₂ hne hadj
      have hH'_adj : H'.Adj (rep c₁ hc₁) (rep c₂ hc₂) :=
        ⟨(rep c₁ hc₁).2, (rep c₂ hc₂).2, hadj⟩
      have hreach : H'.Reachable (rep c₁ hc₁) (rep c₂ hc₂) := hH'_adj.reachable
      have hc1 : H'.connectedComponentMk (rep c₁ hc₁) = c₁ := hrep c₁ hc₁
      have hc2 : H'.connectedComponentMk (rep c₂ hc₂) = c₂ := hrep c₂ hc₂
      exact hne (by rw [← hc1, ← hc2]; exact SimpleGraph.ConnectedComponent.eq.mpr hreach)
    -- `repV` is injective on `OC`.
    have hrep_inj : ∀ c₁ (hc₁ : c₁ ∈ OC) c₂ (hc₂ : c₂ ∈ OC), repV c₁ hc₁ = repV c₂ hc₂ → c₁ = c₂ := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hsub_eq : rep c₁ hc₁ = rep c₂ hc₂ := Subtype.ext (Subtype.ext heq)
      rw [← hrep c₁ hc₁, ← hrep c₂ hc₂, hsub_eq]
    -- Build the Finset `RepSet` of representatives in `V`, of cardinality `q`, independent in `G`.
    let RepSet : Finset V := OC.attach.image (fun p => repV p.1 p.2)
    have hRep_card : RepSet.card = q := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hOC_card]
      · intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
        exact Subtype.ext (hrep_inj c₁ hc₁ c₂ hc₂ heq)
    have hRep_indep : ∀ a ∈ RepSet, ∀ b ∈ RepSet, ¬ G.Adj a b := by
      intro a ha b hb
      obtain ⟨⟨c₁, hc₁⟩, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨⟨c₂, hc₂⟩, _, rfl⟩ := Finset.mem_image.mp hb
      by_cases hcc : c₁ = c₂
      · subst hcc; exact G.loopless _
      · exact hrep_nadj c₁ hc₁ c₂ hc₂ hcc
    -- Since `G` has no independent set of size `k`, we must have `q ≤ k - 1`.
    have hq_lt_k : q < k := by
      by_contra hk_le
      push_neg at hk_le
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (by rw [hRep_card]; exact hk_le : k ≤ RepSet.card)
      obtain ⟨a, ha, b, hb, hab⟩ := hnoIndep I hIcard
      exact hRep_indep a (hIsub ha) b (hIsub hb) hab
    have ht_le_k3 : t + 3 ≤ k := by omega
    have hk_ge3 : 3 ≤ k := by omega
    -- Degree lower bound on every odd component `c ∈ OC`: `k - t - 1 ≤ (compFin c).card`.
    let compFin : H'.ConnectedComponent → Finset Hsub.verts :=
      fun c => Finset.univ.filter fun z : Hsub.verts => H'.connectedComponentMk z = c
    have hcomp_size : ∀ c ∈ OC, k - t - 1 ≤ (compFin c).card := by
      intro c hc
      obtain ⟨w, hw⟩ := c.nonempty_supp
      have hw_mem : w ∈ compFin c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      let wV : V := w.val.val
      let C_V : Finset V := ((compFin c).erase w).image (fun z => z.val.val)
      let U_V : Finset V := u.toFinset.image Subtype.val
      let XY : Finset V := {x, y}
      have hnb_sub : Finset.univ.filter (G.Adj wV) ⊆ C_V ∪ U_V ∪ XY := by
        intro v hv
        have hadj : G.Adj wV v := (Finset.mem_filter.mp hv).2
        by_cases hvxy : v = x ∨ v = y
        · apply Finset.mem_union_right
          rcases hvxy with rfl | rfl <;> simp [XY]
        · push_neg at hvxy
          have hvS : v ∈ S := by simp [S, hvxy.1, hvxy.2]
          let vS : S := ⟨v, hvS⟩
          by_cases hvu : vS ∈ u
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨vS, Set.mem_toFinset.mpr hvu, rfl⟩
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            have hvH : vS ∈ Hsub.verts := by simp [Hsub, SimpleGraph.Subgraph.deleteVerts, hvu]
            let vH : Hsub.verts := ⟨vS, hvH⟩
            have hH'_adj : H'.Adj w vH := ⟨w.2, hvH, hadj⟩
            have hv_mem : vH ∈ compFin c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← hw]; exact SimpleGraph.ConnectedComponent.eq.mpr hH'_adj.symm.reachable⟩
            have hne_wv : vH ≠ w := fun heq => by
              have hvw : v = wV := congrArg (fun z : Hsub.verts => z.val.val) heq
              exact G.loopless wV (hvw ▸ hadj)
            exact Finset.mem_image.mpr ⟨vH, Finset.mem_erase.mpr ⟨hne_wv, hv_mem⟩, rfl⟩
      have hcard_le := Finset.card_le_card hnb_sub
      rw [hreg wV] at hcard_le
      have hC_card : C_V.card ≤ (compFin c).card - 1 := by
        calc C_V.card ≤ ((compFin c).erase w).card := Finset.card_image_le
          _ = (compFin c).card - 1 := Finset.card_erase_of_mem hw_mem
      have hU_card : U_V.card ≤ t := by
        calc U_V.card ≤ u.toFinset.card := Finset.card_image_le
          _ = t := (Set.ncard_eq_toFinset_card' u).symm
      have hXY_card : XY.card ≤ 2 := by rw [Finset.card_pair hxy]
      have hunion := le_trans (Finset.card_union_le (C_V ∪ U_V) XY)
        (Nat.add_le_add_right (Finset.card_union_le C_V U_V) _)
      omega
    -- Sum of component sizes over `OC` is at most `|Hsub.verts| = 2k - 2 - t`.
    have hdisjOC : Set.PairwiseDisjoint (↑OC : Set H'.ConnectedComponent) compFin := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun z hz1 hz2 =>
        hne ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2)
    have hsum_le : ∑ c ∈ OC, (compFin c).card ≤ 2 * k - 2 - t := by
      rw [← Finset.card_biUnion hdisjOC]
      calc (OC.biUnion compFin).card ≤ Fintype.card Hsub.verts := Finset.card_le_univ _
        _ = Nat.card Hsub.verts := (Nat.card_eq_fintype_card).symm
        _ = 2 * k - 2 - t := hH'_card
    have hmul_le : q * (k - t - 1) ≤ 2 * k - 2 - t := by
      calc q * (k - t - 1) = ∑ _c ∈ OC, (k - t - 1) := by rw [Finset.sum_const, smul_eq_mul, hOC_card]
        _ ≤ ∑ c ∈ OC, (compFin c).card := Finset.sum_le_sum hcomp_size
        _ ≤ 2 * k - 2 - t := hsum_le
    -- If `t ≥ 1`, then `(t + 2) * (k - t - 1) > 2k - 2 - t`, contradiction!
    have ht0 : t = 0 := by
      by_contra htne
      have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero htne
      have h1 : (t + 2) * (k - t - 1) ≤ q * (k - t - 1) := Nat.mul_le_mul_right _ ht2_le_q
      have h2 : (t + 2) * (k - t - 1) ≤ 2 * k - 2 - t := le_trans h1 hmul_le
      set a : ℕ := k - t - 2
      have ha_pos : 1 ≤ a := by omega
      have hkt1 : k - t - 1 = a + 1 := by omega
      have h2k : 2 * k - 2 - t = 2 * a + t + 2 := by omega
      rw [hkt1, h2k] at h2
      have h3 : (t + 2) * (a + 1) = (2 * a + t + 2) + t * a := by ring
      have hta : 1 ≤ t * a := Nat.mul_pos ht_pos ha_pos
      omega
    -- Now `t = 0`, so `q = 2` and every `c ∈ OC` has `(compFin c).card = k - 1`.
    have hq2 : q = 2 := by
      rw [ht0] at ht2_le_q hmul_le
      simp only [Nat.sub_zero] at hmul_le
      have hle : q * (k - 1) ≤ 2 * (k - 1) := by omega
      have hqle : q ≤ 2 := Nat.le_of_mul_le_mul_right hle (by omega)
      omega
    have hu_empty : u = ∅ := (Set.ncard_eq_zero (s := u)).mp ht0
    have hcomp_eq : ∀ c ∈ OC, (compFin c).card = k - 1 := by
      have htot : ∑ c ∈ OC, (compFin c).card = 2 * (k - 1) := by
        have hlo : 2 * (k - 1) ≤ ∑ c ∈ OC, (compFin c).card := by
          calc 2 * (k - 1) = ∑ _c ∈ OC, (k - 1) := by rw [Finset.sum_const, smul_eq_mul, hOC_card, hq2]
            _ ≤ ∑ c ∈ OC, (compFin c).card := Finset.sum_le_sum fun c hc => by
                have := hcomp_size c hc; rw [ht0] at this; omega
        rw [ht0] at hsum_le; omega
      intro c hc
      have hlo := hcomp_size c hc; rw [ht0] at hlo
      by_contra hne
      have hgt : k ≤ (compFin c).card := by omega
      have hsum_gt : 2 * (k - 1) < ∑ c' ∈ OC, (compFin c').card := by
        rw [← Finset.add_sum_erase _ _ hc]
        have hrest : (OC.erase c).card * (k - 1) ≤ ∑ c' ∈ OC.erase c, (compFin c').card := by
          calc (OC.erase c).card * (k - 1) = ∑ _c' ∈ OC.erase c, (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ c' ∈ OC.erase c, (compFin c').card := Finset.sum_le_sum fun c' hc' => by
                have := hcomp_size c' (Finset.mem_of_mem_erase hc'); rw [ht0] at this; omega
        have herase_card : (OC.erase c).card = 1 := by
          rw [Finset.card_erase_of_mem hc, hOC_card, hq2]
        rw [herase_card, one_mul] at hrest
        omega
      omega
    -- Every vertex `w` in `OC.biUnion compFin` has `≤ k - 2` neighbors in its component
    -- and `0` in `u = ∅`, so `w` MUST be adjacent to `x`!
    let AllOC : Finset Hsub.verts := OC.biUnion compFin
    have hAllOC_card : AllOC.card = 2 * (k - 1) := by
      rw [Finset.card_biUnion hdisjOC]
      calc ∑ c ∈ OC, (compFin c).card = ∑ _c ∈ OC, (k - 1) := Finset.sum_congr rfl hcomp_eq
        _ = q * (k - 1) := by rw [Finset.sum_const, smul_eq_mul, hOC_card]
        _ = 2 * (k - 1) := by rw [hq2]
    have hall_adj_x : ∀ w ∈ AllOC, G.Adj x w.val.val := by
      intro w hw
      obtain ⟨c, hcOC, hwc⟩ := Finset.mem_biUnion.mp hw
      by_contra hnadj
      let wV : V := w.val.val
      let C_V : Finset V := ((compFin c).erase w).image (fun z => z.val.val)
      have hsub : Finset.univ.filter (G.Adj wV) ⊆ C_V ∪ {y} := by
        intro v hv
        have hadj : G.Adj wV v := (Finset.mem_filter.mp hv).2
        by_cases hvy : v = y
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hvy)
        · have hvx : v ≠ x := fun h => hnadj (h ▸ hadj.symm)
          have hvS : v ∈ S := by simp [S, hvx, hvy]
          let vS : S := ⟨v, hvS⟩
          have hvH : vS ∈ Hsub.verts := by simp [Hsub, SimpleGraph.Subgraph.deleteVerts, hu_empty]
          let vH : Hsub.verts := ⟨vS, hvH⟩
          have hH'_adj : H'.Adj w vH := ⟨w.2, hvH, hadj⟩
          have hv_mem : vH ∈ compFin c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← (Finset.mem_filter.mp hwc).2]
            exact SimpleGraph.ConnectedComponent.eq.mpr hH'_adj.symm.reachable⟩
          have hne_wv : vH ≠ w := fun heq => by
            have hvw : v = wV := congrArg (fun z : Hsub.verts => z.val.val) heq
            exact G.loopless wV (hvw ▸ hadj)
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨vH, Finset.mem_erase.mpr ⟨hne_wv, hv_mem⟩, rfl⟩)
      have hcard_le := Finset.card_le_card hsub
      rw [hreg wV] at hcard_le
      have hC_card : C_V.card ≤ k - 2 := by
        calc C_V.card ≤ ((compFin c).erase w).card := Finset.card_image_le
          _ = (compFin c).card - 1 := Finset.card_erase_of_mem hwc
          _ = k - 2 := by rw [hcomp_eq c hcOC]; omega
      have hunion := Finset.card_union_le C_V {y}
      simp only [Finset.card_singleton] at hunion
      omega
    -- Therefore `deg_G(x) ≥ |AllOC| = 2(k - 1)`, forcing `k ≤ 2`, contradicting `3 ≤ k`!
    have hx_deg : 2 * (k - 1) ≤ k := by
      let Im : Finset V := AllOC.image (fun w => w.val.val)
      have hIm_card : Im.card = 2 * (k - 1) := by
        rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Subtype.ext h)), hAllOC_card]
      have hIm_sub : Im ⊆ Finset.univ.filter (G.Adj x) := by
        intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_adj_x w hw⟩
      calc 2 * (k - 1) = Im.card := hIm_card.symm
        _ ≤ (Finset.univ.filter (G.Adj x)).card := Finset.card_le_card hIm_sub
        _ = k := hreg x
    omega
  -- Step 2: Apply `SimpleGraph.tutte` and convert the perfect matching on `H = G.induce S` to an involution on `V`.
  obtain ⟨M, hMpm⟩ := SimpleGraph.tutte.mpr hnoTutte
  have hex_mate : ∀ s : S, ∃! t : S, M.Adj s t := fun s => hMpm.1 (hMpm.2 s)
  choose mate hmate_adj hmate_uniq using hex_mate
  have hmate_invol : ∀ s : S, mate (mate s) = s := fun s =>
    (hmate_uniq (mate s) s (M.symm (hmate_adj s))).symm
  let f : V → V := fun z =>
    if hz : z ∈ S then (mate ⟨z, hz⟩).val else z
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ S
    · have hm : (mate ⟨z, hz⟩).val ∈ S := (mate ⟨z, hz⟩).2
      simp only [f, dif_pos hz, dif_pos hm, Subtype.coe_eta, hmate_invol]
    · simp only [f, dif_neg hz]
  · have hxS : x ∉ S := by simp [S]
    simp [f, dif_neg hxS]
  · have hyS : y ∉ S := by simp [S]
    simp [f, dif_neg hyS]
  · intro z hzx hzy
    have hzS : z ∈ S := by simp [S, hzx, hzy]
    simp only [f, dif_pos hzS]
    exact M.adj_sub (hmate_adj ⟨z, hzS⟩)


/-! ## Section 2: Template-S Escape Theorem for `k ≥ 6` -/

/-- Induced mutual top-`k` simple graph on a vertex subset `M` of a complete profile `p`. -/
def mutualTopKOn {N : ℕ} (p : CompleteProfile N) (k : ℕ) (M : Finset (Fin N)) :
    SimpleGraph {x : Fin N // x ∈ M} where
  Adj u v := u ≠ v ∧ p.partnerRank u.val v.val ≤ k ∧ p.partnerRank v.val u.val ≤ k
  symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless _ h := h.1 rfl

instance {N : ℕ} (p : CompleteProfile N) (k : ℕ) (M : Finset (Fin N)) :
    DecidableRel (mutualTopKOn p k M).Adj := fun u v => by
  unfold mutualTopKOn; infer_instance

/-- **Template-S Escape Theorem (`k ≥ 6`, `t = 1` on `K_{2k + 3}`).**
If a complete profile `p` on `K_{2k + 3}` (`k ≥ 6`) has a `2k`-vertex subset `M` whose induced
mutual top-`k` graph `G_k[M]` is `k`-regular and NOT isomorphic to `K_{k, k}`, then `p` ALWAYS
admits a `k`-stable matching. -/
theorem exists_isKStable_of_kRegular_not_completeBipartite {k : ℕ} (hk : 6 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (M : Finset (Fin (2 * k + 3))) (hMcard : M.card = 2 * k)
    (hreg : ∀ u : {x : Fin (2 * k + 3) // x ∈ M},
      (Finset.univ.filter ((mutualTopKOn p k M).Adj u)).card = k)
    (hnotKkk : ¬ IsCompleteBipartiteKK (mutualTopKOn p k M) k) :
    ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ := by
  classical
  by_contra hno
  let N := 2 * k + 3
  let G := mutualTopKOn p k M
  have hM_fin : Fintype.card {x : Fin N // x ∈ M} = 2 * k := by
    rw [Fintype.card_coe, hMcard]
  -- Helper: Every `u ∈ M` has its top-`k` ranks completely filled by its `k` `G`-neighbors in `M`.
  have htop_iff : ∀ u : Fin N, ∀ hu : u ∈ M, ∀ v : Fin N,
      p.partnerRank u v ≤ k ↔
        ∃ hv : v ∈ M, G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u hu
    let TopU : Finset (Fin N) := Finset.univ.filter fun v : Fin N => p.partnerRank u v ≤ k
    let NbU : Finset (Fin N) := (Finset.univ.filter (G.Adj ⟨u, hu⟩)).image Subtype.val
    have hNb_sub : NbU ⊆ TopU := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2.1⟩
    have hTop_card : TopU.card = k := card_filter_rank_le p u (by omega)
    have hNb_card : NbU.card = k := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hreg ⟨u, hu⟩]
    have heq : NbU = TopU := Finset.eq_of_subset_of_card_le hNb_sub (by rw [hNb_card, hTop_card])
    intro v
    constructor
    · intro hle
      have hvNb : v ∈ NbU := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hvNb
      subst hwv
      exact ⟨w.2, (Finset.mem_filter.mp hw).2⟩
    · rintro ⟨hv, hadj⟩
      exact hadj.2.1
  -- Helper: For any `u ≠ v`, `p.partnerRank u v ≤ 2 * k + 2`.
  have hrk_lt_N : ∀ u v : Fin N, u ≠ v → p.partnerRank u v ≤ 2 * k + 2 := by
    intro u v hne
    have hle := p.partnerRank_le u v
    have hne_rank : p.partnerRank u v ≠ N := by
      intro heq
      have hself := p.partnerRank_self u
      have hv_eq_u := p.partnerRank_inj (heq.trans hself.symm)
      exact hne hv_eq_u.symm
    omega
  -- Helper: Given any involution `f` on `Fin N`, `hno` produces a `k`-blocking pair `u ≠ v`.
  have hex_block : ∀ (f : Fin N → Fin N), Function.Involutive f →
      ∃ u v : Fin N, u ≠ v ∧
        p.partnerRank u v + k ≤ p.partnerRank u (f u) ∧
        p.partnerRank v u + k ≤ p.partnerRank v (f v) := by
    intro f hinv
    by_contra hnb
    push_neg at hnb
    apply hno
    refine ⟨⟨hinv.toPerm f, hinv⟩, ?_, ?_⟩
    · intro x
      change f x = x ∨ x ≠ f x
      by_cases h : f x = x
      · exact Or.inl h
      · exact Or.inr (Ne.symm h)
    · intro u v hblk
      rcases hblk with ⟨_, _, hbu, hbv⟩
      change p.partnerRank u v + k ≤ p.partnerRank u (f u) at hbu
      change p.partnerRank v u + k ≤ p.partnerRank v (f v) at hbv
      have hne : u ≠ v := by
        intro heq; subst heq
        have := p.partnerRank_self u; have := p.partnerRank_le u (f u); omega
      exact absurd hbv (not_le.mpr (hnb u v hne hbu))
  -- Step 1: `M` admits a `G_k`-perfect matching `fM` (by `exists_pm_of_minDeg_half` since `k ≥ (2k)/2`).
  let Gamb : SimpleGraph (Fin N) :=
    { Adj := fun u v => u ≠ v ∧ u ∈ M ∧ v ∈ M ∧ p.partnerRank u v ≤ k ∧ p.partnerRank v u ≤ k
      symm := fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩
      loopless := fun _ h => h.1 rfl }
  have hpmM_ex : ∃ ν : Matching (Fin N), IsAcceptable Gamb ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ M) := by
    refine exists_pm_of_minDeg_half (G := Gamb) (S := M) ⟨k, by omega⟩ ?_
    intro u hu
    rw [hMcard]
    have hsub : (Finset.univ.filter (G.Adj ⟨u, hu⟩)).image Subtype.val ⊆ M.filter (Gamb.Adj u) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      have hadj : G.Adj ⟨u, hu⟩ w := (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨w.2, fun heq => hadj.1 (Subtype.ext heq), hu, w.2, hadj.2.1, hadj.2.2⟩
    calc (2 * k) / 2 = k := by omega
      _ = (Finset.univ.filter (G.Adj ⟨u, hu⟩)).card := (hreg ⟨u, hu⟩).symm
      _ = ((Finset.univ.filter (G.Adj ⟨u, hu⟩)).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (M.filter (Gamb.Adj u)).card := Finset.card_le_card hsub
  obtain ⟨νM, hνM_acc, hνM_supp⟩ := hpmM_ex
  have hνM_rk : ∀ u ∈ M, p.partnerRank u (νM.val u) ≤ k := by
    intro u hu
    have hne : νM.val u ≠ u := (hνM_supp u).mpr hu
    rcases hνM_acc u with hfix | hadj
    · exact absurd hfix hne
    · exact hadj.2.2.2.1
  -- Extract the 3 vertices `W = Finset.univ \ M = {a, b, c}`.
  let W : Finset (Fin N) := Finset.univ \ M
  have hWcard : W.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin, hMcard]; omega
  obtain ⟨a, b, c, hab, hac, hbc, hW_eq⟩ := Finset.card_eq_three.mp hWcard
  -- Step 2: Matching `M` via `νM`, leaving `w₀` single, and pairing `w₁ ↔ w₂` MUST be blocked by `(w₀, w₁)` or `(w₀, w₂)`.
  have hW_block : ∀ w₀ w₁ w₂ : Fin N,
      W = {w₀, w₁, w₂} → w₀ ≠ w₁ → w₀ ≠ w₂ → w₁ ≠ w₂ →
      (p.partnerRank w₀ w₁ ≤ k + 3 ∧ p.partnerRank w₁ w₀ + k ≤ p.partnerRank w₁ w₂) ∨
      (p.partnerRank w₀ w₂ ≤ k + 3 ∧ p.partnerRank w₂ w₀ + k ≤ p.partnerRank w₂ w₁) := by
    intro w₀ w₁ w₂ hWeq h01 h02 h12
    have hw_notM : ∀ z, z ∈ ({w₀, w₁, w₂} : Finset (Fin N)) → z ∉ M := by
      intro z hz
      rw [← hWeq] at hz
      exact (Finset.mem_sdiff.mp hz).2
    have hw0M : w₀ ∉ M := hw_notM w₀ (by simp)
    have hw1M : w₁ ∉ M := hw_notM w₁ (by simp)
    have hw2M : w₂ ∉ M := hw_notM w₂ (by simp)
    let f : Fin N → Fin N := fun z =>
      if z = w₁ then w₂ else if z = w₂ then w₁ else νM.val z
    have hνM_fixW : ∀ z ∉ M, νM.val z = z := fun z hz => by
      by_contra hne; exact hz ((hνM_supp z).mp hne)
    have hνM_inM : ∀ z ∈ M, νM.val z ∈ M := fun z hz => by
      have hne : νM.val z ≠ z := (hνM_supp z).mpr hz
      have hne' : νM.val (νM.val z) ≠ νM.val z := by rw [νM.2]; exact hne.symm
      exact (hνM_supp (νM.val z)).mp hne'
    have hf_inv : ∀ z, f (f z) = z := by
      intro z
      by_cases h1 : z = w₁
      · subst h1; simp [f, h12.symm]
      by_cases h2 : z = w₂
      · subst h2; simp [f]
      have hz_eq : f z = νM.val z := by simp [f, h1, h2]
      by_cases hzM : z ∈ M
      · have hmM : νM.val z ∈ M := hνM_inM z hzM
        have hm1 : νM.val z ≠ w₁ := fun h => hw1M (h ▸ hmM)
        have hm2 : νM.val z ≠ w₂ := fun h => hw2M (h ▸ hmM)
        rw [hz_eq]; simp only [f, if_neg hm1, if_neg hm2]; exact νM.2 z
      · rw [hz_eq, hνM_fixW z hzM]; simp [f, h1, h2, hνM_fixW z hzM]
    obtain ⟨u, v, huv, hbu, hbv⟩ := hex_block f hf_inv
    have hnotM_u : u ∉ M := by
      intro huM
      have hu1 : u ≠ w₁ := fun h => hw1M (h ▸ huM)
      have hu2 : u ≠ w₂ := fun h => hw2M (h ▸ huM)
      have hfu : f u = νM.val u := by simp [f, hu1, hu2]
      rw [hfu] at hbu
      have := hνM_rk u huM; have := p.partnerRank_pos u v; omega
    have hnotM_v : v ∉ M := by
      intro hvM
      have hv1 : v ≠ w₁ := fun h => hw1M (h ▸ hvM)
      have hv2 : v ≠ w₂ := fun h => hw2M (h ▸ hvM)
      have hfv : f v = νM.val v := by simp [f, hv1, hv2]
      rw [hfv] at hbv
      have := hνM_rk v hvM; have := p.partnerRank_pos v u; omega
    have huW : u ∈ ({w₀, w₁, w₂} : Finset (Fin N)) := by
      rw [← hWeq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotM_u⟩
    have hvW : v ∈ ({w₀, w₁, w₂} : Finset (Fin N)) := by
      rw [← hWeq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotM_v⟩
    have hf0 : f w₀ = w₀ := by simp [f, h01, h02, hνM_fixW w₀ hw0M]
    have hf1 : f w₁ = w₂ := by simp [f]
    have hf2 : f w₂ = w₁ := by simp [f, h12.symm]
    have hself0 : p.partnerRank w₀ w₀ = 2 * k + 3 := p.partnerRank_self w₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at huW hvW
    rcases huW with rfl | rfl | rfl <;> rcases hvW with rfl | rfl | rfl
    · exact absurd rfl huv
    · left; rw [hf0, hself0] at hbu; rw [hf1] at hbv; exact ⟨by omega, hbv⟩
    · right; rw [hf0, hself0] at hbu; rw [hf2] at hbv; exact ⟨by omega, hbv⟩
    · left; rw [hf1] at hbu; rw [hf0, hself0] at hbv; exact ⟨by omega, hbu⟩
    · exact absurd rfl huv
    · rw [hf1] at hbu; omega
    · right; rw [hf2] at hbu; rw [hf0, hself0] at hbv; exact ⟨by omega, hbu⟩
    · rw [hf2] at hbu; omega
    · exact absurd rfl huv
  -- Orient `(c₀, c₁, c₂)` of `W = {a, b, c}` so that `rk c₀ c₁ < rk c₀ c₂`.
  have hcond : ∃ c₀ c₁ c₂ : Fin N, W = {c₀, c₁, c₂} ∧ c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      p.partnerRank c₀ c₁ < p.partnerRank c₀ c₂ := by
    have hne : p.partnerRank a b ≠ p.partnerRank a c := fun h => hbc (p.partnerRank_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, c, hW_eq, hab, hac, hbc, hlt⟩
    · refine ⟨a, c, b, ?_, hac, hab, hbc.symm, hgt⟩
      rw [hW_eq]; ext z; simp [or_comm]
  obtain ⟨c₀, c₁, c₂, hW012, h01, h02, h12, h0_lt⟩ := hcond
  have hW201 : W = {c₂, c₀, c₁} := by rw [hW012]; ext z; simp [or_comm, or_left_comm]
  have hW120 : W = {c₁, c₂, c₀} := by rw [hW012]; ext z; simp [or_comm, or_left_comm]
  -- Deduce the Condorcet 3-cycle rank bounds on `{c₀, c₁, c₂}`!
  have h201 := hW_block c₂ c₀ c₁ hW201 h02.symm h12.symm h01
  have h1_cyc : p.partnerRank c₂ c₁ ≤ k + 3 ∧ p.partnerRank c₁ c₂ + k ≤ p.partnerRank c₁ c₀ := by
    rcases h201 with ⟨_, hbad⟩ | hok
    · omega
    · exact hok
  have h012 := hW_block c₀ c₁ c₂ hW012 h01 h02 h12
  have h2_cyc : p.partnerRank c₀ c₂ ≤ k + 3 ∧ p.partnerRank c₂ c₀ + k ≤ p.partnerRank c₂ c₁ := by
    rcases h012 with ⟨_, hbad⟩ | hok
    · omega
    · exact hok
  have h120 := hW_block c₁ c₂ c₀ hW120 h12 h01.symm h02.symm
  have h0_cyc : p.partnerRank c₁ c₀ ≤ k + 3 ∧ p.partnerRank c₀ c₁ + k ≤ p.partnerRank c₀ c₂ := by
    rcases h120 with ⟨_, hbad⟩ | hok
    · omega
    · exact hok
  have hrk_01 : p.partnerRank c₀ c₁ ≤ 3 := by omega
  have hrk_12 : p.partnerRank c₁ c₂ ≤ 3 := by omega
  have hrk_20 : p.partnerRank c₂ c₀ ≤ 3 := by omega
  have hrk_02_lo : k + 1 ≤ p.partnerRank c₀ c₂ := by have := p.partnerRank_pos c₀ c₁; omega
  have hrk_21_hi : p.partnerRank c₂ c₁ ≤ k + 3 := h1_cyc.1
  have hc0M : c₀ ∉ M := (Finset.mem_sdiff.mp (by rw [hW012]; simp : c₀ ∈ W)).2
  have hc1M : c₁ ∉ M := (Finset.mem_sdiff.mp (by rw [hW012]; simp : c₁ ∈ W)).2
  have hc2M : c₂ ∉ M := (Finset.mem_sdiff.mp (by rw [hW012]; simp : c₂ ∈ W)).2
  -- Helper bound: at most 2 vertices of `M` satisfy `p.partnerRank c₂ z ≤ 3` (since `c₀ ∉ M` satisfies it!).
  have hbad_c2_card : (M.filter fun z => p.partnerRank c₂ z ≤ 3).card ≤ 2 := by
    let Top3 := Finset.univ.filter fun z : Fin N => p.partnerRank c₂ z ≤ 3
    have hTop3 : Top3.card = 3 := card_filter_rank_le p c₂ (by omega)
    have hsub : insert c₀ (M.filter fun z => p.partnerRank c₂ z ≤ 3) ⊆ Top3 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk_20⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzm).2⟩
    have hc0_not : c₀ ∉ M.filter fun z => p.partnerRank c₂ z ≤ 3 :=
      fun h => hc0M (Finset.mem_filter.mp h).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hc0_not, hTop3] at hle
    omega
  -- Step 3: Pick `y ∈ M` with `p.partnerRank c₀ y ≤ k` and `4 ≤ p.partnerRank c₂ y`.
  let TopC0M := M.filter fun y => p.partnerRank c₀ y ≤ k
  have hTopC0M_card : TopC0M.card = k - 1 := by
    let TopC0 := Finset.univ.filter fun y : Fin N => p.partnerRank c₀ y ≤ k
    have hTopC0 : TopC0.card = k := card_filter_rank_le p c₀ (by omega)
    have heq : TopC0 = insert c₁ TopC0M := by
      ext z
      simp only [TopC0, TopC0M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hz
        by_cases hzM : z ∈ M
        · exact Or.inr ⟨hzM, hz⟩
        · have hzW : z ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzM⟩
          rw [hW012] at hzW
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzW
          rcases hzW with rfl | rfl | rfl
          · have := p.partnerRank_self z; omega
          · exact Or.inl rfl
          · omega
      · rintro (rfl | ⟨_, hz⟩)
        · omega
        · exact hz
    have hc1_not : c₁ ∉ TopC0M := fun h => hc1M (Finset.mem_filter.mp h).1
    rw [heq, Finset.card_insert_of_notMem hc1_not] at hTopC0
    omega
  have hex_y : ∃ y ∈ TopC0M, 4 ≤ p.partnerRank c₂ y := by
    let BadY := TopC0M.filter fun y => p.partnerRank c₂ y ≤ 3
    have hBadY_le : BadY.card ≤ 2 :=
      le_trans (Finset.card_le_card fun z hz => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩) hbad_c2_card
    have hlt : BadY.card < TopC0M.card := by omega
    obtain ⟨y, hyTop, hyNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨y, hyTop, ?_⟩
    by_contra hle; push_neg at hle
    exact hyNotBad (Finset.mem_filter.mpr ⟨hyTop, by omega⟩)
  obtain ⟨y, hyTop, hy_c2⟩ := hex_y
  have hyM : y ∈ M := (Finset.mem_filter.mp hyTop).1
  have hy_c0 : p.partnerRank c₀ y ≤ k := (Finset.mem_filter.mp hyTop).2
  -- Step 4: Among the `k - 1` non-neighbors of `y` in `M`, pick `x` with `k + 3 ≤ rk y x` and `4 ≤ rk c₂ x`.
  let NonNb := M.filter fun x => x ≠ y ∧ k + 1 ≤ p.partnerRank y x
  have hNonNb_card : NonNb.card = k - 1 := by
    let TopY := M.filter fun x => p.partnerRank y x ≤ k
    have hTopY_card : TopY.card = k := by
      have heq : TopY = (Finset.univ.filter (G.Adj ⟨y, hyM⟩)).image Subtype.val := by
        ext z
        simp only [TopY, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzM, hle⟩
          obtain ⟨hzM', hadj⟩ := (htop_iff y hyM z).mp hle
          exact ⟨⟨z, hzM'⟩, hadj, rfl⟩
        · rintro ⟨w, hadj, rfl⟩
          exact ⟨w.2, hadj.2.1⟩
      rw [heq, Finset.card_image_of_injective _ Subtype.val_injective, hreg ⟨y, hyM⟩]
    have hdisj1 : Disjoint TopY {y} := Finset.disjoint_singleton_right.mpr fun h => by
      have := (Finset.mem_filter.mp h).2; have := p.partnerRank_self y; omega
    have hpart : M = NonNb ∪ (TopY ∪ {y}) := by
      ext z
      simp only [NonNb, TopY, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hzM
        by_cases hzy : z = y
        · exact Or.inr (Or.inr hzy)
        · by_cases hle : p.partnerRank y z ≤ k
          · exact Or.inr (Or.inl ⟨hzM, hle⟩)
          · exact Or.inl ⟨hzM, hzy, by omega⟩
      · rintro (⟨hzM, _, _⟩ | ⟨hzM, _⟩ | rfl)
        · exact hzM
        · exact hzM
        · exact hyM
    have hdisj2 : Disjoint NonNb (TopY ∪ {y}) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have ⟨_, hne, hge⟩ := Finset.mem_filter.mp hz1
      rcases Finset.mem_union.mp hz2 with h2 | h2
      · have := (Finset.mem_filter.mp h2).2; omega
      · exact hne (Finset.mem_singleton.mp h2)
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hMcard, hTopY_card, Finset.card_singleton] at hcard
    omega
  have hex_x : ∃ x ∈ NonNb, k + 3 ≤ p.partnerRank y x ∧ 4 ≤ p.partnerRank c₂ x := by
    let Bad1 := NonNb.filter fun x => p.partnerRank y x ≤ k + 2
    let Bad2 := NonNb.filter fun x => p.partnerRank c₂ x ≤ 3
    have hBad1_le : Bad1.card ≤ 2 := by
      have himg : (Bad1.image (p.partnerRank y)) ⊆ {k + 1, k + 2} := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2
        have h2 := (Finset.mem_filter.mp hz).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc Bad1.card = (Bad1.image (p.partnerRank y)).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => p.partnerRank_inj h)).symm
        _ ≤ ({k + 1, k + 2} : Finset ℕ).card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_le_two
    have hBad2_le : Bad2.card ≤ 2 :=
      le_trans (Finset.card_le_card fun z hz => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩) hbad_c2_card
    have hlt : (Bad1 ∪ Bad2).card < NonNb.card := by
      have := Finset.card_union_le Bad1 Bad2; omega
    obtain ⟨x, hxNon, hxNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨x, hxNon, ?_, ?_⟩
    · by_contra hle; push_neg at hle
      exact hxNotBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxNon, by omega⟩))
    · by_contra hle; push_neg at hle
      exact hxNotBad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxNon, by omega⟩))
  obtain ⟨x, hxNon, hx_yx, hx_c2⟩ := hex_x
  have hxM : x ∈ M := (Finset.mem_filter.mp hxNon).1
  have hxy : x ≠ y := (Finset.mem_filter.mp hxNon).2.1
  -- Step 5: Apply bicriticality (`kRegular_delete_two_hasPerfectMatching`) on `M \ {x, y}` and build Template `S(x, y, 0)`!
  obtain ⟨fG, hfG_inv, hfG_x, hfG_y, hfG_adj⟩ :=
    kRegular_delete_two_hasPerfectMatching G hM_fin hreg hnotKkk (x := ⟨x, hxM⟩) (y := ⟨y, hyM⟩)
      (fun h => hxy (congrArg Subtype.val h))
  let μ_fn : Fin N → Fin N := fun z =>
    if z = x then x
    else if z = y then c₀
    else if z = c₀ then y
    else if z = c₁ then c₂
    else if z = c₂ then c₁
    else if hz : z ∈ M then (fG ⟨z, hz⟩).val
    else z
  have hy_ne_c0 : y ≠ c₀ := fun h => hc0M (h ▸ hyM)
  have hy_ne_c1 : y ≠ c₁ := fun h => hc1M (h ▸ hyM)
  have hy_ne_c2 : y ≠ c₂ := fun h => hc2M (h ▸ hyM)
  have hx_ne_c0 : x ≠ c₀ := fun h => hc0M (h ▸ hxM)
  have hx_ne_c1 : x ≠ c₁ := fun h => hc1M (h ▸ hxM)
  have hx_ne_c2 : x ≠ c₂ := fun h => hc2M (h ▸ hxM)
  have hμ_inv : ∀ z : Fin N, μ_fn (μ_fn z) = z := by
    intro z
    by_cases hzx : z = x; · subst hzx; simp [μ_fn]
    by_cases hzy : z = y; · subst hzy; simp [μ_fn, hxy.symm, hx_ne_c0.symm, hy_ne_c0.symm]
    by_cases hz0 : z = c₀; · subst hz0; simp [μ_fn, hx_ne_c0.symm, hy_ne_c0.symm, hxy.symm]
    by_cases hz1 : z = c₁; · subst hz1; simp [μ_fn, hx_ne_c1.symm, hy_ne_c1.symm, h01.symm, hx_ne_c2.symm, hy_ne_c2.symm, h02.symm, h12.symm]
    by_cases hz2 : z = c₂; · subst hz2; simp [μ_fn, hx_ne_c2.symm, hy_ne_c2.symm, h02.symm, h12.symm, hx_ne_c1.symm, hy_ne_c1.symm, h01.symm]
    have hzM : z ∈ M := by
      by_contra hnotM
      have hzW : z ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotM⟩
      rw [hW012] at hzW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzW
      rcases hzW with rfl | rfl | rfl <;> contradiction
    have hm_inM : (fG ⟨z, hzM⟩).val ∈ M := (fG ⟨z, hzM⟩).2
    have hm_ne_x : (fG ⟨z, hzM⟩).val ≠ x := by
      intro h
      have hsub : fG ⟨z, hzM⟩ = ⟨x, hxM⟩ := Subtype.ext h
      have := congrArg fG hsub; rw [hfG_inv, hfG_x] at this
      exact hzx (congrArg Subtype.val this)
    have hm_ne_y : (fG ⟨z, hzM⟩).val ≠ y := by
      intro h
      have hsub : fG ⟨z, hzM⟩ = ⟨y, hyM⟩ := Subtype.ext h
      have := congrArg fG hsub; rw [hfG_inv, hfG_y] at this
      exact hzy (congrArg Subtype.val this)
    have hm_ne_0 : (fG ⟨z, hzM⟩).val ≠ c₀ := fun h => hc0M (h ▸ hm_inM)
    have hm_ne_1 : (fG ⟨z, hzM⟩).val ≠ c₁ := fun h => hc1M (h ▸ hm_inM)
    have hm_ne_2 : (fG ⟨z, hzM⟩).val ≠ c₂ := fun h => hc2M (h ▸ hm_inM)
    simp only [μ_fn, if_neg hzx, if_neg hzy, if_neg hz0, if_neg hz1, if_neg hz2, dif_pos hzM,
      if_neg hm_ne_x, if_neg hm_ne_y, if_neg hm_ne_0, if_neg hm_ne_1, if_neg hm_ne_2, dif_pos hm_inM,
      Subtype.coe_eta, hfG_inv]
  -- Check that `μ_fn` has NO `k`-blocking pair, contradicting `hex_block`!
  obtain ⟨u, v, huv, hbu, hbv⟩ := hex_block μ_fn hμ_inv
  have himm : ∀ z : Fin N, z ≠ x → z ≠ y → z ≠ c₂ → p.partnerRank z (μ_fn z) ≤ k := by
    intro z hzx hzy hz2
    by_cases hz0 : z = c₀
    · subst hz0; simp only [μ_fn, if_neg hx_ne_c0.symm, if_neg hy_ne_c0.symm, ↓reduceIte]; exact hy_c0
    by_cases hz1 : z = c₁
    · subst hz1; simp only [μ_fn, if_neg hx_ne_c1.symm, if_neg hy_ne_c1.symm, if_neg h01.symm, ↓reduceIte]; omega
    have hzM : z ∈ M := by
      by_contra hnotM
      have hzW : z ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotM⟩
      rw [hW012] at hzW; simp only [Finset.mem_insert, Finset.mem_singleton] at hzW
      rcases hzW with rfl | rfl | rfl <;> contradiction
    simp only [μ_fn, if_neg hzx, if_neg hzy, if_neg hz0, if_neg hz1, if_neg hz2, dif_pos hzM]
    exact (hfG_adj ⟨z, hzM⟩ (fun h => hzx (congrArg Subtype.val h)) (fun h => hzy (congrArg Subtype.val h))).2.1
  have hu_tri : u = x ∨ u = y ∨ u = c₂ := by
    by_contra h; push_neg at h
    have := himm u h.1 h.2.1 h.2.2; have := p.partnerRank_pos u v; omega
  have hv_tri : v = x ∨ v = y ∨ v = c₂ := by
    by_contra h; push_neg at h
    have := himm v h.1 h.2.1 h.2.2; have := p.partnerRank_pos v u; omega
  have hμ_y : μ_fn y = c₀ := by simp [μ_fn, hxy.symm]
  have hμ_c2 : μ_fn c₂ = c₁ := by simp [μ_fn, hx_ne_c2.symm, hy_ne_c2.symm, h02.symm, h12.symm]
  have hrk_yc0 : p.partnerRank y c₀ ≤ 2 * k + 2 := hrk_lt_N y c₀ hy_ne_c0
  rcases hu_tri with rfl | rfl | rfl <;> rcases hv_tri with rfl | rfl | rfl
  · exact absurd rfl huv
  · rw [hμ_y] at hbv; omega
  · rw [hμ_c2] at hbv; omega
  · rw [hμ_y] at hbu; omega
  · exact absurd rfl huv
  · rw [hμ_c2] at hbv; omega
  · rw [hμ_c2] at hbu; omega
  · rw [hμ_c2] at hbu; omega
  · exact absurd rfl huv

/-! ## Section 3: The `K_{k, k} + C_3` NO-Instance Family and Extremal Uniqueness Dichotomy -/

/-- Cyclic forward distance on `{0, ..., k - 1}`: `0` if `a = b`, else in `{1, ..., k - 1}`. -/
private def cycDist (k a b : ℕ) : ℕ :=
  if a ≤ b then b - a else k + b - a

/-- Zero-indexed preference rank for the bipartite `K_{k, k} + C_3` profile on `K_{2k + 3}`:
- `W = {0, 1, 2}` forms a cyclic party (`(r + 1) % 3` at rank `1`, `(r + 2) % 3` at rank `k + 1`);
- `A = {3, ..., k + 2}` and `B = {k + 3, ..., 2k + 2}` each rank the opposite part cyclically at
  ranks `1 .. k`, their own part cyclically at ranks `k + 1 .. 2k - 1`, and `W` at ranks
  `2k, 2k + 1, 2k + 2`. -/
def bipartiteChenRank0 (k : ℕ) (i j : Fin (2 * k + 3)) : ℕ :=
  if i = j then 2 * k + 2
  else if i.val < 3 then
    if j.val = (i.val + 1) % 3 then 0
    else if j.val = (i.val + 2) % 3 then k
    else if j.val - 3 < k - 1 then 1 + (j.val - 3)
    else 2 + (j.val - 3)
  else if i.val < 3 + k then
    if 3 + k ≤ j.val then cycDist k (i.val - 3) (j.val - (3 + k))
    else if 3 ≤ j.val then k - 1 + cycDist k (i.val - 3) (j.val - 3)
    else 2 * k - 1 + j.val
  else
    if 3 ≤ j.val ∧ j.val < 3 + k then cycDist k (i.val - (3 + k)) (j.val - 3)
    else if 3 + k ≤ j.val then k - 1 + cycDist k (i.val - (3 + k)) (j.val - (3 + k))
    else 2 * k - 1 + j.val

private lemma cycDist_lt {k a b : ℕ} (ha : a < k) (hb : b < k) : cycDist k a b < k := by
  unfold cycDist; split_ifs <;> omega

private lemma cycDist_pos_of_ne {k a b : ℕ} (ha : a < k) (hne : a ≠ b) :
    1 ≤ cycDist k a b := by
  unfold cycDist; split_ifs <;> omega

private lemma cycDist_inj {k a b₁ b₂ : ℕ} (ha : a < k) (h1 : b₁ < k) (h2 : b₂ < k)
    (heq : cycDist k a b₁ = cycDist k a b₂) : b₁ = b₂ := by
  unfold cycDist at heq; split_ifs at heq <;> omega

private lemma bipartiteChenRank0_lt {k : ℕ} (hk : 1 ≤ k) (i j : Fin (2 * k + 3)) :
    bipartiteChenRank0 k i j < 2 * k + 3 := by
  have hi := i.isLt; have hj := j.isLt
  unfold bipartiteChenRank0
  by_cases hij : i = j
  · rw [if_pos hij]; omega
  rw [if_neg hij]
  by_cases hi3 : i.val < 3
  · rw [if_pos hi3]
    split_ifs <;> omega
  rw [if_neg hi3]
  by_cases hiA : i.val < 3 + k
  · rw [if_pos hiA]
    split_ifs with h1 h2
    · have := cycDist_lt (k := k) (a := i.val - 3) (b := j.val - (3 + k)) (by omega) (by omega); omega
    · have := cycDist_lt (k := k) (a := i.val - 3) (b := j.val - 3) (by omega) (by omega); omega
    · omega
  · rw [if_neg hiA]
    split_ifs with h1 h2
    · have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j.val - 3) (by omega) (by omega); omega
    · have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j.val - (3 + k)) (by omega) (by omega); omega
    · omega

private lemma bipartiteChenRank0_inj {k : ℕ} (hk : 1 ≤ k) (i j₁ j₂ : Fin (2 * k + 3))
    (heq : bipartiteChenRank0 k i j₁ = bipartiteChenRank0 k i j₂) : j₁ = j₂ := by
  have hi := i.isLt; have h1 := j₁.isLt; have h2 := j₂.isLt
  by_cases e1 : i = j₁
  · subst e1
    by_cases e2 : i = j₂
    · exact e2
    · exfalso
      have hlt : bipartiteChenRank0 k i j₂ < 2 * k + 2 := by
        unfold bipartiteChenRank0; rw [if_neg e2]
        by_cases hi3 : i.val < 3
        · rw [if_pos hi3]; split_ifs <;> omega
        rw [if_neg hi3]
        by_cases hiA : i.val < 3 + k
        · rw [if_pos hiA]; split_ifs with c1 c2
          · have := cycDist_lt (k := k) (a := i.val - 3) (b := j₂.val - (3 + k)) (by omega) (by omega); omega
          · have := cycDist_lt (k := k) (a := i.val - 3) (b := j₂.val - 3) (by omega) (by omega); omega
          · omega
        · rw [if_neg hiA]; split_ifs with c1 c2
          · have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j₂.val - 3) (by omega) (by omega); omega
          · have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j₂.val - (3 + k)) (by omega) (by omega); omega
          · omega
      have hself : bipartiteChenRank0 k i i = 2 * k + 2 := by simp [bipartiteChenRank0]
      omega
  by_cases e2 : i = j₂
  · subst e2
    exfalso
    have hlt : bipartiteChenRank0 k i j₁ < 2 * k + 2 := by
      unfold bipartiteChenRank0; rw [if_neg e1]
      by_cases hi3 : i.val < 3
      · rw [if_pos hi3]; split_ifs <;> omega
      rw [if_neg hi3]
      by_cases hiA : i.val < 3 + k
      · rw [if_pos hiA]; split_ifs with c1 c2
        · have := cycDist_lt (k := k) (a := i.val - 3) (b := j₁.val - (3 + k)) (by omega) (by omega); omega
        · have := cycDist_lt (k := k) (a := i.val - 3) (b := j₁.val - 3) (by omega) (by omega); omega
        · omega
      · rw [if_neg hiA]; split_ifs with c1 c2
        · have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j₁.val - 3) (by omega) (by omega); omega
        · have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j₁.val - (3 + k)) (by omega) (by omega); omega
        · omega
    have hself : bipartiteChenRank0 k i i = 2 * k + 2 := by simp [bipartiteChenRank0]
    omega
  have hne1 : i.val ≠ j₁.val := fun h => e1 (Fin.ext h)
  have hne2 : i.val ≠ j₂.val := fun h => e2 (Fin.ext h)
  apply Fin.ext
  unfold bipartiteChenRank0 at heq
  rw [if_neg e1, if_neg e2] at heq
  by_cases hi3 : i.val < 3
  · rw [if_pos hi3, if_pos hi3] at heq
    split_ifs at heq <;> omega
  rw [if_neg hi3, if_neg hi3] at heq
  by_cases hiA : i.val < 3 + k
  · rw [if_pos hiA, if_pos hiA] at heq
    by_cases b1 : 3 + k ≤ j₁.val <;> by_cases b2 : 3 + k ≤ j₂.val
    · rw [if_pos b1, if_pos b2] at heq
      have := cycDist_inj (k := k) (a := i.val - 3) (b₁ := j₁.val - (3 + k)) (b₂ := j₂.val - (3 + k))
        (by omega) (by omega) (by omega) heq; omega
    · rw [if_pos b1, if_neg b2] at heq
      have := cycDist_lt (k := k) (a := i.val - 3) (b := j₁.val - (3 + k)) (by omega) (by omega)
      split_ifs at heq with a2
      · have := cycDist_pos_of_ne (k := k) (a := i.val - 3) (b := j₂.val - 3) (by omega) (by omega); omega
      · omega
    · rw [if_neg b1, if_pos b2] at heq
      have := cycDist_lt (k := k) (a := i.val - 3) (b := j₂.val - (3 + k)) (by omega) (by omega)
      split_ifs at heq with a1
      · have := cycDist_pos_of_ne (k := k) (a := i.val - 3) (b := j₁.val - 3) (by omega) (by omega); omega
      · omega
    · rw [if_neg b1, if_neg b2] at heq
      by_cases a1 : 3 ≤ j₁.val <;> by_cases a2 : 3 ≤ j₂.val
      · rw [if_pos a1, if_pos a2] at heq
        have hd : cycDist k (i.val - 3) (j₁.val - 3) = cycDist k (i.val - 3) (j₂.val - 3) := by omega
        have := cycDist_inj (k := k) (a := i.val - 3) (b₁ := j₁.val - 3) (b₂ := j₂.val - 3)
          (by omega) (by omega) (by omega) hd; omega
      · rw [if_pos a1, if_neg a2] at heq
        have := cycDist_lt (k := k) (a := i.val - 3) (b := j₁.val - 3) (by omega) (by omega); omega
      · rw [if_neg a1, if_pos a2] at heq
        have := cycDist_lt (k := k) (a := i.val - 3) (b := j₂.val - 3) (by omega) (by omega); omega
      · rw [if_neg a1, if_neg a2] at heq; omega
  · rw [if_neg hiA, if_neg hiA] at heq
    by_cases a1 : 3 ≤ j₁.val ∧ j₁.val < 3 + k <;> by_cases a2 : 3 ≤ j₂.val ∧ j₂.val < 3 + k
    · rw [if_pos a1, if_pos a2] at heq
      have := cycDist_inj (k := k) (a := i.val - (3 + k)) (b₁ := j₁.val - 3) (b₂ := j₂.val - 3)
        (by omega) (by omega) (by omega) heq; omega
    · rw [if_pos a1, if_neg a2] at heq
      have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j₁.val - 3) (by omega) (by omega)
      split_ifs at heq with b2
      · have := cycDist_pos_of_ne (k := k) (a := i.val - (3 + k)) (b := j₂.val - (3 + k)) (by omega) (by omega); omega
      · omega
    · rw [if_neg a1, if_pos a2] at heq
      have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j₂.val - 3) (by omega) (by omega)
      split_ifs at heq with b1
      · have := cycDist_pos_of_ne (k := k) (a := i.val - (3 + k)) (b := j₁.val - (3 + k)) (by omega) (by omega); omega
      · omega
    · rw [if_neg a1, if_neg a2] at heq
      by_cases b1 : 3 + k ≤ j₁.val <;> by_cases b2 : 3 + k ≤ j₂.val
      · rw [if_pos b1, if_pos b2] at heq
        have hd : cycDist k (i.val - (3 + k)) (j₁.val - (3 + k)) = cycDist k (i.val - (3 + k)) (j₂.val - (3 + k)) := by omega
        have := cycDist_inj (k := k) (a := i.val - (3 + k)) (b₁ := j₁.val - (3 + k)) (b₂ := j₂.val - (3 + k))
          (by omega) (by omega) (by omega) hd; omega
      · rw [if_pos b1, if_neg b2] at heq
        have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j₁.val - (3 + k)) (by omega) (by omega); omega
      · rw [if_neg b1, if_pos b2] at heq
        have := cycDist_lt (k := k) (a := i.val - (3 + k)) (b := j₂.val - (3 + k)) (by omega) (by omega); omega
      · rw [if_neg b1, if_neg b2] at heq; omega

/-- The explicit `K_{k, k} + C_3` complete preference profile on `K_{2k + 3}` (`k ≥ 1`). -/
noncomputable def bipartiteChenProfile (k : ℕ) (hk : 1 ≤ k) : CompleteProfile (2 * k + 3) where
  rank i :=
    let f : Fin (2 * k + 3) → Fin (2 * k + 3) := fun j =>
      ⟨bipartiteChenRank0 k i j, bipartiteChenRank0_lt hk i j⟩
    have hinj : Function.Injective f := fun _ _ h =>
      bipartiteChenRank0_inj hk i _ _ (congrArg Fin.val h)
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  self_last i := by
    dsimp only [Equiv.ofBijective_apply]
    simp [bipartiteChenRank0]

private theorem bipartiteChen_partnerRank {k : ℕ} (hk : 1 ≤ k) (i j : Fin (2 * k + 3)) :
    (bipartiteChenProfile k hk).partnerRank i j = bipartiteChenRank0 k i j + 1 := by
  unfold CompleteProfile.partnerRank bipartiteChenProfile
  dsimp only [Equiv.ofBijective_apply]

/-- The `2k`-vertex core `M = {3, ..., 2k + 2}` of `bipartiteChenProfile k hk`. -/
def bipartiteChenCore (k : ℕ) : Finset (Fin (2 * k + 3)) :=
  Finset.univ.filter fun x : Fin (2 * k + 3) => 3 ≤ x.val

/-- In `bipartiteChenProfile k hk`, the core `M = {3, ..., 2k + 2}` has cardinality `2k`, and its
induced mutual top-`k` graph `G_k[M]` is `k`-regular and isomorphic to `K_{k, k}`. -/
theorem bipartiteChenProfile_kRegular_Kkk {k : ℕ} (hk : 1 ≤ k) :
    (bipartiteChenCore k).card = 2 * k ∧
    (∀ u : {x : Fin (2 * k + 3) // x ∈ bipartiteChenCore k},
      (Finset.univ.filter ((mutualTopKOn (bipartiteChenProfile k hk) k (bipartiteChenCore k)).Adj u)).card = k) ∧
    IsCompleteBipartiteKK (mutualTopKOn (bipartiteChenProfile k hk) k (bipartiteChenCore k)) k := by
  let M := bipartiteChenCore k
  let p := bipartiteChenProfile k hk
  let G := mutualTopKOn p k M
  have hMcard : M.card = 2 * k := by
    let W3 : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun x => x.val < 3
    have hW3 : W3.card = 3 := by
      have heq : W3 = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext x; simp only [W3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [heq]; simp [Fin.ext_iff]
    have hcomp : M = Finset.univ \ W3 := by
      ext x; simp only [M, bipartiteChenCore, W3, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and]; omega
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hW3]
    omega
  let Aset : Finset {x : Fin (2 * k + 3) // x ∈ M} := Finset.univ.filter fun u => u.val.val < 3 + k
  let Bset : Finset {x : Fin (2 * k + 3) // x ∈ M} := Finset.univ.filter fun u => 3 + k ≤ u.val.val
  have hdisj : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]; intro u ha hb
    have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
  have hAcard : Aset.card = k := by
    let f : Fin k → {x : Fin (2 * k + 3) // x ∈ M} := fun j =>
      ⟨⟨3 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    have himg : Finset.univ.image f = Aset := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Aset, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; exact Nat.add_lt_add_left j.isLt 3
      · intro hu
        have hu3 : 3 ≤ u.val.val := (Finset.mem_filter.mp u.2).2
        exact ⟨⟨u.val.val - 3, by omega⟩, Subtype.ext (Fin.ext (by dsimp [f]; omega))⟩
    rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg (fun z : {x : Fin (2 * k + 3) // x ∈ M} => z.val.val) h; dsimp [f] at this; omega))]
    simp
  have hBcard : Bset.card = k := by
    let f : Fin k → {x : Fin (2 * k + 3) // x ∈ M} := fun j =>
      ⟨⟨3 + k + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    have himg : Finset.univ.image f = Bset := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Bset, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; dsimp [f]; omega
      · intro hu
        have hlt := u.val.isLt
        exact ⟨⟨u.val.val - (3 + k), by omega⟩, Subtype.ext (Fin.ext (by dsimp [f]; omega))⟩
    rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg (fun z : {x : Fin (2 * k + 3) // x ∈ M} => z.val.val) h; dsimp [f] at this; omega))]
    simp
  have hadj_iff : ∀ u v : {x : Fin (2 * k + 3) // x ∈ M},
      G.Adj u v ↔ (u ∈ Aset ∧ v ∈ Bset) ∨ (u ∈ Bset ∧ v ∈ Aset) := by
    intro u v
    have hu3 : 3 ≤ u.val.val := (Finset.mem_filter.mp u.2).2
    have hv3 : 3 ≤ v.val.val := (Finset.mem_filter.mp v.2).2
    have hult := u.val.isLt; have hvlt := v.val.isLt
    simp only [G, mutualTopKOn, p, bipartiteChen_partnerRank hk, Aset, Bset,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huv, h1, h2⟩
      have huv_val : u.val ≠ v.val := fun h => huv (Subtype.ext h)
      by_cases huA : u.val.val < 3 + k
      · by_cases hvA : v.val.val < 3 + k
        · exfalso
          unfold bipartiteChenRank0 at h1
          rw [if_neg huv_val, if_neg (by omega), if_pos huA, if_neg (by omega), if_pos hv3] at h1
          have := cycDist_pos_of_ne (k := k) (a := u.val.val - 3) (b := v.val.val - 3)
            (by omega) (fun h => huv_val (Fin.ext (by omega)))
          omega
        · left; exact ⟨huA, by omega⟩
      · by_cases hvA : v.val.val < 3 + k
        · right; exact ⟨by omega, hvA⟩
        · exfalso
          unfold bipartiteChenRank0 at h1
          rw [if_neg huv_val, if_neg (by omega), if_neg huA, if_neg (by omega), if_pos (by omega)] at h1
          have := cycDist_pos_of_ne (k := k) (a := u.val.val - (3 + k)) (b := v.val.val - (3 + k))
            (by omega) (fun h => huv_val (Fin.ext (by omega)))
          omega
    · rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
      · have huv_val : u.val ≠ v.val := fun h => by have := congrArg Fin.val h; omega
        refine ⟨fun h => huv_val (congrArg Subtype.val h), ?_, ?_⟩
        · unfold bipartiteChenRank0
          rw [if_neg huv_val, if_neg (by omega), if_pos huA, if_pos hvB]
          have := cycDist_lt (k := k) (a := u.val.val - 3) (b := v.val.val - (3 + k)) (by omega) (by omega); omega
        · unfold bipartiteChenRank0
          rw [if_neg huv_val.symm, if_neg (by omega), if_neg (by omega), if_pos ⟨hu3, huA⟩]
          have := cycDist_lt (k := k) (a := v.val.val - (3 + k)) (b := u.val.val - 3) (by omega) (by omega); omega
      · have huv_val : u.val ≠ v.val := fun h => by have := congrArg Fin.val h; omega
        refine ⟨fun h => huv_val (congrArg Subtype.val h), ?_, ?_⟩
        · unfold bipartiteChenRank0
          rw [if_neg huv_val, if_neg (by omega), if_neg (by omega), if_pos ⟨hv3, hvA⟩]
          have := cycDist_lt (k := k) (a := u.val.val - (3 + k)) (b := v.val.val - 3) (by omega) (by omega); omega
        · unfold bipartiteChenRank0
          rw [if_neg huv_val.symm, if_neg (by omega), if_pos hvA, if_pos huB]
          have := cycDist_lt (k := k) (a := v.val.val - 3) (b := u.val.val - (3 + k)) (by omega) (by omega); omega
  refine ⟨hMcard, ?_, ⟨Aset, Bset, hdisj, hAcard, hBcard, hadj_iff⟩⟩
  intro u
  by_cases huA : u.val.val < 3 + k
  · have heq : Finset.univ.filter (G.Adj u) = Bset := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj_iff u v, Aset, Bset]
      omega
    rw [heq, hBcard]
  · have heq : Finset.univ.filter (G.Adj u) = Aset := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj_iff u v, Aset, Bset]
      omega
    rw [heq, hAcard]

private lemma cycDist_triangle_contra {k j j' i₀ : ℕ}
    (hj : j < k) (hj' : j' < k) (hi : i₀ < k) (hne : j ≠ j')
    (h1 : cycDist k j j' ≤ cycDist k j i₀)
    (h2 : cycDist k j' j ≤ cycDist k j' i₀) : False := by
  unfold cycDist at h1 h2
  split_ifs at h1 h2 <;> omega

/-- **No-`k`-Stable Matching Theorem for `bipartiteChenProfile` (`k ≥ 1`, `K_{2k + 3}`).**
For every `k ≥ 1`, the `K_{k, k} + C_3` profile `bipartiteChenProfile k hk` on `K_{2k + 3}`
admits NO `k`-stable matching. -/
theorem bipartiteChenProfile_no_isKStable {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ μ : Matching (Fin (2 * k + 3)),
      IsKStable ⊤ (bipartiteChenProfile k hk).partnerRank k μ := by
  classical
  rintro ⟨μ, _, hnb⟩
  let p := bipartiteChenProfile k hk
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.2
  -- Helper: No `k`-blocking pair `(u, v)` (`u ≠ v`).
  have hno_blk : ∀ u v : Fin (2 * k + 3), u ≠ v →
      p.partnerRank u v + k ≤ p.partnerRank u (μ.val u) →
      p.partnerRank v u + k ≤ p.partnerRank v (μ.val v) → False := by
    intro u v huv h1 h2
    have hne_mu : μ.val u ≠ v := fun h => by rw [h] at h1; omega
    exact hnb u v ⟨huv, hne_mu, h1, h2⟩
  -- Step 1: Not all three vertices of `W = {0, 1, 2}` can stay inside `W` under `μ`.
  have hex_escape : ∃ w : Fin (2 * k + 3), w.val < 3 ∧ 3 ≤ (μ.val w).val := by
    by_contra hall
    push_neg at hall
    let c0 : Fin (2 * k + 3) := ⟨0, by omega⟩
    let c1 : Fin (2 * k + 3) := ⟨1, by omega⟩
    let c2 : Fin (2 * k + 3) := ⟨2, by omega⟩
    have hc0 : c0.val < 3 := by change 0 < 3; omega
    have hc1 : c1.val < 3 := by change 1 < 3; omega
    have hc2 : c2.val < 3 := by change 2 < 3; omega
    have hW_mem : ∀ r : Fin (2 * k + 3), r.val < 3 → r = c0 ∨ r = c1 ∨ r = c2 := by
      intro r hr; rcases r with ⟨rv, hlt⟩
      change rv < 3 at hr
      have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hrk_W : ∀ r : Fin (2 * k + 3), r.val < 3 → ∀ s : Fin (2 * k + 3), s.val < 3 →
        p.partnerRank r s =
          if r = s then 2 * k + 3
          else if s.val = (r.val + 1) % 3 then 1
          else k + 1 := by
      intro r hr s hs
      rw [bipartiteChen_partnerRank hk]; unfold bipartiteChenRank0
      by_cases hrs : r = s
      · rw [if_pos hrs, if_pos hrs]
      · rw [if_neg hrs, if_neg hrs, if_pos hr]
        by_cases h1 : s.val = (r.val + 1) % 3
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          have h2 : s.val = (r.val + 2) % 3 := by
            have hne : r.val ≠ s.val := fun h => hrs (Fin.ext h); omega
          rw [if_pos h2]
    have h01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; change 0 = 1 at this; omega
    have h02 : c0 ≠ c2 := by intro h; have := congrArg Fin.val h; change 0 = 2 at this; omega
    have h12 : c1 ≠ c2 := by intro h; have := congrArg Fin.val h; change 1 = 2 at this; omega
    have hm0 := hW_mem (μ.val c0) (hall c0 hc0)
    have hm1 := hW_mem (μ.val c1) (hall c1 hc1)
    have hm2 := hW_mem (μ.val c2) (hall c2 hc2)
    have hfix0 : μ.val c0 = c0 → False := by
      intro h0
      have h2ne0 : μ.val c2 ≠ c0 := fun h => h02.symm (by have := congrArg μ.val h; rw [hinv, h0] at this; exact this)
      have hr_c0_c2 : p.partnerRank c0 c2 = k + 1 := by rw [hrk_W c0 hc0 c2 hc2]; simp [c0, c2]
      have hr_c0_self : p.partnerRank c0 c0 = 2 * k + 3 := by rw [hrk_W c0 hc0 c0 hc0]; simp
      have hr_c2_c0 : p.partnerRank c2 c0 = 1 := by rw [hrk_W c2 hc2 c0 hc0]; simp [c0, c2]
      have hr_c2_m : k + 1 ≤ p.partnerRank c2 (μ.val c2) := by
        rcases hm2 with h | h | h
        · exact absurd h h2ne0
        · rw [h, hrk_W c2 hc2 c1 hc1]; simp [c1, c2]
        · rw [h, hrk_W c2 hc2 c2 hc2]; simp; omega
      exact hno_blk c0 c2 h02 (by rw [h0, hr_c0_c2, hr_c0_self]; omega) (by rw [hr_c2_c0]; omega)
    have hfix1 : μ.val c1 = c1 → False := by
      intro h1
      have h0ne1 : μ.val c0 ≠ c1 := fun h => h01 (by have := congrArg μ.val h; rw [hinv, h1] at this; exact this)
      have hr_c1_c0 : p.partnerRank c1 c0 = k + 1 := by rw [hrk_W c1 hc1 c0 hc0]; simp [c0, c1]
      have hr_c1_self : p.partnerRank c1 c1 = 2 * k + 3 := by rw [hrk_W c1 hc1 c1 hc1]; simp
      have hr_c0_c1 : p.partnerRank c0 c1 = 1 := by rw [hrk_W c0 hc0 c1 hc1]; simp [c0, c1]
      have hr_c0_m : k + 1 ≤ p.partnerRank c0 (μ.val c0) := by
        rcases hm0 with h | h | h
        · rw [h, hrk_W c0 hc0 c0 hc0]; simp; omega
        · exact absurd h h0ne1
        · rw [h, hrk_W c0 hc0 c2 hc2]; simp [c0, c2]
      exact hno_blk c1 c0 h01.symm (by rw [h1, hr_c1_c0, hr_c1_self]; omega) (by rw [hr_c0_c1]; omega)
    have hfix2 : μ.val c2 = c2 → False := by
      intro h2
      have h1ne2 : μ.val c1 ≠ c2 := fun h => h12 (by have := congrArg μ.val h; rw [hinv, h2] at this; exact this)
      have hr_c2_c1 : p.partnerRank c2 c1 = k + 1 := by rw [hrk_W c2 hc2 c1 hc1]; simp [c1, c2]
      have hr_c2_self : p.partnerRank c2 c2 = 2 * k + 3 := by rw [hrk_W c2 hc2 c2 hc2]; simp
      have hr_c1_c2 : p.partnerRank c1 c2 = 1 := by rw [hrk_W c1 hc1 c2 hc2]; simp [c1, c2]
      have hr_c1_m : k + 1 ≤ p.partnerRank c1 (μ.val c1) := by
        rcases hm1 with h | h | h
        · rw [h, hrk_W c1 hc1 c0 hc0]; simp [c0, c1]
        · rw [h, hrk_W c1 hc1 c1 hc1]; simp; omega
        · exact absurd h h1ne2
      exact hno_blk c2 c1 h12.symm (by rw [h2, hr_c2_c1, hr_c2_self]; omega) (by rw [hr_c1_c2]; omega)
    rcases hm0 with h0 | h0 | h0
    · exact hfix0 h0
    · rcases hm2 with h2 | h2 | h2
      · have := congrArg μ.val h2; rw [hinv, h0] at this; exact h12.symm this
      · have := congrArg μ.val (h0.trans h2.symm); rw [hinv, hinv] at this; exact h02 this
      · exact hfix2 h2
    · rcases hm1 with h1 | h1 | h1
      · have := congrArg μ.val h1; rw [hinv, h0] at this; exact h12 this
      · exact hfix1 h1
      · have := congrArg μ.val (h0.trans h1.symm); rw [hinv, hinv] at this; exact h01 this
  -- Step 2: Balance `|A_bad| = |B_bad|` via the bijection `μ : A_good ↔ B_good`.
  let A : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun u => 3 ≤ u.val ∧ u.val < 3 + k
  let B : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun v => 3 + k ≤ v.val
  have hAcard : A.card = k := by
    let f : Fin k → Fin (2 * k + 3) := fun j => ⟨3 + j.val, by omega⟩
    have himg : Finset.univ.image f = A := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, A, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; dsimp [f]; omega
      · rintro ⟨h1, h2⟩; exact ⟨⟨u.val - 3, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega))]
    simp
  have hBcard : B.card = k := by
    let f : Fin k → Fin (2 * k + 3) := fun j => ⟨3 + k + j.val, by omega⟩
    have himg : Finset.univ.image f = B := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, B, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; dsimp [f]; omega
      · intro h1; have := u.isLt; exact ⟨⟨u.val - (3 + k), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega))]
    simp
  let A_good := A.filter fun u => μ.val u ∈ B
  let A_bad := A.filter fun u => μ.val u ∉ B
  let B_good := B.filter fun v => μ.val v ∈ A
  let B_bad := B.filter fun v => μ.val v ∉ A
  have hgood_eq : A_good.card = B_good.card := by
    have himg : A_good.image μ.val = B_good := by
      ext v; simp only [Finset.mem_image, A_good, B_good, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨huA, hmuB⟩, rfl⟩; exact ⟨hmuB, by rw [hinv]; exact huA⟩
      · rintro ⟨hvB, hmvA⟩; exact ⟨μ.val v, ⟨hmvA, by rw [hinv]; exact hvB⟩, hinv v⟩
    rw [← himg, Finset.card_image_of_injective _ (Function.Involutive.injective hinv)]
  have hbad_eq : A_bad.card = B_bad.card := by
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := A) (p := fun u => μ.val u ∈ B)
    have h2 := Finset.filter_card_add_filter_neg_card_eq_card (s := B) (p := fun v => μ.val v ∈ A)
    change A_good.card + A_bad.card = A.card at h1
    change B_good.card + B_bad.card = B.card at h2
    omega
  -- Helper rank formulas for `A` and `B`.
  have hrk_AB : ∀ u ∈ A, ∀ v ∈ B,
      p.partnerRank u v = 1 + cycDist k (u.val - 3) (v.val - (3 + k)) ∧
      p.partnerRank v u = 1 + cycDist k (v.val - (3 + k)) (u.val - 3) := by
    intro u hu v hv
    have huA := (Finset.mem_filter.mp hu).2
    have hvB := (Finset.mem_filter.mp hv).2
    have huv : u ≠ v := fun h => by have := congrArg Fin.val h; omega
    constructor
    · rw [bipartiteChen_partnerRank hk]; unfold bipartiteChenRank0
      rw [if_neg huv, if_neg (by omega), if_pos huA.2, if_pos hvB]; omega
    · rw [bipartiteChen_partnerRank hk]; unfold bipartiteChenRank0
      rw [if_neg huv.symm, if_neg (by omega), if_neg (by omega), if_pos huA]; omega
  have hrk_A_out : ∀ u ∈ A, ∀ z : Fin (2 * k + 3), (z.val < 3 ∨ z = u) →
      2 * k ≤ p.partnerRank u z := by
    intro u hu z hz
    have huA := (Finset.mem_filter.mp hu).2
    rw [bipartiteChen_partnerRank hk]; unfold bipartiteChenRank0
    rcases hz with hz3 | rfl
    · have huz : u ≠ z := fun h => by have := congrArg Fin.val h; omega
      rw [if_neg huz, if_neg (by omega), if_pos huA.2, if_neg (by omega), if_neg (by omega)]; omega
    · rw [if_pos rfl]; omega
  have hrk_B_out : ∀ v ∈ B, ∀ z : Fin (2 * k + 3), (z.val < 3 ∨ z = v) →
      2 * k ≤ p.partnerRank v z := by
    intro v hv z hz
    have hvB := (Finset.mem_filter.mp hv).2
    rw [bipartiteChen_partnerRank hk]; unfold bipartiteChenRank0
    rcases hz with hz3 | rfl
    · have hvz : v ≠ z := fun h => by have := congrArg Fin.val h; omega
      rw [if_neg hvz, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
    · rw [if_pos rfl]; omega
  -- Step 3: Split on whether the escaping vertex `μ.val w` lies in `A` or in `B`.
  obtain ⟨w, hw3, hmw3⟩ := hex_escape
  let m := μ.val w
  have hmm : μ.val m = w := hinv w
  by_cases hmA : m.val < 3 + k
  · -- Case A: `m ∈ A` with `μ.val m = w ∈ W` (`partnerRank m (μ m) ≥ 2k`).
    have hm_in_A : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmw3, hmA⟩
    have hm_bad : m ∈ A_bad := Finset.mem_filter.mpr ⟨hm_in_A, fun h => by
      have := (Finset.mem_filter.mp h).2; rw [hmm] at this; omega⟩
    have hBbad_pos : 0 < B_bad.card := by
      rw [← hbad_eq]; exact Finset.card_pos.mpr ⟨m, hm_bad⟩
    obtain ⟨b, hb_bad⟩ := Finset.card_pos.mp hBbad_pos
    have hbB : b ∈ B := (Finset.mem_filter.mp hb_bad).1
    have hmb_notA : μ.val b ∉ A := (Finset.mem_filter.mp hb_bad).2
    have hm_imp : ∀ z ∈ B, p.partnerRank m z + k ≤ p.partnerRank m (μ.val m) := by
      intro z hzB
      have h1 := (hrk_AB m hm_in_A z hzB).1
      have h2 := cycDist_lt (k := k) (a := m.val - 3) (b := z.val - (3 + k)) (by omega) (by have := z.isLt; omega)
      have h3 := hrk_A_out m hm_in_A (μ.val m) (Or.inl (by rw [hmm]; exact hw3))
      omega
    have hmb_val := (μ.val b).isLt
    by_cases hmb_out : (μ.val b).val < 3 ∨ μ.val b = b
    · have hmb_ge := hrk_B_out b hbB (μ.val b) hmb_out
      have hba := (hrk_AB m hm_in_A b hbB).2
      have hba_lt := cycDist_lt (k := k) (a := b.val - (3 + k)) (b := m.val - 3) (by have := b.isLt; omega) (by omega)
      have hmb_ne : m ≠ b := fun h => by have := congrArg Fin.val h; have := (Finset.mem_filter.mp hbB).2; omega
      exact hno_blk m b hmb_ne (hm_imp b hbB) (by omega)
    · push_neg at hmb_out
      let b' := μ.val b
      have hb'B : b' ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        exact hmb_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
      have hbb' : b ≠ b' := hmb_out.2.symm
      have hmb_ne : m ≠ b := fun h => by have := congrArg Fin.val h; have := (Finset.mem_filter.mp hbB).2; omega
      have hmb'_ne : m ≠ b' := fun h => by have := congrArg Fin.val h; have := (Finset.mem_filter.mp hb'B).2; omega
      have hnot_b : p.partnerRank b (μ.val b) < p.partnerRank b m + k := by
        by_contra hge; exact hno_blk m b hmb_ne (hm_imp b hbB) (by omega)
      have hnot_b' : p.partnerRank b' (μ.val b') < p.partnerRank b' m + k := by
        by_contra hge; exact hno_blk m b' hmb'_ne (hm_imp b' hb'B) (by omega)
      have hrk_bb' : p.partnerRank b b' = k + cycDist k (b.val - (3 + k)) (b'.val - (3 + k)) := by
        have hb3 := (Finset.mem_filter.mp hbB).2; have hb'3 := (Finset.mem_filter.mp hb'B).2
        rw [bipartiteChen_partnerRank hk]; unfold bipartiteChenRank0
        rw [if_neg hbb', if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hb'3]; omega
      have hrk_b'b : p.partnerRank b' b = k + cycDist k (b'.val - (3 + k)) (b.val - (3 + k)) := by
        have hb3 := (Finset.mem_filter.mp hbB).2; have hb'3 := (Finset.mem_filter.mp hb'B).2
        rw [bipartiteChen_partnerRank hk]; unfold bipartiteChenRank0
        rw [if_neg hbb'.symm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hb3]; omega
      have h1 : cycDist k (b.val - (3 + k)) (b'.val - (3 + k)) ≤ cycDist k (b.val - (3 + k)) (m.val - 3) := by
        have hba := (hrk_AB m hm_in_A b hbB).2
        change p.partnerRank b b' < p.partnerRank b m + k at hnot_b
        omega
      have h2 : cycDist k (b'.val - (3 + k)) (b.val - (3 + k)) ≤ cycDist k (b'.val - (3 + k)) (m.val - 3) := by
        have hb'a := (hrk_AB m hm_in_A b' hb'B).2
        have hmub' : μ.val b' = b := hinv b
        rw [hmub'] at hnot_b'
        omega
      have hb3 := (Finset.mem_filter.mp hbB).2; have hb'3 := (Finset.mem_filter.mp hb'B).2
      exact cycDist_triangle_contra (k := k)
        (j := b.val - (3 + k)) (j' := b'.val - (3 + k)) (i₀ := m.val - 3)
        (by have := b.isLt; omega) (by have := b'.isLt; omega) (by omega)
        (fun h => hbb' (Fin.ext (by omega))) h1 h2
  · -- Case B: `m ∈ B` with `μ.val m = w ∈ W` (`partnerRank m (μ m) ≥ 2k`).
    have hm_in_B : m ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hm_bad : m ∈ B_bad := Finset.mem_filter.mpr ⟨hm_in_B, fun h => by
      have := (Finset.mem_filter.mp h).2; rw [hmm] at this; omega⟩
    have hAbad_pos : 0 < A_bad.card := by
      rw [hbad_eq]; exact Finset.card_pos.mpr ⟨m, hm_bad⟩
    obtain ⟨a, ha_bad⟩ := Finset.card_pos.mp hAbad_pos
    have haA : a ∈ A := (Finset.mem_filter.mp ha_bad).1
    have hma_notB : μ.val a ∉ B := (Finset.mem_filter.mp ha_bad).2
    have hm_imp : ∀ z ∈ A, p.partnerRank m z + k ≤ p.partnerRank m (μ.val m) := by
      intro z hzA
      have h1 := (hrk_AB z hzA m hm_in_B).2
      have h2 := cycDist_lt (k := k) (a := m.val - (3 + k)) (b := z.val - 3) (by have := m.isLt; omega) (by have := (Finset.mem_filter.mp hzA).2; omega)
      have h3 := hrk_B_out m hm_in_B (μ.val m) (Or.inl (by rw [hmm]; exact hw3))
      omega
    by_cases hma_out : (μ.val a).val < 3 ∨ μ.val a = a
    · have hma_ge := hrk_A_out a haA (μ.val a) hma_out
      have hab := (hrk_AB a haA m hm_in_B).1
      have hab_lt := cycDist_lt (k := k) (a := a.val - 3) (b := m.val - (3 + k)) (by have := (Finset.mem_filter.mp haA).2; omega) (by have := m.isLt; omega)
      have hma_ne : m ≠ a := fun h => by have := congrArg Fin.val h; have := (Finset.mem_filter.mp haA).2; omega
      exact hno_blk m a hma_ne (hm_imp a haA) (by omega)
    · push_neg at hma_out
      let a' := μ.val a
      have ha'A : a' ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
        by_contra hge
        exact hma_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have haa' : a ≠ a' := hma_out.2.symm
      have hma_ne : m ≠ a := fun h => by have := congrArg Fin.val h; have := (Finset.mem_filter.mp haA).2; omega
      have hma'_ne : m ≠ a' := fun h => by have := congrArg Fin.val h; have := (Finset.mem_filter.mp ha'A).2; omega
      have hnot_a : p.partnerRank a (μ.val a) < p.partnerRank a m + k := by
        by_contra hge; exact hno_blk m a hma_ne (hm_imp a haA) (by omega)
      have hnot_a' : p.partnerRank a' (μ.val a') < p.partnerRank a' m + k := by
        by_contra hge; exact hno_blk m a' hma'_ne (hm_imp a' ha'A) (by omega)
      have ha_bd := (Finset.mem_filter.mp haA).2; have ha'_bd := (Finset.mem_filter.mp ha'A).2
      have hrk_aa' : p.partnerRank a a' = k + cycDist k (a.val - 3) (a'.val - 3) := by
        rw [bipartiteChen_partnerRank hk]; unfold bipartiteChenRank0
        rw [if_neg haa', if_neg (by omega), if_pos ha_bd.2, if_neg (by omega), if_pos ha'_bd.1]; omega
      have hrk_a'a : p.partnerRank a' a = k + cycDist k (a'.val - 3) (a.val - 3) := by
        rw [bipartiteChen_partnerRank hk]; unfold bipartiteChenRank0
        rw [if_neg haa'.symm, if_neg (by omega), if_pos ha'_bd.2, if_neg (by omega), if_pos ha_bd.1]; omega
      have h1 : cycDist k (a.val - 3) (a'.val - 3) ≤ cycDist k (a.val - 3) (m.val - (3 + k)) := by
        have hab := (hrk_AB a haA m hm_in_B).1
        change p.partnerRank a a' < p.partnerRank a m + k at hnot_a
        omega
      have h2 : cycDist k (a'.val - 3) (a.val - 3) ≤ cycDist k (a'.val - 3) (m.val - (3 + k)) := by
        have ha'b := (hrk_AB a' ha'A m hm_in_B).1
        have hmua' : μ.val a' = a := hinv a
        rw [hmua'] at hnot_a'
        omega
      exact cycDist_triangle_contra (k := k)
        (j := a.val - 3) (j' := a'.val - 3) (i₀ := m.val - (3 + k))
        (by omega) (by omega) (by have := m.isLt; omega)
        (fun h => haa' (Fin.ext (by omega))) h1 h2

/-- Transport `IsCompleteBipartiteKK` across a graph isomorphism. -/
private lemma isCompleteBipartiteKK_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) (hH : IsCompleteBipartiteKK H k) : IsCompleteBipartiteKK G k := by
  rcases hH with ⟨A, B, hdisj, hAcard, hBcard, hiff⟩
  refine ⟨A.map e.symm.toEquiv.toEmbedding, B.map e.symm.toEquiv.toEmbedding, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro u huA huB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp huA
    obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp huB
    have hab : b = a := e.symm.injective heq
    exact Finset.disjoint_left.mp hdisj ha (hab ▸ hb)
  · rw [Finset.card_map, hAcard]
  · rw [Finset.card_map, hBcard]
  · intro u v
    rw [← e.map_rel_iff, hiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨Finset.mem_map.mpr ⟨e u, h1, e.symm_apply_apply u⟩,
          Finset.mem_map.mpr ⟨e v, h2, e.symm_apply_apply v⟩⟩
      · right; exact ⟨Finset.mem_map.mpr ⟨e u, h1, e.symm_apply_apply u⟩,
          Finset.mem_map.mpr ⟨e v, h2, e.symm_apply_apply v⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · obtain ⟨a, ha, hau⟩ := Finset.mem_map.mp h1
        obtain ⟨b, hb, hbv⟩ := Finset.mem_map.mp h2
        change e.symm a = u at hau; change e.symm b = v at hbv
        left; exact ⟨by have := congrArg e hau; rw [e.apply_symm_apply] at this; exact this ▸ ha,
          by have := congrArg e hbv; rw [e.apply_symm_apply] at this; exact this ▸ hb⟩
      · obtain ⟨a, ha, hau⟩ := Finset.mem_map.mp h1
        obtain ⟨b, hb, hbv⟩ := Finset.mem_map.mp h2
        change e.symm a = u at hau; change e.symm b = v at hbv
        right; exact ⟨by have := congrArg e hau; rw [e.apply_symm_apply] at this; exact this ▸ ha,
          by have := congrArg e hbv; rw [e.apply_symm_apply] at this; exact this ▸ hb⟩

/-- **Exact Extremal Uniqueness Dichotomy (`k ≥ 6`, `t = 1` on `K_{2k + 3}`).**
For every `k ≥ 6` and every `k`-regular simple graph `G` on `2k` vertices, `G` is isomorphic to
the induced mutual top-`k` subgraph `G_k[M]` on a `2k`-vertex subset `M` of SOME NO-instance
complete profile on `K_{2k + 3}` **if and only if** `G ≅ K_{k, k}`. -/
theorem kRegular_t1_uniqueness_dichotomy {k : ℕ} (hk : 6 ≤ k)
    (G : SimpleGraph (Fin (2 * k))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * k), (Finset.univ.filter (G.Adj v)).card = k) :
    (∃ (p : CompleteProfile (2 * k + 3)) (M : Finset (Fin (2 * k + 3))),
      M.card = 2 * k ∧
      Nonempty (G ≃g mutualTopKOn p k M) ∧
      ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ) ↔
    IsCompleteBipartiteKK G k := by
  classical
  constructor
  · rintro ⟨p, M, hMcard, ⟨e⟩, hno⟩
    have hregM : ∀ u : {x : Fin (2 * k + 3) // x ∈ M},
        (Finset.univ.filter ((mutualTopKOn p k M).Adj u)).card = k := by
      intro u
      have himg : (Finset.univ.filter (G.Adj (e.symm u))).map e.toEquiv.toEmbedding =
          Finset.univ.filter ((mutualTopKOn p k M).Adj u) := by
        ext w; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have := (e.map_rel_iff (a := e.symm u) (b := z)).mpr hz
          rwa [e.apply_symm_apply] at this
        · intro hw
          refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
          have := (e.map_rel_iff (a := e.symm u) (b := e.symm w)).mp
          rw [e.apply_symm_apply, e.apply_symm_apply] at this
          exact this hw
      rw [← himg, Finset.card_map, hreg (e.symm u)]
    have hKkkM : IsCompleteBipartiteKK (mutualTopKOn p k M) k := by
      by_contra hnot
      exact hno (exists_isKStable_of_kRegular_not_completeBipartite hk p M hMcard hregM hnot)
    exact isCompleteBipartiteKK_of_iso e hKkkM
  · rintro ⟨A, B, hdisj, hAcard, hBcard, hiff⟩
    have hk1 : 1 ≤ k := by omega
    let p := bipartiteChenProfile k hk1
    let M := bipartiteChenCore k
    obtain ⟨hMcard, _, ⟨A', B', hdisj', hA'card, hB'card, hiff'⟩⟩ := bipartiteChenProfile_kRegular_Kkk hk1
    have hunion : A ∪ B = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard, Fintype.card_fin]; omega)
    have hunion' : A' ∪ B' = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj', hA'card, hB'card, Fintype.card_coe, hMcard]; omega)
    let eA : {x // x ∈ A} ≃ {y // y ∈ A'} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA'card])).symm
    let eB : {x // x ∈ B} ≃ {y // y ∈ B'} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB'card])).symm
    have hmem_or : ∀ x : Fin (2 * k), x ∈ A ∨ x ∈ B := fun x =>
      Finset.mem_union.mp (by rw [hunion]; exact Finset.mem_univ x)
    have hmem_or' : ∀ y : {x : Fin (2 * k + 3) // x ∈ M}, y ∈ A' ∨ y ∈ B' := fun y =>
      Finset.mem_union.mp (by rw [hunion']; exact Finset.mem_univ y)
    let toFun : Fin (2 * k) → {x : Fin (2 * k + 3) // x ∈ M} := fun x =>
      if hx : x ∈ A then (eA ⟨x, hx⟩).val
      else (eB ⟨x, (hmem_or x).resolve_left hx⟩).val
    let invFun : {x : Fin (2 * k + 3) // x ∈ M} → Fin (2 * k) := fun y =>
      if hy : y ∈ A' then (eA.symm ⟨y, hy⟩).val
      else (eB.symm ⟨y, (hmem_or' y).resolve_left hy⟩).val
    have hleft : Function.LeftInverse invFun toFun := by
      intro x
      by_cases hx : x ∈ A
      · have h1 : (eA ⟨x, hx⟩).val ∈ A' := (eA ⟨x, hx⟩).2
        simp only [toFun, dif_pos hx, invFun, dif_pos h1, Subtype.coe_eta, Equiv.symm_apply_apply]
      · have h1 : (eB ⟨x, (hmem_or x).resolve_left hx⟩).val ∈ B' := (eB _).2
        have hnotA' : (eB ⟨x, (hmem_or x).resolve_left hx⟩).val ∉ A' :=
          Finset.disjoint_right.mp hdisj' h1
        simp only [toFun, dif_neg hx, invFun, dif_neg hnotA', Subtype.coe_eta, Equiv.symm_apply_apply]
    have hright : Function.RightInverse invFun toFun := by
      intro y
      by_cases hy : y ∈ A'
      · have h1 : (eA.symm ⟨y, hy⟩).val ∈ A := (eA.symm ⟨y, hy⟩).2
        simp only [invFun, dif_pos hy, toFun, dif_pos h1, Subtype.coe_eta, Equiv.apply_symm_apply]
      · have h1 : (eB.symm ⟨y, (hmem_or' y).resolve_left hy⟩).val ∈ B := (eB.symm _).2
        have hnotA : (eB.symm ⟨y, (hmem_or' y).resolve_left hy⟩).val ∉ A :=
          Finset.disjoint_right.mp hdisj h1
        simp only [invFun, dif_neg hy, toFun, dif_neg hnotA, Subtype.coe_eta, Equiv.apply_symm_apply]
    have hto_A : ∀ x, toFun x ∈ A' ↔ x ∈ A := by
      intro x
      by_cases hx : x ∈ A
      · simp only [toFun, dif_pos hx, hx, iff_true]; exact (eA ⟨x, hx⟩).2
      · simp only [toFun, dif_neg hx, hx, iff_false]
        exact Finset.disjoint_right.mp hdisj' (eB ⟨x, (hmem_or x).resolve_left hx⟩).2
    have hto_B : ∀ x, toFun x ∈ B' ↔ x ∈ B := by
      intro x
      by_cases hx : x ∈ A
      · have hnotB : x ∉ B := Finset.disjoint_left.mp hdisj hx
        simp only [toFun, dif_pos hx, hnotB, iff_false]
        exact Finset.disjoint_left.mp hdisj' (eA ⟨x, hx⟩).2
      · have hxB : x ∈ B := (hmem_or x).resolve_left hx
        simp only [toFun, dif_neg hx, hxB, iff_true]; exact (eB ⟨x, hxB⟩).2
    let iso : G ≃g mutualTopKOn p k M :=
      { toEquiv := ⟨toFun, invFun, hleft, hright⟩
        map_rel_iff' := fun {u v} => by
          change (mutualTopKOn p k M).Adj (toFun u) (toFun v) ↔ G.Adj u v
          rw [hiff', hiff, hto_A u, hto_B v, hto_B u, hto_A v] }
    exact ⟨p, M, hMcard, ⟨iso⟩, bipartiteChenProfile_no_isKStable hk1⟩
end Roommates.Complexity.FixedWindowExtremal
