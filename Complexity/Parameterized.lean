import RoommatesGraph.VertexCoverGeneral
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Parameterized Complexity of `k`-Stable Matchings: Quadratic Vertex-Cover Active Core & Planar Pad-Method Limit

This file proves two structural theorems for `k`-stable matchings on arbitrary finite simple graphs:

1. **Quadratic vertex-cover active core (`vc_always_yes_of_le_k`, `vcCore`, `card_vcCore_le`,
   `exists_isKStable_iff_vcCore`)**:
   Given ANY finite simple graph `G`, strict preference profile `p`, `k ≥ 1`, and vertex cover
   `S : Finset α` (`τ = S.card`), define `vcCore G p k S ⊆ V \ S` as the union over all `s ∈ S` of:
   * the top `τ` neighbors of `s` in `V \ S` (in `s`'s preference order);
   * the top `τ + 1` `k`-eager neighbors of `s` in `V \ S` (those `u ∈ N_G(s) \ S` with
     `p.rank u s + k ≤ G.degree u + 1`).
   Then:
   * `|vcCore G p k S| ≤ 2 * τ ^ 2 + τ` (`card_vcCore_le`), so `|S ∪ vcCore| ≤ 2 * τ ^ 2 + 2 * τ`
     (note: `τ` in `eagerOut` is already sufficient, giving `2 * τ ^ 2`; `τ + 1` is kept here for
     simplicity);
   * `(G, p)` admits a `k`-stable matching **iff** there exists an acceptable matching `μ` supported
     entirely on `C = S ∪ vcCore G p k S` (`∀ x ∉ C, μ.1 x = x`) with no `k`-blocking pair inside
     `C`, evaluated using the original graph `G` and original preference ranks `p.rank`
     (`exists_isKStable_iff_vcCore`).
   This is a search-space / active-core equivalence rather than a standalone induced-subgraph
   problem kernel: deleting `V \ C` and recompressing each vertex's preference list to `1..deg_{G[C]}`
   fails for `k ≥ 2` because removing non-core spacer vertices can shrink rank gaps below `k`.
   For `k = 1`, top-neighbor marking of `V \ S` per cover vertex mirrors Adil, Gupta, Roy,
   Saurabh, & Zehavi (*Theoretical Computer Science* 723:1–10, 2018), who gave an `O(ℓ^2)` problem
   kernel for Max-SRTI parameterized by maximum matching size `ℓ`. Combined with
   `vc_always_yes_of_le_k` (`τ ≤ k ⇒` always YES, a corollary of
   `RoommatesGraph.VertexCoverGeneral`), external vertex-cover computation, polynomial-time
   construction of `C`, and finite search over matchings supported on `C` (not formalized in Lean,
   since `topOf`/`vcCore` are `noncomputable`), this places `k-STABLE` in FPT parameterized by
   `τ(G)` alone (independent of `k` and `Δ(G)`).

2. **Average-degree limit for `High/Low`-counting pad banks (`padBank_sum_deg_ge`)**:
   Any finite simple graph `G` on `α` equipped with a fixed-point-free mate involution `mate`
   (edge `{u, mate u}` at rank `1` for every `u`) and a profile where `deg_G(u) ≥ k` and every
   non-mate neighbor `v` of `u` at rank `≤ k` satisfies `rank v u ≥ k + 1` must satisfy
   `(2 * k - 1) * |α| ≤ ∑ u, deg_G(u)`. For `k ≥ 4`, `2 * k - 1 ≥ 7 > 6`, which together with
   external Euler's formula (`∑ deg(u) = 2|E| ≤ 6|V| - 12`, not formalized in Lean) rules out
   every such pad bank on planar graphs. (This is a limit of the `High/Low`-counting pad-bank
   method, not a complexity lower bound on planar `k-STABLE` itself.)
-/


namespace Roommates.Complexity.Parameterized
open Roommates

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Section 1: Always-YES Region (`τ(G) ≤ k`) and Quadratic Core `vcCore` -/

/-- Whenever `G` has a vertex cover `S` of size `|S| ≤ k` (`k ≥ 1`), EVERY strict profile on `G`
admits a `k`-stable matching (direct corollary of `RoommatesGraph.VertexCoverGeneral`). -/
theorem vc_always_yes_of_le_k {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (hcard : S.card ≤ k) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  have hb : GraphBound G k := by
    refine graphBound_of_vertexCover_internal_deg hk S hI fun u hu => ?_
    have hsub : (G.neighborFinset u).filter (fun v => v ∈ S) ⊆ S.erase u := by
      intro v hv
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hv.1).symm, hv.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at hle
    omega
  exact hb p

/-- `u ∉ S` is `k`-eager for `s ∈ S` if `s ~ u` and unmatched `u` prefers `s` by at least `k`. -/
def IsEager {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (k : ℕ)
    (S : Finset α) (s u : α) : Prop :=
  u ∉ S ∧ G.Adj s u ∧ p.rank u s + k ≤ G.degree u + 1

/-- Top `m` elements of a subset `A ⊆ N_G(s)` under `s`'s strict rank `p.rank s ·`. -/
noncomputable def topOf {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (s : α)
    (A : Finset α) (m : ℕ) : Finset α := by
  classical
  exact A.filter fun u => (A.filter fun w => p.rank s w < p.rank s u).card < m

private theorem card_topOf_le {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (s : α)
    (A : Finset α) (hA : ∀ u ∈ A, G.Adj s u) (m : ℕ) :
    (topOf p s A m).card ≤ m := by
  classical
  set T := topOf p s A m
  by_contra hgt
  push_neg at hgt
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_max_image T (fun u => p.rank s u) hne
  have hu₀_mem : u₀ ∈ A ∧ (A.filter fun w => p.rank s w < p.rank s u₀).card < m := by
    simpa [T, topOf, Finset.mem_filter] using hu₀
  have hsub : T.erase u₀ ⊆ A.filter fun w => p.rank s w < p.rank s u₀ := by
    intro w hw
    rw [Finset.mem_erase] at hw
    have hwA : w ∈ A := (Finset.mem_filter.mp hw.2).1
    have hle : p.rank s w ≤ p.rank s u₀ := hmax w hw.2
    have hne_rk : p.rank s w ≠ p.rank s u₀ := fun heq =>
      hw.1 (p.rank_inj s w u₀ (hA w hwA) (hA u₀ hu₀_mem.1) heq)
    exact Finset.mem_filter.mpr ⟨hwA, lt_of_le_of_ne hle hne_rk⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu₀] at hc
  omega

/-- If `u ∈ A \ topOf p s A m`, then `topOf p s A m` has cardinality exactly `m` and every
element `w ∈ topOf p s A m` satisfies `p.rank s w < p.rank s u`. -/
private theorem topOf_of_not_mem {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (s : α) (A : Finset α) (hA : ∀ w ∈ A, G.Adj s w) (m : ℕ) {u : α}
    (huA : u ∈ A) (huNot : u ∉ topOf p s A m) :
    (topOf p s A m).card = m ∧ ∀ w ∈ topOf p s A m, p.rank s w < p.rank s u := by
  classical
  have hge_m : m ≤ (A.filter fun w => p.rank s w < p.rank s u).card := by
    simp only [topOf, Finset.mem_filter] at huNot
    push_neg at huNot
    exact huNot huA
  have hlt_all : ∀ w ∈ topOf p s A m, p.rank s w < p.rank s u := by
    intro w hw
    simp only [topOf, Finset.mem_filter] at hw
    by_contra hnotlt
    push_neg at hnotlt
    have hsub : (A.filter fun z => p.rank s z < p.rank s u) ⊆
        (A.filter fun z => p.rank s z < p.rank s w) := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 hnotlt⟩
    have hc := Finset.card_le_card hsub
    omega
  have hcard_eq : (topOf p s A m).card = m := by
    have hle := card_topOf_le p s A hA m
    by_contra hne
    have hlt : (topOf p s A m).card < m := lt_of_le_of_ne hle hne
    let B := A.filter fun w => w ∉ topOf p s A m
    have hBne : B.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨huA, huNot⟩⟩
    obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image B (fun w => p.rank s w) hBne
    have hv₀A : v₀ ∈ A := (Finset.mem_filter.mp hv₀).1
    have hv₀not : v₀ ∉ topOf p s A m := (Finset.mem_filter.mp hv₀).2
    have hsub : (A.filter fun w => p.rank s w < p.rank s v₀) ⊆ topOf p s A m := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      by_contra hw_not
      have hwB : w ∈ B := Finset.mem_filter.mpr ⟨hw.1, hw_not⟩
      have := hmin w hwB
      omega
    have hcard_lt : (A.filter fun w => p.rank s w < p.rank s v₀).card < m :=
      lt_of_le_of_lt (Finset.card_le_card hsub) hlt
    exact hv₀not (Finset.mem_filter.mpr ⟨hv₀A, hcard_lt⟩)
  exact ⟨hcard_eq, hlt_all⟩

/-- All neighbors of `s` outside `S`. -/
noncomputable def nbrsOut {G : SimpleGraph α} [DecidableRel G.Adj] (S : Finset α) (s : α) : Finset α :=
  Finset.univ.filter fun u => u ∉ S ∧ G.Adj s u

/-- All `k`-eager neighbors of `s` outside `S`. -/
noncomputable def eagerOut {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (k : ℕ) (S : Finset α) (s : α) : Finset α := by
  classical
  exact Finset.univ.filter fun u => IsEager p k S s u

/-- The quadratic vertex-cover core `vcCore G p k S ⊆ V \ S`:
for every `s ∈ S`, the top `|S|` neighbors of `s` outside `S` together with the top `|S| + 1`
`k`-eager neighbors of `s` outside `S`. -/
noncomputable def vcCore (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : ℕ) (S : Finset α) : Finset α := by
  classical
  exact S.biUnion fun s =>
    topOf p s (nbrsOut (G := G) S s) S.card ∪
    topOf p s (eagerOut p k S s) (S.card + 1)

theorem vcCore_disjoint_S (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : ℕ) (S : Finset α) {u : α} (hu : u ∈ vcCore G p k S) : u ∉ S := by
  classical
  simp only [vcCore, Finset.mem_biUnion, Finset.mem_union, topOf, Finset.mem_filter,
    nbrsOut, eagerOut, IsEager, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨_, _, ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _, _⟩, _⟩⟩ <;> exact h

/-- Exact quadratic cardinality bound: `|vcCore G p k S| ≤ 2 * τ ^ 2 + τ`. -/
theorem card_vcCore_le (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : ℕ) (S : Finset α) :
    (vcCore G p k S).card ≤ 2 * S.card ^ 2 + S.card := by
  classical
  calc (vcCore G p k S).card
      ≤ ∑ s ∈ S, (topOf p s (nbrsOut (G := G) S s) S.card ∪
          topOf p s (eagerOut p k S s) (S.card + 1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ S, (2 * S.card + 1) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h1 : (topOf p s (nbrsOut (G := G) S s) S.card).card ≤ S.card :=
          card_topOf_le p s _ (fun u hu => (Finset.mem_filter.mp hu).2.2) S.card
        have h2 : (topOf p s (eagerOut p k S s) (S.card + 1)).card ≤ S.card + 1 :=
          card_topOf_le p s _ (fun u hu => (Finset.mem_filter.mp hu).2.2.1) (S.card + 1)
        have hu := Finset.card_union_le
          (topOf p s (nbrsOut (G := G) S s) S.card)
          (topOf p s (eagerOut p k S s) (S.card + 1))
        omega
    _ = S.card * (2 * S.card + 1) := by simp
    _ = 2 * S.card ^ 2 + S.card := by ring

omit [Fintype α] in
/-- Helper: in any acceptable matching `μ` on a graph with vertex cover `S`, any subset
`T ⊆ V \ S` of size strictly larger than `B.card` (where `B ⊆ S` contains every `s ∈ S`
that matches into `T`) must contain an unmatched vertex `w ∈ T` (`μ.1 w = w`). -/
private theorem exists_unmatched_in_indep
    (μ : Matching α) (T B : Finset α)
    (hB : ∀ w ∈ T, μ.1 w ≠ w → μ.1 w ∈ B)
    (hcard : B.card < T.card) :
    ∃ w ∈ T, μ.1 w = w := by
  by_contra hno
  push_neg at hno
  have hsub : T.image (fun w => μ.1 w) ⊆ B := by
    intro s hs
    obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp hs
    exact hB w hwT (hno w hwT)
  have hinj : Set.InjOn (fun w => μ.1 w) (T : Set α) := fun a _ b _ h => μ.1.injective h
  have hle : T.card ≤ B.card := by
    calc T.card = (T.image (fun w => μ.1 w)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ B.card := Finset.card_le_card hsub
  omega

omit [Fintype α] in
/-- Helper: every matched vertex `w ∉ S` must be matched into `S`. -/
private theorem matched_out_mem_S {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (μ : Matching α) (hacc : ∀ x, μ.1 x = x ∨ G.Adj x (μ.1 x))
    {w : α} (hw : w ∉ S) (hne : μ.1 w ≠ w) : μ.1 w ∈ S := by
  rcases hacc w with hfix | hadj
  · exact absurd hfix hne
  · by_contra hnot
    exact hI w hw (μ.1 w) hnot hadj

/-- **Quadratic Vertex-Cover Active-Core Equivalence (`exists_isKStable_iff_vcCore`)**:
Let `C = S ∪ vcCore G p k S` (`|C| ≤ 2 * |S| ^ 2 + 2 * |S|`). Then `(G, p)` admits a
`k`-stable matching if and only if there exists an acceptable matching `μ` supported entirely on
`C` (`∀ x ∉ C, μ.1 x = x`) with no `k`-blocking pair inside `C` (retaining original ranks from
`(G, p)` rather than recompressing lists on `G[C]`). -/

theorem exists_isKStable_iff_vcCore {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) :
    let C := S ∪ vcCore G p k S
    (∃ μ : Matching α, IsKStable G p.rank k μ) ↔
    (∃ μ : Matching α,
      (∀ x, x ∉ C → μ.1 x = x) ∧
      (∀ x, μ.1 x = x ∨ G.Adj x (μ.1 x)) ∧
      (∀ i ∈ C, ∀ j ∈ C, ¬ IsKBlockingPair G p.rank k μ i j)) := by
  classical
  intro C
  constructor
  · -- Forward: iteratively reroute any `s ∈ S` matched outside `C` into an unmatched `w* ∈ topOf`.
    rintro ⟨μ₀, hstab₀⟩
    suffices ∀ n : ℕ, ∀ μ : Matching α, IsKStable G p.rank k μ →
        (S.filter fun s => μ.1 s ∉ C).card ≤ n →
        ∃ ν : Matching α, (∀ x, x ∉ C → ν.1 x = x) ∧ IsKStable G p.rank k ν by
      obtain ⟨ν, hsupp, hstab⟩ := this S.card μ₀ hstab₀ (Finset.card_filter_le _ _)
      exact ⟨ν, hsupp, hstab.1, fun i _ j _ hblk => hstab.2 i j hblk⟩
    intro n
    induction n with
    | zero =>
      intro μ hstab hzero
      have hallS : ∀ s ∈ S, μ.1 s ∈ C := by
        intro s hs
        by_contra hnot
        have hpos : 0 < (S.filter fun s => μ.1 s ∉ C).card :=
          Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hnot⟩⟩
        omega
      refine ⟨μ, fun x hx => ?_, hstab⟩
      by_contra hne
      have hxnotS : x ∉ S := fun hxS => hx (Finset.mem_union_left _ hxS)
      have hmxS : μ.1 x ∈ S := matched_out_mem_S S hI μ hstab.1 hxnotS hne
      have hmxC : μ.1 (μ.1 x) ∈ C := hallS (μ.1 x) hmxS
      rw [μ.2 x] at hmxC
      exact hx hmxC
    | succ n ih =>
      intro μ hstab hle
      by_cases h0 : (S.filter fun s => μ.1 s ∉ C).card = 0
      · exact ih μ hstab (by omega)
      · obtain ⟨s, hs_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        rw [Finset.mem_filter] at hs_mem
        rcases hs_mem with ⟨hsS, hu₀notC⟩
        set u₀ := μ.1 s with hu₀_def
        have hu₀notS : u₀ ∉ S := fun h => hu₀notC (Finset.mem_union_left _ h)
        have hsu₀ : u₀ ≠ s := fun h => hu₀notS (h ▸ hsS)
        have hadj_su₀ : G.Adj s u₀ := by
          rcases hstab.1 s with hfix | hadj
          · exact absurd hfix hsu₀
          · exact hadj
        let T := topOf p s (nbrsOut (G := G) S s) S.card
        have hu₀A : u₀ ∈ nbrsOut (G := G) S s := by
          simp [nbrsOut, hu₀notS, hadj_su₀]
        have hu₀notT : u₀ ∉ T := by
          intro hT
          apply hu₀notC
          refine Finset.mem_union_right _ ?_
          simp only [vcCore, Finset.mem_biUnion]
          exact ⟨s, hsS, Finset.mem_union_left _ hT⟩
        have hT_props := topOf_of_not_mem p s (nbrsOut (G := G) S s)
          (fun w hw => (Finset.mem_filter.mp hw).2.2) S.card hu₀A hu₀notT
        have hTS : ∀ w ∈ T, w ∉ S := fun w hw =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
        have hB_card : (S.erase s).card < T.card := by
          rw [Finset.card_erase_of_mem hsS, hT_props.1]
          have := Finset.card_pos.mpr ⟨s, hsS⟩
          omega
        obtain ⟨w, hwT, hmw⟩ := exists_unmatched_in_indep μ T (S.erase s)
          (fun z hzT hmz => by
            refine Finset.mem_erase.mpr ⟨?_, matched_out_mem_S S hI μ hstab.1 (hTS z hzT) hmz⟩
            intro heq
            have : z = u₀ := by rw [← μ.2 z, heq]
            subst this; exact hu₀notT hzT)
          hB_card
        have hwA : w ∈ nbrsOut (G := G) S s := (Finset.mem_filter.mp hwT).1
        have hwnotS : w ∉ S := (Finset.mem_filter.mp hwA).2.1
        have hadj_sw : G.Adj s w := (Finset.mem_filter.mp hwA).2.2
        have hwC : w ∈ C := by
          refine Finset.mem_union_right _ ?_
          simp only [vcCore, Finset.mem_biUnion]
          exact ⟨s, hsS, Finset.mem_union_left _ hwT⟩
        have hws : w ≠ s := fun h => hwnotS (h ▸ hsS)
        have hwu₀ : w ≠ u₀ := fun h => hu₀notT (h ▸ hwT)
        have hrk_lt : p.rank s w < p.rank s u₀ := hT_props.2 w hwT
        -- Define rerouted matching `μ'` swapping `(s, u₀)` to `(s, w)` and unmatching `u₀`.
        let fn : α → α := fun x =>
          if x = s then w
          else if x = w then s
          else if x = u₀ then u₀
          else μ.1 x
        have hfn_invol : Function.Involutive fn := by
          intro x
          by_cases hxs : x = s
          · subst hxs; simp [fn, hws]
          by_cases hxw : x = w
          · subst hxw; simp [fn, hws]
          by_cases hxu : x = u₀
          · subst hxu; simp [fn, hsu₀, hwu₀.symm]
          · have hmx_s : μ.1 x ≠ s := fun h => hxu (by rw [← μ.2 x, h])
            have hmx_w : μ.1 x ≠ w := fun h => hxw (by rw [← μ.2 x, h, hmw])
            have hmx_u : μ.1 x ≠ u₀ := fun h => hxs (by rw [← μ.2 x, h, hu₀_def, μ.2 s])
            simp [fn, hxs, hxw, hxu, hmx_s, hmx_w, hmx_u, μ.2 x]
        let μ' : Matching α := ⟨⟨fn, fn, hfn_invol, hfn_invol⟩, hfn_invol⟩
        have hμ'_acc : ∀ x, μ'.1 x = x ∨ G.Adj x (μ'.1 x) := by
          intro x
          by_cases hxs : x = s
          · subst hxs; right; simp [μ', fn, hadj_sw]
          by_cases hxw : x = w
          · subst hxw; right; simp [μ', fn, hws, hadj_sw.symm]
          by_cases hxu : x = u₀
          · subst hxu; left; simp [μ', fn, hsu₀, hwu₀.symm]
          · simpa [μ', fn, hxs, hxw, hxu] using hstab.1 x
        have hrank_le : ∀ x, x ≠ u₀ → p.rank x (μ'.1 x) ≤ p.rank x (μ.1 x) := by
          intro x hxu
          by_cases hxs : x = s
          · rw [hxs]
            have hs' : μ'.1 s = w := by simp [μ', fn]
            rw [hs', ← hu₀_def]
            omega
          by_cases hxw : x = w
          · rw [hxw]
            have hw' : μ'.1 w = s := by simp [μ', fn, hws]
            rw [hw', hmw]
            exact le_of_lt (p.rank_lt_self hadj_sw.symm)
          · have : μ'.1 x = μ.1 x := by simp [μ', fn, hxs, hxw, hxu]
            rw [this]
        have hμ'_stab : IsKStable G p.rank k μ' := by
          refine ⟨hμ'_acc, fun i j ⟨hadj, hne, hi, hj⟩ => ?_⟩
          have hno_u₀ : ∀ x y, G.Adj x y → μ'.1 x ≠ y → x = u₀ →
              p.rank x y + k ≤ p.rank x (μ'.1 x) →
              p.rank y x + k ≤ p.rank y (μ'.1 y) → False := by
            intro x y hxy _ hxu hx hy
            subst hxu
            have hyS : y ∈ S := by
              by_contra hynotS; exact hI u₀ hu₀notS y hynotS hxy
            have hy_ne_u₀ : y ≠ u₀ := fun h => hu₀notS (h ▸ hyS)
            have hmu'_u₀ : μ'.1 u₀ = u₀ := by simp [μ', fn, hsu₀, hwu₀.symm]
            rw [hmu'_u₀, p.rank_self u₀] at hx
            have heager : IsEager p k S y u₀ := ⟨hu₀notS, hxy.symm, hx⟩
            have hu₀E : u₀ ∈ eagerOut p k S y := by simp [eagerOut, heager]
            let E := topOf p y (eagerOut p k S y) (S.card + 1)
            have hu₀notE : u₀ ∉ E := by
              intro hE
              apply hu₀notC
              refine Finset.mem_union_right _ ?_
              simp only [vcCore, Finset.mem_biUnion]
              exact ⟨y, hyS, Finset.mem_union_right _ hE⟩
            have hE_props := topOf_of_not_mem p y (eagerOut p k S y)
              (fun z hz => (Finset.mem_filter.mp hz).2.2.1) (S.card + 1) hu₀E hu₀notE
            have hES : ∀ z ∈ E, z ∉ S := fun z hz =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
            obtain ⟨z, hzE, hmz⟩ := exists_unmatched_in_indep μ E S
              (fun z hzE hmz => matched_out_mem_S S hI μ hstab.1 (hES z hzE) hmz)
              (by rw [hE_props.1]; omega)
            have hz_eager : IsEager p k S y z := (Finset.mem_filter.mp (Finset.mem_filter.mp hzE).1).2
            have hyz_lt : p.rank y z < p.rank y u₀ := hE_props.2 z hzE
            have hy_rk_le : p.rank y (μ'.1 y) ≤ p.rank y (μ.1 y) := hrank_le y hy_ne_u₀
            have hne_yz : μ.1 y ≠ z := fun h => by
              have : y = z := by rw [← hmz, ← h, μ.2 y]
              exact hz_eager.1 (this ▸ hyS)
            exact hstab.2 y z ⟨hz_eager.2.1, hne_yz, by omega, by rw [hmz, p.rank_self z]; exact hz_eager.2.2⟩
          by_cases hiu : i = u₀
          · exact hno_u₀ i j hadj hne hiu hi hj
          by_cases hju : j = u₀
          · have hne' : μ'.1 j ≠ i := fun h => hne (by rw [← h, μ'.2 j])
            exact hno_u₀ j i hadj.symm hne' hju hj hi
          · have hri := hrank_le i hiu
            have hrj := hrank_le j hju
            have hne_old : μ.1 i ≠ j := by
              intro h
              have hlt_j : p.rank j (μ.1 j) = p.rank j i := by rw [← h, μ.2 i]
              omega
            exact hstab.2 i j ⟨hadj, hne_old, by omega, by omega⟩
        have hcard_lt : (S.filter fun x => μ'.1 x ∉ C).card ≤ n := by
          have hsub : (S.filter fun x => μ'.1 x ∉ C) ⊆ (S.filter fun x => μ.1 x ∉ C).erase s := by
            intro x hx
            rw [Finset.mem_filter] at hx
            have hxs : x ≠ s := by
              intro h; subst h; exact hx.2 (by simpa [μ', fn] using hwC)
            have hxw : x ≠ w := fun h => hwnotS (h ▸ hx.1)
            have hxu : x ≠ u₀ := fun h => hu₀notS (h ▸ hx.1)
            have hmx : μ'.1 x = μ.1 x := by simp [μ', fn, hxs, hxw, hxu]
            exact Finset.mem_erase.mpr ⟨hxs, Finset.mem_filter.mpr ⟨hx.1, hmx ▸ hx.2⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hsS, hu₀notC⟩)] at hc
          omega
        exact ih μ' hμ'_stab hcard_lt
  · -- Backward: any core-supported matching with no blocking pair in `C` is globally `k`-stable.
    rintro ⟨μ, hsupp, hacc, hnoC⟩
    refine ⟨μ, hacc, fun i j ⟨hadj, hne, hi, hj⟩ => ?_⟩
    by_cases hiC : i ∈ C
    · by_cases hjC : j ∈ C
      · exact hnoC i hiC j hjC ⟨hadj, hne, hi, hj⟩
      · have hjnotS : j ∉ S := fun h => hjC (Finset.mem_union_left _ h)
        have hiS : i ∈ S := by
          by_contra hinotS; exact hI i hinotS j hjnotS hadj
        have hmj : μ.1 j = j := hsupp j hjC
        rw [hmj, p.rank_self j] at hj
        have heager : IsEager p k S i j := ⟨hjnotS, hadj, hj⟩
        have hjE : j ∈ eagerOut p k S i := by simp [eagerOut, heager]
        let E := topOf p i (eagerOut p k S i) (S.card + 1)
        have hjnotE : j ∉ E := by
          intro hE; apply hjC
          refine Finset.mem_union_right _ ?_
          simp only [vcCore, Finset.mem_biUnion]
          exact ⟨i, hiS, Finset.mem_union_right _ hE⟩
        have hE_props := topOf_of_not_mem p i (eagerOut p k S i)
          (fun z hz => (Finset.mem_filter.mp hz).2.2.1) (S.card + 1) hjE hjnotE
        have hES : ∀ z ∈ E, z ∉ S := fun z hz =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
        obtain ⟨z, hzE, hmz⟩ := exists_unmatched_in_indep μ E S
          (fun z hzE hmz => matched_out_mem_S S hI μ hacc (hES z hzE) hmz)
          (by rw [hE_props.1]; omega)
        have hz_eager : IsEager p k S i z := (Finset.mem_filter.mp (Finset.mem_filter.mp hzE).1).2
        have hzC : z ∈ C := by
          refine Finset.mem_union_right _ ?_
          simp only [vcCore, Finset.mem_biUnion]
          exact ⟨i, hiS, Finset.mem_union_right _ hzE⟩
        have hiz_lt : p.rank i z < p.rank i j := hE_props.2 z hzE
        have hne_iz : μ.1 i ≠ z := fun h => by
          have : i = z := by rw [← hmz, ← h, μ.2 i]
          exact hz_eager.1 (this ▸ hiS)
        exact hnoC i hiC z hzC ⟨hz_eager.2.1, hne_iz, by omega, by rw [hmz, p.rank_self z]; exact hz_eager.2.2⟩
    · have hinotS : i ∉ S := fun h => hiC (Finset.mem_union_left _ h)
      have hjS : j ∈ S := by
        by_contra hjnotS; exact hI i hinotS j hjnotS hadj
      have hjC : j ∈ C := Finset.mem_union_left _ hjS
      have hmi : μ.1 i = i := hsupp i hiC
      rw [hmi, p.rank_self i] at hi
      have heager : IsEager p k S j i := ⟨hinotS, hadj.symm, hi⟩
      have hiE : i ∈ eagerOut p k S j := by simp [eagerOut, heager]
      let E := topOf p j (eagerOut p k S j) (S.card + 1)
      have hinotE : i ∉ E := by
        intro hE; apply hiC
        refine Finset.mem_union_right _ ?_
        simp only [vcCore, Finset.mem_biUnion]
        exact ⟨j, hjS, Finset.mem_union_right _ hE⟩
      have hE_props := topOf_of_not_mem p j (eagerOut p k S j)
        (fun z hz => (Finset.mem_filter.mp hz).2.2.1) (S.card + 1) hiE hinotE
      have hES : ∀ z ∈ E, z ∉ S := fun z hz =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
      obtain ⟨z, hzE, hmz⟩ := exists_unmatched_in_indep μ E S
        (fun z hzE hmz => matched_out_mem_S S hI μ hacc (hES z hzE) hmz)
        (by rw [hE_props.1]; omega)
      have hz_eager : IsEager p k S j z := (Finset.mem_filter.mp (Finset.mem_filter.mp hzE).1).2
      have hzC : z ∈ C := by
        refine Finset.mem_union_right _ ?_
        simp only [vcCore, Finset.mem_biUnion]
        exact ⟨j, hjS, Finset.mem_union_right _ hzE⟩
      have hjz_lt : p.rank j z < p.rank j i := hE_props.2 z hzE
      have hne_jz : μ.1 j ≠ z := fun h => by
        have : j = z := by rw [← hmz, ← h, μ.2 j]
        exact hz_eager.1 (this ▸ hjS)
      exact hnoC j hjC z hzC ⟨hz_eager.2.1, hne_jz, by omega, by rw [hmz, p.rank_self z]; exact hz_eager.2.2⟩

/-! ## Section 2: Average-Degree Limit for `High/Low`-Counting Pad Banks (`padBank_sum_deg_ge`) -/

/-- **Average-degree limit for `High/Low`-counting pad banks**:
If a finite simple graph `G` on `α` has a fixed-point-free mate involution `mate` with
`G.Adj u (mate u)`, `p.rank u (mate u) = 1`, `k ≤ G.degree u`, and every non-mate neighbor `v`
with `p.rank u v ≤ k` satisfies `k + 1 ≤ p.rank v u`, then `(2 * k - 1) * |α| ≤ ∑ u, G.degree u`.
(For `k ≥ 4`, `2 * k - 1 ≥ 7 > 6`, so no such pad bank can be planar.) -/
theorem padBank_sum_deg_ge {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (mate : α → α)
    (hmate_adj : ∀ u, G.Adj u (mate u))
    (hmate_invol : ∀ u, mate (mate u) = u)
    (hmate_rank : ∀ u, p.rank u (mate u) = 1)
    (hdeg : ∀ u, k ≤ G.degree u)
    (hlow : ∀ u v, G.Adj u v → v ≠ mate u → p.rank u v ≤ k → k + 1 ≤ p.rank v u) :
    (2 * k - 1) * Fintype.card α ≤ ∑ u : α, G.degree u := by
  classical
  let rowArcs : α → Finset α := fun u =>
    (G.neighborFinset u).filter fun v => v ≠ mate u ∧ p.rank u v ≤ k
  have hrow_card : ∀ u : α, (rowArcs u).card = k - 1 := by
    intro u
    have himg : (rowArcs u).image (p.rank u) = Finset.Icc 2 k := by
      ext r
      simp only [Finset.mem_image, rowArcs, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_Icc]
      constructor
      · rintro ⟨v, ⟨hadj, hnm, hle⟩, rfl⟩
        have hpos := p.rank_pos u v hadj
        have hne1 : p.rank u v ≠ 1 := fun h1 =>
          hnm (p.rank_inj u v (mate u) hadj (hmate_adj u) (h1.trans (hmate_rank u).symm))
        omega
      · rintro ⟨hr2, hrk⟩
        obtain ⟨v, hadj, hr⟩ := p.exists_rank_eq u (by omega) (le_trans hrk (hdeg u))
        refine ⟨v, ⟨hadj, ?_, by omega⟩, hr⟩
        intro heq; subst heq; have := hmate_rank u; omega
    have hinj : Set.InjOn (p.rank u) (rowArcs u) := fun a ha b hb heq =>
      p.rank_inj u a b ((SimpleGraph.mem_neighborFinset G u a).mp (Finset.mem_filter.mp ha).1)
        ((SimpleGraph.mem_neighborFinset G u b).mp (Finset.mem_filter.mp hb).1) heq
    rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]
    omega
  let Arcs : Finset (α × α) :=
    Finset.univ.filter fun z => G.Adj z.1 z.2 ∧ z.2 ≠ mate z.1 ∧ p.rank z.1 z.2 ≤ k
  let RevArcs : Finset (α × α) := Arcs.image Prod.swap
  let MatePairs : Finset (α × α) := Finset.univ.filter fun z => z.2 = mate z.1
  let AllAdj : Finset (α × α) := Finset.univ.filter fun z => G.Adj z.1 z.2
  have hArcs_card : Arcs.card = Fintype.card α * (k - 1) := by
    have hbi : Arcs = Finset.univ.biUnion fun u => (rowArcs u).image fun v => (u, v) := by
      ext ⟨u, v⟩
      simp only [Arcs, rowArcs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨u, v, ⟨h1, h2, h3⟩, rfl, rfl⟩
      · rintro ⟨u', v', ⟨h1, h2, h3⟩, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
    rw [hbi, Finset.card_biUnion]
    · calc ∑ u : α, ((rowArcs u).image fun v => (u, v)).card
          = ∑ u : α, (rowArcs u).card := Finset.sum_congr rfl fun u _ =>
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        _ = ∑ _u : α, (k - 1) := Finset.sum_congr rfl fun u _ => hrow_card u
        _ = Fintype.card α * (k - 1) := by simp
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
      exact hne (Prod.mk.inj heq).1.symm
  have hRev_card : RevArcs.card = Arcs.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hMate_card : MatePairs.card = Fintype.card α := by
    have hbi : MatePairs = Finset.univ.image fun u => (u, mate u) := by
      ext ⟨u, v⟩
      simp only [MatePairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨u, rfl, h.symm⟩
      · rintro ⟨u', rfl, rfl⟩; rfl
    rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
  have hAll_card : AllAdj.card = ∑ u : α, G.degree u := by
    have hbi : AllAdj = Finset.univ.biUnion fun u => (G.neighborFinset u).image fun v => (u, v) := by
      ext ⟨u, v⟩
      simp only [AllAdj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨u, v, h, rfl, rfl⟩
      · rintro ⟨u', v', h, rfl, rfl⟩; exact h
    rw [hbi, Finset.card_biUnion]
    · calc ∑ u : α, ((G.neighborFinset u).image fun v => (u, v)).card
          = ∑ u : α, (G.neighborFinset u).card := Finset.sum_congr rfl fun u _ =>
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        _ = ∑ u : α, G.degree u := by simp [SimpleGraph.card_neighborFinset_eq_degree]
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
      exact hne (Prod.mk.inj heq).1.symm
  have hDisj1 : Disjoint Arcs RevArcs := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Arcs, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    obtain ⟨⟨c, d⟩, h2', hsw⟩ := Finset.mem_image.mp h2
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
    rcases hsw with ⟨rfl, rfl⟩
    simp only [Arcs, Finset.mem_filter, Finset.mem_univ, true_and] at h2'
    have := hlow d c h1.1 h1.2.1 h1.2.2
    omega
  have hDisj2 : Disjoint (Arcs ∪ RevArcs) MatePairs := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [MatePairs, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases Finset.mem_union.mp h1 with hA | hR
    · simp only [Arcs, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact hA.2.1 h2
    · obtain ⟨⟨c, d⟩, hA, hsw⟩ := Finset.mem_image.mp hR
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
      rcases hsw with ⟨rfl, rfl⟩
      simp only [Arcs, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have := congrArg mate h2
      rw [hmate_invol d] at this
      exact hA.2.1 this.symm
  have hSub : (Arcs ∪ RevArcs) ∪ MatePairs ⊆ AllAdj := by
    intro ⟨a, b⟩ hz
    simp only [AllAdj, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hz with hAR | hM
    · rcases Finset.mem_union.mp hAR with hA | hR
      · exact (Finset.mem_filter.mp hA).2.1
      · obtain ⟨⟨c, d⟩, hA, hsw⟩ := Finset.mem_image.mp hR
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        exact (Finset.mem_filter.mp hA).2.1.symm
    · have hmb : b = mate a := (Finset.mem_filter.mp hM).2
      rw [hmb]; exact hmate_adj a
  have hcard_le : ((Arcs ∪ RevArcs) ∪ MatePairs).card ≤ AllAdj.card := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisj2, Finset.card_union_of_disjoint hDisj1,
    hRev_card, hArcs_card, hMate_card, hAll_card] at hcard_le
  have hmul : (2 * k - 1) * Fintype.card α = Fintype.card α * (k - 1) + Fintype.card α * (k - 1) + Fintype.card α := by
    cases k with
    | zero => omega
    | succ k' =>
      have h1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
      have h2 : k' + 1 - 1 = k' := by omega
      rw [h1, h2]; ring
  omega

end Roommates.Complexity.Parameterized

