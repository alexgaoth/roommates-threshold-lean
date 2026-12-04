import Complexity.FixedWindowExtremal

/-!
# Deficiency-Set Decomposition and Edge Bound at `t = 1` (`K_{2k + 3}`)

For complete strict preference profiles `p` on `K_{2k + 3}` (`k ≥ 1`) with no `k`-stable
matching, this module proves the following statements about the mutual top-`k` graph `G_k`:

1. **Uncovered triple (`k ≥ 1`)**: every `G_k`-matching leaves at least `3` (oddly many)
   vertices uncovered (`uncoveredSet_card_ge_three`, which follows at once from the public
   `CompleteWindow.exists_isKStable_of_mutualTopK_cover` and matching parity). Every uncovered
   triple `{a, b, c}` of a size-`k` `G_k`-matching is `G_k`-independent and forms a directed
   3-cycle `c₀ → c₁ → c₂ → c₀` with `rank_{cᵢ}(c_{i+1}) + k ≤ rank_{cᵢ}(c_{i+2}) ≤ k + 3`
   (`uncovered_triple_directed_cycle`).
2. **Decomposition of the deficiency set `D(G_k)` when `ν(G_k) = k`**: the three replacement
   classes cover `D(G_k)` for `k ≥ 1` (`inDeficiency_iff_mem_replacement`); for `k ≥ 3`,
   orientation rigidity, `|R_i| ≤ 3`, pairwise disjointness (`replacement_disjoint`),
   `deg_{G_k}(x) ≤ 2` on `D(G_k)`, joint replacement on `R₀ × R₁ × R₂`, pairwise sum bound
   `|R_i| + |R_j| ≤ 4` (hence `|D(G_k)| ≤ 6`), no cross edges or shared neighbors across classes,
   and every edge inside `D(G_k)` lies in an isolated triangle `C_3`.
3. **Edge bound `|E(G_k)| ≤ k^2` for `k ≥ 3`** (`edge_bound_t1`): combines the `ν(G_k) = k`
   deficiency bound with Sections 8 and 9, which formalize KNOWN pure graph-theory results as
   self-contained helper lemmas (Berge 1958 for the odd-component cut from Mathlib's
   `SimpleGraph.tutte`; Chvátal and Hanson 1976, Balachandran and Khare 2009 for the edge bound
   at maximum degree `k` and `ν ≤ k - 1`).
4. **Equality case**: for `k ≥ 4`, equality `|E(G_k)| = k^2` forces `ν(G_k) = k`, `D(G_k) = W`
   of size `3`, every vertex of `W` isolated in `G_k`, and `G_k[V \ W]` `k`-regular
   (`extremal_core_kRegular_t1`). For `k ≥ 6`, `extremal_uniqueness_t1` is a short corollary of
   `extremal_core_kRegular_t1` and the public
   `FixedWindowExtremal.exists_isKStable_of_kRegular_not_completeBipartite`, showing that the core
   is `K_{k, k}`; `extremal_uniqueness_t1` is one direction, and `bipartiteChenProfile` reaches
   equality (`bipartiteChenProfile_edge_card`, `k ≥ 1`).

Thresholds:
- `k ≥ 3` in `edge_bound_t1` comes from the proof (`k = 1` holds by hand from `Δ(G_1) ≤ 1` and
  `uncoveredSet_card_ge_three`; `k = 2` is COMPUTED by exhaustive SAT/CEGAR, not in Lean).
- `k ≥ 4` in `extremal_core_kRegular_t1` comes from the `(k - 3) * |D(G_k) \ W|` term in
  `edge_bound_of_uncovered_triple`, which vanishes at `k = 3` (`k = 3` equality is not proved in
  Lean; at `k = 2`, 3 of the 4 NO-graphs with 4 edges do not have `W` isolated: COMPUTED, not in
  Lean).
- `k ≥ 6` in `extremal_uniqueness_t1` comes from the public theorem
  `FixedWindowExtremal.exists_isKStable_of_kRegular_not_completeBipartite`.
-/

namespace Roommates.Complexity.FixedWindowStructure

open Roommates
open Roommates.Complexity.CompleteWindow
open Roommates.Complexity.FixedWindow
open Roommates.Complexity.FixedWindowExtremal

/-! ## Section 0: Core Definitions -/

/-- The mutual top-`k` simple graph `G_k` on `Fin N` for a complete profile `p`. -/
def mutualTopKGraph {N : ℕ} (p : CompleteProfile N) (k : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ p.partnerRank u v ≤ k ∧ p.partnerRank v u ≤ k
  symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless _ h := h.1 rfl

instance {N : ℕ} (p : CompleteProfile N) (k : ℕ) :
    DecidableRel (mutualTopKGraph p k).Adj := fun u v => by
  unfold mutualTopKGraph; infer_instance

/-- A matching `μ` uses only edges of `G_k` when every matched vertex ranks its partner `≤ k`. -/
def IsMutualTopKMatching {N : ℕ} (p : CompleteProfile N) (k : ℕ) (μ : Matching (Fin N)) : Prop :=
  ∀ x : Fin N, μ.val x ≠ x → p.partnerRank x (μ.val x) ≤ k

/-- The set of single (uncovered) vertices of a matching `μ`. -/
def uncoveredSet {N : ℕ} (μ : Matching (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N => μ.val x = x

/-- Every vertex has degree at most `k` in `mutualTopKGraph p k`. -/
theorem mutualTopKGraph_deg_le {N : ℕ} (p : CompleteProfile N) (k : ℕ) (u : Fin N) :
    (Finset.univ.filter ((mutualTopKGraph p k).Adj u)).card ≤ k := by
  let S := Finset.univ.filter ((mutualTopKGraph p k).Adj u)
  have hinj : Set.InjOn (fun v : Fin N => (p.rank u v).val) (S : Set (Fin N)) := by
    intro a _ b _ hab
    exact (p.rank u).injective (Fin.ext hab)
  have himg : S.image (fun v => (p.rank u v).val) ⊆ Finset.range k := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mutualTopKGraph] at hv
    simp only [Finset.mem_range]
    have hpr : p.partnerRank u v = (p.rank u v).val + 1 := rfl
    omega
  calc S.card = (S.image (fun v => (p.rank u v).val)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card himg
    _ = k := Finset.card_range k

/-- Oriented directed 3-cycle rank inequalities on three vertices `(c₀, c₁, c₂)`. -/
def IsDirectedCycle3 {N : ℕ} (p : CompleteProfile N) (k : ℕ) (c₀ c₁ c₂ : Fin N) : Prop :=
  c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₂ ≠ c₀ ∧
  (p.partnerRank c₀ c₁ + k ≤ p.partnerRank c₀ c₂ ∧
    p.partnerRank c₀ c₁ ≤ 3 ∧ k + 1 ≤ p.partnerRank c₀ c₂ ∧ p.partnerRank c₀ c₂ ≤ k + 3) ∧
  (p.partnerRank c₁ c₂ + k ≤ p.partnerRank c₁ c₀ ∧
    p.partnerRank c₁ c₂ ≤ 3 ∧ k + 1 ≤ p.partnerRank c₁ c₀ ∧ p.partnerRank c₁ c₀ ≤ k + 3) ∧
  (p.partnerRank c₂ c₀ + k ≤ p.partnerRank c₂ c₁ ∧
    p.partnerRank c₂ c₀ ≤ 3 ∧ k + 1 ≤ p.partnerRank c₂ c₁ ∧ p.partnerRank c₂ c₁ ≤ k + 3)

/-- Cyclic rotation of `IsDirectedCycle3`. -/
theorem IsDirectedCycle3.rotate {N k : ℕ} {p : CompleteProfile N} {c₀ c₁ c₂ : Fin N}
    (h : IsDirectedCycle3 p k c₀ c₁ c₂) : IsDirectedCycle3 p k c₁ c₂ c₀ :=
  ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩

/-- Membership in the deficiency set `D(G_k)` (when `ν(G_k) = k`): uncovered by some size-`k`
`G_k`-matching (equivalently, one leaving `3` vertices uncovered). -/
def InDeficiency {k : ℕ} (p : CompleteProfile (2 * k + 3)) (x : Fin (2 * k + 3)) : Prop :=
  ∃ μ : Matching (Fin (2 * k + 3)),
    IsMutualTopKMatching p k μ ∧ (uncoveredSet μ).card = 3 ∧ x ∈ uncoveredSet μ

/-- Replacement class of the missing slot relative to two fixed uncovered vertices `a, b`:
`x` belongs to the class when `{x, a, b}` is the exact uncovered set of some `G_k`-matching
(with `x ≠ a` and `x ≠ b`). -/
def InReplacement {k : ℕ} (p : CompleteProfile (2 * k + 3)) (a b x : Fin (2 * k + 3)) : Prop :=
  x ≠ a ∧ x ≠ b ∧
    ∃ μ : Matching (Fin (2 * k + 3)), IsMutualTopKMatching p k μ ∧ uncoveredSet μ = {x, a, b}

open scoped Classical in
/-- Finset view of the deficiency set `D(G_k)` (vertices uncovered by some size-`k` `G_k`-matching). -/
noncomputable def deficiencyFinset {k : ℕ} (p : CompleteProfile (2 * k + 3)) :
    Finset (Fin (2 * k + 3)) :=
  Finset.univ.filter (InDeficiency p)

open scoped Classical in
/-- Finset view of the replacement class `R(a, b)`. -/
noncomputable def replacementFinset {k : ℕ} (p : CompleteProfile (2 * k + 3))
    (a b : Fin (2 * k + 3)) : Finset (Fin (2 * k + 3)) :=
  Finset.univ.filter (InReplacement p a b)

/-! ## Section 1: Statement (a) — Uncovered Lower Bound and Parity -/

/-- For any matching `μ` on `Fin N`, the number of covered vertices is even. -/
theorem card_covered_even {N : ℕ} (μ : Matching (Fin N)) :
    Even (Finset.univ \ uncoveredSet μ).card := by
  classical
  let C := Finset.univ \ uncoveredSet μ
  have hmem : ∀ x, x ∈ C ↔ μ.val x ≠ x := by
    intro x; simp [C, uncoveredSet]
  have hinv : ∀ x ∈ C, μ.val x ∈ C := by
    intro x hx
    rw [hmem] at hx ⊢
    intro heq
    exact hx (by simpa [μ.2 x] using congrArg μ.val heq)
  let A := C.filter fun x => x < μ.val x
  let B := C.filter fun x => μ.val x < x
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; exact lt_asymm h1 h2
  have hunion : A ∪ B = C := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hne : μ.val x ≠ x := (hmem x).mp hx
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun x _ => μ.val x) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter] at hx ⊢
      exact ⟨hinv x hx.1, by simpa [μ.2 x] using hx.2⟩
    · intro x _ y _ hxy
      simpa [μ.2 x, μ.2 y] using congrArg μ.val hxy
    · intro y hy
      simp only [A, B, Finset.mem_filter] at hy ⊢
      exact ⟨μ.val y, ⟨hinv y hy.1, by simpa [μ.2 y] using hy.2⟩, μ.2 y⟩
  refine ⟨A.card, ?_⟩
  change C.card = A.card + A.card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hAB]

/-- **Statement (a):** In a complete profile on `K_{2k + 3}` (`k ≥ 1`) with no `k`-stable matching,
every `G_k`-matching leaves at least `3` vertices uncovered, and the number of uncovered vertices
is odd (equivalently, every `G_k`-matching has at most `k` edges). Follows at once from the public
`CompleteWindow.exists_isKStable_of_mutualTopK_cover` and matching parity. -/
theorem uncoveredSet_card_ge_three {k : ℕ} (hk : 1 ≤ k) (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀) :
    3 ≤ (uncoveredSet μ₀).card ∧ Odd (uncoveredSet μ₀).card := by
  have hge : 3 ≤ (uncoveredSet μ₀).card := by
    by_contra hlt
    push_neg at hlt
    have hle : (Finset.univ.filter fun x : Fin (2 * k + 3) => μ₀.val x = x).card ≤ 2 := by
      change (uncoveredSet μ₀).card ≤ 2; omega
    exact hno (exists_isKStable_of_mutualTopK_cover hk p μ₀ hgood hle)
  have hev := card_covered_even μ₀
  have hsum : (uncoveredSet μ₀).card + (Finset.univ \ uncoveredSet μ₀).card = 2 * k + 3 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (uncoveredSet μ₀))
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  rcases hev with ⟨m, hm⟩
  exact ⟨hge, ⟨k + 1 - m, by omega⟩⟩


/-! ## Section 2: Statement (b) — Forced Directed 3-Cycle on Any Uncovered Triple -/

/-- Any directed 3-cycle in `p` is an independent set in `mutualTopKGraph p k`. -/
theorem IsDirectedCycle3.not_adj {N k : ℕ} {p : CompleteProfile N} {c₀ c₁ c₂ : Fin N}
    (h : IsDirectedCycle3 p k c₀ c₁ c₂) :
    ¬ (mutualTopKGraph p k).Adj c₀ c₁ ∧
    ¬ (mutualTopKGraph p k).Adj c₁ c₂ ∧
    ¬ (mutualTopKGraph p k).Adj c₂ c₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro hadj; have := h.2.2.2.2.1.2.2.1; have := hadj.2.2; omega
  · intro hadj; have := h.2.2.2.2.2.2.2.1; have := hadj.2.2; omega
  · intro hadj; have := h.2.2.2.1.2.2.1; have := hadj.2.2; omega

/-- Helper: extending a `G_k`-matching with uncovered set `{a, b, z}` by matching `a` with `b`
produces a `k`-blocking pair `{z, a}` or `{z, b}`. -/
private theorem extendPair_blocking_in_triple {k : ℕ}
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    {a b z : Fin (2 * k + 3)} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (hW : uncoveredSet μ₀ = {a, b, z}) :
    (p.partnerRank a z + k ≤ p.partnerRank a b ∧ p.partnerRank z a ≤ k + 3) ∨
    (p.partnerRank b z + k ≤ p.partnerRank b a ∧ p.partnerRank z b ≤ k + 3) := by
  have hmem : ∀ x, μ₀.val x = x ↔ x = a ∨ x = b ∨ x = z := by
    intro x
    have : x ∈ uncoveredSet μ₀ ↔ x ∈ ({a, b, z} : Finset _) := by rw [hW]
    simpa [uncoveredSet] using this
  have hμa : μ₀.val a = a := (hmem a).mpr (Or.inl rfl)
  have hμb : μ₀.val b = b := (hmem b).mpr (Or.inr (Or.inl rfl))
  have hμz : μ₀.val z = z := (hmem z).mpr (Or.inr (Or.inr rfl))
  let f : Fin (2 * k + 3) → Fin (2 * k + 3) :=
    fun x => if x = a then b else if x = b then a else μ₀.val x
  have hf_inv : Function.Involutive f := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [f, hab.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [f]
      · have hμxa : μ₀.val x ≠ a := fun h => hxa (by simpa [μ₀.2 x, hμa] using congrArg μ₀.val h)
        have hμxb : μ₀.val x ≠ b := fun h => hxb (by simpa [μ₀.2 x, hμb] using congrArg μ₀.val h)
        simp [f, hxa, hxb, hμxa, hμxb, μ₀.2 x]
  let μ : Matching (Fin (2 * k + 3)) := ⟨hf_inv.toPerm, hf_inv⟩
  have hacc : IsAcceptable (⊤ : SimpleGraph (Fin (2 * k + 3))) μ := fun x => by
    by_cases h : μ.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h)
  have hex : ∃ u v, IsKBlockingPair ⊤ p.partnerRank k μ u v := by
    by_contra hall; push_neg at hall; exact hno ⟨μ, hacc, hall⟩
  rcases hex with ⟨u, v, huv, hne_mu, hu, hv⟩
  have hinW : ∀ x y, p.partnerRank x y + k ≤ p.partnerRank x (μ.val x) →
      x = a ∨ x = b ∨ x = z := by
    intro x y hxy
    by_contra hxW; push_neg at hxW
    have hμx : μ.val x = μ₀.val x := by
      show f x = μ₀.val x; simp [f, hxW.1, hxW.2.1]
    have hne : μ₀.val x ≠ x := by
      intro heq; rcases (hmem x).mp heq with rfl | rfl | rfl <;> tauto
    have hg := hgood x hne
    have hpos : 1 ≤ p.partnerRank x y := Nat.succ_le_of_lt (Nat.zero_lt_succ _)
    rw [hμx] at hxy; omega
  have huW := hinW u v hu
  have hvW := hinW v u hv
  have hfa : μ.val a = b := by show f a = b; simp [f]
  have hfb : μ.val b = a := by show f b = a; simp [f, hab.symm]
  have hfz : μ.val z = z := by show f z = z; simp [f, hza, hzb, hμz]
  have hrz : p.partnerRank z z = 2 * k + 3 := p.partnerRank_self z
  rcases huW with rfl | rfl | rfl <;> rcases hvW with rfl | rfl | rfl
  · exact (huv rfl).elim
  · exact (hne_mu hfa).elim
  · left; rw [hfa] at hu; rw [hfz, hrz] at hv; exact ⟨hu, by omega⟩
  · exact (hne_mu hfb).elim
  · exact (huv rfl).elim
  · right; rw [hfb] at hu; rw [hfz, hrz] at hv; exact ⟨hu, by omega⟩
  · left; rw [hfa] at hv; rw [hfz, hrz] at hu; exact ⟨hv, by omega⟩
  · right; rw [hfb] at hv; rw [hfz, hrz] at hu; exact ⟨hv, by omega⟩
  · exact (huv rfl).elim

/-- **Statement (b):** In a complete profile on `K_{2k + 3}` (`k ≥ 1`) with no `k`-stable matching,
if a `G_k`-matching `μ₀` leaves exactly three vertices `a, b, c` uncovered, then:
1. `{a, b, c}` is an independent set in `G_k`, and
2. either `(a, b, c)` or `(a, c, b)` forms a directed 3-cycle with exact rank bounds
   `rank_{cᵢ}(c_{i+1}) + k ≤ rank_{cᵢ}(c_{i+2})`, `rank_{cᵢ}(c_{i+1}) ≤ 3`, and
   `k + 1 ≤ rank_{cᵢ}(c_{i+2}) ≤ k + 3`. -/
theorem uncovered_triple_directed_cycle {k : ℕ} (hk : 1 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    {a b c : Fin (2 * k + 3)} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hW : uncoveredSet μ₀ = {a, b, c}) :
    (IsDirectedCycle3 p k a b c ∨ IsDirectedCycle3 p k a c b) ∧
    (∀ x ∈ uncoveredSet μ₀, ∀ y ∈ uncoveredSet μ₀, ¬ (mutualTopKGraph p k).Adj x y) := by
  have hW_bca : uncoveredSet μ₀ = {b, c, a} := by rw [hW]; ext x; simp; tauto
  have hW_cab : uncoveredSet μ₀ = {c, a, b} := by rw [hW]; ext x; simp; tauto
  have hc := extendPair_blocking_in_triple p hno μ₀ hgood hab hca hbc.symm hW
  have ha := extendPair_blocking_in_triple p hno μ₀ hgood hbc hab hca.symm hW_bca
  have hb := extendPair_blocking_in_triple p hno μ₀ hgood hca hbc hab.symm hW_cab
  have hpos : ∀ u v : Fin (2 * k + 3), 1 ≤ p.partnerRank u v :=
    fun u v => Nat.succ_le_of_lt (Nat.zero_lt_succ _)
  have hpa := hpos a b; have hpa' := hpos a c
  have hpb := hpos b c; have hpb' := hpos b a
  have hpc := hpos c a; have hpc' := hpos c b
  have hcyc : IsDirectedCycle3 p k a b c ∨ IsDirectedCycle3 p k a c b := by
    rcases hc with ⟨hac, hca_le⟩ | ⟨hbc_k, hcb_le⟩ <;>
    rcases ha with ⟨hba, hab_le⟩ | ⟨hca_k, hac_le⟩ <;>
    rcases hb with ⟨hcb, hbc_le⟩ | ⟨hab_k, hba_le⟩
    · right
      refine ⟨hca.symm, hbc.symm, hab.symm, ?_, ?_, ?_⟩ <;> omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · left
      refine ⟨hab, hbc, hca, ?_, ?_, ?_⟩ <;> omega
  refine ⟨hcyc, ?_⟩
  intro x hx y hy hadj
  rw [hW] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hcyc with h | h
  · have ⟨hn1, hn2, hn3⟩ := h.not_adj
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hadj.1 rfl
    · exact hn1 hadj
    · exact hn3 ((mutualTopKGraph p k).symm hadj)
    · exact hn1 ((mutualTopKGraph p k).symm hadj)
    · exact hadj.1 rfl
    · exact hn2 hadj
    · exact hn3 hadj
    · exact hn2 ((mutualTopKGraph p k).symm hadj)
    · exact hadj.1 rfl
  · have ⟨hn1, hn2, hn3⟩ := h.not_adj
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hadj.1 rfl
    · exact hn3 ((mutualTopKGraph p k).symm hadj)
    · exact hn1 hadj
    · exact hn3 hadj
    · exact hadj.1 rfl
    · exact hn2 ((mutualTopKGraph p k).symm hadj)
    · exact hn1 ((mutualTopKGraph p k).symm hadj)
    · exact hn2 hadj
    · exact hadj.1 rfl

/-! ## Section 3: Statements (c1)–(c3) — Replacement Classes and Degree Bound on `D(G_k)` -/

/-- **Statement (c1):** Orientation rigidity on a replacement class (`k ≥ 3`).
If `(c₀, c₁, c₂)` is a directed 3-cycle and `x ∈ R₀(W)` (i.e. `InReplacement p c₁ c₂ x`),
then `(x, c₁, c₂)` has the exact same cycle orientation `x → c₁ → c₂ → x`. -/
theorem inReplacement_directed_cycle {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    {c₀ c₁ c₂ x : Fin (2 * k + 3)}
    (hcyc : IsDirectedCycle3 p k c₀ c₁ c₂)
    (hx : InReplacement p c₁ c₂ x) :
    IsDirectedCycle3 p k x c₁ c₂ := by
  rcases hx with ⟨hx1, hx2, μ, hgood, hW⟩
  have htri := (uncovered_triple_directed_cycle (by omega) p hno μ hgood hx1 hcyc.2.1 hx2.symm hW).1
  rcases htri with h | h
  · exact h
  · have h1 := hcyc.2.2.2.2.1.2.1
    have h2 := h.2.2.2.2.2.2.2.1
    omega

/-- **Statement (c2a):** For `k ≥ 3`, every replacement class has cardinality at most `3`. -/
theorem card_replacement_le_three {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    {c₀ c₁ c₂ : Fin (2 * k + 3)}
    (hcyc : IsDirectedCycle3 p k c₀ c₁ c₂) :
    (replacementFinset p c₁ c₂).card ≤ 3 := by
  classical
  let R := replacementFinset p c₁ c₂
  have hinj : Set.InjOn (fun x : Fin (2 * k + 3) => (p.rank c₂ x).val) (R : Set (Fin (2 * k + 3))) := by
    intro a _ b _ hab
    exact (p.rank c₂).injective (Fin.ext hab)
  have himg : R.image (fun x => (p.rank c₂ x).val) ⊆ Finset.range 3 := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    simp only [R, replacementFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hxcyc := inReplacement_directed_cycle hk p hno hcyc hx
    have hle : p.partnerRank c₂ x ≤ 3 := hxcyc.2.2.2.2.2.2.1
    have hpr : p.partnerRank c₂ x = (p.rank c₂ x).val + 1 := rfl
    simp only [Finset.mem_range]; omega
  calc R.card = (R.image (fun x => (p.rank c₂ x).val)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range 3).card := Finset.card_le_card himg
    _ = 3 := Finset.card_range 3

/-- **Statement (c2b):** For `k ≥ 3`, distinct replacement classes are disjoint:
`R₀(W) ∩ R₁(W) = ∅` (and by cyclic rotation, all three classes are pairwise disjoint). -/
theorem replacement_disjoint {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    {c₀ c₁ c₂ x : Fin (2 * k + 3)}
    (hcyc : IsDirectedCycle3 p k c₀ c₁ c₂)
    (h0 : InReplacement p c₁ c₂ x) (h1 : InReplacement p c₂ c₀ x) : False := by
  have hx0 := inReplacement_directed_cycle hk p hno hcyc h0
  have hx1 := inReplacement_directed_cycle hk p hno hcyc.rotate h1
  have hle : p.partnerRank c₂ x ≤ 3 := hx0.2.2.2.2.2.2.1
  have hge : k + 1 ≤ p.partnerRank c₂ x := hx1.2.2.2.2.1.2.2.1
  omega

/-- Swapping the edge `{u, μ₀ u}` for `{c₀, u}` in `μ₀` places `μ₀ u` into `R₀(W) \ {c₀}`. -/
private theorem neighbor_mate_inReplacement {k : ℕ} (hk : 1 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    {c₀ c₁ c₂ u : Fin (2 * k + 3)} (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) (h20 : c₂ ≠ c₀)
    (hW : uncoveredSet μ₀ = {c₀, c₁, c₂})
    (hadj : (mutualTopKGraph p k).Adj c₀ u) :
    InReplacement p c₁ c₂ (μ₀.val u) ∧ μ₀.val u ≠ c₀ := by
  have hind := (uncovered_triple_directed_cycle hk p hno μ₀ hgood h01 h12 h20 hW).2
  have hc0W : c₀ ∈ uncoveredSet μ₀ := by rw [hW]; simp
  have huNotW : u ∉ uncoveredSet μ₀ := fun huW => hind c₀ hc0W u huW hadj
  have hmem : ∀ x, μ₀.val x = x ↔ x = c₀ ∨ x = c₁ ∨ x = c₂ := by
    intro x; have : x ∈ uncoveredSet μ₀ ↔ x ∈ ({c₀, c₁, c₂} : Finset _) := by rw [hW]
    simpa [uncoveredSet] using this
  have hμc0 : μ₀.val c₀ = c₀ := (hmem c₀).mpr (Or.inl rfl)
  have hμc1 : μ₀.val c₁ = c₁ := (hmem c₁).mpr (Or.inr (Or.inl rfl))
  have hμc2 : μ₀.val c₂ = c₂ := (hmem c₂).mpr (Or.inr (Or.inr rfl))
  have hu_ne : μ₀.val u ≠ u := by simpa [uncoveredSet] using huNotW
  set v := μ₀.val u with hv_def
  have hv_mu : μ₀.val v = u := μ₀.2 u
  have hv_ne : μ₀.val v ≠ v := by rw [hv_mu]; exact hu_ne.symm
  have hu0 : u ≠ c₀ := hadj.1.symm
  have hu1 : u ≠ c₁ := fun h => huNotW (by rw [hW, h]; simp)
  have hu2 : u ≠ c₂ := fun h => huNotW (by rw [hW, h]; simp)
  have hv0 : v ≠ c₀ := fun h => hv_ne (by rw [h, hμc0])
  have hv1 : v ≠ c₁ := fun h => hv_ne (by rw [h, hμc1])
  have hv2 : v ≠ c₂ := fun h => hv_ne (by rw [h, hμc2])
  have hvu : v ≠ u := hu_ne
  let f : Fin (2 * k + 3) → Fin (2 * k + 3) :=
    fun x => if x = c₀ then u else if x = u then c₀ else if x = v then v else μ₀.val x
  have hf_inv : Function.Involutive f := by
    intro x
    by_cases hx0 : x = c₀
    · subst hx0; simp [f, hu0]
    · by_cases hxu : x = u
      · subst hxu; simp [f]
      · by_cases hxv : x = v
        · subst hxv; simp [f, hv0, hvu]
        · have hm0 : μ₀.val x ≠ c₀ := fun h => hx0 (by simpa [μ₀.2 x, hμc0] using congrArg μ₀.val h)
          have hmu : μ₀.val x ≠ u := fun h => hxv (by simpa [μ₀.2 x, hv_def] using congrArg μ₀.val h)
          have hmv : μ₀.val x ≠ v := fun h => hxu (by simpa [μ₀.2 x, hv_mu] using congrArg μ₀.val h)
          simp [f, hx0, hxu, hxv, hm0, hmu, hmv, μ₀.2 x]
  let μ' : Matching (Fin (2 * k + 3)) := ⟨hf_inv.toPerm, hf_inv⟩
  have hgood' : IsMutualTopKMatching p k μ' := by
    intro x hx
    change f x ≠ x at hx
    change p.partnerRank x (f x) ≤ k
    by_cases hx0 : x = c₀
    · subst hx0; simp only [f, ↓reduceIte]; exact hadj.2.1
    · by_cases hxu : x = u
      · subst hxu; simp only [f, hu0, ↓reduceIte]; exact hadj.2.2
      · by_cases hxv : x = v
        · subst hxv; exfalso; apply hx; simp [f, hv0, hvu]
        · simp only [f, hx0, hxu, hxv, ↓reduceIte] at hx ⊢
          exact hgood x hx
  have hW' : uncoveredSet μ' = {v, c₁, c₂} := by
    ext x
    simp only [uncoveredSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    change f x = x ↔ x = v ∨ x = c₁ ∨ x = c₂
    by_cases hx0 : x = c₀
    · subst hx0; simp [f, hu0, hv0.symm, h01, h20.symm]
    · by_cases hxu : x = u
      · subst hxu; simp [f, hu0, hu0.symm, hvu.symm, hu1, hu2]
      · by_cases hxv : x = v
        · subst hxv; simp [f, hv0, hvu]
        · simp [f, hx0, hxu, hxv, hmem x]
  exact ⟨⟨hv1, hv2, μ', hgood', hW'⟩, hv0⟩

/-- **Statement (c3a):** For `k ≥ 3`, every vertex in an uncovered triple `{c₀, c₁, c₂}` has
degree at most `|R₀(W)| - 1 ≤ 2` in `G_k`. -/
theorem deg_le_two_of_uncovered_triple {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    {c₀ c₁ c₂ : Fin (2 * k + 3)} (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) (h20 : c₂ ≠ c₀)
    (hW : uncoveredSet μ₀ = {c₀, c₁, c₂}) :
    (Finset.univ.filter ((mutualTopKGraph p k).Adj c₀)).card ≤
      (replacementFinset p c₁ c₂).card - 1 ∧
    (Finset.univ.filter ((mutualTopKGraph p k).Adj c₀)).card ≤ 2 := by
  classical
  have htri := (uncovered_triple_directed_cycle (by omega) p hno μ₀ hgood h01 h12 h20 hW).1
  have hRle : (replacementFinset p c₁ c₂).card ≤ 3 := by
    rcases htri with h | h
    · exact card_replacement_le_three hk p hno h
    · have hswap : replacementFinset p c₁ c₂ = replacementFinset p c₂ c₁ := by
        ext x; simp only [replacementFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          InReplacement]
        constructor <;> rintro ⟨h1, h2, μ, hg, hw⟩
        · exact ⟨h2, h1, μ, hg, by rw [hw]; ext y; simp; tauto⟩
        · exact ⟨h2, h1, μ, hg, by rw [hw]; ext y; simp; tauto⟩
      rw [hswap]
      exact card_replacement_le_three hk p hno h
  have hc0_mem : c₀ ∈ replacementFinset p c₁ c₂ := by
    simp only [replacementFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h01, h20.symm, μ₀, hgood, hW⟩
  let N0 := Finset.univ.filter ((mutualTopKGraph p k).Adj c₀)
  have hinj : Set.InjOn (fun u => μ₀.val u) (N0 : Set (Fin (2 * k + 3))) :=
    fun a _ b _ hab => μ₀.val.injective hab
  have himg : N0.image (fun u => μ₀.val u) ⊆ (replacementFinset p c₁ c₂).erase c₀ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    simp only [N0, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have ⟨hinR, hne0⟩ := neighbor_mate_inReplacement (by omega) p hno μ₀ hgood h01 h12 h20 hW hu
    rw [Finset.mem_erase]
    exact ⟨hne0, by simp [replacementFinset, hinR]⟩
  have hdeg : N0.card ≤ (replacementFinset p c₁ c₂).card - 1 := by
    calc N0.card = (N0.image (fun u => μ₀.val u)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((replacementFinset p c₁ c₂).erase c₀).card := Finset.card_le_card himg
      _ = (replacementFinset p c₁ c₂).card - 1 := Finset.card_erase_of_mem hc0_mem
  exact ⟨hdeg, by change N0.card ≤ 2; omega⟩

/-- **Statement (c3a, deficiency form):** For `k ≥ 3`, every vertex `x ∈ D(G_k)` (uncovered by
some size-`k` `G_k`-matching) satisfies `deg_{G_k}(x) ≤ 2`. -/
theorem deg_le_two_of_inDeficiency {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    {x : Fin (2 * k + 3)} (hx : InDeficiency p x) :
    (Finset.univ.filter ((mutualTopKGraph p k).Adj x)).card ≤ 2 := by
  rcases hx with ⟨μ, hgood, hcard, hxW⟩
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, hW⟩
  rw [hW] at hxW
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
  rcases hxW with rfl | rfl | rfl
  · exact (deg_le_two_of_uncovered_triple hk p hno μ hgood hab hbc hac.symm hW).2
  · have hW' : uncoveredSet μ = {x, c, a} := by rw [hW]; ext y; simp; tauto
    exact (deg_le_two_of_uncovered_triple hk p hno μ hgood hbc hac.symm hab hW').2
  · have hW' : uncoveredSet μ = {x, a, b} := by rw [hW]; ext y; simp; tauto
    exact (deg_le_two_of_uncovered_triple hk p hno μ hgood hac.symm hab hbc hW').2

/-- **Statement (c3b):** For `k ≥ 3`, no vertex `u` is adjacent in `G_k` to two distinct
vertices of an uncovered triple `W = {c₀, c₁, c₂}`. -/
theorem no_common_neighbor_of_uncovered_triple {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    {c₀ c₁ c₂ u : Fin (2 * k + 3)} (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) (h20 : c₂ ≠ c₀)
    (hW : uncoveredSet μ₀ = {c₀, c₁, c₂})
    (hcu0 : (mutualTopKGraph p k).Adj c₀ u) (hcu1 : (mutualTopKGraph p k).Adj c₁ u) : False := by
  have htri := (uncovered_triple_directed_cycle (by omega) p hno μ₀ hgood h01 h12 h20 hW).1
  have hW1 : uncoveredSet μ₀ = {c₁, c₂, c₀} := by rw [hW]; ext y; simp; tauto
  have h0 := (neighbor_mate_inReplacement (by omega) p hno μ₀ hgood h01 h12 h20 hW hcu0).1
  have h1 := (neighbor_mate_inReplacement (by omega) p hno μ₀ hgood h12 h20 h01 hW1 hcu1).1
  rcases htri with h | h
  · exact replacement_disjoint hk p hno h h0 h1
  · have h0' : InReplacement p c₂ c₁ (μ₀.val u) := by
      rcases h0 with ⟨a, b, μ, hg, hw⟩
      exact ⟨b, a, μ, hg, by rw [hw]; ext y; simp; tauto⟩
    have h1' : InReplacement p c₀ c₂ (μ₀.val u) := by
      rcases h1 with ⟨a, b, μ, hg, hw⟩
      exact ⟨b, a, μ, hg, by rw [hw]; ext y; simp; tauto⟩
    exact replacement_disjoint hk p hno h.rotate.rotate h1' h0'

/-! ## Section 4: Statement (c4) — Alternating-Path Swap Lemma (Involution Orbit) -/

/-- Alternating walk starting at `u`: `w 0 = u`, `w (2m+1) = g (w (2m))`, `w (2m+2) = f (w (2m+1))`. -/
private def altWalk {α : Type*} (f g : α → α) (u : α) : ℕ → α
  | 0 => u
  | n + 1 => if n % 2 = 0 then g (altWalk f g u n) else f (altWalk f g u n)

private theorem altWalk_step_even {α : Type*} (f g : α → α) (u : α) {n : ℕ} (hn : n % 2 = 0) :
    altWalk f g u (n + 1) = g (altWalk f g u n) := by
  simp [altWalk, hn]

private theorem altWalk_step_odd {α : Type*} (f g : α → α) (u : α) {n : ℕ} (hn : n % 2 = 1) :
    altWalk f g u (n + 1) = f (altWalk f g u n) := by
  simp [altWalk, hn]

/-- Before hitting a repeated step `w (t + 1) = w t`, the walk `altWalk f g u` is injective. -/
private theorem altWalk_inj_le {α : Type*} {f g : α → α}
    (hf : Function.Involutive f) (hg : Function.Involutive g) {u : α} (hfu : f u = u)
    {T : ℕ} (hnoStop : ∀ j < T, altWalk f g u (j + 1) ≠ altWalk f g u j) :
    ∀ {j i : ℕ}, j < i → i ≤ T → altWalk f g u j ≠ altWalk f g u i := by
  intro j i hji hiT heq
  -- Descend to minimal `i` with some `j < i` having `w j = w i`.
  suffices ∀ m, m ≤ T → ¬ ∃ a < m, altWalk f g u a = altWalk f g u m from
    this i hiT ⟨j, hji, heq⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hmT ⟨a, ham, hwa⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt ham) with h1 | hm2
      · exact hnoStop 0 (by omega) (by rw [show (0 + 1 : ℕ) = m by omega]; exact hwa.symm)
      · by_cases hm_even : m % 2 = 0
        · have hm1_odd : (m - 1) % 2 = 1 := by omega
          have hstep : altWalk f g u m = f (altWalk f g u (m - 1)) := by
            have := altWalk_step_odd f g u hm1_odd
            rwa [Nat.sub_add_cancel (by omega)] at this
          have hprev : altWalk f g u (m - 1) = u := by
            have := congrArg f hstep
            rw [hf, ← hwa, altWalk, hfu] at this
            exact this.symm
          exact hnoStop (m - 1) (by omega) (by rw [Nat.sub_add_cancel (by omega), ← hwa, hprev]; rfl)
        · have hm1_even : (m - 1) % 2 = 0 := by omega
          have hstep : altWalk f g u m = g (altWalk f g u (m - 1)) := by
            have := altWalk_step_even f g u hm1_even
            rwa [Nat.sub_add_cancel (by omega)] at this
          have hprev : altWalk f g u (m - 1) = altWalk f g u 1 := by
            have := congrArg g hstep
            have h01 : altWalk f g u 1 = g (altWalk f g u 0) :=
              altWalk_step_even f g u (n := 0) (by decide)
            rw [hg, ← hwa, ← h01] at this
            exact this.symm
          exact ih (m - 1) (by omega) (by omega) ⟨1, by omega, hprev.symm⟩
    · by_cases hpar : a % 2 = m % 2
      · by_cases ha_even : a % 2 = 0
        · have ha1 : (a - 1) % 2 = 1 := by omega
          have hm1 : (m - 1) % 2 = 1 := by omega
          have h1 : altWalk f g u a = f (altWalk f g u (a - 1)) := by
            have := altWalk_step_odd f g u ha1; rwa [Nat.sub_add_cancel (by omega)] at this
          have h2 : altWalk f g u m = f (altWalk f g u (m - 1)) := by
            have := altWalk_step_odd f g u hm1; rwa [Nat.sub_add_cancel (by omega)] at this
          rw [h1, h2] at hwa
          exact ih (m - 1) (by omega) (by omega) ⟨a - 1, by omega, hf.injective hwa⟩
        · have ha1 : (a - 1) % 2 = 0 := by omega
          have hm1 : (m - 1) % 2 = 0 := by omega
          have h1 : altWalk f g u a = g (altWalk f g u (a - 1)) := by
            have := altWalk_step_even f g u ha1; rwa [Nat.sub_add_cancel (by omega)] at this
          have h2 : altWalk f g u m = g (altWalk f g u (m - 1)) := by
            have := altWalk_step_even f g u hm1; rwa [Nat.sub_add_cancel (by omega)] at this
          rw [h1, h2] at hwa
          exact ih (m - 1) (by omega) (by omega) ⟨a - 1, by omega, hg.injective hwa⟩
      · by_cases hm_eq : m = a + 1
        · exact hnoStop a (by omega) (by rw [← hm_eq]; exact hwa.symm)
        · by_cases ha_even : a % 2 = 0
          · have hm1_even : (m - 1) % 2 = 0 := by omega
            have h1 : altWalk f g u (a + 1) = g (altWalk f g u a) := altWalk_step_even f g u ha_even
            have h2 : altWalk f g u m = g (altWalk f g u (m - 1)) := by
              have := altWalk_step_even f g u hm1_even; rwa [Nat.sub_add_cancel (by omega)] at this
            have hprev : altWalk f g u (a + 1) = altWalk f g u (m - 1) := by
              rw [h1, hwa, h2, hg]
            exact ih (m - 1) (by omega) (by omega) ⟨a + 1, by omega, hprev⟩
          · have ha_odd : a % 2 = 1 := by omega
            have hm1_odd : (m - 1) % 2 = 1 := by omega
            have h1 : altWalk f g u (a + 1) = f (altWalk f g u a) := altWalk_step_odd f g u ha_odd
            have h2 : altWalk f g u m = f (altWalk f g u (m - 1)) := by
              have := altWalk_step_odd f g u hm1_odd; rwa [Nat.sub_add_cancel (by omega)] at this
            have hprev : altWalk f g u (a + 1) = altWalk f g u (m - 1) := by
              rw [h1, hwa, h2, hf]
            exact ih (m - 1) (by omega) (by omega) ⟨a + 1, by omega, hprev⟩

/-- **Statement (c4):** Alternating-path swap lemma for size-`k` `G_k`-matchings.
Given two `G_k`-matchings `μ₁, μ₂` in a NO-instance on `K_{2k + 3}` (`k ≥ 1`) with
`|uncoveredSet μ₁| = 3` and `u ∈ uncoveredSet μ₁ \ uncoveredSet μ₂`, there exist
`v ∈ uncoveredSet μ₂ \ uncoveredSet μ₁` and two `G_k`-matchings `μ₁', μ₂'` that simultaneously
swap `u` and `v` between the two uncovered sets. -/
theorem alternating_path_swap {k : ℕ} (hk : 1 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₁ μ₂ : Matching (Fin (2 * k + 3)))
    (hg1 : IsMutualTopKMatching p k μ₁) (hg2 : IsMutualTopKMatching p k μ₂)
    (hcard1 : (uncoveredSet μ₁).card = 3)
    {u : Fin (2 * k + 3)} (hu1 : u ∈ uncoveredSet μ₁) (hu2 : u ∉ uncoveredSet μ₂) :
    ∃ (v : Fin (2 * k + 3)) (μ₁' μ₂' : Matching (Fin (2 * k + 3))),
      v ∈ uncoveredSet μ₂ ∧ v ∉ uncoveredSet μ₁ ∧
      IsMutualTopKMatching p k μ₁' ∧ IsMutualTopKMatching p k μ₂' ∧
      uncoveredSet μ₁' = insert v ((uncoveredSet μ₁).erase u) ∧
      uncoveredSet μ₂' = insert u ((uncoveredSet μ₂).erase v) := by
  classical
  let f := μ₁.val
  let g := μ₂.val
  have hf : Function.Involutive f := μ₁.2
  have hg : Function.Involutive g := μ₂.2
  have hfu : f u = u := by simpa [uncoveredSet, f] using hu1
  have hgu : g u ≠ u := by simpa [uncoveredSet, g] using hu2
  let w := altWalk f g u
  have hexStop : ∃ t : ℕ, w (t + 1) = w t := by
    by_contra hall
    push_neg at hall
    have hinj : Function.Injective w := by
      intro a b hab
      rcases lt_trichotomy a b with h | rfl | h
      · exact (altWalk_inj_le hf hg hfu (fun j _ => hall j) h le_rfl hab).elim
      · rfl
      · exact (altWalk_inj_le hf hg hfu (fun j _ => hall j) h le_rfl hab.symm).elim
    haveI : Finite ℕ := Finite.of_injective w hinj
    exact not_finite ℕ
  let T := Nat.find hexStop
  have hT_stop : w (T + 1) = w T := Nat.find_spec hexStop
  have hnoStop : ∀ j < T, w (j + 1) ≠ w j := fun j hj => Nat.find_min hexStop hj
  have hT_pos : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    rw [hT0] at hT_stop
    exact hgu (by simpa [w, altWalk] using hT_stop)
  have hwinj : ∀ {a b : ℕ}, a ≤ T → b ≤ T → w a = w b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact (altWalk_inj_le hf hg hfu hnoStop h hb hab).elim
    · rfl
    · exact (altWalk_inj_le hf hg hfu hnoStop h ha hab.symm).elim
  let P : Finset (Fin (2 * k + 3)) := (Finset.range (T + 1)).image w
  have hf_mem : ∀ {i : ℕ}, i ≤ T → f (w i) ∈ P := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hip
    · rw [show w 0 = u from rfl, hfu]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    · by_cases hi_even : i % 2 = 0
      · have h1 : w i = f (w (i - 1)) := by
          have := altWalk_step_odd f g u (n := i - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at this
        rw [h1, hf]
        exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hi_odd : i % 2 = 1 := by omega
        by_cases hiT : i = T
        · have : w (T + 1) = f (w T) := altWalk_step_odd f g u (by omega)
          rw [hiT, ← this, hT_stop]
          exact Finset.mem_image.mpr ⟨T, Finset.mem_range.mpr (by omega), rfl⟩
        · rw [← altWalk_step_odd f g u hi_odd]
          exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hg_mem : ∀ {i : ℕ}, i ≤ T → g (w i) ∈ P := by
    intro i hi
    by_cases hi_even : i % 2 = 0
    · by_cases hiT : i = T
      · have : w (T + 1) = g (w T) := altWalk_step_even f g u (by omega)
        rw [hiT, ← this, hT_stop]
        exact Finset.mem_image.mpr ⟨T, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [← altWalk_step_even f g u hi_even]
        exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hi1_even : (i - 1) % 2 = 0 := by omega
      have h1 : w i = g (w (i - 1)) := by
        have := altWalk_step_even f g u hi1_even
        rwa [Nat.sub_add_cancel (by omega)] at this
      rw [h1, hg]
      exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hP_f : ∀ x, f x ∈ P ↔ x ∈ P := fun x =>
    ⟨fun h => by rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩; rw [← hf x, ← heq]; exact hf_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
     fun h => by rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩; exact hf_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
  have hP_g : ∀ x, g x ∈ P ↔ x ∈ P := fun x =>
    ⟨fun h => by rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩; rw [← hg x, ← heq]; exact hg_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
     fun h => by rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩; exact hg_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
  let f' : Fin (2 * k + 3) → Fin (2 * k + 3) := fun x => if x ∈ P then g x else f x
  let g' : Fin (2 * k + 3) → Fin (2 * k + 3) := fun x => if x ∈ P then f x else g x
  have hf'_inv : Function.Involutive f' := fun x => by
    by_cases hx : x ∈ P
    · simp [f', hx, (hP_g x).mpr hx, hg x]
    · simp [f', hx, mt (hP_f x).mp hx, hf x]
  have hg'_inv : Function.Involutive g' := fun x => by
    by_cases hx : x ∈ P
    · simp [g', hx, (hP_f x).mpr hx, hf x]
    · simp [g', hx, mt (hP_g x).mp hx, hg x]
  let μ₁' : Matching (Fin (2 * k + 3)) := ⟨hf'_inv.toPerm, hf'_inv⟩
  let μ₂' : Matching (Fin (2 * k + 3)) := ⟨hg'_inv.toPerm, hg'_inv⟩
  have hg1' : IsMutualTopKMatching p k μ₁' := fun x hx => by
    change f' x ≠ x at hx; change p.partnerRank x (f' x) ≤ k
    by_cases hxP : x ∈ P
    · simp only [f', hxP, ↓reduceIte] at hx ⊢; exact hg2 x hx
    · simp only [f', hxP, ↓reduceIte] at hx ⊢; exact hg1 x hx
  have hg2' : IsMutualTopKMatching p k μ₂' := fun x hx => by
    change g' x ≠ x at hx; change p.partnerRank x (g' x) ≤ k
    by_cases hxP : x ∈ P
    · simp only [g', hxP, ↓reduceIte] at hx ⊢; exact hg1 x hx
    · simp only [g', hxP, ↓reduceIte] at hx ⊢; exact hg2 x hx
  -- Check fixed points of `f` and `g` on `P`.
  have hfix_f_lt : ∀ i, 0 < i → i < T → f (w i) ≠ w i := by
    intro i hip hiT heq
    by_cases hi_even : i % 2 = 0
    · have h1 : w i = f (w (i - 1)) := by
        have := altWalk_step_odd f g u (n := i - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have := hwinj (a := i - 1) (b := i) (by omega) (by omega) (by rw [← hf (w (i - 1)), ← h1, heq])
      omega
    · have h1 : w (i + 1) = f (w i) := altWalk_step_odd f g u (by omega)
      exact hnoStop i hiT (by rw [h1, heq])
  have hfix_g_lt : ∀ i < T, g (w i) ≠ w i := by
    intro i hiT heq
    by_cases hi_even : i % 2 = 0
    · have h1 : w (i + 1) = g (w i) := altWalk_step_even f g u hi_even
      exact hnoStop i hiT (by rw [h1, heq])
    · have h1 : w i = g (w (i - 1)) := by
        have := altWalk_step_even f g u (n := i - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have := hwinj (a := i - 1) (b := i) (by omega) (by omega) (by rw [← hg (w (i - 1)), ← h1, heq])
      omega
  -- Rule out odd `T`: otherwise `uncoveredSet μ₁' = (uncoveredSet μ₁).erase u |>.erase (w T)` has card 1.
  have hT_even : T % 2 = 0 := by
    by_contra hT_odd
    have hT1 : T % 2 = 1 := by omega
    have hfT : f (w T) = w T := by
      have hstep : w (T + 1) = f (w T) := altWalk_step_odd f g u hT1
      rw [← hstep]; exact hT_stop
    have hgT : g (w T) ≠ w T := by
      intro heq
      have h1 : w T = g (w (T - 1)) := by
        have := altWalk_step_even f g u (n := T - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have := hwinj (a := T - 1) (b := T) (by omega) le_rfl (by rw [← hg (w (T - 1)), ← h1, heq])
      omega
    have hu_ne_wT : u ≠ w T := fun h => by
      have := hwinj (a := 0) (b := T) (by omega) le_rfl h; omega
    have hwT_mem1 : w T ∈ uncoveredSet μ₁ := by simpa [uncoveredSet, f] using hfT
    have hU1' : uncoveredSet μ₁' = ((uncoveredSet μ₁).erase u).erase (w T) := by
      ext x
      simp only [uncoveredSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      change f' x = x ↔ x ≠ w T ∧ x ≠ u ∧ f x = x
      by_cases hxP : x ∈ P
      · simp only [f', hxP, ↓reduceIte]
        rcases Finset.mem_image.mp hxP with ⟨i, hi, rfl⟩
        have hiT : i ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        constructor
        · intro hgx
          rcases Nat.eq_or_lt_of_le hiT with rfl | hlt
          · exact (hgT hgx).elim
          · exact (hfix_g_lt i hlt hgx).elim
        · rintro ⟨h1, h2, hfx⟩
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · exact (h2 rfl).elim
          · rcases Nat.eq_or_lt_of_le hiT with rfl | hlt
            · exact (h1 rfl).elim
            · exact (hfix_f_lt i hip hlt hfx).elim
      · simp only [f', hxP, ↓reduceIte]
        have hx_ne_u : x ≠ u := fun h => hxP (h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
        have hx_ne_wT : x ≠ w T := fun h => hxP (h ▸ Finset.mem_image.mpr ⟨T, Finset.mem_range.mpr (by omega), rfl⟩)
        exact ⟨fun h => ⟨hx_ne_wT, hx_ne_u, h⟩, fun h => h.2.2⟩
    have hcard_lt : (uncoveredSet μ₁').card = 1 := by
      rw [hU1', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu_ne_wT.symm, hwT_mem1⟩),
        Finset.card_erase_of_mem hu1, hcard1]
    have hge3 := (uncoveredSet_card_ge_three hk p hno μ₁' hg1').1
    omega
  -- Now `T` is even (`T ≥ 2`), so `v := w T` satisfies `g v = v`, `f v ≠ v`.
  set v := w T with hv_def
  have hgv : g v = v := by
    have hstep : w (T + 1) = g (w T) := altWalk_step_even f g u hT_even
    rw [hv_def, ← hstep]; exact hT_stop
  have hfv : f v ≠ v := by
    intro heq
    have h1 : w T = f (w (T - 1)) := by
      have := altWalk_step_odd f g u (n := T - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    have := hwinj (a := T - 1) (b := T) (by omega) le_rfl (by rw [← hf (w (T - 1)), ← h1, ← hv_def, heq])
    omega
  have hv_mem2 : v ∈ uncoveredSet μ₂ := by simpa [uncoveredSet, g] using hgv
  have hv_not1 : v ∉ uncoveredSet μ₁ := by simpa [uncoveredSet, f] using hfv
  have hu_memP : u ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hv_memP : v ∈ P := Finset.mem_image.mpr ⟨T, Finset.mem_range.mpr (by omega), rfl⟩
  refine ⟨v, μ₁', μ₂', hv_mem2, hv_not1, hg1', hg2', ?_, ?_⟩
  · ext x
    simp only [uncoveredSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase]
    change f' x = x ↔ x = v ∨ x ≠ u ∧ f x = x
    by_cases hxP : x ∈ P
    · simp only [f', hxP, ↓reduceIte]
      rcases Finset.mem_image.mp hxP with ⟨i, hi, rfl⟩
      have hiT : i ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      constructor
      · intro hgx
        rcases Nat.eq_or_lt_of_le hiT with rfl | hlt
        · exact Or.inl rfl
        · exact (hfix_g_lt i hlt hgx).elim
      · rintro (heqv | ⟨hxu, hfx⟩)
        · rw [heqv]; exact hgv
        · rcases Nat.eq_zero_or_pos i with rfl | hip
          · exact (hxu rfl).elim
          · rcases Nat.eq_or_lt_of_le hiT with rfl | hlt
            · exact (hfv hfx).elim
            · exact (hfix_f_lt i hip hlt hfx).elim
    · simp only [f', hxP, ↓reduceIte]
      have hxu : x ≠ u := fun h => hxP (h ▸ hu_memP)
      have hxv : x ≠ v := fun h => hxP (h ▸ hv_memP)
      exact ⟨fun h => Or.inr ⟨hxu, h⟩, by rintro (rfl | ⟨_, h⟩); exact (hxv rfl).elim; exact h⟩
  · ext x
    simp only [uncoveredSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase]
    change g' x = x ↔ x = u ∨ x ≠ v ∧ g x = x
    by_cases hxP : x ∈ P
    · simp only [g', hxP, ↓reduceIte]
      rcases Finset.mem_image.mp hxP with ⟨i, hi, rfl⟩
      have hiT : i ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      constructor
      · intro hfx
        rcases Nat.eq_zero_or_pos i with rfl | hip
        · exact Or.inl rfl
        · rcases Nat.eq_or_lt_of_le hiT with rfl | hlt
          · exact (hfv hfx).elim
          · exact (hfix_f_lt i hip hlt hfx).elim
      · rintro (hequ | ⟨hxv, hgx⟩)
        · rw [hequ]; exact hfu
        · rcases Nat.eq_or_lt_of_le hiT with rfl | hlt
          · exact (hxv rfl).elim
          · exact (hfix_g_lt i hlt hgx).elim
    · simp only [g', hxP, ↓reduceIte]
      have hxu : x ≠ u := fun h => hxP (h ▸ hu_memP)
      have hxv : x ≠ v := fun h => hxP (h ▸ hv_memP)
      exact ⟨fun h => Or.inr ⟨hxv, h⟩, by rintro (rfl | ⟨_, h⟩); exact (hxu rfl).elim; exact h⟩

/-! ## Section 5: Statements (c5)–(c6) — Replacement Cover of `D(G_k)` and Joint Replacement -/

private theorem insert_erase_triple {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) :
    insert d (({a, b, c} : Finset α).erase a) = {d, b, c} := by
  rw [Finset.erase_insert (by simp [hab, hac])]

/-- **Statement (c5):** For `k ≥ 1`, the three replacement classes of any uncovered triple
`W = {c₀, c₁, c₂}` cover the deficiency set `D(G_k)` (`replacement_disjoint` supplies pairwise
disjointness for `k ≥ 3`). -/
theorem inDeficiency_iff_mem_replacement {k : ℕ} (hk : 1 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    {c₀ c₁ c₂ : Fin (2 * k + 3)} (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) (h20 : c₂ ≠ c₀)
    (hW : uncoveredSet μ₀ = {c₀, c₁, c₂}) (x : Fin (2 * k + 3)) :
    InDeficiency p x ↔
      InReplacement p c₁ c₂ x ∨ InReplacement p c₂ c₀ x ∨ InReplacement p c₀ c₁ x := by
  constructor
  · rintro ⟨μ, hgoodμ, hcardμ, hxμ⟩
    by_cases hxW : x ∈ uncoveredSet μ₀
    · rw [hW] at hxW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
      rcases hxW with rfl | rfl | rfl
      · exact Or.inl ⟨h01, h20.symm, μ₀, hgood, hW⟩
      · exact Or.inr (Or.inl ⟨h12, h01.symm, μ₀, hgood, by rw [hW]; ext y; simp; tauto⟩)
      · exact Or.inr (Or.inr ⟨h20, h12.symm, μ₀, hgood, by rw [hW]; ext y; simp; tauto⟩)
    · obtain ⟨v, _, μ₀', hvW, _, _, hgood0', _, hU0'⟩ :=
        alternating_path_swap (by omega) p hno μ μ₀ hgoodμ hgood hcardμ hxμ hxW
      have hx0 : x ≠ c₀ := fun h => hxW (by rw [hW, h]; simp)
      have hx1 : x ≠ c₁ := fun h => hxW (by rw [hW, h]; simp)
      have hx2 : x ≠ c₂ := fun h => hxW (by rw [hW, h]; simp)
      rw [hW] at hvW hU0'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvW
      rcases hvW with hv | hv | hv
      · left
        refine ⟨hx1, hx2, μ₀', hgood0', ?_⟩
        rw [hU0', hv, insert_erase_triple h01 h20.symm]
      · right; left
        refine ⟨hx2, hx0, μ₀', hgood0', ?_⟩
        have hrot : ({c₀, c₁, c₂} : Finset _) = {c₁, c₂, c₀} := by ext y; simp; tauto
        rw [hU0', hv, hrot, insert_erase_triple h12 h01.symm]
      · right; right
        refine ⟨hx0, hx1, μ₀', hgood0', ?_⟩
        have hrot : ({c₀, c₁, c₂} : Finset _) = {c₂, c₀, c₁} := by ext y; simp; tauto
        rw [hU0', hv, hrot, insert_erase_triple h20 h12.symm]
  · rintro (⟨hx1, hx2, μ, hg, hw⟩ | ⟨hx2, hx0, μ, hg, hw⟩ | ⟨hx0, hx1, μ, hg, hw⟩)
    · refine ⟨μ, hg, ?_, by rw [hw]; simp⟩
      rw [hw, Finset.card_insert_of_notMem (by simp [hx1, hx2]), Finset.card_pair h12]
    · refine ⟨μ, hg, ?_, by rw [hw]; simp⟩
      rw [hw, Finset.card_insert_of_notMem (by simp [hx2, hx0]), Finset.card_pair h20]
    · refine ⟨μ, hg, ?_, by rw [hw]; simp⟩
      rw [hw, Finset.card_insert_of_notMem (by simp [hx0, hx1]), Finset.card_pair h01]

/-- **Statement (c6a):** Joint replacement for two coordinates (`k ≥ 3`): for every
`x ∈ R₀(W)` and `y ∈ R₁(W)`, `{x, y, c₂}` is the uncovered set of a `G_k`-matching and is
oriented `x → y → c₂ → x`. -/
theorem joint_replacement_pair {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    {c₀ c₁ c₂ x y : Fin (2 * k + 3)}
    (hcyc : IsDirectedCycle3 p k c₀ c₁ c₂)
    (hx : InReplacement p c₁ c₂ x) (hy : InReplacement p c₂ c₀ y) :
    x ≠ y ∧
    (∃ μ : Matching (Fin (2 * k + 3)), IsMutualTopKMatching p k μ ∧ uncoveredSet μ = {x, y, c₂}) ∧
    IsDirectedCycle3 p k x y c₂ := by
  have hxy : x ≠ y := fun heq => replacement_disjoint hk p hno hcyc hx (heq ▸ hy)
  rcases hx with ⟨hx1, hx2, μx, hgx, hWx⟩
  rcases hy with ⟨hy2, hy0, μy, hgy, hWy⟩
  have h01 := hcyc.1; have h12 := hcyc.2.1; have h20 := hcyc.2.2.1
  have hex : ∃ μ : Matching (Fin (2 * k + 3)), IsMutualTopKMatching p k μ ∧ uncoveredSet μ = {x, y, c₂} := by
    by_cases hx0 : x = c₀
    · exact ⟨μy, hgy, by rw [hWy, hx0]; ext z; simp; tauto⟩
    · by_cases hy1 : y = c₁
      · exact ⟨μx, hgx, by rw [hWx, hy1]⟩
      · have hcardx : (uncoveredSet μx).card = 3 := by
          rw [hWx, Finset.card_insert_of_notMem (by simp [hx1, hx2]), Finset.card_pair h12]
        have hc1_x : c₁ ∈ uncoveredSet μx := by rw [hWx]; simp
        have hc1_ny : c₁ ∉ uncoveredSet μy := by
          rw [hWy]; simp [Ne.symm hy1, h12, h01.symm]
        obtain ⟨v, μ', _, hv_y, hv_nx, hg', _, hU', _⟩ :=
          alternating_path_swap (by omega) p hno μx μy hgx hgy hcardx hc1_x hc1_ny
        have hrot_x : ({x, c₁, c₂} : Finset _) = {c₁, x, c₂} := by ext z; simp; tauto
        have hU'' : uncoveredSet μ' = {v, x, c₂} := by
          rw [hU', hWx, hrot_x, insert_erase_triple hx1.symm h12]
        rw [hWy] at hv_y; rw [hWx] at hv_nx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_y hv_nx
        have hv_eq_y : v = y := by
          rcases hv_y with hv | hv | hv
          · exact hv
          · exfalso; exact hv_nx (Or.inr (Or.inr hv))
          · exfalso
            have hW' : uncoveredSet μ' = {x, c₂, c₀} := by
              rw [hU'', hv]; ext z; simp; tauto
            have hx_in_R1 : InReplacement p c₂ c₀ x := ⟨hx2, hx0, μ', hg', hW'⟩
            exact replacement_disjoint hk p hno hcyc ⟨hx1, hx2, μx, hgx, hWx⟩ hx_in_R1
        refine ⟨μ', hg', ?_⟩
        rw [hU'', hv_eq_y]; ext z; simp; tauto
  rcases hex with ⟨μ, hg, hW⟩
  have htri := (uncovered_triple_directed_cycle (by omega) p hno μ hg hxy hy2 hx2.symm hW).1
  have hycyc := inReplacement_directed_cycle hk p hno hcyc.rotate ⟨hy2, hy0, μy, hgy, hWy⟩
  have hge : k + 1 ≤ p.partnerRank c₂ y := hycyc.2.2.2.2.1.2.2.1
  have horient : IsDirectedCycle3 p k x y c₂ := by
    rcases htri with h | h
    · exact h
    · have hle : p.partnerRank c₂ y ≤ 3 := h.2.2.2.2.1.2.1
      omega
  exact ⟨hxy, ⟨μ, hg, hW⟩, horient⟩

/-- **Statement (c6b):** Three-coordinate joint replacement on `R₀(W) × R₁(W) × R₂(W)` (`k ≥ 3`):
every triple `(x, y, z) ∈ R₀(W) × R₁(W) × R₂(W)` is uncovered by some `G_k`-matching and
forms a directed 3-cycle `x → y → z → x`. -/
theorem joint_replacement_triple {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    {c₀ c₁ c₂ x y z : Fin (2 * k + 3)}
    (hcyc : IsDirectedCycle3 p k c₀ c₁ c₂)
    (hx : InReplacement p c₁ c₂ x)
    (hy : InReplacement p c₂ c₀ y)
    (hz : InReplacement p c₀ c₁ z) :
    (∃ μ : Matching (Fin (2 * k + 3)), IsMutualTopKMatching p k μ ∧ uncoveredSet μ = {x, y, z}) ∧
    IsDirectedCycle3 p k x y z := by
  have ⟨hxy, ⟨μxy, hgxy, hWxy⟩, hcyc_xy⟩ := joint_replacement_pair hk p hno hcyc hx hy
  have ⟨hzx, ⟨μzx, hgzx, hWzx⟩, _⟩ := joint_replacement_pair hk p hno hcyc.rotate.rotate hz hx
  have hyz : y ≠ z := fun heq => replacement_disjoint hk p hno hcyc.rotate hy (heq ▸ hz)
  have hxcyc := inReplacement_directed_cycle hk p hno hcyc hx
  have h12 := hcyc.2.1
  have hex : ∃ μ : Matching (Fin (2 * k + 3)), IsMutualTopKMatching p k μ ∧ uncoveredSet μ = {x, y, z} := by
    by_cases hy1 : y = c₁
    · exact ⟨μzx, hgzx, by rw [hWzx, hy1]; ext w; simp; tauto⟩
    · by_cases hz2 : z = c₂
      · exact ⟨μxy, hgxy, by rw [hWxy, hz2]⟩
      · have hcardxy : (uncoveredSet μxy).card = 3 := by
          rw [hWxy, Finset.card_insert_of_notMem (by simp [hxy, hx.2.1]), Finset.card_pair hy.1]
        have hc2_xy : c₂ ∈ uncoveredSet μxy := by rw [hWxy]; simp
        have hc2_nzx : c₂ ∉ uncoveredSet μzx := by
          rw [hWzx]; simp [Ne.symm hz2, hx.2.1.symm, h12.symm]
        obtain ⟨v, μ', _, hv_zx, hv_nxy, hg', _, hU', _⟩ :=
          alternating_path_swap (by omega) p hno μxy μzx hgxy hgzx hcardxy hc2_xy hc2_nzx
        have hrot_xy : ({x, y, c₂} : Finset _) = {c₂, x, y} := by ext w; simp; tauto
        have hU'' : uncoveredSet μ' = {v, x, y} := by
          rw [hU', hWxy, hrot_xy, insert_erase_triple hx.2.1.symm hy.1.symm]
        rw [hWzx] at hv_zx; rw [hWxy] at hv_nxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_zx hv_nxy
        have hv_eq_z : v = z := by
          rcases hv_zx with hv | hv | hv
          · exact hv
          · exfalso; exact hv_nxy (Or.inl hv)
          · exfalso
            have hW' : uncoveredSet μ' = {x, y, c₁} := by
              rw [hU'', hv]; ext w; simp; tauto
            have htri' := (uncovered_triple_directed_cycle (by omega) p hno μ' hg' hxy hy1 hx.1.symm hW').1
            have hxy_le : p.partnerRank x y ≤ 3 := hcyc_xy.2.2.2.1.2.1
            have hxc1_le : p.partnerRank x c₁ ≤ 3 := hxcyc.2.2.2.1.2.1
            rcases htri' with h | h
            · have := h.2.2.2.1.2.2.1; omega
            · have := h.2.2.2.1.2.2.1; omega
        refine ⟨μ', hg', ?_⟩
        rw [hU'', hv_eq_z]; ext w; simp; tauto
  rcases hex with ⟨μ, hg, hW⟩
  have htri := (uncovered_triple_directed_cycle (by omega) p hno μ hg hxy hyz hzx hW).1
  have horient : IsDirectedCycle3 p k x y z := by
    rcases htri with h | h
    · exact h
    · have hle : p.partnerRank x y ≤ 3 := hcyc_xy.2.2.2.1.2.1
      have hge : k + 1 ≤ p.partnerRank x y := h.2.2.2.1.2.2.1
      omega
  exact ⟨⟨μ, hg, hW⟩, horient⟩

/-! ## Section 6: Statements (c7)–(c8) — Sum Bounds `|Rᵢ| + |Rⱼ| ≤ 4`, `|D(G_k)| ≤ 6`, and Local Structure -/

/-- **Statement (c7a):** For `k ≥ 3`, any two distinct replacement classes of an uncovered triple
have total cardinality at most `4`: `|R₀(W)| + |R₁(W)| ≤ 4`. -/
theorem card_replacement_pair_sum_le_four {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    {c₀ c₁ c₂ : Fin (2 * k + 3)}
    (hW : uncoveredSet μ₀ = {c₀, c₁, c₂})
    (hcyc : IsDirectedCycle3 p k c₀ c₁ c₂) :
    (replacementFinset p c₁ c₂).card + (replacementFinset p c₂ c₀).card ≤ 4 := by
  classical
  let R0 := replacementFinset p c₁ c₂
  let R1 := replacementFinset p c₂ c₀
  have h01 := hcyc.1; have h12 := hcyc.2.1; have h20 := hcyc.2.2.1
  have hR0_ne : R0.Nonempty := ⟨c₀, by
    simp only [R0, replacementFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h01, h20.symm, μ₀, hgood, hW⟩⟩
  have hR1_ne : R1.Nonempty := ⟨c₁, by
    simp only [R1, replacementFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h12, h01.symm, μ₀, hgood, by rw [hW]; ext y; simp; tauto⟩⟩
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := Finset.exists_max_image R0 (fun x => p.partnerRank c₂ x) hR0_ne
  obtain ⟨ymin, hymin_mem, hymin⟩ := Finset.exists_min_image R1 (fun y => p.partnerRank c₂ y) hR1_ne
  have hxmax_R : InReplacement p c₁ c₂ xmax := by
    simpa [R0, replacementFinset] using hxmax_mem
  have hymin_R : InReplacement p c₂ c₀ ymin := by
    simpa [R1, replacementFinset] using hymin_mem
  have hjoint := (joint_replacement_pair hk p hno hcyc hxmax_R hymin_R).2.2
  have hgap : p.partnerRank c₂ xmax + k ≤ p.partnerRank c₂ ymin := hjoint.2.2.2.2.2.1
  have hymin_le : p.partnerRank c₂ ymin ≤ k + 3 := hjoint.2.2.2.2.2.2.2.2
  -- Bound `R0.card ≤ p.partnerRank c₂ xmax`.
  have hR0_le : R0.card ≤ p.partnerRank c₂ xmax := by
    have hinj : Set.InjOn (fun x => (p.rank c₂ x).val) (R0 : Set (Fin (2 * k + 3))) :=
      fun a _ b _ hab => (p.rank c₂).injective (Fin.ext hab)
    have himg : R0.image (fun x => (p.rank c₂ x).val) ⊆ Finset.range (p.partnerRank c₂ xmax) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      have hle := hxmax x hx
      have hpr : p.partnerRank c₂ x = (p.rank c₂ x).val + 1 := rfl
      simp only [Finset.mem_range]; omega
    calc R0.card = (R0.image (fun x => (p.rank c₂ x).val)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (p.partnerRank c₂ xmax)).card := Finset.card_le_card himg
      _ = p.partnerRank c₂ xmax := Finset.card_range _
  -- Bound `R1.card ≤ k + 4 - p.partnerRank c₂ ymin`.
  have hR1_le : R1.card ≤ k + 4 - p.partnerRank c₂ ymin := by
    have hinj : Set.InjOn (fun y => p.partnerRank c₂ y - p.partnerRank c₂ ymin)
        (R1 : Set (Fin (2 * k + 3))) := by
      intro a ha b hb hab
      have ha_ge := hymin a ha
      have hb_ge := hymin b hb
      dsimp only at hab
      have heq : p.partnerRank c₂ a = p.partnerRank c₂ b := by omega
      have hval : (p.rank c₂ a).val = (p.rank c₂ b).val := by
        simp only [CompleteProfile.partnerRank] at heq; omega
      exact (p.rank c₂).injective (Fin.ext hval)
    have himg : R1.image (fun y => p.partnerRank c₂ y - p.partnerRank c₂ ymin) ⊆
        Finset.range (k + 4 - p.partnerRank c₂ ymin) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨y, hy, rfl⟩
      have hy_R : InReplacement p c₂ c₀ y := by simpa [R1, replacementFinset] using hy
      have hycyc := inReplacement_directed_cycle hk p hno hcyc.rotate hy_R
      have hy_le : p.partnerRank c₂ y ≤ k + 3 := hycyc.2.2.2.2.1.2.2.2
      have hy_ge := hymin y hy
      simp only [Finset.mem_range]; omega
    calc R1.card = (R1.image (fun y => p.partnerRank c₂ y - p.partnerRank c₂ ymin)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (k + 4 - p.partnerRank c₂ ymin)).card := Finset.card_le_card himg
      _ = k + 4 - p.partnerRank c₂ ymin := Finset.card_range _
  change R0.card + R1.card ≤ 4
  omega

/-- **Statement (c7b):** For `k ≥ 3`, if `G_k` has a size-`k` matching (uncovered triple), then
the deficiency set `D(G_k)` has cardinality at most `6`. -/
theorem card_deficiency_le_six {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    (hcard : (uncoveredSet μ₀).card = 3) :
    (deficiencyFinset p).card ≤ 6 := by
  classical
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, hW⟩
  have htri := (uncovered_triple_directed_cycle (by omega) p hno μ₀ hgood hab hbc hac.symm hW).1
  suffices ∀ c₀ c₁ c₂ : Fin (2 * k + 3),
      uncoveredSet μ₀ = {c₀, c₁, c₂} → IsDirectedCycle3 p k c₀ c₁ c₂ →
      (deficiencyFinset p).card ≤ 6 by
    rcases htri with h | h
    · exact this a b c hW h
    · exact this a c b (by rw [hW]; ext y; simp; tauto) h
  intro c₀ c₁ c₂ hW' hcyc
  let R0 := replacementFinset p c₁ c₂
  let R1 := replacementFinset p c₂ c₀
  let R2 := replacementFinset p c₀ c₁
  have hdisj01 : Disjoint R0 R1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    exact replacement_disjoint hk p hno hcyc (by simpa [R0, replacementFinset] using h0)
      (by simpa [R1, replacementFinset] using h1)
  have hdisj12 : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact replacement_disjoint hk p hno hcyc.rotate (by simpa [R1, replacementFinset] using h1)
      (by simpa [R2, replacementFinset] using h2)
  have hdisj20 : Disjoint R2 R0 := by
    rw [Finset.disjoint_left]
    intro x h2 h0
    exact replacement_disjoint hk p hno hcyc.rotate.rotate (by simpa [R2, replacementFinset] using h2)
      (by simpa [R0, replacementFinset] using h0)
  have hunion : deficiencyFinset p = R0 ∪ R1 ∪ R2 := by
    ext x
    simp only [deficiencyFinset, R0, R1, R2, replacementFinset, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inDeficiency_iff_mem_replacement (by omega) p hno μ₀ hgood hcyc.1 hcyc.2.1 hcyc.2.2.1 hW' x]
    tauto
  have hcardD : (deficiencyFinset p).card = R0.card + R1.card + R2.card := by
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj20.symm, hdisj12⟩),
      Finset.card_union_of_disjoint hdisj01]
  have hW1 : uncoveredSet μ₀ = {c₁, c₂, c₀} := by rw [hW']; ext y; simp; tauto
  have hW2 : uncoveredSet μ₀ = {c₂, c₀, c₁} := by rw [hW']; ext y; simp; tauto
  have s01 : R0.card + R1.card ≤ 4 := card_replacement_pair_sum_le_four hk p hno μ₀ hgood hW' hcyc
  have s12 : R1.card + R2.card ≤ 4 := card_replacement_pair_sum_le_four hk p hno μ₀ hgood hW1 hcyc.rotate
  have s20 : R2.card + R0.card ≤ 4 := card_replacement_pair_sum_le_four hk p hno μ₀ hgood hW2 hcyc.rotate.rotate
  omega

/-- **Statement (c8a):** For `k ≥ 3`, there is no `G_k`-edge between distinct replacement classes. -/
theorem no_edge_between_replacements {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    {c₀ c₁ c₂ x y : Fin (2 * k + 3)}
    (hcyc : IsDirectedCycle3 p k c₀ c₁ c₂)
    (hx : InReplacement p c₁ c₂ x) (hy : InReplacement p c₂ c₀ y) :
    ¬ (mutualTopKGraph p k).Adj x y :=
  (joint_replacement_pair hk p hno hcyc hx hy).2.2.not_adj.1

/-- **Statement (c8b):** For `k ≥ 3`, no vertex `u` is adjacent in `G_k` to both a vertex of
`R₀(W)` and a vertex of `R₁(W)`. -/
theorem no_common_neighbor_between_replacements {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    {c₀ c₁ c₂ x y u : Fin (2 * k + 3)}
    (hcyc : IsDirectedCycle3 p k c₀ c₁ c₂)
    (hx : InReplacement p c₁ c₂ x) (hy : InReplacement p c₂ c₀ y)
    (hux : (mutualTopKGraph p k).Adj x u) (huy : (mutualTopKGraph p k).Adj y u) : False := by
  have ⟨hxy, ⟨μxy, hgxy, hWxy⟩, _⟩ := joint_replacement_pair hk p hno hcyc hx hy
  exact no_common_neighbor_of_uncovered_triple hk p hno μxy hgxy hxy hy.1 hx.2.1.symm hWxy hux huy

/-- **Statement (c8c):** For `k ≥ 3`, if two vertices `x, x'` in the same replacement class
`R₀(W)` are adjacent in `G_k`, then `R₀(W)` has cardinality `3` and forms an isolated triangle
(`C_3`) component of `G_k`. -/
theorem adj_in_replacement_isolated_triangle {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    {c₀ c₁ c₂ x x' : Fin (2 * k + 3)}
    (hcyc : IsDirectedCycle3 p k c₀ c₁ c₂)
    (hx : InReplacement p c₁ c₂ x) (hx' : InReplacement p c₁ c₂ x')
    (hadj : (mutualTopKGraph p k).Adj x x') :
    ∃ v : Fin (2 * k + 3),
      v ≠ x ∧ v ≠ x' ∧
      replacementFinset p c₁ c₂ = {x, x', v} ∧
      (mutualTopKGraph p k).Adj x' v ∧
      (mutualTopKGraph p k).Adj x v ∧
      ∀ u ∈ ({x, x', v} : Finset (Fin (2 * k + 3))),
        ∀ z : Fin (2 * k + 3), (mutualTopKGraph p k).Adj u z →
          z ∈ ({x, x', v} : Finset (Fin (2 * k + 3))) := by
  classical
  have h12 := hcyc.2.1
  rcases hx with ⟨hx1, hx2, μx, hgx, hWx⟩
  rcases hx' with ⟨hx'1, hx'2, μx', hgx', hWx'⟩
  have hxx' : x ≠ x' := hadj.1
  have ⟨hvR, hvx⟩ := neighbor_mate_inReplacement (by omega) p hno μx hgx hx1 h12 hx2.symm hWx hadj
  set v := μx.val x' with hv_def
  have hx'NotW : x' ∉ uncoveredSet μx := by rw [hWx]; simp [hxx'.symm, hx'1, hx'2]
  have hvx' : v ≠ x' := by simpa [uncoveredSet, ← hv_def] using hx'NotW
  have hadj_x'v : (mutualTopKGraph p k).Adj x' v := by
    refine ⟨hvx'.symm, hgx x' hvx', ?_⟩
    have hv_mu : μx.val v = x' := μx.2 x'
    have hne : μx.val v ≠ v := by rw [hv_mu]; exact hvx'.symm
    simpa [hv_mu] using hgx v hne
  have ⟨hwR, hwx'⟩ := neighbor_mate_inReplacement (by omega) p hno μx' hgx' hx'1 h12 hx'2.symm hWx'
    ((mutualTopKGraph p k).symm hadj)
  set w := μx'.val x with hw_def
  have hxNotW' : x ∉ uncoveredSet μx' := by rw [hWx']; simp [hxx', hx1, hx2]
  have hwx : w ≠ x := by simpa [uncoveredSet, ← hw_def] using hxNotW'
  have hadj_xw : (mutualTopKGraph p k).Adj x w := by
    refine ⟨hwx.symm, hgx' x hwx, ?_⟩
    have hw_mu : μx'.val w = x := μx'.2 x
    have hne : μx'.val w ≠ w := by rw [hw_mu]; exact hwx.symm
    simpa [hw_mu] using hgx' w hne
  have hsub : ({x, x', v} : Finset (Fin (2 * k + 3))) ⊆ replacementFinset p c₁ c₂ := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [replacementFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl | rfl
    · exact ⟨hx1, hx2, μx, hgx, hWx⟩
    · exact ⟨hx'1, hx'2, μx', hgx', hWx'⟩
    · exact hvR
  have hcard3 : ({x, x', v} : Finset (Fin (2 * k + 3))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxx', hvx.symm]), Finset.card_pair hvx'.symm]
  have hRle := card_replacement_le_three hk p hno hcyc
  have hReq : replacementFinset p c₁ c₂ = {x, x', v} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hw_mem : w ∈ ({x, x', v} : Finset (Fin (2 * k + 3))) := by
    rw [← hReq]; simp [replacementFinset, hwR]
  have hw_eq_v : w = v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with h | h | h
    · exact (hwx h).elim
    · exact (hwx' h).elim
    · exact h
  have hadj_xv : (mutualTopKGraph p k).Adj x v := hw_eq_v ▸ hadj_xw
  refine ⟨v, hvx, hvx', hReq, hadj_x'v, hadj_xv, ?_⟩
  intro u hu z huz
  have huR : InReplacement p c₁ c₂ u := by
    have : u ∈ replacementFinset p c₁ c₂ := hReq.symm ▸ hu
    simpa [replacementFinset] using this
  have huD : InDeficiency p u := by
    rcases huR with ⟨h1, h2, μu, hgu, hWu⟩
    refine ⟨μu, hgu, ?_, by rw [hWu]; simp⟩
    rw [hWu, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h12]
  have hdeg := deg_le_two_of_inDeficiency hk p hno huD
  by_contra hznot
  let N := Finset.univ.filter ((mutualTopKGraph p k).Adj u)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  have hcard_ge3 : 3 ≤ N.card := by
    rcases hu with rfl | rfl | rfl
    · have hsubN : ({x', v, z} : Finset _) ⊆ N := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ht with rfl | rfl | rfl; exact hadj; exact hadj_xv; exact huz
      have hzx' : x' ≠ z := fun h => hznot (by simp [← h])
      have hzv : v ≠ z := fun h => hznot (by simp [← h])
      calc 3 = ({x', v, z} : Finset _).card := by
            rw [Finset.card_insert_of_notMem (by simp [hvx'.symm, hzx']), Finset.card_pair hzv]
        _ ≤ N.card := Finset.card_le_card hsubN
    · have hsubN : ({x, v, z} : Finset _) ⊆ N := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ht with rfl | rfl | rfl; exact (mutualTopKGraph p k).symm hadj; exact hadj_x'v; exact huz
      have hzx : x ≠ z := fun h => hznot (by simp [← h])
      have hzv : v ≠ z := fun h => hznot (by simp [← h])
      calc 3 = ({x, v, z} : Finset _).card := by
            rw [Finset.card_insert_of_notMem (by simp [hvx.symm, hzx]), Finset.card_pair hzv]
        _ ≤ N.card := Finset.card_le_card hsubN
    · have hsubN : ({x, x', z} : Finset _) ⊆ N := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ht with rfl | rfl | rfl
        · exact (mutualTopKGraph p k).symm hadj_xv
        · exact (mutualTopKGraph p k).symm hadj_x'v
        · exact huz
      have hzx : x ≠ z := fun h => hznot (by simp [← h])
      have hzx' : x' ≠ z := fun h => hznot (by simp [← h])
      calc 3 = ({x, x', z} : Finset _).card := by
            rw [Finset.card_insert_of_notMem (by simp [hxx', hzx]), Finset.card_pair hzx']
        _ ≤ N.card := Finset.card_le_card hsubN
  change N.card ≤ 2 at hdeg
  omega

/-! ## Section 7: Statement (d1) — Edge Bound and Equality Core Structure when `ν(G_k) = k` -/

private theorem degree_eq_filter_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = (Finset.univ.filter (G.Adj v)).card := by
  have h : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
    ext x; simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]

/-- **Statement (d1a):** For `k ≥ 3`, if a NO-instance profile `p` on `K_{2k + 3}` has a
`G_k`-matching `μ₀` leaving `W = uncoveredSet μ₀` of size `3`, and `S = D(G_k) \ W`, then
`2 |E(G_k)| + (k - 3) |S| ≤ 2 k^2` (in particular `|E(G_k)| ≤ k^2`). -/
theorem edge_bound_of_uncovered_triple {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    (hcard : (uncoveredSet μ₀).card = 3) :
    2 * (mutualTopKGraph p k).edgeFinset.card +
      (k - 3) * (deficiencyFinset p \ uncoveredSet μ₀).card ≤ 2 * k * k ∧
    (mutualTopKGraph p k).edgeFinset.card ≤ k * k := by
  classical
  let G := mutualTopKGraph p k
  let W := uncoveredSet μ₀
  let D := deficiencyFinset p
  let S := D \ W
  let M := Finset.univ \ W
  have hW_sub_D : W ⊆ D := fun x hx => by
    simp only [D, deficiencyFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨μ₀, hgood, hcard, hx⟩
  have hS_sub_M : S ⊆ M := fun x hx => by
    simp only [S, M, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have hM_card : M.card = 2 * k := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    rw [Finset.card_univ, Fintype.card_fin] at this
    change W.card = 3 at hcard
    change M.card + W.card = 2 * k + 3 at this
    omega
  have hS_card_le : S.card ≤ 2 * k := by
    calc S.card ≤ M.card := Finset.card_le_card hS_sub_M
      _ = 2 * k := hM_card
  have hD_card : D.card = S.card + 3 := by
    have := Finset.card_sdiff_add_card_eq_card hW_sub_D
    change W.card = 3 at hcard
    change S.card + W.card = D.card at this
    omega
  -- Step 1: `∑ c ∈ W, G.degree c ≤ S.card`.
  have hsumW : ∑ c ∈ W, G.degree c ≤ S.card := by
    rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, hW⟩
    have htri := (uncovered_triple_directed_cycle (by omega) p hno μ₀ hgood hab hbc hac.symm hW).1
    suffices ∀ c₀ c₁ c₂ : Fin (2 * k + 3),
        uncoveredSet μ₀ = {c₀, c₁, c₂} → IsDirectedCycle3 p k c₀ c₁ c₂ →
        ∑ x ∈ W, G.degree x ≤ S.card by
      rcases htri with h | h
      · exact this a b c hW h
      · exact this a c b (by rw [hW]; ext y; simp; tauto) h
    intro c₀ c₁ c₂ hW' hcyc
    have h01 := hcyc.1; have h12 := hcyc.2.1; have h20 := hcyc.2.2.1
    let R0 := replacementFinset p c₁ c₂
    let R1 := replacementFinset p c₂ c₀
    let R2 := replacementFinset p c₀ c₁
    have hdisj01 : Disjoint R0 R1 := Finset.disjoint_left.mpr fun x h0 h1 =>
      replacement_disjoint hk p hno hcyc (by simpa [R0, replacementFinset] using h0)
        (by simpa [R1, replacementFinset] using h1)
    have hdisj12 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun x h1 h2 =>
      replacement_disjoint hk p hno hcyc.rotate (by simpa [R1, replacementFinset] using h1)
        (by simpa [R2, replacementFinset] using h2)
    have hdisj20 : Disjoint R2 R0 := Finset.disjoint_left.mpr fun x h2 h0 =>
      replacement_disjoint hk p hno hcyc.rotate.rotate (by simpa [R2, replacementFinset] using h2)
        (by simpa [R0, replacementFinset] using h0)
    have hunion : D = R0 ∪ R1 ∪ R2 := by
      ext x
      simp only [D, deficiencyFinset, R0, R1, R2, replacementFinset, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rw [inDeficiency_iff_mem_replacement (by omega) p hno μ₀ hgood h01 h12 h20 hW' x, or_assoc]
    have hD_sum : D.card = R0.card + R1.card + R2.card := by
      rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj20.symm, hdisj12⟩),
        Finset.card_union_of_disjoint hdisj01]
    have hW1 : uncoveredSet μ₀ = {c₁, c₂, c₀} := by
      rw [hW']; ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    have hW2 : uncoveredSet μ₀ = {c₂, c₀, c₁} := by
      rw [hW']; ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    have hd0 : G.degree c₀ ≤ R0.card - 1 := by
      rw [degree_eq_filter_card]
      exact (deg_le_two_of_uncovered_triple hk p hno μ₀ hgood h01 h12 h20 hW').1
    have hd1 : G.degree c₁ ≤ R1.card - 1 := by
      rw [degree_eq_filter_card]
      exact (deg_le_two_of_uncovered_triple hk p hno μ₀ hgood h12 h20 h01 hW1).1
    have hd2 : G.degree c₂ ≤ R2.card - 1 := by
      rw [degree_eq_filter_card]
      exact (deg_le_two_of_uncovered_triple hk p hno μ₀ hgood h20 h01 h12 hW2).1
    have hr0 : 1 ≤ R0.card := Finset.card_pos.mpr ⟨c₀, by
      simp only [R0, replacementFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h01, h20.symm, μ₀, hgood, hW'⟩⟩
    have hr1 : 1 ≤ R1.card := Finset.card_pos.mpr ⟨c₁, by
      simp only [R1, replacementFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h12, h01.symm, μ₀, hgood, hW1⟩⟩
    have hr2 : 1 ≤ R2.card := Finset.card_pos.mpr ⟨c₂, by
      simp only [R2, replacementFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h20, h12.symm, μ₀, hgood, hW2⟩⟩
    have hsum_eq : ∑ x ∈ W, G.degree x = G.degree c₀ + G.degree c₁ + G.degree c₂ := by
      change ∑ x ∈ uncoveredSet μ₀, G.degree x = _
      rw [hW', Finset.sum_insert (by simp [h01, h20.symm]), Finset.sum_pair h12]
      omega
    omega
  -- Step 2: `∑ v ∈ S, G.degree v ≤ 2 * S.card`.
  have hsumS : ∑ v ∈ S, G.degree v ≤ 2 * S.card := by
    calc ∑ v ∈ S, G.degree v ≤ ∑ _v ∈ S, 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [degree_eq_filter_card]
          have hvD : InDeficiency p v := by
            have := (Finset.mem_sdiff.mp hv).1
            simpa [D, deficiencyFinset] using this
          exact deg_le_two_of_inDeficiency hk p hno hvD
      _ = 2 * S.card := by simp [mul_comm]
  -- Step 3: `∑ u ∈ M \ S, G.degree u ≤ k * (2 * k - S.card)`.
  have hMS_card : (M \ S).card = 2 * k - S.card := by
    have := Finset.card_sdiff_add_card_eq_card hS_sub_M
    omega
  have hsumMS : ∑ u ∈ M \ S, G.degree u ≤ k * (2 * k - S.card) := by
    calc ∑ u ∈ M \ S, G.degree u ≤ ∑ _u ∈ M \ S, k := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [degree_eq_filter_card]
          exact mutualTopKGraph_deg_le p k u
      _ = k * (M \ S).card := by simp [mul_comm]
      _ = k * (2 * k - S.card) := by rw [hMS_card]
  -- Step 4: Partition `Finset.univ = W ∪ S ∪ (M \ S)` and apply handshaking.
  have hhand : ∑ v : Fin (2 * k + 3), G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hpart1 : ∑ v : Fin (2 * k + 3), G.degree v =
      (∑ c ∈ W, G.degree c) + ∑ u ∈ M, G.degree u := by
    have hunion : W ∪ M = Finset.univ := by
      ext x; simp only [M, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint W M := disjoint_sdiff_self_right
    rw [← hunion, Finset.sum_union hdisj]
  have hpart2 : ∑ u ∈ M, G.degree u = (∑ v ∈ S, G.degree v) + ∑ u ∈ M \ S, G.degree u := by
    have hunion : S ∪ (M \ S) = M := Finset.union_sdiff_of_subset hS_sub_M
    have hdisj : Disjoint S (M \ S) := disjoint_sdiff_self_right
    rw [← Finset.sum_union hdisj, hunion]
  have hdeg_tot : 2 * G.edgeFinset.card ≤ 3 * S.card + k * (2 * k - S.card) := by
    omega
  have halg : 3 * S.card + (k - 3) * S.card + k * (2 * k - S.card) = 2 * k * k := by
    have h1 : 3 * S.card + (k - 3) * S.card = k * S.card := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hk]
    rw [h1, ← Nat.mul_add, Nat.add_sub_cancel' hS_card_le]
    ring
  have hmain : 2 * G.edgeFinset.card + (k - 3) * S.card ≤ 2 * k * k := by omega
  exact ⟨hmain, by change G.edgeFinset.card ≤ k * k; rw [Nat.mul_assoc] at hmain; omega⟩

/-- **Statement (d1b):** Equality structure when `k ≥ 4` and `ν(G_k) = k`: if `|E(G_k)| = k^2`,
then `D(G_k) = W` (size `3`), every vertex of `W` is isolated in `G_k`, and `G_k[V \ W]` is
`k`-regular. -/
theorem equality_structure_of_uncovered_triple {k : ℕ} (hk : 4 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    (hcard : (uncoveredSet μ₀).card = 3)
    (heq : (mutualTopKGraph p k).edgeFinset.card = k * k) :
    let W := uncoveredSet μ₀
    let M := Finset.univ \ W
    deficiencyFinset p = W ∧
    (∀ c ∈ W, ∀ z : Fin (2 * k + 3), ¬ (mutualTopKGraph p k).Adj c z) ∧
    M.card = 2 * k ∧
    (∀ u : {x : Fin (2 * k + 3) // x ∈ M},
      (Finset.univ.filter ((mutualTopKOn p k M).Adj u)).card = k) := by
  classical
  intro W M
  let G := mutualTopKGraph p k
  have hbound := (edge_bound_of_uncovered_triple (by omega) p hno μ₀ hgood hcard).1
  change 2 * G.edgeFinset.card + (k - 3) * (deficiencyFinset p \ W).card ≤ 2 * k * k at hbound
  change G.edgeFinset.card = k * k at heq
  have hS0 : (deficiencyFinset p \ W).card = 0 := by
    have hmul : (k - 3) * (deficiencyFinset p \ W).card = 0 := by
      rw [heq, Nat.mul_assoc] at hbound; omega
    rcases Nat.mul_eq_zero.mp hmul with h | h
    · omega
    · exact h
  have hW_sub_D : W ⊆ deficiencyFinset p := fun x hx => by
    simp only [deficiencyFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨μ₀, hgood, hcard, hx⟩
  have hDW : deficiencyFinset p = W := by
    have hEmpty : deficiencyFinset p \ W = ∅ := Finset.card_eq_zero.mp hS0
    have := Finset.union_sdiff_of_subset hW_sub_D
    rw [hEmpty, Finset.union_empty] at this
    exact this.symm
  -- Every vertex of `W` is isolated in `G_k`.
  have hW_iso : ∀ c ∈ W, ∀ z : Fin (2 * k + 3), ¬ G.Adj c z := by
    rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, hW⟩
    intro x hx z hadj
    have hmat_inD : ∀ {c₀ c₁ c₂ : Fin (2 * k + 3)}, c₀ ≠ c₁ → c₁ ≠ c₂ → c₂ ≠ c₀ →
        uncoveredSet μ₀ = {c₀, c₁, c₂} → G.Adj c₀ z → False := by
      intro c₀ c₁ c₂ h01 h12 h20 hW' hcz
      have ⟨hvR, hv0⟩ := neighbor_mate_inReplacement (by omega) p hno μ₀ hgood h01 h12 h20 hW' hcz
      have hvD : μ₀.val z ∈ deficiencyFinset p := by
        simp only [deficiencyFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hvR with ⟨h1, h2, μ', hg', hW''⟩
        refine ⟨μ', hg', ?_, by rw [hW'']; simp⟩
        rw [hW'', Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h12]
      rw [hDW] at hvD
      have hvW : μ₀.val z ∈ ({c₀, c₁, c₂} : Finset _) := by rwa [← hW']
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvW
      rcases hvW with h | h | h
      · exact hv0 h
      · exact hvR.1 h
      · exact hvR.2.1 h
    have hx' : x ∈ ({a, b, c} : Finset _) := by rwa [← hW]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact hmat_inD hab hbc hac.symm hW hadj
    · exact hmat_inD hbc hac.symm hab (by rw [hW]; ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hadj
    · exact hmat_inD hac.symm hab hbc (by rw [hW]; ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hadj
  have hM_card : M.card = 2 * k := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    rw [Finset.card_univ, Fintype.card_fin] at this
    change W.card = 3 at hcard
    change M.card + W.card = 2 * k + 3 at this
    omega
  -- Sum of degrees on `M` is `2k^2`, with each `≤ k`, so every `u ∈ M` has `G.degree u = k`.
  have hsumM : ∑ u ∈ M, G.degree u = ∑ _u ∈ M, k := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hunion : W ∪ M = Finset.univ := by
      ext x; simp only [M, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint W M := disjoint_sdiff_self_right
    have hWzero : ∑ c ∈ W, G.degree c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [degree_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _; exact hW_iso c hc z
    have h1 : ∑ v : Fin (2 * k + 3), G.degree v = ∑ u ∈ M, G.degree u := by
      rw [← hunion, Finset.sum_union hdisj, hWzero, zero_add]
    rw [← h1, hhand, heq, Finset.sum_const, smul_eq_mul, hM_card]
    ring
  have hdegM : ∀ u ∈ M, G.degree u = k := by
    have hle : ∀ u ∈ M, G.degree u ≤ k := fun u _ => by
      rw [degree_eq_filter_card]; exact mutualTopKGraph_deg_le p k u
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsumM
  refine ⟨hDW, hW_iso, hM_card, ?_⟩
  intro u
  have hdu : (Finset.univ.filter (G.Adj u.val)).card = k := by
    rw [← degree_eq_filter_card]; exact hdegM u.val u.property
  have hbij : (Finset.univ.filter ((mutualTopKOn p k M).Adj u)).card =
      (Finset.univ.filter (G.Adj u.val)).card := by
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mutualTopKOn, G, mutualTopKGraph] at hv ⊢
      exact ⟨fun heq => hv.1 (Subtype.ext heq), hv.2.1, hv.2.2⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hyM : y ∈ M := by
        simp only [M, Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hyW; exact hW_iso y hyW u.val (G.symm hy)
      refine ⟨⟨y, hyM⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mutualTopKOn, G, mutualTopKGraph] at hy ⊢
      exact ⟨fun heq => hy.1 (congrArg Subtype.val heq), hy.2.1, hy.2.2⟩
  omega

/-! ## Section 8: Statement (d2) — KNOWN Berge (1958) Deficiency Cut Helper from `SimpleGraph.tutte` -/

/-- Graph join `G + K_3` on `Fin N ⊕ Fin 3`: the three added vertices are universal. -/
private def joinK3 {N : ℕ} (G : SimpleGraph (Fin N)) : SimpleGraph (Fin N ⊕ Fin 3) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr a, Sum.inr b => a ≠ b
  symm := by
    rintro (u | a) (v | b) h
    · exact G.symm h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := by
    rintro (u | a) h
    · exact G.loopless u h
    · exact h rfl

/-- **Statement (d2) (KNOWN helper, Berge 1958):** Specialization of the Berge–Tutte deficiency
theorem to `ν(G) ≤ k - 1` on `2k + 3` vertices, formalized from Mathlib's `SimpleGraph.tutte`.
If every acceptable matching of `G` on `Fin (2 * k + 3)` leaves at least `4` vertices uncovered
(i.e. `ν(G) ≤ k - 1`), then there exists `S : Finset (Fin (2 * k + 3))` such that `G - S` has
at least `S.card + 5` odd connected components. -/
theorem exists_tutte_berge_cut_of_no_size_k_matching {k : ℕ}
    (G : SimpleGraph (Fin (2 * k + 3)))
    (hnoM : ∀ μ : Matching (Fin (2 * k + 3)), IsAcceptable G μ → 4 ≤ (uncoveredSet μ).card) :
    ∃ S : Finset (Fin (2 * k + 3)),
      S.card + 5 ≤ (((⊤ : G.Subgraph).deleteVerts (S : Set (Fin (2 * k + 3)))).coe).oddComponents.ncard := by
  classical
  let G' := joinK3 G
  -- Step 1: `G'` has no perfect matching.
  have hnoPM : ¬ ∃ M : G'.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hMpm⟩
    have hex_mate : ∀ x : Fin (2 * k + 3) ⊕ Fin 3, ∃! y, M.Adj x y :=
      fun x => hMpm.1 (hMpm.2 x)
    choose mate hmate_adj hmate_uniq using hex_mate
    have hmate_invol : ∀ x, mate (mate x) = x := fun x =>
      (hmate_uniq (mate x) x (M.symm (hmate_adj x))).symm
    let f : Fin (2 * k + 3) → Fin (2 * k + 3) := fun v =>
      match mate (Sum.inl v) with
      | Sum.inl w => w
      | Sum.inr _ => v
    have hf_inv : Function.Involutive f := by
      intro v
      dsimp only [f]
      cases hm : mate (Sum.inl v) with
      | inl w =>
        have hw : mate (Sum.inl w) = Sum.inl v := by rw [← hm, hmate_invol]
        simp [hw]
      | inr a =>
        simp [hm]
    let μ : Matching (Fin (2 * k + 3)) := ⟨hf_inv.toPerm, hf_inv⟩
    have hacc : IsAcceptable G μ := by
      intro v
      by_cases hfix : μ.val v = v
      · exact Or.inl hfix
      · right
        change f v ≠ v at hfix
        change G.Adj v (f v)
        dsimp only [f] at hfix ⊢
        cases hm : mate (Sum.inl v) with
        | inl w =>
          have hadj : G'.Adj (Sum.inl v) (Sum.inl w) := M.adj_sub (hm ▸ hmate_adj (Sum.inl v))
          exact hadj
        | inr a =>
          simp [hm] at hfix
    have hcard_le3 : (uncoveredSet μ).card ≤ 3 := by
      have hinj : Set.InjOn (fun v => mate (Sum.inl v)) (uncoveredSet μ : Set (Fin (2 * k + 3))) := by
        intro u _ v _ huv
        have := congrArg mate huv
        rw [hmate_invol, hmate_invol] at this
        exact Sum.inl.inj this
      have himg : (uncoveredSet μ).image (fun v => mate (Sum.inl v)) ⊆
          (Finset.univ : Finset (Fin 3)).image Sum.inr := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        have hfv : f v = v := by simpa [uncoveredSet, μ] using hv
        dsimp only [f] at hfv
        cases hm : mate (Sum.inl v) with
        | inl w =>
          have hadj : G'.Adj (Sum.inl v) (Sum.inl w) := M.adj_sub (hm ▸ hmate_adj (Sum.inl v))
          rw [hm] at hfv; dsimp only at hfv; rw [hfv] at hadj
          exact (G.loopless v hadj).elim
        | inr a =>
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      calc (uncoveredSet μ).card
          = ((uncoveredSet μ).image (fun v => mate (Sum.inl v))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset (Fin 3)).image Sum.inr).card := Finset.card_le_card himg
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
        _ = 3 := by simp
    have hge4 := hnoM μ hacc
    omega
  -- Step 2: Apply Mathlib's `SimpleGraph.tutte` to get a Tutte violator `U` in `G'`.
  have hexViol : ∃ U : Set (Fin (2 * k + 3) ⊕ Fin 3), G'.IsTutteViolator U := by
    by_contra hall; push_neg at hall
    exact hnoPM (SimpleGraph.tutte.mpr hall)
  rcases hexViol with ⟨U, hviol⟩
  let Hsub' := (⊤ : G'.Subgraph).deleteVerts U
  let H' : SimpleGraph Hsub'.verts := Hsub'.coe
  set t : ℕ := U.ncard
  set q : ℕ := H'.oddComponents.ncard
  have htq : t < q := hviol
  -- Step 3: Parity forces `t + 2 ≤ q`.
  have hcardV' : Fintype.card (Fin (2 * k + 3) ⊕ Fin 3) = 2 * k + 6 := by
    simp [Fintype.card_sum]
  have hH'_card : Nat.card Hsub'.verts = 2 * k + 6 - t := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hu_fin : U.toFinset.card = t := by rw [← Set.ncard_eq_toFinset_card']
    have hfilt : (Finset.univ.filter fun s : Fin (2 * k + 3) ⊕ Fin 3 => s ∈ Hsub'.verts) =
        Finset.univ \ U.toFinset := by
      ext s; simp [Hsub', SimpleGraph.Subgraph.deleteVerts]
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardV', hu_fin]
  have ht_le : t ≤ 2 * k + 6 := by
    rw [show t = U.toFinset.card from Set.ncard_eq_toFinset_card' U]
    exact le_trans (Finset.card_le_univ _) (by rw [hcardV'])
  have hq_parity : Odd q ↔ Odd t := by
    have h1 := SimpleGraph.odd_ncard_oddComponents (G := H')
    rw [hH'_card] at h1
    change Odd q ↔ Odd (2 * k + 6 - t) at h1
    rw [h1]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨k + 2 - m, by omega⟩
    · rintro ⟨m, hm⟩; exact ⟨k + 2 - m, by omega⟩
  have ht2_le_q : t + 2 ≤ q := by
    by_contra hlt
    have hqe : q = t + 1 := by omega
    rw [hqe] at hq_parity
    rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
    · obtain ⟨r, hr⟩ := hq_parity.mp ⟨m, by omega⟩; omega
    · obtain ⟨r, hr⟩ := hq_parity.mpr ⟨m, hm⟩; omega
  -- Step 4: All three universal vertices `Sum.inr a` must lie in `U`.
  have hinr_mem : ∀ a : Fin 3, Sum.inr a ∈ U := by
    intro a
    by_contra haNot
    have hx0_mem : (Sum.inr a : Fin (2 * k + 3) ⊕ Fin 3) ∈ Hsub'.verts := by
      simp [Hsub', SimpleGraph.Subgraph.deleteVerts, haNot]
    let x0 : Hsub'.verts := ⟨Sum.inr a, hx0_mem⟩
    have hreach_all : ∀ y : Hsub'.verts, H'.Reachable x0 y := by
      intro y
      by_cases hy : y = x0
      · rw [hy]
      · have hne : y.val ≠ Sum.inr a := fun h => hy (Subtype.ext h)
        have hadjG' : G'.Adj (Sum.inr a) y.val := by
          cases hvy : y.val with
          | inl u => trivial
          | inr b => exact fun h => hne (by rw [hvy, h])
        have hadjH' : H'.Adj x0 y := ⟨x0.property, y.property, hadjG'⟩
        exact hadjH'.reachable
    have hsub : Subsingleton H'.ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | h y₁ =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | h y₂ =>
          exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach_all y₁).symm.trans (hreach_all y₂))
    have hq_le1 : q ≤ 1 := by
      change H'.oddComponents.ncard ≤ 1
      calc H'.oddComponents.ncard ≤ (Set.univ : Set H'.ConnectedComponent).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = Fintype.card H'.ConnectedComponent := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        _ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  -- Step 5: Restrict `U` to `S ⊆ Fin (2 * k + 3)` and transport odd components across `H ≃g H'`.
  let S : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun v => Sum.inl v ∈ U
  have ht_eq : t = S.card + 3 := by
    have hUeq : U.toFinset = S.image Sum.inl ∪ (Finset.univ : Finset (Fin 3)).image Sum.inr := by
      ext x
      cases x with
      | inl v => simp [S]
      | inr a => simp [hinr_mem a]
    have hdisj : Disjoint (S.image Sum.inl) ((Finset.univ : Finset (Fin 3)).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨v, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a, _, h⟩
      exact Sum.inl_ne_inr h.symm
    rw [show t = U.toFinset.card from Set.ncard_eq_toFinset_card' U, hUeq,
      Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
    simp
  let Hsub := (⊤ : G.Subgraph).deleteVerts (S : Set (Fin (2 * k + 3)))
  let H : SimpleGraph Hsub.verts := Hsub.coe
  have hmem_iff : ∀ v : Fin (2 * k + 3), v ∈ Hsub.verts ↔ (Sum.inl v : Fin (2 * k + 3) ⊕ Fin 3) ∈ Hsub'.verts := by
    intro v
    simp [Hsub, Hsub', S, SimpleGraph.Subgraph.deleteVerts]
  have hnot_inr : ∀ x : Hsub'.verts, ∃ v : Fin (2 * k + 3), x.val = Sum.inl v := by
    rintro ⟨u | a, hx⟩
    · exact ⟨u, rfl⟩
    · exfalso; simp [Hsub', SimpleGraph.Subgraph.deleteVerts] at hx; exact hx (hinr_mem a)
  let eEquiv : Hsub.verts ≃ Hsub'.verts :=
    { toFun := fun v => ⟨Sum.inl v.val, (hmem_iff v.val).mp v.property⟩
      invFun := fun x =>
        match hx : x.val with
        | Sum.inl v => ⟨v, (hmem_iff v).mpr (hx ▸ x.property)⟩
        | Sum.inr a => False.elim (by
            have := x.property; rw [hx] at this
            simp [Hsub', SimpleGraph.Subgraph.deleteVerts] at this
            exact this (hinr_mem a))
      left_inv := fun v => by simp
      right_inv := fun x => by
        rcases x with ⟨u | a, hx⟩
        · simp
        · exfalso; simp [Hsub', SimpleGraph.Subgraph.deleteVerts] at hx; exact hx (hinr_mem a) }
  let eIso : H ≃g H' :=
    { toEquiv := eEquiv
      map_rel_iff' := by
        intro u v
        have hu : Sum.inl u.val ∉ U := by
          have := (hmem_iff u.val).mp u.property
          simpa [Hsub', SimpleGraph.Subgraph.deleteVerts] using this
        have hv : Sum.inl v.val ∉ U := by
          have := (hmem_iff v.val).mp v.property
          simpa [Hsub', SimpleGraph.Subgraph.deleteVerts] using this
        simp [H, H', eEquiv, G', joinK3, Hsub, Hsub', SimpleGraph.Subgraph.deleteVerts, hu, hv] }
  have hq_eq : H.oddComponents.ncard = q := by
    change H.oddComponents.ncard = H'.oddComponents.ncard
    let fComp : H.ConnectedComponent ≃ H'.ConnectedComponent :=
      SimpleGraph.Iso.connectedComponentEquiv eIso
    have hbij : Set.BijOn fComp H.oddComponents H'.oddComponents := by
      refine ⟨?_, fComp.injective.injOn, ?_⟩
      · intro c hc
        simp only [SimpleGraph.oddComponents, Set.mem_setOf_eq] at hc ⊢
        have hsupp : Nat.card (fComp c).supp = Nat.card c.supp := by
          refine Nat.card_congr ?_
          exact
            { toFun := fun ⟨y, hy⟩ => ⟨eIso.symm y, by
                have hy' : H'.connectedComponentMk y = fComp c := hy
                have := congrArg fComp.symm hy'
                simpa [fComp] using this⟩
              invFun := fun ⟨x, hx⟩ => ⟨eIso x, by
                have hx' : H.connectedComponentMk x = c := hx
                have := congrArg fComp hx'
                simpa [fComp] using this⟩
              left_inv := fun ⟨y, _⟩ => by simp
              right_inv := fun ⟨x, _⟩ => by simp }
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hsupp
        rwa [hsupp]
      · intro c' hc'
        refine ⟨fComp.symm c', ?_, fComp.apply_symm_apply c'⟩
        simp only [SimpleGraph.oddComponents, Set.mem_setOf_eq] at hc' ⊢
        have hsupp : Nat.card (fComp.symm c').supp = Nat.card c'.supp := by
          refine Nat.card_congr ?_
          exact
            { toFun := fun ⟨x, hx⟩ => ⟨eIso x, by
                have hx' : H.connectedComponentMk x = fComp.symm c' := hx
                have := congrArg fComp hx'
                simpa [fComp] using this⟩
              invFun := fun ⟨y, hy⟩ => ⟨eIso.symm y, by
                have hy' : H'.connectedComponentMk y = c' := hy
                have := congrArg fComp.symm hy'
                simpa [fComp] using this⟩
              left_inv := fun ⟨x, _⟩ => by simp
              right_inv := fun ⟨y, _⟩ => by simp }
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hsupp
        rwa [hsupp]
    exact (Set.ncard_congr (fun c _ => fComp c) hbij.mapsTo
      (fun _ _ _ _ h => fComp.injective h)
      (fun c' hc' => by rcases hbij.surjOn hc' with ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩))
  refine ⟨S, ?_⟩
  change S.card + 5 ≤ H.oddComponents.ncard
  omega

/-! ## Section 9: Statement (d3) — KNOWN Pure Graph Edge Bound Helper when `Δ(G) ≤ k` and `ν(G) ≤ k - 1` -/

/-- **Statement (d3) (KNOWN helper, Chvátal and Hanson 1976; Balachandran and Khare 2009):**
Specialization of the maximum-degree / matching-number edge bound at `Δ = k, ν = k - 1`,
formalized as a helper from Statement (d2): any simple graph `G` on `2k + 3` vertices with
`Δ(G) ≤ k` and every matching leaving at least `4` vertices uncovered satisfies
`2 |E(G)| + k ≤ 2 k^2` (hence `|E(G)| < k^2`). -/
theorem edge_bound_of_maxDeg_le_no_size_k_matching {k : ℕ}
    (G : SimpleGraph (Fin (2 * k + 3))) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin (2 * k + 3), G.degree v ≤ k)
    (hnoM : ∀ μ : Matching (Fin (2 * k + 3)), IsAcceptable G μ → 4 ≤ (uncoveredSet μ).card) :
    2 * G.edgeFinset.card + k ≤ 2 * k * k ∧ G.edgeFinset.card < k * k := by
  classical
  obtain ⟨S, hcut⟩ := exists_tutte_berge_cut_of_no_size_k_matching G hnoM
  let Hsub := (⊤ : G.Subgraph).deleteVerts (S : Set (Fin (2 * k + 3)))
  let H : SimpleGraph Hsub.verts := Hsub.coe
  have hmemH : ∀ v : Fin (2 * k + 3), v ∈ Hsub.verts ↔ v ∉ S := fun v => by
    simp [Hsub, SimpleGraph.Subgraph.deleteVerts]
  have hadjH : ∀ a b : Hsub.verts, H.Adj a b ↔ G.Adj a.val b.val := fun a b => by
    simp [H, Hsub, SimpleGraph.Subgraph.deleteVerts]
  have hHdeg : ∀ u : Hsub.verts, H.degree u = (Finset.univ.filter (H.Adj u)).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  -- Step 1: Relate `2 |E(G)|` to `2 k |S| + ∑ u : Hsub.verts, H.degree u`.
  have hdeg_split : ∀ u : Hsub.verts,
      G.degree u.val = H.degree u + (S.filter (G.Adj u.val)).card := by
    intro u
    rw [degree_eq_filter_card G u.val, hHdeg u]
    let N := Finset.univ.filter (G.Adj u.val)
    have hunion : (N \ S) ∪ (S.filter (G.Adj u.val)) = N := by
      ext v
      simp only [N, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (N \ S) (S.filter (G.Adj u.val)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_filter.mp hv2).1
    have hbij : (Finset.univ.filter (H.Adj u)).card = (N \ S).card := by
      refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [N, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hadjH u w).mp hw, (hmemH w.val).mp w.property⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro v hv
        simp only [N, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hv_mem : v ∈ Hsub.verts := (hmemH v).mpr hv.2
        refine ⟨⟨v, hv_mem⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hadjH u ⟨v, hv_mem⟩).mpr hv.1
    rw [hbij, ← Finset.card_union_of_disjoint hdisj, hunion]
  have hcross_le : ∑ u : Hsub.verts, (S.filter (G.Adj u.val)).card ≤ k * S.card := by
    have hdouble : ∑ u : Hsub.verts, (S.filter (G.Adj u.val)).card =
        ∑ s ∈ S, (Finset.univ.filter fun u : Hsub.verts => G.Adj s u.val).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.Adj u.val s
      · simp [h, G.symm h]
      · have h' : ¬ G.Adj s u.val := fun hs => h (G.symm hs)
        simp [h, h']
    rw [hdouble]
    calc ∑ s ∈ S, (Finset.univ.filter fun u : Hsub.verts => G.Adj s u.val).card
        ≤ ∑ s ∈ S, G.degree s := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [degree_eq_filter_card]
          have hinj : Set.InjOn (fun u : Hsub.verts => u.val)
              ((Finset.univ.filter fun u : Hsub.verts => G.Adj s u.val) : Set Hsub.verts) :=
            fun a _ b _ hab => Subtype.ext hab
          have himg : (Finset.univ.filter fun u : Hsub.verts => G.Adj s u.val).image Subtype.val ⊆
              Finset.univ.filter (G.Adj s) := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
            simpa using hu
          calc (Finset.univ.filter fun u : Hsub.verts => G.Adj s u.val).card
              = ((Finset.univ.filter fun u : Hsub.verts => G.Adj s u.val).image Subtype.val).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ.filter (G.Adj s)).card := Finset.card_le_card himg
      _ ≤ ∑ _s ∈ S, k := Finset.sum_le_sum fun s _ => hdeg s
      _ = k * S.card := by simp [mul_comm]
  have hsumG_le : 2 * G.edgeFinset.card ≤ 2 * k * S.card + ∑ u : Hsub.verts, H.degree u := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have hpart : ∑ v : Fin (2 * k + 3), G.degree v =
        (∑ s ∈ S, G.degree s) + ∑ v ∈ Finset.univ \ S, G.degree v := by
      have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
      rw [← Finset.sum_union hdisj, hunion]
    have hcomp_sum : ∑ v ∈ Finset.univ \ S, G.degree v = ∑ u : Hsub.verts, G.degree u.val := by
      refine (Finset.sum_bij (fun (u : Hsub.verts) _ => u.val) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro u _
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hmemH u.val).mp u.property⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro v hv
        have hv_mem : v ∈ Hsub.verts := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
          simp [Hsub, SimpleGraph.Subgraph.deleteVerts, hv]
        exact ⟨⟨v, hv_mem⟩, Finset.mem_univ _, rfl⟩
    have hS_le : ∑ s ∈ S, G.degree s ≤ k * S.card :=
      calc ∑ s ∈ S, G.degree s ≤ ∑ _s ∈ S, k := Finset.sum_le_sum fun s _ => hdeg s
        _ = k * S.card := by simp [mul_comm]
    rw [hpart, hcomp_sum]
    simp_rw [hdeg_split]
    rw [Finset.sum_add_distrib]
    have : 2 * k * S.card = k * S.card + k * S.card := by ring
    omega
  -- Step 2: Partition `Hsub.verts` into connected components `C c` and define excess `r c`.
  let C : H.ConnectedComponent → Finset Hsub.verts :=
    fun c => Finset.univ.filter fun u => H.connectedComponentMk u = c
  let r : H.ConnectedComponent → ℕ :=
    fun c => if c ∈ H.oddComponents then (C c).card - 1 else (C c).card
  have hC_pos : ∀ c : H.ConnectedComponent, 1 ≤ (C c).card := by
    intro c
    rcases c.nonempty_supp with ⟨u, hu⟩
    exact Finset.card_pos.mpr ⟨u, by simpa [C] using hu⟩
  have hC_sum : ∑ c : H.ConnectedComponent, (C c).card = 2 * k + 3 - S.card := by
    have hfib : ∑ c : H.ConnectedComponent, (C c).card = Fintype.card Hsub.verts := by
      have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset Hsub.verts))
        (t := (Finset.univ : Finset H.ConnectedComponent)) (g := H.connectedComponentMk)
      simpa [C] using this
    rw [hfib, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun v : Fin (2 * k + 3) => v ∈ Hsub.verts) = Finset.univ \ S := by
      ext v; simp [Hsub, SimpleGraph.Subgraph.deleteVerts]
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hodd_card : (Finset.univ.filter fun c : H.ConnectedComponent => c ∈ H.oddComponents).card =
      H.oddComponents.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext c; simp
  have hr_sum_eq : (∑ c : H.ConnectedComponent, r c) + H.oddComponents.ncard =
      ∑ c : H.ConnectedComponent, (C c).card := by
    rw [← hodd_card]
    have h1 : (Finset.univ.filter fun c : H.ConnectedComponent => c ∈ H.oddComponents).card =
        ∑ c : H.ConnectedComponent, (if c ∈ H.oddComponents then 1 else 0) := by
      rw [Finset.card_filter]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hpos := hC_pos c
    by_cases hc : c ∈ H.oddComponents
    · simp only [r, hc, ↓reduceIte]; omega
    · simp only [r, hc, ↓reduceIte, add_zero]
  have hS_le_card : S.card ≤ 2 * k + 3 :=
    le_trans (Finset.card_le_univ S) (by simp)
  have hr_bound : (∑ c : H.ConnectedComponent, r c) + 2 * S.card + 2 ≤ 2 * k := by
    change S.card + 5 ≤ H.oddComponents.ncard at hcut
    omega
  -- Step 3: Bound `∑ u ∈ C c, H.degree u` for each component `c`.
  have hdegH_le_k : ∀ u : Hsub.verts, H.degree u ≤ k := fun u => by
    have := hdeg_split u; have := hdeg u.val; omega
  have hdegH_le_C : ∀ c : H.ConnectedComponent, ∀ u ∈ C c, H.degree u ≤ (C c).card - 1 := by
    intro c u hu
    rw [hHdeg u]
    have hsub : Finset.univ.filter (H.Adj u) ⊆ (C c).erase u := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [Finset.mem_erase]
      refine ⟨(H.ne_of_adj hw).symm, ?_⟩
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [← hu]
      exact SimpleGraph.ConnectedComponent.eq.mpr hw.symm.reachable
    calc (Finset.univ.filter (H.Adj u)).card ≤ ((C c).erase u).card := Finset.card_le_card hsub
      _ = (C c).card - 1 := Finset.card_erase_of_mem hu
  have hcomp_bound : ∀ c : H.ConnectedComponent,
      ∑ u ∈ C c, H.degree u ≤ k * r c + (if k ≤ r c then k else 0) := by
    intro c
    by_cases hc : c ∈ H.oddComponents
    · by_cases hbig : k ≤ r c
      · simp only [hbig, ↓reduceIte]
        have hpos := hC_pos c
        have hCc : (C c).card = r c + 1 := by simp only [r, hc, ↓reduceIte]; omega
        calc ∑ u ∈ C c, H.degree u ≤ ∑ _u ∈ C c, k := Finset.sum_le_sum fun u _ => hdegH_le_k u
          _ = (C c).card * k := by simp
          _ = k * r c + k := by rw [hCc]; ring
      · simp only [hbig, ↓reduceIte, add_zero]
        have hpos := hC_pos c
        have hCc : (C c).card = r c + 1 := by simp only [r, hc, ↓reduceIte]; omega
        have hr_lt : r c + 1 ≤ k := by omega
        calc ∑ u ∈ C c, H.degree u ≤ ∑ _u ∈ C c, ((C c).card - 1) :=
              Finset.sum_le_sum fun u hu => hdegH_le_C c u hu
          _ = (C c).card * ((C c).card - 1) := by simp
          _ = (r c + 1) * r c := by rw [hCc]; simp
          _ ≤ k * r c := Nat.mul_le_mul_right (r c) hr_lt
    · have hrc : r c = (C c).card := by simp only [r, hc, ↓reduceIte]
      calc ∑ u ∈ C c, H.degree u ≤ ∑ _u ∈ C c, k := Finset.sum_le_sum fun u _ => hdegH_le_k u
        _ = k * (C c).card := by simp [mul_comm]
        _ = k * r c := by rw [hrc]
        _ ≤ k * r c + (if k ≤ r c then k else 0) := Nat.le_add_right _ _
  -- Step 4: At most one component has `r c ≥ k`.
  let Big := Finset.univ.filter fun c : H.ConnectedComponent => k ≤ r c
  have hBig_le1 : Big.card ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ Big.card := by omega
    have hsum_big : 2 * k ≤ ∑ c : H.ConnectedComponent, r c := by
      calc 2 * k ≤ Big.card * k := Nat.mul_le_mul_right k hge2
        _ = ∑ _c ∈ Big, k := by simp
        _ ≤ ∑ c ∈ Big, r c := Finset.sum_le_sum fun c hc => (Finset.mem_filter.mp hc).2
        _ ≤ ∑ c : H.ConnectedComponent, r c :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  -- Step 5: Sum over all components and combine with Step 1.
  have hsumH_le : ∑ u : Hsub.verts, H.degree u ≤ k * (∑ c : H.ConnectedComponent, r c) + k := by
    have hfib_sum : ∑ u : Hsub.verts, H.degree u =
        ∑ c : H.ConnectedComponent, ∑ u ∈ C c, H.degree u := by
      simpa [C] using (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset Hsub.verts))
        (t := (Finset.univ : Finset H.ConnectedComponent))
        (g := H.connectedComponentMk) (f := fun u => H.degree u)
        (fun _ _ => Finset.mem_univ _)).symm
    rw [hfib_sum]
    calc ∑ c : H.ConnectedComponent, ∑ u ∈ C c, H.degree u
        ≤ ∑ c : H.ConnectedComponent, (k * r c + (if k ≤ r c then k else 0)) :=
          Finset.sum_le_sum fun c _ => hcomp_bound c
      _ = (∑ c : H.ConnectedComponent, k * r c) +
          ∑ c : H.ConnectedComponent, (if k ≤ r c then k else 0) := Finset.sum_add_distrib
      _ = k * (∑ c : H.ConnectedComponent, r c) + Big.card * k := by
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          simp [Big]
      _ ≤ k * (∑ c : H.ConnectedComponent, r c) + 1 * k :=
          Nat.add_le_add_left (Nat.mul_le_mul_right k hBig_le1) _
      _ = k * (∑ c : H.ConnectedComponent, r c) + k := by ring
  have hmain : 2 * G.edgeFinset.card + k ≤ 2 * k * k := by
    have hmul : k * ((∑ c : H.ConnectedComponent, r c) + 2 * S.card + 2) ≤ k * (2 * k) :=
      Nat.mul_le_mul_left k hr_bound
    nlinarith
  refine ⟨hmain, ?_⟩
  rw [Nat.mul_assoc] at hmain
  omega

/-! ## Section 10: Statement (d4) — Unconditional Edge Bound and Equality Structure -/

/-- A matching satisfies `IsMutualTopKMatching p k μ` if and only if it is acceptable for
`mutualTopKGraph p k`. -/
theorem isMutualTopKMatching_iff_isAcceptable {N k : ℕ} (p : CompleteProfile N)
    (μ : Matching (Fin N)) :
    IsMutualTopKMatching p k μ ↔ IsAcceptable (mutualTopKGraph p k) μ := by
  constructor
  · intro hgood x
    by_cases hfix : μ.val x = x
    · exact Or.inl hfix
    · right
      refine ⟨Ne.symm hfix, hgood x hfix, ?_⟩
      have hne : μ.val (μ.val x) ≠ μ.val x := by rw [μ.2 x]; exact Ne.symm hfix
      simpa [μ.2 x] using hgood (μ.val x) hne
  · intro hacc x hne
    rcases hacc x with hfix | hadj
    · exact (hne hfix).elim
    · exact hadj.2.1

/-- **Statement (d4a) — Unconditional Edge Bound (`k ≥ 3`, `K_{2k + 3}`):**
Every complete profile `p` on `K_{2k + 3}` (`k ≥ 3`) with NO `k`-stable matching satisfies
`|E(G_k)| ≤ k^2`. -/
theorem edge_bound_t1 {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ) :
    (mutualTopKGraph p k).edgeFinset.card ≤ k * k := by
  by_cases hex : ∃ μ₀ : Matching (Fin (2 * k + 3)),
      IsMutualTopKMatching p k μ₀ ∧ (uncoveredSet μ₀).card = 3
  · rcases hex with ⟨μ₀, hgood, hcard⟩
    exact (edge_bound_of_uncovered_triple hk p hno μ₀ hgood hcard).2
  · push_neg at hex
    have hdeg : ∀ v : Fin (2 * k + 3), (mutualTopKGraph p k).degree v ≤ k := fun v => by
      rw [degree_eq_filter_card]; exact mutualTopKGraph_deg_le p k v
    have hnoM : ∀ μ : Matching (Fin (2 * k + 3)),
        IsAcceptable (mutualTopKGraph p k) μ → 4 ≤ (uncoveredSet μ).card := by
      intro μ hacc
      have hgood := (isMutualTopKMatching_iff_isAcceptable p μ).mpr hacc
      have hge3 := (uncoveredSet_card_ge_three (by omega) p hno μ hgood).1
      have hne3 := hex μ hgood
      omega
    exact Nat.le_of_lt (edge_bound_of_maxDeg_le_no_size_k_matching (mutualTopKGraph p k) hdeg hnoM).2

/-- **Statement (d4b) — Unconditional Equality Core Structure (`k ≥ 4`, `K_{2k + 3}`):**
If a complete profile `p` on `K_{2k + 3}` (`k ≥ 4`) has NO `k`-stable matching and achieves
`|E(G_k)| = k^2`, then `ν(G_k) = k`, there is a unique uncovered triple `W = D(G_k)` of size `3`,
every vertex of `W` is isolated in `G_k`, and `G_k[V \ W]` is `k`-regular. -/
theorem extremal_core_kRegular_t1 {k : ℕ} (hk : 4 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (heq : (mutualTopKGraph p k).edgeFinset.card = k * k) :
    ∃ W : Finset (Fin (2 * k + 3)),
      W.card = 3 ∧
      deficiencyFinset p = W ∧
      (∀ c ∈ W, ∀ z : Fin (2 * k + 3), ¬ (mutualTopKGraph p k).Adj c z) ∧
      (Finset.univ \ W).card = 2 * k ∧
      (∀ u : {x : Fin (2 * k + 3) // x ∈ Finset.univ \ W},
        (Finset.univ.filter ((mutualTopKOn p k (Finset.univ \ W)).Adj u)).card = k) := by
  have hex : ∃ μ₀ : Matching (Fin (2 * k + 3)),
      IsMutualTopKMatching p k μ₀ ∧ (uncoveredSet μ₀).card = 3 := by
    by_contra hno3
    push_neg at hno3
    have hdeg : ∀ v : Fin (2 * k + 3), (mutualTopKGraph p k).degree v ≤ k := fun v => by
      rw [degree_eq_filter_card]; exact mutualTopKGraph_deg_le p k v
    have hnoM : ∀ μ : Matching (Fin (2 * k + 3)),
        IsAcceptable (mutualTopKGraph p k) μ → 4 ≤ (uncoveredSet μ).card := by
      intro μ hacc
      have hgood := (isMutualTopKMatching_iff_isAcceptable p μ).mpr hacc
      have hge3 := (uncoveredSet_card_ge_three (by omega) p hno μ hgood).1
      have hne3 := hno3 μ hgood
      omega
    have hlt := (edge_bound_of_maxDeg_le_no_size_k_matching (mutualTopKGraph p k) hdeg hnoM).2
    omega
  rcases hex with ⟨μ₀, hgood, hcard⟩
  have hst := equality_structure_of_uncovered_triple hk p hno μ₀ hgood hcard heq
  exact ⟨uncoveredSet μ₀, hcard, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2⟩

/-- **Statement (d4c) — Unconditional Equality Core Uniqueness (`k ≥ 6`, `K_{2k + 3}`):**
Short corollary of `extremal_core_kRegular_t1` and the public
`FixedWindowExtremal.exists_isKStable_of_kRegular_not_completeBipartite`: for every `k ≥ 6`,
if a complete profile `p` on `K_{2k + 3}` has NO `k`-stable matching and achieves
`|E(G_k)| = k^2`, then `G_k` has `3` isolated vertices `W = D(G_k)` and core
`G_k[V \ W] ≅ K_{k, k}`. This theorem proves the forward direction; `bipartiteChenProfile_edge_card`
shows equality is reached. -/
theorem extremal_uniqueness_t1 {k : ℕ} (hk : 6 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (heq : (mutualTopKGraph p k).edgeFinset.card = k * k) :
    ∃ W : Finset (Fin (2 * k + 3)),
      W.card = 3 ∧
      deficiencyFinset p = W ∧
      (∀ c ∈ W, ∀ z : Fin (2 * k + 3), ¬ (mutualTopKGraph p k).Adj c z) ∧
      IsCompleteBipartiteKK (mutualTopKOn p k (Finset.univ \ W)) k := by
  obtain ⟨W, hWcard, hDW, hWiso, hMcard, hreg⟩ := extremal_core_kRegular_t1 (by omega) p hno heq
  refine ⟨W, hWcard, hDW, hWiso, ?_⟩
  by_contra hnotKkk
  exact hno (exists_isKStable_of_kRegular_not_completeBipartite hk p (Finset.univ \ W) hMcard hreg hnotKkk)

/-- **Equality / Non-Vacuity Witness (`k ≥ 1`):**
For every `k ≥ 1`, `bipartiteChenProfile k hk` on `K_{2k + 3}` satisfies `|E(G_k)| = k^2` and
admits NO `k`-stable matching. -/
theorem bipartiteChenProfile_edge_card {k : ℕ} (hk : 1 ≤ k) :
    (mutualTopKGraph (bipartiteChenProfile k hk) k).edgeFinset.card = k * k ∧
    ¬ ∃ μ : Matching (Fin (2 * k + 3)),
      IsKStable ⊤ (bipartiteChenProfile k hk).partnerRank k μ := by
  classical
  let p := bipartiteChenProfile k hk
  let G := mutualTopKGraph p k
  let M := bipartiteChenCore k
  let W := Finset.univ \ M
  have hno := bipartiteChenProfile_no_isKStable hk
  obtain ⟨hMcard, hreg, ⟨A, B, hdisj, hAcard, hBcard, hiff⟩⟩ := bipartiteChenProfile_kRegular_Kkk hk
  -- Every vertex of `M` has degree `k` in `G` and no `G`-edge to `W`.
  have hMdeg : ∀ u : {x : Fin (2 * k + 3) // x ∈ M},
      G.degree u.val = k ∧ ∀ w ∈ W, ¬ G.Adj u.val w := by
    intro u
    have hsub : (Finset.univ.filter ((mutualTopKOn p k M).Adj u)).image Subtype.val ⊆
        Finset.univ.filter (G.Adj u.val) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mutualTopKOn, G, mutualTopKGraph] at hw ⊢
      exact ⟨fun h => hw.1 (Subtype.ext h), hw.2.1, hw.2.2⟩
    have hinj : Set.InjOn (Subtype.val : {x // x ∈ M} → Fin (2 * k + 3))
        ((Finset.univ.filter ((mutualTopKOn p k M).Adj u)) : Set _) :=
      fun a _ b _ hab => Subtype.ext hab
    have himg_card : ((Finset.univ.filter ((mutualTopKOn p k M).Adj u)).image Subtype.val).card = k := by
      rw [Finset.card_image_of_injOn hinj, hreg u]
    have hle : (Finset.univ.filter (G.Adj u.val)).card ≤ k := mutualTopKGraph_deg_le p k u.val
    have heq_set : (Finset.univ.filter ((mutualTopKOn p k M).Adj u)).image Subtype.val =
        Finset.univ.filter (G.Adj u.val) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨by rw [degree_eq_filter_card, ← heq_set, himg_card], ?_⟩
    intro w hw hadj
    have hw_mem : w ∈ (Finset.univ.filter ((mutualTopKOn p k M).Adj u)).image Subtype.val := by
      rw [heq_set]; simpa using hadj
    rcases Finset.mem_image.mp hw_mem with ⟨v, _, rfl⟩
    exact (Finset.mem_sdiff.mp hw).2 v.property
  -- Construct a size-`k` `G_k`-matching covering `M` (from `A ≃ B`) to show `W` is `G_k`-independent.
  have hAB_card : Fintype.card {x // x ∈ A} = Fintype.card {x // x ∈ B} := by
    rw [Fintype.card_coe, Fintype.card_coe, hAcard, hBcard]
  obtain ⟨eAB⟩ := Fintype.card_eq.mp hAB_card
  have hunionAB : A ∪ B = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard, Fintype.card_coe, hMcard]; omega)
  let f : Fin (2 * k + 3) → Fin (2 * k + 3) := fun x =>
    if hxM : x ∈ M then
      if hxA : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ A then (eAB ⟨⟨x, hxM⟩, hxA⟩).val.val
      else
        have hxB : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ B := by
          have : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ A ∪ B := by rw [hunionAB]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp this with h | h
          · exact (hxA h).elim
          · exact h
        (eAB.symm ⟨⟨x, hxM⟩, hxB⟩).val.val
    else x
  have hf_inv : Function.Involutive f := by
    intro x
    by_cases hxM : x ∈ M
    · by_cases hxA : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ A
      · set b := eAB ⟨⟨x, hxM⟩, hxA⟩
        have hbM : b.val.val ∈ M := b.val.property
        have hbNotA : (⟨b.val.val, hbM⟩ : {y // y ∈ M}) ∉ A :=
          Finset.disjoint_right.mp hdisj b.property
        have hfx : f x = b.val.val := by simp [f, hxM, hxA, b]
        rw [hfx]
        simp only [f, hbM, hbNotA, ↓reduceDIte]
        have heq_b : (⟨⟨b.val.val, hbM⟩, _⟩ : {y // y ∈ B}) = b := Subtype.ext (Subtype.ext rfl)
        rw [heq_b, eAB.symm_apply_apply]
      · have hxB : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ B := by
          have : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ A ∪ B := by rw [hunionAB]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp this with h | h; exact (hxA h).elim; exact h
        set a := eAB.symm ⟨⟨x, hxM⟩, hxB⟩
        have haM : a.val.val ∈ M := a.val.property
        have haA : (⟨a.val.val, haM⟩ : {y // y ∈ M}) ∈ A := a.property
        have hfx : f x = a.val.val := by simp [f, hxM, hxA, a]
        rw [hfx]
        simp only [f, haM, haA, ↓reduceDIte]
        have heq_a : (⟨⟨a.val.val, haM⟩, _⟩ : {y // y ∈ A}) = a := Subtype.ext (Subtype.ext rfl)
        rw [heq_a, eAB.apply_symm_apply]
    · simp [f, hxM]
  let μ₀ : Matching (Fin (2 * k + 3)) := ⟨hf_inv.toPerm, hf_inv⟩
  have hgood₀ : IsMutualTopKMatching p k μ₀ := by
    intro x hne
    change f x ≠ x at hne; change p.partnerRank x (f x) ≤ k
    by_cases hxM : x ∈ M
    · by_cases hxA : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ A
      · set b := eAB ⟨⟨x, hxM⟩, hxA⟩
        have hadj : (mutualTopKOn p k M).Adj ⟨x, hxM⟩ b.val := (hiff _ _).mpr (Or.inl ⟨hxA, b.property⟩)
        have hfx : f x = b.val.val := by simp [f, hxM, hxA, b]
        rw [hfx]; exact hadj.2.1
      · have hxB : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ B := by
          have : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ A ∪ B := by rw [hunionAB]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp this with h | h; exact (hxA h).elim; exact h
        set a := eAB.symm ⟨⟨x, hxM⟩, hxB⟩
        have hadj : (mutualTopKOn p k M).Adj ⟨x, hxM⟩ a.val := (hiff _ _).mpr (Or.inr ⟨hxB, a.property⟩)
        have hfx : f x = a.val.val := by simp [f, hxM, hxA, a]
        rw [hfx]; exact hadj.2.1
    · exfalso; apply hne; simp [f, hxM]
  have hU₀ : uncoveredSet μ₀ = W := by
    ext x
    simp only [uncoveredSet, W, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    change f x = x ↔ x ∉ M
    constructor
    · intro hfx hxM
      by_cases hxA : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ A
      · set b := eAB ⟨⟨x, hxM⟩, hxA⟩
        have hadj : (mutualTopKOn p k M).Adj ⟨x, hxM⟩ b.val := (hiff _ _).mpr (Or.inl ⟨hxA, b.property⟩)
        have hfx' : f x = b.val.val := by simp [f, hxM, hxA, b]
        rw [hfx'] at hfx
        exact hadj.1 (Subtype.ext hfx.symm)
      · have hxB : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ B := by
          have : (⟨x, hxM⟩ : {y // y ∈ M}) ∈ A ∪ B := by rw [hunionAB]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp this with h | h; exact (hxA h).elim; exact h
        set a := eAB.symm ⟨⟨x, hxM⟩, hxB⟩
        have hadj : (mutualTopKOn p k M).Adj ⟨x, hxM⟩ a.val := (hiff _ _).mpr (Or.inr ⟨hxB, a.property⟩)
        have hfx' : f x = a.val.val := by simp [f, hxM, hxA, a]
        rw [hfx'] at hfx
        exact hadj.1 (Subtype.ext hfx.symm)
    · intro hxM; simp [f, hxM]
  have hWcard : W.card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
    rw [Finset.card_univ, Fintype.card_fin, hMcard] at this
    change W.card + 2 * k = 2 * k + 3 at this
    omega
  have hW_indep : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ¬ G.Adj w₁ w₂ := by
    rcases Finset.card_eq_three.mp hWcard with ⟨a, b, c, hab, hac, hbc, hWeq⟩
    have hUeq : uncoveredSet μ₀ = {a, b, c} := hU₀.trans hWeq
    have hind := (uncovered_triple_directed_cycle hk p hno μ₀ hgood₀ hab hbc hac.symm hUeq).2
    intro w₁ hw₁ w₂ hw₂
    exact hind w₁ (hU₀.symm ▸ hw₁) w₂ (hU₀.symm ▸ hw₂)
  have hWzero : ∀ w ∈ W, G.degree w = 0 := by
    intro w hw
    rw [degree_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hadj
    by_cases hzM : z ∈ M
    · exact (hMdeg ⟨z, hzM⟩).2 w hw (G.symm hadj)
    · exact hW_indep w hw z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzM⟩) hadj
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hunion : M ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ M)
  have hdisjMW : Disjoint M W := disjoint_sdiff_self_right
  have hsum : 2 * G.edgeFinset.card = 2 * k * k := by
    rw [← hhand, ← hunion, Finset.sum_union hdisjMW,
      Finset.sum_eq_zero hWzero, add_zero]
    have hsumM : ∑ u ∈ M, G.degree u = ∑ _u ∈ M, k :=
      Finset.sum_congr rfl fun u hu => (hMdeg ⟨u, hu⟩).1
    rw [hsumM, Finset.sum_const, smul_eq_mul, hMcard]
  refine ⟨?_, hno⟩
  change G.edgeFinset.card = k * k
  rw [Nat.mul_assoc] at hsum
  omega
end Roommates.Complexity.FixedWindowStructure
