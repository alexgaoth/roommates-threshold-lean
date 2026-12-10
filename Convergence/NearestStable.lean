import Convergence.Defs
import Convergence.BipartiteShort

/-
# Linear upper bound on the shortest 1-blocking sequence to a 1-stable matching

Scope: ordinary blocking pairs (`k = 1`) only; general `k ≥ 2` is not treated here.

## Relation to earlier work

The existence statement "from every acceptable start, some 1-stable matching is reached" on any
solvable finite graph with strict acceptable preferences is the known theorem of Diamantoudi,
Miyagawa, and Xue (2004, *Games Econ. Behav.* 48, 18–28, Theorem 1; 2003 working paper). Their
proof fixes a stable matching `μ'` and uses bounded 1-, 2-, or 3-move local steps (Steps 2 and 9)
that raise the count `n(μ)` of common pairs plus common singletons by at least `1`; counting those
moves from an acceptable start yields at most `3 * (p + s) ≤ 3 * n` moves (`p` pairs and `s`
singletons in `μ'`), and at most `3 * n / 2` when `μ'` is perfect (not stated there; not in Lean).
Klaus, Klijn, and Walzl (2010, *J. Econ. Theory* 145, 2218–2240; WP 357, 2008, Lemma 5, Appendix B)
use the vertex count `m(μ, μ') = |{i : μ i = μ' i}|` in a lemma whose proof, by their text,
parallels the 2004 proof (not in Lean).

Explicitly stated upper bounds in the opened literature are quadratic or `|E| * n` (not in Lean),
while the unstated move count of the 2004 proof above is already linear (at most `3 * n`, and
`3 * n / 2` when `μ'` is perfect):
- Ackermann, Goldberg, Mirrokni, Röglin, and Vöcking (2011, *SIAM J. Comput.* 40(1), 92–106,
  Theorem 4): at most `2 * |L| * |R| ≤ n^2 / 2` moves on bipartite graphs using best-response
  dynamics (a restricted subset of 1-blocking moves; not in Lean).
- Biró and Norman (2013, *Int. J. Game Theory* 42(4), 1021–1040, Section 2, Theorem 1 and
  Corollary 1): at most `|E| * n` moves on general solvable roommate graphs (not in Lean).
- Hoefer and Wagner (2014, arXiv:1409.4304v1, Theorem 4): a polynomial number of moves on
  bipartite instances of socially stable matching with general preference lists (not in Lean).
- Garg and Hu (2023, arXiv:2007.07121, Theorem 4): at most `2 * m^2` steps (`m` men) on bipartite
  graphs via proposal-vector lattice traversal, whose upward phase includes non-blocking-pair
  steps that worsen a man's match (not in Lean).

## Hypotheses and statement

Hypotheses (for `k1Stable_reached_linear_of_strict` and `k1Stable_reached_linear`):
- A finite simple graph `G` on `α`, with `n := Fintype.card α`.
- A preference ranking `rank : α → α → ℕ` in which every neighbour is strictly preferred to being
  single (`hself : ∀ i j, G.Adj i j → rank i j < rank i i`) and distinct neighbours of each vertex
  have distinct ranks (`hinj : ∀ i j₁ j₂, G.Adj i j₁ → G.Adj i j₂ → rank i j₁ = rank i j₂ →
  j₁ = j₂`); every `GraphProfile G` satisfies both.
- A solvable instance: an existing 1-stable matching `μStar` (`IsKStable G rank 1 μStar`).
- An acceptable starting matching `μ₀` (`IsAcceptable G μ₀`).

Conclusion: there exist `h ≤ Fintype.card α` and a 1-blocking dynamics `σ : Fin (h + 1) →
Matching α` with `σ 0 = μ₀` and `IsKStable G rank 1 (σ (Fin.last h))` (the proof yields
`h ≤ (missingSet μStar μ₀).card ≤ Fintype.card α`).

On finite bipartite (or 2-colorable) graphs, `Convergence.BipartiteShort` supplies a 1-stable
matching `μStar` at `k = 1`, yielding the same `Fintype.card α` bound without an explicit
existence hypothesis (`k1Stable_reached_linear_of_two_coloring`,
`k1Stable_reached_linear_of_isBipartite`, `k1Stable_reached_linear_of_isBipartite_of_strict`).

## Proof method

Building on the `underSet`/`overSet` bijection of Diamantoudi, Miyagawa, and Xue (2004, Steps 3–8),
the proof tracks `commonSet μStar μ` (vertices matched in `μStar` that already have their
`μStar`-partner in `μ`) and replaces the 3-move `μ j = μStar j` step (ratio `3 / 2`) with a 4-move
split (`C3a`/`C3b`, gain at least `4`, ratio `1`). Every unstable acceptable matching admits a
local sequence of `d ∈ {1, 2, 4}` 1-blocking moves raising `(commonSet μStar μ).card` by at least
`d` (Phase A: `d = 1`; Cases C1 and C2: `d = 2`; Cases C3a and C3b: `d = 4`). Strong induction on
`(missingSet μStar μ).card ≤ Fintype.card α` gives total length at most `Fintype.card α`.

## Optimality status and what is not proved

- The bound `n` is an upper bound and is not claimed to be best possible; the exact worst-case
  constant below `1` for `k = 1` is open. In exact reverse-BFS searches (not in Lean), the largest
  least number of moves observed is `3, 3, 4, 4, 6, 6, 7` for `n = 4, ..., 10` on general graphs
  (with `3 * n / 4` achieved on `t` disjoint copies of a 4-vertex `K_4` gadget, giving `6` at
  `n = 8`), `8 = 2 * n / 3` on `n = 12` bipartite graphs, and `n / 2` from the empty matching on
  `K_{m,m}` with a unique perfect stable matching.
- Not proved here: reaching a given target 1-stable matching; `k ≥ 2` (on non-bipartite graphs,
  shortest `k`-blocking paths can be exponentially long for `k ≥ 2`); weak preferences with ties
  among neighbours (`hinj` dropped); rankings violating `hself`; unsolvable graphs; random-walk
  or expected hitting time.

## Relation to `Convergence/BipartiteShort.lean`

`Convergence.BipartiteShort` proves an `n^2 / 2` upper bound on finite bipartite (and 2-colorable)
graphs for all `k ≥ 1` and arbitrary `rank : α → α → ℕ` (allowing ties and without `hself`). This
file imports `Convergence.BipartiteShort` solely at `k = 1` from `emptyMatching` to obtain a
witness 1-stable matching `μStar` on bipartite graphs, then applies the linear `n` bound under
strict acceptable preferences (`hself` and `hinj`).
-/

namespace Roommates.Convergence.NearestStable

open Roommates
open Roommates.Convergence

section LinearUB

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Existence of a `k`-dynamics of exact length `h` from `μ` to `μ'`. -/
private def KReachableIn (G : SimpleGraph α) (rank : α → α → ℕ) (k h : ℕ)
    (μ μ' : Matching α) : Prop :=
  ∃ σ : Fin (h + 1) → Matching α,
    IsKDynamics G rank k σ ∧ σ 0 = μ ∧ σ (Fin.last h) = μ'

omit [Fintype α] in
private theorem kReachableIn_refl {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} (hacc : IsAcceptable G μ) :
    KReachableIn G rank k 0 μ μ :=
  ⟨fun _ => μ, ⟨hacc, fun t => Fin.elim0 t⟩, rfl, rfl⟩

omit [Fintype α] in
private theorem kReachableIn_head {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ}
    {μ μ₁ μ' : Matching α} (hstep : KBlockingStep G rank k μ μ₁)
    (hreach : KReachableIn G rank k h μ₁ μ') :
    KReachableIn G rank k (h + 1) μ μ' := by
  obtain ⟨σ, ⟨_, hsteps⟩, h0, hlast⟩ := hreach
  refine ⟨Fin.cons μ σ, ⟨hstep.1, fun t => ?_⟩, rfl, by simpa [Fin.last] using hlast⟩
  refine Fin.cases ?_ (fun i => ?_) t
  · simpa [h0] using hstep
  · simpa [Fin.cons_succ] using hsteps i

omit [Fintype α] in
private theorem kReachableIn_single {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ μ' : Matching α} (hstep : KBlockingStep G rank k μ μ') :
    KReachableIn G rank k 1 μ μ' :=
  kReachableIn_head hstep (kReachableIn_refl hstep.isAcceptable_right)

omit [Fintype α] in
private theorem kReachableIn_trans {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} :
    ∀ {h₁ h₂ : ℕ} {μ₀ μ₁ μ₂ : Matching α},
      KReachableIn G rank k h₁ μ₀ μ₁ →
      KReachableIn G rank k h₂ μ₁ μ₂ →
      KReachableIn G rank k (h₁ + h₂) μ₀ μ₂
  | 0, h₂, μ₀, μ₁, μ₂, h1, h2 => by
      obtain ⟨σ₁, _, h0, hlast⟩ := h1
      have heq : μ₀ = μ₁ := h0.symm.trans (by simpa using hlast)
      subst heq; simpa using h2
  | h₁ + 1, h₂, μ₀, μ₁, μ₂, h1, h2 => by
      obtain ⟨σ₁, ⟨_, hsteps⟩, h0, hlast⟩ := h1
      have hstep0 : KBlockingStep G rank k μ₀ (σ₁ (1 : Fin (h₁ + 2))) := by
        simpa [h0] using hsteps 0
      have htail : KReachableIn G rank k h₁ (σ₁ (1 : Fin (h₁ + 2))) μ₁ := by
        refine ⟨fun i => σ₁ i.succ, ⟨hstep0.isAcceptable_right, fun t => ?_⟩, rfl, ?_⟩
        · simpa using hsteps t.succ
        · simpa using hlast
      have hcomb := kReachableIn_head hstep0 (kReachableIn_trans htail h2)
      rwa [show h₁ + h₂ + 1 = h₁ + 1 + h₂ by omega] at hcomb

/-- Vertices matched in `μStar` that already have their `μStar`-partner in `μ`. -/
private def commonSet (μStar μ : Matching α) : Finset α :=
  Finset.univ.filter (fun v => μStar.val v ≠ v ∧ μ.val v = μStar.val v)

/-- Vertices matched in `μStar` that do not yet have their `μStar`-partner in `μ`. -/
private def missingSet (μStar μ : Matching α) : Finset α :=
  Finset.univ.filter (fun v => μStar.val v ≠ v ∧ μ.val v ≠ μStar.val v)

private theorem commonSet_add_missingSet (μStar μ : Matching α) :
    (commonSet μStar μ).card + (missingSet μStar μ).card =
      (Finset.univ.filter (fun v => μStar.val v ≠ v)).card := by
  have hdisj : Disjoint (commonSet μStar μ) (missingSet μStar μ) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [commonSet, missingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hv2.2 hv1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext v
  simp only [commonSet, missingSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private theorem missingSet_card_le (μStar μ : Matching α) :
    (missingSet μStar μ).card ≤ Fintype.card α := by
  simpa using Finset.card_le_univ (missingSet μStar μ)

omit [Fintype α] in
private theorem blockingMove_apply_old_left (μ : Matching α) {i j : α} (hij : i ≠ j)
    (hneq : μ.val i ≠ j) (hmi : μ.val i ≠ i) :
    (blockingMove μ hij hneq).val (μ.val i) = μ.val i := by
  simp [blockingMove, blockingMoveFun, hmi, hneq]

omit [Fintype α] in
private theorem blockingMove_apply_old_right (μ : Matching α) {i j : α} (hij : i ≠ j)
    (hneq : μ.val i ≠ j) (hmj : μ.val j ≠ j) :
    (blockingMove μ hij hneq).val (μ.val j) = μ.val j := by
  have hneq' : μ.val j ≠ i := fun h => hneq (by rw [← h, μ.2])
  simp [blockingMove, blockingMoveFun, hneq', hmj]

omit [Fintype α] [DecidableEq α] in
private theorem isKBlockingPair_one_symm {G : SimpleGraph α} {rank : α → α → ℕ}
    {μ : Matching α} {i j : α} (hb : IsKBlockingPair G rank 1 μ i j) :
    IsKBlockingPair G rank 1 μ j i :=
  ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩

/-- Vertices strictly preferring their `μStar`-partner to their `μ`-partner. -/
private def underSet (rank : α → α → ℕ) (μStar μ : Matching α) : Finset α :=
  Finset.univ.filter (fun v => rank v (μStar.val v) < rank v (μ.val v))

/-- Vertices strictly preferring their `μ`-partner to their `μStar`-partner. -/
private def overSet (rank : α → α → ℕ) (μStar μ : Matching α) : Finset α :=
  Finset.univ.filter (fun v => rank v (μ.val v) < rank v (μStar.val v))

omit [Fintype α] [DecidableEq α] in
private theorem rank_ne_of_acceptable_ne {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ i j j', G.Adj i j → G.Adj i j' → rank i j = rank i j' → j = j')
    {μ₁ μ₂ : Matching α} (h1 : IsAcceptable G μ₁) (h2 : IsAcceptable G μ₂)
    {v : α} (hne : μ₁.val v ≠ μ₂.val v) :
    rank v (μ₁.val v) ≠ rank v (μ₂.val v) := by
  intro heq
  rcases h1 v with h1v | h1v <;> rcases h2 v with h2v | h2v
  · exact hne (h1v.trans h2v.symm)
  · have := hself v (μ₂.val v) h2v; rw [h1v] at heq; omega
  · have := hself v (μ₁.val v) h1v; rw [h2v] at heq; omega
  · exact hne (hinj v _ _ h1v h2v heq)

omit [DecidableEq α] in
private theorem adj_muStar_of_mem_underSet {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    {μStar μ : Matching α} (haccS : IsAcceptable G μStar) (hacc : IsAcceptable G μ)
    {v : α} (hv : v ∈ underSet rank μStar μ) : G.Adj v (μStar.val v) := by
  simp only [underSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases haccS v with h | h
  · rw [h] at hv
    rcases hacc v with h' | h'
    · rw [h'] at hv; omega
    · have := hself v (μ.val v) h'; omega
  · exact h

omit [DecidableEq α] in
private theorem adj_mu_of_mem_overSet {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    {μStar μ : Matching α} (haccS : IsAcceptable G μStar) (hacc : IsAcceptable G μ)
    {v : α} (hv : v ∈ overSet rank μStar μ) : G.Adj v (μ.val v) := by
  simp only [overSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hacc v with h | h
  · rw [h] at hv
    rcases haccS v with h' | h'
    · rw [h'] at hv; omega
    · have := hself v (μStar.val v) h'; omega
  · exact h

omit [DecidableEq α] in
private theorem muStar_mem_overSet_of_mem_underSet {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ i j j', G.Adj i j → G.Adj i j' → rank i j = rank i j' → j = j')
    {μStar μ : Matching α} (haccS : IsAcceptable G μStar) (hacc : IsAcceptable G μ)
    (hnoStar : ∀ x, μStar.val x ≠ x → ¬ IsKBlockingPair G rank 1 μ x (μStar.val x))
    {v : α} (hv : v ∈ underSet rank μStar μ) : μStar.val v ∈ overSet rank μStar μ := by
  have hadj := adj_muStar_of_mem_underSet hself haccS hacc hv
  have hvlt : rank v (μStar.val v) < rank v (μ.val v) := by simpa [underSet] using hv
  have hneS : μStar.val v ≠ v := (G.ne_of_adj hadj).symm
  have hneM : μ.val v ≠ μStar.val v := fun h => by rw [h] at hvlt; omega
  have hle : ¬ (rank (μStar.val v) v + 1 ≤ rank (μStar.val v) (μ.val (μStar.val v))) := fun h =>
    hnoStar v hneS ⟨hadj, hneM, by omega, h⟩
  have hne' : μ.val (μStar.val v) ≠ μStar.val (μStar.val v) := by
    rw [μStar.2 v]; intro h; have := congrArg μ.val h; rw [μ.2] at this; exact hneM this.symm
  have hrne := rank_ne_of_acceptable_ne hself hinj hacc haccS hne'
  rw [μStar.2 v] at hrne
  simp only [overSet, Finset.mem_filter, Finset.mem_univ, true_and, μStar.2 v]
  omega

omit [DecidableEq α] in
private theorem mu_mem_underSet_of_mem_overSet {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ i j j', G.Adj i j → G.Adj i j' → rank i j = rank i j' → j = j')
    {μStar μ : Matching α} (hstar : IsKStable G rank 1 μStar) (hacc : IsAcceptable G μ)
    {v : α} (hv : v ∈ overSet rank μStar μ) : μ.val v ∈ underSet rank μStar μ := by
  have hadj := adj_mu_of_mem_overSet hself hstar.1 hacc hv
  have hvlt : rank v (μ.val v) < rank v (μStar.val v) := by simpa [overSet] using hv
  have hneS : μStar.val v ≠ μ.val v := fun h => by rw [h] at hvlt; omega
  have hle : ¬ (rank (μ.val v) v + 1 ≤ rank (μ.val v) (μStar.val (μ.val v))) := fun h =>
    hstar.2 v (μ.val v) ⟨hadj, hneS, by omega, h⟩
  have hne' : μStar.val (μ.val v) ≠ μ.val (μ.val v) := by
    rw [μ.2 v]; intro h; have := congrArg μStar.val h; rw [μStar.2] at this; exact hneS this.symm
  have hrne := rank_ne_of_acceptable_ne hself hinj hstar.1 hacc hne'
  rw [μ.2 v] at hrne
  simp only [underSet, Finset.mem_filter, Finset.mem_univ, true_and, μ.2 v]
  omega

private theorem dmx_bijection {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ i j j', G.Adj i j → G.Adj i j' → rank i j = rank i j' → j = j')
    {μStar μ : Matching α} (hstar : IsKStable G rank 1 μStar) (hacc : IsAcceptable G μ)
    (hnoStar : ∀ x, μStar.val x ≠ x → ¬ IsKBlockingPair G rank 1 μ x (μStar.val x)) :
    (∀ u ∈ underSet rank μStar μ, μ.val u ∈ overSet rank μStar μ) ∧
    (∀ o ∈ overSet rank μStar μ, μStar.val o ∈ underSet rank μStar μ) := by
  let U := underSet rank μStar μ
  let O := overSet rank μStar μ
  have hUtoO : U.image μStar.val ⊆ O := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact muStar_mem_overSet_of_mem_underSet hself hinj hstar.1 hacc hnoStar hx
  have hOtoU : O.image μ.val ⊆ U := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact mu_mem_underSet_of_mem_overSet hself hinj hstar hacc hx
  have hUO : U.card ≤ O.card := by
    calc U.card = (U.image μStar.val).card := (Finset.card_image_of_injective U μStar.val.injective).symm
      _ ≤ O.card := Finset.card_le_card hUtoO
  have hOU : O.card ≤ U.card := by
    calc O.card = (O.image μ.val).card := (Finset.card_image_of_injective O μ.val.injective).symm
      _ ≤ U.card := Finset.card_le_card hOtoU
  have heqU : O.image μ.val = U := Finset.eq_of_subset_of_card_le hOtoU (by
    rw [Finset.card_image_of_injective O μ.val.injective]; omega)
  have heqO : U.image μStar.val = O := Finset.eq_of_subset_of_card_le hUtoO (by
    rw [Finset.card_image_of_injective U μStar.val.injective]; omega)
  refine ⟨fun u hu => ?_, fun o ho => ?_⟩
  · have hu' : u ∈ O.image μ.val := heqU.symm ▸ hu
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hu'; rw [μ.2]; exact ho
  · have ho' : o ∈ U.image μStar.val := heqO.symm ▸ ho
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ho'; rw [μStar.2]; exact hu

/-- Helper: `v ∈ commonSet μStar μ` is equivalent to `μStar.val v ≠ v ∧ μ.val v = μStar.val v`. -/
private theorem mem_commonSet_iff {μStar μ : Matching α} {v : α} :
    v ∈ commonSet μStar μ ↔ μStar.val v ≠ v ∧ μ.val v = μStar.val v := by
  simp [commonSet]

/-- If `v ∈ commonSet μStar μ`, then `v` is neither in `underSet` nor in `overSet`. -/
private theorem not_mem_commonSet_of_mem_underSet {rank : α → α → ℕ} {μStar μ : Matching α} {v : α}
    (hv : v ∈ underSet rank μStar μ) : v ∉ commonSet μStar μ := by
  simp only [underSet, commonSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  intro h; rw [h.2] at hv; omega

private theorem not_mem_commonSet_of_mem_overSet {rank : α → α → ℕ} {μStar μ : Matching α} {v : α}
    (hv : v ∈ overSet rank μStar μ) : v ∉ commonSet μStar μ := by
  simp only [overSet, commonSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  intro h; rw [h.2] at hv; omega

/-- Any `blockingMove μ i j` preserves every `v ∈ commonSet μStar μ` with `v ∉ {i, j, μ.val i, μ.val j}`. -/
private theorem blockingMove_preserves_common {μStar μ : Matching α} {i j v : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (hv : v ∈ commonSet μStar μ)
    (hi : i ∉ commonSet μStar μ) (hj : j ∉ commonSet μStar μ) :
    v ∈ commonSet μStar (blockingMove μ hij hneq) := by
  have hv' := mem_commonSet_iff.mp hv
  have hvi : v ≠ i := fun h => hi (h ▸ hv)
  have hvj : v ≠ j := fun h => hj (h ▸ hv)
  have hvmi : v ≠ μ.val i := fun h => by
    apply hi; rw [mem_commonSet_iff]
    have h1 : μ.val v = i := by rw [h, μ.2]
    have h2 : μStar.val v = i := hv'.2.symm.trans h1
    have h3 : μStar.val i = v := by rw [← h2, μStar.2]
    exact ⟨fun hs => hv'.1 (by rw [h2]; rw [hs] at h3; exact h3), by rw [h3, h]⟩
  have hvmj : v ≠ μ.val j := fun h => by
    apply hj; rw [mem_commonSet_iff]
    have h1 : μ.val v = j := by rw [h, μ.2]
    have h2 : μStar.val v = j := hv'.2.symm.trans h1
    have h3 : μStar.val j = v := by rw [← h2, μStar.2]
    exact ⟨fun hs => hv'.1 (by rw [h2]; rw [hs] at h3; exact h3), by rw [h3, h]⟩
  rw [mem_commonSet_iff, blockingMove_apply_other μ hij hneq hvi hvj hvmi hvmj]
  exact hv'

/-- Adding two distinct additional vertices to `commonSet` increases its cardinality by at least 2. -/
private theorem card_commonSet_add_two {μStar μ μ' : Matching α} {a b : α}
    (hsub : commonSet μStar μ ⊆ commonSet μStar μ')
    (ha : a ∈ commonSet μStar μ') (hb : b ∈ commonSet μStar μ')
    (ha0 : a ∉ commonSet μStar μ) (hb0 : b ∉ commonSet μStar μ) (hab : a ≠ b) :
    (commonSet μStar μ).card + 2 ≤ (commonSet μStar μ').card := by
  have hdisj : Disjoint (commonSet μStar μ) ({a, b} : Finset α) := by
    rw [Finset.disjoint_right]
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hunion : commonSet μStar μ ∪ {a, b} ⊆ commonSet μStar μ' := by
    intro x hx; rcases Finset.mem_union.mp hx with h | h
    · exact hsub h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  calc (commonSet μStar μ).card + 2
      = (commonSet μStar μ ∪ {a, b}).card := by rw [Finset.card_union_of_disjoint hdisj, hcard]
    _ ≤ (commonSet μStar μ').card := Finset.card_le_card hunion

/-- Phase A: if an edge `(x, μStar.val x)` of `μStar` 1-blocks `μ`, 1 move increases `commonSet` by 2. -/
private theorem exists_progress_phaseA {G : SimpleGraph α} {rank : α → α → ℕ}
    {μStar μ : Matching α} (hacc : IsAcceptable G μ)
    {x : α} (hxs : μStar.val x ≠ x) (hb : IsKBlockingPair G rank 1 μ x (μStar.val x)) :
    ∃ (d : ℕ) (μ' : Matching α),
      1 ≤ d ∧ KReachableIn G rank 1 d μ μ' ∧ IsAcceptable G μ' ∧
      (commonSet μStar μ).card + d ≤ (commonSet μStar μ').card := by
  let μ' := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hstep : KBlockingStep G rank 1 μ μ' := ⟨hacc, x, μStar.val x, hb, rfl⟩
  have hx0 : x ∉ commonSet μStar μ := by
    rw [mem_commonSet_iff]; intro h; exact hb.2.1 h.2
  have hy0 : μStar.val x ∉ commonSet μStar μ := by
    rw [mem_commonSet_iff]; intro h; exact hb.2.1 (by have := congrArg μ.val h.2; rw [μ.2, μStar.2] at this; exact this.symm)
  have hsub : commonSet μStar μ ⊆ commonSet μStar μ' := fun v hv =>
    blockingMove_preserves_common (G.ne_of_adj hb.1) hb.2.1 hv hx0 hy0
  have hx1 : x ∈ commonSet μStar μ' := by
    rw [mem_commonSet_iff]; exact ⟨hxs, blockingMove_apply_left μ _ _⟩
  have hy1 : μStar.val x ∈ commonSet μStar μ' := by
    rw [mem_commonSet_iff]; refine ⟨fun h => hxs (by rw [μStar.2] at h; exact h.symm), ?_⟩
    rw [blockingMove_apply_right μ _ _, μStar.2]
  have h2 := card_commonSet_add_two hsub hx1 hy1 hx0 hy0 hxs.symm
  exact ⟨1, μ', le_refl 1, kReachableIn_single hstep, hstep.isAcceptable_right, by omega⟩

omit [Fintype α] [DecidableEq α] in
private theorem blocking_from_single_left {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    {μ' : Matching α} {o u : α} (hadj : G.Adj o u) (ho : μ'.val o = o)
    (hu : rank u o < rank u (μ'.val u)) :
    IsKBlockingPair G rank 1 μ' o u :=
  ⟨hadj, by rw [ho]; exact G.ne_of_adj hadj,
   by rw [ho]; have := hself o u hadj; omega, by omega⟩

omit [Fintype α] [DecidableEq α] in
private theorem blocking_two_singles {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    {μ' : Matching α} {a b : α} (hadj : G.Adj a b) (ha : μ'.val a = a) (hb : μ'.val b = b) :
    IsKBlockingPair G rank 1 μ' a b :=
  blocking_from_single_left hself hadj ha (by rw [hb]; exact hself b a hadj.symm)

omit [DecidableEq α] in
private theorem adj_muStar_of_mem_overSet {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    {μStar μ : Matching α} (haccS : IsAcceptable G μStar) (hacc : IsAcceptable G μ)
    (hOtoU_S : ∀ o ∈ overSet rank μStar μ, μStar.val o ∈ underSet rank μStar μ)
    {o : α} (ho : o ∈ overSet rank μStar μ) : G.Adj o (μStar.val o) := by
  have h := adj_muStar_of_mem_underSet hself haccS hacc (hOtoU_S o ho)
  rw [μStar.2] at h; exact h.symm

omit [DecidableEq α] in
private theorem ne_of_mem_under_over {rank : α → α → ℕ} {μStar μ : Matching α} {u o : α}
    (hu : u ∈ underSet rank μStar μ) (ho : o ∈ overSet rank μStar μ) : u ≠ o := by
  intro h; subst h
  simp only [underSet, overSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ho; omega

omit [DecidableEq α] in
private theorem muStar_ne_mu_of_mem_overSet {rank : α → α → ℕ} {μStar μ : Matching α} {o : α}
    (ho : o ∈ overSet rank μStar μ) : μStar.val o ≠ μ.val o := by
  simp only [overSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho
  intro h; rw [h] at ho; omega

/-- Case C1 (`j = u₂`): 2 moves `(u₁, u₂)` then `(o₂, u₃)` increase `commonSet` by at least 2. -/
private theorem exists_progress_caseC1 {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    {μStar μ : Matching α} (haccS : IsAcceptable G μStar) (hacc : IsAcceptable G μ)
    (hUtoO_mu : ∀ u ∈ underSet rank μStar μ, μ.val u ∈ overSet rank μStar μ)
    (hOtoU_S : ∀ o ∈ overSet rank μStar μ, μStar.val o ∈ underSet rank μStar μ)
    {u₁ : α} (hu₁ : u₁ ∈ underSet rank μStar μ)
    (hb : IsKBlockingPair G rank 1 μ u₁ (μStar.val (μ.val u₁)))
    (hpref : rank u₁ (μStar.val u₁) < rank u₁ (μStar.val (μ.val u₁))) :
    ∃ (d : ℕ) (μ' : Matching α),
      1 ≤ d ∧ KReachableIn G rank 1 d μ μ' ∧ IsAcceptable G μ' ∧
      (commonSet μStar μ).card + d ≤ (commonSet μStar μ').card := by
  let o₁ := μ.val u₁
  let u₂ := μStar.val o₁
  let o₂ := μ.val u₂
  let u₃ := μStar.val o₂
  have ho₁ : o₁ ∈ overSet rank μStar μ := hUtoO_mu u₁ hu₁
  have hu₂ : u₂ ∈ underSet rank μStar μ := hOtoU_S o₁ ho₁
  have ho₂ : o₂ ∈ overSet rank μStar μ := hUtoO_mu u₂ hu₂
  have hu₃ : u₃ ∈ underSet rank μStar μ := hOtoU_S o₂ ho₂
  have hadj_o₂u₃ : G.Adj o₂ u₃ := adj_muStar_of_mem_overSet hself haccS hacc hOtoU_S ho₂
  have ho₂_ne_u₃ : o₂ ≠ u₃ := G.ne_of_adj hadj_o₂u₃
  let μ₁ := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hstep1 : KBlockingStep G rank 1 μ μ₁ := ⟨hacc, u₁, u₂, hb, rfl⟩
  have ho₂_ne_u₂ : o₂ ≠ u₂ := by
    have h := adj_mu_of_mem_overSet hself haccS hacc ho₂; rw [μ.2] at h; exact G.ne_of_adj h
  have ho₂_single : μ₁.val o₂ = o₂ := blockingMove_apply_old_right μ _ _ ho₂_ne_u₂
  have hu₃_lt : rank u₃ o₂ < rank u₃ (μ₁.val u₃) := by
    by_cases h31 : u₃ = u₁
    · have ho₂_eq : o₂ = μStar.val u₁ := by rw [← h31]; dsimp [u₃]; rw [μStar.2]
      rw [h31, blockingMove_apply_left μ _ _, ho₂_eq]; exact hpref
    · have h32 : u₃ ≠ u₂ := by
        have := muStar_ne_mu_of_mem_overSet ho₂; rwa [μ.2] at this
      have h3o₁ : u₃ ≠ o₁ := ne_of_mem_under_over hu₃ ho₁
      have h3o₂ : u₃ ≠ o₂ := ho₂_ne_u₃.symm
      rw [blockingMove_apply_other μ _ _ h31 h32 h3o₁ h3o₂]
      have hlt : rank u₃ (μStar.val u₃) < rank u₃ (μ.val u₃) := by simpa [underSet] using hu₃
      have hSo₂ : μStar.val u₃ = o₂ := by dsimp [u₃]; rw [μStar.2]
      rwa [hSo₂] at hlt
  have hb2 : IsKBlockingPair G rank 1 μ₁ o₂ u₃ :=
    blocking_from_single_left hself hadj_o₂u₃ ho₂_single hu₃_lt
  let μ₂ := blockingMove μ₁ (G.ne_of_adj hb2.1) hb2.2.1
  have hstep2 : KBlockingStep G rank 1 μ₁ μ₂ := ⟨hstep1.isAcceptable_right, o₂, u₃, hb2, rfl⟩
  have hsub1 : commonSet μStar μ ⊆ commonSet μStar μ₁ := fun v hv =>
    blockingMove_preserves_common _ _ hv
      (not_mem_commonSet_of_mem_underSet hu₁) (not_mem_commonSet_of_mem_underSet hu₂)
  have hsub2 : commonSet μStar μ ⊆ commonSet μStar μ₂ := fun v hv => by
    have hv1 := hsub1 hv
    have ho₂_not : o₂ ∉ commonSet μStar μ₁ := by
      rw [mem_commonSet_iff, ho₂_single]; intro h; exact ho₂_ne_u₃ h.2
    have hu₃_not : u₃ ∉ commonSet μStar μ₁ := by
      rw [mem_commonSet_iff]; intro h; rw [h.2] at hu₃_lt
      have hSo₂ : μStar.val u₃ = o₂ := by dsimp [u₃]; rw [μStar.2]
      rw [hSo₂] at hu₃_lt; omega
    exact blockingMove_preserves_common _ _ hv1 ho₂_not hu₃_not
  have ho₂_in : o₂ ∈ commonSet μStar μ₂ :=
    mem_commonSet_iff.mpr ⟨ho₂_ne_u₃.symm, blockingMove_apply_left μ₁ _ _⟩
  have hu₃_in : u₃ ∈ commonSet μStar μ₂ :=
    mem_commonSet_iff.mpr ⟨by dsimp [u₃]; rw [μStar.2]; exact ho₂_ne_u₃,
      by rw [blockingMove_apply_right μ₁ _ _]; dsimp [u₃]; rw [μStar.2]⟩
  have hcard := card_commonSet_add_two hsub2 ho₂_in hu₃_in
    (not_mem_commonSet_of_mem_overSet ho₂) (not_mem_commonSet_of_mem_underSet hu₃) ho₂_ne_u₃
  exact ⟨2, μ₂, by omega, kReachableIn_head hstep1 (kReachableIn_single hstep2), hstep2.isAcceptable_right, hcard⟩

/-- Case C2 (`j ≠ u₂` and `j ∉ commonSet μStar μ`): 2 moves `(u₁, j)` then `(o₁, u₂)` increase
`commonSet` by at least 2. -/
private theorem exists_progress_caseC2 {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    {μStar μ : Matching α} (haccS : IsAcceptable G μStar) (hacc : IsAcceptable G μ)
    (hUtoO_mu : ∀ u ∈ underSet rank μStar μ, μ.val u ∈ overSet rank μStar μ)
    (hOtoU_S : ∀ o ∈ overSet rank μStar μ, μStar.val o ∈ underSet rank μStar μ)
    {u₁ j : α} (hu₁ : u₁ ∈ underSet rank μStar μ)
    (hb : IsKBlockingPair G rank 1 μ u₁ j)
    (hju₂ : j ≠ μStar.val (μ.val u₁)) (hjnot : j ∉ commonSet μStar μ) :
    ∃ (d : ℕ) (μ' : Matching α),
      1 ≤ d ∧ KReachableIn G rank 1 d μ μ' ∧ IsAcceptable G μ' ∧
      (commonSet μStar μ).card + d ≤ (commonSet μStar μ').card := by
  let o₁ := μ.val u₁
  let u₂ := μStar.val o₁
  have ho₁ : o₁ ∈ overSet rank μStar μ := hUtoO_mu u₁ hu₁
  have hu₂ : u₂ ∈ underSet rank μStar μ := hOtoU_S o₁ ho₁
  have hadj_o₁u₂ : G.Adj o₁ u₂ := adj_muStar_of_mem_overSet hself haccS hacc hOtoU_S ho₁
  have ho₁_ne_u₂ : o₁ ≠ u₂ := G.ne_of_adj hadj_o₁u₂
  let μ₁ := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hstep1 : KBlockingStep G rank 1 μ μ₁ := ⟨hacc, u₁, j, hb, rfl⟩
  have ho₁_ne_u₁ : o₁ ≠ u₁ := by
    have h := adj_mu_of_mem_overSet hself haccS hacc ho₁; rw [μ.2] at h; exact G.ne_of_adj h
  have ho₁_single : μ₁.val o₁ = o₁ := blockingMove_apply_old_left μ _ _ ho₁_ne_u₁
  have hu₂_lt : rank u₂ o₁ < rank u₂ (μ₁.val u₂) := by
    have h21 : u₂ ≠ u₁ := by
      have := muStar_ne_mu_of_mem_overSet ho₁; rwa [μ.2] at this
    have h2j : u₂ ≠ j := hju₂.symm
    have h2o₁ : u₂ ≠ o₁ := ho₁_ne_u₂.symm
    by_cases h2mj : u₂ = μ.val j
    · have hmj_ne_j : μ.val j ≠ j := fun h => h2j (h2mj.trans h)
      have hsingle : μ₁.val u₂ = u₂ := by rw [h2mj]; exact blockingMove_apply_old_right μ _ _ hmj_ne_j
      rw [hsingle]; exact hself u₂ o₁ hadj_o₁u₂.symm
    · rw [blockingMove_apply_other μ _ _ h21 h2j h2o₁ h2mj]
      have hlt : rank u₂ (μStar.val u₂) < rank u₂ (μ.val u₂) := by simpa [underSet] using hu₂
      have hSo₁ : μStar.val u₂ = o₁ := by dsimp [u₂]; rw [μStar.2]
      rwa [hSo₁] at hlt
  have hb2 : IsKBlockingPair G rank 1 μ₁ o₁ u₂ :=
    blocking_from_single_left hself hadj_o₁u₂ ho₁_single hu₂_lt
  let μ₂ := blockingMove μ₁ (G.ne_of_adj hb2.1) hb2.2.1
  have hstep2 : KBlockingStep G rank 1 μ₁ μ₂ := ⟨hstep1.isAcceptable_right, o₁, u₂, hb2, rfl⟩
  have hsub1 : commonSet μStar μ ⊆ commonSet μStar μ₁ := fun v hv =>
    blockingMove_preserves_common _ _ hv (not_mem_commonSet_of_mem_underSet hu₁) hjnot
  have hsub2 : commonSet μStar μ ⊆ commonSet μStar μ₂ := fun v hv => by
    have hv1 := hsub1 hv
    have ho₁_not : o₁ ∉ commonSet μStar μ₁ := by
      rw [mem_commonSet_iff, ho₁_single]; intro h; exact ho₁_ne_u₂ h.2
    have hu₂_not : u₂ ∉ commonSet μStar μ₁ := by
      rw [mem_commonSet_iff]; intro h; rw [h.2] at hu₂_lt
      have hSo₁ : μStar.val u₂ = o₁ := by dsimp [u₂]; rw [μStar.2]
      rw [hSo₁] at hu₂_lt; omega
    exact blockingMove_preserves_common _ _ hv1 ho₁_not hu₂_not
  have ho₁_in : o₁ ∈ commonSet μStar μ₂ :=
    mem_commonSet_iff.mpr ⟨ho₁_ne_u₂.symm, blockingMove_apply_left μ₁ _ _⟩
  have hu₂_in : u₂ ∈ commonSet μStar μ₂ :=
    mem_commonSet_iff.mpr ⟨by dsimp [u₂]; rw [μStar.2]; exact ho₁_ne_u₂,
      by rw [blockingMove_apply_right μ₁ _ _]; dsimp [u₂]; rw [μStar.2]⟩
  have hcard := card_commonSet_add_two hsub2 ho₁_in hu₂_in
    (not_mem_commonSet_of_mem_overSet ho₁) (not_mem_commonSet_of_mem_underSet hu₂) ho₁_ne_u₂
  exact ⟨2, μ₂, by omega, kReachableIn_head hstep1 (kReachableIn_single hstep2), hstep2.isAcceptable_right, hcard⟩

omit [Fintype α] in
private theorem card_le_card_erase_add_one (A : Finset α) (x : α) :
    A.card ≤ (A.erase x).card + 1 := by
  by_cases hx : x ∈ A
  · have := Finset.card_erase_add_one hx; omega
  · rw [Finset.erase_eq_of_notMem hx]; omega

omit [Fintype α] in
private theorem card_union_le_of_disjoint {A B C : Finset α}
    (hAC : A ⊆ C) (hBC : B ⊆ C) (hdisj : Disjoint A B) :
    A.card + B.card ≤ C.card := by
  calc A.card + B.card
      = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ C.card := Finset.card_le_card (Finset.union_subset hAC hBC)

private theorem partner_mem_commonSet {μStar μ : Matching α} {j : α}
    (hj : j ∈ commonSet μStar μ) : μ.val j ∈ commonSet μStar μ := by
  rw [mem_commonSet_iff] at hj ⊢
  refine ⟨fun h => hj.1 (by rw [hj.2, μStar.2] at h; exact h.symm), ?_⟩
  rw [hj.2, μStar.2, ← hj.2, μ.2]

/-- Case C3a (`j ∈ commonSet μStar μ` and `u₃ = u₁`): 4 moves `(u₁,j), (o₁,u₂), (o₂,u₁), (j,c)`
restore `j, c` and add `o₁, u₂, o₂, u₁`, increasing `commonSet` by at least 4. -/
private theorem exists_progress_caseC3a {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    {μStar μ : Matching α} (haccS : IsAcceptable G μStar) (hacc : IsAcceptable G μ)
    (hUtoO_mu : ∀ u ∈ underSet rank μStar μ, μ.val u ∈ overSet rank μStar μ)
    (hOtoU_S : ∀ o ∈ overSet rank μStar μ, μStar.val o ∈ underSet rank μStar μ)
    {u₁ j : α} (hu₁ : u₁ ∈ underSet rank μStar μ)
    (hb : IsKBlockingPair G rank 1 μ u₁ j)
    (hj : j ∈ commonSet μStar μ)
    (hpref : rank u₁ (μStar.val u₁) < rank u₁ j)
    (h31 : μStar.val (μ.val (μStar.val (μ.val u₁))) = u₁) :
    ∃ (d : ℕ) (μ' : Matching α),
      1 ≤ d ∧ KReachableIn G rank 1 d μ μ' ∧ IsAcceptable G μ' ∧
      (commonSet μStar μ).card + d ≤ (commonSet μStar μ').card := by
  let c := μ.val j
  let o₁ := μ.val u₁
  let u₂ := μStar.val o₁
  let o₂ := μ.val u₂
  have hc : c ∈ commonSet μStar μ := partner_mem_commonSet hj
  have hjc_eq : μStar.val j = c := (mem_commonSet_iff.mp hj).2.symm
  have hSc : μStar.val c = j := by rw [← hjc_eq, μStar.2]
  have hj_ne_c : j ≠ c := by have := (mem_commonSet_iff.mp hj).1; rw [hjc_eq] at this; exact this.symm
  have hadj_jc : G.Adj j c := (hacc j).resolve_left hj_ne_c.symm
  have ho₁ : o₁ ∈ overSet rank μStar μ := hUtoO_mu u₁ hu₁
  have hu₂ : u₂ ∈ underSet rank μStar μ := hOtoU_S o₁ ho₁
  have ho₂ : o₂ ∈ overSet rank μStar μ := hUtoO_mu u₂ hu₂
  have hadj_o₁u₂ : G.Adj o₁ u₂ := adj_muStar_of_mem_overSet hself haccS hacc hOtoU_S ho₁
  have hadj_o₂u₁ : G.Adj o₂ u₁ := by rw [← h31]; exact adj_muStar_of_mem_overSet hself haccS hacc hOtoU_S ho₂
  have hu₁_ne_u₂ : u₁ ≠ u₂ := by have := muStar_ne_mu_of_mem_overSet ho₁; rw [μ.2] at this; exact this.symm
  have ho₁_ne_o₂ : o₁ ≠ o₂ := fun h => hu₁_ne_u₂ (μ.val.injective h)
  have ho₁_ne_u₁ : o₁ ≠ u₁ := (ne_of_mem_under_over hu₁ ho₁).symm
  have ho₁_ne_u₂ : o₁ ≠ u₂ := G.ne_of_adj hadj_o₁u₂
  have ho₂_ne_u₁ : o₂ ≠ u₁ := G.ne_of_adj hadj_o₂u₁
  have ho₂_ne_u₂ : o₂ ≠ u₂ := (ne_of_mem_under_over hu₂ ho₂).symm
  have hnot_u₁ := not_mem_commonSet_of_mem_underSet hu₁
  have hnot_u₂ := not_mem_commonSet_of_mem_underSet hu₂
  have hnot_o₁ := not_mem_commonSet_of_mem_overSet ho₁
  have hnot_o₂ := not_mem_commonSet_of_mem_overSet ho₂
  have hne_cm : ∀ {a b : α}, a ∈ commonSet μStar μ → b ∉ commonSet μStar μ → a ≠ b :=
    fun ha hb' h => hb' (h ▸ ha)
  -- Move 1: (u₁, j)
  let μ₁ := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hstep1 : KBlockingStep G rank 1 μ μ₁ := ⟨hacc, u₁, j, hb, rfl⟩
  have h1_o₁ : μ₁.val o₁ = o₁ := blockingMove_apply_old_left μ _ _ ho₁_ne_u₁
  have h1_c : μ₁.val c = c := blockingMove_apply_old_right μ _ _ hj_ne_c.symm
  have h1_u₂ : μ₁.val u₂ = o₂ := blockingMove_apply_other μ _ _ hu₁_ne_u₂.symm
    (hne_cm hj hnot_u₂).symm ho₁_ne_u₂.symm (hne_cm hc hnot_u₂).symm
  have h1_u₁ : μ₁.val u₁ = j := blockingMove_apply_left μ _ _
  -- Move 2: (o₁, u₂)
  have hu₂_lt : rank u₂ o₁ < rank u₂ (μ₁.val u₂) := by
    rw [h1_u₂]
    have hlt : rank u₂ (μStar.val u₂) < rank u₂ (μ.val u₂) := by simpa [underSet] using hu₂
    have hSo₁ : μStar.val u₂ = o₁ := by dsimp [u₂]; rw [μStar.2]
    rwa [hSo₁] at hlt
  have hb2 : IsKBlockingPair G rank 1 μ₁ o₁ u₂ := blocking_from_single_left hself hadj_o₁u₂ h1_o₁ hu₂_lt
  let μ₂ := blockingMove μ₁ (G.ne_of_adj hb2.1) hb2.2.1
  have hstep2 : KBlockingStep G rank 1 μ₁ μ₂ := ⟨hstep1.isAcceptable_right, o₁, u₂, hb2, rfl⟩
  have h2_o₂ : μ₂.val o₂ = o₂ := by
    have : μ₁.val u₂ = o₂ := h1_u₂
    rw [← this]; exact blockingMove_apply_old_right μ₁ _ _ (by rw [this]; exact ho₂_ne_u₂)
  have h2_u₁ : μ₂.val u₁ = j := by
    rw [← h1_u₁]; exact blockingMove_apply_other μ₁ _ _ ho₁_ne_u₁.symm hu₁_ne_u₂
      (by rw [h1_o₁]; exact ho₁_ne_u₁.symm) (by rw [h1_u₂]; exact ho₂_ne_u₁.symm)
  have h2_c : μ₂.val c = c := (blockingMove_apply_other μ₁ _ _ (hne_cm hc hnot_o₁) (hne_cm hc hnot_u₂)
    (by rw [h1_o₁]; exact hne_cm hc hnot_o₁) (by rw [h1_u₂]; exact hne_cm hc hnot_o₂)).trans h1_c
  -- Move 3: (o₂, u₁)
  have hu₁_lt : rank u₁ o₂ < rank u₁ (μ₂.val u₁) := by
    rw [h2_u₁]; have hSo₂ : μStar.val u₁ = o₂ := by rw [← h31, μStar.2]
    rwa [hSo₂] at hpref
  have hb3 : IsKBlockingPair G rank 1 μ₂ o₂ u₁ := blocking_from_single_left hself hadj_o₂u₁ h2_o₂ hu₁_lt
  let μ₃ := blockingMove μ₂ (G.ne_of_adj hb3.1) hb3.2.1
  have hstep3 : KBlockingStep G rank 1 μ₂ μ₃ := ⟨hstep2.isAcceptable_right, o₂, u₁, hb3, rfl⟩
  have h3_j : μ₃.val j = j := by
    rw [← h2_u₁]; exact blockingMove_apply_old_right μ₂ _ _ (by rw [h2_u₁]; exact hne_cm hj hnot_u₁)
  have h3_c : μ₃.val c = c := (blockingMove_apply_other μ₂ _ _ (hne_cm hc hnot_o₂) (hne_cm hc hnot_u₁)
    (by rw [h2_o₂]; exact hne_cm hc hnot_o₂) (by rw [h2_u₁]; exact hj_ne_c.symm)).trans h2_c
  -- Move 4: (j, c)
  have hb4 : IsKBlockingPair G rank 1 μ₃ j c := blocking_two_singles hself hadj_jc h3_j h3_c
  let μ₄ := blockingMove μ₃ (G.ne_of_adj hb4.1) hb4.2.1
  have hstep4 : KBlockingStep G rank 1 μ₃ μ₄ := ⟨hstep3.isAcceptable_right, j, c, hb4, rfl⟩
  -- Common set accounting
  have hsub : commonSet μStar μ ⊆ commonSet μStar μ₄ := by
    intro v hv
    by_cases hvj : v = j
    · subst hvj; exact mem_commonSet_iff.mpr ⟨by rw [hjc_eq]; exact hj_ne_c.symm, by rw [blockingMove_apply_left μ₃ _ _, hjc_eq]⟩
    by_cases hvc : v = c
    · subst hvc; exact mem_commonSet_iff.mpr ⟨by rw [hSc]; exact hj_ne_c, by rw [blockingMove_apply_right μ₃ _ _, hSc]⟩
    have hv' := mem_commonSet_iff.mp hv
    have hv1 : μ₁.val v = μ.val v := blockingMove_apply_other μ _ _ (hne_cm hv hnot_u₁) hvj
      (hne_cm hv hnot_o₁) hvc
    have hv2 : μ₂.val v = μ.val v := by
      rw [← hv1]; exact blockingMove_apply_other μ₁ _ _ (hne_cm hv hnot_o₁) (hne_cm hv hnot_u₂)
        (by rw [h1_o₁]; exact hne_cm hv hnot_o₁) (by rw [h1_u₂]; exact hne_cm hv hnot_o₂)
    have hv3 : μ₃.val v = μ.val v := by
      rw [← hv2]; exact blockingMove_apply_other μ₂ _ _ (hne_cm hv hnot_o₂) (hne_cm hv hnot_u₁)
        (by rw [h2_o₂]; exact hne_cm hv hnot_o₂) (by rw [h2_u₁]; exact hvj)
    have hv4 : μ₄.val v = μ.val v := by
      rw [← hv3]; exact blockingMove_apply_other μ₃ _ _ hvj hvc (by rw [h3_j]; exact hvj) (by rw [h3_c]; exact hvc)
    exact mem_commonSet_iff.mpr ⟨hv'.1, hv4.trans hv'.2⟩
  have hnew_o₁ : o₁ ∈ commonSet μStar μ₄ := by
    have h3 : μ₃.val o₁ = u₂ := by
      have h2 : μ₂.val o₁ = u₂ := blockingMove_apply_left μ₁ _ _
      rw [← h2]; exact blockingMove_apply_other μ₂ _ _ ho₁_ne_o₂ ho₁_ne_u₁
        (by rw [h2_o₂]; exact ho₁_ne_o₂) (by rw [h2_u₁]; exact (hne_cm hj hnot_o₁).symm)
    have h4 : μ₄.val o₁ = u₂ := by
      rw [← h3]; exact blockingMove_apply_other μ₃ _ _ (hne_cm hj hnot_o₁).symm
        (hne_cm hc hnot_o₁).symm (by rw [h3_j]; exact (hne_cm hj hnot_o₁).symm)
        (by rw [h3_c]; exact (hne_cm hc hnot_o₁).symm)
    exact mem_commonSet_iff.mpr ⟨ho₁_ne_u₂.symm, h4⟩
  have hnew_u₂ : u₂ ∈ commonSet μStar μ₄ := by
    have := partner_mem_commonSet hnew_o₁
    have heq : μ₄.val o₁ = u₂ := (mem_commonSet_iff.mp hnew_o₁).2
    rwa [heq] at this
  have hnew_o₂ : o₂ ∈ commonSet μStar μ₄ := by
    have h3 : μ₃.val o₂ = u₁ := blockingMove_apply_left μ₂ _ _
    have h4 : μ₄.val o₂ = u₁ := by
      rw [← h3]; exact blockingMove_apply_other μ₃ _ _ (hne_cm hj hnot_o₂).symm
        (hne_cm hc hnot_o₂).symm (by rw [h3_j]; exact (hne_cm hj hnot_o₂).symm)
        (by rw [h3_c]; exact (hne_cm hc hnot_o₂).symm)
    exact mem_commonSet_iff.mpr ⟨by rw [h31]; exact ho₂_ne_u₁.symm, by rw [h31]; exact h4⟩
  have hnew_u₁ : u₁ ∈ commonSet μStar μ₄ := by
    have := partner_mem_commonSet hnew_o₂
    have heq : μ₄.val o₂ = u₁ := by rw [← h31]; exact (mem_commonSet_iff.mp hnew_o₂).2
    rwa [heq] at this
  let T : Finset α := {o₁, u₂, o₂, u₁}
  have hT_sub : T ⊆ commonSet μStar μ₄ := by
    intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hdisj : Disjoint (commonSet μStar μ) T := by
    rw [Finset.disjoint_right]; intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hT_card : T.card = 4 := by
    change ({o₁, u₂, o₂, u₁} : Finset α).card = 4
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ho₂_ne_u₁]
    · simp [ho₂_ne_u₂.symm, hu₁_ne_u₂.symm]
    · simp [ho₁_ne_u₂, ho₁_ne_o₂, ho₁_ne_u₁]
  have hcard := card_union_le_of_disjoint hsub hT_sub hdisj
  rw [hT_card] at hcard
  exact ⟨4, μ₄, by omega,
    kReachableIn_head hstep1 (kReachableIn_head hstep2 (kReachableIn_head hstep3 (kReachableIn_single hstep4))),
    hstep4.isAcceptable_right, hcard⟩

/-- Case C3b (`j ∈ commonSet μStar μ` and `u₃ ≠ u₁`): 4 moves `(u₁,j), (o₁,u₂), (o₂,u₃), (o₃,u₄)`
lose at most `j, c` from `commonSet` and add 6 distinct vertices `o₁, u₂, o₂, u₃, o₃, u₄`,
increasing `commonSet` by at least 4. -/
private theorem exists_progress_caseC3b {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    {μStar μ : Matching α} (haccS : IsAcceptable G μStar) (hacc : IsAcceptable G μ)
    (hUtoO_mu : ∀ u ∈ underSet rank μStar μ, μ.val u ∈ overSet rank μStar μ)
    (hOtoU_S : ∀ o ∈ overSet rank μStar μ, μStar.val o ∈ underSet rank μStar μ)
    {u₁ j : α} (hu₁ : u₁ ∈ underSet rank μStar μ)
    (hb : IsKBlockingPair G rank 1 μ u₁ j)
    (hj : j ∈ commonSet μStar μ)
    (hpref : rank u₁ (μStar.val u₁) < rank u₁ j)
    (h31 : μStar.val (μ.val (μStar.val (μ.val u₁))) ≠ u₁) :
    ∃ (d : ℕ) (μ' : Matching α),
      1 ≤ d ∧ KReachableIn G rank 1 d μ μ' ∧ IsAcceptable G μ' ∧
      (commonSet μStar μ).card + d ≤ (commonSet μStar μ').card := by
  let c := μ.val j
  let o₁ := μ.val u₁
  let u₂ := μStar.val o₁
  let o₂ := μ.val u₂
  let u₃ := μStar.val o₂
  let o₃ := μ.val u₃
  let u₄ := μStar.val o₃
  have hc : c ∈ commonSet μStar μ := partner_mem_commonSet hj
  have ho₁ : o₁ ∈ overSet rank μStar μ := hUtoO_mu u₁ hu₁
  have hu₂ : u₂ ∈ underSet rank μStar μ := hOtoU_S o₁ ho₁
  have ho₂ : o₂ ∈ overSet rank μStar μ := hUtoO_mu u₂ hu₂
  have hu₃ : u₃ ∈ underSet rank μStar μ := hOtoU_S o₂ ho₂
  have ho₃ : o₃ ∈ overSet rank μStar μ := hUtoO_mu u₃ hu₃
  have hu₄ : u₄ ∈ underSet rank μStar μ := hOtoU_S o₃ ho₃
  have hadj_o₁u₂ : G.Adj o₁ u₂ := adj_muStar_of_mem_overSet hself haccS hacc hOtoU_S ho₁
  have hadj_o₂u₃ : G.Adj o₂ u₃ := adj_muStar_of_mem_overSet hself haccS hacc hOtoU_S ho₂
  have hadj_o₃u₄ : G.Adj o₃ u₄ := adj_muStar_of_mem_overSet hself haccS hacc hOtoU_S ho₃
  have hu₁_ne_u₂ : u₁ ≠ u₂ := by have := muStar_ne_mu_of_mem_overSet ho₁; rw [μ.2] at this; exact this.symm
  have hu₃_ne_u₂ : u₃ ≠ u₂ := by have := muStar_ne_mu_of_mem_overSet ho₂; rwa [μ.2] at this
  have ho₁_ne_o₂ : o₁ ≠ o₂ := fun h => hu₁_ne_u₂ (μ.val.injective h)
  have ho₁_ne_o₃ : o₁ ≠ o₃ := fun h => h31 (μ.val.injective h).symm
  have ho₂_ne_o₃ : o₂ ≠ o₃ := fun h => hu₃_ne_u₂ (μ.val.injective h).symm
  have hu₂_ne_u₄ : u₂ ≠ u₄ := fun h => ho₁_ne_o₃ (μStar.val.injective h)
  have hu₃_ne_u₄ : u₃ ≠ u₄ := fun h => ho₂_ne_o₃ (μStar.val.injective h)
  have hnot_u₁ := not_mem_commonSet_of_mem_underSet hu₁
  have hnot_u₂ := not_mem_commonSet_of_mem_underSet hu₂
  have hnot_u₃ := not_mem_commonSet_of_mem_underSet hu₃
  have hnot_u₄ := not_mem_commonSet_of_mem_underSet hu₄
  have hnot_o₁ := not_mem_commonSet_of_mem_overSet ho₁
  have hnot_o₂ := not_mem_commonSet_of_mem_overSet ho₂
  have hnot_o₃ := not_mem_commonSet_of_mem_overSet ho₃
  have hne_cm : ∀ {a b : α}, a ∈ commonSet μStar μ → b ∉ commonSet μStar μ → a ≠ b :=
    fun ha hb' h => hb' (h ▸ ha)
  -- Move 1: (u₁, j)
  let μ₁ := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hstep1 : KBlockingStep G rank 1 μ μ₁ := ⟨hacc, u₁, j, hb, rfl⟩
  have h1_o₁ : μ₁.val o₁ = o₁ := blockingMove_apply_old_left μ _ _ (ne_of_mem_under_over hu₁ ho₁).symm
  have h1_u₁ : μ₁.val u₁ = j := blockingMove_apply_left μ _ _
  have h1_u₂ : μ₁.val u₂ = o₂ := blockingMove_apply_other μ _ _ hu₁_ne_u₂.symm
    (hne_cm hj hnot_u₂).symm (ne_of_mem_under_over hu₂ ho₁) (hne_cm hc hnot_u₂).symm
  have h1_u₃ : μ₁.val u₃ = o₃ := blockingMove_apply_other μ _ _ h31
    (hne_cm hj hnot_u₃).symm (ne_of_mem_under_over hu₃ ho₁) (hne_cm hc hnot_u₃).symm
  -- Move 2: (o₁, u₂)
  have hu₂_lt : rank u₂ o₁ < rank u₂ (μ₁.val u₂) := by
    rw [h1_u₂]; have hlt : rank u₂ (μStar.val u₂) < rank u₂ (μ.val u₂) := by simpa [underSet] using hu₂
    have hSo₁ : μStar.val u₂ = o₁ := by dsimp [u₂]; rw [μStar.2]
    rwa [hSo₁] at hlt
  have hb2 : IsKBlockingPair G rank 1 μ₁ o₁ u₂ := blocking_from_single_left hself hadj_o₁u₂ h1_o₁ hu₂_lt
  let μ₂ := blockingMove μ₁ (G.ne_of_adj hb2.1) hb2.2.1
  have hstep2 : KBlockingStep G rank 1 μ₁ μ₂ := ⟨hstep1.isAcceptable_right, o₁, u₂, hb2, rfl⟩
  have h2_o₁ : μ₂.val o₁ = u₂ := blockingMove_apply_left μ₁ _ _
  have h2_o₂ : μ₂.val o₂ = o₂ := by
    rw [← h1_u₂]; exact blockingMove_apply_old_right μ₁ _ _ (by rw [h1_u₂]; exact (ne_of_mem_under_over hu₂ ho₂).symm)
  have h2_u₁ : μ₂.val u₁ = j := (blockingMove_apply_other μ₁ _ _ (ne_of_mem_under_over hu₁ ho₁) hu₁_ne_u₂
    (by rw [h1_o₁]; exact ne_of_mem_under_over hu₁ ho₁) (by rw [h1_u₂]; exact ne_of_mem_under_over hu₁ ho₂)).trans h1_u₁
  have h2_u₃ : μ₂.val u₃ = o₃ := (blockingMove_apply_other μ₁ _ _ (ne_of_mem_under_over hu₃ ho₁) hu₃_ne_u₂
    (by rw [h1_o₁]; exact ne_of_mem_under_over hu₃ ho₁) (by rw [h1_u₂]; exact ne_of_mem_under_over hu₃ ho₂)).trans h1_u₃
  -- Move 3: (o₂, u₃)
  have hu₃_lt : rank u₃ o₂ < rank u₃ (μ₂.val u₃) := by
    rw [h2_u₃]; have hlt : rank u₃ (μStar.val u₃) < rank u₃ (μ.val u₃) := by simpa [underSet] using hu₃
    have hSo₂ : μStar.val u₃ = o₂ := by dsimp [u₃]; rw [μStar.2]
    rwa [hSo₂] at hlt
  have hb3 : IsKBlockingPair G rank 1 μ₂ o₂ u₃ := blocking_from_single_left hself hadj_o₂u₃ h2_o₂ hu₃_lt
  let μ₃ := blockingMove μ₂ (G.ne_of_adj hb3.1) hb3.2.1
  have hstep3 : KBlockingStep G rank 1 μ₂ μ₃ := ⟨hstep2.isAcceptable_right, o₂, u₃, hb3, rfl⟩
  have h3_o₁ : μ₃.val o₁ = u₂ := (blockingMove_apply_other μ₂ _ _ ho₁_ne_o₂ (ne_of_mem_under_over hu₃ ho₁).symm
    (by rw [h2_o₂]; exact ho₁_ne_o₂) (by rw [h2_u₃]; exact ho₁_ne_o₃)).trans h2_o₁
  have h3_o₂ : μ₃.val o₂ = u₃ := blockingMove_apply_left μ₂ _ _
  have h3_o₃ : μ₃.val o₃ = o₃ := by
    rw [← h2_u₃]; exact blockingMove_apply_old_right μ₂ _ _ (by rw [h2_u₃]; exact (ne_of_mem_under_over hu₃ ho₃).symm)
  have h3_u₁ : μ₃.val u₁ = j := (blockingMove_apply_other μ₂ _ _ (ne_of_mem_under_over hu₁ ho₂) h31.symm
    (by rw [h2_o₂]; exact ne_of_mem_under_over hu₁ ho₂) (by rw [h2_u₃]; exact ne_of_mem_under_over hu₁ ho₃)).trans h2_u₁
  -- Move 4: (o₃, u₄)
  have h3_u₄_cases : μ₃.val u₄ = j ∨ (μ₃.val u₄ = μ.val u₄ ∧ u₄ ≠ u₁) := by
    by_cases h41 : u₄ = u₁
    · left; rw [h41, h3_u₁]
    · right; refine ⟨?_, h41⟩
      have h1_u₄ : μ₁.val u₄ = μ.val u₄ := blockingMove_apply_other μ _ _ h41
        (hne_cm hj hnot_u₄).symm (ne_of_mem_under_over hu₄ ho₁) (hne_cm hc hnot_u₄).symm
      have h2_u₄ : μ₂.val u₄ = μ.val u₄ := (blockingMove_apply_other μ₁ _ _ (ne_of_mem_under_over hu₄ ho₁)
        hu₂_ne_u₄.symm (by rw [h1_o₁]; exact ne_of_mem_under_over hu₄ ho₁)
        (by rw [h1_u₂]; exact ne_of_mem_under_over hu₄ ho₂)).trans h1_u₄
      exact (blockingMove_apply_other μ₂ _ _ (ne_of_mem_under_over hu₄ ho₂) hu₃_ne_u₄.symm
        (by rw [h2_o₂]; exact ne_of_mem_under_over hu₄ ho₂)
        (by rw [h2_u₃]; exact ne_of_mem_under_over hu₄ ho₃)).trans h2_u₄
  have hu₄_lt : rank u₄ o₃ < rank u₄ (μ₃.val u₄) := by
    rcases h3_u₄_cases with h4j | ⟨h4m, _⟩
    · rw [h4j]
      by_cases h41 : u₄ = u₁
      · rw [h41]; have hSo₃ : μStar.val u₁ = o₃ := by rw [← h41]; dsimp [u₄]; rw [μStar.2]
        rwa [hSo₃] at hpref
      · exfalso
        have h1_u₄ : μ₁.val u₄ = μ.val u₄ := blockingMove_apply_other μ _ _ h41
          (hne_cm hj hnot_u₄).symm (ne_of_mem_under_over hu₄ ho₁) (hne_cm hc hnot_u₄).symm
        have h2_u₄ : μ₂.val u₄ = μ.val u₄ := (blockingMove_apply_other μ₁ _ _ (ne_of_mem_under_over hu₄ ho₁)
          hu₂_ne_u₄.symm (by rw [h1_o₁]; exact ne_of_mem_under_over hu₄ ho₁)
          (by rw [h1_u₂]; exact ne_of_mem_under_over hu₄ ho₂)).trans h1_u₄
        have h3_u₄ : μ₃.val u₄ = μ.val u₄ := (blockingMove_apply_other μ₂ _ _ (ne_of_mem_under_over hu₄ ho₂)
          hu₃_ne_u₄.symm (by rw [h2_o₂]; exact ne_of_mem_under_over hu₄ ho₂)
          (by rw [h2_u₃]; exact ne_of_mem_under_over hu₄ ho₃)).trans h2_u₄
        exact not_mem_commonSet_of_mem_overSet (hUtoO_mu u₄ hu₄) (h3_u₄ ▸ h4j.symm ▸ hj)
    · rw [h4m]; have hlt : rank u₄ (μStar.val u₄) < rank u₄ (μ.val u₄) := by simpa [underSet] using hu₄
      have hSo₃ : μStar.val u₄ = o₃ := by dsimp [u₄]; rw [μStar.2]
      rwa [hSo₃] at hlt
  have hb4 : IsKBlockingPair G rank 1 μ₃ o₃ u₄ := blocking_from_single_left hself hadj_o₃u₄ h3_o₃ hu₄_lt
  let μ₄ := blockingMove μ₃ (G.ne_of_adj hb4.1) hb4.2.1
  have hstep4 : KBlockingStep G rank 1 μ₃ μ₄ := ⟨hstep3.isAcceptable_right, o₃, u₄, hb4, rfl⟩
  -- Common set accounting
  let S : Finset α := ((commonSet μStar μ).erase j).erase c
  have hS_sub : S ⊆ commonSet μStar μ₄ := by
    intro v hv
    simp only [S, Finset.mem_erase] at hv
    rcases hv with ⟨hvc, hvj, hvc_mem⟩
    have hv' := mem_commonSet_iff.mp hvc_mem
    have hv1 : μ₁.val v = μ.val v := blockingMove_apply_other μ _ _ (hne_cm hvc_mem hnot_u₁) hvj
      (hne_cm hvc_mem hnot_o₁) hvc
    have hv2 : μ₂.val v = μ.val v := (blockingMove_apply_other μ₁ _ _ (hne_cm hvc_mem hnot_o₁)
      (hne_cm hvc_mem hnot_u₂) (by rw [h1_o₁]; exact hne_cm hvc_mem hnot_o₁)
      (by rw [h1_u₂]; exact hne_cm hvc_mem hnot_o₂)).trans hv1
    have hv3 : μ₃.val v = μ.val v := (blockingMove_apply_other μ₂ _ _ (hne_cm hvc_mem hnot_o₂)
      (hne_cm hvc_mem hnot_u₃) (by rw [h2_o₂]; exact hne_cm hvc_mem hnot_o₂)
      (by rw [h2_u₃]; exact hne_cm hvc_mem hnot_o₃)).trans hv2
    have hv_ne_m3u₄ : v ≠ μ₃.val u₄ := by
      rcases h3_u₄_cases with h4j | ⟨h4m, _⟩
      · rw [h4j]; exact hvj
      · rw [h4m]; exact hne_cm hvc_mem (not_mem_commonSet_of_mem_overSet (hUtoO_mu u₄ hu₄))
    have hv4 : μ₄.val v = μ.val v := (blockingMove_apply_other μ₃ _ _ (hne_cm hvc_mem hnot_o₃)
      (hne_cm hvc_mem hnot_u₄) (by rw [h3_o₃]; exact hne_cm hvc_mem hnot_o₃) hv_ne_m3u₄).trans hv3
    exact mem_commonSet_iff.mpr ⟨hv'.1, hv4.trans hv'.2⟩
  have hnew_o₁ : o₁ ∈ commonSet μStar μ₄ := by
    have ho₁_ne_m3u₄ : o₁ ≠ μ₃.val u₄ := by
      rcases h3_u₄_cases with h4j | ⟨h4m, h41⟩
      · rw [h4j]; exact (hne_cm hj hnot_o₁).symm
      · rw [h4m]; exact fun h => h41 (μ.val.injective h).symm
    have h4 : μ₄.val o₁ = u₂ := (blockingMove_apply_other μ₃ _ _ ho₁_ne_o₃
      (ne_of_mem_under_over hu₄ ho₁).symm (by rw [h3_o₃]; exact ho₁_ne_o₃) ho₁_ne_m3u₄).trans h3_o₁
    exact mem_commonSet_iff.mpr ⟨(G.ne_of_adj hadj_o₁u₂).symm, h4⟩
  have hnew_u₂ : u₂ ∈ commonSet μStar μ₄ := by
    have := partner_mem_commonSet hnew_o₁; rwa [(mem_commonSet_iff.mp hnew_o₁).2] at this
  have hnew_o₂ : o₂ ∈ commonSet μStar μ₄ := by
    have ho₂_ne_m3u₄ : o₂ ≠ μ₃.val u₄ := by
      rcases h3_u₄_cases with h4j | ⟨h4m, _⟩
      · rw [h4j]; exact (hne_cm hj hnot_o₂).symm
      · rw [h4m]; exact fun h => hu₂_ne_u₄ (μ.val.injective h)
    have h4 : μ₄.val o₂ = u₃ := (blockingMove_apply_other μ₃ _ _ ho₂_ne_o₃
      (ne_of_mem_under_over hu₄ ho₂).symm (by rw [h3_o₃]; exact ho₂_ne_o₃) ho₂_ne_m3u₄).trans h3_o₂
    exact mem_commonSet_iff.mpr ⟨(G.ne_of_adj hadj_o₂u₃).symm, h4⟩
  have hnew_u₃ : u₃ ∈ commonSet μStar μ₄ := by
    have := partner_mem_commonSet hnew_o₂; rwa [(mem_commonSet_iff.mp hnew_o₂).2] at this
  have hnew_o₃ : o₃ ∈ commonSet μStar μ₄ :=
    mem_commonSet_iff.mpr ⟨(G.ne_of_adj hadj_o₃u₄).symm, blockingMove_apply_left μ₃ _ _⟩
  have hnew_u₄ : u₄ ∈ commonSet μStar μ₄ := by
    have := partner_mem_commonSet hnew_o₃; rwa [(mem_commonSet_iff.mp hnew_o₃).2] at this
  let T : Finset α := {o₁, u₂, o₂, u₃, o₃, u₄}
  have hT_sub : T ⊆ commonSet μStar μ₄ := by
    intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_right]; intro x hx hS
    have hcm : x ∈ commonSet μStar μ := (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).2
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot_o₁ hcm
    · exact hnot_u₂ hcm
    · exact hnot_o₂ hcm
    · exact hnot_u₃ hcm
    · exact hnot_o₃ hcm
    · exact hnot_u₄ hcm
  have hT_card : T.card = 6 := by
    change ({o₁, u₂, o₂, u₃, o₃, u₄} : Finset α).card = 6
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [(ne_of_mem_under_over hu₄ ho₃).symm]
    · simp [ne_of_mem_under_over hu₃ ho₃, hu₃_ne_u₄]
    · simp [(ne_of_mem_under_over hu₃ ho₂).symm, ho₂_ne_o₃, (ne_of_mem_under_over hu₄ ho₂).symm]
    · simp [ne_of_mem_under_over hu₂ ho₂, hu₃_ne_u₂.symm, ne_of_mem_under_over hu₂ ho₃, hu₂_ne_u₄]
    · simp [(ne_of_mem_under_over hu₂ ho₁).symm, ho₁_ne_o₂, (ne_of_mem_under_over hu₃ ho₁).symm,
        ho₁_ne_o₃, (ne_of_mem_under_over hu₄ ho₁).symm]
  have hcard1 := card_union_le_of_disjoint hS_sub hT_sub hdisj
  have hcard2 := card_le_card_erase_add_one (commonSet μStar μ) j
  have hcard3 := card_le_card_erase_add_one ((commonSet μStar μ).erase j) c
  rw [hT_card] at hcard1; dsimp [S] at hcard1
  exact ⟨4, μ₄, by omega,
    kReachableIn_head hstep1 (kReachableIn_head hstep2 (kReachableIn_head hstep3 (kReachableIn_single hstep4))),
    hstep4.isAcceptable_right, by omega⟩

/-- Every non-1-stable acceptable matching admits a sequence of `d ∈ {1, 2, 4}` 1-blocking moves
increasing `(commonSet μStar μ).card` by at least `d`. -/
private theorem exists_local_progress {G : SimpleGraph α} {rank : α → α → ℕ}
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ i j₁ j₂, G.Adj i j₁ → G.Adj i j₂ → rank i j₁ = rank i j₂ → j₁ = j₂)
    {μStar μ : Matching α} (hstabS : IsKStable G rank 1 μStar)
    (hacc : IsAcceptable G μ) (hnstab : ¬IsKStable G rank 1 μ) :
    ∃ (d : ℕ) (μ' : Matching α),
      1 ≤ d ∧ KReachableIn G rank 1 d μ μ' ∧ IsAcceptable G μ' ∧
      (commonSet μStar μ).card + d ≤ (commonSet μStar μ').card := by
  have haccS : IsAcceptable G μStar := hstabS.1
  by_cases hA : ∃ x : α, IsKBlockingPair G rank 1 μ x (μStar.val x)
  · obtain ⟨x, hb⟩ := hA
    exact exists_progress_phaseA hacc (G.ne_of_adj hb.1).symm hb
  · push_neg at hA
    obtain ⟨hUtoO_mu, hOtoU_S⟩ := dmx_bijection hself hinj hstabS hacc (fun x _ => hA x)
    have hex : ∃ a b : α, IsKBlockingPair G rank 1 μ a b := by
      by_contra h; push_neg at h; exact hnstab ⟨hacc, h⟩
    obtain ⟨a, b, hab⟩ := hex
    have hne_abS : μStar.val a ≠ b := fun h => hA a (h.symm ▸ hab)
    have hchoose : ∃ u₁ j : α, u₁ ∈ underSet rank μStar μ ∧
        IsKBlockingPair G rank 1 μ u₁ j ∧ rank u₁ (μStar.val u₁) < rank u₁ j := by
      have hnot : ¬IsKBlockingPair G rank 1 μStar a b := hstabS.2 a b
      have hle : rank a (μStar.val a) ≤ rank a b ∨ rank b (μStar.val b) ≤ rank b a := by
        by_contra h; push_neg at h
        exact hnot ⟨hab.1, hne_abS, by omega, by omega⟩
      rcases hle with ha | hb'
      · have hadjS : G.Adj a (μStar.val a) := (haccS a).resolve_left fun h => by
          rw [h] at ha; have := hself a b hab.1; omega
        have hne_r : rank a (μStar.val a) ≠ rank a b := fun hr =>
          hne_abS (hinj a (μStar.val a) b hadjS hab.1 hr)
        have hlt : rank a (μStar.val a) < rank a b := lt_of_le_of_ne ha hne_r
        have hu₁ : a ∈ underSet rank μStar μ := by
          simp only [underSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have := hab.2.2.1; omega
        exact ⟨a, b, hu₁, hab, hlt⟩
      · have hne_baS : μStar.val b ≠ a := fun h => hne_abS (by rw [← h, μStar.2])
        have hba : IsKBlockingPair G rank 1 μ b a := isKBlockingPair_one_symm hab
        have hadjS : G.Adj b (μStar.val b) := (haccS b).resolve_left fun h => by
          rw [h] at hb'; have := hself b a hba.1; omega
        have hne_r : rank b (μStar.val b) ≠ rank b a := fun hr =>
          hne_baS (hinj b (μStar.val b) a hadjS hba.1 hr)
        have hlt : rank b (μStar.val b) < rank b a := lt_of_le_of_ne hb' hne_r
        have hu₁ : b ∈ underSet rank μStar μ := by
          simp only [underSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have := hba.2.2.1; omega
        exact ⟨b, a, hu₁, hba, hlt⟩
    obtain ⟨u₁, j, hu₁, hb, hpref⟩ := hchoose
    by_cases hC1 : j = μStar.val (μ.val u₁)
    · subst hC1
      exact exists_progress_caseC1 hself haccS hacc hUtoO_mu hOtoU_S hu₁ hb hpref
    · by_cases hC2 : j ∉ commonSet μStar μ
      · exact exists_progress_caseC2 hself haccS hacc hUtoO_mu hOtoU_S hu₁ hb hC1 hC2
      · push_neg at hC2
        by_cases h31 : μStar.val (μ.val (μStar.val (μ.val u₁))) = u₁
        · exact exists_progress_caseC3a hself haccS hacc hUtoO_mu hOtoU_S hu₁ hb hC2 hpref h31
        · exact exists_progress_caseC3b hself haccS hacc hUtoO_mu hOtoU_S hu₁ hb hC2 hpref h31

/-- For any finite graph `G`, strict acceptable ranking `rank`, 1-stable matching `μStar`, and
acceptable starting matching `μ₀`, some 1-stable matching is reached from `μ₀` in at most
`Fintype.card α` 1-blocking moves. -/
theorem k1Stable_reached_linear_of_strict (G : SimpleGraph α) (rank : α → α → ℕ)
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ i j₁ j₂, G.Adj i j₁ → G.Adj i j₂ → rank i j₁ = rank i j₂ → j₁ = j₂)
    {μStar μ₀ : Matching α}
    (hstabS : IsKStable G rank 1 μStar) (hacc₀ : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ∧ IsKDynamics G rank 1 σ ∧ σ 0 = μ₀ ∧
      IsKStable G rank 1 (σ (Fin.last h)) := by
  have hmain : ∀ (m : ℕ) (μ : Matching α),
      (missingSet μStar μ).card = m → IsAcceptable G μ →
      ∃ (h : ℕ) (μ' : Matching α),
        h ≤ m ∧ KReachableIn G rank 1 h μ μ' ∧ IsKStable G rank 1 μ' := by
    intro m
    refine Nat.strongRecOn m (fun m ih μ hm hacc => ?_)
    by_cases hstab : IsKStable G rank 1 μ
    · exact ⟨0, μ, Nat.zero_le m, kReachableIn_refl hacc, hstab⟩
    · obtain ⟨d, μ₁, hd, hreach1, hacc1, hinc⟩ :=
        exists_local_progress hself hinj hstabS hacc hstab
      have hsum0 := commonSet_add_missingSet μStar μ
      have hsum1 := commonSet_add_missingSet μStar μ₁
      have hdec : (missingSet μStar μ₁).card + d ≤ m := by omega
      have hlt : (missingSet μStar μ₁).card < m := by omega
      obtain ⟨h', μ', hh', hreach2, hstab'⟩ := ih (missingSet μStar μ₁).card hlt μ₁ rfl hacc1
      exact ⟨d + h', μ', by omega, kReachableIn_trans hreach1 hreach2, hstab'⟩
  obtain ⟨h, μ, hh, ⟨σ, hdyn, h0, hlast⟩, hstab⟩ :=
    hmain (missingSet μStar μ₀).card μ₀ rfl hacc₀
  exact ⟨h, σ, le_trans hh (missingSet_card_le μStar μ₀), hdyn, h0, hlast.symm ▸ hstab⟩

/-- On any finite graph `G` with a strict profile `p : GraphProfile G`, if a 1-stable matching
exists, then from every acceptable start `μ₀` some 1-stable matching is reached in at most
`Fintype.card α` 1-blocking moves. -/
theorem k1Stable_reached_linear (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μStar μ₀ : Matching α}
    (hstabS : IsKStable G p.rank 1 μStar) (hacc₀ : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧
      IsKStable G p.rank 1 (σ (Fin.last h)) :=
  k1Stable_reached_linear_of_strict G p.rank
    (fun i j h => by have := p.rank_le i j h; have := p.rank_self i; omega)
    p.rank_inj hstabS hacc₀

/-- On any finite 2-colorable graph with a strict profile `p : GraphProfile G`, from every
acceptable start `μ₀` some 1-stable matching is reached in at most `Fintype.card α` moves. -/
theorem k1Stable_reached_linear_of_two_coloring (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (c : α → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {μ₀ : Matching α} (hacc : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧
      IsKStable G p.rank 1 (σ (Fin.last h)) := by
  obtain ⟨h, σ, _, _, _, hstab⟩ :=
    BipartiteShort.kStable_reached_short_of_two_coloring G p.rank (le_refl 1) c hc
      (μ₀ := emptyMatching α) (fun _ => Or.inl rfl)
  exact k1Stable_reached_linear G p hstab hacc

/-- On any finite bipartite graph with a strict profile `p : GraphProfile G`, from every
acceptable start `μ₀` some 1-stable matching is reached in at most `Fintype.card α` moves. -/
theorem k1Stable_reached_linear_of_isBipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (p : GraphProfile G)
    {μ₀ : Matching α} (hacc : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧
      IsKStable G p.rank 1 (σ (Fin.last h)) := by
  obtain ⟨h, σ, _, _, _, hstab⟩ :=
    BipartiteShort.kStable_reached_short_of_isBipartite G hbip p.rank (le_refl 1)
      (μ₀ := emptyMatching α) (fun _ => Or.inl rfl)
  exact k1Stable_reached_linear G p hstab hacc

/-- On any finite bipartite graph with a strict acceptable ranking `rank`, from every acceptable
start `μ₀` some 1-stable matching is reached in at most `Fintype.card α` 1-blocking moves. -/
theorem k1Stable_reached_linear_of_isBipartite_of_strict (G : SimpleGraph α)
    (hbip : G.IsBipartite) (rank : α → α → ℕ)
    (hself : ∀ i j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ i j₁ j₂, G.Adj i j₁ → G.Adj i j₂ → rank i j₁ = rank i j₂ → j₁ = j₂)
    {μ₀ : Matching α} (hacc : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ∧ IsKDynamics G rank 1 σ ∧ σ 0 = μ₀ ∧
      IsKStable G rank 1 (σ (Fin.last h)) := by
  obtain ⟨h, σ, _, _, _, hstab⟩ :=
    BipartiteShort.kStable_reached_short_of_isBipartite G hbip rank (le_refl 1)
      (μ₀ := emptyMatching α) (fun _ => Or.inl rfl)
  exact k1Stable_reached_linear_of_strict G rank hself hinj hstab hacc

end LinearUB

end Roommates.Convergence.NearestStable
