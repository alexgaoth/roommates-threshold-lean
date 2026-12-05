import Convergence.WeakEmptyExact2
import Convergence.WeakHardnessDeg4
import Convergence.BipartiteWeak
import Complexity.DegreeBoundary
import Complexity.DegreeRestrictions

/-!
# Exact Degree Threshold `2k` and Triangle-Free 3-Colourable Boundary for Single-Instance `WeakConvergesFromEmpty` (`k ≥ 2`)

For each fixed `k ≥ 2`, this module settles the maximum-degree and chromatic/triangle-free
thresholds for single-instance weak `k`-convergence from the empty matching
(`WeakConvergesFromEmpty`) on strict profiles over finite simple graphs:

1. **Easy sides (always yes)**:
   - Every finite simple graph `G` with `∀ v, G.degree v < 2 * k` satisfies
     `WeakConvergesFromEmpty G p.rank k` for every strict `GraphProfile G`
     (`weakConvergesFromEmpty_of_degree_lt_two_mul`, a specialization of public
     `weakConvBound_of_degree_lt_two_mul`).
   - Every finite bipartite (2-colourable) graph `G` satisfies `WeakConvergesFromEmpty G p.rank k`
     for every strict `GraphProfile G` and `k ≥ 1`
     (`weakConvergesFromEmpty_of_isBipartite_strict`, a specialization of public
     `weakConvergesFromEmpty_of_isBipartite`; classical for `k = 1`).

2. **Obstruction on the two public existence reductions**:
   For every `k ≥ 2` and every 3-CNF `φ` with `0 < φ.clauses.length`, BOTH public instances
   `(deg2kGraph φ k, deg2kProfile φ hk)` (`Complexity.DegreeBoundary`) and
   `(triFreeGraph φ k, triFreeProfile φ hk)` (`Complexity.DegreeRestrictions`) fail
   `WeakConvergesFromEmpty` even when `φ` is satisfiable (`not_weakConvergesFromEmpty_deg2k`,
   `not_weakConvergesFromEmpty_triFree`), because every edge leaving a clause odd cycle is inactive.

3. **Exact degree-`2k`, triangle-free, 3-colourable reduction (`k ≥ 2`)**:
   Using Lemma 1 of `Convergence.WeakEmptyExact2` (`weakConvergesFromEmpty_iff_exists_active_stable`,
   first section only) and `Exact21Satisfiable` from `Complexity.DegreeRestrictions`, we construct
   a leaf-padded instance `(activeDeg2kGraph φ k, activeDeg2kProfile φ hk)` of maximum degree `≤ 2k`,
   vertex count `(82 * k - 53) * m ≤ 82 * k * m` (linear in `m = φ.clauses.length` for each fixed
   `k ≥ 2`), with no triangle and an explicit proper 3-colouring, such that
   `WeakConvergesFromEmpty` holds if and only if `φ.Satisfiable`
   (`weakConvergesFromEmpty_activeDeg2k_iff`, `weakConvergesFromEmpty_activeDeg2k_packed`).

External facts not formalized in Lean (needed to conclude NP-completeness for each fixed `k ≥ 2`,
or unary `k`):
(i) 3-SAT is NP-complete (Cook–Levin–Karp);
(ii) for each fixed `k ≥ 2` (or unary `k`; exponential in `log k` if `k` is binary), the reduction
     `φ ↦ (activeDeg2kGraph φ k, activeDeg2kProfile φ hk)` is computable in polynomial time
     (explicit constructive ranks and vertex count `≤ 82 * k * m`, no machine model);
(iii) the problem is in NP (by Lemma 1, checking an all-active `k`-stable matching takes `O(|V|²)` time).

What this file does not prove:
- Complexity at `k = 1` on general graphs (in P via Diamantoudi–Miyagawa–Xue 2004 + Irving 1985 /
  Gusfield–Irving 1989; only the bipartite always-yes side is included here).
- Single-instance reachability from an arbitrary non-empty starting matching `μ₀` (`NP` vs `PSPACE`
  remains open), or weak convergence from every acceptable starting matching (`WeakConverges`).
- Complete preference lists (`G = K_N`).
-/

namespace Roommates.Convergence.WeakProfileDeg2k

open Roommates
open Roommates.Convergence
open Roommates.Convergence.WeakEmptyExact2
open Roommates.Convergence.WeakHardnessDeg4
open Roommates.Convergence.BipartiteWeak

section EasySides

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Easy side (degree below `2k`)**: specialization of public `weakConvBound_of_degree_lt_two_mul`
to `emptyMatching`. If every vertex of `G` has degree strictly below `2 * k` (for `k = 0`, vacuously
only on empty `α`), every strict profile `p : GraphProfile G` weakly `k`-converges from
`emptyMatching`. -/
theorem weakConvergesFromEmpty_of_degree_lt_two_mul
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v < 2 * k) (p : GraphProfile G) :
    WeakConvergesFromEmpty G p.rank k :=
  weakConvBound_of_degree_lt_two_mul G hdeg p (emptyMatching α) (isAcceptable_emptyMatching G)

/-- **Easy side (2-colourable / bipartite)**: specialization of public
`weakConvergesFromEmpty_of_isBipartite` to `p.rank`. On every finite bipartite graph `G`, every
strict profile `p : GraphProfile G` weakly `k`-converges from `emptyMatching` for all `k ≥ 1`
(classical at `k = 1`). -/
theorem weakConvergesFromEmpty_of_isBipartite_strict
    (G : SimpleGraph α) [DecidableRel G.Adj] (hbip : G.IsBipartite) {k : ℕ} (hk : 1 ≤ k)
    (p : GraphProfile G) :
    WeakConvergesFromEmpty G p.rank k :=
  weakConvergesFromEmpty_of_isBipartite G hbip p.rank hk

end EasySides

section PublicInstancesFail

open Roommates.Convergence.SingleInstance

private theorem active_rank_le_self {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} {u v : α}
    (hact : IsActiveEdge G p.rank (fun _ => k) s(u, v)) :
    p.rank u v + k ≤ p.rank u u ∧ p.rank v u + k ≤ p.rank v v := by
  rcases hact with ⟨a, b, heq, _, hab, hba⟩
  rw [p.rank_self u, p.rank_self v]
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hab, hba⟩
  · exact ⟨hba, hab⟩

private theorem fin3_invol_fixed (f : Fin 3 → Fin 3) (hf : Function.Involutive f) :
    ∃ j : Fin 3, f j = j := by
  by_cases h0 : f 0 = 0
  · exact ⟨0, h0⟩
  · by_cases h1 : f 1 = 1
    · exact ⟨1, h1⟩
    · by_cases h2 : f 2 = 2
      · exact ⟨2, h2⟩
      · exfalso
        have h012 : f 0 = 1 ∨ f 0 = 2 := by
          have := (f 0).isLt; rcases h : (f 0).val with _ | _ | _ | n
          · exact absurd (Fin.ext h) h0
          · left; exact Fin.ext h
          · right; exact Fin.ext h
          · omega
        rcases h012 with ha | ha
        · have h10 : f 1 = 0 := by rw [← ha, hf 0]
          have : f 2 = 0 ∨ f 2 = 1 := by
            have := (f 2).isLt; rcases h : (f 2).val with _ | _ | _ | n
            · left; exact Fin.ext h
            · right; exact Fin.ext h
            · exact absurd (Fin.ext h) h2
            · omega
          rcases this with hb | hb
          · have := congrArg f hb; rw [hf 2, ha] at this; exact absurd this (by decide)
          · have := congrArg f hb; rw [hf 2, h10] at this; exact absurd this (by decide)
        · have h20 : f 2 = 0 := by rw [← ha, hf 0]
          have : f 1 = 0 ∨ f 1 = 2 := by
            have := (f 1).isLt; rcases h : (f 1).val with _ | _ | _ | n
            · left; exact Fin.ext h
            · exact absurd (Fin.ext h) h1
            · right; exact Fin.ext h
            · omega
          rcases this with hb | hb
          · have := congrArg f hb; rw [hf 1, ha] at this; exact absurd this (by decide)
          · have := congrArg f hb; rw [hf 1, h20] at this; exact absurd this (by decide)

/-- **Negative result on `Complexity.DegreeBoundary`**: for every `k ≥ 2` and every 3-CNF `φ` with
at least one clause, the public degree-`2k` instance `(deg2kGraph φ k, deg2kProfile φ hk)` does NOT
weakly `k`-converge from `emptyMatching` (even when `φ` is satisfiable), because every edge
leaving a clause triangle is inactive. -/
theorem not_weakConvergesFromEmpty_deg2k
    (φ : Roommates.Complexity.DegreeBoundary.Formula) {k : ℕ} (hk : 2 ≤ k)
    (hm : 0 < φ.clauses.length) :
    ¬ WeakConvergesFromEmpty
        (Roommates.Complexity.DegreeBoundary.deg2kGraph φ k)
        (Roommates.Complexity.DegreeBoundary.deg2kProfile φ hk).rank k := by
  open Roommates.Complexity.DegreeBoundary in
  rw [weakConvergesFromEmpty_iff_exists_active_stable (deg2kProfile φ hk)]
  rintro ⟨μ, hact, hstab⟩
  let c : ClauseId φ := Sum.inl ⟨0, hm⟩
  have hcl_closed : ∀ j : Fin 3, ∃ j' : Fin 3,
      μ.val (.inl (.cl c j)) = .inl (.cl c j') := by
    intro j
    by_cases hfix : μ.val (.inl (.cl c j)) = .inl (.cl c j)
    · exact ⟨j, hfix⟩
    · have hadj : (deg2kGraph φ k).Adj (.inl (.cl c j)) (μ.val (.inl (.cl c j))) :=
        (hstab.1 _).resolve_left hfix
      have hle := (active_rank_le_self (deg2kProfile φ hk) (hact _ hfix)).2
      simp only [deg2kProfile_rank] at hle
      cases hw : μ.val (.inl (.cl c j)) with
      | inl w =>
        rw [hw] at hadj hle
        cases w with
        | cl c' j' => rcases hadj with ⟨rfl, _⟩; exact ⟨j', rfl⟩
        | varA y =>
          have hslot : (c, j) = negSlot φ y := (portVertex_eq_varA_iff φ c j y).mp hadj
          have h1 : deg2kRank φ k (.inl (.varA y)) (.inl (.cl c j)) = k + 2 := by
            rw [show c = (negSlot φ y).1 from congrArg Prod.fst hslot,
                show j = (negSlot φ y).2 from congrArg Prod.snd hslot]; simp [deg2kRank]
          have h2 : deg2kRank φ k (.inl (.varA y)) (.inl (.varA y)) = k + 3 := by simp [deg2kRank]
          omega
        | varB y t => exact absurd hadj (portVertex_ne_varB φ c j y t)
        | varP y t =>
          have hslot : (c, j) = posSlot φ y t := (portVertex_eq_varP_iff φ c j y t).mp hadj
          have h1 : deg2kRank φ k (.inl (.varP y t)) (.inl (.cl c j)) = 2 := by
            rw [show c = (posSlot φ y t).1 from congrArg Prod.fst hslot,
                show j = (posSlot φ y t).2 from congrArg Prod.snd hslot]; simp [deg2kRank]
          have h2 : deg2kRank φ k (.inl (.varP y t)) (.inl (.varP y t)) = 3 := by simp [deg2kRank]
          omega
      | inr p =>
        rw [hw] at hadj hle
        rcases p with ⟨h, idx, u⟩
        cases u <;> simp only [deg2kGraph, deg2kAdj] at hadj
        subst hadj; simp only [deg2kRank, ↓reduceIte, ↓reduceDIte] at hle; omega
  choose f hf using hcl_closed
  have hfinvol : Function.Involutive f := by
    intro j
    have h1 := congrArg μ.val (hf j)
    rw [μ.2, hf (f j)] at h1
    injection h1 with h2; injection h2 with _ h3; exact h3.symm
  obtain ⟨j₀, hj₀f⟩ := fin3_invol_fixed f hfinvol
  have hj₀ : μ.val (.inl (.cl c j₀)) = .inl (.cl c j₀) := by rw [hf j₀, hj₀f]
  apply hstab.2 (.inl (.cl c (fPrev j₀))) (.inl (.cl c j₀))
  refine ⟨⟨rfl, Or.inl (fNext_fPrev j₀).symm⟩, ?_, ?_, ?_⟩
  · intro heq
    have := congrArg μ.val heq; rw [μ.2, hj₀] at this
    injection this with h; injection h with _ h; exact fPrev_ne j₀ h
  · simp only [deg2kProfile_rank]
    have h1 : deg2kRank φ k (.inl (.cl c (fPrev j₀))) (.inl (.cl c j₀)) = 1 := by
      simp only [deg2kRank, RealV.cl.injEq, true_and, (fPrev_ne j₀).symm, ↓reduceIte, fNext_fPrev j₀]
    rw [hf (fPrev j₀), h1]
    have hne0 : f (fPrev j₀) ≠ j₀ := by
      intro h
      have := congrArg μ.val (hf (fPrev j₀)); rw [h, μ.2, hj₀] at this
      injection this with h2; injection h2 with _ h3; exact fPrev_ne j₀ h3
    have hfp : f (fPrev j₀) = fPrev j₀ ∨ f (fPrev j₀) = fPrev (fPrev j₀) := by
      have htri : ∀ a b : Fin 3, b = a ∨ b = fNext a ∨ b = fPrev a := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      rcases htri (fPrev j₀) (f (fPrev j₀)) with h | h | h
      · exact Or.inl h
      · rw [fNext_fPrev] at h; exact absurd h hne0
      · exact Or.inr h
    rcases hfp with hself | hprev
    · rw [hself]; simp only [deg2kRank, ↓reduceIte]; omega
    · rw [hprev]; simp only [deg2kRank, RealV.cl.injEq, true_and,
        fPrev_ne (fPrev j₀), (fNext_ne_fPrev (fPrev j₀)).symm, ↓reduceIte]; omega
  · simp only [deg2kProfile_rank, hj₀]
    have h1 : deg2kRank φ k (.inl (.cl c j₀)) (.inl (.cl c (fPrev j₀))) = k + 1 := by
      simp only [deg2kRank, RealV.cl.injEq, true_and, fPrev_ne j₀, (fNext_ne_fPrev j₀).symm, ↓reduceIte]
    have h2 : deg2kRank φ k (.inl (.cl c j₀)) (.inl (.cl c j₀)) = 2 * k + 1 := by
      simp only [deg2kRank, ↓reduceIte]
    omega

/-- **Negative result on `Complexity.DegreeRestrictions`**: for every `k ≥ 2` and every 3-CNF `φ`
with at least one clause, the public triangle-free 3-colourable instance
`(triFreeGraph φ k, triFreeProfile φ hk)` does NOT weakly `k`-converge from `emptyMatching`
(even when `φ` is satisfiable), because every edge leaving a clause 5-cycle is inactive. -/
theorem not_weakConvergesFromEmpty_triFree
    (φ : Roommates.Complexity.DegreeRestrictions.Formula) {k : ℕ} (hk : 2 ≤ k)
    (hm : 0 < φ.clauses.length) :
    ¬ WeakConvergesFromEmpty
        (Roommates.Complexity.DegreeRestrictions.triFreeGraph φ k)
        (Roommates.Complexity.DegreeRestrictions.triFreeProfile φ hk).rank k := by
  open Roommates.Complexity.DegreeRestrictions in
  rw [weakConvergesFromEmpty_iff_exists_active_stable (triFreeProfile φ hk)]
  rintro ⟨μ, hact, hstab⟩
  let c : ClauseId φ := Sum.inl ⟨0, hm⟩
  have hcl_closed : ∀ j : Fin 5, ∃ j' : Fin 5,
      μ.val (.inl (.cl c j)) = .inl (.cl c j') := by
    intro j
    by_cases hfix : μ.val (.inl (.cl c j)) = .inl (.cl c j)
    · exact ⟨j, hfix⟩
    · have hadj : (triFreeGraph φ k).Adj (.inl (.cl c j)) (μ.val (.inl (.cl c j))) :=
        (hstab.1 _).resolve_left hfix
      have hle := (active_rank_le_self (triFreeProfile φ hk) (hact _ hfix)).2
      change triFreeRank φ k (μ.val (.inl (.cl c j))) (.inl (.cl c j)) + k ≤
        triFreeRank φ k (μ.val (.inl (.cl c j))) (μ.val (.inl (.cl c j))) at hle
      cases hw : μ.val (.inl (.cl c j)) with
      | inl w =>
        rw [hw] at hadj hle
        cases w with
        | cl c' j' => rcases hadj with ⟨rfl, _⟩; exact ⟨j', rfl⟩
        | varA y =>
          have hslot := (portVertex5_eq_varA_iff φ c j y).mp hadj
          have h1 : triFreeRank φ k (.inl (.varA y)) (.inl (.cl c j)) = k + 2 := by
            rw [hslot.1, hslot.2]; simp [triFreeRank]
          have h2 : triFreeRank φ k (.inl (.varA y)) (.inl (.varA y)) = k + 3 := by simp [triFreeRank]
          omega
        | varB y t => exact absurd hadj (portVertex5_ne_varB φ c j y t)
        | varP y t =>
          have hslot := (portVertex5_eq_varP_iff φ c j y t).mp hadj
          have h1 : triFreeRank φ k (.inl (.varP y t)) (.inl (.cl c j)) = 2 := by
            rw [hslot.1, hslot.2]; simp [triFreeRank]
          have h2 : triFreeRank φ k (.inl (.varP y t)) (.inl (.varP y t)) = 3 := by simp [triFreeRank]
          omega
      | inr p =>
        rw [hw] at hadj hle
        rcases p with ⟨h, idx, u⟩
        cases u <;> simp only [triFreeGraph, triFreeAdj] at hadj
        subst hadj; simp only [triFreeRank, ↓reduceIte, ↓reduceDIte] at hle; omega
  choose f hf using hcl_closed
  have hfinvol : Function.Involutive f := by
    intro j
    have h1 := congrArg μ.val (hf j)
    rw [μ.2, hf (f j)] at h1
    injection h1 with h2; injection h2 with _ h3; exact h3.symm
  obtain ⟨j₀, hj₀f⟩ := fin5_invol_fixed f hfinvol
  have hj₀ : μ.val (.inl (.cl c j₀)) = .inl (.cl c j₀) := by rw [hf j₀, hj₀f]
  apply hstab.2 (.inl (.cl c (fPrev5 j₀))) (.inl (.cl c j₀))
  refine ⟨⟨rfl, Or.inl (fNext5_fPrev5 j₀).symm⟩, ?_, ?_, ?_⟩
  · intro heq
    have := congrArg μ.val heq; rw [μ.2, hj₀] at this
    injection this with h; injection h with _ h; exact fPrev5_ne j₀ h
  · change triFreeRank φ k (.inl (.cl c (fPrev5 j₀))) (.inl (.cl c j₀)) + k ≤
      triFreeRank φ k (.inl (.cl c (fPrev5 j₀))) (μ.val (.inl (.cl c (fPrev5 j₀))))
    have h1 : triFreeRank φ k (.inl (.cl c (fPrev5 j₀))) (.inl (.cl c j₀)) = 1 := by
      simp only [triFreeRank, RealV5.cl.injEq, true_and, (fPrev5_ne j₀).symm, ↓reduceIte, fNext5_fPrev5 j₀]
    rw [hf (fPrev5 j₀), h1]
    have hne0 : f (fPrev5 j₀) ≠ j₀ := by
      intro h
      have := congrArg μ.val (hf (fPrev5 j₀)); rw [h, μ.2, hj₀] at this
      injection this with h2; injection h2 with _ h3; exact fPrev5_ne j₀ h3
    by_cases hself : f (fPrev5 j₀) = fPrev5 j₀
    · rw [hself]; simp only [triFreeRank, ↓reduceIte]; omega
    · have hadj' : (triFreeGraph φ k).Adj (.inl (.cl c (fPrev5 j₀))) (.inl (.cl c (f (fPrev5 j₀)))) := by
        have hne_self : μ.val (.inl (.cl c (fPrev5 j₀))) ≠ .inl (.cl c (fPrev5 j₀)) := by
          rw [hf]; intro h; injection h with h2; injection h2 with _ h3; exact hself h3
        rw [← hf]; exact (hstab.1 _).resolve_left hne_self
      rcases hadj' with ⟨_, hnext | hprev⟩
      · rw [fNext5_fPrev5] at hnext; exact absurd hnext hne0
      · rw [hprev]; simp only [triFreeRank, RealV5.cl.injEq, true_and,
          fPrev5_ne (fPrev5 j₀), (fNext5_ne_fPrev5 (fPrev5 j₀)).symm, ↓reduceIte]; omega
  · change triFreeRank φ k (.inl (.cl c j₀)) (.inl (.cl c (fPrev5 j₀))) + k ≤
      triFreeRank φ k (.inl (.cl c j₀)) (μ.val (.inl (.cl c j₀)))
    rw [hj₀]
    have h1 : triFreeRank φ k (.inl (.cl c j₀)) (.inl (.cl c (fPrev5 j₀))) = k + 1 := by
      simp only [triFreeRank, RealV5.cl.injEq, true_and, fPrev5_ne j₀, (fNext5_ne_fPrev5 j₀).symm, ↓reduceIte]
    have h2 : triFreeRank φ k (.inl (.cl c j₀)) (.inl (.cl c j₀)) = 2 * k + 1 := by
      simp only [triFreeRank, ↓reduceIte]
    omega

end PublicInstancesFail

section ActiveDeg2kReduction

open Roommates.Complexity.DegreeRestrictions

/-- Real (non-leaf) vertices of the leaf-padded degree-`2k` reduction (`41m` vertices total):
a 5-cycle `cl c j` per clause `c : ClauseId φ` and a 7-path `a0–b0–a1–b1–a2–b2–c2` per `y : Occ φ`. -/
inductive ActiveRealV (φ : Formula) where
  | cl (c : ClauseId φ) (j : Fin 5)
  | a0 (y : Occ φ)
  | b0 (y : Occ φ)
  | a1 (y : Occ φ)
  | b1 (y : Occ φ)
  | a2 (y : Occ φ)
  | b2 (y : Occ φ)
  | c2 (y : Occ φ)
  deriving DecidableEq

/-- Equivalence exhibiting finiteness and exact cardinality `41m` of `ActiveRealV φ`. -/
def activeRealVEquiv (φ : Formula) :
    ActiveRealV φ ≃ (ClauseId φ × Fin 5) ⊕ (Occ φ × Fin 7) where
  toFun := fun
    | .cl c j => .inl (c, j)
    | .a0 y => .inr (y, ⟨0, by decide⟩)
    | .b0 y => .inr (y, ⟨1, by decide⟩)
    | .a1 y => .inr (y, ⟨2, by decide⟩)
    | .b1 y => .inr (y, ⟨3, by decide⟩)
    | .a2 y => .inr (y, ⟨4, by decide⟩)
    | .b2 y => .inr (y, ⟨5, by decide⟩)
    | .c2 y => .inr (y, ⟨6, by decide⟩)
  invFun := fun
    | .inl (c, j) => .cl c j
    | .inr (y, ⟨0, _⟩) => .a0 y
    | .inr (y, ⟨1, _⟩) => .b0 y
    | .inr (y, ⟨2, _⟩) => .a1 y
    | .inr (y, ⟨3, _⟩) => .b1 y
    | .inr (y, ⟨4, _⟩) => .a2 y
    | .inr (y, ⟨5, _⟩) => .b2 y
    | .inr (y, ⟨6, _⟩) => .c2 y
  left_inv := by rintro (⟨c, j⟩ | y | y | y | y | y | y | y) <;> rfl
  right_inv := by
    rintro (⟨c, j⟩ | ⟨y, i⟩)
    · rfl
    · fin_cases i <;> rfl

instance (φ : Formula) : Fintype (ActiveRealV φ) :=
  Fintype.ofEquiv _ (activeRealVEquiv φ).symm

/-- Variable port vertex attached to clause 5-cycle slot `(c, j)`, or `none` if inactive or `j ≥ 3`. -/
def activePortVertex (φ : Formula) (c : ClauseId φ) (j : Fin 5) : Option (ActiveRealV φ) :=
  if hj : j.val < 3 then
    match portOfSlot φ c ⟨j.val, hj⟩ with
    | some (y, ⟨0, _⟩) => some (.a0 y)
    | some (y, ⟨1, _⟩) => some (.a1 y)
    | some (y, ⟨2, _⟩) => some (.a2 y)
    | none => none
  else none

/-- Unused rank slots in `{1, …, 2k}` at real vertex `h`, filled by degree-1 leaves. -/
def isLeafRank (φ : Formula) (k : ℕ) : ActiveRealV φ → ℕ → Bool
  | .cl c j, r => r != 1 && r != k + 1 && (!(activePortVertex φ c j).isSome || r != 2)
  | .a0 _, r => r != 1 && r != k + 1
  | .b0 _, r => r != 1 && r != 2
  | .a1 _, r => r != 1 && r != 2 && r != k + 1
  | .b1 _, r => r != 1 && r != 2
  | .a2 _, r => r != 1 && r != 2 && r != k + 1
  | .b2 _, r => r != 1 && r != 2
  | .c2 _, r => r != 1

/-- Vertex set of the leaf-padded degree-`2k` triangle-free 3-colourable reduction instance. -/
abbrev VActiveDeg2k (φ : Formula) (k : ℕ) :=
  ActiveRealV φ ⊕ (Σ h : ActiveRealV φ, {r : Fin (2 * k) // isLeafRank φ k h (r.val + 1) = true})

/-- Real-to-real adjacency on `ActiveRealV φ`. -/
def activeRealAdj (φ : Formula) : ActiveRealV φ → ActiveRealV φ → Prop
  | .cl c j, .cl c' j' => c = c' ∧ (j' = fNext5 j ∨ j' = fPrev5 j)
  | .cl c j, v => activePortVertex φ c j = some v
  | .a0 y, .cl c j => c = (negSlot φ y).1 ∧ j = fin3To5 (negSlot φ y).2
  | .a0 y, .b0 y' => y = y'
  | .b0 y, .a0 y' => y = y'
  | .b0 y, .a1 y' => y = y'
  | .a1 y, .b0 y' => y = y'
  | .a1 y, .b1 y' => y = y'
  | .a1 y, .cl c j => c = (posSlot φ y ⟨0, by decide⟩).1 ∧ j = fin3To5 (posSlot φ y ⟨0, by decide⟩).2
  | .b1 y, .a1 y' => y = y'
  | .b1 y, .a2 y' => y = y'
  | .a2 y, .b1 y' => y = y'
  | .a2 y, .b2 y' => y = y'
  | .a2 y, .cl c j => c = (posSlot φ y ⟨1, by decide⟩).1 ∧ j = fin3To5 (posSlot φ y ⟨1, by decide⟩).2
  | .b2 y, .a2 y' => y = y'
  | .b2 y, .c2 y' => y = y'
  | .c2 y, .b2 y' => y = y'
  | _, _ => False

instance (φ : Formula) : DecidableRel (activeRealAdj φ) := by
  intro a b; cases a <;> cases b <;> simp only [activeRealAdj] <;> infer_instance

private theorem activePortVertex_eq_a0_iff (φ : Formula) (c : ClauseId φ) (j : Fin 5) (y : Occ φ) :
    activePortVertex φ c j = some (.a0 y) ↔ c = (negSlot φ y).1 ∧ j = fin3To5 (negSlot φ y).2 := by
  unfold activePortVertex
  by_cases hj : j.val < 3
  · simp only [hj, ↓reduceDIte]
    have hiff := portOfSlot_eq_some_zero_iff φ c ⟨j.val, hj⟩ y
    cases hp : portOfSlot φ c ⟨j.val, hj⟩ with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hc, hj'⟩
      have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = negSlot φ y := by
        apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
      have h1 := hiff.mpr h0; rw [hp] at h1; cases h1
    | some p =>
      rcases p with ⟨z, r⟩
      fin_cases r <;> simp only [Option.some.injEq, reduceCtorEq, ActiveRealV.a0.injEq, false_iff]
      · constructor
        · rintro rfl
          have h0 := hiff.mp hp
          exact ⟨congrArg Prod.fst h0, Fin.ext (by simpa [fin3To5] using congrArg (fun x => x.2.val) h0)⟩
        · rintro ⟨hc, hj'⟩
          have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = negSlot φ y := by
            apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
          have h1 := hiff.mpr h0; rw [hp] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1
      · rintro ⟨hc, hj'⟩
        have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = negSlot φ y := by
          apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
        have h1 := hiff.mpr h0; rw [hp] at h1; exact absurd (Prod.mk.inj (Option.some.inj h1)).2 (by decide)
      · rintro ⟨hc, hj'⟩
        have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = negSlot φ y := by
          apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
        have h1 := hiff.mpr h0; rw [hp] at h1; exact absurd (Prod.mk.inj (Option.some.inj h1)).2 (by decide)
  · simp only [hj, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, hj'⟩; exact hj (by rw [hj']; exact (negSlot φ y).2.isLt)

private theorem activePortVertex_eq_a1_iff (φ : Formula) (c : ClauseId φ) (j : Fin 5) (y : Occ φ) :
    activePortVertex φ c j = some (.a1 y) ↔
      c = (posSlot φ y ⟨0, by decide⟩).1 ∧ j = fin3To5 (posSlot φ y ⟨0, by decide⟩).2 := by
  unfold activePortVertex
  by_cases hj : j.val < 3
  · simp only [hj, ↓reduceDIte]
    have hiff := portOfSlot_eq_some_one_iff φ c ⟨j.val, hj⟩ y
    cases hp : portOfSlot φ c ⟨j.val, hj⟩ with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hc, hj'⟩
      have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = posSlot φ y ⟨0, by decide⟩ := by
        apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
      have h1 := hiff.mpr h0; rw [hp] at h1; cases h1
    | some p =>
      rcases p with ⟨z, r⟩
      fin_cases r <;> simp only [Option.some.injEq, reduceCtorEq, ActiveRealV.a1.injEq, false_iff]
      · rintro ⟨hc, hj'⟩
        have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = posSlot φ y ⟨0, by decide⟩ := by
          apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
        have h1 := hiff.mpr h0; rw [hp] at h1; exact absurd (Prod.mk.inj (Option.some.inj h1)).2 (by decide)
      · constructor
        · rintro rfl
          have h0 := hiff.mp hp
          exact ⟨congrArg Prod.fst h0, Fin.ext (by simpa [fin3To5] using congrArg (fun x => x.2.val) h0)⟩
        · rintro ⟨hc, hj'⟩
          have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = posSlot φ y ⟨0, by decide⟩ := by
            apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
          have h1 := hiff.mpr h0; rw [hp] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1
      · rintro ⟨hc, hj'⟩
        have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = posSlot φ y ⟨0, by decide⟩ := by
          apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
        have h1 := hiff.mpr h0; rw [hp] at h1; exact absurd (Prod.mk.inj (Option.some.inj h1)).2 (by decide)
  · simp only [hj, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, hj'⟩; exact hj (by rw [hj']; exact (posSlot φ y ⟨0, by decide⟩).2.isLt)

private theorem activePortVertex_eq_a2_iff (φ : Formula) (c : ClauseId φ) (j : Fin 5) (y : Occ φ) :
    activePortVertex φ c j = some (.a2 y) ↔
      c = (posSlot φ y ⟨1, by decide⟩).1 ∧ j = fin3To5 (posSlot φ y ⟨1, by decide⟩).2 := by
  unfold activePortVertex
  by_cases hj : j.val < 3
  · simp only [hj, ↓reduceDIte]
    have hiff := portOfSlot_eq_some_two_iff φ c ⟨j.val, hj⟩ y
    cases hp : portOfSlot φ c ⟨j.val, hj⟩ with
    | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hc, hj'⟩
      have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = posSlot φ y ⟨1, by decide⟩ := by
        apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
      have h1 := hiff.mpr h0; rw [hp] at h1; cases h1
    | some p =>
      rcases p with ⟨z, r⟩
      fin_cases r <;> simp only [Option.some.injEq, reduceCtorEq, ActiveRealV.a2.injEq, false_iff]
      · rintro ⟨hc, hj'⟩
        have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = posSlot φ y ⟨1, by decide⟩ := by
          apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
        have h1 := hiff.mpr h0; rw [hp] at h1; exact absurd (Prod.mk.inj (Option.some.inj h1)).2 (by decide)
      · rintro ⟨hc, hj'⟩
        have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = posSlot φ y ⟨1, by decide⟩ := by
          apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
        have h1 := hiff.mpr h0; rw [hp] at h1; exact absurd (Prod.mk.inj (Option.some.inj h1)).2 (by decide)
      · constructor
        · rintro rfl
          have h0 := hiff.mp hp
          exact ⟨congrArg Prod.fst h0, Fin.ext (by simpa [fin3To5] using congrArg (fun x => x.2.val) h0)⟩
        · rintro ⟨hc, hj'⟩
          have h0 : (c, (⟨j.val, hj⟩ : Fin 3)) = posSlot φ y ⟨1, by decide⟩ := by
            apply Prod.ext hc; apply Fin.ext; simpa [fin3To5] using congrArg Fin.val hj'
          have h1 := hiff.mpr h0; rw [hp] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1
  · simp only [hj, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, hj'⟩; exact hj (by rw [hj']; exact (posSlot φ y ⟨1, by decide⟩).2.isLt)

private theorem activePortVertex_cases {φ : Formula} {c : ClauseId φ} {j : Fin 5}
    {v : ActiveRealV φ} (h : activePortVertex φ c j = some v) :
    (∃ y, v = .a0 y) ∨ (∃ y, v = .a1 y) ∨ (∃ y, v = .a2 y) := by
  unfold activePortVertex at h
  split_ifs at h with hj
  · cases hp : portOfSlot φ c ⟨j.val, hj⟩ with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨y, r⟩
      rw [hp] at h
      fin_cases r <;> simp only [Option.some.injEq] at h
      · exact Or.inl ⟨y, h.symm⟩
      · exact Or.inr (Or.inl ⟨y, h.symm⟩)
      · exact Or.inr (Or.inr ⟨y, h.symm⟩)

private theorem activeRealAdj_symm {φ : Formula} {a b : ActiveRealV φ}
    (h : activeRealAdj φ a b) : activeRealAdj φ b a := by
  cases a <;> cases b <;> simp only [activeRealAdj] at h ⊢
  · rcases h with ⟨rfl, rfl | rfl⟩
    · exact ⟨rfl, Or.inr (fPrev5_fNext5 _).symm⟩
    · exact ⟨rfl, Or.inl (fNext5_fPrev5 _).symm⟩
  · exact (activePortVertex_eq_a0_iff φ _ _ _).mp h
  · rcases activePortVertex_cases h with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · exact (activePortVertex_eq_a1_iff φ _ _ _).mp h
  · rcases activePortVertex_cases h with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · exact (activePortVertex_eq_a2_iff φ _ _ _).mp h
  · rcases activePortVertex_cases h with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · rcases activePortVertex_cases h with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  · exact (activePortVertex_eq_a0_iff φ _ _ _).mpr h
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · exact (activePortVertex_eq_a1_iff φ _ _ _).mpr h
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · exact (activePortVertex_eq_a2_iff φ _ _ _).mpr h
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · exact h.symm

private theorem activeRealAdj_irrefl {φ : Formula} (a : ActiveRealV φ) :
    ¬ activeRealAdj φ a a := by
  cases a <;> simp only [activeRealAdj, not_false_eq_true]
  rintro ⟨_, h | h⟩
  · exact fNext5_ne _ h.symm
  · exact fPrev5_ne _ h.symm

/-- Adjacency relation on `VActiveDeg2k φ k`. -/
def activeDeg2kAdj (φ : Formula) (k : ℕ) : VActiveDeg2k φ k → VActiveDeg2k φ k → Prop
  | .inl a, .inl b => activeRealAdj φ a b
  | .inl a, .inr ⟨h, _⟩ => a = h
  | .inr ⟨h, _⟩, .inl a => a = h
  | .inr _, .inr _ => False

instance (φ : Formula) (k : ℕ) : DecidableRel (activeDeg2kAdj φ k) := by
  intro a b
  rcases a with a | ⟨h₁, r₁⟩ <;> rcases b with b | ⟨h₂, r₂⟩
  · exact inferInstanceAs (Decidable (activeRealAdj φ a b))
  · exact inferInstanceAs (Decidable (a = h₂))
  · exact inferInstanceAs (Decidable (b = h₁))
  · exact isFalse id

/-- The leaf-padded, triangle-free, 3-colourable, max-degree-`2k` graph for 3-SAT formula `φ`. -/
def activeDeg2kGraph (φ : Formula) (k : ℕ) : SimpleGraph (VActiveDeg2k φ k) where
  Adj := activeDeg2kAdj φ k
  symm := by
    rintro (a | ⟨h₁, _⟩) (b | ⟨h₂, _⟩) h <;> simp only [activeDeg2kAdj] at h ⊢
    · exact activeRealAdj_symm h
    · exact h
    · exact h
  loopless := by
    rintro (a | ⟨h, _⟩) h' <;> simp only [activeDeg2kAdj] at h'
    · exact activeRealAdj_irrefl a h'

instance (φ : Formula) (k : ℕ) : DecidableRel (activeDeg2kGraph φ k).Adj :=
  inferInstanceAs (DecidableRel (activeDeg2kAdj φ k))

/-- Explicit proper 3-colouring of `ActiveRealV φ`. -/
def activeRealColor {φ : Formula} : ActiveRealV φ → Fin 3
  | .cl _ j =>
    match j.val with
    | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 2 | _ => 0
  | .a0 _ | .a1 _ | .a2 _ | .c2 _ => 0
  | .b0 _ | .b1 _ | .b2 _ => 1

/-- Explicit proper 3-colouring of `activeDeg2kGraph φ k`. -/
def activeDeg2kColor {φ : Formula} {k : ℕ} : VActiveDeg2k φ k → Fin 3
  | .inl v => activeRealColor v
  | .inr ⟨h, _⟩ => ⟨((activeRealColor h).val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- `activeDeg2kGraph φ k` is properly 3-colourable. -/
theorem activeDeg2kGraph_three_colorable (φ : Formula) (k : ℕ) :
    ∀ u v : VActiveDeg2k φ k, (activeDeg2kGraph φ k).Adj u v →
      activeDeg2kColor u ≠ activeDeg2kColor v := by
  rintro (a | ⟨h₁, _⟩) (b | ⟨h₂, _⟩) hadj
  · change activeRealAdj φ a b at hadj
    change activeRealColor a ≠ activeRealColor b
    cases a with
    | cl c j =>
      cases b with
      | cl c' j' =>
        rcases hadj with ⟨rfl, rfl | rfl⟩ <;> fin_cases j <;> simp [activeRealColor, fNext5, fPrev5]
      | a0 y =>
        have hj : j.val < 3 := by
          have := (activePortVertex_eq_a0_iff φ c j y).mp hadj
          rw [this.2]; exact (negSlot φ y).2.isLt
        fin_cases j <;> simp_all [activeRealColor]
      | a1 y =>
        have hj : j.val < 3 := by
          have := (activePortVertex_eq_a1_iff φ c j y).mp hadj
          rw [this.2]; exact (posSlot φ y ⟨0, by decide⟩).2.isLt
        fin_cases j <;> simp_all [activeRealColor]
      | a2 y =>
        have hj : j.val < 3 := by
          have := (activePortVertex_eq_a2_iff φ c j y).mp hadj
          rw [this.2]; exact (posSlot φ y ⟨1, by decide⟩).2.isLt
        fin_cases j <;> simp_all [activeRealColor]
      | b0 _ | b1 _ | b2 _ | c2 _ =>
        rcases activePortVertex_cases hadj with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
    | a0 y =>
      cases b with
      | cl c j =>
        have hj : j.val < 3 := by rw [hadj.2]; exact (negSlot φ y).2.isLt
        fin_cases j <;> simp_all [activeRealColor]
      | b0 _ => simp [activeRealColor]
      | a0 _ | a1 _ | b1 _ | a2 _ | b2 _ | c2 _ => cases hadj
    | a1 y =>
      cases b with
      | cl c j =>
        have hj : j.val < 3 := by rw [hadj.2]; exact (posSlot φ y ⟨0, by decide⟩).2.isLt
        fin_cases j <;> simp_all [activeRealColor]
      | b0 _ | b1 _ => simp [activeRealColor]
      | a0 _ | a1 _ | a2 _ | b2 _ | c2 _ => cases hadj
    | a2 y =>
      cases b with
      | cl c j =>
        have hj : j.val < 3 := by rw [hadj.2]; exact (posSlot φ y ⟨1, by decide⟩).2.isLt
        fin_cases j <;> simp_all [activeRealColor]
      | b1 _ | b2 _ => simp [activeRealColor]
      | a0 _ | b0 _ | a1 _ | a2 _ | c2 _ => cases hadj
    | b0 _ => cases b <;> simp only [activeRealAdj] at hadj <;> simp [activeRealColor]
    | b1 _ => cases b <;> simp only [activeRealAdj] at hadj <;> simp [activeRealColor]
    | b2 _ => cases b <;> simp only [activeRealAdj] at hadj <;> simp [activeRealColor]
    | c2 _ => cases b <;> simp only [activeRealAdj] at hadj; simp [activeRealColor]
  · change a = h₂ at hadj; subst hadj
    change activeRealColor a ≠ ⟨((activeRealColor a).val + 1) % 3, _⟩
    have hlt := (activeRealColor a).isLt
    intro heq; have hval : (activeRealColor a).val = ((activeRealColor a).val + 1) % 3 :=
      congrArg Fin.val heq
    omega
  · change b = h₁ at hadj; subst hadj
    change ⟨((activeRealColor b).val + 1) % 3, _⟩ ≠ activeRealColor b
    have hlt := (activeRealColor b).isLt
    intro heq; have hval : ((activeRealColor b).val + 1) % 3 = (activeRealColor b).val :=
      congrArg Fin.val heq
    omega
  · cases hadj

private theorem c5_no_triangle (a b c : Fin 5) :
    ¬ ((b = fNext5 a ∨ b = fPrev5 a) ∧ (c = fNext5 b ∨ c = fPrev5 b) ∧
       (a = fNext5 c ∨ a = fPrev5 c)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem var_unique_cl {φ : Formula} {v : ActiveRealV φ} {c₁ c₂ : ClauseId φ}
    {j₁ j₂ : Fin 5} (hv : ∀ c j, v ≠ .cl c j)
    (h1 : activeRealAdj φ v (.cl c₁ j₁)) (h2 : activeRealAdj φ v (.cl c₂ j₂)) :
    c₁ = c₂ ∧ j₁ = j₂ := by
  cases v with
  | cl c j => exact absurd rfl (hv c j)
  | a0 y | a1 y | a2 y =>
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  | b0 _ | b1 _ | b2 _ | c2 _ => cases h1

private theorem var_adj_cl_color0 {φ : Formula} {v : ActiveRealV φ} {c : ClauseId φ} {j : Fin 5}
    (hv : ∀ c' j', v ≠ .cl c' j') (h : activeRealAdj φ v (.cl c j)) :
    activeRealColor v = 0 := by
  cases v with
  | cl c' j' => exact absurd rfl (hv c' j')
  | a0 _ | a1 _ | a2 _ => rfl
  | b0 _ | b1 _ | b2 _ | c2 _ => cases h

private theorem activeRealAdj_triangle_free_aux {φ : Formula} (a b c : ActiveRealV φ) :
    ¬ (activeRealAdj φ a b ∧ activeRealAdj φ b c ∧ activeRealAdj φ c a) := by
  rintro ⟨hab, hbc, hca⟩
  have hnot_cl2 : ∀ (v : ActiveRealV φ) (c₁ c₂ : ClauseId φ) (j₁ j₂ : Fin 5),
      (∀ c' j', v ≠ .cl c' j') →
      activeRealAdj φ v (.cl c₁ j₁) → activeRealAdj φ v (.cl c₂ j₂) →
      activeRealAdj φ (.cl c₁ j₁) (.cl c₂ j₂) → False := by
    intro v c₁ c₂ j₁ j₂ hv h1 h2 h12
    obtain ⟨rfl, rfl⟩ := var_unique_cl hv h1 h2
    exact activeRealAdj_irrefl _ h12
  have hnot_cl1 : ∀ (v w : ActiveRealV φ) (c₀ : ClauseId φ) (j₀ : Fin 5),
      (∀ c' j', v ≠ .cl c' j') → (∀ c' j', w ≠ .cl c' j') →
      activeRealAdj φ v (.cl c₀ j₀) → activeRealAdj φ w (.cl c₀ j₀) →
      activeRealAdj φ v w → False := by
    intro v w c₀ j₀ hv hw h1 h2 hvw
    have hcv := var_adj_cl_color0 hv h1
    have hcw := var_adj_cl_color0 hw h2
    have hne : activeRealColor v ≠ activeRealColor w :=
      activeDeg2kGraph_three_colorable φ 2 (.inl v) (.inl w) hvw
    rw [hcv, hcw] at hne; exact hne rfl
  have hnot_cl0 : ∀ (u v w : ActiveRealV φ),
      (∀ c' j', u ≠ .cl c' j') → (∀ c' j', v ≠ .cl c' j') → (∀ c' j', w ≠ .cl c' j') →
      activeRealAdj φ u v → activeRealAdj φ v w → activeRealAdj φ w u → False := by
    intro u v w hu hv hw huv hvw hwu
    have hcol01 : ∀ x : ActiveRealV φ, (∀ c' j', x ≠ .cl c' j') →
        activeRealColor x = 0 ∨ activeRealColor x = 1 := by
      intro x hx; cases x with
      | cl c' j' => exact absurd rfl (hx c' j')
      | a0 _ | a1 _ | a2 _ | c2 _ => left; rfl
      | b0 _ | b1 _ | b2 _ => right; rfl
    have h1 : activeRealColor u ≠ activeRealColor v :=
      activeDeg2kGraph_three_colorable φ 2 (.inl u) (.inl v) huv
    have h2 : activeRealColor v ≠ activeRealColor w :=
      activeDeg2kGraph_three_colorable φ 2 (.inl v) (.inl w) hvw
    have h3 : activeRealColor w ≠ activeRealColor u :=
      activeDeg2kGraph_three_colorable φ 2 (.inl w) (.inl u) hwu
    rcases hcol01 u hu with hcu | hcu <;> rcases hcol01 v hv with hcv | hcv <;>
      rcases hcol01 w hw with hcw | hcw
    · exact h1 (hcu.trans hcv.symm)
    · exact h1 (hcu.trans hcv.symm)
    · exact h3 (hcw.trans hcu.symm)
    · exact h2 (hcv.trans hcw.symm)
    · exact h2 (hcv.trans hcw.symm)
    · exact h3 (hcw.trans hcu.symm)
    · exact h1 (hcu.trans hcv.symm)
    · exact h1 (hcu.trans hcv.symm)
  by_cases ha : ∃ ca ja, a = .cl ca ja
  · rcases ha with ⟨ca, ja, rfl⟩
    by_cases hb : ∃ cb jb, b = .cl cb jb
    · rcases hb with ⟨cb, jb, rfl⟩
      by_cases hc : ∃ cc jc, c = .cl cc jc
      · rcases hc with ⟨cc, jc, rfl⟩
        rcases hab with ⟨rfl, h1⟩; rcases hbc with ⟨rfl, h2⟩; rcases hca with ⟨_, h3⟩
        exact c5_no_triangle ja jb jc ⟨h1, h2, h3⟩
      · push_neg at hc
        exact hnot_cl2 c ca cb ja jb hc hca (activeRealAdj_symm hbc) hab
    · push_neg at hb
      by_cases hc : ∃ cc jc, c = .cl cc jc
      · rcases hc with ⟨cc, jc, rfl⟩
        exact hnot_cl2 b ca cc ja jc hb (activeRealAdj_symm hab) hbc (activeRealAdj_symm hca)
      · push_neg at hc
        exact hnot_cl1 b c ca ja hb hc (activeRealAdj_symm hab) hca hbc
  · push_neg at ha
    by_cases hb : ∃ cb jb, b = .cl cb jb
    · rcases hb with ⟨cb, jb, rfl⟩
      by_cases hc : ∃ cc jc, c = .cl cc jc
      · rcases hc with ⟨cc, jc, rfl⟩
        exact hnot_cl2 a cb cc jb jc ha hab (activeRealAdj_symm hca) hbc
      · push_neg at hc
        exact hnot_cl1 a c cb jb ha hc hab (activeRealAdj_symm hbc) (activeRealAdj_symm hca)
    · push_neg at hb
      by_cases hc : ∃ cc jc, c = .cl cc jc
      · rcases hc with ⟨cc, jc, rfl⟩
        exact hnot_cl1 a b cc jc ha hb (activeRealAdj_symm hca) hbc hab
      · push_neg at hc
        exact hnot_cl0 a b c ha hb hc hab hbc hca

/-- `activeDeg2kGraph φ k` is triangle-free. -/
theorem activeDeg2kGraph_triangle_free (φ : Formula) (k : ℕ) :
    ∀ a b c : VActiveDeg2k φ k,
      ¬ ((activeDeg2kGraph φ k).Adj a b ∧ (activeDeg2kGraph φ k).Adj b c ∧
        (activeDeg2kGraph φ k).Adj c a) := by
  rintro (a | ⟨ha, _⟩) (b | ⟨hb, _⟩) (c | ⟨hc, _⟩) ⟨hab, hbc, hca⟩
  · exact activeRealAdj_triangle_free_aux a b c ⟨hab, hbc, hca⟩
  · change b = hc at hbc; change a = hc at hca; subst hbc; subst hca
    exact activeRealAdj_irrefl _ hab
  · change a = hb at hab; change c = hb at hbc; subst hab; subst hbc
    exact activeRealAdj_irrefl _ hca
  · cases hbc
  · change b = ha at hab; change c = ha at hca; subst hab; subst hca
    exact activeRealAdj_irrefl _ hbc
  · cases hca
  · cases hab
  · cases hab

private theorem isLeafRank_one_false (φ : Formula) (k : ℕ) (h : ActiveRealV φ) :
    isLeafRank φ k h 1 = false := by
  cases h <;> simp [isLeafRank]

/-- Vertex count bound: `|VActiveDeg2k φ k| ≤ 82 * k * φ.clauses.length` for `k ≥ 2`. -/
theorem card_VActiveDeg2k_le (φ : Formula) (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (VActiveDeg2k φ k) ≤ 82 * k * φ.clauses.length := by
  have hreal : Fintype.card (ActiveRealV φ) = 41 * φ.clauses.length := by
    rw [Fintype.card_congr (activeRealVEquiv φ)]
    simp only [ClauseId, Occ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hleaf : Fintype.card ((h : ActiveRealV φ) ×
      { r : Fin (2 * k) // isLeafRank φ k h (r.val + 1) = true }) ≤
      Fintype.card (ActiveRealV φ) * (2 * k - 1) := by
    let f : ((h : ActiveRealV φ) × { r : Fin (2 * k) // isLeafRank φ k h (r.val + 1) = true }) →
        ActiveRealV φ × Fin (2 * k - 1) := fun ⟨h, ⟨r, hr⟩⟩ =>
      have hr0 : r.val ≠ 0 := by
        intro h0; rw [h0] at hr; simp [isLeafRank_one_false] at hr
      (h, ⟨r.val - 1, by omega⟩)
    have hf : Function.Injective f := by
      rintro ⟨h₁, ⟨r₁, hr₁⟩⟩ ⟨h₂, ⟨r₂, hr₂⟩⟩ heq
      have h10 : r₁.val ≠ 0 := by intro h0; rw [h0] at hr₁; simp [isLeafRank_one_false] at hr₁
      have h20 : r₂.val ≠ 0 := by intro h0; rw [h0] at hr₂; simp [isLeafRank_one_false] at hr₂
      simp only [f, Prod.mk.injEq, Fin.mk.injEq] at heq
      rcases heq with ⟨rfl, hrval⟩
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr; rfl
    calc Fintype.card ((h : ActiveRealV φ) ×
            { r : Fin (2 * k) // isLeafRank φ k h (r.val + 1) = true })
        ≤ Fintype.card (ActiveRealV φ × Fin (2 * k - 1)) := Fintype.card_le_of_injective f hf
      _ = Fintype.card (ActiveRealV φ) * (2 * k - 1) := by simp
  have hsum : Fintype.card (VActiveDeg2k φ k) =
      Fintype.card (ActiveRealV φ) +
      Fintype.card ((h : ActiveRealV φ) ×
        { r : Fin (2 * k) // isLeafRank φ k h (r.val + 1) = true }) := by
    simp only [VActiveDeg2k, Fintype.card_sum]
  rw [hsum]
  have hstep : Fintype.card (ActiveRealV φ) +
      Fintype.card (ActiveRealV φ) * (2 * k - 1) =
      2 * k * Fintype.card (ActiveRealV φ) := by
    have : 1 + (2 * k - 1) = 2 * k := by omega
    calc Fintype.card (ActiveRealV φ) + Fintype.card (ActiveRealV φ) * (2 * k - 1)
        = Fintype.card (ActiveRealV φ) * (1 + (2 * k - 1)) := by ring
      _ = Fintype.card (ActiveRealV φ) * (2 * k) := by rw [this]
      _ = 2 * k * Fintype.card (ActiveRealV φ) := by ring
  calc Fintype.card (ActiveRealV φ) +
        Fintype.card ((h : ActiveRealV φ) ×
          { r : Fin (2 * k) // isLeafRank φ k h (r.val + 1) = true })
      ≤ Fintype.card (ActiveRealV φ) + Fintype.card (ActiveRealV φ) * (2 * k - 1) :=
        Nat.add_le_add_left hleaf _
    _ = 2 * k * Fintype.card (ActiveRealV φ) := hstep
    _ = 2 * k * (41 * φ.clauses.length) := by rw [hreal]
    _ = 82 * k * φ.clauses.length := by ring

/-- Preference rank function between real vertices in `ActiveRealV φ`. -/
def activeRealRank (φ : Formula) (k : ℕ) : ActiveRealV φ → ActiveRealV φ → ℕ
  | .cl c j, b =>
    if b = .cl c (fNext5 j) then 1
    else if activePortVertex φ c j = some b then 2
    else if b = .cl c (fPrev5 j) then k + 1
    else 2 * k + 1
  | .a0 y, b =>
    if b = .b0 y then 1
    else if b = .cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2) then k + 1
    else 2 * k + 1
  | .b0 y, b =>
    if b = .a0 y then 1
    else if b = .a1 y then 2
    else 2 * k + 1
  | .a1 y, b =>
    if b = .b1 y then 1
    else if b = .cl (posSlot φ y ⟨0, by decide⟩).1 (fin3To5 (posSlot φ y ⟨0, by decide⟩).2) then 2
    else if b = .b0 y then k + 1
    else 2 * k + 1
  | .b1 y, b =>
    if b = .a1 y then 1
    else if b = .a2 y then 2
    else 2 * k + 1
  | .a2 y, b =>
    if b = .b2 y then 1
    else if b = .cl (posSlot φ y ⟨1, by decide⟩).1 (fin3To5 (posSlot φ y ⟨1, by decide⟩).2) then 2
    else if b = .b1 y then k + 1
    else 2 * k + 1
  | .b2 y, b =>
    if b = .a2 y then 1
    else if b = .c2 y then 2
    else 2 * k + 1
  | .c2 y, b =>
    if b = .b2 y then 1
    else 2 * k + 1

/-- Preference rank function on `VActiveDeg2k φ k`. -/
def activeDeg2kRank (φ : Formula) (k : ℕ) : VActiveDeg2k φ k → VActiveDeg2k φ k → ℕ
  | .inl a, .inl b => activeRealRank φ k a b
  | .inl a, .inr ⟨h, r⟩ => if a = h then r.val.val + 1 else 2 * k + 1
  | .inr ⟨h, _⟩, .inl a => if a = h then 1 else 2
  | .inr _, .inr _ => 2

private theorem activePortVertex_ne_cl {φ : Formula} {c c' : ClauseId φ} {j j' : Fin 5} :
    activePortVertex φ c j ≠ some (.cl c' j') := by
  intro h
  rcases activePortVertex_cases h with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

private theorem activeDeg2kRank_self (φ : Formula) (k : ℕ) :
    (∀ a : ActiveRealV φ, activeDeg2kRank φ k (.inl a) (.inl a) = 2 * k + 1) ∧
    (∀ x, activeDeg2kRank φ k (.inr x) (.inr x) = 2) := by
  refine ⟨fun a => ?_, fun _ => rfl⟩
  cases a with
  | cl c j =>
    simp only [activeDeg2kRank, activeRealRank]
    have h1 : ActiveRealV.cl c j ≠ .cl c (fNext5 j) := fun h =>
      fNext5_ne j (ActiveRealV.cl.inj h).2.symm
    have h2 : activePortVertex φ c j ≠ some (.cl c j) := activePortVertex_ne_cl
    have h3 : ActiveRealV.cl c j ≠ .cl c (fPrev5 j) := fun h =>
      fPrev5_ne j (ActiveRealV.cl.inj h).2.symm
    simp [h1, h2, h3]
  | a0 _ | b0 _ | a1 _ | b1 _ | a2 _ | b2 _ | c2 _ =>
    simp [activeDeg2kRank, activeRealRank]

private theorem activeRealRank_adj_props {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {a b : ActiveRealV φ} (h : activeRealAdj φ a b) :
    1 ≤ activeRealRank φ k a b ∧ activeRealRank φ k a b < 2 * k + 1 ∧
    isLeafRank φ k a (activeRealRank φ k a b) = false := by
  cases a with
  | cl c j =>
    cases b with
    | cl c' j' =>
      rcases h with ⟨rfl, rfl | rfl⟩
      · simp [activeRealRank, isLeafRank]; omega
      · have hne : ActiveRealV.cl c (fPrev5 j) ≠ .cl c (fNext5 j) := fun heq => by
          have h5 : fPrev5 j = fNext5 j := (ActiveRealV.cl.inj heq).2
          fin_cases j <;> simp [fPrev5, fNext5] at h5
        have hnp : activePortVertex φ c j ≠ some (.cl c (fPrev5 j)) := activePortVertex_ne_cl
        simp [activeRealRank, isLeafRank, hne, hnp]; omega
    | a0 _ | a1 _ | a2 _ =>
      change activePortVertex φ c j = some _ at h
      simp [activeRealRank, isLeafRank, h]; omega
    | b0 _ | b1 _ | b2 _ | c2 _ =>
      rcases activePortVertex_cases h with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  | a0 y =>
    cases b with
    | cl c j => rcases h with ⟨rfl, rfl⟩; simp [activeRealRank, isLeafRank]; omega
    | b0 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | a0 _ | a1 _ | b1 _ | a2 _ | b2 _ | c2 _ => cases h
  | b0 y =>
    cases b with
    | a0 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | a1 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | cl _ _ | b0 _ | b1 _ | a2 _ | b2 _ | c2 _ => cases h
  | a1 y =>
    cases b with
    | cl c j => rcases h with ⟨rfl, rfl⟩; simp [activeRealRank, isLeafRank]; omega
    | b0 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | b1 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | a0 _ | a1 _ | a2 _ | b2 _ | c2 _ => cases h
  | b1 y =>
    cases b with
    | a1 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | a2 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | cl _ _ | a0 _ | b0 _ | b1 _ | b2 _ | c2 _ => cases h
  | a2 y =>
    cases b with
    | cl c j => rcases h with ⟨rfl, rfl⟩; simp [activeRealRank, isLeafRank]; omega
    | b1 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | b2 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | a0 _ | b0 _ | a1 _ | a2 _ | c2 _ => cases h
  | b2 y =>
    cases b with
    | a2 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | c2 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | cl _ _ | a0 _ | b0 _ | a1 _ | b1 _ | b2 _ => cases h
  | c2 y =>
    cases b with
    | b2 y' => cases h; simp [activeRealRank, isLeafRank]; omega
    | cl _ _ | a0 _ | b0 _ | a1 _ | b1 _ | a2 _ | c2 _ => cases h

private theorem activeRealRank_inj {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    (a b₁ b₂ : ActiveRealV φ) (h1 : activeRealAdj φ a b₁) (h2 : activeRealAdj φ a b₂)
    (heq : activeRealRank φ k a b₁ = activeRealRank φ k a b₂) : b₁ = b₂ := by
  have hne : ∀ (c : ClauseId φ) (j : Fin 5), ActiveRealV.cl c (fPrev5 j) ≠ .cl c (fNext5 j) :=
    fun c j heq => by
    have h5 : fPrev5 j = fNext5 j := (ActiveRealV.cl.inj heq).2
    fin_cases j <;> simp [fPrev5, fNext5] at h5
  cases a with
  | cl c j =>
    have hcl_rank : ∀ b, activeRealAdj φ (.cl c j) b →
        (b = .cl c (fNext5 j) ∧ activeRealRank φ k (.cl c j) b = 1) ∨
        (activePortVertex φ c j = some b ∧ activeRealRank φ k (.cl c j) b = 2) ∨
        (b = .cl c (fPrev5 j) ∧ activeRealRank φ k (.cl c j) b = k + 1) := by
      intro b hb; cases b with
      | cl c' j' =>
        rcases hb with ⟨rfl, rfl | rfl⟩
        · exact Or.inl ⟨rfl, by simp [activeRealRank]⟩
        · exact Or.inr (Or.inr ⟨rfl, by simp [activeRealRank, hne c j, activePortVertex_ne_cl]⟩)
      | a0 _ | a1 _ | a2 _ =>
        change activePortVertex φ c j = some _ at hb
        exact Or.inr (Or.inl ⟨hb, by simp [activeRealRank, hb]⟩)
      | b0 _ | b1 _ | b2 _ | c2 _ =>
        rcases activePortVertex_cases hb with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
    rcases hcl_rank b₁ h1 with ⟨rfl, hr1⟩ | ⟨hp1, hr1⟩ | ⟨rfl, hr1⟩ <;>
    rcases hcl_rank b₂ h2 with ⟨rfl, hr2⟩ | ⟨hp2, hr2⟩ | ⟨rfl, hr2⟩ <;>
      first | rfl | exact Option.some.inj (hp1.symm.trans hp2) | omega
  | a0 y =>
    have hr : ∀ b, activeRealAdj φ (.a0 y) b →
        (b = .b0 y ∧ activeRealRank φ k (.a0 y) b = 1) ∨
        (b = .cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2) ∧ activeRealRank φ k (.a0 y) b = k + 1) := by
      intro b hb; cases b <;> simp only [activeRealAdj] at hb
      · rcases hb with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, by simp [activeRealRank]⟩
      · cases hb; exact Or.inl ⟨rfl, by simp [activeRealRank]⟩
    rcases hr b₁ h1 with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ <;>
    rcases hr b₂ h2 with ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ <;> first | rfl | omega
  | b0 y =>
    have hr : ∀ b, activeRealAdj φ (.b0 y) b →
        (b = .a0 y ∧ activeRealRank φ k (.b0 y) b = 1) ∨
        (b = .a1 y ∧ activeRealRank φ k (.b0 y) b = 2) := by
      intro b hb; cases b <;> simp only [activeRealAdj] at hb <;> cases hb
      · exact Or.inl ⟨rfl, by simp [activeRealRank]⟩
      · exact Or.inr ⟨rfl, by simp [activeRealRank]⟩
    rcases hr b₁ h1 with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ <;>
    rcases hr b₂ h2 with ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ <;> first | rfl | omega
  | a1 y =>
    have hr : ∀ b, activeRealAdj φ (.a1 y) b →
        (b = .b1 y ∧ activeRealRank φ k (.a1 y) b = 1) ∨
        (b = .cl (posSlot φ y ⟨0, by decide⟩).1 (fin3To5 (posSlot φ y ⟨0, by decide⟩).2) ∧
          activeRealRank φ k (.a1 y) b = 2) ∨
        (b = .b0 y ∧ activeRealRank φ k (.a1 y) b = k + 1) := by
      intro b hb; cases b <;> simp only [activeRealAdj] at hb
      · rcases hb with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, by simp [activeRealRank]⟩)
      · cases hb; exact Or.inr (Or.inr ⟨rfl, by simp [activeRealRank]⟩)
      · cases hb; exact Or.inl ⟨rfl, by simp [activeRealRank]⟩
    rcases hr b₁ h1 with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ <;>
    rcases hr b₂ h2 with ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ <;> first | rfl | omega
  | b1 y =>
    have hr : ∀ b, activeRealAdj φ (.b1 y) b →
        (b = .a1 y ∧ activeRealRank φ k (.b1 y) b = 1) ∨
        (b = .a2 y ∧ activeRealRank φ k (.b1 y) b = 2) := by
      intro b hb; cases b <;> simp only [activeRealAdj] at hb <;> cases hb
      · exact Or.inl ⟨rfl, by simp [activeRealRank]⟩
      · exact Or.inr ⟨rfl, by simp [activeRealRank]⟩
    rcases hr b₁ h1 with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ <;>
    rcases hr b₂ h2 with ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ <;> first | rfl | omega
  | a2 y =>
    have hr : ∀ b, activeRealAdj φ (.a2 y) b →
        (b = .b2 y ∧ activeRealRank φ k (.a2 y) b = 1) ∨
        (b = .cl (posSlot φ y ⟨1, by decide⟩).1 (fin3To5 (posSlot φ y ⟨1, by decide⟩).2) ∧
          activeRealRank φ k (.a2 y) b = 2) ∨
        (b = .b1 y ∧ activeRealRank φ k (.a2 y) b = k + 1) := by
      intro b hb; cases b <;> simp only [activeRealAdj] at hb
      · rcases hb with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, by simp [activeRealRank]⟩)
      · cases hb; exact Or.inr (Or.inr ⟨rfl, by simp [activeRealRank]⟩)
      · cases hb; exact Or.inl ⟨rfl, by simp [activeRealRank]⟩
    rcases hr b₁ h1 with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ <;>
    rcases hr b₂ h2 with ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ <;> first | rfl | omega
  | b2 y =>
    have hr : ∀ b, activeRealAdj φ (.b2 y) b →
        (b = .a2 y ∧ activeRealRank φ k (.b2 y) b = 1) ∨
        (b = .c2 y ∧ activeRealRank φ k (.b2 y) b = 2) := by
      intro b hb; cases b <;> simp only [activeRealAdj] at hb <;> cases hb
      · exact Or.inl ⟨rfl, by simp [activeRealRank]⟩
      · exact Or.inr ⟨rfl, by simp [activeRealRank]⟩
    rcases hr b₁ h1 with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ <;>
    rcases hr b₂ h2 with ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ <;> first | rfl | omega
  | c2 y =>
    cases b₁ <;> simp only [activeRealAdj] at h1; cases h1
    cases b₂ <;> simp only [activeRealAdj] at h2; cases h2; rfl

private theorem activeDeg2kRank_inj {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    (u v₁ v₂ : VActiveDeg2k φ k)
    (h1 : (activeDeg2kGraph φ k).Adj u v₁) (h2 : (activeDeg2kGraph φ k).Adj u v₂)
    (heq : activeDeg2kRank φ k u v₁ = activeDeg2kRank φ k u v₂) : v₁ = v₂ := by
  rcases u with a | ⟨h, r⟩
  · rcases v₁ with b₁ | ⟨h₁, r₁⟩ <;> rcases v₂ with b₂ | ⟨h₂, r₂⟩
    · exact congrArg Sum.inl (activeRealRank_inj hk a b₁ b₂ h1 h2 heq)
    · change a = h₂ at h2; subst h2
      have hf := (activeRealRank_adj_props hk h1).2.2
      simp only [activeDeg2kRank, ↓reduceIte] at heq
      rw [heq] at hf; exact absurd hf (by rw [r₂.2]; decide)
    · change a = h₁ at h1; subst h1
      have hf := (activeRealRank_adj_props hk h2).2.2
      simp only [activeDeg2kRank, ↓reduceIte] at heq
      rw [← heq] at hf; exact absurd hf (by rw [r₁.2]; decide)
    · change a = h₁ at h1; change a = h₂ at h2; subst h1; subst h2
      simp only [activeDeg2kRank, ↓reduceIte] at heq
      have hr : r₁ = r₂ := Subtype.ext (Fin.ext (by omega))
      subst hr; rfl
  · rcases v₁ with b₁ | _ <;> rcases v₂ with b₂ | _
    · change b₁ = h at h1; change b₂ = h at h2; subst h1; subst h2; rfl
    · cases h2
    · cases h1
    · cases h1

private theorem activeDeg2kRank_surj {φ : Formula} {k : ℕ} (_hk : 2 ≤ k)
    (u : VActiveDeg2k φ k) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < activeDeg2kRank φ k u u) :
    ∃ v, (activeDeg2kGraph φ k).Adj u v ∧ activeDeg2kRank φ k u v = r := by
  rcases u with a | ⟨h, rl⟩
  · rw [(activeDeg2kRank_self φ k).1 a] at hr2
    by_cases hleaf : isLeafRank φ k a r = true
    · refine ⟨.inr ⟨a, ⟨⟨r - 1, by omega⟩, by simpa [show r - 1 + 1 = r by omega] using hleaf⟩⟩,
        rfl, ?_⟩
      simp only [activeDeg2kRank, ↓reduceIte]; omega
    · have hlf : isLeafRank φ k a r = false := by cases h' : isLeafRank φ k a r <;> simp_all
      cases a with
      | cl c j =>
        have hne : ActiveRealV.cl c (fPrev5 j) ≠ .cl c (fNext5 j) := fun heq => by
          have h5 : fPrev5 j = fNext5 j := (ActiveRealV.cl.inj heq).2
          fin_cases j <;> simp [fPrev5, fNext5] at h5
        cases hp : activePortVertex φ c j with
        | none =>
          simp only [isLeafRank, hp, Option.isSome_none, Bool.not_false, Bool.true_or,
            Bool.and_true, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hlf
          rcases hlf with rfl | rfl
          · exact ⟨.inl (.cl c (fNext5 j)), ⟨rfl, Or.inl rfl⟩,
              by simp [activeDeg2kRank, activeRealRank]⟩
          · exact ⟨.inl (.cl c (fPrev5 j)), ⟨rfl, Or.inr rfl⟩,
              by simp [activeDeg2kRank, activeRealRank, hne, activePortVertex_ne_cl]⟩
        | some w =>
          simp only [isLeafRank, hp, Option.isSome_some, Bool.not_true, Bool.false_or,
            Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hlf
          rcases hlf with (rfl | rfl) | rfl
          · exact ⟨.inl (.cl c (fNext5 j)), ⟨rfl, Or.inl rfl⟩,
              by simp [activeDeg2kRank, activeRealRank]⟩
          · exact ⟨.inl (.cl c (fPrev5 j)), ⟨rfl, Or.inr rfl⟩,
              by simp [activeDeg2kRank, activeRealRank, hne, activePortVertex_ne_cl]⟩
          · have hne1 : w ≠ .cl c (fNext5 j) := by
              intro hw; rw [hw] at hp; exact activePortVertex_ne_cl hp
            refine ⟨.inl w, ?_, ?_⟩
            · cases w <;> simp only [activeDeg2kGraph, activeDeg2kAdj, activeRealAdj]
              all_goals first | exact hp | (exfalso; exact activePortVertex_ne_cl hp)
            · simp [activeDeg2kRank, activeRealRank, hne1, hp]
      | a0 y =>
        simp only [isLeafRank, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hlf
        rcases hlf with rfl | rfl
        · exact ⟨.inl (.b0 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
        · exact ⟨.inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)), ⟨rfl, rfl⟩,
            by simp [activeDeg2kRank, activeRealRank]⟩
      | b0 y =>
        simp only [isLeafRank, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hlf
        rcases hlf with rfl | rfl
        · exact ⟨.inl (.a0 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
        · exact ⟨.inl (.a1 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
      | a1 y =>
        simp only [isLeafRank, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hlf
        rcases hlf with (rfl | rfl) | rfl
        · exact ⟨.inl (.b1 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
        · exact ⟨.inl (.cl (posSlot φ y ⟨0, by decide⟩).1 (fin3To5 (posSlot φ y ⟨0, by decide⟩).2)),
            ⟨rfl, rfl⟩, by simp [activeDeg2kRank, activeRealRank]⟩
        · exact ⟨.inl (.b0 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
      | b1 y =>
        simp only [isLeafRank, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hlf
        rcases hlf with rfl | rfl
        · exact ⟨.inl (.a1 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
        · exact ⟨.inl (.a2 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
      | a2 y =>
        simp only [isLeafRank, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hlf
        rcases hlf with (rfl | rfl) | rfl
        · exact ⟨.inl (.b2 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
        · exact ⟨.inl (.cl (posSlot φ y ⟨1, by decide⟩).1 (fin3To5 (posSlot φ y ⟨1, by decide⟩).2)),
            ⟨rfl, rfl⟩, by simp [activeDeg2kRank, activeRealRank]⟩
        · exact ⟨.inl (.b1 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
      | b2 y =>
        simp only [isLeafRank, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hlf
        rcases hlf with rfl | rfl
        · exact ⟨.inl (.a2 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
        · exact ⟨.inl (.c2 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
      | c2 y =>
        simp only [isLeafRank, bne_eq_false_iff_eq] at hlf; subst hlf
        exact ⟨.inl (.b2 y), rfl, by simp [activeDeg2kRank, activeRealRank]⟩
  · rw [(activeDeg2kRank_self φ k).2] at hr2
    have hr_eq : r = 1 := by omega
    subst hr_eq
    exact ⟨.inl h, rfl, by simp [activeDeg2kRank]⟩

/-- Strict preference profile on `activeDeg2kGraph φ k` for `k ≥ 2`. -/
def activeDeg2kProfile (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    GraphProfile (activeDeg2kGraph φ k) :=
  GraphProfile.ofSurj (activeDeg2kRank φ k)
    (fun u => by
      rcases u with a | x
      · rw [(activeDeg2kRank_self φ k).1 a]; omega
      · rw [(activeDeg2kRank_self φ k).2 x]; omega)
    (fun u v hadj => by
      rcases u with a | ⟨h, _⟩ <;> rcases v with b | ⟨h', r'⟩
      · exact (activeRealRank_adj_props hk hadj).1
      · change a = h' at hadj; subst hadj; simp [activeDeg2kRank]
      · change b = h at hadj; subst hadj; simp [activeDeg2kRank]
      · cases hadj)
    (fun u v hadj => by
      rcases u with a | ⟨h, _⟩ <;> rcases v with b | ⟨h', r'⟩
      · rw [(activeDeg2kRank_self φ k).1 a]; exact (activeRealRank_adj_props hk hadj).2.1
      · rw [(activeDeg2kRank_self φ k).1 a]; change a = h' at hadj; subst hadj
        simp only [activeDeg2kRank, ↓reduceIte]; omega
      · rw [(activeDeg2kRank_self φ k).2]; change b = h at hadj; subst hadj
        simp [activeDeg2kRank]
      · cases hadj)
    (fun u v₁ v₂ h1 h2 heq => activeDeg2kRank_inj hk u v₁ v₂ h1 h2 heq)
    (fun u _ hr1 hr2 => activeDeg2kRank_surj hk u hr1 hr2)

@[simp] theorem activeDeg2kProfile_rank (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (activeDeg2kProfile φ hk).rank = activeDeg2kRank φ k := rfl

/-- Every vertex of `activeDeg2kGraph φ k` has degree at most `2k` (real vertices have degree `2k`,
leaves have degree `1`). -/
theorem activeDeg2kGraph_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (u : VActiveDeg2k φ k) : (activeDeg2kGraph φ k).degree u ≤ 2 * k := by
  have hdeg := (activeDeg2kProfile φ hk).rank_self u
  rw [activeDeg2kProfile_rank] at hdeg
  rcases u with a | x
  · rw [(activeDeg2kRank_self φ k).1 a] at hdeg; omega
  · rw [(activeDeg2kRank_self φ k).2 x] at hdeg; omega

private theorem clauseLit_of_portOfSlot (φ : Formula) (c : ClauseId φ) (j : Fin 3)
    (y : Occ φ) (r : Fin 3) (h : portOfSlot φ c j = some (y, r)) :
    clauseLit φ c j = some (y, decide (r.val ≠ 0)) := by
  rcases c with c | z <;> fin_cases j <;> simp only [portOfSlot, clauseLit] at h ⊢
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases hs : signOf φ z <;> simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢ <;>
      rcases h with ⟨rfl, rfl⟩ <;> exact ⟨rfl, by decide⟩
  · cases hs : signOf φ (nextOcc φ z) <;>
      simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢ <;>
      rcases h with ⟨rfl, rfl⟩ <;> exact ⟨rfl, by decide⟩
  · cases h

/-- In any all-active `k`-stable matching on `activeDeg2kProfile φ hk` (`k ≥ 2`), no real vertex
is matched to a leaf. -/
private theorem activeDeg2k_no_leaf_matched {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (VActiveDeg2k φ k)}
    (hact : ∀ x, μ.val x ≠ x →
      SingleInstance.IsActiveEdge (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank (fun _ => k)
        s(x, μ.val x))
    (a : ActiveRealV φ)
    (x : (h : ActiveRealV φ) × { r : Fin (2 * k) // isLeafRank φ k h (r.val + 1) = true }) :
    μ.val (.inl a) ≠ .inr x := by
  intro hm
  have hne : μ.val (.inl a) ≠ .inl a := by rw [hm]; exact Sum.inr_ne_inl
  have hle := (active_rank_le_self (activeDeg2kProfile φ hk) (hact (.inl a) hne)).2
  rw [hm] at hle
  simp only [activeDeg2kProfile_rank] at hle
  rw [(activeDeg2kRank_self φ k).2 x] at hle
  have hpos : 1 ≤ activeDeg2kRank φ k (.inr x) (.inl a) := by
    rcases x with ⟨h, _⟩; simp only [activeDeg2kRank]; split_ifs <;> omega
  omega

/-- In any all-active `k`-stable matching on `activeDeg2kProfile φ hk`, every clause `c`
has some slot `j : Fin 3` whose clause vertex `cl c (fin3To5 j)` is matched to its port vertex. -/
private theorem activeDeg2k_clause_has_port_matched {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (VActiveDeg2k φ k)}
    (hact : ∀ x, μ.val x ≠ x →
      SingleInstance.IsActiveEdge (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank (fun _ => k)
        s(x, μ.val x))
    (hstab : IsKStable (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k μ)
    (c : ClauseId φ) :
    ∃ (j : Fin 3) (v : ActiveRealV φ),
      activePortVertex φ c (fin3To5 j) = some v ∧
      μ.val (.inl (.cl c (fin3To5 j))) = .inl v := by
  by_contra hnone
  have hcl_closed : ∀ j : Fin 5, ∃ j' : Fin 5, μ.val (.inl (.cl c j)) = .inl (.cl c j') := by
    intro j
    by_cases hfix : μ.val (.inl (.cl c j)) = .inl (.cl c j)
    · exact ⟨j, hfix⟩
    · have hadj := (hstab.1 (.inl (.cl c j))).resolve_left hfix
      cases hw : μ.val (.inl (.cl c j)) with
      | inl b =>
        rw [hw] at hadj
        cases b with
        | cl c' j' => rcases hadj with ⟨rfl, _⟩; exact ⟨j', rfl⟩
        | a0 y | a1 y | a2 y =>
          change activePortVertex φ c j = some _ at hadj
          have hj : j.val < 3 := by
            unfold activePortVertex at hadj; split_ifs at hadj with hlt
            exact hlt
          have hjeq : j = fin3To5 ⟨j.val, hj⟩ := Fin.ext rfl
          rw [hjeq] at hadj hw
          exact absurd ⟨⟨j.val, hj⟩, _, hadj, hw⟩ hnone
        | b0 _ | b1 _ | b2 _ | c2 _ =>
          rcases activePortVertex_cases hadj with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
      | inr x => exact absurd hw (activeDeg2k_no_leaf_matched hk hact (.cl c j) x)
  choose f hf using hcl_closed
  have hfinvol : Function.Involutive f := by
    intro j
    have h1 := congrArg μ.val (hf j)
    rw [μ.2, hf (f j)] at h1
    injection h1 with h2; injection h2 with _ h3; exact h3.symm
  obtain ⟨j₀, hj₀f⟩ := fin5_invol_fixed f hfinvol
  have hj₀ : μ.val (.inl (.cl c j₀)) = .inl (.cl c j₀) := by rw [hf j₀, hj₀f]
  apply hstab.2 (.inl (.cl c (fPrev5 j₀))) (.inl (.cl c j₀))
  refine ⟨⟨rfl, Or.inl (fNext5_fPrev5 j₀).symm⟩, ?_, ?_, ?_⟩
  · intro heq
    have := congrArg μ.val heq; rw [μ.2, hj₀] at this
    injection this with h; injection h with _ h; exact fPrev5_ne j₀ h
  · change activeDeg2kRank φ k (.inl (.cl c (fPrev5 j₀))) (.inl (.cl c j₀)) + k ≤
      activeDeg2kRank φ k (.inl (.cl c (fPrev5 j₀))) (μ.val (.inl (.cl c (fPrev5 j₀))))
    have h1 : activeDeg2kRank φ k (.inl (.cl c (fPrev5 j₀))) (.inl (.cl c j₀)) = 1 := by
      simp [activeDeg2kRank, activeRealRank, fNext5_fPrev5]
    have hfp : μ.val (.inl (.cl c (fPrev5 j₀))) = .inl (.cl c (fPrev5 j₀)) ∨
        μ.val (.inl (.cl c (fPrev5 j₀))) = .inl (.cl c (fPrev5 (fPrev5 j₀))) := by
      rcases hstab.1 (.inl (.cl c (fPrev5 j₀))) with hfix | hadj
      · exact Or.inl hfix
      · rw [hf (fPrev5 j₀)] at hadj ⊢
        rcases hadj with ⟨_, hnext | hprev⟩
        · exfalso; rw [fNext5_fPrev5] at hnext
          have hm : μ.val (.inl (.cl c (fPrev5 j₀))) = .inl (.cl c j₀) := by rw [hf, hnext]
          have := congrArg μ.val hm; rw [μ.2, hj₀] at this
          injection this with h; injection h with _ h; exact fPrev5_ne j₀ h
        · exact Or.inr (by rw [hprev])
    rw [h1]
    rcases hfp with hself | hprev
    · rw [hself, (activeDeg2kRank_self φ k).1]; omega
    · rw [hprev]
      have hne : ActiveRealV.cl c (fPrev5 (fPrev5 j₀)) ≠ .cl c (fNext5 (fPrev5 j₀)) := fun heq => by
        have h5 : fPrev5 (fPrev5 j₀) = fNext5 (fPrev5 j₀) := (ActiveRealV.cl.inj heq).2
        fin_cases j₀ <;> simp [fPrev5, fNext5] at h5
      simp [activeDeg2kRank, activeRealRank, hne, activePortVertex_ne_cl]; omega
  · change activeDeg2kRank φ k (.inl (.cl c j₀)) (.inl (.cl c (fPrev5 j₀))) + k ≤
      activeDeg2kRank φ k (.inl (.cl c j₀)) (μ.val (.inl (.cl c j₀)))
    have hne : ActiveRealV.cl c (fPrev5 j₀) ≠ .cl c (fNext5 j₀) := fun heq => by
      have h5 : fPrev5 j₀ = fNext5 j₀ := (ActiveRealV.cl.inj heq).2
      fin_cases j₀ <;> simp [fPrev5, fNext5] at h5
    rw [hj₀, (activeDeg2kRank_self φ k).1]
    simp [activeDeg2kRank, activeRealRank, hne, activePortVertex_ne_cl]; omega

/-- Soundness: if `(activeDeg2kGraph φ k, activeDeg2kProfile φ hk)` weakly `k`-converges from
`emptyMatching`, then `φ` is satisfiable. -/
theorem weakConvergesFromEmpty_activeDeg2k_imp_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hconv : WeakConvergesFromEmpty (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k) :
    φ.Satisfiable := by
  rw [weakConvergesFromEmpty_iff_exists_active_stable (activeDeg2kProfile φ hk)] at hconv
  rcases hconv with ⟨μ, hact, hstab⟩
  have hprop : ∀ y : Occ φ,
      μ.val (.inl (.a0 y)) = .inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)) →
      μ.val (.inl (.a1 y)) = .inl (.b0 y) ∧ μ.val (.inl (.a2 y)) = .inl (.b1 y) := by
    intro y ha0
    have hb0 : μ.val (.inl (.b0 y)) = .inl (.a1 y) := by
      rcases hstab.1 (.inl (.b0 y)) with hfix | hadj
      · exfalso
        apply hstab.2 (.inl (.a0 y)) (.inl (.b0 y))
        refine ⟨rfl, by rw [ha0]; simp, ?_, ?_⟩
        · change activeDeg2kRank φ k (.inl (.a0 y)) (.inl (.b0 y)) + k ≤
            activeDeg2kRank φ k (.inl (.a0 y)) (μ.val (.inl (.a0 y)))
          rw [ha0]; simp [activeDeg2kRank, activeRealRank]; omega
        · change activeDeg2kRank φ k (.inl (.b0 y)) (.inl (.a0 y)) + k ≤
            activeDeg2kRank φ k (.inl (.b0 y)) (μ.val (.inl (.b0 y)))
          rw [hfix, (activeDeg2kRank_self φ k).1]; simp [activeDeg2kRank, activeRealRank]; omega
      · cases hw : μ.val (.inl (.b0 y)) with
        | inl b =>
          rw [hw] at hadj
          cases b <;> simp only [activeDeg2kGraph, activeDeg2kAdj, activeRealAdj] at hadj <;> cases hadj
          · have := congrArg μ.val hw; rw [μ.2, ha0] at this; cases this
          · rfl
        | inr x => exact absurd hw (activeDeg2k_no_leaf_matched hk hact (.b0 y) x)
    have ha1 : μ.val (.inl (.a1 y)) = .inl (.b0 y) := by
      have := congrArg μ.val hb0; rw [μ.2] at this; exact this.symm
    have hb1 : μ.val (.inl (.b1 y)) = .inl (.a2 y) := by
      rcases hstab.1 (.inl (.b1 y)) with hfix | hadj
      · exfalso
        apply hstab.2 (.inl (.a1 y)) (.inl (.b1 y))
        refine ⟨rfl, by rw [ha1]; simp, ?_, ?_⟩
        · change activeDeg2kRank φ k (.inl (.a1 y)) (.inl (.b1 y)) + k ≤
            activeDeg2kRank φ k (.inl (.a1 y)) (μ.val (.inl (.a1 y)))
          rw [ha1]; simp [activeDeg2kRank, activeRealRank]; omega
        · change activeDeg2kRank φ k (.inl (.b1 y)) (.inl (.a1 y)) + k ≤
            activeDeg2kRank φ k (.inl (.b1 y)) (μ.val (.inl (.b1 y)))
          rw [hfix, (activeDeg2kRank_self φ k).1]; simp [activeDeg2kRank, activeRealRank]; omega
      · cases hw : μ.val (.inl (.b1 y)) with
        | inl b =>
          rw [hw] at hadj
          cases b <;> simp only [activeDeg2kGraph, activeDeg2kAdj, activeRealAdj] at hadj <;> cases hadj
          · have := congrArg μ.val hw; rw [μ.2, ha1] at this; cases this
          · rfl
        | inr x => exact absurd hw (activeDeg2k_no_leaf_matched hk hact (.b1 y) x)
    have ha2 : μ.val (.inl (.a2 y)) = .inl (.b1 y) := by
      have := congrArg μ.val hb1; rw [μ.2] at this; exact this.symm
    exact ⟨ha1, ha2⟩
  apply (exact21Satisfiable_iff φ).mp
  classical
  refine ⟨fun y => !(decide (μ.val (.inl (.a0 y)) =
      .inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)))), ?_⟩
  intro c
  obtain ⟨j, v, hp, hm⟩ := activeDeg2k_clause_has_port_matched hk hact hstab c
  rcases activePortVertex_cases hp with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have hns := (activePortVertex_eq_a0_iff φ c (fin3To5 j) y).mp hp
    have hslot : (c, j) = negSlot φ y := by
      apply Prod.ext hns.1; apply Fin.ext
      simpa [fin3To5] using congrArg Fin.val hns.2
    have hps := (portOfSlot_eq_some_zero_iff φ c j y).mpr hslot
    have hcl := clauseLit_of_portOfSlot φ c j y ⟨0, by decide⟩ hps
    have ha0 : μ.val (.inl (.a0 y)) =
        .inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)) := by
      have := congrArg μ.val hm; rw [μ.2] at this
      rw [hns.1, hns.2] at this; exact this.symm
    exact ⟨j, y, false, by simpa using hcl, by simp [ha0]⟩
  · have hps0 := (activePortVertex_eq_a1_iff φ c (fin3To5 j) y).mp hp
    have hslot : (c, j) = posSlot φ y ⟨0, by decide⟩ := by
      apply Prod.ext hps0.1; apply Fin.ext
      simpa [fin3To5] using congrArg Fin.val hps0.2
    have hps := (portOfSlot_eq_some_one_iff φ c j y).mpr hslot
    have hcl := clauseLit_of_portOfSlot φ c j y ⟨1, by decide⟩ hps
    have hnot : μ.val (.inl (.a0 y)) ≠
        .inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)) := by
      intro ha0
      have ha1 := (hprop y ha0).1
      have ha1' := congrArg μ.val hm; rw [μ.2] at ha1'; rw [ha1] at ha1'; cases ha1'
    exact ⟨j, y, true, by simpa using hcl, by simp [hnot]⟩
  · have hps1 := (activePortVertex_eq_a2_iff φ c (fin3To5 j) y).mp hp
    have hslot : (c, j) = posSlot φ y ⟨1, by decide⟩ := by
      apply Prod.ext hps1.1; apply Fin.ext
      simpa [fin3To5] using congrArg Fin.val hps1.2
    have hps := (portOfSlot_eq_some_two_iff φ c j y).mpr hslot
    have hcl := clauseLit_of_portOfSlot φ c j y ⟨2, by decide⟩ hps
    have hnot : μ.val (.inl (.a0 y)) ≠
        .inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)) := by
      intro ha0
      have ha2 := (hprop y ha0).2
      have ha2' := congrArg μ.val hm; rw [μ.2] at ha2'; rw [ha2] at ha2'; cases ha2'
    exact ⟨j, y, true, by simpa using hcl, by simp [hnot]⟩

private theorem portOfSlot_of_clauseLit (φ : Formula) (c : ClauseId φ) (j : Fin 3)
    (y : Occ φ) (pol : Bool) (h : clauseLit φ c j = some (y, pol)) :
    (pol = false ∧ portOfSlot φ c j = some (y, ⟨0, by decide⟩)) ∨
    (pol = true ∧ (portOfSlot φ c j = some (y, ⟨1, by decide⟩) ∨
      portOfSlot φ c j = some (y, ⟨2, by decide⟩))) := by
  rcases c with c | z <;> fin_cases j <;> simp only [clauseLit, portOfSlot] at h ⊢
  · cases h; exact Or.inr ⟨rfl, Or.inl rfl⟩
  · cases h; exact Or.inr ⟨rfl, Or.inl rfl⟩
  · cases h; exact Or.inr ⟨rfl, Or.inl rfl⟩
  · cases hs : signOf φ z <;>
      simp only [hs, Bool.not_false, Bool.not_true, Option.some.injEq, Prod.mk.injEq] at h
    · rcases h with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, Or.inr (by simp)⟩
    · rcases h with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, by simp⟩
  · cases hs : signOf φ (nextOcc φ z) <;>
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
    · rcases h with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, by simp⟩
    · rcases h with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, Or.inr (by simp)⟩
  · cases h

private theorem activeRealRank_le_k_add_one {φ : Formula} {k : ℕ} (_hk : 2 ≤ k)
    {a b : ActiveRealV φ} (hadj : activeRealAdj φ a b) :
    activeRealRank φ k a b ≤ k + 1 := by
  cases a with
  | cl c j =>
    cases b with
    | cl c' j' =>
      rcases hadj with ⟨rfl, rfl | rfl⟩
      · simp [activeRealRank]
      · simp only [activeRealRank]; split_ifs <;> omega
    | a0 _ | a1 _ | a2 _ =>
      change activePortVertex φ c j = some _ at hadj
      simp [activeRealRank, hadj]; omega
    | b0 _ | b1 _ | b2 _ | c2 _ =>
      rcases activePortVertex_cases hadj with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  | a0 y =>
    cases b <;> simp only [activeRealAdj] at hadj
    · rcases hadj with ⟨rfl, rfl⟩; simp [activeRealRank]
    · cases hadj; simp [activeRealRank]
  | b0 y =>
    cases b <;> simp only [activeRealAdj] at hadj <;> cases hadj <;> (simp [activeRealRank]; try omega)
  | a1 y =>
    cases b <;> simp only [activeRealAdj] at hadj
    · rcases hadj with ⟨rfl, rfl⟩; simp [activeRealRank]; omega
    · cases hadj; simp [activeRealRank]
    · cases hadj; simp [activeRealRank]
  | b1 y =>
    cases b <;> simp only [activeRealAdj] at hadj <;> cases hadj <;> (simp [activeRealRank]; try omega)
  | a2 y =>
    cases b <;> simp only [activeRealAdj] at hadj
    · rcases hadj with ⟨rfl, rfl⟩; simp [activeRealRank]; omega
    · cases hadj; simp [activeRealRank]
    · cases hadj; simp [activeRealRank]
  | b2 y =>
    cases b <;> simp only [activeRealAdj] at hadj <;> cases hadj <;> (simp [activeRealRank]; try omega)
  | c2 y =>
    cases b <;> simp only [activeRealAdj] at hadj; cases hadj; simp [activeRealRank]

/-- Canonical real-vertex involution built from an `Exact21Satisfiable` assignment `β`
and a witness slot selector `w : ClauseId φ → Fin 3`. -/
private def satMatchReal (φ : Formula) (β : Occ φ → Bool) (w : ClauseId φ → Fin 3) :
    ActiveRealV φ → ActiveRealV φ
  | .cl c j =>
    let jstar := fin3To5 (w c)
    if j = jstar then (activePortVertex φ c jstar).getD (.cl c j)
    else if j = fNext5 jstar then .cl c (fNext5 (fNext5 jstar))
    else if j = fNext5 (fNext5 jstar) then .cl c (fNext5 jstar)
    else if j = fPrev5 (fPrev5 jstar) then .cl c (fPrev5 jstar)
    else .cl c (fPrev5 (fPrev5 jstar))
  | .a0 y =>
    if β y = false ∧ w (negSlot φ y).1 = (negSlot φ y).2 then
      .cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)
    else if β y = true then .b0 y
    else .a0 y
  | .b0 y => if β y = false then .a1 y else .a0 y
  | .a1 y =>
    if β y = false then .b0 y
    else if w (posSlot φ y 0).1 = (posSlot φ y 0).2 then
      .cl (posSlot φ y 0).1 (fin3To5 (posSlot φ y 0).2)
    else .b1 y
  | .b1 y =>
    if β y = false then .a2 y
    else if w (posSlot φ y 0).1 = (posSlot φ y 0).2 then .b1 y
    else .a1 y
  | .a2 y =>
    if β y = false then .b1 y
    else if w (posSlot φ y 1).1 = (posSlot φ y 1).2 then
      .cl (posSlot φ y 1).1 (fin3To5 (posSlot φ y 1).2)
    else .b2 y
  | .b2 y =>
    if β y = false then .c2 y
    else if w (posSlot φ y 1).1 = (posSlot φ y 1).2 then .c2 y
    else .a2 y
  | .c2 y =>
    if β y = false then .b2 y
    else if w (posSlot φ y 1).1 = (posSlot φ y 1).2 then .b2 y
    else .c2 y

private theorem fin5_partition_inv (jstar j : Fin 5) :
    (j = jstar) ∨ (j = fNext5 jstar) ∨ (j = fNext5 (fNext5 jstar)) ∨
    (j = fPrev5 (fPrev5 jstar)) ∨ (j = fPrev5 jstar) := by
  fin_cases jstar <;> fin_cases j <;> decide

private theorem fin5_orbit_distinct (jstar : Fin 5) :
    fNext5 jstar ≠ jstar ∧ fNext5 (fNext5 jstar) ≠ jstar ∧
    fNext5 (fNext5 jstar) ≠ fNext5 jstar ∧ fPrev5 (fPrev5 jstar) ≠ jstar ∧
    fPrev5 (fPrev5 jstar) ≠ fNext5 jstar ∧ fPrev5 (fPrev5 jstar) ≠ fNext5 (fNext5 jstar) ∧
    fPrev5 jstar ≠ jstar ∧ fPrev5 jstar ≠ fNext5 jstar ∧
    fPrev5 jstar ≠ fNext5 (fNext5 jstar) ∧ fPrev5 jstar ≠ fPrev5 (fPrev5 jstar) := by
  fin_cases jstar <;> decide

private theorem satMatchReal_cl_eqs (φ : Formula) (β : Occ φ → Bool) (w : ClauseId φ → Fin 3)
    (c : ClauseId φ) :
    satMatchReal φ β w (.cl c (fin3To5 (w c))) =
      (activePortVertex φ c (fin3To5 (w c))).getD (.cl c (fin3To5 (w c))) ∧
    satMatchReal φ β w (.cl c (fNext5 (fin3To5 (w c)))) =
      .cl c (fNext5 (fNext5 (fin3To5 (w c)))) ∧
    satMatchReal φ β w (.cl c (fNext5 (fNext5 (fin3To5 (w c))))) =
      .cl c (fNext5 (fin3To5 (w c))) ∧
    satMatchReal φ β w (.cl c (fPrev5 (fPrev5 (fin3To5 (w c))))) =
      .cl c (fPrev5 (fin3To5 (w c))) ∧
    satMatchReal φ β w (.cl c (fPrev5 (fin3To5 (w c)))) =
      .cl c (fPrev5 (fPrev5 (fin3To5 (w c)))) := by
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43⟩ := fin5_orbit_distinct (fin3To5 (w c))
  refine ⟨by simp [satMatchReal],
    by simp [satMatchReal, h10],
    by simp [satMatchReal, h20, h21],
    by simp [satMatchReal, h30, h31, h32],
    by simp [satMatchReal, h40, h41, h42, h43]⟩

private theorem satMatchReal_witness_port {φ : Formula} {β : Occ φ → Bool}
    {w : ClauseId φ → Fin 3}
    (hw : ∀ c, ∃ y pol, clauseLit φ c (w c) = some (y, pol) ∧ β y = pol)
    (c : ClauseId φ) :
    (∃ y, activePortVertex φ c (fin3To5 (w c)) = some (.a0 y) ∧
      β y = false ∧ (c, w c) = negSlot φ y) ∨
    (∃ y, activePortVertex φ c (fin3To5 (w c)) = some (.a1 y) ∧
      β y = true ∧ (c, w c) = posSlot φ y 0) ∨
    (∃ y, activePortVertex φ c (fin3To5 (w c)) = some (.a2 y) ∧
      β y = true ∧ (c, w c) = posSlot φ y 1) := by
  obtain ⟨y, pol, hlit, hβ⟩ := hw c
  rcases portOfSlot_of_clauseLit φ c (w c) y pol hlit with ⟨rfl, hp⟩ | ⟨rfl, hp | hp⟩
  · have hns := (portOfSlot_eq_some_zero_iff φ c (w c) y).mp hp
    have hap : activePortVertex φ c (fin3To5 (w c)) = some (.a0 y) :=
      (activePortVertex_eq_a0_iff φ c (fin3To5 (w c)) y).mpr
        ⟨congrArg Prod.fst hns, congrArg (fun x => fin3To5 x.2) hns⟩
    exact Or.inl ⟨y, hap, hβ, hns⟩
  · have hps := (portOfSlot_eq_some_one_iff φ c (w c) y).mp hp
    have hap : activePortVertex φ c (fin3To5 (w c)) = some (.a1 y) :=
      (activePortVertex_eq_a1_iff φ c (fin3To5 (w c)) y).mpr
        ⟨congrArg Prod.fst hps, congrArg (fun x => fin3To5 x.2) hps⟩
    exact Or.inr (Or.inl ⟨y, hap, hβ, hps⟩)
  · have hps := (portOfSlot_eq_some_two_iff φ c (w c) y).mp hp
    have hap : activePortVertex φ c (fin3To5 (w c)) = some (.a2 y) :=
      (activePortVertex_eq_a2_iff φ c (fin3To5 (w c)) y).mpr
        ⟨congrArg Prod.fst hps, congrArg (fun x => fin3To5 x.2) hps⟩
    exact Or.inr (Or.inr ⟨y, hap, hβ, hps⟩)

private theorem satMatchReal_involutive {φ : Formula} {β : Occ φ → Bool}
    {w : ClauseId φ → Fin 3}
    (hw : ∀ c, ∃ y pol, clauseLit φ c (w c) = some (y, pol) ∧ β y = pol) :
    Function.Involutive (satMatchReal φ β w) := by
  intro a
  cases a with
  | cl c j =>
    obtain ⟨he0, he1, he2, he3, he4⟩ := satMatchReal_cl_eqs φ β w c
    rcases fin5_partition_inv (fin3To5 (w c)) j with rfl | rfl | rfl | rfl | rfl
    · rw [he0]
      rcases satMatchReal_witness_port hw c with
        ⟨y, hap, hβ, hslot⟩ | ⟨y, hap, hβ, hslot⟩ | ⟨y, hap, hβ, hslot⟩
      · have hc : c = (negSlot φ y).1 := congrArg Prod.fst hslot
        have hj : w c = (negSlot φ y).2 := congrArg Prod.snd hslot
        rw [hap, Option.getD_some]
        simp only [satMatchReal, hβ, ← hc, hj, true_and, ↓reduceIte]
      · have hc : c = (posSlot φ y 0).1 := congrArg Prod.fst hslot
        have hj : w c = (posSlot φ y 0).2 := congrArg Prod.snd hslot
        rw [hap, Option.getD_some]
        simp only [satMatchReal, hβ, Bool.true_eq_false, ↓reduceIte, ← hc, hj]
      · have hc : c = (posSlot φ y 1).1 := congrArg Prod.fst hslot
        have hj : w c = (posSlot φ y 1).2 := congrArg Prod.snd hslot
        rw [hap, Option.getD_some]
        simp only [satMatchReal, hβ, Bool.true_eq_false, ↓reduceIte, ← hc, hj]
    · rw [he1, he2]
    · rw [he2, he1]
    · rw [he3, he4]
    · rw [he4, he3]
  | a0 y =>
    cases hβ : β y
    · by_cases hp : w (negSlot φ y).1 = (negSlot φ y).2
      · have hap : activePortVertex φ (negSlot φ y).1 (fin3To5 (negSlot φ y).2) = some (.a0 y) :=
          (activePortVertex_eq_a0_iff φ _ _ y).mpr ⟨rfl, rfl⟩
        have hstep : satMatchReal φ β w (.a0 y) = .cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2) := by
          simp [satMatchReal, hβ, hp]
        rw [hstep, ← hp, (satMatchReal_cl_eqs φ β w _).1, hp, hap, Option.getD_some]
      · simp [satMatchReal, hβ, hp]
    · simp [satMatchReal, hβ]
  | b0 y => cases hβ : β y <;> simp [satMatchReal, hβ]
  | a1 y =>
    cases hβ : β y
    · simp [satMatchReal, hβ]
    · by_cases hp : w (posSlot φ y 0).1 = (posSlot φ y 0).2
      · have hap : activePortVertex φ (posSlot φ y 0).1 (fin3To5 (posSlot φ y 0).2) = some (.a1 y) :=
          (activePortVertex_eq_a1_iff φ _ _ y).mpr ⟨rfl, rfl⟩
        have hstep : satMatchReal φ β w (.a1 y) = .cl (posSlot φ y 0).1 (fin3To5 (posSlot φ y 0).2) := by
          simp [satMatchReal, hβ, hp]
        rw [hstep, ← hp, (satMatchReal_cl_eqs φ β w _).1, hp, hap, Option.getD_some]
      · simp [satMatchReal, hβ, hp]
  | b1 y =>
    cases hβ : β y
    · simp [satMatchReal, hβ]
    · by_cases hp : w (posSlot φ y 0).1 = (posSlot φ y 0).2 <;> simp [satMatchReal, hβ, hp]
  | a2 y =>
    cases hβ : β y
    · simp [satMatchReal, hβ]
    · by_cases hp : w (posSlot φ y 1).1 = (posSlot φ y 1).2
      · have hap : activePortVertex φ (posSlot φ y 1).1 (fin3To5 (posSlot φ y 1).2) = some (.a2 y) :=
          (activePortVertex_eq_a2_iff φ _ _ y).mpr ⟨rfl, rfl⟩
        have hstep : satMatchReal φ β w (.a2 y) = .cl (posSlot φ y 1).1 (fin3To5 (posSlot φ y 1).2) := by
          simp [satMatchReal, hβ, hp]
        rw [hstep, ← hp, (satMatchReal_cl_eqs φ β w _).1, hp, hap, Option.getD_some]
      · simp [satMatchReal, hβ, hp]
  | b2 y =>
    cases hβ : β y
    · simp [satMatchReal, hβ]
    · by_cases hp : w (posSlot φ y 1).1 = (posSlot φ y 1).2 <;> simp [satMatchReal, hβ, hp]
  | c2 y =>
    cases hβ : β y
    · simp [satMatchReal, hβ]
    · by_cases hp : w (posSlot φ y 1).1 = (posSlot φ y 1).2 <;> simp [satMatchReal, hβ, hp]

private theorem satMatchReal_adj_or_eq {φ : Formula} {β : Occ φ → Bool}
    {w : ClauseId φ → Fin 3}
    (hw : ∀ c, ∃ y pol, clauseLit φ c (w c) = some (y, pol) ∧ β y = pol)
    (a : ActiveRealV φ) :
    satMatchReal φ β w a = a ∨ activeRealAdj φ a (satMatchReal φ β w a) := by
  cases a with
  | cl c j =>
    obtain ⟨he0, he1, he2, he3, he4⟩ := satMatchReal_cl_eqs φ β w c
    rcases fin5_partition_inv (fin3To5 (w c)) j with rfl | rfl | rfl | rfl | rfl
    · rw [he0]
      rcases satMatchReal_witness_port hw c with
        ⟨y, hap, _, _⟩ | ⟨y, hap, _, _⟩ | ⟨y, hap, _, _⟩ <;>
        exact Or.inr (by rw [hap, Option.getD_some]; exact hap)
    · rw [he1]; exact Or.inr ⟨rfl, Or.inl rfl⟩
    · rw [he2]; exact Or.inr ⟨rfl, Or.inr (fPrev5_fNext5 _).symm⟩
    · rw [he3]; exact Or.inr ⟨rfl, Or.inl (fNext5_fPrev5 _).symm⟩
    · rw [he4]; exact Or.inr ⟨rfl, Or.inr rfl⟩
  | a0 y =>
    simp only [satMatchReal]; split_ifs
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  | b0 y => simp only [satMatchReal]; split_ifs <;> exact Or.inr rfl
  | a1 y =>
    simp only [satMatchReal]; split_ifs
    · exact Or.inr rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr rfl
  | b1 y =>
    simp only [satMatchReal]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | a2 y =>
    simp only [satMatchReal]; split_ifs
    · exact Or.inr rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr rfl
  | b2 y => simp only [satMatchReal]; split_ifs <;> exact Or.inr rfl
  | c2 y =>
    simp only [satMatchReal]; split_ifs
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem satMatchReal_cl_partnerRank_le {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {β : Occ φ → Bool} {w : ClauseId φ → Fin 3}
    (hw : ∀ c, ∃ y pol, clauseLit φ c (w c) = some (y, pol) ∧ β y = pol)
    (c : ClauseId φ) (j : Fin 5) :
    activeRealRank φ k (.cl c j) (satMatchReal φ β w (.cl c j)) ≤ k + 1 := by
  have hadj : activeRealAdj φ (.cl c j) (satMatchReal φ β w (.cl c j)) := by
    obtain ⟨he0, he1, he2, he3, he4⟩ := satMatchReal_cl_eqs φ β w c
    rcases fin5_partition_inv (fin3To5 (w c)) j with rfl | rfl | rfl | rfl | rfl
    · rw [he0]
      rcases satMatchReal_witness_port hw c with
        ⟨y, hap, _, _⟩ | ⟨y, hap, _, _⟩ | ⟨y, hap, _, _⟩ <;>
        (rw [hap, Option.getD_some]; exact hap)
    · rw [he1]; exact ⟨rfl, Or.inl rfl⟩
    · rw [he2]; exact ⟨rfl, Or.inr (fPrev5_fNext5 _).symm⟩
    · rw [he3]; exact ⟨rfl, Or.inl (fNext5_fPrev5 _).symm⟩
    · rw [he4]; exact ⟨rfl, Or.inr rfl⟩
  exact activeRealRank_le_k_add_one hk hadj

/-- No real edge `k`-blocks `satMatchReal φ β w`. -/
private theorem satMatchReal_no_block {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {β : Occ φ → Bool} {w : ClauseId φ → Fin 3}
    (hw : ∀ c, ∃ y pol, clauseLit φ c (w c) = some (y, pol) ∧ β y = pol)
    (a b : ActiveRealV φ) (hadj : activeRealAdj φ a b)
    (hne : satMatchReal φ β w a ≠ b)
    (h1 : activeRealRank φ k a b + k ≤ activeRealRank φ k a (satMatchReal φ β w a))
    (h2 : activeRealRank φ k b a + k ≤ activeRealRank φ k b (satMatchReal φ β w b)) : False := by
  have hcl_port : ∀ c j v, activePortVertex φ c j = some v →
      activeRealRank φ k (.cl c j) v + k ≤
        activeRealRank φ k (.cl c j) (satMatchReal φ β w (.cl c j)) → False := by
    intro c j v hp hle
    have hne1 : v ≠ .cl c (fNext5 j) := by intro h; rw [h] at hp; exact activePortVertex_ne_cl hp
    have hr : activeRealRank φ k (.cl c j) v = 2 := by simp [activeRealRank, hne1, hp]
    have hbd := satMatchReal_cl_partnerRank_le hk hw c j
    omega
  cases a with
  | cl c j =>
    cases b with
    | cl c' j' =>
      rcases hadj with ⟨rfl, hjj'⟩
      obtain ⟨he0, he1, he2, he3, he4⟩ := satMatchReal_cl_eqs φ β w c
      have h_no_dir : ∀ x y : Fin 5, y = fNext5 x →
          satMatchReal φ β w (.cl c x) ≠ .cl c y →
          activeRealRank φ k (.cl c x) (.cl c y) + k ≤
            activeRealRank φ k (.cl c x) (satMatchReal φ β w (.cl c x)) →
          activeRealRank φ k (.cl c y) (.cl c x) + k ≤
            activeRealRank φ k (.cl c y) (satMatchReal φ β w (.cl c y)) → False := by
        intro x y hy hxy hx_le hy_le
        subst hy
        have hbd_y := satMatchReal_cl_partnerRank_le hk hw c (fNext5 x)
        have hne_nf : ActiveRealV.cl c x ≠ .cl c (fNext5 (fNext5 x)) := fun heq => by
          have h5 : x = fNext5 (fNext5 x) := (ActiveRealV.cl.inj heq).2
          fin_cases x <;> simp [fNext5] at h5
        have hr_y : activeRealRank φ k (.cl c (fNext5 x)) (.cl c x) = k + 1 := by
          simp [activeRealRank, hne_nf, activePortVertex_ne_cl, fPrev5_fNext5]
        omega
      rcases hjj' with rfl | rfl
      · exact h_no_dir j (fNext5 j) rfl hne h1 h2
      · have hne' : satMatchReal φ β w (.cl c (fPrev5 j)) ≠ .cl c j := fun h =>
          hne (by have := congrArg (satMatchReal φ β w) h; rw [satMatchReal_involutive hw] at this; exact this.symm)
        exact h_no_dir (fPrev5 j) j (fNext5_fPrev5 j).symm hne' h2 h1
    | a0 _ | a1 _ | a2 _ => exact hcl_port c j _ hadj h1
    | b0 _ | b1 _ | b2 _ | c2 _ =>
      rcases activePortVertex_cases hadj with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
  | a0 y =>
    cases b with
    | cl c j =>
      exact hcl_port c j (.a0 y) ((activePortVertex_eq_a0_iff φ c j y).mpr hadj) h2
    | b0 y' =>
      cases hadj
      cases hβ : β y
      · simp [satMatchReal, hβ, activeRealRank] at h2; omega
      · exact hne (by simp [satMatchReal, hβ])
    | a0 _ | a1 _ | b1 _ | a2 _ | b2 _ | c2 _ => cases hadj
  | b0 y =>
    cases b with
    | a0 y' =>
      cases hadj
      cases hβ : β y
      · simp [satMatchReal, hβ, activeRealRank] at h1; omega
      · exact hne (by simp [satMatchReal, hβ])
    | a1 y' =>
      cases hadj
      cases hβ : β y
      · exact hne (by simp [satMatchReal, hβ])
      · simp [satMatchReal, hβ, activeRealRank] at h1; omega
    | cl _ _ | b0 _ | b1 _ | a2 _ | b2 _ | c2 _ => cases hadj
  | a1 y =>
    cases b with
    | cl c j =>
      exact hcl_port c j (.a1 y) ((activePortVertex_eq_a1_iff φ c j y).mpr hadj) h2
    | b0 y' =>
      cases hadj
      cases hβ : β y
      · exact hne (by simp [satMatchReal, hβ])
      · simp [satMatchReal, hβ, activeRealRank] at h2; omega
    | b1 y' =>
      cases hadj
      cases hβ : β y
      · simp [satMatchReal, hβ, activeRealRank] at h2; omega
      · by_cases hp : w (posSlot φ y 0).1 = (posSlot φ y 0).2
        · simp [satMatchReal, hβ, hp, activeRealRank] at h1; omega
        · exact hne (by simp [satMatchReal, hβ, hp])
    | a0 _ | a1 _ | a2 _ | b2 _ | c2 _ => cases hadj
  | b1 y =>
    cases b with
    | a1 y' =>
      cases hadj
      cases hβ : β y
      · simp [satMatchReal, hβ, activeRealRank] at h1; omega
      · by_cases hp : w (posSlot φ y 0).1 = (posSlot φ y 0).2
        · simp [satMatchReal, hβ, hp, activeRealRank] at h2; omega
        · exact hne (by simp [satMatchReal, hβ, hp])
    | a2 y' =>
      cases hadj
      cases hβ : β y
      · exact hne (by simp [satMatchReal, hβ])
      · by_cases hp : w (posSlot φ y 1).1 = (posSlot φ y 1).2
        · simp [satMatchReal, hβ, hp, activeRealRank] at h2; omega
        · simp [satMatchReal, hβ, hp, activeRealRank] at h2; omega
    | cl _ _ | a0 _ | b0 _ | b1 _ | b2 _ | c2 _ => cases hadj
  | a2 y =>
    cases b with
    | cl c j =>
      exact hcl_port c j (.a2 y) ((activePortVertex_eq_a2_iff φ c j y).mpr hadj) h2
    | b1 y' =>
      cases hadj
      cases hβ : β y
      · exact hne (by simp [satMatchReal, hβ])
      · by_cases hp : w (posSlot φ y 1).1 = (posSlot φ y 1).2
        · simp [satMatchReal, hβ, hp, activeRealRank] at h1; omega
        · simp [satMatchReal, hβ, hp, activeRealRank] at h1; omega
    | b2 y' =>
      cases hadj
      cases hβ : β y
      · simp [satMatchReal, hβ, activeRealRank] at h2; omega
      · by_cases hp : w (posSlot φ y 1).1 = (posSlot φ y 1).2
        · simp [satMatchReal, hβ, hp, activeRealRank] at h1; omega
        · exact hne (by simp [satMatchReal, hβ, hp])
    | a0 _ | b0 _ | a1 _ | a2 _ | c2 _ => cases hadj
  | b2 y =>
    cases b with
    | a2 y' =>
      cases hadj
      cases hβ : β y
      · simp [satMatchReal, hβ, activeRealRank] at h1; omega
      · by_cases hp : w (posSlot φ y 1).1 = (posSlot φ y 1).2
        · simp [satMatchReal, hβ, hp, activeRealRank] at h2; omega
        · exact hne (by simp [satMatchReal, hβ, hp])
    | c2 y' =>
      cases hadj
      cases hβ : β y
      · exact hne (by simp [satMatchReal, hβ])
      · by_cases hp : w (posSlot φ y 1).1 = (posSlot φ y 1).2
        · exact hne (by simp [satMatchReal, hβ, hp])
        · simp [satMatchReal, hβ, hp, activeRealRank] at h1; omega
    | cl _ _ | a0 _ | b0 _ | a1 _ | b1 _ | b2 _ => cases hadj
  | c2 y =>
    cases b with
    | b2 y' =>
      cases hadj
      cases hβ : β y
      · exact hne (by simp [satMatchReal, hβ])
      · by_cases hp : w (posSlot φ y 1).1 = (posSlot φ y 1).2
        · exact hne (by simp [satMatchReal, hβ, hp])
        · simp [satMatchReal, hβ, hp, activeRealRank] at h2; omega
    | cl _ _ | a0 _ | b0 _ | a1 _ | b1 _ | a2 _ | c2 _ => cases hadj

/-- Completeness: if `φ` is satisfiable, then `(activeDeg2kGraph φ k, activeDeg2kProfile φ hk)`
weakly `k`-converges from `emptyMatching` (`k ≥ 2`). -/
theorem sat_imp_weakConvergesFromEmpty_activeDeg2k (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hsat : φ.Satisfiable) :
    WeakConvergesFromEmpty (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k := by
  obtain ⟨β, hβ⟩ := (exact21Satisfiable_iff φ).mpr hsat
  choose w hw using hβ
  let f : VActiveDeg2k φ k → VActiveDeg2k φ k := fun
    | .inl a => .inl (satMatchReal φ β w a)
    | .inr x => .inr x
  have hfinvol : Function.Involutive f := by
    rintro (a | x)
    · exact congrArg Sum.inl (satMatchReal_involutive hw a)
    · rfl
  let μ : Matching (VActiveDeg2k φ k) := ⟨⟨f, f, hfinvol, hfinvol⟩, hfinvol⟩
  rw [weakConvergesFromEmpty_iff_exists_active_stable (activeDeg2kProfile φ hk)]
  refine ⟨μ, ?_, ?_, ?_⟩
  · -- Every matched edge of `μ` is `k`-active.
    rintro (a | x) hne
    · have hadj : activeRealAdj φ a (satMatchReal φ β w a) :=
        (satMatchReal_adj_or_eq hw a).resolve_left (fun h => hne (congrArg Sum.inl h))
      refine ⟨.inl a, .inl (satMatchReal φ β w a), rfl, hadj, ?_, ?_⟩
      · have hle := activeRealRank_le_k_add_one hk hadj
        have hdeg := (activeDeg2kProfile φ hk).rank_self (.inl a)
        rw [activeDeg2kProfile_rank, (activeDeg2kRank_self φ k).1 a] at hdeg
        change activeRealRank φ k a (satMatchReal φ β w a) + k ≤ _
        omega
      · have hle := activeRealRank_le_k_add_one hk (activeRealAdj_symm hadj)
        have hdeg := (activeDeg2kProfile φ hk).rank_self (.inl (satMatchReal φ β w a))
        rw [activeDeg2kProfile_rank, (activeDeg2kRank_self φ k).1] at hdeg
        change activeRealRank φ k (satMatchReal φ β w a) a + k ≤ _
        omega
    · exact absurd rfl hne
  · -- `IsAcceptable`: every vertex is fixed or matched to a neighbor.
    rintro (a | x)
    · rcases satMatchReal_adj_or_eq hw a with hfix | hadj
      · exact Or.inl (congrArg Sum.inl hfix)
      · exact Or.inr hadj
    · exact Or.inl rfl
  · -- No `k`-blocking pair.
    rintro (a | ⟨ha, ra⟩) (b | ⟨hb, rb⟩) ⟨hadj, hne, h1, h2⟩
    · exact satMatchReal_no_block hk hw a b hadj
        (fun h => hne (congrArg Sum.inl h)) h1 h2
    · change a = hb at hadj; subst hadj
      change activeDeg2kRank φ k (.inr ⟨a, rb⟩) (.inl a) + k ≤
        activeDeg2kRank φ k (.inr ⟨a, rb⟩) (.inr ⟨a, rb⟩) at h2
      simp only [activeDeg2kRank, ↓reduceIte] at h2; omega
    · change b = ha at hadj; subst hadj
      change activeDeg2kRank φ k (.inr ⟨b, ra⟩) (.inl b) + k ≤
        activeDeg2kRank φ k (.inr ⟨b, ra⟩) (.inr ⟨b, ra⟩) at h1
      simp only [activeDeg2kRank, ↓reduceIte] at h1; omega
    · cases hadj

/-- **Main reduction equivalence (`k ≥ 2`)**: the leaf-padded, triangle-free, 3-colourable,
max-degree-`2k` instance `(activeDeg2kGraph φ k, activeDeg2kProfile φ hk)` weakly `k`-converges
from `emptyMatching` if and only if `φ` is satisfiable. For each fixed `k ≥ 2` (or unary `k`),
this yields NP-completeness alongside external facts (i)–(iii) in the module header. -/
theorem weakConvergesFromEmpty_activeDeg2k_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k ↔
      φ.Satisfiable :=
  ⟨weakConvergesFromEmpty_activeDeg2k_imp_sat φ hk,
    sat_imp_weakConvergesFromEmpty_activeDeg2k φ hk⟩

/-- **Packed main theorem (`k ≥ 2`)**: for every `k ≥ 2` and every 3-CNF `φ`, the explicit instance
`(activeDeg2kGraph φ k, activeDeg2kProfile φ hk)` simultaneously has maximum degree `≤ 2k`,
vertex count `≤ 82 * k * φ.clauses.length` (linear in `m` for each fixed `k ≥ 2`), no triangle,
an explicit proper 3-colouring, and satisfies `WeakConvergesFromEmpty ↔ φ.Satisfiable`. -/
theorem weakConvergesFromEmpty_activeDeg2k_packed (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∀ u : VActiveDeg2k φ k, (activeDeg2kGraph φ k).degree u ≤ 2 * k) ∧
    Fintype.card (VActiveDeg2k φ k) ≤ 82 * k * φ.clauses.length ∧
    (∀ a b c : VActiveDeg2k φ k,
      ¬ ((activeDeg2kGraph φ k).Adj a b ∧ (activeDeg2kGraph φ k).Adj b c ∧
        (activeDeg2kGraph φ k).Adj c a)) ∧
    (∀ u v : VActiveDeg2k φ k, (activeDeg2kGraph φ k).Adj u v →
      activeDeg2kColor u ≠ activeDeg2kColor v) ∧
    (WeakConvergesFromEmpty (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k ↔
      φ.Satisfiable) :=
  ⟨activeDeg2kGraph_degree_le φ hk,
    card_VActiveDeg2k_le φ k hk,
    activeDeg2kGraph_triangle_free φ k,
    activeDeg2kGraph_three_colorable φ k,
    weakConvergesFromEmpty_activeDeg2k_iff φ hk⟩

/-- **Degree-4 specialization (`k = 2`)**: triangle-free, 3-colourable, max-degree-4 reduction
for `WeakConvergesFromEmpty` at `k = 2`. -/
theorem weakConvergesFromEmpty_activeDeg4_iff (φ : Formula) :
    WeakConvergesFromEmpty (activeDeg2kGraph φ 2) (activeDeg2kProfile φ (by omega)).rank 2 ↔
      φ.Satisfiable :=
  weakConvergesFromEmpty_activeDeg2k_iff φ (by omega)

end ActiveDeg2kReduction

end Roommates.Convergence.WeakProfileDeg2k
