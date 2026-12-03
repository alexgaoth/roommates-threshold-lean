import Convergence.Defs
import Convergence.StrongChar
import Convergence.BipartiteWeak
import Convergence.NonMonotone
import RoommatesGraph.CompleteLower
import Mathlib.Tactic.FinCases

/-!
# Exact Weak Convergence Thresholds on Complete Graphs and Cycles (Item 3)

We define the weak convergence graph bounds and thresholds (`WeakConvBound`, `WeakEmptyConvBound`,
`weakConvergenceThreshold`, `weakEmptyConvergenceThreshold`) and prove their exact values on:
1. **Odd cycles `C_{2m+1}` (`m ≥ 1`)**: all four thresholds (`weakEmpty`, `weak`, `strongEmpty`,
   `strong`) equal `2`.
2. **Even cycles `C_{2m}` (`m ≥ 2`)**: `weakEmpty` and `weak` equal `1` (by `BipartiteWeak`),
   while `strongEmpty` and `strong` equal `2` (by `StrongChar`).
3. **Complete graphs `K_N` (all `N ≥ 1`)**:
   `weakEmptyConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2` and
   `weakConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2`
   (matching `strongConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2`).

## Remarks on definition and prior work
- **Threshold definition (`Nat.find`) and non-monotonicity**: `weakConvergenceThreshold` and
  `weakEmptyConvergenceThreshold` are defined via `Nat.find` as the *least* `k ≥ 1` for which
  `WeakConvBound G k` (resp. `WeakEmptyConvBound G k`) holds. Because weak `k`-convergence is
  not monotone in `k` (Theorem 4 in `Convergence/NonMonotone.lean`), "for each `k` above the
  threshold" does not follow for a general graph `G`. On `K_N` and on cycles `C_n`, it does hold
  above the threshold because `StrongConvBound` holds from that value on (and on even cycles,
  `WeakConvBound` holds at `k = 1` by `BipartiteWeak` and `StrongConvBound` holds for all `k ≥ 2`).
- **Prior work separation**: `weakConvergenceThreshold_top` for `N ≥ 5` and the cycle threshold
  values are short corollaries of Fanelli & Moscardelli (ECAI 2025, Theorems 1 and 2), Roth &
  Vande Vate (1990), and the classical odd-cycle 1-instability example (and `N ≤ 6` follows from
  `RoommatesGraph/CompleteLower.lean` and FM25). What has no earlier result found is
  `weakEmptyConvergenceThreshold_top` (`weakEmptyConvergenceThreshold K_N = (N + 1) / 2`) and the
  strict separation `graphThreshold K_N < weakEmptyConvergenceThreshold K_N` for every `N ≥ 7`
  (contrasting with `k = 1`, where Diamantoudi, Miyagawa & Xue, *Games Econ. Behav.* 2004, show
  that existence of a 1-stable matching always gives a path to stability, so no such gap exists).
-/

namespace Roommates.Convergence.WeakThresholds

open Roommates.Convergence
open Roommates.Convergence.StrongChar
open Roommates.Convergence.BipartiteWeak

section ThresholdDefs

variable {α : Type*} [Fintype α] [DecidableEq α]

def WeakConvBound (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ p : GraphProfile G, WeakConverges G p.rank k

def WeakEmptyConvBound (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ p : GraphProfile G, WeakConvergesFromEmpty G p.rank k

theorem exists_weakConvBound (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ k : ℕ, 1 ≤ k ∧ WeakConvBound G k := by
  obtain ⟨k, hk, hstrong⟩ := exists_strongConvBound G
  exact ⟨k, hk, fun p => (hstrong p).toWeak⟩

theorem exists_weakEmptyConvBound (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ k : ℕ, 1 ≤ k ∧ WeakEmptyConvBound G k := by
  obtain ⟨k, hk, hweak⟩ := exists_weakConvBound G
  exact ⟨k, hk, fun p => (hweak p).toFromEmpty⟩

noncomputable def weakConvergenceThreshold (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  open Classical in Nat.find (exists_weakConvBound G)

noncomputable def weakEmptyConvergenceThreshold (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  open Classical in Nat.find (exists_weakEmptyConvBound G)

theorem weakEmptyConvergenceThreshold_le_weak (G : SimpleGraph α) [DecidableRel G.Adj] :
    weakEmptyConvergenceThreshold G ≤ weakConvergenceThreshold G := by
  classical
  have hspec := Nat.find_spec (exists_weakConvBound G)
  exact Nat.find_min' (exists_weakEmptyConvBound G) ⟨hspec.1, fun p => (hspec.2 p).toFromEmpty⟩

theorem weakConvergenceThreshold_le_strong (G : SimpleGraph α) [DecidableRel G.Adj] :
    weakConvergenceThreshold G ≤ strongConvergenceThreshold G := by
  classical
  have hspec := Nat.find_spec (exists_strongConvBound G)
  exact Nat.find_min' (exists_weakConvBound G) ⟨hspec.1, fun p => (hspec.2 p).toWeak⟩

/-- Universal invariant from `emptyMatching`: every matched edge of any matching `k`-reachable from
`emptyMatching` is active (`rank u v + k ≤ deg u + 1 ∧ rank v u + k ≤ deg v + 1`). -/
theorem reachable_from_empty_active {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {k : ℕ} {μ : Matching α} (hreach : KReachable G p.rank k (emptyMatching α) μ) :
    ∀ x : α, μ.val x = x ∨
      (G.Adj x (μ.val x) ∧
       p.rank x (μ.val x) + k ≤ G.degree x + 1 ∧
       p.rank (μ.val x) x + k ≤ G.degree (μ.val x) + 1) := by
  induction hreach with
  | refl =>
    intro x; left; rfl
  | @tail μ₁ μ₂ _ hstep ih =>
    rcases hstep with ⟨hacc, i, j, ⟨hadj, hneq, hri, hrj⟩, rfl⟩
    have hrank_le : ∀ z, p.rank z (μ₁.val z) ≤ G.degree z + 1 := fun z => by
      rcases hacc z with hfix | hdz
      · rw [hfix, p.rank_self]
      · have := p.rank_le z (μ₁.val z) hdz; omega
    have hact_ij : p.rank i j + k ≤ G.degree i + 1 := le_trans hri (hrank_le i)
    have hact_ji : p.rank j i + k ≤ G.degree j + 1 := le_trans hrj (hrank_le j)
    intro x
    by_cases hxi : x = i
    · subst hxi; right
      rw [blockingMove_apply_left]; exact ⟨hadj, hact_ij, hact_ji⟩
    by_cases hxj : x = j
    · subst hxj; right
      rw [blockingMove_apply_right]; exact ⟨hadj.symm, hact_ji, hact_ij⟩
    by_cases hxp : x = μ₁.val i ∨ x = μ₁.val j
    · left; simp [blockingMove, blockingMoveFun, hxi, hxj, hxp]
    · push_neg at hxp
      rw [blockingMove_apply_other μ₁ (G.ne_of_adj hadj) hneq hxi hxj hxp.1 hxp.2]
      exact ih x

end ThresholdDefs

section Cycles

/-- The cycle graph `C_n` on `Fin n` (`n ≥ 3`): `i` and `j` are adjacent iff `j = i + 1` or
`i = j + 1` modulo `n`. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance (n : ℕ) : DecidableRel (cycleGraph n).Adj := fun i j => by
  unfold cycleGraph; infer_instance

private theorem cycleGraph_degree {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).degree i = 2 := by
  let nxt : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let prv : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hne_np : nxt ≠ prv := by
    intro h
    have hv := congrArg Fin.val h; dsimp [nxt, prv] at hv
    have hi := i.isLt
    have h1 : (i.val + 1) % n = if i.val + 1 < n then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self]
    have h2 : (i.val + n - 1) % n = if i.val = 0 then n - 1 else i.val - 1 := by
      split_ifs with h0
      · rw [h0]; simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)]
      · have : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hv; split_ifs at hv <;> omega
  have hset : (cycleGraph n).neighborFinset i = {nxt, prv} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      cycleGraph, nxt, prv]
    have hi := i.isLt; have hj := j.isLt
    constructor
    · rintro ⟨hij, h1 | h2⟩
      · left; exact Fin.ext h1.symm
      · right; apply Fin.ext; dsimp
        by_cases hjlast : j.val + 1 = n
        · rw [hjlast, Nat.mod_self] at h2
          rw [← h2]; simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          have : i.val + n - 1 = j.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · rintro (rfl | rfl)
      · refine ⟨?_, Or.inl rfl⟩
        intro h; have hv := congrArg Fin.val h; dsimp at hv
        by_cases hil : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hil] at hv; omega
        · have : i.val + 1 = n := by omega
          rw [this, Nat.mod_self] at hv; omega
      · refine ⟨?_, Or.inr ?_⟩
        · intro h; have hv := congrArg Fin.val h; dsimp at hv
          by_cases h0 : i.val = 0
          · rw [h0] at hv; simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)] at hv; omega
          · have : i.val + n - 1 = (i.val - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · dsimp
          by_cases h0 : i.val = 0
          · rw [h0]; simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)]
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          · have hsub : (i.val + n - 1) % n = i.val - 1 := by
              have : i.val + n - 1 = (i.val - 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub]
            have : i.val - 1 + 1 = i.val := by omega
            rw [this, Nat.mod_eq_of_lt hi]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_pair hne_np]

/-- Cyclic strict profile on `C_n` (`n ≥ 3`): every vertex `i` ranks `i + 1 (mod n)` first (rank 1)
and `i - 1 (mod n)` second (rank 2). -/
def cycleProfile {n : ℕ} (hn : 3 ≤ n) : GraphProfile (cycleGraph n) where
  rank i j :=
    if (i.val + 1) % n = j.val then 1
    else if (j.val + 1) % n = i.val then 2
    else 3
  rank_pos i j _ := by split_ifs <;> omega
  rank_le i j h := by
    rw [cycleGraph_degree hn]
    rcases h with ⟨_, h1 | h2⟩
    · simp [h1]
    · split_ifs <;> omega
  rank_inj i j1 j2 h1 h2 heq := by
    rcases h1 with ⟨hne1, h1a | h1b⟩ <;> rcases h2 with ⟨hne2, h2a | h2b⟩
    · exact Fin.ext (h1a.symm.trans h2a)
    · exfalso
      have h1not : (i.val + 1) % n ≠ j2.val := by
        intro hc
        have hi := i.isLt; have hj2 := j2.isLt
        have ha : (i.val + 1) % n = if i.val + 1 < n then i.val + 1 else 0 := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have : i.val + 1 = n := by omega
            rw [this, Nat.mod_self]
        have hb : (j2.val + 1) % n = if j2.val + 1 < n then j2.val + 1 else 0 := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have : j2.val + 1 = n := by omega
            rw [this, Nat.mod_self]
        rw [ha] at hc; rw [hb] at h2b
        split_ifs at hc h2b <;> omega
      rw [if_pos h1a, if_neg h1not, if_pos h2b] at heq
      omega
    · exfalso
      have h2not : (i.val + 1) % n ≠ j1.val := by
        intro hc
        have hi := i.isLt; have hj1 := j1.isLt
        have ha : (i.val + 1) % n = if i.val + 1 < n then i.val + 1 else 0 := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have : i.val + 1 = n := by omega
            rw [this, Nat.mod_self]
        have hb : (j1.val + 1) % n = if j1.val + 1 < n then j1.val + 1 else 0 := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have : j1.val + 1 = n := by omega
            rw [this, Nat.mod_self]
        rw [ha] at hc; rw [hb] at h1b
        split_ifs at hc h1b <;> omega
      rw [if_neg h2not, if_pos h1b, if_pos h2a] at heq
      omega
    · apply Fin.ext
      have hj1 := j1.isLt; have hj2 := j2.isLt
      have ha : (j1.val + 1) % n = if j1.val + 1 < n then j1.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : j1.val + 1 = n := by omega
          rw [this, Nat.mod_self]
      have hb : (j2.val + 1) % n = if j2.val + 1 < n then j2.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : j2.val + 1 = n := by omega
          rw [this, Nat.mod_self]
      rw [ha] at h1b; rw [hb] at h2b
      split_ifs at h1b h2b <;> omega
  rank_self i := by
    rw [cycleGraph_degree hn]
    have hi := i.isLt
    have hne : (i.val + 1) % n ≠ i.val := by
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self]; omega
    simp [hne]

/-- On every odd cycle `C_{2m+1}` (`m ≥ 1`), `cycleProfile` has NO `1`-stable matching! -/
theorem oddCycle_no_one_stable {m : ℕ} (hm : 1 ≤ m) :
    ∀ μ : Matching (Fin (2 * m + 1)),
      ¬ IsKStable (cycleGraph (2 * m + 1)) (cycleProfile (by omega)).rank 1 μ := by
  intro μ ⟨hacc, hnoblock⟩
  have hn : 3 ≤ 2 * m + 1 := by omega
  -- Every acceptable matching on an odd number of vertices has a fixed point (single agent)
  have hsingle : ∃ x : Fin (2 * m + 1), μ.val x = x := by
    by_contra hnone
    push_neg at hnone
    -- Partition `Fin (2*m+1)` into unordered pairs `{x, μ x}` → cardinality must be even!
    let S : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun x => x.val < (μ.val x).val)
    let T : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun x => (μ.val x).val < x.val)
    have hdisj : Disjoint S T := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hunion : S ∪ T = Finset.univ := by
      ext x
      simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hne : μ.val x ≠ x := hnone x
      have hv : (μ.val x).val ≠ x.val := fun h => hne (Fin.ext h)
      omega
    have hcard_eq : S.card = T.card := by
      refine Finset.card_bij (fun x _ => μ.val x) (fun x hx => ?_) (fun x _ y _ h => μ.1.injective h)
        (fun y hy => ⟨μ.val y, ?_, μ.2 y⟩)
      · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rwa [μ.2]
      · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rwa [μ.2]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_eq] at hsum
    omega
  obtain ⟨x, hx⟩ := hsingle
  -- Let `p` be the predecessor of `x` (`(p + 1) % n = x`): `p` ranks `x` first (rank 1),
  -- `p` is NOT matched to `x` (since `μ x = x`), and `x` is single (rank 3 > 2 = rank x p),
  -- so `{p, x}` is a `1`-blocking pair!
  let n := 2 * m + 1
  let p : Fin n := ⟨(x.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hpx_mod : (p.val + 1) % n = x.val := by
    dsimp [p]
    have hxlt := x.isLt
    by_cases h0 : x.val = 0
    · rw [h0]; simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    · have hsub : (x.val + n - 1) % n = x.val - 1 := by
        have : x.val + n - 1 = (x.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have : x.val - 1 + 1 = x.val := by omega
      rw [this, Nat.mod_eq_of_lt hxlt]
  have hp_ne_x : p ≠ x := by
    intro h; rw [h] at hpx_mod
    have hxlt := x.isLt
    by_cases hlt : x.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hpx_mod; omega
    · have : x.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hpx_mod; omega
  have hadj : (cycleGraph n).Adj p x := ⟨hp_ne_x, Or.inl hpx_mod⟩
  have hmp_ne_x : μ.val p ≠ x := fun h => by
    have := congrArg μ.val h; rw [μ.2, hx] at this; exact hp_ne_x this
  have hrp_x : (cycleProfile hn).rank p x = 1 := by
    change (if (p.val + 1) % n = x.val then 1 else _) = 1
    rw [if_pos hpx_mod]
  have hrp_cur : 2 ≤ (cycleProfile hn).rank p (μ.val p) := by
    rcases hacc p with hfix | hadjp
    · rw [hfix, (cycleProfile hn).rank_self, cycleGraph_degree hn]; omega
    · have hpos := (cycleProfile hn).rank_pos p (μ.val p) hadjp
      have hne1 : (cycleProfile hn).rank p (μ.val p) ≠ 1 := fun h1 =>
        hmp_ne_x ((cycleProfile hn).rank_inj p (μ.val p) x hadjp hadj (h1.trans hrp_x.symm))
      omega
  have hrx_p : (cycleProfile hn).rank x p ≤ 2 := by
    have := (cycleProfile hn).rank_le x p hadj.symm
    rw [cycleGraph_degree hn] at this; exact this
  have hrx_cur : (cycleProfile hn).rank x (μ.val x) = 3 := by
    rw [hx, (cycleProfile hn).rank_self, cycleGraph_degree hn]
  exact hnoblock p x ⟨hadj, hmp_ne_x, by omega, by omega⟩

/-- On every cycle `C_n` (`n ≥ 3`), `StrongConvBound (cycleGraph n) 2` holds (all degrees `2 < 4`). -/
theorem cycle_strongConvBound_two {n : ℕ} (hn : 3 ≤ n) :
    StrongConvBound (cycleGraph n) 2 := by
  rw [StrongConvBound, strongConvBound_iff_highDeg_acyclic (cycleGraph n) (by omega)]
  intro v _ _
  have hdeg : (cycleGraph n).degree v.1 = 2 := cycleGraph_degree hn v.1
  have hv : 2 * 2 ≤ (cycleGraph n).degree v.1 := v.2
  omega

/-- **Exact convergence thresholds on every odd cycle `C_{2m+1}` (`m ≥ 1`):**
all four thresholds (`weakEmpty`, `weak`, `strongEmpty`, `strong`) equal `2`. -/
theorem oddCycle_all_thresholds_eq_two {m : ℕ} (hm : 1 ≤ m) :
    weakEmptyConvergenceThreshold (cycleGraph (2 * m + 1)) = 2 ∧
    weakConvergenceThreshold (cycleGraph (2 * m + 1)) = 2 ∧
    strongEmptyConvergenceThreshold (cycleGraph (2 * m + 1)) = 2 ∧
    strongConvergenceThreshold (cycleGraph (2 * m + 1)) = 2 := by
  classical
  have hst_le : strongConvergenceThreshold (cycleGraph (2 * m + 1)) ≤ 2 :=
    Nat.find_min' (exists_strongConvBound (cycleGraph (2 * m + 1)))
      ⟨by omega, cycle_strongConvBound_two (by omega)⟩
  have hwe_ge : 2 ≤ weakEmptyConvergenceThreshold (cycleGraph (2 * m + 1)) := by
    have hspec := Nat.find_spec (exists_weakEmptyConvBound (cycleGraph (2 * m + 1)))
    have hge1 : 1 ≤ weakEmptyConvergenceThreshold (cycleGraph (2 * m + 1)) := hspec.1
    by_contra hlt
    have hk1 : weakEmptyConvergenceThreshold (cycleGraph (2 * m + 1)) = 1 := by omega
    have hb1 : WeakEmptyConvBound (cycleGraph (2 * m + 1)) 1 := by
      have h2 := hspec.2
      change WeakEmptyConvBound (cycleGraph (2 * m + 1))
        (weakEmptyConvergenceThreshold (cycleGraph (2 * m + 1))) at h2
      rwa [hk1] at h2
    obtain ⟨μ, _, hstab⟩ := hb1 (cycleProfile (by omega))
    exact oddCycle_no_one_stable hm μ hstab
  have h1 := weakEmptyConvergenceThreshold_le_weak (cycleGraph (2 * m + 1))
  have h2 := weakConvergenceThreshold_le_strong (cycleGraph (2 * m + 1))
  have h3 := strongEmptyConvergenceThreshold_eq_strongConvergenceThreshold (cycleGraph (2 * m + 1))
  omega

/-- **Exact convergence thresholds on every even cycle `C_{2m}` (`m ≥ 2`):**
`weakEmpty = weak = 1` (by generalized Roth–Vande Vate on bipartite graphs), while
`strongEmpty = strong = 2`. -/
theorem evenCycle_all_thresholds {m : ℕ} (hm : 2 ≤ m) :
    weakEmptyConvergenceThreshold (cycleGraph (2 * m)) = 1 ∧
    weakConvergenceThreshold (cycleGraph (2 * m)) = 1 ∧
    strongEmptyConvergenceThreshold (cycleGraph (2 * m)) = 2 ∧
    strongConvergenceThreshold (cycleGraph (2 * m)) = 2 := by
  classical
  have hcol : ∀ u v : Fin (2 * m), (cycleGraph (2 * m)).Adj u v →
      (u.val % 2 == 0) ≠ (v.val % 2 == 0) := by
    rintro u v ⟨_, h1 | h2⟩
    · have hu := u.isLt
      by_cases hlt : u.val + 1 < 2 * m
      · rw [Nat.mod_eq_of_lt hlt] at h1; rw [← h1]; simp; omega
      · have : u.val + 1 = 2 * m := by omega
        rw [this, Nat.mod_self] at h1; rw [← h1]; simp; omega
    · have hv := v.isLt
      by_cases hlt : v.val + 1 < 2 * m
      · rw [Nat.mod_eq_of_lt hlt] at h2; rw [← h2]; simp; omega
      · have : v.val + 1 = 2 * m := by omega
        rw [this, Nat.mod_self] at h2; rw [← h2]; simp; omega
  have hweak1 : WeakConvBound (cycleGraph (2 * m)) 1 := fun p =>
    weakConverges_of_two_coloring (cycleGraph (2 * m)) p.rank le_rfl (fun v => v.val % 2 == 0) hcol
  have hw_le : weakConvergenceThreshold (cycleGraph (2 * m)) ≤ 1 :=
    Nat.find_min' (exists_weakConvBound (cycleGraph (2 * m))) ⟨le_rfl, hweak1⟩
  have hw_ge : 1 ≤ weakConvergenceThreshold (cycleGraph (2 * m)) :=
    (Nat.find_spec (exists_weakConvBound (cycleGraph (2 * m)))).1
  have hwe_ge : 1 ≤ weakEmptyConvergenceThreshold (cycleGraph (2 * m)) :=
    (Nat.find_spec (exists_weakEmptyConvBound (cycleGraph (2 * m)))).1
  have hwe_le := weakEmptyConvergenceThreshold_le_weak (cycleGraph (2 * m))
  have hst_le : strongConvergenceThreshold (cycleGraph (2 * m)) ≤ 2 :=
    Nat.find_min' (exists_strongConvBound (cycleGraph (2 * m)))
      ⟨by omega, cycle_strongConvBound_two (by omega)⟩
  have hst_ge : 2 ≤ strongConvergenceThreshold (cycleGraph (2 * m)) := by
    by_contra hlt
    have hspec := Nat.find_spec (exists_strongConvBound (cycleGraph (2 * m)))
    have hge1 : 1 ≤ strongConvergenceThreshold (cycleGraph (2 * m)) := hspec.1
    have hk1 : strongConvergenceThreshold (cycleGraph (2 * m)) = 1 := by omega
    have hacyc : (cycleGraph (2 * m)).IsAcyclic :=
      (strongConvergenceThreshold_eq_one_iff_isAcyclic (cycleGraph (2 * m))).mp hk1
    let v : Fin (2 * m) → Fin (2 * m) := id
    have hv_adj : ∀ i : Fin (2 * m), (cycleGraph (2 * m)).Adj (v i)
        (v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) := fun i => by
      refine ⟨?_, Or.inl rfl⟩
      intro heq
      have hv := congrArg Fin.val heq; dsimp [v] at hv
      have hi := i.isLt
      by_cases hlt : i.val + 1 < 2 * m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.val + 1 = 2 * m := by omega
        rw [this, Nat.mod_self] at hv; omega
    exact not_isAcyclic_of_fin_cycle (by omega) v Function.injective_id hv_adj hacyc
  have hse := strongEmptyConvergenceThreshold_eq_strongConvergenceThreshold (cycleGraph (2 * m))
  omega

end Cycles

section CompleteGraphs

open Roommates.Convergence.NonMonotone

/-- Universal threshold lower bound: existence threshold `graphThreshold G` is at most
`weakEmptyConvergenceThreshold G`. -/
theorem graphThreshold_le_weakEmptyConvergenceThreshold {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    graphThreshold G ≤ weakEmptyConvergenceThreshold G := by
  classical
  have hspec := Nat.find_spec (exists_weakEmptyConvBound G)
  exact graphThreshold_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hspec.1) (fun p => (hspec.2 p).toExistsStable)

private theorem deg_top_fin {N : ℕ} (i : Fin N) : (⊤ : SimpleGraph (Fin N)).degree i = N - 1 := by
  have hset : (⊤ : SimpleGraph (Fin N)).neighborFinset i = Finset.univ.erase i := by
    ext j; simp [SimpleGraph.mem_neighborFinset, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Universal helper: if `p` on `K_N` (`N ≥ 3`) has no cross-blocking pairs between `{0,1,2}` and
`{3..N-1}` at threshold `k`, and on `{0,1,2}` satisfies `r 0 1 = 1, r 1 2 = 1, r 2 0 = 1` and
`r 0 2 = k + 1, r 1 0 = k + 1, r 2 1 = k + 1` with `2 * k + 1 ≤ N`, then
`¬ WeakConvergesFromEmpty ⊤ p.rank k`. -/
private theorem not_weakConvergesFromEmpty_of_tri_trap {N k : ℕ} (hN : 3 ≤ N) (h2k : 2 * k + 1 ≤ N)
    (p : GraphProfile (⊤ : SimpleGraph (Fin N)))
    (h01 : p.rank ⟨0, by omega⟩ ⟨1, by omega⟩ = 1)
    (h12 : p.rank ⟨1, by omega⟩ ⟨2, by omega⟩ = 1)
    (h20 : p.rank ⟨2, by omega⟩ ⟨0, by omega⟩ = 1)
    (h02 : p.rank ⟨0, by omega⟩ ⟨2, by omega⟩ = k + 1)
    (h10 : p.rank ⟨1, by omega⟩ ⟨0, by omega⟩ = k + 1)
    (h21 : p.rank ⟨2, by omega⟩ ⟨1, by omega⟩ = k + 1)
    (hnocross : ∀ (μ : Matching (Fin N)) (i j : Fin N),
      i.val < 3 → 3 ≤ j.val → ¬ IsKBlockingPair (⊤ : SimpleGraph (Fin N)) p.rank k μ i j) :
    ¬ WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin N)) p.rank k := by
  let Trap : Matching (Fin N) → Prop := fun μ => ∀ x : Fin N, x.val < 3 → (μ.val x).val < 3
  have hpres : ∀ {μ μ' : Matching (Fin N)}, Trap μ →
      KBlockingStep (⊤ : SimpleGraph (Fin N)) p.rank k μ μ' → Trap μ' := by
    intro μ μ' hT ⟨_, i, j, hb, hμ'⟩
    subst hμ'
    have hsame : (i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val) := by
      by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
      · exact Or.inl ⟨hi, hj⟩
      · exact absurd hb (hnocross μ i j hi (by omega))
      · exact absurd ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩
          (hnocross μ j i hj (by omega))
      · exact Or.inr ⟨by omega, by omega⟩
    intro x hx
    change (blockingMoveFun μ i j x).val < 3
    rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · unfold blockingMoveFun
      split_ifs
      · exact hj
      · exact hi
      · exact hx
      · exact hT x hx
    · have hmi : 3 ≤ (μ.val i).val := by
        by_contra hlt; have := hT (μ.val i) (by omega); rw [μ.2] at this; omega
      have hmj : 3 ≤ (μ.val j).val := by
        by_contra hlt; have := hT (μ.val j) (by omega); rw [μ.2] at this; omega
      have hxi : x ≠ i := fun h => by subst h; omega
      have hxj : x ≠ j := fun h => by subst h; omega
      have hxmi : x ≠ μ.val i := fun h => by rw [h] at hx; omega
      have hxmj : x ≠ μ.val j := fun h => by rw [h] at hx; omega
      rw [blockingMoveFun, if_neg hxi, if_neg hxj,
        if_neg (by rintro (h | h); exact hxmi h; exact hxmj h)]
      exact hT x hx
  rintro ⟨μ', hreach, ⟨hacc', hnostab⟩⟩
  have hT' : Trap μ' := by
    clear hacc' hnostab
    induction hreach with
    | refl => exact fun x hx => hx
    | tail _ hstep ih => exact hpres ih hstep
  let v0 : Fin N := ⟨0, by omega⟩
  let v1 : Fin N := ⟨1, by omega⟩
  let v2 : Fin N := ⟨2, by omega⟩
  have hself : ∀ x : Fin N, p.rank x x = N := fun x => by
    rw [p.rank_self, deg_top_fin]; omega
  have h0_lt := hT' v0 (by simp [v0])
  have h1_lt := hT' v1 (by simp [v1])
  have h2_lt := hT' v2 (by simp [v2])
  have h0_cases : μ'.val v0 = v0 ∨ μ'.val v0 = v1 ∨ μ'.val v0 = v2 := by
    have : (μ'.val v0).val = 0 ∨ (μ'.val v0).val = 1 ∨ (μ'.val v0).val = 2 := by omega
    rcases this with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  rcases h0_cases with hm0 | hm0 | hm0
  · have h1_ne0 : μ'.val v1 ≠ v0 := fun h => by
      have := congrArg μ'.val h; rw [μ'.2, hm0] at this
      exact absurd (congrArg Fin.val this) (by simp [v0, v1])
    have h1_cases : μ'.val v1 = v1 ∨ μ'.val v1 = v2 := by
      have hne0 : (μ'.val v1).val ≠ 0 := fun h => h1_ne0 (Fin.ext h)
      have : (μ'.val v1).val = 1 ∨ (μ'.val v1).val = 2 := by omega
      rcases this with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    rcases h1_cases with hm1 | hm1
    · exact hnostab v0 v1 ⟨by simp [v0, v1, Fin.ext_iff], by rw [hm0]; simp [v0, v1, Fin.ext_iff],
        by rw [hm0, hself, h01]; omega, by rw [hm1, hself, h10]; omega⟩
    · have hm2 : μ'.val v2 = v1 := by rw [← hm1, μ'.2]
      exact hnostab v2 v0 ⟨by simp [v0, v2, Fin.ext_iff], by rw [hm2]; simp [v0, v1, Fin.ext_iff],
        by rw [hm2, h21, h20]; omega, by rw [hm0, hself, h02]; omega⟩
  · have hm1 : μ'.val v1 = v0 := by rw [← hm0, μ'.2]
    have hm2 : μ'.val v2 = v2 := by
      have h2_ne0 : (μ'.val v2).val ≠ 0 := fun h => by
        have h' : μ'.val v2 = v0 := Fin.ext h
        have := congrArg μ'.val h'; rw [μ'.2, hm0] at this
        exact absurd (congrArg Fin.val this) (by simp [v1, v2])
      have h2_ne1 : (μ'.val v2).val ≠ 1 := fun h => by
        have h' : μ'.val v2 = v1 := Fin.ext h
        have := congrArg μ'.val h'; rw [μ'.2, hm1] at this
        exact absurd (congrArg Fin.val this) (by simp [v0, v2])
      exact Fin.ext (show (μ'.val v2).val = v2.val by dsimp [v2] at h2_ne0 h2_ne1 h2_lt ⊢; omega)
    exact hnostab v1 v2 ⟨by simp [v1, v2, Fin.ext_iff], by rw [hm1]; simp [v0, v2, Fin.ext_iff],
      by rw [hm1, h10, h12]; omega, by rw [hm2, hself, h21]; omega⟩
  · have hm2 : μ'.val v2 = v0 := by rw [← hm0, μ'.2]
    have hm1 : μ'.val v1 = v1 := by
      have h1_ne0 : (μ'.val v1).val ≠ 0 := fun h => by
        have h' : μ'.val v1 = v0 := Fin.ext h
        have := congrArg μ'.val h'; rw [μ'.2, hm0] at this
        exact absurd (congrArg Fin.val this) (by simp [v1, v2])
      have h1_ne2 : (μ'.val v1).val ≠ 2 := fun h => by
        have h' : μ'.val v1 = v2 := Fin.ext h
        have := congrArg μ'.val h'; rw [μ'.2, hm2] at this
        exact absurd (congrArg Fin.val this) (by simp [v0, v1])
      exact Fin.ext (show (μ'.val v1).val = v1.val by dsimp [v1] at h1_ne0 h1_ne2 h1_lt ⊢; omega)
    exact hnostab v0 v1 ⟨by simp [v0, v1, Fin.ext_iff], by rw [hm0]; simp [v1, v2, Fin.ext_iff],
      by rw [hm0, h02, h01]; omega, by rw [hm1, hself, h10]; omega⟩

/-- Explicit `K_7` (`k = 3`) profile failing `WeakConvergesFromEmpty`:
* `0: 1 > 4 > 5 > 2 > 3 > 6`, `1: 2 > 3 > 5 > 0 > 4 > 6`, `2: 0 > 3 > 4 > 1 > 5 > 6`,
* `3: 4 > 5 > 6 > 0 > 1 > 2`, `4: 3 > 5 > 6 > 1 > 0 > 2`, `5: 3 > 4 > 6 > 2 > 0 > 1`, `6: 3 > 4 > 5 > 0 > 1 > 2`. -/
private def r7 : Fin 7 → Fin 7 → ℕ
  | ⟨0, _⟩, j => match j.val with | 0 => 7 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | _ => 6
  | ⟨1, _⟩, j => match j.val with | 0 => 4 | 1 => 7 | 2 => 1 | 3 => 2 | 4 => 5 | 5 => 3 | _ => 6
  | ⟨2, _⟩, j => match j.val with | 0 => 1 | 1 => 4 | 2 => 7 | 3 => 2 | 4 => 3 | 5 => 5 | _ => 6
  | ⟨3, _⟩, j => match j.val with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 1 | 5 => 2 | _ => 3
  | ⟨4, _⟩, j => match j.val with | 0 => 5 | 1 => 4 | 2 => 6 | 3 => 1 | 4 => 7 | 5 => 2 | _ => 3
  | ⟨5, _⟩, j => match j.val with | 0 => 5 | 1 => 6 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 7 | _ => 3
  | ⟨6, _⟩, j => match j.val with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 1 | 4 => 2 | 5 => 3 | _ => 7

private theorem r7_pos : ∀ i j : Fin 7, 1 ≤ r7 i j := by decide
private theorem r7_le : ∀ i j : Fin 7, i ≠ j → r7 i j ≤ 6 := by decide
private theorem r7_inj : ∀ i j1 j2 : Fin 7, i ≠ j1 → i ≠ j2 → r7 i j1 = r7 i j2 → j1 = j2 := by decide
private theorem r7_self : ∀ i : Fin 7, r7 i i = 7 := by decide
private theorem r7_le7 : ∀ a b : Fin 7, r7 a b ≤ 7 := by decide
private theorem r7_cross : ∀ i j : Fin 7, i.val < 3 → 3 ≤ j.val → 5 ≤ r7 i j ∨ 5 ≤ r7 j i := by decide

private def p7 : GraphProfile (⊤ : SimpleGraph (Fin 7)) where
  rank := r7
  rank_pos := fun i j _ => r7_pos i j
  rank_le := fun i j h => by rw [deg_top_fin]; exact r7_le i j h
  rank_inj := fun i j1 j2 h1 h2 heq => r7_inj i j1 j2 h1 h2 heq
  rank_self := fun i => by rw [deg_top_fin]; exact r7_self i

private theorem not_weakEmptyConvBound_top_seven :
    ¬ WeakEmptyConvBound (⊤ : SimpleGraph (Fin 7)) 3 := by
  intro hb
  refine not_weakConvergesFromEmpty_of_tri_trap (N := 7) (k := 3) (by omega) (by omega) p7
    rfl rfl rfl rfl rfl rfl (fun μ i j hi hj ⟨_, _, hri, hrj⟩ => ?_) (hb p7)
  have hc := r7_cross i j hi hj
  have h1 := r7_le7 i (μ.val i)
  have h2 := r7_le7 j (μ.val j)
  change r7 i j + 3 ≤ r7 i (μ.val i) at hri
  change r7 j i + 3 ≤ r7 j (μ.val j) at hrj
  omega

/-- Explicit universal `K_N` rank function for `N ≥ 9` and `k = (N - 1) / 2 ≥ 4`:
* For `i ∈ {0, 1, 2}`: `i+1 (mod 3)` gets rank `1`, `i-1 (mod 3)` gets rank `k + 1`, and
  `j ∈ {3, ..., N-1}` gets rank `j.val - 1` if `j.val ≤ k + 1` else `j.val`.
* For `j ∈ {3, ..., N-1}`: other `j' ∈ {3, ..., N-1}` get ranks `1 .. N - 4` in increasing order,
  and `{0, 1, 2}` get ranks `N - 3, N - 2, N - 1` (`r + k ≥ (N - 3) + 4 = N + 1 > N`!). -/
private def rTopTrap (N k : ℕ) (i j : Fin N) : ℕ :=
  if i = j then N
  else if i.val < 3 then
    if j.val = (i.val + 1) % 3 then 1
    else if j.val = (i.val + 2) % 3 then k + 1
    else if j.val ≤ k + 1 then j.val - 1
    else j.val
  else
    if j.val < 3 then N - 3 + j.val
    else if j.val < i.val then j.val - 2
    else j.val - 3

private def pTopTrap {N k : ℕ} (hN : 9 ≤ N) (hk : 4 ≤ k) (h2k : 2 * k + 1 ≤ N) :
    GraphProfile (⊤ : SimpleGraph (Fin N)) where
  rank := rTopTrap N k
  rank_pos i j hij := by
    unfold rTopTrap
    rw [if_neg hij]
    have hij' : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    split_ifs <;> omega
  rank_le i j hij := by
    rw [deg_top_fin]
    unfold rTopTrap
    rw [if_neg hij]
    have hj := j.isLt
    split_ifs <;> omega
  rank_inj i j1 j2 h1 h2 heq := by
    unfold rTopTrap at heq
    rw [if_neg h1, if_neg h2] at heq
    apply Fin.ext
    by_cases hi : i.val < 3
    · rw [if_pos hi, if_pos hi] at heq
      have hne1 : j1.val ≠ i.val := fun h => h1 (Fin.ext h.symm)
      have hne2 : j2.val ≠ i.val := fun h => h2 (Fin.ext h.symm)
      have hmod_ne : (i.val + 1) % 3 ≠ (i.val + 2) % 3 := by omega
      have hlt3_1 : j1.val < 3 → j1.val = (i.val + 1) % 3 ∨ j1.val = (i.val + 2) % 3 := by omega
      have hlt3_2 : j2.val < 3 → j2.val = (i.val + 1) % 3 ∨ j2.val = (i.val + 2) % 3 := by omega
      split_ifs at heq <;> omega
    · rw [if_neg hi, if_neg hi] at heq
      have hne1 : j1.val ≠ i.val := fun h => h1 (Fin.ext h.symm)
      have hne2 : j2.val ≠ i.val := fun h => h2 (Fin.ext h.symm)
      have hj1 := j1.isLt; have hj2 := j2.isLt
      split_ifs at heq <;> omega
  rank_self i := by
    rw [deg_top_fin]
    simp [rTopTrap]; omega

private theorem not_weakEmptyConvBound_top_ge_nine {N : ℕ} (hN : 9 ≤ N) :
    ¬ WeakEmptyConvBound (⊤ : SimpleGraph (Fin N)) ((N - 1) / 2) := by
  intro hb
  let k := (N - 1) / 2
  have hk : 4 ≤ k := by omega
  have h2k : 2 * k + 1 ≤ N := by omega
  let p := pTopTrap hN hk h2k
  refine not_weakConvergesFromEmpty_of_tri_trap (N := N) (k := k) (by omega) h2k p
    (by simp [p, pTopTrap, rTopTrap])
    (by simp [p, pTopTrap, rTopTrap])
    (by simp [p, pTopTrap, rTopTrap])
    (by simp [p, pTopTrap, rTopTrap])
    (by simp [p, pTopTrap, rTopTrap])
    (by simp [p, pTopTrap, rTopTrap])
    (fun μ i j hi hj ⟨_, _, _, hrj⟩ => ?_) (hb p)
  have hji_ne : j ≠ i := fun h => by subst h; omega
  have hrji : p.rank j i = N - 3 + i.val := by
    change rTopTrap N k j i = N - 3 + i.val
    unfold rTopTrap
    rw [if_neg hji_ne, if_neg (by omega), if_pos hi]
  have hrj_le : p.rank j (μ.val j) ≤ N := by
    by_cases hfix : μ.val j = j
    · rw [hfix, p.rank_self, deg_top_fin]; omega
    · have := p.rank_le j (μ.val j) (Ne.symm hfix)
      rw [deg_top_fin] at this; omega
  omega

/-- **Exact `WeakEmpty` threshold on every complete graph `K_N` (`N ≥ 1`):**
`weakEmptyConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = ⌈N / 2⌉ = (N + 1) / 2`. -/
theorem weakEmptyConvergenceThreshold_top {N : ℕ} (hN : 1 ≤ N) :
    weakEmptyConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2 := by
  classical
  have hgt := graphThreshold_top_eq hN
  have hst := strongConvergenceThreshold_top hN
  have hle1 := graphThreshold_le_weakEmptyConvergenceThreshold (⊤ : SimpleGraph (Fin N))
  have hle2 := weakEmptyConvergenceThreshold_le_weak (⊤ : SimpleGraph (Fin N))
  have hle3 := weakConvergenceThreshold_le_strong (⊤ : SimpleGraph (Fin N))
  by_cases h6 : N ≤ 6
  · rw [if_pos h6] at hgt; omega
  · rw [if_neg h6] at hgt
    have hnot : ¬ WeakEmptyConvBound (⊤ : SimpleGraph (Fin N)) ((N - 1) / 2) := by
      by_cases h7 : N = 7
      · subst h7; exact not_weakEmptyConvBound_top_seven
      · by_cases h8 : N = 8
        · subst h8
          intro hb
          obtain ⟨p, _, _, _, hnot3, _⟩ := exists_nonmonotone_weakConvergesFromEmpty
          exact hnot3 (hb p)
        · exact not_weakEmptyConvBound_top_ge_nine (by omega)
    have hspec := (Nat.find_spec (exists_weakEmptyConvBound (⊤ : SimpleGraph (Fin N)))).2
    have hne : weakEmptyConvergenceThreshold (⊤ : SimpleGraph (Fin N)) ≠ (N - 1) / 2 := fun heq =>
      hnot (heq ▸ hspec)
    omega

/-- **Exact `Weak` threshold on every complete graph `K_N` (`N ≥ 1`):**
`weakConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = ⌈N / 2⌉ = (N + 1) / 2`. -/
theorem weakConvergenceThreshold_top {N : ℕ} (hN : 1 ≤ N) :
    weakConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2 := by
  have h1 := weakEmptyConvergenceThreshold_top hN
  have h2 := weakEmptyConvergenceThreshold_le_weak (⊤ : SimpleGraph (Fin N))
  have h3 := weakConvergenceThreshold_le_strong (⊤ : SimpleGraph (Fin N))
  have h4 := strongConvergenceThreshold_top hN
  omega

/-- **Strict separation between existence and weak convergence from empty on every `K_N` (`N ≥ 7`):**
`graphThreshold K_N = (N - 1) / 2 < (N + 1) / 2 = weakEmptyConvergenceThreshold K_N`. -/
theorem graphThreshold_lt_weakEmptyConvergenceThreshold_top {N : ℕ} (hN : 7 ≤ N) :
    graphThreshold (⊤ : SimpleGraph (Fin N)) <
      weakEmptyConvergenceThreshold (⊤ : SimpleGraph (Fin N)) := by
  rw [graphThreshold_top_eq (by omega), if_neg (by omega),
    weakEmptyConvergenceThreshold_top (by omega)]
  omega

end CompleteGraphs

end Roommates.Convergence.WeakThresholds
