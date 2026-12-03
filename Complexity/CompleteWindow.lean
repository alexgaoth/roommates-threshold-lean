import Complexity.Inapprox

/-!
# Complete-List Last Window (`k = ⌊(N - 1)/2⌋ - t`) on `K_N`

This file studies the gap between the linear-threshold NP-completeness region `k = ⌊c * N⌋`
(`0 < c < 1 / 2`, `Complexity/Inapprox.lean`) and the Fanelli–Moscardelli always-YES threshold
`k = ⌊(N - 1) / 2⌋` for `N ≥ 7` (`RoommatesEven/Main.lean`).

## Main results

1. **Sublinear-gap arithmetic corollary on sparse odd `K_N` (`exists_isKStable_sublinear_window_iff`,
   `sublinear_window_gap`)**: This section is a short arithmetic corollary of public
   `Complexity/Inapprox.lean` (`inapprox_gap`, `exists_isKStable_inapproxProfile_iff_sat`, and
   `always_yes_at_half`), introducing no new gadget. For every fixed integer `d ≥ 2` and every
   3-SAT formula `φ` (`m = φ.clauses.length`), odd-clause parity padding (`padOddFormula φ`,
   `m' ∈ {m, m + 1}` odd) sets `T = (27 * m' - 1) / 2` and `g = (T^d - 2 * T) / 2`, reaching
   only the sparse odd market sizes `N = 2 * g + 27 * m' ∈ {T^d, T^d + 1}` (e.g., for `d = 2`:
   `N ∈ {169, 1601, 4489, ...}`). For these sizes `N`, we have `T^d ≤ N < (T + 1)^d`,
   `N ≤ (14 * (m + 1))^d + 1` (polynomial in `m` for fixed `d`), and `k = (N - 1) / 2 - T`:
   deciding `k`-stability on `inapproxProfile (padOddFormula φ) hg` is equivalent to `φ.Satisfiable`,
   with the same `(2` vs `(N - 1)/2 - T` vs `(N - 1)/2)` gap.
   (Fixed `t ≥ 1` at `k = ⌊(N - 1)/2⌋ - t` is NOT reached by this corollary and remains open.)
2. **Structural sufficient conditions on `K_N` (`exists_isKStable_of_mutualTopK_cover`,
   `exists_isKStable_of_bottomAvoid`)**: Elementary generalizations of existing threshold lemmas:
   * `exists_isKStable_of_mutualTopK_cover` matches the maximal-matching-in-`G_k` base case used
     in the November 2026 universal-threshold proofs (Levinstein, Zenodo `10.5281/zenodo.24519727`,
     Lemma 1; Heman10x-NGU, `PALOMAR-2026-11-27-000064`; Doooo4love, `PALOMAR-2026-11-28-000033`;
     Ying Chen, Zenodo `10.5281/zenodo.24593321`). Checking whether `G_k` has a matching leaving
     at most `2` vertices uncovered takes polynomial time via Edmonds' Blossom algorithm.
   * `exists_isKStable_of_bottomAvoid` generalizes `RoommatesEven/SmallCases.lean` (`stable_of_free`)
     and `formal-conjectures` PR `#8616` (`exists_isKStable_of_self_rank_le`): for a **given**
     maximal matching `μ₀` in `G_k` with uncovered set `W`, checking whether `W` admits a pairing
     avoiding bottom ranks `≥ 2 * k + 1` takes polynomial time (we do not claim a polynomial-time
     test for the existential question over all maximal `μ₀`).
3. **Limit of one proof method (`padBank_card_ge_two_mul`)**:
   Any nonempty pad-contained bank `Q ⊆ Fin N` (`k + 1 ≤ N`) equipped with a mate involution
   satisfying the three hypotheses `(hmate_rank, htop_in, hlow)` (every `x ∈ Q` ranks `mate x ∈ Q`
   at `1`, keeps all of `top_k(x)` inside `Q`, and has no non-mate mutual top-`k` pair inside `Q`)
   must satisfy `|Q| ≥ 2 * k`. This is a limit of the pad-bank proof method with these three
   hypotheses (leaving at most `N - 2 * k ≤ 2 * t + 2` vertices outside `Q` at
   `k = ⌊(N - 1)/2⌋ - t`), not a complexity lower bound on the `k-STABLE` problem itself.

External facts not formalized in Lean (needed to conclude NP-completeness / NP-hardness):
(i) 3-SAT is NP-complete (Cook 1971; Levin 1973; Karp 1972);
(ii) the reduction map `φ ↦ inapproxProfile (padOddFormula φ) (windowG_ge_two φ hd)` is
     computable in polynomial time for every fixed `d ≥ 2` (by inspection of the constructive
     preference lists and polynomial size bound `N ≤ (14 * (m + 1))^d + 1`);
(iii) `k-STABLE` on `K_N` belongs to NP (by inspection: checking `IsKStable` takes `O(N^2)` time).
-/

namespace Roommates.Complexity.CompleteWindow
open Roommates
open Roommates.Complexity.Inapprox
/-! ## Section 6: Arithmetic Corollary — Odd-Clause Parity Padding and Sublinear Window (`N ∈ {T^d, T^d + 1}`, `k = (N - 1)/2 - T`) -/

/-- A 1-clause satisfiable 3-SAT tautology `(x₀ ∨ ¬x₀ ∨ ¬x₀)`. -/
def tautologyFormula : Formula where
  numVars := 1
  clauses := [fun j => if j.val = 0 then (⟨0, by decide⟩, true) else (⟨0, by decide⟩, false)]

theorem tautologyFormula_satisfiable : tautologyFormula.Satisfiable := by
  refine ⟨fun _ => true, fun c => ?_⟩
  refine ⟨⟨0, by decide⟩, ?_⟩
  have hcl : tautologyFormula.clauses[c.val] =
      fun j : Fin 3 => if j.val = 0 then (⟨0, by decide⟩, true) else (⟨0, by decide⟩, false) := by
    simp [tautologyFormula]
  simp [hcl]

/-- Pad a 3-SAT formula `φ` to an equisatisfiable formula with an odd positive number of clauses:
if `φ` has `0` clauses, return `tautologyFormula`; if it has a positive even number of clauses,
duplicate its first clause; otherwise return `φ` unchanged. -/
def padOddFormula (φ : Formula) : Formula :=
  match φ.clauses with
  | [] => tautologyFormula
  | c₀ :: cs =>
    if (c₀ :: cs).length % 2 = 0 then
      { numVars := φ.numVars, clauses := c₀ :: c₀ :: cs }
    else
      φ

theorem padOddFormula_clauses_odd (φ : Formula) :
    (padOddFormula φ).clauses.length % 2 = 1 := by
  unfold padOddFormula
  cases h : φ.clauses with
  | nil => simp [tautologyFormula]
  | cons c₀ cs =>
    dsimp only
    by_cases he : (c₀ :: cs).length % 2 = 0
    · rw [if_pos he]; simp only [List.length_cons] at he ⊢; omega
    · rw [if_neg he, h]; omega

theorem padOddFormula_clauses_pos (φ : Formula) :
    1 ≤ (padOddFormula φ).clauses.length := by
  have := padOddFormula_clauses_odd φ; omega

theorem padOddFormula_clauses_le (φ : Formula) :
    (padOddFormula φ).clauses.length ≤ φ.clauses.length + 1 := by
  unfold padOddFormula
  cases h : φ.clauses with
  | nil => simp [tautologyFormula]
  | cons c₀ cs =>
    dsimp only
    by_cases he : (c₀ :: cs).length % 2 = 0
    · rw [if_pos he]; simp only [List.length_cons]; omega
    · rw [if_neg he, h]; omega

theorem padOddFormula_satisfiable_iff (φ : Formula) :
    (padOddFormula φ).Satisfiable ↔ φ.Satisfiable := by
  unfold padOddFormula
  cases h : φ.clauses with
  | nil =>
    constructor
    · intro _
      refine ⟨fun _ => true, fun c => ?_⟩
      have := c.isLt; simp [h] at this
    · intro _; exact tautologyFormula_satisfiable
  | cons c₀ cs =>
    by_cases he : (c₀ :: cs).length % 2 = 0
    · simp only [he, ↓reduceIte]
      constructor
      · rintro ⟨α, hα⟩
        refine ⟨α, fun c => ?_⟩
        have hc' : c.val + 1 < (c₀ :: c₀ :: cs).length := by
          have := c.isLt; simp [h] at this ⊢; omega
        obtain ⟨j, hj⟩ := hα ⟨c.val + 1, hc'⟩
        refine ⟨j, ?_⟩
        have hget : (c₀ :: c₀ :: cs)[c.val + 1]'hc' = φ.clauses[c.val]'c.isLt := by
          simp [h]
        simpa [hget] using hj
      · rintro ⟨α, hα⟩
        refine ⟨α, fun c => ?_⟩
        rcases c with ⟨idx, hidx⟩
        cases idx with
        | zero =>
          have h0 : 0 < φ.clauses.length := by simp [h]
          obtain ⟨j, hj⟩ := hα ⟨0, h0⟩
          refine ⟨j, ?_⟩
          have hget : φ.clauses[0]'h0 = c₀ := by simp [h]
          simpa [hget] using hj
        | succ k =>
          have hk : k < φ.clauses.length := by simp [h] at hidx ⊢; omega
          obtain ⟨j, hj⟩ := hα ⟨k, hk⟩
          refine ⟨j, ?_⟩
          have hget : (c₀ :: c₀ :: cs)[k + 1]'hidx = φ.clauses[k]'hk := by simp [h]
          simpa [hget] using hj
    · simp only [he, ↓reduceIte]

/-- Target integer `d`-th root `T = (27 * m' - 1) / 2` for `m' = (padOddFormula φ).clauses.length`. -/
def windowT (φ : Formula) : ℕ := (27 * (padOddFormula φ).clauses.length - 1) / 2

/-- Pad parameter `g = (T^d - 2 * T) / 2` placing `N = 2 * g + 27 * m'` in `{T^d, T^d + 1}`. -/
def windowG (φ : Formula) (d : ℕ) : ℕ := ((windowT φ) ^ d - 2 * windowT φ) / 2

theorem windowT_ge_13 (φ : Formula) : 13 ≤ windowT φ := by
  unfold windowT
  have := padOddFormula_clauses_pos φ
  omega

theorem two_mul_windowT_add_one (φ : Formula) :
    2 * windowT φ + 1 = 27 * (padOddFormula φ).clauses.length := by
  unfold windowT
  have hodd := padOddFormula_clauses_odd φ
  have hpos := padOddFormula_clauses_pos φ
  omega

private theorem pow_ge_sq {a d : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d) : a * a ≤ a ^ d := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
  clear hd
  induction r with
  | zero => simp [pow_two]
  | succ r ih =>
    rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ]
    calc a * a ≤ a ^ (r + 2) := ih
      _ = a ^ (r + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ a ^ (r + 2) * a := Nat.mul_le_mul_left _ ha

theorem windowG_ge_two (φ : Formula) {d : ℕ} (hd : 2 ≤ d) : 2 ≤ windowG φ d := by
  unfold windowG
  have hT : 13 ≤ windowT φ := windowT_ge_13 φ
  have hpow : windowT φ * windowT φ ≤ (windowT φ) ^ d := pow_ge_sq (by omega) hd
  have hsq : 2 * windowT φ + 4 ≤ windowT φ * windowT φ := by nlinarith
  omega

private theorem pow_succ_gt_add_one {a d : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d) :
    a ^ d + 1 < (a + 1) ^ d := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
  clear hd
  induction r with
  | zero =>
    simp only [Nat.zero_add, pow_two]
    nlinarith
  | succ r ih =>
    have h1 : a ^ (r + 1 + 2) = a ^ (r + 2) * a := by
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ]
    have h2 : (a + 1) ^ (r + 1 + 2) = (a + 1) ^ (r + 2) * (a + 1) := by
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ]
    have hpos : 1 ≤ a ^ (r + 2) := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-- Exact arithmetic of the sublinear window construction for every `d ≥ 2`:
* `T^d ≤ N < (T + 1)^d`, so `T = ⌊N^(1/d)⌋`;
* `(N - 1) / 2 - T = g`, so `k = g = ⌊(N - 1)/2⌋ - ⌊N^(1/d)⌋`;
* `N ≤ (14 * (m + 1))^d + 1` (polynomial in `m = φ.clauses.length` for fixed `d`). -/
theorem window_arith (φ : Formula) {d : ℕ} (hd : 2 ≤ d) :
    let φ' := padOddFormula φ
    let T := windowT φ
    let g := windowG φ d
    let N := 2 * g + 27 * φ'.clauses.length
    T ^ d ≤ N ∧ N < (T + 1) ^ d ∧ (N - 1) / 2 - T = g ∧
    7 ≤ N ∧ N ≤ (14 * (φ.clauses.length + 1)) ^ d + 1 := by
  intro φ' T g N
  have hT13 : 13 ≤ T := windowT_ge_13 φ
  have h2T : 2 * T + 1 = 27 * φ'.clauses.length := two_mul_windowT_add_one φ
  have hpow : T * T ≤ T ^ d := pow_ge_sq (by omega) hd
  have h2Tle : 2 * T + 4 ≤ T ^ d := by nlinarith
  have hgdef : g = (T ^ d - 2 * T) / 2 := rfl
  have hNdef : N = 2 * g + (2 * T + 1) := by dsimp only [N]; omega
  have hN_lo : T ^ d ≤ N := by rw [hNdef, hgdef]; omega
  have hN_hi1 : N ≤ T ^ d + 1 := by rw [hNdef, hgdef]; omega
  have hN_lt : N < (T + 1) ^ d := lt_of_le_of_lt hN_hi1 (pow_succ_gt_add_one (by omega) hd)
  have hhalf : (N - 1) / 2 - T = g := by rw [hNdef]; omega
  have h7 : 7 ≤ N := by rw [hNdef]; omega
  have hT_le : T ≤ 14 * (φ.clauses.length + 1) := by
    have hcl : φ'.clauses.length ≤ φ.clauses.length + 1 := padOddFormula_clauses_le φ
    omega
  have hN_poly : N ≤ (14 * (φ.clauses.length + 1)) ^ d + 1 :=
    le_trans hN_hi1 (Nat.add_le_add_right (Nat.pow_le_pow_left hT_le d) 1)
  exact ⟨hN_lo, hN_lt, hhalf, h7, hN_poly⟩

/-- **Sublinear-Window Arithmetic Corollary on sparse odd `K_N` (`N ∈ {T^d, T^d + 1}`, `∀ d ≥ 2`)**:
Direct arithmetic corollary of `Complexity.Inapprox.exists_isKStable_inapproxProfile_iff_sat`.
For every fixed integer `d ≥ 2` and every 3-SAT formula `φ`, `inapproxProfile (padOddFormula φ) hg`
is a complete strict preference profile on `N ∈ {T^d, T^d + 1}` (`N ≤ (14 * (m + 1))^d + 1`) agents
with `T = windowT φ` (`T^d ≤ N < (T + 1)^d`), and it admits a `((N - 1) / 2 - T)`-stable
matching if and only if `φ` is satisfiable. -/
theorem exists_isKStable_sublinear_window_iff (φ : Formula) {d : ℕ} (hd : 2 ≤ d) :
    let φ' := padOddFormula φ
    let T := windowT φ
    let g := windowG φ d
    let N := 2 * g + 27 * φ'.clauses.length
    let hg := windowG_ge_two φ hd
    (T ^ d ≤ N ∧ N < (T + 1) ^ d ∧ N ≤ (14 * (φ.clauses.length + 1)) ^ d + 1) ∧
    ((∃ μ : Matching (Fin N),
      IsKStable ⊤ (inapproxProfile φ' hg).partnerRank ((N - 1) / 2 - T) μ) ↔
      φ.Satisfiable) := by
  intro φ' T g N hg
  have ⟨hlo, hlt, hhalf, _, hpoly⟩ := window_arith φ hd
  refine ⟨⟨hlo, hlt, hpoly⟩, ?_⟩
  rw [hhalf]
  exact (exists_isKStable_inapproxProfile_iff_sat φ' hg hg le_rfl).trans
    (padOddFormula_satisfiable_iff φ)

/-- **Sublinear-Window Gap Corollary on sparse odd `K_N` (`N ∈ {T^d, T^d + 1}`)**:
Direct arithmetic corollary of `Complexity.Inapprox.inapprox_gap` and `always_yes_at_half`.
For every `d ≥ 2` and every 3-SAT formula `φ`, on the sparse odd size `N ∈ {T^d, T^d + 1}`
(`N ≤ (14 * (m + 1))^d + 1`, `T = windowT φ`):
* `φ` satisfiable `→` admits a `2`-stable matching (`K(I) ≤ 2`),
* `φ` unsatisfiable `→` admits no `((N - 1) / 2 - T)`-stable matching AND admits a
  `((N - 1) / 2)`-stable matching (pinning `K(I)` inside `[(N - 1) / 2 - T + 1, (N - 1) / 2]`). -/
theorem sublinear_window_gap (φ : Formula) {d : ℕ} (hd : 2 ≤ d) :
    let φ' := padOddFormula φ
    let T := windowT φ
    let g := windowG φ d
    let N := 2 * g + 27 * φ'.clauses.length
    let hg := windowG_ge_two φ hd
    let p := inapproxProfile φ' hg
    (φ.Satisfiable → ∃ μ : Matching (Fin N), IsKStable ⊤ p.partnerRank 2 μ) ∧
    (¬ φ.Satisfiable →
      (¬ ∃ μ : Matching (Fin N), IsKStable ⊤ p.partnerRank ((N - 1) / 2 - T) μ) ∧
      (∃ μ : Matching (Fin N), IsKStable ⊤ p.partnerRank ((N - 1) / 2) μ)) := by
  intro φ' T g N hg p
  have ⟨_, _, hhalf, h7, _⟩ := window_arith φ hd
  constructor
  · intro hsat
    exact (inapprox_gap φ' hg).1 ((padOddFormula_satisfiable_iff φ).mpr hsat)
  · intro hunsat
    refine ⟨?_, always_yes_at_half h7 p⟩
    rw [hhalf]
    intro h
    exact hunsat ((padOddFormula_satisfiable_iff φ).mp ((inapprox_gap φ' hg).2 h))

/-! ## Section 7: Structural Sufficient Conditions on `K_N` -/

/-- **Mutual-Top-`k` Matching-Cover Sufficiency**:
If a matching `μ₀` on `Fin N` matches every covered vertex within rank `≤ k` (i.e. uses edges of
the mutual top-`k` graph `G_k`) and leaves at most `2` vertices unmatched, then `p` admits a
`k`-stable matching. (Checking whether `G_k` has a matching of size `≥ ⌈(N - 2)/2⌉` takes
polynomial time via Edmonds' Blossom algorithm.) -/
theorem exists_isKStable_of_mutualTopK_cover {N k : ℕ} (_hk : 1 ≤ k) (p : CompleteProfile N)
    (μ₀ : Matching (Fin N))
    (hgood : ∀ x : Fin N, μ₀.val x ≠ x → p.partnerRank x (μ₀.val x) ≤ k)
    (huncov : (Finset.univ.filter fun x : Fin N => μ₀.val x = x).card ≤ 2) :
    ∃ μ : Matching (Fin N), IsKStable ⊤ p.partnerRank k μ := by
  let U : Finset (Fin N) := Finset.univ.filter fun x : Fin N => μ₀.val x = x
  have hUle : U.card ≤ 2 := huncov
  by_cases hU2 : U.card ≤ 1
  · refine ⟨μ₀, fun x => by by_cases h : μ₀.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
    intro i j ⟨hne, _, hi, hj⟩
    have hiU : i ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra h
      have h1 := hgood i h
      have h2 := p.partnerRank_pos i j
      omega
    have hjU : j ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra h
      have h1 := hgood j h
      have h2 := p.partnerRank_pos j i
      omega
    have hcard2 : 2 ≤ U.card := by
      have hsub : ({i, j} : Finset (Fin N)) ⊆ U := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({i, j} : Finset (Fin N)).card := (Finset.card_pair hne).symm
        _ ≤ U.card := Finset.card_le_card hsub
    omega
  · have hcard2 : U.card = 2 := by omega
    obtain ⟨a, b, hab, hUeq⟩ := Finset.card_eq_two.mp hcard2
    have haU : a ∈ U := hUeq ▸ Finset.mem_insert_self a {b}
    have hbU : b ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hfa : μ₀.val a = a := (Finset.mem_filter.mp haU).2
    have hfb : μ₀.val b = b := (Finset.mem_filter.mp hbU).2
    have hne_ab : ∀ x, x ≠ a → x ≠ b → μ₀.val x ≠ a ∧ μ₀.val x ≠ b := by
      intro x hxa hxb
      refine ⟨fun h => hxa ?_, fun h => hxb ?_⟩
      · have := congrArg μ₀.val h; rw [μ₀.property, hfa] at this; exact this
      · have := congrArg μ₀.val h; rw [μ₀.property, hfb] at this; exact this
    let ν : Equiv.Perm (Fin N) := Equiv.swap a b * μ₀.val
    have hνa : ν a = b := by show Equiv.swap a b (μ₀.val a) = b; rw [hfa, Equiv.swap_apply_left]
    have hνb : ν b = a := by show Equiv.swap a b (μ₀.val b) = a; rw [hfb, Equiv.swap_apply_right]
    have hνx : ∀ x, x ≠ a → x ≠ b → ν x = μ₀.val x := fun x hxa hxb =>
      Equiv.swap_apply_of_ne_of_ne (hne_ab x hxa hxb).1 (hne_ab x hxa hxb).2
    have hνinv : Function.Involutive ν := by
      intro x
      by_cases hxa : x = a
      · rw [hxa, hνa, hνb]
      by_cases hxb : x = b
      · rw [hxb, hνb, hνa]
      rw [hνx x hxa hxb, hνx _ (hne_ab x hxa hxb).1 (hne_ab x hxa hxb).2, μ₀.property]
    refine ⟨⟨ν, hνinv⟩, fun x => by
      by_cases h : ν x = x; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
    intro i j ⟨hne, hnej, hi, hj⟩
    have hi_ab : i = a ∨ i = b := by
      by_contra hnot
      push_neg at hnot
      have hfix : μ₀.val i ≠ i := by
        intro hf
        have hmem : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
        rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> [exact hnot.1 rfl; exact hnot.2 rfl]
      rw [hνx i hnot.1 hnot.2] at hi
      have h1 := hgood i hfix
      have h2 := p.partnerRank_pos i j
      omega
    have hj_ab : j = a ∨ j = b := by
      by_contra hnot
      push_neg at hnot
      have hfix : μ₀.val j ≠ j := by
        intro hf
        have hmem : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
        rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> [exact hnot.1 rfl; exact hnot.2 rfl]
      rw [hνx j hnot.1 hnot.2] at hj
      have h1 := hgood j hfix
      have h2 := p.partnerRank_pos j i
      omega
    rcases hi_ab with rfl | rfl <;> rcases hj_ab with rfl | rfl
    · exact hne rfl
    · exact hnej hνa
    · exact hnej hνb
    · exact hne rfl

/-- **Bottom-Avoidance Sufficiency on `K_N`** (generalizing `RoommatesEven/SmallCases.lean`
`stable_of_free` and `formal-conjectures` PR `#8616` `exists_isKStable_of_self_rank_le`):
For a **given** maximal mutual-top-`k` matching `μ₀` (no two distinct vertices outside `μ₀`
mutually rank each other `≤ k`), if `μ` extends `μ₀` by a pairing of `W = {x : μ₀ x = x}`
using no bottom edge of rank `≥ 2 * k + 1`, then `μ` is `k`-stable. -/
theorem exists_isKStable_of_bottomAvoid {N k : ℕ} (_hk : 1 ≤ k) (p : CompleteProfile N)
    (μ₀ μ : Matching (Fin N))
    (hgood : ∀ x : Fin N, μ₀.val x ≠ x → p.partnerRank x (μ₀.val x) ≤ k)
    (hagree : ∀ x : Fin N, μ₀.val x ≠ x → μ.val x = μ₀.val x)
    (hmax : ∀ u v : Fin N, u ≠ v → μ₀.val u = u → μ₀.val v = v →
      ¬ (p.partnerRank u v ≤ k ∧ p.partnerRank v u ≤ k))
    (havoid : ∀ u : Fin N, μ₀.val u = u → p.partnerRank u (μ.val u) ≤ 2 * k) :
    IsKStable ⊤ p.partnerRank k μ := by
  refine ⟨fun x => by by_cases h : μ.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
  intro i j ⟨hne, _, hi, hj⟩
  have hfi : μ₀.val i = i := by
    by_contra h
    rw [hagree i h] at hi
    have h1 := hgood i h
    have h2 := p.partnerRank_pos i j
    omega
  have hfj : μ₀.val j = j := by
    by_contra h
    rw [hagree j h] at hj
    have h1 := hgood j h
    have h2 := p.partnerRank_pos j i
    omega
  have hbi := havoid i hfi
  have hbj := havoid j hfj
  exact hmax i j hne hfi hfj ⟨by omega, by omega⟩

/-! ## Section 8: Limit of the Pad-Bank Proof Method (`|Q| ≥ 2 * k`) -/

/-- **Limit of the Pad-Bank Proof Method (`|Q| ≥ 2 * k`)**:
Every nonempty pad-contained bank `Q ⊆ Fin N` (for `1 ≤ k` and `k + 1 ≤ N`) equipped with a
fixed-point-free involution `mate` preserving `Q` such that:
1. every `x ∈ Q` ranks `mate x` at `1`,
2. every `x ∈ Q` keeps its entire top-`k` list inside `Q`, and
3. no non-mate pair `{x, y} ⊆ Q` mutually ranks each other `≤ k` (`hlow`),
must satisfy `2 * k ≤ Q.card`. Consequently, when `k = ⌊(N - 1) / 2⌋ - t` with fixed `t ≥ 1`,
at most `N - 2 * k ≤ 2 * t + 2` real vertices can lie outside `Q`. -/
theorem padBank_card_ge_two_mul {N k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 ≤ N) (p : CompleteProfile N)
    (Q : Finset (Fin N)) (hQne : Q.Nonempty)
    (mate : Fin N → Fin N)
    (hmate_mem : ∀ x ∈ Q, mate x ∈ Q)
    (hmate_ne : ∀ x ∈ Q, mate x ≠ x)
    (hmate_invol : ∀ x ∈ Q, mate (mate x) = x)
    (hmate_rank : ∀ x ∈ Q, p.partnerRank x (mate x) = 1)
    (htop_in : ∀ x ∈ Q, ∀ y : Fin N, y ≠ x → p.partnerRank x y ≤ k → y ∈ Q)
    (hlow : ∀ x ∈ Q, ∀ y ∈ Q, y ≠ x → y ≠ mate x → p.partnerRank x y ≤ k → k < p.partnerRank y x) :
    2 * k ≤ Q.card := by
  classical
  have hQ2 : 2 ≤ Q.card := by
    obtain ⟨x₀, hx₀⟩ := hQne
    have hsub : ({x₀, mate x₀} : Finset (Fin N)) ⊆ Q := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx₀
      · exact hmate_mem x₀ hx₀
    calc 2 = ({x₀, mate x₀} : Finset (Fin N)).card :=
        (Finset.card_pair (hmate_ne x₀ hx₀).symm).symm
      _ ≤ Q.card := Finset.card_le_card hsub
  let rowArcs : Fin N → Finset (Fin N) := fun x =>
    Q.filter fun y => y ≠ x ∧ y ≠ mate x ∧ p.partnerRank x y ≤ k
  have hrow_card : ∀ x ∈ Q, (rowArcs x).card = k - 1 := by
    intro x hx
    have hsub : (rowArcs x).image (p.partnerRank x) = Finset.Icc 2 k := by
      ext r
      simp only [Finset.mem_image, rowArcs, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨y, ⟨_, hyx, hym, hle⟩, rfl⟩
        have hpos := p.partnerRank_pos x y
        have hne1 : p.partnerRank x y ≠ 1 := by
          intro h1
          have := p.partnerRank_inj (h1.trans (hmate_rank x hx).symm)
          exact hym this
        omega
      · rintro ⟨hr2, hrk⟩
        obtain ⟨y, hry⟩ := p.exists_partnerRank_eq x (t := r) (by omega) (by omega)
        have hyx : y ≠ x := by
          intro hy; subst hy; rw [p.partnerRank_self] at hry; omega
        refine ⟨y, ⟨htop_in x hx y hyx (by omega), hyx, ?_, by omega⟩, hry⟩
        intro hym; subst hym; have := hmate_rank x hx; omega
    have hinj : Set.InjOn (p.partnerRank x) (rowArcs x) := fun _ _ _ _ heq =>
      p.partnerRank_inj heq
    rw [← Finset.card_image_of_injOn hinj, hsub, Nat.card_Icc]
    omega
  let Arcs : Finset (Fin N × Fin N) :=
    (Q ×ˢ Q).filter fun z => z.2 ≠ z.1 ∧ z.2 ≠ mate z.1 ∧ p.partnerRank z.1 z.2 ≤ k
  let RevArcs : Finset (Fin N × Fin N) := Arcs.image Prod.swap
  let AllPairs : Finset (Fin N × Fin N) :=
    (Q ×ˢ Q).filter fun z => z.2 ≠ z.1 ∧ z.2 ≠ mate z.1
  have hArcs_card : Arcs.card = Q.card * (k - 1) := by
    have hbi : Arcs = Q.biUnion fun x => (rowArcs x).image (fun y => (x, y)) := by
      ext ⟨x, y⟩
      simp only [Arcs, rowArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, h1, h2, h3⟩
        exact ⟨x, hx, y, ⟨hy, h1, h2, h3⟩, rfl, rfl⟩
      · rintro ⟨x', hx', y', ⟨hy', h1, h2, h3⟩, rfl, rfl⟩
        exact ⟨⟨hx', hy'⟩, h1, h2, h3⟩
    rw [hbi, Finset.card_biUnion]
    · calc ∑ x ∈ Q, ((rowArcs x).image fun y => (x, y)).card
          = ∑ x ∈ Q, (rowArcs x).card := by
            refine Finset.sum_congr rfl fun x _ =>
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        _ = ∑ x ∈ Q, (k - 1) := Finset.sum_congr rfl fun x hx => hrow_card x hx
        _ = Q.card * (k - 1) := by simp
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
      exact hne (Prod.mk.inj heq).1.symm
  have hRev_card : RevArcs.card = Arcs.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hDisj : Disjoint Arcs RevArcs := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Arcs, Finset.mem_filter, Finset.mem_product] at h1
    obtain ⟨⟨c, d⟩, h2', hswap⟩ := Finset.mem_image.mp h2
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
    rcases hswap with ⟨rfl, rfl⟩
    simp only [Arcs, Finset.mem_filter, Finset.mem_product] at h2'
    have hgt := hlow d h1.1.1 c h1.1.2 h1.2.1 h1.2.2.1 h1.2.2.2
    omega
  have hSub : Arcs ∪ RevArcs ⊆ AllPairs := by
    intro ⟨a, b⟩ hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · simp only [Arcs, Finset.mem_filter, Finset.mem_product] at h1
      simp only [AllPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
    · obtain ⟨⟨c, d⟩, h2', hswap⟩ := Finset.mem_image.mp h2
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
      rcases hswap with ⟨rfl, rfl⟩
      simp only [Arcs, Finset.mem_filter, Finset.mem_product] at h2'
      simp only [AllPairs, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨h2'.1.2, h2'.1.1⟩, h2'.2.1.symm, ?_⟩
      intro hym
      have := congrArg mate hym
      rw [hmate_invol d h2'.1.2] at this
      exact h2'.2.2.1 this.symm
  have hAll_card : AllPairs.card = Q.card * (Q.card - 2) := by
    have hbi : AllPairs = Q.biUnion fun x => ((Q.erase x).erase (mate x)).image (fun y => (x, y)) := by
      ext ⟨x, y⟩
      simp only [AllPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, h1, h2⟩
        exact ⟨x, hx, y, ⟨h2, h1, hy⟩, rfl, rfl⟩
      · rintro ⟨x', hx', y', ⟨h2, h1, hy'⟩, rfl, rfl⟩
        exact ⟨⟨hx', hy'⟩, h1, h2⟩
    rw [hbi, Finset.card_biUnion]
    · calc ∑ x ∈ Q, (((Q.erase x).erase (mate x)).image fun y => (x, y)).card
          = ∑ x ∈ Q, ((Q.erase x).erase (mate x)).card := by
            refine Finset.sum_congr rfl fun x _ =>
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        _ = ∑ x ∈ Q, (Q.card - 2) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hm_in : mate x ∈ Q.erase x := Finset.mem_erase.mpr ⟨hmate_ne x hx, hmate_mem x hx⟩
            rw [Finset.card_erase_of_mem hm_in, Finset.card_erase_of_mem hx]
            omega
        _ = Q.card * (Q.card - 2) := by simp
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
      exact hne (Prod.mk.inj heq).1.symm
  have hle : 2 * (Q.card * (k - 1)) ≤ Q.card * (Q.card - 2) := by
    calc 2 * (Q.card * (k - 1))
        = Arcs.card + RevArcs.card := by rw [hRev_card, hArcs_card]; omega
      _ = (Arcs ∪ RevArcs).card := (Finset.card_union_of_disjoint hDisj).symm
      _ ≤ AllPairs.card := Finset.card_le_card hSub
      _ = Q.card * (Q.card - 2) := hAll_card
  have hle2 : Q.card * (2 * (k - 1)) ≤ Q.card * (Q.card - 2) := by
    calc Q.card * (2 * (k - 1)) = 2 * (Q.card * (k - 1)) := by ring
      _ ≤ Q.card * (Q.card - 2) := hle
  have hcancel : 2 * (k - 1) ≤ Q.card - 2 := Nat.le_of_mul_le_mul_left hle2 (by omega)
  omega

end Roommates.Complexity.CompleteWindow
