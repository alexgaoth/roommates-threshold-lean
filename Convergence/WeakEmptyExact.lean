import Convergence.WeakExact

/-!
# Weak `k`-Convergence from the Empty Matching Under `deg v < 3 * k v`

This module studies `VecWeakEmptyConvBound G k` (and its scalar specialization
`WeakEmptyConvBound G k`), i.e., every strict preference profile `p` on `G` admits a
`k`-blocking path from `emptyMatching α` to a `k`-stable matching.

We introduce two predicates refining `VecCutCoverOddCycle G k` of `Convergence.WeakExact`:
- `VecCutCoverHeavyM G k` (scalar `CutCoverHeavyM G k`): `G` has a cut-cover induced odd cycle
  `(C, M)` in `H_k(G)` in which every matched edge `{a, b}` of `M` has at least one heavy endpoint
  (`2 * k a ≤ G.degree a ∨ 2 * k b ≤ G.degree b`), i.e., `M` uses no light-light edges.
- `VecCutCoverEmptyOddCycle G k` (scalar `CutCoverEmptyOddCycle G k`): the special case
  `M = emptyMatching α`.

We prove (continuing the theorem numbering from `Convergence.WeakExact`):

1. **Theorem 15 (Heavy-Matching Cut-Cover Sufficiency under `deg v < 3 * k v`)**:
   - `vecWeakEmptyConvBound_of_not_vecCutCoverHeavyM_of_deg_lt_three_mul`:
     `(∀ v, G.degree v < 3 * k v) → ¬ VecCutCoverHeavyM G k → VecWeakEmptyConvBound G k`
     (the degree hypothesis gives `1 ≤ k v`). One direction only.
   - `weakEmptyConvBound_of_not_cutCoverHeavyM_of_deg_lt_three_mul`: scalar form.
   The proof restricts `k`-blocking dynamics from `emptyMatching α` to heavy-touched moves
   (`HeavyStep`: at least one endpoint in `H_k(G)`). Any matching with no outgoing `HeavyStep`
   reaches a `k`-stable matching via greedy light-light moves (since matched light vertices are
   already locked at `rank ≤ k`, so light-light blocking pairs join two single vertices and create
   no new blocking pairs). Otherwise a `HeavyStep`-sink SCC yields a heavy-touched matching `M`
   and an induced odd cycle `C ⊆ H_k(G)` via single-hole reduction and heavy-preserving chord
   reduction.
2. **Theorem 15b (Exact `WeakEmptyConvBound` Characterization when `H_k(G)` is an Induced Odd Cycle)**:
   - `vecWeakEmptyConvBound_iff_not_vecCutCoverEmptyOddCycle_of_heavy_eq_oddCycle`:
     if `∀ v, 1 ≤ k v`, `∀ v, G.degree v < 3 * k v`, and the vertices `u` with `2 * k u ≤ G.degree u` are exactly the entries of an injective list
     `v₀` of length `m₀ ≥ 3` in which only cyclic neighbours can be adjacent (an induced odd
     cycle is the main case; the hypothesis asks neither that `m₀` is odd nor that cyclic
     neighbours are adjacent), then
     `VecWeakEmptyConvBound G k ↔ ¬ VecCutCoverEmptyOddCycle G k`.
   - `weakEmptyConvBound_iff_not_cutCoverEmptyOddCycle_of_heavy_eq_oddCycle`: scalar form.
3. **Corollary 15c (`weakEmptyConvBound_sep6Graph_two'`)**:
   A short re-proof of `WeakEmptyConvBound sep6Graph 2` (Theorem 12 of `Convergence.WeakChar`)
   as a direct instance of Theorem 15b, without profile case analysis.
-/

namespace Roommates.Convergence.WeakEmptyExact

open Roommates
open Roommates.Convergence
open Roommates.Convergence.BipartiteWeak
open Roommates.Convergence.WeakThresholds
open Roommates.Convergence.WeakGeneral
open Roommates.Convergence.WeakChar
open Roommates.Convergence.WeakExact
open Roommates.Convergence.SingleInstance

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Per-agent vector weak `k`-convergence bound from the empty matching: every strict preference
profile `p` on `G` admits a `k`-blocking path from `emptyMatching α` to a `k`-stable matching. -/
def VecWeakEmptyConvBound (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) : Prop :=
  ∀ p : GraphProfile G, VecWeakConvergesFromEmpty G p.rank k

/-- Uniform constant vector `fun _ => k` coincides with `WeakEmptyConvBound G k`. -/
theorem vecWeakEmptyConvBound_const_iff (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    VecWeakEmptyConvBound G (fun _ => k) ↔ WeakEmptyConvBound G k :=
  Iff.rfl

/-- **Heavy-matching cut-cover induced odd-cycle condition (vector form)**:
`G` has an induced odd cycle `C = range v` (`3 ≤ m`, `Odd m`) inside `H_k(G)`, an acceptable
matching `M` disjoint from `C` whose every matched edge has at least one heavy endpoint
(`2 * k a ≤ G.degree a ∨ 2 * k (M.val a) ≤ G.degree (M.val a)`), and a valid cut assignment
`cutToC` of `E(C, R_alive)`. -/
def VecCutCoverHeavyM (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) : Prop :=
  ∃ (m : ℕ) (_ : 3 ≤ m) (_ : Odd m) (v : Fin m → α),
    Function.Injective v ∧
    (∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
    (∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
    (∀ i : Fin m, 2 * k (v i) ≤ G.degree (v i)) ∧
    ∃ (M : Matching α) (cutToC : α → α → Prop),
      IsAcceptable G M ∧
      (∀ i : Fin m, M.val (v i) = v i) ∧
      (∀ a : α, M.val a ≠ a → 2 * k a ≤ G.degree a ∨ 2 * k (M.val a) ≤ G.degree (M.val a)) ∧
      (∀ i : Fin m,
        (open Classical in
          ((G.neighborFinset (v i)).filter fun w =>
            (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k w ≤ G.degree w ∧ cutToC (v i) w).card) ≤
        max (k (v i) - 1) (G.degree (v i) - 2 * k (v i))) ∧
      (∀ w : α, (∀ j : Fin m, v j ≠ w) → M.val w = w → k w ≤ G.degree w →
        (open Classical in
          ((G.neighborFinset w).filter fun u =>
            (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w).card) ≤ k w - 1)

/-- Scalar heavy-matching cut-cover condition (`k : ℕ`). -/
def CutCoverHeavyM (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  VecCutCoverHeavyM G (fun _ => k)

/-- **Empty-matching cut-cover induced odd-cycle condition (vector form)**:
the special case `M = emptyMatching α` of `VecCutCoverOddCycle G k`. -/
def VecCutCoverEmptyOddCycle (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) : Prop :=
  ∃ (m : ℕ) (_ : 3 ≤ m) (_ : Odd m) (v : Fin m → α),
    Function.Injective v ∧
    (∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
    (∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
    (∀ i : Fin m, 2 * k (v i) ≤ G.degree (v i)) ∧
    ∃ (cutToC : α → α → Prop),
      (∀ i : Fin m,
        (open Classical in
          ((G.neighborFinset (v i)).filter fun w =>
            (∀ j : Fin m, v j ≠ w) ∧ k w ≤ G.degree w ∧ cutToC (v i) w).card) ≤
        max (k (v i) - 1) (G.degree (v i) - 2 * k (v i))) ∧
      (∀ w : α, (∀ j : Fin m, v j ≠ w) → k w ≤ G.degree w →
        (open Classical in
          ((G.neighborFinset w).filter fun u =>
            (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w).card) ≤ k w - 1)

/-- Scalar empty-matching cut-cover condition (`k : ℕ`). -/
def CutCoverEmptyOddCycle (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  VecCutCoverEmptyOddCycle G (fun _ => k)

theorem vecCutCoverHeavyM_of_vecCutCoverEmptyOddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (h : VecCutCoverEmptyOddCycle G k) : VecCutCoverHeavyM G k := by
  rcases h with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, cutToC, hcapC, hcapR⟩
  refine ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, emptyMatching α, cutToC,
    fun _ => Or.inl rfl, fun _ => rfl, fun _ hne => absurd rfl hne, ?_, ?_⟩
  · intro i
    convert hcapC i using 2
    ext w
    simp [emptyMatching]
  · intro w hnot _ hkdeg
    exact hcapR w hnot hkdeg

theorem vecCutCoverOddCycle_of_vecCutCoverHeavyM
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (h : VecCutCoverHeavyM G k) : VecCutCoverOddCycle G k := by
  rcases h with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, cutToC, hM_acc, hM_disj, _,
    hcapC, hcapR⟩
  exact ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, cutToC, hM_acc, hM_disj, hcapC, hcapR⟩

/-- **Forward obstruction from `M = emptyMatching` (vector form, from Theorem 11)**:
`VecCutCoverEmptyOddCycle G k` implies `¬ VecWeakEmptyConvBound G k` for every `G` and `k ≥ 1`. -/
theorem not_vecWeakEmptyConvBound_of_vecCutCoverEmptyOddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ} (hk : ∀ x, 1 ≤ k x)
    (hcc : VecCutCoverEmptyOddCycle G k) : ¬ VecWeakEmptyConvBound G k := by
  rcases hcc with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, cutToC, hcapC, hcapR⟩
  intro hweak
  obtain ⟨p, hno⟩ := exists_profile_not_reachable_stable_of_cutCover_oddCycle
    hk hm hodd v hv_inj hv_adj hv_ind hv_heavy (emptyMatching α)
    (fun _ => Or.inl rfl) (fun _ => rfl) cutToC
    (fun i => by convert hcapC i using 2; ext w; simp [emptyMatching])
    (fun w hnot _ hkdeg => hcapR w hnot hkdeg)
  obtain ⟨μ, hreach, hstab⟩ := hweak p
  exact hno μ hreach hstab

/-- **Forward obstruction from `M = emptyMatching` (scalar form, from Theorem 11)**:
`CutCoverEmptyOddCycle G k` implies `¬ WeakEmptyConvBound G k` for every `G` and `k ≥ 1`. -/
theorem not_weakEmptyConvBound_of_cutCoverEmptyOddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hcc : CutCoverEmptyOddCycle G k) : ¬ WeakEmptyConvBound G k := by
  rw [← vecWeakEmptyConvBound_const_iff]
  exact not_vecWeakEmptyConvBound_of_vecCutCoverEmptyOddCycle (fun _ => hk) hcc

end Definitions

section HeavyChordReduction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Add a perfect matching on the even-length arc `{v j | d + 1 ≤ j.val}` of a cycle `v`
onto a matching `M` that is disjoint from `range v`. -/
private noncomputable def matchEvenTail {m d : ℕ}
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (M : Matching α) (hM_disj : ∀ i : Fin m, M.val (v i) = v i)
    (hd : d + 1 < m) (heven : Even (m - (d + 1))) : Matching α := by
  classical
  let pairVal : ℕ → ℕ := fun j =>
    if (j - (d + 1)) % 2 = 0 then j + 1 else j - 1
  have hpair_lt : ∀ j : ℕ, d + 1 ≤ j → j < m → d + 1 ≤ pairVal j ∧ pairVal j < m := by
    intro j hj1 hj2
    rcases heven with ⟨r, hr⟩
    dsimp only [pairVal]
    split_ifs with h0 <;> omega
  have hpair_inv : ∀ j : ℕ, d + 1 ≤ j → j < m → pairVal (pairVal j) = j := by
    intro j hj1 hj2
    rcases heven with ⟨r, hr⟩
    dsimp only [pairVal]
    split_ifs with h0 <;> omega
  let f : α → α := fun x =>
    if h : ∃ j : Fin m, d + 1 ≤ j.val ∧ v j = x then
      let j := Classical.choose h
      have hj := Classical.choose_spec h
      v ⟨pairVal j.val, (hpair_lt j.val hj.1 j.isLt).2⟩
    else M.val x
  have hinv : Function.Involutive f := by
    intro x
    dsimp only [f]
    by_cases hx : ∃ j : Fin m, d + 1 ≤ j.val ∧ v j = x
    · rw [dif_pos hx]
      set j := Classical.choose hx
      have hj : d + 1 ≤ j.val ∧ v j = x := Classical.choose_spec hx
      let j' : Fin m := ⟨pairVal j.val, (hpair_lt j.val hj.1 j.isLt).2⟩
      have hx' : ∃ k : Fin m, d + 1 ≤ k.val ∧ v k = v j' :=
        ⟨j', (hpair_lt j.val hj.1 j.isLt).1, rfl⟩
      rw [dif_pos hx']
      have hk_eq : Classical.choose hx' = j' := hv_inj (Classical.choose_spec hx').2
      simp only [hk_eq, j']
      have hback : pairVal (pairVal j.val) = j.val := hpair_inv j.val hj.1 j.isLt
      have hfin : (⟨pairVal (pairVal j.val), (hpair_lt _ (hpair_lt j.val hj.1 j.isLt).1
          (hpair_lt j.val hj.1 j.isLt).2).2⟩ : Fin m) = j := Fin.ext hback
      rw [hfin, hj.2]
    · rw [dif_neg hx]
      have hMx : ¬ ∃ j : Fin m, d + 1 ≤ j.val ∧ v j = M.val x := by
        rintro ⟨j, hj1, hj2⟩
        have h1 : M.val (v j) = x := by rw [hj2, M.2 x]
        rw [hM_disj j] at h1
        exact hx ⟨j, hj1, h1⟩
      rw [dif_neg hMx, M.2 x]
  exact ⟨hinv.toPerm _, hinv⟩

/-- **Heavy-Preserving Chord Reduction Lemma**: Any (not necessarily induced) odd cycle
`v : Fin m → α` in `H_k(G)` with an acceptable disjoint heavy-touched matching `M` and valid
cut-cover `cutToC` reduces to an **induced** odd cycle with a heavy-touched matching
(`VecCutCoverHeavyM G k`). Because every newly added matching edge lies inside `C ⊆ H_k(G)`,
the heavy-endpoint invariant is preserved. -/
theorem vecCutCoverHeavyM_of_oddCycle_cutCover
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_heavy : ∀ i : Fin m, 2 * k (v i) ≤ G.degree (v i))
    (M : Matching α) (hM_acc : IsAcceptable G M) (hM_disj : ∀ i : Fin m, M.val (v i) = v i)
    (hM_heavy : ∀ a : α, M.val a ≠ a → 2 * k a ≤ G.degree a ∨ 2 * k (M.val a) ≤ G.degree (M.val a))
    (cutToC : α → α → Prop)
    (hcapC : ∀ i : Fin m,
      (open Classical in
        ((G.neighborFinset (v i)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k w ≤ G.degree w ∧ cutToC (v i) w).card) ≤
      max (k (v i) - 1) (G.degree (v i) - 2 * k (v i)))
    (hcapR : ∀ w : α, (∀ j : Fin m, v j ≠ w) → M.val w = w → k w ≤ G.degree w →
      (open Classical in
        ((G.neighborFinset w).filter fun u =>
          (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w).card) ≤ k w - 1) :
    VecCutCoverHeavyM G k := by
  classical
  induction m using Nat.strongRecOn generalizing M with
  | ind m ih =>
    by_cases hind : ∀ i j : Fin m, G.Adj (v i) (v j) →
        j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
        j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    · exact ⟨m, hm, hodd, v, hv_inj, hv_adj, hind, hv_heavy, M, cutToC, hM_acc, hM_disj,
        hM_heavy, hcapC, hcapR⟩
    · push_neg at hind
      obtain ⟨i₀, j₀, hadj0, hne1, hne2⟩ := hind
      let dist0 : ℕ := (j₀.val + m - i₀.val) % m
      have hi0 := i₀.isLt; have hj0 := j₀.isLt
      have hne0 : i₀ ≠ j₀ := fun h => G.loopless (v i₀) (h ▸ hadj0)
      have hdist_ge2 : 2 ≤ dist0 ∧ dist0 ≤ m - 2 := by
        have hd_ne0 : dist0 ≠ 0 := by
          intro h0
          apply hne0; ext
          dsimp only [dist0] at h0
          by_cases hle : i₀.val ≤ j₀.val
          · rw [show j₀.val + m - i₀.val = (j₀.val - i₀.val) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        have hd_ne1 : dist0 ≠ 1 := by
          intro h1
          apply hne1; ext; dsimp only
          dsimp only [dist0] at h1
          by_cases hle : i₀.val ≤ j₀.val
          · rw [show j₀.val + m - i₀.val = (j₀.val - i₀.val) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1
            rw [show i₀.val + 1 = m by omega, Nat.mod_self]; omega
        have hd_nem1 : dist0 ≠ m - 1 := by
          intro hm1
          apply hne2; ext; dsimp only
          dsimp only [dist0] at hm1
          by_cases hle : i₀.val ≤ j₀.val
          · rw [show j₀.val + m - i₀.val = (j₀.val - i₀.val) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm1
            have hi00 : i₀.val = 0 := by omega
            rw [hi00, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hm1
            rw [show i₀.val + m - 1 = (i₀.val - 1) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hd_lt : dist0 < m := Nat.mod_lt _ (by omega)
        omega
      let rot : ℕ := if Even dist0 then i₀.val else j₀.val
      let d : ℕ := if Even dist0 then dist0 else m - dist0
      have hd_even : Even d := by
        dsimp only [d]; split_ifs with he
        · exact he
        · rcases hodd with ⟨q, rfl⟩
          have : dist0 % 2 = 1 := by rw [Nat.even_iff] at he; omega
          exact ⟨q - dist0 / 2, by omega⟩
      have hd_bounds : 2 ≤ d ∧ d + 2 ≤ m := by
        dsimp only [d]; split_ifs <;> omega
      have hd_lt_m1 : d + 1 < m := by
        rcases hodd with ⟨q, rfl⟩; rcases hd_even with ⟨r, hr⟩; omega
      let w : Fin m → α := fun t => v ⟨(rot + t.val) % m, Nat.mod_lt _ (by omega)⟩
      have hw_inj : Function.Injective w := by
        intro a b hab
        have hmod : (rot + a.val) % m = (rot + b.val) % m := congrArg Fin.val (hv_inj hab)
        have ha := a.isLt; have hb := b.isLt
        set r0 := rot % m
        have hr0 : r0 < m := Nat.mod_lt _ (by omega)
        have h2 : (r0 + a.val) % m = (r0 + b.val) % m := by
          have ha' : r0 + a.val ≡ rot + a.val [MOD m] := (Nat.mod_modEq rot m).add_right a.val
          have hb' : r0 + b.val ≡ rot + b.val [MOD m] := (Nat.mod_modEq rot m).add_right b.val
          exact ha'.trans (hmod.trans hb'.symm)
        ext
        by_cases hca : r0 + a.val < m <;> by_cases hcb : r0 + b.val < m
        · rw [Nat.mod_eq_of_lt hca, Nat.mod_eq_of_lt hcb] at h2; omega
        · rw [Nat.mod_eq_of_lt hca,
            show r0 + b.val = (r0 + b.val - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rw [Nat.mod_eq_of_lt hcb,
            show r0 + a.val = (r0 + a.val - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rw [show r0 + a.val = (r0 + a.val - m) + m by omega,
            show r0 + b.val = (r0 + b.val - m) + m by omega,
            Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hw_range : ∀ x, (∃ t : Fin m, w t = x) ↔ (∃ i : Fin m, v i = x) := by
        intro x; constructor
        · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩
          refine ⟨⟨(i.val + m - rot % m) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
          dsimp only [w]; congr 1; ext; dsimp only
          have hi := i.isLt; have hr : rot % m < m := Nat.mod_lt _ (by omega)
          have h1 : rot + (i.val + m - rot % m) % m ≡ rot % m + (i.val + m - rot % m) [MOD m] :=
            (Nat.mod_modEq rot m).symm.add (Nat.mod_modEq _ m)
          calc (rot + (i.val + m - rot % m) % m) % m
              = (rot % m + (i.val + m - rot % m)) % m := h1
            _ = (i.val + m) % m := by congr 1; omega
            _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hw_adj : ∀ t : Fin m, G.Adj (w t) (w ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
        intro t
        have hstep := hv_adj ⟨(rot + t.val) % m, Nat.mod_lt _ (by omega)⟩
        have hidx : (⟨(rot + (t.val + 1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨((rot + t.val) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp only
          have h1 : rot + (t.val + 1) % m ≡ rot + (t.val + 1) [MOD m] :=
            Nat.ModEq.add_left rot (Nat.mod_modEq _ m)
          have h2 : (rot + t.val) % m + 1 ≡ rot + t.val + 1 [MOD m] :=
            (Nat.mod_modEq _ m).add_right 1
          calc (rot + (t.val + 1) % m) % m = (rot + (t.val + 1)) % m := h1
            _ = (rot + t.val + 1) % m := by rw [Nat.add_assoc]
            _ = ((rot + t.val) % m + 1) % m := h2.symm
        simpa [w, hidx] using hstep
      have hw_chord : G.Adj (w ⟨0, by omega⟩) (w ⟨d, by omega⟩) := by
        have hmod_ij : (i₀.val + dist0) % m = j₀.val := by
          dsimp only [dist0]
          have h1 : i₀.val + (j₀.val + m - i₀.val) % m ≡ i₀.val + (j₀.val + m - i₀.val) [MOD m] :=
            Nat.ModEq.add_left i₀.val (Nat.mod_modEq _ m)
          calc (i₀.val + (j₀.val + m - i₀.val) % m) % m
              = (i₀.val + (j₀.val + m - i₀.val)) % m := h1
            _ = (j₀.val + m) % m := by congr 1; omega
            _ = j₀.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
        dsimp only [w, rot, d]
        split_ifs with he
        · have h0 : (⟨(i₀.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ :=
            Fin.ext (by simp [Nat.mod_eq_of_lt hi0])
          have hd' : (⟨(i₀.val + dist0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j₀ :=
            Fin.ext hmod_ij
          rw [h0, hd']; exact hadj0
        · have h0 : (⟨(j₀.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j₀ :=
            Fin.ext (by simp [Nat.mod_eq_of_lt hj0])
          have hd' : (⟨(j₀.val + (m - dist0)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ := by
            ext; dsimp only
            have h1 : j₀.val + (m - dist0) ≡ (i₀.val + dist0) + (m - dist0) [MOD m] := by
              have : (i₀.val + dist0) % m = j₀.val := hmod_ij
              exact (Nat.ModEq.symm (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hj0] using this)).add_right _
            calc (j₀.val + (m - dist0)) % m = (i₀.val + dist0 + (m - dist0)) % m := h1
              _ = (i₀.val + m) % m := by congr 1; omega
              _ = i₀.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi0]
          rw [h0, hd']; exact hadj0.symm
      let m' : ℕ := d + 1
      have hm'_lt : m' < m := hd_lt_m1
      have hm'_ge3 : 3 ≤ m' := by omega
      have hm'_odd : Odd m' := by rcases hd_even with ⟨r, hr⟩; exact ⟨r, by omega⟩
      have htail_even : Even (m - (d + 1)) := by
        rcases hodd with ⟨q, hq⟩; rcases hd_even with ⟨r, hr⟩; exact ⟨q - r, by omega⟩
      let v' : Fin m' → α := fun r => w ⟨r.val, by omega⟩
      have hv'_inj : Function.Injective v' := by
        intro a b h
        have h1 : (⟨a.val, by omega⟩ : Fin m) = ⟨b.val, by omega⟩ := hw_inj h
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h1)
      have hv'_adj : ∀ r : Fin m', G.Adj (v' r) (v' ⟨(r.val + 1) % m', Nat.mod_lt _ (by omega)⟩) := by
        intro r
        by_cases hlast : r.val + 1 < m'
        · have hidx : (⟨(r.val + 1) % m', Nat.mod_lt _ (by omega)⟩ : Fin m') = ⟨r.val + 1, hlast⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hlast)
          rw [hidx]
          have h := hw_adj ⟨r.val, by omega⟩
          have hidx2 : (⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨r.val + 1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          simpa [v', hidx2] using h
        · have hr_eq : r.val = d := by omega
          have hidx0 : (⟨(r.val + 1) % m', Nat.mod_lt _ (by omega)⟩ : Fin m') = ⟨0, by omega⟩ := by
            ext; dsimp only; rw [show r.val + 1 = m' by omega, Nat.mod_self]
          have hidx_r : (⟨r.val, by omega⟩ : Fin m) = ⟨d, by omega⟩ := Fin.ext hr_eq
          rw [hidx0]; dsimp only [v']; rw [hidx_r]
          exact hw_chord.symm
      have hM_disj_w : ∀ t : Fin m, M.val (w t) = w t := fun t => hM_disj _
      let M' : Matching α := matchEvenTail w hw_inj M hM_disj_w hd_lt_m1 htail_even
      have hM'_on_tail : ∀ t : Fin m, d + 1 ≤ t.val → M'.val (w t) ≠ w t ∧ G.Adj (w t) (M'.val (w t)) := by
        intro t ht
        change (if h : ∃ j : Fin m, d + 1 ≤ j.val ∧ w j = w t then _ else M.val (w t)) ≠ w t ∧
          G.Adj (w t) (if h : ∃ j : Fin m, d + 1 ≤ j.val ∧ w j = w t then _ else M.val (w t))
        have hex : ∃ j : Fin m, d + 1 ≤ j.val ∧ w j = w t := ⟨t, ht, rfl⟩
        rw [dif_pos hex]
        have hch : Classical.choose hex = t := hw_inj (Classical.choose_spec hex).2
        simp only [hch]
        rcases htail_even with ⟨q, hq⟩
        split_ifs with h0
        · refine ⟨fun heq => by
              have h1 : (⟨t.val + 1, by omega⟩ : Fin m) = t := hw_inj heq
              have := congrArg Fin.val h1; dsimp at this; omega, ?_⟩
          have hstep := hw_adj t
          have hidx : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨t.val + 1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          simpa [hidx] using hstep
        · refine ⟨fun heq => by
              have h1 : (⟨t.val - 1, by omega⟩ : Fin m) = t := hw_inj heq
              have := congrArg Fin.val h1; dsimp at this; omega, ?_⟩
          have hstep := hw_adj ⟨t.val - 1, by omega⟩
          have hmod : (t.val - 1 + 1) % m = t.val := by
            rw [show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt t.isLt]
          have hfin : (⟨(t.val - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t := Fin.ext hmod
          rw [hfin] at hstep
          exact hstep.symm
      have hM'_off_tail : ∀ x, (∀ t : Fin m, d + 1 ≤ t.val → w t ≠ x) → M'.val x = M.val x := by
        intro x hno
        change (if h : ∃ j : Fin m, d + 1 ≤ j.val ∧ w j = x then _ else M.val x) = M.val x
        have hneg : ¬ ∃ j : Fin m, d + 1 ≤ j.val ∧ w j = x := by
          rintro ⟨j, hj1, hj2⟩; exact hno j hj1 hj2
        rw [dif_neg hneg]
      have hM'_acc : IsAcceptable G M' := by
        intro x
        by_cases hx : ∃ t : Fin m, d + 1 ≤ t.val ∧ w t = x
        · rcases hx with ⟨t, ht, rfl⟩
          exact Or.inr (hM'_on_tail t ht).2
        · push_neg at hx
          rw [hM'_off_tail x hx]
          exact hM_acc x
      have hM'_disj : ∀ r : Fin m', M'.val (v' r) = v' r := by
        intro r
        rw [hM'_off_tail (v' r)]
        · exact hM_disj_w ⟨r.val, by omega⟩
        · intro t ht heq
          have := congrArg Fin.val (hw_inj heq)
          dsimp at this; omega
      have hM'_heavy : ∀ a : α, M'.val a ≠ a →
          2 * k a ≤ G.degree a ∨ 2 * k (M'.val a) ≤ G.degree (M'.val a) := by
        intro a hne
        by_cases ha : ∃ t : Fin m, d + 1 ≤ t.val ∧ w t = a
        · rcases ha with ⟨t, _, rfl⟩
          exact Or.inl (hv_heavy _)
        · push_neg at ha
          rw [hM'_off_tail a ha] at hne ⊢
          exact hM_heavy a hne
      have hM'_fix_imp : ∀ x, (∀ r : Fin m', v' r ≠ x) → M'.val x = x →
          (∀ j : Fin m, v j ≠ x) ∧ M.val x = x := by
        intro x hnot' hfix'
        have hnot_tail : ∀ t : Fin m, d + 1 ≤ t.val → w t ≠ x := by
          intro t ht heq
          subst heq
          exact (hM'_on_tail t ht).1 hfix'
        have hnot_w : ∀ t : Fin m, w t ≠ x := by
          intro t
          by_cases ht : d + 1 ≤ t.val
          · exact hnot_tail t ht
          · exact hnot' ⟨t.val, by omega⟩
        have hnot_v : ∀ j : Fin m, v j ≠ x := fun j hj => by
          obtain ⟨t, ht⟩ := (hw_range x).mpr ⟨j, hj⟩
          exact hnot_w t ht
        exact ⟨hnot_v, by rw [← hM'_off_tail x hnot_tail]; exact hfix'⟩
      have hcapC' : ∀ r : Fin m',
          ((G.neighborFinset (v' r)).filter fun x =>
            (∀ j : Fin m', v' j ≠ x) ∧ M'.val x = x ∧ k x ≤ G.degree x ∧ cutToC (v' r) x).card ≤
          max (k (v' r) - 1) (G.degree (v' r) - 2 * k (v' r)) := by
        intro r
        let idx : Fin m := ⟨(rot + r.val) % m, Nat.mod_lt _ (by omega)⟩
        have hvr : v' r = v idx := rfl
        rw [hvr]
        refine le_trans (Finset.card_le_card ?_) (hcapC idx)
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        obtain ⟨hn, hnot', hfix', hkdeg, hcut⟩ := hx
        obtain ⟨hnotv, hMfix⟩ := hM'_fix_imp x hnot' hfix'
        exact ⟨hn, hnotv, hMfix, hkdeg, hcut⟩
      have hcapR' : ∀ x : α, (∀ r : Fin m', v' r ≠ x) → M'.val x = x → k x ≤ G.degree x →
          ((G.neighborFinset x).filter fun u =>
            (∃ r : Fin m', v' r = u) ∧ ¬ cutToC u x).card ≤ k x - 1 := by
        intro x hnot' hfix' hkdeg
        obtain ⟨hnotv, hMfix⟩ := hM'_fix_imp x hnot' hfix'
        refine le_trans (Finset.card_le_card ?_) (hcapR x hnotv hMfix hkdeg)
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        obtain ⟨hn, ⟨r, rfl⟩, hncut⟩ := hu
        exact ⟨hn, ⟨⟨(rot + r.val) % m, Nat.mod_lt _ (by omega)⟩, rfl⟩, hncut⟩
      exact ih m' hm'_lt hm'_ge3 hm'_odd v' hv'_inj hv'_adj (fun r => hv_heavy _)
        M' hM'_acc hM'_disj hM'_heavy hcapC' hcapR'

end HeavyChordReduction

section HeavyDynamics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A `k`-blocking step whose blocking pair has at least one heavy endpoint (`2 * k ≤ deg`). -/
private def HeavyStep (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) (μ ν : Matching α) : Prop :=
  IsAcceptable G μ ∧
    ∃ i j : α, ∃ h : IsVecKBlockingPair G rank k μ i j,
      (2 * k i ≤ G.degree i ∨ 2 * k j ≤ G.degree j) ∧
      ν = blockingMove μ (G.ne_of_adj h.1) h.2.1

/-- Multi-step reachability under heavy-touched `k`-blocking steps. -/
private def HeavyReachable (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) (μ ν : Matching α) : Prop :=
  Relation.ReflTransGen (HeavyStep G rank k) μ ν

private theorem HeavyStep.toVecKBlockingStep {G : SimpleGraph α} [DecidableRel G.Adj]
    {rank : α → α → ℕ} {k : α → ℕ} {μ ν : Matching α}
    (h : HeavyStep G rank k μ ν) : VecKBlockingStep G rank k μ ν := by
  rcases h with ⟨hacc, i, j, hb, _, hν⟩
  exact ⟨hacc, i, j, hb, hν⟩

private theorem HeavyReachable.toVecKReachable {G : SimpleGraph α} [DecidableRel G.Adj]
    {rank : α → α → ℕ} {k : α → ℕ} {μ ν : Matching α}
    (h : HeavyReachable G rank k μ ν) : VecKReachable G rank k μ ν := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail hs.toVecKBlockingStep

/-- **Lemma 1 (Edge Invariant on `HeavyReachable` from `emptyMatching`)**:
Every matching reachable from `emptyMatching α` via `HeavyStep*` is acceptable, has every
matched edge mutually active, and has every matched edge touching `H_k(G)`. -/
private theorem heavyReachable_invariants {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {μ : Matching α}
    (hreach : HeavyReachable G p.rank k (emptyMatching α) μ) :
    IsAcceptable G μ ∧
    (∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank k s(x, μ.val x)) ∧
    (∀ x : α, μ.val x ≠ x → 2 * k x ≤ G.degree x ∨ 2 * k (μ.val x) ≤ G.degree (μ.val x)) := by
  induction hreach with
  | refl =>
    exact ⟨fun _ => Or.inl rfl, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | @tail a b _ hstep ih =>
    obtain ⟨hacc_a, hact_a, hhe_a⟩ := ih
    rcases hstep with ⟨_, i, j, hb, hhe_ij, rfl⟩
    have hact_ij : IsActiveEdge G p.rank k s(i, j) := isActiveEdge_of_vecKBlockingPair p hacc_a hb
    have hacc_b : IsAcceptable G (blockingMove a (G.ne_of_adj hb.1) hb.2.1) :=
      VecKBlockingStep.isAcceptable_right ⟨hacc_a, i, j, hb, rfl⟩
    refine ⟨hacc_b, ?_, ?_⟩
    · intro x hne
      by_cases hxi : x = i
      · subst hxi; rw [blockingMove_apply_left]; exact hact_ij
      by_cases hxj : x = j
      · subst hxj; rw [blockingMove_apply_right, Sym2.eq_swap]; exact hact_ij
      by_cases hmi : x = a.val i
      · exfalso; apply hne; change blockingMoveFun a i j x = x
        rw [hmi] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
      by_cases hmj : x = a.val j
      · exfalso; apply hne; change blockingMoveFun a i j x = x
        rw [hmj] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
      · rw [blockingMove_apply_other a _ _ hxi hxj hmi hmj] at hne ⊢
        exact hact_a x hne
    · intro x hne
      by_cases hxi : x = i
      · subst hxi; rw [blockingMove_apply_left]; exact hhe_ij
      by_cases hxj : x = j
      · subst hxj; rw [blockingMove_apply_right]; exact hhe_ij.symm
      by_cases hmi : x = a.val i
      · exfalso; apply hne; change blockingMoveFun a i j x = x
        rw [hmi] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
      by_cases hmj : x = a.val j
      · exfalso; apply hne; change blockingMoveFun a i j x = x
        rw [hmj] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
      · rw [blockingMove_apply_other a _ _ hxi hxj hmi hmj] at hne ⊢
        exact hhe_a x hne

/-- Set of unmatched (single) vertices of `μ`. -/
private def singleVerts (μ : Matching α) : Finset α :=
  Finset.univ.filter fun x => μ.val x = x

private theorem singleVerts_card_of_both_single (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (hi : μ.val i = i) (hj : μ.val j = j) :
    (singleVerts (blockingMove μ hij hneq)).card + 2 = (singleVerts μ).card := by
  have heq : singleVerts (blockingMove μ hij hneq) = ((singleVerts μ).erase i).erase j := by
    ext x
    simp only [singleVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hxi : x = i
    · subst hxi; simp [hij.symm]
    by_cases hxj : x = j
    · subst hxj; simp [hij]
    · have hmi : x ≠ μ.val i := by rwa [hi]
      have hmj : x ≠ μ.val j := by rwa [hj]
      rw [blockingMove_apply_other μ hij hneq hxi hxj hmi hmj]
      simp [hxi, hxj]
  have hi_mem : i ∈ singleVerts μ := by simp [singleVerts, hi]
  have hj_mem : j ∈ (singleVerts μ).erase i := by
    simp [singleVerts, hj, hij.symm]
  rw [heq]
  have h1 := Finset.card_erase_add_one hj_mem
  have h2 := Finset.card_erase_add_one hi_mem
  omega

private theorem singleVerts_card_of_one_single (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (hi : μ.val i ≠ i) (hj : μ.val j = j) :
    (singleVerts (blockingMove μ hij hneq)).card = (singleVerts μ).card := by
  let z := μ.val i
  have hzi : z ≠ i := hi
  have hzj : z ≠ j := hneq
  have heq : singleVerts (blockingMove μ hij hneq) = insert z ((singleVerts μ).erase j) := by
    ext x
    simp only [singleVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    by_cases hxi : x = i
    · subst hxi; simp [hij.symm, hzi.symm, hi]
    by_cases hxj : x = j
    · subst hxj; simp [hij, hzj.symm]
    by_cases hxz : x = z
    · subst hxz
      have hfx : (blockingMove μ hij hneq).val z = z := by
        change blockingMoveFun μ i j z = z
        simp [blockingMoveFun, hzi, hzj, z]
      simp [hfx]
    · have hmj : x ≠ μ.val j := by rwa [hj]
      rw [blockingMove_apply_other μ hij hneq hxi hxj hxz hmj]
      simp [hxj, hxz]
  have hj_mem : j ∈ singleVerts μ := by simp [singleVerts, hj]
  have hz_not : z ∉ (singleVerts μ).erase j := by
    simp only [singleVerts, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have : μ.val (μ.val i) = μ.val i := h.2
    rw [μ.2 i] at this
    exact hi this.symm
  rw [heq, Finset.card_insert_of_notMem hz_not, Finset.card_erase_add_one hj_mem]

/-- **Lemma 2 (Light-Light Closure to a `k`-Stable Matching)**:
If `μ` is acceptable, has all matched edges mutually active, and admits NO outgoing `HeavyStep`,
then `μ` reaches a `k`-stable matching via `VecKBlockingStep*` (greedily firing disjoint
light-light blocking pairs between single vertices without creating any new blocking pairs). -/
private theorem vecKReachable_stable_of_no_heavyStep {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} :
    ∀ (s : ℕ) (μ : Matching α), (singleVerts μ).card = s →
      IsAcceptable G μ →
      (∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank k s(x, μ.val x)) →
      (∀ ν : Matching α, ¬ HeavyStep G p.rank k μ ν) →
      ∃ μ' : Matching α, VecKReachable G p.rank k μ μ' ∧ IsVecKStable G p.rank k μ' := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro μ hs hacc hact hnoH
    by_cases hstab : IsVecKStable G p.rank k μ
    · exact ⟨μ, Relation.ReflTransGen.refl, hstab⟩
    · have hex : ∃ a b : α, IsVecKBlockingPair G p.rank k μ a b := by
        by_contra hnone
        push_neg at hnone
        exact hstab ⟨hacc, hnone⟩
      obtain ⟨a, b, hb⟩ := hex
      have hdeg_lt : G.degree a < 2 * k a ∧ G.degree b < 2 * k b := by
        constructor <;> by_contra hge <;> push_neg at hge
        · exact hnoH _ ⟨hacc, a, b, hb, Or.inl hge, rfl⟩
        · exact hnoH _ ⟨hacc, a, b, hb, Or.inr hge, rfl⟩
      have ha_sing : μ.val a = a := by
        by_contra hne
        have hact_a := isActiveEdge_symm (hact a hne)
        have hpos := p.rank_pos a b hb.1
        have h1 := hb.2.2.1
        have h2 := hact_a.2.1
        omega
      have hb_sing : μ.val b = b := by
        by_contra hne
        have hact_b := isActiveEdge_symm (hact b hne)
        have hpos := p.rank_pos b a hb.1.symm
        have h1 := hb.2.2.2
        have h2 := hact_b.2.1
        omega
      let ν := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
      have hstep : VecKBlockingStep G p.rank k μ ν := ⟨hacc, a, b, hb, rfl⟩
      have hacc_ν : IsAcceptable G ν := hstep.isAcceptable_right
      have hact_ab : IsActiveEdge G p.rank k s(a, b) := isActiveEdge_of_vecKBlockingPair p hacc hb
      have hν_other : ∀ z : α, z ≠ a → z ≠ b → ν.val z = μ.val z := by
        intro z hza hzb
        have hma : z ≠ μ.val a := by rwa [ha_sing]
        have hmb : z ≠ μ.val b := by rwa [hb_sing]
        exact blockingMove_apply_other μ _ _ hza hzb hma hmb
      have hact_ν : ∀ x : α, ν.val x ≠ x → IsActiveEdge G p.rank k s(x, ν.val x) := by
        intro x hne
        by_cases hxa : x = a
        · subst hxa; rw [blockingMove_apply_left]; exact hact_ab
        by_cases hxb : x = b
        · subst hxb; rw [blockingMove_apply_right, Sym2.eq_swap]; exact hact_ab
        · rw [hν_other x hxa hxb] at hne ⊢
          exact hact x hne
      have hrank_le : ∀ z : α, p.rank z (ν.val z) ≤ p.rank z (μ.val z) := by
        intro z
        by_cases hza : z = a
        · subst hza; rw [blockingMove_apply_left, ha_sing, p.rank_self]
          exact le_trans (p.rank_le z b hb.1) (Nat.le_succ _)
        by_cases hzb : z = b
        · subst hzb; rw [blockingMove_apply_right, hb_sing, p.rank_self]
          exact le_trans (p.rank_le z a hb.1.symm) (Nat.le_succ _)
        · rw [hν_other z hza hzb]
      have hnoH_ν : ∀ ρ : Matching α, ¬ HeavyStep G p.rank k ν ρ := by
        rintro ρ ⟨_, x, y, hb', hhe', _⟩
        have hμ_ne : μ.val x ≠ y := by
          intro hxy
          have hxa : x ≠ a := fun h => by
            subst h; rw [ha_sing] at hxy; exact G.ne_of_adj hb'.1 hxy
          have hxb : x ≠ b := fun h => by
            subst h; rw [hb_sing] at hxy; exact G.ne_of_adj hb'.1 hxy
          exact hb'.2.1 ((hν_other x hxa hxb).trans hxy)
        have hb_μ : IsVecKBlockingPair G p.rank k μ x y :=
          ⟨hb'.1, hμ_ne, le_trans hb'.2.2.1 (hrank_le x), le_trans hb'.2.2.2 (hrank_le y)⟩
        exact hnoH _ ⟨hacc, x, y, hb_μ, hhe', rfl⟩
      have hcard_lt : (singleVerts ν).card < s := by
        have h2 := singleVerts_card_of_both_single μ (G.ne_of_adj hb.1) hb.2.1 ha_sing hb_sing
        dsimp only [ν]; omega
      obtain ⟨μ', hreach', hstab'⟩ := ih (singleVerts ν).card hcard_lt ν rfl hacc_ν hact_ν hnoH_ν
      exact ⟨μ', Relation.ReflTransGen.head hstep hreach', hstab'⟩

/-- Generic sink SCC lemma for any relation `R` on a finite type `β`. -/
private theorem exists_sink_scc {β : Type*} [Fintype β] [DecidableEq β]
    (R : β → β → Prop) (x₀ : β) :
    ∃ S : Finset β, S.Nonempty ∧
      (∀ x ∈ S, Relation.ReflTransGen R x₀ x) ∧
      (∀ x ∈ S, ∀ y, R x y → y ∈ S) ∧
      (∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen R x y) := by
  classical
  let reach : β → Finset β := fun x => Finset.univ.filter fun y => Relation.ReflTransGen R x y
  have h0_mem : x₀ ∈ reach x₀ := by simp [reach, Relation.ReflTransGen.refl]
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    Finset.exists_min_image (reach x₀) (fun x => (reach x).card) ⟨x₀, h0_mem⟩
  refine ⟨reach xStar, ⟨xStar, by simp [reach, Relation.ReflTransGen.refl]⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hxStar_mem hx
    exact hxStar_mem.trans hx
  · intro x hx y hxy
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.tail hxy
  · intro x hx y hy
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hxStar_mem hx hy
    have hsub : reach x ⊆ reach xStar := by
      intro z hz
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hx.trans hz
    have hx_in0 : x ∈ reach x₀ := by
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxStar_mem.trans hx
    have hcard_ge : (reach xStar).card ≤ (reach x).card := hxStar_min x hx_in0
    have heq : reach x = reach xStar := Finset.eq_of_subset_of_card_le hsub hcard_ge
    have hy' : y ∈ reach x := by
      rw [heq]; simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]; exact hy
    simpa [reach] using hy'

/-- Vertices matched via a permanently locked `T-T` edge (`rank x (μ x) ≤ k x ∧ rank (μ x) x ≤ k (μ x)`). -/
private noncomputable def vecLockedVerts (rank : α → α → ℕ) (k : α → ℕ) (μ : Matching α) :
    Finset α :=
  open Classical in
  Finset.univ.filter fun x =>
    μ.val x ≠ x ∧ rank x (μ.val x) ≤ k x ∧ rank (μ.val x) x ≤ k (μ.val x)

private theorem vecLockedVerts_subset_of_step {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {μ ν : Matching α}
    (hstep : VecKBlockingStep G p.rank k μ ν) :
    vecLockedVerts p.rank k μ ⊆ vecLockedVerts p.rank k ν := by
  classical
  rcases hstep with ⟨_, i, j, hb, rfl⟩
  intro x hx
  simp only [vecLockedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have hnot_blk : ∀ a b, IsVecKBlockingPair G p.rank k μ a b → a ≠ x := by
    intro a b hab heq; subst heq
    have hpos := p.rank_pos a b hab.1
    have := hab.2.2.1; have := hx.2.1; omega
  have hxi : x ≠ i := (hnot_blk i j hb).symm
  have hxj : x ≠ j := (hnot_blk j i ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2 j]),
    hb.2.2.2, hb.2.2.1⟩).symm
  have hnot_blk_m : ∀ a b, IsVecKBlockingPair G p.rank k μ a b → a ≠ μ.val x := by
    intro a b hab heq
    rw [heq] at hab
    have hpos := p.rank_pos (μ.val x) b hab.1
    have h1 := hab.2.2.1
    rw [μ.2 x] at h1
    have := hx.2.2; omega
  have hmi : x ≠ μ.val i := fun h => hnot_blk_m i j hb (by rw [h, μ.2 i])
  have hmj : x ≠ μ.val j := fun h =>
    hnot_blk_m j i ⟨hb.1.symm, fun h' => hb.2.1 (by rw [← h', μ.2 j]), hb.2.2.2, hb.2.2.1⟩
      (by rw [h, μ.2 j])
  rw [blockingMove_apply_other μ _ _ hxi hxj hmi hmj]
  exact hx

private theorem vecLockedVerts_subset_of_reachable {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {μ ν : Matching α}
    (hreach : VecKReachable G p.rank k μ ν) :
    vecLockedVerts p.rank k μ ⊆ vecLockedVerts p.rank k ν := by
  induction hreach with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact ih.trans (vecLockedVerts_subset_of_step p hstep)

/-- A non-empty, closed, strongly connected component `S` of `HeavyStep` reachable from
`emptyMatching α` in which every state has an outgoing `HeavyStep`. -/
private structure IsHeavySinkSCC (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (k : α → ℕ) (S : Finset (Matching α)) : Prop where
  nonempty : S.Nonempty
  acc : ∀ μ ∈ S, IsAcceptable G μ
  act : ∀ μ ∈ S, ∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank k s(x, μ.val x)
  heavy_edge : ∀ μ ∈ S, ∀ x : α, μ.val x ≠ x →
    2 * k x ≤ G.degree x ∨ 2 * k (μ.val x) ≤ G.degree (μ.val x)
  closed : ∀ μ ∈ S, ∀ ν, HeavyStep G p.rank k μ ν → ν ∈ S
  conn : ∀ μ ∈ S, ∀ ν ∈ S, HeavyReachable G p.rank k μ ν
  has_step : ∀ μ ∈ S, ∃ ν, HeavyStep G p.rank k μ ν

private theorem IsHeavySinkSCC.lockedVerts_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} {S : Finset (Matching α)}
    (hS : IsHeavySinkSCC G p k S) {μ ν : Matching α} (hμ : μ ∈ S) (hν : ν ∈ S) :
    vecLockedVerts p.rank k μ = vecLockedVerts p.rank k ν :=
  Finset.Subset.antisymm
    (vecLockedVerts_subset_of_reachable p (hS.conn μ hμ ν hν).toVecKReachable)
    (vecLockedVerts_subset_of_reachable p (hS.conn ν hν μ hμ).toVecKReachable)

/-- **Magic Lemma on `IsHeavySinkSCC` under `deg x < 3 * k x`**:
If a matched vertex `x` participates in ANY `k`-blocking pair `(x, y)` at `μ ∈ S`,
then `p.rank x y ≤ k x` and `2 * k x ≤ G.degree x`. -/
private theorem IsHeavySinkSCC.rank_le_of_matched_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y)
    (hmatched : μ.val x ≠ x) :
    p.rank x y ≤ k x ∧ 2 * k x ≤ G.degree x := by
  have hact := isActiveEdge_symm (hS.act μ hμ x hmatched)
  have hd := hdeg x
  have hpos := p.rank_pos x y hb.1
  have h1 := hb.2.2.1
  have h2 := hact.2.1
  exact ⟨by omega, by omega⟩

/-- No `T-T` heavy-touched blocking pair can fire inside a heavy sink SCC `S`. -/
private theorem IsHeavySinkSCC.not_both_top_of_heavy_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ}
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y)
    (hhe : 2 * k x ≤ G.degree x ∨ 2 * k y ≤ G.degree y) :
    ¬ (p.rank x y ≤ k x ∧ p.rank y x ≤ k y) := by
  classical
  rintro ⟨hxy, hyx⟩
  let ν := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hstep : HeavyStep G p.rank k μ ν := ⟨hS.acc μ hμ, x, y, hb, hhe, rfl⟩
  have hν : ν ∈ S := hS.closed μ hμ ν hstep
  have hxν : x ∈ vecLockedVerts p.rank k ν := by
    simp only [vecLockedVerts, Finset.mem_filter, Finset.mem_univ, true_and, ν,
      blockingMove_apply_left]
    exact ⟨(G.ne_of_adj hb.1).symm, hxy, hyx⟩
  rw [← hS.lockedVerts_eq hμ hν] at hxν
  simp only [vecLockedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hxν
  have hpos := p.rank_pos x y hb.1
  have := hb.2.2.1; have := hxν.2.1; omega

/-- Under `deg v < 3 * k v`, EVERY `k`-blocking pair `(x, y)` at `μ ∈ S` has at least one single
endpoint (note: if both were matched, `x` already satisfies `2 * k x ≤ deg x`, making `(x, y)`
automatically a `HeavyStep` and a forbidden `T-T` edge!). -/
private theorem IsHeavySinkSCC.single_left_or_right {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y) :
    μ.val x = x ∨ μ.val y = y := by
  by_contra h
  push_neg at h
  obtain ⟨h1, hdx⟩ := hS.rank_le_of_matched_blocking hdeg hμ hb h.1
  have hb_sym : IsVecKBlockingPair G p.rank k μ y x :=
    ⟨hb.1.symm, fun heq => hb.2.1 (by rw [← heq, μ.2 y]), hb.2.2.2, hb.2.2.1⟩
  obtain ⟨h2, _⟩ := hS.rank_le_of_matched_blocking hdeg hμ hb_sym h.2
  exact hS.not_both_top_of_heavy_blocking hμ hb (Or.inl hdx) ⟨h1, h2⟩

/-- Under `deg v < 3 * k v`, `singleVerts` cardinality is constant across the heavy sink SCC `S`. -/
private theorem IsHeavySinkSCC.singleCount_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S)
    {μ ν : Matching α} (hμ : μ ∈ S) (hν : ν ∈ S) :
    (singleVerts μ).card = (singleVerts ν).card := by
  have hle : ∀ {a b : Matching α}, a ∈ S → HeavyReachable G p.rank k a b →
      (singleVerts b).card ≤ (singleVerts a).card := by
    intro a b ha hreach
    induction hreach with
    | refl => exact le_refl _
    | @tail c d hrc hstep ih =>
      have hc : c ∈ S := by
        clear ih hstep
        induction hrc with
        | refl => exact ha
        | tail _ hs ih' => exact hS.closed _ ih' _ hs
      rcases hstep with ⟨_, i, j, hb, _, rfl⟩
      rcases hS.single_left_or_right hdeg hc hb with hi | hj
      · by_cases hj' : c.val j = j
        · have h2 := singleVerts_card_of_both_single c (G.ne_of_adj hb.1) hb.2.1 hi hj'
          omega
        · have hsym : blockingMove c (G.ne_of_adj hb.1) hb.2.1 =
              blockingMove c (G.ne_of_adj hb.1.symm) (fun h => hb.2.1 (by rw [← h, c.2 j])) := by
            ext z; change blockingMoveFun c i j z = blockingMoveFun c j i z
            unfold blockingMoveFun
            have hij := G.ne_of_adj hb.1
            by_cases h1 : z = i <;> by_cases h2 : z = j <;> simp_all [or_comm]
          rw [hsym, singleVerts_card_of_one_single c _ _ hj' hi]
          exact ih
      · by_cases hi' : c.val i = i
        · have h2 := singleVerts_card_of_both_single c (G.ne_of_adj hb.1) hb.2.1 hi' hj
          omega
        · rw [singleVerts_card_of_one_single c _ _ hi' hj]
          exact ih
  exact le_antisymm (hle hν (hS.conn ν hν μ hμ)) (hle hμ (hS.conn μ hμ ν hν))

/-- No heavy-touched blocking pair in `S` can have both endpoints single. -/
private theorem IsHeavySinkSCC.not_both_single_of_heavy_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y)
    (hhe : 2 * k x ≤ G.degree x ∨ 2 * k y ≤ G.degree y) :
    ¬ (μ.val x = x ∧ μ.val y = y) := by
  rintro ⟨hx, hy⟩
  let ν := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hν : ν ∈ S := hS.closed μ hμ ν ⟨hS.acc μ hμ, x, y, hb, hhe, rfl⟩
  have hcard := singleVerts_card_of_both_single μ (G.ne_of_adj hb.1) hb.2.1 hx hy
  have heq := hS.singleCount_eq hdeg hμ hν
  dsimp only [ν] at heq; omega

/-- Every `(matched, single)` blocking pair `(x, y)` in `S` automatically has BOTH endpoints heavy,
`rank x y ≤ k x`, and `k y < rank y x`. -/
private theorem IsHeavySinkSCC.deg_bounds_of_matched_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y)
    (hx : μ.val x ≠ x) :
    p.rank x y ≤ k x ∧ k y < p.rank y x ∧ 2 * k x ≤ G.degree x ∧ 2 * k y ≤ G.degree y := by
  have hy : μ.val y = y := (hS.single_left_or_right hdeg hμ hb).resolve_left hx
  obtain ⟨hxy, hdx⟩ := hS.rank_le_of_matched_blocking hdeg hμ hb hx
  have hyx : k y < p.rank y x := by
    by_contra hle; push_neg at hle
    exact hS.not_both_top_of_heavy_blocking hμ hb (Or.inl hdx) ⟨hxy, hle⟩
  have hact_xy := isActiveEdge_symm (isActiveEdge_of_vecKBlockingPair p (hS.acc μ hμ) hb)
  have hdy : 2 * k y ≤ G.degree y := by have := hact_xy.2.2; omega
  exact ⟨hxy, hyx, hdx, hdy⟩

/-- In a heavy sink SCC `S` under `deg v < 3 * k v`, NO active edge touching `H_k(G)` can join
two simultaneously single vertices of any `μ ∈ S`. -/
private theorem IsHeavySinkSCC.not_active_of_both_single_heavy {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {u w : α} (hu : μ.val u = u) (hw : μ.val w = w)
    (hhe : 2 * k u ≤ G.degree u ∨ 2 * k w ≤ G.degree w) :
    ¬ IsActiveEdge G p.rank k s(u, w) := by
  intro hact
  obtain ⟨hadj, hru, hrw⟩ := isActiveEdge_symm hact
  have hneq : μ.val u ≠ w := by rw [hu]; exact G.ne_of_adj hadj
  have hb : IsVecKBlockingPair G p.rank k μ u w :=
    ⟨hadj, hneq, by rw [hu, p.rank_self]; exact hru, by rw [hw, p.rank_self]; exact hrw⟩
  exact hS.not_both_single_of_heavy_blocking hdeg hμ hb hhe ⟨hu, hw⟩

end HeavyDynamics

section HeavySingleHoleSCC

variable {α : Type*} [Fintype α] [DecidableEq α]

private def isMovOn (T : Finset (Matching α)) (x : α) : Prop :=
  (∃ μ ∈ T, μ.val x = x) ∧ (∃ μ ∈ T, μ.val x ≠ x)

private def isSingOn (T : Finset (Matching α)) (x : α) : Prop :=
  ∀ μ ∈ T, μ.val x = x

private def isFixOn (T : Finset (Matching α)) (x : α) : Prop :=
  ∃ y : α, y ≠ x ∧ ∀ μ ∈ T, μ.val x = y

omit [Fintype α] in
private theorem exists_first_partner_change {R : Matching α → Matching α → Prop}
    {μ₁ μ₂ : Matching α} (hreach : Relation.ReflTransGen R μ₁ μ₂)
    {x y : α} (h1 : μ₁.val x = y) (h2 : μ₂.val x ≠ y) :
    ∃ a b : Matching α, R a b ∧ a.val x = y ∧ b.val x ≠ y := by
  induction hreach with
  | refl => exact absurd h1 h2
  | @tail c d _ hcd ih =>
    by_cases hc : c.val x = y
    · exact ⟨c, d, hcd, hc, h2⟩
    · exact ih hc

omit [Fintype α] [DecidableEq α] in
private theorem blockingPair_symm {G : SimpleGraph α} {rank : α → α → ℕ} {k : α → ℕ}
    {μ : Matching α} {i j : α} (hb : IsVecKBlockingPair G rank k μ i j) :
    IsVecKBlockingPair G rank k μ j i :=
  ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2 j]), hb.2.2.2, hb.2.2.1⟩

omit [Fintype α] in
private theorem blockingMove_symm (μ : Matching α) {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2 j])) := by
  ext z; change blockingMoveFun μ i j z = blockingMoveFun μ j i z
  unfold blockingMoveFun
  by_cases h1 : z = i <;> by_cases h2 : z = j <;> simp_all [or_comm]

/-- **Sub-SCC Partition Lemma on `IsHeavySinkSCC`**:
For any strongly connected sub-component `T ⊆ S` under a sub-relation `R` of `HeavyStep`,
every vertex is either moving, permanently single, or permanently matched on `T`, and every
moving vertex has `2 * k x ≤ G.degree x`. -/
private theorem heavy_sub_scc_partition {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S T : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S) (hTS : ∀ μ ∈ T, μ ∈ S)
    (R : Matching α → Matching α → Prop)
    (hR : ∀ a b, R a b → a ∈ T ∧ b ∈ T ∧ HeavyStep G p.rank k a b)
    (hT_conn : ∀ a ∈ T, ∀ b ∈ T, Relation.ReflTransGen R a b) :
    (∀ x : α, isMovOn T x ∨ isSingOn T x ∨ isFixOn T x) ∧
    (∀ x : α, isMovOn T x → 2 * k x ≤ G.degree x) := by
  have hpart : ∀ x : α, isMovOn T x ∨ isSingOn T x ∨ isFixOn T x := by
    intro x
    by_cases hsing : isSingOn T x
    · exact Or.inr (Or.inl hsing)
    by_cases hfix : isFixOn T x
    · exact Or.inr (Or.inr hfix)
    left
    simp only [isSingOn, not_forall] at hsing
    obtain ⟨μ₁, hμ₁T, hμ₁_ne⟩ := hsing
    refine ⟨?_, ⟨μ₁, hμ₁T, hμ₁_ne⟩⟩
    have hex₂ : ∃ μ₂ ∈ T, μ₂.val x ≠ μ₁.val x := by
      by_contra hall; push_neg at hall
      exact hfix ⟨μ₁.val x, hμ₁_ne, hall⟩
    obtain ⟨μ₂, hμ₂T, hμ₂_ne⟩ := hex₂
    obtain ⟨a, b, hab, ha_x, hb_x⟩ :=
      exists_first_partner_change (hT_conn μ₁ hμ₁T μ₂ hμ₂T) rfl hμ₂_ne
    obtain ⟨haT, hbT, hstep⟩ := hR a b hab
    by_cases hb_sing : b.val x = x
    · exact ⟨b, hbT, hb_sing⟩
    · rcases hstep with ⟨_, i, j, hb_ij, _, rfl⟩
      have haS : a ∈ S := hTS a haT
      have hrank_le : p.rank x ((blockingMove a (G.ne_of_adj hb_ij.1) hb_ij.2.1).val x) ≤ k x := by
        by_cases hxi : x = i
        · subst hxi
          rw [blockingMove_apply_left]
          exact (hS.rank_le_of_matched_blocking hdeg haS hb_ij (ha_x.trans_ne hμ₁_ne)).1
        by_cases hxj : x = j
        · subst hxj
          rw [blockingMove_apply_right]
          exact (hS.rank_le_of_matched_blocking hdeg haS (blockingPair_symm hb_ij)
            (ha_x.trans_ne hμ₁_ne)).1
        by_cases hmi : x = a.val i
        · exfalso; apply hb_sing; change blockingMoveFun a i j x = x
          rw [hmi] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
        by_cases hmj : x = a.val j
        · exfalso; apply hb_sing; change blockingMoveFun a i j x = x
          rw [hmj] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
        · exfalso; apply hb_x
          rw [blockingMove_apply_other a _ _ hxi hxj hmi hmj, ha_x]
      let y := (blockingMove a (G.ne_of_adj hb_ij.1) hb_ij.2.1).val x
      have hy_ne : μ₁.val x ≠ y := Ne.symm hb_x
      obtain ⟨c, d, hcd, hc_x, hd_x⟩ :=
        exists_first_partner_change (hT_conn _ hbT μ₁ hμ₁T) rfl hy_ne
      obtain ⟨hcT, hdT, hstep2⟩ := hR c d hcd
      rcases hstep2 with ⟨_, i', j', hb2, _, rfl⟩
      have hnot_ep : ∀ u v, IsVecKBlockingPair G p.rank k c u v → u ≠ x := by
        intro u v huv heq; subst heq
        have hpos := p.rank_pos u v huv.1
        have h1 := huv.2.2.1
        rw [hc_x] at h1
        omega
      have hxi' : x ≠ i' := (hnot_ep i' j' hb2).symm
      have hxj' : x ≠ j' := (hnot_ep j' i' (blockingPair_symm hb2)).symm
      by_cases hmi' : x = c.val i'
      · refine ⟨blockingMove c (G.ne_of_adj hb2.1) hb2.2.1, hdT, ?_⟩
        change blockingMoveFun c i' j' x = x
        rw [hmi'] at hxi' hxj' ⊢; simp [blockingMoveFun, hxi', hxj']
      by_cases hmj' : x = c.val j'
      · refine ⟨blockingMove c (G.ne_of_adj hb2.1) hb2.2.1, hdT, ?_⟩
        change blockingMoveFun c i' j' x = x
        rw [hmj'] at hxi' hxj' ⊢; simp [blockingMoveFun, hxi', hxj']
      · exfalso; apply hd_x
        rw [blockingMove_apply_other c _ _ hxi' hxj' hmi' hmj', hc_x]
  have hheavy : ∀ x : α, isMovOn T x → 2 * k x ≤ G.degree x := by
    rintro x ⟨⟨μ₁, hμ₁T, hμ₁_eq⟩, ⟨μ₂, hμ₂T, hμ₂_ne⟩⟩
    obtain ⟨a, b, hab, ha_x, hb_x⟩ :=
      exists_first_partner_change (hT_conn μ₁ hμ₁T μ₂ hμ₂T) hμ₁_eq hμ₂_ne
    obtain ⟨haT, _, hstep⟩ := hR a b hab
    rcases hstep with ⟨_, i, j, hb, hhe_ij, rfl⟩
    have haS : a ∈ S := hTS a haT
    by_cases hxi : x = i
    · subst hxi
      have hj_ne : a.val j ≠ j := fun hj =>
        hS.not_both_single_of_heavy_blocking hdeg haS hb hhe_ij ⟨ha_x, hj⟩
      exact (hS.deg_bounds_of_matched_blocking hdeg haS (blockingPair_symm hb) hj_ne).2.2.2
    by_cases hxj : x = j
    · subst hxj
      have hi_ne : a.val i ≠ i := fun hi =>
        hS.not_both_single_of_heavy_blocking hdeg haS hb hhe_ij ⟨hi, ha_x⟩
      exact (hS.deg_bounds_of_matched_blocking hdeg haS hb hi_ne).2.2.2
    · exfalso; apply hb_x
      have hmi : x ≠ a.val i := fun h => by
        have : a.val x = i := by rw [h, a.2 i]
        exact hxi (ha_x.symm.trans this)
      have hmj : x ≠ a.val j := fun h => by
        have : a.val x = j := by rw [h, a.2 j]
        exact hxj (ha_x.symm.trans this)
      rw [blockingMove_apply_other a _ _ hxi hxj hmi hmj, ha_x]
  exact ⟨hpart, hheavy⟩

/-- Every moving vertex on `S` itself satisfies `2 * k x ≤ G.degree x`. -/
private theorem IsHeavySinkSCC.heavy_of_isMov {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S) {x : α} (hmov : isMovOn S x) :
    2 * k x ≤ G.degree x := by
  let RS : Matching α → Matching α → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ HeavyStep G p.rank k a b
  have hRS_conn : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen RS a b := by
    intro a ha b hb
    have hpath := hS.conn a ha b hb
    clear hb
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d hrc hcd ih =>
      have hcS : c ∈ S := by
        clear ih hcd
        induction hrc with
        | refl => exact ha
        | tail _ hs ih' => exact hS.closed _ ih' _ hs
      exact ih.tail ⟨hcS, hS.closed c hcS d hcd, hcd⟩
  exact (heavy_sub_scc_partition hdeg hS (fun _ h => h) RS (fun _ _ h => h) hRS_conn).2 x hmov

/-- **Stuck-Hole Permanence on `IsHeavySinkSCC`**:
Because any moving hole `h` satisfies `2 * k h ≤ G.degree h`, every blocking pair `(w, h)`
involving `h` is automatically a `HeavyStep`, so `h` can never be stuck. -/
private theorem IsHeavySinkSCC.exists_blocking_into_hole {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {h : α} (hmov : isMovOn S h) (hh : μ.val h = h) :
    ∃ x : α, IsVecKBlockingPair G p.rank k μ x h ∧ μ.val x ≠ x := by
  have hh_heavy : 2 * k h ≤ G.degree h := hS.heavy_of_isMov hdeg hmov
  by_contra hstuck
  push_neg at hstuck
  have hno_blk : ∀ x : α, ¬ IsVecKBlockingPair G p.rank k μ x h := by
    intro x hbx
    exact hS.not_both_single_of_heavy_blocking hdeg hμ hbx (Or.inr hh_heavy) ⟨hstuck x hbx, hh⟩
  have hperm : ∀ ν : Matching α, HeavyReachable G p.rank k μ ν →
      ν ∈ S ∧ ν.val h = h ∧ ∀ w : α, ¬ IsVecKBlockingPair G p.rank k ν w h := by
    intro ν hreach
    induction hreach with
    | refl => exact ⟨hμ, hh, hno_blk⟩
    | @tail a b _ hstep ih =>
      obtain ⟨haS, hah, hano⟩ := ih
      have hbS : b ∈ S := hS.closed a haS b hstep
      rcases hstep with ⟨_, i₀, j₀, hb₀, hhe₀, rfl⟩
      have hcanon : ∃ i j : α, ∃ hb : IsVecKBlockingPair G p.rank k a i j,
          a.val i ≠ i ∧ a.val j = j ∧
          blockingMove a (G.ne_of_adj hb₀.1) hb₀.2.1 =
          blockingMove a (G.ne_of_adj hb.1) hb.2.1 := by
        rcases hS.single_left_or_right hdeg haS hb₀ with hi | hj
        · have hj_ne : a.val j₀ ≠ j₀ := fun hj =>
            hS.not_both_single_of_heavy_blocking hdeg haS hb₀ hhe₀ ⟨hi, hj⟩
          exact ⟨j₀, i₀, blockingPair_symm hb₀, hj_ne, hi, blockingMove_symm a _ _⟩
        · have hi_ne : a.val i₀ ≠ i₀ := fun hi =>
            hS.not_both_single_of_heavy_blocking hdeg haS hb₀ hhe₀ ⟨hi, hj⟩
          exact ⟨i₀, j₀, hb₀, hi_ne, hj, rfl⟩
      obtain ⟨i, j, hb, hi_ne, hj_eq, hbm_eq⟩ := hcanon
      rw [hbm_eq] at hbS ⊢
      let b' := blockingMove a (G.ne_of_adj hb.1) hb.2.1
      have hhi : h ≠ i := fun heq => hi_ne (heq ▸ hah)
      have hhj : h ≠ j := fun heq => hano i (heq ▸ hb)
      have hmi : h ≠ a.val i := fun heq => by
        have : a.val h = i := by rw [heq, a.2 i]
        exact hhi (hah.symm.trans this)
      have hmj : h ≠ a.val j := by rwa [hj_eq]
      have hbh : b'.val h = h := by
        rw [blockingMove_apply_other a _ _ hhi hhj hmi hmj, hah]
      refine ⟨hbS, hbh, ?_⟩
      intro w hbw
      by_cases hwi : w = i
      · subst hwi
        have hrk := (hS.rank_le_of_matched_blocking hdeg haS hb hi_ne).1
        have hpos := p.rank_pos w h hbw.1
        have h1 := hbw.2.2.1
        simp only [blockingMove_apply_left] at h1
        omega
      by_cases hwj : w = j
      · subst hwj
        have hact := isActiveEdge_of_vecKBlockingPair p (hS.acc b' hbS) hbw
        exact hS.not_active_of_both_single_heavy hdeg haS hj_eq hah (Or.inr hh_heavy) hact
      by_cases hwmi : w = a.val i
      · have hbw_sing : b'.val w = w := by
          change blockingMoveFun a i j w = w
          rw [hwmi] at hwi hwj ⊢; simp [blockingMoveFun, hwi, hwj]
        exact hS.not_both_single_of_heavy_blocking hdeg hbS hbw (Or.inr hh_heavy) ⟨hbw_sing, hbh⟩
      · have hwmj : w ≠ a.val j := by rwa [hj_eq]
        have hbw_eq : b'.val w = a.val w :=
          blockingMove_apply_other a _ _ hwi hwj hwmi hwmj
        dsimp only [b'] at hbw_eq hbh
        have hbw2 := hbw.2.2.2
        rw [hbh] at hbw2
        apply hano w
        exact ⟨hbw.1, by rw [← hbw_eq]; exact hbw.2.1, by rw [← hbw_eq]; exact hbw.2.2.1,
          by rw [hah]; exact hbw2⟩
  obtain ⟨_, ⟨ν, hνS, hν_ne⟩⟩ := hmov
  exact hν_ne (hperm ν (hS.conn μ hμ ν hνS)).2.1

/-- **Single-Hole Heavy Sink SCC Reduction**:
Inside any heavy sink SCC `S` under `deg v < 3 * k v`, there exists a sub-SCC `S₁ ⊆ S` under
`HeavyStep` keeping frozen holes `H'` single, with a unique moving hole at every `μ ∈ S₁`. -/
private theorem IsHeavySinkSCC.exists_singleHole_scc {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsHeavySinkSCC G p k S) :
    ∃ (S₁ : Finset (Matching α)) (R₁ : Matching α → Matching α → Prop),
      S₁.Nonempty ∧
      (∀ μ ∈ S₁, μ ∈ S) ∧
      (∀ a b, R₁ a b → a ∈ S₁ ∧ b ∈ S₁ ∧ HeavyStep G p.rank k a b) ∧
      (∀ μ ∈ S₁, ∃! h : α, isMovOn S₁ h ∧ μ.val h = h) ∧
      (∀ μ ∈ S₁, ∀ h : α, isMovOn S₁ h → μ.val h = h →
        ∃ (x : α) (hb : IsVecKBlockingPair G p.rank k μ x h),
          μ.val x ≠ x ∧ R₁ μ (blockingMove μ (G.ne_of_adj hb.1) hb.2.1)) ∧
      (∀ x : α, isMovOn S₁ x ∨ isSingOn S₁ x ∨ isFixOn S₁ x) ∧
      (∀ x : α, isMovOn S₁ x → 2 * k x ≤ G.degree x) := by
  classical
  obtain ⟨μ₀, hμ₀S⟩ := hS.nonempty
  obtain ⟨ν₀, hstep₀⟩ := hS.has_step μ₀ hμ₀S
  rcases hstep₀ with ⟨_, i₀, j₀, hb₀, hhe₀, rfl⟩
  have hex_bp : ∃ x h, IsVecKBlockingPair G p.rank k μ₀ x h ∧
      (2 * k x ≤ G.degree x ∨ 2 * k h ≤ G.degree h) ∧ μ₀.val x ≠ x ∧ μ₀.val h = h := by
    rcases hS.single_left_or_right hdeg hμ₀S hb₀ with hi | hj
    · have hj_ne : μ₀.val j₀ ≠ j₀ := fun hj =>
        hS.not_both_single_of_heavy_blocking hdeg hμ₀S hb₀ hhe₀ ⟨hi, hj⟩
      exact ⟨j₀, i₀, blockingPair_symm hb₀, hhe₀.symm, hj_ne, hi⟩
    · have hi_ne : μ₀.val i₀ ≠ i₀ := fun hi =>
        hS.not_both_single_of_heavy_blocking hdeg hμ₀S hb₀ hhe₀ ⟨hi, hj⟩
      exact ⟨i₀, j₀, hb₀, hhe₀, hi_ne, hj⟩
  obtain ⟨x₀, h₀, hb0, hhe0, _, hh₀_sing⟩ := hex_bp
  have hh₀_mov : isMovOn S h₀ := by
    refine ⟨⟨μ₀, hμ₀S, hh₀_sing⟩, ⟨blockingMove μ₀ (G.ne_of_adj hb0.1) hb0.2.1,
      hS.closed μ₀ hμ₀S _ ⟨hS.acc μ₀ hμ₀S, x₀, h₀, hb0, hhe0, rfl⟩, ?_⟩⟩
    rw [blockingMove_apply_right]; exact G.ne_of_adj hb0.1
  let H' : Finset α := Finset.univ.filter fun w => isMovOn S w ∧ μ₀.val w = w ∧ w ≠ h₀
  let Step0 : Matching α → Matching α → Prop := fun a b =>
    a ∈ S ∧ b ∈ S ∧ HeavyStep G p.rank k a b ∧ ∀ w ∈ H', b.val w = w
  have hinv_step0 : ∀ μ : Matching α, Relation.ReflTransGen Step0 μ₀ μ →
      μ ∈ S ∧ (∀ w ∈ H', μ.val w = w) ∧ ∃! h : α, isMovOn S h ∧ μ.val h = h ∧ h ∉ H' := by
    intro μ hreach
    induction hreach with
    | refl =>
      refine ⟨hμ₀S, fun w hw => (Finset.mem_filter.mp hw).2.2.1,
        ⟨h₀, ⟨hh₀_mov, hh₀_sing, by simp [H']⟩, ?_⟩⟩
      rintro w ⟨hw_mov, hw_sing, hw_not⟩
      by_contra hne
      exact hw_not (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_mov, hw_sing, hne⟩)
    | @tail a b _ hstep ih =>
      obtain ⟨haS, haH', ⟨h_a, ⟨hha_mov, hha_sing, hha_not⟩, hha_uniq⟩⟩ := ih
      obtain ⟨_, hbS, hblk, hbH'⟩ := hstep
      refine ⟨hbS, hbH', ?_⟩
      rcases hblk with ⟨_, i1, j1, hb_ij, hhe_ij, rfl⟩
      have hcanon : ∃ i j : α, ∃ hb : IsVecKBlockingPair G p.rank k a i j,
          a.val i ≠ i ∧ a.val j = j ∧
          blockingMove a (G.ne_of_adj hb_ij.1) hb_ij.2.1 =
          blockingMove a (G.ne_of_adj hb.1) hb.2.1 := by
        rcases hS.single_left_or_right hdeg haS hb_ij with hi | hj
        · have hj_ne : a.val j1 ≠ j1 := fun hj =>
            hS.not_both_single_of_heavy_blocking hdeg haS hb_ij hhe_ij ⟨hi, hj⟩
          exact ⟨j1, i1, blockingPair_symm hb_ij, hj_ne, hi, blockingMove_symm a _ _⟩
        · have hi_ne : a.val i1 ≠ i1 := fun hi =>
            hS.not_both_single_of_heavy_blocking hdeg haS hb_ij hhe_ij ⟨hi, hj⟩
          exact ⟨i1, j1, hb_ij, hi_ne, hj, rfl⟩
      obtain ⟨i, j, hb, hi_ne, hj_eq, hbm_eq⟩ := hcanon
      rw [hbm_eq] at hbS hbH' ⊢
      let b' := blockingMove a (G.ne_of_adj hb.1) hb.2.1
      have hj_mov : isMovOn S j := ⟨⟨a, haS, hj_eq⟩,
        ⟨b', hbS, by simp [b', G.ne_of_adj hb.1]⟩⟩
      have hj_notH' : j ∉ H' := fun hjH => by
        have := hbH' j hjH
        simp [G.ne_of_adj hb.1] at this
      have hj_eq_ha : j = h_a := hha_uniq j ⟨hj_mov, hj_eq, hj_notH'⟩
      let z := a.val i
      have hzi : z ≠ i := hi_ne
      have hzj : z ≠ j := hb.2.1
      have hz_sing : b'.val z = z := by
        change blockingMoveFun a i j z = z
        simp [blockingMoveFun, hzi, hzj, z]
      have hz_mov : isMovOn S z := ⟨⟨b', hbS, hz_sing⟩,
        ⟨a, haS, by dsimp only [z]; rw [a.2 i]; exact hi_ne.symm⟩⟩
      have hz_notH' : z ∉ H' := fun hzH => by
        have := haH' z hzH
        dsimp only [z] at this; rw [a.2 i] at this; exact hi_ne this.symm
      refine ⟨z, ⟨hz_mov, hz_sing, hz_notH'⟩, ?_⟩
      rintro w ⟨hw_mov, hw_sing, hw_notH'⟩
      by_contra hwz
      have hwi : w ≠ i := fun h => by subst h; simp [(G.ne_of_adj hb.1).symm] at hw_sing
      have hwj : w ≠ j := fun h => by subst h; simp [G.ne_of_adj hb.1] at hw_sing
      have hwmj : w ≠ a.val j := by rwa [hj_eq]
      have haw : a.val w = w := by
        rw [blockingMove_apply_other a _ _ hwi hwj hwz hwmj] at hw_sing
        exact hw_sing
      have hw_eq_ha : w = h_a := hha_uniq w ⟨hw_mov, haw, hw_notH'⟩
      exact hwj (hw_eq_ha.trans hj_eq_ha.symm)
  obtain ⟨S₁, hS₁_ne, hS₁_reach0, hS₁_closed0, hS₁_conn0⟩ := exists_sink_scc Step0 μ₀
  have hS₁_sub : ∀ μ ∈ S₁, μ ∈ S := fun μ hμ => (hinv_step0 μ (hS₁_reach0 μ hμ)).1
  let R₁ : Matching α → Matching α → Prop := fun a b => a ∈ S₁ ∧ b ∈ S₁ ∧ Step0 a b
  have hR₁_conn : ∀ a ∈ S₁, ∀ b ∈ S₁, Relation.ReflTransGen R₁ a b := by
    intro a ha b hb
    have hpath := hS₁_conn0 a ha b hb
    clear hb
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d hrc hcd ih =>
      have hcS₁ : c ∈ S₁ := by
        clear ih hcd
        induction hrc with
        | refl => exact ha
        | tail _ hs ih' => exact hS₁_closed0 _ ih' _ hs
      have hdS₁ : d ∈ S₁ := hS₁_closed0 c hcS₁ d hcd
      exact ih.tail ⟨hcS₁, hdS₁, hcd⟩
  obtain ⟨hpart₁, hheavy₁⟩ := heavy_sub_scc_partition hdeg hS hS₁_sub R₁
    (fun a b h => ⟨h.1, h.2.1, h.2.2.2.2.1⟩) hR₁_conn
  have hstep_into : ∀ μ ∈ S₁, ∀ h : α, isMovOn S h → μ.val h = h → h ∉ H' →
      ∃ (x : α) (hb : IsVecKBlockingPair G p.rank k μ x h),
        μ.val x ≠ x ∧ R₁ μ (blockingMove μ (G.ne_of_adj hb.1) hb.2.1) := by
    intro μ hμS₁ h hh_mov hh_sing hh_notH'
    have hμS : μ ∈ S := hS₁_sub μ hμS₁
    obtain ⟨x, hb, hx_ne⟩ := hS.exists_blocking_into_hole hdeg hμS hh_mov hh_sing
    have hh_he : 2 * k h ≤ G.degree h := hS.heavy_of_isMov hdeg hh_mov
    let ν := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
    have hblk : HeavyStep G p.rank k μ ν := ⟨hS.acc μ hμS, x, h, hb, Or.inr hh_he, rfl⟩
    have hνS : ν ∈ S := hS.closed μ hμS ν hblk
    have hνH' : ∀ w ∈ H', ν.val w = w := by
      intro w hwH'
      have hμw : μ.val w = w := (hinv_step0 μ (hS₁_reach0 μ hμS₁)).2.1 w hwH'
      have hwx : w ≠ x := fun heq => hx_ne (heq ▸ hμw)
      have hwh : w ≠ h := fun heq => hh_notH' (heq ▸ hwH')
      have hwmx : w ≠ μ.val x := fun heq => by
        have : μ.val w = x := by rw [heq, μ.2 x]
        exact hwx (hμw.symm.trans this)
      have hwmh : w ≠ μ.val h := by rwa [hh_sing]
      rw [blockingMove_apply_other μ _ _ hwx hwh hwmx hwmh, hμw]
    have hstep0 : Step0 μ ν := ⟨hμS, hνS, hblk, hνH'⟩
    have hνS₁ : ν ∈ S₁ := hS₁_closed0 μ hμS₁ ν hstep0
    exact ⟨x, hb, hx_ne, ⟨hμS₁, hνS₁, hstep0⟩⟩
  have huniq₁ : ∀ μ ∈ S₁, ∃! h : α, isMovOn S₁ h ∧ μ.val h = h := by
    intro μ hμS₁
    obtain ⟨_, _, ⟨h, ⟨hh_movS, hh_sing, hh_notH'⟩, hh_uniq⟩⟩ :=
      hinv_step0 μ (hS₁_reach0 μ hμS₁)
    obtain ⟨x, hb, _, hR1⟩ := hstep_into μ hμS₁ h hh_movS hh_sing hh_notH'
    have hh_mov1 : isMovOn S₁ h := ⟨⟨μ, hμS₁, hh_sing⟩,
      ⟨blockingMove μ (G.ne_of_adj hb.1) hb.2.1, hR1.2.1, by simp [G.ne_of_adj hb.1]⟩⟩
    refine ⟨h, ⟨hh_mov1, hh_sing⟩, ?_⟩
    rintro w ⟨hw_mov1, hw_sing⟩
    have hw_movS : isMovOn S w := ⟨⟨μ, hS₁_sub μ hμS₁, hw_sing⟩,
      let ⟨ν, hνS₁, hν_ne⟩ := hw_mov1.2; ⟨ν, hS₁_sub ν hνS₁, hν_ne⟩⟩
    have hw_notH' : w ∉ H' := fun hwH' => by
      obtain ⟨ν, hνS₁, hν_ne⟩ := hw_mov1.2
      exact hν_ne ((hinv_step0 ν (hS₁_reach0 ν hνS₁)).2.1 w hwH')
    exact hh_uniq w ⟨hw_movS, hw_sing, hw_notH'⟩
  refine ⟨S₁, R₁, hS₁_ne, hS₁_sub, fun a b h => ⟨h.1, h.2.1, h.2.2.2.2.1⟩,
    huniq₁, ?_, hpart₁, hheavy₁⟩
  intro μ hμS₁ h hh_mov1 hh_sing
  have hh_movS : isMovOn S h := ⟨⟨μ, hS₁_sub μ hμS₁, hh_sing⟩,
    let ⟨ν, hνS₁, hν_ne⟩ := hh_mov1.2; ⟨ν, hS₁_sub ν hνS₁, hν_ne⟩⟩
  have hh_notH' : h ∉ H' := fun hhH' => by
    obtain ⟨ν, hνS₁, hν_ne⟩ := hh_mov1.2
    exact hν_ne ((hinv_step0 ν (hS₁_reach0 ν hνS₁)).2.1 h hhH')
  exact hstep_into μ hμS₁ h hh_movS hh_sing hh_notH'

end HeavySingleHoleSCC

section HeavyWalkExtraction

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem card_filter_rank_tail_le {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (u : α) (t : ℕ) :
    ((G.neighborFinset u).filter fun w => G.degree u + 1 < p.rank u w + t).card ≤ t - 1 := by
  classical
  let F := (G.neighborFinset u).filter fun w => G.degree u + 1 < p.rank u w + t
  change F.card ≤ t - 1
  by_cases ht : t = 0
  · subst ht
    have hF : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hwN, hgt⟩ := Finset.mem_filter.mp hw
      have hle := p.rank_le u w ((SimpleGraph.mem_neighborFinset G u w).mp hwN)
      omega
    rw [hF]; simp
  · have hcard_eq : (F.image (p.rank u)).card = F.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have haN : G.Adj u a := (SimpleGraph.mem_neighborFinset G u a).mp (Finset.mem_filter.mp ha).1
      have hbN : G.Adj u b := (SimpleGraph.mem_neighborFinset G u b).mp (Finset.mem_filter.mp hb).1
      exact p.rank_inj u a b haN hbN hab
    have hsub : F.image (p.rank u) ⊆ Finset.Icc (G.degree u + 2 - t) (G.degree u) := by
      intro r hr
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hwN, hw_gt⟩ := Finset.mem_filter.mp hw
      have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hwN
      have hle := p.rank_le u w hadj
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    have hle_icc := Finset.card_le_card hsub
    rw [hcard_eq, Nat.card_Icc] at hle_icc
    omega

private noncomputable def restrictOutside (μ : Matching α) (C : Finset α)
    (hC : ∀ u ∈ C, μ.val u ∈ C) : Matching α := by
  classical
  let f : α → α := fun x => if x ∈ C then x else μ.val x
  have hinv : Function.Involutive f := by
    intro x
    dsimp only [f]
    by_cases hx : x ∈ C
    · simp [hx]
    · have hmx : μ.val x ∉ C := fun hm => hx (by simpa [μ.2 x] using hC (μ.val x) hm)
      simp [hx, hmx, μ.2 x]
  exact ⟨hinv.toPerm _, hinv⟩

omit [Fintype α] in
private theorem restrictOutside_isAcceptable {G : SimpleGraph α} {μ : Matching α}
    (hacc : IsAcceptable G μ) (C : Finset α) (hC : ∀ u ∈ C, μ.val u ∈ C) :
    IsAcceptable G (restrictOutside μ C hC) := by
  classical
  intro x
  change (if x ∈ C then x else μ.val x) = x ∨ G.Adj x (if x ∈ C then x else μ.val x)
  by_cases hx : x ∈ C
  · left; simp [hx]
  · simp [hx]; exact hacc x

/-- **Main Heavy-Matching Extraction Lemma (`deg v < 3 * k v`)**:
Whenever `∀ v, G.degree v < 3 * k v` and a strict profile `p` has NO `k`-stable matching
reachable from `emptyMatching α`, `G` admits a heavy-matching cut-cover induced odd cycle
(`VecCutCoverHeavyM G k`). -/
private theorem exists_vecCutCoverHeavyM_of_not_empty_reachable_stable
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hdeg : ∀ v, G.degree v < 3 * k v)
    (p : GraphProfile G)
    (hno : ∀ μ : Matching α, VecKReachable G p.rank k (emptyMatching α) μ → ¬ IsVecKStable G p.rank k μ) :
    VecCutCoverHeavyM G k := by
  classical
  -- Step 1: Extract a `HeavyStep`-sink SCC `S` reachable from `emptyMatching α`.
  obtain ⟨S, hS_ne, hS_reach, hS_closed, hS_conn⟩ :=
    exists_sink_scc (HeavyStep G p.rank k) (emptyMatching α)
  have hS_inv : ∀ μ ∈ S,
      IsAcceptable G μ ∧
      (∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank k s(x, μ.val x)) ∧
      (∀ x : α, μ.val x ≠ x → 2 * k x ≤ G.degree x ∨ 2 * k (μ.val x) ≤ G.degree (μ.val x)) :=
    fun μ hμ => heavyReachable_invariants p (hS_reach μ hμ)
  have hS_has_step : ∀ μ ∈ S, ∃ ν, HeavyStep G p.rank k μ ν := by
    intro μ hμ
    by_contra hnone
    push_neg at hnone
    obtain ⟨hacc, hact, _⟩ := hS_inv μ hμ
    obtain ⟨μ', hreach', hstab'⟩ :=
      vecKReachable_stable_of_no_heavyStep p (singleVerts μ).card μ rfl hacc hact hnone
    exact hno μ' ((HeavyReachable.toVecKReachable (hS_reach μ hμ)).trans hreach') hstab'
  have hS : IsHeavySinkSCC G p k S :=
    ⟨hS_ne, fun μ hμ => (hS_inv μ hμ).1, fun μ hμ => (hS_inv μ hμ).2.1,
     fun μ hμ => (hS_inv μ hμ).2.2, hS_closed, hS_conn, hS_has_step⟩
  -- Step 2: Reduce to a single-hole heavy sink SCC `S₁ ⊆ S`.
  obtain ⟨S₁, R₁, hS₁_ne, hS₁_sub, hR₁, huniq₁, hstep₁, hpart₁, hheavy₁⟩ :=
    hS.exists_singleHole_scc hdeg
  -- Step 3: Build an infinite single-hole walk `(μSeq n, hSeq n, xSeq n)` inside `S₁`.
  let St := {μ : Matching α // μ ∈ S₁}
  let holeOf : St → α := fun s => Classical.choose (huniq₁ s.1 s.2)
  have hhole_spec : ∀ s : St, isMovOn S₁ (holeOf s) ∧ s.1.val (holeOf s) = holeOf s :=
    fun s => (Classical.choose_spec (huniq₁ s.1 s.2)).1
  have hhole_uniq : ∀ (s : St) (w : α), isMovOn S₁ w → s.1.val w = w → w = holeOf s :=
    fun s w h1 h2 => (Classical.choose_spec (huniq₁ s.1 s.2)).2 w ⟨h1, h2⟩
  let moverOf : St → α := fun s =>
    Classical.choose (hstep₁ s.1 s.2 (holeOf s) (hhole_spec s).1 (hhole_spec s).2)
  have hmover_ex : ∀ s : St, ∃ hb : IsVecKBlockingPair G p.rank k s.1 (moverOf s) (holeOf s),
      s.1.val (moverOf s) ≠ moverOf s ∧
      R₁ s.1 (blockingMove s.1 (G.ne_of_adj hb.1) hb.2.1) :=
    fun s => Classical.choose_spec (hstep₁ s.1 s.2 (holeOf s) (hhole_spec s).1 (hhole_spec s).2)
  let nextSt : St → St := fun s =>
    let hb := Classical.choose (hmover_ex s)
    let hspec := Classical.choose_spec (hmover_ex s)
    ⟨blockingMove s.1 (G.ne_of_adj hb.1) hb.2.1, (hR₁ _ _ hspec.2).2.1⟩
  obtain ⟨μ₀, hμ₀S₁⟩ := hS₁_ne
  let st : ℕ → St := Nat.rec ⟨μ₀, hμ₀S₁⟩ (fun _ cur => nextSt cur)
  let μSeq : ℕ → Matching α := fun n => (st n).1
  let hSeq : ℕ → α := fun n => holeOf (st n)
  let xSeq : ℕ → α := fun n => moverOf (st n)
  have hμ_mem : ∀ n, μSeq n ∈ S₁ := fun n => (st n).2
  have hh_mov : ∀ n, isMovOn S₁ (hSeq n) := fun n => (hhole_spec (st n)).1
  have hh_sing : ∀ n, (μSeq n).val (hSeq n) = hSeq n := fun n => (hhole_spec (st n)).2
  have hbp : ∀ n, IsVecKBlockingPair G p.rank k (μSeq n) (xSeq n) (hSeq n) :=
    fun n => Classical.choose (hmover_ex (st n))
  have hx_matched : ∀ n, (μSeq n).val (xSeq n) ≠ xSeq n :=
    fun n => (Classical.choose_spec (hmover_ex (st n))).1
  have hμ_succ : ∀ n, μSeq (n + 1) =
      blockingMove (μSeq n) (G.ne_of_adj (hbp n).1) (hbp n).2.1 := fun _ => rfl
  have hh_succ : ∀ n, hSeq (n + 1) = (μSeq n).val (xSeq n) := by
    intro n
    let z := (μSeq n).val (xSeq n)
    have hzx : z ≠ xSeq n := hx_matched n
    have hzh : z ≠ hSeq n := (hbp n).2.1
    have hz_sing : (μSeq (n + 1)).val z = z := by
      rw [hμ_succ n]; change blockingMoveFun (μSeq n) (xSeq n) (hSeq n) z = z
      simp [blockingMoveFun, hzx, hzh, z]
    have hz_mov : isMovOn S₁ z := ⟨⟨μSeq (n + 1), hμ_mem (n + 1), hz_sing⟩,
      ⟨μSeq n, hμ_mem n, by dsimp only [z]; rw [(μSeq n).2 (xSeq n)]; exact hzx.symm⟩⟩
    exact (hhole_uniq (st (n + 1)) z hz_mov hz_sing).symm
  have hx_mov : ∀ n, isMovOn S₁ (xSeq n) := by
    intro n
    rcases hpart₁ (xSeq n) with h | h | ⟨y, _, hy⟩
    · exact h
    · exact absurd (h (μSeq n) (hμ_mem n)) (hx_matched n)
    · exfalso
      have h1 := hy (μSeq n) (hμ_mem n)
      have h2 := hy (μSeq (n + 1)) (hμ_mem (n + 1))
      rw [hμ_succ n, blockingMove_apply_left] at h2
      exact (hbp n).2.1 (h1.trans h2.symm)
  have hx_rank : ∀ n, p.rank (xSeq n) (hSeq n) ≤ k (xSeq n) :=
    fun n => (hS.rank_le_of_matched_blocking hdeg (hS₁_sub _ (hμ_mem n)) (hbp n) (hx_matched n)).1
  -- Step 4: Freshness invariant up to first reuse of a formed edge `s(xSeq j, hSeq j)`.
  let visited : ℕ → Finset α := fun t =>
    (Finset.range (t + 1)).image hSeq ∪ (Finset.range t).image xSeq
  let fresh : ℕ → Prop := fun t =>
    ∀ r < t, ∀ j < r, s(hSeq (r + 1), xSeq r) ≠ s(xSeq j, hSeq j)
  have hvis_mono : ∀ {a b : ℕ}, a ≤ b → visited a ⊆ visited b := by
    intro a b hab z hz
    simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hz ⊢
    rcases hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨j, by omega, rfl⟩
  have hinv_fresh : ∀ t : ℕ, fresh t →
      (∀ j < t, (μSeq t).val (xSeq j) = hSeq j) ∧
      (∀ a : α, a ∉ visited t → (μSeq t).val a = (μSeq 0).val a) ∧
      (∀ r < t, xSeq r ∉ visited r ∧ hSeq (r + 1) ∉ visited r) ∧
      (visited t).card = 2 * t + 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun j hj => by omega, fun _ _ => rfl, fun r hr => by omega, ?_⟩
      simp [visited]
    | succ t ih =>
      intro hfr
      have hfr_t : fresh t := fun r hr => hfr r (by omega)
      obtain ⟨hformed_t, hout_t, hnew_t, hcard_t⟩ := ih hfr_t
      have hno_hit : ∀ j < t, s(hSeq (t + 1), xSeq t) ≠ s(xSeq j, hSeq j) :=
        fun j hj => hfr t (Nat.lt_succ_self t) j hj
      have hx_not_vis : xSeq t ∉ visited t := by
        intro hx_in
        simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx_in
        rcases hx_in with ⟨j, hj, hj_eq⟩ | ⟨j, hj, hj_eq⟩
        · by_cases hjt : j = t
          · rw [hjt] at hj_eq
            exact hx_matched t (by rw [← hj_eq, hh_sing t])
          · have hlt : j < t := by omega
            have h1 : (μSeq t).val (xSeq j) = hSeq j := hformed_t j hlt
            have h2 : (μSeq t).val (hSeq j) = xSeq j := by rw [← h1, (μSeq t).2]
            have h3 : hSeq (t + 1) = xSeq j := by rw [hh_succ t, ← hj_eq, h2]
            exact hno_hit j hlt (by rw [h3, ← hj_eq])
        · have h1 : (μSeq t).val (xSeq j) = hSeq j := hformed_t j hj
          have h2 : hSeq (t + 1) = hSeq j := by rw [hh_succ t, ← hj_eq, h1]
          exact hno_hit j hj (by rw [h2, ← hj_eq, Sym2.eq_swap])
      have hh1_not_vis : hSeq (t + 1) ∉ visited t := by
        intro hh_in
        simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hh_in
        rcases hh_in with ⟨j, hj, hj_eq⟩ | ⟨j, hj, hj_eq⟩
        · by_cases hjt : j = t
          · rw [hjt] at hj_eq
            exact (hbp t).2.1 (by rw [← hh_succ t, ← hj_eq])
          · have hlt : j < t := by omega
            have h1 : (μSeq t).val (xSeq j) = hSeq j := hformed_t j hlt
            have h2 : (μSeq t).val (hSeq j) = xSeq j := by rw [← h1, (μSeq t).2]
            have h3 : xSeq t = xSeq j := by
              have := congrArg (μSeq t).val (hh_succ t)
              rw [(μSeq t).2 (xSeq t)] at this
              rw [← this, ← hj_eq, h2]
            exact hx_not_vis (by
              simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range]
              exact Or.inr ⟨j, hlt, h3.symm⟩)
        · have h1 : (μSeq t).val (xSeq j) = hSeq j := hformed_t j hj
          have h3 : xSeq t = hSeq j := by
            have := congrArg (μSeq t).val (hh_succ t)
            rw [(μSeq t).2 (xSeq t)] at this
            rw [← this, ← hj_eq, h1]
          exact hx_not_vis (by
            simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            exact Or.inl ⟨j, by omega, h3.symm⟩)
      have hh1_ne_xt : hSeq (t + 1) ≠ xSeq t := by rw [hh_succ t]; exact hx_matched t
      have hvis_succ : visited (t + 1) = insert (hSeq (t + 1)) (insert (xSeq t) (visited t)) := by
        ext z
        simp only [visited, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
          · by_cases h : j = t + 1
            · subst h; exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl⟩))
          · by_cases h : j = t
            · subst h; exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
        · rintro (rfl | rfl | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩))
          · exact Or.inl ⟨t + 1, by omega, rfl⟩
          · exact Or.inr ⟨t, by omega, rfl⟩
          · exact Or.inl ⟨j, by omega, rfl⟩
          · exact Or.inr ⟨j, by omega, rfl⟩
      have hcard_succ : (visited (t + 1)).card = 2 * (t + 1) + 1 := by
        rw [hvis_succ, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hx_not_vis, hcard_t]
        · omega
        · simp [hh1_ne_xt, hh1_not_vis]
      have hformed_succ : ∀ j < t + 1, (μSeq (t + 1)).val (xSeq j) = hSeq j := by
        intro j hj
        by_cases hjt : j = t
        · subst hjt; rw [hμ_succ j, blockingMove_apply_left]
        · have hlt : j < t := by omega
          have hxj_vis : xSeq j ∈ visited t := by
            simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            exact Or.inr ⟨j, hlt, rfl⟩
          have hx1 : xSeq j ≠ xSeq t := fun h => hx_not_vis (h ▸ hxj_vis)
          have hx2 : xSeq j ≠ hSeq t := fun h => by
            have := hformed_t j hlt
            rw [h, hh_sing t] at this
            have hts : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
            rcases hts with ⟨u, rfl⟩
            have hhj_u : hSeq j ∈ visited u := by
              simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range]
              exact Or.inl ⟨j, by omega, rfl⟩
            exact (hnew_t u (Nat.lt_succ_self u)).2 (this.symm ▸ hhj_u)
          have hx3 : xSeq j ≠ (μSeq t).val (xSeq t) := by
            rw [← hh_succ t]; exact fun h => hh1_not_vis (h ▸ hxj_vis)
          have hx4 : xSeq j ≠ (μSeq t).val (hSeq t) := by rwa [hh_sing t]
          rw [hμ_succ t, blockingMove_apply_other (μSeq t) _ _ hx1 hx2 hx3 hx4, hformed_t j hlt]
      have hout_succ : ∀ a : α, a ∉ visited (t + 1) → (μSeq (t + 1)).val a = (μSeq 0).val a := by
        intro a ha
        rw [hvis_succ] at ha
        simp only [Finset.mem_insert, not_or] at ha
        obtain ⟨ha1, ha2, ha_t⟩ := ha
        have ha3 : a ≠ hSeq t := fun h => ha_t (by
          simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inl ⟨t, Nat.lt_succ_self t, h.symm⟩)
        have ha4 : a ≠ (μSeq t).val (xSeq t) := by rwa [← hh_succ t]
        have ha5 : a ≠ (μSeq t).val (hSeq t) := by rwa [hh_sing t]
        rw [hμ_succ t, blockingMove_apply_other (μSeq t) _ _ ha2 ha3 ha4 ha5, hout_t a ha_t]
      have hnew_succ : ∀ r < t + 1, xSeq r ∉ visited r ∧ hSeq (r + 1) ∉ visited r := by
        intro r hr
        by_cases hrt : r = t
        · subst hrt; exact ⟨hx_not_vis, hh1_not_vis⟩
        · exact hnew_t r (by omega)
      exact ⟨hformed_succ, hout_succ, hnew_succ, hcard_succ⟩
  -- Step 5: Pigeonhole gives the first step `t_hit` breaking a previously formed edge.
  have hex_hit : ∃ t : ℕ, ∃ j < t, s(hSeq (t + 1), xSeq t) = s(xSeq j, hSeq j) := by
    by_contra hno_hit
    push_neg at hno_hit
    have hfr_all : ∀ t : ℕ, fresh t := fun t r _ j hj => hno_hit r j hj
    have hcard_big := (hinv_fresh (Fintype.card α) (hfr_all (Fintype.card α))).2.2.2
    have hle := Finset.card_le_univ (visited (Fintype.card α))
    omega
  set t_hit := Nat.find hex_hit
  have hhit_spec : ∃ j < t_hit, s(hSeq (t_hit + 1), xSeq t_hit) = s(xSeq j, hSeq j) :=
    Nat.find_spec hex_hit
  have hfr_hit : fresh t_hit := fun r hr j hj heq => Nat.find_min hex_hit hr ⟨j, hj, heq⟩
  obtain ⟨_, _, hnew_hit, _⟩ := hinv_fresh t_hit hfr_hit
  obtain ⟨i, hi_lt, hhit_eq⟩ := hhit_spec
  have horient : xSeq t_hit = hSeq i ∧ hSeq (t_hit + 1) = xSeq i := by
    rw [Sym2.eq_iff] at hhit_eq
    rcases hhit_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
    · exfalso
      have hrk := hx_rank i
      have hblk := (hbp t_hit).2.2.1
      rw [← hh_succ t_hit, h1, h2] at hblk
      have hpos := p.rank_pos (xSeq i) (hSeq t_hit) (h2 ▸ (hbp t_hit).1)
      omega
  -- Step 6: Extract the odd cycle `v : Fin m → α` (`m = 2 * (t_hit - i) + 1`).
  let L := t_hit - i
  have hL : 1 ≤ L := by omega
  let m := 2 * L + 1
  have hm : 3 ≤ m := by omega
  have hodd : Odd m := ⟨L, rfl⟩
  let v : Fin m → α := fun a =>
    if a.val = 0 then hSeq i
    else if a.val % 2 = 1 then hSeq (t_hit - a.val / 2)
    else xSeq (t_hit - a.val / 2)
  have hdistinct_hh : ∀ a b, a < b → b ≤ t_hit → hSeq a ≠ hSeq b := by
    intro a b hab hb heq
    have hb1 : b = (b - 1) + 1 := by omega
    have ha_vis : hSeq a ∈ visited (b - 1) := by
      simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inl ⟨a, by omega, rfl⟩
    exact (hnew_hit (b - 1) (by omega)).2 (by rw [← hb1, ← heq]; exact ha_vis)
  have hdistinct_xx : ∀ a b, a < b → b < t_hit → xSeq a ≠ xSeq b := by
    intro a b hab hb heq
    have ha_vis : xSeq a ∈ visited b := by
      simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inr ⟨a, hab, rfl⟩
    exact (hnew_hit b hb).1 (heq ▸ ha_vis)
  have hdistinct_hx : ∀ a b, a ≤ t_hit → b < t_hit → hSeq a ≠ xSeq b := by
    intro a b ha hb heq
    by_cases hab : a ≤ b
    · have ha_vis : hSeq a ∈ visited b := by
        simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        exact Or.inl ⟨a, by omega, rfl⟩
      exact (hnew_hit b hb).1 (heq ▸ ha_vis)
    · by_cases hab1 : a = b + 1
      · rw [hab1, hh_succ b] at heq; exact hx_matched b heq
      · have ha1 : a = (a - 1) + 1 := by omega
        have hb_vis : xSeq b ∈ visited (a - 1) := by
          simp only [visited, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inr ⟨b, by omega, rfl⟩
        exact (hnew_hit (a - 1) (by omega)).2 (by rw [← ha1, heq]; exact hb_vis)
  have hv_inj : Function.Injective v := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [v] at hab
    split_ifs at hab with ha0 hb0 ha1 hb1 hb0' hb1'
    · exact Fin.ext (by omega)
    · exfalso; exact hdistinct_hh i (t_hit - b.val / 2) (by omega) (by omega) hab
    · exfalso; exact hdistinct_hx i (t_hit - b.val / 2) (by omega) (by omega) hab
    · exfalso; exact hdistinct_hh i (t_hit - a.val / 2) (by omega) (by omega) hab.symm
    · have heq_idx : t_hit - a.val / 2 = t_hit - b.val / 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hdistinct_hh _ _ h (by omega) hab
        · exact hdistinct_hh _ _ h (by omega) hab.symm
      exact Fin.ext (by omega)
    · exfalso; exact hdistinct_hx (t_hit - a.val / 2) (t_hit - b.val / 2) (by omega) (by omega) hab
    · exfalso; exact hdistinct_hx i (t_hit - a.val / 2) (by omega) (by omega) hab.symm
    · exfalso; exact hdistinct_hx (t_hit - b.val / 2) (t_hit - a.val / 2) (by omega) (by omega) hab.symm
    · have heq_idx : t_hit - a.val / 2 = t_hit - b.val / 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hdistinct_xx _ _ h (by omega) hab
        · exact hdistinct_xx _ _ h (by omega) hab.symm
      exact Fin.ext (by omega)
  have hv_adj : ∀ a : Fin m, G.Adj (v a) (v ⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro a
    have ha := a.isLt
    by_cases ha0 : a.val = 0
    · have h1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [v, ha0, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
        show (1 : ℕ) % 2 = 1 by omega, show (1 : ℕ) / 2 = 0 by omega, Nat.sub_zero]
      rw [← horient.1]; exact (hbp t_hit).1
    · by_cases hlast : a.val = m - 1
      · have h0 : (a.val + 1) % m = 0 := by rw [show a.val + 1 = m by omega, Nat.mod_self]
        have ha_even : a.val % 2 = 0 := by omega
        have hdiv : t_hit - a.val / 2 = i := by omega
        simp only [v, h0, ↓reduceIte, ha0, show ¬ a.val % 2 = 1 by omega, hdiv]
        exact (hbp i).1
      · have hlt : a.val + 1 < m := by omega
        have hmod : (a.val + 1) % m = a.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [v, ha0, hmod, show a.val + 1 ≠ 0 by omega, ↓reduceIte]
        by_cases ha1 : a.val % 2 = 1
        · have hne1 : ¬ (a.val + 1) % 2 = 1 := by omega
          have hdiv : (a.val + 1) / 2 = a.val / 2 + 1 := by omega
          simp only [ha1, hne1, ↓reduceIte, hdiv]
          set r := t_hit - (a.val / 2 + 1)
          have hr_eq : t_hit - a.val / 2 = r + 1 := by omega
          rw [hr_eq, hh_succ r]
          exact ((hS.acc (μSeq r) (hS₁_sub _ (hμ_mem r)) (xSeq r)).resolve_left (hx_matched r)).symm
        · have h1' : (a.val + 1) % 2 = 1 := by omega
          have hdiv : (a.val + 1) / 2 = a.val / 2 := by omega
          simp only [ha1, h1', ↓reduceIte, hdiv]
          exact (hbp (t_hit - a.val / 2)).1
  have hv_mov : ∀ a : Fin m, isMovOn S₁ (v a) := by
    intro a; dsimp only [v]; split_ifs
    · exact hh_mov i
    · exact hh_mov _
    · exact hx_mov _
  have hv_heavy : ∀ a : Fin m, 2 * k (v a) ≤ G.degree (v a) := fun a => hheavy₁ (v a) (hv_mov a)
  -- Step 7: Restrict `μSeq i` outside `C = Finset.univ.image v`!
  let C : Finset α := Finset.univ.image v
  have hμi_pres : ∀ u ∈ C, (μSeq i).val u ∈ C := by
    intro u hu
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    have ha := a.isLt
    dsimp only [v]
    split_ifs with ha0 ha1
    · rw [hh_sing i]
      exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [v]⟩
    · set j := t_hit - a.val / 2 - 1
      have hj1 : t_hit - a.val / 2 = j + 1 := by omega
      have hhj_not_j : hSeq (j + 1) ∉ visited j := (hnew_hit j (by omega)).2
      have hhj_not_i : hSeq (j + 1) ∉ visited i := fun h => hhj_not_j (hvis_mono (by omega) h)
      have hfr_i : fresh i := fun r hr => hfr_hit r (by omega)
      have hfr_j : fresh j := fun r hr => hfr_hit r (by omega)
      have hout_i := (hinv_fresh i hfr_i).2.1
      have hout_j := (hinv_fresh j hfr_j).2.1
      have hval : (μSeq i).val (hSeq (j + 1)) = xSeq j := by
        rw [hout_i _ hhj_not_i, ← hout_j _ hhj_not_j, hh_succ j, (μSeq j).2 (xSeq j)]
      rw [hj1, hval]
      refine Finset.mem_image.mpr ⟨⟨a.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [v, show a.val + 1 ≠ 0 by omega, show ¬ (a.val + 1) % 2 = 1 by omega, ↓reduceIte]
      congr 1; omega
    · set j := t_hit - a.val / 2
      have hxj_not_j : xSeq j ∉ visited j := (hnew_hit j (by omega)).1
      have hxj_not_i : xSeq j ∉ visited i := fun h => hxj_not_j (hvis_mono (by omega) h)
      have hfr_i : fresh i := fun r hr => hfr_hit r (by omega)
      have hfr_j : fresh j := fun r hr => hfr_hit r (by omega)
      have hout_i := (hinv_fresh i hfr_i).2.1
      have hout_j := (hinv_fresh j hfr_j).2.1
      have hval : (μSeq i).val (xSeq j) = hSeq (j + 1) := by
        rw [hout_i _ hxj_not_i, ← hout_j _ hxj_not_j, hh_succ j]
      rw [hval]
      refine Finset.mem_image.mpr ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [v, show a.val - 1 ≠ 0 by omega, show (a.val - 1) % 2 = 1 by omega, ↓reduceIte]
      have h_am : a.val < 2 * (t_hit - i) + 1 := ha
      have hdiv : (a.val - 1) / 2 = a.val / 2 - 1 := by omega
      have hpos_div : 1 ≤ a.val / 2 := by omega
      have hle_div : a.val / 2 ≤ t_hit := le_trans (show a.val / 2 ≤ t_hit - i by omega) (Nat.sub_le t_hit i)
      have hidx : t_hit - (a.val - 1) / 2 = j + 1 := by
        rw [hdiv]; dsimp only [j]; generalize t_hit = T at hle_div ⊢; omega
      rw [hidx]
  let M := restrictOutside (μSeq i) C hμi_pres
  have hM_acc : IsAcceptable G M :=
    restrictOutside_isAcceptable (hS.acc (μSeq i) (hS₁_sub _ (hμ_mem i))) C hμi_pres
  have hM_disj : ∀ a : Fin m, M.val (v a) = v a := by
    intro a
    change (if v a ∈ C then v a else (μSeq i).val (v a)) = v a
    have hmem : v a ∈ C := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    simp [hmem]
  -- Every matched edge of `M` comes from `μSeq i ∈ S`, so has at least one heavy endpoint!
  have hM_heavy : ∀ a : α, M.val a ≠ a →
      2 * k a ≤ G.degree a ∨ 2 * k (M.val a) ≤ G.degree (M.val a) := by
    intro a hne
    change (if a ∈ C then a else (μSeq i).val a) ≠ a at hne
    by_cases haC : a ∈ C
    · simp [haC] at hne
    · simp only [haC, ↓reduceIte] at hne
      have hMa : M.val a = (μSeq i).val a := by
        change (if a ∈ C then a else (μSeq i).val a) = (μSeq i).val a; simp [haC]
      rw [hMa]
      exact hS.heavy_edge (μSeq i) (hS₁_sub _ (hμ_mem i)) a hne
  have hnotC_sing : ∀ w : α, (∀ a : Fin m, v a ≠ w) → M.val w = w → isSingOn S₁ w := by
    intro w hnotC hMw
    have hw_notC : w ∉ C := by
      simp only [C, Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hnotC
    have hμi_w : (μSeq i).val w = w := by
      change (if w ∈ C then w else (μSeq i).val w) = w at hMw
      simpa [hw_notC] using hMw
    rcases hpart₁ w with hw_mov | hw_sing | ⟨y, hy_ne, hy⟩
    · exfalso
      have hw_eq : w = hSeq i := hhole_uniq (st i) w hw_mov hμi_w
      exact hnotC ⟨0, by omega⟩ (by simp [v, hw_eq])
    · exact hw_sing
    · exfalso; exact hy_ne ((hy (μSeq i) (hμ_mem i)).symm.trans hμi_w)
  -- Step 8: Define `cutToC u w := G.degree u + 1 < p.rank u w + k u` and apply heavy chord reduction!
  let cutToC : α → α → Prop := fun u w => G.degree u + 1 < p.rank u w + k u
  refine vecCutCoverHeavyM_of_oddCycle_cutCover hm hodd v hv_inj hv_adj hv_heavy
    M hM_acc hM_disj hM_heavy cutToC ?_ ?_
  · intro a
    refine le_trans (Finset.card_le_card ?_)
      (le_trans (card_filter_rank_tail_le p (v a) (k (v a))) (le_max_left _ _))
    intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.2.2.2⟩
  · intro w hnotC hMw _
    have hw_sing : isSingOn S₁ w := hnotC_sing w hnotC hMw
    refine le_trans (Finset.card_le_card ?_) (card_filter_rank_tail_le p w (k w))
    intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    obtain ⟨huN, ⟨a, rfl⟩, hncut⟩ := hu
    refine ⟨huN, ?_⟩
    have hadj : G.Adj (v a) w := ((SimpleGraph.mem_neighborFinset G w (v a)).mp huN).symm
    obtain ⟨⟨ν, hνS₁, hν_u⟩, _⟩ := hv_mov a
    have hno_act : ¬ IsActiveEdge G p.rank k s(v a, w) :=
      hS.not_active_of_both_single_heavy hdeg (hS₁_sub ν hνS₁) hν_u (hw_sing ν hνS₁)
        (Or.inl (hv_heavy a))
    by_contra hle
    push_neg at hle
    have hle_u : p.rank (v a) w + k (v a) ≤ G.degree (v a) + 1 := by
      dsimp only [cutToC] at hncut; omega
    exact hno_act ⟨v a, w, rfl, hadj, hle_u, hle⟩

end HeavyWalkExtraction

section MainTheorems

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Theorem 15 (Heavy-Matching Cut-Cover Sufficiency for `VecWeakEmptyConvBound` under
`deg v < 3 * k v`, Vector Form)**:
For every finite simple graph `G` and every per-agent threshold vector `k : α → ℕ` with
`∀ v, G.degree v < 3 * k v`, if `G` has no heavy-matching cut-cover induced odd cycle
(`¬ VecCutCoverHeavyM G k`), then `VecWeakEmptyConvBound G k` holds. -/
theorem vecWeakEmptyConvBound_of_not_vecCutCoverHeavyM_of_deg_lt_three_mul
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hdeg : ∀ v, G.degree v < 3 * k v)
    (hncc : ¬ VecCutCoverHeavyM G k) :
    VecWeakEmptyConvBound G k := by
  intro p
  by_contra hno
  have hno' : ∀ μ : Matching α, VecKReachable G p.rank k (emptyMatching α) μ → ¬ IsVecKStable G p.rank k μ :=
    fun μ hr hs => hno ⟨μ, hr, hs⟩
  exact hncc (exists_vecCutCoverHeavyM_of_not_empty_reachable_stable hdeg p hno')

/-- **Theorem 15 (Scalar Form)**:
For every finite simple graph `G` and `k : ℕ` with `∀ v, G.degree v < 3 * k`,
`¬ CutCoverHeavyM G k → WeakEmptyConvBound G k`. -/
theorem weakEmptyConvBound_of_not_cutCoverHeavyM_of_deg_lt_three_mul
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v < 3 * k)
    (hncc : ¬ CutCoverHeavyM G k) :
    WeakEmptyConvBound G k := by
  rw [← vecWeakEmptyConvBound_const_iff]
  exact vecWeakEmptyConvBound_of_not_vecCutCoverHeavyM_of_deg_lt_three_mul hdeg hncc

omit [Fintype α] [DecidableEq α] in
/-- Helper: any simple cycle `v : Fin m → α` (`3 ≤ m`) contained in the vertex set of an induced
cycle `v₀ : Fin m₀ → α` (`3 ≤ m₀`) must visit every vertex of `v₀`. -/
private theorem cycle_surj_of_subset_induced_cycle {G : SimpleGraph α}
    {m₀ m : ℕ} (hm₀ : 3 ≤ m₀) (hm : 3 ≤ m)
    (v₀ : Fin m₀ → α) (hv₀_inj : Function.Injective v₀)
    (hv₀_ind : ∀ i j : Fin m₀, G.Adj (v₀ i) (v₀ j) →
      j = ⟨(i.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m₀ - 1) % m₀, Nat.mod_lt _ (by omega)⟩)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hsub : ∀ i : Fin m, ∃ j : Fin m₀, v₀ j = v i) :
    ∀ j : Fin m₀, ∃ i : Fin m, v i = v₀ j := by
  classical
  let idx : Fin m → Fin m₀ := fun i => Classical.choose (hsub i)
  have hidx_eq : ∀ i : Fin m, v₀ (idx i) = v i := fun i => Classical.choose_spec (hsub i)
  have hidx_inj : Function.Injective idx := fun a b hab =>
    hv_inj (by rw [← hidx_eq a, ← hidx_eq b, hab])
  let stepF : Fin m₀ → Fin m₀ := fun x => ⟨(x.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩
  let stepB : Fin m₀ → Fin m₀ := fun x => ⟨(x.val + m₀ - 1) % m₀, Nat.mod_lt _ (by omega)⟩
  have hFB : ∀ x : Fin m₀, stepB (stepF x) = x := by
    intro x; ext; dsimp only [stepF, stepB]
    have hx := x.isLt
    by_cases h : x.val + 1 < m₀
    · rw [Nat.mod_eq_of_lt h, show x.val + 1 + m₀ - 1 = x.val + m₀ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · rw [show x.val + 1 = m₀ by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hBF : ∀ x : Fin m₀, stepF (stepB x) = x := by
    intro x; ext; dsimp only [stepF, stepB]
    have hx := x.isLt
    by_cases h : x.val = 0
    · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (show m₀ - 1 < m₀ by omega),
        show m₀ - 1 + 1 = m₀ by omega, Nat.mod_self]
    · rw [show x.val + m₀ - 1 = (x.val - 1) + m₀ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show x.val - 1 < m₀ by omega),
        show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt hx]
  have hstep : ∀ i : Fin m,
      idx ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = stepF (idx i) ∨
      idx ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = stepB (idx i) := by
    intro i
    have hadj : G.Adj (v₀ (idx i)) (v₀ (idx ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
      rw [hidx_eq, hidx_eq]; exact hv_adj i
    exact hv₀_ind _ _ hadj
  have hno_turn : ∀ i : Fin m,
      (idx ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = stepF (idx i) →
        idx ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩ = stepF (idx ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
      (idx ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = stepB (idx i) →
        idx ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩ = stepB (idx ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
    intro i
    let i1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let i2 : Fin m := ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩
    have hi2_eq : (⟨(i1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i2 := by
      ext; dsimp only [i1, i2]
      have h1 := (Nat.mod_modEq (i.val + 1) m).add_right 1
      calc ((i.val + 1) % m + 1) % m = (i.val + 1 + 1) % m := h1
        _ = (i.val + 2) % m := by rw [Nat.add_assoc]
    have hi2_ne : i2 ≠ i := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [i2] at hval
      have hi := i.isLt
      by_cases hlt : i.val + 2 < m
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [show i.val + 2 = (i.val + 2 - m) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hval; omega
    constructor
    · intro hF
      rcases hstep i1 with hF2 | hB2
      · rwa [hi2_eq] at hF2
      · rw [hi2_eq, hF, hFB] at hB2
        exact absurd (hidx_inj hB2) hi2_ne
    · intro hB
      rcases hstep i1 with hF2 | hB2
      · rw [hi2_eq, hB, hBF] at hF2
        exact absurd (hidx_inj hF2) hi2_ne
      · rwa [hi2_eq] at hB2
  have hm_le : m ≤ m₀ := by
    have := Fintype.card_le_of_injective idx hidx_inj
    simpa using this
  have hm_eq : m = m₀ := by
    have h0_lt : 0 < m := by omega
    rcases hstep ⟨0, h0_lt⟩ with hF0 | hB0
    · have hallF : ∀ t : ℕ, (ht : t < m) →
          idx ⟨t, ht⟩ = ⟨((idx ⟨0, h0_lt⟩).val + t) % m₀, Nat.mod_lt _ (by omega)⟩ ∧
          idx ⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩ = stepF (idx ⟨t, ht⟩) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨Fin.ext (by simp [Nat.mod_eq_of_lt (idx ⟨0, h0_lt⟩).isLt]), hF0⟩
        | succ t ih =>
          intro ht
          obtain ⟨h_eq, h_st⟩ := ih (by omega)
          have hmod1 : (⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨t + 1, ht⟩ :=
            Fin.ext (Nat.mod_eq_of_lt ht)
          rw [hmod1] at h_st
          have h_eq1 : idx ⟨t + 1, ht⟩ =
              ⟨((idx ⟨0, h0_lt⟩).val + (t + 1)) % m₀, Nat.mod_lt _ (by omega)⟩ := by
            rw [h_st, h_eq]; ext; dsimp only [stepF]
            have h1 := (Nat.mod_modEq ((idx ⟨0, h0_lt⟩).val + t) m₀).add_right 1
            calc (((idx ⟨0, h0_lt⟩).val + t) % m₀ + 1) % m₀
                = ((idx ⟨0, h0_lt⟩).val + t + 1) % m₀ := h1
              _ = ((idx ⟨0, h0_lt⟩).val + (t + 1)) % m₀ := by rw [Nat.add_assoc]
          have h_st1 := (hno_turn ⟨t, by omega⟩).1 (by rwa [hmod1])
          have hmod2 : (⟨(t + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              ⟨(t + 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext rfl
          rw [hmod1, hmod2] at h_st1
          exact ⟨h_eq1, h_st1⟩
      obtain ⟨hlast, hwrap⟩ := hallF (m - 1) (by omega)
      have h0eq : (⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, h0_lt⟩ := by
        ext; dsimp only; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
      rw [h0eq, hlast] at hwrap
      have hval := congrArg Fin.val hwrap
      dsimp only [stepF] at hval
      have h1 := (Nat.mod_modEq ((idx ⟨0, h0_lt⟩).val + (m - 1)) m₀).add_right 1
      have hmod_m : ((idx ⟨0, h0_lt⟩).val + m) % m₀ = (idx ⟨0, h0_lt⟩).val := by
        calc ((idx ⟨0, h0_lt⟩).val + m) % m₀
            = ((idx ⟨0, h0_lt⟩).val + (m - 1) + 1) % m₀ := by congr 1; omega
          _ = (((idx ⟨0, h0_lt⟩).val + (m - 1)) % m₀ + 1) % m₀ := h1.symm
          _ = (idx ⟨0, h0_lt⟩).val := hval.symm
      set s0 := (idx ⟨0, h0_lt⟩).val
      have hs0 : s0 < m₀ := (idx ⟨0, h0_lt⟩).isLt
      by_cases hlt : s0 + m < m₀
      · rw [Nat.mod_eq_of_lt hlt] at hmod_m; omega
      · rw [show s0 + m = (s0 + m - m₀) + m₀ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hmod_m; omega
    · have hallB : ∀ t : ℕ, (ht : t < m) →
          idx ⟨t, ht⟩ = ⟨((idx ⟨0, h0_lt⟩).val + m₀ * t - t) % m₀, Nat.mod_lt _ (by omega)⟩ ∧
          idx ⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩ = stepB (idx ⟨t, ht⟩) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨Fin.ext (by simp [Nat.mod_eq_of_lt (idx ⟨0, h0_lt⟩).isLt]), hB0⟩
        | succ t ih =>
          intro ht
          obtain ⟨h_eq, h_st⟩ := ih (by omega)
          have hmod1 : (⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨t + 1, ht⟩ :=
            Fin.ext (Nat.mod_eq_of_lt ht)
          rw [hmod1] at h_st
          have h_eq1 : idx ⟨t + 1, ht⟩ =
              ⟨((idx ⟨0, h0_lt⟩).val + m₀ * (t + 1) - (t + 1)) % m₀, Nat.mod_lt _ (by omega)⟩ := by
            rw [h_st, h_eq]; ext; dsimp only [stepB]
            set A := (idx ⟨0, h0_lt⟩).val + m₀ * t - t
            have hA_ge : t ≤ m₀ * t := Nat.le_mul_of_pos_left t (by omega)
            have h1 : A % m₀ + m₀ - 1 = A % m₀ + (m₀ - 1) := by omega
            have h2 := (Nat.mod_modEq A m₀).add_right (m₀ - 1)
            calc (A % m₀ + m₀ - 1) % m₀ = (A % m₀ + (m₀ - 1)) % m₀ := by rw [h1]
              _ = (A + (m₀ - 1)) % m₀ := h2
              _ = ((idx ⟨0, h0_lt⟩).val + m₀ * (t + 1) - (t + 1)) % m₀ := by
                  congr 1; dsimp only [A]; rw [Nat.mul_succ]; omega
          have h_st1 := (hno_turn ⟨t, by omega⟩).2 (by rwa [hmod1])
          have hmod2 : (⟨(t + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              ⟨(t + 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext rfl
          rw [hmod1, hmod2] at h_st1
          exact ⟨h_eq1, h_st1⟩
      obtain ⟨hlast, hwrap⟩ := hallB (m - 1) (by omega)
      have h0eq : (⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, h0_lt⟩ := by
        ext; dsimp only; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
      rw [h0eq, hlast] at hwrap
      have hval := congrArg Fin.val hwrap
      dsimp only [stepB] at hval
      set s0 := (idx ⟨0, h0_lt⟩).val
      have hs0 : s0 < m₀ := (idx ⟨0, h0_lt⟩).isLt
      set A := s0 + m₀ * (m - 1) - (m - 1)
      have hA_ge : m - 1 ≤ m₀ * (m - 1) := Nat.le_mul_of_pos_left (m - 1) (by omega)
      have h1 : A % m₀ + m₀ - 1 = A % m₀ + (m₀ - 1) := by omega
      have h2 := (Nat.mod_modEq A m₀).add_right (m₀ - 1)
      have hmod_m : (s0 + (m₀ - m)) % m₀ = s0 := by
        have hstep1 : (A + (m₀ - 1)) % m₀ = s0 := by
          calc (A + (m₀ - 1)) % m₀ = (A % m₀ + (m₀ - 1)) % m₀ := h2.symm
            _ = (A % m₀ + m₀ - 1) % m₀ := by rw [← h1]
            _ = s0 := hval.symm
        have hAm : A + (m₀ - 1) = (s0 + (m₀ - m)) + m₀ * (m - 1) := by
          dsimp only [A]; omega
        rw [hAm, Nat.add_mul_mod_self_left] at hstep1
        exact hstep1
      by_cases hlt : s0 + (m₀ - m) < m₀
      · rw [Nat.mod_eq_of_lt hlt] at hmod_m; omega
      · rw [show s0 + (m₀ - m) = (s0 + (m₀ - m) - m₀) + m₀ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hmod_m; omega
  subst hm_eq
  have hsurj : Function.Surjective idx := Finite.surjective_of_injective hidx_inj
  intro j
  obtain ⟨i, hi⟩ := hsurj j
  exact ⟨i, by rw [← hidx_eq i, hi]⟩

/-- **Theorem 15b (Exact Characterization of `VecWeakEmptyConvBound` when `H_k(G)` is an Induced
Odd Cycle, Vector Form)**:
If `∀ v, 1 ≤ k v`, `∀ v, G.degree v < 3 * k v`, and the vertices `u` with `2 * k u ≤ G.degree u`
are exactly the entries of an injective list `v₀` of length `m₀ ≥ 3` in which only cyclic
neighbours can be adjacent (an induced odd cycle is the main case; the hypothesis asks neither
that `m₀` is odd nor that cyclic neighbours are adjacent), then
`VecWeakEmptyConvBound G k ↔ ¬ VecCutCoverEmptyOddCycle G k`. -/
theorem vecWeakEmptyConvBound_iff_not_vecCutCoverEmptyOddCycle_of_heavy_eq_oddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hk : ∀ v, 1 ≤ k v) (hdeg : ∀ v, G.degree v < 3 * k v)
    {m₀ : ℕ} (hm₀ : 3 ≤ m₀) (v₀ : Fin m₀ → α) (hv₀_inj : Function.Injective v₀)
    (hv₀_ind : ∀ i j : Fin m₀, G.Adj (v₀ i) (v₀ j) →
      j = ⟨(i.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m₀ - 1) % m₀, Nat.mod_lt _ (by omega)⟩)
    (hH_eq : ∀ u : α, 2 * k u ≤ G.degree u ↔ ∃ i : Fin m₀, v₀ i = u) :
    VecWeakEmptyConvBound G k ↔ ¬ VecCutCoverEmptyOddCycle G k := by
  constructor
  · intro hweak hcc
    exact not_vecWeakEmptyConvBound_of_vecCutCoverEmptyOddCycle hk hcc hweak
  · intro hncc
    apply vecWeakEmptyConvBound_of_not_vecCutCoverHeavyM_of_deg_lt_three_mul hdeg
    rintro ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, cutToC, _, hM_disj, hM_heavy,
      hcapC, hcapR⟩
    have hsurj : ∀ j : Fin m₀, ∃ i : Fin m, v i = v₀ j :=
      cycle_surj_of_subset_induced_cycle hm₀ hm v₀ hv₀_inj hv₀_ind v hv_inj hv_adj
        (fun i => (hH_eq (v i)).mp (hv_heavy i))
    have hall_heavy_on_C : ∀ u : α, 2 * k u ≤ G.degree u → ∃ i : Fin m, v i = u := by
      intro u hu
      obtain ⟨j, rfl⟩ := (hH_eq u).mp hu
      exact hsurj j
    have hM_empty : ∀ a : α, M.val a = a := by
      intro a
      by_contra hne
      rcases hM_heavy a hne with ha | hMa
      · obtain ⟨i, rfl⟩ := hall_heavy_on_C a ha
        exact hne (hM_disj i)
      · obtain ⟨i, hi⟩ := hall_heavy_on_C (M.val a) hMa
        have h1 : M.val (M.val a) = M.val a := hi ▸ hM_disj i
        rw [M.2 a] at h1
        exact hne h1.symm
    apply hncc
    refine ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, cutToC, ?_, ?_⟩
    · intro i
      convert hcapC i using 2
      ext w
      simp [hM_empty w]
    · intro w hnot hkdeg
      exact hcapR w hnot (hM_empty w) hkdeg

/-- **Theorem 15b (Scalar Form)**:
If `1 ≤ k`, `∀ v, G.degree v < 3 * k`, and the vertices `u` with `2 * k ≤ G.degree u` are exactly
the entries of an injective list `v₀` of length `m₀ ≥ 3` in which only cyclic neighbours can be
adjacent, then `WeakEmptyConvBound G k ↔ ¬ CutCoverEmptyOddCycle G k`. -/
theorem weakEmptyConvBound_iff_not_cutCoverEmptyOddCycle_of_heavy_eq_oddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v < 3 * k)
    {m₀ : ℕ} (hm₀ : 3 ≤ m₀) (v₀ : Fin m₀ → α) (hv₀_inj : Function.Injective v₀)
    (hv₀_ind : ∀ i j : Fin m₀, G.Adj (v₀ i) (v₀ j) →
      j = ⟨(i.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m₀ - 1) % m₀, Nat.mod_lt _ (by omega)⟩)
    (hH_eq : ∀ u : α, 2 * k ≤ G.degree u ↔ ∃ i : Fin m₀, v₀ i = u) :
    WeakEmptyConvBound G k ↔ ¬ CutCoverEmptyOddCycle G k := by
  rw [← vecWeakEmptyConvBound_const_iff, CutCoverEmptyOddCycle]
  exact vecWeakEmptyConvBound_iff_not_vecCutCoverEmptyOddCycle_of_heavy_eq_oddCycle
    (fun _ => hk) hdeg hm₀ v₀ hv₀_inj hv₀_ind hH_eq

/-- **Corollary 15c (Short Re-proof of `WeakEmptyConvBound sep6Graph 2` via Theorem 15b)**:
In `sep6Graph`, `H_2 = {0, 1, 2}` is `K_3`, every vertex has degree `< 6`, and the cut from
`{0, 1, 2}` to `{3, 4, 5}` has 7 edges while total cut-cover capacity is only `1+1+1+1+1+1 = 6`.
Thus `¬ CutCoverEmptyOddCycle sep6Graph 2`, and Theorem 15b immediately gives
`WeakEmptyConvBound sep6Graph 2` without any preference-profile case analysis. -/
theorem weakEmptyConvBound_sep6Graph_two' : WeakEmptyConvBound sep6Graph 2 := by
  have hdeg_lt : ∀ v : Fin 6, sep6Graph.degree v < 3 * 2 := by
    intro v; fin_cases v <;> decide
  let v₀ : Fin 3 → Fin 6 := fun i => ⟨i.val, by omega⟩
  have hv₀_inj : Function.Injective v₀ := fun a b h => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)
  have hv₀_ind : ∀ i j : Fin 3, sep6Graph.Adj (v₀ i) (v₀ j) →
      j = ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + 3 - 1) % 3, Nat.mod_lt _ (by omega)⟩ := by
    intro i j hadj
    fin_cases i <;> fin_cases j <;> simp [v₀] at hadj ⊢
  have hH_eq : ∀ u : Fin 6, 2 * 2 ≤ sep6Graph.degree u ↔ ∃ i : Fin 3, v₀ i = u := by
    intro u; fin_cases u <;> constructor
    · intro _; exact ⟨0, rfl⟩
    · intro _; decide
    · intro _; exact ⟨1, rfl⟩
    · intro _; decide
    · intro _; exact ⟨2, rfl⟩
    · intro _; decide
    · intro h; exfalso; revert h; decide
    · rintro ⟨i, hi⟩; fin_cases i <;> simp [v₀] at hi
    · intro h; exfalso; revert h; decide
    · rintro ⟨i, hi⟩; fin_cases i <;> simp [v₀] at hi
    · intro h; exfalso; revert h; decide
    · rintro ⟨i, hi⟩; fin_cases i <;> simp [v₀] at hi
  rw [weakEmptyConvBound_iff_not_cutCoverEmptyOddCycle_of_heavy_eq_oddCycle
    (by omega) hdeg_lt (le_refl 3) v₀ hv₀_inj hv₀_ind hH_eq]
  -- Show `¬ CutCoverEmptyOddCycle sep6Graph 2` by counting the 7 cut edges vs total capacity 6!
  rintro ⟨m, hm, _, v, hv_inj, hv_adj, _, hv_heavy, cutToC, hcapC, hcapR⟩
  classical
  have hsurj : ∀ j : Fin 3, ∃ i : Fin m, v i = v₀ j :=
    cycle_surj_of_subset_induced_cycle (le_refl 3) hm v₀ hv₀_inj hv₀_ind v hv_inj hv_adj
      (fun i => (hH_eq (v i)).mp (hv_heavy i))
  obtain ⟨i0, hi0⟩ := hsurj 0
  obtain ⟨i1, hi1⟩ := hsurj 1
  obtain ⟨i2, hi2⟩ := hsurj 2
  have hnotC : ∀ w : Fin 6, w.val ≥ 3 → ∀ j : Fin m, v j ≠ w := by
    intro w hw j heq
    have h4 : 2 * 2 ≤ sep6Graph.degree w := heq ▸ hv_heavy j
    obtain ⟨t, ht⟩ := (hH_eq w).mp h4
    fin_cases t <;> fin_cases w <;> simp [v₀] at ht hw
  have hdeg_ge2 : ∀ w : Fin 6, w.val ≥ 3 → 2 ≤ sep6Graph.degree w := by
    intro w hw; fin_cases w <;> first | omega | decide
  -- Capacity at each vertex of C = {0, 1, 2} is ≤ 1, and at each vertex of R = {3, 4, 5} is ≤ 1.
  have hc0 : ({w ∈ sep6Graph.neighborFinset (0 : Fin 6) |
      (∀ j : Fin m, v j ≠ w) ∧ 2 ≤ sep6Graph.degree w ∧ cutToC 0 w}).card ≤ 1 := by
    have h := hcapC i0; rw [hi0] at h
    exact le_trans h (by decide)
  have hc1 : ({w ∈ sep6Graph.neighborFinset (1 : Fin 6) |
      (∀ j : Fin m, v j ≠ w) ∧ 2 ≤ sep6Graph.degree w ∧ cutToC 1 w}).card ≤ 1 := by
    have h := hcapC i1; rw [hi1] at h
    exact le_trans h (by decide)
  have hc2 : ({w ∈ sep6Graph.neighborFinset (2 : Fin 6) |
      (∀ j : Fin m, v j ≠ w) ∧ 2 ≤ sep6Graph.degree w ∧ cutToC 2 w}).card ≤ 1 := by
    have h := hcapC i2; rw [hi2] at h
    exact le_trans h (by decide)
  have hr3 : ({u ∈ sep6Graph.neighborFinset (3 : Fin 6) |
      (∃ j : Fin m, v j = u) ∧ ¬ cutToC u 3}).card ≤ 1 :=
    le_trans (hcapR 3 (hnotC 3 (by decide)) (hdeg_ge2 3 (by decide))) (by decide)
  have hr4 : ({u ∈ sep6Graph.neighborFinset (4 : Fin 6) |
      (∃ j : Fin m, v j = u) ∧ ¬ cutToC u 4}).card ≤ 1 :=
    le_trans (hcapR 4 (hnotC 4 (by decide)) (hdeg_ge2 4 (by decide))) (by decide)
  have hr5 : ({u ∈ sep6Graph.neighborFinset (5 : Fin 6) |
      (∃ j : Fin m, v j = u) ∧ ¬ cutToC u 5}).card ≤ 1 :=
    le_trans (hcapR 5 (hnotC 5 (by decide)) (hdeg_ge2 5 (by decide))) (by decide)
  -- Helper: if `cutToC u w` holds for two distinct `w1, w2` adjacent to `u`, contradict `hc_u ≤ 1`!
  have hC_no2 : ∀ (u w1 w2 : Fin 6), w1 ≠ w2 →
      ({w ∈ sep6Graph.neighborFinset u |
        (∀ j : Fin m, v j ≠ w) ∧ 2 ≤ sep6Graph.degree w ∧ cutToC u w}).card ≤ 1 →
      sep6Graph.Adj u w1 → sep6Graph.Adj u w2 →
      w1.val ≥ 3 → w2.val ≥ 3 → cutToC u w1 → cutToC u w2 → False := by
    intro u w1 w2 hne hle ha1 ha2 hw1 hw2 h1 h2
    have hsub : ({w1, w2} : Finset (Fin 6)) ⊆
        {w ∈ sep6Graph.neighborFinset u |
          (∀ j : Fin m, v j ≠ w) ∧ 2 ≤ sep6Graph.degree w ∧ cutToC u w} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr ha1,
          hnotC x hw1, hdeg_ge2 x hw1, h1⟩
      · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr ha2,
          hnotC x hw2, hdeg_ge2 x hw2, h2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard; omega
  have hR_no2 : ∀ (w u1 u2 : Fin 6), u1 ≠ u2 →
      ({u ∈ sep6Graph.neighborFinset w | (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w}).card ≤ 1 →
      sep6Graph.Adj w u1 → sep6Graph.Adj w u2 →
      (∃ j : Fin m, v j = u1) → (∃ j : Fin m, v j = u2) →
      ¬ cutToC u1 w → ¬ cutToC u2 w → False := by
    intro w u1 u2 hne hle ha1 ha2 hu1 hu2 h1 h2
    have hsub : ({u1, u2} : Finset (Fin 6)) ⊆
        {u ∈ sep6Graph.neighborFinset w | (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr ha1, hu1, h1⟩
      · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr ha2, hu2, h2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard; omega
  -- The 7 cut edges of `sep6Graph` between `{0, 1, 2}` and `{3, 4, 5}`:
  -- `(0,3),(0,4),(0,5),(1,4),(1,5),(2,3),(2,5)`.
  have he03 : sep6Graph.Adj 0 3 := by decide
  have he04 : sep6Graph.Adj 0 4 := by decide
  have he05 : sep6Graph.Adj 0 5 := by decide
  have he14 : sep6Graph.Adj 1 4 := by decide
  have he15 : sep6Graph.Adj 1 5 := by decide
  have he23 : sep6Graph.Adj 2 3 := by decide
  have he25 : sep6Graph.Adj 2 5 := by decide
  have h0in : ∃ j : Fin m, v j = 0 := ⟨i0, hi0⟩
  have h1in : ∃ j : Fin m, v j = 1 := ⟨i1, hi1⟩
  have h2in : ∃ j : Fin m, v j = 2 := ⟨i2, hi2⟩
  by_cases c03 : cutToC 0 3 <;> by_cases c04 : cutToC 0 4 <;> by_cases c05 : cutToC 0 5 <;>
  by_cases c14 : cutToC 1 4 <;> by_cases c15 : cutToC 1 5 <;>
  by_cases c23 : cutToC 2 3 <;> by_cases c25 : cutToC 2 5
  all_goals first
    | exact hC_no2 0 3 4 (by decide) hc0 he03 he04 (by decide) (by decide) c03 c04
    | exact hC_no2 0 3 5 (by decide) hc0 he03 he05 (by decide) (by decide) c03 c05
    | exact hC_no2 0 4 5 (by decide) hc0 he04 he05 (by decide) (by decide) c04 c05
    | exact hC_no2 1 4 5 (by decide) hc1 he14 he15 (by decide) (by decide) c14 c15
    | exact hC_no2 2 3 5 (by decide) hc2 he23 he25 (by decide) (by decide) c23 c25
    | exact hR_no2 3 0 2 (by decide) hr3 he03.symm he23.symm h0in h2in c03 c23
    | exact hR_no2 4 0 1 (by decide) hr4 he04.symm he14.symm h0in h1in c04 c14
    | exact hR_no2 5 0 1 (by decide) hr5 he05.symm he15.symm h0in h1in c05 c15
    | exact hR_no2 5 0 2 (by decide) hr5 he05.symm he25.symm h0in h2in c05 c25
    | exact hR_no2 5 1 2 (by decide) hr5 he15.symm he25.symm h1in h2in c15 c25

end MainTheorems

end Roommates.Convergence.WeakEmptyExact
