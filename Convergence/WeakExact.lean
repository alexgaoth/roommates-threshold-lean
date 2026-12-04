import Convergence.WeakChar
import Convergence.WeakGeneral
import Mathlib.Combinatorics.SimpleGraph.ConcreteColorings

/-!
# Exact Characterization of Weak `k`-Convergence Under `deg v < 3 * k v`

This module defines the cut-cover odd-cycle predicates `VecCutCoverOddCycle G k`
and `CutCoverOddCycle G k := VecCutCoverOddCycle G (fun _ => k)` (together with
`VecWeakConvBound G k` and `vecWeakConvBound_const_iff`), and proves:

1. **Sufficient obstruction (packaged from Theorem 11 of `Convergence.WeakChar`)**:
   - `not_vecWeakConvBound_of_vecCutCoverOddCycle`:
     `(∀ v, 1 ≤ k v) → VecCutCoverOddCycle G k → ¬ VecWeakConvBound G k`
   - `not_weakConvBound_of_cutCoverOddCycle'`:
     `1 ≤ k → CutCoverOddCycle G k → ¬ WeakConvBound G k`
   - `vecCutCoverOddCycle_of_oddCycle_cutCover`:
     chord reduction turning any (not necessarily induced) odd cycle in `H_k(G)` with a
     disjoint matching cut-cover into `VecCutCoverOddCycle G k`.
2. **Exact characterization for bounded degrees `deg v < 3 * k v` (Theorem 13)**:
   - `vecWeakConvBound_iff_not_vecCutCoverOddCycle_of_deg_lt_three_mul`:
     `(∀ v, 1 ≤ k v) → (∀ v, G.degree v < 3 * k v) → (VecWeakConvBound G k ↔ ¬ VecCutCoverOddCycle G k)`
   - `weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul`:
     `1 ≤ k → (∀ v, G.degree v < 3 * k) → (WeakConvBound G k ↔ ¬ CutCoverOddCycle G k)`
   - **The bound `3k` cannot be weakened (Theorem 13b; a short corollary of `WeakGeneral.lean`)**:
     - `not_cutCoverOddCycle_of_highDeg_bipartite`:
       `(G.induce {v | 2 * k ≤ G.degree v}).IsBipartite → ¬ CutCoverOddCycle G k`
     - `sharpGraph_degree_le_three_mul`:
       `2 ≤ k → ∀ v, (sharpGraph k).degree v ≤ 3 * k`
     - `sharpGraph_not_cutCoverOddCycle_and_not_weakConvBound`:
       for every `k ≥ 2`, `sharpGraph k` (from `Convergence.WeakGeneral`) satisfies
       `∀ v, (sharpGraph k).degree v ≤ 3 * k` and `¬ CutCoverOddCycle (sharpGraph k) k`,
       yet `¬ WeakConvBound (sharpGraph k) k` (and `¬ WeakEmptyConvBound (sharpGraph k) k`).
       Thus the strict degree bound `deg v < 3 * k` in Theorem 13 cannot be weakened to `≤ 3 * k`.
3. **Exact `k = 1` characterization for ALL finite graphs (Theorem 14, no degree bound)**:
   - `cutCoverOddCycle_one_iff_not_isBipartite`: `CutCoverOddCycle G 1 ↔ ¬ G.IsBipartite`
   - `weakConvBound_one_iff_isBipartite`: `WeakConvBound G 1 ↔ G.IsBipartite`
   - `weakConvBound_one_iff_not_cutCoverOddCycle`: `WeakConvBound G 1 ↔ ¬ CutCoverOddCycle G 1`
   (At `k = 1`, `WeakConvBound G 1 ↔ G.IsBipartite` is known: Roth & Vande Vate 1990 and
   Abeledo & Isaak 1991; here it is a short corollary of `BipartiteWeak.lean` and Theorem 11 of
   `WeakChar.lean`. Theorem 13b is a short corollary of `WeakGeneral.lean`. The content with no
   earlier result found is the reverse direction of Theorem 13 for `k ≥ 2` and for per-agent
   threshold vectors `k : α → ℕ`. In both statements of Theorem 13 the hypothesis `1 ≤ k` follows
   from the degree hypothesis; it is kept for readability.)
-/

namespace Roommates.Convergence.WeakExact

open Roommates
open Roommates.Convergence
open Roommates.Convergence.BipartiteWeak
open Roommates.Convergence.WeakThresholds
open Roommates.Convergence.WeakGeneral
open Roommates.Convergence.WeakChar
open Roommates.Convergence.SingleInstance

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Per-agent vector weak `k`-convergence bound: every strict preference profile `p` on `G`
weakly converges under `k`-blocking dynamics from every acceptable matching. -/
def VecWeakConvBound (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) : Prop :=
  ∀ p : GraphProfile G, VecWeakConverges G p.rank k

/-- Uniform constant vector `fun _ => k` coincides with `WeakConvBound G k`. -/
theorem vecWeakConvBound_const_iff (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    VecWeakConvBound G (fun _ => k) ↔ WeakConvBound G k :=
  Iff.rfl

/-- **Cut-cover induced odd-cycle condition (vector form)**:
`G` contains an induced odd cycle `C = range v` (`3 ≤ m`, `Odd m`) inside `H_k(G)`
(`∀ i, 2 * k (v i) ≤ G.degree (v i)`), an acceptable matching `M` disjoint from `C`,
and a cut assignment `cutToC : α → α → Prop` of the edges between `C` and
`R_alive = {w ∉ C | M w = w ∧ k w ≤ G.degree w}` using at most
`max (k u - 1) (G.degree u - 2 * k u)` edges at each `u ∈ C` and at most
`k w - 1` edges at each `w ∈ R_alive`. -/
def VecCutCoverOddCycle (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) : Prop :=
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
      (∀ i : Fin m,
        (open Classical in
          ((G.neighborFinset (v i)).filter fun w =>
            (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k w ≤ G.degree w ∧ cutToC (v i) w).card) ≤
        max (k (v i) - 1) (G.degree (v i) - 2 * k (v i))) ∧
      (∀ w : α, (∀ j : Fin m, v j ≠ w) → M.val w = w → k w ≤ G.degree w →
        (open Classical in
          ((G.neighborFinset w).filter fun u =>
            (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w).card) ≤ k w - 1)

/-- Scalar cut-cover induced odd-cycle condition (`k : ℕ`). -/
def CutCoverOddCycle (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  VecCutCoverOddCycle G (fun _ => k)

/-- **Forward obstruction (vector form, from Theorem 11)**:
`VecCutCoverOddCycle G k` implies `¬ VecWeakConvBound G k` for every `G` and `k ≥ 1`. -/
theorem not_vecWeakConvBound_of_vecCutCoverOddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ} (hk : ∀ x, 1 ≤ k x)
    (hcc : VecCutCoverOddCycle G k) : ¬ VecWeakConvBound G k := by
  rcases hcc with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, cutToC, hM_acc, hM_disj,
    hcapC, hcapR⟩
  intro hweak
  obtain ⟨p, hno⟩ := exists_profile_not_reachable_stable_of_cutCover_oddCycle
    hk hm hodd v hv_inj hv_adj hv_ind hv_heavy M hM_acc hM_disj cutToC hcapC hcapR
  obtain ⟨μ, hreach, hstab⟩ := hweak p M hM_acc
  exact hno μ hreach hstab

/-- **Forward obstruction (scalar form, from Theorem 11)**:
`CutCoverOddCycle G k` implies `¬ WeakConvBound G k` for every `G` and `k ≥ 1`. -/
theorem not_weakConvBound_of_cutCoverOddCycle'
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hcc : CutCoverOddCycle G k) : ¬ WeakConvBound G k := by
  rw [← vecWeakConvBound_const_iff]
  exact not_vecWeakConvBound_of_vecCutCoverOddCycle (fun _ => hk) hcc

end Definitions

section ChordReduction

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

/-- **Chord Reduction Lemma**: Any (not necessarily induced) odd cycle `v : Fin m → α` in `H_k(G)`
with an acceptable disjoint matching `M` and valid cut-cover `cutToC` reduces to an **induced**
odd cycle with a valid cut-cover (`VecCutCoverOddCycle G k`). -/
theorem vecCutCoverOddCycle_of_oddCycle_cutCover
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_heavy : ∀ i : Fin m, 2 * k (v i) ≤ G.degree (v i))
    (M : Matching α) (hM_acc : IsAcceptable G M) (hM_disj : ∀ i : Fin m, M.val (v i) = v i)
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
    VecCutCoverOddCycle G k := by
  classical
  induction m using Nat.strongRecOn generalizing M with
  | ind m ih =>
    by_cases hind : ∀ i j : Fin m, G.Adj (v i) (v j) →
        j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
        j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    · exact ⟨m, hm, hodd, v, hv_inj, hv_adj, hind, hv_heavy, M, cutToC, hM_acc, hM_disj,
        hcapC, hcapR⟩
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
        M' hM'_acc hM'_disj hcapC' hcapR'

end ChordReduction

section ExactKOne

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Any walk `p : G.Walk a b` splits at step `k ≤ p.length` into a prefix of length `k`
and a suffix of length `p.length - k`. -/
private theorem walk_split_at {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    ∀ k ≤ p.length,
      ∃ (p₁ : G.Walk a (p.getVert k)) (p₂ : G.Walk (p.getVert k) b),
        p₁.length = k ∧ p₂.length = p.length - k := by
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.nil, rfl, rfl⟩
  | @cons u v w hadj q ih =>
    intro k hk
    cases k with
    | zero =>
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.cons hadj q, rfl, rfl⟩
    | succ k' =>
      have hk' : k' ≤ q.length := by simp at hk; omega
      obtain ⟨q₁, q₂, h1, h2⟩ := ih k' hk'
      refine ⟨SimpleGraph.Walk.cons hadj q₁, q₂, ?_, ?_⟩
      · simp [h1]
      · simp [h2]

omit [Fintype α] [DecidableEq α] in
/-- Any walk `p : G.Walk a b` splits at `i ≤ j ≤ p.length` into three subwalks. -/
private theorem walk_split_two {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    ∀ i j, i ≤ j → j ≤ p.length →
      ∃ (p₁ : G.Walk a (p.getVert i))
        (p₂ : G.Walk (p.getVert i) (p.getVert j))
        (p₃ : G.Walk (p.getVert j) b),
        p₁.length = i ∧ p₂.length = j - i ∧ p₃.length = p.length - j := by
  induction p with
  | nil =>
    intro i j hij hj
    have hi0 : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0
    exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.nil, SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
  | @cons u v w hadj q ih =>
    intro i j hij hj
    cases i with
    | zero =>
      obtain ⟨p₂, p₃, h2, h3⟩ := walk_split_at (SimpleGraph.Walk.cons hadj q) j hj
      exact ⟨SimpleGraph.Walk.nil, p₂, p₃, rfl, by simpa using h2, h3⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' ≤ q.length := by simp at hj; omega
        obtain ⟨q₁, q₂, q₃, h1, h2, h3⟩ := ih i' j' (by omega) hj'
        refine ⟨SimpleGraph.Walk.cons hadj q₁, q₂, q₃, ?_, ?_, ?_⟩
        · simp [h1]
        · simpa [Nat.succ_sub_succ] using h2
        · simp [h3]

omit [Fintype α] [DecidableEq α] in
/-- Consecutive vertices along a walk are adjacent in `G`. -/
private theorem walk_adj_getVert_succ {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    ∀ k, k + 1 ≤ p.length → G.Adj (p.getVert k) (p.getVert (k + 1)) := by
  induction p with
  | nil => intro k hk; simp at hk
  | @cons u v w hadj q ih =>
    intro k hk
    cases k with
    | zero => simpa using hadj
    | succ k' =>
      have hk' : k' + 1 ≤ q.length := by simp at hk; omega
      exact ih k' hk'

omit [Fintype α] [DecidableEq α] in
/-- Every non-bipartite graph contains a simple (injective) odd cycle `v : Fin m → α` (`3 ≤ m`,
`Odd m`). -/
private theorem exists_simple_oddCycle_of_not_isBipartite {G : SimpleGraph α}
    (hnb : ¬ G.IsBipartite) :
    ∃ (m : ℕ) (_ : 3 ≤ m) (_ : Odd m) (v : Fin m → α),
      Function.Injective v ∧
      (∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
  classical
  have hex : ∃ m : ℕ, Odd m ∧ ∃ u : α, ∃ w : G.Walk u u, w.length = m := by
    by_contra hall
    push_neg at hall
    apply hnb
    rw [SimpleGraph.IsBipartite, SimpleGraph.two_colorable_iff_forall_loop_even]
    intro u w
    rw [← Nat.not_odd_iff_even]
    intro ho
    exact hall w.length ho u w rfl
  let m := Nat.find hex
  have hm_spec : Odd m ∧ ∃ u : α, ∃ w : G.Walk u u, w.length = m := Nat.find_spec hex
  have hm_min : ∀ m' < m, ¬ (Odd m' ∧ ∃ u : α, ∃ w : G.Walk u u, w.length = m') :=
    fun m' hlt => Nat.find_min hex hlt
  obtain ⟨hodd, u, w, hw_len⟩ := hm_spec
  have hm_ge3 : 3 ≤ m := by
    rcases hodd with ⟨q, hq⟩
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hw1 : w.length = 1 := hw_len.trans hm1
    have hadj : G.Adj (w.getVert 0) (w.getVert 1) := walk_adj_getVert_succ w 0 (by omega)
    have h0 : w.getVert 0 = u := by simp
    have h1 : w.getVert 1 = u := by
      have : w.getVert w.length = u := SimpleGraph.Walk.getVert_length w
      rwa [hw1] at this
    rw [h0, h1] at hadj
    exact G.loopless u hadj
  let v : Fin m → α := fun i => w.getVert i.val
  have hv_inj : Function.Injective v := by
    intro a b hab
    by_contra hne
    have hcontra : ∀ i j : Fin m, i.val < j.val → v i = v j → False := by
      intro i j hij hveq
      obtain ⟨p₁, p₂, p₃, hp1, hp2, hp3⟩ := walk_split_two w i.val j.val (by omega) (by omega)
      have hveq' : w.getVert i.val = w.getVert j.val := hveq
      let loop1 : G.Walk (w.getVert i.val) (w.getVert i.val) := p₂.copy rfl hveq'.symm
      let loop2 : G.Walk (w.getVert j.val) (w.getVert j.val) := p₃.append (p₁.copy rfl hveq')
      have hl1 : loop1.length = j.val - i.val := by
        dsimp only [loop1]; rw [SimpleGraph.Walk.length_copy, hp2]
      have hl2 : loop2.length = m - j.val + i.val := by
        dsimp only [loop2]
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hp3, hp1, hw_len]
      have hsum : loop1.length + loop2.length = m := by omega
      have hlt1 : loop1.length < m := by omega
      have hlt2 : loop2.length < m := by omega
      by_cases ho1 : Odd loop1.length
      · exact hm_min loop1.length hlt1 ⟨ho1, w.getVert i.val, loop1, rfl⟩
      · have ho2 : Odd loop2.length := by
          rcases hodd with ⟨q, hq⟩
          rw [Nat.not_odd_iff_even] at ho1
          rcases ho1 with ⟨r, hr⟩
          exact ⟨q - r, by omega⟩
        exact hm_min loop2.length hlt2 ⟨ho2, w.getVert j.val, loop2, rfl⟩
    have : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne this with h | h
    · exact hcontra a b h hab
    · exact hcontra b a h hab.symm
  have hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlast : i.val + 1 < m
    · have hidx : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val + 1, hlast⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlast)
      rw [hidx]
      exact walk_adj_getVert_succ w i.val (by omega)
    · have hi : i.val + 1 = m := by omega
      have hidx : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
        ext; dsimp only; rw [hi, Nat.mod_self]
      rw [hidx]
      have hadj := walk_adj_getVert_succ w i.val (by omega)
      have hend : w.getVert (i.val + 1) = w.getVert 0 := by
        rw [hi, ← hw_len, SimpleGraph.Walk.getVert_length w]; simp
      simpa [v, hend] using hadj
  exact ⟨m, hm_ge3, hodd, v, hv_inj, hv_adj⟩

/-- **Theorem 14a (`k = 1` Cut-Cover Equivalence for ALL Finite Graphs)**:
At `k = 1`, `CutCoverOddCycle G 1` holds if and only if `G` is not bipartite (no degree bound). -/
theorem cutCoverOddCycle_one_iff_not_isBipartite
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    CutCoverOddCycle G 1 ↔ ¬ G.IsBipartite := by
  classical
  constructor
  · intro hcc hbip
    apply not_weakConvBound_of_cutCoverOddCycle' (le_refl 1) hcc
    intro p
    exact weakConverges_of_isBipartite G hbip p.rank (le_refl 1)
  · intro hnb
    obtain ⟨m, hm, hodd, v, hv_inj, hv_adj⟩ := exists_simple_oddCycle_of_not_isBipartite hnb
    let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let prv : Fin m → Fin m := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have h_nxt_prv : ∀ i : Fin m, nxt (prv i) = i := by
      intro i; ext; dsimp only [nxt, prv]
      have hi := i.isLt
      have h1 : (i.val + m - 1) % m + 1 ≡ i.val + m [MOD m] := by
        have := (Nat.mod_modEq (i.val + m - 1) m).add_right 1
        rwa [show i.val + m - 1 + 1 = i.val + m by omega] at this
      calc ((i.val + m - 1) % m + 1) % m = (i.val + m) % m := h1
        _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have h_prv_adj : ∀ i : Fin m, G.Adj (v i) (v (prv i)) := by
      intro i
      have h : G.Adj (v (prv i)) (v (nxt (prv i))) := hv_adj (prv i)
      rw [h_nxt_prv i] at h
      exact h.symm
    have h_nxt_ne_prv : ∀ i : Fin m, nxt i ≠ prv i := by
      intro i heq
      have hv := congrArg Fin.val heq
      dsimp only [nxt, prv] at hv
      have hi := i.isLt
      have h1 : (i.val + 1) % m = if i.val + 1 < m then i.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show i.val + 1 = m by omega, Nat.mod_self]
      have h2 : (i.val + m - 1) % m = if i.val = 0 then m - 1 else i.val - 1 := by
        split_ifs with h0
        · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
        · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hv; split_ifs at hv <;> omega
    have hv_deg2 : ∀ i : Fin m, 2 * 1 ≤ G.degree (v i) := by
      intro i
      have hsub : ({v (nxt i), v (prv i)} : Finset α) ⊆ G.neighborFinset (v i) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact hv_adj i
        · exact h_prv_adj i
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h => h_nxt_ne_prv i (hv_inj h)),
        SimpleGraph.card_neighborFinset_eq_degree] at hcard
      omega
    refine vecCutCoverOddCycle_of_oddCycle_cutCover (k := fun _ => 1) hm hodd v hv_inj hv_adj
      hv_deg2 (emptyMatching α) (fun _ => Or.inl rfl) (fun _ => rfl) (fun _ _ => True) ?_ ?_
    · intro i
      have hsub : ((G.neighborFinset (v i)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ (emptyMatching α).val w = w ∧ 1 ≤ G.degree w ∧ True) ⊆
          (G.neighborFinset (v i)) \ {v (nxt i), v (prv i)} := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton] at hw ⊢
        exact ⟨hw.1, by rintro (rfl | rfl); exact hw.2.1 (nxt i) rfl; exact hw.2.1 (prv i) rfl⟩
      have hpair_sub : ({v (nxt i), v (prv i)} : Finset α) ⊆ G.neighborFinset (v i) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact hv_adj i
        · exact h_prv_adj i
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub,
        Finset.card_pair (fun h => h_nxt_ne_prv i (hv_inj h)),
        SimpleGraph.card_neighborFinset_eq_degree] at hle
      simpa using hle
    · intro w _ _ _
      simp

/-- **Theorem 14b (Exact `k = 1` Weak Convergence Characterization for ALL Finite Graphs)**:
`WeakConvBound G 1 ↔ G.IsBipartite ↔ ¬ CutCoverOddCycle G 1`.
(At `k = 1`, `WeakConvBound G 1 ↔ G.IsBipartite` recovers Roth & Vande Vate 1990 and
Abeledo & Isaak 1991.) -/
theorem weakConvBound_one_iff_isBipartite
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    WeakConvBound G 1 ↔ G.IsBipartite := by
  constructor
  · intro hweak
    by_contra hnb
    have hcc : CutCoverOddCycle G 1 := (cutCoverOddCycle_one_iff_not_isBipartite G).mpr hnb
    exact not_weakConvBound_of_cutCoverOddCycle' (le_refl 1) hcc hweak
  · intro hbip p
    exact weakConverges_of_isBipartite G hbip p.rank (le_refl 1)

theorem weakConvBound_one_iff_not_cutCoverOddCycle
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    WeakConvBound G 1 ↔ ¬ CutCoverOddCycle G 1 := by
  rw [weakConvBound_one_iff_isBipartite, cutCoverOddCycle_one_iff_not_isBipartite, not_not]

end ExactKOne

section SinkSCCInvariants

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Generic Sink SCC Lemma**: For any relation `R` on a finite type `β` and starting state `x₀`,
there exists a non-empty finite set `S` reachable from `x₀` that is closed under `R` and strongly
connected under `Relation.ReflTransGen R`. -/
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

/-- Vertices matched via an inactive edge in `μ` (vector threshold `k`). -/
private noncomputable def vecInactVerts (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) (μ : Matching α) : Finset α :=
  open Classical in
  Finset.univ.filter fun x =>
    μ.val x ≠ x ∧ ¬ IsActiveEdge G rank k s(x, μ.val x)

/-- Vertices matched via a permanently locked `T-T` edge (`rank x (μ x) ≤ k x ∧ rank (μ x) x ≤ k (μ x)`). -/
private noncomputable def vecLockedVerts (rank : α → α → ℕ) (k : α → ℕ) (μ : Matching α) :
    Finset α :=
  open Classical in
  Finset.univ.filter fun x =>
    μ.val x ≠ x ∧ rank x (μ.val x) ≤ k x ∧ rank (μ.val x) x ≤ k (μ.val x)

/-- Set of unmatched (single) vertices of `μ`. -/
private def singleVerts (μ : Matching α) : Finset α :=
  Finset.univ.filter fun x => μ.val x = x

private theorem vecInactVerts_subset_of_step {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {μ ν : Matching α}
    (hstep : VecKBlockingStep G p.rank k μ ν) :
    vecInactVerts G p.rank k ν ⊆ vecInactVerts G p.rank k μ := by
  classical
  rcases hstep with ⟨hacc, i, j, hb, rfl⟩
  have hact_ij : IsActiveEdge G p.rank k s(i, j) := isActiveEdge_of_vecKBlockingPair p hacc hb
  intro x hx
  simp only [vecInactVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  by_cases hxi : x = i
  · subst hxi; rw [blockingMove_apply_left] at hx; exact absurd hact_ij hx.2
  by_cases hxj : x = j
  · subst hxj; rw [blockingMove_apply_right] at hx; rw [Sym2.eq_swap] at hx; exact absurd hact_ij hx.2
  by_cases hmi : x = μ.val i
  · exfalso; apply hx.1; change blockingMoveFun μ i j x = x
    rw [hmi] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
  by_cases hmj : x = μ.val j
  · exfalso; apply hx.1; change blockingMoveFun μ i j x = x
    rw [hmj] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
  · rw [blockingMove_apply_other μ _ _ hxi hxj hmi hmj] at hx
    exact hx

private theorem vecInactVerts_subset_of_reachable {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {μ ν : Matching α}
    (hreach : VecKReachable G p.rank k μ ν) :
    vecInactVerts G p.rank k ν ⊆ vecInactVerts G p.rank k μ := by
  induction hreach with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact (vecInactVerts_subset_of_step p hstep).trans ih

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

/-- A non-empty, closed, strongly connected component `S` of `VecKBlockingStep` containing only
acceptable non-`k`-stable matchings. -/
private structure IsSinkSCC (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (k : α → ℕ) (S : Finset (Matching α)) : Prop where
  nonempty : S.Nonempty
  acc : ∀ μ ∈ S, IsAcceptable G μ
  closed : ∀ μ ∈ S, ∀ ν, VecKBlockingStep G p.rank k μ ν → ν ∈ S
  conn : ∀ μ ∈ S, ∀ ν ∈ S, VecKReachable G p.rank k μ ν
  nostab : ∀ μ ∈ S, ¬ IsVecKStable G p.rank k μ

private theorem IsSinkSCC.inactVerts_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ ν : Matching α} (hμ : μ ∈ S) (hν : ν ∈ S) :
    vecInactVerts G p.rank k μ = vecInactVerts G p.rank k ν :=
  Finset.Subset.antisymm
    (vecInactVerts_subset_of_reachable p (hS.conn ν hν μ hμ))
    (vecInactVerts_subset_of_reachable p (hS.conn μ hμ ν hν))

private theorem IsSinkSCC.lockedVerts_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} {S : Finset (Matching α)}
    (hS : IsSinkSCC G p k S) {μ ν : Matching α} (hμ : μ ∈ S) (hν : ν ∈ S) :
    vecLockedVerts p.rank k μ = vecLockedVerts p.rank k ν :=
  Finset.Subset.antisymm
    (vecLockedVerts_subset_of_reachable p (hS.conn μ hμ ν hν))
    (vecLockedVerts_subset_of_reachable p (hS.conn ν hν μ hμ))

private theorem IsSinkSCC.not_mem_inactVerts_of_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y) :
    x ∉ vecInactVerts G p.rank k μ := by
  classical
  let ν := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hstep : VecKBlockingStep G p.rank k μ ν := ⟨hS.acc μ hμ, x, y, hb, rfl⟩
  have hν : ν ∈ S := hS.closed μ hμ ν hstep
  have hact : IsActiveEdge G p.rank k s(x, y) := isActiveEdge_of_vecKBlockingPair p (hS.acc μ hμ) hb
  intro hx
  rw [hS.inactVerts_eq hμ hν] at hx
  simp only [vecInactVerts, Finset.mem_filter, Finset.mem_univ, true_and, ν,
    blockingMove_apply_left] at hx
  exact hx.2 hact

/-- **Magic Lemma under `deg x < 3 * k x`**:
In any sink SCC `S`, if a matched vertex `x` participates in a `k`-blocking pair `(x, y)`,
then `p.rank x y ≤ k x`. -/
private theorem IsSinkSCC.rank_le_of_matched_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y)
    (hmatched : μ.val x ≠ x) :
    p.rank x y ≤ k x := by
  classical
  have hnin : x ∉ vecInactVerts G p.rank k μ := hS.not_mem_inactVerts_of_blocking hμ hb
  simp only [vecInactVerts, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnin
  have hact := isActiveEdge_symm (hnin hmatched)
  have hd := hdeg x
  have h1 := hb.2.2.1
  have h2 := hact.2.1
  omega

/-- No `T-T` blocking pair can ever fire inside a sink SCC `S`. -/
private theorem IsSinkSCC.not_both_top_of_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ}
    {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y) :
    ¬ (p.rank x y ≤ k x ∧ p.rank y x ≤ k y) := by
  classical
  rintro ⟨hxy, hyx⟩
  let ν := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hstep : VecKBlockingStep G p.rank k μ ν := ⟨hS.acc μ hμ, x, y, hb, rfl⟩
  have hν : ν ∈ S := hS.closed μ hμ ν hstep
  have hxν : x ∈ vecLockedVerts p.rank k ν := by
    simp only [vecLockedVerts, Finset.mem_filter, Finset.mem_univ, true_and, ν,
      blockingMove_apply_left]
    exact ⟨G.ne_of_adj hb.1 |>.symm, hxy, hyx⟩
  rw [← hS.lockedVerts_eq hμ hν] at hxν
  simp only [vecLockedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hxν
  have hpos := p.rank_pos x y hb.1
  have := hb.2.2.1; have := hxν.2.1; omega

/-- Under `deg v < 3 * k v`, every blocking pair in a sink SCC `S` has at least one single endpoint. -/
private theorem IsSinkSCC.single_left_or_right {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y) :
    μ.val x = x ∨ μ.val y = y := by
  by_contra h
  push_neg at h
  have h1 := hS.rank_le_of_matched_blocking hdeg hμ hb h.1
  have hb_sym : IsVecKBlockingPair G p.rank k μ y x :=
    ⟨hb.1.symm, fun heq => hb.2.1 (by rw [← heq, μ.2 y]), hb.2.2.2, hb.2.2.1⟩
  have h2 := hS.rank_le_of_matched_blocking hdeg hμ hb_sym h.2
  exact hS.not_both_top_of_blocking hμ hb ⟨h1, h2⟩

/-- Under `deg v < 3 * k v`, `singleVerts` cardinality is constant across the sink SCC `S`. -/
private theorem IsSinkSCC.singleCount_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ ν : Matching α} (hμ : μ ∈ S) (hν : ν ∈ S) :
    (singleVerts μ).card = (singleVerts ν).card := by
  have hle : ∀ {a b : Matching α}, a ∈ S → VecKReachable G p.rank k a b →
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
      rcases hstep with ⟨_, i, j, hb, rfl⟩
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

/-- Exact structure of EVERY blocking pair `(x, y)` in a sink SCC `S` under `deg v < 3 * k v`:
never both single, never both matched, and when `μ x ≠ x` and `μ y = y`, we have
`rank x y ≤ k x`, `k y < rank y x`, `2 * k x ≤ deg x`, and `2 * k y ≤ deg y`. -/
private theorem IsSinkSCC.not_both_single_of_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y) :
    ¬ (μ.val x = x ∧ μ.val y = y) := by
  rintro ⟨hx, hy⟩
  let ν := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
  have hν : ν ∈ S := hS.closed μ hμ ν ⟨hS.acc μ hμ, x, y, hb, rfl⟩
  have hcard := singleVerts_card_of_both_single μ (G.ne_of_adj hb.1) hb.2.1 hx hy
  have heq := hS.singleCount_eq hdeg hμ hν
  dsimp only [ν] at heq; omega

private theorem IsSinkSCC.deg_bounds_of_blocking {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {x y : α} (hb : IsVecKBlockingPair G p.rank k μ x y)
    (hx : μ.val x ≠ x) :
    p.rank x y ≤ k x ∧ k y < p.rank y x ∧ 2 * k x ≤ G.degree x ∧ 2 * k y ≤ G.degree y := by
  have hy : μ.val y = y := (hS.single_left_or_right hdeg hμ hb).resolve_left hx
  have hxy : p.rank x y ≤ k x := hS.rank_le_of_matched_blocking hdeg hμ hb hx
  have hyx : k y < p.rank y x := by
    by_contra hle; push_neg at hle
    exact hS.not_both_top_of_blocking hμ hb ⟨hxy, hle⟩
  have hact_xy := isActiveEdge_symm (isActiveEdge_of_vecKBlockingPair p (hS.acc μ hμ) hb)
  have hdy : 2 * k y ≤ G.degree y := by have := hact_xy.2.2; omega
  have hnin : x ∉ vecInactVerts G p.rank k μ := hS.not_mem_inactVerts_of_blocking hμ hb
  have hact_xm := by
    classical
    simp only [vecInactVerts, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnin
    exact isActiveEdge_symm (hnin hx)
  have hpos_xy := p.rank_pos x y hb.1
  have hdx : 2 * k x ≤ G.degree x := by
    have := hb.2.2.1; have := hact_xm.2.1; omega
  exact ⟨hxy, hyx, hdx, hdy⟩

/-- In a sink SCC `S` under `deg v < 3 * k v`, NO active edge can join two simultaneously single
vertices of any `μ ∈ S`. -/
private theorem IsSinkSCC.not_active_of_both_single {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {u w : α} (hu : μ.val u = u) (hw : μ.val w = w) :
    ¬ IsActiveEdge G p.rank k s(u, w) := by
  intro hact
  obtain ⟨hadj, hru, hrw⟩ := isActiveEdge_symm hact
  have hneq : μ.val u ≠ w := by rw [hu]; exact G.ne_of_adj hadj
  have hb : IsVecKBlockingPair G p.rank k μ u w :=
    ⟨hadj, hneq, by rw [hu, p.rank_self]; exact hru, by rw [hw, p.rank_self]; exact hrw⟩
  exact hS.not_both_single_of_blocking hdeg hμ hb ⟨hu, hw⟩

end SinkSCCInvariants

section SingleHoleSCC

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A vertex `x` is moving on a set of matchings `T` if it is single in some `μ ∈ T`
and matched in some `ν ∈ T`. -/
private def isMovOn (T : Finset (Matching α)) (x : α) : Prop :=
  (∃ μ ∈ T, μ.val x = x) ∧ (∃ μ ∈ T, μ.val x ≠ x)

/-- A vertex `x` is permanently single on `T`. -/
private def isSingOn (T : Finset (Matching α)) (x : α) : Prop :=
  ∀ μ ∈ T, μ.val x = x

/-- A vertex `x` is permanently matched to the same partner on `T`. -/
private def isFixOn (T : Finset (Matching α)) (x : α) : Prop :=
  ∃ y : α, y ≠ x ∧ ∀ μ ∈ T, μ.val x = y

omit [Fintype α] in
/-- Along any `ReflTransGen R` path where `x`'s partner changes from `y`, there is a single step
where `x`'s partner leaves `y`. -/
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
/-- Helper: symmetry of `IsVecKBlockingPair` and `blockingMove`. -/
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

/-- **Generic Sub-SCC Partition Lemma**:
For any non-empty strongly connected sub-component `T ⊆ S` (under a sub-relation `R` of
`VecKBlockingStep` on `T`), every vertex is either moving, permanently single, or permanently
matched on `T`, and every moving vertex has `2 * k x ≤ G.degree x`. -/
private theorem sub_scc_partition {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S T : Finset (Matching α)} (hS : IsSinkSCC G p k S) (hTS : ∀ μ ∈ T, μ ∈ S)
    (R : Matching α → Matching α → Prop)
    (hR : ∀ a b, R a b → a ∈ T ∧ b ∈ T ∧ VecKBlockingStep G p.rank k a b)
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
    · -- `x` changed directly from `μ₁.val x ≠ x` to `b.val x ≠ x`, so `x` initiated the blocking pair!
      rcases hstep with ⟨_, i, j, hb_ij, rfl⟩
      have haS : a ∈ S := hTS a haT
      have hrank_le : p.rank x ((blockingMove a (G.ne_of_adj hb_ij.1) hb_ij.2.1).val x) ≤ k x := by
        by_cases hxi : x = i
        · subst hxi
          rw [blockingMove_apply_left]
          exact hS.rank_le_of_matched_blocking hdeg haS hb_ij (ha_x.trans_ne hμ₁_ne)
        by_cases hxj : x = j
        · subst hxj
          rw [blockingMove_apply_right]
          exact hS.rank_le_of_matched_blocking hdeg haS (blockingPair_symm hb_ij)
            (ha_x.trans_ne hμ₁_ne)
        by_cases hmi : x = a.val i
        · exfalso; apply hb_sing; change blockingMoveFun a i j x = x
          rw [hmi] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
        by_cases hmj : x = a.val j
        · exfalso; apply hb_sing; change blockingMoveFun a i j x = x
          rw [hmj] at hxi hxj ⊢; simp [blockingMoveFun, hxi, hxj]
        · exfalso; apply hb_x
          rw [blockingMove_apply_other a _ _ hxi hxj hmi hmj, ha_x]
      -- Now trace `b →* μ₁` in `T` to find the first step where `x` leaves `b.val x`.
      let y := (blockingMove a (G.ne_of_adj hb_ij.1) hb_ij.2.1).val x
      have hy_ne : μ₁.val x ≠ y := Ne.symm hb_x
      obtain ⟨c, d, hcd, hc_x, hd_x⟩ :=
        exists_first_partner_change (hT_conn _ hbT μ₁ hμ₁T) rfl hy_ne
      obtain ⟨hcT, hdT, hstep2⟩ := hR c d hcd
      rcases hstep2 with ⟨_, i', j', hb2, rfl⟩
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
    rcases hstep with ⟨_, i, j, hb, rfl⟩
    have haS : a ∈ S := hTS a haT
    by_cases hxi : x = i
    · subst hxi
      have hj_ne : a.val j ≠ j := fun hj =>
        hS.not_both_single_of_blocking hdeg haS hb ⟨ha_x, hj⟩
      exact (hS.deg_bounds_of_blocking hdeg haS (blockingPair_symm hb) hj_ne).2.2.2
    by_cases hxj : x = j
    · subst hxj
      have hi_ne : a.val i ≠ i := fun hi =>
        hS.not_both_single_of_blocking hdeg haS hb ⟨hi, ha_x⟩
      exact (hS.deg_bounds_of_blocking hdeg haS hb hi_ne).2.2.2
    · exfalso; apply hb_x
      have hmi : x ≠ a.val i := fun h => by
        have : a.val x = i := by rw [h, a.2 i]
        exact hxi (ha_x.symm.trans this)
      have hmj : x ≠ a.val j := fun h => by
        have : a.val x = j := by rw [h, a.2 j]
        exact hxj (ha_x.symm.trans this)
      rw [blockingMove_apply_other a _ _ hxi hxj hmi hmj, ha_x]
  exact ⟨hpart, hheavy⟩

/-- **Stuck-Hole Permanence Lemma**:
In a sink SCC `S` under `deg v < 3 * k v`, NO moving hole `h` (`isMovOn S h ∧ μ.val h = h`)
can ever be stuck: there ALWAYS exists a blocking pair `(x, h)` at `μ` (with `μ.val x ≠ x`). -/
private theorem IsSinkSCC.exists_blocking_into_hole {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsSinkSCC G p k S)
    {μ : Matching α} (hμ : μ ∈ S) {h : α} (hmov : isMovOn S h) (hh : μ.val h = h) :
    ∃ x : α, IsVecKBlockingPair G p.rank k μ x h ∧ μ.val x ≠ x := by
  by_contra hstuck
  push_neg at hstuck
  have hno_blk : ∀ x : α, ¬ IsVecKBlockingPair G p.rank k μ x h := by
    intro x hbx
    exact hS.not_both_single_of_blocking hdeg hμ hbx ⟨hstuck x hbx, hh⟩
  -- Prove permanence along every `VecKReachable` path starting from `μ`!
  have hperm : ∀ ν : Matching α, VecKReachable G p.rank k μ ν →
      ν ∈ S ∧ ν.val h = h ∧ ∀ w : α, ¬ IsVecKBlockingPair G p.rank k ν w h := by
    intro ν hreach
    induction hreach with
    | refl => exact ⟨hμ, hh, hno_blk⟩
    | @tail a b _ hstep ih =>
      obtain ⟨haS, hah, hano⟩ := ih
      have hbS : b ∈ S := hS.closed a haS b hstep
      rcases hstep with ⟨_, i₀, j₀, hb₀, rfl⟩
      -- WLOG `a.val i ≠ i` and `a.val j = j`
      have hcanon : ∃ i j : α, ∃ hb : IsVecKBlockingPair G p.rank k a i j,
          a.val i ≠ i ∧ a.val j = j ∧
          blockingMove a (G.ne_of_adj hb₀.1) hb₀.2.1 =
          blockingMove a (G.ne_of_adj hb.1) hb.2.1 := by
        rcases hS.single_left_or_right hdeg haS hb₀ with hi | hj
        · have hj_ne : a.val j₀ ≠ j₀ := fun hj =>
            hS.not_both_single_of_blocking hdeg haS hb₀ ⟨hi, hj⟩
          exact ⟨j₀, i₀, blockingPair_symm hb₀, hj_ne, hi, blockingMove_symm a _ _⟩
        · have hi_ne : a.val i₀ ≠ i₀ := fun hi =>
            hS.not_both_single_of_blocking hdeg haS hb₀ ⟨hi, hj⟩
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
        have hrk := hS.rank_le_of_matched_blocking hdeg haS hb hi_ne
        have hpos := p.rank_pos w h hbw.1
        have h1 := hbw.2.2.1
        simp only [blockingMove_apply_left] at h1
        omega
      by_cases hwj : w = j
      · subst hwj
        have hact := isActiveEdge_of_vecKBlockingPair p (hS.acc b' hbS) hbw
        exact hS.not_active_of_both_single hdeg haS hj_eq hah hact
      by_cases hwmi : w = a.val i
      · have hbw_sing : b'.val w = w := by
          change blockingMoveFun a i j w = w
          rw [hwmi] at hwi hwj ⊢; simp [blockingMoveFun, hwi, hwj]
        exact hS.not_both_single_of_blocking hdeg hbS hbw ⟨hbw_sing, hbh⟩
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

/-- **Single-Hole Sink SCC Reduction**:
Inside any sink SCC `S` under `deg v < 3 * k v`, there exists a sub-SCC `S₁ ⊆ S` (under steps
keeping all frozen holes `H'` single) such that:
1. Every `μ ∈ S₁` has a **UNIQUE** vertex `h` satisfying `isMovOn S₁ h ∧ μ.val h = h`,
2. Every `μ ∈ S₁` has a step `μ → ν` in `S₁` into that unique hole `h` (with `μ.val x ≠ x`),
3. Every vertex of `α` is either `isMovOn S₁`, `isSingOn S₁`, or `isFixOn S₁`,
4. Every `u` with `isMovOn S₁ u` has `2 * k u ≤ G.degree u`.
(That no active edge joins a `u` with `isMovOn S₁ u` and a `w` with `isSingOn S₁ w` is derived
later, where this lemma is used.) -/
private theorem IsSinkSCC.exists_singleHole_scc {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : α → ℕ} (hdeg : ∀ v, G.degree v < 3 * k v)
    {S : Finset (Matching α)} (hS : IsSinkSCC G p k S) :
    ∃ (S₁ : Finset (Matching α)) (R₁ : Matching α → Matching α → Prop),
      S₁.Nonempty ∧
      (∀ μ ∈ S₁, μ ∈ S) ∧
      (∀ a b, R₁ a b → a ∈ S₁ ∧ b ∈ S₁ ∧ VecKBlockingStep G p.rank k a b) ∧
      (∀ μ ∈ S₁, ∃! h : α, isMovOn S₁ h ∧ μ.val h = h) ∧
      (∀ μ ∈ S₁, ∀ h : α, isMovOn S₁ h → μ.val h = h →
        ∃ (x : α) (hb : IsVecKBlockingPair G p.rank k μ x h),
          μ.val x ≠ x ∧ R₁ μ (blockingMove μ (G.ne_of_adj hb.1) hb.2.1)) ∧
      (∀ x : α, isMovOn S₁ x ∨ isSingOn S₁ x ∨ isFixOn S₁ x) ∧
      (∀ x : α, isMovOn S₁ x → 2 * k x ≤ G.degree x) := by
  classical
  -- Step 1: Pick `μ₀ ∈ S` and one moving hole `h₀` of `μ₀`.
  obtain ⟨μ₀, hμ₀S⟩ := hS.nonempty
  have hns₀ := hS.nostab μ₀ hμ₀S
  have hex_bp : ∃ x y, IsVecKBlockingPair G p.rank k μ₀ x y ∧ μ₀.val x ≠ x ∧ μ₀.val y = y := by
    by_contra hall
    push_neg at hall
    apply hns₀
    refine ⟨hS.acc μ₀ hμ₀S, fun x y hb => ?_⟩
    rcases hS.single_left_or_right hdeg hμ₀S hb with hx | hy
    · have hy_ne : μ₀.val y ≠ y := fun hy =>
        hS.not_both_single_of_blocking hdeg hμ₀S hb ⟨hx, hy⟩
      exact hall y x (blockingPair_symm hb) hy_ne hx
    · have hx_ne : μ₀.val x ≠ x := fun hx =>
        hS.not_both_single_of_blocking hdeg hμ₀S hb ⟨hx, hy⟩
      exact hall x y hb hx_ne hy
  obtain ⟨x₀, h₀, hb₀, _, hh₀_sing⟩ := hex_bp
  have hh₀_mov : isMovOn S h₀ := by
    refine ⟨⟨μ₀, hμ₀S, hh₀_sing⟩, ⟨blockingMove μ₀ (G.ne_of_adj hb₀.1) hb₀.2.1,
      hS.closed μ₀ hμ₀S _ ⟨hS.acc μ₀ hμ₀S, x₀, h₀, hb₀, rfl⟩, ?_⟩⟩
    rw [blockingMove_apply_right]; exact G.ne_of_adj hb₀.1
  -- Step 2: Freeze all other moving holes `H'` of `μ₀`.
  let H' : Finset α := Finset.univ.filter fun w => isMovOn S w ∧ μ₀.val w = w ∧ w ≠ h₀
  let Step0 : Matching α → Matching α → Prop := fun a b =>
    a ∈ S ∧ b ∈ S ∧ VecKBlockingStep G p.rank k a b ∧ ∀ w ∈ H', b.val w = w
  -- Key invariant along `ReflTransGen Step0 μ₀ μ`: `H'` stays single, and there is a UNIQUE
  -- `h ∉ H'` with `isMovOn S h ∧ μ.val h = h`!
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
      rcases hblk with ⟨_, i₀, j₀, hb_ij, rfl⟩
      have hcanon : ∃ i j : α, ∃ hb : IsVecKBlockingPair G p.rank k a i j,
          a.val i ≠ i ∧ a.val j = j ∧
          blockingMove a (G.ne_of_adj hb_ij.1) hb_ij.2.1 =
          blockingMove a (G.ne_of_adj hb.1) hb.2.1 := by
        rcases hS.single_left_or_right hdeg haS hb_ij with hi | hj
        · have hj_ne : a.val j₀ ≠ j₀ := fun hj =>
            hS.not_both_single_of_blocking hdeg haS hb_ij ⟨hi, hj⟩
          exact ⟨j₀, i₀, blockingPair_symm hb_ij, hj_ne, hi, blockingMove_symm a _ _⟩
        · have hi_ne : a.val i₀ ≠ i₀ := fun hi =>
            hS.not_both_single_of_blocking hdeg haS hb_ij ⟨hi, hj⟩
          exact ⟨i₀, j₀, hb_ij, hi_ne, hj, rfl⟩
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
      have hwi : w ≠ i := fun h => by subst h; simp [G.ne_of_adj hb.1 |>.symm] at hw_sing
      have hwj : w ≠ j := fun h => by subst h; simp [G.ne_of_adj hb.1] at hw_sing
      have hwmj : w ≠ a.val j := by rwa [hj_eq]
      have haw : a.val w = w := by
        rw [blockingMove_apply_other a _ _ hwi hwj hwz hwmj] at hw_sing
        exact hw_sing
      have hw_eq_ha : w = h_a := hha_uniq w ⟨hw_mov, haw, hw_notH'⟩
      exact hwj (hw_eq_ha.trans hj_eq_ha.symm)
  -- Step 3: Extract a sink SCC `S₁` of `Step0` starting from `μ₀`.
  obtain ⟨S₁, hS₁_ne, hS₁_reach0, hS₁_closed0, hS₁_conn0⟩ := exists_sink_scc Step0 μ₀
  have hS₁_sub : ∀ μ ∈ S₁, μ ∈ S := fun μ hμ => (hinv_step0 μ (hS₁_reach0 μ hμ)).1
  -- Restrict `Step0` to `R₁` on `S₁` so `sub_scc_partition` applies cleanly!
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
  obtain ⟨hpart₁, hheavy₁⟩ := sub_scc_partition hdeg hS hS₁_sub R₁
    (fun a b h => ⟨h.1, h.2.1, h.2.2.2.2.1⟩) hR₁_conn
  -- Every `μ ∈ S₁` has a `R₁`-step into its unique `S`-moving hole outside `H'`!
  have hstep_into : ∀ μ ∈ S₁, ∀ h : α, isMovOn S h → μ.val h = h → h ∉ H' →
      ∃ (x : α) (hb : IsVecKBlockingPair G p.rank k μ x h),
        μ.val x ≠ x ∧ R₁ μ (blockingMove μ (G.ne_of_adj hb.1) hb.2.1) := by
    intro μ hμS₁ h hh_mov hh_sing hh_notH'
    have hμS : μ ∈ S := hS₁_sub μ hμS₁
    obtain ⟨x, hb, hx_ne⟩ := hS.exists_blocking_into_hole hdeg hμS hh_mov hh_sing
    let ν := blockingMove μ (G.ne_of_adj hb.1) hb.2.1
    have hblk : VecKBlockingStep G p.rank k μ ν := ⟨hS.acc μ hμS, x, h, hb, rfl⟩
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
  -- Hence for EVERY `μ ∈ S₁`, the unique `h` with `isMovOn S h ∧ μ.val h = h ∧ h ∉ H'`
  -- IS ALSO the unique `h` with `isMovOn S₁ h ∧ μ.val h = h`!
  have huniq₁ : ∀ μ ∈ S₁, ∃! h : α, isMovOn S₁ h ∧ μ.val h = h := by
    intro μ hμS₁
    obtain ⟨_, hμH', ⟨h, ⟨hh_movS, hh_sing, hh_notH'⟩, hh_uniq⟩⟩ :=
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

end SingleHoleSCC

section WalkExtraction

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- At any vertex `u`, at most `t - 1` neighbors `w` satisfy `G.degree u + 1 < p.rank u w + t`. -/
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

/-- Restrict a matching `μ` to `α \ C` whenever `μ` maps `C` into `C`. -/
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


/-- **Main Constructive Extraction Lemma (`deg v < 3 * k v`)**:
Whenever `∀ v, G.degree v < 3 * k v` (which gives `1 ≤ k v`), and there exist a strict profile `p` and an
acceptable matching `μ_init` from which NO `k`-stable matching is reachable, `G` admits a
cut-cover induced odd cycle (`VecCutCoverOddCycle G k`). -/
private theorem exists_vecCutCoverOddCycle_of_not_reachable_stable
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hdeg : ∀ v, G.degree v < 3 * k v)
    (p : GraphProfile G) (μ_init : Matching α) (hacc_init : IsAcceptable G μ_init)
    (hno : ∀ μ : Matching α, VecKReachable G p.rank k μ_init μ → ¬ IsVecKStable G p.rank k μ) :
    VecCutCoverOddCycle G k := by
  classical
  -- Step 1: Extract a sink SCC `S` reachable from `μ_init`.
  obtain ⟨S, hS_ne, hS_reach, hS_closed, hS_conn⟩ :=
    exists_sink_scc (VecKBlockingStep G p.rank k) μ_init
  have hS_acc : ∀ μ ∈ S, IsAcceptable G μ := by
    intro μ hμ
    have hr := hS_reach μ hμ
    induction hr with
    | refl => exact hacc_init
    | tail _ hs _ => exact hs.isAcceptable_right
  have hS : IsSinkSCC G p k S :=
    ⟨hS_ne, hS_acc, hS_closed, hS_conn, fun μ hμ => hno μ (hS_reach μ hμ)⟩
  -- Step 2: Reduce to a single-hole sink SCC `S₁ ⊆ S`.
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
    fun n => hS.rank_le_of_matched_blocking hdeg (hS₁_sub _ (hμ_mem n)) (hbp n) (hx_matched n)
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
  -- Step 5: Pigeonhole gives the first step `t_hit` breaking a previously formed edge `s(xSeq i, hSeq i)`.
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
  -- Orientation is forced because `xSeq i` is at `T` (`rank ≤ k`)!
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
  -- Helper: pairwise distinctness of all `{hSeq r | r ≤ t_hit} ∪ {xSeq r | r < t_hit}`!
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
          -- `G.Adj (hSeq (r + 1)) (xSeq r)` where `r = t_hit - (a.val / 2 + 1)`!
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
    · -- `u = hSeq (j + 1)` with `j = t_hit - a.val / 2 - 1` (`i ≤ j < t_hit`)
      set j := t_hit - a.val / 2 - 1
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
    · -- `u = xSeq j` with `j = t_hit - a.val / 2` (`i ≤ j < t_hit`)
      set j := t_hit - a.val / 2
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
  -- Every `w ∉ C` unmatched in `M` is permanently single on `S₁`!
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
  -- Step 8: Define `cutToC u w := G.degree u + 1 < p.rank u w + k u` and verify cut-cover!
  let cutToC : α → α → Prop := fun u w => G.degree u + 1 < p.rank u w + k u
  refine vecCutCoverOddCycle_of_oddCycle_cutCover hm hodd v hv_inj hv_adj hv_heavy
    M hM_acc hM_disj cutToC ?_ ?_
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
    -- Since `v a` is single in some `ν ∈ S₁ ⊆ S` while `w` is single in ALL `ν ∈ S₁`,
    -- `s(v a, w)` CANNOT be active!
    obtain ⟨⟨ν, hνS₁, hν_u⟩, _⟩ := hv_mov a
    have hno_act : ¬ IsActiveEdge G p.rank k s(v a, w) :=
      hS.not_active_of_both_single hdeg (hS₁_sub ν hνS₁) hν_u (hw_sing ν hνS₁)
    by_contra hle
    push_neg at hle
    have hle_u : p.rank (v a) w + k (v a) ≤ G.degree (v a) + 1 := by
      dsimp only [cutToC] at hncut; omega
    exact hno_act ⟨v a, w, rfl, hadj, hle_u, hle⟩

end WalkExtraction

section MainTheorems

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Theorem 13 (Exact Characterization of Weak `k`-Convergence Under `deg v < 3 * k v`, Vector Form)**:
For every finite simple graph `G` and every per-agent threshold vector `k : α → ℕ` with
`∀ v, 1 ≤ k v` and `∀ v, G.degree v < 3 * k v`:
`VecWeakConvBound G k ↔ ¬ VecCutCoverOddCycle G k`. -/
theorem vecWeakConvBound_iff_not_vecCutCoverOddCycle_of_deg_lt_three_mul
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hk : ∀ v, 1 ≤ k v) (hdeg : ∀ v, G.degree v < 3 * k v) :
    VecWeakConvBound G k ↔ ¬ VecCutCoverOddCycle G k := by
  constructor
  · intro hweak hcc
    exact not_vecWeakConvBound_of_vecCutCoverOddCycle hk hcc hweak
  · intro hncc p μ hacc
    by_contra hno
    push_neg at hno
    exact hncc (exists_vecCutCoverOddCycle_of_not_reachable_stable hdeg p μ hacc hno)

/-- **Theorem 13 (Scalar Form — Exact Characterization Under `Δ(G) < 3k`)**:
For every finite simple graph `G` and every `k ≥ 1` with `∀ v, G.degree v < 3 * k`:
`WeakConvBound G k ↔ ¬ CutCoverOddCycle G k`. -/
theorem weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v < 3 * k) :
    WeakConvBound G k ↔ ¬ CutCoverOddCycle G k := by
  rw [← vecWeakConvBound_const_iff, CutCoverOddCycle]
  exact vecWeakConvBound_iff_not_vecCutCoverOddCycle_of_deg_lt_three_mul (fun _ => hk) hdeg


/-- If `H_k(G) = G[{v | 2 * k ≤ G.degree v}]` is bipartite, then `¬ CutCoverOddCycle G k`. -/
theorem not_cutCoverOddCycle_of_highDeg_bipartite
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hbip : (G.induce {v : α | 2 * k ≤ G.degree v}).IsBipartite) :
    ¬ CutCoverOddCycle G k := by
  rintro ⟨m, hm, hodd, v, _, hv_adj, _, hv_heavy, _⟩
  obtain ⟨col⟩ := hbip
  let c : Fin m → Fin 2 := fun i => col ⟨v i, hv_heavy i⟩
  have hadj_c : ∀ i : Fin m, c i ≠ c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
    fun i => col.valid (hv_adj i)
  have hpar : ∀ t : ℕ, (ht : t < m) →
      (t % 2 = 0 → c ⟨t, ht⟩ = c ⟨0, by omega⟩) ∧
      (t % 2 = 1 → c ⟨t, ht⟩ ≠ c ⟨0, by omega⟩) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ t ih =>
      intro ht
      have ht' : t < m := by omega
      obtain ⟨he, ho⟩ := ih ht'
      have hstep : c ⟨t, ht'⟩ ≠ c ⟨t + 1, ht⟩ := by
        have h := hadj_c ⟨t, ht'⟩
        have hidx : (⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨t + 1, ht⟩ :=
          Fin.ext (Nat.mod_eq_of_lt ht)
        rwa [hidx] at h
      constructor
      · intro h0
        have h1 : t % 2 = 1 := by omega
        have hne : c ⟨t, ht'⟩ ≠ c ⟨0, by omega⟩ := ho h1
        have h_c0 := (c ⟨0, by omega⟩).isLt
        have h_ct := (c ⟨t, ht'⟩).isLt
        have h_ct1 := (c ⟨t + 1, ht⟩).isLt
        ext; by_contra hdiff
        have : (c ⟨t, ht'⟩).val ≠ (c ⟨0, by omega⟩).val := fun h => hne (Fin.ext h)
        have : (c ⟨t, ht'⟩).val ≠ (c ⟨t + 1, ht⟩).val := fun h => hstep (Fin.ext h)
        omega
      · intro h1
        have h0 : t % 2 = 0 := by omega
        rw [he h0] at hstep
        exact hstep.symm
  have hm1_even : (m - 1) % 2 = 0 := by rcases hodd with ⟨q, rfl⟩; omega
  have heq_last : c ⟨m - 1, by omega⟩ = c ⟨0, by omega⟩ := (hpar (m - 1) (by omega)).1 hm1_even
  have hwrap : c ⟨m - 1, by omega⟩ ≠ c ⟨0, by omega⟩ := by
    have h := hadj_c ⟨m - 1, by omega⟩
    have hidx : (⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
      ext; dsimp only; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    rwa [hidx] at h
  exact hwrap heq_last

/-- Every vertex of `sharpGraph k` (`k ≥ 2`) has degree at most `3 * k`. -/
theorem sharpGraph_degree_le_three_mul {k : ℕ} (hk : 2 ≤ k) (v : SharpVert k) :
    (sharpGraph k).degree v ≤ 3 * k := by
  classical
  have hcard : ∀ (S : Finset (SharpVert k)),
      (sharpGraph k).neighborFinset v ⊆ S → (sharpGraph k).degree v ≤ S.card := by
    intro S hsub
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hcard3 : ∀ (a b c : SharpVert k), ({a, b, c} : Finset (SharpVert k)).card ≤ 3 := fun a b c =>
    le_trans (Finset.card_insert_le a {b, c})
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le b {c}) (by simp)))
  have hcard2 : ∀ (a b : SharpVert k), ({a, b} : Finset (SharpVert k)).card ≤ 2 := fun a b =>
    le_trans (Finset.card_insert_le a {b}) (by simp)
  cases v with
  | core a =>
    fin_cases a
    · refine le_trans (hcard ({.core 1, .core 3, .core 4} ∪ Finset.univ.image SharpVert.leaf0) ?_) ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        cases w with
        | core b =>
          fin_cases b
          · exact (Bool.false_ne_true hw).elim
          · simp
          · exact (Bool.false_ne_true hw).elim
          · simp
          · simp
        | leaf0 j => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => exact (Bool.false_ne_true hw).elim
      · refine le_trans (Finset.card_union_le _ _) ?_
        have h1 := hcard3 (.core 1) (.core 3) (.core 4)
        have h2 : (Finset.univ.image (SharpVert.leaf0 (k := k))).card ≤ 3 * k - 3 :=
          le_trans Finset.card_image_le (by simp)
        omega
    · refine le_trans (hcard ({.core 0, .core 2, .core 4} ∪ Finset.univ.image SharpVert.leaf1) ?_) ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        cases w with
        | core b =>
          fin_cases b
          · simp
          · exact (Bool.false_ne_true hw).elim
          · simp
          · exact (Bool.false_ne_true hw).elim
          · simp
        | leaf1 j => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        | leaf0 _ | leaf2 _ | leaf3 _ | leaf4 _ => exact (Bool.false_ne_true hw).elim
      · refine le_trans (Finset.card_union_le _ _) ?_
        have h1 := hcard3 (.core 0) (.core 2) (.core 4)
        have h2 : (Finset.univ.image (SharpVert.leaf1 (k := k))).card ≤ 3 * k - 3 :=
          le_trans Finset.card_image_le (by simp)
        omega
    · refine le_trans (hcard ({.core 1, .core 3} ∪ Finset.univ.image SharpVert.leaf2) ?_) ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        cases w with
        | core b =>
          fin_cases b
          · exact (Bool.false_ne_true hw).elim
          · simp
          · exact (Bool.false_ne_true hw).elim
          · simp
          · exact (Bool.false_ne_true hw).elim
        | leaf2 j => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        | leaf0 _ | leaf1 _ | leaf3 _ | leaf4 _ => exact (Bool.false_ne_true hw).elim
      · refine le_trans (Finset.card_union_le _ _) ?_
        have h1 := hcard2 (.core 1) (.core 3)
        have h2 : (Finset.univ.image (SharpVert.leaf2 (k := k))).card ≤ 2 * k - 2 :=
          le_trans Finset.card_image_le (by simp)
        omega
    · refine le_trans (hcard ({.core 0, .core 2} ∪ Finset.univ.image SharpVert.leaf3) ?_) ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        cases w with
        | core b =>
          fin_cases b
          · simp
          · exact (Bool.false_ne_true hw).elim
          · simp
          · exact (Bool.false_ne_true hw).elim
          · exact (Bool.false_ne_true hw).elim
        | leaf3 j => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        | leaf0 _ | leaf1 _ | leaf2 _ | leaf4 _ => exact (Bool.false_ne_true hw).elim
      · refine le_trans (Finset.card_union_le _ _) ?_
        have h1 := hcard2 (.core 0) (.core 2)
        have h2 : (Finset.univ.image (SharpVert.leaf3 (k := k))).card ≤ 2 * k - 2 :=
          le_trans Finset.card_image_le (by simp)
        omega
    · refine le_trans (hcard ({.core 0, .core 1} ∪ Finset.univ.image SharpVert.leaf4) ?_) ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        cases w with
        | core b =>
          fin_cases b
          · simp
          · simp
          · exact (Bool.false_ne_true hw).elim
          · exact (Bool.false_ne_true hw).elim
          · exact (Bool.false_ne_true hw).elim
        | leaf4 j => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ => exact (Bool.false_ne_true hw).elim
      · refine le_trans (Finset.card_union_le _ _) ?_
        have h1 := hcard2 (.core 0) (.core 1)
        have h2 : (Finset.univ.image (SharpVert.leaf4 (k := k))).card ≤ k - 1 :=
          le_trans Finset.card_image_le (by simp)
        omega
  | leaf0 j =>
    refine le_trans (hcard {.core 0} ?_) (by simp; omega)
    intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
    cases w with
    | core b =>
      fin_cases b
      · simp
      all_goals exact (Bool.false_ne_true hw).elim
    | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => exact (Bool.false_ne_true hw).elim
  | leaf1 j =>
    refine le_trans (hcard {.core 1} ?_) (by simp; omega)
    intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
    cases w with
    | core b =>
      fin_cases b
      · exact (Bool.false_ne_true hw).elim
      · simp
      all_goals exact (Bool.false_ne_true hw).elim
    | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => exact (Bool.false_ne_true hw).elim
  | leaf2 j =>
    refine le_trans (hcard {.core 2} ?_) (by simp; omega)
    intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
    cases w with
    | core b =>
      fin_cases b
      · exact (Bool.false_ne_true hw).elim
      · exact (Bool.false_ne_true hw).elim
      · simp
      all_goals exact (Bool.false_ne_true hw).elim
    | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => exact (Bool.false_ne_true hw).elim
  | leaf3 j =>
    refine le_trans (hcard {.core 3} ?_) (by simp; omega)
    intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
    cases w with
    | core b =>
      fin_cases b
      · exact (Bool.false_ne_true hw).elim
      · exact (Bool.false_ne_true hw).elim
      · exact (Bool.false_ne_true hw).elim
      · simp
      · exact (Bool.false_ne_true hw).elim
    | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => exact (Bool.false_ne_true hw).elim
  | leaf4 j =>
    refine le_trans (hcard {.core 4} ?_) (by simp; omega)
    intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
    cases w with
    | core b =>
      fin_cases b
      · exact (Bool.false_ne_true hw).elim
      · exact (Bool.false_ne_true hw).elim
      · exact (Bool.false_ne_true hw).elim
      · exact (Bool.false_ne_true hw).elim
      · simp
    | leaf0 _ | leaf1 _ | leaf2 _ | leaf3 _ | leaf4 _ => exact (Bool.false_ne_true hw).elim

/-- **Theorem 13b (the degree hypothesis `deg v < 3 * k` cannot be `≤ 3 * k`)**:
For every `k ≥ 2`, `sharpGraph k` satisfies `∀ v, (sharpGraph k).degree v ≤ 3 * k` and
`¬ CutCoverOddCycle (sharpGraph k) k` (its heavy subgraph `H_k` is `C_4`, hence bipartite),
yet `¬ WeakConvBound (sharpGraph k) k` (and even `¬ WeakEmptyConvBound (sharpGraph k) k`).
Thus the strict degree bound `∀ v, G.degree v < 3 * k` in Theorem 13 cannot be weakened to `≤ 3 * k`
or dropped for any `k ≥ 2`. -/
theorem sharpGraph_not_cutCoverOddCycle_and_not_weakConvBound {k : ℕ} (hk : 2 ≤ k) :
    (∀ v : SharpVert k, (sharpGraph k).degree v ≤ 3 * k) ∧
    ¬ CutCoverOddCycle (sharpGraph k) k ∧
    ¬ WeakConvBound (sharpGraph k) k ∧
    ¬ WeakEmptyConvBound (sharpGraph k) k :=
  ⟨sharpGraph_degree_le_three_mul hk,
   not_cutCoverOddCycle_of_highDeg_bipartite (sharpGraph_highDeg_bipartite hk),
   not_weakConvBound_sharpGraph hk,
   not_weakEmptyConvBound_sharpGraph hk⟩

end MainTheorems

end Roommates.Convergence.WeakExact
