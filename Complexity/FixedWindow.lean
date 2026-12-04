import Complexity.CompleteWindow
import RoommatesGraph.CompleteLower
import RoommatesGraph.EvenDense4

/-!
# Complete Lists `K_N` at Fixed Offset `t ≥ 1` (`k = ⌊(N - 1)/2⌋ - t`)

For complete strict preference profiles on `K_N`, Fanelli and Moscardelli (ECAI 2025) and
subsequent work settled the exact always-YES threshold `K(K_N) = ⌊(N - 1)/2⌋` for all `N ≥ 7`
(offset `t = 0`; see `RoommatesGraph/CompleteLower.lean` and `RoommatesEven/Main.lean`).
At growing sublinear offsets, `Complexity/CompleteWindow.lean` derives an arithmetic corollary of
`Complexity/Inapprox.lean` reaching sparse odd market sizes `N ∈ {T^d, T^d + 1}` with
`T = (27 * m' - 1) / 2` and `k = (N - 1) / 2 - T` (yielding NP-hardness on those sizes subject to
the three standard external facts: 3-SAT is NP-complete, polynomial-time computability of the
reduction, and membership of `k-STABLE` in NP).

The fixed-offset boundary regime is `k = ⌊(N - 1)/2⌋ - t` for a **fixed** constant `t ≥ 1`, equivalently
`N = 2k + 1 + b` with fixed `b ≥ 2` (`b = 2t` for odd `N = 2k + 2t + 1`, `b = 2t + 1` for even
`N = 2k + 2t + 2`; note that `b = 1` gives `N = 2k + 2`, i.e. `t = 0`, which is already
unconditionally YES for `k ≥ 3` by public `Roommates.even_case`). Deciding `k`-stability for fixed
`t ≥ 1` remains open. This module proves structural theorems for this regime:

1. **Asymptotic Large-Uncovered / Empty-`G_k` Always-YES Theorem**
   (`exists_isKStable_of_large_uncovered`, `exists_isKStable_of_empty_mutualTopK`):
   for every fixed `b ≥ 2` and `δ ≥ 2`, whenever `k ≥ fixedWindowThreshold b δ`
   (an explicit polynomial `8δ³b² + 8δ³b + 4δ²b² + 16δ²b + 4δ² + 4δb + 6δ + 1`, e.g.
   `K₀(2, 2) = 621`, `N = 1245`) and a complete profile `p` on `K_{2k + 1 + b}` has a maximal
   matching `μ₀` of the mutual top-`k` graph `G_k` whose uncovered set `W` satisfies
   `δ * k ≤ (δ - 1) * |W|` (in particular, `G_k = ∅` gives `|W| = 2k + 1 + b` with `δ = 2`),
   `p` **always** admits a `k`-stable matching.
2. **Mutual-Top-`k` Matching-Number Sandwich and Tight Pigeonhole Excess Bound**
   (`no_instance_mutualTopK_sandwich`, `mutualTopK_excess_lower_bound`):
   combining (1) with `CompleteWindow.exists_isKStable_of_mutualTopK_cover`, every NO-instance on
   `K_{2k + 1 + b}` (`b ≥ 2`) with `k ≥ fixedWindowThreshold b δ` must have every maximal matching
   `μ₀` of `G_k` satisfy `3 ≤ |W|` and `(δ - 1) * |W| < δ * k`. Moreover, for every partition
   `M ⊔ W`, `|M| * |W| ≤ |E_ord(G_k[M])| + 2 * e(M → W) + |M| * b` (tight on the Chen profile for
   every `b ≥ 2`).
3. **Short Fixed-Offset NO-Instance Corollaries of Public Part 2**
   (`exists_no_isKStable_fixed_offset`, `exists_no_isKStable_t1_odd`,
   `exists_no_isKStable_t1_even`, `exists_no_isKStable_fixed_t`):
   1–9 line corollaries of public `RoommatesGraph/CompleteLower.lean` (Y. Chen 2026) recording that
   NO-instances already exist for all `k ≥ 1`, `b ≥ 2` (and all `t ≥ 1`, `N ≥ 2t + 5`).
4. **Finite empty-`G_k` obstruction at `t = 1`** (`exists_no_isKStable_empty_Gk_seven`): on `K_7`
   (`k = 2`, `b = 2`), the cyclic profile `Z_7` (previously used computationally as a `K(7) ≥ 3`
   witness in `Heman10x-NGU/solved-conjectures-H`,
   `problems/01-fanelli-moscardelli/verify.py` line 307) has **zero** mutual
   top-`2` edges (`G_2 = ∅`) and admits no `2`-stable matching, showing that the large-`k`
   condition in (1) is necessary.
-/

namespace Roommates.Complexity.FixedWindow

open Roommates
open Roommates.Complexity.CompleteWindow

/-! ## Section 1: Elementary `partnerRank` Counting Helpers -/

theorem card_filter_rank_le {N : ℕ} (p : CompleteProfile N) (x : Fin N)
    {r : ℕ} (hr : r ≤ N) :
    (Finset.univ.filter fun y : Fin N => p.partnerRank x y ≤ r).card = r := by
  classical
  let S := Finset.univ.filter fun y : Fin N => p.partnerRank x y ≤ r
  have himg : S.image (p.partnerRank x) = Finset.Icc 1 r := by
    ext t
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨p.partnerRank_pos x y, hy⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy⟩ := p.exists_partnerRank_eq x (t := t) h1 (by omega)
      exact ⟨y, by omega, hy⟩
  have hinj : Set.InjOn (p.partnerRank x) S := fun _ _ _ _ h => p.partnerRank_inj h
  rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]
  omega

theorem card_filter_rank_Icc {N : ℕ} (p : CompleteProfile N) (x : Fin N)
    {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ N) :
    (Finset.univ.filter fun y : Fin N => a ≤ p.partnerRank x y ∧ p.partnerRank x y ≤ b).card =
      b + 1 - a := by
  classical
  let S := Finset.univ.filter fun y : Fin N => a ≤ p.partnerRank x y ∧ p.partnerRank x y ≤ b
  have himg : S.image (p.partnerRank x) = Finset.Icc a b := by
    ext t
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy⟩ := p.exists_partnerRank_eq x (t := t) (by omega) (by omega)
      exact ⟨y, ⟨by omega, by omega⟩, hy⟩
  have hinj : Set.InjOn (p.partnerRank x) S := fun _ _ _ _ h => p.partnerRank_inj h
  rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]

theorem card_filter_rank_gt_ne {N : ℕ} (p : CompleteProfile N) (x : Fin N)
    {r : ℕ} (hr : r + 1 ≤ N) :
    (Finset.univ.filter fun y : Fin N => y ≠ x ∧ r < p.partnerRank x y).card = N - 1 - r := by
  classical
  by_cases htop : r + 1 = N
  · have hemp : (Finset.univ.filter fun y : Fin N => y ≠ x ∧ r < p.partnerRank x y) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hne, hgt⟩
      have hle := p.partnerRank_le x y
      have hneN : p.partnerRank x y ≠ N := fun h =>
        hne (p.partnerRank_inj (h.trans (p.partnerRank_self x).symm))
      omega
    rw [hemp, Finset.card_empty]; omega
  · have hsub : (Finset.univ.filter fun y : Fin N => y ≠ x ∧ r < p.partnerRank x y) =
        (Finset.univ.filter fun y : Fin N => r + 1 ≤ p.partnerRank x y ∧ p.partnerRank x y ≤ N - 1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hgt⟩
        have hle := p.partnerRank_le x y
        have hneN : p.partnerRank x y ≠ N := fun h =>
          hne (p.partnerRank_inj (h.trans (p.partnerRank_self x).symm))
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by omega⟩
        intro hy; subst hy; rw [p.partnerRank_self] at h2; omega
    rw [hsub, card_filter_rank_Icc p x (by omega) (by omega)]
    omega

/-! ## Section 2: Elementary Minimum-Degree Perfect-Matching Lemma -/

private theorem card_invol_fixed_even {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (f : V → V) (hf : Function.Involutive f)
    (hmem : ∀ v ∈ S, f v ∈ S) (hfix : ∀ v ∈ S, f v ≠ v) :
    Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · subst hcard; exact ⟨0, by simp⟩
    · let b := f a
      have hb : b ∈ S := hmem a ha
      have hab : a ≠ b := (hfix a ha).symm
      let S' := (S.erase b).erase a
      have hS'card : S'.card + 2 = S.card := by
        have ha' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
        have h1 : S'.card + 1 = (S.erase b).card := Finset.card_erase_add_one ha'
        have h2 : (S.erase b).card + 1 = S.card := Finset.card_erase_add_one hb
        omega
      have hmem' : ∀ v ∈ S', f v ∈ S' := by
        intro v hv
        simp only [S', Finset.mem_erase] at hv ⊢
        rcases hv with ⟨hva, hvb, hvS⟩
        refine ⟨?_, ?_, hmem v hvS⟩
        · intro h; apply hvb; have := congrArg f h; rw [hf v] at this; exact this
        · intro h; apply hva; have := congrArg f h; rw [hf v] at this; exact this.trans (hf a)
      have hfix' : ∀ v ∈ S', f v ≠ v := fun v hv =>
        hfix v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
      have hev : Even S'.card := ih S'.card (by omega) S' hmem' hfix' rfl
      rcases hev with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩


/-- **Elementary Minimum-Degree Perfect-Matching Lemma**: any finite simple graph on an even vertex
set `S` in which every vertex has degree at least `|S| / 2` admits a perfect matching on `S`.
Derived directly from public `Roommates.exists_pm_of_minDeg_half` (`RoommatesGraph/EvenDense4.lean`,
the elementary length-3 augmenting-path matching lemma, weaker than Dirac's 1952 Hamiltonian-cycle
theorem). -/
theorem exists_perfect_matching_of_dirac {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    (heven : Even S.card)
    (hdeg : ∀ u ∈ S, S.card ≤ 2 * (S.filter fun v => adj u v).card) :
    ∃ f : V → V, Function.Involutive f ∧ (∀ v, v ∉ S → f v = v) ∧
      (∀ u ∈ S, f u ∈ S ∧ adj u (f u)) := by
  let G : SimpleGraph V := { Adj := adj, symm := hsym, loopless := hirr }
  haveI : DecidableRel G.Adj := inferInstanceAs (DecidableRel adj)
  obtain ⟨m, hm⟩ := heven
  obtain ⟨ν, hacc, hsupp⟩ := exists_pm_of_minDeg_half (G := G) (S := S) ⟨m, by omega⟩ (fun u hu => by
    convert Nat.div_le_of_le_mul (hdeg u hu) using 2
    ext v
    simp [G])
  refine ⟨ν.val, ν.property, fun v hv => by_contra fun hne => hv ((hsupp v).mp hne), fun u hu => ?_⟩
  have hne : ν.val u ≠ u := (hsupp u).mpr hu
  have hmem : ν.val u ∈ S := (hsupp (ν.val u)).mp (by rw [ν.property u]; exact hne.symm)
  exact ⟨hmem, (hacc u).resolve_left hne⟩

/-! ## Section 3: Greedy Partner-Selection Helpers -/

theorem exists_greedy_indep_matching {V : Type*} [DecidableEq V]
    (H W Forbidden : Finset V) (midAdj : V → V → Prop)
    (hsym : ∀ u v, midAdj u v → midAdj v u)
    (P : V → V → Prop)
    (hpick : ∀ h ∈ H, ∀ S : Finset V, S.card < H.card →
      (∀ s ∈ S, s ∈ W ∧ s ∉ Forbidden) →
      ∃ y ∈ W, y ∉ Forbidden ∧ y ∉ S ∧ P h y ∧ ∀ s ∈ S, ¬ midAdj y s) :
    ∃ y : V → V,
      (∀ h ∈ H, y h ∈ W ∧ y h ∉ Forbidden ∧ P h (y h)) ∧
      Set.InjOn y H ∧
      (∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → ¬ midAdj (y h₁) (y h₂)) := by
  classical
  suffices hgen : ∀ T : Finset V, T ⊆ H →
      ∃ y : V → V,
        (∀ h ∈ T, y h ∈ W ∧ y h ∉ Forbidden ∧ P h (y h)) ∧
        Set.InjOn y T ∧
        (∀ h₁ ∈ T, ∀ h₂ ∈ T, h₁ ≠ h₂ → ¬ midAdj (y h₁) (y h₂)) by
    exact hgen H (Finset.Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨id, by simp, by simp [Set.InjOn], by simp⟩
  | @insert h₀ T hnot ih =>
    intro hsub
    have hTsub : T ⊆ H := Finset.Subset.trans (Finset.subset_insert _ _) hsub
    obtain ⟨y, hy_prop, hy_inj, hy_ind⟩ := ih hTsub
    let S := T.image y
    have hScard : S.card < H.card := by
      have h1 : S.card = T.card := Finset.card_image_of_injOn hy_inj
      have h2 : T.card < (insert h₀ T).card := by rw [Finset.card_insert_of_notMem hnot]; omega
      have h3 : (insert h₀ T).card ≤ H.card := Finset.card_le_card hsub
      omega
    have hS_prop : ∀ s ∈ S, s ∈ W ∧ s ∉ Forbidden := by
      intro s hs
      obtain ⟨h, hhT, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨(hy_prop h hhT).1, (hy_prop h hhT).2.1⟩
    have hh₀H : h₀ ∈ H := hsub (Finset.mem_insert_self _ _)
    obtain ⟨y₀, hy₀W, hy₀F, hy₀S, hPy₀, hy₀mid⟩ := hpick h₀ hh₀H S hScard hS_prop
    let y' : V → V := fun h => if h = h₀ then y₀ else y h
    refine ⟨y', ?_, ?_, ?_⟩
    · intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hhT
      · simp [y', hy₀W, hy₀F, hPy₀]
      · have hne : h ≠ h₀ := fun heq => hnot (heq ▸ hhT)
        simp [y', hne, hy_prop h hhT]
    · intro h₁ hh₁ h₂ hh₂ heq
      rcases Finset.mem_insert.mp hh₁ with rfl | h₁T <;>
        rcases Finset.mem_insert.mp hh₂ with rfl | h₂T
      · rfl
      · have hne : h₂ ≠ h₁ := fun h => hnot (h ▸ h₂T)
        simp only [y', ↓reduceIte, hne] at heq
        exact False.elim (hy₀S (heq ▸ Finset.mem_image_of_mem y h₂T))
      · have hne : h₁ ≠ h₂ := fun h => hnot (h ▸ h₁T)
        simp only [y', ↓reduceIte, hne] at heq
        exact False.elim (hy₀S (heq.symm ▸ Finset.mem_image_of_mem y h₁T))
      · have hne₁ : h₁ ≠ h₀ := fun h => hnot (h ▸ h₁T)
        have hne₂ : h₂ ≠ h₀ := fun h => hnot (h ▸ h₂T)
        simp only [y', hne₁, hne₂, ↓reduceIte] at heq
        exact hy_inj h₁T h₂T heq
    · intro h₁ hh₁ h₂ hh₂ hne
      rcases Finset.mem_insert.mp hh₁ with rfl | h₁T <;>
        rcases Finset.mem_insert.mp hh₂ with rfl | h₂T
      · exact False.elim (hne rfl)
      · have hne2 : h₂ ≠ h₁ := hne.symm
        simp only [y', ↓reduceIte, hne2]
        exact hy₀mid (y h₂) (Finset.mem_image_of_mem y h₂T)
      · have hne1 : h₁ ≠ h₂ := hne
        simp only [y', ↓reduceIte, hne1]
        intro hbad
        exact hy₀mid (y h₁) (Finset.mem_image_of_mem y h₁T) (hsym _ _ hbad)
      · have hne₁ : h₁ ≠ h₀ := fun h => hnot (h ▸ h₁T)
        have hne₂ : h₂ ≠ h₀ := fun h => hnot (h ▸ h₂T)
        simp only [y', hne₁, hne₂, ↓reduceIte]
        exact hy_ind h₁ h₁T h₂ h₂T hne

/-- Given an injection `y : V → V` on `A` whose image `A.image y` is disjoint from `A`, construct
the involution pairing each `a ∈ A` with `y a` and fixing every vertex outside `A ∪ A.image y`. -/
private theorem exists_pairInvol_of_injOn {V : Type*} [DecidableEq V]
    (A : Finset V) (y : V → V) (hinj : Set.InjOn y A) (hdisj : Disjoint A (A.image y)) :
    ∃ f : V → V, Function.Involutive f ∧
      (∀ a ∈ A, f a = y a) ∧
      (∀ a ∈ A, f (y a) = a) ∧
      (∀ v, v ∉ A → v ∉ A.image y → f v = v) := by
  classical
  let inv : V → V := fun v =>
    if h : ∃ a ∈ A, y a = v then Classical.choose h else v
  have hinv_ya : ∀ a ∈ A, inv (y a) = a := by
    intro a ha
    have hex : ∃ a' ∈ A, y a' = y a := ⟨a, ha, rfl⟩
    simp only [inv, dif_pos hex]
    exact hinj (Classical.choose_spec hex).1 ha (Classical.choose_spec hex).2
  let f : V → V := fun v =>
    if v ∈ A then y v else if v ∈ A.image y then inv v else v
  have hfa : ∀ a ∈ A, f a = y a := fun a ha => by simp only [f, if_pos ha]
  have hfya : ∀ a ∈ A, f (y a) = a := by
    intro a ha
    have hyim : y a ∈ A.image y := Finset.mem_image_of_mem y ha
    have hynA : y a ∉ A := Finset.disjoint_right.mp hdisj hyim
    simp only [f, if_neg hynA, if_pos hyim]
    exact hinv_ya a ha
  have hfout : ∀ v, v ∉ A → v ∉ A.image y → f v = v := fun v h1 h2 => by
    simp only [f, if_neg h1, if_neg h2]
  have hfinv : Function.Involutive f := by
    intro v
    by_cases hvA : v ∈ A
    · rw [hfa v hvA, hfya v hvA]
    by_cases hvim : v ∈ A.image y
    · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hvim
      rw [hfya a haA, hfa a haA]
    · rw [hfout v hvA hvim, hfout v hvA hvim]
  exact ⟨f, hfinv, hfa, hfya, hfout⟩

/-! ## Section 4: Asymptotic Large-Uncovered & Empty-`G_k` Always-YES Theorem -/

/-- Explicit threshold `K₀(b, δ)` for fixed offset `N = 2k + 1 + b` and uncovered-set ratio
`δ * k ≤ (δ - 1) * |W|`. -/
def fixedWindowThreshold (b δ : ℕ) : ℕ :=
  let C := 2 * δ * b + 1
  let F := 2 * δ * b + 2 * δ * C * (b + 1) + C + C * (b + 1)
  2 * δ * (F + b + 1) + 1

/-- **Large-Uncovered Always-YES Theorem at Fixed Offset `b ≥ 2`**:
Let `N = 2k + 1 + b` (`b ≥ 2`, with `b = 2t` for odd `N = 2k + 2t + 1` and `b = 2t + 1` for even
`N = 2k + 2t + 2`; note `b = 1` is `t = 0`, already unconditionally YES for `k ≥ 3` by public
`Roommates.even_case`), `δ ≥ 2`, and `k ≥ fixedWindowThreshold b δ`. If a complete profile `p` on
`Fin N` admits a maximal matching `μ₀` of the mutual top-`k` graph `G_k` whose uncovered set
`W = {x | μ₀ x = x}` satisfies `δ * k ≤ (δ - 1) * |W|` (equivalently
`|W| ≥ (1 + 1/(δ - 1)) * k`), then `p` admits a `k`-stable matching. -/
theorem exists_isKStable_of_large_uncovered {k b δ : ℕ}
    (hb : 2 ≤ b) (hδ : 2 ≤ δ) (hk : fixedWindowThreshold b δ ≤ k)
    (p : CompleteProfile (2 * k + 1 + b))
    (μ₀ : Matching (Fin (2 * k + 1 + b)))
    (hgood : ∀ x : Fin (2 * k + 1 + b), μ₀.val x ≠ x → p.partnerRank x (μ₀.val x) ≤ k)
    (hmax : ∀ x y : Fin (2 * k + 1 + b), x ≠ y → μ₀.val x = x → μ₀.val y = y →
      ¬ (p.partnerRank x y ≤ k ∧ p.partnerRank y x ≤ k))
    (hWsize : δ * k ≤ (δ - 1) * (Finset.univ.filter fun x : Fin (2 * k + 1 + b) => μ₀.val x = x).card) :
    ∃ μ : Matching (Fin (2 * k + 1 + b)), IsKStable ⊤ p.partnerRank k μ := by
  classical
  let N := 2 * k + 1 + b
  let W : Finset (Fin N) := Finset.univ.filter fun x => μ₀.val x = x
  let w := W.card
  let C := 2 * δ * b + 1
  let F := 2 * δ * b + 2 * δ * C * (b + 1) + C + C * (b + 1)
  have hk_gt : 2 * δ * (F + b + 1) < k := by
    dsimp only [F, C]
    unfold fixedWindowThreshold at hk; dsimp only at hk; omega
  have hk_pos : 1 ≤ k := by omega
  have hw_gt_k : k < w := by
    have h1 : δ * k ≤ (δ - 1) * w := hWsize
    by_contra hle
    push_neg at hle
    have h2 : (δ - 1) * w ≤ (δ - 1) * k := Nat.mul_le_mul_left _ hle
    have h3 : (δ - 1) * k + k = δ * k := by
      have : (δ - 1 + 1) * k = δ * k := by congr 1; omega
      linarith [Nat.add_mul (δ - 1) 1 k]
    omega
  have hw_pos : 0 < w := by omega
  have hw_le_N : w ≤ N := by
    calc w ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := Fintype.card_fin N
  have hgap : w ≤ δ * (w - k) := by
    have h1 : δ * k ≤ (δ - 1) * w := hWsize
    have h2 : δ * (w - k) + δ * k = δ * w := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : (δ - 1) * w + w = δ * w := by
      have : (δ - 1 + 1) * w = δ * w := by congr 1; omega
      linarith [Nat.add_mul (δ - 1) 1 w]
    omega
  have hF_bound : 2 * δ * (F + b + 1) < w := by omega

  -- Fact 0: Every `v ∈ W` has at least `w - k - b - 1` top-`k` neighbors inside `W`.
  have htop_W : ∀ v ∈ W, w - k - b - 1 ≤ (W.filter fun y => p.partnerRank v y ≤ k).card := by
    intro v _
    let T := Finset.univ.filter fun y : Fin N => p.partnerRank v y ≤ k
    have hTcard : T.card = k := card_filter_rank_le p v (by omega)
    have hsub : T ⊆ (W.filter fun y => p.partnerRank v y ≤ k) ∪ (Finset.univ \ W) := by
      intro y hy
      rw [Finset.mem_union]
      by_cases hyW : y ∈ W
      · exact Or.inl (Finset.mem_filter.mpr ⟨hyW, (Finset.mem_filter.mp hy).2⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyW⟩)
    have hle : T.card ≤ ((W.filter fun y => p.partnerRank v y ≤ k) ∪ (Finset.univ \ W)).card :=
      Finset.card_le_card hsub
    have hun := Finset.card_union_le (W.filter fun y => p.partnerRank v y ≤ k) (Finset.univ \ W)
    have hsdiff : (Finset.univ \ W).card = N - w := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin]
    dsimp only [N, w] at hsdiff ⊢
    omega

  -- Fact 1: `inbad_W` and high-inbad set `H` (`|H| ≤ 2 * δ * b`).
  let inbad : Fin N → ℕ := fun v => (W.filter fun x => x ≠ v ∧ 2 * k < p.partnerRank x v).card
  have hinbad_sum : ∑ v ∈ W, inbad v ≤ b * w := by
    let Pairs := (W ×ˢ W).filter fun z : Fin N × Fin N => z.1 ≠ z.2 ∧ 2 * k < p.partnerRank z.1 z.2
    have hsum1 : ∑ v ∈ W, inbad v = Pairs.card := by
      have hbi : Pairs = W.biUnion fun v =>
          (W.filter fun x => x ≠ v ∧ 2 * k < p.partnerRank x v).image (fun x => (x, v)) := by
        ext ⟨x, v⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hv⟩, hne, hr⟩; exact ⟨v, hv, x, ⟨hx, hne, hr⟩, rfl, rfl⟩
        · rintro ⟨v', hv', x', ⟨hx', hne, hr⟩, rfl, rfl⟩; exact ⟨⟨hx', hv'⟩, hne, hr⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => ?_
        exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)).symm
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hz2
        exact hne (Prod.mk.inj h).2.symm
    have hsum2 : Pairs.card = ∑ x ∈ W, (W.filter fun v => v ≠ x ∧ 2 * k < p.partnerRank x v).card := by
      have hbi : Pairs = W.biUnion fun x =>
          (W.filter fun v => v ≠ x ∧ 2 * k < p.partnerRank x v).image (fun v => (x, v)) := by
        ext ⟨x, v⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hv⟩, hne, hr⟩; exact ⟨x, hx, v, ⟨hv, hne.symm, hr⟩, rfl, rfl⟩
        · rintro ⟨x', hx', v', ⟨hv', hne, hr⟩, rfl, rfl⟩; exact ⟨⟨hx', hv'⟩, hne.symm, hr⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro x₁ _ x₂ _ hne
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hz2
        exact hne (Prod.mk.inj h).1.symm
    rw [hsum1, hsum2]
    calc ∑ x ∈ W, (W.filter fun v => v ≠ x ∧ 2 * k < p.partnerRank x v).card
        ≤ ∑ x ∈ W, (Finset.univ.filter fun v : Fin N => v ≠ x ∧ 2 * k < p.partnerRank x v).card :=
          Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = ∑ _x ∈ W, b := Finset.sum_congr rfl fun x _ => by
          rw [card_filter_rank_gt_ne p x (by omega)]; omega
      _ = w * b := by simp [w]
      _ = b * w := Nat.mul_comm w b
  let H : Finset (Fin N) := W.filter fun v => w ≤ 2 * δ * inbad v
  have hH_card : H.card ≤ 2 * δ * b := by
    have h1 : H.card * w ≤ ∑ v ∈ H, (2 * δ * inbad v) := by
      calc H.card * w = ∑ _v ∈ H, w := by simp
        _ ≤ ∑ v ∈ H, (2 * δ * inbad v) := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    have h2 : ∑ v ∈ H, (2 * δ * inbad v) ≤ 2 * δ * (b * w) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hinbad_sum)
    have h3 : H.card * w ≤ (2 * δ * b) * w := by
      calc H.card * w ≤ 2 * δ * (b * w) := le_trans h1 h2
        _ = (2 * δ * b) * w := by ring
    exact Nat.le_of_mul_le_mul_right h3 hw_pos

  -- Fact 2: `mid_in` and hot-middle set `M_hot` (`|M_hot| ≤ 2 * δ * C * (b + 1)`).
  let isMid : Fin N → Fin N → Prop := fun x v => k + 1 ≤ p.partnerRank x v ∧ p.partnerRank x v ≤ k + 1 + b
  let mid_in : Fin N → ℕ := fun v => (W.filter fun x => isMid x v).card
  have hmid_out_card : ∀ x : Fin N, (W.filter fun v => isMid x v).card ≤ b + 1 := fun x => by
    calc (W.filter fun v => isMid x v).card
        ≤ (Finset.univ.filter fun v : Fin N => isMid x v).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = b + 1 := by
          rw [card_filter_rank_Icc p x (by omega) (by omega)]; omega
  have hmid_sum : ∑ v ∈ W, mid_in v ≤ (b + 1) * w := by
    let Pairs := (W ×ˢ W).filter fun z : Fin N × Fin N => isMid z.1 z.2
    have hsum1 : ∑ v ∈ W, mid_in v = Pairs.card := by
      have hbi : Pairs = W.biUnion fun v => (W.filter fun x => isMid x v).image (fun x => (x, v)) := by
        ext ⟨x, v⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hv⟩, hm⟩; exact ⟨v, hv, x, ⟨hx, hm⟩, rfl, rfl⟩
        · rintro ⟨v', hv', x', ⟨hx', hm⟩, rfl, rfl⟩; exact ⟨⟨hx', hv'⟩, hm⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => ?_
        exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)).symm
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hz2
        exact hne (Prod.mk.inj h).2.symm
    have hsum2 : Pairs.card = ∑ x ∈ W, (W.filter fun v => isMid x v).card := by
      have hbi : Pairs = W.biUnion fun x => (W.filter fun v => isMid x v).image (fun v => (x, v)) := by
        ext ⟨x, v⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hv⟩, hm⟩; exact ⟨x, hx, v, ⟨hv, hm⟩, rfl, rfl⟩
        · rintro ⟨x', hx', v', ⟨hv', hm⟩, rfl, rfl⟩; exact ⟨⟨hx', hv'⟩, hm⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro x₁ _ x₂ _ hne
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hz2
        exact hne (Prod.mk.inj h).1.symm
    rw [hsum1, hsum2]
    calc ∑ x ∈ W, (W.filter fun v => isMid x v).card
        ≤ ∑ _x ∈ W, (b + 1) := Finset.sum_le_sum fun x _ => hmid_out_card x
      _ = w * (b + 1) := by simp [w]
      _ = (b + 1) * w := Nat.mul_comm w (b + 1)
  let M_hot : Finset (Fin N) := W.filter fun v => w ≤ 2 * δ * C * mid_in v
  have hMhot_card : M_hot.card ≤ 2 * δ * C * (b + 1) := by
    have h1 : M_hot.card * w ≤ ∑ v ∈ M_hot, (2 * δ * C * mid_in v) := by
      calc M_hot.card * w = ∑ _v ∈ M_hot, w := by simp
        _ ≤ ∑ v ∈ M_hot, (2 * δ * C * mid_in v) := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    have h2 : ∑ v ∈ M_hot, (2 * δ * C * mid_in v) ≤ 2 * δ * C * ((b + 1) * w) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hmid_sum)
    have h3 : M_hot.card * w ≤ (2 * δ * C * (b + 1)) * w := by
      calc M_hot.card * w ≤ 2 * δ * C * ((b + 1) * w) := le_trans h1 h2
        _ = (2 * δ * C * (b + 1)) * w := by ring
    exact Nat.le_of_mul_le_mul_right h3 hw_pos

  -- Helper: given `S ⊆ W \ (H ∪ M_hot)` with `S.card ≤ C`, the bad-for-picking set has size `< |A|`
  -- for any `A ⊆ W` of size `≥ w - k - b - 1`.
  let midAdj : Fin N → Fin N → Prop := fun a c => isMid a c ∨ isMid c a
  have hmidAdj_sym : ∀ a c, midAdj a c → midAdj c a := fun _ _ h => h.symm
  have hforb_lt : ∀ (A S : Finset (Fin N)), A ⊆ W → w - k - b - 1 ≤ A.card →
      S.card ≤ C → (∀ s ∈ S, s ∈ W ∧ s ∉ M_hot) →
      ∃ y ∈ A, y ∉ H ∪ M_hot ∧ y ∉ S ∧ ∀ s ∈ S, ¬ midAdj y s := by
    intro A S hAW hAcard hScard hSprop
    let Bad := (H ∪ M_hot) ∪ S ∪ (S.biUnion fun s => W.filter fun y => isMid s y) ∪
      (S.biUnion fun s => W.filter fun y => isMid y s)
    have hmid_in_S : 2 * δ * (∑ s ∈ S, mid_in s) ≤ w := by
      have hsum : 2 * δ * C * (∑ s ∈ S, mid_in s) ≤ C * w := by
        rw [Finset.mul_sum]
        calc ∑ s ∈ S, (2 * δ * C * mid_in s)
            ≤ ∑ _s ∈ S, w := Finset.sum_le_sum fun s hs => by
              have ⟨hsW, hnot⟩ := hSprop s hs
              simp only [M_hot, Finset.mem_filter, hsW, true_and, not_le] at hnot
              omega
          _ = S.card * w := by simp
          _ ≤ C * w := Nat.mul_le_mul_right w hScard
      have hCpos : 0 < C := by omega
      have : C * (2 * δ * (∑ s ∈ S, mid_in s)) ≤ C * w := by
        calc C * (2 * δ * (∑ s ∈ S, mid_in s)) = 2 * δ * C * (∑ s ∈ S, mid_in s) := by ring
          _ ≤ C * w := hsum
      exact Nat.le_of_mul_le_mul_left this hCpos
    have hBad_card : Bad.card ≤ F + ∑ s ∈ S, mid_in s := by
      have hb1 : (S.biUnion fun s => W.filter fun y => isMid s y).card ≤ C * (b + 1) := by
        calc (S.biUnion fun s => W.filter fun y => isMid s y).card
            ≤ ∑ s ∈ S, (W.filter fun y => isMid s y).card := Finset.card_biUnion_le
          _ ≤ ∑ _s ∈ S, (b + 1) := Finset.sum_le_sum fun s _ => hmid_out_card s
          _ = S.card * (b + 1) := by simp
          _ ≤ C * (b + 1) := Nat.mul_le_mul_right _ hScard
      have hb2 : (S.biUnion fun s => W.filter fun y => isMid y s).card ≤ ∑ s ∈ S, mid_in s :=
        Finset.card_biUnion_le
      have hu1 := Finset.card_union_le ((H ∪ M_hot) ∪ S ∪ (S.biUnion fun s => W.filter fun y => isMid s y))
        (S.biUnion fun s => W.filter fun y => isMid y s)
      have hu2 := Finset.card_union_le ((H ∪ M_hot) ∪ S) (S.biUnion fun s => W.filter fun y => isMid s y)
      have hu3 := Finset.card_union_le (H ∪ M_hot) S
      have hu4 := Finset.card_union_le H M_hot
      dsimp only [Bad, F]
      omega
    have hBad_lt : Bad.card < A.card := by
      have h1 : 2 * δ * Bad.card ≤ 2 * δ * F + w := by
        have := Nat.mul_le_mul_left (2 * δ) hBad_card
        rw [Nat.mul_add] at this
        omega
      have h2 : 2 * w ≤ 2 * δ * (A.card + b + 1) := by
        have hwk : w - k ≤ A.card + b + 1 := by omega
        calc 2 * w ≤ 2 * (δ * (w - k)) := Nat.mul_le_mul_left 2 hgap
          _ = 2 * δ * (w - k) := by ring
          _ ≤ 2 * δ * (A.card + b + 1) := Nat.mul_le_mul_left _ hwk
      have h3 : 2 * δ * Bad.card < 2 * δ * A.card := by
        have hmul : 2 * δ * (A.card + b + 1) = 2 * δ * A.card + 2 * δ * (b + 1) := by ring
        have hmulF : 2 * δ * (F + b + 1) = 2 * δ * F + 2 * δ * (b + 1) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h3
    obtain ⟨y, hyA, hyBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
    refine ⟨y, hyA, ?_, ?_, ?_⟩
    · intro h; exact hyBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    · intro h; exact hyBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    · intro s hs hmid
      rcases hmid with hm1 | hm2
      · exact hyBad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hAW hyA, hm1⟩⟩))
      · exact hyBad (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hAW hyA, hm2⟩⟩)))

  -- Step 1: Pick optional unmatched vertex `S₀` (if `w` is odd) and greedily match `H` to `Y_H`.
  have hHM_lt : (H ∪ M_hot).card < W.card := by
    have hu := Finset.card_union_le H M_hot
    have : F < w := by
      have : 2 * δ * (F + b + 1) = (2 * δ) * F + 2 * δ * (b + 1) := by ring
      have : 1 * F ≤ (2 * δ) * F := Nat.mul_le_mul_right F (by omega)
      omega
    dsimp only [F, w] at *
    omega
  obtain ⟨s₀, hs₀W, hs₀HM⟩ := Finset.exists_mem_notMem_of_card_lt_card hHM_lt
  let S₀ : Finset (Fin N) := if Odd w then {s₀} else ∅
  have hS₀_sub : S₀ ⊆ W := by
    intro v hv; dsimp only [S₀] at hv; split_ifs at hv
    · simp only [Finset.mem_singleton] at hv; subst hv; exact hs₀W
    · simp at hv
  have hS₀_notHM : ∀ s ∈ S₀, s ∉ H ∪ M_hot := by
    intro s hs; dsimp only [S₀] at hs; split_ifs at hs
    · simp only [Finset.mem_singleton] at hs; subst hs; exact hs₀HM
    · simp at hs
  have hS₀_card : S₀.card ≤ 1 := by dsimp only [S₀]; split_ifs <;> simp
  have hS₀_sub_card : S₀.card ≤ w := le_trans hS₀_card (by omega)
  have hW_minus_S₀_even : Even (w - S₀.card) := by
    dsimp only [S₀]
    split_ifs with hodd
    · simp only [Finset.card_singleton]
      rcases hodd with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    · simp only [Finset.card_empty, Nat.sub_zero]
      exact Nat.not_odd_iff_even.mp hodd

  let Forb1 : Finset (Fin N) :=
    (H ∪ M_hot) ∪ S₀ ∪ (S₀.biUnion fun s => W.filter fun y => midAdj y s)
  obtain ⟨yH, hyH_prop, hyH_inj, hyH_indep⟩ :=
    exists_greedy_indep_matching H W Forb1 midAdj hmidAdj_sym
      (fun h y => p.partnerRank h y ≤ k) (by
        intro h hh S hScard hSprop
        let A := W.filter fun y => p.partnerRank h y ≤ k
        have hAW : A ⊆ W := Finset.filter_subset _ _
        have hAcard : w - k - b - 1 ≤ A.card := htop_W h (Finset.mem_filter.mp hh).1
        let S' := S ∪ S₀
        have hS'card : S'.card ≤ C := by
          have := Finset.card_union_le S S₀
          dsimp only [S', C]; omega
        have hS'prop : ∀ s ∈ S', s ∈ W ∧ s ∉ M_hot := by
          intro s hs
          rcases Finset.mem_union.mp hs with hsS | hs0
          · refine ⟨(hSprop s hsS).1, fun hm => (hSprop s hsS).2 ?_⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
          · exact ⟨hS₀_sub hs0, fun hm => hS₀_notHM s hs0 (Finset.mem_union_right _ hm)⟩
        obtain ⟨y, hyA, hyHM, hyS', hymid⟩ := hforb_lt A S' hAW hAcard hS'card hS'prop
        have hyW : y ∈ W := hAW hyA
        have hyrk : p.partnerRank h y ≤ k := (Finset.mem_filter.mp hyA).2
        refine ⟨y, hyW, ?_, fun hyS => hyS' (Finset.mem_union_left _ hyS), hyrk,
          fun s hs => hymid s (Finset.mem_union_left _ hs)⟩
        intro hyF
        rcases Finset.mem_union.mp hyF with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact hyHM h1
          · exact hyS' (Finset.mem_union_right _ h2)
        · obtain ⟨s, hs0, hsfilt⟩ := Finset.mem_biUnion.mp h3
          exact hymid s (Finset.mem_union_right _ hs0) (Finset.mem_filter.mp hsfilt).2)

  let Y_H : Finset (Fin N) := H.image yH
  let Y : Finset (Fin N) := S₀ ∪ Y_H
  have hYH_sub : Y_H ⊆ W := by
    intro v hv; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hv; exact (hyH_prop h hh).1
  have hY_sub : Y ⊆ W := Finset.union_subset hS₀_sub hYH_sub
  have hYH_disj_H : Disjoint H Y_H := Finset.disjoint_left.mpr fun v hvH hvY => by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hvY
    exact (hyH_prop h hh).2.1 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvH)))
  have hYH_disj_S₀ : Disjoint S₀ Y_H := Finset.disjoint_left.mpr fun v hvS hvY => by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hvY
    exact (hyH_prop h hh).2.1 (Finset.mem_union_left _ (Finset.mem_union_right _ hvS))
  have hS₀_disj_H : Disjoint H S₀ := Finset.disjoint_left.mpr fun v hvH hvS =>
    hS₀_notHM v hvS (Finset.mem_union_left _ hvH)
  have hY_card : Y.card ≤ C := by
    have hu := Finset.card_union_le S₀ Y_H
    have him : Y_H.card ≤ H.card := Finset.card_image_le
    dsimp only [Y, C]; omega
  have hY_indep : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬ midAdj u v := by
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu0 | huY <;> rcases Finset.mem_union.mp hv with hv0 | hvY
    · dsimp only [S₀] at hu0 hv0; split_ifs at hu0 hv0
      · simp only [Finset.mem_singleton] at hu0 hv0; exact absurd (hu0.trans hv0.symm) huv
      · simp at hu0
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hvY
      intro hmid
      exact (hyH_prop h hh).2.1 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u, hu0, Finset.mem_filter.mpr ⟨(hyH_prop h hh).1, hmidAdj_sym u (yH h) hmid⟩⟩))
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp huY
      intro hmid
      exact (hyH_prop h hh).2.1 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨v, hv0, Finset.mem_filter.mpr ⟨(hyH_prop h hh).1, hmid⟩⟩))
    · obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp huY
      obtain ⟨h₂, hh₂, rfl⟩ := Finset.mem_image.mp hvY
      exact hyH_indep h₁ hh₁ h₂ hh₂ (fun heq => huv (congrArg yH heq))

  -- Step 2: Define `Z` (mid-neighbors of `Y` outside `H ∪ Y`) and greedily match `Z` to `W_Z`.
  let Z : Finset (Fin N) := (W \ (H ∪ Y)).filter fun z => ∃ u ∈ Y, isMid u z
  have hZ_sub : Z ⊆ W := fun z hz => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hZ_notHY : ∀ z ∈ Z, z ∉ H ∪ Y := fun z hz => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
  have hZ_card : Z.card ≤ C * (b + 1) := by
    have hsub : Z ⊆ Y.biUnion fun u => W.filter fun z => isMid u z := by
      intro z hz
      obtain ⟨hzs, u, huY, hmid⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_biUnion.mpr ⟨u, huY, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hzs).1, hmid⟩⟩
    calc Z.card ≤ (Y.biUnion fun u => W.filter fun z => isMid u z).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Y, (W.filter fun z => isMid u z).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Y, (b + 1) := Finset.sum_le_sum fun u _ => hmid_out_card u
      _ = Y.card * (b + 1) := by simp
      _ ≤ C * (b + 1) := Nat.mul_le_mul_right _ hY_card
  have hF_ge_used : H.card + Y.card + 2 * Z.card ≤ F := by
    have h4 : C * (b + 1) ≤ 2 * δ * C * (b + 1) := by
      have : 1 * (C * (b + 1)) ≤ (2 * δ) * (C * (b + 1)) := Nat.mul_le_mul_right _ (by omega)
      linarith
    dsimp only [F]; omega

  let Forb2 : Finset (Fin N) := H ∪ Y ∪ Z
  obtain ⟨wZ, hwZ_prop, hwZ_inj, _⟩ :=
    exists_greedy_indep_matching Z W Forb2 (fun _ _ => False) (fun _ _ h => h)
      (fun z x => p.partnerRank z x ≤ k ∧ p.partnerRank x z ≤ 2 * k) (by
        intro z hz S hScard _
        have hzW : z ∈ W := hZ_sub hz
        have hznotH : z ∉ H := fun h => hZ_notHY z hz (Finset.mem_union_left _ h)
        have hinbad_lt : 2 * δ * inbad z < w := by
          simp only [H, Finset.mem_filter, hzW, true_and, not_le] at hznotH; exact hznotH
        let A := W.filter fun x => p.partnerRank z x ≤ k
        have hAcard : w - k - b - 1 ≤ A.card := htop_W z hzW
        let Bad := Forb2 ∪ S ∪ (W.filter fun x => x ≠ z ∧ 2 * k < p.partnerRank x z)
        have hBad_card : Bad.card ≤ F + inbad z := by
          have hu1 := Finset.card_union_le (Forb2 ∪ S) (W.filter fun x => x ≠ z ∧ 2 * k < p.partnerRank x z)
          have hu2 := Finset.card_union_le Forb2 S
          have hu3 := Finset.card_union_le (H ∪ Y) Z
          have hu4 := Finset.card_union_le H Y
          dsimp only [Bad, Forb2, inbad] at *
          omega
        have hBad_lt : Bad.card < A.card := by
          have h1 : 2 * δ * Bad.card < 2 * δ * F + w := by
            have := Nat.mul_le_mul_left (2 * δ) hBad_card
            rw [Nat.mul_add] at this; omega
          have h2 : 2 * w ≤ 2 * δ * (A.card + b + 1) := by
            have hwk : w - k ≤ A.card + b + 1 := by omega
            calc 2 * w ≤ 2 * (δ * (w - k)) := Nat.mul_le_mul_left 2 hgap
              _ = 2 * δ * (w - k) := by ring
              _ ≤ 2 * δ * (A.card + b + 1) := Nat.mul_le_mul_left _ hwk
          have h3 : 2 * δ * Bad.card < 2 * δ * A.card := by
            have hmul : 2 * δ * (A.card + b + 1) = 2 * δ * A.card + 2 * δ * (b + 1) := by ring
            have hmulF : 2 * δ * (F + b + 1) = 2 * δ * F + 2 * δ * (b + 1) := by ring
            omega
          exact Nat.lt_of_mul_lt_mul_left h3
        obtain ⟨x, hxA, hxBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
        have hxW : x ∈ W := (Finset.mem_filter.mp hxA).1
        have hxz_rk : p.partnerRank z x ≤ k := (Finset.mem_filter.mp hxA).2
        have hne : x ≠ z := by
          intro heq; subst heq
          have : p.partnerRank x x = N := p.partnerRank_self x
          have hN : N = 2 * k + 1 + b := rfl
          omega
        have hzx_rk : p.partnerRank x z ≤ 2 * k := by
          by_contra hgt; push_neg at hgt
          exact hxBad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxW, hne, hgt⟩))
        exact ⟨x, hxW, fun hf => hxBad (Finset.mem_union_left _ (Finset.mem_union_left _ hf)),
          fun hs => hxBad (Finset.mem_union_left _ (Finset.mem_union_right _ hs)),
          ⟨hxz_rk, hzx_rk⟩, fun _ _ h => h⟩)

  let W_Z : Finset (Fin N) := Z.image wZ
  have hWZ_sub : W_Z ⊆ W := by
    intro v hv; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv; exact (hwZ_prop z hz).1
  have hWZ_disj_Forb2 : Disjoint Forb2 W_Z := Finset.disjoint_left.mpr fun v hvF hvW => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hvW; exact (hwZ_prop z hz).2.1 hvF
  have hWZ_disj_Z : Disjoint Z W_Z :=
    Disjoint.mono_left (Finset.subset_union_right) hWZ_disj_Forb2

  -- Step 3: Minimum-degree perfect matching on `R = W \ (H ∪ Y ∪ Z ∪ W_Z)`.
  let Used : Finset (Fin N) := H ∪ Y ∪ Z ∪ W_Z
  let R : Finset (Fin N) := W \ Used
  have hUsed_sub : Used ⊆ W := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ hY_sub) hZ_sub) hWZ_sub
    exact Finset.filter_subset _ _
  have hUsed_card : Used.card = S₀.card + 2 * H.card + 2 * Z.card := by
    have hHY_disj : Disjoint H Y := Finset.disjoint_union_right.mpr ⟨hS₀_disj_H, hYH_disj_H⟩
    have hZ_disj_HY : Disjoint (H ∪ Y) Z := Finset.disjoint_right.mpr hZ_notHY
    have h1 : Used.card = Forb2.card + W_Z.card := Finset.card_union_of_disjoint hWZ_disj_Forb2
    have h2 : Forb2.card = (H ∪ Y).card + Z.card := Finset.card_union_of_disjoint hZ_disj_HY
    have h3 : (H ∪ Y).card = H.card + Y.card := Finset.card_union_of_disjoint hHY_disj
    have h4 : Y.card = S₀.card + Y_H.card := Finset.card_union_of_disjoint hYH_disj_S₀
    have h5 : Y_H.card = H.card := Finset.card_image_of_injOn hyH_inj
    have h6 : W_Z.card = Z.card := Finset.card_image_of_injOn hwZ_inj
    omega
  have hR_card : R.card = w - Used.card := Finset.card_sdiff_of_subset hUsed_sub
  have hR_even : Even R.card := by
    rcases hW_minus_S₀_even with ⟨m, hm⟩
    have hUle : Used.card ≤ w := Finset.card_le_card hUsed_sub
    refine ⟨m - H.card - Z.card, ?_⟩; omega
  have hUsed_le_F : Used.card ≤ F := by
    have h5 : Y_H.card = H.card := Finset.card_image_of_injOn hyH_inj
    have h4 : Y.card = S₀.card + Y_H.card := Finset.card_union_of_disjoint hYH_disj_S₀
    omega

  let goodAdj : Fin N → Fin N → Prop := fun u v =>
    u ≠ v ∧ p.partnerRank u v ≤ 2 * k ∧ p.partnerRank v u ≤ 2 * k
  obtain ⟨fR, hfR_inv, hfR_out, hfR_in⟩ :=
    exists_perfect_matching_of_dirac R goodAdj
      (fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩)
      (fun _ ⟨hne, _⟩ => hne rfl)
      hR_even (by
        intro u huR
        have huW : u ∈ W := (Finset.mem_sdiff.mp huR).1
        have hunotH : u ∉ H := fun h =>
          (Finset.mem_sdiff.mp huR).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        have hinbad_lt : 2 * δ * inbad u < w := by
          simp only [H, Finset.mem_filter, huW, true_and, not_le] at hunotH; exact hunotH
        let OutBad := W.filter fun v => v ≠ u ∧ 2 * k < p.partnerRank u v
        let InBad := W.filter fun v => v ≠ u ∧ 2 * k < p.partnerRank v u
        have hOutBad : OutBad.card ≤ b := by
          calc OutBad.card
              ≤ (Finset.univ.filter fun v : Fin N => v ≠ u ∧ 2 * k < p.partnerRank u v).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
            _ = b := by rw [card_filter_rank_gt_ne p u (by omega)]; omega
        let NonNbr := ({u} : Finset (Fin N)) ∪ OutBad ∪ InBad
        have hRsub : R ⊆ (R.filter fun v => goodAdj u v) ∪ NonNbr := by
          intro v hvR
          rw [Finset.mem_union]
          by_cases hvu : v = u
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hvu)))
          by_cases h1 : 2 * k < p.partnerRank u v
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvR).1, hvu, h1⟩)))
          by_cases h2 : 2 * k < p.partnerRank v u
          · exact Or.inr (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvR).1, hvu, h2⟩))
          · exact Or.inl (Finset.mem_filter.mpr ⟨hvR, fun h => hvu h.symm, by omega, by omega⟩)
        have hcard1 := Finset.card_le_card hRsub
        have hcard2 := Finset.card_union_le (R.filter fun v => goodAdj u v) NonNbr
        have hNN : NonNbr.card ≤ 1 + b + inbad u := by
          have hu1 := Finset.card_union_le (({u} : Finset (Fin N)) ∪ OutBad) InBad
          have hu2 := Finset.card_union_le ({u} : Finset (Fin N)) OutBad
          simp only [Finset.card_singleton] at hu2
          dsimp only [NonNbr, InBad, inbad] at *
          omega
        have h4inbad : 4 * inbad u < w := by
          have : 4 * inbad u ≤ 2 * δ * inbad u := Nat.mul_le_mul_right _ (by omega)
          omega
        have h4F : 4 * (F + b + 1) < w := by
          have : 4 * (F + b + 1) ≤ 2 * δ * (F + b + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        omega)

  -- Step 4: Combine disjoint involutions into a `k`-stable matching `μ`.
  obtain ⟨fH, hfH_inv, hfH_a, hfH_ya, hfH_out⟩ := exists_pairInvol_of_injOn H yH hyH_inj hYH_disj_H
  obtain ⟨fZ, hfZ_inv, hfZ_a, hfZ_ya, hfZ_out⟩ := exists_pairInvol_of_injOn Z wZ hwZ_inj hWZ_disj_Z

  let B1 := H ∪ Y_H
  let B2 := Z ∪ W_Z
  have hB1_sub : B1 ⊆ W := Finset.union_subset (Finset.filter_subset _ _) hYH_sub
  have hB2_sub : B2 ⊆ W := Finset.union_subset hZ_sub hWZ_sub
  have hB1_closed : ∀ v ∈ B1, fH v ∈ B1 := by
    intro v hv; rcases Finset.mem_union.mp hv with hvH | hvY
    · rw [hfH_a v hvH]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem yH hvH)
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hvY
      rw [hfH_ya h hh]; exact Finset.mem_union_left _ hh
  have hB2_closed : ∀ v ∈ B2, fZ v ∈ B2 := by
    intro v hv; rcases Finset.mem_union.mp hv with hvZ | hvW
    · rw [hfZ_a v hvZ]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem wZ hvZ)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hvW
      rw [hfZ_ya z hz]; exact Finset.mem_union_left _ hz
  have hB1_disj_B2 : Disjoint B1 B2 := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    have hvHY : v ∈ H ∪ Y := by
      rcases Finset.mem_union.mp hv1 with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp hv2 with hvZ | hvWZ
    · exact hZ_notHY v hvZ hvHY
    · exact Finset.disjoint_left.mp hWZ_disj_Forb2 (Finset.mem_union_left _ hvHY) hvWZ
  have hB1_disj_R : Disjoint B1 R := Finset.disjoint_left.mpr fun v hv1 hvR => by
    apply (Finset.mem_sdiff.mp hvR).2
    rcases Finset.mem_union.mp hv1 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
  have hB2_disj_R : Disjoint B2 R := Finset.disjoint_left.mpr fun v hv2 hvR => by
    apply (Finset.mem_sdiff.mp hvR).2
    rcases Finset.mem_union.mp hv2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h

  let μ_fn : Fin N → Fin N := fun v =>
    if v ∉ W then μ₀.val v
    else if v ∈ B1 then fH v
    else if v ∈ B2 then fZ v
    else if v ∈ R then fR v
    else v
  have hμ_notW : ∀ v, v ∉ W → μ_fn v = μ₀.val v ∧ μ₀.val v ∉ W := by
    intro v hv
    refine ⟨if_pos hv, fun hmem => hv ?_⟩
    have hfix : μ₀.val (μ₀.val v) = μ₀.val v := (Finset.mem_filter.mp hmem).2
    rw [μ₀.property v] at hfix
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfix.symm⟩
  have hμ_inv : Function.Involutive μ_fn := by
    intro v
    by_cases hvW : v ∉ W
    · obtain ⟨h1, h2⟩ := hμ_notW v hvW
      rw [h1, (hμ_notW _ h2).1, μ₀.property v]
    push_neg at hvW
    by_cases hv1 : v ∈ B1
    · have h1 : μ_fn v = fH v := by simp only [μ_fn, not_not.mpr hvW, ite_false, if_pos hv1]
      have hf1 : fH v ∈ B1 := hB1_closed v hv1
      have hfW : fH v ∈ W := hB1_sub hf1
      rw [h1]; simp only [μ_fn, not_not.mpr hfW, ite_false, if_pos hf1, hfH_inv v]
    by_cases hv2 : v ∈ B2
    · have h1 : μ_fn v = fZ v := by
        simp only [μ_fn, not_not.mpr hvW, ite_false, if_neg hv1, if_pos hv2]
      have hf2 : fZ v ∈ B2 := hB2_closed v hv2
      have hfW : fZ v ∈ W := hB2_sub hf2
      have hfn1 : fZ v ∉ B1 := Finset.disjoint_right.mp hB1_disj_B2 hf2
      rw [h1]; simp only [μ_fn, not_not.mpr hfW, ite_false, if_neg hfn1, if_pos hf2, hfZ_inv v]
    by_cases hvR : v ∈ R
    · have h1 : μ_fn v = fR v := by
        simp only [μ_fn, not_not.mpr hvW, ite_false, if_neg hv1, if_neg hv2, if_pos hvR]
      have hfR : fR v ∈ R := (hfR_in v hvR).1
      have hfW : fR v ∈ W := (Finset.mem_sdiff.mp hfR).1
      have hfn1 : fR v ∉ B1 := Finset.disjoint_right.mp hB1_disj_R hfR
      have hfn2 : fR v ∉ B2 := Finset.disjoint_right.mp hB2_disj_R hfR
      rw [h1]; simp only [μ_fn, not_not.mpr hfW, ite_false,
        if_neg hfn1, if_neg hfn2, if_pos hfR, hfR_inv v]
    · have h1 : μ_fn v = v := by
        simp only [μ_fn, not_not.mpr hvW, ite_false, if_neg hv1, if_neg hv2, if_neg hvR]
      rw [h1, h1]

  -- Rank classification for every vertex under `μ_fn`:
  -- `v ∉ W ∨ v ∈ H ∨ v ∈ Z` → rank `≤ k` (cannot block).
  -- `v ∈ W_Z ∨ v ∈ R` → rank `≤ 2 * k`.
  -- Remaining vertices lie in `Y = S₀ ∪ Y_H`.
  have hrk_notW : ∀ v, v ∉ W → p.partnerRank v (μ_fn v) ≤ k := by
    intro v hv
    rw [(hμ_notW v hv).1]
    apply hgood v
    intro hfix; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfix⟩)
  have hrk_H : ∀ h ∈ H, p.partnerRank h (μ_fn h) ≤ k := by
    intro h hh
    have hW : h ∈ W := (Finset.mem_filter.mp hh).1
    have h1 : h ∈ B1 := Finset.mem_union_left _ hh
    have hμh : μ_fn h = yH h := by
      simp only [μ_fn, not_not.mpr hW, ite_false, if_pos h1, hfH_a h hh]
    rw [hμh]; exact (hyH_prop h hh).2.2
  have hrk_Z : ∀ z ∈ Z, p.partnerRank z (μ_fn z) ≤ k := by
    intro z hz
    have hW : z ∈ W := hZ_sub hz
    have h2 : z ∈ B2 := Finset.mem_union_left _ hz
    have hn1 : z ∉ B1 := Finset.disjoint_right.mp hB1_disj_B2 h2
    have hμz : μ_fn z = wZ z := by
      simp only [μ_fn, not_not.mpr hW, ite_false, if_neg hn1, if_pos h2, hfZ_a z hz]
    rw [hμz]; exact (hwZ_prop z hz).2.2.1
  have hrk_WZ : ∀ v ∈ W_Z, p.partnerRank v (μ_fn v) ≤ 2 * k := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    have hW : wZ z ∈ W := hWZ_sub hv
    have h2 : wZ z ∈ B2 := Finset.mem_union_right _ hv
    have hn1 : wZ z ∉ B1 := Finset.disjoint_right.mp hB1_disj_B2 h2
    have hμv : μ_fn (wZ z) = z := by
      simp only [μ_fn, not_not.mpr hW, ite_false, if_neg hn1, if_pos h2, hfZ_ya z hz]
    rw [hμv]; exact (hwZ_prop z hz).2.2.2
  have hrk_R : ∀ v ∈ R, p.partnerRank v (μ_fn v) ≤ 2 * k := by
    intro v hv
    have hW : v ∈ W := (Finset.mem_sdiff.mp hv).1
    have hn1 : v ∉ B1 := Finset.disjoint_right.mp hB1_disj_R hv
    have hn2 : v ∉ B2 := Finset.disjoint_right.mp hB2_disj_R hv
    have hμv : μ_fn v = fR v := by
      simp only [μ_fn, not_not.mpr hW, ite_false, if_neg hn1, if_neg hn2, if_pos hv]
    rw [hμv]; exact (hfR_in v hv).2.2.1
  have hmem_classify : ∀ v : Fin N, v ∈ W → v ∉ H → v ∉ Z → v ∈ W_Z ∨ v ∈ R ∨ v ∈ Y := by
    intro v hvW hvnH hvnZ
    by_cases hvR : v ∈ R
    · exact Or.inr (Or.inl hvR)
    have hvUsed : v ∈ Used := by
      by_contra hnot; exact hvR (Finset.mem_sdiff.mpr ⟨hvW, hnot⟩)
    rcases Finset.mem_union.mp hvUsed with h123 | hvWZ
    · rcases Finset.mem_union.mp h123 with h12 | hvZ
      · rcases Finset.mem_union.mp h12 with hvH | hvY
        · exact absurd hvH hvnH
        · exact Or.inr (Or.inr hvY)
      · exact absurd hvZ hvnZ
    · exact Or.inl hvWZ

  refine ⟨⟨hμ_inv.toPerm μ_fn, hμ_inv⟩, ?_, ?_⟩
  · intro x
    change μ_fn x = x ∨ x ≠ μ_fn x
    by_cases h : μ_fn x = x
    · exact Or.inl h
    · exact Or.inr (Ne.symm h)
  · intro u v hblk
    rcases hblk with ⟨_, _, hbu, hbv⟩
    change p.partnerRank u v + k ≤ p.partnerRank u (μ_fn u) at hbu
    change p.partnerRank v u + k ≤ p.partnerRank v (μ_fn v) at hbv
    have hleN : ∀ x y : Fin N, p.partnerRank x y ≤ 2 * k + 1 + b := fun x y =>
      p.partnerRank_le x y
    have hpos_uv : 1 ≤ p.partnerRank u v := p.partnerRank_pos u v
    have hpos_vu : 1 ≤ p.partnerRank v u := p.partnerRank_pos v u
    have huW : u ∈ W := by
      by_contra h; have := hrk_notW u h; omega
    have hvW : v ∈ W := by
      by_contra h; have := hrk_notW v h; omega
    have hunH : u ∉ H := fun h => by have := hrk_H u h; omega
    have hvnH : v ∉ H := fun h => by have := hrk_H v h; omega
    have hunZ : u ∉ Z := fun h => by have := hrk_Z u h; omega
    have hvnZ : v ∉ Z := fun h => by have := hrk_Z v h; omega
    have hne_uv : u ≠ v := by
      intro heq; subst heq
      have := p.partnerRank_self u
      have := hleN u (μ_fn u)
      omega
    have hnoGk : ¬ (p.partnerRank u v ≤ k ∧ p.partnerRank v u ≤ k) :=
      hmax u v hne_uv (Finset.mem_filter.mp huW).2 (Finset.mem_filter.mp hvW).2
    have hY_vs_G : ∀ a c : Fin N, a ∈ Y → (c ∈ W_Z ∨ c ∈ R) → c ∉ Z →
        p.partnerRank a c + k ≤ p.partnerRank a (μ_fn a) →
        p.partnerRank c a + k ≤ p.partnerRank c (μ_fn c) →
        ¬ (p.partnerRank a c ≤ k ∧ p.partnerRank c a ≤ k) → False := by
      intro a c haY hcG hcnZ hba hbc hno
      have hc2k : p.partnerRank c (μ_fn c) ≤ 2 * k := by
        rcases hcG with hcWZ | hcR
        · exact hrk_WZ c hcWZ
        · exact hrk_R c hcR
      have hca_le : p.partnerRank c a ≤ k := by omega
      have hac_gt : k + 1 ≤ p.partnerRank a c := by omega
      have hac_le : p.partnerRank a c ≤ k + 1 + b := by have := hleN a (μ_fn a); omega
      have hcW : c ∈ W := by
        rcases hcG with hcWZ | hcR
        · exact hWZ_sub hcWZ
        · exact (Finset.mem_sdiff.mp hcR).1
      have hcnotHY : c ∉ H ∪ Y := by
        rcases hcG with hcWZ | hcR
        · exact fun h => Finset.disjoint_left.mp hWZ_disj_Forb2 (Finset.mem_union_left _ h) hcWZ
        · exact fun h => (Finset.mem_sdiff.mp hcR).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      exact hcnZ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hcW, hcnotHY⟩, a, haY, hac_gt, hac_le⟩)
    rcases hmem_classify u huW hunH hunZ with huWZ | huR | huY <;>
      rcases hmem_classify v hvW hvnH hvnZ with hvWZ | hvR | hvY
    · have := hrk_WZ u huWZ; have := hrk_WZ v hvWZ; exact hnoGk ⟨by omega, by omega⟩
    · have := hrk_WZ u huWZ; have := hrk_R v hvR; exact hnoGk ⟨by omega, by omega⟩
    · exact hY_vs_G v u hvY (Or.inl huWZ) hunZ hbv hbu (fun ⟨h1, h2⟩ => hnoGk ⟨h2, h1⟩)
    · have := hrk_R u huR; have := hrk_WZ v hvWZ; exact hnoGk ⟨by omega, by omega⟩
    · have := hrk_R u huR; have := hrk_R v hvR; exact hnoGk ⟨by omega, by omega⟩
    · exact hY_vs_G v u hvY (Or.inr huR) hunZ hbv hbu (fun ⟨h1, h2⟩ => hnoGk ⟨h2, h1⟩)
    · exact hY_vs_G u v huY (Or.inl hvWZ) hvnZ hbu hbv hnoGk
    · exact hY_vs_G u v huY (Or.inr hvR) hvnZ hbu hbv hnoGk
    · have hnotmid := hY_indep u huY v hvY hne_uv
      have hru : p.partnerRank u v ≤ k + 1 + b := by have := hleN u (μ_fn u); omega
      have hrv : p.partnerRank v u ≤ k + 1 + b := by have := hleN v (μ_fn v); omega
      by_cases h1 : p.partnerRank u v ≤ k
      · have h2 : k + 1 ≤ p.partnerRank v u := by omega
        exact hnotmid (Or.inr ⟨h2, hrv⟩)
      · exact hnotmid (Or.inl ⟨by omega, hru⟩)

/-- **Empty-`G_k` Always-YES Theorem at Fixed Offset `b ≥ 2`**:
For every fixed `b ≥ 2` and every `k ≥ fixedWindowThreshold b 2`, any complete profile on
`K_{2k + 1 + b}` with empty mutual top-`k` graph (`G_k = ∅`) admits a `k`-stable matching.
(At `b = 1`, `N = 2k + 2` is `t = 0` and already unconditionally YES for `k ≥ 3` by
`Roommates.even_case`.) -/
theorem exists_isKStable_of_empty_mutualTopK {k b : ℕ}
    (hb : 2 ≤ b) (hk : fixedWindowThreshold b 2 ≤ k)
    (p : CompleteProfile (2 * k + 1 + b))
    (hempty : ∀ x y : Fin (2 * k + 1 + b), x ≠ y →
      ¬ (p.partnerRank x y ≤ k ∧ p.partnerRank y x ≤ k)) :
    ∃ μ : Matching (Fin (2 * k + 1 + b)), IsKStable ⊤ p.partnerRank k μ := by
  let μ₀ : Matching (Fin (2 * k + 1 + b)) := ⟨Equiv.refl _, fun _ => rfl⟩
  refine exists_isKStable_of_large_uncovered hb (le_refl 2) hk p μ₀
    (fun x hx => (hx rfl).elim)
    (fun x y hne _ _ => hempty x y hne) ?_
  have hfilt : (Finset.univ.filter fun x : Fin (2 * k + 1 + b) => μ₀.val x = x) = Finset.univ := by
    ext x; simp [μ₀]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  omega

/-! ## Section 5: Mutual-Top-`k` Sandwich and Tight Pigeonhole Excess Bound -/

/-- **Mutual-Top-`k` Matching-Number Sandwich for NO-Instances**:
For every fixed `b ≥ 2`, `δ ≥ 2`, and `k ≥ fixedWindowThreshold b δ`, if a complete profile `p` on
`K_{2k + 1 + b}` has **no** `k`-stable matching, then for **every** maximal matching `μ₀` of the
mutual top-`k` graph `G_k`, the uncovered set `W = {x | μ₀ x = x}` satisfies both `3 ≤ |W|` and
`(δ - 1) * |W| < δ * k`. (Restricting to `b ≥ 2` excludes `b = 1`, where `N = 2k + 2` has `t = 0`
and no NO-instances exist for `k ≥ 3` by `Roommates.even_case`.) -/
theorem no_instance_mutualTopK_sandwich {k b δ : ℕ}
    (hb : 2 ≤ b) (hδ : 2 ≤ δ) (hk : fixedWindowThreshold b δ ≤ k)
    (p : CompleteProfile (2 * k + 1 + b))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 1 + b)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 1 + b)))
    (hgood : ∀ x : Fin (2 * k + 1 + b), μ₀.val x ≠ x → p.partnerRank x (μ₀.val x) ≤ k)
    (hmax : ∀ x y : Fin (2 * k + 1 + b), x ≠ y → μ₀.val x = x → μ₀.val y = y →
      ¬ (p.partnerRank x y ≤ k ∧ p.partnerRank y x ≤ k)) :
    3 ≤ (Finset.univ.filter fun x : Fin (2 * k + 1 + b) => μ₀.val x = x).card ∧
    (δ - 1) * (Finset.univ.filter fun x : Fin (2 * k + 1 + b) => μ₀.val x = x).card < δ * k := by
  have hk_pos : 1 ≤ k := by
    unfold fixedWindowThreshold at hk; dsimp only at hk; omega
  constructor
  · by_contra hlt
    push_neg at hlt
    exact hno (exists_isKStable_of_mutualTopK_cover hk_pos p μ₀ hgood (by omega))
  · by_contra hge
    push_neg at hge
    exact hno (exists_isKStable_of_large_uncovered hb hδ hk p μ₀ hgood hmax hge)

/-- **Tight Pigeonhole Excess Lower Bound**:
For any complete profile `p` on `K_{2k + 1 + b}` and any partition `M ⊔ W = Fin (2k + 1 + b)`
(in particular `M = {x | μ₀ x ≠ x}`, `W = {x | μ₀ x = x}` for a matching `μ₀` of `G_k`),
the number of ordered mutual top-`k` pairs inside `M` plus twice the number of top-`k` arcs from
`M` into `W` satisfies `|M| * |W| ≤ |E_ord(G_k[M])| + 2 * e(M → W) + |M| * b`.
Equivalently, with `|M| = 2ν`, `|E(G_k[M])| + e(M → W) ≥ ν * (|W| - b)`, which holds with exact
equality on the generalized Chen profile for every `b ≥ 2` (`|W| = b + 1, ν = k`). -/
theorem mutualTopK_excess_lower_bound {k b : ℕ}
    (p : CompleteProfile (2 * k + 1 + b))
    (M : Finset (Fin (2 * k + 1 + b))) :
    let W := Finset.univ \ M
    M.card * W.card ≤
      ((M ×ˢ M).filter fun xy =>
        xy.1 ≠ xy.2 ∧ p.partnerRank xy.1 xy.2 ≤ k ∧ p.partnerRank xy.2 xy.1 ≤ k).card +
      2 * ((M ×ˢ W).filter fun xy => p.partnerRank xy.1 xy.2 ≤ k).card +
      M.card * b := by
  classical
  intro W
  let N := 2 * k + 1 + b
  let arcsMM := (M ×ˢ M).filter fun xy => p.partnerRank xy.1 xy.2 ≤ k
  let arcsMW := (M ×ˢ W).filter fun xy => p.partnerRank xy.1 xy.2 ≤ k
  let mutualOrd := (M ×ˢ M).filter fun xy =>
    xy.1 ≠ xy.2 ∧ p.partnerRank xy.1 xy.2 ≤ k ∧ p.partnerRank xy.2 xy.1 ≤ k
  let offDiag := (M ×ˢ M).filter fun xy => xy.1 ≠ xy.2
  have hMW_card : M.card + W.card = N := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    change M.card + (Finset.univ \ M).card = 2 * k + 1 + b
    omega
  have htotal : arcsMM.card + arcsMW.card = M.card * k := by
    let allArcs := (M ×ˢ (Finset.univ : Finset (Fin N))).filter fun xy => p.partnerRank xy.1 xy.2 ≤ k
    have hdisj : Disjoint arcsMM arcsMW := by
      rw [Finset.disjoint_left]
      intro xy h1 h2
      have hm : xy.2 ∈ M := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      have hw : xy.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
      exact (Finset.mem_sdiff.mp hw).2 hm
    have hunion : arcsMM ∪ arcsMW = allArcs := by
      ext ⟨x, y⟩
      simp only [arcsMM, arcsMW, allArcs, W, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, Finset.mem_sdiff, true_and]
      tauto
    have hall : allArcs.card = M.card * k := by
      have hcard : allArcs.card =
          ∑ x ∈ M, (Finset.univ.filter fun y : Fin N => p.partnerRank x y ≤ k).card := by
        have hbi : allArcs = M.biUnion fun x =>
            (Finset.univ.filter fun y : Fin N => p.partnerRank x y ≤ k).map
              ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
          ext ⟨x, y⟩
          simp only [allArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq,
            and_true, true_and]
          constructor
          · rintro ⟨hx, hrk⟩; exact ⟨x, hx, y, hrk, rfl, rfl⟩
          · rintro ⟨x', hx', y', hrk, rfl, rfl⟩; exact ⟨hx', hrk⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
        · intro x₁ _ x₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro xy h1 h2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩
          rcases h2 with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj h2).1.symm
      rw [hcard]
      calc ∑ x ∈ M, (Finset.univ.filter fun y : Fin N => p.partnerRank x y ≤ k).card
          = ∑ _x ∈ M, k := Finset.sum_congr rfl fun x _ => card_filter_rank_le p x (by omega)
        _ = M.card * k := by rw [Finset.sum_const, smul_eq_mul]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hall]
  have harcsMM_sub : arcsMM ⊆ offDiag := by
    intro ⟨x, y⟩ hxy
    simp only [arcsMM, offDiag, Finset.mem_filter, Finset.mem_product] at hxy ⊢
    refine ⟨hxy.1, ?_⟩
    intro heq; subst heq
    have := p.partnerRank_self x
    omega
  let arcsMM_rev := offDiag.filter fun xy => p.partnerRank xy.2 xy.1 ≤ k
  have hrev_card : arcsMM_rev.card = arcsMM.card := by
    refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      simp only [arcsMM_rev, offDiag, arcsMM, Finset.mem_filter, Finset.mem_product] at hxy ⊢
      exact ⟨⟨hxy.1.1.2, hxy.1.1.1⟩, hxy.2⟩
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨x, y⟩ hxy
      have hne : x ≠ y := (Finset.mem_filter.mp (harcsMM_sub hxy)).2
      simp only [arcsMM, Finset.mem_filter, Finset.mem_product] at hxy
      exact ⟨(y, x), by simp [arcsMM_rev, offDiag, hxy.1.1, hxy.1.2, hne.symm, hxy.2], rfl⟩
  have hinter : arcsMM ∩ arcsMM_rev = mutualOrd := by
    ext ⟨x, y⟩
    simp only [arcsMM, arcsMM_rev, offDiag, mutualOrd, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨hM, h1⟩, ⟨⟨_, hne⟩, h2⟩⟩; exact ⟨hM, hne, h1, h2⟩
    · rintro ⟨hM, hne, h1, h2⟩; exact ⟨⟨hM, h1⟩, ⟨⟨hM, hne⟩, h2⟩⟩
  have hunion_sub : arcsMM ∪ arcsMM_rev ⊆ offDiag :=
    Finset.union_subset harcsMM_sub (Finset.filter_subset _ _)
  have h2arcs : 2 * arcsMM.card ≤ offDiag.card + mutualOrd.card := by
    have h1 := Finset.card_union_add_card_inter arcsMM arcsMM_rev
    have h2 : (arcsMM ∪ arcsMM_rev).card ≤ offDiag.card := Finset.card_le_card hunion_sub
    rw [hrev_card, hinter] at h1
    omega
  have hoff_card : offDiag.card + M.card = M.card * M.card := by
    let diag := (M ×ˢ M).filter fun xy => xy.1 = xy.2
    have hdisj : Disjoint offDiag diag := by
      rw [Finset.disjoint_left]
      intro xy h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun : offDiag ∪ diag = M ×ˢ M := by
      ext xy
      simp only [offDiag, diag, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdiag : diag.card = M.card := by
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy hxy; exact (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
      · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 h
        have e1 : x₁ = y₁ := (Finset.mem_filter.mp h1).2
        have e2 : x₂ = y₂ := (Finset.mem_filter.mp h2).2
        exact Prod.ext h (e1.symm.trans (h.trans e2))
      · intro x hx
        exact ⟨(x, x), by simp [diag, hx], rfl⟩
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_product, hdiag] at htot
    omega
  have halg : M.card * W.card + M.card * M.card = M.card * (2 * k + 1) + M.card * b := by
    have : M.card * (M.card + W.card) = M.card * N := by rw [hMW_card]
    have : M.card * N = M.card * (2 * k + 1) + M.card * b := by dsimp only [N]; ring
    linarith [Nat.mul_add M.card M.card W.card]
  have halg2 : M.card * (2 * k + 1) = 2 * (M.card * k) + M.card := by ring
  change M.card * W.card ≤ mutualOrd.card + 2 * arcsMW.card + M.card * b
  linarith


/-! ## Section 6: Fixed-Offset NO-Instances (Short Corollaries of Public Part 2) -/

/-- Short corollary of public `Roommates.not_graphBound_top_two_mul_add_three`
(`RoommatesGraph/CompleteLower.lean`, Y. Chen 2026) and `GraphBound.of_injective`:
for every `k ≥ 1` and `b ≥ 2`, there exists a complete profile on `K_{2k + 1 + b}` admitting no
`k`-stable matching. -/
theorem exists_no_isKStable_fixed_offset {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b) :
    ∃ p : CompleteProfile (2 * k + 1 + b),
      ¬ ∃ μ : Matching (Fin (2 * k + 1 + b)), IsKStable ⊤ p.partnerRank k μ := by
  by_contra h
  push_neg at h
  have hgb : GraphBound (⊤ : SimpleGraph (Fin (2 * k + 1 + b))) k :=
    (graphBound_top_iff (2 * k + 1 + b) k).mpr h
  have hgb3 : GraphBound (⊤ : SimpleGraph (Fin (2 * k + 3))) k :=
    hgb.of_injective (Fin.castLE (by omega)) (Fin.castLE_injective (by omega))
      fun _ _ hab => (SimpleGraph.top_adj _ _).2
        ((Fin.castLE_injective (by omega)).ne ((SimpleGraph.top_adj _ _).1 hab))
  exact not_graphBound_top_two_mul_add_three hk hgb3

/-- Always-YES fails at `t = 1` for every odd `N = 2k + 3 ≥ 5` (`k ≥ 1`), as a 3-line corollary
of `Roommates.not_graphBound_top_two_mul_add_three`. -/
theorem exists_no_isKStable_t1_odd {k : ℕ} (hk : 1 ≤ k) :
    ∃ p : CompleteProfile (2 * k + 3),
      ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ := by
  by_contra h
  push_neg at h
  exact not_graphBound_top_two_mul_add_three hk ((graphBound_top_iff (2 * k + 3) k).mpr h)

/-- Always-YES fails at `t = 1` for every even `N = 2k + 4 ≥ 6` (`k ≥ 1`). -/
theorem exists_no_isKStable_t1_even {k : ℕ} (hk : 1 ≤ k) :
    ∃ p : CompleteProfile (2 * k + 4),
      ¬ ∃ μ : Matching (Fin (2 * k + 4)), IsKStable ⊤ p.partnerRank k μ :=
  exists_no_isKStable_fixed_offset hk (by omega : 2 ≤ 3)

/-- Short corollary of `Roommates.half_le_stabilityThreshold` (`RoommatesGraph/CompleteLower.lean`):
for every fixed `t ≥ 1` and every `N ≥ 2 * t + 5` (so `k = (N - 1) / 2 - t ≥ 2`), there exists a
complete strict preference profile on `K_N` admitting no `((N - 1) / 2 - t)`-stable matching. -/
theorem exists_no_isKStable_fixed_t {t N : ℕ} (ht : 1 ≤ t) (hN : 2 * t + 5 ≤ N) :
    ∃ p : CompleteProfile N,
      ¬ ∃ μ : Matching (Fin N), IsKStable ⊤ p.partnerRank ((N - 1) / 2 - t) μ := by
  by_contra h
  push_neg at h
  have hle := stabilityThreshold_le (by omega : 0 < (N - 1) / 2 - t) h
  have hge := half_le_stabilityThreshold (N := N) (by omega)
  omega

/-- Cyclic distance from `x` to `y` modulo `m` (for `x, y < m`), written without `%` so `omega`
discharges all bounds and injectivity directly. -/
private def cycDiff (m x y : ℕ) : ℕ :=
  if x ≤ y then y - x else m + y - x

/-! ## Section 7: Finite Empty-`G_k` Obstruction on `K_7` (`k = 2`, `t = 1`) -/

/-- Zero-indexed preference rank for the cyclic profile `Z_7` on `K_7`: agent `i` ranks `i + d`
(`d ∈ {1..6}`) at zero-indexed position `d - 1`, and self at position `6`. -/
def cyclicSevenRank0 (i j : Fin 7) : ℕ :=
  if i = j then 6 else cycDiff 7 i.val j.val - 1

/-- The cyclic complete preference profile `Z_7` on `K_7`. -/
noncomputable def cyclicSevenProfile : CompleteProfile 7 where
  rank i :=
    let f : Fin 7 → Fin 7 := fun j => ⟨cyclicSevenRank0 i j, by
      unfold cyclicSevenRank0 cycDiff; have := i.isLt; have := j.isLt; split_ifs <;> omega⟩
    have hinj : Function.Injective f := by
      intro j₁ j₂ h
      have hv := congrArg Fin.val h; dsimp only [f] at hv
      unfold cyclicSevenRank0 cycDiff at hv
      apply Fin.ext
      have hi := i.isLt; have h1 := j₁.isLt; have h2 := j₂.isLt
      by_cases e1 : i = j₁
      · subst e1
        by_cases e2 : i = j₂
        · exact congrArg Fin.val e2
        · have hne : i.val ≠ j₂.val := fun hh => e2 (Fin.ext hh)
          rw [if_pos rfl, if_neg e2] at hv; split_ifs at hv <;> omega
      · by_cases e2 : i = j₂
        · subst e2
          have hne : i.val ≠ j₁.val := fun hh => e1 (Fin.ext hh)
          rw [if_neg e1, if_pos rfl] at hv; split_ifs at hv <;> omega
        · have hne1 : i.val ≠ j₁.val := fun hh => e1 (Fin.ext hh)
          have hne2 : i.val ≠ j₂.val := fun hh => e2 (Fin.ext hh)
          rw [if_neg e1, if_neg e2] at hv; split_ifs at hv <;> omega
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  self_last i := by
    dsimp only [Equiv.ofBijective_apply]
    simp [cyclicSevenRank0]

private theorem cyclicSeven_partnerRank (i j : Fin 7) :
    cyclicSevenProfile.partnerRank i j = if i = j then 7 else cycDiff 7 i.val j.val := by
  unfold CompleteProfile.partnerRank cyclicSevenProfile cyclicSevenRank0 cycDiff
  dsimp only [Equiv.ofBijective_apply]
  have hi := i.isLt; have hj := j.isLt
  by_cases h : i = j
  · simp [h]
  · have hne : i.val ≠ j.val := fun hh => h (Fin.ext hh)
    rw [if_neg h, if_neg h]
    split_ifs <;> omega

/-- **Finite Empty-`G_k` Obstruction at `t = 1` (`K_7`, `k = 2`)**:
The cyclic profile `Z_7` on `K_7` (`N = 7 = 2 * 2 + 1 + 2`, `t = 1`, `b = 2`) has **empty**
mutual top-`2` graph (`G_2 = ∅`) and admits **no** `2`-stable matching. This shows that the
large-`k` threshold in `exists_isKStable_of_large_uncovered` and
`exists_isKStable_of_empty_mutualTopK` is necessary. -/
theorem exists_no_isKStable_empty_Gk_seven :
    ∃ p : CompleteProfile 7,
      (∀ x y : Fin 7, x ≠ y → ¬ (p.partnerRank x y ≤ 2 ∧ p.partnerRank y x ≤ 2)) ∧
      (¬ ∃ μ : Matching (Fin 7), IsKStable ⊤ p.partnerRank 2 μ) := by
  refine ⟨cyclicSevenProfile, ?_, ?_⟩
  · intro x y hne ⟨h1, h2⟩
    rw [cyclicSeven_partnerRank, if_neg hne] at h1
    rw [cyclicSeven_partnerRank, if_neg hne.symm] at h2
    unfold cycDiff at h1 h2
    have hx := x.isLt; have hy := y.isLt
    have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
    split_ifs at h1 h2 <;> omega
  · rintro ⟨μ, _, hnb⟩
    have hodd : ¬ Even (Finset.univ : Finset (Fin 7)).card := by decide
    have hex_fixed : ∃ s : Fin 7, μ.val s = s := by
      by_contra hnofix
      push_neg at hnofix
      have heven : Even (Finset.univ : Finset (Fin 7)).card :=
        card_invol_fixed_even Finset.univ μ.val μ.prop
          (fun _ _ => Finset.mem_univ _) (fun x _ => hnofix x)
      exact hodd heven
    obtain ⟨s, hs⟩ := hex_fixed
    let shift : Fin 7 → Fin 7 := fun x => ⟨(s.val + x.val) % 7, Nat.mod_lt _ (by omega)⟩
    let unshift : Fin 7 → Fin 7 := fun y => ⟨(y.val + 7 - s.val) % 7, Nat.mod_lt _ (by omega)⟩
    have hsu : ∀ x : Fin 7, shift (unshift x) = x := by
      intro x; apply Fin.ext; dsimp only [shift, unshift]; have := s.isLt; have := x.isLt; omega
    have hus : ∀ x : Fin 7, unshift (shift x) = x := by
      intro x; apply Fin.ext; dsimp only [shift, unshift]; have := s.isLt; have := x.isLt; omega
    let ν : Fin 7 → Fin 7 := fun x => unshift (μ.val (shift x))
    have hν_inv : Function.Involutive ν := by
      intro x; dsimp only [ν]; rw [hsu, μ.prop, hus]
    have hν0 : ν (0 : Fin 7) = (0 : Fin 7) := by
      dsimp only [ν]
      have hs0 : shift (0 : Fin 7) = s := by
        apply Fin.ext; dsimp only [shift]; have := s.isLt; change (s.val + 0) % 7 = s.val; omega
      rw [hs0, hs]
      apply Fin.ext; dsimp only [unshift]; have := s.isLt; change (s.val + 7 - s.val) % 7 = 0; omega
    have hrank_shift : ∀ a b : Fin 7,
        cyclicSevenProfile.partnerRank (shift a) (shift b) =
        cyclicSevenProfile.partnerRank a b := by
      intro a b
      rw [cyclicSeven_partnerRank, cyclicSeven_partnerRank]
      have ha := a.isLt; have hb := b.isLt; have hsLt := s.isLt
      by_cases hab : a = b
      · subst hab; simp
      · have hsab : shift a ≠ shift b := fun h => hab (by have := congrArg unshift h; rwa [hus, hus] at this)
        rw [if_neg hsab, if_neg hab]
        unfold cycDiff
        dsimp only [shift]
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        split_ifs <;> omega
    have hν_nb : ∀ a b : Fin 7, a ≠ b → ν a ≠ b →
        ¬ (cyclicSevenProfile.partnerRank a b + 2 ≤ cyclicSevenProfile.partnerRank a (ν a) ∧
           cyclicSevenProfile.partnerRank b a + 2 ≤ cyclicSevenProfile.partnerRank b (ν b)) := by
      intro a b hab hνab ⟨h1, h2⟩
      have hsab : shift a ≠ shift b := fun h => hab (by have := congrArg unshift h; rwa [hus, hus] at this)
      have hμ_ne : μ.val (shift a) ≠ shift b := fun h => hνab (by dsimp only [ν]; rw [h, hus])
      have h1' : cyclicSevenProfile.partnerRank (shift a) (shift b) + 2 ≤
          cyclicSevenProfile.partnerRank (shift a) (μ.val (shift a)) := by
        calc cyclicSevenProfile.partnerRank (shift a) (shift b) + 2
            = cyclicSevenProfile.partnerRank a b + 2 := by rw [hrank_shift]
          _ ≤ cyclicSevenProfile.partnerRank a (ν a) := h1
          _ = cyclicSevenProfile.partnerRank (shift a) (shift (ν a)) := (hrank_shift _ _).symm
          _ = cyclicSevenProfile.partnerRank (shift a) (μ.val (shift a)) := by rw [show shift (ν a) = μ.val (shift a) from hsu _]
      have h2' : cyclicSevenProfile.partnerRank (shift b) (shift a) + 2 ≤
          cyclicSevenProfile.partnerRank (shift b) (μ.val (shift b)) := by
        calc cyclicSevenProfile.partnerRank (shift b) (shift a) + 2
            = cyclicSevenProfile.partnerRank b a + 2 := by rw [hrank_shift]
          _ ≤ cyclicSevenProfile.partnerRank b (ν b) := h2
          _ = cyclicSevenProfile.partnerRank (shift b) (shift (ν b)) := (hrank_shift _ _).symm
          _ = cyclicSevenProfile.partnerRank (shift b) (μ.val (shift b)) := by rw [show shift (ν b) = μ.val (shift b) from hsu _]
      exact hnb (shift a) (shift b) ⟨hsab, hμ_ne, h1', h2'⟩
    have hbound : ∀ x : Fin 7, 2 ≤ x.val → x.val ≤ 5 →
        cyclicSevenProfile.partnerRank x (ν x) < (7 - x.val) + 2 := by
      intro x hx2 hx5
      have hx0 : (0 : Fin 7) ≠ x := by
        intro h; have := congrArg Fin.val h; change 0 = x.val at this; omega
      have hν0x : ν (0 : Fin 7) ≠ x := by rw [hν0]; exact hx0
      by_contra hge; push_neg at hge
      have hr00 : cyclicSevenProfile.partnerRank (0 : Fin 7) (ν (0 : Fin 7)) = 7 := by
        rw [hν0, cyclicSeven_partnerRank, if_pos rfl]
      have hr0x : cyclicSevenProfile.partnerRank (0 : Fin 7) x = x.val := by
        rw [cyclicSeven_partnerRank, if_neg hx0]; unfold cycDiff
        have h0v : (0 : Fin 7).val = 0 := rfl
        rw [h0v]; split_ifs <;> omega
      have hrx0 : cyclicSevenProfile.partnerRank x (0 : Fin 7) = 7 - x.val := by
        rw [cyclicSeven_partnerRank, if_neg hx0.symm]; unfold cycDiff
        have h0v : (0 : Fin 7).val = 0 := rfl
        rw [h0v]; split_ifs <;> omega
      exact hν_nb (0 : Fin 7) x hx0 hν0x ⟨by omega, by omega⟩
    have hν_ne0 : ∀ x : Fin 7, x ≠ (0 : Fin 7) → ν x ≠ (0 : Fin 7) := fun x hx h =>
      hx (by have := congrArg ν h; rwa [hν_inv, hν0] at this)
    have h5 : (ν (5 : Fin 7)).val = 1 ∨ (ν (5 : Fin 7)).val = 6 := by
      have hb := hbound (5 : Fin 7) (by decide) (by decide)
      have h0 := hν_ne0 (5 : Fin 7) (by decide)
      rw [cyclicSeven_partnerRank] at hb
      unfold cycDiff at hb
      have hv := (ν (5 : Fin 7)).isLt
      have h5v : (5 : Fin 7).val = 5 := rfl
      have hne0 : (ν (5 : Fin 7)).val ≠ 0 := fun h => h0 (Fin.ext h)
      by_cases hs5 : (5 : Fin 7) = ν (5 : Fin 7)
      · rw [if_pos hs5, h5v] at hb; omega
      · rw [if_neg hs5, h5v] at hb; split_ifs at hb <;> omega
    have h4 : (ν (4 : Fin 7)).val = 5 ∨ (ν (4 : Fin 7)).val = 6 ∨ (ν (4 : Fin 7)).val = 1 := by
      have hb := hbound (4 : Fin 7) (by decide) (by decide)
      have h0 := hν_ne0 (4 : Fin 7) (by decide)
      rw [cyclicSeven_partnerRank] at hb
      unfold cycDiff at hb
      have hv := (ν (4 : Fin 7)).isLt
      have h4v : (4 : Fin 7).val = 4 := rfl
      have hne0 : (ν (4 : Fin 7)).val ≠ 0 := fun h => h0 (Fin.ext h)
      by_cases hs4 : (4 : Fin 7) = ν (4 : Fin 7)
      · rw [if_pos hs4, h4v] at hb; omega
      · rw [if_neg hs4, h4v] at hb; split_ifs at hb <;> omega
    have h3_ne2 : (ν (3 : Fin 7)).val ≠ 2 := by
      have hb := hbound (3 : Fin 7) (by decide) (by decide)
      intro heq
      have h3v : (3 : Fin 7).val = 3 := rfl
      have hne : (3 : Fin 7) ≠ ν (3 : Fin 7) := fun h => by
        have := congrArg Fin.val h; rw [h3v, heq] at this; omega
      rw [cyclicSeven_partnerRank, if_neg hne] at hb
      unfold cycDiff at hb; rw [h3v, heq] at hb; split_ifs at hb <;> omega
    have h2_not_self : ν (2 : Fin 7) ≠ (2 : Fin 7) := by
      have hb := hbound (2 : Fin 7) (by decide) (by decide)
      have h2v : (2 : Fin 7).val = 2 := rfl
      intro heq; rw [heq, cyclicSeven_partnerRank, if_pos rfl, h2v] at hb; omega
    have h2 : (ν (2 : Fin 7)).val = 1 ∨ (ν (2 : Fin 7)).val = 6 := by
      have h0 := hν_ne0 (2 : Fin 7) (by decide)
      have hv := (ν (2 : Fin 7)).isLt
      have hne0 : (ν (2 : Fin 7)).val ≠ 0 := fun h => h0 (Fin.ext h)
      have hne2 : (ν (2 : Fin 7)).val ≠ 2 := fun h => h2_not_self (Fin.ext h)
      have hne3 : (ν (2 : Fin 7)).val ≠ 3 := fun h => h3_ne2 (by
        have h1 : ν (2 : Fin 7) = (3 : Fin 7) := Fin.ext h
        have h2 := congrArg ν h1; rw [hν_inv] at h2; exact congrArg Fin.val h2.symm)
      have hne4 : (ν (2 : Fin 7)).val ≠ 4 := fun h => by
        have h1 : ν (2 : Fin 7) = (4 : Fin 7) := Fin.ext h
        have h2 := congrArg ν h1; rw [hν_inv] at h2
        have hval : (ν (4 : Fin 7)).val = 2 := congrArg Fin.val h2.symm
        rcases h4 with h | h | h <;> omega
      have hne5 : (ν (2 : Fin 7)).val ≠ 5 := fun h => by
        have h1 : ν (2 : Fin 7) = (5 : Fin 7) := Fin.ext h
        have h2 := congrArg ν h1; rw [hν_inv] at h2
        have hval : (ν (5 : Fin 7)).val = 2 := congrArg Fin.val h2.symm
        rcases h5 with h | h <;> omega
      omega
    have h4_ne5 : (ν (4 : Fin 7)).val ≠ 5 := fun h => by
      have h1 : ν (4 : Fin 7) = (5 : Fin 7) := Fin.ext h
      have h2 := congrArg ν h1; rw [hν_inv] at h2
      have hval : (ν (5 : Fin 7)).val = 4 := congrArg Fin.val h2.symm
      rcases h5 with h | h <;> omega
    have hinj : ∀ a b : Fin 7, ν a = ν b → a = b := fun a b h => by
      have := congrArg ν h; rwa [hν_inv, hν_inv] at this
    have h25 : (ν (2 : Fin 7)).val ≠ (ν (5 : Fin 7)).val := fun h => by
      have := hinj (2 : Fin 7) (5 : Fin 7) (Fin.ext h); revert this; decide
    have h42 : (ν (4 : Fin 7)).val ≠ (ν (2 : Fin 7)).val := fun h => by
      have := hinj (4 : Fin 7) (2 : Fin 7) (Fin.ext h); revert this; decide
    have h45 : (ν (4 : Fin 7)).val ≠ (ν (5 : Fin 7)).val := fun h => by
      have := hinj (4 : Fin 7) (5 : Fin 7) (Fin.ext h); revert this; decide
    rcases h5 with h5 | h5 <;> rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4 | h4 <;> omega

end Roommates.Complexity.FixedWindow
