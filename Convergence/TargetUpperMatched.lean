import Convergence.TargetUpperMatchedCore
import Convergence.FragmentGenConv

/-!
# Matched-vertex upper bounds for target 1-stable reachability

## What is known
- `Convergence.NearestStable`: on each finite simple graph that has a `1`-stable matching, some
  `1`-stable matching is reached from each acceptable matching in at most `Fintype.card α` moves.
- `Convergence.BipartiteK1Target`: from a submatching `μ₀` of a `1`-stable matching `μ₁`, a
  `1`-stable matching `μ` is reached iff the `dReach` condition holds.
- `Convergence.TargetLinearCore`: upper bound of `2 * Fintype.card α` moves.
- `Convergence.TargetUpper`: upper bound `2 * h' + 8 ≤ 3 * Fintype.card α` for `4 ≤ Fintype.card α`
  (and for `μ₁ ≠ μ`).
- `Convergence.FragmentGenConv` (`stable_matched_iff`): any two `1`-stable matchings match the
  same set of vertices.

## What is in Lean
- `kReachable_three_halves_minus_four_matched_ne`: for `μ₁ ≠ μ`, `2 * h' + 8 ≤ 3 * m` where
  `m = (matchedVerts μ₁).card` is even and equals `(matchedVerts μ).card`.
- `kReachable_three_halves_floor_minus_four`: for `4 ≤ Fintype.card α` (even or odd),
  `h' ≤ 3 * (Fintype.card α / 2) - 4`.
- `kReachable_three_halves_floor_minus_five_small`: for `6 ≤ Fintype.card α ≤ 11`,
  `h' ≤ 3 * (Fintype.card α / 2) - 5`.
- Private forest and missing-pair helpers (`255` of `427` nonblank lines) are copied and adapted
  from `Convergence/TargetUpper.lean` lines 1237 to 1462, replacing `Fintype.card α` by
  `(matchedVerts μ₁).card` and adding the `6 ≤ m ≤ 10` bound.

## What is not in Lean
- Arbitrary starting matchings that are not submatchings of a `1`-stable matching, lower bounds
  for complete preference lists (the upper bounds include complete lists as `G = ⊤`), weak
  preferences (ties), thresholds `k ≥ 2`, and `n < 4` in `kReachable_three_halves_floor_minus_four`
  (computed worst case `1` for `n = 2, 3`, not in Lean).

## Limits
- Applies to finite simple graphs with strict acceptable preference lists (`GraphProfile G`,
  which includes complete preference lists as the case `G = ⊤`) and `1`-blocking dynamics
  (`k = 1`), from a submatching `μ₀` of a `1`-stable matching `μ₁` to a reachable `1`-stable
  matching `μ`.
-/

namespace Roommates.Convergence.TargetExactAll

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

open Roommates.Convergence.TargetUpper

section ForestAndMatched

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α}

private def forestVerts : List (CompTree p μ₁ μ) → Finset α
  | [] => ∅
  | T :: rest => T.verts ∪ forestVerts rest

private def forestLen : List (CompTree p μ₁ μ) → ℕ
  | [] => 0
  | T :: rest => T.totalLen + forestLen rest

private theorem mem_forestVerts {ts : List (CompTree p μ₁ μ)} {x : α} :
    x ∈ forestVerts ts ↔ ∃ T ∈ ts, x ∈ T.verts := by
  induction ts with
  | nil => simp [forestVerts]
  | cons T rest ih =>
    simp only [forestVerts, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

private theorem compEntry1_mem (c : Comp p μ₁ μ) : compEntry1 c ∈ c.verts := by
  cases c with
  | static x _ _ => simp [compEntry1, Comp.verts]
  | cycle C => exact C.m_mem_verts _

private theorem compEntry2_mem (c : Comp p μ₁ μ) : compEntry2 c ∈ c.verts := by
  cases c with
  | static x _ _ => simp [compEntry2, Comp.verts]
  | cycle C => exact C.w_mem_verts _

private theorem mu1_compEntry1 (c : Comp p μ₁ μ) : μ₁.val (compEntry1 c) = compEntry2 c := by
  cases c <;> rfl

private theorem root_verts_sub (T : CompTree p μ₁ μ) : T.root.verts ⊆ T.verts := by
  cases T; exact Finset.subset_union_left

private theorem ch_verts_sub (T : CompTree p μ₁ μ) : CompTree.verts.vertsList T.ch ⊆ T.verts := by
  cases T; exact Finset.subset_union_right

private theorem comp_mu1_ne_self {c : Comp p μ₁ μ}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : x ∈ c.verts) : μ₁.val x ≠ x := by
  cases c with
  | static y hy _ =>
    simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hy
    · rw [μ₁.2 y]; exact hy.symm
  | cycle C =>
    rcases (C.mem_verts_iff x).mp hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (matched_of_wSet p hstab₁ hstab (C.hm_W i)).1
    · exact (matched_of_bSet p hstab₁ hstab (C.hw_B hstab₁ hstab i)).1

private theorem tree_verts_sub_matched
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ) :
    ∀ (T : CompTree p μ₁ μ), T.verts ⊆ matchedVerts μ₁
  | .node c cs => by
    intro x hx
    simp only [CompTree.verts, Finset.mem_union] at hx
    rcases hx with hxc | hxcs
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, comp_mu1_ne_self hstab₁ hstab hxc⟩
    · exact list_verts_sub_matched hstab₁ hstab cs hxcs
where
  list_verts_sub_matched
      (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ) :
      ∀ (l : List (α × α × CompTree p μ₁ μ)), CompTree.verts.vertsList l ⊆ matchedVerts μ₁
    | [] => Finset.empty_subset _
    | (_, _, t) :: rest =>
      Finset.union_subset (tree_verts_sub_matched hstab₁ hstab t)
        (list_verts_sub_matched hstab₁ hstab rest)

private theorem forestVerts_sub_matched
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (ts : List (CompTree p μ₁ μ)) : forestVerts ts ⊆ matchedVerts μ₁ := by
  intro x hx
  rcases mem_forestVerts.mp hx with ⟨T, _, hxT⟩
  exact tree_verts_sub_matched hstab₁ hstab T hxT

private theorem card_forestVerts
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ) :
    ∀ ts : List (CompTree p μ₁ μ),
      (∀ T ∈ ts, T.Valid) →
      ts.Pairwise (fun T₁ T₂ => Disjoint T₁.verts T₂.verts) →
      (forestVerts ts).card = 2 * forestLen ts
  | [], _, _ => by simp [forestVerts, forestLen]
  | T :: rest, hval, hdisj => by
    rw [List.pairwise_cons] at hdisj
    have hdisj_T : Disjoint T.verts (forestVerts rest) := by
      rw [Finset.disjoint_left]
      intro x hxT hxr
      rcases mem_forestVerts.mp hxr with ⟨T', hT', hxT'⟩
      exact Finset.disjoint_left.mp (hdisj.1 T' hT') hxT hxT'
    rw [forestVerts, Finset.card_union_of_disjoint hdisj_T,
      T.card_verts hstab₁ hstab (hval T (List.mem_cons_self ..)),
      card_forestVerts hstab₁ hstab rest (fun T' h => hval T' (List.mem_cons_of_mem _ h)) hdisj.2]
    simp only [forestLen]; omega

private theorem run_forest
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ) :
    ∀ (ts : List (CompTree p μ₁ μ)),
      (∀ T ∈ ts, T.Valid) →
      ts.Pairwise (fun T₁ T₂ => Disjoint T₁.verts T₂.verts) →
      ∀ {M : Matching α}, IsAcceptable G M →
      (∀ T ∈ ts, ∀ x ∈ T.root.verts, M.val x = x ∨ M.val x = μ₁.val x) →
      (∀ T ∈ ts, M.val (compEntry1 T.root) = compEntry1 T.root ∧
        M.val (compEntry2 T.root) = compEntry2 T.root) →
      (∀ T ∈ ts, ∀ x ∈ CompTree.verts.vertsList T.ch, M.val x = μ₁.val x) →
      ∃ H M', KReachableIn G p.rank 1 H M M' ∧ IsAcceptable G M' ∧
        H + 4 * ts.length ≤ 3 * forestLen ts ∧
        (ts.length = 1 → 3 ≤ forestLen ts → forestLen ts ≤ 5 → H + 5 ≤ 3 * forestLen ts) ∧
        (∀ x ∈ forestVerts ts, M'.val x = μ.val x) ∧
        (∀ x, x ∉ forestVerts ts → M'.val x = M.val x)
  | [], _, _, M, hM, _, _, _ =>
    ⟨0, M, kReachableIn_refl hM, hM, by simp [forestLen], by simp, by simp [forestVerts], fun _ _ => rfl⟩
  | T :: rest, hval, hdisj, M, hM, hsub, hopen, hdesc => by
    rw [List.pairwise_cons] at hdisj
    have hT_mem : T ∈ T :: rest := List.mem_cons_self ..
    obtain ⟨h₁, M₁, hkr₁, hM₁_acc, hb₁, hb₁_5, hM₁_T, hM₁_fr⟩ :=
      proc_root_matched hstab₁ hstab T (hval T hT_mem) hM (hsub T hT_mem)
        (hopen T hT_mem).1 (hopen T hT_mem).2 (hdesc T hT_mem)
    have hM₁_rest : ∀ T' ∈ rest, ∀ x ∈ T'.verts, M₁.val x = M.val x := fun T' hT' x hx =>
      hM₁_fr x (Finset.disjoint_right.mp (hdisj.1 T' hT') hx)
    obtain ⟨h₂, M₂, hkr₂, hM₂_acc, hb₂, _, hM₂_r, hM₂_fr⟩ :=
      run_forest hstab₁ hstab rest (fun T' h => hval T' (List.mem_cons_of_mem _ h)) hdisj.2
        hM₁_acc
        (fun T' hT' x hx => by
          rw [hM₁_rest T' hT' x (root_verts_sub T' hx)]
          exact hsub T' (List.mem_cons_of_mem _ hT') x hx)
        (fun T' hT' => by
          rw [hM₁_rest T' hT' _ (root_verts_sub T' (compEntry1_mem T'.root)),
              hM₁_rest T' hT' _ (root_verts_sub T' (compEntry2_mem T'.root))]
          exact hopen T' (List.mem_cons_of_mem _ hT'))
        (fun T' hT' x hx => by
          rw [hM₁_rest T' hT' x (ch_verts_sub T' hx)]
          exact hdesc T' (List.mem_cons_of_mem _ hT') x hx)
    refine ⟨h₁ + h₂, M₂, kReachableIn_trans hkr₁ hkr₂, hM₂_acc, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, forestLen]; omega
    · intro hlen1 h3 h5
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen1; omega)
      subst hnil
      simp only [forestLen, List.length_nil] at hb₂ h3 h5 ⊢
      have := hb₁_5 (by omega) (by omega)
      omega
    · intro x hx
      simp only [forestVerts, Finset.mem_union] at hx
      rcases hx with hxT | hxr
      · have hx_notr : x ∉ forestVerts rest := fun h => by
          rcases mem_forestVerts.mp h with ⟨T', hT', hxT'⟩
          exact Finset.disjoint_left.mp (hdisj.1 T' hT') hxT hxT'
        rw [hM₂_fr x hx_notr, hM₁_T x hxT]
      · exact hM₂_r x hxr
    · intro x hx
      simp only [forestVerts, Finset.mem_union, not_or] at hx
      rw [hM₂_fr x hx.2, hM₁_fr x hx.1]

private theorem even_card_of_invol_no_fix {α : Type*} [DecidableEq α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) :
    ∀ (n : ℕ) (S : Finset α), S.card = n →
      (∀ x ∈ S, f x ∈ S ∧ f x ≠ x) → Even n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hcard hS
    by_cases hSe : S = ∅
    · subst hSe; simp at hcard; subst hcard; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
      have ⟨hfxS, hfxne⟩ := hS x hx
      let S' := (S.erase x).erase (f x)
      have hfx_er : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfxne, hfxS⟩
      have hcard' : S'.card + 2 = n := by
        have h1 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
        have h2 : S'.card = (S.erase x).card - 1 := Finset.card_erase_of_mem hfx_er
        have hpos1 : 1 ≤ (S.erase x).card := Finset.card_pos.mpr ⟨f x, hfx_er⟩
        omega
      have hS' : ∀ z ∈ S', f z ∈ S' ∧ f z ≠ z := by
        intro z hz
        rcases Finset.mem_erase.mp hz with ⟨hzfx, hz'⟩
        rcases Finset.mem_erase.mp hz' with ⟨hzx, hzS⟩
        refine ⟨Finset.mem_erase.mpr ⟨fun h => hzx (by rw [← hinv z, h, hinv x]),
          Finset.mem_erase.mpr ⟨fun h => hzfx (by rw [← hinv z, h]), (hS z hzS).1⟩⟩, (hS z hzS).2⟩
      obtain ⟨k, hk⟩ := ih S'.card (by omega) S' rfl hS'
      exact ⟨k + 1, by omega⟩

private theorem restore_missing_pairs
    (hstab₁ : IsKStable G p.rank 1 μ₁) :
    ∀ (n : ℕ) {M : Matching α}, IsAcceptable G M →
      (∀ x, M.val x ≠ μ.val x → M.val x = x ∧ μ₁.val x = μ.val x ∧ μ₁.val x ≠ x) →
      (Finset.univ.filter (fun x => M.val x ≠ μ.val x)).card ≤ n →
      ∃ k, 2 * k ≤ n ∧ KReachableIn G p.rank 1 k M μ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hM hinv hcard
    let D : Finset α := Finset.univ.filter (fun x => M.val x ≠ μ.val x)
    have hcardD : D.card ≤ n := hcard
    by_cases hDe : D = ∅
    · have hMeq : M = μ := Subtype.ext (Equiv.ext fun x => by
        by_contra hne
        have : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hDe] at this; exact Finset.notMem_empty x this)
      exact ⟨0, by omega, hMeq ▸ kReachableIn_refl hM⟩
    · obtain ⟨x, hxD⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
      have hxne : M.val x ≠ μ.val x := (Finset.mem_filter.mp hxD).2
      obtain ⟨hMx, hμ1x, hx1ne⟩ := hinv x hxne
      let y := μ₁.val x
      have hxy : x ≠ y := hx1ne.symm
      have hμx : μ.val x = y := hμ1x.symm
      have hμy : μ.val y = x := by rw [← hμx, μ.2 x]
      have hyne : M.val y ≠ μ.val y := fun h => by
        rw [hμy] at h
        have h1 := congrArg M.val h
        rw [M.2 y, hMx] at h1
        exact hxy h1.symm
      have hyD : y ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyne⟩
      obtain ⟨hMy, _, _⟩ := hinv y hyne
      have hadj : G.Adj x y := (hstab₁.1 x).resolve_left hx1ne
      obtain ⟨M', hkr1, hM'_acc, hM'x, hM'y, _, _, hM'fr⟩ :=
        step_frame p hM hadj (by rw [hMx]; exact hxy)
          (by rw [hMx]; exact p.rank_lt_self hadj)
          (by rw [hMy]; exact p.rank_lt_self hadj.symm)
      let D' : Finset α := Finset.univ.filter (fun z => M'.val z ≠ μ.val z)
      have hD'_sub : D' ⊆ (D.erase x).erase y := by
        intro z hz
        have hzne : M'.val z ≠ μ.val z := (Finset.mem_filter.mp hz).2
        have hzx : z ≠ x := fun h => hzne (by rw [h, hM'x, hμx])
        have hzy : z ≠ y := fun h => hzne (by rw [h, hM'y, hμy])
        have hM'z : M'.val z = M.val z :=
          hM'fr z hzx hzy (by rw [hMx]; exact hzx) (by rw [hMy]; exact hzy)
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨hzy, hzx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hM'z]⟩⟩
      have hD'_card : D'.card + 2 ≤ D.card := by
        have h1 := Finset.card_le_card hD'_sub
        have hy_in : y ∈ D.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyD⟩
        rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem hxD] at h1
        have h2 : 2 ≤ D.card := by
          have := Finset.card_pos.mpr ⟨y, hy_in⟩
          rw [Finset.card_erase_of_mem hxD] at this; omega
        omega
      have hinv' : ∀ z, M'.val z ≠ μ.val z → M'.val z = z ∧ μ₁.val z = μ.val z ∧ μ₁.val z ≠ z := by
        intro z hz
        have hzx : z ≠ x := fun h => hz (by rw [h, hM'x, hμx])
        have hzy : z ≠ y := fun h => hz (by rw [h, hM'y, hμy])
        have hM'z := hM'fr z hzx hzy (by rw [hMx]; exact hzx) (by rw [hMy]; exact hzy)
        rw [hM'z] at hz ⊢
        exact hinv z hz
      obtain ⟨k', hk', hkr'⟩ := ih D'.card (by omega) hM'_acc hinv' (le_refl _)
      exact ⟨1 + k', by omega, kReachableIn_trans hkr1 hkr'⟩

private theorem kReachableIn_target_bound_matched
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {μ₀ : Matching α} (hsub : IsSubmatching μ₀ μ₁)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ h' : ℕ, KReachableIn G p.rank 1 h' μ₀ μ ∧
      (μ₁ ≠ μ → 2 * h' + 8 ≤ 3 * (matchedVerts μ₁).card) ∧
      (μ₁ ≠ μ → 6 ≤ (matchedVerts μ₁).card → (matchedVerts μ₁).card ≤ 10 →
        2 * h' + 10 ≤ 3 * (matchedVerts μ₁).card) ∧
      (μ₁ = μ → 2 * h' ≤ (matchedVerts μ₁).card) := by
  have hA := missingVerts_isMatchInv hsub
  have heq : subMatching μ₁ hA = μ₀ := subMatching_missingVerts hsub
  have hM₀ : IsAcceptable G μ₀ := heq ▸ subMatching_isAcceptable hstab₁.1 hA
  by_cases hμ : μ₁ = μ
  · subst hμ
    have hinv : ∀ x, μ₀.val x ≠ μ₁.val x → μ₀.val x = x ∧ μ₁.val x = μ₁.val x ∧ μ₁.val x ≠ x := by
      intro x hx
      have hx0 : μ₀.val x = x := by_contra fun h => hx (hsub x h)
      exact ⟨hx0, rfl, fun h => hx (hx0.trans h.symm)⟩
    have hD0_sub : Finset.univ.filter (fun x => μ₀.val x ≠ μ₁.val x) ⊆ matchedVerts μ₁ := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinv x (Finset.mem_filter.mp hx).2).2.2⟩
    obtain ⟨k, hk, hkr⟩ := restore_missing_pairs hstab₁ (matchedVerts μ₁).card hM₀ hinv
      (Finset.card_le_card hD0_sub)
    exact ⟨k, hkr, fun h => False.elim (h rfl), fun h _ _ => False.elim (h rfl), fun _ => hk⟩
  · have hd := (kReachable_iff_dReach_of_submatching_kStable G p hstab₁ hstab hsub).mp hreach
    obtain ⟨F⟩ := exists_compForest p hstab₁ hstab hA hd
    have hopen : ∀ T ∈ F.trees,
        μ₀.val (compEntry1 T.root) = compEntry1 T.root ∧
        μ₀.val (compEntry2 T.root) = compEntry2 T.root := by
      intro T hT
      have he1A : compEntry1 T.root ∈ missingVerts μ₁ μ₀ := by
        have ho := F.hroot_open T hT
        cases hrt : T.root with
        | static x hx h => rw [hrt] at ho; exact ho
        | cycle C => rw [hrt] at ho; exact ho
      have he2A : compEntry2 T.root ∈ missingVerts μ₁ μ₀ := by
        rw [← mu1_compEntry1 T.root]; exact (hA _ he1A).2
      exact ⟨(Finset.mem_filter.mp he1A).2.2, (Finset.mem_filter.mp he2A).2.2⟩
    have hdesc : ∀ T ∈ F.trees, ∀ x ∈ CompTree.verts.vertsList T.ch, μ₀.val x = μ₁.val x := by
      intro T hT x hx
      have hx_notA : x ∉ missingVerts μ₁ μ₀ := Finset.disjoint_left.mp (F.hdesc_closed T hT) hx
      rw [← heq, subMatching_apply_not_mem hA hx_notA]
    obtain ⟨H, M_F, hkr₁, hMF_acc, hbH, hbH5, hMF_V, hMF_fr⟩ :=
      run_forest hstab₁ hstab F.trees F.hvalid F.hdisj hM₀
        (fun _ _ x _ => by by_cases h : μ₀.val x = x; exact Or.inl h; exact Or.inr (hsub x h))
        hopen hdesc
    have hinv : ∀ x, M_F.val x ≠ μ.val x → M_F.val x = x ∧ μ₁.val x = μ.val x ∧ μ₁.val x ≠ x := by
      intro x hx
      have hx_notV : x ∉ forestVerts F.trees := fun h => hx (hMF_V x h)
      have hMFx : M_F.val x = μ₀.val x := hMF_fr x hx_notV
      have hμ1x : μ₁.val x = μ.val x := by
        by_contra hne
        obtain ⟨T, hT, hxT⟩ := F.hcover x hne
        exact hx_notV (mem_forestVerts.mpr ⟨T, hT, hxT⟩)
      have h0ne1 : μ₀.val x ≠ μ₁.val x := by rw [← hMFx, hμ1x]; exact hx
      have h0x : μ₀.val x = x := by_contra fun h => h0ne1 (hsub x h)
      exact ⟨hMFx.trans h0x, hμ1x, fun h => h0ne1 (h0x.trans h.symm)⟩
    let D : Finset α := Finset.univ.filter (fun x => M_F.val x ≠ μ.val x)
    obtain ⟨k, hk, hkr₂⟩ := restore_missing_pairs hstab₁ D.card hMF_acc hinv (le_refl _)
    have hdisj_VD : Disjoint (forestVerts F.trees) D := by
      rw [Finset.disjoint_left]
      intro x hxV hxD
      exact (Finset.mem_filter.mp hxD).2 (hMF_V x hxV)
    have hD_sub : D ⊆ matchedVerts μ₁ := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinv x (Finset.mem_filter.mp hx).2).2.2⟩
    have hcard_sum : (forestVerts F.trees).card + D.card ≤ (matchedVerts μ₁).card := by
      rw [← Finset.card_union_of_disjoint hdisj_VD]
      exact Finset.card_le_card (Finset.union_subset (forestVerts_sub_matched hstab₁ hstab F.trees) hD_sub)
    have hcard_V : (forestVerts F.trees).card = 2 * forestLen F.trees :=
      card_forestVerts hstab₁ hstab F.trees F.hvalid F.hdisj
    have htrees_pos : 1 ≤ F.trees.length := by
      have hex : ∃ x, μ₁.val x ≠ μ.val x := by
        by_contra hall; push_neg at hall
        exact hμ (Subtype.ext (Equiv.ext hall))
      obtain ⟨x, hx⟩ := hex
      obtain ⟨T, hT, _⟩ := F.hcover x hx
      exact List.length_pos_of_mem hT
    refine ⟨H + k, kReachableIn_trans hkr₁ hkr₂, fun _ => by omega, ?_, fun h => False.elim (hμ h)⟩
    intro _ hm6 hm10
    by_cases hlen1 : F.trees.length = 1
    · by_cases hfl3 : 3 ≤ forestLen F.trees
      · have h5 := hbH5 hlen1 hfl3 (by omega)
        omega
      · omega
    · omega

end ForestAndMatched

private theorem matchedVerts_even {α : Type*} [Fintype α] [DecidableEq α] (μ₁ : Matching α) :
    Even (matchedVerts μ₁).card :=
  even_card_of_invol_no_fix μ₁.val μ₁.2 (matchedVerts μ₁).card (matchedVerts μ₁) rfl (fun x hx => by
    have hne : μ₁.val x ≠ x := (Finset.mem_filter.mp hx).2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [μ₁.2 x]; exact hne.symm⟩, hne⟩)

private theorem matchedVerts_eq_of_kStable {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ) :
    matchedVerts μ₁ = matchedVerts μ := by
  ext x
  simp only [matchedVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact FragmentGenConv.stable_matched_iff hstab₁ hstab x

/-- On any finite simple graph, from a submatching `μ₀` of a `1`-stable matching `μ₁` to any
distinct reachable `1`-stable target `μ`, there is a `1`-blocking dynamics of length `h'` with
`2 * h' + 8 ≤ 3 * (matchedVerts μ₁).card`; moreover `(matchedVerts μ₁).card` is even and equals
`(matchedVerts μ).card`. -/
theorem kReachable_three_halves_minus_four_matched_ne
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁) (hreach : KReachable G p.rank 1 μ₀ μ)
    (hne : μ₁ ≠ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      2 * h' + 8 ≤ 3 * (matchedVerts μ₁).card ∧
      Even (matchedVerts μ₁).card ∧
      (matchedVerts μ₁).card = (matchedVerts μ).card ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  obtain ⟨h', ⟨σ, hdyn, h0, hlast⟩, hne_b, _, _⟩ :=
    kReachableIn_target_bound_matched hstab₁ hstab hsub hreach
  exact ⟨h', σ, hne_b hne, matchedVerts_even μ₁,
    congrArg Finset.card (matchedVerts_eq_of_kStable hstab₁ hstab), hdyn, h0, hlast⟩

/-- On any finite simple graph with at least `4` vertices (even or odd), from a submatching `μ₀`
of a `1`-stable matching `μ₁` to any reachable `1`-stable target `μ`, there is a `1`-blocking
dynamics of length at most `3 * (Fintype.card α / 2) - 4`. -/
theorem kReachable_three_halves_floor_minus_four
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁) (hreach : KReachable G p.rank 1 μ₀ μ)
    (hn : 4 ≤ Fintype.card α) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * (Fintype.card α / 2) - 4 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  obtain ⟨h', ⟨σ, hdyn, h0, hlast⟩, hne_b, _, heq_b⟩ :=
    kReachableIn_target_bound_matched hstab₁ hstab hsub hreach
  obtain ⟨M, hM⟩ := matchedVerts_even μ₁
  have hle : (matchedVerts μ₁).card ≤ Fintype.card α := Finset.card_le_univ _
  refine ⟨h', σ, ?_, hdyn, h0, hlast⟩
  by_cases h : μ₁ = μ
  · have := heq_b h; omega
  · have := hne_b h; omega

/-- On any finite simple graph with `6 ≤ Fintype.card α ≤ 11`, from a submatching `μ₀` of a
`1`-stable matching `μ₁` to any reachable `1`-stable target `μ`, there is a `1`-blocking dynamics
of length at most `3 * (Fintype.card α / 2) - 5`. -/
theorem kReachable_three_halves_floor_minus_five_small
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁) (hreach : KReachable G p.rank 1 μ₀ μ)
    (hn6 : 6 ≤ Fintype.card α) (hn11 : Fintype.card α ≤ 11) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * (Fintype.card α / 2) - 5 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  obtain ⟨h', ⟨σ, hdyn, h0, hlast⟩, hne_b, hsmall_b, heq_b⟩ :=
    kReachableIn_target_bound_matched hstab₁ hstab hsub hreach
  obtain ⟨M, hM⟩ := matchedVerts_even μ₁
  have hle : (matchedVerts μ₁).card ≤ Fintype.card α := Finset.card_le_univ _
  refine ⟨h', σ, ?_, hdyn, h0, hlast⟩
  by_cases h : μ₁ = μ
  · have := heq_b h; omega
  · by_cases hm6 : 6 ≤ (matchedVerts μ₁).card
    · have := hsmall_b h hm6 (by omega); omega
    · have := hne_b h; omega

end Roommates.Convergence.TargetExactAll
