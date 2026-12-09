import RoommatesGraph.TreedepthThreshold

/-!
# Treedepth `≤ 6` Uniform Stability Bound (`K(G) ≤ 9`)

This module proves that every finite graph `G` with treedepth `td(G) ≤ 6` satisfies
`GraphBound G 9` (hence `graphThreshold G ≤ 9`), regardless of maximum degree `Δ(G)`.
Together with `RoommatesGraph.TreedepthThreshold`, this completes the exact treedepth
phase transition: `K(G) ≤ 9` for all `td(G) ≤ 6`, whereas `td(G) = 7` has unbounded `K(G)`.
-/

namespace Roommates

section TdSix

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-! ### Step 0: `Top_5(v)` and `Z*(v)` (`forbid_L3`) -/

/-- Level-3/4/5 neighbors of a level-2 vertex `v` in its elimination-forest subtree `T(v)`. -/
private def td6T (f : ElimForest G 6) (v : α) : Finset α :=
  Finset.univ.filter fun x ↦ 3 ≤ (f.level x).val ∧ f.ancAt 2 x = some v ∧ G.Adj v x

/-- The at most 5 best-ranked neighbors of `v` inside `T(v)`. -/
private def td6Top5 (f : ElimForest G 6) (p : GraphProfile G) (v : α) : Finset α :=
  (td6T f v).filter fun x ↦ ((td6T f v).filter fun y ↦ p.rank v y < p.rank v x).card < 5

/-- The level-3 ancestor of `x` (meaningful when `3 ≤ (f.level x).val`). -/
private def td6Anc3 (f : ElimForest G 6) (x : α) : α :=
  (f.ancAt 3 x).getD x

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private lemma td6Anc3_eq_of_ancAt (f : ElimForest G 6) {x z : α} (h : f.ancAt 3 x = some z) :
    td6Anc3 f x = z := by
  simp [td6Anc3, h]

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private lemma td6Anc3_spec (f : ElimForest G 6) {x : α} (hx : 3 ≤ (f.level x).val) :
    f.ancAt 3 x = some (td6Anc3 f x) ∧ (f.level (td6Anc3 f x)).val = 3 := by
  obtain ⟨z, hz, hzl⟩ := f.ancAt_isSome hx
  rw [td6Anc3_eq_of_ancAt f hz]
  exact ⟨hz, hzl⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private lemma td6Anc3_self (f : ElimForest G 6) {z : α} (hz : (f.level z).val = 3) :
    td6Anc3 f z = z := by
  have h : f.ancAt 3 z = some z := by simpa [hz] using f.ancAt_self z
  exact td6Anc3_eq_of_ancAt f h

/-- Level-3 subtrees hit by `td6Top5 f p v`. -/
private def td6Subtrees5 (f : ElimForest G 6) (p : GraphProfile G) (v : α) : Finset α :=
  (td6Top5 f p v).image (td6Anc3 f)

/-- `Z*(v)`: if `td6Top5 f p v` hits at most 2 level-3 subtrees, forbid those level-3 roots
from Steps 1–3 (`avail_12`). -/
private def td6ZStar (f : ElimForest G 6) (p : GraphProfile G) (v : α) : Finset α :=
  if (td6Subtrees5 f p v).card ≤ 2 then td6Subtrees5 f p v else ∅

private def td6IsForbidL3 (f : ElimForest G 6) (p : GraphProfile G) (x : α) : Prop :=
  (f.level x).val = 3 ∧ ∃ v, f.ancAt 2 x = some v ∧ x ∈ td6ZStar f p v

private lemma td6ZStar_card_le_two (f : ElimForest G 6) (p : GraphProfile G) (v : α) :
    (td6ZStar f p v).card ≤ 2 := by
  unfold td6ZStar
  split_ifs with h
  · exact h
  · simp

private lemma td6Top5_card_eq_five_of_ge (f : ElimForest G 6) (p : GraphProfile G) (v : α)
    (hge : 5 ≤ (td6T f v).card) : (td6Top5 f p v).card = 5 := by
  -- Biject `td6T f v` with `Finset.range (td6T f v).card` via strictly-better count
  let rk : α → ℕ := fun x ↦ ((td6T f v).filter fun y ↦ p.rank v y < p.rank v x).card
  have hinj : ∀ x ∈ td6T f v, ∀ y ∈ td6T f v, rk x = rk y → x = y := by
    intro x hx y hy hEq
    dsimp only [rk] at hEq
    simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_contra hne
    have hrne : p.rank v x ≠ p.rank v y := fun h ↦ hne (p.rank_inj v x y hx.2.2 hy.2.2 h)
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · have hsub : (td6T f v).filter (fun z ↦ p.rank v z < p.rank v x) ⊂
          (td6T f v).filter (fun z ↦ p.rank v z < p.rank v y) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x, ?_, ?_⟩
          · simp only [Finset.mem_filter]; exact ⟨by simp [td6T, hx], hlt⟩
          · simp
        · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩
      have := Finset.card_lt_card hsub; omega
    · have hsub : (td6T f v).filter (fun z ↦ p.rank v z < p.rank v y) ⊂
          (td6T f v).filter (fun z ↦ p.rank v z < p.rank v x) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨y, ?_, ?_⟩
          · simp only [Finset.mem_filter]; exact ⟨by simp [td6T, hy], hgt⟩
          · simp
        · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hgt⟩
      have := Finset.card_lt_card hsub; omega
  have hlt_card : ∀ x ∈ td6T f v, rk x < (td6T f v).card := by
    intro x hx
    have hsub : (td6T f v).filter (fun y ↦ p.rank v y < p.rank v x) ⊂ td6T f v := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨x, hx, by simp⟩
    exact Finset.card_lt_card hsub
  have himg : (td6T f v).image rk = Finset.range (td6T f v).card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (hlt_card x hx)
    · rw [Finset.card_range, Finset.card_image_of_injOn (fun x hx y hy h ↦ hinj x hx y hy h)]
  have himg5 : (td6Top5 f p v).image rk = Finset.range 5 := by
    ext k
    simp only [Finset.mem_image, td6Top5, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨_, hlt5⟩, rfl⟩; exact hlt5
    · intro hk5
      have hk_mem : k ∈ (td6T f v).image rk := by rw [himg]; exact Finset.mem_range.mpr (by omega)
      rcases Finset.mem_image.mp hk_mem with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, hk5⟩, rfl⟩
  have hcard5 : (td6Top5 f p v).card = ((td6Top5 f p v).image rk).card := by
    symm
    exact Finset.card_image_of_injOn fun x hx y hy h ↦
      hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 h
  rw [hcard5, himg5, Finset.card_range]

private lemma td6Top5_rank_le_seven (f : ElimForest G 6) (p : GraphProfile G) {v x : α}
    (hv : (f.level v).val = 2) (hx : x ∈ td6Top5 f p v) :
    p.rank v x ≤ 7 := by
  have hxT : x ∈ td6T f v := (Finset.mem_filter.mp hx).1
  have hlt5 : ((td6T f v).filter fun y ↦ p.rank v y < p.rank v x).card < 5 :=
    (Finset.mem_filter.mp hx).2
  have hxadj : G.Adj v x := by
    simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT; exact hxT.2.2
  set Banc := (G.neighborFinset v).filter fun y ↦ (f.level y).val < 2
  have hBanc : Banc.card ≤ 2 := by
    have := f.card_anc_neighbors_le v; simpa [Banc, hv] using this
  set Bbet := (td6T f v).filter fun y ↦ p.rank v y < p.rank v x
  set B := Banc ∪ Bbet
  have hB : B.card ≤ 6 := le_trans (Finset.card_union_le _ _) (by omega)
  have hle := rank_le_card_excluded_add_one p v B hxadj fun y hyadj hyB ↦ by
    have hy_not_anc : ¬ (f.level y).val < 2 := by
      intro hlt; apply hyB; apply Finset.mem_union_left
      simp only [Banc, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hyadj, hlt⟩
    have hne2 : (f.level y).val ≠ 2 := by have := f.adj_level_ne hyadj; omega
    have hy3 : 3 ≤ (f.level y).val := by omega
    have hy2 : f.ancAt 2 y = some v := by
      simpa [hv] using f.adj_ancAt hyadj (by omega : (f.level v).val < (f.level y).val)
    have hyT : y ∈ td6T f v := by
      simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hy3, hy2, hyadj⟩
    by_contra hlt
    apply hyB; apply Finset.mem_union_right
    simp only [Bbet, Finset.mem_filter]; exact ⟨hyT, by omega⟩
  omega

/-! ### Step 1: `avail_12`, `v*(u)`, `v2_orig(u)`, and `Cand(r)` -/

private def td6Avail12 (f : ElimForest G 6) (p : GraphProfile G) (x : α) : Prop :=
  3 ≤ (f.level x).val ∧ ¬ td6IsForbidL3 f p x

private noncomputable def td6S1Init (f : ElimForest G 6) (p : GraphProfile G) (u : α) : Finset α := by
  classical
  exact Finset.univ.filter fun x ↦ td6Avail12 f p x ∧ f.ancAt 1 x = some u ∧ G.Adj u x

private noncomputable def td6Vstar (f : ElimForest G 6) (p : GraphProfile G) (u : α) : Option α :=
  minRank p u (td6S1Init f p u)

private noncomputable def td6VstarVal (f : ElimForest G 6) (p : GraphProfile G) (u : α) : α :=
  (td6Vstar f p u).getD u

private noncomputable def td6V2Orig (f : ElimForest G 6) (p : GraphProfile G) (u : α) : Option α :=
  match td6Vstar f p u with
  | none => none
  | some vs => minRank p u ((td6S1Init f p u).erase vs)

private lemma td6Vstar_mem (f : ElimForest G 6) (p : GraphProfile G) {u x : α}
    (hx : td6Vstar f p u = some x) :
    td6Avail12 f p x ∧ f.ancAt 1 x = some u ∧ G.Adj u x := by
  have h := minRank_mem p u hx
  simp only [td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

private lemma td6V2Orig_mem (f : ElimForest G 6) (p : GraphProfile G) {u x : α}
    (hx : td6V2Orig f p u = some x) :
    td6Avail12 f p x ∧ f.ancAt 1 x = some u ∧ G.Adj u x ∧
    ∃ vs, td6Vstar f p u = some vs ∧ x ≠ vs := by
  unfold td6V2Orig at hx
  cases hvs : td6Vstar f p u with
  | none => rw [hvs] at hx; cases hx
  | some vs =>
    rw [hvs] at hx; dsimp only at hx
    have h := minRank_mem p u hx
    simp only [Finset.mem_erase, td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact ⟨h.2.1, h.2.2.1, h.2.2.2, vs, rfl, h.1⟩

private lemma td6VstarVal_le (f : ElimForest G 6) (p : GraphProfile G) {u x : α}
    (hav : td6Avail12 f p x) (hanc : f.ancAt 1 x = some u) (hadj : G.Adj u x) :
    p.rank u (td6VstarVal f p u) ≤ p.rank u x := by
  have hxmem : x ∈ td6S1Init f p u := by
    simp only [td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hav, hanc, hadj⟩
  obtain ⟨y, hy⟩ := minRank_isSome p u ⟨x, hxmem⟩
  show p.rank u ((td6Vstar f p u).getD u) ≤ p.rank u x
  unfold td6Vstar; rw [hy]
  exact minRank_le p u hy hxmem

/-- Candidate set `S_u` for Branch 2 (`w = vstar u ∈ L3`): excludes `w`, and inside `T(w)` keeps
only vertices not adjacent to `w` or strictly preferring `u` to `w`. -/
private noncomputable def td6S1Su (f : ElimForest G 6) (p : GraphProfile G) (u w : α) : Finset α := by
  classical
  exact ((td6S1Init f p u).erase w).filter fun x ↦
    td6Anc3 f x ≠ w ∨ ¬ G.Adj x w ∨ p.rank x u < p.rank x w

private noncomputable def td6S1Drop2 (f : ElimForest G 6) (p : GraphProfile G) (u a b : α) :
    Finset α :=
  ((td6S1Init f p u).erase a).erase b

private noncomputable def td6CandR (f : ElimForest G 6) (p : GraphProfile G) (r : α) : Finset α := by
  classical
  exact Finset.univ.filter fun z ↦
    f.ancAt 0 z = some r ∧ G.Adj r z ∧
    (((f.level z).val = 1 ∧ p.rank z r < p.rank z (td6VstarVal f p z)) ∨
     (td6Avail12 f p z ∧
      ∀ u, f.ancAt 1 z = some u →
        match td6Vstar f p u with
        | none => True
        | some vs =>
          if z = vs then p.rank z r < p.rank z u
          else if 4 ≤ (f.level vs).val ∧ z = td6Anc3 f vs then False
          else if (f.level vs).val = 3 ∧ td6Anc3 f z = vs then
            (td6V2Orig f p u = some z → p.rank z r < p.rank z u)
          else True))

/-! ### Step 2: Unified per-root decision (`Td6Action`) -/

/-- Exact branch chosen by a level-0 root `r` in Step 2 of `solve_td6_clean`. -/
private inductive Td6Action (α : Type*) where
  | none : Td6Action α
  | branch1 (u : α) : Td6Action α
  | branch2a3 (u w : α) : Td6Action α
  | branch2b3 (u w : α) : Td6Action α
  | branch2a45 (u w z : α) : Td6Action α
  | branch2b45 (u w z : α) : Td6Action α
  | branch3a (u vs w : α) : Td6Action α
  | branch3b (u vs w : α) : Td6Action α
  | branch4 (w : α) : Td6Action α

private noncomputable def td6Action (f : ElimForest G 6) (p : GraphProfile G) (r : α) :
    Td6Action α := by
  classical
  exact if (f.level r).val = 0 then
    match minRank p r (td6CandR f p r) with
    | none => .none
    | some w =>
      if (f.level w).val = 1 then .branch1 w
      else
        match f.ancAt 1 w with
        | none => .branch4 w
        | some u =>
          match td6Vstar f p u with
          | none => .branch4 w
          | some vs =>
            if w = vs then
              if (f.level w).val = 3 then
                let v2 := (minRank p u (td6S1Su f p u w)).getD u
                if G.Adj r u ∧ p.rank r u < p.rank r w ∧ p.rank u r < p.rank u v2 then
                  .branch2a3 u w
                else .branch2b3 u w
              else
                let zw := td6Anc3 f w
                let v2 := (minRank p u (td6S1Drop2 f p u w zw)).getD u
                if G.Adj r u ∧ p.rank r u < p.rank r w ∧ p.rank u r < p.rank u v2 then
                  .branch2a45 u w zw
                else .branch2b45 u w zw
            else if (f.level vs).val = 3 ∧ td6Anc3 f w = vs then
              let v2p := (minRank p u (td6S1Drop2 f p u vs w)).getD u
              if G.Adj r u ∧ p.rank r u < p.rank r w ∧ p.rank u r < p.rank u v2p then
                .branch3a u vs w
              else .branch3b u vs w
            else .branch4 w
  else .none

private noncomputable def td6Pick0 (f : ElimForest G 6) (p : GraphProfile G) (r : α) : Option α :=
  match td6Action f p r with
  | .none => none
  | .branch1 u => some u
  | .branch2a3 u _ => some u
  | .branch2b3 _ w => some w
  | .branch2a45 u _ _ => some u
  | .branch2b45 _ w _ => some w
  | .branch3a u _ _ => some u
  | .branch3b _ _ w => some w
  | .branch4 w => some w

/-- Vertices in root component `r` added to `forbid_L3_extra`. -/
private noncomputable def td6ForbidL3Extra (f : ElimForest G 6) (p : GraphProfile G) (r : α) :
    Finset α :=
  match td6Action f p r with
  | .branch1 u =>
    match td6Vstar f p u with
    | none => ∅
    | some vs => if 4 ≤ (f.level vs).val then {vs, td6Anc3 f vs} else {vs}
  | .branch2a3 _ w => {w}
  | .branch2a45 _ w z => {w, z}
  | .branch2b45 _ _ z => {z}
  | .branch3a _ vs w => {vs, w}
  | .branch3b _ vs _ => {vs}
  | _ => ∅

/-- Vertices in root component `r` added to `forbid_L4_step4`. -/
private noncomputable def td6ForbidL4Step4 (f : ElimForest G 6) (p : GraphProfile G) (r : α) :
    Finset α :=
  match td6Action f p r with
  | .branch1 u =>
    match td6Vstar f p u with
    | none => ∅
    | some vs =>
      if 4 ≤ (f.level vs).val then {vs}
      else
        match td6V2Orig f p u with
        | some x => if td6Anc3 f x = vs then {x} else ∅
        | none => ∅
  | .branch2a3 u w =>
    match td6V2Orig f p u with
    | some x => if td6Anc3 f x = w then {x} else ∅
    | none => ∅
  | .branch2a45 _ w _ => {w}
  | .branch3a u vs w =>
    match td6V2Orig f p u with
    | some x => if td6Anc3 f x = vs then {w, x} else {w}
    | none => {w}
  | _ => ∅

private lemma td6Pick0_spec (f : ElimForest G 6) (p : GraphProfile G) (r y : α)
    (h : td6Pick0 f p r = some y) :
    (f.level r).val = 0 ∧ 0 < (f.level y).val ∧ f.ancAt 0 y = some r ∧
    G.Adj r y ∧ (emptyMatching α).val r = r ∧ (emptyMatching α).val y = y := by
  unfold td6Pick0 td6Action at h
  split_ifs at h with hr
  cases hw : minRank p r (td6CandR f p r) with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h; dsimp only at h
    have hwmem := minRank_mem p r hw
    simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
    by_cases hw1 : (f.level w).val = 1
    · rw [if_pos hw1] at h; dsimp only at h; injection h with hy; subst hy
      exact ⟨hr, by omega, hwmem.1, hwmem.2.1, rfl, rfl⟩
    · rw [if_neg hw1] at h
      have hw3 : 3 ≤ (f.level w).val := by
        rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨⟨h3, _⟩, _⟩
        · exact absurd h1 hw1
        · exact h3
      cases hu : f.ancAt 1 w with
      | none =>
        rw [hu] at h; dsimp only at h; injection h with hy; subst hy
        exact ⟨hr, by omega, hwmem.1, hwmem.2.1, rfl, rfl⟩
      | some u =>
        have hu1 : (f.level u).val = 1 := (f.ancAt_eq_some_level hu).2
        have hu0 : f.ancAt 0 u = some r := (f.ancAt_trans (by omega) hu).symm.trans hwmem.1
        rw [hu] at h; dsimp only at h
        cases hvs : td6Vstar f p u with
        | none =>
          rw [hvs] at h; dsimp only at h; injection h with hy; subst hy
          exact ⟨hr, by omega, hwmem.1, hwmem.2.1, rfl, rfl⟩
        | some vs =>
          rw [hvs] at h; dsimp only at h
          by_cases hEq : w = vs
          · rw [if_pos hEq] at h
            by_cases h3 : (f.level w).val = 3
            · rw [if_pos h3] at h
              split_ifs at h with hfb <;> dsimp only at h <;> injection h with hy <;> subst hy
              · exact ⟨hr, by omega, hu0, hfb.1, rfl, rfl⟩
              · exact ⟨hr, by omega, hwmem.1, hwmem.2.1, rfl, rfl⟩
            · rw [if_neg h3] at h
              split_ifs at h with hfb <;> dsimp only at h <;> injection h with hy <;> subst hy
              · exact ⟨hr, by omega, hu0, hfb.1, rfl, rfl⟩
              · exact ⟨hr, by omega, hwmem.1, hwmem.2.1, rfl, rfl⟩
          · rw [if_neg hEq] at h
            by_cases h3b : (f.level vs).val = 3 ∧ td6Anc3 f w = vs
            · rw [if_pos h3b] at h
              split_ifs at h with hfb <;> dsimp only at h <;> injection h with hy <;> subst hy
              · exact ⟨hr, by omega, hu0, hfb.1, rfl, rfl⟩
              · exact ⟨hr, by omega, hwmem.1, hwmem.2.1, rfl, rfl⟩
            · rw [if_neg h3b] at h; dsimp only at h; injection h with hy; subst hy
              exact ⟨hr, by omega, hwmem.1, hwmem.2.1, rfl, rfl⟩

private noncomputable def td6Mu1 (f : ElimForest G 6) (p : GraphProfile G) : Matching α :=
  extendLevel f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p)

/-! ### Step 2 (continued): Level-1 picks (`td6Pick1` / `td6Mu2`) -/

private noncomputable def td6S1Fin (f : ElimForest G 6) (p : GraphProfile G) (u : α) : Finset α :=
  match f.ancAt 0 u with
  | none => ∅
  | some r =>
    match td6Action f p r with
    | .branch2b3 u' w =>
      if u = u' then (td6S1Su f p u w).filter fun x ↦ (td6Mu1 f p).val x = x
      else (td6S1Init f p u).filter fun x ↦ (td6Mu1 f p).val x = x
    | .branch2b45 u' w z =>
      if u = u' then (td6S1Drop2 f p u w z).filter fun x ↦ (td6Mu1 f p).val x = x
      else (td6S1Init f p u).filter fun x ↦ (td6Mu1 f p).val x = x
    | .branch3b u' vs w =>
      if u = u' then (td6S1Drop2 f p u vs w).filter fun x ↦ (td6Mu1 f p).val x = x
      else (td6S1Init f p u).filter fun x ↦ (td6Mu1 f p).val x = x
    | _ => (td6S1Init f p u).filter fun x ↦ (td6Mu1 f p).val x = x

private lemma td6S1Fin_subset (f : ElimForest G 6) (p : GraphProfile G) (u x : α)
    (hx : x ∈ td6S1Fin f p u) :
    x ∈ td6S1Init f p u ∧ (td6Mu1 f p).val x = x := by
  unfold td6S1Fin at hx
  cases hr : f.ancAt 0 u with
  | none => rw [hr] at hx; simp at hx
  | some r =>
    rw [hr] at hx; dsimp only at hx
    cases hact : td6Action f p r <;> rw [hact] at hx <;> dsimp only at hx
    all_goals try (simp only [Finset.mem_filter] at hx; exact hx)
    · split_ifs at hx
      · simp only [Finset.mem_filter, td6S1Su, Finset.mem_erase] at hx; exact ⟨hx.1.1.2, hx.2⟩
      · simp only [Finset.mem_filter] at hx; exact hx
    · split_ifs at hx
      · simp only [Finset.mem_filter, td6S1Drop2, Finset.mem_erase] at hx; exact ⟨hx.1.2.2, hx.2⟩
      · simp only [Finset.mem_filter] at hx; exact hx
    · split_ifs at hx
      · simp only [Finset.mem_filter, td6S1Drop2, Finset.mem_erase] at hx; exact ⟨hx.1.2.2, hx.2⟩
      · simp only [Finset.mem_filter] at hx; exact hx

private noncomputable def td6Pick1 (f : ElimForest G 6) (p : GraphProfile G) (u : α) : Option α :=
  if (f.level u).val = 1 ∧ (td6Mu1 f p).val u = u then minRank p u (td6S1Fin f p u) else none

private lemma td6Pick1_spec (f : ElimForest G 6) (p : GraphProfile G) (u x : α)
    (h : td6Pick1 f p u = some x) :
    (f.level u).val = 1 ∧ 1 < (f.level x).val ∧ f.ancAt 1 x = some u ∧
    G.Adj u x ∧ (td6Mu1 f p).val u = u ∧ (td6Mu1 f p).val x = x := by
  unfold td6Pick1 at h
  split_ifs at h with hu
  have ⟨hxinit, hxfix⟩ := td6S1Fin_subset f p u x (minRank_mem p u h)
  simp only [td6S1Init, td6Avail12, Finset.mem_filter, Finset.mem_univ, true_and] at hxinit
  exact ⟨hu.1, by omega, hxinit.2.1, hxinit.2.2, hu.2, hxfix⟩

private noncomputable def td6Mu2 (f : ElimForest G 6) (p : GraphProfile G) : Matching α :=
  extendLevel f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p)

/-! ### Step 3: Level-2 picks (`td6Pick2` / `td6Mu3`) -/

private noncomputable def td6BadVerts (f : ElimForest G 6) (p : GraphProfile G) (r u v : α) :
    Finset α := by
  classical
  let m1 := (td6Mu2 f p).val r
  let m2 := (td6Mu2 f p).val u
  let ex1 : Finset α := if 4 ≤ (f.level m1).val then {m1, td6Anc3 f m1} else if (f.level m1).val = 3 then {m1} else ∅
  let ex2 : Finset α := if 4 ≤ (f.level m2).val then {m2, td6Anc3 f m2} else if (f.level m2).val = 3 then {m2} else ∅
  exact td6ZStar f p v ∪ td6ForbidL3Extra f p r ∪ ex1 ∪ ex2

private noncomputable def td6BadSubtreesAll (f : ElimForest G 6) (p : GraphProfile G) (r u : α) :
    Finset α := by
  classical
  let m1 := (td6Mu2 f p).val r
  let m2 := (td6Mu2 f p).val u
  let s1 : Finset α := if 3 ≤ (f.level m1).val then {td6Anc3 f m1} else ∅
  let s2 : Finset α := if 3 ≤ (f.level m2).val then {td6Anc3 f m2} else ∅
  let s3 : Finset α := ((td6ForbidL3Extra f p r).filter fun x ↦ 3 ≤ (f.level x).val).image (td6Anc3 f)
  exact s1 ∪ s2 ∪ s3

private noncomputable def td6BadSubtreesEff (f : ElimForest G 6) (p : GraphProfile G) (r u v : α) :
    Finset α := by
  classical
  let m1 := (td6Mu2 f p).val r
  let m2 := (td6Mu2 f p).val u
  let s1 : Finset α := if (f.level m1).val = 3 then {m1} else ∅
  let s2 : Finset α := if (f.level m2).val = 3 then {m2} else ∅
  let s3 : Finset α :=
    (((td6ForbidL3Extra f p r).filter fun x ↦ 3 ≤ (f.level x).val).image (td6Anc3 f)) \ td6ZStar f p v
  exact s1 ∪ s2 ∪ s3

private noncomputable def td6S2 (f : ElimForest G 6) (p : GraphProfile G) (v : α) : Finset α := by
  classical
  exact match f.ancAt 0 v, f.ancAt 1 v with
  | some r, some u =>
    (td6T f v).filter fun x ↦
      (td6Mu2 f p).val x = x ∧
      x ∉ td6BadVerts f p r u v ∧
      td6Anc3 f x ∉ (if (td6ZStar f p v).Nonempty then td6BadSubtreesEff f p r u v
                     else td6BadSubtreesAll f p r u)
  | _, _ => ∅

private noncomputable def td6Pick2 (f : ElimForest G 6) (p : GraphProfile G) (v : α) : Option α :=
  if (f.level v).val = 2 then minRank p v (td6S2 f p v) else none

private lemma td6Mu2_val_level2 (f : ElimForest G 6) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val = 2) : (td6Mu2 f p).val v = v := by
  have h1 : (td6Mu1 f p).val v = v :=
    extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td6Pick0 f p)
      (td6Pick0_spec f p) (by omega : 0 < (f.level v).val) fun r hr ↦ by
        unfold td6Pick0 td6Action at hr; split_ifs at hr with hr0
        cases hw : minRank p r (td6CandR f p r) with
        | none => rw [hw] at hr; cases hr
        | some w =>
          rw [hw] at hr; dsimp only at hr
          have hwmem := minRank_mem p r hw
          simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
          by_cases hw1 : (f.level w).val = 1
          · rw [if_pos hw1] at hr; dsimp only at hr; injection hr with hEq; subst hEq; omega
          · rw [if_neg hw1] at hr
            have hw3 : 3 ≤ (f.level w).val := by
              rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨⟨h3, _⟩, _⟩
              · exact absurd h1 hw1
              · exact h3
            cases hu : f.ancAt 1 w with
            | none => rw [hu] at hr; dsimp only at hr; injection hr with hEq; subst hEq; omega
            | some u =>
              have hu1 := (f.ancAt_eq_some_level hu).2
              rw [hu] at hr; dsimp only at hr
              cases hvs : td6Vstar f p u with
              | none => rw [hvs] at hr; dsimp only at hr; injection hr with hEq; subst hEq; omega
              | some vs =>
                rw [hvs] at hr; dsimp only at hr
                split_ifs at hr <;> dsimp only at hr <;> injection hr with hEq <;> subst hEq <;> omega
  have h2 := extendLevel_val_of_level_gt_ne f 1 (td6Mu1 f p) (td6Pick1 f p)
    (td6Pick1_spec f p) (by omega : 1 < (f.level v).val) fun u hu ↦ by
      unfold td6Pick1 at hu; split_ifs at hu
      have ⟨hm, _⟩ := td6S1Fin_subset f p u v (minRank_mem p u hu)
      simp only [td6S1Init, td6Avail12, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      omega
  exact h2.trans h1

private lemma td6Pick2_spec (f : ElimForest G 6) (p : GraphProfile G) (v x : α)
    (h : td6Pick2 f p v = some x) :
    (f.level v).val = 2 ∧ 2 < (f.level x).val ∧ f.ancAt 2 x = some v ∧
    G.Adj v x ∧ (td6Mu2 f p).val v = v ∧ (td6Mu2 f p).val x = x := by
  unfold td6Pick2 at h
  split_ifs at h with hv
  have hx := minRank_mem p v h
  unfold td6S2 at hx
  cases hr : f.ancAt 0 v with
  | none => rw [hr] at hx; simp at hx
  | some r =>
    cases hu : f.ancAt 1 v with
    | none => rw [hr, hu] at hx; simp at hx
    | some u =>
      rw [hr, hu] at hx; dsimp only at hx
      simp only [Finset.mem_filter, td6T, Finset.mem_univ, true_and] at hx
      exact ⟨hv, by omega, hx.1.2.1, hx.1.2.2, td6Mu2_val_level2 f p hv, hx.2.1⟩

private noncomputable def td6Mu3 (f : ElimForest G 6) (p : GraphProfile G) : Matching α :=
  extendLevel f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p)

/-! ### Steps 4 & 5: Level-3 (`td6Mu4`) and Level-4 (`td6Mu5`) picks -/

private noncomputable def td6S3 (f : ElimForest G 6) (p : GraphProfile G) (z : α) : Finset α :=
  match f.ancAt 0 z with
  | none => ∅
  | some r =>
    Finset.univ.filter fun x ↦
      4 ≤ (f.level x).val ∧ f.ancAt 3 x = some z ∧ G.Adj z x ∧
      (td6Mu3 f p).val x = x ∧ x ∉ td6ForbidL4Step4 f p r

private noncomputable def td6Pick3 (f : ElimForest G 6) (p : GraphProfile G) (z : α) : Option α :=
  if (f.level z).val = 3 ∧ (td6Mu3 f p).val z = z then minRank p z (td6S3 f p z) else none

private lemma td6Pick3_spec (f : ElimForest G 6) (p : GraphProfile G) (z x : α)
    (h : td6Pick3 f p z = some x) :
    (f.level z).val = 3 ∧ 3 < (f.level x).val ∧ f.ancAt 3 x = some z ∧
    G.Adj z x ∧ (td6Mu3 f p).val z = z ∧ (td6Mu3 f p).val x = x := by
  unfold td6Pick3 at h
  split_ifs at h with hz
  have hx := minRank_mem p z h
  unfold td6S3 at hx
  cases hr : f.ancAt 0 z with
  | none => rw [hr] at hx; simp at hx
  | some r =>
    rw [hr] at hx; dsimp only at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨hz.1, by omega, hx.2.1, hx.2.2.1, hz.2, hx.2.2.2.1⟩

private noncomputable def td6Mu4 (f : ElimForest G 6) (p : GraphProfile G) : Matching α :=
  extendLevel f 3 (td6Mu3 f p) (td6Pick3 f p) (td6Pick3_spec f p)

private noncomputable def td6S4 (f : ElimForest G 6) (p : GraphProfile G) (y : α) : Finset α :=
  Finset.univ.filter fun l ↦
    (f.level l).val = 5 ∧ f.ancAt 4 l = some y ∧ G.Adj y l ∧ (td6Mu4 f p).val l = l

private noncomputable def td6Pick4 (f : ElimForest G 6) (p : GraphProfile G) (y : α) : Option α :=
  if (f.level y).val = 4 ∧ (td6Mu4 f p).val y = y then minRank p y (td6S4 f p y) else none

private lemma td6Pick4_spec (f : ElimForest G 6) (p : GraphProfile G) (y l : α)
    (h : td6Pick4 f p y = some l) :
    (f.level y).val = 4 ∧ 4 < (f.level l).val ∧ f.ancAt 4 l = some y ∧
    G.Adj y l ∧ (td6Mu4 f p).val y = y ∧ (td6Mu4 f p).val l = l := by
  unfold td6Pick4 at h
  split_ifs at h with hy
  have hl := minRank_mem p y h
  simp only [td6S4, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  exact ⟨hy.1, by omega, hl.2.1, hl.2.2.1, hy.2, hl.2.2.2⟩

private noncomputable def td6Mu5 (f : ElimForest G 6) (p : GraphProfile G) : Matching α :=
  extendLevel f 4 (td6Mu4 f p) (td6Pick4 f p) (td6Pick4_spec f p)

private lemma td6Mu5_isAcceptable (f : ElimForest G 6) (p : GraphProfile G) :
    IsAcceptable G (td6Mu5 f p) :=
  extendLevel_isAcceptable f 4 _
    (extendLevel_isAcceptable f 3 _
      (extendLevel_isAcceptable f 2 _
        (extendLevel_isAcceptable f 1 _
          (extendLevel_isAcceptable f 0 _ (fun _ ↦ Or.inl rfl) _ _) _ _) _ _) _ _) _ _


/-! ### Preservation lemmas and `Td6Action` specifications -/

private lemma td6Mu5_val_of_level_lt_four (f : ElimForest G 6) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val < 4) : (td6Mu5 f p).val v = (td6Mu4 f p).val v :=
  extendLevel_val_of_level_lt f 4 (td6Mu4 f p) (td6Pick4 f p) (td6Pick4_spec f p) hv

private lemma td6Mu5_val_of_level_lt_three (f : ElimForest G 6) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val < 3) : (td6Mu5 f p).val v = (td6Mu3 f p).val v :=
  (td6Mu5_val_of_level_lt_four f p (by omega)).trans
    (extendLevel_val_of_level_lt f 3 (td6Mu3 f p) (td6Pick3 f p) (td6Pick3_spec f p) hv)

private lemma td6Mu5_val_of_level_lt_two (f : ElimForest G 6) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val < 2) : (td6Mu5 f p).val v = (td6Mu2 f p).val v :=
  (td6Mu5_val_of_level_lt_three f p (by omega)).trans
    (extendLevel_val_of_level_lt f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p) hv)

private lemma td6Mu5_val_level0 (f : ElimForest G 6) (p : GraphProfile G) {r : α}
    (hr : (f.level r).val = 0) : (td6Mu5 f p).val r = (td6Mu1 f p).val r :=
  (td6Mu5_val_of_level_lt_two f p (by omega)).trans
    (extendLevel_val_of_level_lt f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) (by omega))

private lemma td6Mu_persist_4_to_5 (f : ElimForest G 6) (p : GraphProfile G) {x : α}
    (h : (td6Mu4 f p).val x ≠ x) : (td6Mu5 f p).val x = (td6Mu4 f p).val x :=
  extendLevel_val_of_matched f 4 (td6Mu4 f p) (td6Pick4 f p) (td6Pick4_spec f p) h

private lemma td6Mu_persist_3_to_5 (f : ElimForest G 6) (p : GraphProfile G) {x : α}
    (h : (td6Mu3 f p).val x ≠ x) : (td6Mu5 f p).val x = (td6Mu3 f p).val x := by
  have h4 : (td6Mu4 f p).val x = (td6Mu3 f p).val x :=
    extendLevel_val_of_matched f 3 (td6Mu3 f p) (td6Pick3 f p) (td6Pick3_spec f p) h
  have h4ne : (td6Mu4 f p).val x ≠ x := by rw [h4]; exact h
  exact (td6Mu_persist_4_to_5 f p h4ne).trans h4

private lemma td6Mu_persist_2_to_5 (f : ElimForest G 6) (p : GraphProfile G) {x : α}
    (h : (td6Mu2 f p).val x ≠ x) : (td6Mu5 f p).val x = (td6Mu2 f p).val x := by
  have h3 : (td6Mu3 f p).val x = (td6Mu2 f p).val x :=
    extendLevel_val_of_matched f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p) h
  have h3ne : (td6Mu3 f p).val x ≠ x := by rw [h3]; exact h
  exact (td6Mu_persist_3_to_5 f p h3ne).trans h3

private lemma td6Mu_persist_1_to_5 (f : ElimForest G 6) (p : GraphProfile G) {x : α}
    (h : (td6Mu1 f p).val x ≠ x) : (td6Mu5 f p).val x = (td6Mu1 f p).val x := by
  have h2 : (td6Mu2 f p).val x = (td6Mu1 f p).val x :=
    extendLevel_val_of_matched f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) h
  have h2ne : (td6Mu2 f p).val x ≠ x := by rw [h2]; exact h
  exact (td6Mu_persist_2_to_5 f p h2ne).trans h2

/-- Master specification of `td6Action f p r`: unpacks all branch invariants in one lemma. -/
private lemma td6Action_spec (f : ElimForest G 6) (p : GraphProfile G) {r : α} :
    match td6Action f p r with
    | .none => (f.level r).val = 0 → td6CandR f p r = ∅
    | .branch1 u =>
      (f.level r).val = 0 ∧ minRank p r (td6CandR f p r) = some u ∧ (f.level u).val = 1 ∧
      f.ancAt 0 u = some r ∧ G.Adj r u ∧ p.rank u r < p.rank u (td6VstarVal f p u)
    | .branch2a3 u w =>
      (f.level r).val = 0 ∧ minRank p r (td6CandR f p r) = some w ∧
      (f.level u).val = 1 ∧ (f.level w).val = 3 ∧ f.ancAt 1 w = some u ∧ f.ancAt 0 u = some r ∧
      td6Vstar f p u = some w ∧ G.Adj r u ∧ p.rank r u < p.rank r w ∧
      p.rank u r < p.rank u ((minRank p u (td6S1Su f p u w)).getD u)
    | .branch2b3 u w =>
      (f.level r).val = 0 ∧ minRank p r (td6CandR f p r) = some w ∧
      (f.level u).val = 1 ∧ (f.level w).val = 3 ∧ f.ancAt 1 w = some u ∧ f.ancAt 0 u = some r ∧
      td6Vstar f p u = some w ∧
      ¬ (G.Adj r u ∧ p.rank r u < p.rank r w ∧
         p.rank u r < p.rank u ((minRank p u (td6S1Su f p u w)).getD u))
    | .branch2a45 u w z =>
      (f.level r).val = 0 ∧ minRank p r (td6CandR f p r) = some w ∧
      (f.level u).val = 1 ∧ 4 ≤ (f.level w).val ∧ f.ancAt 1 w = some u ∧ f.ancAt 0 u = some r ∧
      td6Vstar f p u = some w ∧ z = td6Anc3 f w ∧ G.Adj r u ∧ p.rank r u < p.rank r w ∧
      p.rank u r < p.rank u ((minRank p u (td6S1Drop2 f p u w z)).getD u)
    | .branch2b45 u w z =>
      (f.level r).val = 0 ∧ minRank p r (td6CandR f p r) = some w ∧
      (f.level u).val = 1 ∧ 4 ≤ (f.level w).val ∧ f.ancAt 1 w = some u ∧ f.ancAt 0 u = some r ∧
      td6Vstar f p u = some w ∧ z = td6Anc3 f w ∧
      ¬ (G.Adj r u ∧ p.rank r u < p.rank r w ∧
         p.rank u r < p.rank u ((minRank p u (td6S1Drop2 f p u w z)).getD u))
    | .branch3a u vs w =>
      (f.level r).val = 0 ∧ minRank p r (td6CandR f p r) = some w ∧
      (f.level u).val = 1 ∧ (f.level vs).val = 3 ∧ 4 ≤ (f.level w).val ∧
      f.ancAt 1 w = some u ∧ f.ancAt 0 u = some r ∧ td6Vstar f p u = some vs ∧
      w ≠ vs ∧ td6Anc3 f w = vs ∧ G.Adj r u ∧ p.rank r u < p.rank r w ∧
      p.rank u r < p.rank u ((minRank p u (td6S1Drop2 f p u vs w)).getD u)
    | .branch3b u vs w =>
      (f.level r).val = 0 ∧ minRank p r (td6CandR f p r) = some w ∧
      (f.level u).val = 1 ∧ (f.level vs).val = 3 ∧ 4 ≤ (f.level w).val ∧
      f.ancAt 1 w = some u ∧ f.ancAt 0 u = some r ∧ td6Vstar f p u = some vs ∧
      w ≠ vs ∧ td6Anc3 f w = vs ∧
      ¬ (G.Adj r u ∧ p.rank r u < p.rank r w ∧
         p.rank u r < p.rank u ((minRank p u (td6S1Drop2 f p u vs w)).getD u))
    | .branch4 w =>
      (f.level r).val = 0 ∧ minRank p r (td6CandR f p r) = some w ∧
      3 ≤ (f.level w).val ∧ f.ancAt 0 w = some r ∧
      ∀ u, f.ancAt 1 w = some u → ∀ vs, td6Vstar f p u = some vs →
        w ≠ vs ∧ ¬ ((f.level vs).val = 3 ∧ td6Anc3 f w = vs) := by
  unfold td6Action
  by_cases hr : (f.level r).val = 0
  · rw [if_pos hr]
    cases hw : minRank p r (td6CandR f p r) with
    | none =>
      dsimp only; intro _; exact (minRank_eq_none_iff p r _).mp hw
    | some w =>
      dsimp only
      have hwmem := minRank_mem p r hw
      simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
      by_cases hw1 : (f.level w).val = 1
      · rw [if_pos hw1]; dsimp only
        rcases hwmem.2.2 with ⟨_, hlt⟩ | ⟨⟨h3, _⟩, _⟩
        · exact ⟨hr, rfl, hw1, hwmem.1, hwmem.2.1, hlt⟩
        · omega
      · rw [if_neg hw1]
        have hw3 : 3 ≤ (f.level w).val := by
          rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨⟨h3, _⟩, _⟩
          · exact absurd h1 hw1
          · exact h3
        cases hu : f.ancAt 1 w with
        | none =>
          dsimp only
          exact ⟨hr, rfl, hw3, hwmem.1, fun u' hu' ↦ by rw [hu] at hu'; cases hu'⟩
        | some u =>
          have hu1 : (f.level u).val = 1 := (f.ancAt_eq_some_level hu).2
          have hu0 : f.ancAt 0 u = some r := (f.ancAt_trans (by omega) hu).symm.trans hwmem.1
          dsimp only
          cases hvs : td6Vstar f p u with
          | none =>
            dsimp only
            refine ⟨hr, rfl, hw3, hwmem.1, fun u' hu' vs' hvs' ↦ ?_⟩
            rw [hu] at hu'; injection hu' with hEq; subst hEq; rw [hvs] at hvs'; cases hvs'
          | some vs =>
            dsimp only
            by_cases hEq : w = vs
            · rw [if_pos hEq]
              by_cases hw3eq : (f.level w).val = 3
              · rw [if_pos hw3eq]
                split_ifs with hfb <;> dsimp only
                · exact ⟨hr, rfl, hu1, hw3eq, hu, hu0, hvs.trans (congrArg some hEq.symm), hfb.1, hfb.2.1, hfb.2.2⟩
                · exact ⟨hr, rfl, hu1, hw3eq, hu, hu0, hvs.trans (congrArg some hEq.symm), hfb⟩
              · rw [if_neg hw3eq]
                have hw4 : 4 ≤ (f.level w).val := by omega
                split_ifs with hfb <;> dsimp only
                · exact ⟨hr, rfl, hu1, hw4, hu, hu0, hvs.trans (congrArg some hEq.symm), rfl, hfb.1, hfb.2.1, hfb.2.2⟩
                · exact ⟨hr, rfl, hu1, hw4, hu, hu0, hvs.trans (congrArg some hEq.symm), rfl, hfb⟩
            · rw [if_neg hEq]
              by_cases h3b : (f.level vs).val = 3 ∧ td6Anc3 f w = vs
              · rw [if_pos h3b]
                have hw4 : 4 ≤ (f.level w).val := by
                  by_contra hlt4
                  have hw3eq : (f.level w).val = 3 := by omega
                  have := td6Anc3_self f hw3eq
                  rw [this] at h3b; exact hEq h3b.2
                split_ifs with hfb <;> dsimp only
                · exact ⟨hr, rfl, hu1, h3b.1, hw4, hu, hu0, hvs, hEq, h3b.2, hfb.1, hfb.2.1, hfb.2.2⟩
                · exact ⟨hr, rfl, hu1, h3b.1, hw4, hu, hu0, hvs, hEq, h3b.2, hfb⟩
              · rw [if_neg h3b]; dsimp only
                refine ⟨hr, rfl, hw3, hwmem.1, fun u' hu' vs' hvs' ↦ ?_⟩
                rw [hu] at hu'; injection hu' with heq1; subst heq1
                rw [hvs] at hvs'; injection hvs' with heq2; subst heq2
                exact ⟨hEq, h3b⟩
  · rw [if_neg hr]; dsimp only; intro h; exact absurd h hr

/-- Every root `r` at level 0 ranks `μ₅ r` at least as well as every `z ∈ Cand(r)`. -/
private lemma td6Mu5_rank_r_le_cand (f : ElimForest G 6) (p : GraphProfile G) {r z : α}
    (hr : (f.level r).val = 0) (hz : z ∈ td6CandR f p r) :
    p.rank r ((td6Mu5 f p).val r) ≤ p.rank r z := by
  rw [td6Mu5_val_level0 f p hr]
  have hspec := td6Action_spec f p (r := r)
  cases hact : td6Action f p r with
  | none =>
    rw [hact] at hspec; have h0 := hspec hr; rw [h0] at hz; exact absurd hz (Finset.notMem_empty z)
  | branch1 u =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u := by unfold td6Pick0; rw [hact]
    have hval : (td6Mu1 f p).val r = u :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    rw [hval]; exact minRank_le p r hspec.2.1 hz
  | branch2a3 u w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u := by unfold td6Pick0; rw [hact]
    have hval : (td6Mu1 f p).val r = u :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    have hle := minRank_le p r hspec.2.1 hz
    rw [hval]; have := hspec.2.2.2.2.2.2.2.2.1; omega
  | branch2b3 u w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have hval : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    rw [hval]; exact minRank_le p r hspec.2.1 hz
  | branch2a45 u w z' =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u := by unfold td6Pick0; rw [hact]
    have hval : (td6Mu1 f p).val r = u :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    have hle := minRank_le p r hspec.2.1 hz
    rw [hval]; have := hspec.2.2.2.2.2.2.2.2.2.1; omega
  | branch2b45 u w z' =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have hval : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    rw [hval]; exact minRank_le p r hspec.2.1 hz
  | branch3a u vs w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u := by unfold td6Pick0; rw [hact]
    have hval : (td6Mu1 f p).val r = u :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    have hle := minRank_le p r hspec.2.1 hz
    rw [hval]; have := hspec.2.2.2.2.2.2.2.2.2.2.2.1; omega
  | branch3b u vs w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have hval : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    rw [hval]; exact minRank_le p r hspec.2.1 hz
  | branch4 w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have hval : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    rw [hval]; exact minRank_le p r hspec.2.1 hz

/-! ### Four Immunity Lemmas (`rank ≤ 9`) -/

/-- Immunity 1: every level-5 vertex has `rank ≤ 6 ≤ 9`. -/
private lemma td6Mu5_rank_level5_le_nine (f : ElimForest G 6) (p : GraphProfile G) {l : α}
    (hl : (f.level l).val = 5) : p.rank l ((td6Mu5 f p).val l) ≤ 9 := by
  have hdeg : G.degree l ≤ 5 := by
    have := f.degree_le_of_level_max (by omega : (f.level l).val + 1 = 6); omega
  rcases td6Mu5_isAcceptable f p l with hfix | hadj
  · rw [hfix, p.rank_self]; omega
  · exact le_trans (p.rank_le l _ hadj) (by omega)

/-- Immunity 2: every level-4 vertex that enters Step 5 unmatched (`μ₄ y = y`) has `rank ≤ 9`. -/
private lemma td6Mu5_rank_level4_unm4_le_nine (f : ElimForest G 6) (p : GraphProfile G) {y : α}
    (hy4 : (f.level y).val = 4) (hunm4 : (td6Mu4 f p).val y = y) :
    p.rank y ((td6Mu5 f p).val y) ≤ 9 := by
  obtain ⟨r, hr0, _⟩ := f.ancAt_isSome (by omega : 0 ≤ (f.level y).val)
  obtain ⟨u, hu1, _⟩ := f.ancAt_isSome (by omega : 1 ≤ (f.level y).val)
  obtain ⟨v, hv2, _⟩ := f.ancAt_isSome (by omega : 2 ≤ (f.level y).val)
  obtain ⟨z, hz3, _⟩ := f.ancAt_isSome (by omega : 3 ≤ (f.level y).val)
  set Banc := (G.neighborFinset y).filter fun x ↦ (f.level x).val < 4
  have hBanc : Banc.card ≤ 4 := by
    have := f.card_anc_neighbors_le y; simpa [Banc, hy4] using this
  set Bm : Finset α := {(td6Mu4 f p).val r, (td6Mu4 f p).val u, (td6Mu4 f p).val v, (td6Mu4 f p).val z}
  have hBm : Bm.card ≤ 4 := by
    dsimp only [Bm]
    have h1 := Finset.card_insert_le ((td6Mu4 f p).val r) {(td6Mu4 f p).val u, (td6Mu4 f p).val v, (td6Mu4 f p).val z}
    have h2 := Finset.card_insert_le ((td6Mu4 f p).val u) {(td6Mu4 f p).val v, (td6Mu4 f p).val z}
    have h3 : ({(td6Mu4 f p).val v, (td6Mu4 f p).val z} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  set B := Banc ∪ Bm
  have hB : B.card ≤ 8 := le_trans (Finset.card_union_le _ _) (by omega)
  have hout : ∀ l, G.Adj y l → l ∉ B → l ∈ td6S4 f p y := by
    intro l hladj hlB
    have hl_not_anc : ¬ (f.level l).val < 4 := by
      intro hlt; apply hlB; apply Finset.mem_union_left
      simp only [Banc, Finset.mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨hladj, hlt⟩
    have hne4 : (f.level l).val ≠ 4 := by have := f.adj_level_ne hladj; omega
    have hl5 : (f.level l).val = 5 := by have := (f.level l).isLt; omega
    have hl4 : f.ancAt 4 l = some y := by
      simpa [hy4] using f.adj_ancAt hladj (by omega : (f.level y).val < (f.level l).val)
    have hl0 : f.ancAt 0 l = some r := (f.ancAt_trans (by omega) hl4).trans hr0
    have hl1 : f.ancAt 1 l = some u := (f.ancAt_trans (by omega) hl4).trans hu1
    have hl2 : f.ancAt 2 l = some v := (f.ancAt_trans (by omega) hl4).trans hv2
    have hl3 : f.ancAt 3 l = some z := (f.ancAt_trans (by omega) hl4).trans hz3
    have hnotm : l ∉ Bm := fun h ↦ hlB (Finset.mem_union_right _ h)
    have hmu1_l : (td6Mu1 f p).val l = l :=
      extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td6Pick0 f p)
        (td6Pick0_spec f p) (by omega : 0 < (f.level l).val) fun r' hr' ↦ by
          have hanc' := (td6Pick0_spec f p r' l hr').2.2.1
          rw [hl0] at hanc'; injection hanc' with hEq; subst hEq
          have h1 : (td6Mu1 f p).val r = l :=
            (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hr').1
          have h4 : (td6Mu4 f p).val r = l := by
            have := td6Mu5_val_of_level_lt_four f p (by have := (td6Pick0_spec f p r l hr').1; omega : (f.level r).val < 4)
            have h5 := td6Mu5_val_level0 f p (td6Pick0_spec f p r l hr').1
            rw [← this, h5, h1]
          apply hnotm; simp [Bm, h4]
    have hmu2_l : (td6Mu2 f p).val l = l :=
      (extendLevel_val_of_level_gt_ne f 1 (td6Mu1 f p) (td6Pick1 f p)
        (td6Pick1_spec f p) (by omega : 1 < (f.level l).val) fun u' hu' ↦ by
          have hanc' := (td6Pick1_spec f p u' l hu').2.2.1
          rw [hl1] at hanc'; injection hanc' with hEq; subst hEq
          have h2 : (td6Mu2 f p).val u = l :=
            (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hu').1
          have h4 : (td6Mu4 f p).val u = l := by
            have hu_l := (td6Pick1_spec f p u l hu').1
            have := td6Mu5_val_of_level_lt_four f p (by omega : (f.level u).val < 4)
            have h5 := td6Mu5_val_of_level_lt_two f p (by omega : (f.level u).val < 2)
            rw [← this, h5, h2]
          apply hnotm; simp [Bm, h4]).trans hmu1_l
    have hmu3_l : (td6Mu3 f p).val l = l :=
      (extendLevel_val_of_level_gt_ne f 2 (td6Mu2 f p) (td6Pick2 f p)
        (td6Pick2_spec f p) (by omega : 2 < (f.level l).val) fun v' hv' ↦ by
          have hanc' := (td6Pick2_spec f p v' l hv').2.2.1
          rw [hl2] at hanc'; injection hanc' with hEq; subst hEq
          have h3 : (td6Mu3 f p).val v = l :=
            (extendLevel_val_of_pick f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p) hv').1
          have h4 : (td6Mu4 f p).val v = l := by
            have hv_l := (td6Pick2_spec f p v l hv').1
            have := td6Mu5_val_of_level_lt_four f p (by omega : (f.level v).val < 4)
            have h5 := td6Mu5_val_of_level_lt_three f p (by omega : (f.level v).val < 3)
            rw [← this, h5, h3]
          apply hnotm; simp [Bm, h4]).trans hmu2_l
    have hmu4_l : (td6Mu4 f p).val l = l :=
      (extendLevel_val_of_level_gt_ne f 3 (td6Mu3 f p) (td6Pick3 f p)
        (td6Pick3_spec f p) (by omega : 3 < (f.level l).val) fun z' hz' ↦ by
          have hanc' := (td6Pick3_spec f p z' l hz').2.2.1
          rw [hl3] at hanc'; injection hanc' with hEq; subst hEq
          have h4 : (td6Mu4 f p).val z = l :=
            (extendLevel_val_of_pick f 3 (td6Mu3 f p) (td6Pick3 f p) (td6Pick3_spec f p) hz').1
          apply hnotm; simp [Bm, h4]).trans hmu3_l
    simp only [td6S4, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hl5, hl4, hladj, hmu4_l⟩
  cases hp4 : td6Pick4 f p y with
  | some l =>
    have hval : (td6Mu5 f p).val y = l :=
      (extendLevel_val_of_pick f 4 (td6Mu4 f p) (td6Pick4 f p) (td6Pick4_spec f p) hp4).1
    rw [hval]
    have hladj := (td6Pick4_spec f p y l hp4).2.2.2.1
    have hle := rank_le_card_excluded_add_one p y B hladj fun l' hl'adj hl'B ↦ by
      unfold td6Pick4 at hp4; rw [if_pos ⟨hy4, hunm4⟩] at hp4
      exact minRank_le p y hp4 (hout l' hl'adj hl'B)
    omega
  | none =>
    have hval : (td6Mu5 f p).val y = (td6Mu4 f p).val y :=
      extendLevel_val_of_level_eq_none f 4 (td6Mu4 f p) (td6Pick4 f p) (td6Pick4_spec f p) hy4 hp4
    rw [hval, hunm4]
    have hsub : G.neighborFinset y ⊆ B := by
      intro l hl; rw [SimpleGraph.mem_neighborFinset] at hl
      by_contra hlB
      have hlmem := hout l hl hlB
      unfold td6Pick4 at hp4; rw [if_pos ⟨hy4, hunm4⟩] at hp4
      rw [minRank_eq_none_iff] at hp4; rw [hp4] at hlmem
      exact Finset.notMem_empty l hlmem
    have hle := rank_self_le_card_excluded_add_one p y B hsub
    omega

/-- `td6ForbidL4Step4 f p r` has cardinality at most `2`. -/
private lemma td6ForbidL4Step4_card_le_two (f : ElimForest G 6) (p : GraphProfile G) (r : α) :
    (td6ForbidL4Step4 f p r).card ≤ 2 := by
  unfold td6ForbidL4Step4
  cases td6Action f p r with
  | branch1 u =>
    dsimp only
    cases td6Vstar f p u with
    | none => simp
    | some vs =>
      dsimp only; split_ifs
      · simp
      · cases td6V2Orig f p u with
        | none => simp
        | some x => dsimp only; split_ifs <;> simp
  | branch2a3 u w =>
    dsimp only
    cases td6V2Orig f p u with
    | none => simp
    | some x => dsimp only; split_ifs <;> simp
  | branch2a45 u w z => simp
  | branch3a u vs w =>
    dsimp only
    cases td6V2Orig f p u with
    | none => simp
    | some x =>
      dsimp only; split_ifs
      · exact Finset.card_le_two
      · simp
  | _ => simp

/-- Immunity 3: every level-3 vertex that enters Step 4 unmatched (`μ₃ z = z`) has `rank ≤ 9`. -/
private lemma td6Mu5_rank_level3_unm3_le_nine (f : ElimForest G 6) (p : GraphProfile G) {z : α}
    (hz3 : (f.level z).val = 3) (hunm3 : (td6Mu3 f p).val z = z) :
    p.rank z ((td6Mu5 f p).val z) ≤ 9 := by
  rw [td6Mu5_val_of_level_lt_four f p (by omega)]
  obtain ⟨r, hr0, hr_lvl⟩ := f.ancAt_isSome (by omega : 0 ≤ (f.level z).val)
  obtain ⟨u, hu1, _⟩ := f.ancAt_isSome (by omega : 1 ≤ (f.level z).val)
  obtain ⟨v, hv2, _⟩ := f.ancAt_isSome (by omega : 2 ≤ (f.level z).val)
  set Banc := (G.neighborFinset z).filter fun x ↦ (f.level x).val < 3
  have hBanc : Banc.card ≤ 3 := by
    have := f.card_anc_neighbors_le z; simpa [Banc, hz3] using this
  set Bm : Finset α := {(td6Mu3 f p).val r, (td6Mu3 f p).val u, (td6Mu3 f p).val v}
  have hBm : Bm.card ≤ 3 := by
    dsimp only [Bm]
    have h1 := Finset.card_insert_le ((td6Mu3 f p).val r) {(td6Mu3 f p).val u, (td6Mu3 f p).val v}
    have h2 : ({(td6Mu3 f p).val u, (td6Mu3 f p).val v} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  have hF4 : (td6ForbidL4Step4 f p r).card ≤ 2 := td6ForbidL4Step4_card_le_two f p r
  set B := Banc ∪ Bm ∪ td6ForbidL4Step4 f p r
  have hB : B.card ≤ 8 :=
    le_trans (Finset.card_union_le _ _) (by have := Finset.card_union_le Banc Bm; omega)
  have hout : ∀ x, G.Adj z x → x ∉ B → x ∈ td6S3 f p z := by
    intro x hxadj hxB
    have hx_not_anc : ¬ (f.level x).val < 3 := by
      intro hlt; apply hxB; apply Finset.mem_union_left; apply Finset.mem_union_left
      simp only [Banc, Finset.mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨hxadj, hlt⟩
    have hne3 : (f.level x).val ≠ 3 := by have := f.adj_level_ne hxadj; omega
    have hx4 : 4 ≤ (f.level x).val := by omega
    have hx3 : f.ancAt 3 x = some z := by
      simpa [hz3] using f.adj_ancAt hxadj (by omega : (f.level z).val < (f.level x).val)
    have hx0 : f.ancAt 0 x = some r := (f.ancAt_trans (by omega) hx3).trans hr0
    have hx1 : f.ancAt 1 x = some u := (f.ancAt_trans (by omega) hx3).trans hu1
    have hx2 : f.ancAt 2 x = some v := (f.ancAt_trans (by omega) hx3).trans hv2
    have hnotm : x ∉ Bm := fun h ↦ hxB (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnotf : x ∉ td6ForbidL4Step4 f p r := fun h ↦ hxB (Finset.mem_union_right _ h)
    have hmu1_x : (td6Mu1 f p).val x = x :=
      extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td6Pick0 f p)
        (td6Pick0_spec f p) (by omega : 0 < (f.level x).val) fun r' hr' ↦ by
          have hanc' := (td6Pick0_spec f p r' x hr').2.2.1
          rw [hx0] at hanc'; injection hanc' with hEq; subst hEq
          have h1 : (td6Mu1 f p).val r = x :=
            (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hr').1
          have h3 : (td6Mu3 f p).val r = x := by
            have := td6Mu5_val_of_level_lt_three f p (by omega : (f.level r).val < 3)
            have h5 := td6Mu5_val_level0 f p hr_lvl
            rw [← this, h5, h1]
          apply hnotm; simp [Bm, h3]
    have hmu2_x : (td6Mu2 f p).val x = x :=
      (extendLevel_val_of_level_gt_ne f 1 (td6Mu1 f p) (td6Pick1 f p)
        (td6Pick1_spec f p) (by omega : 1 < (f.level x).val) fun u' hu' ↦ by
          have hanc' := (td6Pick1_spec f p u' x hu').2.2.1
          rw [hx1] at hanc'; injection hanc' with hEq; subst hEq
          have h2 : (td6Mu2 f p).val u = x :=
            (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hu').1
          have h3 : (td6Mu3 f p).val u = x := by
            have hu_l := (td6Pick1_spec f p u x hu').1
            have := td6Mu5_val_of_level_lt_three f p (by omega : (f.level u).val < 3)
            have h5 := td6Mu5_val_of_level_lt_two f p (by omega : (f.level u).val < 2)
            rw [← this, h5, h2]
          apply hnotm; simp [Bm, h3]).trans hmu1_x
    have hmu3_x : (td6Mu3 f p).val x = x :=
      (extendLevel_val_of_level_gt_ne f 2 (td6Mu2 f p) (td6Pick2 f p)
        (td6Pick2_spec f p) (by omega : 2 < (f.level x).val) fun v' hv' ↦ by
          have hanc' := (td6Pick2_spec f p v' x hv').2.2.1
          rw [hx2] at hanc'; injection hanc' with hEq; subst hEq
          have h3 : (td6Mu3 f p).val v = x :=
            (extendLevel_val_of_pick f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p) hv').1
          apply hnotm; simp [Bm, h3]).trans hmu2_x
    unfold td6S3; rw [hr0]; dsimp only
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx4, hx3, hxadj, hmu3_x, hnotf⟩
  cases hp3 : td6Pick3 f p z with
  | some x =>
    have hval : (td6Mu4 f p).val z = x :=
      (extendLevel_val_of_pick f 3 (td6Mu3 f p) (td6Pick3 f p) (td6Pick3_spec f p) hp3).1
    rw [hval]
    have hxadj := (td6Pick3_spec f p z x hp3).2.2.2.1
    have hle := rank_le_card_excluded_add_one p z B hxadj fun y hyadj hyB ↦ by
      unfold td6Pick3 at hp3; rw [if_pos ⟨hz3, hunm3⟩] at hp3
      exact minRank_le p z hp3 (hout y hyadj hyB)
    omega
  | none =>
    have hval : (td6Mu4 f p).val z = (td6Mu3 f p).val z :=
      extendLevel_val_of_level_eq_none f 3 (td6Mu3 f p) (td6Pick3 f p) (td6Pick3_spec f p) hz3 hp3
    rw [hval, hunm3]
    have hsub : G.neighborFinset z ⊆ B := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
      by_contra hxB
      have hxmem := hout x hx hxB
      unfold td6Pick3 at hp3; rw [if_pos ⟨hz3, hunm3⟩] at hp3
      rw [minRank_eq_none_iff] at hp3; rw [hp3] at hxmem
      exact Finset.notMem_empty x hxmem
    have hle := rank_self_le_card_excluded_add_one p z B hsub
    omega

/-- Helper: if `(td6Mu2 f p).val r` has level `3`, it satisfies `td6Avail12`. -/
private lemma td6Mu2_r_avail12 (f : ElimForest G 6) (p : GraphProfile G) {r : α}
    (hr : (f.level r).val = 0) (hm : 3 ≤ (f.level ((td6Mu2 f p).val r)).val) :
    td6Avail12 f p ((td6Mu2 f p).val r) := by
  have h12 : (td6Mu2 f p).val r = (td6Mu1 f p).val r :=
    extendLevel_val_of_level_lt f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) (by omega)
  rw [h12] at hm ⊢
  cases hp0 : td6Pick0 f p r with
  | none =>
    have h1 := extendLevel_val_of_level_eq_none f 0 (emptyMatching α) (td6Pick0 f p)
      (td6Pick0_spec f p) hr hp0
    change (td6Mu1 f p).val r = r at h1; rw [h1] at hm; omega
  | some y =>
    have h1 : (td6Mu1 f p).val r = y :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    rw [h1] at hm ⊢
    have hspec := td6Action_spec f p (r := r)
    unfold td6Pick0 at hp0
    cases hact : td6Action f p r <;> rw [hact] at hp0 hspec
    · cases hp0
    · injection hp0 with hEq; subst hEq; omega
    · injection hp0 with hEq; subst hEq; omega
    · injection hp0 with hEq; subst hEq
      have hwmem := minRank_mem p r hspec.2.1
      simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
      rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨hav, _⟩
      · omega
      · exact hav
    · injection hp0 with hEq; subst hEq; omega
    · injection hp0 with hEq; subst hEq
      have hwmem := minRank_mem p r hspec.2.1
      simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
      rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨hav, _⟩
      · omega
      · exact hav
    · injection hp0 with hEq; subst hEq; omega
    · injection hp0 with hEq; subst hEq
      have hwmem := minRank_mem p r hspec.2.1
      simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
      rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨hav, _⟩
      · omega
      · exact hav
    · injection hp0 with hEq; subst hEq
      have hwmem := minRank_mem p r hspec.2.1
      simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
      rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨hav, _⟩
      · omega
      · exact hav

/-- Helper: if `(td6Mu2 f p).val u` (for level-1 `u`) has level `≥ 3`, it satisfies `td6Avail12`. -/
private lemma td6Mu2_u_avail12 (f : ElimForest G 6) (p : GraphProfile G) {u : α}
    (hu : (f.level u).val = 1) (hm : 3 ≤ (f.level ((td6Mu2 f p).val u)).val) :
    td6Avail12 f p ((td6Mu2 f p).val u) := by
  cases hp1 : td6Pick1 f p u with
  | none =>
    have h2 : (td6Mu2 f p).val u = (td6Mu1 f p).val u :=
      extendLevel_val_of_level_eq_none f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hu hp1
    rw [h2] at hm ⊢
    -- μ₁ u is either u (level 1) or r (level 0), contradicting hm!
    by_cases hfix : (td6Mu1 f p).val u = u
    · rw [hfix] at hm; omega
    · have : (f.level ((td6Mu1 f p).val u)).val = 0 := by
        obtain ⟨r, hr0, hr_lvl⟩ := f.ancAt_isSome (by omega : 0 ≤ (f.level u).val)
        have hp0 : td6Pick0 f p r = some u := by
          by_contra hne
          exact hfix (extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td6Pick0 f p)
            (td6Pick0_spec f p) (by omega : 0 < (f.level u).val) fun r' hr' ↦ by
              have ha := (td6Pick0_spec f p r' u hr').2.2.1
              rw [hr0] at ha; injection ha with hEq; subst hEq; exact hne hr')
        have h1 : (td6Mu1 f p).val u = r :=
          (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).2
        rw [h1]; exact hr_lvl
      omega
  | some y =>
    have h2 : (td6Mu2 f p).val u = y :=
      (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1).1
    rw [h2]
    unfold td6Pick1 at hp1; split_ifs at hp1
    have ⟨hyinit, _⟩ := td6S1Fin_subset f p u y (minRank_mem p u hp1)
    simp only [td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hyinit
    exact hyinit.1

/-- Helper: `((td6BadVerts f p r u v).filter (fun x ↦ 4 ≤ (f.level x).val)).card ≤ 2`. -/
private lemma td6BadVerts_ge4_card_le_two (f : ElimForest G 6) (p : GraphProfile G) {r u v : α}
    (hr : (f.level r).val = 0) :
    ((td6BadVerts f p r u v).filter fun x ↦ 4 ≤ (f.level x).val).card ≤ 2 := by
  have h12 : (td6Mu2 f p).val r = (td6Mu1 f p).val r :=
    extendLevel_val_of_level_lt f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) (by omega)
  have hZ3 : ∀ x ∈ td6ZStar f p v, (f.level x).val = 3 := by
    intro x hx
    unfold td6ZStar at hx; split_ifs at hx
    · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyT := (Finset.mem_filter.mp hy).1
      simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and] at hyT
      exact (td6Anc3_spec f hyT.1).2
    · exact absurd hx (Finset.notMem_empty x)
  have hspec := td6Action_spec f p (r := r)
  -- Show the filtered set is contained in a 2-element set `{a, (td6Mu2 f p).val u}`
  suffices ∃ a : α, (td6BadVerts f p r u v).filter (fun x ↦ 4 ≤ (f.level x).val) ⊆
      {a, (td6Mu2 f p).val u} by
    rcases this with ⟨a, hsub⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  -- Pick `a` according to `td6Action f p r`
  have hcore : ∀ a : α,
      (∀ x ∈ td6ForbidL3Extra f p r, 4 ≤ (f.level x).val → x = a) →
      (4 ≤ (f.level ((td6Mu2 f p).val r)).val → (td6Mu2 f p).val r = a) →
      (td6BadVerts f p r u v).filter (fun x ↦ 4 ≤ (f.level x).val) ⊆ {a, (td6Mu2 f p).val u} := by
    intro a hF hm1 x hx
    simp only [Finset.mem_filter, td6BadVerts, Finset.mem_union] at hx
    rcases hx with ⟨((hZ | hFE) | hex1) | hex2, hx4⟩
    · have := hZ3 x hZ; omega
    · simp [hF x hFE hx4]
    · split_ifs at hex1 with h4 h3
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hex1
        rcases hex1 with rfl | rfl
        · simp [hm1 hx4]
        · have := (td6Anc3_spec f (by omega : 3 ≤ (f.level ((td6Mu2 f p).val r)).val)).2; omega
      · simp only [Finset.mem_singleton] at hex1; subst hex1; omega
      · exact absurd hex1 (Finset.notMem_empty x)
    · split_ifs at hex2 with h4 h3
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hex2
        rcases hex2 with rfl | rfl
        · simp
        · have := (td6Anc3_spec f (by omega : 3 ≤ (f.level ((td6Mu2 f p).val u)).val)).2; omega
      · simp only [Finset.mem_singleton] at hex2; subst hex2; omega
      · exact absurd hex2 (Finset.notMem_empty x)
  cases hact : td6Action f p r with
  | none =>
    refine ⟨r, hcore r (by simp [td6ForbidL3Extra, hact]) ?_⟩
    have hp0 : td6Pick0 f p r = none := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = r :=
      extendLevel_val_of_level_eq_none f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hr hp0
    rw [h12, h1]; omega
  | branch1 u' =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u' := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = u' :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    refine ⟨td6VstarVal f p u', hcore _ ?_ (by rw [h12, h1]; have := hspec.2.2.1; omega)⟩
    intro x hx hx4
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; dsimp only at hx
    cases hvs : td6Vstar f p u' with
    | none => rw [hvs] at hx; simp at hx
    | some vs =>
      rw [hvs] at hx; dsimp only at hx
      split_ifs at hx with hvs4
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp [td6VstarVal, hvs]
        · have := (td6Anc3_spec f (by omega : 3 ≤ (f.level vs).val)).2; omega
      · simp only [Finset.mem_singleton] at hx; subst hx
        simp [td6VstarVal, hvs]
  | branch2a3 u' w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u' := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = u' :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    refine ⟨w, hcore w ?_ (by rw [h12, h1]; have := hspec.2.2.1; omega)⟩
    intro x hx hx4
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx; subst hx; exact rfl
  | branch2b3 u' w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    refine ⟨w, hcore w (by simp [td6ForbidL3Extra, hact]) (by rw [h12, h1]; intro _; rfl)⟩
  | branch2a45 u' w z =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u' := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = u' :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    have hz3 : (f.level z).val = 3 := by
      rw [hspec.2.2.2.2.2.2.2.1]; exact (td6Anc3_spec f (by omega : 3 ≤ (f.level w).val)).2
    refine ⟨w, hcore w ?_ (by rw [h12, h1]; have := hspec.2.2.1; omega)⟩
    intro x hx hx4
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx
    rcases hx with rfl | rfl
    · rfl
    · omega
  | branch2b45 u' w z =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    have hz3 : (f.level z).val = 3 := by
      rw [hspec.2.2.2.2.2.2.2.1]; exact (td6Anc3_spec f (by omega : 3 ≤ (f.level w).val)).2
    refine ⟨w, hcore w ?_ (by rw [h12, h1]; intro _; rfl)⟩
    intro x hx hx4
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx; subst hx; omega
  | branch3a u' vs w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u' := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = u' :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    refine ⟨w, hcore w ?_ (by rw [h12, h1]; have := hspec.2.2.1; omega)⟩
    intro x hx hx4
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx
    rcases hx with rfl | rfl
    · have := hspec.2.2.2.1; omega
    · rfl
  | branch3b u' vs w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    refine ⟨w, hcore w ?_ (by rw [h12, h1]; intro _; rfl)⟩
    intro x hx hx4
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx; subst hx
    have := hspec.2.2.2.1; omega
  | branch4 w =>
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    refine ⟨w, hcore w (by simp [td6ForbidL3Extra, hact]) (by rw [h12, h1]; intro _; rfl)⟩

/-- Helper: `(td6BadSubtreesAll f p r u).card ≤ 2` unconditionally. -/
private lemma td6BadSubtreesAll_card_le_two (f : ElimForest G 6) (p : GraphProfile G) {r u : α}
    (hr : (f.level r).val = 0) :
    (td6BadSubtreesAll f p r u).card ≤ 2 := by
  have h12 : (td6Mu2 f p).val r = (td6Mu1 f p).val r :=
    extendLevel_val_of_level_lt f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) (by omega)
  have hspec := td6Action_spec f p (r := r)
  suffices ∃ a : α, td6BadSubtreesAll f p r u ⊆ {a, td6Anc3 f ((td6Mu2 f p).val u)} by
    rcases this with ⟨a, hsub⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hcore : ∀ a : α,
      (∀ x ∈ td6ForbidL3Extra f p r, 3 ≤ (f.level x).val → td6Anc3 f x = a) →
      (3 ≤ (f.level ((td6Mu2 f p).val r)).val → td6Anc3 f ((td6Mu2 f p).val r) = a) →
      td6BadSubtreesAll f p r u ⊆ {a, td6Anc3 f ((td6Mu2 f p).val u)} := by
    intro a hF hm1 z hz
    simp only [td6BadSubtreesAll, Finset.mem_union] at hz
    rcases hz with (hs1 | hs2) | hs3
    · split_ifs at hs1 with h3
      · simp only [Finset.mem_singleton] at hs1; subst hs1; simp [hm1 h3]
      · exact absurd hs1 (Finset.notMem_empty z)
    · split_ifs at hs2 with h3
      · simp only [Finset.mem_singleton] at hs2; subst hs2; simp
      · exact absurd hs2 (Finset.notMem_empty z)
    · rcases Finset.mem_image.mp hs3 with ⟨x, hx, rfl⟩
      simp only [Finset.mem_filter] at hx
      simp [hF x hx.1 hx.2]
  cases hact : td6Action f p r with
  | none =>
    have hp0 : td6Pick0 f p r = none := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = r :=
      extendLevel_val_of_level_eq_none f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hr hp0
    exact ⟨r, hcore r (by simp [td6ForbidL3Extra, hact]) (by rw [h12, h1]; omega)⟩
  | branch1 u' =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u' := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = u' :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    refine ⟨td6Anc3 f (td6VstarVal f p u'), hcore _ ?_ (by rw [h12, h1]; have := hspec.2.2.1; omega)⟩
    intro x hx hx3
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; dsimp only at hx
    cases hvs : td6Vstar f p u' with
    | none => rw [hvs] at hx; simp at hx
    | some vs =>
      rw [hvs] at hx; dsimp only at hx
      split_ifs at hx with hvs4
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp [td6VstarVal, hvs]
        · have h3 := (td6Anc3_spec f (by omega : 3 ≤ (f.level vs).val)).2
          simp [td6VstarVal, hvs, td6Anc3_self f h3]
      · simp only [Finset.mem_singleton] at hx; subst hx
        simp [td6VstarVal, hvs]
  | branch2a3 u' w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u' := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = u' :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    refine ⟨td6Anc3 f w, hcore _ ?_ (by rw [h12, h1]; have := hspec.2.2.1; omega)⟩
    intro x hx _; unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx; subst hx; rfl
  | branch2b3 u' w =>
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    exact ⟨td6Anc3 f w, hcore _ (by simp [td6ForbidL3Extra, hact]) (by rw [h12, h1]; intro _; rfl)⟩
  | branch2a45 u' w z =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u' := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = u' :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    have hzw : z = td6Anc3 f w := hspec.2.2.2.2.2.2.2.1
    have hz3 : (f.level z).val = 3 := by
      rw [hzw]; exact (td6Anc3_spec f (by omega : 3 ≤ (f.level w).val)).2
    refine ⟨z, hcore z ?_ (by rw [h12, h1]; have := hspec.2.2.1; omega)⟩
    intro x hx _
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx
    rcases hx with rfl | rfl
    · exact hzw.symm
    · exact td6Anc3_self f hz3
  | branch2b45 u' w z =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    have hzw : z = td6Anc3 f w := hspec.2.2.2.2.2.2.2.1
    have hz3 : (f.level z).val = 3 := by
      rw [hzw]; exact (td6Anc3_spec f (by omega : 3 ≤ (f.level w).val)).2
    refine ⟨z, hcore z ?_ (by rw [h12, h1]; intro _; exact hzw.symm)⟩
    intro x hx _
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx; subst hx
    exact td6Anc3_self f hz3
  | branch3a u' vs w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some u' := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = u' :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    have hvs3 : (f.level vs).val = 3 := hspec.2.2.2.1
    have hwvs : td6Anc3 f w = vs := hspec.2.2.2.2.2.2.2.2.2.1
    refine ⟨vs, hcore vs ?_ (by rw [h12, h1]; have := hspec.2.2.1; omega)⟩
    intro x hx _
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx
    rcases hx with rfl | rfl
    · exact td6Anc3_self f hvs3
    · exact hwvs
  | branch3b u' vs w =>
    rw [hact] at hspec
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    have hvs3 : (f.level vs).val = 3 := hspec.2.2.2.1
    have hwvs : td6Anc3 f w = vs := hspec.2.2.2.2.2.2.2.2.2.1
    refine ⟨vs, hcore vs ?_ (by rw [h12, h1]; intro _; exact hwvs)⟩
    intro x hx _
    unfold td6ForbidL3Extra at hx; rw [hact] at hx; simp at hx; subst hx
    exact td6Anc3_self f hvs3
  | branch4 w =>
    have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
    have h1 : (td6Mu1 f p).val r = w :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
    exact ⟨td6Anc3 f w, hcore _ (by simp [td6ForbidL3Extra, hact]) (by rw [h12, h1]; intro _; rfl)⟩

/-- Immunity 4: every level-2 vertex `v` has `rank ≤ 7 ≤ 9`. -/
private lemma td6Mu5_rank_level2_le_nine (f : ElimForest G 6) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val = 2) : p.rank v ((td6Mu5 f p).val v) ≤ 9 := by
  by_cases hlt5 : (td6T f v).card < 5
  · -- Degree of v is at most 2 + 4 = 6, so rank ≤ 7 ≤ 9
    set Banc := (G.neighborFinset v).filter fun y ↦ (f.level y).val < 2
    have hBanc : Banc.card ≤ 2 := by
      have := f.card_anc_neighbors_le v; simpa [Banc, hv] using this
    have hsub : G.neighborFinset v ⊆ Banc ∪ td6T f v := by
      intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy
      by_cases hlt2 : (f.level y).val < 2
      · exact Finset.mem_union_left _ (by simp [Banc, hy, hlt2])
      · apply Finset.mem_union_right
        have hne2 : (f.level y).val ≠ 2 := by have := f.adj_level_ne hy; omega
        have hy3 : 3 ≤ (f.level y).val := by omega
        have hy2 : f.ancAt 2 y = some v := by
          simpa [hv] using f.adj_ancAt hy (by omega : (f.level v).val < (f.level y).val)
        simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hy3, hy2, hy⟩
    have hdeg : G.degree v ≤ 6 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    rcases td6Mu5_isAcceptable f p v with hfix | hadj
    · rw [hfix, p.rank_self]; omega
    · exact le_trans (p.rank_le v _ hadj) (by omega)
  · -- `5 ≤ (td6T f v).card`, so there exists `x ∈ td6Top5 f p v ∩ td6S2 f p v`!
    rw [td6Mu5_val_of_level_lt_three f p (by omega)]
    obtain ⟨r, hr0, hr_lvl⟩ := f.ancAt_isSome (by omega : 0 ≤ (f.level v).val)
    obtain ⟨u, hu1, hu_lvl⟩ := f.ancAt_isSome (by omega : 1 ≤ (f.level v).val)
    have hcard5 : (td6Top5 f p v).card = 5 := td6Top5_card_eq_five_of_ge f p v (by omega)
    -- Helper: `x ∈ td6T f v` and `x ∉ td6BadVerts f p r u v` implies `(td6Mu2 f p).val x = x`
    have hunm_of_not_bad : ∀ x ∈ td6T f v, x ∉ td6BadVerts f p r u v → (td6Mu2 f p).val x = x := by
      intro x hxT hnb
      simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT
      have hx0 : f.ancAt 0 x = some r := (f.ancAt_trans (by omega) hxT.2.1).trans hr0
      have hx1 : f.ancAt 1 x = some u := (f.ancAt_trans (by omega) hxT.2.1).trans hu1
      have hmu1_x : (td6Mu1 f p).val x = x :=
        extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td6Pick0 f p)
          (td6Pick0_spec f p) (by omega : 0 < (f.level x).val) fun r' hr' ↦ by
            have ha := (td6Pick0_spec f p r' x hr').2.2.1
            rw [hx0] at ha; injection ha with hEq; subst hEq
            have h1 : (td6Mu1 f p).val r = x :=
              (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hr').1
            have h2 : (td6Mu2 f p).val r = x :=
              (extendLevel_val_of_level_lt f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p)
                (by omega : (f.level r).val < 1)).trans h1
            apply hnb
            simp only [td6BadVerts, Finset.mem_union]
            left; right
            rw [h2]; by_cases h4 : 4 ≤ (f.level x).val
            · simp [h4]
            · have h3 : (f.level x).val = 3 := by omega
              simp [h3]
      exact (extendLevel_val_of_level_gt_ne f 1 (td6Mu1 f p) (td6Pick1 f p)
        (td6Pick1_spec f p) (by omega : 1 < (f.level x).val) fun u' hu' ↦ by
          have ha := (td6Pick1_spec f p u' x hu').2.2.1
          rw [hx1] at ha; injection ha with hEq; subst hEq
          have h2 : (td6Mu2 f p).val u = x :=
            (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hu').1
          apply hnb
          simp only [td6BadVerts, Finset.mem_union]
          right
          rw [h2]; by_cases h4 : 4 ≤ (f.level x).val
          · simp [h4]
          · have h3 : (f.level x).val = 3 := by omega
            simp [h3]).trans hmu1_x
    have hex_good : ∃ x ∈ td6Top5 f p v, x ∈ td6S2 f p v := by
      by_cases hZne : (td6ZStar f p v).Nonempty
      · -- Subcase 4a: `td6ZStar f p v = td6Subtrees5 f p v` (size ≤ 2)
        have hZeq : td6ZStar f p v = td6Subtrees5 f p v := by
          unfold td6ZStar at hZne ⊢
          split_ifs with hle
          · rfl
          · rw [if_neg hle] at hZne; exact absurd hZne Finset.not_nonempty_empty
        -- Show `(td6Top5 f p v \ td6BadVerts f p r u v).Nonempty`
        have hbad_card : ((td6Top5 f p v) ∩ td6BadVerts f p r u v).card ≤ 4 := by
          have hsub : (td6Top5 f p v) ∩ td6BadVerts f p r u v ⊆
              td6ZStar f p v ∪ ((td6BadVerts f p r u v).filter fun x ↦ 4 ≤ (f.level x).val) := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hx5, hxb⟩
            by_cases h4 : 4 ≤ (f.level x).val
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxb, h4⟩)
            · apply Finset.mem_union_left
              have hxT := (Finset.mem_filter.mp hx5).1
              simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT
              have hx3 : (f.level x).val = 3 := by omega
              rw [hZeq, ← td6Anc3_self f hx3]
              exact Finset.mem_image_of_mem (td6Anc3 f) hx5
          have h1 := td6ZStar_card_le_two f p v
          have h2 := td6BadVerts_ge4_card_le_two f p (u := u) (v := v) hr_lvl
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
        have hsdiff : ((td6Top5 f p v) \ td6BadVerts f p r u v).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          have hsub : td6Top5 f p v ⊆ (td6Top5 f p v) ∩ td6BadVerts f p r u v := by
            intro x hx
            refine Finset.mem_inter.mpr ⟨hx, ?_⟩
            by_contra hnb
            have : x ∈ (td6Top5 f p v) \ td6BadVerts f p r u v := Finset.mem_sdiff.mpr ⟨hx, hnb⟩
            rw [hem] at this; exact Finset.notMem_empty x this
          have := Finset.card_le_card hsub; omega
        rcases hsdiff with ⟨x, hx⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hx5, hnb⟩
        refine ⟨x, hx5, ?_⟩
        have hxT := (Finset.mem_filter.mp hx5).1
        have hxZ : td6Anc3 f x ∈ td6ZStar f p v := by
          rw [hZeq]; exact Finset.mem_image_of_mem (td6Anc3 f) hx5
        have hnotEff : td6Anc3 f x ∉ td6BadSubtreesEff f p r u v := by
          simp only [td6BadSubtreesEff, Finset.mem_union, Finset.mem_sdiff]
          rintro ((hs1 | hs2) | hs3)
          · split_ifs at hs1 with hm13
            · simp only [Finset.mem_singleton] at hs1
              have hav := td6Mu2_r_avail12 f p hr_lvl (by omega)
              apply hav.2
              have hxT' := hxT
              simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT'
              have hanc2 : f.ancAt 2 (td6Anc3 f x) = some v := by
                have ha3 := (td6Anc3_spec f hxT'.1).1
                exact (f.ancAt_trans (by omega) ha3).symm.trans hxT'.2.1
              exact ⟨hm13, v, by rw [← hs1]; exact hanc2, by rw [← hs1]; exact hxZ⟩
            · exact Finset.notMem_empty _ hs1
          · split_ifs at hs2 with hm23
            · simp only [Finset.mem_singleton] at hs2
              have hav := td6Mu2_u_avail12 f p hu_lvl (by omega)
              apply hav.2
              have hxT' := hxT
              simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT'
              have hanc2 : f.ancAt 2 (td6Anc3 f x) = some v := by
                have ha3 := (td6Anc3_spec f hxT'.1).1
                exact (f.ancAt_trans (by omega) ha3).symm.trans hxT'.2.1
              exact ⟨hm23, v, by rw [← hs2]; exact hanc2, by rw [← hs2]; exact hxZ⟩
            · exact Finset.notMem_empty _ hs2
          · exact hs3.2 hxZ
        unfold td6S2; rw [hr0, hu1]; dsimp only
        simp only [Finset.mem_filter, if_pos hZne]
        exact ⟨hxT, hunm_of_not_bad x hxT hnb, hnb, hnotEff⟩
      · -- Subcase 4b: `td6ZStar f p v = ∅`, so `3 ≤ (td6Subtrees5 f p v).card`!
        have hZemp : td6ZStar f p v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZne
        have hsub3 : 3 ≤ (td6Subtrees5 f p v).card := by
          by_contra hle2
          have hZeq : td6ZStar f p v = td6Subtrees5 f p v := by
            unfold td6ZStar; rw [if_pos (by omega)]
          have hne5 : (td6Top5 f p v).Nonempty := Finset.card_pos.mp (by omega)
          rcases hne5 with ⟨x, hx5⟩
          have : td6Anc3 f x ∈ td6ZStar f p v := by
            rw [hZeq]; exact Finset.mem_image_of_mem (td6Anc3 f) hx5
          rw [hZemp] at this; exact Finset.notMem_empty _ this
        have hbad2 := td6BadSubtreesAll_card_le_two f p (u := u) hr_lvl
        have hsdiff : ((td6Subtrees5 f p v) \ td6BadSubtreesAll f p r u).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          have hsub : td6Subtrees5 f p v ⊆ td6BadSubtreesAll f p r u := by
            intro z hz; by_contra hnb
            have : z ∈ (td6Subtrees5 f p v) \ td6BadSubtreesAll f p r u := Finset.mem_sdiff.mpr ⟨hz, hnb⟩
            rw [hem] at this; exact Finset.notMem_empty z this
          have := Finset.card_le_card hsub; omega
        rcases hsdiff with ⟨z, hz⟩
        rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzNotBad⟩
        rcases Finset.mem_image.mp hzS with ⟨x, hx5, hzx⟩
        refine ⟨x, hx5, ?_⟩
        have hxT := (Finset.mem_filter.mp hx5).1
        have hxT' := hxT
        simp only [td6T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT'
        have hnb : x ∉ td6BadVerts f p r u v := by
          simp only [td6BadVerts, hZemp, Finset.empty_union, Finset.mem_union]
          rintro ((hFE | hex1) | hex2)
          · apply hzNotBad; rw [← hzx]
            simp only [td6BadSubtreesAll, Finset.mem_union]
            right
            exact Finset.mem_image_of_mem (td6Anc3 f) (Finset.mem_filter.mpr ⟨hFE, hxT'.1⟩)
          · apply hzNotBad; rw [← hzx]
            simp only [td6BadSubtreesAll, Finset.mem_union]
            left; left
            split_ifs at hex1 with h4 h3
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hex1
              rcases hex1 with rfl | rfl
              · simp [show 3 ≤ (f.level ((td6Mu2 f p).val r)).val by omega]
              · have h3m := (td6Anc3_spec f (by omega : 3 ≤ (f.level ((td6Mu2 f p).val r)).val)).2
                simp [show 3 ≤ (f.level ((td6Mu2 f p).val r)).val by omega, td6Anc3_self f h3m]
            · simp only [Finset.mem_singleton] at hex1; subst hex1
              simp [show 3 ≤ (f.level ((td6Mu2 f p).val r)).val by omega]
            · exact absurd hex1 (Finset.notMem_empty x)
          · apply hzNotBad; rw [← hzx]
            simp only [td6BadSubtreesAll, Finset.mem_union]
            left; right
            split_ifs at hex2 with h4 h3
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hex2
              rcases hex2 with rfl | rfl
              · simp [show 3 ≤ (f.level ((td6Mu2 f p).val u)).val by omega]
              · have h3m := (td6Anc3_spec f (by omega : 3 ≤ (f.level ((td6Mu2 f p).val u)).val)).2
                simp [show 3 ≤ (f.level ((td6Mu2 f p).val u)).val by omega, td6Anc3_self f h3m]
            · simp only [Finset.mem_singleton] at hex2; subst hex2
              simp [show 3 ≤ (f.level ((td6Mu2 f p).val u)).val by omega]
            · exact absurd hex2 (Finset.notMem_empty x)
        unfold td6S2; rw [hr0, hu1]; dsimp only
        simp only [Finset.mem_filter, if_neg hZne]
        exact ⟨hxT, hunm_of_not_bad x hxT hnb, hnb, by rwa [hzx]⟩
    rcases hex_good with ⟨x, hx5, hxS2⟩
    obtain ⟨y, hy⟩ := minRank_isSome p v ⟨x, hxS2⟩
    have hp2 : td6Pick2 f p v = some y := by unfold td6Pick2; simp [hv, hy]
    have hval : (td6Mu3 f p).val v = y :=
      (extendLevel_val_of_pick f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p) hp2).1
    rw [hval]
    have hle1 : p.rank v y ≤ p.rank v x := minRank_le p v hy hxS2
    have hle2 : p.rank v x ≤ 7 := td6Top5_rank_le_seven f p hv hx5
    omega

/-! ### Reusable structural helpers for Step 2–4 matching outcomes -/

/-- If `x` has level `≥ 1` with `ancAt 0 x = r` and `td6Pick0 r ≠ some x`, then `μ₁ x = x`. -/
private lemma td6Mu1_fix_of_pick0_ne (f : ElimForest G 6) (p : GraphProfile G) {r x : α}
    (hx : 0 < (f.level x).val) (hx0 : f.ancAt 0 x = some r) (hne : td6Pick0 f p r ≠ some x) :
    (td6Mu1 f p).val x = x :=
  extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hx
    fun r' hr' ↦ by
      have ha := (td6Pick0_spec f p r' x hr').2.2.1
      rw [hx0] at ha; injection ha with hEq; subst hEq; exact hne hr'

/-- If `x` has level `≥ 2` with `ancAt 1 x = u`, `μ₁ x = x`, and `td6Pick1 u ≠ some x`, then `μ₂ x = x`. -/
private lemma td6Mu2_fix_of_pick1_ne (f : ElimForest G 6) (p : GraphProfile G) {u x : α}
    (hx : 1 < (f.level x).val) (hx1 : f.ancAt 1 x = some u) (h1 : (td6Mu1 f p).val x = x)
    (hne : td6Pick1 f p u ≠ some x) : (td6Mu2 f p).val x = x :=
  (extendLevel_val_of_level_gt_ne f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hx
    fun u' hu' ↦ by
      have ha := (td6Pick1_spec f p u' x hu').2.2.1
      rw [hx1] at ha; injection ha with hEq; subst hEq; exact hne hu').trans h1

/-- If `x` has level `≥ 3` with `ancAt 0 x = r`, `ancAt 1 x = u`, `ancAt 2 x = v`, `μ₂ x = x`,
and `x` is blocked from `td6S2 f p v` (either in `td6BadVerts` or its `td6Anc3` in the active
bad-subtree set), then `μ₃ x = x`. -/
private lemma td6Mu3_fix_of_not_S2 (f : ElimForest G 6) (p : GraphProfile G) {r u v x : α}
    (hx3 : 3 ≤ (f.level x).val) (hx0 : f.ancAt 0 x = some r) (hx1 : f.ancAt 1 x = some u)
    (hx2 : f.ancAt 2 x = some v) (h2 : (td6Mu2 f p).val x = x)
    (hbad : x ∈ td6BadVerts f p r u v ∨
      ((td6ZStar f p v).Nonempty ∧ td6Anc3 f x ∈ td6BadSubtreesEff f p r u v) ∨
      (¬ (td6ZStar f p v).Nonempty ∧ td6Anc3 f x ∈ td6BadSubtreesAll f p r u)) :
    (td6Mu3 f p).val x = x := by
  have hv0 : f.ancAt 0 v = some r := (f.ancAt_trans (by omega) hx2).symm.trans hx0
  have hv1 : f.ancAt 1 v = some u := (f.ancAt_trans (by omega) hx2).symm.trans hx1
  refine (extendLevel_val_of_level_gt_ne f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p)
    (by omega : 2 < (f.level x).val) fun v' hv' ↦ ?_).trans h2
  have ha := (td6Pick2_spec f p v' x hv').2.2.1
  rw [hx2] at ha; injection ha with hEq; subst hEq
  unfold td6Pick2 at hv'; split_ifs at hv'
  have hxS2 := minRank_mem p v hv'
  unfold td6S2 at hxS2; rw [hv0, hv1] at hxS2; dsimp only at hxS2
  simp only [Finset.mem_filter] at hxS2
  rcases hbad with hbv | ⟨hZ, hEff⟩ | ⟨hZ, hAll⟩
  · exact hxS2.2.2.1 hbv
  · have := hxS2.2.2.2; rw [if_pos hZ] at this; exact this hEff
  · have := hxS2.2.2.2; rw [if_neg hZ] at this; exact this hAll

/-- If `z` has level `3` with `z ∈ td6ForbidL3Extra f p r` (or `z = (td6Mu2 f p).val r` / `u`)
and `td6Avail12 f p z`, then `z` is in the active bad-subtree set for `v = ancAt 2 z`. -/
private lemma td6Anc3_in_badSubtrees_of_forbidL3Extra (f : ElimForest G 6) (p : GraphProfile G)
    {r u v z : α} (hz3 : (f.level z).val = 3) (hz2 : f.ancAt 2 z = some v)
    (hav : td6Avail12 f p z) (hfe : z ∈ td6ForbidL3Extra f p r) :
    ((td6ZStar f p v).Nonempty ∧ z ∈ td6BadSubtreesEff f p r u v) ∨
    (¬ (td6ZStar f p v).Nonempty ∧ z ∈ td6BadSubtreesAll f p r u) := by
  have hz_notZ : z ∉ td6ZStar f p v := fun hZ ↦ hav.2 ⟨hz3, v, hz2, hZ⟩
  have hmem_img : z ∈ ((td6ForbidL3Extra f p r).filter fun x ↦ 3 ≤ (f.level x).val).image (td6Anc3 f) := by
    rw [← td6Anc3_self f hz3]
    exact Finset.mem_image_of_mem (td6Anc3 f) (Finset.mem_filter.mpr ⟨hfe, by omega⟩)
  by_cases hZ : (td6ZStar f p v).Nonempty
  · left; refine ⟨hZ, ?_⟩
    simp only [td6BadSubtreesEff, Finset.mem_union, Finset.mem_sdiff]
    right; exact ⟨hmem_img, hz_notZ⟩
  · right; refine ⟨hZ, ?_⟩
    simp only [td6BadSubtreesAll, Finset.mem_union]
    right; exact hmem_img

/-- If `y` has level `4` with `ancAt 0 y = r`, `ancAt 3 y = z`, `μ₃ y = y`, and either
`y ∈ td6ForbidL4Step4 f p r` or `μ₃ z ≠ z`, then `μ₄ y = y`. -/
private lemma td6Mu4_fix_of_forbid_or_z_matched (f : ElimForest G 6) (p : GraphProfile G)
    {r z y : α} (hy4 : (f.level y).val = 4) (hy0 : f.ancAt 0 y = some r)
    (hy3 : f.ancAt 3 y = some z) (h3 : (td6Mu3 f p).val y = y)
    (hblock : y ∈ td6ForbidL4Step4 f p r ∨ (td6Mu3 f p).val z ≠ z) :
    (td6Mu4 f p).val y = y := by
  have hz0 : f.ancAt 0 z = some r := (f.ancAt_trans (by omega) hy3).symm.trans hy0
  refine (extendLevel_val_of_level_gt_ne f 3 (td6Mu3 f p) (td6Pick3 f p) (td6Pick3_spec f p)
    (by omega : 3 < (f.level y).val) fun z' hz' ↦ ?_).trans h3
  have ha := (td6Pick3_spec f p z' y hz').2.2.1
  rw [hy3] at ha; injection ha with hEq; subst hEq
  rcases hblock with hforb | hzmatched
  · unfold td6Pick3 at hz'; split_ifs at hz'
    have hyS3 := minRank_mem p z hz'
    unfold td6S3 at hyS3; rw [hz0] at hyS3; dsimp only at hyS3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyS3
    exact hyS3.2.2.2.2 hforb
  · exact hzmatched (td6Pick3_spec f p z y hz').2.2.2.2.1

/-- Value of `(td6Mu5 f p).val u` when `u` (level 1, `ancAt 0 u = r`) is in one of the three
custom-rematch branches (`branch2b3`, `branch2b45`, `branch3b`). -/
private lemma td6Mu5_u_eq_custom_branch2b3 (f : ElimForest G 6) (p : GraphProfile G) {r u w : α}
    (hu1 : (f.level u).val = 1) (hu0 : f.ancAt 0 u = some r)
    (hact : td6Action f p r = .branch2b3 u w) :
    (td6Mu5 f p).val u = (minRank p u (td6S1Su f p u w)).getD u := by
  have hspec := td6Action_spec f p (r := r); rw [hact] at hspec
  have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
  have hmu1_u : (td6Mu1 f p).val u = u := td6Mu1_fix_of_pick0_ne f p (by omega) hu0 (by
    rw [hp0]; intro h; injection h with hEq; subst hEq; omega)
  have hfin : td6S1Fin f p u = td6S1Su f p u w := by
    unfold td6S1Fin; rw [hu0]; dsimp only; rw [hact]; dsimp only; rw [if_pos rfl]
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx
    simp only [td6S1Su, Finset.mem_filter, Finset.mem_erase, td6S1Init, td6Avail12,
      Finset.mem_univ, true_and] at hx
    have hx0 : f.ancAt 0 x = some r := (f.ancAt_trans (by omega) hx.1.2.2.1).trans hu0
    exact td6Mu1_fix_of_pick0_ne f p (by omega) hx0 (by
      rw [hp0]; intro h; injection h with hEq; exact hx.1.1 hEq.symm)
  rw [td6Mu5_val_of_level_lt_two f p (by omega)]
  cases hm : minRank p u (td6S1Su f p u w) with
  | none =>
    have hp1 : td6Pick1 f p u = none := by unfold td6Pick1; simp [hu1, hmu1_u, hfin, hm]
    exact (extendLevel_val_of_level_eq_none f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p)
      hu1 hp1).trans hmu1_u
  | some v2 =>
    have hp1 : td6Pick1 f p u = some v2 := by unfold td6Pick1; simp [hu1, hmu1_u, hfin, hm]
    exact (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1).1

private lemma td6Mu5_u_eq_custom_branch2b45 (f : ElimForest G 6) (p : GraphProfile G) {r u w z : α}
    (hu1 : (f.level u).val = 1) (hu0 : f.ancAt 0 u = some r)
    (hact : td6Action f p r = .branch2b45 u w z) :
    (td6Mu5 f p).val u = (minRank p u (td6S1Drop2 f p u w z)).getD u := by
  have hspec := td6Action_spec f p (r := r); rw [hact] at hspec
  have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
  have hmu1_u : (td6Mu1 f p).val u = u := td6Mu1_fix_of_pick0_ne f p (by omega) hu0 (by
    rw [hp0]; intro h; injection h with hEq; subst hEq; omega)
  have hfin : td6S1Fin f p u = td6S1Drop2 f p u w z := by
    unfold td6S1Fin; rw [hu0]; dsimp only; rw [hact]; dsimp only; rw [if_pos rfl]
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx
    simp only [td6S1Drop2, Finset.mem_erase, td6S1Init, td6Avail12, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    have hx0 : f.ancAt 0 x = some r := (f.ancAt_trans (by omega) hx.2.2.2.1).trans hu0
    exact td6Mu1_fix_of_pick0_ne f p (by omega) hx0 (by
      rw [hp0]; intro h; injection h with hEq; exact hx.2.1 hEq.symm)
  rw [td6Mu5_val_of_level_lt_two f p (by omega)]
  cases hm : minRank p u (td6S1Drop2 f p u w z) with
  | none =>
    have hp1 : td6Pick1 f p u = none := by unfold td6Pick1; simp [hu1, hmu1_u, hfin, hm]
    exact (extendLevel_val_of_level_eq_none f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p)
      hu1 hp1).trans hmu1_u
  | some v2 =>
    have hp1 : td6Pick1 f p u = some v2 := by unfold td6Pick1; simp [hu1, hmu1_u, hfin, hm]
    exact (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1).1

private lemma td6Mu5_u_eq_custom_branch3b (f : ElimForest G 6) (p : GraphProfile G) {r u vs w : α}
    (hu1 : (f.level u).val = 1) (hu0 : f.ancAt 0 u = some r)
    (hact : td6Action f p r = .branch3b u vs w) :
    (td6Mu5 f p).val u = (minRank p u (td6S1Drop2 f p u vs w)).getD u := by
  have hspec := td6Action_spec f p (r := r); rw [hact] at hspec
  have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
  have hmu1_u : (td6Mu1 f p).val u = u := td6Mu1_fix_of_pick0_ne f p (by omega) hu0 (by
    rw [hp0]; intro h; injection h with hEq; subst hEq; omega)
  have hfin : td6S1Fin f p u = td6S1Drop2 f p u vs w := by
    unfold td6S1Fin; rw [hu0]; dsimp only; rw [hact]; dsimp only; rw [if_pos rfl]
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx
    simp only [td6S1Drop2, Finset.mem_erase, td6S1Init, td6Avail12, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    have hx0 : f.ancAt 0 x = some r := (f.ancAt_trans (by omega) hx.2.2.2.1).trans hu0
    exact td6Mu1_fix_of_pick0_ne f p (by omega) hx0 (by
      rw [hp0]; intro h; injection h with hEq; exact hx.1 hEq.symm)
  rw [td6Mu5_val_of_level_lt_two f p (by omega)]
  cases hm : minRank p u (td6S1Drop2 f p u vs w) with
  | none =>
    have hp1 : td6Pick1 f p u = none := by unfold td6Pick1; simp [hu1, hmu1_u, hfin, hm]
    exact (extendLevel_val_of_level_eq_none f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p)
      hu1 hp1).trans hmu1_u
  | some v2 =>
    have hp1 : td6Pick1 f p u = some v2 := by unfold td6Pick1; simp [hu1, hmu1_u, hfin, hm]
    exact (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1).1

/-- When `u` (level 1, `ancAt 0 u = r`) is unmatched in `μ₁` and NOT in a custom-rematch branch
for `u`, and `vstar u = some vs` is unmatched in `μ₁`, then `μ₅ u = vs` and `μ₅ vs = u`! -/
private lemma td6Mu5_u_eq_vstar_default (f : ElimForest G 6) (p : GraphProfile G) {r u vs : α}
    (hu1 : (f.level u).val = 1) (hu0 : f.ancAt 0 u = some r)
    (hmu1_u : (td6Mu1 f p).val u = u) (hvs : td6Vstar f p u = some vs)
    (hmu1_vs : (td6Mu1 f p).val vs = vs)
    (hnot2b3 : ∀ w, td6Action f p r ≠ .branch2b3 u w)
    (hnot2b45 : ∀ w z, td6Action f p r ≠ .branch2b45 u w z)
    (hnot3b : ∀ vs' w, td6Action f p r ≠ .branch3b u vs' w) :
    (td6Mu5 f p).val u = vs ∧ (td6Mu5 f p).val vs = u := by
  have hvs_mem : vs ∈ td6S1Fin f p u := by
    have hvs_init : vs ∈ td6S1Init f p u := minRank_mem p u hvs
    unfold td6S1Fin; rw [hu0]; dsimp only
    cases hact : td6Action f p r <;> dsimp only
    all_goals try exact Finset.mem_filter.mpr ⟨hvs_init, hmu1_vs⟩
    · rename_i u' w
      rw [if_neg (fun h ↦ hnot2b3 w (by rw [hact, h]))]
      exact Finset.mem_filter.mpr ⟨hvs_init, hmu1_vs⟩
    · rename_i u' w z
      rw [if_neg (fun h ↦ hnot2b45 w z (by rw [hact, h]))]
      exact Finset.mem_filter.mpr ⟨hvs_init, hmu1_vs⟩
    · rename_i u' vs' w
      rw [if_neg (fun h ↦ hnot3b vs' w (by rw [hact, h]))]
      exact Finset.mem_filter.mpr ⟨hvs_init, hmu1_vs⟩
  have hsub : td6S1Fin f p u ⊆ td6S1Init f p u := fun x hx ↦ (td6S1Fin_subset f p u x hx).1
  have hT : ∀ x ∈ td6S1Init f p u, G.Adj u x := fun x hx ↦ by
    simp only [td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.2.2
  have hp1 : td6Pick1 f p u = some vs := by
    unfold td6Pick1; rw [if_pos ⟨hu1, hmu1_u⟩]
    exact minRank_eq_of_subset p u hsub hT hvs hvs_mem
  have h2 := extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1
  have h2u : (td6Mu2 f p).val u = vs := h2.1
  have h2vs : (td6Mu2 f p).val vs = u := h2.2
  have hvs3 := (td6Vstar_mem f p hvs).1.1
  have h2vs_ne : (td6Mu2 f p).val vs ≠ vs := by rw [h2vs]; intro h; rw [h] at hu1; omega
  exact ⟨(td6Mu5_val_of_level_lt_two f p (by omega)).trans h2u,
    (td6Mu_persist_2_to_5 f p h2vs_ne).trans h2vs⟩

/-! ### Pair `(0, 1)`: `{r, u}` never 1-blocks `td6Mu5` -/

private lemma td6Mu5_no_block_01 (f : ElimForest G 6) (p : GraphProfile G) {r u : α}
    (hr : (f.level r).val = 0) (hu : (f.level u).val = 1)
    (hblk : IsKBlockingPair G p.rank 9 (td6Mu5 f p) r u) : False := by
  have hab : G.Adj r u := hblk.1
  have hu0 : f.ancAt 0 u = some r := by simpa [hr] using f.adj_ancAt hab (by omega)
  by_cases hcand : u ∈ td6CandR f p r
  · have hle := td6Mu5_rank_r_le_cand f p hr hcand
    have := hblk.2.2.1; omega
  · have hnotlt : ¬ p.rank u r < p.rank u (td6VstarVal f p u) := by
      intro hlt; apply hcand
      simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu0, hab, Or.inl ⟨hu, hlt⟩⟩
    have hp0_ne_u : td6Pick0 f p r ≠ some u := by
      intro hp0
      have h1 : (td6Mu1 f p).val r = u :=
        (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
      exact hblk.2.1 ((td6Mu5_val_level0 f p hr).trans h1)
    have hmu1_u : (td6Mu1 f p).val u = u := td6Mu1_fix_of_pick0_ne f p (by omega) hu0 hp0_ne_u
    have hspec := td6Action_spec f p (r := r)
    -- Handle the three custom-rematch branches for u directly from their negated fallback conditions!
    by_cases h2b3 : ∃ w, td6Action f p r = .branch2b3 u w
    · rcases h2b3 with ⟨w, hact⟩; rw [hact] at hspec
      have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
      have hmu5_r : (td6Mu5 f p).val r = w :=
        (td6Mu5_val_level0 f p hr).trans
          (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
      have hmu5_u := td6Mu5_u_eq_custom_branch2b3 f p hu hu0 hact
      have hnofb := hspec.2.2.2.2.2.2.2
      have h1 := hblk.2.2.1; have h2 := hblk.2.2.2
      rw [hmu5_r] at h1; rw [hmu5_u] at h2
      exact hnofb ⟨hab, by omega, by omega⟩
    by_cases h2b45 : ∃ w z, td6Action f p r = .branch2b45 u w z
    · rcases h2b45 with ⟨w, z, hact⟩; rw [hact] at hspec
      have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
      have hmu5_r : (td6Mu5 f p).val r = w :=
        (td6Mu5_val_level0 f p hr).trans
          (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
      have hmu5_u := td6Mu5_u_eq_custom_branch2b45 f p hu hu0 hact
      have hnofb := hspec.2.2.2.2.2.2.2.2
      have h1 := hblk.2.2.1; have h2 := hblk.2.2.2
      rw [hmu5_r] at h1; rw [hmu5_u] at h2
      exact hnofb ⟨hab, by omega, by omega⟩
    by_cases h3b : ∃ vs w, td6Action f p r = .branch3b u vs w
    · rcases h3b with ⟨vs, w, hact⟩; rw [hact] at hspec
      have hp0 : td6Pick0 f p r = some w := by unfold td6Pick0; rw [hact]
      have hmu5_r : (td6Mu5 f p).val r = w :=
        (td6Mu5_val_level0 f p hr).trans
          (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1
      have hmu5_u := td6Mu5_u_eq_custom_branch3b f p hu hu0 hact
      have hnofb := hspec.2.2.2.2.2.2.2.2.2.2
      have h1 := hblk.2.2.1; have h2 := hblk.2.2.2
      rw [hmu5_r] at h1; rw [hmu5_u] at h2
      exact hnofb ⟨hab, by omega, by omega⟩
    -- Otherwise, `vstar u` must be `some vs` (since `u ∉ Cand(r)`), and `μ₁ vs = vs`, so `μ₅ u = vs`!
    cases hvs : td6Vstar f p u with
    | none =>
      have : td6VstarVal f p u = u := by simp [td6VstarVal, hvs]
      rw [this] at hnotlt; have := p.rank_lt_self hab.symm; omega
    | some vs =>
      have hvval : td6VstarVal f p u = vs := by simp [td6VstarVal, hvs]
      rw [hvval] at hnotlt
      have ⟨⟨hvs3, _⟩, hvs1, _⟩ := td6Vstar_mem f p hvs
      have hvs0 : f.ancAt 0 vs = some r := (f.ancAt_trans (by omega) hvs1).trans hu0
      have hp0_ne_vs : td6Pick0 f p r ≠ some vs := by
        intro hp0
        unfold td6Pick0 at hp0
        cases hact : td6Action f p r <;> rw [hact] at hp0 hspec
        · cases hp0
        · injection hp0 with hEq; subst hEq; have := hspec.2.2.1; omega
        · injection hp0 with hEq; subst hEq; have := hspec.2.2.1; omega
        · rename_i u' w'; injection hp0 with hEq; rw [hEq] at hspec hact
          have hu'1 := hspec.2.2.2.2.1
          rw [hvs1] at hu'1; injection hu'1 with huEq; rw [← huEq] at hact
          exact h2b3 ⟨vs, hact⟩
        · injection hp0 with hEq; subst hEq; have := hspec.2.2.1; omega
        · rename_i u' w' z'; injection hp0 with hEq; rw [hEq] at hspec hact
          have hu'1 := hspec.2.2.2.2.1
          rw [hvs1] at hu'1; injection hu'1 with huEq; rw [← huEq] at hact
          exact h2b45 ⟨vs, z', hact⟩
        · injection hp0 with hEq; subst hEq; have := hspec.2.2.1; omega
        · rename_i u' vs' w'; injection hp0 with hEq; rw [hEq] at hspec hact
          have hu'1 := hspec.2.2.2.2.2.1
          rw [hvs1] at hu'1; injection hu'1 with huEq; rw [← huEq] at hspec
          have hvs' := hspec.2.2.2.2.2.2.2.1
          rw [hvs] at hvs'; injection hvs' with hEq'; exact hspec.2.2.2.2.2.2.2.2.1 hEq'
        · rename_i w'; injection hp0 with hEq; rw [hEq] at hspec
          exact (hspec.2.2.2.2 u hvs1 vs hvs).1 rfl
      have hmu1_vs : (td6Mu1 f p).val vs = vs := td6Mu1_fix_of_pick0_ne f p (by omega) hvs0 hp0_ne_vs
      have hmu5_u := (td6Mu5_u_eq_vstar_default f p hu hu0 hmu1_u hvs hmu1_vs
        (fun w h ↦ h2b3 ⟨w, h⟩) (fun w z h ↦ h2b45 ⟨w, z, h⟩) (fun vs' w h ↦ h3b ⟨vs', w, h⟩)).1
      have := hblk.2.2.2; rw [hmu5_u] at this; omega

/-! ### Pair `(3, 4)`: `{z, y}` with `z` matched in `μ₃` and `y` matched in `μ₄` never 1-blocks -/

private lemma td6Mu5_no_block_34 (f : ElimForest G 6) (p : GraphProfile G) {z y : α}
    (hz3 : (f.level z).val = 3) (hy4 : (f.level y).val = 4)
    (hzm3 : (td6Mu3 f p).val z ≠ z) (hym4 : (td6Mu4 f p).val y ≠ y)
    (hblk : IsKBlockingPair G p.rank 9 (td6Mu5 f p) z y) : False := by
  have hab : G.Adj z y := hblk.1
  have hy3 : f.ancAt 3 y = some z := by simpa [hz3] using f.adj_ancAt hab (by omega)
  have hyanc3 : td6Anc3 f y = z := td6Anc3_eq_of_ancAt f hy3
  obtain ⟨r, hz0, hr_lvl⟩ := f.ancAt_isSome (by omega : 0 ≤ (f.level z).val)
  obtain ⟨u, hz1, hu_lvl⟩ := f.ancAt_isSome (by omega : 1 ≤ (f.level z).val)
  obtain ⟨v, hz2, hv_lvl⟩ := f.ancAt_isSome (by omega : 2 ≤ (f.level z).val)
  have hy0 : f.ancAt 0 y = some r := (f.ancAt_trans (by omega) hy3).trans hz0
  have hy1 : f.ancAt 1 y = some u := (f.ancAt_trans (by omega) hy3).trans hz1
  have hy2 : f.ancAt 2 y = some v := (f.ancAt_trans (by omega) hy3).trans hz2
  have hv0 : f.ancAt 0 v = some r := (f.ancAt_trans (by omega) hz2).symm.trans hz0
  have hv1 : f.ancAt 1 v = some u := (f.ancAt_trans (by omega) hz2).symm.trans hz1
  have hu0 : f.ancAt 0 u = some r := (f.ancAt_trans (by omega) hz1).symm.trans hz0
  -- Since z is already matched in μ₃, y cannot be matched to z in Step 4, so y was already matched in μ₃!
  have hym3 : (td6Mu3 f p).val y ≠ y := by
    intro h3y
    exact hym4 (td6Mu4_fix_of_forbid_or_z_matched f p hy4 hy0 hy3 h3y (Or.inr hzm3))
  -- Furthermore, neither z nor y could be picked by v in Step 3 while the other was matched in μ₂!
  have hnot_pick2_z : td6Pick2 f p v ≠ some z := by
    intro hp2z
    -- If v picked z, then μ₂ z = z and μ₂ y ≠ y (since v can't pick both z and y!)
    have hmu2_y_ne : (td6Mu2 f p).val y ≠ y := by
      intro h2y
      have h3y : (td6Mu3 f p).val y = y :=
        (extendLevel_val_of_level_gt_ne f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p)
          (by omega : 2 < (f.level y).val) fun v' hv' ↦ by
            have ha := (td6Pick2_spec f p v' y hv').2.2.1
            rw [hy2] at ha; injection ha with hEq; subst hEq
            rw [hp2z] at hv'; injection hv' with hEq'; subst hEq'; omega).trans h2y
      exact hym3 h3y
    -- So y = (td6Mu2 f p).val r or y = (td6Mu2 f p).val u! Either way z = td6Anc3 f y ∈ td6BadVerts!
    have hz_bad : z ∈ td6BadVerts f p r u v := by
      by_cases h1y : (td6Mu1 f p).val y = y
      · have hp1y : td6Pick1 f p u = some y := by
          by_contra hne; exact hmu2_y_ne (td6Mu2_fix_of_pick1_ne f p (by omega) hy1 h1y hne)
        have hm2u : (td6Mu2 f p).val u = y :=
          (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1y).1
        simp only [td6BadVerts, Finset.mem_union]; right
        rw [hm2u]; simp [hy4, hyanc3]
      · have hp0y : td6Pick0 f p r = some y := by
          by_contra hne; exact h1y (td6Mu1_fix_of_pick0_ne f p (by omega) hy0 hne)
        have hm2r : (td6Mu2 f p).val r = y :=
          (extendLevel_val_of_level_lt f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p)
            (by omega : (f.level r).val < 1)).trans
            (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0y).1
        simp only [td6BadVerts, Finset.mem_union]; left; right
        rw [hm2r]; simp [hy4, hyanc3]
    have hmu2_z : (td6Mu2 f p).val z = z := (td6Pick2_spec f p v z hp2z).2.2.2.2.2
    exact hzm3 (td6Mu3_fix_of_not_S2 f p (by omega) hz0 hz1 hz2 hmu2_z (Or.inl hz_bad))
  have hnot_pick2_y : td6Pick2 f p v ≠ some y := by
    intro hp2y
    have hmu2_z_ne : (td6Mu2 f p).val z ≠ z := by
      intro h2z
      have h3z : (td6Mu3 f p).val z = z :=
        (extendLevel_val_of_level_gt_ne f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p)
          (by omega : 2 < (f.level z).val) fun v' hv' ↦ by
            have ha := (td6Pick2_spec f p v' z hv').2.2.1
            rw [hz2] at ha; injection ha with hEq; subst hEq
            rw [hp2y] at hv'; injection hv' with hEq'; subst hEq'; omega).trans h2z
      exact hzm3 h3z
    -- z is matched in μ₂ (to r or u), so z ∈ badSubtreesEff AND z ∈ badSubtreesAll!
    have hz_in_both : z ∈ td6BadSubtreesEff f p r u v ∧ z ∈ td6BadSubtreesAll f p r u := by
      by_cases h1z : (td6Mu1 f p).val z = z
      · have hp1z : td6Pick1 f p u = some z := by
          by_contra hne; exact hmu2_z_ne (td6Mu2_fix_of_pick1_ne f p (by omega) hz1 h1z hne)
        have hm2u : (td6Mu2 f p).val u = z :=
          (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1z).1
        constructor
        · simp only [td6BadSubtreesEff, Finset.mem_union]; left; right; rw [hm2u]; simp [hz3]
        · simp only [td6BadSubtreesAll, Finset.mem_union]; left; right
          rw [hm2u]; simp [show 3 ≤ (f.level z).val by omega, td6Anc3_self f hz3]
      · have hp0z : td6Pick0 f p r = some z := by
          by_contra hne; exact h1z (td6Mu1_fix_of_pick0_ne f p (by omega) hz0 hne)
        have hm2r : (td6Mu2 f p).val r = z :=
          (extendLevel_val_of_level_lt f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p)
            (by omega : (f.level r).val < 1)).trans
            (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0z).1
        constructor
        · simp only [td6BadSubtreesEff, Finset.mem_union]; left; left; rw [hm2r]; simp [hz3]
        · simp only [td6BadSubtreesAll, Finset.mem_union]; left; left
          rw [hm2r]; simp [show 3 ≤ (f.level z).val by omega, td6Anc3_self f hz3]
    have hmu2_y : (td6Mu2 f p).val y = y := (td6Pick2_spec f p v y hp2y).2.2.2.2.2
    have hbad : y ∈ td6BadVerts f p r u v ∨
        ((td6ZStar f p v).Nonempty ∧ td6Anc3 f y ∈ td6BadSubtreesEff f p r u v) ∨
        (¬ (td6ZStar f p v).Nonempty ∧ td6Anc3 f y ∈ td6BadSubtreesAll f p r u) := by
      by_cases hZ : (td6ZStar f p v).Nonempty
      · right; left; exact ⟨hZ, by rw [hyanc3]; exact hz_in_both.1⟩
      · right; right; exact ⟨hZ, by rw [hyanc3]; exact hz_in_both.2⟩
    exact hym3 (td6Mu3_fix_of_not_S2 f p (by omega) hy0 hy1 hy2 hmu2_y hbad)
  -- Therefore BOTH z and y were already matched in μ₂!
  have hzm2 : (td6Mu2 f p).val z ≠ z := by
    intro h2z
    exact hzm3 ((extendLevel_val_of_level_gt_ne f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p)
      (by omega : 2 < (f.level z).val) fun v' hv' ↦ by
        have ha := (td6Pick2_spec f p v' z hv').2.2.1
        rw [hz2] at ha; injection ha with hEq; subst hEq; exact hnot_pick2_z hv').trans h2z)
  have hym2 : (td6Mu2 f p).val y ≠ y := by
    intro h2y
    exact hym3 ((extendLevel_val_of_level_gt_ne f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p)
      (by omega : 2 < (f.level y).val) fun v' hv' ↦ by
        have ha := (td6Pick2_spec f p v' y hv').2.2.1
        rw [hy2] at ha; injection ha with hEq; subst hEq; exact hnot_pick2_y hv').trans h2y)
  -- One of {z, y} was picked by r (td6Pick0 r), and the other by u (td6Pick1 u)!
  have hspec := td6Action_spec f p (r := r)
  by_cases h1z : (td6Mu1 f p).val z = z
  · -- z picked by u, y picked by r!
    have hp1z : td6Pick1 f p u = some z := by
      by_contra hne; exact hzm2 (td6Mu2_fix_of_pick1_ne f p (by omega) hz1 h1z hne)
    have hp0y : td6Pick0 f p r = some y := by
      by_contra hne
      have h1y := td6Mu1_fix_of_pick0_ne f p (by omega) hy0 hne
      have hp1y : td6Pick1 f p u = some y := by
        by_contra hne1; exact hym2 (td6Mu2_fix_of_pick1_ne f p (by omega) hy1 h1y hne1)
      rw [hp1z] at hp1y; injection hp1y with hEq; subst hEq; omega
    -- Check `td6Action f p r`: whenever `pick0 r = some y` (level 4), `z = anc3 y` is NEVER in `td6S1Fin u`!
    unfold td6Pick1 at hp1z; split_ifs at hp1z
    have hzS1 : z ∈ td6S1Fin f p u := minRank_mem p u hp1z
    unfold td6Pick0 at hp0y
    cases hact : td6Action f p r <;> rw [hact] at hp0y hspec
    · cases hp0y
    · injection hp0y with hEq; subst hEq; omega
    · injection hp0y with hEq; subst hEq; omega
    · injection hp0y with hEq; subst hEq; omega
    · injection hp0y with hEq; subst hEq; omega
    · -- branch2b45 u' w z' with w = y: u' = u and z' = z, so z ∉ td6S1Drop2 u y z!
      rename_i u' w' z'; injection hp0y with hEq; rw [hEq] at hspec hact
      have hu' := hspec.2.2.2.2.1
      rw [hy1] at hu'; injection hu' with huEq; rw [← huEq] at hspec hact
      have hz' := hspec.2.2.2.2.2.2.2.1
      rw [hyanc3] at hz'; rw [hz'] at hact
      unfold td6S1Fin at hzS1; rw [hu0] at hzS1; dsimp only at hzS1
      rw [hact] at hzS1; dsimp only at hzS1; rw [if_pos rfl] at hzS1
      simp only [Finset.mem_filter, td6S1Drop2, Finset.mem_erase] at hzS1
      exact hzS1.1.1 rfl
    · injection hp0y with hEq; subst hEq; omega
    · -- branch3b u' vs w with w = y: u' = u and vs = anc3 y = z, so z ∉ td6S1Drop2 u z y!
      rename_i u' vs' w'; injection hp0y with hEq; rw [hEq] at hspec hact
      have hu' := hspec.2.2.2.2.2.1
      rw [hy1] at hu'; injection hu' with huEq; rw [← huEq] at hspec hact
      have hvs' := hspec.2.2.2.2.2.2.2.2.2.1
      rw [hyanc3] at hvs'; rw [← hvs'] at hact
      unfold td6S1Fin at hzS1; rw [hu0] at hzS1; dsimp only at hzS1
      rw [hact] at hzS1; dsimp only at hzS1; rw [if_pos rfl] at hzS1
      simp only [Finset.mem_filter, td6S1Drop2, Finset.mem_erase] at hzS1
      exact hzS1.1.2.1 rfl
    · -- branch4 w with w = y: u picked z from td6S1Fin = td6S1Init \ {y}, so vstar u = some vs with vs = z!
      rename_i w'; injection hp0y with hEq; rw [hEq] at hspec hact
      have hzinit := (td6S1Fin_subset f p u z hzS1).1
      obtain ⟨vs, hvs⟩ := minRank_isSome p u ⟨z, hzinit⟩
      have hne_y : y ≠ vs := (hspec.2.2.2.2 u hy1 vs hvs).1
      have hvs_mem := td6Vstar_mem f p hvs
      have hvs0 : f.ancAt 0 vs = some r := (f.ancAt_trans (by omega) hvs_mem.2.1).trans hu0
      have hmu1_vs : (td6Mu1 f p).val vs = vs := td6Mu1_fix_of_pick0_ne f p (by have := hvs_mem.1.1; omega) hvs0 (by
        unfold td6Pick0; rw [hact]; intro h; injection h with hE; exact hne_y hE)
      have hvs_fin : vs ∈ td6S1Fin f p u := by
        unfold td6S1Fin; rw [hu0]; dsimp only; rw [hact]; dsimp only
        exact Finset.mem_filter.mpr ⟨minRank_mem p u hvs, hmu1_vs⟩
      have hsub : td6S1Fin f p u ⊆ td6S1Init f p u := fun x hx ↦ (td6S1Fin_subset f p u x hx).1
      have hT : ∀ x ∈ td6S1Init f p u, G.Adj u x := fun x hx ↦ by
        simp only [td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.2.2
      have hmin_vs := minRank_eq_of_subset p u hsub hT hvs hvs_fin
      rw [hp1z] at hmin_vs; injection hmin_vs with hzv; subst hzv
      exact (hspec.2.2.2.2 u hy1 z hvs).2 ⟨hz3, hyanc3⟩
  · -- z picked by r, y picked by u!
    have hp0z : td6Pick0 f p r = some z := by
      by_contra hne; exact h1z (td6Mu1_fix_of_pick0_ne f p (by omega) hz0 hne)
    have h1y : (td6Mu1 f p).val y = y := td6Mu1_fix_of_pick0_ne f p (by omega) hy0 (by
      rw [hp0z]; intro h; injection h with hEq; subst hEq; omega)
    have hp1y : td6Pick1 f p u = some y := by
      by_contra hne; exact hym2 (td6Mu2_fix_of_pick1_ne f p (by omega) hy1 h1y hne)
    have hmu5_y : (td6Mu5 f p).val y = u :=
      (td6Mu_persist_2_to_5 f p hym2).trans
        (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1y).2
    unfold td6Pick1 at hp1y; split_ifs at hp1y
    have hyS1 : y ∈ td6S1Fin f p u := minRank_mem p u hp1y
    unfold td6Pick0 at hp0z
    cases hact : td6Action f p r <;> rw [hact] at hp0z hspec
    · cases hp0z
    · injection hp0z with hEq; subst hEq; omega
    · injection hp0z with hEq; subst hEq; omega
    · -- branch2b3 u' w with w = z: u' = u, so y ∈ td6S1Su u z ⇒ rank_y(u) < rank_y(z)!
      rename_i u' w'; injection hp0z with hEq; rw [hEq] at hspec hact
      have hu' := hspec.2.2.2.2.1
      rw [hz1] at hu'; injection hu' with huEq; rw [← huEq] at hact
      unfold td6S1Fin at hyS1; rw [hu0] at hyS1; dsimp only at hyS1
      rw [hact] at hyS1; dsimp only at hyS1; rw [if_pos rfl] at hyS1
      simp only [Finset.mem_filter, td6S1Su, Finset.mem_erase] at hyS1
      rcases hyS1.1.2 with hne_anc | hnotadj | hlt_yu
      · exact hne_anc hyanc3
      · exact hnotadj hab.symm
      · have := hblk.2.2.2; rw [hmu5_y] at this; omega
    · injection hp0z with hEq; subst hEq; omega
    · injection hp0z with hEq; subst hEq; have := hspec.2.2.2.1; omega
    · injection hp0z with hEq; subst hEq; omega
    · injection hp0z with hEq; subst hEq; have := hspec.2.2.2.2.1; omega
    · -- branch4 w with w = z: u picked y, so vstar u = some y!
      rename_i w'; injection hp0z with hEq; rw [hEq] at hspec hact
      have hyinit := (td6S1Fin_subset f p u y hyS1).1
      obtain ⟨vs, hvs⟩ := minRank_isSome p u ⟨y, hyinit⟩
      have hne_z : z ≠ vs := (hspec.2.2.2.2 u hz1 vs hvs).1
      have hvs_mem := td6Vstar_mem f p hvs
      have hvs0 : f.ancAt 0 vs = some r := (f.ancAt_trans (by omega) hvs_mem.2.1).trans hu0
      have hmu1_vs : (td6Mu1 f p).val vs = vs := td6Mu1_fix_of_pick0_ne f p (by have := hvs_mem.1.1; omega) hvs0 (by
        unfold td6Pick0; rw [hact]; intro h; injection h with hE; exact hne_z hE)
      have hvs_fin : vs ∈ td6S1Fin f p u := by
        unfold td6S1Fin; rw [hu0]; dsimp only; rw [hact]; dsimp only
        exact Finset.mem_filter.mpr ⟨minRank_mem p u hvs, hmu1_vs⟩
      have hsub : td6S1Fin f p u ⊆ td6S1Init f p u := fun x hx ↦ (td6S1Fin_subset f p u x hx).1
      have hT : ∀ x ∈ td6S1Init f p u, G.Adj u x := fun x hx ↦ by
        simp only [td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.2.2
      have hmin_vs := minRank_eq_of_subset p u hsub hT hvs hvs_fin
      rw [hp1y] at hmin_vs; injection hmin_vs with hyv; rw [← hyv] at hvs hne_z
      have hz_cand := minRank_mem p r hspec.2.1
      simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hz_cand
      rcases hz_cand.2.2 with ⟨h1, _⟩ | ⟨_, hcond⟩
      · omega
      · have hcu := hcond u hz1
        have hvs' : td6Vstar f p u = some y := hvs
        rw [hvs'] at hcu; dsimp only at hcu
        rw [if_neg hne_z, if_pos ⟨by omega, hyanc3.symm⟩] at hcu
        exact hcu

/-! ### Helper: `vstar u` stays unmatched in `μ₁` outside `u`'s custom-rematch branches -/

private lemma td6Mu1_fix_vstar_of_not_custom (f : ElimForest G 6) (p : GraphProfile G) {r u vs : α}
    (hu0 : f.ancAt 0 u = some r) (hvs : td6Vstar f p u = some vs)
    (hnot2b3 : ∀ w, td6Action f p r ≠ .branch2b3 u w)
    (hnot2b45 : ∀ w z, td6Action f p r ≠ .branch2b45 u w z) :
    (td6Mu1 f p).val vs = vs := by
  have ⟨⟨hvs3, _⟩, hvs1, _⟩ := td6Vstar_mem f p hvs
  have hvs0 : f.ancAt 0 vs = some r := (f.ancAt_trans (by omega) hvs1).trans hu0
  have hspec := td6Action_spec f p (r := r)
  refine td6Mu1_fix_of_pick0_ne f p (by omega) hvs0 fun hp0 ↦ ?_
  unfold td6Pick0 at hp0
  cases hact : td6Action f p r <;> rw [hact] at hp0 hspec
  · cases hp0
  · injection hp0 with hEq; subst hEq; have := hspec.2.2.1; omega
  · injection hp0 with hEq; subst hEq; have := hspec.2.2.1; omega
  · rename_i u' w'; injection hp0 with hEq; rw [hEq] at hspec hact
    have hu'1 := hspec.2.2.2.2.1
    rw [hvs1] at hu'1; injection hu'1 with huEq; rw [← huEq] at hact
    exact hnot2b3 vs hact
  · injection hp0 with hEq; subst hEq; have := hspec.2.2.1; omega
  · rename_i u' w' z'; injection hp0 with hEq; rw [hEq] at hspec hact
    have hu'1 := hspec.2.2.2.2.1
    rw [hvs1] at hu'1; injection hu'1 with huEq; rw [← huEq] at hact
    exact hnot2b45 vs z' hact
  · injection hp0 with hEq; subst hEq; have := hspec.2.2.1; omega
  · rename_i u' vs' w'; injection hp0 with hEq; rw [hEq] at hspec hact
    have hu'1 := hspec.2.2.2.2.2.1
    rw [hvs1] at hu'1; injection hu'1 with huEq; rw [← huEq] at hspec
    have hvs' := hspec.2.2.2.2.2.2.2.1
    rw [hvs] at hvs'; injection hvs' with hEq'; exact hspec.2.2.2.2.2.2.2.2.1 hEq'
  · rename_i w'; injection hp0 with hEq; rw [hEq] at hspec
    exact (hspec.2.2.2.2 u hvs1 vs hvs).1 rfl

/-! ### Pairs `(0, 3)` and `(0, 4)`: `{r, w}` with `w` matched in `μ_{level w}` never 9-blocks -/

private lemma td6Mu5_no_block_0_34 (f : ElimForest G 6) (p : GraphProfile G) {r w : α}
    (hr : (f.level r).val = 0)
    (hw_lo : 3 ≤ (f.level w).val) (hw_hi : (f.level w).val ≤ 4)
    (hwm3 : (f.level w).val = 3 → (td6Mu3 f p).val w ≠ w)
    (hwm4 : (f.level w).val = 4 → (td6Mu4 f p).val w ≠ w)
    (hblk : IsKBlockingPair G p.rank 9 (td6Mu5 f p) r w) : False := by
  have hab : G.Adj r w := hblk.1
  have hw0 : f.ancAt 0 w = some r := by simpa [hr] using f.adj_ancAt hab (by omega)
  obtain ⟨u, hw1, hu_lvl⟩ := f.ancAt_isSome (by omega : 1 ≤ (f.level w).val)
  obtain ⟨v, hw2, hv_lvl⟩ := f.ancAt_isSome (by omega : 2 ≤ (f.level w).val)
  have hu0 : f.ancAt 0 u = some r := (f.ancAt_trans (by omega) hw1).symm.trans hw0
  have hv0 : f.ancAt 0 v = some r := (f.ancAt_trans (by omega) hw2).symm.trans hw0
  have hv1 : f.ancAt 1 v = some u := (f.ancAt_trans (by omega) hw2).symm.trans hw1
  have hnot_cand : w ∉ td6CandR f p r := fun hcand ↦ by
    have hle := td6Mu5_rank_r_le_cand f p hr hcand
    have := hblk.2.2.1; omega
  have hp0_ne_w : td6Pick0 f p r ≠ some w := fun hp0 ↦
    hblk.2.1 ((td6Mu5_val_level0 f p hr).trans
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0).1)
  have hmu1_w : (td6Mu1 f p).val w = w := td6Mu1_fix_of_pick0_ne f p (by omega) hw0 hp0_ne_w
  -- Case A: `¬ td6Avail12 f p w` ⇒ `level w = 3` and `w ∈ td6ZStar f p v` ⇒ `μ₃ w = w`.
  by_cases hav : td6Avail12 f p w
  swap
  · have hforb : td6IsForbidL3 f p w := by
      unfold td6Avail12 at hav; push_neg at hav; exact hav hw_lo
    rcases hforb with ⟨hw3, v', hv'2, hwZ⟩
    rw [hw2] at hv'2; injection hv'2 with hvEq; subst hvEq
    have hp1_ne_w : td6Pick1 f p u ≠ some w := fun hp1 ↦ by
      unfold td6Pick1 at hp1; split_ifs at hp1
      have hinit := (td6S1Fin_subset f p u w (minRank_mem p u hp1)).1
      simp only [td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hinit
      exact hav hinit.1
    have hmu2_w : (td6Mu2 f p).val w = w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne_w
    have hw_bad : w ∈ td6BadVerts f p r u v := by
      simp only [td6BadVerts, Finset.mem_union]; left; left; left; exact hwZ
    exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
  -- Case B: `td6Avail12 f p w` holds, so `td6CandR`'s condition on `td6Vstar f p u` must fail!
  have hfail : ¬ match td6Vstar f p u with
      | none => True
      | some vs =>
        if w = vs then p.rank w r < p.rank w u
        else if 4 ≤ (f.level vs).val ∧ w = td6Anc3 f vs then False
        else if (f.level vs).val = 3 ∧ td6Anc3 f w = vs then
          (td6V2Orig f p u = some w → p.rank w r < p.rank w u)
        else True := by
    intro hok; apply hnot_cand
    simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hw0, hab, Or.inr ⟨hav, fun u' hu' ↦ ?_⟩⟩
    rw [hw1] at hu'; injection hu' with huEq; subst huEq; exact hok
  cases hvs : td6Vstar f p u with
  | none => rw [hvs] at hfail; exact hfail trivial
  | some vs =>
    rw [hvs] at hfail; dsimp only at hfail
    have hspec := td6Action_spec f p (r := r)
    -- Subcase B1: `w = vs` and `p.rank w u ≤ p.rank w r`.
    by_cases hEq_vs : w = vs
    · subst hEq_vs
      rw [if_pos rfl] at hfail
      -- If `μ₁ u = u`, check whether `u` is in a custom-rematch branch or default-picks `w`.
      by_cases hmu1_u : (td6Mu1 f p).val u = u
      · by_cases h2b3 : ∃ w', td6Action f p r = .branch2b3 u w'
        · rcases h2b3 with ⟨w', hact⟩; rw [hact] at hspec
          have hw' : td6Vstar f p u = some w' := hspec.2.2.2.2.2.2.1
          rw [hvs] at hw'; injection hw' with hE; subst hE
          exact hp0_ne_w (by unfold td6Pick0; rw [hact])
        by_cases h2b45 : ∃ w' z', td6Action f p r = .branch2b45 u w' z'
        · rcases h2b45 with ⟨w', z', hact⟩; rw [hact] at hspec
          have hw' : td6Vstar f p u = some w' := hspec.2.2.2.2.2.2.1
          rw [hvs] at hw'; injection hw' with hE; subst hE
          exact hp0_ne_w (by unfold td6Pick0; rw [hact])
        by_cases h3b : ∃ vs' w', td6Action f p r = .branch3b u vs' w'
        · rcases h3b with ⟨vs', w', hact⟩; rw [hact] at hspec
          have hvs' : td6Vstar f p u = some vs' := hspec.2.2.2.2.2.2.2.1
          rw [hvs] at hvs'; injection hvs' with hE; subst hE
          have hw3 : (f.level w).val = 3 := hspec.2.2.2.1
          have hp1_ne : td6Pick1 f p u ≠ some w := fun hp1 ↦ by
            unfold td6Pick1 at hp1; split_ifs at hp1
            have hmem := minRank_mem p u hp1
            unfold td6S1Fin at hmem; rw [hu0] at hmem; dsimp only at hmem
            rw [hact] at hmem; dsimp only at hmem; rw [if_pos rfl] at hmem
            simp only [Finset.mem_filter, td6S1Drop2, Finset.mem_erase] at hmem
            exact hmem.1.2.1 rfl
          have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne
          have hw_bad : w ∈ td6BadVerts f p r u v := by
            simp only [td6BadVerts, Finset.mem_union]; left; left; right
            unfold td6ForbidL3Extra; rw [hact]; simp
          exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
        -- Default: `u` picks `vstar u = some w`, so `μ₅ w = u`, contradicting `hblk.2.2.2`!
        have hmu5_w := (td6Mu5_u_eq_vstar_default f p hu_lvl hu0 hmu1_u hvs hmu1_w
          (fun w' h ↦ h2b3 ⟨w', h⟩) (fun w' z' h ↦ h2b45 ⟨w', z', h⟩)
          (fun vs' w' h ↦ h3b ⟨vs', w', h⟩)).2
        have := hblk.2.2.2; rw [hmu5_w] at this; omega
      · -- `μ₁ u ≠ u`, so `pick0 r = some u` (`branch1 / 2a3 / 2a45 / 3a`).
        have hp0_u : td6Pick0 f p r = some u := by
          by_contra hne; exact hmu1_u (td6Mu1_fix_of_pick0_ne f p (by omega) hu0 hne)
        have hp1_ne : td6Pick1 f p u ≠ some w := fun hp1 ↦ hmu1_u (td6Pick1_spec f p u w hp1).2.2.2.2.1
        have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne
        have hforb3_and_4 : w ∈ td6ForbidL3Extra f p r ∧
            ((f.level w).val = 4 → w ∈ td6ForbidL4Step4 f p r) := by
          unfold td6Pick0 at hp0_u
          cases hact : td6Action f p r <;> rw [hact] at hp0_u hspec
          · cases hp0_u
          · injection hp0_u with hEq; rw [hEq] at hact
            constructor
            · unfold td6ForbidL3Extra; rw [hact]; dsimp only; rw [hvs]; dsimp only
              split_ifs <;> simp
            · intro hw4; unfold td6ForbidL4Step4; rw [hact]; dsimp only; rw [hvs]; dsimp only
              rw [if_pos (by omega)]; simp
          · injection hp0_u with hEq; rw [hEq] at hspec hact
            have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; rw [← hE] at hspec hact
            constructor
            · unfold td6ForbidL3Extra; rw [hact]; simp
            · intro hw4; have := hspec.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec hact
            have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; rw [← hE] at hact
            constructor
            · unfold td6ForbidL3Extra; rw [hact]; simp
            · intro _; unfold td6ForbidL4Step4; rw [hact]; simp
          · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec hact
            have hvs' := hspec.2.2.2.2.2.2.2.1; rw [hvs] at hvs'; injection hvs' with hE; rw [← hE] at hspec hact
            constructor
            · unfold td6ForbidL3Extra; rw [hact]; simp
            · intro hw4; have := hspec.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.1; omega
        have hw_bad : w ∈ td6BadVerts f p r u v := by
          simp only [td6BadVerts, Finset.mem_union]; left; left; right; exact hforb3_and_4.1
        have hmu3_w := td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad)
        by_cases hw3 : (f.level w).val = 3
        · exact hwm3 hw3 hmu3_w
        · have hw4 : (f.level w).val = 4 := by omega
          obtain ⟨z, hwz, _⟩ := f.ancAt_isSome (by omega : 3 ≤ (f.level w).val)
          exact hwm4 hw4 (td6Mu4_fix_of_forbid_or_z_matched f p hw4 hw0 hwz hmu3_w
            (Or.inl (hforb3_and_4.2 hw4)))
    -- Now `w ≠ vs`.
    rw [if_neg hEq_vs] at hfail
    -- Subcase B2: `4 ≤ level vs ∧ w = td6Anc3 f vs` ⇒ `level w = 3`, show `μ₃ w = w`!
    by_cases hanc_vs : 4 ≤ (f.level vs).val ∧ w = td6Anc3 f vs
    · have hw3 : (f.level w).val = 3 := by
        rw [hanc_vs.2]; exact (td6Anc3_spec f (by omega)).2
      by_cases hmu1_u : (td6Mu1 f p).val u = u
      · by_cases h2b45 : ∃ w' z', td6Action f p r = .branch2b45 u w' z'
        · rcases h2b45 with ⟨w', z', hact⟩; rw [hact] at hspec
          have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; subst hE
          have hz' : z' = w := hspec.2.2.2.2.2.2.2.1.trans hanc_vs.2.symm
          rw [hz'] at hact
          have hp1_ne : td6Pick1 f p u ≠ some w := fun hp1 ↦ by
            unfold td6Pick1 at hp1; split_ifs at hp1
            have hmem := minRank_mem p u hp1
            unfold td6S1Fin at hmem; rw [hu0] at hmem; dsimp only at hmem
            rw [hact] at hmem; dsimp only at hmem; rw [if_pos rfl] at hmem
            simp only [Finset.mem_filter, td6S1Drop2, Finset.mem_erase] at hmem
            exact hmem.1.1 rfl
          have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne
          have hw_bad : w ∈ td6BadVerts f p r u v := by
            simp only [td6BadVerts, Finset.mem_union]; left; left; right
            unfold td6ForbidL3Extra; rw [hact]; simp
          exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
        have hnot2b3 : ∀ w', td6Action f p r ≠ .branch2b3 u w' := fun w' hact ↦ by
          rw [hact] at hspec
          have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; subst hE
          have := hspec.2.2.2.1; omega
        have hnot3b : ∀ vs' w', td6Action f p r ≠ .branch3b u vs' w' := fun vs' w' hact ↦ by
          rw [hact] at hspec
          have hvs' := hspec.2.2.2.2.2.2.2.1; rw [hvs] at hvs'; injection hvs' with hE; subst hE
          have := hspec.2.2.2.1; omega
        have hmu1_vs := td6Mu1_fix_vstar_of_not_custom f p hu0 hvs hnot2b3 (fun w' z' h ↦ h2b45 ⟨w', z', h⟩)
        have hmu5_u := (td6Mu5_u_eq_vstar_default f p hu_lvl hu0 hmu1_u hvs hmu1_vs hnot2b3
          (fun w' z' h ↦ h2b45 ⟨w', z', h⟩) hnot3b).1
        have hmu2_u : (td6Mu2 f p).val u = vs :=
          (td6Mu5_val_of_level_lt_two f p (by omega)).symm.trans hmu5_u
        have hp1_ne : td6Pick1 f p u ≠ some w := fun hp1 ↦ by
          have h2 : (td6Mu2 f p).val u = w :=
            (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1).1
          rw [hmu2_u] at h2; exact hEq_vs h2.symm
        have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne
        have hw_bad : w ∈ td6BadVerts f p r u v := by
          simp only [td6BadVerts, Finset.mem_union]; right
          rw [hmu2_u, if_pos hanc_vs.1]; simp [hanc_vs.2]
        exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
      · -- `μ₁ u ≠ u`, so `pick0 r = some u` (`branch1 u` or `branch2a45 u vs w`).
        have hp0_u : td6Pick0 f p r = some u := by
          by_contra hne; exact hmu1_u (td6Mu1_fix_of_pick0_ne f p (by omega) hu0 hne)
        have hp1_ne : td6Pick1 f p u ≠ some w := fun hp1 ↦ hmu1_u (td6Pick1_spec f p u w hp1).2.2.2.2.1
        have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne
        have hw_forb3 : w ∈ td6ForbidL3Extra f p r := by
          unfold td6Pick0 at hp0_u
          cases hact : td6Action f p r <;> rw [hact] at hp0_u hspec
          · cases hp0_u
          · injection hp0_u with hEq; rw [hEq] at hact
            unfold td6ForbidL3Extra; rw [hact]; dsimp only; rw [hvs]; dsimp only
            rw [if_pos hanc_vs.1]; simp [hanc_vs.2]
          · injection hp0_u with hEq; rw [hEq] at hspec
            have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; subst hE
            have := hspec.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec hact
            have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; rw [← hE] at hspec hact
            have hz' := hspec.2.2.2.2.2.2.2.1; rw [← hanc_vs.2] at hz'; rw [hz'] at hact
            unfold td6ForbidL3Extra; rw [hact]; simp
          · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec
            have hvs' := hspec.2.2.2.2.2.2.2.1; rw [hvs] at hvs'; injection hvs' with hE; subst hE
            have := hspec.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.2.2.1; omega
          · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.1; omega
        have hw_bad : w ∈ td6BadVerts f p r u v := by
          simp only [td6BadVerts, Finset.mem_union]; left; left; right; exact hw_forb3
        exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
    -- Subcase B3: `(f.level vs).val = 3 ∧ td6Anc3 f w = vs`, `td6V2Orig f p u = some w`, `p.rank w u ≤ p.rank w r`!
    rw [if_neg hanc_vs] at hfail
    split_ifs at hfail with hvs3_anc
    swap; · exact hfail trivial
    push_neg at hfail
    rcases hfail with ⟨hv2orig, hrank_le⟩
    have hw4 : (f.level w).val = 4 := by
      by_contra hne4
      have hw3 : (f.level w).val = 3 := by omega
      exact hEq_vs (by rw [← hvs3_anc.2, td6Anc3_self f hw3])
    have hw3_anc : f.ancAt 3 w = some vs := by
      rw [← hvs3_anc.2]; exact (td6Anc3_spec f (by omega)).1
    have hvs_notZ : vs ∉ td6ZStar f p v := fun hZ ↦ by
      have hav_vs := (td6Vstar_mem f p hvs).1
      have hvs2 : f.ancAt 2 vs = some v := (f.ancAt_trans (by omega) hw3_anc).symm.trans hw2
      exact hav_vs.2 ⟨hvs3_anc.1, v, hvs2, hZ⟩
    have hv2_min : minRank p u ((td6S1Init f p u).erase vs) = some w := by
      unfold td6V2Orig at hv2orig; rw [hvs] at hv2orig; exact hv2orig
    have hT_er : ∀ x ∈ (td6S1Init f p u).erase vs, G.Adj u x := fun x hx ↦ by
      simp only [Finset.mem_erase, td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx.2.2.2
    by_cases hmu1_u : (td6Mu1 f p).val u = u
    · -- `μ₁ u = u`. Check `branch2b3`, `branch3b`, or default!
      by_cases h2b3 : ∃ w', td6Action f p r = .branch2b3 u w'
      · rcases h2b3 with ⟨w', hact⟩; rw [hact] at hspec
        have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; subst hE
        by_cases hwSu : w ∈ td6S1Su f p u vs
        · have hsub : td6S1Su f p u vs ⊆ (td6S1Init f p u).erase vs := Finset.filter_subset _ _
          have hmin := minRank_eq_of_subset p u hsub hT_er hv2_min hwSu
          have hmu5_u := td6Mu5_u_eq_custom_branch2b3 f p hu_lvl hu0 hact
          rw [hmin] at hmu5_u
          have hmu5_w : (td6Mu5 f p).val w = u := by
            have hinv := (td6Mu5 f p).property u
            simpa [hmu5_u] using hinv
          have := hblk.2.2.2; rw [hmu5_w] at this; omega
        · have hp1_ne : td6Pick1 f p u ≠ some w := fun hp1 ↦ by
            unfold td6Pick1 at hp1; split_ifs at hp1
            have hmem := minRank_mem p u hp1
            unfold td6S1Fin at hmem; rw [hu0] at hmem; dsimp only at hmem
            rw [hact] at hmem; dsimp only at hmem; rw [if_pos rfl] at hmem
            exact hwSu (Finset.mem_filter.mp hmem).1
          have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne
          have hp0_vs : td6Pick0 f p r = some vs := by unfold td6Pick0; rw [hact]
          have hmu1_vs : (td6Mu1 f p).val vs = r :=
            (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0_vs).2
          have hmu2_r : (td6Mu2 f p).val r = vs :=
            (extendLevel_val_of_level_lt f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p)
              (by omega : (f.level r).val < 1)).trans
              (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0_vs).1
          have hvs_in_both : vs ∈ td6BadSubtreesEff f p r u v ∧ vs ∈ td6BadSubtreesAll f p r u := by
            constructor
            · simp only [td6BadSubtreesEff, Finset.mem_union]; left; left
              rw [hmu2_r]; simp [hvs3_anc.1]
            · simp only [td6BadSubtreesAll, Finset.mem_union]; left; left
              rw [hmu2_r]; simp [show 3 ≤ (f.level vs).val by omega, td6Anc3_self f hvs3_anc.1]
          have hmu3_w := td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (by
            by_cases hZ : (td6ZStar f p v).Nonempty
            · right; left; exact ⟨hZ, by rw [hvs3_anc.2]; exact hvs_in_both.1⟩
            · right; right; exact ⟨hZ, by rw [hvs3_anc.2]; exact hvs_in_both.2⟩)
          have hmu1_vs_ne : (td6Mu1 f p).val vs ≠ vs := by
            rw [hmu1_vs]; intro h; rw [h] at hr; omega
          have hmu2_vs_eq : (td6Mu2 f p).val vs = (td6Mu1 f p).val vs :=
            extendLevel_val_of_matched f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hmu1_vs_ne
          have hmu2_vs_ne : (td6Mu2 f p).val vs ≠ vs := by rw [hmu2_vs_eq]; exact hmu1_vs_ne
          have hmu3_vs_eq : (td6Mu3 f p).val vs = (td6Mu2 f p).val vs :=
            extendLevel_val_of_matched f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p) hmu2_vs_ne
          have hmu3_vs_ne : (td6Mu3 f p).val vs ≠ vs := by rw [hmu3_vs_eq]; exact hmu2_vs_ne
          exact hwm4 hw4 (td6Mu4_fix_of_forbid_or_z_matched f p hw4 hw0 hw3_anc hmu3_w (Or.inr hmu3_vs_ne))
      by_cases h3b : ∃ vs' w', td6Action f p r = .branch3b u vs' w'
      · rcases h3b with ⟨vs', w', hact⟩; rw [hact] at hspec
        have hvs' := hspec.2.2.2.2.2.2.2.1; rw [hvs] at hvs'; injection hvs' with hE; subst hE
        have hw_ne_w' : w ≠ w' := fun hE ↦ hp0_ne_w (by unfold td6Pick0; rw [hact, hE])
        have hw_drop2 : w ∈ td6S1Drop2 f p u vs w' := by
          simp only [td6S1Drop2, Finset.mem_erase]
          exact ⟨hw_ne_w', (Finset.mem_erase.mp (minRank_mem p u hv2_min))⟩
        have hsub : td6S1Drop2 f p u vs w' ⊆ (td6S1Init f p u).erase vs := Finset.erase_subset _ _
        have hmin := minRank_eq_of_subset p u hsub hT_er hv2_min hw_drop2
        have hmu5_u := td6Mu5_u_eq_custom_branch3b f p hu_lvl hu0 hact
        rw [hmin] at hmu5_u
        have hmu5_w : (td6Mu5 f p).val w = u := by
          have hinv := (td6Mu5 f p).property u
          simpa [hmu5_u] using hinv
        have := hblk.2.2.2; rw [hmu5_w] at this; omega
      -- Not `branch2b3` / `branch3b` (and `branch2b45` impossible since `level vs = 3`) ⇒ `μ₂ u = vs`!
      have hnot2b45 : ∀ w' z', td6Action f p r ≠ .branch2b45 u w' z' := fun w' z' hact ↦ by
        rw [hact] at hspec
        have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; subst hE
        have := hspec.2.2.2.1; omega
      have hmu1_vs := td6Mu1_fix_vstar_of_not_custom f p hu0 hvs (fun w' h ↦ h2b3 ⟨w', h⟩) hnot2b45
      have hmu5_uvs := td6Mu5_u_eq_vstar_default f p hu_lvl hu0 hmu1_u hvs hmu1_vs
        (fun w' h ↦ h2b3 ⟨w', h⟩) hnot2b45 (fun vs' w' h ↦ h3b ⟨vs', w', h⟩)
      have hmu2_u : (td6Mu2 f p).val u = vs :=
        (td6Mu5_val_of_level_lt_two f p (by omega)).symm.trans hmu5_uvs.1
      have hmu2_vs : (td6Mu2 f p).val vs = u := by
        have hinv := (td6Mu2 f p).property u; simpa [hmu2_u] using hinv
      have hp1_ne : td6Pick1 f p u ≠ some w := fun hp1 ↦ by
        have h2 : (td6Mu2 f p).val u = w :=
          (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1).1
        rw [hmu2_u] at h2; exact hEq_vs h2.symm
      have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne
      have hvs_in_both : vs ∈ td6BadSubtreesEff f p r u v ∧ vs ∈ td6BadSubtreesAll f p r u := by
        constructor
        · simp only [td6BadSubtreesEff, Finset.mem_union]; left; right
          rw [hmu2_u]; simp [hvs3_anc.1]
        · simp only [td6BadSubtreesAll, Finset.mem_union]; left; right
          rw [hmu2_u]; simp [show 3 ≤ (f.level vs).val by omega, td6Anc3_self f hvs3_anc.1]
      have hmu3_w := td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (by
        by_cases hZ : (td6ZStar f p v).Nonempty
        · right; left; exact ⟨hZ, by rw [hvs3_anc.2]; exact hvs_in_both.1⟩
        · right; right; exact ⟨hZ, by rw [hvs3_anc.2]; exact hvs_in_both.2⟩)
      have hmu2_vs_ne : (td6Mu2 f p).val vs ≠ vs := by
        rw [hmu2_vs]; intro h; rw [h] at hu_lvl; omega
      have hmu3_vs_eq : (td6Mu3 f p).val vs = (td6Mu2 f p).val vs :=
        extendLevel_val_of_matched f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p) hmu2_vs_ne
      have hmu3_vs_ne : (td6Mu3 f p).val vs ≠ vs := by rw [hmu3_vs_eq]; exact hmu2_vs_ne
      exact hwm4 hw4 (td6Mu4_fix_of_forbid_or_z_matched f p hw4 hw0 hw3_anc hmu3_w (Or.inr hmu3_vs_ne))
    · -- `μ₁ u ≠ u`, so `pick0 r = some u` (`branch1 u`, `branch2a3 u vs`, `branch3a u vs w'`).
      have hp0_u : td6Pick0 f p r = some u := by
        by_contra hne; exact hmu1_u (td6Mu1_fix_of_pick0_ne f p (by omega) hu0 hne)
      have hp1_ne : td6Pick1 f p u ≠ some w := fun hp1 ↦ hmu1_u (td6Pick1_spec f p u w hp1).2.2.2.2.1
      have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne
      have hforb3_and_4 : vs ∈ td6ForbidL3Extra f p r ∧ w ∈ td6ForbidL4Step4 f p r := by
        unfold td6Pick0 at hp0_u
        cases hact : td6Action f p r <;> rw [hact] at hp0_u hspec
        · cases hp0_u
        · injection hp0_u with hEq; rw [hEq] at hact
          constructor
          · unfold td6ForbidL3Extra; rw [hact]; dsimp only; rw [hvs]; dsimp only
            rw [if_neg (by omega)]; simp
          · unfold td6ForbidL4Step4; rw [hact]; dsimp only; rw [hvs]; dsimp only
            rw [if_neg (by omega), hv2orig]; dsimp only; rw [if_pos hvs3_anc.2]; simp
        · injection hp0_u with hEq; rw [hEq] at hspec hact
          have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; rw [← hE] at hact
          constructor
          · unfold td6ForbidL3Extra; rw [hact]; simp
          · unfold td6ForbidL4Step4; rw [hact]; dsimp only; rw [hv2orig]; dsimp only
            rw [if_pos hvs3_anc.2]; simp
        · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.2.1; omega
        · injection hp0_u with hEq; rw [hEq] at hspec
          have hw' := hspec.2.2.2.2.2.2.1; rw [hvs] at hw'; injection hw' with hE; subst hE
          have := hspec.2.2.2.1; omega
        · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.2.1; omega
        · injection hp0_u with hEq; rw [hEq] at hspec hact
          have hvs' := hspec.2.2.2.2.2.2.2.1; rw [hvs] at hvs'; injection hvs' with hE; rw [← hE] at hact
          constructor
          · unfold td6ForbidL3Extra; rw [hact]; simp
          · unfold td6ForbidL4Step4; rw [hact]; dsimp only; rw [hv2orig]; dsimp only
            rw [if_pos hvs3_anc.2]; simp
        · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.2.2.1; omega
        · injection hp0_u with hEq; rw [hEq] at hspec; have := hspec.2.2.1; omega
      have hvs2 : f.ancAt 2 vs = some v := (f.ancAt_trans (by omega) hw3_anc).symm.trans hw2
      have hvs_bad := td6Anc3_in_badSubtrees_of_forbidL3Extra f p (r := r) (u := u) (v := v)
        hvs3_anc.1 hvs2 (td6Vstar_mem f p hvs).1 hforb3_and_4.1
      have hmu3_w := td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w
        (Or.inr (by rw [hvs3_anc.2]; exact hvs_bad))
      exact hwm4 hw4 (td6Mu4_fix_of_forbid_or_z_matched f p hw4 hw0 hw3_anc hmu3_w
        (Or.inl hforb3_and_4.2))

/-! ### Pairs `(1, 3)` and `(1, 4)`: `{u, w}` with `w` matched in `μ_{level w}` never 9-blocks -/

private lemma td6Mu5_no_block_1_34 (f : ElimForest G 6) (p : GraphProfile G) {u w : α}
    (hu : (f.level u).val = 1)
    (hw_lo : 3 ≤ (f.level w).val) (hw_hi : (f.level w).val ≤ 4)
    (hwm3 : (f.level w).val = 3 → (td6Mu3 f p).val w ≠ w)
    (hwm4 : (f.level w).val = 4 → (td6Mu4 f p).val w ≠ w)
    (hblk : IsKBlockingPair G p.rank 9 (td6Mu5 f p) u w) : False := by
  have hab : G.Adj u w := hblk.1
  have hw1 : f.ancAt 1 w = some u := by simpa [hu] using f.adj_ancAt hab (by omega)
  obtain ⟨r, hu0, hr_lvl⟩ := f.ancAt_isSome (by omega : 0 ≤ (f.level u).val)
  obtain ⟨v, hw2, hv_lvl⟩ := f.ancAt_isSome (by omega : 2 ≤ (f.level w).val)
  have hw0 : f.ancAt 0 w = some r := (f.ancAt_trans (by omega) hw1).trans hu0
  have hv0 : f.ancAt 0 v = some r := (f.ancAt_trans (by omega) hw2).symm.trans hw0
  have hv1 : f.ancAt 1 v = some u := (f.ancAt_trans (by omega) hw2).symm.trans hw1
  have hspec := td6Action_spec f p (r := r)
  -- Case A: `¬ td6Avail12 f p w` ⇒ `level w = 3`, `w ∈ td6ZStar f p v` ⇒ `μ₃ w = w`.
  by_cases hav : td6Avail12 f p w
  swap
  · have hforb : td6IsForbidL3 f p w := by
      unfold td6Avail12 at hav; push_neg at hav; exact hav hw_lo
    rcases hforb with ⟨hw3, v', hv'2, hwZ⟩
    rw [hw2] at hv'2; injection hv'2 with hvEq; subst hvEq
    have hp0_ne_w : td6Pick0 f p r ≠ some w := fun hp0 ↦ by
      unfold td6Pick0 at hp0
      cases hact : td6Action f p r <;> rw [hact] at hp0 hspec
      · cases hp0
      · injection hp0 with hE; subst hE; have := hspec.2.2.1; omega
      · injection hp0 with hE; subst hE; have := hspec.2.2.1; omega
      · injection hp0 with hE; subst hE
        have hcand := minRank_mem p r hspec.2.1
        simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hcand
        rcases hcand.2.2 with ⟨h1, _⟩ | ⟨hav', _⟩
        · omega
        · exact hav hav'
      · injection hp0 with hE; subst hE; have := hspec.2.2.1; omega
      · injection hp0 with hE; subst hE
        have hcand := minRank_mem p r hspec.2.1
        simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hcand
        rcases hcand.2.2 with ⟨h1, _⟩ | ⟨hav', _⟩
        · omega
        · exact hav hav'
      · injection hp0 with hE; subst hE; have := hspec.2.2.1; omega
      · injection hp0 with hE; subst hE
        have hcand := minRank_mem p r hspec.2.1
        simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hcand
        rcases hcand.2.2 with ⟨h1, _⟩ | ⟨hav', _⟩
        · omega
        · exact hav hav'
      · injection hp0 with hE; subst hE
        have hcand := minRank_mem p r hspec.2.1
        simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hcand
        rcases hcand.2.2 with ⟨h1, _⟩ | ⟨hav', _⟩
        · omega
        · exact hav hav'
    have hmu1_w := td6Mu1_fix_of_pick0_ne f p (by omega) hw0 hp0_ne_w
    have hp1_ne_w : td6Pick1 f p u ≠ some w := fun hp1 ↦ by
      unfold td6Pick1 at hp1; split_ifs at hp1
      have hinit := (td6S1Fin_subset f p u w (minRank_mem p u hp1)).1
      simp only [td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hinit
      exact hav hinit.1
    have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne_w
    have hw_bad : w ∈ td6BadVerts f p r u v := by
      simp only [td6BadVerts, Finset.mem_union]; left; left; left; exact hwZ
    exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
  -- Case B: `td6Avail12 f p w` ⇒ `w ∈ td6S1Init f p u`, so `td6Vstar f p u = some vs` exists!
  have hw_init : w ∈ td6S1Init f p u := by
    simp only [td6S1Init, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hav, hw1, hab⟩
  obtain ⟨vs, hvs_min⟩ := minRank_isSome p u ⟨w, hw_init⟩
  have hvs : td6Vstar f p u = some vs := hvs_min
  have hvs_le_w : p.rank u vs ≤ p.rank u w := minRank_le p u hvs_min hw_init
  by_cases hmu1_u : (td6Mu1 f p).val u = u
  · -- Subcase B1: `μ₁ u = u`.
    by_cases hw_fin : w ∈ td6S1Fin f p u
    · obtain ⟨x, hx⟩ := minRank_isSome p u ⟨w, hw_fin⟩
      have hp1 : td6Pick1 f p u = some x := by unfold td6Pick1; rw [if_pos ⟨hu, hmu1_u⟩]; exact hx
      have hmu5_u : (td6Mu5 f p).val u = x :=
        (td6Mu5_val_of_level_lt_two f p (by omega)).trans
          (extendLevel_val_of_pick f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hp1).1
      have hle := minRank_le p u hx hw_fin
      have := hblk.2.2.1; rw [hmu5_u] at this; omega
    · -- `w ∉ td6S1Fin f p u`!
      by_cases hmu1_w : (td6Mu1 f p).val w = w
      · -- `μ₁ w = w` ⇒ `w` was dropped by a custom-rematch branch for `u`!
        have hp1_ne_w : td6Pick1 f p u ≠ some w := fun hp1 ↦ by
          unfold td6Pick1 at hp1; split_ifs at hp1; exact hw_fin (minRank_mem p u hp1)
        have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne_w
        unfold td6S1Fin at hw_fin; rw [hu0] at hw_fin; dsimp only at hw_fin
        cases hact : td6Action f p r <;> rw [hact] at hw_fin hspec <;> dsimp only at hw_fin
        all_goals try exact hw_fin (Finset.mem_filter.mpr ⟨hw_init, hmu1_w⟩)
        · -- branch2b3 u' w'
          rename_i u' w'
          split_ifs at hw_fin with huEq
          · subst huEq
            have hp0_w' : td6Pick0 f p r = some w' := by unfold td6Pick0; rw [hact]
            have hmu1_w' : (td6Mu1 f p).val w' = r :=
              (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0_w').2
            have hw_ne_w' : w ≠ w' := fun hE ↦ by
              rw [hE] at hmu1_w; rw [hmu1_w'] at hmu1_w; rw [hmu1_w] at hr_lvl; rw [← hE] at hr_lvl; omega
            have hw_notSu : w ∉ td6S1Su f p u w' := fun hSu ↦
              hw_fin (Finset.mem_filter.mpr ⟨hSu, hmu1_w⟩)
            simp only [td6S1Su, Finset.mem_filter, Finset.mem_erase, not_and, not_or, not_not] at hw_notSu
            have ⟨hanc, hadj_ww', hrank_le⟩ := hw_notSu ⟨hw_ne_w', hw_init⟩
            have hw'3 : (f.level w').val = 3 := hspec.2.2.2.1
            have hw4 : (f.level w).val = 4 := by
              by_contra hne4
              have hw3 : (f.level w).val = 3 := by omega
              exact hw_ne_w' (by rw [← hanc, td6Anc3_self f hw3])
            have hw3_anc : f.ancAt 3 w = some w' := by
              rw [← hanc]; exact (td6Anc3_spec f (by omega)).1
            have hmu2_r : (td6Mu2 f p).val r = w' :=
              (extendLevel_val_of_level_lt f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p)
                (by omega : (f.level r).val < 1)).trans
                (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0_w').1
            have hw'_in_both : w' ∈ td6BadSubtreesEff f p r u v ∧ w' ∈ td6BadSubtreesAll f p r u := by
              constructor
              · simp only [td6BadSubtreesEff, Finset.mem_union]; left; left
                rw [hmu2_r]; simp [hw'3]
              · simp only [td6BadSubtreesAll, Finset.mem_union]; left; left
                rw [hmu2_r]; simp [show 3 ≤ (f.level w').val by omega, td6Anc3_self f hw'3]
            have hmu3_w := td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (by
              by_cases hZ : (td6ZStar f p v).Nonempty
              · right; left; exact ⟨hZ, by rw [hanc]; exact hw'_in_both.1⟩
              · right; right; exact ⟨hZ, by rw [hanc]; exact hw'_in_both.2⟩)
            have hmu1_w'_ne : (td6Mu1 f p).val w' ≠ w' := by
              rw [hmu1_w']; intro h; rw [h] at hr_lvl; omega
            have hmu2_w'_eq : (td6Mu2 f p).val w' = (td6Mu1 f p).val w' :=
              extendLevel_val_of_matched f 1 (td6Mu1 f p) (td6Pick1 f p) (td6Pick1_spec f p) hmu1_w'_ne
            have hmu2_w'_ne : (td6Mu2 f p).val w' ≠ w' := by rw [hmu2_w'_eq]; exact hmu1_w'_ne
            have hmu3_w'_eq : (td6Mu3 f p).val w' = (td6Mu2 f p).val w' :=
              extendLevel_val_of_matched f 2 (td6Mu2 f p) (td6Pick2 f p) (td6Pick2_spec f p) hmu2_w'_ne
            have hmu3_w'_ne : (td6Mu3 f p).val w' ≠ w' := by rw [hmu3_w'_eq]; exact hmu2_w'_ne
            exact hwm4 hw4 (td6Mu4_fix_of_forbid_or_z_matched f p hw4 hw0 hw3_anc hmu3_w (Or.inr hmu3_w'_ne))
          · exact hw_fin (Finset.mem_filter.mpr ⟨hw_init, hmu1_w⟩)
        · -- branch2b45 u' w' z'
          rename_i u' w' z'
          split_ifs at hw_fin with huEq
          · subst huEq
            have hp0_w' : td6Pick0 f p r = some w' := by unfold td6Pick0; rw [hact]
            have hmu1_w' : (td6Mu1 f p).val w' = r :=
              (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0_w').2
            have hw_ne_w' : w ≠ w' := fun hE ↦ by
              rw [hE] at hmu1_w; rw [hmu1_w'] at hmu1_w; rw [hmu1_w] at hr_lvl; rw [← hE] at hr_lvl; omega
            have hw_eq_z' : w = z' := by
              by_contra hne
              apply hw_fin
              refine Finset.mem_filter.mpr ⟨?_, hmu1_w⟩
              simp only [td6S1Drop2, Finset.mem_erase]
              exact ⟨hne, hw_ne_w', hw_init⟩
            subst hw_eq_z'
            have hw3 : (f.level w).val = 3 := by
              have hz' := hspec.2.2.2.2.2.2.2.1; rw [hz']
              exact (td6Anc3_spec f (by have := hspec.2.2.2.1; omega)).2
            have hw_bad : w ∈ td6BadVerts f p r u v := by
              simp only [td6BadVerts, Finset.mem_union]; left; left; right
              unfold td6ForbidL3Extra; rw [hact]; simp
            exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
          · exact hw_fin (Finset.mem_filter.mpr ⟨hw_init, hmu1_w⟩)
        · -- branch3b u' vs' w'
          rename_i u' vs' w'
          split_ifs at hw_fin with huEq
          · subst huEq
            have hp0_w' : td6Pick0 f p r = some w' := by unfold td6Pick0; rw [hact]
            have hmu1_w' : (td6Mu1 f p).val w' = r :=
              (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0_w').2
            have hw_ne_w' : w ≠ w' := fun hE ↦ by
              rw [hE] at hmu1_w; rw [hmu1_w'] at hmu1_w; rw [hmu1_w] at hr_lvl; rw [← hE] at hr_lvl; omega
            have hw_eq_vs' : w = vs' := by
              by_contra hne
              apply hw_fin
              refine Finset.mem_filter.mpr ⟨?_, hmu1_w⟩
              simp only [td6S1Drop2, Finset.mem_erase]
              exact ⟨hw_ne_w', hne, hw_init⟩
            subst hw_eq_vs'
            have hw3 : (f.level w).val = 3 := hspec.2.2.2.1
            have hw_bad : w ∈ td6BadVerts f p r u v := by
              simp only [td6BadVerts, Finset.mem_union]; left; left; right
              unfold td6ForbidL3Extra; rw [hact]; simp
            exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
          · exact hw_fin (Finset.mem_filter.mpr ⟨hw_init, hmu1_w⟩)
      · -- `μ₁ w ≠ w` ⇒ `td6Pick0 f p r = some w`, so `μ₅ w = r`!
        have hp0_w : td6Pick0 f p r = some w := by
          by_contra hne; exact hmu1_w (td6Mu1_fix_of_pick0_ne f p (by omega) hw0 hne)
        have hmu1_w_r : (td6Mu1 f p).val w = r :=
          (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0_w).2
        have hmu5_w : (td6Mu5 f p).val w = r := (td6Mu_persist_1_to_5 f p hmu1_w).trans hmu1_w_r
        unfold td6Pick0 at hp0_w
        cases hact : td6Action f p r <;> rw [hact] at hp0_w hspec
        · cases hp0_w
        · injection hp0_w with hE; subst hE; have := hspec.2.2.1; omega
        · injection hp0_w with hE; subst hE; have := hspec.2.2.1; omega
        · -- branch2b3 u' w' (with w' = w = vs)
          rename_i u' w'; injection hp0_w with hE; rw [hE] at hspec
          have hu'1 := hspec.2.2.2.2.1; rw [hw1] at hu'1; injection hu'1 with huEq; rw [← huEq] at hspec
          have hcand := minRank_mem p r hspec.2.1
          simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hcand
          rcases hcand.2.2 with ⟨h1, _⟩ | ⟨_, hcond⟩
          · omega
          · have hcu := hcond u hw1; rw [hspec.2.2.2.2.2.2.1] at hcu; dsimp only at hcu
            rw [if_pos rfl] at hcu
            have := hblk.2.2.2; rw [hmu5_w] at this; omega
        · injection hp0_w with hE; subst hE; have := hspec.2.2.1; omega
        · -- branch2b45 u' w' z' (with w' = w = vs)
          rename_i u' w' z'; injection hp0_w with hE; rw [hE] at hspec
          have hu'1 := hspec.2.2.2.2.1; rw [hw1] at hu'1; injection hu'1 with huEq; rw [← huEq] at hspec
          have hcand := minRank_mem p r hspec.2.1
          simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hcand
          rcases hcand.2.2 with ⟨h1, _⟩ | ⟨_, hcond⟩
          · omega
          · have hcu := hcond u hw1; rw [hspec.2.2.2.2.2.2.1] at hcu; dsimp only at hcu
            rw [if_pos rfl] at hcu
            have := hblk.2.2.2; rw [hmu5_w] at this; omega
        · injection hp0_w with hE; subst hE; have := hspec.2.2.1; omega
        · -- branch3b u' vs' w' (with w' = w, u' = u, vs' = vs)
          rename_i u' vs' w'; injection hp0_w with hE; rw [hE] at hspec hact
          have hu'1 := hspec.2.2.2.2.2.1; rw [hw1] at hu'1; injection hu'1 with huEq; rw [← huEq] at hspec hact
          have hvs' := hspec.2.2.2.2.2.2.2.1; rw [hvs] at hvs'; injection hvs' with hvsEq; rw [← hvsEq] at hspec hact
          have hw_er : w ∈ (td6S1Init f p u).erase vs :=
            Finset.mem_erase.mpr ⟨hspec.2.2.2.2.2.2.2.2.1, hw_init⟩
          obtain ⟨x, hx⟩ := minRank_isSome p u ⟨w, hw_er⟩
          have hv2 : td6V2Orig f p u = some x := by unfold td6V2Orig; rw [hvs]; exact hx
          by_cases hxw : x = w
          · subst hxw
            have hcand := minRank_mem p r hspec.2.1
            simp only [td6CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hcand
            rcases hcand.2.2 with ⟨h1, _⟩ | ⟨_, hcond⟩
            · omega
            · have hcu := hcond u hw1; rw [hvs] at hcu; dsimp only at hcu
              have hvs3 := hspec.2.2.2.1
              have hanc := hspec.2.2.2.2.2.2.2.2.2.1
              rw [if_neg hspec.2.2.2.2.2.2.2.2.1, if_neg (by omega), if_pos ⟨hvs3, hanc⟩] at hcu
              have hlt := hcu hv2
              have := hblk.2.2.2; rw [hmu5_w] at this; omega
          · have hx_drop2 : x ∈ td6S1Drop2 f p u vs w := by
              simp only [td6S1Drop2, Finset.mem_erase]
              exact ⟨hxw, Finset.mem_erase.mp (minRank_mem p u hx)⟩
            obtain ⟨y, hy⟩ := minRank_isSome p u ⟨x, hx_drop2⟩
            have hmu5_u := td6Mu5_u_eq_custom_branch3b f p hu hu0 hact
            rw [hy] at hmu5_u; simp only [Option.getD_some] at hmu5_u
            have hle1 : p.rank u y ≤ p.rank u x := minRank_le p u hy hx_drop2
            have hle2 : p.rank u x ≤ p.rank u w := minRank_le p u hx hw_er
            have := hblk.2.2.1; rw [hmu5_u] at this; omega
        · -- branch4 w': `w ≠ vs`, so `μ₅ u = vs`, contradicting `hblk.2.2.1`!
          rename_i w'; injection hp0_w with hE; rw [hE] at hspec hact
          have hne_vs : w ≠ vs := (hspec.2.2.2.2 u hw1 vs hvs).1
          have hmu1_vs := td6Mu1_fix_vstar_of_not_custom f p hu0 hvs
            (fun _ h ↦ by rw [hact] at h; cases h) (fun _ _ h ↦ by rw [hact] at h; cases h)
          have hmu5_u := (td6Mu5_u_eq_vstar_default f p hu hu0 hmu1_u hvs hmu1_vs
            (fun _ h ↦ by rw [hact] at h; cases h)
            (fun _ _ h ↦ by rw [hact] at h; cases h)
            (fun _ _ h ↦ by rw [hact] at h; cases h)).1
          have := hblk.2.2.1; rw [hmu5_u] at this; omega
  · -- Subcase B2: `μ₁ u ≠ u` ⇒ `td6Pick0 f p r = some u`, `μ₅ u = r`, `μ₁ w = w`, `μ₂ w = w`!
    have hp0_u : td6Pick0 f p r = some u := by
      by_contra hne; exact hmu1_u (td6Mu1_fix_of_pick0_ne f p (by omega) hu0 hne)
    have hmu1_u_r : (td6Mu1 f p).val u = r :=
      (extendLevel_val_of_pick f 0 (emptyMatching α) (td6Pick0 f p) (td6Pick0_spec f p) hp0_u).2
    have hmu5_u : (td6Mu5 f p).val u = r := (td6Mu_persist_1_to_5 f p hmu1_u).trans hmu1_u_r
    have hlt_ur : p.rank u w < p.rank u r := by
      have := hblk.2.2.1; rw [hmu5_u] at this; omega
    have hmu1_w : (td6Mu1 f p).val w = w := td6Mu1_fix_of_pick0_ne f p (by omega) hw0 (by
      rw [hp0_u]; intro h; injection h with hE; rw [hE] at hu; omega)
    have hp1_ne_w : td6Pick1 f p u ≠ some w := fun hp1 ↦ hmu1_u (td6Pick1_spec f p u w hp1).2.2.2.2.1
    have hmu2_w := td6Mu2_fix_of_pick1_ne f p (by omega) hw1 hmu1_w hp1_ne_w
    unfold td6Pick0 at hp0_u
    cases hact : td6Action f p r <;> rw [hact] at hp0_u hspec
    · cases hp0_u
    · -- branch1 u': `rank u r < rank u (vstar u) ≤ rank u w`!
      rename_i u'; injection hp0_u with hE; rw [hE] at hspec
      have hlt := hspec.2.2.2.2.2
      have hvval : td6VstarVal f p u = vs := by simp [td6VstarVal, hvs]
      rw [hvval] at hlt; omega
    · -- branch2a3 u' w'
      rename_i u' w'; injection hp0_u with hE; rw [hE] at hspec hact
      have hvs_w' : td6Vstar f p u = some w' := hspec.2.2.2.2.2.2.1
      have hw'3 : (f.level w').val = 3 := hspec.2.2.2.1
      have hw_notSu : w ∉ td6S1Su f p u w' := fun hSu ↦ by
        obtain ⟨y, hy⟩ := minRank_isSome p u ⟨w, hSu⟩
        have hlt := hspec.2.2.2.2.2.2.2.2.2
        rw [hy] at hlt; simp only [Option.getD_some] at hlt
        have hle := minRank_le p u hy hSu; omega
      by_cases hww' : w = w'
      · subst hww'
        have hw_bad : w ∈ td6BadVerts f p r u v := by
          simp only [td6BadVerts, Finset.mem_union]; left; left; right
          unfold td6ForbidL3Extra; rw [hact]; simp
        exact hwm3 hw'3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
      · simp only [td6S1Su, Finset.mem_filter, Finset.mem_erase, not_and, not_or, not_not] at hw_notSu
        have ⟨hanc, hadj_ww', hrank_le⟩ := hw_notSu ⟨hww', hw_init⟩
        have hw4 : (f.level w).val = 4 := by
          by_contra hne4
          have hw3 : (f.level w).val = 3 := by omega
          exact hww' (by rw [← hanc, td6Anc3_self f hw3])
        have hw3_anc : f.ancAt 3 w = some w' := by
          rw [← hanc]; exact (td6Anc3_spec f (by omega)).1
        have hw'2 : f.ancAt 2 w' = some v := (f.ancAt_trans (by omega) hw3_anc).symm.trans hw2
        have hw'_forb : w' ∈ td6ForbidL3Extra f p r := by unfold td6ForbidL3Extra; rw [hact]; simp
        have hw'_bad := td6Anc3_in_badSubtrees_of_forbidL3Extra f p (r := r) (u := u) (v := v)
          hw'3 hw'2 (td6Vstar_mem f p hvs_w').1 hw'_forb
        have hmu3_w := td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w
          (Or.inr (by rw [hanc]; exact hw'_bad))
        -- Either `w'` picked `w` in Step 4 (`μ₅ w = w'`, contradicting `hblk.2.2.2`) or `μ₄ w = w`!
        by_cases hp3 : td6Pick3 f p w' = some w
        · have hmu4_w : (td6Mu4 f p).val w = w' :=
            (extendLevel_val_of_pick f 3 (td6Mu3 f p) (td6Pick3 f p) (td6Pick3_spec f p) hp3).2
          have hmu5_w : (td6Mu5 f p).val w = w' := (td6Mu_persist_4_to_5 f p (hwm4 hw4)).trans hmu4_w
          have := hblk.2.2.2; rw [hmu5_w] at this; omega
        · have hmu4_w : (td6Mu4 f p).val w = w :=
            (extendLevel_val_of_level_gt_ne f 3 (td6Mu3 f p) (td6Pick3 f p) (td6Pick3_spec f p)
              (by omega : 3 < (f.level w).val) fun z' hz' ↦ by
                have ha := (td6Pick3_spec f p z' w hz').2.2.1
                rw [hw3_anc] at ha; injection ha with hEq; subst hEq; exact hp3 hz').trans hmu3_w
          exact hwm4 hw4 hmu4_w
    · injection hp0_u with hE; rw [hE] at hspec; have := hspec.2.2.2.1; omega
    · -- branch2a45 u' w' z'
      rename_i u' w' z'; injection hp0_u with hE; rw [hE] at hspec hact
      have hw_notDrop2 : w ∉ td6S1Drop2 f p u w' z' := fun hD ↦ by
        obtain ⟨y, hy⟩ := minRank_isSome p u ⟨w, hD⟩
        have hlt := hspec.2.2.2.2.2.2.2.2.2.2
        rw [hy] at hlt; simp only [Option.getD_some] at hlt
        have hle := minRank_le p u hy hD; omega
      have hcases : w = z' ∨ w = w' := by
        by_contra h; push_neg at h
        exact hw_notDrop2 (Finset.mem_erase.mpr ⟨h.1, Finset.mem_erase.mpr ⟨h.2, hw_init⟩⟩)
      rcases hcases with rfl | rfl
      · have hw3 : (f.level w).val = 3 := by
          rw [hspec.2.2.2.2.2.2.2.1]; exact (td6Anc3_spec f (by have := hspec.2.2.2.1; omega)).2
        have hw_bad : w ∈ td6BadVerts f p r u v := by
          simp only [td6BadVerts, Finset.mem_union]; left; left; right
          unfold td6ForbidL3Extra; rw [hact]; simp
        exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
      · have hw4 : (f.level w).val = 4 := by have := hspec.2.2.2.1; omega
        have hw_bad : w ∈ td6BadVerts f p r u v := by
          simp only [td6BadVerts, Finset.mem_union]; left; left; right
          unfold td6ForbidL3Extra; rw [hact]; simp
        have hmu3_w := td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad)
        obtain ⟨z, hw3_anc, _⟩ := f.ancAt_isSome (by omega : 3 ≤ (f.level w).val)
        have hw_f4 : w ∈ td6ForbidL4Step4 f p r := by unfold td6ForbidL4Step4; rw [hact]; simp
        exact hwm4 hw4 (td6Mu4_fix_of_forbid_or_z_matched f p hw4 hw0 hw3_anc hmu3_w (Or.inl hw_f4))
    · injection hp0_u with hE; rw [hE] at hspec; have := hspec.2.2.2.1; omega
    · -- branch3a u' vs' w'
      rename_i u' vs' w'; injection hp0_u with hE; rw [hE] at hspec hact
      have hw_notDrop2 : w ∉ td6S1Drop2 f p u vs' w' := fun hD ↦ by
        obtain ⟨y, hy⟩ := minRank_isSome p u ⟨w, hD⟩
        have hlt := hspec.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hy] at hlt; simp only [Option.getD_some] at hlt
        have hle := minRank_le p u hy hD; omega
      have hcases : w = w' ∨ w = vs' := by
        by_contra h; push_neg at h
        exact hw_notDrop2 (Finset.mem_erase.mpr ⟨h.1, Finset.mem_erase.mpr ⟨h.2, hw_init⟩⟩)
      rcases hcases with rfl | rfl
      · have hw4 : (f.level w).val = 4 := by have := hspec.2.2.2.2.1; omega
        have hw_bad : w ∈ td6BadVerts f p r u v := by
          simp only [td6BadVerts, Finset.mem_union]; left; left; right
          unfold td6ForbidL3Extra; rw [hact]; simp
        have hmu3_w := td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad)
        obtain ⟨z, hw3_anc, _⟩ := f.ancAt_isSome (by omega : 3 ≤ (f.level w).val)
        have hw_f4 : w ∈ td6ForbidL4Step4 f p r := by
          unfold td6ForbidL4Step4; rw [hact]; dsimp only
          cases td6V2Orig f p u with
          | none => simp
          | some x => dsimp only; split_ifs <;> simp
        exact hwm4 hw4 (td6Mu4_fix_of_forbid_or_z_matched f p hw4 hw0 hw3_anc hmu3_w (Or.inl hw_f4))
      · have hw3 : (f.level w).val = 3 := hspec.2.2.2.1
        have hw_bad : w ∈ td6BadVerts f p r u v := by
          simp only [td6BadVerts, Finset.mem_union]; left; left; right
          unfold td6ForbidL3Extra; rw [hact]; simp
        exact hwm3 hw3 (td6Mu3_fix_of_not_S2 f p (by omega) hw0 hw1 hw2 hmu2_w (Or.inl hw_bad))
    · injection hp0_u with hE; rw [hE] at hspec; have := hspec.2.2.2.2.1; omega
    · injection hp0_u with hE; rw [hE] at hspec; have := hspec.2.2.1; omega

/-! ### Main theorem for treedepth `≤ 6` -/

private lemma td6Mu5_no_block_ordered (f : ElimForest G 6) (p : GraphProfile G) {a b : α}
    (hlt : (f.level a).val < (f.level b).val)
    (hblk : IsKBlockingPair G p.rank 9 (td6Mu5 f p) a b) : False := by
  have hb_lt : (f.level b).val < 6 := (f.level b).isLt
  -- Level-5 endpoint is 9-immune
  by_cases hb5 : (f.level b).val = 5
  · exact not_isKBlockingPair_of_rank_le_right p (td6Mu5_rank_level5_le_nine f p hb5) hblk
  -- Level-2 endpoint (either side) is 9-immune
  by_cases ha2 : (f.level a).val = 2
  · exact not_isKBlockingPair_of_rank_le p (td6Mu5_rank_level2_le_nine f p ha2) hblk
  by_cases hb2 : (f.level b).val = 2
  · exact not_isKBlockingPair_of_rank_le_right p (td6Mu5_rank_level2_le_nine f p hb2) hblk
  -- Level-3 unmatched in μ₃ is 9-immune; level-4 unmatched in μ₄ is 9-immune
  by_cases ha3_unm : (f.level a).val = 3 ∧ (td6Mu3 f p).val a = a
  · exact not_isKBlockingPair_of_rank_le p (td6Mu5_rank_level3_unm3_le_nine f p ha3_unm.1 ha3_unm.2) hblk
  by_cases hb3_unm : (f.level b).val = 3 ∧ (td6Mu3 f p).val b = b
  · exact not_isKBlockingPair_of_rank_le_right p (td6Mu5_rank_level3_unm3_le_nine f p hb3_unm.1 hb3_unm.2) hblk
  by_cases hb4_unm : (f.level b).val = 4 ∧ (td6Mu4 f p).val b = b
  · exact not_isKBlockingPair_of_rank_le_right p (td6Mu5_rank_level4_unm4_le_nine f p hb4_unm.1 hb4_unm.2) hblk
  -- Remaining 6 pairs: `(0,1)`, `(0,3)`, `(0,4)`, `(1,3)`, `(1,4)`, `(3,4)`!
  have ha_cases : (f.level a).val = 0 ∨ (f.level a).val = 1 ∨ (f.level a).val = 3 := by omega
  rcases ha_cases with ha0 | ha1 | ha3
  · by_cases hb1 : (f.level b).val = 1
    · exact td6Mu5_no_block_01 f p ha0 hb1 hblk
    · exact td6Mu5_no_block_0_34 f p ha0 (by omega) (by omega)
        (fun h3 hfix ↦ hb3_unm ⟨h3, hfix⟩) (fun h4 hfix ↦ hb4_unm ⟨h4, hfix⟩) hblk
  · exact td6Mu5_no_block_1_34 f p ha1 (by omega) (by omega)
      (fun h3 hfix ↦ hb3_unm ⟨h3, hfix⟩) (fun h4 hfix ↦ hb4_unm ⟨h4, hfix⟩) hblk
  · have hb4 : (f.level b).val = 4 := by omega
    exact td6Mu5_no_block_34 f p ha3 hb4
      (fun hfix ↦ ha3_unm ⟨ha3, hfix⟩) (fun hfix ↦ hb4_unm ⟨hb4, hfix⟩) hblk

private lemma td6Mu5_isKStable (f : ElimForest G 6) (p : GraphProfile G) :
    IsKStable G p.rank 9 (td6Mu5 f p) := by
  refine ⟨td6Mu5_isAcceptable f p, fun a b hblk ↦ ?_⟩
  have hne : (f.level a).val ≠ (f.level b).val := f.adj_level_ne hblk.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact td6Mu5_no_block_ordered f p hlt hblk
  · refine td6Mu5_no_block_ordered f p hgt ⟨hblk.1.symm, fun hba ↦ ?_, hblk.2.2.2, hblk.2.2.1⟩
    have hsym := (td6Mu5 f p).2 b
    rw [hba] at hsym; exact hblk.2.1 hsym

/-- Every finite graph of treedepth at most `6` is uniformly `9`-stable (`GraphBound G 9`),
with no maximum-degree restriction. -/
theorem graphBound_nine_of_treedepthLe_six {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : TreedepthLe G 6) :
    GraphBound G 9 := by
  classical
  rcases h with ⟨f⟩
  intro p
  exact ⟨td6Mu5 f p, td6Mu5_isKStable f p⟩

/-- Every finite graph of treedepth at most `6` has stability threshold `graphThreshold G ≤ 9`. -/
theorem graphThreshold_le_nine_of_treedepthLe_six {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : TreedepthLe G 6) :
    graphThreshold G ≤ 9 :=
  graphThreshold_le (by omega) (graphBound_nine_of_treedepthLe_six G h)

end TdSix

end Roommates
