import RoommatesGraph.TrapObstruction

/-!
# Explicit `2k`-regular family on `6k - 9` vertices with threshold `k + 1` (Theorem 23)

Using the multi-trap obstruction lemma (`RoommatesGraph.TrapObstruction`, Theorem 22) with
`|R 0| = 1` and `|R 2| = 2`, we construct for every `k ≥ 4` an explicit `2k`-regular simple
graph `SmallTight.G k` on `6k - 9` vertices with `graphThreshold (SmallTight.G k) = k + 1`,
strictly improving the `6k - 3` upper bound of `Tight.G k` by `6` vertices for every `k ≥ 4`.
In particular, at `k = 4`, there is an `8`-regular `15`-vertex graph with threshold `5`,
proving `f(4) ≤ 15` directly in Lean.
-/

namespace Roommates

/-! ### Generic band-based preference profile builder -/

section RankOfBands

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Deterministic position of `y` inside finset `B`, ordered by strictly increasing `idx`. -/
def posInBand (idx : α → ℕ) (B : Finset α) (y : α) : ℕ :=
  (B.filter (fun z => idx z < idx y)).card

omit [Fintype α] [DecidableEq α] in
private theorem posInBand_lt (idx : α → ℕ) {B : Finset α} {y : α} (hy : y ∈ B) :
    posInBand idx B y < B.card := by
  unfold posInBand
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hmem : y ∈ B.filter (fun z => idx z < idx y) := heq.symm ▸ hy
  exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2

omit [Fintype α] in
private theorem posInBand_inj {idx : α → ℕ} (hidx : Function.Injective idx)
    {B : Finset α} {y y' : α} (hy : y ∈ B) (hy' : y' ∈ B)
    (heq : posInBand idx B y = posInBand idx B y') : y = y' := by
  by_contra hne
  have hne_idx : idx y ≠ idx y' := fun h => hne (hidx h)
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · have hss : B.filter (fun z => idx z < idx y) ⊂ B.filter (fun z => idx z < idx y') := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨hzB, hzlt⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzB, lt_trans hzlt hlt⟩
      · intro heq'
        have hy_mem : y ∈ B.filter (fun z => idx z < idx y') := Finset.mem_filter.mpr ⟨hy, hlt⟩
        rw [← heq'] at hy_mem
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp hy_mem).2
    have hlt_card := Finset.card_lt_card hss
    unfold posInBand at heq
    omega
  · have hss : B.filter (fun z => idx z < idx y') ⊂ B.filter (fun z => idx z < idx y) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨hzB, hzlt⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzB, lt_trans hzlt hgt⟩
      · intro heq'
        have hy'_mem : y' ∈ B.filter (fun z => idx z < idx y) := Finset.mem_filter.mpr ⟨hy', hgt⟩
        rw [← heq'] at hy'_mem
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp hy'_mem).2
    have hlt_card := Finset.card_lt_card hss
    unfold posInBand at heq
    omega

/-- Deterministic position of `y` inside a list of pairwise disjoint finsets `bs`, offset by `off`,
ordered by strictly increasing `idx` within each band. Returns `0` if `y` is in none of the bands. -/
def bandRankAux (idx : α → ℕ) (y : α) (off : ℕ) : List (Finset α) → ℕ
  | [] => 0
  | B :: rest =>
      if y ∈ B then off + posInBand idx B y
      else bandRankAux idx y (off + B.card) rest

omit [Fintype α] in
private theorem bandRankAux_bounds (idx : α → ℕ) (y : α) (off : ℕ) :
    ∀ bs : List (Finset α),
      (∃ B ∈ bs, y ∈ B) →
      off ≤ bandRankAux idx y off bs ∧ bandRankAux idx y off bs < off + (bs.map Finset.card).sum
  | [], ⟨_, h, _⟩ => nomatch h
  | B :: rest, h => by
    simp only [bandRankAux, List.map_cons, List.sum_cons]
    by_cases hy : y ∈ B
    · rw [if_pos hy]
      have hlt := posInBand_lt idx hy
      omega
    · rw [if_neg hy]
      have hrest : ∃ C ∈ rest, y ∈ C := by
        obtain ⟨C, hC, hyC⟩ := h
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact absurd hyC hy
        · exact ⟨C, hC', hyC⟩
      have ih := bandRankAux_bounds idx y (off + B.card) rest hrest
      omega

omit [Fintype α] in
private theorem bandRankAux_inj {idx : α → ℕ} (hidx : Function.Injective idx) (off : ℕ) :
    ∀ (bs : List (Finset α)), bs.Pairwise Disjoint →
      ∀ {y y' : α}, (∃ B ∈ bs, y ∈ B) → (∃ B ∈ bs, y' ∈ B) →
      bandRankAux idx y off bs = bandRankAux idx y' off bs → y = y'
  | [], _, _, _, ⟨_, h, _⟩, _, _ => nomatch h
  | B :: rest, hpw, y, y', hy, hy', heq => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hdisj, hpw_rest⟩ := hpw
    simp only [bandRankAux] at heq
    by_cases h1 : y ∈ B <;> by_cases h2 : y' ∈ B
    · rw [if_pos h1, if_pos h2] at heq
      exact posInBand_inj hidx h1 h2 (by omega)
    · rw [if_pos h1, if_neg h2] at heq
      have hlt := posInBand_lt idx h1
      have hrest : ∃ C ∈ rest, y' ∈ C := by
        obtain ⟨C, hC, hyC⟩ := hy'
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact absurd hyC h2
        · exact ⟨C, hC', hyC⟩
      have hge := (bandRankAux_bounds idx y' (off + B.card) rest hrest).1
      omega
    · rw [if_neg h1, if_pos h2] at heq
      have hlt := posInBand_lt idx h2
      have hrest : ∃ C ∈ rest, y ∈ C := by
        obtain ⟨C, hC, hyC⟩ := hy
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact absurd hyC h1
        · exact ⟨C, hC', hyC⟩
      have hge := (bandRankAux_bounds idx y (off + B.card) rest hrest).1
      omega
    · rw [if_neg h1, if_neg h2] at heq
      have hrest1 : ∃ C ∈ rest, y ∈ C := by
        obtain ⟨C, hC, hyC⟩ := hy
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact absurd hyC h1
        · exact ⟨C, hC', hyC⟩
      have hrest2 : ∃ C ∈ rest, y' ∈ C := by
        obtain ⟨C, hC, hyC⟩ := hy'
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact absurd hyC h2
        · exact ⟨C, hC', hyC⟩
      exact bandRankAux_inj hidx (off + B.card) rest hpw_rest hrest1 hrest2 heq

omit [Fintype α] in
/-- Membership in the `i`-th band pins `bandRankAux` to `[off + prefix, off + prefix + B.card)`. -/
private theorem bandRankAux_mem_prefix (idx : α → ℕ) {y : α} {off : ℕ}
    {bs1 bs2 : List (Finset α)} {B : Finset α}
    (hnot : ∀ C ∈ bs1, y ∉ C) (hy : y ∈ B) :
    off + (bs1.map Finset.card).sum ≤ bandRankAux idx y off (bs1 ++ B :: bs2) ∧
    bandRankAux idx y off (bs1 ++ B :: bs2) < off + (bs1.map Finset.card).sum + B.card := by
  induction bs1 generalizing off with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.sum_nil, add_zero, bandRankAux, if_pos hy]
    have hlt := posInBand_lt idx hy
    omega
  | cons C rest ih =>
    have hny : y ∉ C := hnot C (List.mem_cons_self ..)
    have hnot' : ∀ D ∈ rest, y ∉ D := fun D hD => hnot D (List.mem_cons_of_mem C hD)
    simp only [List.cons_append, bandRankAux, if_neg hny, List.map_cons, List.sum_cons]
    have h := ih (off := off + C.card) hnot'
    omega

/-- Build a computable deterministic `GraphProfile G` from a pairwise-disjoint band decomposition
of each vertex's neighbourhood, ordered by strictly increasing `idx` inside each band. -/
def graphProfileOfBands (G : SimpleGraph α) [DecidableRel G.Adj]
    (idx : α → ℕ) (hidx : Function.Injective idx)
    (bands : α → List (Finset α))
    (hpw : ∀ x, (bands x).Pairwise Disjoint)
    (hcover : ∀ x y, G.Adj x y ↔ ∃ B ∈ bands x, y ∈ B)
    (hsum : ∀ x, ((bands x).map Finset.card).sum = G.degree x) : GraphProfile G where
  rank x y := if y = x then G.degree x + 1 else bandRankAux idx y 1 (bands x)
  rank_pos x y hxy := by
    have hne : y ≠ x := fun h => G.loopless x (h ▸ hxy)
    rw [if_neg hne]
    exact (bandRankAux_bounds idx y 1 (bands x) ((hcover x y).mp hxy)).1
  rank_le x y hxy := by
    have hne : y ≠ x := fun h => G.loopless x (h ▸ hxy)
    rw [if_neg hne]
    have hlt := (bandRankAux_bounds idx y 1 (bands x) ((hcover x y).mp hxy)).2
    rw [hsum x] at hlt
    omega
  rank_inj x y y' hxy hxy' heq := by
    have hne : y ≠ x := fun h => G.loopless x (h ▸ hxy)
    have hne' : y' ≠ x := fun h => G.loopless x (h ▸ hxy')
    rw [if_neg hne, if_neg hne'] at heq
    exact bandRankAux_inj hidx 1 (bands x) (hpw x) ((hcover x y).mp hxy) ((hcover x y').mp hxy') heq
  rank_self x := by simp

theorem graphProfileOfBands_mem_band {G : SimpleGraph α} [DecidableRel G.Adj]
    {idx : α → ℕ} {hidx : Function.Injective idx}
    {bands : α → List (Finset α)}
    {hpw : ∀ x, (bands x).Pairwise Disjoint}
    {hcover : ∀ x y, G.Adj x y ↔ ∃ B ∈ bands x, y ∈ B}
    {hsum : ∀ x, ((bands x).map Finset.card).sum = G.degree x}
    {x y : α} {bs1 bs2 : List (Finset α)} {B : Finset α}
    (heq : bands x = bs1 ++ B :: bs2) (hy : y ∈ B) :
    1 + (bs1.map Finset.card).sum ≤
      (graphProfileOfBands G idx hidx bands hpw hcover hsum).rank x y ∧
    (graphProfileOfBands G idx hidx bands hpw hcover hsum).rank x y <
      1 + (bs1.map Finset.card).sum + B.card := by
  have hadj : G.Adj x y := (hcover x y).mpr ⟨B, heq ▸ by simp, hy⟩
  have hne : y ≠ x := fun h => G.loopless x (h ▸ hadj)
  have hnot : ∀ C ∈ bs1, y ∉ C := by
    intro C hC hyC
    have hpw' := hpw x
    rw [heq, List.pairwise_append] at hpw'
    exact Finset.disjoint_left.mp (hpw'.2.2 C hC B (List.mem_cons_self ..)) hyC hy
  show 1 + (bs1.map Finset.card).sum ≤ (if y = x then G.degree x + 1 else bandRankAux idx y 1 (bands x)) ∧
       (if y = x then G.degree x + 1 else bandRankAux idx y 1 (bands x)) < 1 + (bs1.map Finset.card).sum + B.card
  rw [if_neg hne, heq]
  exact bandRankAux_mem_prefix idx hnot hy

/-- If `bands x` is pairwise disjoint and covers `G.Adj x`, then `G.degree x` equals the sum of
the band cardinalities. -/
theorem degree_eq_sum_bands {G : SimpleGraph α} [DecidableRel G.Adj]
    (bands : α → List (Finset α))
    (hpw : ∀ x, (bands x).Pairwise Disjoint)
    (hcover : ∀ x y, G.Adj x y ↔ ∃ B ∈ bands x, y ∈ B) (x : α) :
    ((bands x).map Finset.card).sum = G.degree x := by
  have hfold : ∀ (bs : List (Finset α)), bs.Pairwise Disjoint →
      (bs.foldr (· ∪ ·) ∅).card = (bs.map Finset.card).sum := by
    intro bs
    induction bs with
    | nil => intro _; simp
    | cons B rest ih =>
      intro h
      rw [List.pairwise_cons] at h
      have hdisj : Disjoint B (rest.foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]
        intro a haB haR
        have hmem : ∀ (l : List (Finset α)), a ∈ l.foldr (· ∪ ·) ∅ → ∃ C ∈ l, a ∈ C := by
          intro l
          induction l with
          | nil => simp
          | cons C cs ihc =>
            intro hmem
            rcases Finset.mem_union.mp hmem with hC | hcs
            · exact ⟨C, List.mem_cons_self .., hC⟩
            · obtain ⟨D, hD, haD⟩ := ihc hcs
              exact ⟨D, List.mem_cons_of_mem _ hD, haD⟩
        obtain ⟨C, hC, haC⟩ := hmem rest haR
        exact Finset.disjoint_left.mp (h.1 C hC) haB haC
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [Finset.card_union_of_disjoint hdisj, ih h.2]
  have hmem_fold : ∀ (bs : List (Finset α)) (y : α),
      y ∈ bs.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ bs, y ∈ B := by
    intro bs y
    induction bs with
    | nil => simp
    | cons B rest ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]
  rw [← hfold (bands x) (hpw x), SimpleGraph.degree]
  congr 1
  ext y
  rw [hmem_fold, SimpleGraph.mem_neighborFinset, hcover]

end RankOfBands

/-! ### Generic cyclic interval cover lemma -/

section CyclicCover

/-- Prefix sum of `d : Fin r → ℕ` before index `i`. -/
def prefixSum {r : ℕ} (d : Fin r → ℕ) (i : Fin r) : ℕ :=
  (Finset.univ.filter (fun j : Fin r => j.val < i.val)).sum d

private theorem prefixSum_mono {r : ℕ} (d : Fin r → ℕ) {i j : Fin r} (hij : i.val < j.val) :
    prefixSum d i + d i ≤ prefixSum d j := by
  have hsub : insert i (Finset.univ.filter (fun t : Fin r => t.val < i.val)) ⊆
      Finset.univ.filter (fun t : Fin r => t.val < j.val) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    · have hlt := (Finset.mem_filter.mp ht').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hni : i ∉ Finset.univ.filter (fun t : Fin r => t.val < i.val) := by simp
  have hle := Finset.sum_le_sum_of_subset (f := d) hsub
  rw [Finset.sum_insert hni] at hle
  unfold prefixSum
  simpa only [add_comm] using hle

private theorem prefixSum_add_le_total {r : ℕ} (d : Fin r → ℕ) (i : Fin r) :
    prefixSum d i + d i ≤ Finset.univ.sum d := by
  have hsub : insert i (Finset.univ.filter (fun t : Fin r => t.val < i.val)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hni : i ∉ Finset.univ.filter (fun t : Fin r => t.val < i.val) := by simp
  have hle := Finset.sum_le_sum_of_subset (f := d) hsub
  rw [Finset.sum_insert hni] at hle
  unfold prefixSum
  simpa only [add_comm] using hle

/-- Every `n < ∑ i, d i` falls in a unique interval `[prefixSum d i, prefixSum d i + d i)`. -/
private theorem exists_unique_interval {r : ℕ} (d : Fin r → ℕ) {n : ℕ}
    (hn : n < Finset.univ.sum d) :
    ∃ (i : Fin r) (s : ℕ), s < d i ∧ prefixSum d i + s = n := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i => prefixSum d i ≤ n)
  have h0 : ∃ i : Fin r, i ∈ S := by
    by_cases hr : r = 0
    · subst hr; simp at hn
    · refine ⟨⟨0, Nat.pos_of_ne_zero hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [prefixSum]
  obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (fun j => j.val) h0
  have hpi : prefixSum d i ≤ n := (Finset.mem_filter.mp hiS).2
  have hlt : n < prefixSum d i + d i := by
    by_cases hlast : i.val + 1 = r
    · have hcov : Finset.univ = insert i (Finset.univ.filter (fun j : Fin r => j.val < i.val)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        have hj := j.isLt
        by_cases hji : j.val = i.val
        · left; exact Fin.ext hji
        · right; omega
      have hni : i ∉ Finset.univ.filter (fun j : Fin r => j.val < i.val) := by simp
      rw [hcov, Finset.sum_insert hni] at hn
      unfold prefixSum
      simpa only [add_comm] using hn
    · let i1 : Fin r := ⟨i.val + 1, by omega⟩
      have hpeq : prefixSum d i1 = prefixSum d i + d i := by
        have hcov : Finset.univ.filter (fun j : Fin r => j.val < i1.val) =
            insert i (Finset.univ.filter (fun j : Fin r => j.val < i.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i1]
          constructor
          · intro hlt'
            by_cases hji : j.val = i.val
            · left; exact Fin.ext hji
            · right; omega
          · rintro (rfl | hlt') <;> omega
        have hni : i ∉ Finset.univ.filter (fun j : Fin r => j.val < i.val) := by simp
        dsimp only [prefixSum]
        rw [hcov, Finset.sum_insert hni, add_comm]
      by_contra hge
      have hi1S : i1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hle := himax i1 hi1S
      dsimp only [i1] at hle
      omega
  exact ⟨i, n - prefixSum d i, by omega, by omega⟩

/-- Cyclic interval hit predicate: row `i` hits column `x : Fin m`. -/
def cyclicHit {r m : ℕ} (d : Fin r → ℕ) (i : Fin r) (x : Fin m) : Prop :=
  ∃ s < d i, (prefixSum d i + s) % m = x.val

instance {r m : ℕ} (d : Fin r → ℕ) : DecidableRel (cyclicHit (m := m) d) :=
  fun i x => by unfold cyclicHit; infer_instance

/-- Every row `i` hits exactly `d i` columns when `d i ≤ m`. -/
theorem card_cyclicHit_row {r m : ℕ} (hm : 0 < m) (d : Fin r → ℕ)
    (i : Fin r) (hd : d i ≤ m) :
    (Finset.univ.filter (fun x : Fin m => cyclicHit d i x)).card = d i := by
  symm
  rw [← Fintype.card_fin (d i)]
  refine Finset.card_bij (fun (s : Fin (d i)) _ => ⟨(prefixSum d i + s.val) % m, Nat.mod_lt _ hm⟩) ?_ ?_ ?_
  · intro s _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.val, s.isLt, rfl⟩
  · intro s1 _ s2 _ h
    have hv : (prefixSum d i + s1.val) % m = (prefixSum d i + s2.val) % m := congrArg Fin.val h
    have h1 := s1.isLt
    have h2 := s2.isLt
    have hdiv1 := Nat.div_add_mod (prefixSum d i + s1.val) m
    have hdiv2 := Nat.div_add_mod (prefixSum d i + s2.val) m
    set q1 := (prefixSum d i + s1.val) / m
    set q2 := (prefixSum d i + s2.val) / m
    have hq_eq : q1 = q2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : m * (q1 + 1) ≤ m * q2 := Nat.mul_le_mul_left m hlt
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · have : m * (q2 + 1) ≤ m * q1 := Nat.mul_le_mul_left m hgt
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
    rw [hq_eq] at hdiv1
    exact Fin.ext (by omega)
  · intro x hx
    obtain ⟨s, hs, hmod⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨⟨s, hs⟩, Finset.mem_univ _, Fin.ext hmod⟩

/-- Every column `x : Fin m` is hit by exactly `k` rows when `∀ i, d i ≤ m` and `∑ i, d i = k * m`. -/
theorem card_cyclicHit_col {r m k : ℕ} (d : Fin r → ℕ)
    (hd : ∀ i, d i ≤ m) (hsum : Finset.univ.sum d = k * m) (x : Fin m) :
    (Finset.univ.filter (fun i : Fin r => cyclicHit d i x)).card = k := by
  have huniq : ∀ q : Fin k, ∃ i : Fin r, ∃ s < d i, prefixSum d i + s = q.val * m + x.val := by
    intro q
    have hlt : q.val * m + x.val < Finset.univ.sum d := by
      rw [hsum]
      have hq : q.val + 1 ≤ k := q.isLt
      have hx : x.val < m := x.isLt
      have hmul : (q.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hq
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    exact exists_unique_interval d hlt
  choose f hf_s hf_lt hf_eq using huniq
  symm
  rw [← Fintype.card_fin k]
  refine Finset.card_bij (fun q _ => f q) ?_ ?_ ?_
  · intro q _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_s q, hf_lt q, ?_⟩
    rw [hf_eq q, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt]
  · intro q1 _ q2 _ heq
    dsimp only at heq
    have h1 := hf_eq q1
    have h2 := hf_eq q2
    have hs1 := hf_lt q1
    rw [heq] at h1 hs1
    have hs2 := hf_lt q2
    have hd2 := hd (f q2)
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q1.val + 1) * m ≤ q2.val * m := Nat.mul_le_mul_right m hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have : (q2.val + 1) * m ≤ q1.val * m := Nat.mul_le_mul_right m hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  · intro i hi
    obtain ⟨s, hs, hmod⟩ := (Finset.mem_filter.mp hi).2
    let n := prefixSum d i + s
    have hn_lt : n < k * m := by
      have hle := prefixSum_add_le_total d i
      omega
    have hq_lt : n / m < k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    let q : Fin k := ⟨n / m, hq_lt⟩
    refine ⟨q, Finset.mem_univ _, ?_⟩
    dsimp only
    have hnq : q.val * m + x.val = n := by
      have hdiv := Nat.div_add_mod n m
      dsimp only [q, n] at hdiv ⊢
      rw [hmod, mul_comm] at hdiv
      exact hdiv
    have hfq := hf_eq q
    rw [hnq] at hfq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hle := prefixSum_mono d hlt
      have := hf_lt q
      dsimp only [n] at hfq
      omega
    · have hle := prefixSum_mono d hgt
      have := hf_lt q
      dsimp only [n] at hfq
      omega

end CyclicCover

namespace SmallTight

/-- Vertices of the `6k - 9` graph (`k ≥ 4`):
3 party vertices, `k - 1` trap-0 pairs `(a0, w0)`, `k - 2` trap-2 pairs `(a2, w2)`,
and `2k - 6` ordinary pads `o`. -/
abbrev V (k : ℕ) : Type :=
  Fin 3 ⊕ Fin (k - 1) ⊕ Fin (k - 1) ⊕ Fin (k - 2) ⊕ Fin (k - 2) ⊕ Fin (2 * k - 6)

abbrev b {k : ℕ} (r : Fin 3) : V k := .inl r
abbrev a0 {k : ℕ} (j : Fin (k - 1)) : V k := .inr (.inl j)
abbrev w0 {k : ℕ} (j : Fin (k - 1)) : V k := .inr (.inr (.inl j))
abbrev a2 {k : ℕ} (j : Fin (k - 2)) : V k := .inr (.inr (.inr (.inl j)))
abbrev w2 {k : ℕ} (j : Fin (k - 2)) : V k := .inr (.inr (.inr (.inr (.inl j))))
abbrev o  {k : ℕ} (j : Fin (2 * k - 6)) : V k := .inr (.inr (.inr (.inr (.inr j))))

theorem card_V {k : ℕ} (hk : 4 ≤ k) : Fintype.card (V k) = 6 * k - 9 := by
  simp only [V, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Pad predicate (everything outside the 3-party). -/
def isPad {k : ℕ} : V k → Prop
  | .inl _ => False
  | .inr _ => True

instance {k : ℕ} : DecidablePred (isPad (k := k)) := fun x =>
  match x with | .inl _ => isFalse id | .inr _ => isTrue trivial

/-- Mate involution on pads (and identity on party vertices). -/
def mate {k : ℕ} : V k → V k
  | .inl r => .inl r
  | .inr (.inl j) => w0 j
  | .inr (.inr (.inl j)) => a0 j
  | .inr (.inr (.inr (.inl j))) => w2 j
  | .inr (.inr (.inr (.inr (.inl j)))) => a2 j
  | .inr (.inr (.inr (.inr (.inr j)))) =>
      o ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by
        have hj := j.isLt
        split_ifs <;> omega⟩

theorem mate_invol {k : ℕ} (x : V k) : mate (mate x) = x := by
  rcases x with r | j | j | j | j | j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [mate]
    congr 1; apply Fin.ext; dsimp only
    have hj := j.isLt
    split_ifs <;> omega

theorem mate_ne {k : ℕ} {x : V k} (hx : isPad x) : mate x ≠ x := by
  rcases x with r | j | j | j | j | j
  · exact False.elim hx
  · simp [mate]
  · simp [mate]
  · simp [mate]
  · simp [mate]
  · simp only [mate, ne_eq, Sum.inr.injEq]
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    split_ifs at hv <;> omega

theorem isPad_mate {k : ℕ} {x : V k} (hx : isPad x) : isPad (mate x) := by
  rcases x with r | j | j | j | j | j
  · exact False.elim hx
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

/-- Index of a `W`-vertex (`W0` = `0..k-2`, `W2` = `k-1..2k-4`) in `0..2k-4`. -/
def Widx {k : ℕ} : V k → Option (Fin (2 * k - 3))
  | .inr (.inr (.inl j)) => some ⟨j.val, by have := j.isLt; omega⟩
  | .inr (.inr (.inr (.inr (.inl j)))) => some ⟨k - 1 + j.val, by have := j.isLt; omega⟩
  | _ => none

/-- Index of a `T`-vertex (`T0` = `0..k-2`, `T2` = `k-1..2k-4`) in `Fin (2 * k - 3)`. -/
def Tidx {k : ℕ} : V k → Option (Fin (2 * k - 3))
  | .inr (.inl j) => some ⟨j.val, by have := j.isLt; omega⟩
  | .inr (.inr (.inr (.inl j))) => some ⟨k - 1 + j.val, by have := j.isLt; omega⟩
  | _ => none

/-- Explicit closed-form `T0 → W2` directed edges. -/
def t0ToW2 (k : ℕ) (i : Fin (k - 1)) (j : Fin (k - 2)) : Prop :=
  if k = 4 then
    (i.val = 0 ∧ (j.val = 0 ∨ j.val = 1)) ∨ (i.val = 1 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 1)
  else
    (i.val = 0 ∧ j.val = k - 4) ∨ ((i.val = 1 ∨ i.val = 2 ∨ i.val = 3) ∧ j.val = k - 3)

instance (k : ℕ) : DecidableRel (t0ToW2 k) := fun i j => by unfold t0ToW2; infer_instance

/-- Explicit closed-form `T2 → W0` directed edges. -/
def t2ToW0 (k : ℕ) (i : Fin (k - 2)) (j : Fin (k - 1)) : Prop :=
  if k = 4 then
    (i.val = 0 ∧ (j.val = 0 ∨ j.val = 1)) ∨ (i.val = 1 ∧ j.val = 0)
  else
    ((i.val = 0 ∨ i.val = 1) ∧ (j.val = 0 ∨ j.val = 1)) ∨
    (2 ≤ i.val ∧ i.val ≤ k - 4 ∧ j.val = i.val)

instance (k : ℕ) : DecidableRel (t2ToW0 k) := fun i j => by unfold t2ToW0; infer_instance

/-- Number of out-edges from each `T`-vertex (`0..k-2` = `T0`, `k-1..2k-4` = `T2`) to `O`. -/
def dT (k : ℕ) (i : Fin (2 * k - 3)) : ℕ :=
  if k = 4 then
    if i.val = 0 then 1
    else if i.val < 3 then 2
    else if i.val = 3 then 1
    else 2
  else
    if i.val < 4 then k - 2
    else if i.val < k - 1 then k - 1
    else if i.val < k + 1 then k - 3
    else if i.val < 2 * k - 4 then k - 2
    else k - 1

/-- Directed `O → W` edge: `o j → W t` iff `∃ s < k - 1, (1 + j + s) % (2k - 3) = t`. -/
def oToW (k : ℕ) (j : Fin (2 * k - 6)) (t : Fin (2 * k - 3)) : Prop :=
  (1 + j.val ≤ t.val ∧ t.val < 1 + j.val + (k - 1)) ∨
  (1 + j.val ≤ t.val + (2 * k - 3) ∧ t.val + (2 * k - 3) < 1 + j.val + (k - 1))

instance (k : ℕ) : DecidableRel (oToW k) := fun j t => by unfold oToW; infer_instance

/-- Directed `W → W` edge: strictly decreasing (`t = i - 1` for `i ≥ 1`, and `t = i - (k - 1)` for `i ≥ k + 1`). -/
def wToW (k : ℕ) (i t : Fin (2 * k - 3)) : Prop :=
  (1 ≤ i.val ∧ t.val = i.val - 1) ∨ (k + 1 ≤ i.val ∧ t.val = i.val - (k - 1))

instance (k : ℕ) : DecidableRel (wToW k) := fun i t => by unfold wToW; infer_instance

/-- Directed pad-to-pad non-mate top-`k` edge predicate `padOut`. -/
def padOut (k : ℕ) : V k → V k → Prop
  | .inr (.inr (.inl i)), .inr (.inl j) => i ≠ j                                         -- W0 → T0
  | .inr (.inr (.inr (.inr (.inl i)))), .inr (.inr (.inr (.inl j))) => i ≠ j             -- W2 → T2
  | .inr (.inl i), .inr (.inr (.inr (.inr (.inl j)))) => t0ToW2 k i j                    -- T0 → W2
  | .inr (.inr (.inr (.inl i))), .inr (.inr (.inl j)) => t2ToW0 k i j                   -- T2 → W0
  | .inr (.inl i), .inr (.inr (.inr (.inr (.inr x)))) =>
      cyclicHit (dT k) ⟨i.val, by have := i.isLt; omega⟩ x                               -- T0 → O
  | .inr (.inr (.inr (.inl i))), .inr (.inr (.inr (.inr (.inr x)))) =>
      cyclicHit (dT k) ⟨k - 1 + i.val, by have := i.isLt; omega⟩ x                       -- T2 → O
  | .inr (.inr (.inr (.inr (.inr j)))), .inr (.inr (.inl t)) =>
      oToW k j ⟨t.val, by have := t.isLt; omega⟩                                         -- O → W0
  | .inr (.inr (.inr (.inr (.inr j)))), .inr (.inr (.inr (.inr (.inl t)))) =>
      oToW k j ⟨k - 1 + t.val, by have := t.isLt; omega⟩                                 -- O → W2
  | .inr (.inr (.inl i)), .inr (.inr (.inl t)) =>
      wToW k ⟨i.val, by have := i.isLt; omega⟩ ⟨t.val, by have := t.isLt; omega⟩         -- W0 → W0
  | .inr (.inr (.inl i)), .inr (.inr (.inr (.inr (.inl t)))) =>
      wToW k ⟨i.val, by have := i.isLt; omega⟩ ⟨k - 1 + t.val, by have := t.isLt; omega⟩ -- W0 → W2
  | .inr (.inr (.inr (.inr (.inl i)))), .inr (.inr (.inl t)) =>
      wToW k ⟨k - 1 + i.val, by have := i.isLt; omega⟩ ⟨t.val, by have := t.isLt; omega⟩ -- W2 → W0
  | .inr (.inr (.inr (.inr (.inl i)))), .inr (.inr (.inr (.inr (.inl t)))) =>
      wToW k ⟨k - 1 + i.val, by have := i.isLt; omega⟩ ⟨k - 1 + t.val, by have := t.isLt; omega⟩ -- W2 → W2
  | _, _ => False

instance (k : ℕ) : DecidableRel (padOut k) := fun x y => by
  rcases x with _ | _ | _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ | _ | _ <;>
    unfold padOut <;> infer_instance

/-- `padOut` is strictly asymmetric (no mutual top-`k` pad edges and no self-loops). -/
theorem padOut_asym {k : ℕ} (_hk : 4 ≤ k) {x y : V k} (h1 : padOut k x y) (h2 : padOut k y x) :
    False := by
  rcases x with r | i | i | i | i | i <;> rcases y with s | j | j | j | j | j <;>
    simp only [padOut] at h1 h2
  all_goals (unfold wToW at h1 h2; dsimp only at h1 h2; omega)

/-- `padOut` never connects mates. -/
theorem padOut_ne_mate {k : ℕ} {x y : V k} (h : padOut k x y) : y ≠ mate x := by
  rcases x with r | i | i | i | i | i <;> rcases y with s | j | j | j | j | j <;>
    simp only [padOut, mate, ne_eq, Sum.inr.injEq, Sum.inl.injEq] at h ⊢
  all_goals intro heq; try (cases heq; exact h rfl)
  all_goals cases heq

/-- `padOut` is irreflexive. -/
theorem padOut_irrefl {k : ℕ} (hk : 4 ≤ k) (x : V k) : ¬ padOut k x x :=
  fun h => padOut_asym hk h h

/-- Party-to-pad edges: `partyPad k r x` holds when party vertex `b r` is adjacent to pad `x`. -/
def partyPad (k : ℕ) (r : Fin 3) : V k → Prop
  | .inr (.inl j) =>
      r = 0 ∨ (r = 1 ∧ j.val = k - 2) ∨ (r = 2 ∧ j.val < k - 2)
  | .inr (.inr (.inl j)) =>
      (r = 0 ∧ j.val = 0) ∨ r = 1
  | .inr (.inr (.inr (.inl _))) => True
  | .inr (.inr (.inr (.inr (.inl j)))) =>
      r = 2 ∧ (j.val = 0 ∨ j.val = 1)
  | _ => False

instance (k : ℕ) : DecidableRel (partyPad k) := fun r x => by
  rcases x with _ | _ | _ | _ | _ | _ <;> unfold partyPad <;> infer_instance

/-- The `R`-edge predicate (pads ranking a party vertex in their top `k`):
`w0 0 → b 0`, `w2 0 → b 2`, `w2 1 → b 2`. -/
def isREdge (k : ℕ) (x : V k) (r : Fin 3) : Prop :=
  match x with
  | .inr (.inr (.inl j)) => r = 0 ∧ j.val = 0
  | .inr (.inr (.inr (.inr (.inl j)))) => r = 2 ∧ (j.val = 0 ∨ j.val = 1)
  | _ => False

instance (k : ℕ) : DecidableRel (isREdge k) := fun x r => by
  rcases x with _ | _ | _ | _ | _ | _ <;> unfold isREdge <;> infer_instance

/-- The acceptability graph `SmallTight.G k` on `6k - 9` vertices (`k ≥ 4`). -/
def G (k : ℕ) : SimpleGraph (V k) where
  Adj x y :=
    match x, y with
    | .inl r, .inl s => r ≠ s
    | .inl r, .inr p => partyPad k r (.inr p)
    | .inr p, .inl r => partyPad k r (.inr p)
    | .inr p, .inr q =>
        (.inr q = mate (.inr p)) ∨ padOut k (.inr p) (.inr q) ∨ padOut k (.inr q) (.inr p)
  symm x y h := by
    rcases x with r | p <;> rcases y with s | q
    · exact h.symm
    · exact h
    · exact h
    · rcases h with hm | h1 | h2
      · left; rw [hm, mate_invol]
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h2)
  loopless x h := by
    rcases x with r | p
    · exact h rfl
    · rcases h with hm | h1 | h2
      · exact mate_ne (x := .inr p) trivial hm.symm
      · rcases p with j | j | j | j | j <;> simp only [padOut] at h1
        all_goals (unfold wToW at h1; dsimp only at h1; omega)
      · rcases p with j | j | j | j | j <;> simp only [padOut] at h2
        all_goals (unfold wToW at h2; dsimp only at h2; omega)

instance (k : ℕ) : DecidableRel (G k).Adj := fun x y => by
  rcases x with _ | _ <;> rcases y with _ | _ <;> dsimp only [G] <;> infer_instance

/-! #### Exact degree counts for each directed layer -/

/-- Helper: count of `Fin n` elements in `[lo, hi)`. -/
private theorem card_fin_filter_Ico (n lo hi : ℕ) (hhi : hi ≤ n) :
    (Finset.univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi)).card = hi - lo := by
  rw [← Fintype.card_fin (hi - lo)]
  refine Finset.card_bij (fun (i : Fin n) hi' =>
      ⟨i.val - lo, by obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi').2; omega⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i1 hi1 i2 hi2 h
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    have hv : i1.val - lo = i2.val - lo := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro m _
    have hm := m.isLt
    refine ⟨⟨lo + m.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Fin.ext (by dsimp only; omega)⟩ <;> (dsimp only; omega)

private theorem sum_ite_one_zero {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.sum fun x : α => if P x then (1 : ℕ) else 0) = (Finset.univ.filter P).card := by
  rw [← Finset.sum_filter]
  simp

/-- Helper: count of `Fin n` elements equal to `c` (when `c < n`). -/
private theorem card_fin_filter_eq (n c : ℕ) (hc : c < n) :
    (Finset.univ.filter (fun i : Fin n => i.val = c)).card = 1 := by
  have heq : Finset.univ.filter (fun i : Fin n => i.val = c) = {⟨c, hc⟩} := by
    ext i; simp [Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private theorem card_fin_filter_eq_two (n c1 c2 : ℕ) (h1 : c1 < n) (h2 : c2 < n) (hne : c1 ≠ c2) :
    (Finset.univ.filter (fun i : Fin n => i.val = c1 ∨ i.val = c2)).card = 2 := by
  have heq : Finset.univ.filter (fun i : Fin n => i.val = c1 ∨ i.val = c2) =
      {⟨c1, h1⟩, ⟨c2, h2⟩} := by
    ext i; simp [Fin.ext_iff]
  rw [heq, Finset.card_pair (by intro h; exact hne (congrArg Fin.val h))]

private theorem card_fin_filter_eq_three (n c1 c2 c3 : ℕ)
    (h1 : c1 < n) (h2 : c2 < n) (h3 : c3 < n) (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) :
    (Finset.univ.filter (fun i : Fin n => i.val = c1 ∨ i.val = c2 ∨ i.val = c3)).card = 3 := by
  have heq : Finset.univ.filter (fun i : Fin n => i.val = c1 ∨ i.val = c2 ∨ i.val = c3) =
      insert ⟨c1, h1⟩ {⟨c2, h2⟩, ⟨c3, h3⟩} := by
    ext i; simp [Fin.ext_iff]
  rw [heq, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h; exact h23 (congrArg Fin.val h)
  · simp [Fin.ext_iff, h12, h13]

private theorem dT_le {k : ℕ} (hk : 4 ≤ k) (i : Fin (2 * k - 3)) : dT k i ≤ 2 * k - 6 := by
  unfold dT
  split_ifs <;> omega

private theorem dT_sum {k : ℕ} (hk : 4 ≤ k) : Finset.univ.sum (dT k) = k * (2 * k - 6) := by
  by_cases hk4 : k = 4
  · subst hk4
    decide
  · have hk5 : 5 ≤ k := by omega
    have hadd : ∀ i : Fin (2 * k - 3),
        dT k i + (if k - 1 ≤ i.val ∧ i.val < k + 1 then 1 else 0) =
        (k - 2) + (if 4 ≤ i.val ∧ i.val < k - 1 then 1 else 0) +
        (if i.val = 2 * k - 4 then 1 else 0) := by
      intro i; have hi := i.isLt; unfold dT; rw [if_neg hk4]; split_ifs <;> omega
    have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hadd i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, sum_ite_one_zero] at hsum_eq
    rw [card_fin_filter_Ico (2 * k - 3) (k - 1) (k + 1) (by omega),
        card_fin_filter_Ico (2 * k - 3) 4 (k - 1) (by omega),
        card_fin_filter_eq (2 * k - 3) (2 * k - 4) (by omega)] at hsum_eq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk5
    have h1 : 2 * (5 + m) - 3 = 7 + 2 * m := by omega
    have h2 : 5 + m - 2 = 3 + m := by omega
    have h3 : 5 + m - 1 - 4 = m := by omega
    have h4 : 2 * (5 + m) - 6 = 4 + 2 * m := by omega
    have h5 : 5 + m + 1 - (5 + m - 1) = 2 := by omega
    have hm1 : (2 * (5 + m) - 3) * (5 + m - 2) + (5 + m - 1 - 4) + 1 =
        (5 + m) * (2 * (5 + m) - 6) + 2 := by
      rw [h1, h2, h3, h4]
      simp only [Nat.add_mul, Nat.mul_add]
      have hsq : 2 * m * m = m * (2 * m) := by
        rw [Nat.mul_assoc, Nat.mul_comm 2 (m * m), ← Nat.mul_assoc, Nat.mul_comm m 2]
        ac_rfl
      omega
    rw [h5] at hsum_eq
    have hsum_eq' : Finset.univ.sum (dT (5 + m)) + 2 =
        (2 * (5 + m) - 3) * (5 + m - 2) + (5 + m - 1 - 4) + 1 := by
      simpa only [Nat.add_assoc] using hsum_eq
    omega

/-- Exact out-degree of `o j` into `W` (`= k - 1`). -/
private theorem oToW_out_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (2 * k - 6)) :
    (Finset.univ.filter (fun t : Fin (2 * k - 3) => oToW k j t)).card = k - 1 := by
  have hj := j.isLt
  have hsub : ∀ t : Fin (2 * k - 3), oToW k j t ↔
      (1 + j.val ≤ t.val ∧ t.val < min (2 * k - 3) (1 + j.val + (k - 1))) ∨
      (t.val < (1 + j.val + (k - 1)) - (2 * k - 3)) := by
    intro t; have ht := t.isLt; unfold oToW; omega
  have heq : Finset.univ.filter (fun t : Fin (2 * k - 3) => oToW k j t) =
      Finset.univ.filter (fun t : Fin (2 * k - 3) => 1 + j.val ≤ t.val ∧ t.val < min (2 * k - 3) (1 + j.val + (k - 1))) ∪
      Finset.univ.filter (fun t : Fin (2 * k - 3) => 0 ≤ t.val ∧ t.val < (1 + j.val + (k - 1)) - (2 * k - 3)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Nat.zero_le]
    exact hsub t
  have hdisj : Disjoint
      (Finset.univ.filter (fun t : Fin (2 * k - 3) => 1 + j.val ≤ t.val ∧ t.val < min (2 * k - 3) (1 + j.val + (k - 1))))
      (Finset.univ.filter (fun t : Fin (2 * k - 3) => 0 ≤ t.val ∧ t.val < (1 + j.val + (k - 1)) - (2 * k - 3))) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    have h1 := (Finset.mem_filter.mp ht1).2
    have h2 := (Finset.mem_filter.mp ht2).2
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj,
      card_fin_filter_Ico (2 * k - 3) (1 + j.val) (min (2 * k - 3) (1 + j.val + (k - 1))) (by omega),
      card_fin_filter_Ico (2 * k - 3) 0 ((1 + j.val + (k - 1)) - (2 * k - 3)) (by omega)]
  omega

/-- Exact in-degree of `W t` from `O` via our 2-interval `Ico` formula. -/
private theorem oToW_in_card {k : ℕ} (hk : 4 ≤ k) (t : Fin (2 * k - 3)) :
    (Finset.univ.filter (fun j : Fin (2 * k - 6) => oToW k j t)).card =
      (min (2 * k - 6) t.val - (t.val + 1 - k)) + ((2 * k - 6) - (t.val + k - 2)) := by
  have ht := t.isLt
  have hiff : ∀ j : Fin (2 * k - 6), oToW k j t ↔
      (t.val + 1 - k ≤ j.val ∧ j.val < min (2 * k - 6) t.val) ∨
      (t.val + k - 2 ≤ j.val ∧ j.val < 2 * k - 6) := by
    intro j; have hj := j.isLt; unfold oToW; omega
  have heq : Finset.univ.filter (fun j : Fin (2 * k - 6) => oToW k j t) =
      Finset.univ.filter (fun j : Fin (2 * k - 6) => t.val + 1 - k ≤ j.val ∧ j.val < min (2 * k - 6) t.val) ∪
      Finset.univ.filter (fun j : Fin (2 * k - 6) => t.val + k - 2 ≤ j.val ∧ j.val < 2 * k - 6) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact hiff j
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin (2 * k - 6) => t.val + 1 - k ≤ j.val ∧ j.val < min (2 * k - 6) t.val))
      (Finset.univ.filter (fun j : Fin (2 * k - 6) => t.val + k - 2 ≤ j.val ∧ j.val < 2 * k - 6)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj,
      card_fin_filter_Ico (2 * k - 6) (t.val + 1 - k) (min (2 * k - 6) t.val) (by omega),
      card_fin_filter_Ico (2 * k - 6) (t.val + k - 2) (2 * k - 6) (by omega)]

/-- Exact out-degree of `W i` inside `W`. -/
private theorem wToW_out_card {k : ℕ} (hk : 4 ≤ k) (i : Fin (2 * k - 3)) :
    (Finset.univ.filter (fun t : Fin (2 * k - 3) => wToW k i t)).card =
      if i.val = 0 then 0 else if i.val ≤ k then 1 else 2 := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [if_pos h0]
    have hE : Finset.univ.filter (fun t : Fin (2 * k - 3) => wToW k i t) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      unfold wToW; omega
    rw [hE, Finset.card_empty]
  · rw [if_neg h0]
    by_cases hle : i.val ≤ k
    · rw [if_pos hle]
      have heq : Finset.univ.filter (fun t : Fin (2 * k - 3) => wToW k i t) =
          Finset.univ.filter (fun t : Fin (2 * k - 3) => t.val = i.val - 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold wToW; omega
      rw [heq, card_fin_filter_eq (2 * k - 3) (i.val - 1) (by omega)]
    · rw [if_neg hle]
      have heq : Finset.univ.filter (fun t : Fin (2 * k - 3) => wToW k i t) =
          Finset.univ.filter (fun t : Fin (2 * k - 3) => t.val = i.val - 1 ∨ t.val = i.val - (k - 1)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold wToW; omega
      rw [heq, card_fin_filter_eq_two (2 * k - 3) (i.val - 1) (i.val - (k - 1)) (by omega) (by omega) (by omega)]

/-- Exact in-degree of `W t` from `W`. -/
private theorem wToW_in_card {k : ℕ} (hk : 4 ≤ k) (t : Fin (2 * k - 3)) :
    (Finset.univ.filter (fun i : Fin (2 * k - 3) => wToW k i t)).card =
      (if t.val < 2 * k - 4 then 1 else 0) + (if 2 ≤ t.val ∧ t.val < k - 2 then 1 else 0) := by
  have ht := t.isLt
  by_cases h1 : t.val < 2 * k - 4 <;> by_cases h2 : 2 ≤ t.val ∧ t.val < k - 2
  · rw [if_pos h1, if_pos h2]
    have heq : Finset.univ.filter (fun i : Fin (2 * k - 3) => wToW k i t) =
        Finset.univ.filter (fun i : Fin (2 * k - 3) => i.val = t.val + 1 ∨ i.val = t.val + (k - 1)) := by
      ext i; have hi := i.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold wToW; omega
    rw [heq, card_fin_filter_eq_two (2 * k - 3) (t.val + 1) (t.val + (k - 1)) (by omega) (by omega) (by omega)]
  · rw [if_pos h1, if_neg h2]
    have heq : Finset.univ.filter (fun i : Fin (2 * k - 3) => wToW k i t) =
        Finset.univ.filter (fun i : Fin (2 * k - 3) => i.val = t.val + 1) := by
      ext i; have hi := i.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold wToW; omega
    rw [heq, card_fin_filter_eq (2 * k - 3) (t.val + 1) (by omega)]
  · exfalso; omega
  · rw [if_neg h1, if_neg h2]
    have hE : Finset.univ.filter (fun i : Fin (2 * k - 3) => wToW k i t) = ∅ := by
      ext i; have hi := i.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      unfold wToW; omega
    rw [hE, Finset.card_empty]

private theorem t0ToW2_out_card {k : ℕ} (hk : 4 ≤ k) (i : Fin (k - 1)) :
    (Finset.univ.filter (fun j : Fin (k - 2) => t0ToW2 k i j)).card =
      (k - 1) - dT k ⟨i.val, by have := i.isLt; omega⟩ := by
  have hi := i.isLt
  by_cases hk4 : k = 4
  · subst hk4; decide +revert
  · have hk5 : 5 ≤ k := by omega
    unfold dT; rw [if_neg hk4]; dsimp only
    by_cases h0 : i.val = 0
    · rw [if_pos (by omega)]
      have heq : Finset.univ.filter (fun j : Fin (k - 2) => t0ToW2 k i j) =
          Finset.univ.filter (fun j : Fin (k - 2) => j.val = k - 4) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold t0ToW2; rw [if_neg hk4]; omega
      rw [heq, card_fin_filter_eq (k - 2) (k - 4) (by omega)]; omega
    · by_cases h123 : i.val < 4
      · rw [if_pos h123]
        have heq : Finset.univ.filter (fun j : Fin (k - 2) => t0ToW2 k i j) =
            Finset.univ.filter (fun j : Fin (k - 2) => j.val = k - 3) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold t0ToW2; rw [if_neg hk4]; omega
        rw [heq, card_fin_filter_eq (k - 2) (k - 3) (by omega)]; omega
      · rw [if_neg h123, if_pos hi]
        have hE : Finset.univ.filter (fun j : Fin (k - 2) => t0ToW2 k i j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          unfold t0ToW2; rw [if_neg hk4]; omega
        rw [hE, Finset.card_empty]; omega

private theorem t2ToW0_out_card {k : ℕ} (hk : 4 ≤ k) (i : Fin (k - 2)) :
    (Finset.univ.filter (fun j : Fin (k - 1) => t2ToW0 k i j)).card =
      (k - 1) - dT k ⟨k - 1 + i.val, by have := i.isLt; omega⟩ := by
  have hi := i.isLt
  by_cases hk4 : k = 4
  · subst hk4; decide +revert
  · have hk5 : 5 ≤ k := by omega
    unfold dT; rw [if_neg hk4]; dsimp only
    by_cases h01 : i.val = 0 ∨ i.val = 1
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have heq : Finset.univ.filter (fun j : Fin (k - 1) => t2ToW0 k i j) =
          Finset.univ.filter (fun j : Fin (k - 1) => j.val = 0 ∨ j.val = 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold t2ToW0; rw [if_neg hk4]; omega
      rw [heq, card_fin_filter_eq_two (k - 1) 0 1 (by omega) (by omega) (by omega)]; omega
    · by_cases hmid : i.val ≤ k - 4
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have heq : Finset.univ.filter (fun j : Fin (k - 1) => t2ToW0 k i j) =
            Finset.univ.filter (fun j : Fin (k - 1) => j.val = i.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold t2ToW0; rw [if_neg hk4]; omega
        rw [heq, card_fin_filter_eq (k - 1) i.val (by omega)]; omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hE : Finset.univ.filter (fun j : Fin (k - 1) => t2ToW0 k i j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          unfold t2ToW0; rw [if_neg hk4]; omega
        rw [hE, Finset.card_empty]; omega

private theorem t0ToW2_in_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 2)) :
    (Finset.univ.filter (fun i : Fin (k - 1) => t0ToW2 k i j)).card =
      if k = 4 then (if j.val = 0 then 1 else 3)
      else if j.val = k - 4 then 1 else if j.val = k - 3 then 3 else 0 := by
  have hj := j.isLt
  by_cases hk4 : k = 4
  · subst hk4; revert j; decide
  · have hk5 : 5 ≤ k := by omega
    rw [if_neg hk4]
    by_cases h1 : j.val = k - 4
    · rw [if_pos h1]
      have heq : Finset.univ.filter (fun i : Fin (k - 1) => t0ToW2 k i j) =
          Finset.univ.filter (fun i : Fin (k - 1) => i.val = 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold t0ToW2; rw [if_neg hk4]; omega
      rw [heq, card_fin_filter_eq (k - 1) 0 (by omega)]
    · rw [if_neg h1]
      by_cases h2 : j.val = k - 3
      · rw [if_pos h2]
        have heq : Finset.univ.filter (fun i : Fin (k - 1) => t0ToW2 k i j) =
            Finset.univ.filter (fun i : Fin (k - 1) => i.val = 1 ∨ i.val = 2 ∨ i.val = 3) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold t0ToW2; rw [if_neg hk4]; omega
        rw [heq, card_fin_filter_eq_three (k - 1) 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      · rw [if_neg h2]
        have hE : Finset.univ.filter (fun i : Fin (k - 1) => t0ToW2 k i j) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          unfold t0ToW2; rw [if_neg hk4]; omega
        rw [hE, Finset.card_empty]

private theorem t2ToW0_in_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 1)) :
    (Finset.univ.filter (fun i : Fin (k - 2) => t2ToW0 k i j)).card =
      if k = 4 then (if j.val = 0 then 2 else if j.val = 1 then 1 else 0)
      else if j.val = 0 ∨ j.val = 1 then 2 else if j.val ≤ k - 4 then 1 else 0 := by
  have hj := j.isLt
  by_cases hk4 : k = 4
  · subst hk4; revert j; decide
  · have hk5 : 5 ≤ k := by omega
    rw [if_neg hk4]
    by_cases h01 : j.val = 0 ∨ j.val = 1
    · rw [if_pos h01]
      have heq : Finset.univ.filter (fun i : Fin (k - 2) => t2ToW0 k i j) =
          Finset.univ.filter (fun i : Fin (k - 2) => i.val = 0 ∨ i.val = 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold t2ToW0; rw [if_neg hk4]; omega
      rw [heq, card_fin_filter_eq_two (k - 2) 0 1 (by omega) (by omega) (by omega)]
    · rw [if_neg h01]
      by_cases hmid : j.val ≤ k - 4
      · rw [if_pos hmid]
        have heq : Finset.univ.filter (fun i : Fin (k - 2) => t2ToW0 k i j) =
            Finset.univ.filter (fun i : Fin (k - 2) => i.val = j.val) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold t2ToW0; rw [if_neg hk4]; omega
        rw [heq, card_fin_filter_eq (k - 2) j.val (by omega)]
      · rw [if_neg hmid]
        have hE : Finset.univ.filter (fun i : Fin (k - 2) => t2ToW0 k i j) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          unfold t2ToW0; rw [if_neg hk4]; omega
        rw [hE, Finset.card_empty]

/-! #### Exact `Finset.card` splitting over `V k` and band construction -/

private theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun a => P (.inl a))).card +
      (Finset.univ.filter (fun b => P (.inr b))).card := by
  classical
  have heq : Finset.univ.filter P =
      (Finset.univ.filter (fun a => P (.inl a))).image Sum.inl ∪
      (Finset.univ.filter (fun b => P (.inr b))).image Sum.inr := by
    ext x; rcases x with a | b <;> simp
  have hdisj : Disjoint
      ((Finset.univ.filter (fun a => P (.inl a))).image Sum.inl)
      ((Finset.univ.filter (fun b => P (.inr b))).image Sum.inr) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
    cases hb
  rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]

private theorem card_filter_split_fin {m n : ℕ} (P : Fin (m + n) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a : Fin m => P ⟨a.val, by omega⟩)).card +
    (Finset.univ.filter (fun b : Fin n => P ⟨m + b.val, by omega⟩)).card =
    (Finset.univ.filter P).card := by
  let S1 := (Finset.univ.filter (fun a : Fin m => P ⟨a.val, by omega⟩)).image
    (fun a : Fin m => (⟨a.val, by omega⟩ : Fin (m + n)))
  let S2 := (Finset.univ.filter (fun b : Fin n => P ⟨m + b.val, by omega⟩)).image
    (fun b : Fin n => (⟨m + b.val, by omega⟩ : Fin (m + n)))
  have h1 : S1.card = (Finset.univ.filter (fun a : Fin m => P ⟨a.val, by omega⟩)).card :=
    Finset.card_image_of_injective _ (fun a1 a2 h => Fin.ext (by have := congrArg Fin.val h; exact this))
  have h2 : S2.card = (Finset.univ.filter (fun b : Fin n => P ⟨m + b.val, by omega⟩)).card :=
    Finset.card_image_of_injective _ (fun b1 b2 h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
    have := congrArg Fin.val hb; dsimp only at this; omega
  have hunion : S1 ∪ S2 = Finset.univ.filter P := by
    ext x
    simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ha
      · exact hb
    · intro hx
      by_cases hlt : x.val < m
      · left; exact ⟨⟨x.val, hlt⟩, by simpa using hx, Fin.ext rfl⟩
      · right
        have hxlt := x.isLt
        refine ⟨⟨x.val - m, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        convert hx using 1; exact Fin.ext (by dsimp only; omega)
  rw [← h1, ← h2, ← Finset.card_union_of_disjoint hdisj, hunion]

/-! #### Canonical vertex index `0 .. 6k - 10` (matches `tools/smalltight.py`) -/

/-- Canonical integer index of a vertex in `0 .. 6k - 10`, matching `tools/smalltight.py`. -/
def toIdx {k : ℕ} : V k → ℕ
  | .inl r => r.val
  | .inr (.inl j) => 3 + j.val
  | .inr (.inr (.inl j)) => (k + 2) + j.val
  | .inr (.inr (.inr (.inl j))) => (2 * k + 1) + j.val
  | .inr (.inr (.inr (.inr (.inl j)))) => (3 * k - 1) + j.val
  | .inr (.inr (.inr (.inr (.inr j)))) => (4 * k - 3) + j.val

theorem toIdx_injective {k : ℕ} (hk : 4 ≤ k) : Function.Injective (toIdx (k := k)) := by
  intro x y h
  rcases x with r | j | j | j | j | j <;> rcases y with s | i | i | i | i | i <;>
    simp only [toIdx] at h
  all_goals
    try (have := r.isLt)
    try (have := s.isLt)
    try (have := j.isLt)
    try (have := i.isLt)
    try omega
  · exact congrArg b (Fin.ext h)
  · exact congrArg a0 (Fin.ext (by omega))
  · exact congrArg w0 (Fin.ext (by omega))
  · exact congrArg a2 (Fin.ext (by omega))
  · exact congrArg w2 (Fin.ext (by omega))
  · exact congrArg o (Fin.ext (by omega))

/-! #### Trap sets `T`, `R`, and band decomposition matching `tools/smalltight.py` -/

/-- Trap sets `T 0 = {a0 j}`, `T 1 = ∅`, `T 2 = {a2 j}`. -/
def Tset (k : ℕ) : Fin 3 → Finset (V k)
  | ⟨0, _⟩ => Finset.univ.image (a0 (k := k))
  | ⟨1, _⟩ => ∅
  | ⟨2, _⟩ => Finset.univ.image (a2 (k := k))

/-- Trap-partner `R` sets: `R 0 = {w0 0}`, `R 1 = ∅`, `R 2 = {w2 0, w2 1}`. -/
def Rset (k : ℕ) : Fin 3 → Finset (V k)
  | ⟨0, _⟩ => Finset.univ.filter (fun x : V k => isREdge k x 0)
  | ⟨1, _⟩ => ∅
  | ⟨2, _⟩ => Finset.univ.filter (fun x : V k => isREdge k x 2)

/-- Neighbour band decomposition of `SmallTight.G k`, matching `tools/smalltight.py` band-for-band. -/
def bands (k : ℕ) (hk : 4 ≤ k) : V k → List (Finset (V k))
  | .inl ⟨0, _⟩ =>
      [ {b 1},
        Finset.univ.image (a0 (k := k)),
        {b 2},
        Finset.univ.image (a2 (k := k)),
        {w0 ⟨0, by omega⟩} ]
  | .inl ⟨1, _⟩ =>
      [ {b 2},
        Finset.univ.image (w0 (k := k)),
        {b 0},
        insert (a0 ⟨k - 2, by omega⟩) (Finset.univ.image (a2 (k := k))) ]
  | .inl ⟨2, _⟩ =>
      [ {b 0},
        Finset.univ.image (a2 (k := k)),
        {a0 ⟨0, by omega⟩},
        {b 1},
        (Finset.univ.filter (fun j : Fin (k - 1) => 1 ≤ j.val ∧ j.val < k - 2)).image (a0 (k := k)),
        {w2 ⟨0, by omega⟩, w2 ⟨1, by omega⟩} ]
  | .inr (.inl j) =>
      let x : V k := a0 j
      [ {mate x},
        Finset.univ.filter (fun y : V k => padOut k x y),
        {b 0},
        Finset.univ.filter (fun y : V k =>
          padOut k y x ∨ (∃ r : Fin 3, y = b r ∧ r ≠ 0 ∧ partyPad k r x)) ]
  | .inr (.inr (.inr (.inl j))) =>
      let x : V k := a2 j
      [ {mate x},
        Finset.univ.filter (fun y : V k => padOut k x y),
        {b 2},
        Finset.univ.filter (fun y : V k =>
          padOut k y x ∨ (∃ r : Fin 3, y = b r ∧ r ≠ 2 ∧ partyPad k r x)) ]
  | x =>
      [ {mate x},
        Finset.univ.filter (fun y : V k =>
          padOut k x y ∨ (∃ r : Fin 3, y = b r ∧ isREdge k x r)),
        Finset.univ.filter (fun y : V k =>
          padOut k y x ∨ (∃ r : Fin 3, y = b r ∧ partyPad k r x ∧ ¬ isREdge k x r)) ]

private theorem isREdge_imp_partyPad {k : ℕ} {x : V k} {r : Fin 3} (h : isREdge k x r) :
    partyPad k r x := by
  rcases x with _ | _ | j | _ | j | _ <;> simp only [isREdge, partyPad] at h ⊢
  · exact Or.inl h
  · exact h

private theorem padOut_isPad_left {k : ℕ} {x y : V k} (h : padOut k x y) : isPad x := by
  rcases x with _ | _ | _ | _ | _ | _ <;> simp only [padOut] at h <;> trivial

private theorem padOut_isPad_right {k : ℕ} {x y : V k} (h : padOut k x y) : isPad y := by
  rcases x with _ | _ | _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ | _ | _ <;>
    simp only [padOut] at h <;> trivial

private theorem isPad_ne_b {k : ℕ} {x : V k} (hx : isPad x) (r : Fin 3) : x ≠ b r := by
  rcases x with _ | _ | _ | _ | _ | _
  · exact False.elim hx
  all_goals intro h; cases h

private theorem pad_bands_T_disj {k : ℕ} (hk : 4 ≤ k) (x : V k) (hx : isPad x) (r0 : Fin 3) :
    ([ {mate x},
       Finset.univ.filter (fun y : V k => padOut k x y),
       {b r0},
       Finset.univ.filter (fun y : V k =>
         padOut k y x ∨ (∃ r : Fin 3, y = b r ∧ r ≠ r0 ∧ partyPad k r x)) ] : List (Finset (V k))).Pairwise Disjoint := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const,
    Finset.disjoint_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hy; exact padOut_ne_mate hy rfl
  · intro h; exact isPad_ne_b (isPad_mate hx) r0 h
  · rintro (hy | ⟨r, hr, _, _⟩)
    · exact padOut_ne_mate hy (mate_invol x).symm
    · exact isPad_ne_b (isPad_mate hx) r hr
  · intro y hy hr; subst hr; exact isPad_ne_b (padOut_isPad_right hy) r0 rfl
  · rintro y hy (hy' | ⟨r, rfl, _, _⟩)
    · exact padOut_asym hk hy hy'
    · exact isPad_ne_b (padOut_isPad_right hy) r rfl
  · rintro (hy | ⟨r, hr, hne, _⟩)
    · exact isPad_ne_b (padOut_isPad_left hy) r0 rfl
    · exact hne (by cases hr; rfl)

private theorem pad_bands_W_disj {k : ℕ} (hk : 4 ≤ k) (x : V k) (hx : isPad x) :
    ([ {mate x},
       Finset.univ.filter (fun y : V k =>
         padOut k x y ∨ (∃ r : Fin 3, y = b r ∧ isREdge k x r)),
       Finset.univ.filter (fun y : V k =>
         padOut k y x ∨ (∃ r : Fin 3, y = b r ∧ partyPad k r x ∧ ¬ isREdge k x r)) ] : List (Finset (V k))).Pairwise Disjoint := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const,
    Finset.disjoint_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (hy | ⟨r, hr, _⟩)
    · exact padOut_ne_mate hy rfl
    · exact isPad_ne_b (isPad_mate hx) r hr
  · rintro (hy | ⟨r, hr, _, _⟩)
    · exact padOut_ne_mate hy (mate_invol x).symm
    · exact isPad_ne_b (isPad_mate hx) r hr
  · rintro y (hy | ⟨r, rfl, hR⟩) (hy' | ⟨s, hs, _, hnR⟩)
    · exact padOut_asym hk hy hy'
    · cases hs; exact isPad_ne_b (padOut_isPad_right hy) s rfl
    · exact isPad_ne_b (padOut_isPad_left hy') r rfl
    · cases hs; exact hnR hR

private theorem pad_bands_T_cover {k : ℕ} (x : V k) (hx : isPad x) (r0 : Fin 3)
    (hr0 : partyPad k r0 x) (y : V k) :
    (G k).Adj x y ↔ ∃ B ∈
      ([ {mate x},
         Finset.univ.filter (fun y : V k => padOut k x y),
         {b r0},
         Finset.univ.filter (fun y : V k =>
           padOut k y x ∨ (∃ r : Fin 3, y = b r ∧ r ≠ r0 ∧ partyPad k r x)) ] : List (Finset (V k))), y ∈ B := by
  rcases x with _ | p
  · exact False.elim hx
  · rcases y with s | q
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hp
        by_cases hs : s = r0
        · right; right; left; subst hs; rfl
        · right; right; right; right; exact ⟨s, rfl, hs, hp⟩
      · rintro (h | h | h | (h | ⟨r, hr, _, hp⟩))
        · exact absurd h (isPad_ne_b (isPad_mate hx) s).symm
        · exact absurd (padOut_isPad_right h) (by simp [isPad])
        · cases h; exact hr0
        · exact absurd (padOut_isPad_left h) (by simp [isPad])
        · cases hr; exact hp
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h | h)
        · left; exact h
        · right; left; exact h
        · right; right; right; left; exact h
      · rintro (h | h | h | (h | ⟨r, hr, _, _⟩))
        · left; exact h
        · right; left; exact h
        · cases h
        · right; right; exact h
        · cases hr

private theorem pad_bands_W_cover {k : ℕ} (x : V k) (hx : isPad x) (y : V k) :
    (G k).Adj x y ↔ ∃ B ∈
      ([ {mate x},
         Finset.univ.filter (fun y : V k =>
           padOut k x y ∨ (∃ r : Fin 3, y = b r ∧ isREdge k x r)),
         Finset.univ.filter (fun y : V k =>
           padOut k y x ∨ (∃ r : Fin 3, y = b r ∧ partyPad k r x ∧ ¬ isREdge k x r)) ] : List (Finset (V k))), y ∈ B := by
  rcases x with _ | p
  · exact False.elim hx
  · rcases y with s | q
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hp
        by_cases hR : isREdge k (.inr p) s
        · right; left; right; exact ⟨s, rfl, hR⟩
        · right; right; right; exact ⟨s, rfl, hp, hR⟩
      · rintro (h | (h | ⟨r, hr, hR⟩) | (h | ⟨r, hr, hp, _⟩))
        · exact absurd h (isPad_ne_b (isPad_mate hx) s).symm
        · exact absurd (padOut_isPad_right h) (by simp [isPad])
        · cases hr; exact isREdge_imp_partyPad hR
        · exact absurd (padOut_isPad_left h) (by simp [isPad])
        · cases hr; exact hp
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h | h)
        · left; exact h
        · right; left; left; exact h
        · right; right; left; exact h
      · rintro (h | (h | ⟨_, hr, _⟩) | (h | ⟨_, hr, _, _⟩))
        · left; exact h
        · right; left; exact h
        · cases hr
        · right; right; exact h
        · cases hr

theorem bands_pairwise_disjoint {k : ℕ} (hk : 4 ≤ k) (x : V k) :
    (bands k hk x).Pairwise Disjoint := by
  rcases x with ⟨r, hr⟩ | j | j | j | j | j
  · have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [bands, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const,
        Finset.disjoint_left, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨_, h⟩; cases h
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h
      · intro h; cases h
      · rintro _ ⟨_, rfl⟩ h; cases h
      · rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
      · rintro _ ⟨_, rfl⟩ h; cases h
      · rintro ⟨_, h⟩; cases h
      · intro h; cases h
      · rintro _ ⟨_, rfl⟩ h; cases h
    · simp only [bands, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const,
        Finset.disjoint_left, Finset.mem_singleton, Finset.mem_image, Finset.mem_insert,
        Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨_, h⟩; cases h
      · intro h; cases h
      · rintro (h | ⟨_, h⟩) <;> cases h
      · rintro _ ⟨_, rfl⟩ h; cases h
      · rintro _ ⟨_, rfl⟩ (h | ⟨_, h⟩) <;> cases h
      · rintro (h | ⟨_, h⟩) <;> cases h
    · simp only [bands, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const,
        Finset.disjoint_left, Finset.mem_singleton, Finset.mem_image, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨_, h⟩; cases h
      · intro h; cases h
      · intro h; cases h
      · rintro ⟨_, _, h⟩; cases h
      · rintro (h | h) <;> cases h
      · rintro _ ⟨_, rfl⟩ h; cases h
      · rintro _ ⟨_, rfl⟩ h; cases h
      · rintro _ ⟨_, rfl⟩ ⟨_, _, h⟩; cases h
      · rintro _ ⟨_, rfl⟩ (h | h) <;> cases h
      · intro h; cases h
      · rintro ⟨i, hi, h⟩
        simp only [a0, Sum.inr.injEq, Sum.inl.injEq] at h
        have := congrArg Fin.val h; dsimp only at this; omega
      · rintro (h | h) <;> cases h
      · rintro ⟨_, _, h⟩; cases h
      · rintro (h | h) <;> cases h
      · rintro _ ⟨_, _, rfl⟩ (h | h) <;> cases h
  · exact pad_bands_T_disj hk (a0 j) trivial 0
  · exact pad_bands_W_disj hk (w0 j) trivial
  · exact pad_bands_T_disj hk (a2 j) trivial 2
  · exact pad_bands_W_disj hk (w2 j) trivial
  · exact pad_bands_W_disj hk (o j) trivial

theorem bands_cover {k : ℕ} (hk : 4 ≤ k) (x y : V k) :
    (G k).Adj x y ↔ ∃ B ∈ bands k hk x, y ∈ B := by
  rcases x with ⟨r, hr⟩ | j | j | j | j | j
  · have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rcases y with ⟨s, hs⟩ | i | i | i | i | i
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;> simp [G, bands, b]
      · simp [G, bands, partyPad]
      · simp only [G, bands, partyPad, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and, b, a0, a2, w0, Sum.inr.injEq, Sum.inl.injEq,
          reduceCtorEq, exists_false, or_false, false_or, Fin.ext_iff]
        omega
      · simp [G, bands, partyPad]
      · simp [G, bands, partyPad]
      · simp [G, bands, partyPad]
    · rcases y with ⟨s, hs⟩ | i | i | i | i | i
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;> simp [G, bands, b]
      · simp only [G, bands, partyPad, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_insert, Finset.mem_univ, true_and, b, a0, a2, w0, Sum.inr.injEq,
          Sum.inl.injEq, reduceCtorEq, exists_false, or_false, false_or, Fin.ext_iff]
        constructor
        · rintro (h | ⟨_, hi⟩ | ⟨h, _⟩)
          · cases h
          · exact hi
          · cases h
        · intro hi; right; left; exact ⟨rfl, hi⟩
      · simp [G, bands, partyPad]
      · simp [G, bands, partyPad]
      · simp [G, bands, partyPad]
      · simp [G, bands, partyPad]
    · rcases y with ⟨s, hs⟩ | i | i | i | i | i
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;> simp [G, bands, b]
      · have hi := i.isLt
        simp only [G, bands, partyPad, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, b, a0, a2, w2,
          Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, exists_false, or_false, false_or,
          Fin.ext_iff]
        constructor
        · intro h
          rcases h with h | ⟨h, _⟩ | ⟨_, hlt⟩
          · cases h
          · cases h
          · by_cases h0 : i.val = 0
            · left; exact h0
            · right; exact ⟨i, ⟨by omega, hlt⟩, rfl⟩
        · rintro (h0 | ⟨i', ⟨_, hlt⟩, heq⟩)
          · right; right; exact ⟨rfl, by omega⟩
          · right; right; exact ⟨rfl, by omega⟩
      · simp [G, bands, partyPad]
      · simp [G, bands, partyPad]
      · simp only [G, bands, partyPad, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, b, a0, a2, w2,
          Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, exists_false, or_false, false_or,
          Fin.ext_iff]
        simp
      · simp [G, bands, partyPad]
  · exact pad_bands_T_cover (a0 j) trivial 0 (Or.inl rfl) y
  · exact pad_bands_W_cover (w0 j) trivial y
  · exact pad_bands_T_cover (a2 j) trivial 2 trivial y
  · exact pad_bands_W_cover (w2 j) trivial y
  · exact pad_bands_W_cover (o j) trivial y

private theorem card_filter_V {k : ℕ} (P : V k → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun r : Fin 3 => P (b r))).card +
      (Finset.univ.filter (fun j : Fin (k - 1) => P (a0 j))).card +
      (Finset.univ.filter (fun j : Fin (k - 1) => P (w0 j))).card +
      (Finset.univ.filter (fun j : Fin (k - 2) => P (a2 j))).card +
      (Finset.univ.filter (fun j : Fin (k - 2) => P (w2 j))).card +
      (Finset.univ.filter (fun j : Fin (2 * k - 6) => P (o j))).card := by
  have h1 := card_filter_sum P
  have h2 := card_filter_sum (fun x => P (.inr x))
  have h3 := card_filter_sum (fun x => P (.inr (.inr x)))
  have h4 := card_filter_sum (fun x => P (.inr (.inr (.inr x))))
  have h5 := card_filter_sum (fun x => P (.inr (.inr (.inr (.inr x)))))
  dsimp only [b, a0, w0, a2, w2, o]
  omega

private theorem card_fin_filter_ne {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i ≠ j)).card = n - 1 := by
  have heq : Finset.univ.filter (fun i : Fin n => i ≠ j) = Finset.univ.erase j := by
    ext i; simp [Finset.mem_erase]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

private theorem card_fin_filter_ne' {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n => j ≠ i)).card = n - 1 := by
  have heq : Finset.univ.filter (fun i : Fin n => j ≠ i) =
      Finset.univ.filter (fun i : Fin n => i ≠ j) := by
    ext i; simp [ne_comm]
  rw [heq, card_fin_filter_ne]

private theorem dT_le_sub_one {k : ℕ} (hk : 4 ≤ k) (i : Fin (2 * k - 3)) : dT k i ≤ k - 1 := by
  unfold dT; split_ifs <;> omega

private theorem a0_out_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 1)) :
    (Finset.univ.filter (fun y : V k => padOut k (a0 j) y)).card = k - 1 := by
  rw [card_filter_V]
  simp only [padOut, Finset.filter_false, Finset.card_empty, zero_add, add_zero]
  rw [t0ToW2_out_card hk j, card_cyclicHit_row (by omega) (dT k) _ (dT_le hk _)]
  have := dT_le_sub_one hk ⟨j.val, by have := j.isLt; omega⟩
  omega

private theorem a0_in_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 1)) :
    (Finset.univ.filter (fun y : V k =>
      padOut k y (a0 j) ∨ (∃ r : Fin 3, y = b r ∧ r ≠ 0 ∧ partyPad k r (a0 j)))).card = k - 1 := by
  rw [card_filter_V]
  simp only [padOut, b, a0, w0, a2, w2, o, Sum.inl.injEq, reduceCtorEq,
    false_and, exists_false, or_false, false_or, exists_eq_left', Finset.filter_false,
    Finset.card_empty, add_zero]
  rw [card_fin_filter_ne j]
  have hparty : (Finset.univ.filter (fun r : Fin 3 => r ≠ 0 ∧ partyPad k r (a0 j))).card = 1 := by
    have hj := j.isLt
    by_cases hlast : j.val = k - 2
    · have heq : Finset.univ.filter (fun r : Fin 3 => r ≠ 0 ∧ partyPad k r (a0 j)) = {1} := by
        ext ⟨r, hr⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, partyPad, Fin.ext_iff]
        have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [hlast]
      rw [heq, Finset.card_singleton]
    · have heq : Finset.univ.filter (fun r : Fin 3 => r ≠ 0 ∧ partyPad k r (a0 j)) = {2} := by
        ext ⟨r, hr⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, partyPad, Fin.ext_iff]
        have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl | rfl <;> (simp [hlast]; try omega)
      rw [heq, Finset.card_singleton]
  rw [hparty]; omega

private theorem a2_out_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 2)) :
    (Finset.univ.filter (fun y : V k => padOut k (a2 j) y)).card = k - 1 := by
  rw [card_filter_V]
  simp only [padOut, Finset.filter_false, Finset.card_empty, zero_add, add_zero]
  rw [t2ToW0_out_card hk j, card_cyclicHit_row (by omega) (dT k) _ (dT_le hk _)]
  have := dT_le_sub_one hk ⟨k - 1 + j.val, by have := j.isLt; omega⟩
  omega

private theorem a2_in_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 2)) :
    (Finset.univ.filter (fun y : V k =>
      padOut k y (a2 j) ∨ (∃ r : Fin 3, y = b r ∧ r ≠ 2 ∧ partyPad k r (a2 j)))).card = k - 1 := by
  rw [card_filter_V]
  simp only [padOut, b, a0, w0, a2, w2, o, Sum.inl.injEq, reduceCtorEq,
    false_and, exists_false, or_false, false_or, exists_eq_left', Finset.filter_false,
    Finset.card_empty, add_zero, partyPad, and_true]
  rw [card_fin_filter_ne j]
  have hparty : (Finset.univ.filter (fun r : Fin 3 => r ≠ 2)).card = 2 := by decide
  rw [hparty]; omega

private theorem card_split_2k3 {k : ℕ} (hk : 4 ≤ k) (P : Fin (2 * k - 3) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a : Fin (k - 1) => P ⟨a.val, by have := a.isLt; omega⟩)).card +
    (Finset.univ.filter (fun b : Fin (k - 2) => P ⟨k - 1 + b.val, by have := b.isLt; omega⟩)).card =
    (Finset.univ.filter P).card := by
  let P' : Fin ((k - 1) + (k - 2)) → Prop := fun x => P ⟨x.val, by omega⟩
  have hsplit := card_filter_split_fin (m := k - 1) (n := k - 2) P'
  have hcard_eq : (Finset.univ.filter P').card = (Finset.univ.filter P).card := by
    refine Finset.card_bij (fun x _ => ⟨x.val, by omega⟩) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x1 _ x2 _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
    · intro y hy; exact ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, Fin.ext rfl⟩
  rw [hcard_eq] at hsplit
  simpa [P'] using hsplit

private theorem w0_out_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 1)) :
    (Finset.univ.filter (fun y : V k =>
      padOut k (w0 j) y ∨ (∃ r : Fin 3, y = b r ∧ isREdge k (w0 j) r))).card = k - 1 := by
  rw [card_filter_V]
  simp only [padOut, b, a0, w0, a2, w2, o, Sum.inl.injEq, reduceCtorEq,
    false_and, exists_false, or_false, false_or, exists_eq_left', Finset.filter_false,
    Finset.card_empty, add_zero]
  rw [card_fin_filter_ne' j]
  have hw := card_split_2k3 hk (fun t : Fin (2 * k - 3) => wToW k ⟨j.val, by have := j.isLt; omega⟩ t)
  have hw_val := wToW_out_card hk ⟨j.val, by have := j.isLt; omega⟩
  have hR : (Finset.univ.filter (fun r : Fin 3 => isREdge k (w0 j) r)).card =
      if j.val = 0 then 1 else 0 := by
    by_cases h0 : j.val = 0
    · rw [if_pos h0]
      have heq : Finset.univ.filter (fun r : Fin 3 => isREdge k (w0 j) r) = {0} := by
        ext r; simp [isREdge, h0]
      rw [heq, Finset.card_singleton]
    · rw [if_neg h0]
      have heq : Finset.univ.filter (fun r : Fin 3 => isREdge k (w0 j) r) = ∅ := by
        ext r; simp [isREdge, h0]
      rw [heq, Finset.card_empty]
  have hj := j.isLt
  dsimp only at hw_val
  rw [hR]
  split_ifs at hw_val ⊢ <;> omega

private theorem w0_in_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 1)) :
    (Finset.univ.filter (fun y : V k =>
      padOut k y (w0 j) ∨ (∃ r : Fin 3, y = b r ∧ partyPad k r (w0 j) ∧ ¬ isREdge k (w0 j) r))).card = k := by
  rw [card_filter_V]
  simp only [padOut, b, a0, w0, a2, w2, o, Sum.inl.injEq, reduceCtorEq,
    false_and, exists_false, or_false, false_or, exists_eq_left', Finset.filter_false,
    Finset.card_empty, add_zero]
  have hparty : (Finset.univ.filter (fun r : Fin 3 => partyPad k r (w0 j) ∧ ¬ isREdge k (w0 j) r)).card = 1 := by
    have heq : Finset.univ.filter (fun r : Fin 3 => partyPad k r (w0 j) ∧ ¬ isREdge k (w0 j) r) = {1} := by
      ext ⟨r, hr⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        partyPad, isREdge, Fin.ext_iff]
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    rw [heq, Finset.card_singleton]
  have hw := card_split_2k3 hk (fun i : Fin (2 * k - 3) => wToW k i ⟨j.val, by have := j.isLt; omega⟩)
  have hw_val := wToW_in_card hk ⟨j.val, by have := j.isLt; omega⟩
  have ho_val := oToW_in_card hk ⟨j.val, by have := j.isLt; omega⟩
  have ht2_val := t2ToW0_in_card hk j
  have hj := j.isLt
  dsimp only at hw_val ho_val
  rw [hparty, ht2_val, ho_val]
  split_ifs at hw_val ⊢ <;> omega

private theorem w2_out_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 2)) :
    (Finset.univ.filter (fun y : V k =>
      padOut k (w2 j) y ∨ (∃ r : Fin 3, y = b r ∧ isREdge k (w2 j) r))).card = k - 1 := by
  rw [card_filter_V]
  simp only [padOut, b, a0, w0, a2, w2, o, Sum.inl.injEq, reduceCtorEq,
    false_and, exists_false, or_false, false_or, exists_eq_left', Finset.filter_false,
    Finset.card_empty, add_zero]
  rw [card_fin_filter_ne' j]
  have hw := card_split_2k3 hk (fun t : Fin (2 * k - 3) => wToW k ⟨k - 1 + j.val, by have := j.isLt; omega⟩ t)
  have hw_val := wToW_out_card hk ⟨k - 1 + j.val, by have := j.isLt; omega⟩
  have hR : (Finset.univ.filter (fun r : Fin 3 => isREdge k (w2 j) r)).card =
      if j.val = 0 ∨ j.val = 1 then 1 else 0 := by
    by_cases h01 : j.val = 0 ∨ j.val = 1
    · rw [if_pos h01]
      have heq : Finset.univ.filter (fun r : Fin 3 => isREdge k (w2 j) r) = {2} := by
        ext r; simp [isREdge, h01]
      rw [heq, Finset.card_singleton]
    · rw [if_neg h01]
      have heq : Finset.univ.filter (fun r : Fin 3 => isREdge k (w2 j) r) = ∅ := by
        ext r; simp [isREdge, h01]
      rw [heq, Finset.card_empty]
  have hj := j.isLt
  dsimp only at hw_val
  rw [hR]
  split_ifs at hw_val ⊢ <;> omega

private theorem w2_in_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (k - 2)) :
    (Finset.univ.filter (fun y : V k =>
      padOut k y (w2 j) ∨ (∃ r : Fin 3, y = b r ∧ partyPad k r (w2 j) ∧ ¬ isREdge k (w2 j) r))).card = k := by
  rw [card_filter_V]
  simp only [padOut, b, a0, w0, a2, w2, o, Sum.inl.injEq, reduceCtorEq,
    false_and, exists_false, or_false, false_or, exists_eq_left', Finset.filter_false,
    Finset.card_empty, add_zero]
  have hparty : (Finset.univ.filter (fun r : Fin 3 => partyPad k r (w2 j) ∧ ¬ isREdge k (w2 j) r)).card = 0 := by
    have heq : Finset.univ.filter (fun r : Fin 3 => partyPad k r (w2 j) ∧ ¬ isREdge k (w2 j) r) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, partyPad, isREdge]; intro h1 h2; exact h2 h1.1 h1.2
    rw [heq, Finset.card_empty]
  have hw := card_split_2k3 hk (fun i : Fin (2 * k - 3) => wToW k i ⟨k - 1 + j.val, by have := j.isLt; omega⟩)
  have hw_val := wToW_in_card hk ⟨k - 1 + j.val, by have := j.isLt; omega⟩
  have ho_val := oToW_in_card hk ⟨k - 1 + j.val, by have := j.isLt; omega⟩
  have ht0_val := t0ToW2_in_card hk j
  have hj := j.isLt
  dsimp only at hw_val ho_val
  rw [hparty, ht0_val, ho_val]
  split_ifs at hw_val ⊢ <;> omega

private theorem o_out_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (2 * k - 6)) :
    (Finset.univ.filter (fun y : V k =>
      padOut k (o j) y ∨ (∃ r : Fin 3, y = b r ∧ isREdge k (o j) r))).card = k - 1 := by
  rw [card_filter_V]
  simp only [padOut, isREdge, b, a0, w0, a2, w2, o, Sum.inl.injEq, reduceCtorEq,
    and_false, exists_false, or_false, Finset.filter_false,
    Finset.card_empty, zero_add, add_zero]
  have ho := card_split_2k3 hk (fun t : Fin (2 * k - 3) => oToW k j t)
  have ho_val := oToW_out_card hk j
  omega

private theorem o_in_card {k : ℕ} (hk : 4 ≤ k) (j : Fin (2 * k - 6)) :
    (Finset.univ.filter (fun y : V k =>
      padOut k y (o j) ∨ (∃ r : Fin 3, y = b r ∧ partyPad k r (o j) ∧ ¬ isREdge k (o j) r))).card = k := by
  rw [card_filter_V]
  simp only [padOut, partyPad, isREdge, b, a0, w0, a2, w2, o, Sum.inl.injEq, reduceCtorEq,
    false_and, and_false, exists_false, or_false, Finset.filter_false,
    Finset.card_empty, zero_add, add_zero]
  have hc := card_split_2k3 hk (fun i : Fin (2 * k - 3) => cyclicHit (dT k) i j)
  have hc_val := card_cyclicHit_col (dT k) (dT_le hk) (dT_sum hk) j
  omega

private theorem a0_inj {k : ℕ} : Function.Injective (a0 (k := k)) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
private theorem w0_inj {k : ℕ} : Function.Injective (w0 (k := k)) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
private theorem a2_inj {k : ℕ} : Function.Injective (a2 (k := k)) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))

theorem bands_card_sum {k : ℕ} (hk : 4 ≤ k) (x : V k) :
    ((bands k hk x).map Finset.card).sum = 2 * k := by
  rcases x with ⟨r, hr⟩ | j | j | j | j | j
  · have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, Finset.card_image_of_injective _ a0_inj,
        Finset.card_image_of_injective _ a2_inj, Finset.card_univ, Fintype.card_fin]
      omega
    · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, Finset.card_image_of_injective _ w0_inj]
      have hni : a0 ⟨k - 2, by omega⟩ ∉ Finset.univ.image (a2 (k := k)) := by
        simp [a0, a2]
      rw [Finset.card_insert_of_notMem hni, Finset.card_image_of_injective _ a2_inj,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, Finset.card_image_of_injective _ a2_inj,
        Finset.card_image_of_injective _ a0_inj, Finset.card_univ, Fintype.card_fin]
      have hpair : ({w2 (k := k) ⟨0, by omega⟩, w2 ⟨1, by omega⟩} : Finset (V k)).card = 2 := by
        refine Finset.card_pair ?_
        intro h
        have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))))
        dsimp only at this; omega
      rw [hpair, card_fin_filter_Ico (k - 1) 1 (k - 2) (by omega)]
      omega
  · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.card_singleton, add_zero]
    rw [a0_out_card hk j, a0_in_card hk j]; omega
  · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.card_singleton, add_zero]
    rw [w0_out_card hk j, w0_in_card hk j]; omega
  · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.card_singleton, add_zero]
    rw [a2_out_card hk j, a2_in_card hk j]; omega
  · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.card_singleton, add_zero]
    rw [w2_out_card hk j, w2_in_card hk j]; omega
  · simp only [bands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.card_singleton, add_zero]
    rw [o_out_card hk j, o_in_card hk j]; omega

/-- Every vertex of `SmallTight.G k` (`k ≥ 4`) has degree `2 * k`. -/
theorem degree_eq {k : ℕ} (hk : 4 ≤ k) (x : V k) : (G k).degree x = 2 * k := by
  rw [← degree_eq_sum_bands (bands k hk) (bands_pairwise_disjoint hk) (bands_cover hk) x]
  exact bands_card_sum hk x

/-- The deterministic preference profile on `SmallTight.G k`, matching `tools/smalltight.py`. -/
def profile (k : ℕ) (hk : 4 ≤ k) : GraphProfile (G k) :=
  graphProfileOfBands (G k) (toIdx (k := k)) (toIdx_injective hk) (bands k hk)
    (bands_pairwise_disjoint hk) (bands_cover hk)
    (fun x => degree_eq_sum_bands (bands k hk) (bands_pairwise_disjoint hk) (bands_cover hk) x)

/-! #### Exact rank lemmas for `profile k hk` and trap verification -/

private theorem rank_self_eq {k : ℕ} (hk : 4 ≤ k) (x : V k) :
    (profile k hk).rank x x = 2 * k + 1 := by
  rw [(profile k hk).rank_self x, degree_eq hk x]

private theorem profile_mem_band {k : ℕ} (hk : 4 ≤ k) {x y : V k}
    {bs1 bs2 : List (Finset (V k))} {B : Finset (V k)}
    (heq : bands k hk x = bs1 ++ B :: bs2) (hy : y ∈ B) :
    1 + (bs1.map Finset.card).sum ≤ (profile k hk).rank x y ∧
    (profile k hk).rank x y < 1 + (bs1.map Finset.card).sum + B.card :=
  graphProfileOfBands_mem_band (G := G k) (idx := toIdx) (hidx := toIdx_injective hk)
    (bands := bands k hk) (hpw := bands_pairwise_disjoint hk) (hcover := bands_cover hk)
    (hsum := fun z => degree_eq_sum_bands (bands k hk) (bands_pairwise_disjoint hk) (bands_cover hk) z)
    heq hy

private theorem rank_mate_eq_one {k : ℕ} (hk : 4 ≤ k) {x : V k} (hx : isPad x) :
    (profile k hk).rank x (mate x) = 1 := by
  have hmem : ∀ (bs : List (Finset (V k))), bands k hk x = {mate x} :: bs →
      (profile k hk).rank x (mate x) = 1 := by
    intro bs heq
    have h := profile_mem_band hk (bs1 := []) (B := {mate x}) (bs2 := bs) heq (Finset.mem_singleton_self _)
    simp only [List.map_nil, List.sum_nil, Finset.card_singleton] at h
    omega
  rcases x with _ | j | j | j | j | j
  · exact False.elim hx
  · exact hmem _ rfl
  · exact hmem _ rfl
  · exact hmem _ rfl
  · exact hmem _ rfl
  · exact hmem _ rfl

private theorem pad_rank_le_k_iff {k : ℕ} (hk : 4 ≤ k) {x y : V k}
    (hx : isPad x) (hadj : (G k).Adj x y) (hne : y ≠ mate x) :
    (profile k hk).rank x y ≤ k ↔ padOut k x y ∨ (∃ r : Fin 3, y = b r ∧ isREdge k x r) := by
  have hT_case : ∀ (r0 : Fin 3) (hB : bands k hk x =
      [ {mate x},
        Finset.univ.filter (fun z : V k => padOut k x z),
        {b r0},
        Finset.univ.filter (fun z : V k =>
          padOut k z x ∨ (∃ r : Fin 3, z = b r ∧ r ≠ r0 ∧ partyPad k r x)) ])
      (hcard : (Finset.univ.filter (fun z : V k => padOut k x z)).card = k - 1)
      (hnR : ∀ r : Fin 3, ¬ isREdge k x r),
      (profile k hk).rank x y ≤ k ↔ padOut k x y ∨ (∃ r : Fin 3, y = b r ∧ isREdge k x r) := by
    intro r0 hB hcard hnR
    have hcov := (bands_cover hk x y).mp hadj
    rw [hB] at hcov
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hcov
    rcases hcov with rfl | h1 | rfl | h3
    · exact absurd rfl hne
    · have hb := profile_mem_band hk
        (bs1 := [{mate x}]) (B := Finset.univ.filter (fun z : V k => padOut k x z))
        (bs2 := [{b r0}, Finset.univ.filter (fun z : V k =>
          padOut k z x ∨ (∃ r : Fin 3, z = b r ∧ r ≠ r0 ∧ partyPad k r x))])
        hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, add_zero] at hb
      rw [hcard] at hb
      exact ⟨fun _ => Or.inl h1, fun _ => by omega⟩
    · have hb := profile_mem_band hk
        (bs1 := [{mate x}, Finset.univ.filter (fun z : V k => padOut k x z)])
        (B := {b r0})
        (bs2 := [Finset.univ.filter (fun z : V k =>
          padOut k z x ∨ (∃ r : Fin 3, z = b r ∧ r ≠ r0 ∧ partyPad k r x))])
        hB (Finset.mem_singleton_self _)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, add_zero] at hb
      rw [hcard] at hb
      constructor
      · intro hle; omega
      · rintro (hp | ⟨r, _, hR⟩)
        · exact absurd (padOut_isPad_right hp) (by simp [isPad])
        · exact absurd hR (hnR r)
    · have hb := profile_mem_band hk
        (bs1 := [{mate x}, Finset.univ.filter (fun z : V k => padOut k x z), {b r0}])
        (B := Finset.univ.filter (fun z : V k =>
          padOut k z x ∨ (∃ r : Fin 3, z = b r ∧ r ≠ r0 ∧ partyPad k r x)))
        (bs2 := [])
        hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, add_zero] at hb
      rw [hcard] at hb
      constructor
      · intro hle; omega
      · rintro (hp | ⟨r, _, hR⟩)
        · rcases h3 with hyx | ⟨r, rfl, _, _⟩
          · exact absurd hyx (fun h => padOut_asym hk hp h)
          · exact absurd (padOut_isPad_right hp) (by simp [isPad])
        · exact absurd hR (hnR r)
  have hW_case : ∀ (hB : bands k hk x =
      [ {mate x},
        Finset.univ.filter (fun z : V k =>
          padOut k x z ∨ (∃ r : Fin 3, z = b r ∧ isREdge k x r)),
        Finset.univ.filter (fun z : V k =>
          padOut k z x ∨ (∃ r : Fin 3, z = b r ∧ partyPad k r x ∧ ¬ isREdge k x r)) ])
      (hcard : (Finset.univ.filter (fun z : V k =>
        padOut k x z ∨ (∃ r : Fin 3, z = b r ∧ isREdge k x r))).card = k - 1),
      (profile k hk).rank x y ≤ k ↔ padOut k x y ∨ (∃ r : Fin 3, y = b r ∧ isREdge k x r) := by
    intro hB hcard
    have hcov := (bands_cover hk x y).mp hadj
    rw [hB] at hcov
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hcov
    rcases hcov with rfl | h1 | h2
    · exact absurd rfl hne
    · have hb := profile_mem_band hk
        (bs1 := [{mate x}])
        (B := Finset.univ.filter (fun z : V k =>
          padOut k x z ∨ (∃ r : Fin 3, z = b r ∧ isREdge k x r)))
        (bs2 := [Finset.univ.filter (fun z : V k =>
          padOut k z x ∨ (∃ r : Fin 3, z = b r ∧ partyPad k r x ∧ ¬ isREdge k x r))])
        hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, add_zero] at hb
      rw [hcard] at hb
      exact ⟨fun _ => h1, fun _ => by omega⟩
    · have hb := profile_mem_band hk
        (bs1 := [{mate x}, Finset.univ.filter (fun z : V k =>
          padOut k x z ∨ (∃ r : Fin 3, z = b r ∧ isREdge k x r))])
        (B := Finset.univ.filter (fun z : V k =>
          padOut k z x ∨ (∃ r : Fin 3, z = b r ∧ partyPad k r x ∧ ¬ isREdge k x r)))
        (bs2 := [])
        hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Finset.card_singleton, add_zero] at hb
      rw [hcard] at hb
      constructor
      · intro hle; omega
      · rintro (hp | ⟨r, rfl, hR⟩)
        · rcases h2 with hyx | ⟨r, rfl, _, _⟩
          · exact absurd hyx (fun h => padOut_asym hk hp h)
          · exact absurd (padOut_isPad_right hp) (by simp [isPad])
        · rcases h2 with hyx | ⟨s, hs, _, hnR⟩
          · exact absurd (padOut_isPad_left hyx) (by simp [isPad])
          · cases hs; exact absurd hR hnR
  rcases x with _ | j | j | j | j | j
  · exact False.elim hx
  · exact hT_case 0 rfl (a0_out_card hk j) (fun _ h => h)
  · exact hW_case rfl (w0_out_card hk j)
  · exact hT_case 2 rfl (a2_out_card hk j) (fun _ h => h)
  · exact hW_case rfl (w2_out_card hk j)
  · exact hW_case rfl (o_out_card hk j)

/-- `SmallTight.G k` (`k ≥ 4`) has no `k`-stable matching on `profile k hk`. -/
theorem not_graphBound {k : ℕ} (hk : 4 ≤ k) : ¬ GraphBound (G k) k := by
  set p := profile k hk
  have hb_band : ∀ {x y : V k} {bs1 bs2 : List (Finset (V k))} {B : Finset (V k)},
      bands k hk x = bs1 ++ B :: bs2 → y ∈ B →
      1 + (bs1.map Finset.card).sum ≤ p.rank x y ∧
      p.rank x y < 1 + (bs1.map Finset.card).sum + B.card :=
    fun heq hy => profile_mem_band hk heq hy
  have hp_self : ∀ x : V k, p.rank x x = 2 * k + 1 := rank_self_eq hk
  have hb0_b1 : p.rank (b 0) (b 1) = 1 := by
    have h := hb_band (x := b 0) (y := b 1) (bs1 := []) (B := {b 1})
      (bs2 := [Finset.univ.image (a0 (k := k)), {b 2}, Finset.univ.image (a2 (k := k)), {w0 ⟨0, by omega⟩}])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_nil, List.sum_nil, Finset.card_singleton] at h; omega
  have hb0_a0 : ∀ j : Fin (k - 1), p.rank (b 0) (a0 j) ≤ k := by
    intro j
    have h := hb_band (x := b 0) (y := a0 j) (bs1 := [{b 1}]) (B := Finset.univ.image (a0 (k := k)))
      (bs2 := [{b 2}, Finset.univ.image (a2 (k := k)), {w0 ⟨0, by omega⟩}])
      rfl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      Finset.card_image_of_injective _ a0_inj, Finset.card_univ, Fintype.card_fin] at h; omega
  have hb0_b2 : p.rank (b 0) (b 2) = k + 1 := by
    have h := hb_band (x := b 0) (y := b 2) (bs1 := [{b 1}, Finset.univ.image (a0 (k := k))])
      (B := {b 2}) (bs2 := [Finset.univ.image (a2 (k := k)), {w0 ⟨0, by omega⟩}])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      Finset.card_image_of_injective _ a0_inj, Finset.card_univ, Fintype.card_fin] at h; omega
  have hb0_a2 : ∀ j : Fin (k - 2), k + 2 ≤ p.rank (b 0) (a2 j) := by
    intro j
    have h := hb_band (x := b 0) (y := a2 j)
      (bs1 := [{b 1}, Finset.univ.image (a0 (k := k)), {b 2}])
      (B := Finset.univ.image (a2 (k := k))) (bs2 := [{w0 ⟨0, by omega⟩}])
      rfl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      Finset.card_image_of_injective _ a0_inj, Finset.card_univ, Fintype.card_fin] at h; omega
  have hb0_w0 : p.rank (b 0) (w0 ⟨0, by omega⟩) = 2 * k := by
    have h := hb_band (x := b 0) (y := w0 ⟨0, by omega⟩)
      (bs1 := [{b 1}, Finset.univ.image (a0 (k := k)), {b 2}, Finset.univ.image (a2 (k := k))])
      (B := {w0 ⟨0, by omega⟩}) (bs2 := [])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      Finset.card_image_of_injective _ a0_inj, Finset.card_image_of_injective _ a2_inj,
      Finset.card_univ, Fintype.card_fin] at h; omega
  have hb1_b2 : p.rank (b 1) (b 2) = 1 := by
    have h := hb_band (x := b 1) (y := b 2) (bs1 := []) (B := {b 2})
      (bs2 := [Finset.univ.image (w0 (k := k)), {b 0},
        insert (a0 ⟨k - 2, by omega⟩) (Finset.univ.image (a2 (k := k)))])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_nil, List.sum_nil, Finset.card_singleton] at h; omega
  have hb1_b0 : p.rank (b 1) (b 0) = k + 1 := by
    have h := hb_band (x := b 1) (y := b 0) (bs1 := [{b 2}, Finset.univ.image (w0 (k := k))])
      (B := {b 0}) (bs2 := [insert (a0 ⟨k - 2, by omega⟩) (Finset.univ.image (a2 (k := k)))])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      Finset.card_image_of_injective _ w0_inj, Finset.card_univ, Fintype.card_fin] at h; omega
  have hb1_a0last : k + 2 ≤ p.rank (b 1) (a0 ⟨k - 2, by omega⟩) := by
    have h := hb_band (x := b 1) (y := a0 ⟨k - 2, by omega⟩)
      (bs1 := [{b 2}, Finset.univ.image (w0 (k := k)), {b 0}])
      (B := insert (a0 ⟨k - 2, by omega⟩) (Finset.univ.image (a2 (k := k)))) (bs2 := [])
      rfl (Finset.mem_insert_self _ _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      Finset.card_image_of_injective _ w0_inj, Finset.card_univ, Fintype.card_fin] at h; omega
  have hb2_b0 : p.rank (b 2) (b 0) = 1 := by
    have h := hb_band (x := b 2) (y := b 0) (bs1 := []) (B := {b 0})
      (bs2 := [Finset.univ.image (a2 (k := k)), {a0 ⟨0, by omega⟩}, {b 1},
        (Finset.univ.filter (fun j : Fin (k - 1) => 1 ≤ j.val ∧ j.val < k - 2)).image (a0 (k := k)),
        {w2 ⟨0, by omega⟩, w2 ⟨1, by omega⟩}])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_nil, List.sum_nil, Finset.card_singleton] at h; omega
  have hb2_a2 : ∀ j : Fin (k - 2), p.rank (b 2) (a2 j) ≤ k - 1 := by
    intro j
    have h := hb_band (x := b 2) (y := a2 j) (bs1 := [{b 0}]) (B := Finset.univ.image (a2 (k := k)))
      (bs2 := [{a0 ⟨0, by omega⟩}, {b 1},
        (Finset.univ.filter (fun j : Fin (k - 1) => 1 ≤ j.val ∧ j.val < k - 2)).image (a0 (k := k)),
        {w2 ⟨0, by omega⟩, w2 ⟨1, by omega⟩}])
      rfl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      Finset.card_image_of_injective _ a2_inj, Finset.card_univ, Fintype.card_fin] at h; omega
  have hb2_b1 : p.rank (b 2) (b 1) = k + 1 := by
    have h := hb_band (x := b 2) (y := b 1)
      (bs1 := [{b 0}, Finset.univ.image (a2 (k := k)), {a0 ⟨0, by omega⟩}]) (B := {b 1})
      (bs2 := [(Finset.univ.filter (fun j : Fin (k - 1) => 1 ≤ j.val ∧ j.val < k - 2)).image (a0 (k := k)),
        {w2 ⟨0, by omega⟩, w2 ⟨1, by omega⟩}])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      Finset.card_image_of_injective _ a2_inj, Finset.card_univ, Fintype.card_fin] at h; omega
  have hb2_w2 : ∀ j : Fin (k - 2), (j.val = 0 ∨ j.val = 1) → 2 * k - 1 ≤ p.rank (b 2) (w2 j) := by
    intro j hj
    have hmem : w2 j ∈ ({w2 (k := k) ⟨0, by omega⟩, w2 ⟨1, by omega⟩} : Finset (V k)) := by
      rcases hj with h0 | h1
      · exact Finset.mem_insert.mpr (Or.inl (congrArg w2 (Fin.ext h0)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg w2 (Fin.ext h1))))
    have h := hb_band (x := b 2) (y := w2 j)
      (bs1 := [{b 0}, Finset.univ.image (a2 (k := k)), {a0 ⟨0, by omega⟩}, {b 1},
        (Finset.univ.filter (fun i : Fin (k - 1) => 1 ≤ i.val ∧ i.val < k - 2)).image (a0 (k := k))])
      (B := {w2 ⟨0, by omega⟩, w2 ⟨1, by omega⟩}) (bs2 := [])
      rfl hmem
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton,
      Finset.card_image_of_injective _ a2_inj, Finset.card_image_of_injective _ a0_inj,
      Finset.card_univ, Fintype.card_fin] at h
    rw [card_fin_filter_Ico (k - 1) 1 (k - 2) (by omega)] at h; omega
  have ha0_b0 : ∀ j : Fin (k - 1), p.rank (a0 j) (b 0) = k + 1 := by
    intro j
    have h := hb_band (x := a0 j) (y := b 0)
      (bs1 := [{mate (a0 j)}, Finset.univ.filter (fun z : V k => padOut k (a0 j) z)])
      (B := {b 0})
      (bs2 := [Finset.univ.filter (fun z : V k =>
        padOut k z (a0 j) ∨ (∃ r : Fin 3, z = b r ∧ r ≠ 0 ∧ partyPad k r (a0 j)))])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton] at h
    rw [a0_out_card hk j] at h; omega
  have ha2_b2 : ∀ j : Fin (k - 2), p.rank (a2 j) (b 2) = k + 1 := by
    intro j
    have h := hb_band (x := a2 j) (y := b 2)
      (bs1 := [{mate (a2 j)}, Finset.univ.filter (fun z : V k => padOut k (a2 j) z)])
      (B := {b 2})
      (bs2 := [Finset.univ.filter (fun z : V k =>
        padOut k z (a2 j) ∨ (∃ r : Fin 3, z = b r ∧ r ≠ 2 ∧ partyPad k r (a2 j)))])
      rfl (Finset.mem_singleton_self _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.card_singleton] at h
    rw [a2_out_card hk j] at h; omega
  refine not_graphBound_of_traps (G k) p k b (fun _ _ h => Sum.inl.inj h)
    isPad mate (Tset k) (Rset k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- hbb
    rintro ⟨r, hr⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change (0 : Fin 3) ≠ 1; decide
    · change (1 : Fin 3) ≠ 2; decide
    · change (2 : Fin 3) ≠ 0; decide
  · -- hb1
    rintro ⟨r, hr⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change p.rank (b 0) (b 1) + k ≤ p.rank (b 0) (b 2); omega
    · change p.rank (b 1) (b 2) + k ≤ p.rank (b 1) (b 0); omega
    · change p.rank (b 2) (b 0) + k ≤ p.rank (b 2) (b 1); omega
  · -- hb2
    rintro ⟨r, hr⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change p.rank (b 0) (b 2) + k ≤ p.rank (b 0) (b 0); rw [rank_self_eq hk]; omega
    · change p.rank (b 1) (b 0) + k ≤ p.rank (b 1) (b 1); rw [rank_self_eq hk]; omega
    · change p.rank (b 2) (b 1) + k ≤ p.rank (b 2) (b 2); rw [rank_self_eq hk]; omega
  · -- hbn
    intro _ y _
    rcases y with s | _
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr trivial
  · -- hpn
    intro _ y _ _
    rcases y with s | _
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr trivial
  · -- hpb
    intro x r hx; exact isPad_ne_b hx r
  · -- hm
    intro x hx
    refine ⟨isPad_mate hx, mate_invol x, ?_, rank_mate_eq_one hk hx⟩
    rcases x with _ | q
    · exact False.elim hx
    · rcases hmq : mate (.inr q) with s | q'
      · exact absurd (hmq ▸ isPad_mate hx) (by simp [isPad])
      · exact Or.inl hmq.symm
  · -- hself
    intro x _; rw [rank_self_eq hk]; omega
  · -- hT_pad
    rintro ⟨r, hr⟩ a ha
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨_, rfl⟩ := ha; trivial
    · simp [Tset] at ha
    · simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨_, rfl⟩ := ha; trivial
  · -- hT_disj
    rintro ⟨r, hr⟩ ⟨s, hs⟩ hne
    have h1 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have h2 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · exact absurd rfl hne
    · simp [Tset]
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      obtain ⟨_, rfl⟩ := hx1; obtain ⟨_, h⟩ := hx2; cases h
    · simp [Tset]
    · exact absurd rfl hne
    · simp [Tset]
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      obtain ⟨_, rfl⟩ := hx1; obtain ⟨_, h⟩ := hx2; cases h
    · simp [Tset]
    · exact absurd rfl hne
  · -- hT_disj_mate
    rintro ⟨r, hr⟩ ⟨s, hs⟩ a ha
    have h1 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have h2 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      simp [Tset, mate, a0, w0, a2, w2] at ha ⊢
    all_goals (obtain ⟨_, rfl⟩ := ha; intro _ h; cases h)
  · -- hR_sub
    rintro ⟨r, hr⟩ w hw
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases w with _ | _ | j | _ | j | _ <;> simp only [isREdge] at hw
      · exact ⟨trivial, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      · exact absurd hw.1 (by decide)
    · simp [Rset] at hw
    · simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases w with _ | _ | j | _ | j | _ <;> simp only [isREdge] at hw
      · exact absurd hw.1 (by decide)
      · exact ⟨trivial, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  · -- hR_good
    rintro ⟨r, hr⟩ w hw
    have hR : isREdge k w ⟨r, hr⟩ := by
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact (Finset.mem_filter.mp hw).2
      · simp [Rset] at hw
      · exact (Finset.mem_filter.mp hw).2
    have hpad : isPad w := by
      rcases w with _ | _ | _ | _ | _ | _ <;> simp only [isREdge] at hR <;> trivial
    have hadj : (G k).Adj w (b ⟨r, hr⟩) := by
      rcases w with _ | q
      · exact False.elim hpad
      · exact isREdge_imp_partyPad hR
    exact ⟨hadj, (pad_rank_le_k_iff hk hpad hadj (isPad_ne_b (isPad_mate hpad) _).symm).mpr
      (Or.inr ⟨⟨r, hr⟩, rfl, hR⟩)⟩
  · -- hR_low
    rintro ⟨r, hr⟩ w hw
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases w with _ | _ | j | _ | j | _ <;> simp only [isREdge] at hw
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hw.2
        rw [hj]; change p.rank (b 0) (b 1) + k ≤ p.rank (b 0) (w0 ⟨0, by omega⟩); omega
      · exact absurd hw.1 (by decide)
    · simp [Rset] at hw
    · simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases w with _ | _ | j | _ | j | _ <;> simp only [isREdge] at hw
      · exact absurd hw.1 (by decide)
      · have hle := hb2_w2 j hw.2
        change p.rank (b 2) (b 0) + k ≤ p.rank (b 2) (w2 j); omega
  · -- hlow
    intro x y hx hadj hne hle
    rcases (pad_rank_le_k_iff hk hx hadj hne).mp hle with hpo | ⟨r, rfl, hR⟩
    · left
      have hy : isPad y := padOut_isPad_right hpo
      refine ⟨hy, ?_⟩
      by_contra hnot
      have hle' : p.rank y x ≤ k := by omega
      have hne' : x ≠ mate y := fun h => hne (by rw [h, mate_invol])
      rcases (pad_rank_le_k_iff hk hy hadj.symm hne').mp hle' with hpo' | ⟨r, hxr, _⟩
      · exact padOut_asym hk hpo hpo'
      · exact isPad_ne_b hx r hxr
    · right
      refine ⟨r, rfl, ?_⟩
      rcases r with ⟨rv, hrv⟩
      have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩
      · have h1 : (⟨1, hrv⟩ : Fin 3) = 1 := rfl
        rw [h1] at hR
        rcases x with _ | _ | _ | _ | _ | _ <;> simp only [isREdge] at hR
        · exact absurd hR.1 (by decide)
        · exact absurd hR.1 (by decide)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩
  · -- hT_block
    rintro ⟨r, hr⟩ w hw a ha
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨j, rfl⟩ := ha
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases w with _ | _ | i | _ | i | _ <;> simp only [isREdge] at hw
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hw.2
        rw [hi]
        refine ⟨Or.inl rfl, ?_, ?_⟩
        · change p.rank (b 0) (a0 j) + k ≤ p.rank (b 0) (w0 ⟨0, by omega⟩)
          have := hb0_a0 j; omega
        · change p.rank (a0 j) (b 0) + k ≤ p.rank (a0 j) (a0 j)
          have := ha0_b0 j; have := hp_self (a0 j); omega
      · exact absurd hw.1 (by decide)
    · simp [Rset] at hw
    · simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨j, rfl⟩ := ha
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases w with _ | _ | i | _ | i | _ <;> simp only [isREdge] at hw
      · exact absurd hw.1 (by decide)
      · refine ⟨trivial, ?_, ?_⟩
        · change p.rank (b 2) (a2 j) + k ≤ p.rank (b 2) (w2 i)
          have := hb2_a2 j; have := hb2_w2 i hw.2; omega
        · change p.rank (a2 j) (b 2) + k ≤ p.rank (a2 j) (a2 j)
          have := ha2_b2 j; have := hp_self (a2 j); omega
  · -- hT_closed
    rintro ⟨r, hr⟩ a ha y hy hne hadj hle
    have hne' : a ≠ mate y := fun h => hne (by rw [h, mate_invol])
    have hpo : padOut k y a := by
      rcases (pad_rank_le_k_iff hk hy hadj hne').mp hle with h | ⟨s, hs, _⟩
      · exact h
      · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [Tset] at ha
        · obtain ⟨_, rfl⟩ := ha; cases hs
        · obtain ⟨_, rfl⟩ := ha; cases hs
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨j, rfl⟩ := ha
      rcases y with _ | _ | i | _ | _ | _ <;> simp only [padOut] at hpo
      exact ⟨i, rfl⟩
    · simp [Tset] at ha
    · simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at ha ⊢
      obtain ⟨j, rfl⟩ := ha
      rcases y with _ | _ | _ | _ | i | _ <;> simp only [padOut] at hpo
      exact ⟨i, rfl⟩
  · -- hT_no_hijack
    rintro ⟨r, hr⟩ a ha hadj
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨j, rfl⟩ := ha
      change partyPad k 1 (a0 j) at hadj
      simp only [partyPad] at hadj
      have hj : j = ⟨k - 2, by omega⟩ := by
        rcases hadj with h | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact Fin.ext h
        · exact absurd h (by decide)
      subst hj
      change p.rank (b 1) (b 2) + k ≤ p.rank (b 1) (a0 ⟨k - 2, by omega⟩)
      omega
    · simp [Tset] at ha
    · simp only [Tset, Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨j, rfl⟩ := ha
      have hge := hb0_a2 j
      change p.rank (b 0) (b 1) + k ≤ p.rank (b 0) (a2 j)
      omega

/-- Exact threshold equality: `graphThreshold (SmallTight.G k) = k + 1` for every `k ≥ 4`. -/
theorem graphThreshold_eq {k : ℕ} (hk : 4 ≤ k) : graphThreshold (G k) = k + 1 :=
  graphThreshold_eq_of_traps (G k) (fun v => le_of_eq (degree_eq hk v)) (not_graphBound hk)

end SmallTight

/-- For every `k ≥ 4`, there is a `2k`-regular graph on `6k - 9` vertices with threshold `k + 1`. -/
theorem exists_regular_card_six_mul_sub_nine {k : ℕ} (hk : 4 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 6 * k - 9 ∧ (∀ v, G.degree v = 2 * k) ∧ graphThreshold G = k + 1 :=
  ⟨SmallTight.V k, inferInstance, inferInstance, SmallTight.G k, inferInstance,
    SmallTight.card_V hk, SmallTight.degree_eq hk, SmallTight.graphThreshold_eq hk⟩

/-- At `k = 4`, there is an `8`-regular `15`-vertex graph with threshold `5` (so `f(4) ≤ 15`). -/
theorem exists_eight_regular_fifteen_threshold_five :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 15 ∧ (∀ v, G.degree v = 8) ∧ graphThreshold G = 5 := by
  simpa using exists_regular_card_six_mul_sub_nine (k := 4) (by omega)

end Roommates


