import RoommatesGraph.Defs
import RoommatesGraph.Bipartite
import RoommatesGraph.CompleteLower
import RoommatesGraph.TwoDegenerateUnbounded
import Mathlib.Data.Finset.Card

/-!
# Exact treedepth phase transition for approximate stability thresholds (Theorem 57)

Determines the exact finite-to-infinite phase transition of the stability threshold `K(G)`
parameterized by **treedepth** `td(G)` (Nešetřil & Ossona de Mendez, *Sparsity*, Ch. 6):

* `td(G) ≤ 1`: `K(G) = 1` (edgeless graphs).
* `td(G) ≤ 2`: `K(G) = 1` (forests of stars, bipartite).
* `td(G) ≤ 3`: `K(G) ≤ 2`, sharp at `K_3` (`td(K_3) = 3`, `K(K_3) = 2`).
* `td(G) ≤ 4`: `K(G) ≤ 3` (no maximum-degree cap).
* `td(G) ≤ 5`: `K(G) ≤ 5` (no maximum-degree cap).
* `td(G) ≤ 6`: `K(G) ≤ 9` (no maximum-degree cap).
* `td(G) = 7`: **unbounded!** For every `k ≥ 1`, there exists a connected graph `G` with
  `td(G) ≤ 7`, `Δ(G) ≤ 2 * k`, and `K(G) = k + 1` (and for `k ≥ 2`, also an even-order
  witness), via `TwoDeg.G k`. Moreover, `td(G) ≤ 7` already attains `degreeThreshold Δ` for
  every `Δ ≥ 0`.

Thus the exact finite-to-infinite treedepth phase transition occurs between **`td = 6`**
(uniformly bounded, `K(G) ≤ 9`) and **`td = 7`** (unbounded, attaining `degreeThreshold Δ`),
reflecting the threshold decomposition `7 = 3 + 4 = td(K_3) + td(B_k)` (for `k ≥ 3`).
-/

namespace Roommates

section TreedepthDefs

/-- Iterating a parent pointer `m` steps upward from `v`. -/
def parentIter {α : Type*} (parent : α → Option α) : ℕ → α → Option α
  | 0, v => some v
  | m + 1, v => (parent v).bind (parentIter parent m)

lemma parentIter_zero {α : Type*} (parent : α → Option α) (v : α) :
    parentIter parent 0 v = some v := rfl

lemma parentIter_succ {α : Type*} (parent : α → Option α) (m : ℕ) (v : α) :
    parentIter parent (m + 1) v = (parent v).bind (parentIter parent m) := rfl

lemma parentIter_add {α : Type*} (parent : α → Option α) (a b : ℕ) (v : α) :
    parentIter parent (a + b) v = (parentIter parent a v).bind (parentIter parent b) := by
  induction a generalizing v with
  | zero => simp [parentIter]
  | succ a ih =>
    rw [Nat.succ_add, parentIter_succ, parentIter_succ]
    cases h : parent v with
    | none => rfl
    | some p => simpa using ih p

/-- A rooted elimination forest of height at most `d` whose ancestor-descendant closure contains
`G`. Levels are `0`-indexed in `Fin d` (roots at level `0`, leaves at level `≤ d - 1`). -/
structure ElimForest {α : Type*} (G : SimpleGraph α) (d : ℕ) where
  level : α → Fin d
  parent : α → Option α
  parent_none_iff : ∀ v, parent v = none ↔ (level v).val = 0
  parent_level : ∀ v p, parent v = some p → (level p).val + 1 = (level v).val
  adj_anc : ∀ u v, G.Adj u v →
    ((level u).val < (level v).val ∧
      parentIter parent ((level v).val - (level u).val) v = some u) ∨
    ((level v).val < (level u).val ∧
      parentIter parent ((level u).val - (level v).val) u = some v)

/-- A simple graph `G` has treedepth at most `d` (`td(G) ≤ d`) if it admits an elimination forest
of height at most `d`. -/
def TreedepthLe {α : Type*} (G : SimpleGraph α) (d : ℕ) : Prop :=
  Nonempty (ElimForest G d)

namespace ElimForest

variable {α : Type*} {G : SimpleGraph α} {d : ℕ}

/-- The unique ancestor of `v` at level `l` (when `l ≤ level v`), or `none` if `level v < l`. -/
def ancAt (f : ElimForest G d) (l : ℕ) (v : α) : Option α :=
  if l ≤ (f.level v).val then parentIter f.parent ((f.level v).val - l) v else none

lemma parentIter_some_of_le (f : ElimForest G d) :
    ∀ m : ℕ, ∀ v : α, m ≤ (f.level v).val →
      ∃ u, parentIter f.parent m v = some u ∧ (f.level u).val + m = (f.level v).val
  | 0, v, _ => ⟨v, rfl, by omega⟩
  | m + 1, v, hm => by
    cases hp : f.parent v with
    | none =>
      have h0 := (f.parent_none_iff v).mp hp
      omega
    | some p =>
      have hpl := f.parent_level v p hp
      obtain ⟨u, hu, hul⟩ := parentIter_some_of_le f m p (by omega)
      refine ⟨u, ?_, by omega⟩
      simp [parentIter_succ, hp, hu]

lemma ancAt_isSome (f : ElimForest G d) {l : ℕ} {v : α} (hl : l ≤ (f.level v).val) :
    ∃ u, f.ancAt l v = some u ∧ (f.level u).val = l := by
  obtain ⟨u, hu, hul⟩ := f.parentIter_some_of_le ((f.level v).val - l) v (by omega)
  refine ⟨u, ?_, by omega⟩
  simp [ancAt, hl, hu]

lemma ancAt_eq_some_level (f : ElimForest G d) {l : ℕ} {v u : α} (h : f.ancAt l v = some u) :
    l ≤ (f.level v).val ∧ (f.level u).val = l := by
  unfold ancAt at h
  split_ifs at h with hl
  · obtain ⟨u', hu', hul'⟩ := f.parentIter_some_of_le ((f.level v).val - l) v (by omega)
    rw [hu'] at h
    injection h with heq
    subst heq
    exact ⟨hl, by omega⟩

lemma ancAt_self (f : ElimForest G d) (v : α) :
    f.ancAt (f.level v).val v = some v := by
  simp [ancAt, parentIter]

lemma ancAt_trans (f : ElimForest G d) {l₁ l₂ : ℕ} {v w : α}
    (hl : l₁ ≤ l₂) (hw : f.ancAt l₂ v = some w) :
    f.ancAt l₁ v = f.ancAt l₁ w := by
  have ⟨hl₂, hwl⟩ := f.ancAt_eq_some_level hw
  have hl₁v : l₁ ≤ (f.level v).val := le_trans hl hl₂
  have hl₁w : l₁ ≤ (f.level w).val := by omega
  unfold ancAt at hw ⊢
  rw [if_pos hl₂] at hw
  rw [if_pos hl₁v, if_pos hl₁w]
  have hsub : (f.level v).val - l₁ = ((f.level v).val - l₂) + ((f.level w).val - l₁) := by omega
  rw [hsub, parentIter_add, hw]
  rfl

lemma adj_level_ne (f : ElimForest G d) {u v : α} (h : G.Adj u v) :
    (f.level u).val ≠ (f.level v).val := by
  rcases f.adj_anc u v h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega

lemma adj_ancAt (f : ElimForest G d) {u v : α} (h : G.Adj u v)
    (hlt : (f.level u).val < (f.level v).val) :
    f.ancAt (f.level u).val v = some u := by
  rcases f.adj_anc u v h with ⟨_, hanc⟩ | ⟨hlt', _⟩
  · simp [ancAt, le_of_lt hlt, hanc]
  · omega

lemma adj_ancAt_eq (f : ElimForest G d) {u v : α} (h : G.Adj u v)
    (hlt : (f.level u).val < (f.level v).val) {l : ℕ} (hl : l ≤ (f.level u).val) :
    f.ancAt l v = f.ancAt l u :=
  f.ancAt_trans hl (f.adj_ancAt h hlt)

lemma ancAt_eq_of_adj_le (f : ElimForest G d) {u v : α} (h : G.Adj u v)
    {l : ℕ} (hlu : l ≤ (f.level u).val) (hlv : l ≤ (f.level v).val) :
    f.ancAt l u = f.ancAt l v := by
  rcases lt_or_gt_of_ne (f.adj_level_ne h) with hlt | hgt
  · exact (f.adj_ancAt_eq h hlt hlu).symm
  · exact f.adj_ancAt_eq h.symm hgt hlv

/-- Every vertex `v` has at most `(f.level v).val` neighbors at strictly smaller levels. -/
lemma card_anc_neighbors_le [Fintype α] [DecidableRel G.Adj] (f : ElimForest G d) (v : α) :
    ((G.neighborFinset v).filter (fun u ↦ (f.level u).val < (f.level v).val)).card ≤
      (f.level v).val := by
  classical
  have hinj : Set.InjOn (fun u ↦ (f.level u).val)
      (((G.neighborFinset v).filter (fun u ↦ (f.level u).val < (f.level v).val)) : Set α) := by
    intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    have heq' : (f.level u₁).val = (f.level u₂).val := heq
    have h1 := f.adj_ancAt hu₁.1.symm hu₁.2
    have h2 := f.adj_ancAt hu₂.1.symm hu₂.2
    rw [heq'] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  have hsub :
      (((G.neighborFinset v).filter (fun u ↦ (f.level u).val < (f.level v).val)).image
        (fun u ↦ (f.level u).val)) ⊆ Finset.range (f.level v).val := by
    intro l hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    rw [Finset.mem_filter] at hu
    exact Finset.mem_range.mpr hu.2
  calc
    ((G.neighborFinset v).filter (fun u ↦ (f.level u).val < (f.level v).val)).card
        = (((G.neighborFinset v).filter (fun u ↦ (f.level u).val < (f.level v).val)).image
            (fun u ↦ (f.level u).val)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (f.level v).val).card := Finset.card_le_card hsub
    _ = (f.level v).val := Finset.card_range _

/-- Every vertex `v` at the bottom level `d - 1` has degree at most `d - 1`. -/
lemma degree_le_of_level_max [Fintype α] [DecidableRel G.Adj] (f : ElimForest G d) {v : α}
    (hv : (f.level v).val + 1 = d) :
    G.degree v ≤ d - 1 := by
  have hsub : G.neighborFinset v ⊆
      (G.neighborFinset v).filter (fun u ↦ (f.level u).val < (f.level v).val) := by
    intro u hu
    rw [Finset.mem_filter]
    refine ⟨hu, ?_⟩
    rw [SimpleGraph.mem_neighborFinset] at hu
    have hne := f.adj_level_ne hu
    have hlt := (f.level u).isLt
    omega
  calc
    G.degree v = (G.neighborFinset v).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ ((G.neighborFinset v).filter (fun u ↦ (f.level u).val < (f.level v).val)).card :=
        Finset.card_le_card hsub
    _ ≤ (f.level v).val := f.card_anc_neighbors_le v
    _ = d - 1 := by omega

end ElimForest

theorem TreedepthLe.mono {α : Type*} {G : SimpleGraph α} {d d' : ℕ}
    (h : TreedepthLe G d) (hle : d ≤ d') : TreedepthLe G d' := by
  obtain ⟨f⟩ := h
  refine ⟨{
    level := fun v ↦ ⟨(f.level v).val, lt_of_lt_of_le (f.level v).isLt hle⟩
    parent := f.parent
    parent_none_iff := f.parent_none_iff
    parent_level := f.parent_level
    adj_anc := f.adj_anc
  }⟩

theorem TreedepthLe.of_le {α : Type*} {G H : SimpleGraph α} {d : ℕ}
    (hGH : G ≤ H) (h : TreedepthLe H d) : TreedepthLe G d := by
  obtain ⟨f⟩ := h
  refine ⟨{
    level := f.level
    parent := f.parent
    parent_none_iff := f.parent_none_iff
    parent_level := f.parent_level
    adj_anc := fun u v huv ↦ f.adj_anc u v (hGH huv)
  }⟩

theorem treedepthLe_zero_iff {α : Type*} (G : SimpleGraph α) :
    TreedepthLe G 0 ↔ IsEmpty α := by
  constructor
  · rintro ⟨f⟩
    exact ⟨fun v ↦ Fin.elim0 (f.level v)⟩
  · intro h
    refine ⟨{
      level := fun v ↦ h.elim v
      parent := fun v ↦ h.elim v
      parent_none_iff := fun v ↦ h.elim v
      parent_level := fun v ↦ h.elim v
      adj_anc := fun u ↦ h.elim u
    }⟩

theorem treedepthLe_one_iff {α : Type*} (G : SimpleGraph α) :
    TreedepthLe G 1 ↔ G = ⊥ := by
  constructor
  · rintro ⟨f⟩
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    have hne := f.adj_level_ne huv
    have hu := (f.level u).isLt
    have hv := (f.level v).isLt
    omega
  · rintro rfl
    refine ⟨{
      level := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      parent := fun _ ↦ none
      parent_none_iff := fun _ ↦ by simp
      parent_level := fun _ _ h ↦ by cases h
      adj_anc := fun _ _ h ↦ False.elim h
    }⟩

/-- The complete graph `K_d` on `Fin d` has treedepth at most `d`. -/
theorem treedepthLe_completeGraph (d : ℕ) :
    TreedepthLe (⊤ : SimpleGraph (Fin d)) d := by
  let par : Fin d → Option (Fin d) := fun i ↦
    if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none
  have hiter : ∀ m : ℕ, ∀ i : Fin d, m ≤ i.val →
      parentIter par m i = some ⟨i.val - m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro i _; simp [parentIter]
    | succ m ih =>
      intro i hm
      have hpos : 0 < i.val := by omega
      have hpar : par i = some ⟨i.val - 1, by omega⟩ := by simp [par, hpos]
      rw [parentIter_succ, hpar]
      have hsub : m ≤ (⟨i.val - 1, by omega⟩ : Fin d).val := by dsimp only; omega
      have hih := ih ⟨i.val - 1, by omega⟩ hsub
      simpa [Option.bind, Nat.sub_sub, Nat.add_comm] using hih
  refine ⟨{
    level := id
    parent := par
    parent_none_iff := fun i ↦ by
      dsimp only [par, id]
      split_ifs with h <;> constructor <;> intro h' <;> first | omega | cases h' | rfl
    parent_level := fun i p hp ↦ by
      dsimp only [par, id] at hp ⊢
      split_ifs at hp with h
      · injection hp with hp'
        subst hp'
        dsimp only
        omega
    adj_anc := fun u v huv ↦ by
      have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        refine ⟨hlt, ?_⟩
        change parentIter par (v.val - u.val) v = some u
        rw [hiter (v.val - u.val) v (by omega)]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · right
        refine ⟨hgt, ?_⟩
        change parentIter par (u.val - v.val) u = some v
        rw [hiter (u.val - v.val) u (by omega)]
        congr 1
        exact Fin.ext (by dsimp only; omega)
  }⟩

end TreedepthDefs

/-! ### Part 2: General immunity and level-extension helpers -/

section MatchingHelpers

variable {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- If `u`'s current rank is at most `k`, then `(u, v)` cannot `k`-block `μ`. -/
lemma not_isKBlockingPair_of_rank_le (p : GraphProfile G) {k : ℕ} {μ : Matching α} {u v : α}
    (hu : p.rank u (μ.val u) ≤ k) : ¬ IsKBlockingPair G p.rank k μ u v := by
  intro hb
  have hpos := p.rank_pos u v hb.1
  have hgain := hb.2.2.1
  omega

/-- Symmetric immunity: if `v`'s current rank is at most `k`, `(u, v)` cannot `k`-block `μ`. -/
lemma not_isKBlockingPair_of_rank_le_right (p : GraphProfile G) {k : ℕ} {μ : Matching α} {u v : α}
    (hv : p.rank v (μ.val v) ≤ k) : ¬ IsKBlockingPair G p.rank k μ u v := by
  intro hb
  have hpos := p.rank_pos v u hb.1.symm
  have hgain := hb.2.2.2
  omega

/-- If `u` ranks `μ u` at least as well as `v` (for `k ≥ 1`), then `(u, v)` cannot `k`-block `μ`. -/
lemma not_isKBlockingPair_of_rank_le_rank (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching α} {u v : α} (hu : p.rank u (μ.val u) ≤ p.rank u v) :
    ¬ IsKBlockingPair G p.rank k μ u v := by
  intro hb
  have hgain := hb.2.2.1
  omega

/-- Symmetric preference stability: if `v` ranks `μ v` at least as well as `u`, `(u, v)` cannot
`k`-block `μ`. -/
lemma not_isKBlockingPair_of_rank_le_rank_right (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching α} {u v : α} (hv : p.rank v (μ.val v) ≤ p.rank v u) :
    ¬ IsKBlockingPair G p.rank k μ u v := by
  intro hb
  have hgain := hb.2.2.2
  omega

/-- Core rank bound from an excluded neighbor set `B`:
if `y` is a neighbor of `x` minimizing `p.rank x` outside `B`, then `p.rank x y ≤ B.card + 1`. -/
lemma rank_le_card_excluded_add_one [DecidableEq α] (p : GraphProfile G) (x : α)
    (B : Finset α) {y : α} (hy_adj : G.Adj x y)
    (hmin : ∀ z, G.Adj x z → z ∉ B → p.rank x y ≤ p.rank x z) :
    p.rank x y ≤ B.card + 1 := by
  have hypos := p.rank_pos x y hy_adj
  have hyle := p.rank_le x y hy_adj
  have hinj : ∀ r ∈ Finset.range (p.rank x y - 1),
      ∃ z ∈ B, G.Adj x z ∧ p.rank x z = r + 1 := by
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨z, hz_adj, hzr⟩ := p.exists_rank_eq x (r := r + 1) (by omega) (by omega)
    have hzB : z ∈ B := by
      by_contra hnot
      have := hmin z hz_adj hnot
      omega
    exact ⟨z, hzB, hz_adj, hzr⟩
  classical
  have hcard : (Finset.range (p.rank x y - 1)).card ≤ B.card := by
    let S := (G.neighborFinset x).filter (fun z ↦ p.rank x z < p.rank x y)
    have hSB : S ⊆ B := by
      intro z hz
      simp only [S, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
      by_contra hnot
      have := hmin z hz.1 hnot
      omega
    have hbij : (Finset.range (p.rank x y - 1)).card ≤ S.card := by
      have hsub : Finset.range (p.rank x y - 1) ⊆ S.image (fun z ↦ p.rank x z - 1) := by
        intro r hr
        obtain ⟨z, _, hz_adj, hzr⟩ := hinj r hr
        rw [Finset.mem_image]
        refine ⟨z, ?_, by omega⟩
        simp only [S, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        have hrlt : r < p.rank x y - 1 := Finset.mem_range.mp hr
        exact ⟨hz_adj, by omega⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    exact le_trans hbij (Finset.card_le_card hSB)
  rw [Finset.card_range] at hcard
  omega

/-- If every neighbor of `x` lies in `B`, then `p.rank x x ≤ B.card + 1`. -/
lemma rank_self_le_card_excluded_add_one (p : GraphProfile G) (x : α) (B : Finset α)
    (hsub : G.neighborFinset x ⊆ B) :
    p.rank x x ≤ B.card + 1 := by
  rw [p.rank_self, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Nat.add_le_add_right (Finset.card_le_card hsub) 1

/-- Minimum-rank element of a finset `S` according to `p.rank x` (or `none` if `S = ∅`). -/
noncomputable def minRank (p : GraphProfile G) (x : α) (S : Finset α) : Option α :=
  if h : S.Nonempty then
    some (Classical.choose (Finset.exists_min_image S (p.rank x) h))
  else none

lemma minRank_eq_none_iff (p : GraphProfile G) (x : α) (S : Finset α) :
    minRank p x S = none ↔ S = ∅ := by
  unfold minRank
  split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma minRank_mem (p : GraphProfile G) (x : α) {S : Finset α} {y : α}
    (h : minRank p x S = some y) : y ∈ S := by
  unfold minRank at h
  split_ifs at h with hne
  injection h with hy
  rw [← hy]
  exact (Classical.choose_spec (Finset.exists_min_image S (p.rank x) hne)).1

lemma minRank_le (p : GraphProfile G) (x : α) {S : Finset α} {y z : α}
    (h : minRank p x S = some y) (hz : z ∈ S) : p.rank x y ≤ p.rank x z := by
  unfold minRank at h
  split_ifs at h with hne
  injection h with hy
  rw [← hy]
  exact (Classical.choose_spec (Finset.exists_min_image S (p.rank x) hne)).2 z hz

lemma minRank_isSome (p : GraphProfile G) (x : α) {S : Finset α} (h : S.Nonempty) :
    ∃ y, minRank p x S = some y := by
  refine ⟨Classical.choose (Finset.exists_min_image S (p.rank x) h), ?_⟩
  unfold minRank
  simp [h]

/-- Construct a `Matching α` from any involutive function `g : α → α`. -/
def matchingOfInvol (g : α → α) (hg : ∀ v, g (g v) = v) : Matching α :=
  ⟨⟨g, g, hg, hg⟩, hg⟩

omit [Fintype α] in
@[simp] lemma matchingOfInvol_val (g : α → α) (hg : ∀ v, g (g v) = v) (v : α) :
    (matchingOfInvol g hg).val v = g v := rfl

/-- Underlying map of `extendLevel`. -/
noncomputable def extendLevelFun {d : ℕ} (f : ElimForest G d) (ℓ : ℕ)
    (μ : Matching α) (pick : α → Option α) (v : α) : α := by
  classical
  exact if (f.level v).val = ℓ then
    match pick v with
    | some y => y
    | none => μ.val v
  else if ℓ < (f.level v).val then
    match f.ancAt ℓ v with
    | some x => if pick x = some v then x else μ.val v
    | none => μ.val v
  else μ.val v

/-- Extend a matching `μ` by simultaneously matching vertices at level `ℓ` in an elimination
forest `f` to chosen unmatched proper descendants. -/
noncomputable def extendLevel {d : ℕ} (f : ElimForest G d) (ℓ : ℕ)
    (μ : Matching α) (pick : α → Option α)
    (hpick : ∀ x y, pick x = some y →
      (f.level x).val = ℓ ∧ ℓ < (f.level y).val ∧ f.ancAt ℓ y = some x ∧
      G.Adj x y ∧ μ.val x = x ∧ μ.val y = y) : Matching α :=
  matchingOfInvol (extendLevelFun f ℓ μ pick) (by
    intro v
    classical
    unfold extendLevelFun
    by_cases hvℓ : (f.level v).val = ℓ
    · simp only [hvℓ, ↓reduceIte]
      cases hp : pick v with
      | none =>
        have hμ : μ.val (μ.val v) = v := μ.2 v
        by_cases h1 : (f.level (μ.val v)).val = ℓ
        · simp only [h1, ↓reduceIte]
          cases hp2 : pick (μ.val v) with
          | none => exact hμ
          | some y =>
            have ⟨_, _, _, _, hfix, _⟩ := hpick (μ.val v) y hp2
            rw [hμ] at hfix; rw [← hfix] at hp2; rw [hp] at hp2; cases hp2
        · by_cases h2 : ℓ < (f.level (μ.val v)).val
          · simp only [h1, h2, ↓reduceIte]
            cases ha : f.ancAt ℓ (μ.val v) with
            | none => exact hμ
            | some x =>
              by_cases hpx : pick x = some (μ.val v)
              · have ⟨_, _, _, _, _, hfix⟩ := hpick x (μ.val v) hpx
                rw [hμ] at hfix; rw [← hfix] at h1; exact absurd hvℓ h1
              · simp [hpx, hμ]
          · simp [h1, h2, hμ]
      | some y =>
        have ⟨_, hlt, hanc, _, _, _⟩ := hpick v y hp
        have hne : (f.level y).val ≠ ℓ := by omega
        simp [hne, hlt, hanc, hp]
    · by_cases hlt : ℓ < (f.level v).val
      · simp only [hvℓ, hlt, ↓reduceIte]
        cases ha : f.ancAt ℓ v with
        | none =>
          obtain ⟨u, hu, _⟩ := f.ancAt_isSome (le_of_lt hlt)
          rw [hu] at ha; cases ha
        | some x =>
          by_cases hpx : pick x = some v
          · simp only [hpx, ↓reduceIte]
            have ⟨hxℓ, _, _, _, _, _⟩ := hpick x v hpx
            simp [hxℓ]
          · simp only [hpx, ↓reduceIte]
            have hμ : μ.val (μ.val v) = v := μ.2 v
            by_cases h1 : (f.level (μ.val v)).val = ℓ
            · simp only [h1, ↓reduceIte]
              cases hp2 : pick (μ.val v) with
              | none => exact hμ
              | some y =>
                have ⟨_, _, _, _, hfix, _⟩ := hpick (μ.val v) y hp2
                rw [hμ] at hfix; rw [← hfix] at h1; exact absurd h1 hvℓ
            · by_cases h2 : ℓ < (f.level (μ.val v)).val
              · simp only [h1, h2, ↓reduceIte]
                cases ha2 : f.ancAt ℓ (μ.val v) with
                | none => exact hμ
                | some x2 =>
                  by_cases hpx2 : pick x2 = some (μ.val v)
                  · have ⟨_, _, _, _, _, hfix⟩ := hpick x2 (μ.val v) hpx2
                    rw [hμ] at hfix; rw [← hfix] at ha2; rw [ha] at ha2
                    injection ha2 with hx2; subst hx2
                    rw [← hfix] at hpx2; exact absurd hpx2 hpx
                  · simp [hpx2, hμ]
              · simp [h1, h2, hμ]
      · simp only [hvℓ, hlt, ↓reduceIte]
        have hμ : μ.val (μ.val v) = v := μ.2 v
        by_cases h1 : (f.level (μ.val v)).val = ℓ
        · simp only [h1, ↓reduceIte]
          cases hp2 : pick (μ.val v) with
          | none => exact hμ
          | some y =>
            have ⟨_, _, _, _, hfix, _⟩ := hpick (μ.val v) y hp2
            rw [hμ] at hfix; rw [← hfix] at h1; exact absurd h1 hvℓ
        · by_cases h2 : ℓ < (f.level (μ.val v)).val
          · simp only [h1, h2, ↓reduceIte]
            cases ha2 : f.ancAt ℓ (μ.val v) with
            | none => exact hμ
            | some x2 =>
              by_cases hpx2 : pick x2 = some (μ.val v)
              · have ⟨_, _, _, _, _, hfix⟩ := hpick x2 (μ.val v) hpx2
                rw [hμ] at hfix; rw [← hfix] at h2; exact absurd h2 hlt
              · simp [hpx2, hμ]
          · simp [h1, h2, hμ])

omit [Fintype α] [DecidableRel G.Adj] in
lemma extendLevel_isAcceptable {d : ℕ} (f : ElimForest G d) (ℓ : ℕ)
    (μ : Matching α) (hμ : IsAcceptable G μ) (pick : α → Option α)
    (hpick : ∀ x y, pick x = some y →
      (f.level x).val = ℓ ∧ ℓ < (f.level y).val ∧ f.ancAt ℓ y = some x ∧
      G.Adj x y ∧ μ.val x = x ∧ μ.val y = y) :
    IsAcceptable G (extendLevel f ℓ μ pick hpick) := by
  intro v
  classical
  show extendLevelFun f ℓ μ pick v = v ∨ G.Adj v (extendLevelFun f ℓ μ pick v)
  unfold extendLevelFun
  by_cases hvℓ : (f.level v).val = ℓ
  · simp only [hvℓ, ↓reduceIte]
    cases hp : pick v with
    | none => exact hμ v
    | some y => exact Or.inr (hpick v y hp).2.2.2.1
  · by_cases hlt : ℓ < (f.level v).val
    · simp only [hvℓ, hlt, ↓reduceIte]
      cases ha : f.ancAt ℓ v with
      | none => exact hμ v
      | some x =>
        by_cases hpx : pick x = some v
        · simp only [hpx, ↓reduceIte]
          exact Or.inr (hpick x v hpx).2.2.2.1.symm
        · simp only [hpx, ↓reduceIte]; exact hμ v
    · simp only [hvℓ, hlt, ↓reduceIte]; exact hμ v

omit [Fintype α] [DecidableRel G.Adj] in
lemma extendLevel_val_of_pick {d : ℕ} (f : ElimForest G d) (ℓ : ℕ)
    (μ : Matching α) (pick : α → Option α)
    (hpick : ∀ x y, pick x = some y →
      (f.level x).val = ℓ ∧ ℓ < (f.level y).val ∧ f.ancAt ℓ y = some x ∧
      G.Adj x y ∧ μ.val x = x ∧ μ.val y = y)
    {x y : α} (hp : pick x = some y) :
    (extendLevel f ℓ μ pick hpick).val x = y ∧
    (extendLevel f ℓ μ pick hpick).val y = x := by
  have ⟨hxℓ, hlt, hanc, _, _, _⟩ := hpick x y hp
  constructor
  · change extendLevelFun f ℓ μ pick x = y
    unfold extendLevelFun; simp [hxℓ, hp]
  · change extendLevelFun f ℓ μ pick y = x
    unfold extendLevelFun
    have hne : (f.level y).val ≠ ℓ := by omega
    simp [hne, hlt, hanc, hp]

omit [Fintype α] [DecidableRel G.Adj] in
lemma extendLevel_val_of_matched {d : ℕ} (f : ElimForest G d) (ℓ : ℕ)
    (μ : Matching α) (pick : α → Option α)
    (hpick : ∀ x y, pick x = some y →
      (f.level x).val = ℓ ∧ ℓ < (f.level y).val ∧ f.ancAt ℓ y = some x ∧
      G.Adj x y ∧ μ.val x = x ∧ μ.val y = y)
    {v : α} (hv : μ.val v ≠ v) :
    (extendLevel f ℓ μ pick hpick).val v = μ.val v := by
  classical
  change extendLevelFun f ℓ μ pick v = μ.val v
  unfold extendLevelFun
  by_cases hvℓ : (f.level v).val = ℓ
  · simp only [hvℓ, ↓reduceIte]
    cases hp : pick v with
    | none => rfl
    | some y => exact absurd (hpick v y hp).2.2.2.2.1 hv
  · by_cases hlt : ℓ < (f.level v).val
    · simp only [hvℓ, hlt, ↓reduceIte]
      cases ha : f.ancAt ℓ v with
      | none => rfl
      | some x =>
        by_cases hpx : pick x = some v
        · exact absurd (hpick x v hpx).2.2.2.2.2 hv
        · simp [hpx]
    · simp [hvℓ, hlt]

omit [Fintype α] [DecidableRel G.Adj] in
lemma extendLevel_val_of_level_lt {d : ℕ} (f : ElimForest G d) (ℓ : ℕ)
    (μ : Matching α) (pick : α → Option α)
    (hpick : ∀ x y, pick x = some y →
      (f.level x).val = ℓ ∧ ℓ < (f.level y).val ∧ f.ancAt ℓ y = some x ∧
      G.Adj x y ∧ μ.val x = x ∧ μ.val y = y)
    {v : α} (hv : (f.level v).val < ℓ) :
    (extendLevel f ℓ μ pick hpick).val v = μ.val v := by
  change extendLevelFun f ℓ μ pick v = μ.val v
  unfold extendLevelFun
  have h1 : (f.level v).val ≠ ℓ := by omega
  have h2 : ¬ (ℓ < (f.level v).val) := by omega
  simp [h1, h2]

omit [Fintype α] [DecidableRel G.Adj] in
lemma extendLevel_val_of_level_eq_none {d : ℕ} (f : ElimForest G d) (ℓ : ℕ)
    (μ : Matching α) (pick : α → Option α)
    (hpick : ∀ x y, pick x = some y →
      (f.level x).val = ℓ ∧ ℓ < (f.level y).val ∧ f.ancAt ℓ y = some x ∧
      G.Adj x y ∧ μ.val x = x ∧ μ.val y = y)
    {v : α} (hv : (f.level v).val = ℓ) (hp : pick v = none) :
    (extendLevel f ℓ μ pick hpick).val v = μ.val v := by
  change extendLevelFun f ℓ μ pick v = μ.val v
  unfold extendLevelFun; simp [hv, hp]

omit [Fintype α] [DecidableRel G.Adj] in
lemma extendLevel_val_of_level_gt_ne {d : ℕ} (f : ElimForest G d) (ℓ : ℕ)
    (μ : Matching α) (pick : α → Option α)
    (hpick : ∀ x y, pick x = some y →
      (f.level x).val = ℓ ∧ ℓ < (f.level y).val ∧ f.ancAt ℓ y = some x ∧
      G.Adj x y ∧ μ.val x = x ∧ μ.val y = y)
    {v : α} (hv : ℓ < (f.level v).val) (hne : ∀ x, pick x ≠ some v) :
    (extendLevel f ℓ μ pick hpick).val v = μ.val v := by
  classical
  change extendLevelFun f ℓ μ pick v = μ.val v
  unfold extendLevelFun
  have h1 : (f.level v).val ≠ ℓ := by omega
  simp only [h1, hv, ↓reduceIte]
  cases ha : f.ancAt ℓ v with
  | none => rfl
  | some x => simp [hne x]

end MatchingHelpers

/-! ### Part 3: Small-treedepth upper bounds (`td ≤ 1, 2, 3`) -/

section SmallTreedepth

variable {α : Type*} [Fintype α]

/-- `td(G) ≤ 2` implies `G` is bipartite (`2`-colorable), hence `K(G) = 1`. -/
theorem graphBound_one_of_treedepthLe_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (htd : TreedepthLe G 2) : GraphBound G 1 := by
  obtain ⟨f⟩ := htd
  refine graphBound_one_of_bipartite (fun v ↦ decide ((f.level v).val = 0)) fun u v huv ↦ ?_
  have hne := f.adj_level_ne huv
  have hu := (f.level u).isLt
  have hv := (f.level v).isLt
  by_cases h0 : (f.level u).val = 0 <;> simp [h0] <;> omega

theorem graphThreshold_eq_one_of_treedepthLe_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (htd : TreedepthLe G 2) : graphThreshold G = 1 :=
  le_antisymm (graphThreshold_le (by omega) (graphBound_one_of_treedepthLe_two G htd))
    (graphThreshold_spec G).1

theorem graphThreshold_eq_one_of_treedepthLe_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (htd : TreedepthLe G 1) : graphThreshold G = 1 :=
  graphThreshold_eq_one_of_treedepthLe_two G (htd.mono (by omega))

/-- **`td(G) ≤ 3 ⇒ K(G) ≤ 2` (exact maximum `2`, attained by `K_3`).** -/
theorem graphBound_two_of_treedepthLe_three (G : SimpleGraph α) [DecidableRel G.Adj]
    (htd : TreedepthLe G 3) : GraphBound G 2 := by
  classical
  obtain ⟨f⟩ := htd
  intro p
  let cand0 : α → Finset α := fun r ↦
    if (f.level r).val = 0 then
      (G.neighborFinset r).filter (fun x ↦
        (f.level x).val = 2 ∨ ((f.level x).val = 1 ∧ p.rank x r ≤ 2))
    else ∅
  let pick0 : α → Option α := fun r ↦ minRank p r (cand0 r)
  have hpick0 : ∀ x y, pick0 x = some y →
      (f.level x).val = 0 ∧ 0 < (f.level y).val ∧ f.ancAt 0 y = some x ∧
      G.Adj x y ∧ (emptyMatching α).val x = x ∧ (emptyMatching α).val y = y := by
    intro x y h
    have hmem := minRank_mem p x h
    by_cases hx0 : (f.level x).val = 0
    · simp only [cand0, hx0, ↓reduceIte, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hmem
      have hypos : 0 < (f.level y).val := by rcases hmem.2 with h2 | ⟨h1, _⟩ <;> omega
      have hanc : f.ancAt 0 y = some x := by
        simpa [hx0] using f.adj_ancAt hmem.1 (by omega)
      exact ⟨hx0, hypos, hanc, hmem.1, rfl, rfl⟩
    · dsimp only [cand0] at hmem
      rw [if_neg hx0] at hmem
      exact absurd hmem (Finset.notMem_empty y)
  let μ₁ := extendLevel f 0 (emptyMatching α) pick0 hpick0
  have hμ₁ : IsAcceptable G μ₁ :=
    extendLevel_isAcceptable f 0 _ (isAcceptable_emptyMatching G) pick0 hpick0
  let cand1 : α → Finset α := fun u ↦
    if (f.level u).val = 1 ∧ μ₁.val u = u then
      (G.neighborFinset u).filter (fun y ↦ (f.level y).val = 2 ∧ μ₁.val y = y)
    else ∅
  let pick1 : α → Option α := fun u ↦ minRank p u (cand1 u)
  have hpick1 : ∀ x y, pick1 x = some y →
      (f.level x).val = 1 ∧ 1 < (f.level y).val ∧ f.ancAt 1 y = some x ∧
      G.Adj x y ∧ μ₁.val x = x ∧ μ₁.val y = y := by
    intro x y h
    have hmem := minRank_mem p x h
    by_cases hx1 : (f.level x).val = 1 ∧ μ₁.val x = x
    · simp only [cand1, hx1, and_self, ↓reduceIte, Finset.mem_filter,
        SimpleGraph.mem_neighborFinset] at hmem
      have hanc : f.ancAt 1 y = some x := by
        simpa [hx1.1] using f.adj_ancAt hmem.1 (by omega)
      exact ⟨hx1.1, by omega, hanc, hmem.1, hx1.2, hmem.2.2⟩
    · dsimp only [cand1] at hmem
      rw [if_neg hx1] at hmem
      exact absurd hmem (Finset.notMem_empty y)
  let μ₂ := extendLevel f 1 μ₁ pick1 hpick1
  have hμ₂ : IsAcceptable G μ₂ := extendLevel_isAcceptable f 1 μ₁ hμ₁ pick1 hpick1
  refine ⟨μ₂, hμ₂, fun a b hb ↦ ?_⟩
  have hsymm : ∀ u v, IsKBlockingPair G p.rank 2 μ₂ u v →
      (f.level u).val < (f.level v).val → False := by
    intro u v hblk hlt
    have hadj : G.Adj u v := hblk.1
    have hlu := (f.level u).isLt
    have hlv := (f.level v).isLt
    have hL2_matched : ∀ y, (f.level y).val = 2 → μ₂.val y ≠ y → p.rank y (μ₂.val y) ≤ 2 := by
      intro y hy hne
      have hadj_y : G.Adj y (μ₂.val y) := (hμ₂ y).resolve_left hne
      have hdeg := f.degree_le_of_level_max (v := y) (by omega)
      have hle := p.rank_le y (μ₂.val y) hadj_y
      omega
    have hcases : ((f.level u).val = 0 ∧ (f.level v).val = 1) ∨
        ((f.level u).val = 0 ∧ (f.level v).val = 2) ∨
        ((f.level u).val = 1 ∧ (f.level v).val = 2) := by omega
    rcases hcases with ⟨hu0, hv1⟩ | ⟨hu0, hv2⟩ | ⟨hu1, hv2⟩
    · -- Case `(0, 1)`
      have hv_ne_μ₁ : μ₁.val v ≠ v → False := by
        intro hvm
        have hanc0 : f.ancAt 0 v = some u := by simpa [hu0] using f.adj_ancAt hadj (by omega)
        have hpick_u : pick0 u = some v := by
          change extendLevelFun f 0 (emptyMatching α) pick0 v ≠ v at hvm
          unfold extendLevelFun at hvm
          have h1 : (f.level v).val ≠ 0 := by omega
          have h2 : 0 < (f.level v).val := by omega
          rw [if_neg h1, if_pos h2, hanc0] at hvm
          dsimp only at hvm
          split_ifs at hvm with hpu
          · exact hpu
          · exact absurd rfl hvm
        have ⟨hmu, _⟩ := extendLevel_val_of_pick f 0 (emptyMatching α) pick0 hpick0 hpick_u
        have hmu2 : μ₂.val u = v := by
          rw [extendLevel_val_of_level_lt f 1 μ₁ pick1 hpick1 (v := u) (by omega), hmu]
        exact hblk.2.1 hmu2
      by_cases hvm1 : μ₁.val v = v
      · by_cases hrvu : p.rank v u ≤ 2
        · have hvmem : v ∈ cand0 u := by
            simp only [cand0, hu0, ↓reduceIte, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            exact ⟨hadj, Or.inr ⟨hv1, hrvu⟩⟩
          obtain ⟨w, hw⟩ := minRank_isSome p u ⟨v, hvmem⟩
          have hle := minRank_le p u hw hvmem
          have hmu1 : μ₁.val u = w := (extendLevel_val_of_pick f 0 _ pick0 hpick0 hw).1
          have hmu2 : μ₂.val u = w := by
            rw [extendLevel_val_of_level_lt f 1 μ₁ pick1 hpick1 (v := u) (by omega), hmu1]
          exact not_isKBlockingPair_of_rank_le_rank p (by omega) (by rw [hmu2]; exact hle) hblk
        · let B : Finset α := {u, μ₁.val u}
          have hBcard : B.card ≤ 2 := Finset.card_le_two
          have hv_rank : p.rank v (μ₂.val v) ≤ 3 := by
            have houtside : ∀ z, G.Adj v z → z ∉ B → z ∈ cand1 v := by
              intro z hzv hzB
              have hne_u : z ≠ u := fun h ↦ hzB (by simp [B, h])
              have hne_mu : z ≠ μ₁.val u := fun h ↦ hzB (by simp [B, h])
              have hz2 : (f.level z).val = 2 := by
                have hzne := f.adj_level_ne hzv
                have hzlt := (f.level z).isLt
                by_contra hznot2
                have hz0 : (f.level z).val = 0 := by omega
                have ha1 : f.ancAt 0 v = some u := by simpa [hu0] using f.adj_ancAt hadj (by omega)
                have ha2 : f.ancAt 0 v = some z := by simpa [hz0] using f.adj_ancAt hzv.symm (by omega)
                rw [ha1] at ha2
                exact hne_u (Option.some.inj ha2).symm
              have hzfix : μ₁.val z = z := by
                have hanc_z : f.ancAt 0 z = some u := by
                  have h1 : f.ancAt 0 v = some u := by simpa [hu0] using f.adj_ancAt hadj (by omega)
                  have h2 := f.adj_ancAt_eq hzv (by omega) (l := 0) (by omega)
                  rw [h2, h1]
                change extendLevelFun f 0 (emptyMatching α) pick0 z = z
                unfold extendLevelFun
                have h1 : (f.level z).val ≠ 0 := by omega
                have h2 : 0 < (f.level z).val := by omega
                rw [if_neg h1, if_pos h2, hanc_z]
                dsimp only
                split_ifs with hpu
                · exfalso
                  have hmu1 := (extendLevel_val_of_pick f 0 _ pick0 hpick0 hpu).1
                  exact hne_mu hmu1.symm
                · rfl
              simp only [cand1, hv1, hvm1, and_self, ↓reduceIte, Finset.mem_filter,
                SimpleGraph.mem_neighborFinset]
              exact ⟨hzv, hz2, hzfix⟩
            cases hp1 : pick1 v with
            | none =>
              have hempty := (minRank_eq_none_iff p v (cand1 v)).mp hp1
              have hμ2v : μ₂.val v = v := by
                rw [extendLevel_val_of_level_eq_none f 1 μ₁ pick1 hpick1 hv1 hp1, hvm1]
              rw [hμ2v]
              have hsub : G.neighborFinset v ⊆ B := by
                intro z hz
                rw [SimpleGraph.mem_neighborFinset] at hz
                by_contra hnot
                have hmem := houtside z hz hnot
                rw [hempty] at hmem
                exact Finset.notMem_empty z hmem
              exact le_trans (rank_self_le_card_excluded_add_one p v B hsub) (by omega)
            | some y =>
              have hμ2v : μ₂.val v = y := (extendLevel_val_of_pick f 1 μ₁ pick1 hpick1 hp1).1
              rw [hμ2v]
              have hy_adj := (hpick1 v y hp1).2.2.2.1
              have hmin : ∀ z, G.Adj v z → z ∉ B → p.rank v y ≤ p.rank v z :=
                fun z hzv hzB ↦ minRank_le p v hp1 (houtside z hzv hzB)
              exact le_trans (rank_le_card_excluded_add_one p v B hy_adj hmin) (by omega)
          have hgain := hblk.2.2.2
          omega
      · exact hv_ne_μ₁ hvm1
    · -- Case `(0, 2)`
      have hvmem : v ∈ cand0 u := by
        simp only [cand0, hu0, ↓reduceIte, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hadj, Or.inl hv2⟩
      obtain ⟨w, hw⟩ := minRank_isSome p u ⟨v, hvmem⟩
      have hle := minRank_le p u hw hvmem
      have hmu1 : μ₁.val u = w := (extendLevel_val_of_pick f 0 _ pick0 hpick0 hw).1
      have hmu2 : μ₂.val u = w := by
        rw [extendLevel_val_of_level_lt f 1 μ₁ pick1 hpick1 (v := u) (by omega), hmu1]
      exact not_isKBlockingPair_of_rank_le_rank p (by omega) (by rw [hmu2]; exact hle) hblk
    · -- Case `(1, 2)`
      by_cases hvm2 : μ₂.val v = v
      · have hvm1 : μ₁.val v = v := by
          by_contra hne
          have := extendLevel_val_of_matched f 1 μ₁ pick1 hpick1 hne
          rw [this] at hvm2
          exact hne hvm2
        by_cases hum1 : μ₁.val u = u
        · have hvmem : v ∈ cand1 u := by
            simp only [cand1, hu1, hum1, and_self, ↓reduceIte, Finset.mem_filter,
              SimpleGraph.mem_neighborFinset]
            exact ⟨hadj, hv2, hvm1⟩
          obtain ⟨y, hy⟩ := minRank_isSome p u ⟨v, hvmem⟩
          have hle := minRank_le p u hy hvmem
          have hmu2 : μ₂.val u = y := (extendLevel_val_of_pick f 1 μ₁ pick1 hpick1 hy).1
          exact not_isKBlockingPair_of_rank_le_rank p (by omega) (by rw [hmu2]; exact hle) hblk
        · obtain ⟨r, hr_anc, hr0⟩ := f.ancAt_isSome (l := 0) (v := u) (by omega)
          have hpu : pick0 r = some u := by
            change extendLevelFun f 0 (emptyMatching α) pick0 u ≠ u at hum1
            unfold extendLevelFun at hum1
            have h1 : (f.level u).val ≠ 0 := by omega
            have h2 : 0 < (f.level u).val := by omega
            rw [if_neg h1, if_pos h2, hr_anc] at hum1
            dsimp only at hum1
            split_ifs at hum1 with hp0
            · exact hp0
            · exact absurd rfl hum1
          have humem := minRank_mem p r hpu
          simp only [cand0, hr0, ↓reduceIte, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at humem
          have hru : p.rank u r ≤ 2 := by
            rcases humem.2 with h2 | ⟨_, hle2⟩
            · omega
            · exact hle2
          have hmu1 : μ₁.val u = r := (extendLevel_val_of_pick f 0 _ pick0 hpick0 hpu).2
          have hmu2 : μ₂.val u = r := by
            rw [extendLevel_val_of_matched f 1 μ₁ pick1 hpick1 hum1, hmu1]
          exact not_isKBlockingPair_of_rank_le p (by rw [hmu2]; exact hru) hblk
      · exact not_isKBlockingPair_of_rank_le_right p (hL2_matched v hv2 hvm2) hblk
  rcases lt_or_gt_of_ne (f.adj_level_ne hb.1) with hlt | hgt
  · exact hsymm a b hb hlt
  · exact hsymm b a ⟨hb.1.symm, fun h ↦ hb.2.1 (by have := μ₂.2 b; rw [h] at this; exact this),
      hb.2.2.2, hb.2.2.1⟩ hgt

theorem graphThreshold_le_two_of_treedepthLe_three (G : SimpleGraph α) [DecidableRel G.Adj]
    (htd : TreedepthLe G 3) : graphThreshold G ≤ 2 :=
  graphThreshold_le (by omega) (graphBound_two_of_treedepthLe_three G htd)

/-- Exactness at `td = 3`: `K_3` has `td(K_3) ≤ 3` and `K(K_3) = 2`. -/
theorem exists_treedepthLe_three_graphThreshold_eq_two :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧ TreedepthLe G 3 ∧ graphThreshold G = 2 := by
  refine ⟨Fin 3, inferInstance, ⊤, inferInstance, ?_, treedepthLe_completeGraph 3, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable h
  · rw [graphThreshold_top_eq (by omega)]; norm_num

end SmallTreedepth

/-! ### Part 4: Unboundedness at treedepth `7` via `TwoDeg.G k` -/

section UnboundedTd7

/-- Explicit level function in `Fin 7` for `TwoDeg.G k withExtra`. -/
def twoDegLevel {k : ℕ} {withExtra : Bool} : TwoDeg.V k withExtra → Fin 7
  | Sum.inl (.core c) => ⟨c.val, by have := c.isLt; omega⟩
  | Sum.inl (.gad c _ .root) => ⟨c.val + 1, by have := c.isLt; omega⟩
  | Sum.inl (.gad c _ .center) => ⟨c.val + 2, by have := c.isLt; omega⟩
  | Sum.inl (.gad c _ (.rleaf _)) => ⟨c.val + 2, by have := c.isLt; omega⟩
  | Sum.inl (.gad c _ (.spine _)) => ⟨c.val + 3, by have := c.isLt; omega⟩
  | Sum.inl (.gad c _ (.sleaf _ _)) => ⟨c.val + 4, by have := c.isLt; omega⟩
  | Sum.inr _ => ⟨3, by omega⟩

/-- Explicit parent pointer for `TwoDeg.G k withExtra` (`k ≥ 2`). -/
def twoDegParent {k : ℕ} (hk : 2 ≤ k) {withExtra : Bool} :
    TwoDeg.V k withExtra → Option (TwoDeg.V k withExtra)
  | Sum.inl (.core c) =>
      if h : 0 < c.val then some (Sum.inl (.core ⟨c.val - 1, by have := c.isLt; omega⟩)) else none
  | Sum.inl (.gad c _ .root) => some (Sum.inl (.core c))
  | Sum.inl (.gad c g .center) => some (Sum.inl (.gad c g .root))
  | Sum.inl (.gad c g (.rleaf _)) => some (Sum.inl (.gad c g .root))
  | Sum.inl (.gad c g (.spine _)) => some (Sum.inl (.gad c g .center))
  | Sum.inl (.gad c g (.sleaf i _)) => some (Sum.inl (.gad c g (.spine i)))
  | Sum.inr _ => some (Sum.inl (.gad 0 ⟨0, by omega⟩ (.rleaf ⟨0, by omega⟩)))

/-- Explicit height-`7` elimination forest for `TwoDeg.G k withExtra` (`k ≥ 2`). -/
def twoDegElimForest {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) :
    ElimForest (TwoDeg.G k withExtra) 7 where
  level := twoDegLevel
  parent := twoDegParent hk
  parent_none_iff v := by
    cases v with
    | inr e => simp [twoDegParent, twoDegLevel]
    | inl x =>
      cases x with
      | core c =>
        dsimp only [twoDegParent, twoDegLevel]
        split_ifs with h <;> constructor <;> intro h' <;> first | omega | cases h' | rfl
      | gad c g u => cases u <;> simp [twoDegParent, twoDegLevel]
  parent_level v p hp := by
    cases v with
    | inr e =>
      simp only [twoDegParent, Option.some.injEq] at hp
      subst hp; simp [twoDegLevel]
    | inl x =>
      cases x with
      | core c =>
        dsimp only [twoDegParent] at hp
        by_cases h : 0 < c.val
        · rw [dif_pos h] at hp
          injection hp with hp'; subst hp'; dsimp only [twoDegLevel]; omega
        · rw [dif_neg h] at hp; cases hp
      | gad c g u =>
        cases u <;> (simp only [twoDegParent, Option.some.injEq] at hp; subst hp; rfl)
  adj_anc u v huv := by
    cases u with
    | inr e =>
      cases v with
      | inr _ => exact False.elim huv
      | inl y =>
        cases y with
        | core _ => exact False.elim huv
        | gad c g w =>
          cases w with
          | rleaf j =>
            rcases huv with ⟨hc, hg, hj⟩
            have hc0 : c = 0 := Fin.ext hc
            have hg0 : g = ⟨0, by omega⟩ := Fin.ext hg
            have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
            rw [hc0, hg0, hj0]
            right
            refine ⟨by simp [twoDegLevel], ?_⟩
            simp [twoDegLevel, parentIter, twoDegParent]
          | _ => exact False.elim huv
    | inl x =>
      cases v with
      | inr e =>
        cases x with
        | core _ => exact False.elim huv
        | gad c g w =>
          cases w with
          | rleaf j =>
            rcases huv with ⟨hc, hg, hj⟩
            have hc0 : c = 0 := Fin.ext hc
            have hg0 : g = ⟨0, by omega⟩ := Fin.ext hg
            have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
            rw [hc0, hg0, hj0]
            left
            refine ⟨by simp [twoDegLevel], ?_⟩
            simp [twoDegLevel, parentIter, twoDegParent]
          | _ => exact False.elim huv
      | inl y =>
        cases x with
        | core c₁ =>
          cases y with
          | core c₂ =>
            have hne : c₁ ≠ c₂ := huv
            fin_cases c₁ <;> fin_cases c₂ <;> try exact absurd rfl hne
            · left; refine ⟨by simp [twoDegLevel], ?_⟩
              simp [twoDegLevel, parentIter, twoDegParent]
            · left; refine ⟨by simp [twoDegLevel], ?_⟩
              simp [twoDegLevel, parentIter, twoDegParent]
            · right; refine ⟨by simp [twoDegLevel], ?_⟩
              simp [twoDegLevel, parentIter, twoDegParent]
            · left; refine ⟨by simp [twoDegLevel], ?_⟩
              simp [twoDegLevel, parentIter, twoDegParent]
            · right; refine ⟨by simp [twoDegLevel], ?_⟩
              simp [twoDegLevel, parentIter, twoDegParent]
            · right; refine ⟨by simp [twoDegLevel], ?_⟩
              simp [twoDegLevel, parentIter, twoDegParent]
          | gad c₂ g₂ w₂ =>
            rcases huv with ⟨rfl, rfl⟩
            left
            refine ⟨by simp [twoDegLevel], ?_⟩
            simp [twoDegLevel, parentIter, twoDegParent]
        | gad c₁ g₁ w₁ =>
          cases y with
          | core c₂ =>
            rcases huv with ⟨rfl, rfl⟩
            right
            refine ⟨by simp [twoDegLevel], ?_⟩
            simp [twoDegLevel, parentIter, twoDegParent]
          | gad c₂ g₂ w₂ =>
            rcases huv with ⟨rfl, rfl, hw⟩
            cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at hw
            · left; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 2 - (c₁.val + 1) = 1 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]
            · left; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 3 - (c₁.val + 1) = 2 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]
            · left; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 2 - (c₁.val + 1) = 1 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]
            · right; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 2 - (c₁.val + 1) = 1 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]
            · left; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 3 - (c₁.val + 2) = 1 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]
            · right; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 3 - (c₁.val + 1) = 2 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]
            · right; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 3 - (c₁.val + 2) = 1 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]
            · subst hw
              left; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 4 - (c₁.val + 3) = 1 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]
            · right; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 2 - (c₁.val + 1) = 1 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]
            · subst hw
              right; refine ⟨by simp [twoDegLevel], ?_⟩
              have hsub : c₁.val + 4 - (c₁.val + 3) = 1 := by omega
              simp [twoDegLevel, hsub, parentIter, twoDegParent]

/-- Every `TwoDeg.G k withExtra` (`k ≥ 2`) has treedepth at most `7`. -/
theorem twoDeg_treedepthLe_seven {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) :
    TreedepthLe (TwoDeg.G k withExtra) 7 :=
  ⟨twoDegElimForest hk withExtra⟩

/-- **Unbounded threshold at treedepth `7`:** for every `k ≥ 1`, there exists a connected graph
with `td(G) ≤ 7`, `Δ(G) ≤ 2 * k`, and exact stability threshold `K(G) = k + 1`. -/
theorem exists_treedepthLe_seven_graphThreshold_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧ TreedepthLe G 7 ∧ (∀ v, G.degree v ≤ 2 * k) ∧
      graphThreshold G = k + 1 := by
  by_cases hk2 : 2 ≤ k
  · exact ⟨TwoDeg.V k false, inferInstance, TwoDeg.G k false, inferInstance,
      TwoDeg.connected k hk2 false, twoDeg_treedepthLe_seven hk2 false,
      TwoDeg.degree_le_two_mul hk2 false, TwoDeg.graphThreshold_G hk2 false⟩
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨Fin 3, inferInstance, ⊤, inferInstance, ?_, (treedepthLe_completeGraph 3).mono (by omega),
      fun v ↦ ?_, ?_⟩
    · refine ⟨fun u v ↦ ?_⟩
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h
    · have h : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by
        simp [SimpleGraph.complete_graph_degree]
      omega
    · rw [graphThreshold_top_eq (by omega)]; norm_num

/-- **Even-order unbounded threshold at treedepth `7`:** for every `k ≥ 2`, there exists a
connected even-order graph with `td(G) ≤ 7`, `Δ(G) ≤ 2 * k`, and `K(G) = k + 1`. -/
theorem exists_even_treedepthLe_seven_graphThreshold_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      2 ∣ Fintype.card α ∧ G.Connected ∧ TreedepthLe G 7 ∧ (∀ v, G.degree v ≤ 2 * k) ∧
      graphThreshold G = k + 1 :=
  ⟨TwoDeg.V k true, inferInstance, TwoDeg.G k true, inferInstance,
    TwoDeg.even_card_V_true k hk, TwoDeg.connected k hk true,
    twoDeg_treedepthLe_seven hk true, TwoDeg.degree_le_two_mul hk true,
    TwoDeg.graphThreshold_G hk true⟩

/-- **Degree-threshold attainment at treedepth `7`:** for every `Δ ≥ 0`, there exists a connected
graph with `td(G) ≤ 7` and `Δ(G) ≤ Δ` attaining `K(G) = degreeThreshold Δ`. -/
theorem exists_treedepthLe_seven_attains_degreeThreshold (Δ : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧ TreedepthLe G 7 ∧ (∀ v, G.degree v ≤ Δ) ∧
      graphThreshold G = degreeThreshold Δ := by
  by_cases hΔ : Δ ≤ 1
  · refine ⟨Fin 1, inferInstance, ⊤, inferInstance, ?_, (treedepthLe_completeGraph 1).mono (by omega),
      fun v ↦ ?_, ?_⟩
    · refine ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
    · have h : (⊤ : SimpleGraph (Fin 1)).degree v = 0 := by
        simp [SimpleGraph.complete_graph_degree]
      omega
    · have h1 : graphThreshold (⊤ : SimpleGraph (Fin 1)) = 1 :=
        graphThreshold_eq_one_of_treedepthLe_one _ (treedepthLe_completeGraph 1)
      rw [h1]
      have hd : degreeThreshold Δ ≤ 1 := by
        refine degreeThreshold_le (by omega) fun β _ H _ p hdeg ↦ ?_
        refine exists_isKStable_of_rank_self_le H p.rank 1 p.rank_pos fun i ↦ ?_
        have := p.rank_self i; have := hdeg i; omega
      have hd1 := (degreeThreshold_spec Δ).1
      omega
  · set k := Δ / 2 with hk_def
    have hk : 1 ≤ k := by omega
    obtain ⟨α, hfin, G, hdec, hconn, htd, hdeg, hthr⟩ :=
      exists_treedepthLe_seven_graphThreshold_eq hk
    refine ⟨α, hfin, G, hdec, hconn, htd, fun v ↦ le_trans (hdeg v) (by omega), ?_⟩
    rw [hthr]
    have hupper : degreeThreshold Δ ≤ k + 1 := by
      refine degreeThreshold_le (by omega) fun β _ H _ p hdegH ↦ ?_
      refine exists_isKStable_of_rank_self_le H p.rank (k + 1) p.rank_pos fun i ↦ ?_
      have := p.rank_self i; have := hdegH i; omega
    have hlower : k + 1 ≤ degreeThreshold Δ := by
      by_contra hlt
      obtain ⟨hpos, hdb⟩ := degreeThreshold_spec Δ
      have hb : GraphBound G (degreeThreshold Δ) := fun p ↦
        hdb α G p (fun v ↦ le_trans (hdeg v) (by omega))
      have hle := graphThreshold_le hpos hb
      omega
    omega

end UnboundedTd7

section TdFour

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

omit [DecidableEq α] in
lemma minRank_eq_of_subset (p : GraphProfile G) (x : α) {S T : Finset α} {y : α}
    (hsub : S ⊆ T) (hT : ∀ z ∈ T, G.Adj x z) (hmin : minRank p x T = some y) (hyS : y ∈ S) :
    minRank p x S = some y := by
  obtain ⟨z, hz⟩ := minRank_isSome p x ⟨y, hyS⟩
  have hzS : z ∈ S := minRank_mem p x hz
  have hle1 : p.rank x y ≤ p.rank x z := minRank_le p x hmin (hsub hzS)
  have hle2 : p.rank x z ≤ p.rank x y := minRank_le p x hz hyS
  have heq : z = y := p.rank_inj x z y (hT z (hsub hzS)) (hT y (hsub hyS)) (by omega)
  rwa [heq] at hz

/-- Level-2 candidates for `c` (level-3 children of `c` adjacent to `c`). -/
private def td4S2 (f : ElimForest G 4) (c : α) : Finset α :=
  Finset.univ.filter fun x ↦ (f.level x).val = 3 ∧ f.ancAt 2 x = some c ∧ G.Adj c x

private noncomputable def td4Pick2 (f : ElimForest G 4) (p : GraphProfile G) (c : α) : Option α :=
  if (f.level c).val = 2 then minRank p c (td4S2 f c) else none

private lemma td4Pick2_spec (f : ElimForest G 4) (p : GraphProfile G) (c x : α)
    (h : td4Pick2 f p c = some x) :
    (f.level c).val = 2 ∧ 2 < (f.level x).val ∧ f.ancAt 2 x = some c ∧
    G.Adj c x ∧ (emptyMatching α).val c = c ∧ (emptyMatching α).val x = x := by
  unfold td4Pick2 at h
  split_ifs at h with hc
  have hx := minRank_mem p c h
  simp only [td4S2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact ⟨hc, by omega, hx.2.1, hx.2.2, rfl, rfl⟩

private noncomputable def td4Mu1 (f : ElimForest G 4) (p : GraphProfile G) : Matching α :=
  extendLevel f 2 (emptyMatching α) (td4Pick2 f p) (td4Pick2_spec f p)

private lemma td4Mu1_val_of_level_lt_two (f : ElimForest G 4) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val < 2) : (td4Mu1 f p).val v = v := by
  have h := extendLevel_val_of_level_lt f 2 (emptyMatching α) (td4Pick2 f p) (td4Pick2_spec f p) hv
  simpa [td4Mu1, emptyMatching] using h

private noncomputable def td4S1Init (f : ElimForest G 4) (p : GraphProfile G) (u : α) : Finset α :=
  Finset.univ.filter fun x ↦
    (f.level x).val = 3 ∧ f.ancAt 1 x = some u ∧ G.Adj u x ∧ (td4Mu1 f p).val x = x

private noncomputable def td4Vstar (f : ElimForest G 4) (p : GraphProfile G) (u : α) : Option α :=
  minRank p u (td4S1Init f p u)

private noncomputable def td4VstarVal (f : ElimForest G 4) (p : GraphProfile G) (u : α) : α :=
  (td4Vstar f p u).getD u

private lemma td4Vstar_mem (f : ElimForest G 4) (p : GraphProfile G) {u x : α}
    (hx : td4Vstar f p u = some x) :
    (f.level x).val = 3 ∧ f.ancAt 1 x = some u ∧ G.Adj u x ∧ (td4Mu1 f p).val x = x := by
  have h := minRank_mem p u hx
  simp only [td4S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

private lemma td4VstarVal_le (f : ElimForest G 4) (p : GraphProfile G) {u x : α}
    (hx3 : (f.level x).val = 3) (hanc : f.ancAt 1 x = some u) (hadj : G.Adj u x)
    (hunm : (td4Mu1 f p).val x = x) :
    p.rank u (td4VstarVal f p u) ≤ p.rank u x := by
  have hxmem : x ∈ td4S1Init f p u := by
    simp only [td4S1Init, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx3, hanc, hadj, hunm⟩
  obtain ⟨y, hy⟩ := minRank_isSome p u ⟨x, hxmem⟩
  show p.rank u ((td4Vstar f p u).getD u) ≤ p.rank u x
  unfold td4Vstar
  rw [hy]
  exact minRank_le p u hy hxmem

private noncomputable def td4CandR (f : ElimForest G 4) (p : GraphProfile G) (r : α) : Finset α := by
  classical
  exact Finset.univ.filter fun z ↦
    f.ancAt 0 z = some r ∧ G.Adj r z ∧
    (((f.level z).val = 1 ∧ p.rank z r < p.rank z (td4VstarVal f p z)) ∨
     ((f.level z).val = 3 ∧ (td4Mu1 f p).val z = z ∧
      ∀ u, f.ancAt 1 z = some u → td4Vstar f p u ≠ some z))

private noncomputable def td4Pick0 (f : ElimForest G 4) (p : GraphProfile G) (r : α) : Option α :=
  if (f.level r).val = 0 then
    match minRank p r (td4CandR f p r) with
    | none => none
    | some w =>
      if (f.level w).val = 1 then
        match td4Vstar f p w with
        | some vs => if G.Adj r vs ∧ p.rank r vs < p.rank r w then some vs else some w
        | none => some w
      else some w
  else none

private lemma td4Pick0_spec (f : ElimForest G 4) (p : GraphProfile G) (r y : α)
    (h : td4Pick0 f p r = some y) :
    (f.level r).val = 0 ∧ 0 < (f.level y).val ∧ f.ancAt 0 y = some r ∧
    G.Adj r y ∧ (td4Mu1 f p).val r = r ∧ (td4Mu1 f p).val y = y := by
  unfold td4Pick0 at h
  split_ifs at h with hr
  cases hw : minRank p r (td4CandR f p r) with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h; dsimp only at h
    have hwmem := minRank_mem p r hw
    simp only [td4CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
    have hr_fix : (td4Mu1 f p).val r = r := td4Mu1_val_of_level_lt_two f p (by omega)
    by_cases hw1 : (f.level w).val = 1
    · rw [if_pos hw1] at h
      cases hvs : td4Vstar f p w with
      | none =>
        rw [hvs] at h; injection h with hy; subst hy
        exact ⟨hr, by omega, hwmem.1, hwmem.2.1, hr_fix, td4Mu1_val_of_level_lt_two f p (by omega)⟩
      | some vs =>
        rw [hvs] at h; dsimp only at h
        by_cases hcond : G.Adj r vs ∧ p.rank r vs < p.rank r w
        · rw [if_pos hcond] at h; injection h with hy; subst hy
          have ⟨hvs3, hvs1, _, hvs_fix⟩ := td4Vstar_mem f p hvs
          have hvs0 : f.ancAt 0 vs = some r := (f.ancAt_trans (by omega) hvs1).trans hwmem.1
          exact ⟨hr, by omega, hvs0, hcond.1, hr_fix, hvs_fix⟩
        · rw [if_neg hcond] at h; injection h with hy; subst hy
          exact ⟨hr, by omega, hwmem.1, hwmem.2.1, hr_fix, td4Mu1_val_of_level_lt_two f p (by omega)⟩
    · rw [if_neg hw1] at h; injection h with hy; subst hy
      rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨h3, hfix, _⟩
      · exact absurd h1 hw1
      · exact ⟨hr, by omega, hwmem.1, hwmem.2.1, hr_fix, hfix⟩

private noncomputable def td4Mu2 (f : ElimForest G 4) (p : GraphProfile G) : Matching α :=
  extendLevel f 0 (td4Mu1 f p) (td4Pick0 f p) (td4Pick0_spec f p)

private noncomputable def td4S1Fin (f : ElimForest G 4) (p : GraphProfile G) (u : α) : Finset α :=
  Finset.univ.filter fun x ↦
    (f.level x).val = 3 ∧ f.ancAt 1 x = some u ∧ G.Adj u x ∧ (td4Mu2 f p).val x = x

private noncomputable def td4Pick1 (f : ElimForest G 4) (p : GraphProfile G) (u : α) : Option α :=
  if (f.level u).val = 1 ∧ (td4Mu2 f p).val u = u then minRank p u (td4S1Fin f p u) else none

private lemma td4Pick1_spec (f : ElimForest G 4) (p : GraphProfile G) (u x : α)
    (h : td4Pick1 f p u = some x) :
    (f.level u).val = 1 ∧ 1 < (f.level x).val ∧ f.ancAt 1 x = some u ∧
    G.Adj u x ∧ (td4Mu2 f p).val u = u ∧ (td4Mu2 f p).val x = x := by
  unfold td4Pick1 at h
  split_ifs at h with hu
  have hx := minRank_mem p u h
  simp only [td4S1Fin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact ⟨hu.1, by omega, hx.2.1, hx.2.2.1, hu.2, hx.2.2.2⟩

private noncomputable def td4Mu3 (f : ElimForest G 4) (p : GraphProfile G) : Matching α :=
  extendLevel f 1 (td4Mu2 f p) (td4Pick1 f p) (td4Pick1_spec f p)

private lemma td4Mu3_isAcceptable (f : ElimForest G 4) (p : GraphProfile G) :
    IsAcceptable G (td4Mu3 f p) :=
  extendLevel_isAcceptable f 1 _
    (extendLevel_isAcceptable f 0 _
      (extendLevel_isAcceptable f 2 _ (fun _ ↦ Or.inl rfl) _ _) _ _) _ _

private lemma td4Mu3_rank_level2_le_three (f : ElimForest G 4) (p : GraphProfile G) {c : α}
    (hc : (f.level c).val = 2) : p.rank c ((td4Mu3 f p).val c) ≤ 3 := by
  have h12 : (td4Mu2 f p).val c = (td4Mu1 f p).val c := by
    have hne : ∀ r, td4Pick0 f p r ≠ some c := by
      intro r hr
      have ⟨_, _, _, _, _, _⟩ := td4Pick0_spec f p r c hr
      unfold td4Pick0 at hr
      split_ifs at hr
      cases hw : minRank p r (td4CandR f p r) with
      | none => rw [hw] at hr; cases hr
      | some w =>
        rw [hw] at hr; dsimp only at hr
        have hwmem := minRank_mem p r hw
        simp only [td4CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
        by_cases hw1 : (f.level w).val = 1
        · rw [if_pos hw1] at hr
          cases hvs : td4Vstar f p w with
          | none => rw [hvs] at hr; injection hr with hwc; subst hwc; omega
          | some vs =>
            rw [hvs] at hr; dsimp only at hr
            split_ifs at hr
            · injection hr with hvsc; subst hvsc
              have := (td4Vstar_mem f p hvs).1; omega
            · injection hr with hwc; subst hwc; omega
        · rw [if_neg hw1] at hr; injection hr with hwc; subst hwc
          rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨h3, _, _⟩ <;> omega
    exact extendLevel_val_of_level_gt_ne f 0 (td4Mu1 f p) (td4Pick0 f p) (td4Pick0_spec f p)
      (by omega) hne
  have h23 : (td4Mu3 f p).val c = (td4Mu2 f p).val c := by
    refine extendLevel_val_of_level_gt_ne f 1 (td4Mu2 f p) (td4Pick1 f p) (td4Pick1_spec f p)
      (by omega) (fun u hu ↦ ?_)
    have hmem := minRank_mem p u (by unfold td4Pick1 at hu; split_ifs at hu; exact hu)
    simp only [td4S1Fin, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    omega
  rw [h23, h12]
  set B := G.neighborFinset c |>.filter fun y ↦ (f.level y).val < 2
  have hB : B.card ≤ 2 := by
    have := f.card_anc_neighbors_le c
    simpa [B, hc] using this
  cases hp2 : td4Pick2 f p c with
  | some x =>
    have hval := (extendLevel_val_of_pick f 2 (emptyMatching α) (td4Pick2 f p)
      (td4Pick2_spec f p) hp2).1
    change (td4Mu1 f p).val c = x at hval
    rw [hval]
    have hxadj := (td4Pick2_spec f p c x hp2).2.2.2.1
    have hle := rank_le_card_excluded_add_one p c B hxadj fun y hyadj hyB ↦ by
      have hy_ge : ¬ (f.level y).val < 2 := by
        intro hlt; apply hyB
        simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hyadj, hlt⟩
      have hne : (f.level y).val ≠ 2 := by
        have := f.adj_level_ne hyadj; omega
      have hy3 : (f.level y).val = 3 := by have := (f.level y).isLt; omega
      have hanc : f.ancAt 2 y = some c := by
        simpa [hc] using f.adj_ancAt hyadj (by omega : (f.level c).val < (f.level y).val)
      have hymem : y ∈ td4S2 f c := by
        simp only [td4S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hy3, hanc, hyadj⟩
      unfold td4Pick2 at hp2; rw [if_pos hc] at hp2
      exact minRank_le p c hp2 hymem
    omega
  | none =>
    have hval := extendLevel_val_of_level_eq_none f 2 (emptyMatching α) (td4Pick2 f p)
      (td4Pick2_spec f p) hc hp2
    change (td4Mu1 f p).val c = (emptyMatching α).val c at hval
    rw [hval]; simp only [emptyMatching, Equiv.refl_apply]
    have hsub : G.neighborFinset c ⊆ B := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨hy, ?_⟩
      by_contra hge
      have hne : (f.level y).val ≠ 2 := by have := f.adj_level_ne hy; omega
      have hy3 : (f.level y).val = 3 := by have := (f.level y).isLt; omega
      have hanc : f.ancAt 2 y = some c := by
        simpa [hc] using f.adj_ancAt hy (by omega : (f.level c).val < (f.level y).val)
      have hymem : y ∈ td4S2 f c := by
        simp only [td4S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hy3, hanc, hy⟩
      unfold td4Pick2 at hp2; rw [if_pos hc] at hp2
      rw [minRank_eq_none_iff] at hp2
      rw [hp2] at hymem; exact Finset.notMem_empty y hymem
    have hle := rank_self_le_card_excluded_add_one p c B hsub
    omega

private lemma td4Mu3_rank_r_le_cand (f : ElimForest G 4) (p : GraphProfile G) {r z : α}
    (hr : (f.level r).val = 0) (hz : z ∈ td4CandR f p r) :
    p.rank r ((td4Mu3 f p).val r) ≤ p.rank r z := by
  obtain ⟨w, hw⟩ := minRank_isSome p r ⟨z, hz⟩
  have hle_w : p.rank r w ≤ p.rank r z := minRank_le p r hw hz
  have h23 : (td4Mu3 f p).val r = (td4Mu2 f p).val r :=
    extendLevel_val_of_level_lt f 1 (td4Mu2 f p) (td4Pick1 f p) (td4Pick1_spec f p) (by omega)
  rw [h23]
  by_cases hw1 : (f.level w).val = 1
  · cases hvs : td4Vstar f p w with
    | none =>
      have hp0 : td4Pick0 f p r = some w := by unfold td4Pick0; simp [hr, hw, hw1, hvs]
      have hval := (extendLevel_val_of_pick f 0 (td4Mu1 f p) (td4Pick0 f p)
        (td4Pick0_spec f p) hp0).1
      change (td4Mu2 f p).val r = w at hval
      rw [hval]; exact hle_w
    | some vs =>
      by_cases hcond : G.Adj r vs ∧ p.rank r vs < p.rank r w
      · have hp0 : td4Pick0 f p r = some vs := by
          unfold td4Pick0; simp [hr, hw, hw1, hvs, hcond]
        have hval := (extendLevel_val_of_pick f 0 (td4Mu1 f p) (td4Pick0 f p)
          (td4Pick0_spec f p) hp0).1
        change (td4Mu2 f p).val r = vs at hval
        rw [hval]; omega
      · have hp0 : td4Pick0 f p r = some w := by
          unfold td4Pick0; simp [hr, hw, hw1, hvs, hcond]
        have hval := (extendLevel_val_of_pick f 0 (td4Mu1 f p) (td4Pick0 f p)
          (td4Pick0_spec f p) hp0).1
        change (td4Mu2 f p).val r = w at hval
        rw [hval]; exact hle_w
  · have hp0 : td4Pick0 f p r = some w := by unfold td4Pick0; simp [hr, hw, hw1]
    have hval := (extendLevel_val_of_pick f 0 (td4Mu1 f p) (td4Pick0 f p)
      (td4Pick0_spec f p) hp0).1
    change (td4Mu2 f p).val r = w at hval
    rw [hval]; exact hle_w

private lemma td4Mu3_no_block (f : ElimForest G 4) (p : GraphProfile G) :
    ∀ a b, ¬ IsKBlockingPair G p.rank 3 (td4Mu3 f p) a b := by
  intro a b hblk
  have hab : G.Adj a b := hblk.1
  have hne : (f.level a).val ≠ (f.level b).val := f.adj_level_ne hab
  -- Reduce to `level a < level b` by symmetry of blocking
  wlog hlt : (f.level a).val < (f.level b).val generalizing a b
  · refine this b a ⟨hab.symm, ?_, hblk.2.2.2, hblk.2.2.1⟩ hab.symm hne.symm (by omega)
    intro hba
    have hsym := (td4Mu3 f p).2 b
    rw [hba] at hsym; exact hblk.2.1 hsym
  -- Level-2 vertices are 3-immune
  by_cases ha2 : (f.level a).val = 2
  · exact not_isKBlockingPair_of_rank_le p (td4Mu3_rank_level2_le_three f p ha2) hblk
  by_cases hb2 : (f.level b).val = 2
  · exact not_isKBlockingPair_of_rank_le_right p (td4Mu3_rank_level2_le_three f p hb2) hblk
  -- Matched level-3 vertices are 3-immune (since deg ≤ 3)
  have hb3_unm : (f.level b).val = 3 → (td4Mu3 f p).val b = b := by
    intro hb3
    by_contra hne_b
    have hdeg : G.degree b ≤ 3 := by
      have := f.degree_le_of_level_max (by omega : (f.level b).val + 1 = 4)
      omega
    have hadj_m : G.Adj b ((td4Mu3 f p).val b) := by
      rcases td4Mu3_isAcceptable f p b with hfix | hadj
      · exact absurd hfix hne_b
      · exact hadj
    have hle : p.rank b ((td4Mu3 f p).val b) ≤ 3 := le_trans (p.rank_le b _ hadj_m) hdeg
    exact not_isKBlockingPair_of_rank_le_right p hle hblk
  have ha_lt4 := (f.level a).isLt
  have hb_lt4 := (f.level b).isLt
  -- Remaining pairs: (0, 1), (0, 3), (1, 3)
  by_cases ha0 : (f.level a).val = 0
  · by_cases hb1 : (f.level b).val = 1
    · -- Pair (0, 1): a = r, b = u
      have hanc : f.ancAt 0 b = some a := by
        simpa [ha0] using f.adj_ancAt hab hlt
      by_cases hcand : b ∈ td4CandR f p a
      · have hle := td4Mu3_rank_r_le_cand f p ha0 hcand
        have := hblk.2.2.1; omega
      · -- u ∉ Cand(r), so rank_u(vstarVal u) ≤ rank_u(r)
        have hnotlt : ¬ p.rank b a < p.rank b (td4VstarVal f p b) := by
          intro hlt_u
          apply hcand
          simp only [td4CandR, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hanc, hab, Or.inl ⟨hb1, hlt_u⟩⟩
        -- Neither b nor vstar b is picked by a in td4Pick0
        have hp0_ne_b : td4Pick0 f p a ≠ some b := by
          intro hp0
          unfold td4Pick0 at hp0; rw [if_pos ha0] at hp0
          cases hw : minRank p a (td4CandR f p a) with
          | none => rw [hw] at hp0; cases hp0
          | some w =>
            rw [hw] at hp0; dsimp only at hp0
            have hwmem := minRank_mem p a hw
            by_cases hw1 : (f.level w).val = 1
            · rw [if_pos hw1] at hp0
              cases hvs : td4Vstar f p w with
              | none => rw [hvs] at hp0; injection hp0 with hwb; subst hwb; exact hcand hwmem
              | some vs =>
                rw [hvs] at hp0; dsimp only at hp0
                split_ifs at hp0
                · injection hp0 with hvsb; subst hvsb
                  have := (td4Vstar_mem f p hvs).1; omega
                · injection hp0 with hwb; subst hwb; exact hcand hwmem
            · rw [if_neg hw1] at hp0; injection hp0 with hwb; subst hwb; exact hcand hwmem
        have hmu2_b : (td4Mu2 f p).val b = b := by
          have h := extendLevel_val_of_level_gt_ne f 0 (td4Mu1 f p) (td4Pick0 f p)
            (td4Pick0_spec f p) (by omega : 0 < (f.level b).val) fun r hr ↦ by
              have hanc' := (td4Pick0_spec f p r b hr).2.2.1
              rw [hanc] at hanc'; injection hanc' with hra; subst hra; exact hp0_ne_b hr
          exact h.trans (td4Mu1_val_of_level_lt_two f p (by omega))
        -- Check whether vstar b is `some vs` or `none`
        cases hvs : td4Vstar f p b with
        | none =>
          have hvval : td4VstarVal f p b = b := by simp [td4VstarVal, hvs]
          rw [hvval] at hnotlt
          have := p.rank_lt_self hab.symm; omega
        | some vs =>
          have hvval : td4VstarVal f p b = vs := by simp [td4VstarVal, hvs]
          rw [hvval] at hnotlt
          have ⟨hvs3, hvs1, hvs_adj, hvs_fix1⟩ := td4Vstar_mem f p hvs
          have hvs0 : f.ancAt 0 vs = some a := (f.ancAt_trans (by omega) hvs1).trans hanc
          have hp0_ne_vs : td4Pick0 f p a ≠ some vs := by
            intro hp0
            unfold td4Pick0 at hp0; rw [if_pos ha0] at hp0
            cases hw : minRank p a (td4CandR f p a) with
            | none => rw [hw] at hp0; cases hp0
            | some w =>
              rw [hw] at hp0; dsimp only at hp0
              have hwmem := minRank_mem p a hw
              by_cases hw1 : (f.level w).val = 1
              · rw [if_pos hw1] at hp0
                cases hvs' : td4Vstar f p w with
                | none =>
                  rw [hvs'] at hp0; injection hp0 with hEq; subst hEq; omega
                | some vs' =>
                  rw [hvs'] at hp0; dsimp only at hp0
                  split_ifs at hp0
                  · injection hp0 with hEq; subst hEq
                    have hvs1' := (td4Vstar_mem f p hvs').2.1
                    rw [hvs1] at hvs1'; injection hvs1' with hbw; subst hbw
                    exact hcand hwmem
                  · injection hp0 with hEq; subst hEq; omega
              · rw [if_neg hw1] at hp0; injection hp0 with hEq; subst hEq
                simp only [td4CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
                rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨_, _, hnotvs⟩
                · exact absurd h1 hw1
                · exact hnotvs b hvs1 hvs
          have hmu2_vs : (td4Mu2 f p).val vs = vs := by
            have h := extendLevel_val_of_level_gt_ne f 0 (td4Mu1 f p) (td4Pick0 f p)
              (td4Pick0_spec f p) (by omega : 0 < (f.level vs).val) fun r hr ↦ by
                have hanc' := (td4Pick0_spec f p r vs hr).2.2.1
                rw [hvs0] at hanc'; injection hanc' with hra; subst hra; exact hp0_ne_vs hr
            exact h.trans hvs_fix1
          have hvs_mem : vs ∈ td4S1Fin f p b := by
            simp only [td4S1Fin, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hvs3, hvs1, hvs_adj, hmu2_vs⟩
          obtain ⟨y, hy⟩ := minRank_isSome p b ⟨vs, hvs_mem⟩
          have hp1 : td4Pick1 f p b = some y := by unfold td4Pick1; simp [hb1, hmu2_b, hy]
          have hval := (extendLevel_val_of_pick f 1 (td4Mu2 f p) (td4Pick1 f p)
            (td4Pick1_spec f p) hp1).1
          change (td4Mu3 f p).val b = y at hval
          have hle_y : p.rank b y ≤ p.rank b vs := minRank_le p b hy hvs_mem
          have := hblk.2.2.2; rw [hval] at this; omega
    · -- Pair (0, 3): a = r, b = x (unmatched in μ₃)
      have hb3 : (f.level b).val = 3 := by omega
      have hfix3 : (td4Mu3 f p).val b = b := hb3_unm hb3
      have hfix2 : (td4Mu2 f p).val b = b := by
        by_contra hne2
        have h := extendLevel_val_of_matched f 1 (td4Mu2 f p) (td4Pick1 f p)
          (td4Pick1_spec f p) hne2
        change (td4Mu3 f p).val b = (td4Mu2 f p).val b at h
        rw [hfix3] at h; exact hne2 h.symm
      have hfix1 : (td4Mu1 f p).val b = b := by
        by_contra hne1
        have h := extendLevel_val_of_matched f 0 (td4Mu1 f p) (td4Pick0 f p)
          (td4Pick0_spec f p) hne1
        change (td4Mu2 f p).val b = (td4Mu1 f p).val b at h
        rw [hfix2] at h; exact hne1 h.symm
      have hanc0 : f.ancAt 0 b = some a := by
        simpa [ha0] using f.adj_ancAt hab hlt
      by_cases hcand : b ∈ td4CandR f p a
      · have hle := td4Mu3_rank_r_le_cand f p ha0 hcand
        have := hblk.2.2.1; omega
      · -- Since b ∉ Cand(r), b = vstar u for u = ancAt 1 b
        obtain ⟨u, hu1, hu_lvl⟩ := f.ancAt_isSome (by omega : 1 ≤ (f.level b).val)
        have hvs_eq : td4Vstar f p u = some b := by
          by_contra hne_vs
          apply hcand
          simp only [td4CandR, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hanc0, hab, Or.inr ⟨hb3, hfix1, fun u' hu' ↦ ?_⟩⟩
          rw [hu1] at hu'; injection hu' with heq; subst heq; exact hne_vs
        have hu0 : f.ancAt 0 u = some a := (f.ancAt_trans (by omega) hu1).symm.trans hanc0
        -- Since b = vstar u and μ₂ b = b, if μ₂ u = u then pick1 u would match u with b!
        have hmu2_u_ne : (td4Mu2 f p).val u ≠ u := by
          intro hmu2_u
          have hsub : td4S1Fin f p u ⊆ td4S1Init f p u := by
            intro x hx
            simp only [td4S1Fin, td4S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_⟩
            by_contra hne1
            have h := extendLevel_val_of_matched f 0 (td4Mu1 f p) (td4Pick0 f p)
              (td4Pick0_spec f p) hne1
            change (td4Mu2 f p).val x = (td4Mu1 f p).val x at h
            rw [hx.2.2.2] at h; exact hne1 h.symm
          have hT : ∀ z ∈ td4S1Init f p u, G.Adj u z := fun z hz ↦ by
            simp only [td4S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            exact hz.2.2.1
          have hb_fin : b ∈ td4S1Fin f p u := by
            simp only [td4S1Fin, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hb3, hu1, (td4Vstar_mem f p hvs_eq).2.2.1, hfix2⟩
          have hp1 : td4Pick1 f p u = some b := by
            unfold td4Pick1
            rw [if_pos ⟨hu_lvl, hmu2_u⟩]
            exact minRank_eq_of_subset p u hsub hT hvs_eq hb_fin
          have hval := (extendLevel_val_of_pick f 1 (td4Mu2 f p) (td4Pick1 f p)
            (td4Pick1_spec f p) hp1).2
          change (td4Mu3 f p).val b = u at hval
          rw [hfix3] at hval; subst hval; omega
        -- Since μ₁ u = u and μ₂ u ≠ u, pick0 a = some u!
        have hmu1_u : (td4Mu1 f p).val u = u := td4Mu1_val_of_level_lt_two f p (by omega)
        have hp0_u : td4Pick0 f p a = some u := by
          by_contra hne0
          have h := extendLevel_val_of_level_gt_ne f 0 (td4Mu1 f p) (td4Pick0 f p)
            (td4Pick0_spec f p) (by omega : 0 < (f.level u).val) fun r hr ↦ by
              have hanc' := (td4Pick0_spec f p r u hr).2.2.1
              rw [hu0] at hanc'; injection hanc' with hra; subst hra; exact hne0 hr
          change (td4Mu2 f p).val u = (td4Mu1 f p).val u at h
          rw [hmu1_u] at h; exact hmu2_u_ne h
        -- From pick0 a = some u and vstar u = some b and G.Adj a b, Case A did NOT trigger!
        have hrank_le : p.rank a u ≤ p.rank a b := by
          unfold td4Pick0 at hp0_u
          rw [if_pos ha0] at hp0_u
          cases hw : minRank p a (td4CandR f p a) with
          | none => rw [hw] at hp0_u; cases hp0_u
          | some w =>
            rw [hw] at hp0_u; dsimp only at hp0_u
            by_cases hw1 : (f.level w).val = 1
            · rw [if_pos hw1] at hp0_u
              cases hvs' : td4Vstar f p w with
              | none =>
                rw [hvs'] at hp0_u; injection hp0_u with hwu; subst hwu
                rw [hvs_eq] at hvs'; cases hvs'
              | some vs' =>
                rw [hvs'] at hp0_u; dsimp only at hp0_u
                by_cases hcond : G.Adj a vs' ∧ p.rank a vs' < p.rank a w
                · rw [if_pos hcond] at hp0_u; injection hp0_u with hvs'u; subst hvs'u
                  have := (td4Vstar_mem f p hvs').1; omega
                · rw [if_neg hcond] at hp0_u; injection hp0_u with hwu; subst hwu
                  rw [hvs_eq] at hvs'; injection hvs' with hvs'b; subst hvs'b
                  have : ¬ p.rank a b < p.rank a w := fun hlt' ↦ hcond ⟨hab, hlt'⟩
                  omega
            · rw [if_neg hw1] at hp0_u; injection hp0_u with hwu; subst hwu
              exact absurd hu_lvl hw1
        have hmu3_a : (td4Mu3 f p).val a = u := by
          have h23 := extendLevel_val_of_level_lt f 1 (td4Mu2 f p) (td4Pick1 f p)
            (td4Pick1_spec f p) (by omega : (f.level a).val < 1)
          have h02 := (extendLevel_val_of_pick f 0 (td4Mu1 f p) (td4Pick0 f p)
            (td4Pick0_spec f p) hp0_u).1
          exact h23.trans h02
        have := hblk.2.2.1; rw [hmu3_a] at this; omega
  · -- Pair (1, 3): a = u, b = x (unmatched in μ₃)
    have ha1 : (f.level a).val = 1 := by omega
    have hb3 : (f.level b).val = 3 := by omega
    have hfix3 : (td4Mu3 f p).val b = b := hb3_unm hb3
    have hfix2 : (td4Mu2 f p).val b = b := by
      by_contra hne2
      have h := extendLevel_val_of_matched f 1 (td4Mu2 f p) (td4Pick1 f p)
        (td4Pick1_spec f p) hne2
      change (td4Mu3 f p).val b = (td4Mu2 f p).val b at h
      rw [hfix3] at h; exact hne2 h.symm
    have hfix1 : (td4Mu1 f p).val b = b := by
      by_contra hne1
      have h := extendLevel_val_of_matched f 0 (td4Mu1 f p) (td4Pick0 f p)
        (td4Pick0_spec f p) hne1
      change (td4Mu2 f p).val b = (td4Mu1 f p).val b at h
      rw [hfix2] at h; exact hne1 h.symm
    have hanc1 : f.ancAt 1 b = some a := by
      simpa [ha1] using f.adj_ancAt hab hlt
    by_cases hmu2_a : (td4Mu2 f p).val a = a
    · -- u was unmatched in μ₂, so pick1 u chose someone with rank ≤ rank_u(b)
      have hb_fin : b ∈ td4S1Fin f p a := by
        simp only [td4S1Fin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hb3, hanc1, hab, hfix2⟩
      obtain ⟨y, hy⟩ := minRank_isSome p a ⟨b, hb_fin⟩
      have hp1 : td4Pick1 f p a = some y := by unfold td4Pick1; simp [ha1, hmu2_a, hy]
      have hval := (extendLevel_val_of_pick f 1 (td4Mu2 f p) (td4Pick1 f p)
        (td4Pick1_spec f p) hp1).1
      change (td4Mu3 f p).val a = y at hval
      have hle : p.rank a y ≤ p.rank a b := minRank_le p a hy hb_fin
      have := hblk.2.2.1; rw [hval] at this; omega
    · -- u was matched in μ₂ (to its level-0 ancestor r), so u ∈ Cand(r)
      obtain ⟨r, hr0, hr_lvl⟩ := f.ancAt_isSome (by omega : 0 ≤ (f.level a).val)
      have hmu1_a : (td4Mu1 f p).val a = a := td4Mu1_val_of_level_lt_two f p (by omega)
      have hp0_a : td4Pick0 f p r = some a := by
        by_contra hne0
        have h := extendLevel_val_of_level_gt_ne f 0 (td4Mu1 f p) (td4Pick0 f p)
          (td4Pick0_spec f p) (by omega : 0 < (f.level a).val) fun r' hr' ↦ by
            have hanc' := (td4Pick0_spec f p r' a hr').2.2.1
            rw [hr0] at hanc'; injection hanc' with hrr'; subst hrr'; exact hne0 hr'
        change (td4Mu2 f p).val a = (td4Mu1 f p).val a at h
        rw [hmu1_a] at h; exact hmu2_a h
      have hmu3_a : (td4Mu3 f p).val a = r := by
        have h23 := extendLevel_val_of_matched f 1 (td4Mu2 f p) (td4Pick1 f p)
          (td4Pick1_spec f p) hmu2_a
        have h02 := (extendLevel_val_of_pick f 0 (td4Mu1 f p) (td4Pick0 f p)
          (td4Pick0_spec f p) hp0_a).2
        exact h23.trans h02
      -- From pick0 r = some a, a ∈ Cand(r), so rank_a(r) < rank_a(vstarVal a) ≤ rank_a(b)
      have ha_cand : a ∈ td4CandR f p r := by
        unfold td4Pick0 at hp0_a; rw [if_pos hr_lvl] at hp0_a
        cases hw : minRank p r (td4CandR f p r) with
        | none => rw [hw] at hp0_a; cases hp0_a
        | some w =>
          rw [hw] at hp0_a; dsimp only at hp0_a
          have hwmem := minRank_mem p r hw
          by_cases hw1 : (f.level w).val = 1
          · rw [if_pos hw1] at hp0_a
            cases hvs : td4Vstar f p w with
            | none => rw [hvs] at hp0_a; injection hp0_a with hwa; subst hwa; exact hwmem
            | some vs =>
              rw [hvs] at hp0_a; dsimp only at hp0_a
              split_ifs at hp0_a
              · injection hp0_a with hvsa; subst hvsa
                have := (td4Vstar_mem f p hvs).1; omega
              · injection hp0_a with hwa; subst hwa; exact hwmem
          · rw [if_neg hw1] at hp0_a; injection hp0_a with hwa; subst hwa; exact hwmem
      simp only [td4CandR, Finset.mem_filter, Finset.mem_univ, true_and] at ha_cand
      rcases ha_cand.2.2 with ⟨_, hlt_ar⟩ | ⟨h3, _, _⟩
      · have hle_vs := td4VstarVal_le f p hb3 hanc1 hab hfix1
        have := hblk.2.2.1; rw [hmu3_a] at this; omega
      · omega

/-- Every graph with treedepth `≤ 4` satisfies `GraphBound G 3`. -/
theorem graphBound_three_of_treedepthLe_four (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : TreedepthLe G 4) : GraphBound G 3 := by
  classical
  rcases h with ⟨f⟩
  intro p
  exact ⟨td4Mu3 f p, td4Mu3_isAcceptable f p, td4Mu3_no_block f p⟩

/-- Every graph with treedepth `≤ 4` has stability threshold `K(G) ≤ 3`. -/
theorem graphThreshold_le_three_of_treedepthLe_four (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : TreedepthLe G 4) : graphThreshold G ≤ 3 :=
  graphThreshold_le (by omega) (graphBound_three_of_treedepthLe_four G h)

end TdFour

section TdFive

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

private def td5S1Init (f : ElimForest G 5) (u : α) : Finset α :=
  Finset.univ.filter fun x ↦ 3 ≤ (f.level x).val ∧ f.ancAt 1 x = some u ∧ G.Adj u x

private noncomputable def td5Vstar (f : ElimForest G 5) (p : GraphProfile G) (u : α) : Option α :=
  minRank p u (td5S1Init f u)

private noncomputable def td5VstarVal (f : ElimForest G 5) (p : GraphProfile G) (u : α) : α :=
  (td5Vstar f p u).getD u

private def td5S1Alt (f : ElimForest G 5) (u w : α) : Finset α :=
  (td5S1Init f u).erase w

private noncomputable def td5V2Val (f : ElimForest G 5) (p : GraphProfile G) (u w : α) : α :=
  (minRank p u (td5S1Alt f u w)).getD u

private lemma td5Vstar_mem (f : ElimForest G 5) (p : GraphProfile G) {u x : α}
    (hx : td5Vstar f p u = some x) :
    3 ≤ (f.level x).val ∧ f.ancAt 1 x = some u ∧ G.Adj u x := by
  have h := minRank_mem p u hx
  simp only [td5S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

private lemma td5VstarVal_le (f : ElimForest G 5) (p : GraphProfile G) {u x : α}
    (hx3 : 3 ≤ (f.level x).val) (hanc : f.ancAt 1 x = some u) (hadj : G.Adj u x) :
    p.rank u (td5VstarVal f p u) ≤ p.rank u x := by
  have hxmem : x ∈ td5S1Init f u := by
    simp only [td5S1Init, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx3, hanc, hadj⟩
  obtain ⟨y, hy⟩ := minRank_isSome p u ⟨x, hxmem⟩
  show p.rank u ((td5Vstar f p u).getD u) ≤ p.rank u x
  unfold td5Vstar; rw [hy]
  exact minRank_le p u hy hxmem

private lemma td5V2Val_le (f : ElimForest G 5) (p : GraphProfile G) {u w x : α}
    (hx3 : 3 ≤ (f.level x).val) (hanc : f.ancAt 1 x = some u) (hadj : G.Adj u x) (hne : x ≠ w) :
    p.rank u (td5V2Val f p u w) ≤ p.rank u x := by
  have hxmem : x ∈ td5S1Alt f u w := by
    simp only [td5S1Alt, Finset.mem_erase, td5S1Init, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hne, hx3, hanc, hadj⟩
  obtain ⟨y, hy⟩ := minRank_isSome p u ⟨x, hxmem⟩
  unfold td5V2Val; rw [hy]
  exact minRank_le p u hy hxmem

private noncomputable def td5CandR (f : ElimForest G 5) (p : GraphProfile G) (r : α) : Finset α := by
  classical
  exact Finset.univ.filter fun z ↦
    f.ancAt 0 z = some r ∧ G.Adj r z ∧
    (((f.level z).val = 1 ∧ p.rank z r < p.rank z (td5VstarVal f p z)) ∨
     (3 ≤ (f.level z).val ∧
      ∀ u, f.ancAt 1 z = some u → td5Vstar f p u = some z → p.rank z r < p.rank z u))

private noncomputable def td5Fallback (f : ElimForest G 5) (p : GraphProfile G) (r w : α) :
    Option α :=
  match f.ancAt 1 w with
  | some u =>
    if td5Vstar f p u = some w ∧ G.Adj r u ∧ p.rank r u < p.rank r w ∧
       p.rank u r < p.rank u (td5V2Val f p u w) then some u else none
  | none => none

private noncomputable def td5Pick0 (f : ElimForest G 5) (p : GraphProfile G) (r : α) : Option α :=
  if (f.level r).val = 0 then
    match minRank p r (td5CandR f p r) with
    | none => none
    | some w =>
      if (f.level w).val = 1 then some w
      else
        match td5Fallback f p r w with
        | some u => some u
        | none => some w
  else none

private noncomputable def td5Forbid (f : ElimForest G 5) (p : GraphProfile G) (r : α) : Option α :=
  if (f.level r).val = 0 then
    match minRank p r (td5CandR f p r) with
    | none => none
    | some w =>
      if (f.level w).val = 1 then td5Vstar f p w
      else
        match td5Fallback f p r w with
        | some _ => some w
        | none => none
  else none

private lemma td5Fallback_spec (f : ElimForest G 5) (p : GraphProfile G) {r w u : α}
    (h : td5Fallback f p r w = some u) :
    f.ancAt 1 w = some u ∧ (f.level u).val = 1 ∧ td5Vstar f p u = some w ∧ G.Adj r u ∧
    p.rank r u < p.rank r w ∧ p.rank u r < p.rank u (td5V2Val f p u w) := by
  unfold td5Fallback at h
  cases ha : f.ancAt 1 w with
  | none => rw [ha] at h; cases h
  | some u' =>
    rw [ha] at h; dsimp only at h
    split_ifs at h with hc
    injection h with hu; subst hu
    exact ⟨rfl, (f.ancAt_eq_some_level ha).2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

private lemma td5Pick0_spec (f : ElimForest G 5) (p : GraphProfile G) (r y : α)
    (h : td5Pick0 f p r = some y) :
    (f.level r).val = 0 ∧ 0 < (f.level y).val ∧ f.ancAt 0 y = some r ∧
    G.Adj r y ∧ (emptyMatching α).val r = r ∧ (emptyMatching α).val y = y := by
  unfold td5Pick0 at h
  split_ifs at h with hr
  cases hw : minRank p r (td5CandR f p r) with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h; dsimp only at h
    have hwmem := minRank_mem p r hw
    simp only [td5CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
    by_cases hw1 : (f.level w).val = 1
    · rw [if_pos hw1] at h; injection h with hy; subst hy
      exact ⟨hr, by omega, hwmem.1, hwmem.2.1, rfl, rfl⟩
    · rw [if_neg hw1] at h
      cases hfb : td5Fallback f p r w with
      | none =>
        rw [hfb] at h; dsimp only at h; injection h with hy; subst hy
        rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨h3, _⟩
        · exact absurd h1 hw1
        · exact ⟨hr, by omega, hwmem.1, hwmem.2.1, rfl, rfl⟩
      | some u =>
        rw [hfb] at h; dsimp only at h; injection h with hy; subst hy
        have ⟨hwu, hu1, _, hru, _, _⟩ := td5Fallback_spec f p hfb
        have hu0 : f.ancAt 0 u = some r := (f.ancAt_trans (by omega) hwu).symm.trans hwmem.1
        exact ⟨hr, by omega, hu0, hru, rfl, rfl⟩

private lemma td5Forbid_spec (f : ElimForest G 5) (p : GraphProfile G) {r z : α}
    (h : td5Forbid f p r = some z) :
    (f.level r).val = 0 ∧ 3 ≤ (f.level z).val ∧ f.ancAt 0 z = some r ∧
    ∃ u, td5Pick0 f p r = some u ∧ (f.level u).val = 1 ∧ f.ancAt 1 z = some u := by
  unfold td5Forbid at h
  split_ifs at h with hr
  cases hw : minRank p r (td5CandR f p r) with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h; dsimp only at h
    have hwmem := minRank_mem p r hw
    simp only [td5CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
    by_cases hw1 : (f.level w).val = 1
    · rw [if_pos hw1] at h
      have ⟨hz3, hz1, _⟩ := td5Vstar_mem f p h
      have hz0 : f.ancAt 0 z = some r := (f.ancAt_trans (by omega) hz1).trans hwmem.1
      have hp0 : td5Pick0 f p r = some w := by unfold td5Pick0; simp [hr, hw, hw1]
      exact ⟨hr, hz3, hz0, w, hp0, hw1, hz1⟩
    · rw [if_neg hw1] at h
      cases hfb : td5Fallback f p r w with
      | none => rw [hfb] at h; cases h
      | some u =>
        rw [hfb] at h; dsimp only at h; injection h with hwz; subst hwz
        have ⟨hwu, hu1, _, _, _, _⟩ := td5Fallback_spec f p hfb
        have hp0 : td5Pick0 f p r = some u := by unfold td5Pick0; simp [hr, hw, hw1, hfb]
        rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨h3, _⟩
        · exact absurd h1 hw1
        · exact ⟨hr, h3, hwmem.1, u, hp0, hu1, hwu⟩

private noncomputable def td5Mu1 (f : ElimForest G 5) (p : GraphProfile G) : Matching α :=
  extendLevel f 0 (emptyMatching α) (td5Pick0 f p) (td5Pick0_spec f p)

private noncomputable def td5S1Fin (f : ElimForest G 5) (p : GraphProfile G) (u : α) : Finset α :=
  Finset.univ.filter fun x ↦
    3 ≤ (f.level x).val ∧ f.ancAt 1 x = some u ∧ G.Adj u x ∧ (td5Mu1 f p).val x = x

private noncomputable def td5Pick1 (f : ElimForest G 5) (p : GraphProfile G) (u : α) : Option α :=
  if (f.level u).val = 1 ∧ (td5Mu1 f p).val u = u then minRank p u (td5S1Fin f p u) else none

private lemma td5Pick1_spec (f : ElimForest G 5) (p : GraphProfile G) (u x : α)
    (h : td5Pick1 f p u = some x) :
    (f.level u).val = 1 ∧ 1 < (f.level x).val ∧ f.ancAt 1 x = some u ∧
    G.Adj u x ∧ (td5Mu1 f p).val u = u ∧ (td5Mu1 f p).val x = x := by
  unfold td5Pick1 at h
  split_ifs at h with hu
  have hx := minRank_mem p u h
  simp only [td5S1Fin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact ⟨hu.1, by omega, hx.2.1, hx.2.2.1, hu.2, hx.2.2.2⟩

private noncomputable def td5Mu2 (f : ElimForest G 5) (p : GraphProfile G) : Matching α :=
  extendLevel f 1 (td5Mu1 f p) (td5Pick1 f p) (td5Pick1_spec f p)

private def td5IsForbid (f : ElimForest G 5) (p : GraphProfile G) (x : α) : Prop :=
  ∃ r, f.ancAt 0 x = some r ∧ td5Forbid f p r = some x

private noncomputable def td5S2 (f : ElimForest G 5) (p : GraphProfile G) (v : α) : Finset α := by
  classical
  exact Finset.univ.filter fun x ↦
    3 ≤ (f.level x).val ∧ f.ancAt 2 x = some v ∧ G.Adj v x ∧
    (td5Mu2 f p).val x = x ∧ ¬ td5IsForbid f p x

private noncomputable def td5Pick2 (f : ElimForest G 5) (p : GraphProfile G) (v : α) : Option α :=
  if (f.level v).val = 2 then minRank p v (td5S2 f p v) else none

private lemma td5Mu2_val_level2 (f : ElimForest G 5) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val = 2) : (td5Mu2 f p).val v = v := by
  have h1 : (td5Mu1 f p).val v = v :=
    extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
      (td5Pick0_spec f p) (by omega : 0 < (f.level v).val) fun r hr ↦ by
        unfold td5Pick0 at hr; split_ifs at hr
        cases hw : minRank p r (td5CandR f p r) with
        | none => rw [hw] at hr; cases hr
        | some w =>
          rw [hw] at hr; dsimp only at hr
          have hwmem := minRank_mem p r hw
          simp only [td5CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
          by_cases hw1 : (f.level w).val = 1
          · rw [if_pos hw1] at hr; injection hr with hEq; subst hEq; omega
          · rw [if_neg hw1] at hr
            cases hfb : td5Fallback f p r w with
            | none =>
              rw [hfb] at hr; dsimp only at hr; injection hr with hEq; subst hEq
              rcases hwmem.2.2 with ⟨h1, _⟩ | ⟨h3, _⟩ <;> omega
            | some u =>
              rw [hfb] at hr; dsimp only at hr; injection hr with hEq; subst hEq
              have := (td5Fallback_spec f p hfb).2.1; omega
  have h2 := extendLevel_val_of_level_gt_ne f 1 (td5Mu1 f p) (td5Pick1 f p)
    (td5Pick1_spec f p) (by omega : 1 < (f.level v).val) fun u hu ↦ by
      unfold td5Pick1 at hu; split_ifs at hu
      have hm := minRank_mem p u hu
      simp only [td5S1Fin, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      omega
  exact h2.trans h1

private lemma td5Pick2_spec (f : ElimForest G 5) (p : GraphProfile G) (v x : α)
    (h : td5Pick2 f p v = some x) :
    (f.level v).val = 2 ∧ 2 < (f.level x).val ∧ f.ancAt 2 x = some v ∧
    G.Adj v x ∧ (td5Mu2 f p).val v = v ∧ (td5Mu2 f p).val x = x := by
  unfold td5Pick2 at h
  split_ifs at h with hv
  have hx := minRank_mem p v h
  simp only [td5S2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact ⟨hv, by omega, hx.2.1, hx.2.2.1, td5Mu2_val_level2 f p hv, hx.2.2.2.1⟩

private noncomputable def td5Mu3 (f : ElimForest G 5) (p : GraphProfile G) : Matching α :=
  extendLevel f 2 (td5Mu2 f p) (td5Pick2 f p) (td5Pick2_spec f p)

private noncomputable def td5S3 (f : ElimForest G 5) (p : GraphProfile G) (z : α) : Finset α :=
  Finset.univ.filter fun l ↦
    (f.level l).val = 4 ∧ f.ancAt 3 l = some z ∧ G.Adj z l ∧ (td5Mu3 f p).val l = l

private noncomputable def td5Pick3 (f : ElimForest G 5) (p : GraphProfile G) (z : α) : Option α :=
  if (f.level z).val = 3 ∧ (td5Mu3 f p).val z = z then minRank p z (td5S3 f p z) else none

private lemma td5Pick3_spec (f : ElimForest G 5) (p : GraphProfile G) (z l : α)
    (h : td5Pick3 f p z = some l) :
    (f.level z).val = 3 ∧ 3 < (f.level l).val ∧ f.ancAt 3 l = some z ∧
    G.Adj z l ∧ (td5Mu3 f p).val z = z ∧ (td5Mu3 f p).val l = l := by
  unfold td5Pick3 at h
  split_ifs at h with hz
  have hl := minRank_mem p z h
  simp only [td5S3, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  exact ⟨hz.1, by omega, hl.2.1, hl.2.2.1, hz.2, hl.2.2.2⟩

private noncomputable def td5Mu4 (f : ElimForest G 5) (p : GraphProfile G) : Matching α :=
  extendLevel f 3 (td5Mu3 f p) (td5Pick3 f p) (td5Pick3_spec f p)

private lemma td5Mu4_isAcceptable (f : ElimForest G 5) (p : GraphProfile G) :
    IsAcceptable G (td5Mu4 f p) :=
  extendLevel_isAcceptable f 3 _
    (extendLevel_isAcceptable f 2 _
      (extendLevel_isAcceptable f 1 _
        (extendLevel_isAcceptable f 0 _ (fun _ ↦ Or.inl rfl) _ _) _ _) _ _) _ _

private lemma td5Mu4_val_of_level_lt_three (f : ElimForest G 5) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val < 3) : (td5Mu4 f p).val v = (td5Mu3 f p).val v :=
  extendLevel_val_of_level_lt f 3 (td5Mu3 f p) (td5Pick3 f p) (td5Pick3_spec f p) hv

private lemma td5Mu4_val_of_level_lt_two (f : ElimForest G 5) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val < 2) : (td5Mu4 f p).val v = (td5Mu2 f p).val v :=
  (td5Mu4_val_of_level_lt_three f p (by omega)).trans
    (extendLevel_val_of_level_lt f 2 (td5Mu2 f p) (td5Pick2 f p) (td5Pick2_spec f p) hv)

private lemma td5Mu4_val_level0 (f : ElimForest G 5) (p : GraphProfile G) {r : α}
    (hr : (f.level r).val = 0) : (td5Mu4 f p).val r = (td5Mu1 f p).val r :=
  (td5Mu4_val_of_level_lt_two f p (by omega)).trans
    (extendLevel_val_of_level_lt f 1 (td5Mu1 f p) (td5Pick1 f p) (td5Pick1_spec f p) (by omega))

/-- Level-2 vertices always have rank `≤ 5` in `td5Mu4`. -/
private lemma td5Mu4_rank_level2_le_five (f : ElimForest G 5) (p : GraphProfile G) {v : α}
    (hv : (f.level v).val = 2) : p.rank v ((td5Mu4 f p).val v) ≤ 5 := by
  rw [td5Mu4_val_of_level_lt_three f p (by omega)]
  obtain ⟨r, hr0, hr_lvl⟩ := f.ancAt_isSome (by omega : 0 ≤ (f.level v).val)
  obtain ⟨u, hu1, _⟩ := f.ancAt_isSome (by omega : 1 ≤ (f.level v).val)
  set Banc := (G.neighborFinset v).filter fun y ↦ (f.level y).val < 2
  have hBanc_card : Banc.card ≤ 2 := by
    have := f.card_anc_neighbors_le v; simpa [Banc, hv] using this
  set Bext : Finset α :=
    match td5Forbid f p r with
    | some z => {z, (td5Mu2 f p).val u}
    | none => {(td5Mu2 f p).val r, (td5Mu2 f p).val u}
  have hBext_card : Bext.card ≤ 2 := by
    dsimp only [Bext]
    cases td5Forbid f p r <;> exact Finset.card_le_two
  set B := Banc ∪ Bext
  have hB_card : B.card ≤ 4 := le_trans (Finset.card_union_le _ _) (by omega)
  have hout : ∀ y, G.Adj v y → y ∉ B → y ∈ td5S2 f p v := by
    intro y hyadj hyB
    have hy_not_anc : ¬ (f.level y).val < 2 := by
      intro hlt; apply hyB; apply Finset.mem_union_left
      simp only [Banc, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hyadj, hlt⟩
    have hne2 : (f.level y).val ≠ 2 := by have := f.adj_level_ne hyadj; omega
    have hy3 : 3 ≤ (f.level y).val := by omega
    have hy2 : f.ancAt 2 y = some v := by
      simpa [hv] using f.adj_ancAt hyadj (by omega : (f.level v).val < (f.level y).val)
    have hy0 : f.ancAt 0 y = some r := (f.ancAt_trans (by omega) hy2).trans hr0
    have hy1 : f.ancAt 1 y = some u := (f.ancAt_trans (by omega) hy2).trans hu1
    have hy_not_ext : y ∉ Bext := fun h ↦ hyB (Finset.mem_union_right _ h)
    have hnotforb : ¬ td5IsForbid f p y := by
      rintro ⟨r', hr', hfr'⟩
      rw [hy0] at hr'; injection hr' with hEq; subst hEq
      apply hy_not_ext; simp [Bext, hfr']
    have hmu1_y : (td5Mu1 f p).val y = y :=
      extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
        (td5Pick0_spec f p) (by omega : 0 < (f.level y).val) fun r' hr' ↦ by
          have hanc' := (td5Pick0_spec f p r' y hr').2.2.1
          rw [hy0] at hanc'; injection hanc' with hEq; subst hEq
          cases hfr : td5Forbid f p r with
          | some z =>
            obtain ⟨_, _, _, u', hp0u', hu'1, _⟩ := td5Forbid_spec f p hfr
            rw [hp0u'] at hr'; injection hr' with hEq'; subst hEq'; omega
          | none =>
            have h1 := (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p)
              (td5Pick0_spec f p) hr').1
            have h2 := extendLevel_val_of_level_lt f 1 (td5Mu1 f p) (td5Pick1 f p)
              (td5Pick1_spec f p) (by omega : (f.level r).val < 1)
            have hEqy : (td5Mu2 f p).val r = y := h2.trans h1
            apply hy_not_ext; simp [Bext, hfr, hEqy]
    have hunm2 : (td5Mu2 f p).val y = y :=
      (extendLevel_val_of_level_gt_ne f 1 (td5Mu1 f p) (td5Pick1 f p)
        (td5Pick1_spec f p) (by omega : 1 < (f.level y).val) fun u' hu' ↦ by
          have hanc' := (td5Pick1_spec f p u' y hu').2.2.1
          rw [hy1] at hanc'; injection hanc' with hEq; subst hEq
          have h2 : (td5Mu2 f p).val u = y :=
            (extendLevel_val_of_pick f 1 (td5Mu1 f p) (td5Pick1 f p) (td5Pick1_spec f p) hu').1
          apply hy_not_ext
          cases hfr : td5Forbid f p r <;> simp [Bext, hfr, h2]).trans hmu1_y
    simp only [td5S2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hy3, hy2, hyadj, hunm2, hnotforb⟩
  cases hp2 : td5Pick2 f p v with
  | some x =>
    have hval := (extendLevel_val_of_pick f 2 (td5Mu2 f p) (td5Pick2 f p)
      (td5Pick2_spec f p) hp2).1
    change (td5Mu3 f p).val v = x at hval
    rw [hval]
    have hxadj := (td5Pick2_spec f p v x hp2).2.2.2.1
    have hle := rank_le_card_excluded_add_one p v B hxadj fun y hyadj hyB ↦ by
      unfold td5Pick2 at hp2; rw [if_pos hv] at hp2
      exact minRank_le p v hp2 (hout y hyadj hyB)
    omega
  | none =>
    have hval := extendLevel_val_of_level_eq_none f 2 (td5Mu2 f p) (td5Pick2 f p)
      (td5Pick2_spec f p) hv hp2
    change (td5Mu3 f p).val v = (td5Mu2 f p).val v at hval
    rw [hval, td5Mu2_val_level2 f p hv]
    have hsub : G.neighborFinset v ⊆ B := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      by_contra hyB
      have hymem := hout y hy hyB
      unfold td5Pick2 at hp2; rw [if_pos hv] at hp2
      rw [minRank_eq_none_iff] at hp2
      rw [hp2] at hymem; exact Finset.notMem_empty y hymem
    have hle := rank_self_le_card_excluded_add_one p v B hsub
    omega

/-- Any forbidden level-3 vertex has rank `≤ 5` in `td5Mu4` (so it is 5-immune). -/
private lemma td5Mu4_rank_forbid_level3_le_five (f : ElimForest G 5) (p : GraphProfile G) {z : α}
    (hz3 : (f.level z).val = 3) (hforb : td5IsForbid f p z) :
    p.rank z ((td5Mu4 f p).val z) ≤ 5 := by
  rcases hforb with ⟨r, hz0, hfr⟩
  obtain ⟨hr0, _, _, u, hp0u, hu1, hz1⟩ := td5Forbid_spec f p hfr
  obtain ⟨v, hz2, _⟩ := f.ancAt_isSome (by omega : 2 ≤ (f.level z).val)
  have hmu1_z : (td5Mu1 f p).val z = z :=
    extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
      (td5Pick0_spec f p) (by omega : 0 < (f.level z).val) fun r' hr' ↦ by
        have hanc' := (td5Pick0_spec f p r' z hr').2.2.1
        rw [hz0] at hanc'; injection hanc' with hEq; subst hEq
        rw [hp0u] at hr'; injection hr' with hEq'; subst hEq'; omega
  have hmu1_u : (td5Mu1 f p).val u = r :=
    (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p) (td5Pick0_spec f p) hp0u).2
  have hmu1_u_ne : (td5Mu1 f p).val u ≠ u := by
    rw [hmu1_u]; intro hEq; rw [hEq] at hr0; omega
  have hmu2_z : (td5Mu2 f p).val z = z :=
    (extendLevel_val_of_level_gt_ne f 1 (td5Mu1 f p) (td5Pick1 f p)
      (td5Pick1_spec f p) (by omega : 1 < (f.level z).val) fun u' hu' ↦ by
        have hanc' := (td5Pick1_spec f p u' z hu').2.2.1
        rw [hz1] at hanc'; injection hanc' with hEq; subst hEq
        exact hmu1_u_ne (td5Pick1_spec f p u z hu').2.2.2.2.1).trans hmu1_z
  have hmu3_z : (td5Mu3 f p).val z = z :=
    (extendLevel_val_of_level_gt_ne f 2 (td5Mu2 f p) (td5Pick2 f p)
      (td5Pick2_spec f p) (by omega : 2 < (f.level z).val) fun v' hv' ↦ by
        unfold td5Pick2 at hv'; split_ifs at hv'
        have hm := minRank_mem p v' hv'
        simp only [td5S2, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm.2.2.2.2 ⟨r, hz0, hfr⟩).trans hmu2_z
  set Banc := (G.neighborFinset z).filter fun y ↦ (f.level y).val < 3
  have hBanc_card : Banc.card ≤ 3 := by
    have := f.card_anc_neighbors_le z; simpa [Banc, hz3] using this
  set B := Banc ∪ {(td5Mu3 f p).val v}
  have hB_card : B.card ≤ 4 := le_trans (Finset.card_union_le _ _) (by simp; omega)
  have hout : ∀ l, G.Adj z l → l ∉ B → l ∈ td5S3 f p z := by
    intro l hladj hlB
    have hl_not_anc : ¬ (f.level l).val < 3 := by
      intro hlt; apply hlB; apply Finset.mem_union_left
      simp only [Banc, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hladj, hlt⟩
    have hne3 : (f.level l).val ≠ 3 := by have := f.adj_level_ne hladj; omega
    have hl4 : (f.level l).val = 4 := by have := (f.level l).isLt; omega
    have hl3 : f.ancAt 3 l = some z := by
      simpa [hz3] using f.adj_ancAt hladj (by omega : (f.level z).val < (f.level l).val)
    have hl0 : f.ancAt 0 l = some r := (f.ancAt_trans (by omega) hl3).trans hz0
    have hl1 : f.ancAt 1 l = some u := (f.ancAt_trans (by omega) hl3).trans hz1
    have hl2 : f.ancAt 2 l = some v := (f.ancAt_trans (by omega) hl3).trans hz2
    have hmu1_l : (td5Mu1 f p).val l = l :=
      extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
        (td5Pick0_spec f p) (by omega : 0 < (f.level l).val) fun r' hr' ↦ by
          have hanc' := (td5Pick0_spec f p r' l hr').2.2.1
          rw [hl0] at hanc'; injection hanc' with hEq; subst hEq
          rw [hp0u] at hr'; injection hr' with hEq'; subst hEq'; omega
    have hmu2_l : (td5Mu2 f p).val l = l :=
      (extendLevel_val_of_level_gt_ne f 1 (td5Mu1 f p) (td5Pick1 f p)
        (td5Pick1_spec f p) (by omega : 1 < (f.level l).val) fun u' hu' ↦ by
          have hanc' := (td5Pick1_spec f p u' l hu').2.2.1
          rw [hl1] at hanc'; injection hanc' with hEq; subst hEq
          exact hmu1_u_ne (td5Pick1_spec f p u l hu').2.2.2.2.1).trans hmu1_l
    have hmu3_l : (td5Mu3 f p).val l = l :=
      (extendLevel_val_of_level_gt_ne f 2 (td5Mu2 f p) (td5Pick2 f p)
        (td5Pick2_spec f p) (by omega : 2 < (f.level l).val) fun v' hv' ↦ by
          have hanc' := (td5Pick2_spec f p v' l hv').2.2.1
          rw [hl2] at hanc'; injection hanc' with hEq; subst hEq
          have h3 : (td5Mu3 f p).val v = l :=
            (extendLevel_val_of_pick f 2 (td5Mu2 f p) (td5Pick2 f p) (td5Pick2_spec f p) hv').1
          apply hlB; apply Finset.mem_union_right; simp [h3]).trans hmu2_l
    simp only [td5S3, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hl4, hl3, hladj, hmu3_l⟩
  cases hp3 : td5Pick3 f p z with
  | some l =>
    have hval := (extendLevel_val_of_pick f 3 (td5Mu3 f p) (td5Pick3 f p)
      (td5Pick3_spec f p) hp3).1
    change (td5Mu4 f p).val z = l at hval
    rw [hval]
    have hladj := (td5Pick3_spec f p z l hp3).2.2.2.1
    have hle := rank_le_card_excluded_add_one p z B hladj fun y hyadj hyB ↦ by
      unfold td5Pick3 at hp3; rw [if_pos ⟨hz3, hmu3_z⟩] at hp3
      exact minRank_le p z hp3 (hout y hyadj hyB)
    omega
  | none =>
    have hval := extendLevel_val_of_level_eq_none f 3 (td5Mu3 f p) (td5Pick3 f p)
      (td5Pick3_spec f p) hz3 hp3
    change (td5Mu4 f p).val z = (td5Mu3 f p).val z at hval
    rw [hval, hmu3_z]
    have hsub : G.neighborFinset z ⊆ B := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      by_contra hyB
      have hymem := hout y hy hyB
      unfold td5Pick3 at hp3; rw [if_pos ⟨hz3, hmu3_z⟩] at hp3
      rw [minRank_eq_none_iff] at hp3
      rw [hp3] at hymem; exact Finset.notMem_empty y hymem
    have hle := rank_self_le_card_excluded_add_one p z B hsub
    omega

private lemma td5Mu4_rank_r_le_cand (f : ElimForest G 5) (p : GraphProfile G) {r z : α}
    (hr : (f.level r).val = 0) (hz : z ∈ td5CandR f p r) :
    p.rank r ((td5Mu4 f p).val r) ≤ p.rank r z := by
  obtain ⟨w, hw⟩ := minRank_isSome p r ⟨z, hz⟩
  have hle_w : p.rank r w ≤ p.rank r z := minRank_le p r hw hz
  rw [td5Mu4_val_level0 f p hr]
  by_cases hw1 : (f.level w).val = 1
  · have hp0 : td5Pick0 f p r = some w := by unfold td5Pick0; simp [hr, hw, hw1]
    have hval := (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p)
      (td5Pick0_spec f p) hp0).1
    change (td5Mu1 f p).val r = w at hval
    rw [hval]; exact hle_w
  · cases hfb : td5Fallback f p r w with
    | none =>
      have hp0 : td5Pick0 f p r = some w := by unfold td5Pick0; simp [hr, hw, hw1, hfb]
      have hval := (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p)
        (td5Pick0_spec f p) hp0).1
      change (td5Mu1 f p).val r = w at hval
      rw [hval]; exact hle_w
    | some u =>
      have hp0 : td5Pick0 f p r = some u := by unfold td5Pick0; simp [hr, hw, hw1, hfb]
      have hval := (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p)
        (td5Pick0_spec f p) hp0).1
      change (td5Mu1 f p).val r = u at hval
      have hlt := (td5Fallback_spec f p hfb).2.2.2.2.1
      rw [hval]; omega

private lemma td5Mu4_no_block (f : ElimForest G 5) (p : GraphProfile G) :
    ∀ a b, ¬ IsKBlockingPair G p.rank 5 (td5Mu4 f p) a b := by
  intro a b hblk
  have hab : G.Adj a b := hblk.1
  have hne : (f.level a).val ≠ (f.level b).val := f.adj_level_ne hab
  wlog hlt : (f.level a).val < (f.level b).val generalizing a b
  · refine this b a ⟨hab.symm, ?_, hblk.2.2.2, hblk.2.2.1⟩ hab.symm hne.symm (by omega)
    intro hba
    have hsym := (td5Mu4 f p).2 b
    rw [hba] at hsym; exact hblk.2.1 hsym
  by_cases hb4 : (f.level b).val = 4
  · have hdeg : G.degree b ≤ 4 := by
      have := f.degree_le_of_level_max (by omega : (f.level b).val + 1 = 5); omega
    have hle : p.rank b ((td5Mu4 f p).val b) ≤ 5 := by
      rcases td5Mu4_isAcceptable f p b with hfix | hadj
      · rw [hfix, p.rank_self]; omega
      · exact le_trans (p.rank_le b _ hadj) (by omega)
    exact not_isKBlockingPair_of_rank_le_right p hle hblk
  by_cases ha2 : (f.level a).val = 2
  · exact not_isKBlockingPair_of_rank_le p (td5Mu4_rank_level2_le_five f p ha2) hblk
  by_cases hb2 : (f.level b).val = 2
  · exact not_isKBlockingPair_of_rank_le_right p (td5Mu4_rank_level2_le_five f p hb2) hblk
  have ha_lt5 := (f.level a).isLt
  have hb_lt5 := (f.level b).isLt
  by_cases ha0 : (f.level a).val = 0
  · by_cases hb1 : (f.level b).val = 1
    · have hanc0 : f.ancAt 0 b = some a := by simpa [ha0] using f.adj_ancAt hab hlt
      by_cases hcand : b ∈ td5CandR f p a
      · have hle := td5Mu4_rank_r_le_cand f p ha0 hcand
        have := hblk.2.2.1; omega
      · have hnotlt : ¬ p.rank b a < p.rank b (td5VstarVal f p b) := by
          intro hlt_u; apply hcand
          simp only [td5CandR, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hanc0, hab, Or.inl ⟨hb1, hlt_u⟩⟩
        have hp0_ne_b : td5Pick0 f p a ≠ some b := by
          intro hp0
          have h1 := (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p)
            (td5Pick0_spec f p) hp0).1
          have h4 := td5Mu4_val_level0 f p ha0
          exact hblk.2.1 (h4.trans h1)
        have hmu1_b : (td5Mu1 f p).val b = b :=
          extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
            (td5Pick0_spec f p) (by omega : 0 < (f.level b).val) fun r' hr' ↦ by
              have hanc' := (td5Pick0_spec f p r' b hr').2.2.1
              rw [hanc0] at hanc'; injection hanc' with hEq; subst hEq; exact hp0_ne_b hr'
        cases hvs : td5Vstar f p b with
        | none =>
          have hvval : td5VstarVal f p b = b := by simp [td5VstarVal, hvs]
          rw [hvval] at hnotlt; have := p.rank_lt_self hab.symm; omega
        | some vs =>
          have hvval : td5VstarVal f p b = vs := by simp [td5VstarVal, hvs]
          rw [hvval] at hnotlt
          have ⟨hvs3, hvs1, hvs_adj⟩ := td5Vstar_mem f p hvs
          have hvs0 : f.ancAt 0 vs = some a := (f.ancAt_trans (by omega) hvs1).trans hanc0
          by_cases hp0_vs : td5Pick0 f p a = some vs
          · have hmu4_a : (td5Mu4 f p).val a = vs :=
              (td5Mu4_val_level0 f p ha0).trans
                (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p)
                  (td5Pick0_spec f p) hp0_vs).1
            have hfb_none : td5Fallback f p a vs = none := by
              unfold td5Pick0 at hp0_vs; rw [if_pos ha0] at hp0_vs
              cases hw : minRank p a (td5CandR f p a) with
              | none => rw [hw] at hp0_vs; cases hp0_vs
              | some w =>
                rw [hw] at hp0_vs; dsimp only at hp0_vs
                by_cases hw1 : (f.level w).val = 1
                · rw [if_pos hw1] at hp0_vs; injection hp0_vs with hEq; subst hEq; omega
                · rw [if_neg hw1] at hp0_vs
                  cases hfb : td5Fallback f p a w with
                  | none =>
                    rw [hfb] at hp0_vs; dsimp only at hp0_vs
                    injection hp0_vs with hEq; subst hEq; exact hfb
                  | some u' =>
                    rw [hfb] at hp0_vs; dsimp only at hp0_vs
                    injection hp0_vs with hEq; subst hEq
                    have := (td5Fallback_spec f p hfb).2.1; omega
            have hnotcond : ¬ (p.rank a b < p.rank a vs ∧ p.rank b a < p.rank b (td5V2Val f p b vs)) := by
              intro hcond
              unfold td5Fallback at hfb_none
              rw [hvs1] at hfb_none; dsimp only at hfb_none
              rw [if_pos ⟨hvs, hab, hcond.1, hcond.2⟩] at hfb_none; cases hfb_none
            by_cases hr_lt : p.rank a b < p.rank a vs
            · have hu_le : p.rank b (td5V2Val f p b vs) ≤ p.rank b a := by omega
              have hfin_eq : td5S1Fin f p b = td5S1Alt f b vs := by
                ext x
                simp only [td5S1Fin, td5S1Alt, td5S1Init, Finset.mem_erase, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hx3, hx1, hxadj, hfix⟩
                  refine ⟨?_, hx3, hx1, hxadj⟩
                  intro hEq; subst hEq
                  have h1 : (td5Mu1 f p).val x = a :=
                    (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p)
                      (td5Pick0_spec f p) hp0_vs).2
                  rw [hfix] at h1; rw [← h1] at ha0; omega
                · rintro ⟨hne_x, hx3, hx1, hxadj⟩
                  refine ⟨hx3, hx1, hxadj, ?_⟩
                  have hx0 : f.ancAt 0 x = some a := (f.ancAt_trans (by omega) hx1).trans hanc0
                  exact extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
                    (td5Pick0_spec f p) (by omega : 0 < (f.level x).val) fun r' hr' ↦ by
                      have hanc' := (td5Pick0_spec f p r' x hr').2.2.1
                      rw [hx0] at hanc'; injection hanc' with hEq; subst hEq
                      rw [hp0_vs] at hr'; injection hr' with hEq'; exact hne_x hEq'.symm
              have hmu4_b : (td5Mu4 f p).val b = td5V2Val f p b vs := by
                rw [td5Mu4_val_of_level_lt_two f p (by omega)]
                unfold td5V2Val
                cases hm2 : minRank p b (td5S1Alt f b vs) with
                | none =>
                  have hp1 : td5Pick1 f p b = none := by
                    unfold td5Pick1; simp [hb1, hmu1_b, hfin_eq, hm2]
                  have h2 := extendLevel_val_of_level_eq_none f 1 (td5Mu1 f p) (td5Pick1 f p)
                    (td5Pick1_spec f p) hb1 hp1
                  exact h2.trans hmu1_b
                | some v2 =>
                  have hp1 : td5Pick1 f p b = some v2 := by
                    unfold td5Pick1; simp [hb1, hmu1_b, hfin_eq, hm2]
                  exact (extendLevel_val_of_pick f 1 (td5Mu1 f p) (td5Pick1 f p)
                    (td5Pick1_spec f p) hp1).1
              have := hblk.2.2.2; rw [hmu4_b] at this; omega
            · have := hblk.2.2.1; rw [hmu4_a] at this; omega
          · have hmu1_vs : (td5Mu1 f p).val vs = vs :=
              extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
                (td5Pick0_spec f p) (by omega : 0 < (f.level vs).val) fun r' hr' ↦ by
                  have hanc' := (td5Pick0_spec f p r' vs hr').2.2.1
                  rw [hvs0] at hanc'; injection hanc' with hEq; subst hEq; exact hp0_vs hr'
            have hvs_fin : vs ∈ td5S1Fin f p b := by
              simp only [td5S1Fin, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hvs3, hvs1, hvs_adj, hmu1_vs⟩
            obtain ⟨y, hy⟩ := minRank_isSome p b ⟨vs, hvs_fin⟩
            have hp1 : td5Pick1 f p b = some y := by unfold td5Pick1; simp [hb1, hmu1_b, hy]
            have hmu4_b : (td5Mu4 f p).val b = y :=
              (td5Mu4_val_of_level_lt_two f p (by omega)).trans
                (extendLevel_val_of_pick f 1 (td5Mu1 f p) (td5Pick1 f p)
                  (td5Pick1_spec f p) hp1).1
            have hle_y : p.rank b y ≤ p.rank b vs := minRank_le p b hy hvs_fin
            have := hblk.2.2.2; rw [hmu4_b] at this; omega
    · have hb3 : (f.level b).val = 3 := by omega
      by_cases hforb : td5IsForbid f p b
      · exact not_isKBlockingPair_of_rank_le_right p (td5Mu4_rank_forbid_level3_le_five f p hb3 hforb) hblk
      have hanc0 : f.ancAt 0 b = some a := by simpa [ha0] using f.adj_ancAt hab hlt
      by_cases hcand : b ∈ td5CandR f p a
      · have hle := td5Mu4_rank_r_le_cand f p ha0 hcand
        have := hblk.2.2.1; omega
      · obtain ⟨u, hu1, hu_lvl⟩ := f.ancAt_isSome (by omega : 1 ≤ (f.level b).val)
        have hvs_and_le : td5Vstar f p u = some b ∧ p.rank b u ≤ p.rank b a := by
          by_contra hnot
          apply hcand
          simp only [td5CandR, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hanc0, hab, Or.inr ⟨by omega, fun u' hu' hvs' ↦ ?_⟩⟩
          rw [hu1] at hu'; injection hu' with hEq; subst hEq
          by_contra hge; exact hnot ⟨hvs', by omega⟩
        rcases hvs_and_le with ⟨hvs_eq, hrank_bu⟩
        have hu0 : f.ancAt 0 u = some a := (f.ancAt_trans (by omega) hu1).symm.trans hanc0
        have hp0_ne_b : td5Pick0 f p a ≠ some b := by
          intro hp0
          have h1 := (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p)
            (td5Pick0_spec f p) hp0).1
          exact hblk.2.1 ((td5Mu4_val_level0 f p ha0).trans h1)
        have hp0_ne_u : td5Pick0 f p a ≠ some u := by
          intro hp0
          have hfb_b : td5Forbid f p a = some b := by
            unfold td5Pick0 at hp0; rw [if_pos ha0] at hp0
            unfold td5Forbid; rw [if_pos ha0]
            cases hw : minRank p a (td5CandR f p a) with
            | none => rw [hw] at hp0; cases hp0
            | some w =>
              rw [hw] at hp0; dsimp only at hp0 ⊢
              by_cases hw1 : (f.level w).val = 1
              · rw [if_pos hw1] at hp0 ⊢; injection hp0 with hEq; subst hEq; exact hvs_eq
              · rw [if_neg hw1] at hp0 ⊢
                cases hfb : td5Fallback f p a w with
                | none =>
                  rw [hfb] at hp0; dsimp only at hp0
                  injection hp0 with hEq; subst hEq; exact absurd hu_lvl hw1
                | some u' =>
                  rw [hfb] at hp0; dsimp only at hp0
                  injection hp0 with hEq; subst hEq
                  have hvs' := (td5Fallback_spec f p hfb).2.2.1
                  rw [hvs_eq] at hvs'; injection hvs' with hEq'; exact congrArg some hEq'.symm
          exact hforb ⟨a, hanc0, hfb_b⟩
        have hmu1_u : (td5Mu1 f p).val u = u :=
          extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
            (td5Pick0_spec f p) (by omega : 0 < (f.level u).val) fun r' hr' ↦ by
              have hanc' := (td5Pick0_spec f p r' u hr').2.2.1
              rw [hu0] at hanc'; injection hanc' with hEq; subst hEq; exact hp0_ne_u hr'
        have hmu1_b : (td5Mu1 f p).val b = b :=
          extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
            (td5Pick0_spec f p) (by omega : 0 < (f.level b).val) fun r' hr' ↦ by
              have hanc' := (td5Pick0_spec f p r' b hr').2.2.1
              rw [hanc0] at hanc'; injection hanc' with hEq; subst hEq; exact hp0_ne_b hr'
        have hsub : td5S1Fin f p u ⊆ td5S1Init f u := by
          intro x hx
          simp only [td5S1Fin, td5S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
        have hT : ∀ x ∈ td5S1Init f u, G.Adj u x := fun x hx ↦ by
          simp only [td5S1Init, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.2.2
        have hb_fin : b ∈ td5S1Fin f p u := by
          simp only [td5S1Fin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hu1, (td5Vstar_mem f p hvs_eq).2.2, hmu1_b⟩
        have hp1 : td5Pick1 f p u = some b := by
          unfold td5Pick1; rw [if_pos ⟨hu_lvl, hmu1_u⟩]
          exact minRank_eq_of_subset p u hsub hT hvs_eq hb_fin
        have hmu2_b : (td5Mu2 f p).val b = u :=
          (extendLevel_val_of_pick f 1 (td5Mu1 f p) (td5Pick1 f p) (td5Pick1_spec f p) hp1).2
        have hmu2_b_ne : (td5Mu2 f p).val b ≠ b := by
          rw [hmu2_b]; intro hEq; rw [hEq] at hu_lvl; omega
        have hmu3_b : (td5Mu3 f p).val b = u :=
          (extendLevel_val_of_matched f 2 (td5Mu2 f p) (td5Pick2 f p) (td5Pick2_spec f p) hmu2_b_ne).trans hmu2_b
        have hmu3_b_ne : (td5Mu3 f p).val b ≠ b := by
          rw [hmu3_b]; intro hEq; rw [hEq] at hu_lvl; omega
        have hmu4_b : (td5Mu4 f p).val b = u :=
          (extendLevel_val_of_matched f 3 (td5Mu3 f p) (td5Pick3 f p) (td5Pick3_spec f p) hmu3_b_ne).trans hmu3_b
        have := hblk.2.2.2; rw [hmu4_b] at this; omega
  · have ha1 : (f.level a).val = 1 := by omega
    have hb3 : (f.level b).val = 3 := by omega
    by_cases hforb : td5IsForbid f p b
    · exact not_isKBlockingPair_of_rank_le_right p (td5Mu4_rank_forbid_level3_le_five f p hb3 hforb) hblk
    have hanc1 : f.ancAt 1 b = some a := by simpa [ha1] using f.adj_ancAt hab hlt
    obtain ⟨r, hr0, hr_lvl⟩ := f.ancAt_isSome (by omega : 0 ≤ (f.level a).val)
    have hb0 : f.ancAt 0 b = some r := (f.ancAt_trans (by omega) hanc1).trans hr0
    by_cases hmu1_a : (td5Mu1 f p).val a = a
    · by_cases hmu1_b : (td5Mu1 f p).val b = b
      · have hb_fin : b ∈ td5S1Fin f p a := by
          simp only [td5S1Fin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hanc1, hab, hmu1_b⟩
        obtain ⟨y, hy⟩ := minRank_isSome p a ⟨b, hb_fin⟩
        have hp1 : td5Pick1 f p a = some y := by unfold td5Pick1; simp [ha1, hmu1_a, hy]
        have hmu4_a : (td5Mu4 f p).val a = y :=
          (td5Mu4_val_of_level_lt_two f p (by omega)).trans
            (extendLevel_val_of_pick f 1 (td5Mu1 f p) (td5Pick1 f p) (td5Pick1_spec f p) hp1).1
        have hle := minRank_le p a hy hb_fin
        have := hblk.2.2.1; rw [hmu4_a] at this; omega
      · have hp0_b : td5Pick0 f p r = some b := by
          by_contra hne0
          have h := extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
            (td5Pick0_spec f p) (by omega : 0 < (f.level b).val) fun r' hr' ↦ by
              have hanc' := (td5Pick0_spec f p r' b hr').2.2.1
              rw [hb0] at hanc'; injection hanc' with hEq; subst hEq; exact hne0 hr'
          exact hmu1_b h
        have hmu1_b_eq : (td5Mu1 f p).val b = r :=
          (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p) (td5Pick0_spec f p) hp0_b).2
        have hmu2_b : (td5Mu2 f p).val b = r :=
          (extendLevel_val_of_matched f 1 (td5Mu1 f p) (td5Pick1 f p) (td5Pick1_spec f p) hmu1_b).trans hmu1_b_eq
        have hmu2_b_ne : (td5Mu2 f p).val b ≠ b := by
          rw [hmu2_b]; intro hEq; rw [hEq] at hr_lvl; omega
        have hmu3_b : (td5Mu3 f p).val b = r :=
          (extendLevel_val_of_matched f 2 (td5Mu2 f p) (td5Pick2 f p) (td5Pick2_spec f p) hmu2_b_ne).trans hmu2_b
        have hmu3_b_ne : (td5Mu3 f p).val b ≠ b := by
          rw [hmu3_b]; intro hEq; rw [hEq] at hr_lvl; omega
        have hmu4_b : (td5Mu4 f p).val b = r :=
          (extendLevel_val_of_matched f 3 (td5Mu3 f p) (td5Pick3 f p) (td5Pick3_spec f p) hmu3_b_ne).trans hmu3_b
        by_cases hvs_b : td5Vstar f p a = some b
        · have hb_cand : b ∈ td5CandR f p r := by
            unfold td5Pick0 at hp0_b; rw [if_pos hr_lvl] at hp0_b
            cases hw : minRank p r (td5CandR f p r) with
            | none => rw [hw] at hp0_b; cases hp0_b
            | some w =>
              rw [hw] at hp0_b; dsimp only at hp0_b
              have hwmem := minRank_mem p r hw
              by_cases hw1 : (f.level w).val = 1
              · rw [if_pos hw1] at hp0_b; injection hp0_b with hEq; subst hEq; omega
              · rw [if_neg hw1] at hp0_b
                cases hfb : td5Fallback f p r w with
                | none =>
                  rw [hfb] at hp0_b; dsimp only at hp0_b
                  injection hp0_b with hEq; subst hEq; exact hwmem
                | some u' =>
                  rw [hfb] at hp0_b; dsimp only at hp0_b
                  injection hp0_b with hEq; subst hEq
                  have := (td5Fallback_spec f p hfb).2.1; omega
          simp only [td5CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hb_cand
          rcases hb_cand.2.2 with ⟨h1, _⟩ | ⟨_, hlt_br⟩
          · omega
          · have := hlt_br a hanc1 hvs_b
            have := hblk.2.2.2; rw [hmu4_b] at this; omega
        · have hb_init : b ∈ td5S1Init f a := by
            simp only [td5S1Init, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, hanc1, hab⟩
          obtain ⟨vs, hvs⟩ := minRank_isSome p a ⟨b, hb_init⟩
          have hvs_ne : vs ≠ b := fun hEq ↦ hvs_b (by rw [← hEq]; exact hvs)
          have ⟨hvs3, hvs1, hvs_adj⟩ := td5Vstar_mem f p hvs
          have hvs0 : f.ancAt 0 vs = some r := (f.ancAt_trans (by omega) hvs1).trans hr0
          have hmu1_vs : (td5Mu1 f p).val vs = vs :=
            extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
              (td5Pick0_spec f p) (by omega : 0 < (f.level vs).val) fun r' hr' ↦ by
                have hanc' := (td5Pick0_spec f p r' vs hr').2.2.1
                rw [hvs0] at hanc'; injection hanc' with hEq; subst hEq
                rw [hp0_b] at hr'; injection hr' with hEq'; exact hvs_ne hEq'.symm
          have hvs_fin : vs ∈ td5S1Fin f p a := by
            simp only [td5S1Fin, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hvs3, hvs1, hvs_adj, hmu1_vs⟩
          obtain ⟨y, hy⟩ := minRank_isSome p a ⟨vs, hvs_fin⟩
          have hp1 : td5Pick1 f p a = some y := by unfold td5Pick1; simp [ha1, hmu1_a, hy]
          have hmu4_a : (td5Mu4 f p).val a = y :=
            (td5Mu4_val_of_level_lt_two f p (by omega)).trans
              (extendLevel_val_of_pick f 1 (td5Mu1 f p) (td5Pick1 f p) (td5Pick1_spec f p) hp1).1
          have hle1 : p.rank a y ≤ p.rank a vs := minRank_le p a hy hvs_fin
          have hle2 : p.rank a vs ≤ p.rank a b := minRank_le p a hvs hb_init
          have := hblk.2.2.1; rw [hmu4_a] at this; omega
    · have hp0_a : td5Pick0 f p r = some a := by
        by_contra hne0
        have h := extendLevel_val_of_level_gt_ne f 0 (emptyMatching α) (td5Pick0 f p)
          (td5Pick0_spec f p) (by omega : 0 < (f.level a).val) fun r' hr' ↦ by
            have hanc' := (td5Pick0_spec f p r' a hr').2.2.1
            rw [hr0] at hanc'; injection hanc' with hEq; subst hEq; exact hne0 hr'
        exact hmu1_a h
      have hmu4_a : (td5Mu4 f p).val a = r :=
        (td5Mu4_val_of_level_lt_two f p (by omega)).trans
          ((extendLevel_val_of_matched f 1 (td5Mu1 f p) (td5Pick1 f p) (td5Pick1_spec f p) hmu1_a).trans
            (extendLevel_val_of_pick f 0 (emptyMatching α) (td5Pick0 f p) (td5Pick0_spec f p) hp0_a).2)
      unfold td5Pick0 at hp0_a; rw [if_pos hr_lvl] at hp0_a
      cases hw : minRank p r (td5CandR f p r) with
      | none => rw [hw] at hp0_a; cases hp0_a
      | some w =>
        rw [hw] at hp0_a; dsimp only at hp0_a
        have hwmem := minRank_mem p r hw
        by_cases hw1 : (f.level w).val = 1
        · rw [if_pos hw1] at hp0_a; injection hp0_a with hEq; subst hEq
          simp only [td5CandR, Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
          rcases hwmem.2.2 with ⟨_, hlt_ar⟩ | ⟨h3, _⟩
          · have hle_vs := td5VstarVal_le f p (by omega) hanc1 hab
            have := hblk.2.2.1; rw [hmu4_a] at this; omega
          · omega
        · rw [if_neg hw1] at hp0_a
          cases hfb : td5Fallback f p r w with
          | none =>
            rw [hfb] at hp0_a; dsimp only at hp0_a; injection hp0_a with hEq; subst hEq
            exact absurd ha1 hw1
          | some u' =>
            rw [hfb] at hp0_a; dsimp only at hp0_a; injection hp0_a with hEq; subst hEq
            have ⟨_, _, _, _, _, hlt_v2⟩ := td5Fallback_spec f p hfb
            have hbw : b ≠ w := by
              intro hEq; subst hEq
              apply hforb
              refine ⟨r, hb0, ?_⟩
              unfold td5Forbid; simp [hr_lvl, hw, hw1, hfb]
            have hle_v2 := td5V2Val_le f p (by omega) hanc1 hab hbw
            have := hblk.2.2.1; rw [hmu4_a] at this; omega

/-- Every graph with treedepth `≤ 5` satisfies `GraphBound G 5`. -/
theorem graphBound_five_of_treedepthLe_five (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : TreedepthLe G 5) : GraphBound G 5 := by
  classical
  rcases h with ⟨f⟩
  intro p
  exact ⟨td5Mu4 f p, td5Mu4_isAcceptable f p, td5Mu4_no_block f p⟩

/-- Every graph with treedepth `≤ 5` has stability threshold `K(G) ≤ 5`. -/
theorem graphThreshold_le_five_of_treedepthLe_five (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : TreedepthLe G 5) : graphThreshold G ≤ 5 :=
  graphThreshold_le (by omega) (graphBound_five_of_treedepthLe_five G h)

end TdFive
end Roommates
