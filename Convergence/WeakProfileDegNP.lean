import Convergence.Defs
import Convergence.BipartiteWeak
import Complexity.NPComplete

/-!
# Bounded-Degree Reduction for Weak `k`-Convergence (`Δ ≤ 4k + 3`)

For every 3-SAT formula `φ` and `hk1 : 1 ≤ k`, we construct a strict-preference profile
`degNPProfile φ hk1` on an incomplete-list graph `degNPGraph φ hk1` on `DegNPV φ k` with vertex
count `|DegNPV φ k| = (4 * k - 1) * 5 * (|VarV φ| + |ClauseV φ|)` (`card_DegNPV_eq`) and maximum
degree at most `4 * k + 3` (`degNPGraph_degree_le`; `≤ 11` at `k = 2` via `degNPGraph_k2_degree_le`).

Soundness (`exists_isKStable_degNP_sound`) holds for every `k ≥ 1`. For every `k ≥ 2`:
- `WeakConverges (degNPGraph φ hk1) (degNPProfile φ hk1).rank k ↔ φ.Satisfiable`,
- `WeakConvergesFromEmpty (degNPGraph φ hk1) (degNPProfile φ hk1).rank k ↔ φ.Satisfiable`,
- `(∃ μ, IsKStable (degNPGraph φ hk1) (degNPProfile φ hk1).rank k μ) ↔ φ.Satisfiable`.

**Complexity note (external facts outside Lean):** Lean has no built-in computational cost model.
NP-hardness of deciding `WeakConverges` on incomplete-list graphs of degree `Δ ≤ 4k + 3` for each
fixed `k ≥ 2` follows by combining `weakConverges_degNP_iff` and `degNPGraph_degree_le` with two
standard facts outside Lean: (1) 3-SAT (`Formula.Satisfiable`) is NP-complete, and (2) the explicit
construction runs in polynomial time in `|φ|` for each fixed `k ≥ 2` (or unary `k`).

**Scope and caveats:**
- Only the every-start `WeakConverges` equivalence is not already in this library at bounded
  degree; `WeakConvergesFromEmpty` and `∃ μ, IsKStable` are already established at the sharper
  degree bound `Δ ≤ 2k` in `Convergence.WeakProfileDeg2k` and `Complexity.DegreeBoundary`.
- The reduction uses incomplete preference lists, does not give a sharp degree threshold
  (`WeakConvBound` holds for all graphs with `Δ < 2k`, leaving `2k ≤ Δ ≤ 4k + 2` open), gives no
  complexity upper bound for `WeakConverges`, and carries no promise that a `k`-stable matching exists.
-/

namespace Roommates.Convergence.WeakProfileDegNP

open Roommates
open Roommates.Convergence
open Roommates.Complexity

/-! ## Section 1: Local `K_{2k-1, 2k-1}` Bipartite Pad Pool -/

/-- Index inside a private `K_{2k-1, 2k-1}` pad pool (`4k - 2` pads). -/
abbrev LocalPad (k : ℕ) := Fin (2 * k - 1) × Bool

/-- Cyclic rank offset `(j - i) mod (2k - 1)` in `{0, ..., 2k - 2}`. -/
def padPos (k : ℕ) (_hk : 1 ≤ k) (i j : Fin (2 * k - 1)) : ℕ :=
  (j.val + (2 * k - 1) - i.val) % (2 * k - 1)

theorem padPos_lt {k : ℕ} (hk : 1 ≤ k) (i j : Fin (2 * k - 1)) :
    padPos k hk i j < 2 * k - 1 :=
  Nat.mod_lt _ (by omega)

theorem padPos_self {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k - 1)) :
    padPos k hk i i = 0 := by
  unfold padPos
  have hi := i.isLt
  have h1 : i.val + (2 * k - 1) - i.val = 2 * k - 1 := by omega
  rw [h1, Nat.mod_self]

theorem padPos_eq_of_le {k : ℕ} (hk : 1 ≤ k) {i j : Fin (2 * k - 1)} (h : i.val ≤ j.val) :
    padPos k hk i j = j.val - i.val := by
  unfold padPos
  have hi := i.isLt; have hj := j.isLt
  have h1 : j.val + (2 * k - 1) - i.val = (j.val - i.val) + (2 * k - 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem padPos_eq_of_lt {k : ℕ} (hk : 1 ≤ k) {i j : Fin (2 * k - 1)} (h : j.val < i.val) :
    padPos k hk i j = j.val + (2 * k - 1) - i.val := by
  unfold padPos
  have hi := i.isLt; have hj := j.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem padPos_add_symm {k : ℕ} (hk : 1 ≤ k) {i j : Fin (2 * k - 1)} (hne : i ≠ j) :
    padPos k hk i j + padPos k hk j i = 2 * k - 1 := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · rw [padPos_eq_of_le hk (le_of_lt hlt), padPos_eq_of_lt hk hlt]; omega
  · rw [padPos_eq_of_lt hk hgt, padPos_eq_of_le hk (le_of_lt hgt)]; omega

/-- Opposite-side neighbors of `(i, b)` inside `K_{2k-1, 2k-1}` in cyclic preference order. -/
def padNeigh (k : ℕ) (hk : 1 ≤ k) (p : LocalPad k) : List (LocalPad k) :=
  (List.range (2 * k - 1)).map fun d =>
    (⟨(p.1.val + d) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩, !p.2)

theorem length_padNeigh {k : ℕ} (hk : 1 ≤ k) (p : LocalPad k) :
    (padNeigh k hk p).length = 2 * k - 1 := by
  simp [padNeigh]

theorem nodup_padNeigh {k : ℕ} (hk : 1 ≤ k) (p : LocalPad k) :
    (padNeigh k hk p).Nodup := by
  unfold padNeigh
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro d₁ hd₁ d₂ hd₂ heq
  rw [List.mem_range] at hd₁ hd₂
  have hv : (p.1.val + d₁) % (2 * k - 1) = (p.1.val + d₂) % (2 * k - 1) :=
    congrArg (fun q : LocalPad k => q.1.val) heq
  have hp := p.1.isLt
  have hsub : ∀ a, a < 2 * (2 * k - 1) → 2 * k - 1 ≤ a → a % (2 * k - 1) = a - (2 * k - 1) :=
    fun a h1 h2 => by rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
  by_cases h1 : p.1.val + d₁ < 2 * k - 1 <;> by_cases h2 : p.1.val + d₂ < 2 * k - 1
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, hsub _ (by omega) (by omega)] at hv; omega
  · rw [hsub _ (by omega) (by omega), Nat.mod_eq_of_lt h2] at hv; omega
  · rw [hsub _ (by omega) (by omega), hsub _ (by omega) (by omega)] at hv; omega

theorem mem_padNeigh_iff {k : ℕ} (hk : 1 ≤ k) (p q : LocalPad k) :
    q ∈ padNeigh k hk p ↔ q.2 = !p.2 := by
  rcases p with ⟨i, b⟩; rcases q with ⟨j, c⟩
  constructor
  · intro hm
    unfold padNeigh at hm
    rw [List.mem_map] at hm
    rcases hm with ⟨d, _, hd⟩
    exact (Prod.mk.inj hd).2.symm
  · intro hc
    subst hc
    unfold padNeigh
    rw [List.mem_map]
    refine ⟨padPos k hk i j, List.mem_range.mpr (padPos_lt hk i j), ?_⟩
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only
    have hi := i.isLt; have hj := j.isLt
    by_cases h : i.val ≤ j.val
    · rw [padPos_eq_of_le hk h]
      have h1 : i.val + (j.val - i.val) = j.val := by omega
      rw [h1, Nat.mod_eq_of_lt hj]
    · rw [padPos_eq_of_lt hk (by omega)]
      have h1 : i.val + (j.val + (2 * k - 1) - i.val) = j.val + (2 * k - 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem not_mem_padNeigh_self {k : ℕ} (hk : 1 ≤ k) (p : LocalPad k) :
    p ∉ padNeigh k hk p := by
  rw [mem_padNeigh_iff]
  cases p.2 <;> decide

theorem padNeigh_symm {k : ℕ} (hk : 1 ≤ k) {p q : LocalPad k}
    (h : q ∈ padNeigh k hk p) : p ∈ padNeigh k hk q := by
  rw [mem_padNeigh_iff] at h ⊢
  rw [h, Bool.not_not]

/-- Helper: `idxOf` of an element at position `pos` in a `Nodup` list equals `pos` (any `LawfulBEq`). -/
private theorem getElem_idxOf_aux {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} {a : α} (hlt : l.idxOf a < l.length) : l[l.idxOf a]'hlt = a := by
  induction l with
  | nil => simp at hlt
  | cons x xs ih =>
    simp only [List.idxOf_cons] at hlt ⊢
    by_cases h : x == a
    · simp [beq_iff_eq.mp h]
    · simp only [h, cond_false] at hlt ⊢
      exact ih (by simpa using hlt)

private theorem idxOf_eq_of_getElem {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} (hnd : l.Nodup) {pos : ℕ} (hlt : pos < l.length) {a : α} (hget : l[pos]'hlt = a) :
    l.idxOf a = pos := by
  have hmem : a ∈ l := hget ▸ List.getElem_mem hlt
  have hlt2 : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr hmem
  exact (List.Nodup.getElem_inj_iff hnd).mp ((getElem_idxOf_aux hlt2).trans hget.symm)

theorem idxOf_padNeigh {k : ℕ} (hk : 1 ≤ k) [BEq (LocalPad k)] [LawfulBEq (LocalPad k)]
    (i j : Fin (2 * k - 1)) (b : Bool) :
    (padNeigh k hk (i, b)).idxOf (j, !b) = padPos k hk i j := by
  have hlt : padPos k hk i j < (padNeigh k hk (i, b)).length := by
    rw [length_padNeigh hk]; exact padPos_lt hk i j
  refine idxOf_eq_of_getElem (nodup_padNeigh hk (i, b)) hlt ?_
  simp only [padNeigh, List.getElem_map, List.getElem_range]
  refine Prod.ext (Fin.ext ?_) rfl
  dsimp only
  have hi := i.isLt; have hj := j.isLt
  by_cases h : i.val ≤ j.val
  · rw [padPos_eq_of_le hk h]
    have h1 : i.val + (j.val - i.val) = j.val := by omega
    rw [h1, Nat.mod_eq_of_lt hj]
  · rw [padPos_eq_of_lt hk (by omega)]
    have h1 : i.val + (j.val + (2 * k - 1) - i.val) = j.val + (2 * k - 1) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Standalone bipartite graph `K_{2k-1, 2k-1}` on `LocalPad k`. -/
def padPoolGraph (k : ℕ) (hk : 1 ≤ k) : SimpleGraph (LocalPad k) :=
  listGraph (padNeigh k hk) (not_mem_padNeigh_self hk) (fun _ _ => padNeigh_symm hk)

/-- Standalone rank function on `LocalPad k` (`self = 2k`, opposite-side `= padPos + 1`). -/
def padPoolRank (k : ℕ) (hk : 1 ≤ k) : LocalPad k → LocalPad k → ℕ :=
  listRank (padNeigh k hk)

theorem padPoolRank_self {k : ℕ} (hk : 1 ≤ k) (p : LocalPad k) :
    padPoolRank k hk p p = 2 * k := by
  rw [padPoolRank, listRank_self, length_padNeigh hk]; omega

theorem padPoolRank_opp {k : ℕ} (hk : 1 ≤ k) (i j : Fin (2 * k - 1)) (b : Bool) :
    padPoolRank k hk (i, b) (j, !b) = padPos k hk i j + 1 := by
  have hmem : (j, !b) ∈ padNeigh k hk (i, b) := (mem_padNeigh_iff hk _ _).mpr rfl
  rw [padPoolRank, listRank_of_mem _ (not_mem_padNeigh_self hk) hmem]
  have hidx := @idxOf_padNeigh k hk instBEqOfDecidableEq (by infer_instance) i j b
  rw [hidx]

theorem padPool_two_coloring {k : ℕ} (hk : 1 ≤ k) {p q : LocalPad k}
    (h : (padPoolGraph k hk).Adj p q) : p.2 ≠ q.2 := by
  have hm : q.2 = !p.2 := (mem_padNeigh_iff hk p q).mp h
  rw [hm]; cases p.2 <;> decide

/-- Standalone `K_{2k-1, 2k-1}` is weakly `k`-convergent from every acceptable matching. -/
theorem padPool_weakConverges {k : ℕ} (hk : 1 ≤ k) :
    WeakConverges (padPoolGraph k hk) (padPoolRank k hk) k :=
  BipartiteWeak.weakConverges_of_two_coloring (padPoolGraph k hk) (padPoolRank k hk) hk Prod.snd
    (fun _ _ h => padPool_two_coloring hk h)

/-- **Pigeonhole Perfect-Locking Lemma (host-graph version)**:
If a copy `emb : LocalPad k → α` inside `(G, rank)` has opposite-side ranks `padPos + 1`,
every non-internal or single pad has rank `≥ 2k`, and no internal pair `k`-blocks `μ`, then
every pad in the copy is matched to an opposite-side pad inside the copy. -/
theorem padPool_internal_of_no_internal_bp {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (emb : LocalPad k → α) (hemb : Function.Injective emb)
    {μ : Matching α}
    (hadj : ∀ i j b, G.Adj (emb (i, b)) (emb (j, !b)))
    (hrk_int : ∀ i j b, rank (emb (i, b)) (emb (j, !b)) = padPos k hk i j + 1)
    (hrk_ext : ∀ p, (∀ q, q.2 = !p.2 → μ.val (emb p) ≠ emb q) → 2 * k ≤ rank (emb p) (μ.val (emb p)))
    (hnobp : ∀ p q, ¬ IsKBlockingPair G rank k μ (emb p) (emb q)) :
    ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (emb p) = emb q := by
  classical
  by_contra hnot
  push_neg at hnot
  obtain ⟨p₀, hp₀⟩ := hnot
  let U : Finset (Fin (2 * k - 1)) :=
    Finset.univ.filter fun i => μ.val (emb (i, false)) ≠ emb (i, true)
  let happy : LocalPad k → Prop := fun p => rank (emb p) (μ.val (emb p)) ≤ k
  have hhappy_int : ∀ p : LocalPad k, happy p →
      ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (emb p) = emb q := by
    intro p hp
    by_contra hno
    push_neg at hno
    have hge := hrk_ext p hno
    dsimp only [happy] at hp
    omega
  let E : Finset (Fin (2 * k - 1)) :=
    U.filter fun i => ∃ j : Fin (2 * k - 1), μ.val (emb (i, false)) = emb (j, true)
  have hE_lt : E.card < U.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ U, fun heq => ?_⟩
    rcases hp₀_b : p₀.2 with _ | _
    · have hp₀U : p₀.1 ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (p₀.1, false) = p₀ := by rw [← hp₀_b]
        rw [h1]
        exact hp₀ (p₀.1, true) (by rw [hp₀_b]; rfl)
      have hp₀E : p₀.1 ∈ E := by rw [heq]; exact hp₀U
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hp₀E).2
      have h1 : (p₀.1, false) = p₀ := by rw [← hp₀_b]
      rw [h1] at hj
      exact hp₀ (j, true) (by rw [hp₀_b]; rfl) hj
    · have hp₀U : p₀.1 ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmat
        have hinv := congrArg μ.val hmat
        rw [μ.property] at hinv
        have h1 : (p₀.1, true) = p₀ := by rw [← hp₀_b]
        rw [h1] at hinv
        exact hp₀ (p₀.1, false) (by rw [hp₀_b]; rfl) hinv.symm
      have hall : ∀ i ∈ U, ∃ j : Fin (2 * k - 1), μ.val (emb (i, false)) = emb (j, true) := by
        intro i hi
        have hiE : i ∈ E := heq ▸ hi
        exact (Finset.mem_filter.mp hiE).2
      let f : Fin (2 * k - 1) → Fin (2 * k - 1) := fun i =>
        if h : ∃ j, μ.val (emb (i, false)) = emb (j, true) then Classical.choose h else i
      have hf_mem : ∀ i ∈ U, f i ∈ U.erase p₀.1 := by
        intro i hi
        have hex := hall i hi
        have hfj : μ.val (emb (i, false)) = emb (f i, true) := by
          simp only [f, dif_pos hex]; exact Classical.choose_spec hex
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hEq
          have hinv := congrArg μ.val hfj
          rw [μ.property, hEq] at hinv
          have h1 : (p₀.1, true) = p₀ := by rw [← hp₀_b]
          rw [h1] at hinv
          exact hp₀ (i, false) (by rw [hp₀_b]; rfl) hinv.symm
        · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hdiag
          have hinv := congrArg μ.val hdiag
          rw [μ.property] at hinv
          have h1 := congrArg μ.val hfj
          rw [μ.property, ← hinv] at h1
          have hiEq : i = f i := congrArg Prod.fst (hemb h1)
          have hiU := (Finset.mem_filter.mp hi).2
          rw [← hiEq] at hfj
          exact hiU hfj
      have hf_inj : Set.InjOn f U := by
        intro i₁ hi₁ i₂ hi₂ hEq
        have hex₁ := hall i₁ hi₁; have hex₂ := hall i₂ hi₂
        have h1 : μ.val (emb (i₁, false)) = emb (f i₁, true) := by
          simp only [f, dif_pos hex₁]; exact Classical.choose_spec hex₁
        have h2 : μ.val (emb (i₂, false)) = emb (f i₂, true) := by
          simp only [f, dif_pos hex₂]; exact Classical.choose_spec hex₂
        rw [hEq, ← h2] at h1
        have h3 := congrArg μ.val h1
        rw [μ.property, μ.property] at h3
        exact congrArg Prod.fst (hemb h3)
      have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
      have herase : (U.erase p₀.1).card < U.card := Finset.card_erase_lt_of_mem hp₀U
      omega
  let H0 : Finset (Fin (2 * k - 1)) := U.filter fun i => happy (i, false)
  let H1 : Finset (Fin (2 * k - 1)) := U.filter fun j => happy (j, true)
  have hH0_sub : H0 ⊆ E := by
    intro i hi
    simp only [H0, Finset.mem_filter] at hi
    obtain ⟨q, hqb, hq⟩ := hhappy_int (i, false) hi.2
    simp only [Bool.not_false] at hqb
    refine Finset.mem_filter.mpr ⟨hi.1, q.1, ?_⟩
    rwa [← hqb]
  let g : Fin (2 * k - 1) → Fin (2 * k - 1) := fun j =>
    if h : ∃ q : LocalPad k, μ.val (emb (j, true)) = emb q then (Classical.choose h).1 else j
  have hg_maps : ∀ j ∈ H1, g j ∈ E \ H0 := by
    intro j hj
    simp only [H1, Finset.mem_filter] at hj
    obtain ⟨q, hqb, hq⟩ := hhappy_int (j, true) hj.2
    simp only [Bool.not_true] at hqb
    have hex : ∃ q' : LocalPad k, μ.val (emb (j, true)) = emb q' := ⟨q, hq⟩
    have hqeq : Classical.choose hex = q := hemb ((Classical.choose_spec hex).symm.trans hq)
    have hgj : g j = q.1 := by simp only [g, dif_pos hex, hqeq]
    have hmu_i : μ.val (emb (q.1, false)) = emb (j, true) := by
      have h1 : μ.val (emb q) = emb (j, true) := by
        have := congrArg μ.val hq; rw [μ.property] at this; exact this.symm
      have hqeq2 : (q.1, false) = q := by rw [← hqb]
      rwa [hqeq2]
    have hne_iq : q.1 ≠ j := by
      intro heq
      have hjU := (Finset.mem_filter.mp hj.1).2
      rw [heq] at hmu_i
      exact hjU hmu_i
    have hq1U : q.1 ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmu_i]
      intro hEq; exact hne_iq (congrArg Prod.fst (hemb hEq)).symm
    have hq1E : q.1 ∈ E := Finset.mem_filter.mpr ⟨hq1U, j, hmu_i⟩
    have hq1_nh : ¬ happy (q.1, false) := by
      intro hh
      dsimp only [happy] at hh
      have hh1 : happy (j, true) := hj.2
      dsimp only [happy] at hh1
      have hrf := hrk_int q.1 j false
      have hrt := hrk_int j q.1 true
      simp only [Bool.not_false, Bool.not_true] at hrf hrt
      rw [hmu_i, hrf] at hh
      have hq'j : μ.val (emb (j, true)) = emb (q.1, false) := by
        have hqeq2 : (q.1, false) = q := by rw [← hqb]
        rwa [hqeq2]
      rw [hq'j, hrt] at hh1
      have hsum := padPos_add_symm hk hne_iq
      omega
    rw [hgj, Finset.mem_sdiff]
    exact ⟨hq1E, fun hm => hq1_nh (Finset.mem_filter.mp hm).2⟩
  have hg_inj : Set.InjOn g H1 := by
    intro j₁ hj₁ j₂ hj₂ hEq
    have hj₁' : j₁ ∈ U ∧ happy (j₁, true) := Finset.mem_filter.mp hj₁
    have hj₂' : j₂ ∈ U ∧ happy (j₂, true) := Finset.mem_filter.mp hj₂
    clear hj₁ hj₂; rename' hj₁' => hj₁, hj₂' => hj₂
    obtain ⟨q₁, hqb₁, hq₁⟩ := hhappy_int (j₁, true) hj₁.2
    obtain ⟨q₂, hqb₂, hq₂⟩ := hhappy_int (j₂, true) hj₂.2
    simp only [Bool.not_true] at hqb₁ hqb₂
    have hex₁ : ∃ q', μ.val (emb (j₁, true)) = emb q' := ⟨q₁, hq₁⟩
    have hex₂ : ∃ q', μ.val (emb (j₂, true)) = emb q' := ⟨q₂, hq₂⟩
    have hg₁ : g j₁ = q₁.1 := by
      simp only [g, dif_pos hex₁]; exact congrArg Prod.fst (hemb ((Classical.choose_spec hex₁).symm.trans hq₁))
    have hg₂ : g j₂ = q₂.1 := by
      simp only [g, dif_pos hex₂]; exact congrArg Prod.fst (hemb ((Classical.choose_spec hex₂).symm.trans hq₂))
    have hq12 : q₁ = q₂ := Prod.ext (by rw [← hg₁, ← hg₂, hEq]) (by rw [hqb₁, hqb₂])
    rw [hq12, ← hq₂] at hq₁
    have hinv := congrArg μ.val hq₁
    rw [μ.property, μ.property] at hinv
    exact congrArg Prod.fst (hemb hinv)
  have hH1_le : H1.card ≤ (E \ H0).card := Finset.card_le_card_of_injOn g hg_maps hg_inj
  have hsum_le : H0.card + H1.card ≤ E.card := by
    have hsd : (E \ H0).card + H0.card = E.card := Finset.card_sdiff_add_card_eq_card hH0_sub
    omega
  have hunion_lt : (H0 ∪ H1).card < U.card := by
    have hu := Finset.card_union_le H0 H1
    omega
  have hsub : H0 ∪ H1 ⊆ U := Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U)
  have hne_sdiff : (U \ (H0 ∪ H1)).Nonempty := by
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    rw [← Finset.card_pos]; omega
  obtain ⟨i, hi⟩ := hne_sdiff
  rw [Finset.mem_sdiff, Finset.mem_union] at hi
  have hiU : i ∈ U := hi.1
  have hnh0 : ¬ happy (i, false) := fun h => hi.2 (Or.inl (Finset.mem_filter.mpr ⟨hiU, h⟩))
  have hnh1 : ¬ happy (i, true) := fun h => hi.2 (Or.inr (Finset.mem_filter.mpr ⟨hiU, h⟩))
  dsimp only [happy] at hnh0 hnh1
  have hrf := hrk_int i i false
  have hrt := hrk_int i i true
  simp only [Bool.not_false, Bool.not_true, padPos_self hk i] at hrf hrt
  apply hnobp (i, false) (i, true)
  refine ⟨hadj i i false, (Finset.mem_filter.mp hiU).2, ?_, ?_⟩
  · rw [hrf]; omega
  · rw [hrt]; omega

/-- Standalone corollary: every `k`-stable matching of `padPoolGraph` is perfect. -/
theorem padPool_perfect_of_isKStable {k : ℕ} (hk : 1 ≤ k) {μ : Matching (LocalPad k)}
    (hstab : IsKStable (padPoolGraph k hk) (padPoolRank k hk) k μ) :
    ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val p = q :=
  padPool_internal_of_no_internal_bp hk id Function.injective_id
    (fun i j b => (mem_padNeigh_iff hk _ _).mpr rfl)
    (fun i j b => padPoolRank_opp hk i j b)
    (fun p h => by
      dsimp only [id] at h ⊢
      rcases hstab.1 p with hself | hadj
      · rw [hself, padPoolRank_self hk p]
      · exact absurd rfl (h (μ.val p) ((mem_padNeigh_iff hk p (μ.val p)).mp hadj)))
    (fun p q => hstab.2 p q)

/-- **Stage-1 Local Pool Locking**: given a private copy `emb : LocalPad k → α` inside a host
graph `(G, rank)` whose internal edges match `padPoolGraph` / `padPoolRank`, whose self-rank and
external ranks are `≥ 2k`, and where every internal edge is opposite-side, any acceptable matching
`μ` reaches a matching `μ'` via moves strictly inside `emb` such that:
1. every pad in `emb` is matched internally inside `emb` to an opposite-side pad,
2. no internal pair `{emb p, emb q}` `k`-blocks `μ'`,
3. every vertex `x` outside `emb` either keeps its old partner (if `μ x` is outside `emb`) or
   becomes single (and no vertex outside `emb` is matched into `emb`). -/
theorem padPool_stage1_lock {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (emb : LocalPad k → α) (hemb : Function.Injective emb)
    {μ : Matching α} (hacc : IsAcceptable G μ)
    (hadj : ∀ i j b, G.Adj (emb (i, b)) (emb (j, !b)))
    (hrk_int : ∀ i j b, rank (emb (i, b)) (emb (j, !b)) = padPos k hk i j + 1)
    (hacc_int : ∀ p q, G.Adj (emb p) (emb q) → q.2 = !p.2)
    (hrk_self : ∀ p, 2 * k ≤ rank (emb p) (emb p))
    (hrk_ext : ∀ p x, G.Adj (emb p) x → (∀ q, x ≠ emb q) → 2 * k ≤ rank (emb p) x) :
    ∃ μ' : Matching α,
      KReachable G rank k μ μ' ∧
      (∀ p, ∃ q, q.2 = !p.2 ∧ μ'.val (emb p) = emb q) ∧
      (∀ p q, ¬ IsKBlockingPair G rank k μ' (emb p) (emb q)) ∧
      (∀ x, (∀ p, x ≠ emb p) → (∀ p, μ.val x ≠ emb p) → μ'.val x = μ.val x) ∧
      (∀ x, (∀ p, x ≠ emb p) → ∀ p, μ'.val x ≠ emb p) := by
  classical
  let restrFun : Matching α → LocalPad k → LocalPad k := fun ν p =>
    if h : ∃ q : LocalPad k, ν.val (emb p) = emb q then Classical.choose h else p
  have hrestr_inv : ∀ ν : Matching α, Function.Involutive (restrFun ν) := by
    intro ν p
    dsimp only [restrFun]
    by_cases h : ∃ q : LocalPad k, ν.val (emb p) = emb q
    · simp only [dif_pos h]
      have hq : ν.val (emb p) = emb (Classical.choose h) := Classical.choose_spec h
      have hinv : ν.val (emb (Classical.choose h)) = emb p := by
        have := congrArg ν.val hq; rw [ν.property] at this; exact this.symm
      have h2 : ∃ r : LocalPad k, ν.val (emb (Classical.choose h)) = emb r := ⟨p, hinv⟩
      simp only [dif_pos h2]
      exact hemb ((Classical.choose_spec h2).symm.trans hinv)
    · simp only [dif_neg h]
  let restr : Matching α → Matching (LocalPad k) := fun ν =>
    ⟨(hrestr_inv ν).toPerm (restrFun ν), fun p => hrestr_inv ν p⟩
  have hrestr_eq : ∀ (ν : Matching α) (p q : LocalPad k),
      ν.val (emb p) = emb q → (restr ν).val p = q := by
    intro ν p q hq
    have h : ∃ r, ν.val (emb p) = emb r := ⟨q, hq⟩
    change restrFun ν p = q
    simp only [restrFun, dif_pos h]
    exact hemb ((Classical.choose_spec h).symm.trans hq)
  have hrestr_ext : ∀ (ν : Matching α) (p : LocalPad k),
      (∀ q, ν.val (emb p) ≠ emb q) → (restr ν).val p = p := by
    intro ν p h
    have hn : ¬ ∃ q, ν.val (emb p) = emb q := fun ⟨q, hq⟩ => h q hq
    change restrFun ν p = p
    simp only [restrFun, dif_neg hn]
  have hacc_r : IsAcceptable (padPoolGraph k hk) (restr μ) := by
    intro p
    by_cases h : ∃ q, μ.val (emb p) = emb q
    · obtain ⟨q, hq⟩ := h
      rw [hrestr_eq μ p q hq]
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right
        have hm := hacc (emb p)
        rw [hq] at hm
        rcases hm with heq | hadjp
        · exact absurd (hemb heq) hqp
        · exact (mem_padNeigh_iff hk p q).mpr (hacc_int p q hadjp)
    · push_neg at h
      exact Or.inl (hrestr_ext μ p h)
  obtain ⟨σ, hreach, hstab⟩ := padPool_weakConverges hk (restr μ) hacc_r
  have hlift : ∀ {σ₁ σ₂ : Matching (LocalPad k)},
      KReachable (padPoolGraph k hk) (padPoolRank k hk) k σ₁ σ₂ →
      ∀ ν₁ : Matching α, IsAcceptable G ν₁ → restr ν₁ = σ₁ →
      ∃ ν₂ : Matching α,
        KReachable G rank k ν₁ ν₂ ∧
        IsAcceptable G ν₂ ∧
        restr ν₂ = σ₂ ∧
        (∀ x, (∀ p, x ≠ emb p) → (∀ p, ν₁.val x ≠ emb p) → ν₂.val x = ν₁.val x) := by
    intro σ₁ σ₂ hr
    induction hr with
    | refl =>
      intro ν₁ hacc₁ hEq
      exact ⟨ν₁, .refl, hacc₁, hEq, fun _ _ _ => rfl⟩
    | tail _ hstep ih =>
      intro ν₁ hacc₁ hEq
      obtain ⟨νm, hrm, haccm, hEqm, hpresm⟩ := ih ν₁ hacc₁ hEq
      rcases hstep with ⟨_, p, q, hbp, rfl⟩
      have hqp_b : q.2 = !p.2 := (mem_padNeigh_iff hk p q).mp hbp.1
      have hpq_b : p.2 = !q.2 := by rw [hqp_b, Bool.not_not]
      have hadj_pq : G.Adj (emb p) (emb q) := by
        have := hadj p.1 q.1 p.2
        rwa [← hqp_b] at this
      have hpq_ne : emb p ≠ emb q := G.ne_of_adj hadj_pq
      have hne_m : νm.val (emb p) ≠ emb q := fun hmat =>
        hbp.2.1 (by rw [← hEqm]; exact hrestr_eq νm p q hmat)
      have hrank_ge : ∀ r : LocalPad k,
          padPoolRank k hk r ((restr νm).val r) ≤ rank (emb r) (νm.val (emb r)) := by
        intro r
        by_cases hex : ∃ s, νm.val (emb r) = emb s
        · obtain ⟨s, hs⟩ := hex
          rw [hrestr_eq νm r s hs, hs]
          by_cases hsr : s = r
          · subst hsr; rw [padPoolRank_self hk s]; exact hrk_self s
          · have hadjr : G.Adj (emb r) (emb s) := by
              rcases haccm (emb r) with hself | hadj'
              · exact absurd (hemb (hs.symm.trans hself)) hsr
              · rwa [hs] at hadj'
            have hsb : s.2 = !r.2 := hacc_int r s hadjr
            have h1 := padPoolRank_opp hk r.1 s.1 r.2
            have h2 := hrk_int r.1 s.1 r.2
            rw [← hsb] at h1 h2
            rw [h1, h2]
        · push_neg at hex
          rw [hrestr_ext νm r hex, padPoolRank_self hk r]
          exact hrk_ext r (νm.val (emb r)) ((haccm (emb r)).resolve_left (hex r)) hex
      have hrk_pq : rank (emb p) (emb q) = padPoolRank k hk p q := by
        have h1 := padPoolRank_opp hk p.1 q.1 p.2
        have h2 := hrk_int p.1 q.1 p.2
        rw [← hqp_b] at h1 h2
        rw [h1, h2]
      have hrk_qp : rank (emb q) (emb p) = padPoolRank k hk q p := by
        have h1 := padPoolRank_opp hk q.1 p.1 q.2
        have h2 := hrk_int q.1 p.1 q.2
        rw [← hpq_b] at h1 h2
        rw [h1, h2]
      have hbp_host : IsKBlockingPair G rank k νm (emb p) (emb q) := by
        refine ⟨hadj_pq, hne_m, ?_, ?_⟩
        · have := hbp.2.2.1; rw [← hEqm] at this; have := hrank_ge p; omega
        · have := hbp.2.2.2; rw [← hEqm] at this; have := hrank_ge q; omega
      let ν₂ := blockingMove νm hpq_ne hne_m
      have hstep_host : KBlockingStep G rank k νm ν₂ := ⟨haccm, emb p, emb q, hbp_host, rfl⟩
      have hacc₂ : IsAcceptable G ν₂ := hstep_host.isAcceptable_right
      have hrestr₂ : restr ν₂ = blockingMove (restr νm) ((padPoolGraph k hk).ne_of_adj hbp.1)
          (by rw [hEqm]; exact hbp.2.1) := by
        apply Subtype.ext; apply Equiv.ext; intro r
        change (restr ν₂).val r = blockingMoveFun (restr νm) p q r
        unfold blockingMoveFun
        by_cases hrp : r = p
        · subst hrp; simp only [↓reduceIte]
          exact hrestr_eq ν₂ r q (blockingMove_apply_left νm hpq_ne hne_m)
        · by_cases hrq : r = q
          · subst hrq; simp only [hrp, ↓reduceIte]
            exact hrestr_eq ν₂ r p (blockingMove_apply_right νm hpq_ne hne_m)
          · simp only [hrp, hrq, ↓reduceIte]
            by_cases hmp : r = (restr νm).val p ∨ r = (restr νm).val q
            · simp only [hmp, ↓reduceIte]
              have hν2r : ν₂.val (emb r) = emb r := by
                change blockingMoveFun νm (emb p) (emb q) (emb r) = emb r
                unfold blockingMoveFun
                have hne_rp : emb r ≠ emb p := fun h => hrp (hemb h)
                have hne_rq : emb r ≠ emb q := fun h => hrq (hemb h)
                simp only [hne_rp, hne_rq, ↓reduceIte]
                have hdisj : emb r = νm.val (emb p) ∨ emb r = νm.val (emb q) := by
                  rcases hmp with hp_eq | hq_eq
                  · left
                    by_cases hex : ∃ s, νm.val (emb p) = emb s
                    · obtain ⟨s, hs⟩ := hex
                      have : s = r := (hrestr_eq νm p s hs).symm.trans hp_eq.symm
                      rw [hs, this]
                    · push_neg at hex
                      exact absurd ((hrestr_ext νm p hex).symm.trans hp_eq.symm).symm hrp
                  · right
                    by_cases hex : ∃ s, νm.val (emb q) = emb s
                    · obtain ⟨s, hs⟩ := hex
                      have : s = r := (hrestr_eq νm q s hs).symm.trans hq_eq.symm
                      rw [hs, this]
                    · push_neg at hex
                      exact absurd ((hrestr_ext νm q hex).symm.trans hq_eq.symm).symm hrq
                simp [hdisj]
              exact hrestr_eq ν₂ r r hν2r
            · simp only [hmp, ↓reduceIte]
              push_neg at hmp
              have hν_other : ν₂.val (emb r) = νm.val (emb r) := by
                apply blockingMove_apply_other νm hpq_ne hne_m
                · exact fun h => hrp (hemb h)
                · exact fun h => hrq (hemb h)
                · intro h
                  exact hmp.1 (hrestr_eq νm p r h.symm).symm
                · intro h
                  exact hmp.2 (hrestr_eq νm q r h.symm).symm
              by_cases hex : ∃ s, νm.val (emb r) = emb s
              · obtain ⟨s, hs⟩ := hex
                rw [hrestr_eq ν₂ r s (hν_other.trans hs), hrestr_eq νm r s hs]
              · push_neg at hex
                rw [hrestr_ext ν₂ r (fun s hs => hex s (hν_other.symm.trans hs)),
                    hrestr_ext νm r hex]
      have hpres₂ : ∀ x, (∀ r, x ≠ emb r) → (∀ r, ν₁.val x ≠ emb r) → ν₂.val x = ν₁.val x := by
        intro x hx hμx
        have hm_eq : νm.val x = ν₁.val x := hpresm x hx hμx
        have hstep_eq : ν₂.val x = νm.val x := by
          apply blockingMove_apply_other νm hpq_ne hne_m (hx p) (hx q)
          · intro h
            have h1 : νm.val x = emb p := by
              have := congrArg νm.val h; rwa [νm.property] at this
            exact hμx p (hm_eq.symm.trans h1)
          · intro h
            have h1 : νm.val x = emb q := by
              have := congrArg νm.val h; rwa [νm.property] at this
            exact hμx q (hm_eq.symm.trans h1)
        exact hstep_eq.trans hm_eq
      refine ⟨ν₂, hrm.tail hstep_host, hacc₂, ?_, hpres₂⟩
      rw [hrestr₂]
      apply Subtype.ext; apply Equiv.ext; intro r
      change blockingMoveFun (restr νm) p q r = blockingMoveFun _ p q r
      rw [hEqm]
  obtain ⟨μ', hreach', _, hrestr', hpres'⟩ := hlift hreach μ hacc rfl
  have hperf := padPool_perfect_of_isKStable hk hstab
  have hint' : ∀ p, ∃ q, q.2 = !p.2 ∧ μ'.val (emb p) = emb q := by
    intro p
    obtain ⟨q, hqb, hq⟩ := hperf p
    have hq' : (restr μ').val p = q := by rw [hrestr']; exact hq
    by_cases hex : ∃ s, μ'.val (emb p) = emb s
    · obtain ⟨s, hs⟩ := hex
      have hsq : s = q := (hrestr_eq μ' p s hs).symm.trans hq'
      exact ⟨q, hqb, hsq ▸ hs⟩
    · push_neg at hex
      have hpq : p = q := (hrestr_ext μ' p hex).symm.trans hq'
      subst hpq
      cases hp2 : p.2 <;> rw [hp2] at hqb <;> cases hqb
  have hnobp' : ∀ p q, ¬ IsKBlockingPair G rank k μ' (emb p) (emb q) := by
    intro p q hbp
    have hqb : q.2 = !p.2 := hacc_int p q hbp.1
    have hpb : p.2 = !q.2 := by rw [hqb, Bool.not_not]
    obtain ⟨sp, hspb, hsp⟩ := hint' p
    obtain ⟨sq, hsqb, hsq⟩ := hint' q
    apply hstab.2 p q
    refine ⟨(mem_padNeigh_iff hk p q).mpr hqb, ?_, ?_, ?_⟩
    · rw [← hrestr', hrestr_eq μ' p sp hsp]
      intro h; exact hbp.2.1 (by rw [hsp, h])
    · rw [← hrestr', hrestr_eq μ' p sp hsp]
      have h1 := padPoolRank_opp hk p.1 q.1 p.2; rw [← hqb] at h1
      have h2 := hrk_int p.1 q.1 p.2; rw [← hqb] at h2
      have h3 := padPoolRank_opp hk p.1 sp.1 p.2; rw [← hspb] at h3
      have h4 := hrk_int p.1 sp.1 p.2; rw [← hspb] at h4
      have h5 := hbp.2.2.1; rw [hsp, h2, h4] at h5; rw [h1, h3]; exact h5
    · rw [← hrestr', hrestr_eq μ' q sq hsq]
      have h1 := padPoolRank_opp hk q.1 p.1 q.2; rw [← hpb] at h1
      have h2 := hrk_int q.1 p.1 q.2; rw [← hpb] at h2
      have h3 := padPoolRank_opp hk q.1 sq.1 q.2; rw [← hsqb] at h3
      have h4 := hrk_int q.1 sq.1 q.2; rw [← hsqb] at h4
      have h5 := hbp.2.2.2; rw [hsq, h2, h4] at h5; rw [h1, h3]; exact h5
  have hnoext' : ∀ x, (∀ p, x ≠ emb p) → ∀ p, μ'.val x ≠ emb p := by
    intro x hx p hmat
    obtain ⟨q, _, hq⟩ := hint' p
    have h1 := congrArg μ'.val hmat
    rw [μ'.property, hq] at h1
    exact hx q h1
  exact ⟨μ', hreach', hint', hnobp', hpres', hnoext'⟩


/-! ## Section 2: Vertex Set `DegNPV`, Ring Indexing, and Bounded-Degree Preference Lists -/

/-- Real (non-pad) vertices from `Complexity.NPComplete`. -/
abbrev RealV (φ : Formula) := VarV φ ⊕ ClauseV φ

/-- Canonical duplicate-free list of all real vertices. -/
def allRealList (φ : Formula) : List (RealV φ) :=
  (allVars φ).map Sum.inl ++ (allClauses φ).map Sum.inr

theorem allRealList_nodup (φ : Formula) : (allRealList φ).Nodup := by
  unfold allRealList
  rw [List.nodup_append]
  refine ⟨(allVars_nodup φ).map (fun _ _ h => Sum.inl.inj h),
    (allClauses_nodup φ).map (fun _ _ h => Sum.inr.inj h), ?_⟩
  intro x hx y hy hEq
  subst hEq
  rw [List.mem_map] at hx hy
  rcases hx with ⟨_, _, h1⟩; rcases hy with ⟨_, _, h2⟩
  rw [← h1] at h2; cases h2

theorem mem_allRealList (φ : Formula) (r : RealV φ) : r ∈ allRealList φ := by
  unfold allRealList
  cases r with
  | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, mem_allVars φ x, rfl⟩)
  | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y, mem_allClauses φ y, rfl⟩)

/-- Number of real vertices (and cleaners in the ring). -/
abbrev ringLen (φ : Formula) : ℕ := (allRealList φ).length

theorem ringLen_eq_card (φ : Formula) : ringLen φ = Fintype.card (RealV φ) := by
  have hnd := allRealList_nodup φ
  have hmem : ∀ r : RealV φ, r ∈ (allRealList φ).toFinset := fun r =>
    List.mem_toFinset.mpr (mem_allRealList φ r)
  have heq : (allRealList φ).toFinset = Finset.univ := Finset.eq_univ_of_forall hmem
  rw [ringLen, ← List.toFinset_card_of_nodup hnd, heq, Finset.card_univ]

theorem ringLen_eq_zero_or_four_le (φ : Formula) :
    (ringLen φ = 0 ∧ φ.numVars = 0 ∧ φ.clauses = []) ∨ 4 ≤ ringLen φ := by
  by_cases hv : 0 < φ.numVars
  · right
    rw [ringLen_eq_card, Fintype.card_sum]
    have hge : 4 ≤ Fintype.card (VarV φ) := by
      let v₀ : Fin φ.numVars := ⟨0, hv⟩
      have hlen : 2 ≤ varLen φ v₀ := two_le_varLen φ v₀
      rw [Fintype.card_sigma]
      have hmem : v₀ ∈ (Finset.univ : Finset (Fin φ.numVars)) := Finset.mem_univ v₀
      have h1 : Fintype.card (Fin (varLen φ v₀) × Bool) ≤
          ∑ v : Fin φ.numVars, Fintype.card (Fin (varLen φ v) × Bool) :=
        Finset.single_le_sum (f := fun v => Fintype.card (Fin (varLen φ v) × Bool))
          (fun _ _ => Nat.zero_le _) hmem
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1 ⊢
      omega
    omega
  · by_cases hc : φ.clauses = []
    · left
      refine ⟨?_, by omega, hc⟩
      rw [ringLen_eq_card, Fintype.card_sum]
      have h1 : Fintype.card (VarV φ) = 0 := by
        have : IsEmpty (VarV φ) := ⟨fun x => by have := x.1.isLt; omega⟩
        exact Fintype.card_eq_zero
      have hlen0 : φ.clauses.length = 0 := by rw [hc]; rfl
      have h2 : Fintype.card (ClauseV φ) = 0 := by
        have : IsEmpty (ClauseV φ) := ⟨fun x => by have := x.1.isLt; omega⟩
        exact Fintype.card_eq_zero
      omega
    · right
      rw [ringLen_eq_card, Fintype.card_sum]
      have hpos : 0 < φ.clauses.length := List.length_pos_of_ne_nil hc
      have hcl : Fintype.card (ClauseV φ) = φ.clauses.length * 6 := by
        rw [Fintype.card_prod, Fintype.card_fin]
        have : Fintype.card ClauseNode = 6 := by decide
        rw [this]
      omega

/-- Ring index `Fin (ringLen φ)` of a real vertex `r`. -/
def ringOfReal (φ : Formula) (r : RealV φ) : Fin (ringLen φ) :=
  letI : BEq (RealV φ) := instBEqOfDecidableEq
  ⟨(allRealList φ).idxOf r, List.idxOf_lt_length_iff.mpr (mem_allRealList φ r)⟩

/-- Real vertex at ring index `j : Fin (ringLen φ)`. -/
def realOfRing (φ : Formula) (j : Fin (ringLen φ)) : RealV φ :=
  (allRealList φ)[j.val]'j.isLt

theorem realOfRing_ringOfReal (φ : Formula) (r : RealV φ) :
    realOfRing φ (ringOfReal φ r) = r := by
  letI : BEq (RealV φ) := instBEqOfDecidableEq
  unfold realOfRing ringOfReal
  exact @getElem_idxOf_aux (RealV φ) instBEqOfDecidableEq (by infer_instance)
    (allRealList φ) r (List.idxOf_lt_length_iff.mpr (mem_allRealList φ r))

theorem ringOfReal_realOfRing (φ : Formula) (j : Fin (ringLen φ)) :
    ringOfReal φ (realOfRing φ j) = j := by
  letI : BEq (RealV φ) := instBEqOfDecidableEq
  apply Fin.ext
  unfold ringOfReal realOfRing
  exact @idxOf_eq_of_getElem (RealV φ) instBEqOfDecidableEq (by infer_instance)
    (allRealList φ) (allRealList_nodup φ) j.val j.isLt ((allRealList φ)[j.val]'j.isLt) rfl

theorem ringOfReal_inj (φ : Formula) : Function.Injective (ringOfReal φ) :=
  fun r₁ r₂ h => by have := congrArg (realOfRing φ) h; simpa [realOfRing_ringOfReal] using this

theorem realOfRing_inj (φ : Formula) : Function.Injective (realOfRing φ) :=
  fun j₁ j₂ h => by have := congrArg (ringOfReal φ) h; simpa [ringOfReal_realOfRing] using this

/-- Cyclic successor on `Fin (ringLen φ)` (for nonempty ring). -/
def ringNext (φ : Formula) (j : Fin (ringLen φ)) : Fin (ringLen φ) :=
  ⟨(j.val + 1) % ringLen φ, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by have := j.isLt; omega))⟩

/-- Cyclic predecessor on `Fin (ringLen φ)` (for nonempty ring). -/
def ringPrev (φ : Formula) (j : Fin (ringLen φ)) : Fin (ringLen φ) :=
  ⟨(j.val + ringLen φ - 1) % ringLen φ,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by have := j.isLt; omega))⟩

theorem ringPrev_ringNext (φ : Formula) (j : Fin (ringLen φ)) :
    ringPrev φ (ringNext φ j) = j := by
  apply Fin.ext
  have hj := j.isLt
  have h4 : 4 ≤ ringLen φ := by
    rcases ringLen_eq_zero_or_four_le φ with ⟨h0, _, _⟩ | h4
    · omega
    · exact h4
  simp only [ringPrev, ringNext]
  have aux : ∀ (n x : ℕ), 4 ≤ n → x < n → ((x + 1) % n + n - 1) % n = x := by
    intro n x hn hx
    by_cases h : x + 1 = n
    · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hm : (x + 1) % n = x + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have h2 : x + 1 + n - 1 = x + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  exact aux (ringLen φ) j.val h4 hj

theorem ringNext_ringPrev (φ : Formula) (j : Fin (ringLen φ)) :
    ringNext φ (ringPrev φ j) = j := by
  apply Fin.ext
  have hj := j.isLt
  have h4 : 4 ≤ ringLen φ := by
    rcases ringLen_eq_zero_or_four_le φ with ⟨h0, _, _⟩ | h4
    · omega
    · exact h4
  simp only [ringPrev, ringNext]
  have aux : ∀ (n x : ℕ), 4 ≤ n → x < n → ((x + n - 1) % n + 1) % n = x := by
    intro n x hn hx
    by_cases h : x = 0
    · have hm : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h, Nat.zero_add, hm]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have h2 : x + n - 1 = (x - 1) + n := by omega
      have hm : (x - 1) % n = x - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2, Nat.add_mod_right, hm]
      have h3 : x - 1 + 1 = x := by omega
      rw [h3, Nat.mod_eq_of_lt hx]
  exact aux (ringLen φ) j.val h4 hj

theorem ringNext_ne (φ : Formula) (j : Fin (ringLen φ)) : ringNext φ j ≠ j := by
  have hj := j.isLt
  have h4 : 4 ≤ ringLen φ := by
    rcases ringLen_eq_zero_or_four_le φ with ⟨h0, _, _⟩ | h4
    · omega
    · exact h4
  intro heq
  have hv := congrArg Fin.val heq
  simp only [ringNext] at hv
  by_cases h : j.val + 1 = ringLen φ
  · rw [h, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem ringPrev_ne (φ : Formula) (j : Fin (ringLen φ)) : ringPrev φ j ≠ j := by
  intro h
  have h2 := congrArg (ringNext φ) h
  rw [ringNext_ringPrev] at h2
  exact ringNext_ne φ j h2.symm

/-- Non-pad vertices: one 4-vertex chorded-`C₄` cleaner per real vertex, plus all real vertices. -/
abbrev NonPadV (φ : Formula) := (Fin (ringLen φ) × Fin 4) ⊕ RealV φ

/-- Full bounded-degree vertex set: every non-pad vertex owns a private `K_{2k-1, 2k-1}` pool. -/
abbrev DegNPV (φ : Formula) (k : ℕ) := NonPadV φ ⊕ (NonPadV φ × LocalPad k)

abbrev mkNP {φ : Formula} {k : ℕ} (u : NonPadV φ) : DegNPV φ k := Sum.inl u
abbrev mkCln {φ : Formula} {k : ℕ} (j : Fin (ringLen φ)) (i : Fin 4) : DegNPV φ k :=
  Sum.inl (Sum.inl (j, i))
abbrev mkReal {φ : Formula} {k : ℕ} (r : RealV φ) : DegNPV φ k := Sum.inl (Sum.inr r)
abbrev mkPad {φ : Formula} {k : ℕ} (u : NonPadV φ) (p : LocalPad k) : DegNPV φ k :=
  Sum.inr (u, p)

/-- Canonical duplicate-free list of all `4k - 2` pad indices in `LocalPad k`. -/
def localPadList (k : ℕ) : List (LocalPad k) :=
  (List.finRange (2 * k - 1)).map (fun i => (i, false)) ++
  (List.finRange (2 * k - 1)).map (fun i => (i, true))

theorem length_localPadList {k : ℕ} (hk : 1 ≤ k) : (localPadList k).length = 4 * k - 2 := by
  simp [localPadList]; omega

theorem nodup_localPadList (k : ℕ) : (localPadList k).Nodup := by
  unfold localPadList
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).1),
    (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).1), ?_⟩
  intro x hx y hy hEq; subst hEq
  rw [List.mem_map] at hx hy
  rcases hx with ⟨_, _, h1⟩; rcases hy with ⟨_, _, h2⟩
  rw [← h1] at h2; cases h2

/-- Four disjoint spacer blocks of length `k - 1` inside `localPadList k` (total `4k - 4 ≤ 4k - 2`). -/
def pbIdx (k : ℕ) : List (LocalPad k) := (localPadList k).take (k - 1)
def p0Idx (k : ℕ) : List (LocalPad k) := ((localPadList k).drop (k - 1)).take (k - 1)
def p1Idx (k : ℕ) : List (LocalPad k) := ((localPadList k).drop (2 * (k - 1))).take (k - 1)
def p2Idx (k : ℕ) : List (LocalPad k) := ((localPadList k).drop (3 * (k - 1))).take (k - 1)

theorem length_pbIdx {k : ℕ} (hk : 1 ≤ k) : (pbIdx k).length = k - 1 := by
  simp [pbIdx, length_localPadList hk]; omega

theorem length_p0Idx {k : ℕ} (hk : 1 ≤ k) : (p0Idx k).length = k - 1 := by
  simp [p0Idx, length_localPadList hk]; omega

theorem length_p1Idx {k : ℕ} (hk : 1 ≤ k) : (p1Idx k).length = k - 1 := by
  simp [p1Idx, length_localPadList hk]; omega

theorem length_p2Idx {k : ℕ} (hk : 1 ≤ k) : (p2Idx k).length = k - 1 := by
  simp [p2Idx, length_localPadList hk]; omega

theorem pb_p0_p1_p2_eq (k : ℕ) :
    pbIdx k ++ p0Idx k ++ p1Idx k ++ p2Idx k = (localPadList k).take (4 * (k - 1)) := by
  unfold pbIdx p0Idx p1Idx p2Idx
  have h1 : ∀ (l : List (LocalPad k)) (a b : ℕ), l.take a ++ (l.drop a).take b = l.take (a + b) := by
    intro l a b
    have hsplit := List.take_append_drop a (l.take (a + b))
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at hsplit
    have hsub : a + b - a = b := by omega
    rw [hsub] at hsplit
    exact hsplit
  rw [h1 (localPadList k) (k - 1) (k - 1)]
  have ha : (k - 1) + (k - 1) = 2 * (k - 1) := by omega
  rw [ha, h1 (localPadList k) (2 * (k - 1)) (k - 1)]
  have hb : 2 * (k - 1) + (k - 1) = 3 * (k - 1) := by omega
  rw [hb, h1 (localPadList k) (3 * (k - 1)) (k - 1)]
  have hc : 3 * (k - 1) + (k - 1) = 4 * (k - 1) := by omega
  rw [hc]

theorem nodup_pb_p0_p1_p2 (k : ℕ) : (pbIdx k ++ p0Idx k ++ p1Idx k ++ p2Idx k).Nodup := by
  rw [pb_p0_p1_p2_eq]; exact (nodup_localPadList k).take

/-- Pad indices attached to each non-pad vertex `u`. -/
def ownerAttached (φ : Formula) (k : ℕ) : NonPadV φ → List (LocalPad k)
  | Sum.inl (_, 3) => p0Idx k ++ p2Idx k
  | Sum.inl (_, _) => p0Idx k ++ p1Idx k ++ p2Idx k
  | Sum.inr _ => pbIdx k ++ p0Idx k ++ p1Idx k ++ p2Idx k

/-- Embed a block of pad indices into `u`'s private pad pool. -/
def priv {φ : Formula} {k : ℕ} (u : NonPadV φ) (ls : List (LocalPad k)) : List (DegNPV φ k) :=
  ls.map (mkPad u)

/-- Clause-portal list for a variable vertex `x : VarV φ` inside `DegNPV φ k`. -/
def degOccW (φ : Formula) (k : ℕ) (x : VarV φ) : List (DegNPV φ k) :=
  match occOf φ x with
  | none => []
  | some (c, j) => [mkReal (Sum.inr (c, .w j))]

/-- Real-core preference block of `r : RealV φ`, matching `Complexity.NPComplete.basePref`
with `u = Sum.inr r`'s private `p0Idx` and `p1Idx` spacers. -/
def realCoreDeg (φ : Formula) (k : ℕ) (r : RealV φ) : List (DegNPV φ k) :=
  let u : NonPadV φ := Sum.inr r
  match r with
  | Sum.inl ⟨v, i, true⟩ =>
      [mkReal (Sum.inl ⟨v, i, false⟩)] ++ priv u (p0Idx k) ++
      degOccW φ k ⟨v, i, true⟩ ++ priv u (p1Idx k) ++
      [mkReal (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩)]
  | Sum.inl ⟨v, i, false⟩ =>
      [mkReal (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩)] ++ priv u (p0Idx k) ++
      degOccW φ k ⟨v, i, false⟩ ++ priv u (p1Idx k) ++
      [mkReal (Sum.inl ⟨v, i, true⟩)]
  | Sum.inr (c, .w j) =>
      [mkReal (Sum.inr (c, .w (j + 1))), mkReal (Sum.inr (c, .w (j + 2)))] ++
      priv u (p0Idx k) ++ [mkReal (Sum.inl (portOf φ c j))] ++ priv u (p1Idx k) ++
      [mkReal (Sum.inr (c, .d))]
  | Sum.inr (c, .d) =>
      [mkReal (Sum.inr (c, .w 0)), mkReal (Sum.inr (c, .w 1)), mkReal (Sum.inr (c, .w 2))] ++
      priv u (p0Idx k) ++ [mkReal (Sum.inr (c, .b))] ++ priv u (p1Idx k) ++
      [mkReal (Sum.inr (c, .c))]
  | Sum.inr (c, .b) =>
      [mkReal (Sum.inr (c, .c))] ++ priv u (p0Idx k) ++ [mkReal (Sum.inr (c, .d))] ++ priv u (p1Idx k)
  | Sum.inr (c, .c) =>
      [mkReal (Sum.inr (c, .d))] ++ priv u (p0Idx k) ++ [mkReal (Sum.inr (c, .b))] ++ priv u (p1Idx k)

/-- Bounded-degree preference lists for every vertex of `DegNPV φ k` (`Δ ≤ 4k + 3`). -/
def degNPPref (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : DegNPV φ k → List (DegNPV φ k)
  | Sum.inr (u, p) =>
      (padNeigh k hk p).map (mkPad u) ++
      (if p ∈ ownerAttached φ k u then [mkNP u] else [])
  | Sum.inl (Sum.inl (j, i)) =>
      let u : NonPadV φ := Sum.inl (j, i)
      match i with
      | 0 => [mkCln j 1, mkCln j 2] ++ priv u (p0Idx k) ++ [mkCln j 3] ++ priv u (p1Idx k) ++
             [mkReal (realOfRing φ j), mkCln (ringNext φ j) 1] ++ priv u (p2Idx k)
      | 1 => [mkCln j 2] ++ priv u (p0Idx k) ++
             [mkReal (realOfRing φ j), mkCln (ringPrev φ j) 0] ++ priv u (p1Idx k) ++
             [mkCln j 0] ++ priv u (p2Idx k)
      | 2 => [mkCln j 3] ++ priv u (p0Idx k) ++ [mkCln j 0] ++ priv u (p1Idx k) ++
             [mkCln j 1] ++ priv u (p2Idx k)
      | 3 => [mkCln j 0] ++ priv u (p0Idx k) ++ [mkCln j 2] ++ priv u (p2Idx k)
  | Sum.inl (Sum.inr r) =>
      let u : NonPadV φ := Sum.inr r
      let j := ringOfReal φ r
      [mkCln j 0] ++ priv u (pbIdx k) ++ realCoreDeg φ k r ++ [mkCln j 1] ++ priv u (p2Idx k)

/-- Exact vertex count of `DegNPV φ k` (polynomial in `|φ|` and `k`). -/
theorem card_DegNPV_eq (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DegNPV φ k) =
      (4 * k - 1) * 5 * (Fintype.card (VarV φ) + Fintype.card (ClauseV φ)) := by
  have hpad : Fintype.card (LocalPad k) = 4 * k - 2 := by
    simp [LocalPad, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have hnp : Fintype.card (NonPadV φ) = 5 * (Fintype.card (VarV φ) + Fintype.card (ClauseV φ)) := by
    simp only [NonPadV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ringLen_eq_card, RealV]
    omega
  have hsum : Fintype.card (DegNPV φ k) =
      Fintype.card (NonPadV φ) + Fintype.card (NonPadV φ) * Fintype.card (LocalPad k) := by
    simp [DegNPV, Fintype.card_sum, Fintype.card_prod]
  rw [hsum, hpad, hnp]
  have aux : ∀ (R m : ℕ), 1 ≤ m → 5 * R + 5 * R * (4 * m - 2) = (4 * m - 1) * 5 * R := by
    intro R m hm
    have h1 : 5 * R + 5 * R * (4 * m - 2) = 5 * R * (1 + (4 * m - 2)) := by
      rw [Nat.mul_add, Nat.mul_one]
    have h2 : 1 + (4 * m - 2) = 4 * m - 1 := by omega
    rw [h1, h2, Nat.mul_comm (5 * R) (4 * m - 1), Nat.mul_assoc]
  exact aux _ k hk

/-- Every pad vertex has degree at most `2 * k`. -/
theorem degNPPref_pad_length_le (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadV φ) (p : LocalPad k) :
    (degNPPref φ hk (mkPad u p)).length ≤ 2 * k := by
  simp only [degNPPref, List.length_append, List.length_map, length_padNeigh hk]
  split_ifs
  · simp only [List.length_singleton]; omega
  · simp only [List.length_nil]; omega

/-- Every vertex of `DegNPV φ k` has degree at most `4 * k + 3` (`Δ ≤ 11` at `k = 2`). -/
theorem degNPPref_length_le (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : DegNPV φ k) :
    (degNPPref φ hk x).length ≤ 4 * k + 3 := by
  rcases x with (⟨j, i⟩ | r) | ⟨u, p⟩
  · fin_cases i <;>
      simp only [degNPPref, priv, List.length_append, List.length_cons, List.length_nil,
        List.length_map, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk] <;> omega
  · have hocc : ∀ x : VarV φ, (degOccW φ k x).length ≤ 1 := fun x => by
      unfold degOccW; cases occOf φ x <;> simp
    rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
    · cases b
      · simp only [degNPPref, realCoreDeg, priv, List.length_append, List.length_cons,
          List.length_nil, List.length_map, length_pbIdx hk, length_p0Idx hk,
          length_p1Idx hk, length_p2Idx hk]
        have := hocc ⟨v, i, false⟩; omega
      · simp only [degNPPref, realCoreDeg, priv, List.length_append, List.length_cons,
          List.length_nil, List.length_map, length_pbIdx hk, length_p0Idx hk,
          length_p1Idx hk, length_p2Idx hk]
        have := hocc ⟨v, i, true⟩; omega
    · cases nd <;>
        (simp only [degNPPref, realCoreDeg, priv, List.length_append, List.length_cons,
          List.length_nil, List.length_map, length_pbIdx hk, length_p0Idx hk,
          length_p1Idx hk, length_p2Idx hk]; omega)
  · change (degNPPref φ hk (mkPad u p)).length ≤ 4 * k + 3
    have := degNPPref_pad_length_le φ hk u p; omega


/-! ### Section 2b: Well-Formedness (`Nodup`, Irreflexive, Symmetric) and Graph Profile -/

private theorem nodup_priv {φ : Formula} {k : ℕ} (u : NonPadV φ) {ls : List (LocalPad k)}
    (h : ls.Nodup) : (priv u ls).Nodup :=
  h.map (fun _ _ heq => (Prod.mk.inj (Sum.inr.inj heq)).2)

private theorem mem_priv_iff {φ : Formula} {k : ℕ} {u : NonPadV φ} {ls : List (LocalPad k)}
    {x : DegNPV φ k} : x ∈ priv u ls ↔ ∃ p ∈ ls, x = mkPad u p := by
  simp only [priv, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩

private theorem nodup_p0_p1_p2 (k : ℕ) : (p0Idx k ++ p1Idx k ++ p2Idx k).Nodup := by
  have h := nodup_pb_p0_p1_p2 k
  rw [List.append_assoc, List.append_assoc] at h
  have h2 := (List.nodup_append.mp h).2.1
  rwa [List.append_assoc]

private theorem nodup_p0_p2 (k : ℕ) : (p0Idx k ++ p2Idx k).Nodup := by
  have h := nodup_p0_p1_p2 k
  rw [List.append_assoc] at h
  obtain ⟨hp0, hp12, hdisj⟩ := List.nodup_append.mp h
  rw [List.nodup_append]
  refine ⟨hp0, (List.nodup_append.mp hp12).2.1, fun a ha b hb => hdisj a ha b (List.mem_append_right _ hb)⟩

/-- Helper: inserting a `Nodup` list of `mkPad u _` blocks into a `Nodup` list of non-pads stays `Nodup`. -/
private theorem nodup_interleave_nonpad_pad {φ : Formula} {k : ℕ}
    {l : List (DegNPV φ k)}
    (hnp : (l.filter (fun x => match x with | Sum.inl _ => true | Sum.inr _ => false)).Nodup)
    (hp : (l.filter (fun x => match x with | Sum.inl _ => false | Sum.inr _ => true)).Nodup) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    cases x with
    | inl u =>
      simp only [List.filter_cons, ↓reduceIte, Bool.false_eq_true] at hnp hp
      rw [List.nodup_cons] at hnp ⊢
      refine ⟨fun hmem => hnp.1 (List.mem_filter.mpr ⟨hmem, rfl⟩), ih hnp.2 hp⟩
    | inr p =>
      simp only [List.filter_cons, ↓reduceIte, Bool.false_eq_true] at hnp hp
      rw [List.nodup_cons] at hp ⊢
      refine ⟨fun hmem => hp.1 (List.mem_filter.mpr ⟨hmem, rfl⟩), ih hnp hp.2⟩

private theorem filter_nonpad_priv {φ : Formula} {k : ℕ} (u : NonPadV φ) (ls : List (LocalPad k)) :
    (priv u ls).filter (fun x => match x with | Sum.inl _ => true | Sum.inr _ => false) = [] := by
  induction ls with
  | nil => rfl
  | cons p ps _ => simp [priv]

private theorem filter_pad_priv {φ : Formula} {k : ℕ} (u : NonPadV φ) (ls : List (LocalPad k)) :
    (priv u ls).filter (fun x => match x with | Sum.inl _ => false | Sum.inr _ => true) = priv u ls := by
  induction ls with
  | nil => rfl
  | cons p ps _ => simp [priv]

theorem degNPPref_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : DegNPV φ k) :
    (degNPPref φ hk x).Nodup := by
  rcases x with (⟨j, i⟩ | r) | ⟨u, p⟩
  · fin_cases i
    · apply nodup_interleave_nonpad_pad
      · simp only [degNPPref, List.filter_append, filter_nonpad_priv, List.filter_cons, List.filter_nil,
          List.append_nil, List.nil_append, List.cons_append, ↓reduceIte,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨by simp, by simp, by simp, fun h => ringNext_ne φ j (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).1.symm⟩,
          ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp⟩, by simp⟩
      · simp only [degNPPref, List.filter_append, filter_pad_priv, List.filter_cons, List.filter_nil,
          List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
        have h := nodup_priv (φ := φ) (Sum.inl (j, 0)) (nodup_p0_p1_p2 k)
        simpa [priv, List.map_append, List.append_assoc] using h
    · apply nodup_interleave_nonpad_pad
      · simp only [degNPPref, List.filter_append, filter_nonpad_priv, List.filter_cons, List.filter_nil,
          List.append_nil, List.nil_append, List.cons_append, ↓reduceIte,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨by simp, by simp, by simp⟩, ⟨by simp, by simp⟩,
          ⟨fun h => ringPrev_ne φ j (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).1, by simp⟩⟩
      · simp only [degNPPref, List.filter_append, filter_pad_priv, List.filter_cons, List.filter_nil,
          List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
        have h := nodup_priv (φ := φ) (Sum.inl (j, 1)) (nodup_p0_p1_p2 k)
        simpa [priv, List.map_append, List.append_assoc] using h
    · apply nodup_interleave_nonpad_pad
      · simp only [degNPPref, List.filter_append, filter_nonpad_priv, List.filter_cons, List.filter_nil,
          List.append_nil, List.nil_append, List.cons_append, ↓reduceIte,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        simp
      · simp only [degNPPref, List.filter_append, filter_pad_priv, List.filter_cons, List.filter_nil,
          List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
        have h := nodup_priv (φ := φ) (Sum.inl (j, 2)) (nodup_p0_p1_p2 k)
        simpa [priv, List.map_append, List.append_assoc] using h
    · apply nodup_interleave_nonpad_pad
      · simp only [degNPPref, List.filter_append, filter_nonpad_priv, List.filter_cons, List.filter_nil,
          List.append_nil, List.nil_append, List.cons_append, ↓reduceIte,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
        simp
      · simp only [degNPPref, List.filter_append, filter_pad_priv, List.filter_cons, List.filter_nil,
          List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
        have h := nodup_priv (φ := φ) (Sum.inl (j, 3)) (nodup_p0_p2 k)
        simpa [priv, List.map_append] using h
  · apply nodup_interleave_nonpad_pad
    · rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
      · cases b
        · simp only [degNPPref, realCoreDeg, List.filter_append, filter_nonpad_priv, List.filter_cons,
            List.filter_nil, List.append_nil, ↓reduceIte]
          cases hocc : occOf φ ⟨v, i, false⟩ with
          | none =>
            simp only [degOccW, hocc, List.filter_nil, List.append_nil, List.cons_append, List.nil_append,
              List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            refine ⟨⟨by simp, by simp, by simp⟩, ⟨?_, by simp⟩, by simp⟩
            intro h
            exact cycNext_ne (two_le_varLen φ v) i
              (Fin.ext (congrArg (fun x : VarV φ => x.2.1.val) (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))))
          | some cj =>
            simp only [degOccW, hocc, List.filter_cons, List.filter_nil, List.cons_append,
              List.nil_append, ↓reduceIte, List.nodup_cons, List.mem_cons, List.not_mem_nil,
              or_false, not_or, List.nodup_nil, and_true]
            refine ⟨⟨by simp, by simp, by simp, by simp⟩, ⟨by simp, ?_, by simp⟩, ⟨by simp, by simp⟩, by simp⟩
            intro h
            exact cycNext_ne (two_le_varLen φ v) i
              (Fin.ext (congrArg (fun x : VarV φ => x.2.1.val) (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))))
        · simp only [degNPPref, realCoreDeg, List.filter_append, filter_nonpad_priv, List.filter_cons,
            List.filter_nil, List.append_nil, ↓reduceIte]
          cases hocc : occOf φ ⟨v, i, true⟩ with
          | none =>
            simp only [degOccW, hocc, List.filter_nil, List.append_nil, List.cons_append, List.nil_append,
              List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            refine ⟨⟨by simp, by simp, by simp⟩, ⟨?_, by simp⟩, by simp⟩
            intro h
            have h1 : (⟨v, i, false⟩ : VarV φ) = ⟨v, cycPrev (two_le_varLen φ v) i, false⟩ :=
              Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))
            have h2 : i.val = (cycPrev (two_le_varLen φ v) i).val :=
              congrArg (fun x : VarV φ => x.2.1.val) h1
            exact cycPrev_ne (two_le_varLen φ v) i (Fin.ext h2.symm)
          | some cj =>
            simp only [degOccW, hocc, List.filter_cons, List.filter_nil, List.cons_append,
              List.nil_append, ↓reduceIte, List.nodup_cons, List.mem_cons, List.not_mem_nil,
              or_false, not_or, List.nodup_nil, and_true]
            refine ⟨⟨by simp, by simp, by simp, by simp⟩, ⟨by simp, ?_, by simp⟩, ⟨by simp, by simp⟩, by simp⟩
            intro h
            have h1 : (⟨v, i, false⟩ : VarV φ) = ⟨v, cycPrev (two_le_varLen φ v) i, false⟩ :=
              Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))
            have h2 : i.val = (cycPrev (two_le_varLen φ v) i).val :=
              congrArg (fun x : VarV φ => x.2.1.val) h1
            exact cycPrev_ne (two_le_varLen φ v) i (Fin.ext h2.symm)
      · cases nd with
        | w j =>
          fin_cases j <;>
            simp [degNPPref, realCoreDeg, filter_nonpad_priv]
        | d => simp [degNPPref, realCoreDeg, filter_nonpad_priv]
        | b => simp [degNPPref, realCoreDeg, filter_nonpad_priv]
        | c => simp [degNPPref, realCoreDeg, filter_nonpad_priv]
    · have hp_all := nodup_priv (φ := φ) (Sum.inr r) (nodup_pb_p0_p1_p2 k)
      have hfilt : ∀ x : VarV φ,
          (degOccW φ k x).filter (fun z => match z with | Sum.inl _ => false | Sum.inr _ => true) = [] := by
        intro x; unfold degOccW; cases occOf φ x <;> rfl
      rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
      · cases b <;>
          (simp only [degNPPref, realCoreDeg, List.filter_append, filter_pad_priv, hfilt,
            List.filter_cons, List.filter_nil, List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte];
           simpa [priv, List.map_append, List.append_assoc] using hp_all)
      · cases nd <;>
          (simp only [degNPPref, realCoreDeg, List.filter_append, filter_pad_priv,
            List.filter_cons, List.filter_nil, List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte];
           simpa [priv, List.map_append, List.append_assoc] using hp_all)
  · simp only [degNPPref]
    split_ifs
    · rw [List.nodup_append]
      refine ⟨(nodup_padNeigh hk p).map (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2),
        List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
      subst hEq
      rw [List.mem_map] at hx; rw [List.mem_singleton] at hy
      rcases hx with ⟨_, _, h1⟩; rw [hy] at h1; cases h1
    · rw [List.append_nil]
      exact (nodup_padNeigh hk p).map (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)

theorem degNPPref_irrefl (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : DegNPV φ k) :
    x ∉ degNPPref φ hk x := by
  rcases x with (⟨j, i⟩ | r) | ⟨u, p⟩
  · fin_cases i
    · simp only [degNPPref, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      intro h
      rcases h with (((((h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩
      all_goals try cases h
      all_goals exact ringNext_ne φ j (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).1.symm
    · simp only [degNPPref, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      intro h
      rcases h with (((((h | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      all_goals try cases h
      all_goals exact ringPrev_ne φ j (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).1.symm
    · simp only [degNPPref, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      intro h
      rcases h with (((((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) <;> cases h
    · simp only [degNPPref, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      intro h
      rcases h with (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) <;> cases h
  · rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
    · cases b <;>
        (simp only [degNPPref, realCoreDeg, mem_priv_iff, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false];
         intro h;
         rcases h with ((((h | ⟨_, _, h⟩) | ((((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h)) | h) | ⟨_, _, h⟩);
         all_goals try cases h;
         all_goals try (have := congrArg (fun z : VarV φ => z.2.2) (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))); simp at this);
         all_goals try (unfold degOccW at h; cases hocc : occOf φ _ <;> rw [hocc] at h <;> simp at h))
    · cases nd with
      | w j => fin_cases j <;> simp [degNPPref, realCoreDeg, mem_priv_iff]
      | d => simp [degNPPref, realCoreDeg, mem_priv_iff]
      | b => simp [degNPPref, realCoreDeg, mem_priv_iff]
      | c => simp [degNPPref, realCoreDeg, mem_priv_iff]
  · simp only [degNPPref, List.mem_append, List.mem_map]
    intro h
    rcases h with ⟨q, hq, heq⟩ | h
    · have hqp : q = p := (Prod.mk.inj (Sum.inr.inj heq)).2
      subst hqp; exact not_mem_padNeigh_self hk q hq
    · split_ifs at h <;> simp at h
theorem degNPPref_symm (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {x y : DegNPV φ k}
    (h : y ∈ degNPPref φ hk x) : x ∈ degNPPref φ hk y := by
  -- Helper for real-to-pad and cleaner-to-pad symmetry
  have hpad_mem : ∀ (u : NonPadV φ) (p : LocalPad k),
      mkPad (φ := φ) u p ∈ degNPPref φ hk (mkNP u) ↔ p ∈ ownerAttached φ k u := by
    intro u p
    rcases u with ⟨j, i⟩ | r
    · fin_cases i <;>
        simp [degNPPref, ownerAttached, mem_priv_iff]
    · have hocc_np : ∀ x : VarV φ, mkPad (φ := φ) (Sum.inr r) p ∉ degOccW φ k x := fun x => by
        unfold degOccW; cases occOf φ x <;> simp
      rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
      · cases b <;> simp [degNPPref, realCoreDeg, ownerAttached, mem_priv_iff, hocc_np]
      · cases nd <;> simp [degNPPref, realCoreDeg, ownerAttached, mem_priv_iff]
  rcases x with (⟨j, i⟩ | r) | ⟨u, p⟩
  · -- x is cleaner (j, i)
    fin_cases i
    · simp only [degNPPref, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((((rfl | rfl) | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩) | (rfl | rfl)) | ⟨p, hp, rfl⟩
      · simp [degNPPref]
      · simp [degNPPref]
      · simp [degNPPref, ownerAttached, hp]
      · simp [degNPPref]
      · simp [degNPPref, ownerAttached, hp]
      · simp [degNPPref, ringOfReal_realOfRing]
      · simp [degNPPref, ringPrev_ringNext]
      · simp [degNPPref, ownerAttached, hp]
    · simp only [degNPPref, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((((rfl | ⟨p, hp, rfl⟩) | (rfl | rfl)) | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩)
      · simp [degNPPref]
      · simp [degNPPref, ownerAttached, hp]
      · simp [degNPPref, ringOfReal_realOfRing]
      · simp [degNPPref, ringNext_ringPrev]
      · simp [degNPPref, ownerAttached, hp]
      · simp [degNPPref]
      · simp [degNPPref, ownerAttached, hp]
    · simp only [degNPPref, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((((rfl | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩)
      · simp [degNPPref]
      · simp [degNPPref, ownerAttached, hp]
      · simp [degNPPref]
      · simp [degNPPref, ownerAttached, hp]
      · simp [degNPPref]
      · simp [degNPPref, ownerAttached, hp]
    · simp only [degNPPref, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((rfl | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩)
      · simp [degNPPref]
      · simp [degNPPref, ownerAttached, hp]
      · simp [degNPPref]
      · simp [degNPPref, ownerAttached, hp]
  · -- x is real vertex r
    simp only [degNPPref, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((rfl | ⟨p, hp, rfl⟩) | hcore) | rfl) | ⟨p, hp, rfl⟩
    · simp [degNPPref, realOfRing_ringOfReal]
    · simp [degNPPref, ownerAttached, hp]
    · rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
      · cases b
        · simp only [realCoreDeg, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcore
          rcases hcore with (((rfl | ⟨p, hp, rfl⟩) | hocc) | ⟨p, hp, rfl⟩) | rfl
          · simp [degNPPref, realCoreDeg, cycPrev_cycNext]
          · simp [degNPPref, ownerAttached, hp]
          · unfold degOccW at hocc
            cases ho : occOf φ ⟨v, i, false⟩ with
            | none => rw [ho] at hocc; simp at hocc
            | some cj =>
              rw [ho] at hocc; simp at hocc; subst hocc
              have hp := portOf_of_occOf_eq_some φ ho
              simp [degNPPref, realCoreDeg, hp]
          · simp [degNPPref, ownerAttached, hp]
          · simp [degNPPref, realCoreDeg]
        · simp only [realCoreDeg, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcore
          rcases hcore with (((rfl | ⟨p, hp, rfl⟩) | hocc) | ⟨p, hp, rfl⟩) | rfl
          · simp [degNPPref, realCoreDeg]
          · simp [degNPPref, ownerAttached, hp]
          · unfold degOccW at hocc
            cases ho : occOf φ ⟨v, i, true⟩ with
            | none => rw [ho] at hocc; simp at hocc
            | some cj =>
              rw [ho] at hocc; simp at hocc; subst hocc
              have hp := portOf_of_occOf_eq_some φ ho
              simp [degNPPref, realCoreDeg, hp]
          · simp [degNPPref, ownerAttached, hp]
          · simp [degNPPref, realCoreDeg, cycNext_cycPrev]
      · cases nd with
        | w j =>
          simp only [realCoreDeg, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcore
          rcases hcore with ((((rfl | rfl) | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩) | rfl
          · fin_cases j <;> simp [degNPPref, realCoreDeg]
          · fin_cases j <;> simp [degNPPref, realCoreDeg]
          · simp [degNPPref, ownerAttached, hp]
          · have ho := occOf_portOf φ c j
            rcases hp_eq : portOf φ c j with ⟨v, i, b⟩
            rw [hp_eq] at ho
            cases b <;> simp [degNPPref, realCoreDeg, degOccW, ho]
          · simp [degNPPref, ownerAttached, hp]
          · fin_cases j <;> simp [degNPPref, realCoreDeg]
        | d =>
          simp only [realCoreDeg, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcore
          rcases hcore with (((((rfl | rfl | rfl) | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩) | rfl)
          · simp [degNPPref, realCoreDeg]
          · simp [degNPPref, realCoreDeg]
          · simp [degNPPref, realCoreDeg]
          · simp [degNPPref, ownerAttached, hp]
          · simp [degNPPref, realCoreDeg]
          · simp [degNPPref, ownerAttached, hp]
          · simp [degNPPref, realCoreDeg]
        | b =>
          simp only [realCoreDeg, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcore
          rcases hcore with (((rfl | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩)
          · simp [degNPPref, realCoreDeg]
          · simp [degNPPref, ownerAttached, hp]
          · simp [degNPPref, realCoreDeg]
          · simp [degNPPref, ownerAttached, hp]
        | c =>
          simp only [realCoreDeg, mem_priv_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcore
          rcases hcore with (((rfl | ⟨p, hp, rfl⟩) | rfl) | ⟨p, hp, rfl⟩)
          · simp [degNPPref, realCoreDeg]
          · simp [degNPPref, ownerAttached, hp]
          · simp [degNPPref, realCoreDeg]
          · simp [degNPPref, ownerAttached, hp]
    · simp [degNPPref, realOfRing_ringOfReal]
    · simp [degNPPref, ownerAttached, hp]
  · -- x is pad (u, p)
    simp only [degNPPref, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | h
    · simp only [degNPPref, List.mem_append, List.mem_map]
      exact Or.inl ⟨p, padNeigh_symm hk hq, rfl⟩
    · split_ifs at h with hatt
      · simp only [List.mem_singleton] at h; subst h
        exact (hpad_mem u p).mpr hatt
      · simp at h

instance instDecidableEqVarV (φ : Formula) : DecidableEq (VarV φ) := Sigma.instDecidableEqSigma
instance instDecidableEqRealV (φ : Formula) : DecidableEq (RealV φ) := instDecidableEqSum
instance instDecidableEqNonPadV (φ : Formula) : DecidableEq (NonPadV φ) := instDecidableEqSum
instance instDecidableEqDegNPV (φ : Formula) (k : ℕ) : DecidableEq (DegNPV φ k) := instDecidableEqSum

/-- Bounded-degree acceptability graph (`Δ ≤ 4k + 3`). -/
abbrev degNPGraph (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (DegNPV φ k) :=
  listGraph (degNPPref φ hk) (degNPPref_irrefl φ hk) (fun _ _ => degNPPref_symm φ hk)

instance instDecidableRelDegNPGraph (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    DecidableRel (degNPGraph φ hk).Adj :=
  listGraphDecidable (degNPPref φ hk) (degNPPref_irrefl φ hk) (fun _ _ => degNPPref_symm φ hk)

/-- Bounded-degree strict graph profile (`Δ ≤ 4k + 3`). -/
def degNPProfile (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (degNPGraph φ hk) :=
  listProfile (degNPPref φ hk) (degNPPref_nodup φ hk) (degNPPref_irrefl φ hk)
    (fun _ _ => degNPPref_symm φ hk)

/-- Every vertex in `degNPGraph φ hk` has graph degree at most `4 * k + 3`. -/
theorem degNPGraph_degree_le (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : DegNPV φ k) :
    ((degNPGraph φ hk).neighborFinset x).card ≤ 4 * k + 3 := by
  classical
  have hsub : (degNPGraph φ hk).neighborFinset x ⊆ (degNPPref φ hk x).toFinset := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact List.mem_toFinset.mpr hy
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (List.toFinset_card_le _) (degNPPref_length_le φ hk x))


/-! ### Section 2c: Exact Rank Formulas for Pads, Cleaners, and Real Vertices -/

private theorem degNPRank_eq {φ : Formula} {k : ℕ} (hk : 1 ≤ k) (x y : DegNPV φ k) :
    (degNPProfile φ hk).rank x y = listRank (degNPPref φ hk) x y := rfl

private theorem degNPRank_self {φ : Formula} {k : ℕ} (hk : 1 ≤ k) (x : DegNPV φ k) :
    (degNPProfile φ hk).rank x x = (degNPPref φ hk x).length + 1 :=
  listRank_self (degNPPref φ hk) x

private theorem degNPRank_of_mem {φ : Formula} {k : ℕ} (hk : 1 ≤ k) {x y : DegNPV φ k}
    (h : y ∈ degNPPref φ hk x) :
    (degNPProfile φ hk).rank x y =
      @List.idxOf (DegNPV φ k) instBEqOfDecidableEq y (degNPPref φ hk x) + 1 :=
  listRank_of_mem (degNPPref φ hk) (degNPPref_irrefl φ hk) h

private theorem idxOf_append_left_aux {α : Type*} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} {a : α} (h : a ∈ l₁) : (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  match l₁ with
  | [] => exact absurd h List.not_mem_nil
  | x :: xs =>
    rw [List.cons_append, List.idxOf_cons, List.idxOf_cons]
    cases hxa : (x == a)
    · simp only [cond_false]
      have hm : a ∈ xs := (List.mem_cons.mp h).resolve_left (fun heq => by
        rw [heq, beq_self_eq_true] at hxa; cases hxa)
      exact congrArg (· + 1) (idxOf_append_left_aux hm)
    · rfl

private theorem idxOf_append_right_aux {α : Type*} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} {a : α} (h : a ∉ l₁) : (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have hne : x ≠ a := fun heq => h (heq ▸ List.mem_cons_self)
    have hbeq : (x == a) = false := beq_false_of_ne hne
    have hnot : a ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
    simp only [List.cons_append, List.idxOf_cons, hbeq, cond_false, List.length_cons, ih hnot]
    omega

private theorem idxOf_eq_of_split {α : Type*} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} {a : α} (hnot : a ∉ l₁) :
    (l₁ ++ a :: l₂).idxOf a = l₁.length := by
  rw [idxOf_append_right_aux hnot, List.idxOf_cons_self, Nat.add_zero]

private theorem degNPRank_of_split {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {x y : DegNPV φ k} {l₁ l₂ : List (DegNPV φ k)}
    (heq : degNPPref φ hk x = l₁ ++ y :: l₂) :
    (degNPProfile φ hk).rank x y = l₁.length + 1 := by
  have hmem : y ∈ degNPPref φ hk x := by rw [heq]; simp
  have hnd : (l₁ ++ y :: l₂).Nodup := heq ▸ degNPPref_nodup φ hk x
  have hnot : y ∉ l₁ := by
    rw [List.nodup_append] at hnd
    intro hm
    exact hnd.2.2 y hm y List.mem_cons_self rfl
  rw [degNPRank_of_mem hk hmem, heq]
  have hidx := @idxOf_eq_of_split (DegNPV φ k) instBEqOfDecidableEq (by infer_instance) l₁ l₂ y hnot
  rw [hidx]

-- Pad rank lemmas
theorem degNPAdj_pad_opp (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadV φ) (i j : Fin (2 * k - 1)) (b : Bool) :
    (degNPGraph φ hk).Adj (mkPad u (i, b)) (mkPad u (j, !b)) := by
  change mkPad u (j, !b) ∈ degNPPref φ hk (mkPad u (i, b))
  simp only [degNPPref, List.mem_append, List.mem_map]
  exact Or.inl ⟨(j, !b), (mem_padNeigh_iff hk _ _).mpr rfl, rfl⟩

theorem degNPAdj_pad_iff (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadV φ) (p : LocalPad k) (x : DegNPV φ k) :
    (degNPGraph φ hk).Adj (mkPad u p) x ↔
      (∃ q : LocalPad k, q.2 = !p.2 ∧ x = mkPad u q) ∨
      (p ∈ ownerAttached φ k u ∧ x = mkNP u) := by
  change x ∈ degNPPref φ hk (mkPad u p) ↔ _
  simp only [degNPPref, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q, hq, rfl⟩ | h)
    · exact Or.inl ⟨q, (mem_padNeigh_iff hk p q).mp hq, rfl⟩
    · split_ifs at h with hatt
      · simp only [List.mem_singleton] at h; exact Or.inr ⟨hatt, h⟩
      · simp at h
  · rintro (⟨q, hqb, rfl⟩ | ⟨hatt, rfl⟩)
    · exact Or.inl ⟨q, (mem_padNeigh_iff hk p q).mpr hqb, rfl⟩
    · right; simp [hatt]

theorem degNPRank_pad_opp (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadV φ) (i j : Fin (2 * k - 1)) (b : Bool) :
    (degNPProfile φ hk).rank (mkPad u (i, b)) (mkPad u (j, !b)) = padPos k hk i j + 1 := by
  have hmem : mkPad (φ := φ) u (j, !b) ∈ degNPPref φ hk (mkPad u (i, b)) :=
    degNPAdj_pad_opp φ hk u i j b
  rw [degNPRank_of_mem hk hmem]
  have hlt : padPos k hk i j < ((padNeigh k hk (i, b)).map (mkPad u)).length := by
    rw [List.length_map, length_padNeigh hk]; exact padPos_lt hk i j
  have hmemL : mkPad (φ := φ) u (j, !b) ∈ (padNeigh k hk (i, b)).map (mkPad u) :=
    List.mem_map.mpr ⟨(j, !b), (mem_padNeigh_iff hk _ _).mpr rfl, rfl⟩
  have hidxL := @idxOf_append_left_aux (DegNPV φ k) instBEqOfDecidableEq (by infer_instance)
    ((padNeigh k hk (i, b)).map (mkPad u))
    (if (i, b) ∈ ownerAttached φ k u then [mkNP u] else [])
    (mkPad u (j, !b)) hmemL
  change @List.idxOf (DegNPV φ k) instBEqOfDecidableEq (mkPad u (j, !b))
      ((padNeigh k hk (i, b)).map (mkPad u) ++ _) + 1 = _
  rw [hidxL]
  have hnd : ((padNeigh k hk (i, b)).map (mkPad u)).Nodup :=
    (nodup_padNeigh hk (i, b)).map (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)
  have hget : ((padNeigh k hk (i, b)).map (mkPad u))[padPos k hk i j]'hlt = mkPad u (j, !b) := by
    rw [List.getElem_map]
    apply congrArg (mkPad u)
    simp only [padNeigh, List.getElem_map, List.getElem_range]
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only
    have hi := i.isLt; have hj := j.isLt
    by_cases h : i.val ≤ j.val
    · rw [padPos_eq_of_le hk h]
      have h1 : i.val + (j.val - i.val) = j.val := by omega
      rw [h1, Nat.mod_eq_of_lt hj]
    · rw [padPos_eq_of_lt hk (by omega)]
      have h1 : i.val + (j.val + (2 * k - 1) - i.val) = j.val + (2 * k - 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hidx := @idxOf_eq_of_getElem (DegNPV φ k) instBEqOfDecidableEq (by infer_instance)
    ((padNeigh k hk (i, b)).map (mkPad u)) hnd (padPos k hk i j) hlt (mkPad u (j, !b)) hget
  rw [hidx]

theorem degNPRank_pad_self_ge (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadV φ) (p : LocalPad k) :
    2 * k ≤ (degNPProfile φ hk).rank (mkPad u p) (mkPad u p) := by
  rw [degNPRank_self hk]
  simp only [degNPPref, List.length_append, List.length_map, length_padNeigh hk]
  omega

theorem degNPRank_pad_owner (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadV φ) (p : LocalPad k) (hatt : p ∈ ownerAttached φ k u) :
    (degNPProfile φ hk).rank (mkPad u p) (mkNP u) = 2 * k := by
  have heq : degNPPref φ hk (mkPad u p) = (padNeigh k hk p).map (mkPad u) ++ mkNP u :: [] := by
    simp [degNPPref, hatt]
  rw [degNPRank_of_split hk heq, List.length_map, length_padNeigh hk]; omega

theorem degNPRank_pad_ext_ge (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadV φ) (p : LocalPad k) {x : DegNPV φ k}
    (hacc : x = mkPad u p ∨ (degNPGraph φ hk).Adj (mkPad u p) x)
    (hnot : ∀ q : LocalPad k, q.2 = !p.2 → x ≠ mkPad u q) :
    2 * k ≤ (degNPProfile φ hk).rank (mkPad u p) x := by
  rcases hacc with rfl | hadj
  · exact degNPRank_pad_self_ge φ hk u p
  · rcases (degNPAdj_pad_iff φ hk u p x).mp hadj with ⟨q, hqb, rfl⟩ | ⟨hatt, rfl⟩
    · exact absurd rfl (hnot q hqb)
    · rw [degNPRank_pad_owner φ hk u p hatt]

-- Cleaner rank lemmas (exact values!)
theorem degNPRank_cln0_r1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 0) (mkCln j 1) = 1 := by
  have h := degNPRank_of_split hk (x := mkCln j 0) (y := mkCln j 1) (l₁ := [])
    (l₂ := mkCln j 2 :: (priv (Sum.inl (j, 0)) (p0Idx k) ++ [mkCln j 3] ++
      priv (Sum.inl (j, 0)) (p1Idx k) ++ [mkReal (realOfRing φ j), mkCln (ringNext φ j) 1] ++
      priv (Sum.inl (j, 0)) (p2Idx k))) (by simp [degNPPref])
  simpa using h

theorem degNPRank_cln0_r2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 0) (mkCln j 2) = 2 := by
  have h := degNPRank_of_split hk (x := mkCln j 0) (y := mkCln j 2) (l₁ := [mkCln j 1])
    (l₂ := priv (Sum.inl (j, 0)) (p0Idx k) ++ [mkCln j 3] ++
      priv (Sum.inl (j, 0)) (p1Idx k) ++ [mkReal (realOfRing φ j), mkCln (ringNext φ j) 1] ++
      priv (Sum.inl (j, 0)) (p2Idx k)) (by simp [degNPPref])
  simpa using h

theorem degNPRank_cln0_r3 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 0) (mkCln j 3) = k + 2 := by
  have h := degNPRank_of_split hk (x := mkCln j 0) (y := mkCln j 3)
    (l₁ := [mkCln j 1, mkCln j 2] ++ priv (Sum.inl (j, 0)) (p0Idx k))
    (l₂ := priv (Sum.inl (j, 0)) (p1Idx k) ++ [mkReal (realOfRing φ j), mkCln (ringNext φ j) 1] ++
      priv (Sum.inl (j, 0)) (p2Idx k)) (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_p0Idx hk] at h
  omega

theorem degNPRank_cln0_real (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 0) (mkReal (realOfRing φ j)) = 2 * k + 2 := by
  have h := degNPRank_of_split hk (x := mkCln j 0) (y := mkReal (realOfRing φ j))
    (l₁ := [mkCln j 1, mkCln j 2] ++ priv (Sum.inl (j, 0)) (p0Idx k) ++ [mkCln j 3] ++
      priv (Sum.inl (j, 0)) (p1Idx k))
    (l₂ := mkCln (ringNext φ j) 1 :: priv (Sum.inl (j, 0)) (p2Idx k))
    (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_p0Idx hk, length_p1Idx hk] at h
  omega

theorem degNPRank_cln0_next (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 0) (mkCln (ringNext φ j) 1) = 2 * k + 3 := by
  have h := degNPRank_of_split hk (x := mkCln j 0) (y := mkCln (ringNext φ j) 1)
    (l₁ := [mkCln j 1, mkCln j 2] ++ priv (Sum.inl (j, 0)) (p0Idx k) ++ [mkCln j 3] ++
      priv (Sum.inl (j, 0)) (p1Idx k) ++ [mkReal (realOfRing φ j)])
    (l₂ := priv (Sum.inl (j, 0)) (p2Idx k))
    (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_p0Idx hk, length_p1Idx hk] at h
  omega

theorem degNPRank_cln0_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 0) (mkCln j 0) = 3 * k + 3 := by
  rw [degNPRank_self hk]
  simp only [degNPPref, priv, List.length_append, List.length_cons, List.length_nil,
    List.length_map, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk]
  omega

theorem degNPRank_cln1_r2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 1) (mkCln j 2) = 1 := by
  have h := degNPRank_of_split hk (x := mkCln j 1) (y := mkCln j 2) (l₁ := [])
    (l₂ := priv (Sum.inl (j, 1)) (p0Idx k) ++ [mkReal (realOfRing φ j), mkCln (ringPrev φ j) 0] ++
      priv (Sum.inl (j, 1)) (p1Idx k) ++ [mkCln j 0] ++ priv (Sum.inl (j, 1)) (p2Idx k))
    (by simp [degNPPref])
  simpa using h

theorem degNPRank_cln1_real (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 1) (mkReal (realOfRing φ j)) = k + 1 := by
  have h := degNPRank_of_split hk (x := mkCln j 1) (y := mkReal (realOfRing φ j))
    (l₁ := [mkCln j 2] ++ priv (Sum.inl (j, 1)) (p0Idx k))
    (l₂ := mkCln (ringPrev φ j) 0 :: (priv (Sum.inl (j, 1)) (p1Idx k) ++ [mkCln j 0] ++
      priv (Sum.inl (j, 1)) (p2Idx k)))
    (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_p0Idx hk] at h
  omega

theorem degNPRank_cln1_prev (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 1) (mkCln (ringPrev φ j) 0) = k + 2 := by
  have h := degNPRank_of_split hk (x := mkCln j 1) (y := mkCln (ringPrev φ j) 0)
    (l₁ := [mkCln j 2] ++ priv (Sum.inl (j, 1)) (p0Idx k) ++ [mkReal (realOfRing φ j)])
    (l₂ := priv (Sum.inl (j, 1)) (p1Idx k) ++ [mkCln j 0] ++ priv (Sum.inl (j, 1)) (p2Idx k))
    (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_p0Idx hk] at h
  omega

theorem degNPRank_cln1_r0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 1) (mkCln j 0) = 2 * k + 2 := by
  have h := degNPRank_of_split hk (x := mkCln j 1) (y := mkCln j 0)
    (l₁ := [mkCln j 2] ++ priv (Sum.inl (j, 1)) (p0Idx k) ++
      [mkReal (realOfRing φ j), mkCln (ringPrev φ j) 0] ++ priv (Sum.inl (j, 1)) (p1Idx k))
    (l₂ := priv (Sum.inl (j, 1)) (p2Idx k))
    (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_p0Idx hk, length_p1Idx hk] at h
  omega

theorem degNPRank_cln1_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 1) (mkCln j 1) = 3 * k + 2 := by
  rw [degNPRank_self hk]
  simp only [degNPPref, priv, List.length_append, List.length_cons, List.length_nil,
    List.length_map, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk]
  omega

theorem degNPRank_cln2_r3 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 2) (mkCln j 3) = 1 := by
  have h := degNPRank_of_split hk (x := mkCln j 2) (y := mkCln j 3) (l₁ := [])
    (l₂ := priv (Sum.inl (j, 2)) (p0Idx k) ++ [mkCln j 0] ++ priv (Sum.inl (j, 2)) (p1Idx k) ++
      [mkCln j 1] ++ priv (Sum.inl (j, 2)) (p2Idx k))
    (by simp [degNPPref])
  simpa using h

theorem degNPRank_cln2_r0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 2) (mkCln j 0) = k + 1 := by
  have h := degNPRank_of_split hk (x := mkCln j 2) (y := mkCln j 0)
    (l₁ := [mkCln j 3] ++ priv (Sum.inl (j, 2)) (p0Idx k))
    (l₂ := priv (Sum.inl (j, 2)) (p1Idx k) ++ [mkCln j 1] ++ priv (Sum.inl (j, 2)) (p2Idx k))
    (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_p0Idx hk] at h
  omega

theorem degNPRank_cln2_r1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 2) (mkCln j 1) = 2 * k + 1 := by
  have h := degNPRank_of_split hk (x := mkCln j 2) (y := mkCln j 1)
    (l₁ := [mkCln j 3] ++ priv (Sum.inl (j, 2)) (p0Idx k) ++ [mkCln j 0] ++
      priv (Sum.inl (j, 2)) (p1Idx k))
    (l₂ := priv (Sum.inl (j, 2)) (p2Idx k))
    (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_p0Idx hk, length_p1Idx hk] at h
  omega

theorem degNPRank_cln2_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 2) (mkCln j 2) = 3 * k + 1 := by
  rw [degNPRank_self hk]
  simp only [degNPPref, priv, List.length_append, List.length_cons, List.length_nil,
    List.length_map, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk]
  omega

theorem degNPRank_cln3_r0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 3) (mkCln j 0) = 1 := by
  have h := degNPRank_of_split hk (x := mkCln j 3) (y := mkCln j 0) (l₁ := [])
    (l₂ := priv (Sum.inl (j, 3)) (p0Idx k) ++ [mkCln j 2] ++ priv (Sum.inl (j, 3)) (p2Idx k))
    (by simp [degNPPref])
  simpa using h

theorem degNPRank_cln3_r2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 3) (mkCln j 2) = k + 1 := by
  have h := degNPRank_of_split hk (x := mkCln j 3) (y := mkCln j 2)
    (l₁ := [mkCln j 0] ++ priv (Sum.inl (j, 3)) (p0Idx k))
    (l₂ := priv (Sum.inl (j, 3)) (p2Idx k))
    (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_p0Idx hk] at h
  omega

theorem degNPRank_cln3_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (j : Fin (ringLen φ)) :
    (degNPProfile φ hk).rank (mkCln j 3) (mkCln j 3) = 2 * k + 1 := by
  rw [degNPRank_self hk]
  simp only [degNPPref, priv, List.length_append, List.length_cons, List.length_nil,
    List.length_map, length_p0Idx hk, length_p2Idx hk]
  omega


-- Real-vertex rank lemmas and exact `+k` shift relative to `Complexity.NPComplete.profileInc`

private theorem mkReal_injective {φ : Formula} {k : ℕ} {a b : RealV φ}
    (h : mkReal (k := k) a = mkReal b) : a = b :=
  Sum.inr.inj (Sum.inl.inj h)

theorem degNPRank_real_cln0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (r : RealV φ) :
    (degNPProfile φ hk).rank (mkReal r) (mkCln (ringOfReal φ r) 0) = 1 := by
  have h := degNPRank_of_split hk (x := mkReal r) (y := mkCln (ringOfReal φ r) 0) (l₁ := [])
    (l₂ := priv (Sum.inr r) (pbIdx k) ++ realCoreDeg φ k r ++ [mkCln (ringOfReal φ r) 1] ++
      priv (Sum.inr r) (p2Idx k)) (by simp [degNPPref])
  simpa using h

theorem degNPRank_real_cln1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (r : RealV φ) :
    (degNPProfile φ hk).rank (mkReal r) (mkCln (ringOfReal φ r) 1) =
      k + (realCoreDeg φ k r).length + 1 := by
  have h := degNPRank_of_split hk (x := mkReal r) (y := mkCln (ringOfReal φ r) 1)
    (l₁ := [mkCln (ringOfReal φ r) 0] ++ priv (Sum.inr r) (pbIdx k) ++ realCoreDeg φ k r)
    (l₂ := priv (Sum.inr r) (p2Idx k))
    (by simp [degNPPref, List.append_assoc])
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_pbIdx hk] at h
  omega

theorem degNPRank_real_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (r : RealV φ) :
    (degNPProfile φ hk).rank (mkReal r) (mkReal r) =
      2 * k + (realCoreDeg φ k r).length + 1 := by
  rw [degNPRank_self hk]
  simp only [degNPPref, priv, List.length_append, List.length_cons, List.length_nil,
    List.length_map, length_pbIdx hk, length_p2Idx hk]
  omega

theorem degNPRank_real_cln1_active (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (r : RealV φ) :
    (degNPProfile φ hk).rank (mkReal r) (mkCln (ringOfReal φ r) 1) + k ≤
      (degNPProfile φ hk).rank (mkReal r) (mkReal r) := by
  rw [degNPRank_real_cln1 φ hk r, degNPRank_real_self φ hk r]; omega

private theorem mem_degOccW_iff {φ : Formula} {k : ℕ} {x : VarV φ} {s : RealV φ} :
    mkReal (k := k) s ∈ degOccW φ k x ↔ (Sum.inr s : V φ k) ∈ occW φ k x := by
  unfold degOccW occW
  cases occOf φ x with
  | none => simp
  | some cj =>
    simp only [List.mem_singleton]
    constructor <;> intro h
    · cases s with
      | inl _ => cases h
      | inr z =>
        have hz : z = (cj.1, ClauseNode.w cj.2) := Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))
        subst hz; rfl
    · cases s with
      | inl _ => cases h
      | inr z =>
        have hz : z = (cj.1, ClauseNode.w cj.2) := Sum.inr.inj (Sum.inr.inj h)
        subst hz; rfl

private theorem length_degOccW_eq {φ : Formula} {k : ℕ} (x : VarV φ) :
    (degOccW φ k x).length = (occW φ k x).length := by
  unfold degOccW occW; cases occOf φ x <;> rfl

/-- Helper: `Sum.inr s` never appears in `padP0`, `padP1`, or `padP2`. -/
private theorem not_mem_padP0_real (φ : Formula) (k : ℕ) (s : RealV φ) :
    (Sum.inr s : V φ k) ∉ padP0 φ k := fun h => by
  have hm := List.mem_of_mem_take h
  unfold padList at hm
  simp only [List.mem_map] at hm
  obtain ⟨_, _, h1⟩ := hm; cases h1

private theorem not_mem_padP1_real (φ : Formula) (k : ℕ) (s : RealV φ) :
    (Sum.inr s : V φ k) ∉ padP1 φ k := fun h => by
  have hm := List.mem_of_mem_drop (List.mem_of_mem_take h)
  unfold padList at hm
  simp only [List.mem_map] at hm
  obtain ⟨_, _, h1⟩ := hm; cases h1

private theorem not_mem_padP2_real (φ : Formula) (k : ℕ) (s : RealV φ) :
    (Sum.inr s : V φ k) ∉ padP2 φ k := fun h => by
  have hm := List.mem_of_mem_drop h
  unfold padList at hm
  simp only [List.mem_map] at hm
  obtain ⟨_, _, h1⟩ := hm; cases h1

/-- Exact adjacency equivalence on `RealV φ` between `degNPGraph` and `Complexity.NPComplete.graphInc`. -/
theorem degNPAdj_real_real_iff (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (r s : RealV φ) :
    (degNPGraph φ hk).Adj (mkReal r) (mkReal s) ↔
      (graphInc φ hk).Adj (Sum.inr r) (Sum.inr s) := by
  change mkReal s ∈ degNPPref φ hk (mkReal r) ↔ (Sum.inr s : V φ k) ∈ basePref φ hk (Sum.inr r)
  have hnot_priv : ∀ (u : NonPadV φ) (ls : List (LocalPad k)), mkReal (k := k) s ∉ priv u ls := by
    intro u ls h; obtain ⟨_, _, h1⟩ := mem_priv_iff.mp h; cases h1
  have h1 : mkReal (k := k) s ∈ degNPPref φ hk (mkReal r) ↔ mkReal s ∈ realCoreDeg φ k r := by
    simp [degNPPref, hnot_priv]
  rw [h1]
  have heq : ∀ t : RealV φ, (mkReal (k := k) s = mkReal t) ↔ ((Sum.inr s : V φ k) = Sum.inr t) := by
    intro t; simp [mkReal]
  rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
  · cases b
    · simp only [realCoreDeg, basePref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnot_priv, not_mem_padP0_real, not_mem_padP1_real, not_mem_padP2_real,
        mem_degOccW_iff]
      simp only [mkU, heq]
    · simp only [realCoreDeg, basePref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnot_priv, not_mem_padP0_real, not_mem_padP1_real, not_mem_padP2_real,
        mem_degOccW_iff]
      simp only [mkV, heq]
  · cases nd with
    | w j =>
      simp only [realCoreDeg, basePref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnot_priv, not_mem_padP0_real, not_mem_padP1_real, not_mem_padP2_real]
      simp only [mkClause, mkVar, heq]
    | d =>
      simp only [realCoreDeg, basePref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnot_priv, not_mem_padP0_real, not_mem_padP1_real, not_mem_padP2_real]
      simp only [mkClause, heq]
    | b =>
      simp only [realCoreDeg, basePref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnot_priv, not_mem_padP0_real, not_mem_padP1_real, not_mem_padP2_real]
      simp only [mkClause, heq]
    | c =>
      simp only [realCoreDeg, basePref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnot_priv, not_mem_padP0_real, not_mem_padP1_real, not_mem_padP2_real]
      simp only [mkClause, heq]

/-- Helper: exact rank of `y` in `basePref` when `basePref = l₁ ++ y :: l₂`. -/
private theorem baseRank_of_split (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {x y : V φ k} {l₁ l₂ : List (V φ k)}
    (heq : basePref φ hk x = l₁ ++ y :: l₂) :
    (profileInc φ hk).rank x y = l₁.length + 1 := by
  have hmem : y ∈ basePref φ hk x := by rw [heq]; simp
  have hnd : (l₁ ++ y :: l₂).Nodup := heq ▸ basePref_nodup φ hk x
  have hnot : y ∉ l₁ := by
    rw [List.nodup_append] at hnd
    intro hm; exact hnd.2.2 y hm y List.mem_cons_self rfl
  change listRank (basePref φ hk) x y = l₁.length + 1
  rw [listRank_of_mem (basePref φ hk) (not_mem_basePref_self φ hk) hmem, heq]
  have hidx := @idxOf_eq_of_split (V φ k) instBEqOfDecidableEq (by infer_instance) l₁ l₂ y hnot
  rw [hidx]

/-- Exact `+k` rank shift on real-real edges: for every edge `(r, s)` in `graphInc`,
`(degNPProfile φ hk).rank (mkReal r) (mkReal s) = (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) + k`,
and `rank (mkReal r) (mkReal s) ≤ k + (realCoreDeg φ k r).length` (so the edge is `k`-active from single). -/
theorem degNPRank_real_real_shift (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {r s : RealV φ} (hadj : (graphInc φ hk).Adj (Sum.inr r) (Sum.inr s)) :
    (degNPProfile φ hk).rank (mkReal r) (mkReal s) =
      (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) + k ∧
    k + 1 ≤ (degNPProfile φ hk).rank (mkReal r) (mkReal s) ∧
    (degNPProfile φ hk).rank (mkReal r) (mkReal s) + k ≤
      (degNPProfile φ hk).rank (mkReal r) (mkReal r) := by
  have hnot_priv : ∀ (u : NonPadV φ) (ls : List (LocalPad k)), mkReal (k := k) s ∉ priv u ls := by
    intro u ls h; obtain ⟨_, _, h1⟩ := mem_priv_iff.mp h; cases h1
  have hmem_deg : mkReal s ∈ realCoreDeg φ k r := by
    have h := (degNPAdj_real_real_iff φ hk r s).mpr hadj
    change mkReal s ∈ degNPPref φ hk (mkReal r) at h
    simpa [degNPPref, hnot_priv] using h
  -- First prove the bounds `k + 1 ≤ rank ≤ k + (realCoreDeg φ k r).length` directly from list split!
  have hbounds : k + 1 ≤ (degNPProfile φ hk).rank (mkReal r) (mkReal s) ∧
      (degNPProfile φ hk).rank (mkReal r) (mkReal s) + k ≤
        (degNPProfile φ hk).rank (mkReal r) (mkReal r) := by
    obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hmem_deg
    have hpref : degNPPref φ hk (mkReal r) =
        ([mkCln (ringOfReal φ r) 0] ++ priv (Sum.inr r) (pbIdx k) ++ l₁) ++
          mkReal s :: (l₂ ++ [mkCln (ringOfReal φ r) 1] ++ priv (Sum.inr r) (p2Idx k)) := by
      simp [degNPPref, hsp, List.append_assoc]
    have hrk := degNPRank_of_split hk hpref
    have hlen : (realCoreDeg φ k r).length = l₁.length + 1 + l₂.length := by
      rw [hsp]; simp; omega
    rw [degNPRank_real_self φ hk r, hrk]
    simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
      length_pbIdx hk]
    omega
  -- Now prove exact equality `rank_deg = rank_base + k` by matching the real-core cases!
  refine ⟨?_, hbounds.1, hbounds.2⟩
  have h_eq : (degNPProfile φ hk).rank (mkReal r) (mkReal s) =
      (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) + k := by
    rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
    · cases b
      · simp only [realCoreDeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          hnot_priv] at hmem_deg
        rcases hmem_deg with (h | h) | h
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inl ⟨v, i, false⟩))
            (y := mkReal (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩))
            (l₁ := [mkCln (ringOfReal φ (Sum.inl ⟨v, i, false⟩)) 0] ++
              priv (Sum.inr (Sum.inl ⟨v, i, false⟩)) (pbIdx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inl ⟨v, i, false⟩))
            (y := Sum.inr (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩)) (l₁ := [])
            (by simp [basePref, mkU]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk] at h1 h2; omega
        · unfold degOccW at h
          cases ho : occOf φ ⟨v, i, false⟩ with
          | none => rw [ho] at h; simp at h
          | some cj =>
            rw [ho] at h; simp only [List.mem_singleton] at h
            have hs := mkReal_injective h; subst hs
            have h1 := degNPRank_of_split hk (x := mkReal (Sum.inl ⟨v, i, false⟩))
              (y := mkReal (Sum.inr (cj.1, ClauseNode.w cj.2)))
              (l₁ := [mkCln (ringOfReal φ (Sum.inl ⟨v, i, false⟩)) 0] ++
                priv (Sum.inr (Sum.inl ⟨v, i, false⟩)) (pbIdx k) ++
                [mkReal (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩)] ++
                priv (Sum.inr (Sum.inl ⟨v, i, false⟩)) (p0Idx k))
              (by simp [degNPPref, realCoreDeg, degOccW, ho, List.append_assoc]; rfl)
            have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inl ⟨v, i, false⟩))
              (y := Sum.inr (Sum.inr (cj.1, ClauseNode.w cj.2)))
              (l₁ := [mkU v (cycNext (two_le_varLen φ v) i)] ++ padP0 φ k)
              (by simp [basePref, occW, ho, mkClause, List.append_assoc]; rfl)
            simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
              length_pbIdx hk, length_p0Idx hk, padP0_length φ hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inl ⟨v, i, false⟩))
            (y := mkReal (Sum.inl ⟨v, i, true⟩))
            (l₁ := [mkCln (ringOfReal φ (Sum.inl ⟨v, i, false⟩)) 0] ++
              priv (Sum.inr (Sum.inl ⟨v, i, false⟩)) (pbIdx k) ++
              [mkReal (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩)] ++
              priv (Sum.inr (Sum.inl ⟨v, i, false⟩)) (p0Idx k) ++
              degOccW φ k ⟨v, i, false⟩ ++ priv (Sum.inr (Sum.inl ⟨v, i, false⟩)) (p1Idx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inl ⟨v, i, false⟩))
            (y := Sum.inr (Sum.inl ⟨v, i, true⟩))
            (l₁ := [mkU v (cycNext (two_le_varLen φ v) i)] ++ padP0 φ k ++
              occW φ k ⟨v, i, false⟩ ++ padP1 φ k)
            (by simp [basePref, mkU, List.append_assoc]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk, length_p0Idx hk, length_p1Idx hk, padP0_length φ hk, padP1_length φ hk,
            length_degOccW_eq] at h1 h2; omega
      · simp only [realCoreDeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          hnot_priv] at hmem_deg
        rcases hmem_deg with (h | h) | h
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inl ⟨v, i, true⟩))
            (y := mkReal (Sum.inl ⟨v, i, false⟩))
            (l₁ := [mkCln (ringOfReal φ (Sum.inl ⟨v, i, true⟩)) 0] ++
              priv (Sum.inr (Sum.inl ⟨v, i, true⟩)) (pbIdx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inl ⟨v, i, true⟩))
            (y := Sum.inr (Sum.inl ⟨v, i, false⟩)) (l₁ := [])
            (by simp [basePref, mkV]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk] at h1 h2; omega
        · unfold degOccW at h
          cases ho : occOf φ ⟨v, i, true⟩ with
          | none => rw [ho] at h; simp at h
          | some cj =>
            rw [ho] at h; simp only [List.mem_singleton] at h
            have hs := mkReal_injective h; subst hs
            have h1 := degNPRank_of_split hk (x := mkReal (Sum.inl ⟨v, i, true⟩))
              (y := mkReal (Sum.inr (cj.1, ClauseNode.w cj.2)))
              (l₁ := [mkCln (ringOfReal φ (Sum.inl ⟨v, i, true⟩)) 0] ++
                priv (Sum.inr (Sum.inl ⟨v, i, true⟩)) (pbIdx k) ++
                [mkReal (Sum.inl ⟨v, i, false⟩)] ++ priv (Sum.inr (Sum.inl ⟨v, i, true⟩)) (p0Idx k))
              (by simp [degNPPref, realCoreDeg, degOccW, ho, List.append_assoc]; rfl)
            have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inl ⟨v, i, true⟩))
              (y := Sum.inr (Sum.inr (cj.1, ClauseNode.w cj.2)))
              (l₁ := [mkV v i] ++ padP0 φ k)
              (by simp [basePref, occW, ho, mkClause, List.append_assoc]; rfl)
            simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
              length_pbIdx hk, length_p0Idx hk, padP0_length φ hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inl ⟨v, i, true⟩))
            (y := mkReal (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩))
            (l₁ := [mkCln (ringOfReal φ (Sum.inl ⟨v, i, true⟩)) 0] ++
              priv (Sum.inr (Sum.inl ⟨v, i, true⟩)) (pbIdx k) ++
              [mkReal (Sum.inl ⟨v, i, false⟩)] ++ priv (Sum.inr (Sum.inl ⟨v, i, true⟩)) (p0Idx k) ++
              degOccW φ k ⟨v, i, true⟩ ++ priv (Sum.inr (Sum.inl ⟨v, i, true⟩)) (p1Idx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inl ⟨v, i, true⟩))
            (y := Sum.inr (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩))
            (l₁ := [mkV v i] ++ padP0 φ k ++ occW φ k ⟨v, i, true⟩ ++ padP1 φ k)
            (by simp [basePref, mkV, List.append_assoc]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk, length_p0Idx hk, length_p1Idx hk, padP0_length φ hk, padP1_length φ hk,
            length_degOccW_eq] at h1 h2; omega
    · cases nd with
      | w j =>
        simp only [realCoreDeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          hnot_priv] at hmem_deg
        rcases hmem_deg with ((h | h) | h) | h
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .w j)))
            (y := mkReal (Sum.inr (c, .w (j + 1))))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .w j))) 0] ++
              priv (Sum.inr (Sum.inr (c, .w j))) (pbIdx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .w j)))
            (y := Sum.inr (Sum.inr (c, .w (j + 1)))) (l₁ := [])
            (by simp [basePref, mkClause]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .w j)))
            (y := mkReal (Sum.inr (c, .w (j + 2))))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .w j))) 0] ++
              priv (Sum.inr (Sum.inr (c, .w j))) (pbIdx k) ++
              [mkReal (Sum.inr (c, .w (j + 1)))])
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .w j)))
            (y := Sum.inr (Sum.inr (c, .w (j + 2))))
            (l₁ := [mkClause c (.w (j + 1))]) (by simp [basePref, mkClause]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .w j)))
            (y := mkReal (Sum.inl (portOf φ c j)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .w j))) 0] ++
              priv (Sum.inr (Sum.inr (c, .w j))) (pbIdx k) ++
              [mkReal (Sum.inr (c, .w (j + 1))), mkReal (Sum.inr (c, .w (j + 2)))] ++
              priv (Sum.inr (Sum.inr (c, .w j))) (p0Idx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .w j)))
            (y := Sum.inr (Sum.inl (portOf φ c j)))
            (l₁ := [mkClause c (.w (j + 1)), mkClause c (.w (j + 2))] ++ padP0 φ k)
            (by simp [basePref, mkClause, mkVar, List.append_assoc]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk, length_p0Idx hk, padP0_length φ hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .w j)))
            (y := mkReal (Sum.inr (c, .d)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .w j))) 0] ++
              priv (Sum.inr (Sum.inr (c, .w j))) (pbIdx k) ++
              [mkReal (Sum.inr (c, .w (j + 1))), mkReal (Sum.inr (c, .w (j + 2)))] ++
              priv (Sum.inr (Sum.inr (c, .w j))) (p0Idx k) ++ [mkReal (Sum.inl (portOf φ c j))] ++
              priv (Sum.inr (Sum.inr (c, .w j))) (p1Idx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .w j)))
            (y := Sum.inr (Sum.inr (c, .d)))
            (l₁ := [mkClause c (.w (j + 1)), mkClause c (.w (j + 2))] ++ padP0 φ k ++
              [mkVar (portOf φ c j)] ++ padP1 φ k)
            (by simp [basePref, mkClause, mkVar, List.append_assoc]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk, length_p0Idx hk, length_p1Idx hk, padP0_length φ hk, padP1_length φ hk] at h1 h2; omega
      | d =>
        simp only [realCoreDeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          hnot_priv] at hmem_deg
        rcases hmem_deg with ((h | h | h) | h) | h
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .d)))
            (y := mkReal (Sum.inr (c, .w 0)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .d))) 0] ++
              priv (Sum.inr (Sum.inr (c, .d))) (pbIdx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .d)))
            (y := Sum.inr (Sum.inr (c, .w 0))) (l₁ := [])
            (by simp [basePref, mkClause]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .d)))
            (y := mkReal (Sum.inr (c, .w 1)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .d))) 0] ++
              priv (Sum.inr (Sum.inr (c, .d))) (pbIdx k) ++ [mkReal (Sum.inr (c, .w 0))])
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .d)))
            (y := Sum.inr (Sum.inr (c, .w 1)))
            (l₁ := [mkClause c (.w 0)]) (by simp [basePref, mkClause]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .d)))
            (y := mkReal (Sum.inr (c, .w 2)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .d))) 0] ++
              priv (Sum.inr (Sum.inr (c, .d))) (pbIdx k) ++
              [mkReal (Sum.inr (c, .w 0)), mkReal (Sum.inr (c, .w 1))])
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .d)))
            (y := Sum.inr (Sum.inr (c, .w 2)))
            (l₁ := [mkClause c (.w 0), mkClause c (.w 1)]) (by simp [basePref, mkClause]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .d)))
            (y := mkReal (Sum.inr (c, .b)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .d))) 0] ++
              priv (Sum.inr (Sum.inr (c, .d))) (pbIdx k) ++
              [mkReal (Sum.inr (c, .w 0)), mkReal (Sum.inr (c, .w 1)), mkReal (Sum.inr (c, .w 2))] ++
              priv (Sum.inr (Sum.inr (c, .d))) (p0Idx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .d)))
            (y := Sum.inr (Sum.inr (c, .b)))
            (l₁ := [mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k)
            (by simp [basePref, mkClause, List.append_assoc]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk, length_p0Idx hk, padP0_length φ hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .d)))
            (y := mkReal (Sum.inr (c, .c)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .d))) 0] ++
              priv (Sum.inr (Sum.inr (c, .d))) (pbIdx k) ++
              [mkReal (Sum.inr (c, .w 0)), mkReal (Sum.inr (c, .w 1)), mkReal (Sum.inr (c, .w 2))] ++
              priv (Sum.inr (Sum.inr (c, .d))) (p0Idx k) ++ [mkReal (Sum.inr (c, .b))] ++
              priv (Sum.inr (Sum.inr (c, .d))) (p1Idx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .d)))
            (y := Sum.inr (Sum.inr (c, .c)))
            (l₁ := [mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k ++
              [mkClause c .b] ++ padP1 φ k)
            (by simp [basePref, mkClause, List.append_assoc]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk, length_p0Idx hk, length_p1Idx hk, padP0_length φ hk, padP1_length φ hk] at h1 h2; omega
      | b =>
        simp only [realCoreDeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          hnot_priv] at hmem_deg
        rcases hmem_deg with h | h
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .b)))
            (y := mkReal (Sum.inr (c, .c)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .b))) 0] ++
              priv (Sum.inr (Sum.inr (c, .b))) (pbIdx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .b)))
            (y := Sum.inr (Sum.inr (c, .c))) (l₁ := [])
            (by simp [basePref, mkClause]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .b)))
            (y := mkReal (Sum.inr (c, .d)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .b))) 0] ++
              priv (Sum.inr (Sum.inr (c, .b))) (pbIdx k) ++ [mkReal (Sum.inr (c, .c))] ++
              priv (Sum.inr (Sum.inr (c, .b))) (p0Idx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .b)))
            (y := Sum.inr (Sum.inr (c, .d)))
            (l₁ := [mkClause c .c] ++ padP0 φ k) (by simp [basePref, mkClause, List.append_assoc]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk, length_p0Idx hk, padP0_length φ hk] at h1 h2; omega
      | c =>
        simp only [realCoreDeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          hnot_priv] at hmem_deg
        rcases hmem_deg with h | h
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .c)))
            (y := mkReal (Sum.inr (c, .d)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .c))) 0] ++
              priv (Sum.inr (Sum.inr (c, .c))) (pbIdx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .c)))
            (y := Sum.inr (Sum.inr (c, .d))) (l₁ := [])
            (by simp [basePref, mkClause]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk] at h1 h2; omega
        · have hs := mkReal_injective h; subst hs
          have h1 := degNPRank_of_split hk (x := mkReal (Sum.inr (c, .c)))
            (y := mkReal (Sum.inr (c, .b)))
            (l₁ := [mkCln (ringOfReal φ (Sum.inr (c, .c))) 0] ++
              priv (Sum.inr (Sum.inr (c, .c))) (pbIdx k) ++ [mkReal (Sum.inr (c, .d))] ++
              priv (Sum.inr (Sum.inr (c, .c))) (p0Idx k))
            (by simp [degNPPref, realCoreDeg, List.append_assoc]; rfl)
          have h2 := baseRank_of_split φ hk (x := Sum.inr (Sum.inr (c, .c)))
            (y := Sum.inr (Sum.inr (c, .b)))
            (l₁ := [mkClause c .d] ++ padP0 φ k) (by simp [basePref, mkClause, List.append_assoc]; rfl)
          simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
            length_pbIdx hk, length_p0Idx hk, padP0_length φ hk] at h1 h2; omega
  exact h_eq


/-! ## Section 3: Soundness (`exists_isKStable_degNP_sound`)

In any `k`-stable matching `μ` of `(degNPGraph φ hk, (degNPProfile φ hk).rank)` for every `k ≥ 1`:
1. Every private `K_{2k-1,2k-1}` pad pool `emb := mkPad u` locks internally via
   `padPool_internal_of_no_internal_bp`, so no non-pad vertex matches a pad.
2. Every cleaner root `r₀(j)` satisfies `μ.val (mkCln j 0) ∈ {mkCln j 1, mkCln j 2, mkCln j 3}`,
   and consequently neither `r₀(j)` nor `r₁(j)` can match `mkReal (realOfRing φ j)`.
3. Therefore every real vertex `mkReal r` is either single or matched to another real vertex
   `mkReal s`, and lifting `μ` to `V φ k` (with global pads matched by `padMate`) gives a
   `k`-stable matching of `(graphInc φ hk, (profileInc φ hk).rank)`, yielding `φ.Satisfiable`
   by `Complexity.validRank_sound`.
-/

/-- In any `k`-stable matching of `degNPGraph φ hk1`, every private pad pool locks internally. -/
theorem degNP_pads_locked_of_isKStable (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)}
    (hμ : IsKStable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ)
    (u : NonPadV φ) (a : LocalPad k) :
    ∃ b : LocalPad k, b.2 = !a.2 ∧ μ.val (mkPad u a) = mkPad u b :=
  padPool_internal_of_no_internal_bp hk (mkPad u)
    (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)
    (fun i j b => (degNPAdj_pad_iff φ hk u (i, b) (mkPad u (j, !b))).mpr (Or.inl ⟨(j, !b), rfl, rfl⟩))
    (fun i j b => degNPRank_pad_opp φ hk u i j b)
    (fun p hnot => degNPRank_pad_ext_ge φ hk u p (hμ.1 (mkPad u p)) hnot)
    (fun p q => hμ.2 (mkPad u p) (mkPad u q)) a

/-- Consequence: in a `k`-stable matching, no non-pad vertex is matched to a pad. -/
theorem degNP_nonpad_partner_not_pad (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)}
    (hμ : IsKStable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ)
    (u v : NonPadV φ) (a : LocalPad k) :
    μ.val (mkNP u) ≠ mkPad v a := by
  intro heq
  obtain ⟨b, _, hb⟩ := degNP_pads_locked_of_isKStable φ hk hμ v a
  have h1 : μ.val (mkPad v a) = mkNP u := by rw [← heq, μ.2]
  rw [h1] at hb; cases hb

/-- Exhaustive non-pad partner cases for `r₀(j)` when pads are locked. -/
private theorem degNP_cln0_partner_cases (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hnopad : ∀ (u v : NonPadV φ) (a : LocalPad k), μ.val (mkNP u) ≠ mkPad v a)
    (j : Fin (ringLen φ)) :
    μ.val (mkCln j 0) = mkCln j 1 ∨
    μ.val (mkCln j 0) = mkCln j 2 ∨
    μ.val (mkCln j 0) = mkCln j 3 ∨
    μ.val (mkCln j 0) = mkReal (realOfRing φ j) ∨
    μ.val (mkCln j 0) = mkCln (ringNext φ j) 1 ∨
    μ.val (mkCln j 0) = mkCln j 0 := by
  rcases hacc (mkCln j 0) with hself | hadj
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hself))))
  · change μ.val (mkCln j 0) ∈ degNPPref φ hk (mkCln j 0) at hadj
    have hnotp : ∀ ls, μ.val (mkCln j 0) ∉ priv (Sum.inl (j, 0)) ls := by
      intro ls hm; obtain ⟨a, _, ha⟩ := mem_priv_iff.mp hm
      exact hnopad (Sum.inl (j, 0)) (Sum.inl (j, 0)) a ha
    simp only [degNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnotp] at hadj
    rcases hadj with (((h1 | h2) | h3) | (hr | hn))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn))))

/-- Exhaustive non-pad partner cases for `r₂(j)` when pads are locked. -/
private theorem degNP_cln2_partner_cases (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hnopad : ∀ (u v : NonPadV φ) (a : LocalPad k), μ.val (mkNP u) ≠ mkPad v a)
    (j : Fin (ringLen φ)) :
    μ.val (mkCln j 2) = mkCln j 3 ∨
    μ.val (mkCln j 2) = mkCln j 0 ∨
    μ.val (mkCln j 2) = mkCln j 1 ∨
    μ.val (mkCln j 2) = mkCln j 2 := by
  rcases hacc (mkCln j 2) with hself | hadj
  · exact Or.inr (Or.inr (Or.inr hself))
  · change μ.val (mkCln j 2) ∈ degNPPref φ hk (mkCln j 2) at hadj
    have hnotp : ∀ ls, μ.val (mkCln j 2) ∉ priv (Sum.inl (j, 2)) ls := by
      intro ls hm; obtain ⟨a, _, ha⟩ := mem_priv_iff.mp hm
      exact hnopad (Sum.inl (j, 2)) (Sum.inl (j, 2)) a ha
    simp only [degNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnotp] at hadj
    rcases hadj with ((h3 | h0) | h1)
    · exact Or.inl h3
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h1))

/-- Exhaustive non-pad partner cases for `r₃(j)` when pads are locked. -/
private theorem degNP_cln3_partner_cases (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hnopad : ∀ (u v : NonPadV φ) (a : LocalPad k), μ.val (mkNP u) ≠ mkPad v a)
    (j : Fin (ringLen φ)) :
    μ.val (mkCln j 3) = mkCln j 0 ∨
    μ.val (mkCln j 3) = mkCln j 2 ∨
    μ.val (mkCln j 3) = mkCln j 3 := by
  rcases hacc (mkCln j 3) with hself | hadj
  · exact Or.inr (Or.inr hself)
  · change μ.val (mkCln j 3) ∈ degNPPref φ hk (mkCln j 3) at hadj
    have hnotp : ∀ ls, μ.val (mkCln j 3) ∉ priv (Sum.inl (j, 3)) ls := by
      intro ls hm; obtain ⟨a, _, ha⟩ := mem_priv_iff.mp hm
      exact hnopad (Sum.inl (j, 3)) (Sum.inl (j, 3)) a ha
    simp only [degNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnotp] at hadj
    rcases hadj with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h2)

/-- In any `k`-stable matching, every cleaner root `r₀(j)` is matched inside `{r₁(j), r₂(j), r₃(j)}`. -/
theorem degNP_cln0_internal_of_isKStable (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)}
    (hμ : IsKStable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ)
    (j : Fin (ringLen φ)) :
    μ.val (mkCln j 0) = mkCln j 1 ∨
    μ.val (mkCln j 0) = mkCln j 2 ∨
    μ.val (mkCln j 0) = mkCln j 3 := by
  have hnopad := degNP_nonpad_partner_not_pad φ hk hμ
  rcases degNP_cln0_partner_cases φ hk hμ.1 hnopad j with h1 | h2 | h3 | hreal | hnext | hself
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  all_goals
    -- In all three remaining cases, `rank (r₀(j)) (μ(r₀(j))) ≥ 2k + 2` and `μ(r₃(j)) ≠ r₀(j)`,
    -- so `(r₀(j), r₃(j))` is a `k`-blocking pair!
    have hne03 : μ.val (mkCln j 0) ≠ mkCln j 3 := by
      first
      | (rw [hreal]; intro heq; cases heq)
      | (rw [hnext]; intro heq; have h := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj heq))).2; omega)
      | (rw [hself]; intro heq; have h := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj heq))).2; omega)
    have hr0_ge : (degNPProfile φ hk).rank (mkCln j 0) (mkCln j 3) + k ≤
        (degNPProfile φ hk).rank (mkCln j 0) (μ.val (mkCln j 0)) := by
      rw [degNPRank_cln0_r3 φ hk j]
      first
      | (rw [hreal, degNPRank_cln0_real φ hk j]; omega)
      | (rw [hnext, degNPRank_cln0_next φ hk j]; omega)
      | (rw [hself, degNPRank_cln0_self φ hk j]; omega)
    have hne30 : μ.val (mkCln j 3) ≠ mkCln j 0 := fun h => hne03 (by rw [← h, μ.2])
    have hr3_ge : (degNPProfile φ hk).rank (mkCln j 3) (mkCln j 0) + k ≤
        (degNPProfile φ hk).rank (mkCln j 3) (μ.val (mkCln j 3)) := by
      rw [degNPRank_cln3_r0 φ hk j]
      rcases degNP_cln3_partner_cases φ hk hμ.1 hnopad j with hc0 | hc2 | hcs
      · exact absurd hc0 hne30
      · rw [hc2, degNPRank_cln3_r2 φ hk j]; omega
      · rw [hcs, degNPRank_cln3_self φ hk j]; omega
    exact absurd ⟨by change mkCln j 3 ∈ degNPPref φ hk (mkCln j 0); simp [degNPPref],
      hne03, hr0_ge, hr3_ge⟩ (hμ.2 (mkCln j 0) (mkCln j 3))

/-- In any `k`-stable matching, no cleaner vertex `r₁(j)` matches its real vertex `real(j)`. -/
theorem degNP_cln1_ne_real_of_isKStable (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)}
    (hμ : IsKStable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ)
    (j : Fin (ringLen φ)) :
    μ.val (mkCln j 1) ≠ mkReal (realOfRing φ j) := by
  intro hreal
  have hnopad := degNP_nonpad_partner_not_pad φ hk hμ
  -- Since `μ(r₁(j)) = real(j)`, `r₁(j)` has rank `k + 1` and wants `r₂(j)` (rank `1`),
  -- forcing `μ(r₂(j)) ∈ {r₃(j), r₀(j)}`.
  have hr2_cases : μ.val (mkCln j 2) = mkCln j 3 ∨ μ.val (mkCln j 2) = mkCln j 0 := by
    rcases degNP_cln2_partner_cases φ hk hμ.1 hnopad j with h3 | h0 | h1 | hs
    · exact Or.inl h3
    · exact Or.inr h0
    · exfalso; have hinv : μ.val (mkCln j 1) = mkCln j 2 := by rw [← h1, μ.2]
      rw [hreal] at hinv; cases hinv
    · exfalso
      apply hμ.2 (mkCln j 1) (mkCln j 2)
      refine ⟨by change mkCln j 2 ∈ degNPPref φ hk (mkCln j 1); simp [degNPPref], ?_, ?_, ?_⟩
      · rw [hreal]; intro heq; cases heq
      · rw [hreal, degNPRank_cln1_r2 φ hk j, degNPRank_cln1_real φ hk j]; omega
      · rw [hs, degNPRank_cln2_r1 φ hk j, degNPRank_cln2_self φ hk j]; omega
  rcases hr2_cases with h23 | h20
  · -- If `μ(r₂(j)) = r₃(j)`, then `r₁(j), r₂(j), r₃(j)` are all matched outside `r₀(j)`,
    -- contradicting `degNP_cln0_internal_of_isKStable`.
    have h32 : μ.val (mkCln j 3) = mkCln j 2 := by rw [← h23, μ.2]
    rcases degNP_cln0_internal_of_isKStable φ hk hμ j with h01 | h02 | h03
    · have h10 : μ.val (mkCln j 1) = mkCln j 0 := by rw [← h01, μ.2]
      rw [hreal] at h10; cases h10
    · have h20' : μ.val (mkCln j 2) = mkCln j 0 := by rw [← h02, μ.2]
      rw [h23] at h20'; have := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h20'))).2; omega
    · have h30 : μ.val (mkCln j 3) = mkCln j 0 := by rw [← h03, μ.2]
      rw [h32] at h30; have := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h30))).2; omega
  · -- If `μ(r₂(j)) = r₀(j)`, then `r₃(j)` is single and `(r₂(j), r₃(j))` is a `k`-blocking pair!
    have h02 : μ.val (mkCln j 0) = mkCln j 2 := by rw [← h20, μ.2]
    have h3s : μ.val (mkCln j 3) = mkCln j 3 := by
      rcases degNP_cln3_partner_cases φ hk hμ.1 hnopad j with h30 | h32 | hs
      · exfalso; have := by rw [← h30, μ.2] at h02; exact h02
        have h := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj this))).2; omega
      · exfalso; have := by rw [← h32, μ.2] at h20; exact h20
        have h := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj this))).2; omega
      · exact hs
    apply hμ.2 (mkCln j 2) (mkCln j 3)
    refine ⟨by change mkCln j 3 ∈ degNPPref φ hk (mkCln j 2); simp [degNPPref], ?_, ?_, ?_⟩
    · rw [h20]; intro heq; have := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj heq))).2; omega
    · rw [h20, degNPRank_cln2_r3 φ hk j, degNPRank_cln2_r0 φ hk j]; omega
    · rw [h3s, degNPRank_cln3_r2 φ hk j, degNPRank_cln3_self φ hk j]; omega

/-- In any `k`-stable matching, every real vertex `mkReal r` is matched either to itself or to
another real vertex `mkReal s`. -/
theorem degNP_real_partner_real_or_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)}
    (hμ : IsKStable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ)
    (r : RealV φ) :
    μ.val (mkReal r) = mkReal r ∨ ∃ s : RealV φ, μ.val (mkReal r) = mkReal s := by
  rcases hμ.1 (mkReal r) with hself | hadj
  · exact Or.inl hself
  · change μ.val (mkReal r) ∈ degNPPref φ hk (mkReal r) at hadj
    have hnopad := degNP_nonpad_partner_not_pad φ hk hμ
    have hnotp : ∀ ls, μ.val (mkReal r) ∉ priv (Sum.inr r) ls := by
      intro ls hm; obtain ⟨a, _, ha⟩ := mem_priv_iff.mp hm
      exact hnopad (Sum.inr r) (Sum.inr r) a ha
    simp only [degNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnotp] at hadj
    rcases hadj with ((h0 | hcore) | h1)
    · exfalso
      have hinv : μ.val (mkCln (ringOfReal φ r) 0) = mkReal r := by rw [← h0, μ.2]
      rcases degNP_cln0_internal_of_isKStable φ hk hμ (ringOfReal φ r) with hc1 | hc2 | hc3
      · rw [hinv] at hc1; cases hc1
      · rw [hinv] at hc2; cases hc2
      · rw [hinv] at hc3; cases hc3
    · right
      cases hz : μ.val (mkReal r) with
      | inr p => exact absurd hz (hnopad (Sum.inr r) p.1 p.2)
      | inl np =>
        cases np with
        | inl jq =>
          exfalso
          rw [hz] at hcore
          have hnot_priv_cln : ∀ (u : NonPadV φ) (ls : List (LocalPad k)),
              mkCln (k := k) jq.1 jq.2 ∉ priv u ls := by
            intro u ls hm; obtain ⟨_, _, ha⟩ := mem_priv_iff.mp hm; cases ha
          change mkCln jq.1 jq.2 ∈ realCoreDeg φ k r at hcore
          rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
          · cases b
            · simp only [realCoreDeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                hnot_priv_cln] at hcore
              rcases hcore with (h | h) | h
              · cases h
              · unfold degOccW at h; cases ho : occOf φ ⟨v, i, false⟩ with | none => rw [ho] at h; simp at h | some cj => rw [ho] at h; simp only [List.mem_singleton] at h; cases h
              · cases h
            · simp only [realCoreDeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                hnot_priv_cln] at hcore
              rcases hcore with (h | h) | h
              · cases h
              · unfold degOccW at h; cases ho : occOf φ ⟨v, i, true⟩ with | none => rw [ho] at h; simp at h | some cj => rw [ho] at h; simp only [List.mem_singleton] at h; cases h
              · cases h
          · cases nd <;>
              simp only [realCoreDeg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                hnot_priv_cln, Sum.inl.injEq, reduceCtorEq] at hcore
        | inr s => exact ⟨s, rfl⟩
    · exfalso
      have hinv : μ.val (mkCln (ringOfReal φ r) 1) = mkReal r := by rw [← h1, μ.2]
      have hne := degNP_cln1_ne_real_of_isKStable φ hk hμ (ringOfReal φ r)
      rw [realOfRing_ringOfReal] at hne
      exact hne hinv

/-- **Soundness Theorem (`exists_isKStable_degNP_sound`)**: for every `k ≥ 1` and 3-SAT formula `φ`,
if `(degNPGraph φ hk, (degNPProfile φ hk).rank)` admits a `k`-stable matching, then `φ` is satisfiable. -/
theorem exists_isKStable_degNP_sound (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (∃ μ : Matching (DegNPV φ k),
      IsKStable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ) →
    φ.Satisfiable := by
  rintro ⟨μ, hμ⟩
  have hv := validRank_profileInc φ hk
  -- Restrict `μ` to `RealV φ` and pair global pads of `V φ k` via `padMate`.
  let f : V φ k → V φ k := fun x =>
    match x with
    | Sum.inl p => Sum.inl (padMate p)
    | Sum.inr r =>
      match μ.val (mkReal r) with
      | Sum.inl (Sum.inr s) => Sum.inr s
      | _ => Sum.inr r
  have hf_real : ∀ r : RealV φ,
      (μ.val (mkReal r) = mkReal r ∧ f (Sum.inr r) = Sum.inr r) ∨
      (∃ s : RealV φ, μ.val (mkReal r) = mkReal s ∧ f (Sum.inr r) = Sum.inr s) := by
    intro r
    rcases degNP_real_partner_real_or_self φ hk hμ r with hself | ⟨s, hs⟩
    · left; refine ⟨hself, ?_⟩; simp [f, hself, mkReal]
    · right; refine ⟨s, hs, ?_⟩; simp [f, hs, mkReal]
  have hf_inv : Function.Involutive f := by
    intro x
    cases x with
    | inl p => simp [f, padMate_padMate]
    | inr r =>
      rcases hf_real r with ⟨_, hfr⟩ | ⟨s, hs, hfr⟩
      · rw [hfr]; exact hfr
      · rw [hfr]
        have hinv : μ.val (mkReal s) = mkReal r := by rw [← hs, μ.2]
        simp [f, hinv, mkReal]
  let μBase : Matching (V φ k) := ⟨hf_inv.toPerm _, hf_inv⟩
  have hBase_acc : IsAcceptable (graphInc φ hk) μBase := by
    intro x
    cases x with
    | inl p =>
      right
      change (graphInc φ hk).Adj (Sum.inl p) (Sum.inl (padMate p))
      exact hv.pad_mate_adj p
    | inr r =>
      rcases hf_real r with ⟨_, hfr⟩ | ⟨s, hs, hfr⟩
      · exact Or.inl hfr
      · by_cases hsr : s = r
        · exact Or.inl (by change f (Sum.inr r) = Sum.inr r; rw [hfr, hsr])
        · right
          change (graphInc φ hk).Adj (Sum.inr r) (f (Sum.inr r))
          rw [hfr]
          have hadj_deg : (degNPGraph φ hk).Adj (mkReal r) (mkReal s) := by
            rcases hμ.1 (mkReal r) with hself | hadj
            · rw [hs] at hself; exact absurd (mkReal_injective hself) hsr
            · rwa [hs] at hadj
          exact (degNPAdj_real_real_iff φ hk r s).mp hadj_deg
  have hBase_stable : IsKStable (graphInc φ hk) (profileInc φ hk).rank k μBase := by
    refine ⟨hBase_acc, fun x y hbp => ?_⟩
    rcases hbp with ⟨hadj, hneq, hgx, hgy⟩
    cases x with
    | inl p =>
      have h1 : (profileInc φ hk).rank (Sum.inl p) (μBase.val (Sum.inl p)) = 1 := by
        change (profileInc φ hk).rank (Complexity.mkPad p) (Complexity.mkPad (padMate p)) = 1
        exact hv.pad_mate_rank p
      have hpos : 0 < (profileInc φ hk).rank (Sum.inl p) y := hv.rank_pos (Sum.inl p) y hadj
      omega
    | inr r =>
      cases y with
      | inl p =>
        have h1 : (profileInc φ hk).rank (Sum.inl p) (μBase.val (Sum.inl p)) = 1 := by
          change (profileInc φ hk).rank (Complexity.mkPad p) (Complexity.mkPad (padMate p)) = 1
          exact hv.pad_mate_rank p
        have hpos : 0 < (profileInc φ hk).rank (Sum.inl p) (Sum.inr r) :=
          hv.rank_pos (Sum.inl p) (Sum.inr r) hadj.symm
        omega
      | inr s =>
        have hadj_deg : (degNPGraph φ hk).Adj (mkReal r) (mkReal s) :=
          (degNPAdj_real_real_iff φ hk r s).mpr hadj
        have hshift_rs := degNPRank_real_real_shift φ hk hadj
        have hshift_sr := degNPRank_real_real_shift φ hk hadj.symm
        have hgain_r : (degNPProfile φ hk).rank (mkReal r) (mkReal s) + k ≤
            (degNPProfile φ hk).rank (mkReal r) (μ.val (mkReal r)) := by
          rcases hf_real r with ⟨hself, _⟩ | ⟨r', hr', hfr⟩
          · rw [hself]; exact hshift_rs.2.2
          · by_cases hrr' : r' = r
            · rw [hr', hrr']; exact hshift_rs.2.2
            · have hadj_rr' : (graphInc φ hk).Adj (Sum.inr r) (Sum.inr r') := by
                rcases hμ.1 (mkReal r) with hself | hadj'
                · rw [hr'] at hself; exact absurd (mkReal_injective hself) hrr'
                · rw [hr'] at hadj'; exact (degNPAdj_real_real_iff φ hk r r').mp hadj'
              have hshift_rr' := degNPRank_real_real_shift φ hk hadj_rr'
              change (profileInc φ hk).rank (Sum.inr r) (Sum.inr s) + k ≤
                (profileInc φ hk).rank (Sum.inr r) (f (Sum.inr r)) at hgx
              rw [hfr] at hgx
              rw [hr', hshift_rs.1, hshift_rr'.1]; omega
        have hgain_s : (degNPProfile φ hk).rank (mkReal s) (mkReal r) + k ≤
            (degNPProfile φ hk).rank (mkReal s) (μ.val (mkReal s)) := by
          rcases hf_real s with ⟨hself, _⟩ | ⟨s', hs', hfs⟩
          · rw [hself]; exact hshift_sr.2.2
          · by_cases hss' : s' = s
            · rw [hs', hss']; exact hshift_sr.2.2
            · have hadj_ss' : (graphInc φ hk).Adj (Sum.inr s) (Sum.inr s') := by
                rcases hμ.1 (mkReal s) with hself | hadj'
                · rw [hs'] at hself; exact absurd (mkReal_injective hself) hss'
                · rw [hs'] at hadj'; exact (degNPAdj_real_real_iff φ hk s s').mp hadj'
              have hshift_ss' := degNPRank_real_real_shift φ hk hadj_ss'
              change (profileInc φ hk).rank (Sum.inr s) (Sum.inr r) + k ≤
                (profileInc φ hk).rank (Sum.inr s) (f (Sum.inr s)) at hgy
              rw [hfs] at hgy
              rw [hs', hshift_sr.1, hshift_ss'.1]; omega
        have hneq_deg : μ.val (mkReal r) ≠ mkReal s := by
          intro h
          apply hneq
          change f (Sum.inr r) = Sum.inr s
          simp [f, h, mkReal]
        exact hμ.2 (mkReal r) (mkReal s) ⟨hadj_deg, hneq_deg, hgain_r, hgain_s⟩
  exact validRank_sound hk hv hBase_stable


/-! ## Section 4: Four-Stage Constructive Weak Convergence (`WeakConverges` when `φ.Satisfiable`)

Given `hk : 2 ≤ k` and `φ.Satisfiable`, starting from any acceptable matching `μ₀` of
`(degNPGraph φ hk1, (degNPProfile φ hk1).rank)`:
* **Stage 1 (`stage1_lock_all_pads`)**: Lock every private `K_{2k-1,2k-1}` pad pool internally
  using `padPool_stage1_lock`, establishing `PadsLocked` (which is preserved by all subsequent
  non-pad moves and prevents any pad from participating in a blocking pair).
* **Stage 2 (`stage2_all_vr_or_stable`)**: Normalize every cleaner `C(j)` in one pass to
  `IsVR` or `IsSleep`. If all cleaners are `IsSleep`, either the matching is already `k`-stable
  or we wake one cleaner from a single real vertex (possibly after one real-real move) and
  propagate `IsVR` around the cleaner ring.
* **Stage 3 (`stage3_vacuum_all_reals`)**: With all cleaners `IsVR`, vacuum every matched real
  vertex using its own private cleaner `C(ringOfReal φ r)`, reaching the all-real-single state.
* **Stage 4 (`stage4_rebuild_and_close`)**: Rebuild the real-vertex edges of a `k`-stable matching
  `μBase` of `Complexity.NPComplete.profileInc` (from `validRank_complete`), then close every
  cleaner via `(r₀(j), r₁(j))`, yielding a `k`-stable matching of `degNPGraph`.
-/

/-- Stage-1 invariant: every private `K_{2k-1,2k-1}` pad pool is matched internally across sides
and has no internal `k`-blocking pair. -/
private def PadsLocked (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (μ : Matching (DegNPV φ k)) : Prop :=
  (∀ (u : NonPadV φ) (p : LocalPad k), ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkPad u p) = mkPad u q) ∧
  (∀ (u : NonPadV φ) (p q : LocalPad k),
    ¬ IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ (mkPad u p) (mkPad u q))

private theorem PadsLocked.no_ext {φ : Formula} {k : ℕ} {hk : 1 ≤ k} {μ : Matching (DegNPV φ k)}
    (hl : PadsLocked φ hk μ) (u v : NonPadV φ) (p : LocalPad k) :
    μ.val (mkNP u) ≠ mkPad v p := by
  intro heq
  obtain ⟨q, _, hq⟩ := hl.1 v p
  have h1 : μ.val (mkPad v p) = mkNP u := by rw [← heq, μ.2]
  rw [h1] at hq; cases hq

/-- Any blocking move between two non-pad vertices leaves every pad's partner unchanged,
hence preserves `PadsLocked`. -/
private theorem PadsLocked.of_nonpad_move {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (DegNPV φ k)} (hl : PadsLocked φ hk μ)
    {u v : NonPadV φ} (hne : mkNP (k := k) u ≠ mkNP v) (hneq : μ.val (mkNP u) ≠ mkNP v) :
    PadsLocked φ hk (blockingMove μ hne hneq) := by
  have hpad_eq : ∀ (w : NonPadV φ) (p : LocalPad k),
      (blockingMove μ hne hneq).val (mkPad w p) = μ.val (mkPad w p) := by
    intro w p
    apply blockingMove_apply_other μ hne hneq
    · intro h; cases h
    · intro h; cases h
    · intro h; exact hl.no_ext u w p h.symm
    · intro h; exact hl.no_ext v w p h.symm
  refine ⟨fun w p => ?_, fun w p q hbp => ?_⟩
  · obtain ⟨q, hqb, hq⟩ := hl.1 w p
    exact ⟨q, hqb, (hpad_eq w p).trans hq⟩
  · apply hl.2 w p q
    rcases hbp with ⟨hadj, hneq', hgp, hgq⟩
    rw [hpad_eq w p] at hneq' hgp
    rw [hpad_eq w q] at hgq
    exact ⟨hadj, hneq', hgp, hgq⟩

/-- Under `PadsLocked`, no blocking pair can involve any pad vertex. -/
private theorem PadsLocked.no_pad_bp {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (DegNPV φ k)} (hl : PadsLocked φ hk μ)
    (u : NonPadV φ) (p : LocalPad k) (y : DegNPV φ k) :
    ¬ IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ (mkPad u p) y := by
  intro hbp
  rcases (degNPAdj_pad_iff φ hk u p y).mp hbp.1 with ⟨q, _, rfl⟩ | ⟨hatt, rfl⟩
  · exact hl.2 u p q hbp
  · obtain ⟨q, hqb, hq⟩ := hl.1 u p
    have hown : (degNPProfile φ hk).rank (mkPad u p) (mkNP u) = 2 * k :=
      degNPRank_pad_owner φ hk u p hatt
    have hint : (degNPProfile φ hk).rank (mkPad u p) (μ.val (mkPad u p)) =
        padPos k hk p.1 q.1 + 1 := by
      rw [hq]
      have h1 := degNPRank_pad_opp φ hk u p.1 q.1 p.2
      rwa [← hqb] at h1
    have hlt := padPos_lt hk p.1 q.1
    have hgp := hbp.2.2.1
    rw [hown, hint] at hgp
    omega

/-- Symmetry helper: a blocking move on two non-pad vertices gives a `KBlockingStep` and
preserves `IsAcceptable` and `PadsLocked`. -/
private theorem nonpad_step_preserve {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hl : PadsLocked φ hk μ) {u v : NonPadV φ}
    (hbp : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ (mkNP u) (mkNP v)) :
    let μ' := blockingMove μ ((degNPGraph φ hk).ne_of_adj hbp.1) hbp.2.1
    KBlockingStep (degNPGraph φ hk) (degNPProfile φ hk).rank k μ μ' ∧
      IsAcceptable (degNPGraph φ hk) μ' ∧ PadsLocked φ hk μ' := by
  have hne := (degNPGraph φ hk).ne_of_adj hbp.1
  refine ⟨⟨hacc, mkNP u, mkNP v, hbp, rfl⟩,
    blockingMove_isAcceptable hacc hbp.1 hbp.2.1,
    hl.of_nonpad_move hne hbp.2.1⟩

/-- **Stage 1 (`stage1_lock_all_pads`)**: From any acceptable matching `μ₀`, we can reach an
acceptable matching `μ₁` satisfying `PadsLocked φ hk μ₁`. -/
theorem stage1_lock_all_pads (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (μ₀ : Matching (DegNPV φ k)) (hacc₀ : IsAcceptable (degNPGraph φ hk) μ₀) :
    ∃ μ₁ : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₀ μ₁ ∧
      IsAcceptable (degNPGraph φ hk) μ₁ ∧
      PadsLocked φ hk μ₁ := by
  -- Induct on any list `L : List (NonPadV φ)` of non-pad owners whose pad pools we lock one by one.
  have hlist : ∀ (L : List (NonPadV φ)),
      ∃ μ : Matching (DegNPV φ k),
        KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₀ μ ∧
        IsAcceptable (degNPGraph φ hk) μ ∧
        (∀ u ∈ L, ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkPad u p) = mkPad u q) ∧
        (∀ u ∈ L, ∀ p q : LocalPad k,
          ¬ IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ (mkPad u p) (mkPad u q)) := by
    intro L
    induction L with
    | nil => exact ⟨μ₀, .refl, hacc₀, fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩
    | cons u rest ih =>
      obtain ⟨μ, hreach, hacc, hint, hnobp⟩ := ih
      by_cases hu : u ∈ rest
      · refine ⟨μ, hreach, hacc, ?_, ?_⟩
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hr
          · exact hint w hu
          · exact hint w hr
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hr
          · exact hnobp w hu
          · exact hnobp w hr
      · obtain ⟨μ', hreach', hint_u, hnobp_u, hpres, _⟩ :=
          padPool_stage1_lock hk (mkPad u)
            (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)
            hacc
            (fun i j b => (degNPAdj_pad_iff φ hk u (i, b) (mkPad u (j, !b))).mpr (Or.inl ⟨(j, !b), rfl, rfl⟩))
            (fun i j b => degNPRank_pad_opp φ hk u i j b)
            (fun p q hadj => by
              rcases (degNPAdj_pad_iff φ hk u p (mkPad u q)).mp hadj with ⟨r, hrb, hr⟩ | ⟨_, hEq⟩
              · have hqr : q = r := (Prod.mk.inj (Sum.inr.inj hr)).2
                rw [hqr, hrb]
              · cases hEq)
            (fun p => degNPRank_pad_self_ge φ hk u p)
            (fun p x hadj hnot => degNPRank_pad_ext_ge φ hk u p (Or.inr hadj) (fun q _ => hnot q))
        have hacc' : IsAcceptable (degNPGraph φ hk) μ' := by
          have hacc_reach : ∀ {σ₁ σ₂},
              KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k σ₁ σ₂ →
              IsAcceptable (degNPGraph φ hk) σ₁ → IsAcceptable (degNPGraph φ hk) σ₂ := by
            intro σ₁ σ₂ hr; induction hr with
            | refl => exact id
            | tail _ hs _ => exact fun _ => hs.isAcceptable_right
          exact hacc_reach hreach' hacc
        have hpres_rest : ∀ w ∈ rest, ∀ p : LocalPad k, μ'.val (mkPad w p) = μ.val (mkPad w p) := by
          intro w hw p
          have hwu : w ≠ u := fun h => hu (h ▸ hw)
          obtain ⟨q, _, hq⟩ := hint w hw p
          apply hpres (mkPad w p)
          · intro r heq; exact hwu (Prod.mk.inj (Sum.inr.inj heq)).1
          · intro r heq; rw [hq] at heq; exact hwu (Prod.mk.inj (Sum.inr.inj heq)).1
        refine ⟨μ', hreach.trans hreach', hacc', ?_, ?_⟩
        · intro w hw p
          rcases List.mem_cons.mp hw with rfl | hr
          · exact hint_u p
          · obtain ⟨q, hqb, hq⟩ := hint w hr p
            exact ⟨q, hqb, (hpres_rest w hr p).trans hq⟩
        · intro w hw p q hbp
          rcases List.mem_cons.mp hw with rfl | hr
          · exact hnobp_u p q hbp
          · apply hnobp w hr p q
            rcases hbp with ⟨hadj, hneq, hgp, hgq⟩
            rw [hpres_rest w hr p] at hneq hgp
            rw [hpres_rest w hr q] at hgq
            exact ⟨hadj, hneq, hgp, hgq⟩
  obtain ⟨μ₁, hreach, hacc₁, hint₁, hnobp₁⟩ := hlist (Finset.univ : Finset (NonPadV φ)).toList
  exact ⟨μ₁, hreach, hacc₁,
    fun u p => hint₁ u (Finset.mem_toList.mpr (Finset.mem_univ u)) p,
    fun u p q => hnobp₁ u (Finset.mem_toList.mpr (Finset.mem_univ u)) p q⟩


/-! ### Stage 2a: Cleaner State Predicates & Local Normalization (`normalize_all_cleaners`) -/

/-- Cleaner `C(j)` is vacuum-ready: `r₀(j)` and `r₁(j)` are single, `r₂(j) ↔ r₃(j)`. -/
private def IsVR (φ : Formula) {k : ℕ} (μ : Matching (DegNPV φ k)) (j : Fin (ringLen φ)) : Prop :=
  μ.val (mkCln j 0) = mkCln j 0 ∧
  μ.val (mkCln j 1) = mkCln j 1 ∧
  μ.val (mkCln j 2) = mkCln j 3

/-- Cleaner `C(j)` is sleeping (closed): `r₀(j) ↔ r₁(j)` and `r₂(j) ↔ r₃(j)`. -/
private def IsSleep (φ : Formula) {k : ℕ} (μ : Matching (DegNPV φ k)) (j : Fin (ringLen φ)) : Prop :=
  μ.val (mkCln j 0) = mkCln j 1 ∧
  μ.val (mkCln j 2) = mkCln j 3

private theorem mkCln_ne_of_ne_idx {φ : Formula} {k : ℕ} {j : Fin (ringLen φ)} {a b : Fin 4}
    (h : a ≠ b) : mkCln (k := k) j a ≠ mkCln j b := fun heq =>
  h (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj heq))).2

private theorem mkCln_ne_of_ne_ring {φ : Formula} {k : ℕ} {j j' : Fin (ringLen φ)} {a b : Fin 4}
    (h : j ≠ j') : mkCln (k := k) j a ≠ mkCln j' b := fun heq =>
  h (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj heq))).1

/-- A blocking move between two vertices of `C(j)` leaves unchanged any vertex `x ∉ C(j)`
whose partner `μ(x)` is also outside `C(j)`. -/
private theorem cln_move_preserves_outside {φ : Formula} {k : ℕ} {μ : Matching (DegNPV φ k)}
    {j : Fin (ringLen φ)} {a b : Fin 4}
    (hne : mkCln (k := k) j a ≠ mkCln j b) (hneq : μ.val (mkCln j a) ≠ mkCln j b)
    {x : DegNPV φ k} (hx : ∀ q : Fin 4, x ≠ mkCln j q) (hmx : ∀ q : Fin 4, μ.val x ≠ mkCln j q) :
    (blockingMove μ hne hneq).val x = μ.val x := by
  apply blockingMove_apply_other μ hne hneq (hx a) (hx b)
  · intro h; exact hmx a (by have := congrArg μ.val h; rwa [μ.2] at this)
  · intro h; exact hmx b (by have := congrArg μ.val h; rwa [μ.2] at this)

/-- Any transition preserving every vertex outside `C(j)` whose partner is outside `C(j)`
preserves both `IsVR` and `IsSleep` for every other cleaner `j' ≠ j`. -/
private theorem preserve_other_cln_state {φ : Formula} {k : ℕ} {μ μ' : Matching (DegNPV φ k)}
    {j j' : Fin (ringLen φ)} (hjj' : j' ≠ j)
    (hpres : ∀ x, (∀ q : Fin 4, x ≠ mkCln j q) → (∀ q : Fin 4, μ.val x ≠ mkCln j q) → μ'.val x = μ.val x) :
    (IsVR φ μ j' → IsVR φ μ' j') ∧ (IsSleep φ μ j' → IsSleep φ μ' j') := by
  have hout : ∀ a : Fin 4, ∀ q : Fin 4, mkCln (k := k) j' a ≠ mkCln j q :=
    fun a q => mkCln_ne_of_ne_ring hjj'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hpres _ (hout 0) (by rw [h.1]; exact hout 0), h.1]
    · rw [hpres _ (hout 1) (by rw [h.2.1]; exact hout 1), h.2.1]
    · rw [hpres _ (hout 2) (by rw [h.2.2]; exact hout 3), h.2.2]
  · refine ⟨?_, ?_⟩
    · rw [hpres _ (hout 0) (by rw [h.1]; exact hout 1), h.1]
    · rw [hpres _ (hout 2) (by rw [h.2]; exact hout 3), h.2]

/-- Exhaustive non-pad partner cases for `r₁(j)` when pads are locked. -/
private theorem degNP_cln1_partner_cases (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hnopad : ∀ (u v : NonPadV φ) (a : LocalPad k), μ.val (mkNP u) ≠ mkPad v a)
    (j : Fin (ringLen φ)) :
    μ.val (mkCln j 1) = mkCln j 2 ∨
    μ.val (mkCln j 1) = mkReal (realOfRing φ j) ∨
    μ.val (mkCln j 1) = mkCln (ringPrev φ j) 0 ∨
    μ.val (mkCln j 1) = mkCln j 0 ∨
    μ.val (mkCln j 1) = mkCln j 1 := by
  rcases hacc (mkCln j 1) with hself | hadj
  · exact Or.inr (Or.inr (Or.inr (Or.inr hself)))
  · change μ.val (mkCln j 1) ∈ degNPPref φ hk (mkCln j 1) at hadj
    have hnotp : ∀ ls, μ.val (mkCln j 1) ∉ priv (Sum.inl (j, 1)) ls := by
      intro ls hm; obtain ⟨a, _, ha⟩ := mem_priv_iff.mp hm
      exact hnopad (Sum.inl (j, 1)) (Sum.inl (j, 1)) a ha
    simp only [degNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnotp] at hadj
    rcases hadj with ((h2 | (hr | hp)) | h0)
    · exact Or.inl h2
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))

/-- From `μ(r₃(j)) = r₀(j)` (under `PadsLocked`), 2 or 3 moves strictly inside `C(j)` reach
`IsVR μ' j` while preserving `PadsLocked` and every vertex outside `C(j)` whose partner is outside `C(j)`. -/
private theorem cln_reset_from_30 (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hl : PadsLocked φ hk μ) (j : Fin (ringLen φ)) (h30 : μ.val (mkCln j 3) = mkCln j 0) :
    ∃ μ' : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ μ' ∧
      IsAcceptable (degNPGraph φ hk) μ' ∧
      PadsLocked φ hk μ' ∧
      IsVR φ μ' j ∧
      (∀ x, (∀ q : Fin 4, x ≠ mkCln j q) → (∀ q : Fin 4, μ.val x ≠ mkCln j q) → μ'.val x = μ.val x) := by
  -- Step A: ensure `μ₁(r₃(j)) = r₀(j)` AND `μ₁(r₁(j)) = r₂(j)`.
  have hstepA : ∃ μ₁ : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ μ₁ ∧
      IsAcceptable (degNPGraph φ hk) μ₁ ∧
      PadsLocked φ hk μ₁ ∧
      μ₁.val (mkCln j 3) = mkCln j 0 ∧
      μ₁.val (mkCln j 1) = mkCln j 2 ∧
      (∀ x, (∀ q : Fin 4, x ≠ mkCln j q) → (∀ q : Fin 4, μ.val x ≠ mkCln j q) → μ₁.val x = μ.val x) := by
    by_cases h12 : μ.val (mkCln j 1) = mkCln j 2
    · exact ⟨μ, .refl, hacc, hl, h30, h12, fun _ _ _ => rfl⟩
    · -- `(r₁(j), r₂(j))` is a `k`-blocking pair since `r₂(j)` is single and `r₁(j) ≠ r₂(j)`!
      have h03 : μ.val (mkCln j 0) = mkCln j 3 := by rw [← h30, μ.2]
      have h2self : μ.val (mkCln j 2) = mkCln j 2 := by
        rcases degNP_cln2_partner_cases φ hk hacc hl.no_ext j with h3 | h0 | h1 | hs
        · exfalso; have := by rw [← h3, μ.2] at h30; exact h30
          exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 0) this
        · exfalso; have := by rw [← h0, μ.2] at h03; exact h03
          exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 3) this
        · exfalso; exact h12 (by rw [← h1, μ.2])
        · exact hs
      have hr1_ge : (degNPProfile φ hk).rank (mkCln j 1) (mkCln j 2) + k ≤
          (degNPProfile φ hk).rank (mkCln j 1) (μ.val (mkCln j 1)) := by
        rw [degNPRank_cln1_r2 φ hk j]
        rcases degNP_cln1_partner_cases φ hk hacc hl.no_ext j with hc2 | hcr | hcp | hc0 | hcs
        · exact absurd hc2 h12
        · rw [hcr, degNPRank_cln1_real φ hk j]; omega
        · rw [hcp, degNPRank_cln1_prev φ hk j]; omega
        · rw [hc0, degNPRank_cln1_r0 φ hk j]; omega
        · rw [hcs, degNPRank_cln1_self φ hk j]; omega
      have hbp12 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ
          (mkNP (Sum.inl (j, 1))) (mkNP (Sum.inl (j, 2))) := by
        refine ⟨by change mkCln j 2 ∈ degNPPref φ hk (mkCln j 1); simp [degNPPref], h12, hr1_ge, ?_⟩
        rw [h2self, degNPRank_cln2_r1 φ hk j, degNPRank_cln2_self φ hk j]; omega
      obtain ⟨hst, hacc1, hl1⟩ := nonpad_step_preserve hacc hl hbp12
      let μ₁ := blockingMove μ ((degNPGraph φ hk).ne_of_adj hbp12.1) hbp12.2.1
      have hne_10 : μ.val (mkCln j 1) ≠ mkCln j 0 := fun h => by
        have := by rw [← h, μ.2] at h03; exact h03
        exact mkCln_ne_of_ne_idx (by decide : (1 : Fin 4) ≠ 3) this
      have hne_13 : μ.val (mkCln j 1) ≠ mkCln j 3 := fun h => by
        have := by rw [← h, μ.2] at h30; exact h30
        exact mkCln_ne_of_ne_idx (by decide : (1 : Fin 4) ≠ 0) this
      have h30' : μ₁.val (mkCln j 3) = mkCln j 0 := by
        have h := blockingMove_apply_other μ ((degNPGraph φ hk).ne_of_adj hbp12.1) hbp12.2.1
          (mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 1))
          (mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 2))
          hne_13.symm (by rw [h2self]; exact mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 2))
        exact h.trans h30
      refine ⟨μ₁, Relation.ReflTransGen.single hst, hacc1, hl1, h30',
        blockingMove_apply_left μ _ _, fun x hx hmx => cln_move_preserves_outside _ _ hx hmx⟩
  obtain ⟨μ₁, hr₁, hacc₁, hl₁, h30₁, h12₁, hpres₁⟩ := hstepA
  have h03₁ : μ₁.val (mkCln j 0) = mkCln j 3 := by rw [← h30₁, μ₁.2]
  have h21₁ : μ₁.val (mkCln j 2) = mkCln j 1 := by rw [← h12₁, μ₁.2]
  -- Step B: fire `(r₀(j), r₂(j))` → `r₀(j) ↔ r₂(j)`, `r₁(j)` single, `r₃(j)` single!
  have hbp02 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁
      (mkNP (Sum.inl (j, 0))) (mkNP (Sum.inl (j, 2))) := by
    refine ⟨by change mkCln j 2 ∈ degNPPref φ hk (mkCln j 0); simp [degNPPref], ?_, ?_, ?_⟩
    · rw [h03₁]; exact mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 2)
    · rw [h03₁, degNPRank_cln0_r2 φ hk j, degNPRank_cln0_r3 φ hk j]; omega
    · rw [h21₁, degNPRank_cln2_r0 φ hk j, degNPRank_cln2_r1 φ hk j]; omega
  obtain ⟨hst2, hacc₂, hl₂⟩ := nonpad_step_preserve hacc₁ hl₁ hbp02
  let μ₂ := blockingMove μ₁ ((degNPGraph φ hk).ne_of_adj hbp02.1) hbp02.2.1
  have h02₂ : μ₂.val (mkCln j 0) = mkCln j 2 := blockingMove_apply_left μ₁ _ _
  have h20₂ : μ₂.val (mkCln j 2) = mkCln j 0 := blockingMove_apply_right μ₁ _ _
  have h1self₂ : μ₂.val (mkCln j 1) = mkCln j 1 := by
    change blockingMoveFun μ₁ (mkCln j 0) (mkCln j 2) (mkCln j 1) = mkCln j 1
    simp [blockingMoveFun, h21₁, mkCln_ne_of_ne_idx (by decide : (1 : Fin 4) ≠ 0),
      mkCln_ne_of_ne_idx (by decide : (1 : Fin 4) ≠ 2)]
  have h3self₂ : μ₂.val (mkCln j 3) = mkCln j 3 := by
    change blockingMoveFun μ₁ (mkCln j 0) (mkCln j 2) (mkCln j 3) = mkCln j 3
    simp [blockingMoveFun, h03₁, mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 0),
      mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 2)]
  -- Step C: fire `(r₂(j), r₃(j))` → `r₂(j) ↔ r₃(j)`, `r₀(j)` single, `r₁(j)` single (`IsVR`)!
  have hbp23 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₂
      (mkNP (Sum.inl (j, 2))) (mkNP (Sum.inl (j, 3))) := by
    refine ⟨by change mkCln j 3 ∈ degNPPref φ hk (mkCln j 2); simp [degNPPref], ?_, ?_, ?_⟩
    · rw [h20₂]; exact mkCln_ne_of_ne_idx (by decide : (0 : Fin 4) ≠ 3)
    · rw [h20₂, degNPRank_cln2_r3 φ hk j, degNPRank_cln2_r0 φ hk j]; omega
    · rw [h3self₂, degNPRank_cln3_r2 φ hk j, degNPRank_cln3_self φ hk j]; omega
  obtain ⟨hst3, hacc₃, hl₃⟩ := nonpad_step_preserve hacc₂ hl₂ hbp23
  let μ₃ := blockingMove μ₂ ((degNPGraph φ hk).ne_of_adj hbp23.1) hbp23.2.1
  have h23₃ : μ₃.val (mkCln j 2) = mkCln j 3 := blockingMove_apply_left μ₂ _ _
  have h0self₃ : μ₃.val (mkCln j 0) = mkCln j 0 := by
    change blockingMoveFun μ₂ (mkCln j 2) (mkCln j 3) (mkCln j 0) = mkCln j 0
    simp [blockingMoveFun, h20₂, mkCln_ne_of_ne_idx (by decide : (0 : Fin 4) ≠ 2),
      mkCln_ne_of_ne_idx (by decide : (0 : Fin 4) ≠ 3)]
  have h1self₃ : μ₃.val (mkCln j 1) = mkCln j 1 := by
    have h := blockingMove_apply_other μ₂ ((degNPGraph φ hk).ne_of_adj hbp23.1) hbp23.2.1
      (mkCln_ne_of_ne_idx (by decide : (1 : Fin 4) ≠ 2))
      (mkCln_ne_of_ne_idx (by decide : (1 : Fin 4) ≠ 3))
      (by rw [h20₂]; exact mkCln_ne_of_ne_idx (by decide : (1 : Fin 4) ≠ 0))
      (by rw [h3self₂]; exact mkCln_ne_of_ne_idx (by decide : (1 : Fin 4) ≠ 3))
    exact h.trans h1self₂
  refine ⟨μ₃, (hr₁.tail hst2).tail hst3, hacc₃, hl₃, ⟨h0self₃, h1self₃, h23₃⟩, ?_⟩
  intro x hx hmx
  have h1 : μ₁.val x = μ.val x := hpres₁ x hx hmx
  have h2 : μ₂.val x = μ₁.val x := cln_move_preserves_outside _ _ hx (by rw [h1]; exact hmx)
  have h3 : μ₃.val x = μ₂.val x := cln_move_preserves_outside _ _ hx (by rw [h2, h1]; exact hmx)
  rw [h3, h2, h1]

/-- Local cleaner normalization: from any acceptable `μ` with `PadsLocked`, moves strictly inside
`C(j)` reach `IsVR μ' j ∨ IsSleep μ' j`, preserving every vertex outside `C(j)` whose partner
is outside `C(j)`. -/
private theorem normalize_cln (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hl : PadsLocked φ hk μ) (j : Fin (ringLen φ)) :
    ∃ μ' : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ μ' ∧
      IsAcceptable (degNPGraph φ hk) μ' ∧
      PadsLocked φ hk μ' ∧
      (IsVR φ μ' j ∨ IsSleep φ μ' j) ∧
      (∀ x, (∀ q : Fin 4, x ≠ mkCln j q) → (∀ q : Fin 4, μ.val x ≠ mkCln j q) → μ'.val x = μ.val x) := by
  -- Helper: from `μ₁(r₃(j)) = r₂(j)`, reach `IsVR ∨ IsSleep`.
  have hfrom32 : ∀ (μ₁ : Matching (DegNPV φ k)),
      IsAcceptable (degNPGraph φ hk) μ₁ → PadsLocked φ hk μ₁ →
      μ₁.val (mkCln j 3) = mkCln j 2 →
      ∃ μ' : Matching (DegNPV φ k),
        KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁ μ' ∧
        IsAcceptable (degNPGraph φ hk) μ' ∧
        PadsLocked φ hk μ' ∧
        (IsVR φ μ' j ∨ IsSleep φ μ' j) ∧
        (∀ x, (∀ q : Fin 4, x ≠ mkCln j q) → (∀ q : Fin 4, μ₁.val x ≠ mkCln j q) → μ'.val x = μ₁.val x) := by
    intro μ₁ hacc₁ hl₁ h32
    have h23 : μ₁.val (mkCln j 2) = mkCln j 3 := by rw [← h32, μ₁.2]
    by_cases h01 : μ₁.val (mkCln j 0) = mkCln j 1
    · exact ⟨μ₁, .refl, hacc₁, hl₁, Or.inr ⟨h01, h23⟩, fun _ _ _ => rfl⟩
    · -- Since `r₂(j) ↔ r₃(j)` and `μ₁(r₀(j)) ≠ r₁(j)`, `r₀(j)` has rank ≥ `2k + 2`,
      -- so `(r₃(j), r₀(j))` is a `k`-blocking pair!
      have hr0_ge : (degNPProfile φ hk).rank (mkCln j 0) (mkCln j 3) + k ≤
          (degNPProfile φ hk).rank (mkCln j 0) (μ₁.val (mkCln j 0)) := by
        rw [degNPRank_cln0_r3 φ hk j]
        rcases degNP_cln0_partner_cases φ hk hacc₁ hl₁.no_ext j with hc1 | hc2 | hc3 | hcr | hcn | hcs
        · exact absurd hc1 h01
        · exfalso; have := by rw [← hc2, μ₁.2] at h23; exact h23
          exact mkCln_ne_of_ne_idx (by decide : (0 : Fin 4) ≠ 3) this
        · exfalso; have := by rw [← hc3, μ₁.2] at h32; exact h32
          exact mkCln_ne_of_ne_idx (by decide : (0 : Fin 4) ≠ 2) this
        · rw [hcr, degNPRank_cln0_real φ hk j]; omega
        · rw [hcn, degNPRank_cln0_next φ hk j]; omega
        · rw [hcs, degNPRank_cln0_self φ hk j]; omega
      have hbp30 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁
          (mkNP (Sum.inl (j, 3))) (mkNP (Sum.inl (j, 0))) := by
        refine ⟨by change mkCln j 0 ∈ degNPPref φ hk (mkCln j 3); simp [degNPPref], ?_, ?_, hr0_ge⟩
        · rw [h32]; exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 0)
        · rw [h32, degNPRank_cln3_r0 φ hk j, degNPRank_cln3_r2 φ hk j]; omega
      obtain ⟨hst, hacc₂, hl₂⟩ := nonpad_step_preserve hacc₁ hl₁ hbp30
      let μ₂ := blockingMove μ₁ ((degNPGraph φ hk).ne_of_adj hbp30.1) hbp30.2.1
      have h30₂ : μ₂.val (mkCln j 3) = mkCln j 0 := blockingMove_apply_left μ₁ _ _
      obtain ⟨μ', hr', hacc', hl', hvr', hpres'⟩ := cln_reset_from_30 φ hk hacc₂ hl₂ j h30₂
      refine ⟨μ', (Relation.ReflTransGen.single hst).trans hr', hacc', hl', Or.inl hvr', ?_⟩
      intro x hx hmx
      have h1 : μ₂.val x = μ₁.val x := cln_move_preserves_outside _ _ hx hmx
      have h2 : μ'.val x = μ₂.val x := hpres' x hx (by rw [h1]; exact hmx)
      exact h2.trans h1
  -- Case split on `μ.val (mkCln j 3)`!
  rcases degNP_cln3_partner_cases φ hk hacc hl.no_ext j with h30 | h32 | h3self
  · obtain ⟨μ', hr', hacc', hl', hvr', hpres'⟩ := cln_reset_from_30 φ hk hacc hl j h30
    exact ⟨μ', hr', hacc', hl', Or.inl hvr', hpres'⟩
  · exact hfrom32 μ hacc hl h32
  · -- `r₃(j)` is single: fire `(r₂(j), r₃(j))` → `μ₁(r₃(j)) = r₂(j)`, then call `hfrom32`!
    have h2ne3 : μ.val (mkCln j 2) ≠ mkCln j 3 := fun h => by
      have h1 : mkCln (k := k) j 2 = mkCln j 3 := by rw [← h3self]; rw [← h, μ.2]
      exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 3) h1
    have hr2_ge : (degNPProfile φ hk).rank (mkCln j 2) (mkCln j 3) + k ≤
        (degNPProfile φ hk).rank (mkCln j 2) (μ.val (mkCln j 2)) := by
      rw [degNPRank_cln2_r3 φ hk j]
      rcases degNP_cln2_partner_cases φ hk hacc hl.no_ext j with hc3 | hc0 | hc1 | hcs
      · exact absurd hc3 h2ne3
      · rw [hc0, degNPRank_cln2_r0 φ hk j]; omega
      · rw [hc1, degNPRank_cln2_r1 φ hk j]; omega
      · rw [hcs, degNPRank_cln2_self φ hk j]; omega
    have hbp23 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ
        (mkNP (Sum.inl (j, 2))) (mkNP (Sum.inl (j, 3))) := by
      refine ⟨by change mkCln j 3 ∈ degNPPref φ hk (mkCln j 2); simp [degNPPref], h2ne3, hr2_ge, ?_⟩
      rw [h3self, degNPRank_cln3_r2 φ hk j, degNPRank_cln3_self φ hk j]; omega
    obtain ⟨hst, hacc₁, hl₁⟩ := nonpad_step_preserve hacc hl hbp23
    let μ₁ := blockingMove μ ((degNPGraph φ hk).ne_of_adj hbp23.1) hbp23.2.1
    have h32₁ : μ₁.val (mkCln j 3) = mkCln j 2 := blockingMove_apply_right μ _ _
    obtain ⟨μ', hr', hacc', hl', hst', hpres'⟩ := hfrom32 μ₁ hacc₁ hl₁ h32₁
    refine ⟨μ', (Relation.ReflTransGen.single hst).trans hr', hacc', hl', hst', ?_⟩
    intro x hx hmx
    have h1 : μ₁.val x = μ.val x := cln_move_preserves_outside _ _ hx hmx
    have h2 : μ'.val x = μ₁.val x := hpres' x hx (by rw [h1]; exact hmx)
    exact h2.trans h1

/-- One-pass normalization of all cleaners: from any acceptable `μ₁` with `PadsLocked`, reach `μ₂`
acceptable with `PadsLocked` and `∀ j, IsVR μ₂ j ∨ IsSleep μ₂ j`. -/
private theorem normalize_all_cleaners (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ₁ : Matching (DegNPV φ k)} (hacc₁ : IsAcceptable (degNPGraph φ hk) μ₁)
    (hl₁ : PadsLocked φ hk μ₁) :
    ∃ μ₂ : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁ μ₂ ∧
      IsAcceptable (degNPGraph φ hk) μ₂ ∧
      PadsLocked φ hk μ₂ ∧
      (∀ j : Fin (ringLen φ), IsVR φ μ₂ j ∨ IsSleep φ μ₂ j) := by
  have hlist : ∀ (L : List (Fin (ringLen φ))),
      ∃ μ : Matching (DegNPV φ k),
        KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁ μ ∧
        IsAcceptable (degNPGraph φ hk) μ ∧
        PadsLocked φ hk μ ∧
        (∀ j ∈ L, IsVR φ μ j ∨ IsSleep φ μ j) := by
    intro L
    induction L with
    | nil => exact ⟨μ₁, .refl, hacc₁, hl₁, fun _ h => absurd h List.not_mem_nil⟩
    | cons j rest ih =>
      obtain ⟨μ, hr, hacc, hl, hall⟩ := ih
      by_cases hj : j ∈ rest
      · refine ⟨μ, hr, hacc, hl, fun j' hj' => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hmem
        · exact hall j' hj
        · exact hall j' hmem
      · obtain ⟨μ', hr', hacc', hl', hst_j, hpres⟩ := normalize_cln φ hk hacc hl j
        refine ⟨μ', hr.trans hr', hacc', hl', fun j' hj' => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hmem
        · exact hst_j
        · have hne : j' ≠ j := fun h => hj (h ▸ hmem)
          have hp := preserve_other_cln_state hne hpres
          rcases hall j' hmem with hvr | hsl
          · exact Or.inl (hp.1 hvr)
          · exact Or.inr (hp.2 hsl)
  obtain ⟨μ₂, hr, hacc₂, hl₂, hall⟩ := hlist (Finset.univ : Finset (Fin (ringLen φ))).toList
  exact ⟨μ₂, hr, hacc₂, hl₂, fun j => hall j (Finset.mem_toList.mpr (Finset.mem_univ j))⟩


/-! ### Stage 2b: Ring Helpers, All-Sleep Wake-up, and Ring Propagation (`stage2_all_vr_or_stable`) -/

private theorem ringNext_ne_self {φ : Formula} (h4 : 4 ≤ ringLen φ) (j : Fin (ringLen φ)) :
    ringNext φ j ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [ringNext] at hv
  have hj := j.isLt
  by_cases hlt : j.val + 1 < ringLen φ
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : j.val + 1 = ringLen φ := by omega
    rw [heq, Nat.mod_self] at hv; omega

/-- Any real-real edge has rank at most `k + (realCoreDeg φ k r).length`, strictly below `r₁`. -/
private theorem degNPRank_real_real_le_core (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {r s : RealV φ} (hadj : (degNPGraph φ hk).Adj (mkReal r) (mkReal s)) :
    (degNPProfile φ hk).rank (mkReal r) (mkReal s) ≤ k + (realCoreDeg φ k r).length := by
  have hnot_priv : ∀ (u : NonPadV φ) (ls : List (LocalPad k)), mkReal (k := k) s ∉ priv u ls := by
    intro u ls h; obtain ⟨_, _, h1⟩ := mem_priv_iff.mp h; cases h1
  have hmem : mkReal s ∈ realCoreDeg φ k r := by
    change mkReal s ∈ degNPPref φ hk (mkReal r) at hadj
    simpa [degNPPref, hnot_priv] using hadj
  obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hmem
  have hpref : degNPPref φ hk (mkReal r) =
      ([mkCln (ringOfReal φ r) 0] ++ priv (Sum.inr r) (pbIdx k) ++ l₁) ++
        mkReal s :: (l₂ ++ [mkCln (ringOfReal φ r) 1] ++ priv (Sum.inr r) (p2Idx k)) := by
    simp [degNPPref, hsp, List.append_assoc]
  rw [degNPRank_of_split hk hpref, hsp]
  simp only [priv, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_pbIdx hk]
  omega

/-- Under `PadsLocked` and `∀ j, IsSleep φ μ j`, every real vertex is matched to a real vertex
or is single. -/
private theorem all_sleep_real_partner {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (DegNPV φ k)} (hl : PadsLocked φ hk μ)
    (hsleep : ∀ j : Fin (ringLen φ), IsSleep φ μ j) (r : RealV φ) :
    ∃ s : RealV φ, μ.val (mkReal r) = mkReal s := by
  cases hz : μ.val (mkReal r) with
  | inr p => exact absurd hz (hl.no_ext (Sum.inr r) p.1 p.2)
  | inl np =>
    cases np with
    | inl jq =>
      exfalso
      rcases jq with ⟨j, q⟩
      have hinv : μ.val (mkCln j q) = mkReal r := by
        change μ.val (Sum.inl (Sum.inl (j, q))) = mkReal r; rw [← hz, μ.2]
      have hsl := hsleep j
      fin_cases q
      · change μ.val (mkCln j 0) = mkReal r at hinv; rw [hsl.1] at hinv; cases hinv
      · change μ.val (mkCln j 1) = mkReal r at hinv
        have h10 : μ.val (mkCln j 1) = mkCln j 0 := by rw [← hsl.1, μ.2]
        rw [h10] at hinv; cases hinv
      · change μ.val (mkCln j 2) = mkReal r at hinv; rw [hsl.2] at hinv; cases hinv
      · change μ.val (mkCln j 3) = mkReal r at hinv
        have h32 : μ.val (mkCln j 3) = mkCln j 2 := by rw [← hsl.2, μ.2]
        rw [h32] at hinv; cases hinv
    | inr s => exact ⟨s, rfl⟩

/-- When `PadsLocked` and `∀ j, IsSleep φ μ j`, any `k`-blocking pair `(x, y)` either witnesses a
single real vertex already, or is a real-real pair. -/
private theorem all_sleep_bp_cases {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hl : PadsLocked φ hk μ) (hsleep : ∀ j : Fin (ringLen φ), IsSleep φ μ j)
    {x y : DegNPV φ k}
    (hbp : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ x y) :
    (∃ j₀ : Fin (ringLen φ), μ.val (mkReal (realOfRing φ j₀)) = mkReal (realOfRing φ j₀)) ∨
    (∃ r s : RealV φ, x = mkReal r ∧ y = mkReal s) := by
  have hbp_symm : ∀ {a b}, IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ a b →
      IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ b a := by
    intro a b h
    exact ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, μ.2]), h.2.2.2, h.2.2.1⟩
  -- Helper: if `mkCln j q` participates in a blocking pair with `z`, then `q = 1` and `z = real(j)` is single!
  have hcln_bp : ∀ (j : Fin (ringLen φ)) (q : Fin 4) (z : DegNPV φ k),
      IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ (mkCln j q) z →
      μ.val (mkReal (realOfRing φ j)) = mkReal (realOfRing φ j) := by
    intro j q z hb
    have hpos : 1 ≤ (degNPProfile φ hk).rank (mkCln j q) z := by
      have hm : z ∈ degNPPref φ hk (mkCln j q) := hb.1
      rw [degNPRank_of_mem hk hm]; omega
    have hsl := hsleep j
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by fin_cases q <;> simp) with rfl | rfl | rfl | rfl
    · have hg := hb.2.2.1; rw [hsl.1, degNPRank_cln0_r1 φ hk j] at hg; omega
    · -- `r₁(j)` has `r₀(j)` at rank `2k+2`; check what neighbor `z` can be!
      have hnotp : ∀ ls, z ∉ priv (Sum.inl (j, 1)) ls := by
        intro ls hm; obtain ⟨a, _, rfl⟩ := mem_priv_iff.mp hm
        exact hl.no_pad_bp (Sum.inl (j, 1)) a (mkCln j 1) (hbp_symm hb)
      have hadj : z ∈ degNPPref φ hk (mkCln j 1) := hb.1
      simp only [degNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnotp] at hadj
      rcases hadj with ((rfl | (rfl | rfl)) | rfl)
      · -- `z = r₂(j)`: happy at rank 1!
        have hg := hb.2.2.2
        have hpos2 : 1 ≤ (degNPProfile φ hk).rank (mkCln j 2) (mkCln j 1) := by
          rw [degNPRank_cln2_r1 φ hk j]; omega
        rw [hsl.2, degNPRank_cln2_r3 φ hk j] at hg; omega
      · -- `z = mkReal (realOfRing φ j)`: cannot be matched to another real (rank too good!), hence single!
        obtain ⟨s, hs⟩ := all_sleep_real_partner hl hsleep (realOfRing φ j)
        by_cases heq : s = realOfRing φ j
        · rw [hs, heq]
        · exfalso
          have hadj_rs : (degNPGraph φ hk).Adj (mkReal (realOfRing φ j)) (mkReal s) := by
            rcases hacc (mkReal (realOfRing φ j)) with hself | ha
            · rw [hs] at hself; exact absurd (mkReal_injective hself) heq
            · rwa [hs] at ha
          have hle := degNPRank_real_real_le_core φ hk hadj_rs
          have hg := hb.2.2.2
          have hr1 := degNPRank_real_cln1 φ hk (realOfRing φ j)
          rw [ringOfReal_realOfRing] at hr1
          rw [hs, hr1] at hg; omega
      · -- `z = r₀(prev j)`: happy at rank 1!
        have hg := hb.2.2.2
        have hposp : 1 ≤ (degNPProfile φ hk).rank (mkCln (ringPrev φ j) 0) (mkCln j 1) := by
          rw [degNPRank_of_mem hk hb.1.symm]; omega
        rw [(hsleep (ringPrev φ j)).1, degNPRank_cln0_r1 φ hk (ringPrev φ j)] at hg; omega
      · -- `z = r₀(j)`: already matched to `r₁(j)`!
        exact absurd (by rw [← hsl.1, μ.2]) hb.2.1
    · have hg := hb.2.2.1; rw [hsl.2, degNPRank_cln2_r3 φ hk j] at hg; omega
    · -- `r₃(j)` has `r₂(j)` at rank `k+1`, so only wants `r₀(j)` (which has rank 1)!
      have hnotp : ∀ ls, z ∉ priv (Sum.inl (j, 3)) ls := by
        intro ls hm; obtain ⟨a, _, rfl⟩ := mem_priv_iff.mp hm
        exact hl.no_pad_bp (Sum.inl (j, 3)) a (mkCln j 3) (hbp_symm hb)
      have hadj : z ∈ degNPPref φ hk (mkCln j 3) := hb.1
      simp only [degNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnotp] at hadj
      rcases hadj with rfl | rfl
      · have hg := hb.2.2.2
        rw [hsl.1, degNPRank_cln0_r1 φ hk j, degNPRank_cln0_r3 φ hk j] at hg; omega
      · exact absurd (by rw [← hsl.2, μ.2]) hb.2.1
  cases x with
  | inr p => exact absurd hbp (hl.no_pad_bp p.1 p.2 y)
  | inl nx =>
    cases nx with
    | inl jq => exact Or.inl ⟨jq.1, hcln_bp jq.1 jq.2 y hbp⟩
    | inr r =>
      cases y with
      | inr p => exact absurd (hbp_symm hbp) (hl.no_pad_bp p.1 p.2 (mkReal r))
      | inl ny =>
        cases ny with
        | inl jq => exact Or.inl ⟨jq.1, hcln_bp jq.1 jq.2 (mkReal r) (hbp_symm hbp)⟩
        | inr s => exact Or.inr ⟨r, s, rfl, rfl⟩

/-- Waking cleaner `C(j₀)` when `IsSleep φ μ j₀` and `real(j₀)` is single:
reaches `IsVR φ μ' j₀`, keeps `PadsLocked`, and keeps every other cleaner `j ≠ j₀` sleeping. -/
private theorem wake_cleaner_from_single_real (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hl : PadsLocked φ hk μ) (hsleep : ∀ j : Fin (ringLen φ), IsSleep φ μ j)
    (j₀ : Fin (ringLen φ)) (hsing : μ.val (mkReal (realOfRing φ j₀)) = mkReal (realOfRing φ j₀)) :
    ∃ μ' : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ μ' ∧
      IsAcceptable (degNPGraph φ hk) μ' ∧
      PadsLocked φ hk μ' ∧
      IsVR φ μ' j₀ ∧
      (∀ j : Fin (ringLen φ), j ≠ j₀ → IsSleep φ μ' j) := by
  have hsl := hsleep j₀
  have h10 : μ.val (mkCln j₀ 1) = mkCln j₀ 0 := by rw [← hsl.1, μ.2]
  have h32 : μ.val (mkCln j₀ 3) = mkCln j₀ 2 := by rw [← hsl.2, μ.2]
  -- Move 1: `(r₁(j₀), real(j₀))`!
  have hbp1 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ
      (mkNP (Sum.inl (j₀, 1))) (mkNP (Sum.inr (realOfRing φ j₀))) := by
    refine ⟨by change mkReal (realOfRing φ j₀) ∈ degNPPref φ hk (mkCln j₀ 1); simp [degNPPref],
      ?_, ?_, ?_⟩
    · change μ.val (mkCln j₀ 1) ≠ mkReal (realOfRing φ j₀); rw [h10]; intro h; cases h
    · rw [h10, degNPRank_cln1_real φ hk j₀, degNPRank_cln1_r0 φ hk j₀]; omega
    · rw [hsing]
      have hact := degNPRank_real_cln1_active φ hk (realOfRing φ j₀)
      rwa [ringOfReal_realOfRing] at hact
  obtain ⟨hst1, hacc₁, hl₁⟩ := nonpad_step_preserve hacc hl hbp1
  let μ₁ := blockingMove μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
  have h0self₁ : μ₁.val (mkCln j₀ 0) = mkCln j₀ 0 := by
    change blockingMoveFun μ (mkCln j₀ 1) (mkReal (realOfRing φ j₀)) (mkCln j₀ 0) = mkCln j₀ 0
    simp [blockingMoveFun, h10, mkCln_ne_of_ne_idx (by decide : (0 : Fin 4) ≠ 1)]
  have h32₁ : μ₁.val (mkCln j₀ 3) = mkCln j₀ 2 := by
    have h := blockingMove_apply_other μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
      (mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 1)) (by intro h; cases h)
      (by rw [h10]; exact mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 0))
      (by rw [hsing]; intro h; cases h)
    exact h.trans h32
  have hsleep₁ : ∀ j : Fin (ringLen φ), j ≠ j₀ → IsSleep φ μ₁ j := by
    intro j hne
    have hpres : ∀ a : Fin 4, μ₁.val (mkCln j a) = μ.val (mkCln j a) := fun a =>
      blockingMove_apply_other μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
        (mkCln_ne_of_ne_ring hne) (by intro h; cases h)
        (by rw [h10]; exact mkCln_ne_of_ne_ring hne) (by rw [hsing]; intro h; cases h)
    exact ⟨(hpres 0).trans (hsleep j).1, (hpres 2).trans (hsleep j).2⟩
  -- Move 2: `(r₃(j₀), r₀(j₀))`!
  have hbp2 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁
      (mkNP (Sum.inl (j₀, 3))) (mkNP (Sum.inl (j₀, 0))) := by
    refine ⟨by change mkCln j₀ 0 ∈ degNPPref φ hk (mkCln j₀ 3); simp [degNPPref], ?_, ?_, ?_⟩
    · rw [h32₁]; exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 0)
    · rw [h32₁, degNPRank_cln3_r0 φ hk j₀, degNPRank_cln3_r2 φ hk j₀]; omega
    · rw [h0self₁, degNPRank_cln0_r3 φ hk j₀, degNPRank_cln0_self φ hk j₀]; omega
  obtain ⟨hst2, hacc₂, hl₂⟩ := nonpad_step_preserve hacc₁ hl₁ hbp2
  let μ₂ := blockingMove μ₁ ((degNPGraph φ hk).ne_of_adj hbp2.1) hbp2.2.1
  have h30₂ : μ₂.val (mkCln j₀ 3) = mkCln j₀ 0 := blockingMove_apply_left μ₁ _ _
  have hsleep₂ : ∀ j : Fin (ringLen φ), j ≠ j₀ → IsSleep φ μ₂ j := fun j hne =>
    (preserve_other_cln_state hne (fun _ hx hmx => cln_move_preserves_outside _ _ hx hmx)).2 (hsleep₁ j hne)
  -- Step 3: `cln_reset_from_30 j₀` → `IsVR μ₃ j₀`!
  obtain ⟨μ₃, hr₃, hacc₃, hl₃, hvr₃, hpres₃⟩ := cln_reset_from_30 φ hk hacc₂ hl₂ j₀ h30₂
  refine ⟨μ₃, ((Relation.ReflTransGen.single hst1).tail hst2).trans hr₃, hacc₃, hl₃, hvr₃, ?_⟩
  intro j hne
  exact (preserve_other_cln_state hne hpres₃).2 (hsleep₂ j hne)

/-- Ring wake-up relay: when `4 ≤ ringLen φ`, `IsVR μ j`, and `IsSleep μ (ringNext φ j)`,
5 moves reach `IsVR μ' j ∧ IsVR μ' (ringNext φ j)` while preserving `IsVR`/`IsSleep` for all
other cleaners `j' ∉ {j, ringNext φ j}`. -/
private theorem relay_step (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (h4 : 4 ≤ ringLen φ)
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hl : PadsLocked φ hk μ) (j : Fin (ringLen φ))
    (hvr : IsVR φ μ j) (hsleep : IsSleep φ μ (ringNext φ j)) :
    ∃ μ' : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ μ' ∧
      IsAcceptable (degNPGraph φ hk) μ' ∧
      PadsLocked φ hk μ' ∧
      IsVR φ μ' j ∧
      IsVR φ μ' (ringNext φ j) ∧
      (∀ j' : Fin (ringLen φ), j' ≠ j → j' ≠ ringNext φ j →
        (IsVR φ μ j' → IsVR φ μ' j') ∧ (IsSleep φ μ j' → IsSleep φ μ' j')) := by
  let jn := ringNext φ j
  have hne_jn : jn ≠ j := ringNext_ne_self h4 j
  have hprev : ringPrev φ jn = j := ringPrev_ringNext φ j
  have h32 : μ.val (mkCln j 3) = mkCln j 2 := by rw [← hvr.2.2, μ.2]
  have h10n : μ.val (mkCln jn 1) = mkCln jn 0 := by rw [← hsleep.1, μ.2]
  -- Move 1: `(r₀(j), r₁(jn))`!
  have hbp1 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ
      (mkNP (Sum.inl (j, 0))) (mkNP (Sum.inl (jn, 1))) := by
    refine ⟨by change mkCln jn 1 ∈ degNPPref φ hk (mkCln j 0); simp [degNPPref, jn],
      by rw [hvr.1]; exact mkCln_ne_of_ne_ring hne_jn.symm, ?_, ?_⟩
    · rw [hvr.1, degNPRank_cln0_next φ hk j, degNPRank_cln0_self φ hk j]; omega
    · rw [h10n, degNPRank_cln1_r0 φ hk jn]
      have hpr := degNPRank_cln1_prev φ hk jn
      rw [hprev] at hpr; rw [hpr]; omega
  obtain ⟨hst1, hacc₁, hl₁⟩ := nonpad_step_preserve hacc hl hbp1
  let μ₁ := blockingMove μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
  have h01n₁ : μ₁.val (mkCln j 0) = mkCln jn 1 := blockingMove_apply_left μ _ _
  have h32₁ : μ₁.val (mkCln j 3) = mkCln j 2 := by
    have h := blockingMove_apply_other μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
      (mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 0)) (mkCln_ne_of_ne_ring hne_jn.symm)
      (by rw [hvr.1]; exact mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 0))
      (by rw [h10n]; exact mkCln_ne_of_ne_ring hne_jn.symm)
    exact h.trans h32
  have h0nself₁ : μ₁.val (mkCln jn 0) = mkCln jn 0 := by
    change blockingMoveFun μ (mkCln j 0) (mkCln jn 1) (mkCln jn 0) = mkCln jn 0
    simp [blockingMoveFun, h10n, mkCln_ne_of_ne_ring hne_jn,
      mkCln_ne_of_ne_idx (by decide : (0 : Fin 4) ≠ 1)]
  have h23n₁ : μ₁.val (mkCln jn 2) = mkCln jn 3 := by
    have h := blockingMove_apply_other μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
      (mkCln_ne_of_ne_ring hne_jn) (mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 1))
      (by rw [hvr.1]; exact mkCln_ne_of_ne_ring hne_jn)
      (by rw [h10n]; exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 0))
    exact h.trans hsleep.2
  -- Move 2: `(r₃(j), r₀(j))` → releases `r₁(jn)` (making `IsVR μ₂ jn`!) and sets `μ₂(r₃(j)) = r₀(j)`!
  have hbp2 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁
      (mkNP (Sum.inl (j, 3))) (mkNP (Sum.inl (j, 0))) := by
    refine ⟨by change mkCln j 0 ∈ degNPPref φ hk (mkCln j 3); simp [degNPPref], ?_, ?_, ?_⟩
    · rw [h32₁]; exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 0)
    · rw [h32₁, degNPRank_cln3_r0 φ hk j, degNPRank_cln3_r2 φ hk j]; omega
    · rw [h01n₁, degNPRank_cln0_r3 φ hk j, degNPRank_cln0_next φ hk j]; omega
  obtain ⟨hst2, hacc₂, hl₂⟩ := nonpad_step_preserve hacc₁ hl₁ hbp2
  let μ₂ := blockingMove μ₁ ((degNPGraph φ hk).ne_of_adj hbp2.1) hbp2.2.1
  have h30₂ : μ₂.val (mkCln j 3) = mkCln j 0 := blockingMove_apply_left μ₁ _ _
  have hvr_jn₂ : IsVR φ μ₂ jn := by
    refine ⟨?_, ?_, ?_⟩
    · have h := blockingMove_apply_other μ₁ ((degNPGraph φ hk).ne_of_adj hbp2.1) hbp2.2.1
        (x := mkCln jn 0)
        (mkCln_ne_of_ne_ring hne_jn) (mkCln_ne_of_ne_ring hne_jn)
        (by change mkCln jn 0 ≠ μ₁.val (mkCln j 3); rw [h32₁]; exact mkCln_ne_of_ne_ring hne_jn)
        (by change mkCln jn 0 ≠ μ₁.val (mkCln j 0); rw [h01n₁]; exact mkCln_ne_of_ne_idx (by decide : (0 : Fin 4) ≠ 1))
      exact h.trans h0nself₁
    · change blockingMoveFun μ₁ (mkCln j 3) (mkCln j 0) (mkCln jn 1) = mkCln jn 1
      simp [blockingMoveFun, h01n₁, mkCln_ne_of_ne_ring hne_jn]
    · have h := blockingMove_apply_other μ₁ ((degNPGraph φ hk).ne_of_adj hbp2.1) hbp2.2.1
        (x := mkCln jn 2)
        (mkCln_ne_of_ne_ring hne_jn) (mkCln_ne_of_ne_ring hne_jn)
        (by change mkCln jn 2 ≠ μ₁.val (mkCln j 3); rw [h32₁]; exact mkCln_ne_of_ne_ring hne_jn)
        (by change mkCln jn 2 ≠ μ₁.val (mkCln j 0); rw [h01n₁]; exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 1))
      exact h.trans h23n₁
  -- Step 3: `cln_reset_from_30 j` restores `IsVR μ₃ j` and preserves `IsVR μ₃ jn` and all other `j'`!
  obtain ⟨μ₃, hr₃, hacc₃, hl₃, hvr_j₃, hpres₃⟩ := cln_reset_from_30 φ hk hacc₂ hl₂ j h30₂
  refine ⟨μ₃, ((Relation.ReflTransGen.single hst1).tail hst2).trans hr₃, hacc₃, hl₃, hvr_j₃,
    (preserve_other_cln_state hne_jn hpres₃).1 hvr_jn₂, ?_⟩
  intro j' hj'1 hj'2
  have hpres12 : ∀ a : Fin 4, μ₂.val (mkCln j' a) = μ.val (mkCln j' a) := fun a => by
    have h1 : μ₁.val (mkCln j' a) = μ.val (mkCln j' a) :=
      blockingMove_apply_other μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
        (mkCln_ne_of_ne_ring hj'1) (mkCln_ne_of_ne_ring hj'2)
        (by rw [hvr.1]; exact mkCln_ne_of_ne_ring hj'1)
        (by rw [h10n]; exact mkCln_ne_of_ne_ring hj'2)
    have h2 : μ₂.val (mkCln j' a) = μ₁.val (mkCln j' a) :=
      blockingMove_apply_other μ₁ ((degNPGraph φ hk).ne_of_adj hbp2.1) hbp2.2.1
        (mkCln_ne_of_ne_ring hj'1) (mkCln_ne_of_ne_ring hj'1)
        (by rw [h32₁]; exact mkCln_ne_of_ne_ring hj'1)
        (by rw [h01n₁]; exact mkCln_ne_of_ne_ring hj'2)
    exact h2.trans h1
  have hp3 := preserve_other_cln_state hj'1 hpres₃
  refine ⟨fun h => hp3.1 ⟨(hpres12 0).trans h.1, (hpres12 1).trans h.2.1, (hpres12 2).trans h.2.2⟩,
    fun h => hp3.2 ⟨(hpres12 0).trans h.1, (hpres12 2).trans h.2⟩⟩

/-- **Stage 2 (`stage2_all_vr_or_stable`)**: Assuming `4 ≤ ringLen φ`, from any acceptable `μ₁`
with `PadsLocked`, we either reach a `k`-stable matching directly, or reach an acceptable `μ₂`
with `PadsLocked` and `∀ j, IsVR φ μ₂ j`. -/
theorem stage2_all_vr_or_stable (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (h4 : 4 ≤ ringLen φ)
    {μ₁ : Matching (DegNPV φ k)} (hacc₁ : IsAcceptable (degNPGraph φ hk) μ₁)
    (hl₁ : PadsLocked φ hk μ₁) :
    (∃ μs : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁ μs ∧
      IsKStable (degNPGraph φ hk) (degNPProfile φ hk).rank k μs) ∨
    (∃ μ₂ : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁ μ₂ ∧
      IsAcceptable (degNPGraph φ hk) μ₂ ∧
      PadsLocked φ hk μ₂ ∧
      (∀ j : Fin (ringLen φ), IsVR φ μ₂ j)) := by
  obtain ⟨μ₂, hr₂, hacc₂, hl₂, hnorm₂⟩ := normalize_all_cleaners φ hk hacc₁ hl₁
  -- First ensure we either hit a `k`-stable matching or have at least one `IsVR` cleaner!
  have hhave_vr :
      (∃ μs : Matching (DegNPV φ k),
        KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁ μs ∧
        IsKStable (degNPGraph φ hk) (degNPProfile φ hk).rank k μs) ∨
      (∃ μ₃ : Matching (DegNPV φ k),
        KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁ μ₃ ∧
        IsAcceptable (degNPGraph φ hk) μ₃ ∧
        PadsLocked φ hk μ₃ ∧
        (∀ j : Fin (ringLen φ), IsVR φ μ₃ j ∨ IsSleep φ μ₃ j) ∧
        (∃ j₀ : Fin (ringLen φ), IsVR φ μ₃ j₀)) := by
    by_cases hex_vr : ∃ j₀ : Fin (ringLen φ), IsVR φ μ₂ j₀
    · exact Or.inr ⟨μ₂, hr₂, hacc₂, hl₂, hnorm₂, hex_vr⟩
    · push_neg at hex_vr
      have hsleep₂ : ∀ j, IsSleep φ μ₂ j := fun j => (hnorm₂ j).resolve_left (hex_vr j)
      by_cases hstab : IsKStable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₂
      · exact Or.inl ⟨μ₂, hr₂, hstab⟩
      · -- Not `k`-stable: find a blocking pair, hence reach a state with a single real vertex!
        have hnot_nobp : ¬ ∀ x y, ¬ IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₂ x y :=
          fun hall => hstab ⟨hacc₂, hall⟩
        push_neg at hnot_nobp
        obtain ⟨x, y, hbp⟩ := hnot_nobp
        have hsing_reach : ∃ μs' : Matching (DegNPV φ k),
            KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₂ μs' ∧
            IsAcceptable (degNPGraph φ hk) μs' ∧
            PadsLocked φ hk μs' ∧
            (∀ j, IsSleep φ μs' j) ∧
            (∃ j₀ : Fin (ringLen φ), μs'.val (mkReal (realOfRing φ j₀)) = mkReal (realOfRing φ j₀)) := by
          rcases all_sleep_bp_cases hacc₂ hl₂ hsleep₂ hbp with ⟨j₀, hs⟩ | ⟨r, s, rfl, rfl⟩
          · exact ⟨μ₂, .refl, hacc₂, hl₂, hsleep₂, j₀, hs⟩
          · obtain ⟨r', hr'⟩ := all_sleep_real_partner hl₂ hsleep₂ r
            by_cases hrr' : r' = r
            · refine ⟨μ₂, .refl, hacc₂, hl₂, hsleep₂, ringOfReal φ r, ?_⟩
              rw [realOfRing_ringOfReal, hr', hrr']
            · -- Fire the real-real blocking pair `(mkReal r, mkReal s)`! Then `mkReal r'` becomes single!
              have hbp_np : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₂
                  (mkNP (Sum.inr r)) (mkNP (Sum.inr s)) := hbp
              obtain ⟨hst, hacc', hl'⟩ := nonpad_step_preserve hacc₂ hl₂ hbp_np
              let μ' := blockingMove μ₂ ((degNPGraph φ hk).ne_of_adj hbp_np.1) hbp_np.2.1
              have hr'_ne_s : mkReal (k := k) r' ≠ mkReal s := fun h => hbp_np.2.1 (hr'.trans h)
              have hr'_ne_r : mkReal (k := k) r' ≠ mkReal r := fun h => hrr' (mkReal_injective h)
              have hsing' : μ'.val (mkReal r') = mkReal r' := by
                change blockingMoveFun μ₂ (mkReal r) (mkReal s) (mkReal r') = mkReal r'
                simp [blockingMoveFun, hr', hr'_ne_r, hr'_ne_s]
              have hsleep' : ∀ j, IsSleep φ μ' j := by
                intro j
                have hpres : ∀ a : Fin 4, μ'.val (mkCln j a) = μ₂.val (mkCln j a) := fun a =>
                  blockingMove_apply_other μ₂ ((degNPGraph φ hk).ne_of_adj hbp_np.1) hbp_np.2.1
                    (by intro h; cases h) (by intro h; cases h)
                    (by rw [hr']; intro h; cases h)
                    (by obtain ⟨s', hs'⟩ := all_sleep_real_partner hl₂ hsleep₂ s
                        rw [hs']; intro h; cases h)
                exact ⟨(hpres 0).trans (hsleep₂ j).1, (hpres 2).trans (hsleep₂ j).2⟩
              refine ⟨μ', Relation.ReflTransGen.single hst, hacc', hl', hsleep', ringOfReal φ r', ?_⟩
              rwa [realOfRing_ringOfReal]
        obtain ⟨μs', hrs', haccs', hls', hsleeps', j₀, hsing⟩ := hsing_reach
        obtain ⟨μ₃, hrw, hacc₃, hl₃, hvr₃, hsleep₃⟩ :=
          wake_cleaner_from_single_real φ hk haccs' hls' hsleeps' j₀ hsing
        refine Or.inr ⟨μ₃, (hr₂.trans hrs').trans hrw, hacc₃, hl₃, ?_, j₀, hvr₃⟩
        intro j
        by_cases hj : j = j₀
        · exact Or.inl (hj ▸ hvr₃)
        · exact Or.inr (hsleep₃ j hj)
  rcases hhave_vr with hdone | ⟨μ₃, hr₃, hacc₃, hl₃, hnorm₃, j₀, hvr₀⟩
  · exact Or.inl hdone
  · -- Propagate `IsVR` around the entire ring starting from `j₀`!
    right
    let step : ℕ → Fin (ringLen φ) := fun t => ⟨(j₀.val + t) % ringLen φ, Nat.mod_lt _ (by omega)⟩
    have hstep_zero : step 0 = j₀ := by
      apply Fin.ext; simp [step, Nat.mod_eq_of_lt j₀.isLt]
    have hstep_succ : ∀ t : ℕ, step (t + 1) = ringNext φ (step t) := by
      intro t; apply Fin.ext
      simp only [step, ringNext]
      rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < ringLen φ)]
    have hind : ∀ n : ℕ,
        ∃ μ : Matching (DegNPV φ k),
          KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₃ μ ∧
          IsAcceptable (degNPGraph φ hk) μ ∧
          PadsLocked φ hk μ ∧
          (∀ j : Fin (ringLen φ), IsVR φ μ j ∨ IsSleep φ μ j) ∧
          (∀ t ≤ n, IsVR φ μ (step t)) := by
      intro n
      induction n with
      | zero =>
        refine ⟨μ₃, .refl, hacc₃, hl₃, hnorm₃, ?_⟩
        intro t ht
        have ht0 : t = 0 := by omega
        rw [ht0, hstep_zero]; exact hvr₀
      | succ n ih =>
        obtain ⟨μ, hr, hacc, hl, hnorm, hpref⟩ := ih
        have hvr_n : IsVR φ μ (step n) := hpref n (Nat.le_refl n)
        rcases hnorm (step (n + 1)) with hvr_next | hsleep_next
        · refine ⟨μ, hr, hacc, hl, hnorm, fun t ht => ?_⟩
          rcases Nat.eq_or_lt_of_le ht with rfl | hlt
          · exact hvr_next
          · exact hpref t (Nat.lt_succ_iff.mp hlt)
        · rw [hstep_succ n] at hsleep_next
          obtain ⟨μ', hr', hacc', hl', hvr_n', hvr_next', hpres⟩ :=
            relay_step φ hk h4 hacc hl (step n) hvr_n hsleep_next
          refine ⟨μ', hr.trans hr', hacc', hl', ?_, ?_⟩
          · intro j
            by_cases h1 : j = step n
            · exact Or.inl (h1 ▸ hvr_n')
            by_cases h2 : j = ringNext φ (step n)
            · exact Or.inl (h2 ▸ hvr_next')
            · rcases hnorm j with hv | hs
              · exact Or.inl ((hpres j h1 h2).1 hv)
              · exact Or.inr ((hpres j h1 h2).2 hs)
          · intro t ht
            rcases Nat.eq_or_lt_of_le ht with rfl | hlt
            · rw [hstep_succ n]; exact hvr_next'
            · have ht_le : t ≤ n := Nat.lt_succ_iff.mp hlt
              by_cases h1 : step t = step n
              · exact h1 ▸ hvr_n'
              by_cases h2 : step t = ringNext φ (step n)
              · exact h2 ▸ hvr_next'
              · exact (hpres (step t) h1 h2).1 (hpref t ht_le)
    obtain ⟨μ₄, hr₄, hacc₄, hl₄, _, hpref₄⟩ := hind (ringLen φ)
    refine ⟨μ₄, hr₃.trans hr₄, hacc₄, hl₄, fun j => ?_⟩
    let t := (j.val + ringLen φ - j₀.val) % ringLen φ
    have ht_le : t ≤ ringLen φ := Nat.le_of_lt (Nat.mod_lt _ (by omega))
    have hstep_t : step t = j := by
      apply Fin.ext
      dsimp only [step, t]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hj₀ := j₀.isLt; have hj := j.isLt
      have h1 : j₀.val + (j.val + ringLen φ - j₀.val) = j.val + ringLen φ := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [← hstep_t]
    exact hpref₄ t ht_le


/-! ### Stage 3: Vacuum All Matched Real Vertices (`stage3_vacuum_all_reals`) -/

/-- Under `PadsLocked` and `∀ j, IsVR φ μ j`, every real vertex is matched to a real vertex
or is single. -/
private theorem all_vr_real_partner {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (DegNPV φ k)} (hl : PadsLocked φ hk μ)
    (hvr : ∀ j : Fin (ringLen φ), IsVR φ μ j) (r : RealV φ) :
    ∃ s : RealV φ, μ.val (mkReal r) = mkReal s := by
  cases hz : μ.val (mkReal r) with
  | inr p => exact absurd hz (hl.no_ext (Sum.inr r) p.1 p.2)
  | inl np =>
    cases np with
    | inl jq =>
      exfalso
      rcases jq with ⟨j, q⟩
      have hinv : μ.val (mkCln j q) = mkReal r := by
        change μ.val (Sum.inl (Sum.inl (j, q))) = mkReal r; rw [← hz, μ.2]
      have hv := hvr j
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by fin_cases q <;> simp) with rfl | rfl | rfl | rfl
      · rw [hv.1] at hinv; cases hinv
      · rw [hv.2.1] at hinv; cases hinv
      · rw [hv.2.2] at hinv; cases hinv
      · have h32 : μ.val (mkCln j 3) = mkCln j 2 := by rw [← hv.2.2, μ.2]
        rw [h32] at hinv; cases hinv
    | inr s => exact ⟨s, rfl⟩

/-- Vacuum a single real vertex `real(j)` using its private cleaner `C(j)`:
makes `real(j)` single, restores `IsVR` on all cleaners, preserves `PadsLocked`, and never
matches any previously single real vertex. -/
private theorem vacuum_one_real (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegNPV φ k)} (hacc : IsAcceptable (degNPGraph φ hk) μ)
    (hl : PadsLocked φ hk μ) (hvr : ∀ j' : Fin (ringLen φ), IsVR φ μ j')
    (j : Fin (ringLen φ)) :
    ∃ μ' : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ μ' ∧
      IsAcceptable (degNPGraph φ hk) μ' ∧
      PadsLocked φ hk μ' ∧
      (∀ j' : Fin (ringLen φ), IsVR φ μ' j') ∧
      μ'.val (mkReal (realOfRing φ j)) = mkReal (realOfRing φ j) ∧
      (∀ r : RealV φ, μ.val (mkReal r) = mkReal r → μ'.val (mkReal r) = mkReal r) := by
  let r := realOfRing φ j
  by_cases hsing : μ.val (mkReal r) = mkReal r
  · exact ⟨μ, .refl, hacc, hl, hvr, hsing, fun _ h => h⟩
  · obtain ⟨s, hs⟩ := all_vr_real_partner hl hvr r
    have hsr : s ≠ r := fun h => hsing (by rw [hs, h])
    have hadj_rs_deg : (degNPGraph φ hk).Adj (mkReal r) (mkReal s) := by
      rcases hacc (mkReal r) with hself | ha
      · exact absurd hself hsing
      · rwa [hs] at ha
    have hadj_rs_base : (graphInc φ hk).Adj (Sum.inr r) (Sum.inr s) :=
      (degNPAdj_real_real_iff φ hk r s).mp hadj_rs_deg
    have hshift := degNPRank_real_real_shift φ hk hadj_rs_base
    have hvrj := hvr j
    have h32 : μ.val (mkCln j 3) = mkCln j 2 := by rw [← hvrj.2.2, μ.2]
    -- Move 1: `(r₀(j), mkReal r)`!
    have hbp1 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ
        (mkNP (Sum.inl (j, 0))) (mkNP (Sum.inr r)) := by
      refine ⟨by change mkReal r ∈ degNPPref φ hk (mkCln j 0); simp [degNPPref, r], ?_, ?_, ?_⟩
      · change μ.val (mkCln j 0) ≠ mkReal r; rw [hvrj.1]; intro h; cases h
      · change (degNPProfile φ hk).rank (mkCln j 0) (mkReal r) + k ≤
            (degNPProfile φ hk).rank (mkCln j 0) (μ.val (mkCln j 0))
        rw [hvrj.1, degNPRank_cln0_real φ hk j, degNPRank_cln0_self φ hk j]; omega
      · change (degNPProfile φ hk).rank (mkReal r) (mkCln j 0) + k ≤
            (degNPProfile φ hk).rank (mkReal r) (μ.val (mkReal r))
        have hr0 := degNPRank_real_cln0 φ hk r
        rw [ringOfReal_realOfRing] at hr0
        rw [hs, hr0]; omega
    obtain ⟨hst1, hacc₁, hl₁⟩ := nonpad_step_preserve hacc hl hbp1
    let μ₁ := blockingMove μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
    have h0r₁ : μ₁.val (mkCln j 0) = mkReal r := blockingMove_apply_left μ _ _
    have h32₁ : μ₁.val (mkCln j 3) = mkCln j 2 := by
      have h := blockingMove_apply_other μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
        (x := mkCln j 3)
        (mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 0)) (by intro h; cases h)
        (by change mkCln j 3 ≠ μ.val (mkCln j 0); rw [hvrj.1]; exact mkCln_ne_of_ne_idx (by decide : (3 : Fin 4) ≠ 0))
        (by change mkCln j 3 ≠ μ.val (mkReal r); rw [hs]; intro h; cases h)
      exact h.trans h32
    have hvr₁_other : ∀ j' : Fin (ringLen φ), j' ≠ j → IsVR φ μ₁ j' := by
      intro j' hj'
      have hpres : ∀ a : Fin 4, μ₁.val (mkCln j' a) = μ.val (mkCln j' a) := fun a =>
        blockingMove_apply_other μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
          (mkCln_ne_of_ne_ring hj') (by intro h; cases h)
          (by change mkCln j' a ≠ μ.val (mkCln j 0); rw [hvrj.1]; exact mkCln_ne_of_ne_ring hj')
          (by change mkCln j' a ≠ μ.val (mkReal r); rw [hs]; intro h; cases h)
      exact ⟨(hpres 0).trans (hvr j').1, (hpres 1).trans (hvr j').2.1, (hpres 2).trans (hvr j').2.2⟩
    have hsing₁_keep : ∀ t : RealV φ, μ.val (mkReal t) = mkReal t → μ₁.val (mkReal t) = mkReal t := by
      intro t ht
      have htr : t ≠ r := fun h => hsing (h ▸ ht)
      have hts : t ≠ s := fun h => by
        have hinv : μ.val (mkReal s) = mkReal r := by rw [← hs, μ.2]
        rw [h, hinv] at ht; exact hsr (mkReal_injective ht).symm
      have h := blockingMove_apply_other μ ((degNPGraph φ hk).ne_of_adj hbp1.1) hbp1.2.1
        (x := mkReal t) (by intro h; cases h) (fun h => htr (mkReal_injective h))
        (by change mkReal t ≠ μ.val (mkCln j 0); rw [hvrj.1]; intro h; cases h)
        (by change mkReal t ≠ μ.val (mkReal r); rw [hs]; exact fun h => hts (mkReal_injective h))
      exact h.trans ht
    -- Move 2: `(r₃(j), r₀(j))` → abandons `mkReal r` (making it single!) and sets `μ₂(r₃(j)) = r₀(j)`!
    have hbp2 : IsKBlockingPair (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₁
        (mkNP (Sum.inl (j, 3))) (mkNP (Sum.inl (j, 0))) := by
      refine ⟨by change mkCln j 0 ∈ degNPPref φ hk (mkCln j 3); simp [degNPPref], ?_, ?_, ?_⟩
      · change μ₁.val (mkCln j 3) ≠ mkCln j 0
        rw [h32₁]; exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 0)
      · rw [h32₁, degNPRank_cln3_r0 φ hk j, degNPRank_cln3_r2 φ hk j]; omega
      · rw [h0r₁, degNPRank_cln0_r3 φ hk j, degNPRank_cln0_real φ hk j]; omega
    obtain ⟨hst2, hacc₂, hl₂⟩ := nonpad_step_preserve hacc₁ hl₁ hbp2
    let μ₂ := blockingMove μ₁ ((degNPGraph φ hk).ne_of_adj hbp2.1) hbp2.2.1
    have h30₂ : μ₂.val (mkCln j 3) = mkCln j 0 := blockingMove_apply_left μ₁ _ _
    have hrself₂ : μ₂.val (mkReal r) = mkReal r := by
      change blockingMoveFun μ₁ (mkCln j 3) (mkCln j 0) (mkReal r) = mkReal r
      simp [blockingMoveFun, h0r₁]
    have hvr₂_other : ∀ j' : Fin (ringLen φ), j' ≠ j → IsVR φ μ₂ j' := fun j' hj' =>
      (preserve_other_cln_state hj' (fun _ hx hmx => cln_move_preserves_outside _ _ hx hmx)).1
        (hvr₁_other j' hj')
    have hsing₂_keep : ∀ t : RealV φ, μ.val (mkReal t) = mkReal t → μ₂.val (mkReal t) = mkReal t := by
      intro t ht
      have ht₁ := hsing₁_keep t ht
      have h := cln_move_preserves_outside (j := j) (a := 3) (b := 0)
        ((degNPGraph φ hk).ne_of_adj hbp2.1) hbp2.2.1
        (x := mkReal t) (fun _ h => by cases h) (fun _ h => by rw [ht₁] at h; cases h)
      exact h.trans ht₁
    -- Step 3: `cln_reset_from_30 j` restores `IsVR μ₃ j` and preserves everything else!
    obtain ⟨μ₃, hr₃, hacc₃, hl₃, hvr_j₃, hpres₃⟩ := cln_reset_from_30 φ hk hacc₂ hl₂ j h30₂
    refine ⟨μ₃, ((Relation.ReflTransGen.single hst1).tail hst2).trans hr₃, hacc₃, hl₃, ?_, ?_, ?_⟩
    · intro j'
      by_cases hj' : j' = j
      · exact hj' ▸ hvr_j₃
      · exact (preserve_other_cln_state hj' hpres₃).1 (hvr₂_other j' hj')
    · exact (hpres₃ (mkReal r) (fun _ h => by cases h) (fun _ h => by rw [hrself₂] at h; cases h)).trans hrself₂
    · intro t ht
      have ht₂ := hsing₂_keep t ht
      exact (hpres₃ (mkReal t) (fun _ h => by cases h) (fun _ h => by rw [ht₂] at h; cases h)).trans ht₂

/-- **Stage 3 (`stage3_vacuum_all_reals`)**: From `PadsLocked` and `∀ j, IsVR φ μ₂ j`, reach `μ₃`
with `PadsLocked`, `∀ j, IsVR φ μ₃ j`, and every real vertex single. -/
theorem stage3_vacuum_all_reals (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μ₂ : Matching (DegNPV φ k)} (hacc₂ : IsAcceptable (degNPGraph φ hk) μ₂)
    (hl₂ : PadsLocked φ hk μ₂) (hvr₂ : ∀ j : Fin (ringLen φ), IsVR φ μ₂ j) :
    ∃ μ₃ : Matching (DegNPV φ k),
      KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₂ μ₃ ∧
      IsAcceptable (degNPGraph φ hk) μ₃ ∧
      PadsLocked φ hk μ₃ ∧
      (∀ j : Fin (ringLen φ), IsVR φ μ₃ j) ∧
      (∀ r : RealV φ, μ₃.val (mkReal r) = mkReal r) := by
  have hlist : ∀ (L : List (Fin (ringLen φ))),
      ∃ μ : Matching (DegNPV φ k),
        KReachable (degNPGraph φ hk) (degNPProfile φ hk).rank k μ₂ μ ∧
        IsAcceptable (degNPGraph φ hk) μ ∧
        PadsLocked φ hk μ ∧
        (∀ j : Fin (ringLen φ), IsVR φ μ j) ∧
        (∀ j ∈ L, μ.val (mkReal (realOfRing φ j)) = mkReal (realOfRing φ j)) := by
    intro L
    induction L with
    | nil => exact ⟨μ₂, .refl, hacc₂, hl₂, hvr₂, fun _ h => absurd h List.not_mem_nil⟩
    | cons j rest ih =>
      obtain ⟨μ, hr, hacc, hl, hvr, hsing⟩ := ih
      obtain ⟨μ', hr', hacc', hl', hvr', hsing_j, hkeep⟩ := vacuum_one_real φ hk hacc hl hvr j
      refine ⟨μ', hr.trans hr', hacc', hl', hvr', fun j' hj' => ?_⟩
      rcases List.mem_cons.mp hj' with rfl | hmem
      · exact hsing_j
      · exact hkeep (realOfRing φ j') (hsing j' hmem)
  obtain ⟨μ₃, hr₃, hacc₃, hl₃, hvr₃, hsing₃⟩ := hlist (Finset.univ : Finset (Fin (ringLen φ))).toList
  refine ⟨μ₃, hr₃, hacc₃, hl₃, hvr₃, fun r => ?_⟩
  have h := hsing₃ (ringOfReal φ r) (Finset.mem_toList.mpr (Finset.mem_univ _))
  rwa [realOfRing_ringOfReal] at h

/-! ### Stage 4: Rebuild Real Matching and Close All Cleaners (`stage4_rebuild_and_close`) -/

/-- In any `k`-stable matching `μBase` of `Complexity.NPComplete.profileInc`, every real vertex
is matched to a distinct real vertex (never to a pad and never single). -/
private theorem base_kstable_real_perfect (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    {μBase : Matching (V φ k)}
    (hBase : IsKStable (graphInc φ hk) (profileInc φ hk).rank k μBase)
    (r : RealV φ) :
    ∃ s : RealV φ, s ≠ r ∧ μBase.val (Sum.inr r) = Sum.inr s := by
  have hv := validRank_profileInc φ hk
  rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
  · rcases lemma_var_rigidity hk hv hBase v with hT | hF
    · cases b
      · refine ⟨Sum.inl ⟨v, i, true⟩, (by intro h; cases h), ?_⟩
        have h := hT i
        change μBase.val (Sum.inr (Sum.inl ⟨v, i, true⟩)) = Sum.inr (Sum.inl ⟨v, i, false⟩) at h
        rw [← h, μBase.2]
      · exact ⟨Sum.inl ⟨v, i, false⟩, (by intro h; cases h), hT i⟩
    · cases b
      · exact ⟨Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩,
          (by intro h; have hb := congrArg (fun x : VarV φ => x.2.2) (Sum.inl.inj h); cases hb), hF i⟩
      · refine ⟨Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩,
          (by intro h; have hb := congrArg (fun x : VarV φ => x.2.2) (Sum.inl.inj h); cases hb), ?_⟩
        have h := hF (cycPrev (two_le_varLen φ v) i)
        rw [cycNext_cycPrev] at h
        change μBase.val (Sum.inr (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩)) =
            Sum.inr (Sum.inl ⟨v, i, true⟩) at h
        rw [← h, μBase.2]
  · obtain ⟨jc, hd, hb, hw⟩ := lemma_clause_rigidity hk hv hBase c
    cases nd with
    | d => exact ⟨Sum.inr (c, .w jc), (by intro h; cases h), hd⟩
    | b => exact ⟨Sum.inr (c, .c), (by intro h; cases h), hb⟩
    | c =>
      refine ⟨Sum.inr (c, .b), (by intro h; cases h), ?_⟩
      change μBase.val (Sum.inr (Sum.inr (c, .b))) = Sum.inr (Sum.inr (c, .c)) at hb
      rw [← hb, μBase.2]
    | w j =>
      rcases (show j = jc ∨ j = jc + 1 ∨ j = jc + 2 by fin_cases jc <;> fin_cases j <;> decide) with
        rfl | rfl | rfl
      · refine ⟨Sum.inr (c, .d), (by intro h; cases h), ?_⟩
        change μBase.val (Sum.inr (Sum.inr (c, .d))) = Sum.inr (Sum.inr (c, .w j)) at hd
        rw [← hd, μBase.2]
      · refine ⟨Sum.inr (c, .w (jc + 2)), ?_, hw⟩
        intro h
        have h1 : jc + 2 = jc + 1 := ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj h)).2
        revert h1; fin_cases jc <;> decide
      · refine ⟨Sum.inr (c, .w (jc + 1)), ?_, ?_⟩
        · intro h
          have h1 : jc + 1 = jc + 2 := ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj h)).2
          revert h1; fin_cases jc <;> decide
        · change μBase.val (Sum.inr (Sum.inr (c, .w (jc + 1)))) =
              Sum.inr (Sum.inr (c, .w (jc + 2))) at hw
          rw [← hw, μBase.2]

/-- **Stage 4 (`stage4_rebuild_and_close`)**: Given `hk : 2 ≤ k` and `φ.Satisfiable`, from `μ₃`
with `PadsLocked`, `∀ j, IsVR φ μ₃ j`, and all real vertices single, we reach a `k`-stable
matching `μ*` of `(degNPGraph φ hk1, (degNPProfile φ hk1).rank)`. -/
theorem stage4_rebuild_and_close (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hsat : φ.Satisfiable)
    {μ₃ : Matching (DegNPV φ k)}
    (hacc₃ : IsAcceptable (degNPGraph φ (by omega)) μ₃)
    (hl₃ : PadsLocked φ (by omega) μ₃)
    (hvr₃ : ∀ j : Fin (ringLen φ), IsVR φ μ₃ j)
    (hsing₃ : ∀ r : RealV φ, μ₃.val (mkReal r) = mkReal r) :
    ∃ μs : Matching (DegNPV φ k),
      KReachable (degNPGraph φ (by omega)) (degNPProfile φ (by omega)).rank k μ₃ μs ∧
      IsKStable (degNPGraph φ (by omega)) (degNPProfile φ (by omega)).rank k μs := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨μBase, hBase⟩ := validRank_complete hk (validRank_profileInc φ hk1) hsat
  have hperf := base_kstable_real_perfect φ hk1 hBase
  let bp : RealV φ → RealV φ := fun r => Classical.choose (hperf r)
  have hbp_ne : ∀ r, bp r ≠ r := fun r => (Classical.choose_spec (hperf r)).1
  have hbp_eq : ∀ r, μBase.val (Sum.inr r) = Sum.inr (bp r) := fun r =>
    (Classical.choose_spec (hperf r)).2
  have hbp_inv : ∀ r, bp (bp r) = r := by
    intro r
    have h1 := hbp_eq (bp r)
    rw [← hbp_eq r, μBase.2] at h1
    exact (Sum.inr.inj h1).symm
  have hbp_adj : ∀ r, (graphInc φ hk1).Adj (Sum.inr r) (Sum.inr (bp r)) := by
    intro r
    rcases hBase.1 (Sum.inr r) with hself | ha
    · rw [hbp_eq r] at hself; exact absurd (Sum.inr.inj hself) (hbp_ne r)
    · rwa [hbp_eq r] at ha
  -- Step 4.1: rebuild all real-vertex edges of `μBase` one pair `{r, bp r}` at a time.
  have hrebuild : ∀ (L : List (RealV φ)),
      ∃ μ : Matching (DegNPV φ k),
        KReachable (degNPGraph φ hk1) (degNPProfile φ hk1).rank k μ₃ μ ∧
        IsAcceptable (degNPGraph φ hk1) μ ∧
        PadsLocked φ hk1 μ ∧
        (∀ j : Fin (ringLen φ), IsVR φ μ j) ∧
        (∀ r : RealV φ, μ.val (mkReal r) = mkReal r ∨ μ.val (mkReal r) = mkReal (bp r)) ∧
        (∀ r ∈ L, μ.val (mkReal r) = mkReal (bp r)) := by
    intro L
    induction L with
    | nil =>
      exact ⟨μ₃, .refl, hacc₃, hl₃, hvr₃, fun r => Or.inl (hsing₃ r),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons r rest ih =>
      obtain ⟨μ, hr, hacc, hl, hvr, hstat, hdone⟩ := ih
      rcases hstat r with hsing_r | hmat_r
      · -- Both `r` and `bp r` are single!
        have hsing_bp : μ.val (mkReal (bp r)) = mkReal (bp r) := by
          rcases hstat (bp r) with hs | hm
          · exact hs
          · exfalso
            rw [hbp_inv r] at hm
            have hinv : μ.val (mkReal r) = mkReal (bp r) := by rw [← hm, μ.2]
            rw [hsing_r] at hinv; exact (hbp_ne r) (mkReal_injective hinv).symm
        have hadj_deg := (degNPAdj_real_real_iff φ hk1 r (bp r)).mpr (hbp_adj r)
        have hsh1 := degNPRank_real_real_shift φ hk1 (hbp_adj r)
        have hsh2 := degNPRank_real_real_shift φ hk1 (hbp_adj r).symm
        have hbp_move : IsKBlockingPair (degNPGraph φ hk1) (degNPProfile φ hk1).rank k μ
            (mkNP (Sum.inr r)) (mkNP (Sum.inr (bp r))) := by
          refine ⟨hadj_deg, ?_, ?_, ?_⟩
          · change μ.val (mkReal r) ≠ mkReal (bp r)
            rw [hsing_r]; exact fun h => hbp_ne r (mkReal_injective h).symm
          · change (degNPProfile φ hk1).rank (mkReal r) (mkReal (bp r)) + k ≤
                (degNPProfile φ hk1).rank (mkReal r) (μ.val (mkReal r))
            rw [hsing_r]; exact hsh1.2.2
          · change (degNPProfile φ hk1).rank (mkReal (bp r)) (mkReal r) + k ≤
                (degNPProfile φ hk1).rank (mkReal (bp r)) (μ.val (mkReal (bp r)))
            rw [hsing_bp]; exact hsh2.2.2
        obtain ⟨hst, hacc', hl'⟩ := nonpad_step_preserve hacc hl hbp_move
        let μ' := blockingMove μ ((degNPGraph φ hk1).ne_of_adj hbp_move.1) hbp_move.2.1
        have hvr' : ∀ j : Fin (ringLen φ), IsVR φ μ' j := by
          intro j
          have hpres : ∀ a : Fin 4, μ'.val (mkCln j a) = μ.val (mkCln j a) := fun a =>
            blockingMove_apply_other μ ((degNPGraph φ hk1).ne_of_adj hbp_move.1) hbp_move.2.1
              (by intro h; cases h) (by intro h; cases h)
              (by change mkCln j a ≠ μ.val (mkReal r); rw [hsing_r]; intro h; cases h)
              (by change mkCln j a ≠ μ.val (mkReal (bp r)); rw [hsing_bp]; intro h; cases h)
          exact ⟨(hpres 0).trans (hvr j).1, (hpres 1).trans (hvr j).2.1, (hpres 2).trans (hvr j).2.2⟩
        have hreal_upd : ∀ t : RealV φ, t ≠ r → t ≠ bp r → μ'.val (mkReal t) = μ.val (mkReal t) :=
          fun t htr htbp => blockingMove_apply_other μ ((degNPGraph φ hk1).ne_of_adj hbp_move.1)
            hbp_move.2.1
            (fun h => htr (mkReal_injective h)) (fun h => htbp (mkReal_injective h))
            (by change mkReal t ≠ μ.val (mkReal r); rw [hsing_r]; exact fun h => htr (mkReal_injective h))
            (by change mkReal t ≠ μ.val (mkReal (bp r)); rw [hsing_bp]; exact fun h => htbp (mkReal_injective h))
        refine ⟨μ', hr.tail hst, hacc', hl', hvr', ?_, ?_⟩
        · intro t
          by_cases htr : t = r
          · right; rw [htr]; exact blockingMove_apply_left μ _ _
          by_cases htbp : t = bp r
          · right; rw [htbp, hbp_inv r]; exact blockingMove_apply_right μ _ _
          · rw [hreal_upd t htr htbp]; exact hstat t
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | hmem
          · exact blockingMove_apply_left μ _ _
          · by_cases htr : t = r
            · rw [htr]; exact blockingMove_apply_left μ _ _
            by_cases htbp : t = bp r
            · rw [htbp, hbp_inv r]; exact blockingMove_apply_right μ _ _
            · rw [hreal_upd t htr htbp]; exact hdone t hmem
      · refine ⟨μ, hr, hacc, hl, hvr, hstat, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact hmat_r
        · exact hdone t hmem
  obtain ⟨μ₄, hr₄, hacc₄, hl₄, hvr₄, _, hreal₄⟩ :=
    hrebuild (Finset.univ : Finset (RealV φ)).toList
  have hreal_all : ∀ r : RealV φ, μ₄.val (mkReal r) = mkReal (bp r) :=
    fun r => hreal₄ r (Finset.mem_toList.mpr (Finset.mem_univ r))
  -- Step 4.2: close every cleaner `C(j)` via `(r₀(j), r₁(j))`.
  have hclose : ∀ (L : List (Fin (ringLen φ))),
      ∃ μ : Matching (DegNPV φ k),
        KReachable (degNPGraph φ hk1) (degNPProfile φ hk1).rank k μ₄ μ ∧
        IsAcceptable (degNPGraph φ hk1) μ ∧
        PadsLocked φ hk1 μ ∧
        (∀ r : RealV φ, μ.val (mkReal r) = mkReal (bp r)) ∧
        (∀ j ∈ L, IsSleep φ μ j) ∧
        (∀ j ∉ L, IsVR φ μ j) := by
    intro L
    induction L with
    | nil =>
      exact ⟨μ₄, .refl, hacc₄, hl₄, hreal_all,
        fun _ h => absurd h List.not_mem_nil, fun j _ => hvr₄ j⟩
    | cons j rest ih =>
      obtain ⟨μ, hr, hacc, hl, hreals, hsleep, hvr⟩ := ih
      by_cases hj : j ∈ rest
      · refine ⟨μ, hr, hacc, hl, hreals, ?_, ?_⟩
        · intro j' hj'; rcases List.mem_cons.mp hj' with rfl | hm
          · exact hsleep j' hj
          · exact hsleep j' hm
        · intro j' hj'; exact hvr j' (fun hm => hj' (List.mem_cons_of_mem j hm))
      · have hvrj := hvr j hj
        have hbp01 : IsKBlockingPair (degNPGraph φ hk1) (degNPProfile φ hk1).rank k μ
            (mkNP (Sum.inl (j, 0))) (mkNP (Sum.inl (j, 1))) := by
          refine ⟨by change mkCln j 1 ∈ degNPPref φ hk1 (mkCln j 0); simp [degNPPref], ?_, ?_, ?_⟩
          · change μ.val (mkCln j 0) ≠ mkCln j 1
            rw [hvrj.1]; exact mkCln_ne_of_ne_idx (by decide : (0 : Fin 4) ≠ 1)
          · rw [hvrj.1, degNPRank_cln0_r1 φ hk1 j, degNPRank_cln0_self φ hk1 j]; omega
          · rw [hvrj.2.1, degNPRank_cln1_r0 φ hk1 j, degNPRank_cln1_self φ hk1 j]; omega
        obtain ⟨hst, hacc', hl'⟩ := nonpad_step_preserve hacc hl hbp01
        let μ' := blockingMove μ ((degNPGraph φ hk1).ne_of_adj hbp01.1) hbp01.2.1
        have hpres_out : ∀ x, (∀ q : Fin 4, x ≠ mkCln j q) → (∀ q : Fin 4, μ.val x ≠ mkCln j q) →
            μ'.val x = μ.val x := fun _ hx hmx => cln_move_preserves_outside _ _ hx hmx
        have h23' : μ'.val (mkCln j 2) = mkCln j 3 := by
          have h := blockingMove_apply_other μ ((degNPGraph φ hk1).ne_of_adj hbp01.1) hbp01.2.1
            (x := mkCln j 2)
            (mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 0))
            (mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 1))
            (by change mkCln j 2 ≠ μ.val (mkCln j 0); rw [hvrj.1]; exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 0))
            (by change mkCln j 2 ≠ μ.val (mkCln j 1); rw [hvrj.2.1]; exact mkCln_ne_of_ne_idx (by decide : (2 : Fin 4) ≠ 1))
          exact h.trans hvrj.2.2
        refine ⟨μ', hr.tail hst, hacc', hl', ?_, ?_, ?_⟩
        · intro r
          exact (hpres_out (mkReal r) (fun _ h => by cases h)
            (fun _ h => by rw [hreals r] at h; cases h)).trans (hreals r)
        · intro j' hj'
          rcases List.mem_cons.mp hj' with rfl | hm
          · exact ⟨blockingMove_apply_left μ _ _, h23'⟩
          · have hne : j' ≠ j := fun h => hj (h ▸ hm)
            exact (preserve_other_cln_state hne hpres_out).2 (hsleep j' hm)
        · intro j' hj'
          have hne : j' ≠ j := fun h => hj' (h ▸ List.mem_cons_self)
          have hnot : j' ∉ rest := fun hm => hj' (List.mem_cons_of_mem j hm)
          exact (preserve_other_cln_state hne hpres_out).1 (hvr j' hnot)
  obtain ⟨μ₅, hr₅, hacc₅, hl₅, hreals₅, hsleep₅, _⟩ :=
    hclose (Finset.univ : Finset (Fin (ringLen φ))).toList
  have hsleep_all : ∀ j : Fin (ringLen φ), IsSleep φ μ₅ j :=
    fun j => hsleep₅ j (Finset.mem_toList.mpr (Finset.mem_univ j))
  -- Step 4.3: verify `IsKStable μ₅`!
  refine ⟨μ₅, hr₄.trans hr₅, hacc₅, fun x y hbp => ?_⟩
  rcases all_sleep_bp_cases hacc₅ hl₅ hsleep_all hbp with ⟨j₀, hsing⟩ | ⟨r, s, rfl, rfl⟩
  · rw [hreals₅ (realOfRing φ j₀)] at hsing
    exact hbp_ne (realOfRing φ j₀) (mkReal_injective hsing)
  · -- Lift `(mkReal r, mkReal s)` back to `(Sum.inr r, Sum.inr s)` in `profileInc`, contradicting `hBase`!
    have hadj_base : (graphInc φ hk1).Adj (Sum.inr r) (Sum.inr s) :=
      (degNPAdj_real_real_iff φ hk1 r s).mp hbp.1
    have hsh_rs := degNPRank_real_real_shift φ hk1 hadj_base
    have hsh_sr := degNPRank_real_real_shift φ hk1 hadj_base.symm
    have hsh_r := degNPRank_real_real_shift φ hk1 (hbp_adj r)
    have hsh_s := degNPRank_real_real_shift φ hk1 (hbp_adj s)
    apply hBase.2 (Sum.inr r) (Sum.inr s)
    refine ⟨hadj_base, ?_, ?_, ?_⟩
    · rw [hbp_eq r]; intro heq
      exact hbp.2.1 (by rw [hreals₅ r, Sum.inr.inj heq])
    · have hg := hbp.2.2.1
      rw [hreals₅ r, hsh_rs.1, hsh_r.1] at hg
      rw [hbp_eq r]; omega
    · have hg := hbp.2.2.2
      rw [hreals₅ s, hsh_sr.1, hsh_s.1] at hg
      rw [hbp_eq s]; omega

/-! ## Section 5: Bounded-Degree Equivalences (`Δ ≤ 4k + 3`) -/

/-- Forward completeness for `WeakConverges`: for every `k ≥ 2`, if `φ` is satisfiable, then
`(degNPGraph φ hk1, (degNPProfile φ hk1).rank)` is weakly `k`-convergent from every acceptable
matching. -/
theorem weakConverges_degNP_of_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (hsat : φ.Satisfiable) :
    WeakConverges (degNPGraph φ (by omega : 1 ≤ k)) (degNPProfile φ (by omega : 1 ≤ k)).rank k := by
  intro μ₀ hacc₀
  have hk1 : 1 ≤ k := by omega
  rcases ringLen_eq_zero_or_four_le φ with h0 | h4
  · -- Degenerate empty formula (`ringLen φ = 0`, hence `DegNPV φ k` is empty): `μ₀` is vacuously stable!
    refine ⟨μ₀, .refl, hacc₀, fun x _ _ => ?_⟩
    have hcard : Fintype.card (DegNPV φ k) = 0 := by
      have hc := card_DegNPV_eq φ hk1
      have hr : Fintype.card (VarV φ) + Fintype.card (ClauseV φ) = ringLen φ := by
        rw [ringLen_eq_card]; exact (Fintype.card_sum (α := VarV φ) (β := ClauseV φ)).symm
      rw [hc, hr, h0.1]; simp
    exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
  · -- Nonempty formula (`4 ≤ ringLen φ`): execute Stages 1 → 2 → 3 → 4!
    obtain ⟨μ₁, hr₁, hacc₁, hl₁⟩ := stage1_lock_all_pads φ hk1 μ₀ hacc₀
    rcases stage2_all_vr_or_stable φ hk1 h4 hacc₁ hl₁ with
      ⟨μs, hr₂, hstab⟩ | ⟨μ₂, hr₂, hacc₂, hl₂, hvr₂⟩
    · exact ⟨μs, hr₁.trans hr₂, hstab⟩
    · obtain ⟨μ₃, hr₃, hacc₃, hl₃, hvr₃, hsing₃⟩ := stage3_vacuum_all_reals φ hk1 hacc₂ hl₂ hvr₂
      obtain ⟨μs, hr₄, hstab⟩ := stage4_rebuild_and_close φ hk hsat hacc₃ hl₃ hvr₃ hsing₃
      exact ⟨μs, ((hr₁.trans hr₂).trans hr₃).trans hr₄, hstab⟩

/-- Bounded-degree `WeakConverges` equivalence (all `k ≥ 2`, `Δ ≤ 4k + 3`):
for every `k ≥ 2` and every 3-SAT formula `φ`, `(degNPGraph φ hk1, (degNPProfile φ hk1).rank)` is
weakly `k`-convergent from every acceptable matching if and only if `φ` is satisfiable. Together
with 3-SAT NP-hardness and polynomial-time computability (outside Lean), this gives NP-hardness
for each fixed `k ≥ 2` on incomplete-list graphs with `Δ ≤ 4k + 3`. -/
theorem weakConverges_degNP_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (degNPGraph φ (by omega : 1 ≤ k)) (degNPProfile φ (by omega : 1 ≤ k)).rank k ↔
    φ.Satisfiable := by
  constructor
  · intro hwc
    obtain ⟨μs, _, hstab⟩ := hwc (emptyMatching (DegNPV φ k)) (fun _ => Or.inl rfl)
    exact exists_isKStable_degNP_sound φ (by omega : 1 ≤ k) ⟨μs, hstab⟩
  · exact weakConverges_degNP_of_sat φ hk

/-- Equivalence for `WeakConvergesFromEmpty` on `degNPGraph` (`k ≥ 2`, `Δ ≤ 4k + 3`; a sharper
`Δ ≤ 2k` reduction already exists in `Convergence.WeakProfileDeg2k`). -/
theorem weakConvergesFromEmpty_degNP_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (degNPGraph φ (by omega : 1 ≤ k))
      (degNPProfile φ (by omega : 1 ≤ k)).rank k ↔
    φ.Satisfiable := by
  constructor
  · intro ⟨μs, _, hstab⟩
    exact exists_isKStable_degNP_sound φ (by omega : 1 ≤ k) ⟨μs, hstab⟩
  · intro hsat
    exact weakConverges_degNP_of_sat φ hk hsat (emptyMatching (DegNPV φ k)) (fun _ => Or.inl rfl)

/-- Equivalence for `∃ μ, IsKStable` on `degNPGraph` (`k ≥ 2`, `Δ ≤ 4k + 3`; a sharper
`Δ ≤ 2k` reduction already exists in `Complexity.DegreeBoundary`). -/
theorem exists_isKStable_degNP_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (DegNPV φ k),
      IsKStable (degNPGraph φ (by omega : 1 ≤ k)) (degNPProfile φ (by omega : 1 ≤ k)).rank k μ) ↔
    φ.Satisfiable := by
  constructor
  · exact exists_isKStable_degNP_sound φ (by omega : 1 ≤ k)
  · intro hsat
    obtain ⟨μs, _, hstab⟩ :=
      weakConverges_degNP_of_sat φ hk hsat (emptyMatching (DegNPV φ k)) (fun _ => Or.inl rfl)
    exact ⟨μs, hstab⟩

/-- Explicit `k = 2` (`Δ ≤ 11`) degree bound and equivalences. -/
theorem degNPGraph_k2_degree_le (φ : Formula) (x : DegNPV φ 2) :
    (degNPGraph φ (by decide : 1 ≤ 2)).degree x ≤ 11 := by
  have h := degNPGraph_degree_le φ (by decide : 1 ≤ 2) x
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h
  omega

theorem weakConverges_degNP_k2_iff (φ : Formula) :
    WeakConverges (degNPGraph φ (by decide : 1 ≤ 2)) (degNPProfile φ (by decide : 1 ≤ 2)).rank 2 ↔
    φ.Satisfiable :=
  weakConverges_degNP_iff φ (by decide : 2 ≤ 2)

theorem weakConvergesFromEmpty_degNP_k2_iff (φ : Formula) :
    WeakConvergesFromEmpty (degNPGraph φ (by decide : 1 ≤ 2))
      (degNPProfile φ (by decide : 1 ≤ 2)).rank 2 ↔
    φ.Satisfiable :=
  weakConvergesFromEmpty_degNP_iff φ (by decide : 2 ≤ 2)

theorem exists_is2Stable_degNP_iff (φ : Formula) :
    (∃ μ : Matching (DegNPV φ 2),
      IsKStable (degNPGraph φ (by decide : 1 ≤ 2)) (degNPProfile φ (by decide : 1 ≤ 2)).rank 2 μ) ↔
    φ.Satisfiable :=
  exists_isKStable_degNP_iff φ (by decide : 2 ≤ 2)

end Roommates.Convergence.WeakProfileDegNP
