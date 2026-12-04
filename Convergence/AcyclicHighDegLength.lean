import Convergence.Defs
import Convergence.StrongChar
import Convergence.SingleInstance
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Polynomial Convergence Length when `H_k(G)` is Acyclic

Whenever the high-degree subgraph `H_k(G) = G[{v | 2 * k v ≤ G.degree v}]` is acyclic (the exact
graph-level condition of Theorem 1 in `StrongChar.lean`), every active edge satisfies the
**master `dynW` bound** (`dynW_le_master`):
```
dynW(e) ≤ 1 + ∑_{w ∈ H_k(G)} (G.degree w / k w - 1).
```
Consequently:
1. **Vector `k : α → ℕ` (Theorem 8a)**: every `k`-dynamics from any acceptable matching has
   length at most `(n / 2) * (1 + ∑_{w ∈ H_k(G)} (G.degree w / k w - 1)) ≤ (n / 2) * (1 + 2|E|)`
   (`O(n · |E|) ≤ O(n^3)` for `|E| ≥ 1`; matching the `Ω(n^3)` lower bound on `P_m join K_m`,
   which is computed, not formalized in Lean).
2. **Uniform scalar `k ≥ 1` (Theorem 8b)**: `1 + ∑_{w ∈ H_k(G)} (G.degree w / k - 1) ≤ 2 * n`,
   so every `k`-dynamics from any acceptable matching has length at most `(n / 2) * (2 * n) ≤ n^2`
   for **every** `k ≥ 1`. This extends quadratic `O(n^2)` convergence from forests
   (`≤ ⌊n^2 / 4⌋` for arbitrary `rank`, Theorem 2 in `ForestLength.lean`) to all graphs with
   acyclic `H_k(G)` and all `k ≥ 1` (`≤ (n / 2) * (2 * n) ≤ n^2` for `GraphProfile G`). Neither
   Theorem 2 nor Theorem 8b strictly implies the other (Theorem 2 has a 4x sharper bound and needs
   no `GraphProfile` assumptions, whereas Theorem 8b covers non-forests and `k ≥ 2`; in fact
   `⌊n^2 / 4⌋` fails on non-forest graphs with acyclic `H_k(G)`, where the worst-case constant
   lies in `[2/7, 1]`).

Note that strictness (`p.rank_inj`) is never used in this file: the proofs rely only on
`1 ≤ p.rank i j ≤ G.degree i` for adjacent `i, j` and `p.rank i i = G.degree i + 1`.

## Prior work note
Once `H_k(G)` is acyclic (Theorem 1), combining Fanelli & Moscardelli (ECAI 2025,
`hal-05368668v1`) Theorem 1 on the low-degree vertices `V \ H_k(G)` with Theorem 4 (Claims 1–3)
on the forest `H_k(G)` yields the asymptotic polynomial bounds `|σ| ≤ n · |E|` (vector `k`) and
`|σ| ≤ 2 * n^2` (uniform `k ≥ 1`) as a short corollary. This file tightens the uniform constant
to `n^2` from arbitrary starting matchings via one unified active-jump-depth proof
(`dynW_le_master`) inside the framework of `SingleInstance.lean`. By contrast, on a single
strongly convergent (`ActiveJumpAcyclic`) instance without acyclic `H_k(G)`, a dynamics can need
exponentially many moves (known for `k = 1`, shown for each `k ≥ 1` in `ExponentialLength.lean`).
-/

namespace Roommates.Convergence.AcyclicHighDegLength

open SimpleGraph
open Roommates.Convergence
open Roommates.Convergence.StrongChar
open Roommates.Convergence.SingleInstance

/-! ### 1. Component-disjointness lemmas in any acyclic graph -/

section ForestComp

variable {β : Type*}

/-- The `b`-side component of `T` after deleting edge `s(a, b)`. -/
private def comp (T : SimpleGraph β) (a b : β) : Set β :=
  { z | (T.deleteEdges {s(a, b)}).Reachable b z }

private theorem mem_comp_self (T : SimpleGraph β) (a b : β) : b ∈ comp T a b :=
  Reachable.refl b

private theorem not_mem_comp_left {T : SimpleGraph β} (hT : T.IsAcyclic) {a b : β}
    (hab : T.Adj a b) : a ∉ comp T a b := by
  intro hreach
  have hbr : T.IsBridge s(a, b) := (isAcyclic_iff_forall_adj_isBridge.mp hT) hab
  rw [isBridge_iff_adj_and_forall_walk_mem_edges] at hbr
  obtain ⟨p⟩ := hreach
  have hp_in : s(a, b) ∈ (p.reverse.mapLe (deleteEdges_le _)).edges :=
    hbr.2 (p.reverse.mapLe (deleteEdges_le _))
  rw [Walk.edges_map, List.mem_map] at hp_in
  obtain ⟨e, he_mem, he_eq⟩ := hp_in
  have he : e = s(a, b) := by simpa using he_eq
  rw [he] at he_mem
  have hadj := (deleteEdges_adj.mp (p.reverse.adj_of_mem_edges he_mem)).2
  exact hadj (Set.mem_singleton _)

private theorem disjoint_comp_symm {T : SimpleGraph β} (hT : T.IsAcyclic) {a b : β}
    (hab : T.Adj a b) : Disjoint (comp T a b) (comp T b a) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have hba : (T.deleteEdges {s(a, b)}).Reachable a z := by
    unfold comp at h2; simp only [Set.mem_setOf_eq] at h2
    rwa [Sym2.eq_swap] at h2
  exact not_mem_comp_left hT hab (h1.trans hba.symm)

private theorem reachable_delete_other_of_mem_comp {T : SimpleGraph β} (hT : T.IsAcyclic)
    {x y w z : β} (hxy : T.Adj x y) (hz : z ∈ comp T x y) :
    (T.deleteEdges {s(x, w)}).Reachable y z := by
  obtain ⟨p⟩ := hz
  have htr : ∀ {u v : β} (q : (T.deleteEdges {s(x, y)}).Walk u v),
      u ∈ comp T x y → (T.deleteEdges {s(x, w)}).Reachable u v := by
    intro u v q
    induction q with
    | nil => intro _; exact Reachable.refl _
    | @cons u' v' w' hadj rest ih =>
      intro hu'
      have hv' : v' ∈ comp T x y := hu'.trans hadj.reachable
      have hux : u' ≠ x := fun h => not_mem_comp_left hT hxy (h ▸ hu')
      have hvx : v' ≠ x := fun h => not_mem_comp_left hT hxy (h ▸ hv')
      have hne : s(u', v') ≠ s(x, w) := by
        intro h
        have hmem : x ∈ s(u', v') := h ▸ Sym2.mem_mk_left x w
        rw [Sym2.mem_iff] at hmem
        exact hmem.elim (Ne.symm hux) (Ne.symm hvx)
      have hadj' : (T.deleteEdges {s(x, w)}).Adj u' v' := ⟨hadj.1, by simp [hne]⟩
      exact hadj'.reachable.trans (ih hv')
  exact htr p (mem_comp_self T x y)

private theorem disjoint_comp_of_ne {T : SimpleGraph β} (hT : T.IsAcyclic)
    {x w y : β} (hxw : T.Adj x w) (hxy : T.Adj x y) (hwy : w ≠ y) :
    Disjoint (comp T x w) (comp T x y) := by
  rw [Set.disjoint_left]
  intro z hzw hzy
  have hyz : (T.deleteEdges {s(x, w)}).Reachable y z :=
    reachable_delete_other_of_mem_comp hT hxy hzy
  have hyx : (T.deleteEdges {s(x, w)}).Adj y x := by
    rw [deleteEdges_adj]
    refine ⟨hxy.symm, fun h => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hxw.ne h2
    · exact hwy h1.symm
  exact not_mem_comp_left hT hxw ((hzw.trans hyz.symm).trans hyx.reachable)

private theorem comp_subset_of_adj {T : SimpleGraph β} (hT : T.IsAcyclic)
    {u v w : β} (huv : T.Adj u v) (hvw : T.Adj v w) (hwu : w ≠ u) :
    comp T v w ⊆ comp T u v := by
  intro z hz
  have h1 : (T.deleteEdges {s(u, v)}).Reachable w z := by
    have := reachable_delete_other_of_mem_comp (w := u) hT hvw hz
    rwa [Sym2.eq_swap] at this
  have h2 : (T.deleteEdges {s(u, v)}).Adj v w := by
    rw [deleteEdges_adj]
    refine ⟨hvw, fun h => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact huv.ne h1.symm
    · exact hwu h2
  exact h2.reachable.trans h1

end ForestComp

/-! ### 2. Master `dynW` bound when `H_k(G)` is acyclic -/

section MasterBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- High-degree vertex set `H_k(G) = {v : α | 2 * k v ≤ G.degree v}`. -/
def highDegFinset (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) : Finset α :=
  Finset.univ.filter (fun v => 2 * k v ≤ G.degree v)

/-- Remaining jump slots at vertex `w` from rank `r`: `(G.degree w + 1 - r) / k w - 1`. -/
def slots (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) (w : α) (r : ℕ) : ℕ :=
  (G.degree w + 1 - r) / k w - 1

/-- Per-vertex capacity in the master bound: `G.degree w / k w - 1`. -/
def vcap (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) (w : α) : ℕ :=
  G.degree w / k w - 1

omit [DecidableEq α] in
theorem slots_le_vcap (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) (w : α) {r : ℕ}
    (hr : 1 ≤ r) : slots G k w r ≤ vcap G k w := by
  unfold slots vcap
  have h1 : G.degree w + 1 - r ≤ G.degree w := by omega
  have h2 : (G.degree w + 1 - r) / k w ≤ G.degree w / k w := Nat.div_le_div_right h1
  omega

omit [DecidableEq α] in
theorem slots_step_le (G : SimpleGraph α) [DecidableRel G.Adj] {k : α → ℕ}
    (w : α) {r r' : ℕ} (hkw : 1 ≤ k w) (hstep : r + k w ≤ r') (hact : r' + k w ≤ G.degree w + 1) :
    1 + slots G k w r' ≤ slots G k w r := by
  unfold slots
  have hpos : 1 ≤ (G.degree w + 1 - r') / k w := by
    rw [Nat.le_div_iff_mul_le (by omega), one_mul]; omega
  have hge : G.degree w + 1 - r' + k w ≤ G.degree w + 1 - r := by omega
  have hdiv : (G.degree w + 1 - r') / k w + 1 ≤ (G.degree w + 1 - r) / k w := by
    calc (G.degree w + 1 - r') / k w + 1
        = (G.degree w + 1 - r' + k w) / k w := (Nat.add_div_right _ (by omega)).symm
      _ ≤ (G.degree w + 1 - r) / k w := Nat.div_le_div_right hge
  omega

omit [DecidableEq α] in
/-- If `activeJumpRel G p.rank k s(u, z) s(u, v)` holds with `u` as the shared endpoint (for
profile `p` and `∀ v, 1 ≤ k v`; `p.rank_inj` is not used, only `rank_pos`, `rank_le`, and
`rank_self`), then `u` MUST be the pivot, `z ≠ v`, `u ∈ H_k(G)`, `p.rank u v + k u ≤ p.rank u z`,
and `p.rank u z + k u ≤ G.degree u + 1`. -/
private theorem activeJumpRel_pivot_info {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    {u v z : α} (huv : G.Adj u v) (hrel : activeJumpRel G p.rank k s(u, z) s(u, v)) :
    G.Adj u z ∧ z ≠ v ∧ 2 * k u ≤ G.degree u ∧
    p.rank u v + k u ≤ p.rank u z ∧ p.rank u z + k u ≤ G.degree u + 1 := by
  obtain ⟨hact1, hact2, x, y₁, y₂, he1, he2, hjump⟩ := hrel
  have huz : G.Adj u z := by
    rcases hact1 with ⟨a, b, hab, hadj, _, _⟩
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  have hzne : z ≠ v := by
    intro hzv
    subst hzv
    rw [Sym2.eq_iff] at he1 he2
    rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
    · subst h22; have := hk u; omega
    · exact absurd h22.symm huv.ne
    · exact absurd h21.symm huv.ne.symm
    · subst h21; have := hk z; omega
  -- `x` must be `u` because `s(u, z)` and `s(u, v)` with `z ≠ v` intersect uniquely at `u`.
  have hxu : u = x ∧ z = y₁ ∧ v = y₂ := by
    rw [Sym2.eq_iff] at he1 he2
    rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases he2 with ⟨_, rfl⟩ | ⟨h21, h22⟩
      · exact ⟨rfl, rfl, rfl⟩
      · exact absurd h22.symm huv.ne
    · rcases he2 with ⟨h21, _⟩ | ⟨_, h22⟩
      · exact absurd h21 huz.ne
      · exact absurd h22 hzne.symm
  rcases hxu with ⟨rfl, rfl, rfl⟩
  have hact_u : p.rank u z + k u ≤ G.degree u + 1 := by
    rcases hact1 with ⟨a, b, hab, _, ha, hb⟩
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha
    · exact hb
  have hpos := p.rank_pos u v huv
  have hku := hk u
  exact ⟨huz, hzne, by omega, hjump, hact_u⟩

open Classical in
/-- Projection of `comp (G.induce H) ⟨u, hu⟩ ⟨z, hz⟩` back to `Finset α` (empty if `u ∉ H` or
`z ∉ H`). -/
private noncomputable def sideFinset (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ)
    (u z : α) : Finset α :=
  if hu : 2 * k u ≤ G.degree u then
    if hz : 2 * k z ≤ G.degree z then
      Finset.univ.filter fun w =>
        ∃ hw : 2 * k w ≤ G.degree w,
          (⟨w, hw⟩ : {v : α // 2 * k v ≤ G.degree v}) ∈
            comp (G.induce {v : α | 2 * k v ≤ G.degree v}) ⟨u, hu⟩ ⟨z, hz⟩
    else ∅
  else ∅

open Classical in
/-- All vertices of `H_k(G)` in subtrees of `H_k(G) - u` rooted at neighbors `z` of `u` with
`p.rank u z ≥ r`. -/
private noncomputable def branchFinset (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (k : α → ℕ) (u : α) (r : ℕ) : Finset α :=
  (Finset.univ.filter fun z => G.Adj u z ∧ r ≤ p.rank u z).biUnion (fun z => sideFinset G k u z)

open Classical in
omit [DecidableEq α] in
private theorem sideFinset_subset_highDeg {G : SimpleGraph α} [DecidableRel G.Adj] (k : α → ℕ)
    (u z : α) : sideFinset G k u z ⊆ highDegFinset G k := by
  intro w hw
  unfold sideFinset at hw
  split_ifs at hw with hu hz
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hw', _⟩
    simp [highDegFinset, hw']
  · simp at hw
  · simp at hw

open Classical in
omit [DecidableEq α] in
private theorem mem_sideFinset_self {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    {u z : α} (hu : 2 * k u ≤ G.degree u) (hz : 2 * k z ≤ G.degree z) :
    z ∈ sideFinset G k u z := by
  unfold sideFinset
  rw [dif_pos hu, dif_pos hz]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hz, mem_comp_self _ _ _⟩

open Classical in
omit [DecidableEq α] in
private theorem not_mem_sideFinset_left {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hH : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic)
    {u z : α} (huz : G.Adj u z) : u ∉ sideFinset G k u z := by
  unfold sideFinset
  split_ifs with hu hz
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro hu' hmem
    exact not_mem_comp_left hH (show (G.induce _).Adj ⟨u, hu⟩ ⟨z, hz⟩ from huz) hmem
  · simp
  · simp

open Classical in
omit [DecidableEq α] in
private theorem disjoint_sideFinset_symm {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hH : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic)
    {u v : α} (huv : G.Adj u v) : Disjoint (sideFinset G k u v) (sideFinset G k v u) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  unfold sideFinset at h1 h2
  split_ifs at h1 with hu hv
  · rw [dif_pos hv, dif_pos hu] at h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨hw1, hm1⟩
    rcases h2 with ⟨hw2, hm2⟩
    exact Set.disjoint_left.mp
      (disjoint_comp_symm hH (show (G.induce _).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)) hm1 hm2
  · simp at h1
  · simp at h1

open Classical in
omit [DecidableEq α] in
private theorem disjoint_sideFinset_of_ne {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hH : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic)
    {u z₁ z₂ : α} (hz1 : G.Adj u z₁) (hz2 : G.Adj u z₂) (hne : z₁ ≠ z₂) :
    Disjoint (sideFinset G k u z₁) (sideFinset G k u z₂) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  unfold sideFinset at h1 h2
  split_ifs at h1 with hu h1k
  · rw [dif_pos hu] at h2
    split_ifs at h2 with h2k
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨hw1, hm1⟩
      rcases h2 with ⟨hw2, hm2⟩
      have hne' : (⟨z₁, h1k⟩ : {v : α // 2 * k v ≤ G.degree v}) ≠ ⟨z₂, h2k⟩ :=
        fun h => hne (congrArg Subtype.val h)
      exact Set.disjoint_left.mp
        (disjoint_comp_of_ne hH (show (G.induce _).Adj ⟨u, hu⟩ ⟨z₁, h1k⟩ from hz1)
          (show (G.induce _).Adj ⟨u, hu⟩ ⟨z₂, h2k⟩ from hz2) hne') hm1 hm2
    · simp at h2
  · simp at h1
  · simp at h1

open Classical in
omit [DecidableEq α] in
private theorem sideFinset_subset_of_adj {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hH : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic)
    {u z y : α} (hu : 2 * k u ≤ G.degree u) (huz : G.Adj u z) (hzy : G.Adj z y) (hyu : y ≠ u) :
    sideFinset G k z y ⊆ sideFinset G k u z := by
  intro w hw
  unfold sideFinset at hw ⊢
  split_ifs at hw with hz hy
  · rw [dif_pos hu, dif_pos hz]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rcases hw with ⟨hw', hm⟩
    have hyu' : (⟨y, hy⟩ : {v : α // 2 * k v ≤ G.degree v}) ≠ ⟨u, hu⟩ :=
      fun h => hyu (congrArg Subtype.val h)
    exact ⟨hw', comp_subset_of_adj hH (show (G.induce _).Adj ⟨u, hu⟩ ⟨z, hz⟩ from huz)
      (show (G.induce _).Adj ⟨z, hz⟩ ⟨y, hy⟩ from hzy) hyu' hm⟩
  · simp at hw
  · simp at hw

open Classical in
/-- Auxiliary side-supremum of `dynW` at endpoint `u` of edge `s(u, v)`. -/
private noncomputable def sideSup {G : SimpleGraph α} [DecidableRel G.Adj]
    {rank : α → α → ℕ} {k : α → ℕ} (hacyc : ActiveJumpAcyclic G rank k) (u v : α) : ℕ :=
  (Finset.univ : Finset α).sup fun z =>
    if activeJumpRel G rank k s(u, z) s(u, v) then dynW G rank k hacyc s(u, z) else 0

open Classical in
/-- Key inductive lemma: for every adjacent pair `s(u, v)` when `H_k(G)` is acyclic,
`sideSup hacyc u v ≤ slots G k u (p.rank u v) + ∑ w ∈ branchFinset G p k u (p.rank u v + k u), vcap G k w`. -/
private theorem sideSup_le_slots_add_branch {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hH : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic)
    (hacyc : ActiveJumpAcyclic G p.rank k) :
    ∀ e : Sym2 α, ∀ u v : α, e = s(u, v) → G.Adj u v →
      sideSup hacyc u v ≤
        slots G k u (p.rank u v) +
          ∑ w ∈ branchFinset G p k u (p.rank u v + k u), vcap G k w := by
  intro e
  induction e using (wf_activeJumpRel hacyc).induction with
  | h e ih =>
    intro u v he huv
    unfold sideSup
    rw [Finset.sup_le_iff]
    intro z _
    split_ifs with hrel
    · obtain ⟨huz, hzne, huH, hjump, hact_uz⟩ := activeJumpRel_pivot_info p hk huv hrel
      rw [dynW_eq hacyc huz]
      have ih_u : sideSup hacyc u z ≤
          slots G k u (p.rank u z) +
            ∑ w ∈ branchFinset G p k u (p.rank u z + k u), vcap G k w :=
        ih s(u, z) (he ▸ hrel) u z rfl huz
      have ih_z : sideSup hacyc z u ≤
          slots G k z (p.rank z u) +
            ∑ w ∈ branchFinset G p k z (p.rank z u + k z), vcap G k w :=
        ih s(u, z) (he ▸ hrel) z u (Sym2.eq_swap) huz.symm
      have hswap : (Finset.univ.sup fun z_1 => if activeJumpRel G p.rank k s(z, z_1) s(u, z) then dynW G p.rank k hacyc s(z, z_1) else 0) = sideSup hacyc z u := by
        unfold sideSup; congr 1; funext z_1; rw [show s(u, z) = s(z, u) from Sym2.eq_swap]
      rw [hswap]
      change 1 + sideSup hacyc u z + sideSup hacyc z u ≤ _
      have hslot_u : 1 + slots G k u (p.rank u z) ≤ slots G k u (p.rank u v) :=
        slots_step_le G u (hk u) hjump hact_uz
      -- Bound `sideSup hacyc z u ≤ ∑ w ∈ sideFinset G k u z, vcap G k w`.
      have hz_side : sideSup hacyc z u ≤ ∑ w ∈ sideFinset G k u z, vcap G k w := by
        by_cases hzH : 2 * k z ≤ G.degree z
        · have hsub_z : branchFinset G p k z (p.rank z u + k z) ⊆ (sideFinset G k u z).erase z := by
            intro w hw
            rw [branchFinset, Finset.mem_biUnion] at hw
            rcases hw with ⟨y, hy, hwy⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            have hyu : y ≠ u := by
              intro h; subst h; have := hk z; omega
            rw [Finset.mem_erase]
            refine ⟨fun h => not_mem_sideFinset_left hH hy.1 (h ▸ hwy), ?_⟩
            exact sideFinset_subset_of_adj hH huH huz hy.1 hyu hwy
          have hz_mem : z ∈ sideFinset G k u z := mem_sideFinset_self huH hzH
          have hsum_z : vcap G k z + ∑ w ∈ branchFinset G p k z (p.rank z u + k z), vcap G k w ≤
              ∑ w ∈ sideFinset G k u z, vcap G k w := by
            calc vcap G k z + ∑ w ∈ branchFinset G p k z (p.rank z u + k z), vcap G k w
                ≤ vcap G k z + ∑ w ∈ (sideFinset G k u z).erase z, vcap G k w :=
                  Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub_z) _
              _ = ∑ w ∈ sideFinset G k u z, vcap G k w := Finset.add_sum_erase _ _ hz_mem
          have hsz : slots G k z (p.rank z u) ≤ vcap G k z :=
            slots_le_vcap G k z (p.rank_pos z u huz.symm)
          omega
        · -- If `z ∉ H_k(G)`, then `sideSup hacyc z u = 0` because no jump can pivot at `z`.
          have hzero : sideSup hacyc z u ≤ 0 := by
            unfold sideSup
            rw [Finset.sup_le_iff]
            intro y _
            split_ifs with hrel_z
            · obtain ⟨_, _, hzH', _, _⟩ := activeJumpRel_pivot_info p hk huz.symm hrel_z
              exact absurd hzH' hzH
            · exact le_rfl
          exact le_trans hzero (Nat.zero_le _)
      -- `sideFinset G k u z` and `branchFinset G p k u (p.rank u z + k u)` are disjoint subsets of
      -- `branchFinset G p k u (p.rank u v + k u)`.
      have hdisj : Disjoint (sideFinset G k u z) (branchFinset G p k u (p.rank u z + k u)) := by
        rw [Finset.disjoint_right]
        intro w hw
        rw [branchFinset, Finset.mem_biUnion] at hw
        rcases hw with ⟨z', hz', hwz'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
        have hne : z ≠ z' := by
          intro h; subst h; have := hk u; omega
        exact Finset.disjoint_right.mp (disjoint_sideFinset_of_ne hH huz hz'.1 hne) hwz'
      have hsub_u : sideFinset G k u z ∪ branchFinset G p k u (p.rank u z + k u) ⊆
          branchFinset G p k u (p.rank u v + k u) := by
        rw [Finset.union_subset_iff]
        constructor
        · intro w hw
          rw [branchFinset, Finset.mem_biUnion]
          exact ⟨z, by simp [huz, hjump], hw⟩
        · intro w hw
          rw [branchFinset, Finset.mem_biUnion] at hw ⊢
          rcases hw with ⟨z', hz', hwz'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
          exact ⟨z', by simp [hz'.1]; omega, hwz'⟩
      have hsum_all :
          (∑ w ∈ sideFinset G k u z, vcap G k w) +
            (∑ w ∈ branchFinset G p k u (p.rank u z + k u), vcap G k w) ≤
            ∑ w ∈ branchFinset G p k u (p.rank u v + k u), vcap G k w := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset hsub_u
      omega
    · exact Nat.zero_le _

open Classical in
/-- **Master `dynW` bound**: when `H_k(G)` is acyclic, every active edge satisfies
`dynW(e) ≤ 1 + ∑ w ∈ highDegFinset G k, (G.degree w / k w - 1)`. -/
theorem dynW_le_master {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hH : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic)
    (hacyc : ActiveJumpAcyclic G p.rank k) {e : Sym2 α}
    (hact : IsActiveEdge G p.rank k e) :
    dynW G p.rank k hacyc e ≤ 1 + ∑ w ∈ highDegFinset G k, vcap G k w := by
  rcases hact with ⟨u, v, rfl, huv, _, _⟩
  rw [dynW_eq hacyc huv]
  have hswap : (Finset.univ.sup fun z => if activeJumpRel G p.rank k s(v, z) s(u, v) then dynW G p.rank k hacyc s(v, z) else 0) = sideSup hacyc v u := by
    unfold sideSup; congr 1; funext z; rw [show s(u, v) = s(v, u) from Sym2.eq_swap]
  rw [hswap]
  change 1 + sideSup hacyc u v + sideSup hacyc v u ≤ _
  -- Helper: bound `sideSup hacyc a b` inside `S(a, b) = (if a ∈ H then {a} else ∅) ∪ branch(a, rank a b + k a)`
  -- and show `S(u, v)` and `S(v, u)` are disjoint subsets of `highDegFinset G k`!
  have hside : ∀ a b : α, G.Adj a b →
      sideSup hacyc a b ≤
        ∑ w ∈ (if 2 * k a ≤ G.degree a then insert a (branchFinset G p k a (p.rank a b + k a)) else ∅),
          vcap G k w := by
    intro a b hab
    split_ifs with haH
    · have hle := sideSup_le_slots_add_branch p hk hH hacyc s(a, b) a b rfl hab
      have ha_not : a ∉ branchFinset G p k a (p.rank a b + k a) := by
        rw [branchFinset, Finset.mem_biUnion]
        rintro ⟨z, hz, haz⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact not_mem_sideFinset_left hH hz.1 haz
      rw [Finset.sum_insert ha_not]
      have hsl := slots_le_vcap G k a (p.rank_pos a b hab)
      omega
    · have hzero : sideSup hacyc a b ≤ 0 := by
        unfold sideSup
        rw [Finset.sup_le_iff]
        intro z _
        split_ifs with hrel
        · obtain ⟨_, _, haH', _, _⟩ := activeJumpRel_pivot_info p hk hab hrel
          exact absurd haH' haH
        · exact le_rfl
      exact le_trans hzero (Nat.zero_le _)
  let Su := if 2 * k u ≤ G.degree u then insert u (branchFinset G p k u (p.rank u v + k u)) else ∅
  let Sv := if 2 * k v ≤ G.degree v then insert v (branchFinset G p k v (p.rank v u + k v)) else ∅
  have hSu_sub : Su ⊆ highDegFinset G k := by
    intro w hw
    dsimp only [Su] at hw
    split_ifs at hw with huH
    · rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp [highDegFinset, huH]
      · rw [branchFinset, Finset.mem_biUnion] at hw
        rcases hw with ⟨z, _, hwz⟩
        exact sideFinset_subset_highDeg k u z hwz
    · simp at hw
  have hSv_sub : Sv ⊆ highDegFinset G k := by
    intro w hw
    dsimp only [Sv] at hw
    split_ifs at hw with hvH
    · rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp [highDegFinset, hvH]
      · rw [branchFinset, Finset.mem_biUnion] at hw
        rcases hw with ⟨z, _, hwz⟩
        exact sideFinset_subset_highDeg k v z hwz
    · simp at hw
  -- `Su` and `Sv` are disjoint! If both `u ∈ H` and `v ∈ H`, `Su ⊆ sideFinset G k v u` and
  -- `Sv ⊆ sideFinset G k u v`, which are disjoint by `disjoint_sideFinset_symm`!
  have hdisj : Disjoint Su Sv := by
    dsimp only [Su, Sv]
    split_ifs with huH hvH
    · have h1 : insert u (branchFinset G p k u (p.rank u v + k u)) ⊆ sideFinset G k v u := by
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact mem_sideFinset_self hvH huH
        · rw [branchFinset, Finset.mem_biUnion] at hw
          rcases hw with ⟨z, hz, hwz⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have hzv : z ≠ v := by intro h; subst h; have := hk u; omega
          exact sideFinset_subset_of_adj hH hvH huv.symm hz.1 hzv hwz
      have h2 : insert v (branchFinset G p k v (p.rank v u + k v)) ⊆ sideFinset G k u v := by
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact mem_sideFinset_self huH hvH
        · rw [branchFinset, Finset.mem_biUnion] at hw
          rcases hw with ⟨z, hz, hwz⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have hzu : z ≠ u := by intro h; subst h; have := hk v; omega
          exact sideFinset_subset_of_adj hH huH huv hz.1 hzu hwz
      exact (disjoint_sideFinset_symm hH huv).symm.mono h1 h2
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  have h1 : sideSup hacyc u v ≤ ∑ w ∈ Su, vcap G k w := hside u v huv
  have h2 : sideSup hacyc v u ≤ ∑ w ∈ Sv, vcap G k w := hside v u huv.symm
  have hunion : (∑ w ∈ Su, vcap G k w) + (∑ w ∈ Sv, vcap G k w) ≤
      ∑ w ∈ highDegFinset G k, vcap G k w := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset hSu_sub hSv_sub)
  omega

/-- **Theorem 8a (Master convergence-length bound for arbitrary vector `k : α → ℕ`)**:
Whenever `H_k(G)` is acyclic and `∀ v, 1 ≤ k v`, every vector-`k`-dynamics from any acceptable
initial matching has length at most `(n / 2) * (1 + ∑ w ∈ highDegFinset G k, (G.degree w / k w - 1))`. -/
theorem vecStrongConvergesIn_of_highDeg_acyclic_master {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hH : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) :
    VecStrongConvergesIn G p.rank k
      ((Fintype.card α / 2) * (1 + ∑ w ∈ highDegFinset G k, (G.degree w / k w - 1))) := by
  have hstrong : VecStrongConverges G p.rank k :=
    vecStrongConverges_of_highDeg_acyclic G p hk hH
  have hacyc : ActiveJumpAcyclic G p.rank k :=
    (vecStrongConverges_iff_activeJumpAcyclic p hk).1 hstrong
  exact vecStrongConvergesIn_of_activeJumpAcyclic_bound p hacyc
    (1 + ∑ w ∈ highDegFinset G k, vcap G k w)
    (fun _ hact => dynW_le_master p hk hH hacyc hact)

/-- **Corollary 8a (Cubic upper bound `O(n · |E|) ≤ O(n^3)` for heterogeneous vector `k`)**:
Whenever `H_k(G)` is acyclic and `∀ v, 1 ≤ k v`, every vector-`k`-dynamics has length at most
`(n / 2) * (1 + 2 * |E(G)|)` (matching the `Ω(n^3)` lower bound on `P_m join K_m`, which is
computed, not formalized in Lean). -/
theorem vecStrongConvergesIn_of_highDeg_acyclic_edges {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hH : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) :
    VecStrongConvergesIn G p.rank k
      ((Fintype.card α / 2) * (1 + 2 * G.edgeFinset.card)) := by
  have hmaster := vecStrongConvergesIn_of_highDeg_acyclic_master p hk hH
  have hsum : ∑ w ∈ highDegFinset G k, (G.degree w / k w - 1) ≤ 2 * G.edgeFinset.card := by
    calc ∑ w ∈ highDegFinset G k, (G.degree w / k w - 1)
        ≤ ∑ w ∈ highDegFinset G k, G.degree w :=
          Finset.sum_le_sum fun w _ => le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
      _ ≤ ∑ w : α, G.degree w := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  intro h σ hdyn
  exact le_trans (hmaster h σ hdyn) (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsum 1))

end MasterBound

/-! ### 3. Uniform scalar `k ≥ 1`: Quadratic bound `O(n^2)` whenever `H_k(G)` is acyclic -/

section UniformQuadratic

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- In any finite acyclic graph `T` on `β`, `T.edgeFinset.card ≤ Fintype.card β`
(in fact each connected component `C` is a tree with `|E(C)| + 1 = |V(C)|`). -/
private theorem card_edgeFinset_le_card_of_isAcyclic {β : Type*} [Fintype β]
    (T : SimpleGraph β) (hT : T.IsAcyclic) :
    T.edgeFinset.card ≤ Fintype.card β := by
  let comps : Finset T.ConnectedComponent := Finset.univ.image T.connectedComponentMk
  have hedge_comp : ∀ c : T.ConnectedComponent,
      (T.edgeFinset.filter fun e => ∀ u ∈ e, T.connectedComponentMk u = c).card ≤
        (Finset.univ.filter fun v : β => T.connectedComponentMk v = c).card := by
    intro c
    by_cases hne : (Finset.univ.filter fun v : β => T.connectedComponentMk v = c).Nonempty
    · let Vc := { v : β // T.connectedComponentMk v = c }
      let Tc : SimpleGraph Vc := T.induce { v : β | T.connectedComponentMk v = c }
      haveI : Nonempty Vc := by
        rcases hne with ⟨v0, hv0⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv0
        exact ⟨⟨v0, hv0⟩⟩
      have hconn : Tc.Connected := by
        refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
        have hreach : T.Reachable u v :=
          SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
        obtain ⟨p⟩ := hreach
        have hlift : ∀ {a b : β} (q : T.Walk a b) (ha : T.connectedComponentMk a = c),
            Tc.Reachable ⟨a, ha⟩ ⟨b, (SimpleGraph.ConnectedComponent.sound q.reachable).symm.trans ha⟩ := by
          intro a b q
          induction q with
          | nil => intro ha; exact Reachable.refl _
          | @cons a' b' d' hadj rest ih =>
            intro ha'
            have hb' : T.connectedComponentMk b' = c :=
              (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans ha'
            have hstep : Tc.Adj ⟨a', ha'⟩ ⟨b', hb'⟩ := hadj
            exact hstep.reachable.trans (ih hb')
        exact hlift p hu
      have hacyc_c : Tc.IsAcyclic := by
        intro ⟨v, hv⟩ p hp
        exact hT (p.map (SimpleGraph.Embedding.induce (G := T) _).toHom)
          (hp.map (SimpleGraph.Embedding.induce (G := T) _).injective)
      have htree : Tc.IsTree := ⟨hconn, hacyc_c⟩
      have hcard_tree : Tc.edgeFinset.card + 1 = Fintype.card Vc := htree.card_edgeFinset
      have hsub : (T.edgeFinset.filter fun e => ∀ u ∈ e, T.connectedComponentMk u = c) ⊆
          Tc.edgeFinset.image (Sym2.map Subtype.val) := by
        intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        rcases he with ⟨he_edge, he_c⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv : T.Adj u v := he_edge
          have hu : T.connectedComponentMk u = c := he_c u (Sym2.mem_mk_left u v)
          have hv : T.connectedComponentMk v = c := he_c v (Sym2.mem_mk_right u v)
          rw [Finset.mem_image]
          refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
          rw [SimpleGraph.mem_edgeFinset]
          exact huv
      have hcard_V : Fintype.card Vc =
          (Finset.univ.filter fun v : β => T.connectedComponentMk v = c).card := by
        rw [Fintype.card_subtype]
      calc (T.edgeFinset.filter fun e => ∀ u ∈ e, T.connectedComponentMk u = c).card
          ≤ (Tc.edgeFinset.image (Sym2.map Subtype.val)).card := Finset.card_le_card hsub
        _ ≤ Tc.edgeFinset.card := Finset.card_image_le
        _ ≤ Fintype.card Vc := by omega
        _ = (Finset.univ.filter fun v : β => T.connectedComponentMk v = c).card := hcard_V
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hempty : (T.edgeFinset.filter fun e => ∀ u ∈ e, T.connectedComponentMk u = c) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          have hu : u ∈ Finset.univ.filter (fun x : β => T.connectedComponentMk x = c) := by
            simp [he.2 u (Sym2.mem_mk_left u v)]
          rw [hne] at hu; simp at hu
      rw [hempty, hne]; simp
  have hcover : T.edgeFinset ⊆ comps.biUnion
      (fun c => T.edgeFinset.filter fun e => ∀ u ∈ e, T.connectedComponentMk u = c) := by
    intro e he
    rw [Finset.mem_biUnion]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      refine ⟨T.connectedComponentMk u, Finset.mem_image_of_mem _ (Finset.mem_univ u), ?_⟩
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨he, fun x hx => ?_⟩
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact (SimpleGraph.ConnectedComponent.sound he.reachable).symm
  calc T.edgeFinset.card
      ≤ (comps.biUnion
          (fun c => T.edgeFinset.filter fun e => ∀ u ∈ e, T.connectedComponentMk u = c)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ c ∈ comps,
          (T.edgeFinset.filter fun e => ∀ u ∈ e, T.connectedComponentMk u = c).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ c ∈ comps,
          (Finset.univ.filter fun v : β => T.connectedComponentMk v = c).card :=
        Finset.sum_le_sum fun c _ => hedge_comp c
    _ = Fintype.card β := by
        rw [← Finset.card_biUnion]
        · convert Finset.card_univ
          ext v; simp only [comps, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
            Finset.mem_filter, true_and, iff_true]
          exact ⟨T.connectedComponentMk v, ⟨v, rfl⟩, rfl⟩
        · intro c₁ _ c₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)

open Classical in
/-- Degree-sum bound for uniform scalar `k ≥ 1` when `H_k(G)` is acyclic:
`1 + ∑ w ∈ highDegFinset G (fun _ => k), (G.degree w / k - 1) ≤ 2 * Fintype.card α`. -/
theorem uniform_master_bound_le_two_mul_card {G : SimpleGraph α} [DecidableRel G.Adj]
    [Nonempty α] {k : ℕ} (hk : 1 ≤ k)
    (hH : (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic) :
    1 + ∑ w ∈ highDegFinset G (fun _ => k), (G.degree w / k - 1) ≤ 2 * Fintype.card α := by
  let H := highDegFinset G (fun _ => k)
  let L := Finset.univ.filter (fun v : α => ¬ 2 * k ≤ G.degree v)
  have hHL_card : H.card + L.card = Fintype.card α := by
    have hdisj : Disjoint H L := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [H, highDegFinset, L, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    convert Finset.card_univ
    ext v; simp only [H, highDegFinset, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; exact Classical.em _
  have hdeg_split : ∀ w ∈ H,
      G.degree w = ((G.neighborFinset w).filter (fun u => u ∈ H)).card +
        ((G.neighborFinset w).filter (fun u => u ∈ L)).card := by
    intro w _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint ((G.neighborFinset w).filter (fun u => u ∈ H))
        ((G.neighborFinset w).filter (fun u => u ∈ L)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [H, highDegFinset, L, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext u
    simp only [H, highDegFinset, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu; rcases Classical.em (2 * k ≤ G.degree u) with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  let TH := G.induce {v : α | 2 * k ≤ G.degree v}
  have hsum_HH : ∑ w ∈ H, ((G.neighborFinset w).filter (fun u => u ∈ H)).card ≤ 2 * H.card := by
    have hdeg_eq : ∑ w ∈ H, ((G.neighborFinset w).filter (fun u => u ∈ H)).card =
        ∑ x : {v : α // 2 * k ≤ G.degree v}, TH.degree x := by
      symm
      rw [Finset.sum_subtype H (p := fun v => 2 * k ≤ G.degree v)
        (f := fun v => ((G.neighborFinset v).filter (fun u => u ∈ H)).card)
        (by simp [H, highDegFinset])]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let e : { y : {v : α // 2 * k ≤ G.degree v} // y ∈ TH.neighborFinset x } ≃
          { u : α // u ∈ (G.neighborFinset x.1).filter (fun u => u ∈ H) } :=
        { toFun := fun ⟨⟨u, hu⟩, hadj⟩ =>
            have h1 : G.Adj x.1 u := by simpa [TH, SimpleGraph.mem_neighborFinset] using hadj
            ⟨u, by simp [H, highDegFinset, SimpleGraph.mem_neighborFinset, h1, hu]⟩
          invFun := fun ⟨u, hu⟩ =>
            have h1 : G.Adj x.1 u ∧ 2 * k ≤ G.degree u := by
              simpa [H, highDegFinset, SimpleGraph.mem_neighborFinset] using hu
            ⟨⟨u, h1.2⟩, by simpa [TH, SimpleGraph.mem_neighborFinset] using h1.1⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr e
    rw [hdeg_eq]
    have htwice : ∑ x : {v : α // 2 * k ≤ G.degree v}, TH.degree x = 2 * TH.edgeFinset.card :=
      TH.sum_degrees_eq_twice_card_edges
    rw [htwice]
    have hle : TH.edgeFinset.card ≤ Fintype.card {v : α // 2 * k ≤ G.degree v} := by
      convert card_edgeFinset_le_card_of_isAcyclic TH hH
    have hcardH : Fintype.card {v : α // 2 * k ≤ G.degree v} = H.card := by
      rw [Fintype.card_subtype]; rfl
    omega
  have hsum_HL : ∑ w ∈ H, ((G.neighborFinset w).filter (fun u => u ∈ L)).card ≤
      (2 * k - 1) * L.card := by
    have hswap : ∑ w ∈ H, ((G.neighborFinset w).filter (fun u => u ∈ L)).card =
        ∑ u ∈ L, ((G.neighborFinset u).filter (fun w => w ∈ H)).card := by
      have h1 : ∀ w ∈ H, ((G.neighborFinset w).filter (fun u => u ∈ L)).card =
          ∑ u ∈ L, if G.Adj w u then 1 else 0 := by
        intro w _
        rw [← Finset.card_filter]
        congr 1; ext u
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      have h2 : ∀ u ∈ L, ((G.neighborFinset u).filter (fun w => w ∈ H)).card =
          ∑ w ∈ H, if G.Adj w u then 1 else 0 := by
        intro u _
        rw [← Finset.card_filter]
        congr 1; ext w
        simp [SimpleGraph.mem_neighborFinset, and_comm, SimpleGraph.adj_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    rw [hswap]
    calc ∑ u ∈ L, ((G.neighborFinset u).filter (fun w => w ∈ H)).card
        ≤ ∑ u ∈ L, (G.neighborFinset u).card :=
          Finset.sum_le_sum fun u _ => Finset.card_filter_le _ _
      _ = ∑ u ∈ L, G.degree u :=
          Finset.sum_congr rfl fun u _ => SimpleGraph.card_neighborFinset_eq_degree G u
      _ ≤ ∑ _u ∈ L, (2 * k - 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          omega
      _ = (2 * k - 1) * L.card := by simp [Nat.mul_comm]
  have hmul_sum : k * ∑ w ∈ H, (G.degree w / k - 1) + k * H.card ≤ ∑ w ∈ H, G.degree w := by
    rw [Finset.mul_sum, show k * H.card = ∑ _w ∈ H, k by simp [Nat.mul_comm], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    simp only [H, highDegFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hge1 : 1 ≤ G.degree w / k := by
      rw [Nat.le_div_iff_mul_le (by omega), one_mul]; omega
    have h1 : k * (G.degree w / k - 1) + k = k * (G.degree w / k) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hge1]
    rw [h1]
    exact Nat.mul_div_le (G.degree w) k
  have hsum_deg : ∑ w ∈ H, G.degree w ≤ 2 * H.card + (2 * k - 1) * L.card := by
    calc ∑ w ∈ H, G.degree w
        = ∑ w ∈ H, (((G.neighborFinset w).filter (fun u => u ∈ H)).card +
            ((G.neighborFinset w).filter (fun u => u ∈ L)).card) :=
          Finset.sum_congr rfl hdeg_split
      _ = (∑ w ∈ H, ((G.neighborFinset w).filter (fun u => u ∈ H)).card) +
            (∑ w ∈ H, ((G.neighborFinset w).filter (fun u => u ∈ L)).card) :=
          Finset.sum_add_distrib
      _ ≤ 2 * H.card + (2 * k - 1) * L.card := Nat.add_le_add hsum_HH hsum_HL
  by_cases hH0 : H.card = 0
  · have hHe : H = ∅ := Finset.card_eq_zero.mp hH0
    change 1 + ∑ w ∈ H, (G.degree w / k - 1) ≤ 2 * Fintype.card α
    rw [hHe, Finset.sum_empty]
    have := Fintype.card_pos (α := α); omega
  · have hkey : k * (1 + ∑ w ∈ H, (G.degree w / k - 1)) ≤ k * (2 * Fintype.card α) := by
      have hk1 : k * 1 ≤ k * H.card := Nat.mul_le_mul_left k (by omega)
      have h2H : 2 * H.card ≤ k * (2 * H.card) := by
        have := Nat.mul_le_mul_right (2 * H.card) hk; omega
      have h2L : (2 * k - 1) * L.card ≤ k * (2 * L.card) := by
        calc (2 * k - 1) * L.card ≤ (2 * k) * L.card := Nat.mul_le_mul_right _ (by omega)
          _ = k * (2 * L.card) := by rw [Nat.mul_comm 2 k, Nat.mul_assoc]
      calc k * (1 + ∑ w ∈ H, (G.degree w / k - 1))
          = k * 1 + k * ∑ w ∈ H, (G.degree w / k - 1) := Nat.mul_add _ _ _
        _ ≤ k * H.card + k * ∑ w ∈ H, (G.degree w / k - 1) := Nat.add_le_add_right hk1 _
        _ ≤ 2 * H.card + (2 * k - 1) * L.card := by omega
        _ ≤ k * (2 * H.card) + k * (2 * L.card) := Nat.add_le_add h2H h2L
        _ = k * (2 * H.card + 2 * L.card) := (Nat.mul_add _ _ _).symm
        _ = k * (2 * (H.card + L.card)) := by rw [← Nat.mul_add]
        _ = k * (2 * Fintype.card α) := by rw [hHL_card]
    exact Nat.le_of_mul_le_mul_left hkey (by omega)

/-- **Theorem 8b (Uniform `O(n^2)` convergence length for EVERY `k ≥ 1` whenever `H_k(G)` is acyclic)**:
Extends quadratic `O(n^2)` convergence from forests (Theorem 2, `≤ ⌊n^2 / 4⌋` for arbitrary `rank`)
to all graphs with acyclic `H_k(G) = G[{v | 2 * k ≤ G.degree v}]` and all `k ≥ 1`: every
`k`-dynamics from any acceptable initial matching under a bounded-rank profile `p` (`p.rank_inj`
unused) has length at most `(n / 2) * (2 * n) ≤ n^2`. -/
theorem strongConvergesIn_of_highDeg_acyclic_quad {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hH : (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic) :
    StrongConvergesIn G p.rank k ((Fintype.card α / 2) * (2 * Fintype.card α)) := by
  by_cases hα : Fintype.card α = 0
  · intro h σ ⟨_, hsteps⟩
    by_contra hgt
    have h0 : 0 < h := by omega
    obtain ⟨_, u, _, _, _⟩ := hsteps ⟨0, h0⟩
    have := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  · rw [strongConvergesIn_iff_vec]
    have hmaster := vecStrongConvergesIn_of_highDeg_acyclic_master p (k := fun _ => k) (fun _ => hk) hH
    haveI : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    have hbound := uniform_master_bound_le_two_mul_card hk hH
    intro h σ hdyn
    exact le_trans (hmaster h σ hdyn) (Nat.mul_le_mul_left _ hbound)

/-- Clean `n^2` corollary of Theorem 8b: for every `k ≥ 1` and every graph with acyclic `H_k(G)`,
every `k`-dynamics from any acceptable matching has length at most `n^2`. -/
theorem strongConvergesIn_of_highDeg_acyclic_sq {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hH : (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic) :
    StrongConvergesIn G p.rank k (Fintype.card α * Fintype.card α) := by
  have hq := strongConvergesIn_of_highDeg_acyclic_quad p hk hH
  intro h σ hdyn
  have hle : (Fintype.card α / 2) * (2 * Fintype.card α) ≤ Fintype.card α * Fintype.card α := by
    have h1 : (Fintype.card α / 2) * 2 ≤ Fintype.card α := Nat.div_mul_le_self _ 2
    calc (Fintype.card α / 2) * (2 * Fintype.card α)
        = ((Fintype.card α / 2) * 2) * Fintype.card α := (Nat.mul_assoc _ _ _).symm
      _ ≤ Fintype.card α * Fintype.card α := Nat.mul_le_mul_right _ h1
  exact le_trans (hq h σ hdyn) hle

end UniformQuadratic

end Roommates.Convergence.AcyclicHighDegLength
