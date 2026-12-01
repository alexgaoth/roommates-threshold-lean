import RoommatesGraph.Defs
import RoommatesGraph.Upper
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Sharpness of the maximum-degree subgraph bounds (Theorem 29)

Theorem 11 (`TwoHighDeg.lean`) proves that if `Δ(G) ≤ 2k` and `|{v : d(v) = 2k}| ≤ 2`, then
`K(G) ≤ k`. Theorem 27 (`HighDegBipartite.lean`) strengthens this to: if `Δ(G) ≤ 2k` and the
induced subgraph `G[R]` on `R = {v : d(v) = 2k}` is bipartite, then `K(G) ≤ k`.

This file constructs, for every `k ≥ 1` and every `m ≥ 1` (odd cycle length `2m + 1 ≥ 3`), a
connected finite simple graph `G` with:
* maximum degree `Δ(G) = 2k`;
* maximum-degree set `R = {v : d(v) = 2k}` inducing an odd cycle `C_{2m+1}` of size `2m + 1`;
* stability threshold `K(G) = k + 1`.

For `k ≥ 2`, adding a single pendant leaf to one gadget vertex yields an **even-order** connected
graph with the exact same `Δ(G) = 2k`, `G[R] ≅ C_{2m+1}`, and `K(G) = k + 1`.

## Construction (`k ≥ 2`)

Start from an odd cycle `C_{2m+1}` on `core s` (`s : Fin (2m + 1)`). To each `core s`, attach
`2k - 2` disjoint copies of a `2k`-vertex blocker gadget `H_k` consisting of a root vertex `root`,
`k - 1` vertices `x i`, `k - 1` vertices `y j`, and one vertex `yLast`:
* `root` is adjacent to `core s`, all `x i`, and all `y j` (degree `2k - 1`);
* each `x i` is adjacent to `root`, all `y j`, and `yLast` (degree `k + 1 ≤ 2k - 1`);
* `y 0, …, y (k-2), yLast` form a `K_k` clique, and each `y j` is also adjacent to `root` and all
  `x i` (degree `2k - 1`);
* `yLast` is adjacent to all `x i` and all `y j` (degree `2k - 2`, or `2k - 1` when the optional
  parity leaf is attached to copy `(0, 0)`).

In the constructed preference profile, if any `k`-stable matching matches `root` to `core s`, then
`root` `k`-prefers every `x i` to `core s`, forcing the `k - 1` vertices `x i` to match
bijectively into `{y 0, …, y (k-2)}`. Consequently `yLast` cannot match any `x i` or `y j`, and
`{y 0, yLast}` `k`-blocks. Hence no `core s` can match outside `C_{2m+1}`, so any `k`-stable
matching restricts to an involution on the odd cycle `C_{2m+1}`, leaving some `core s₀` single,
where `{core s₀, core (sPrev s₀)}` `k`-blocks.

## Main end statements

* `Roommates.exists_connected_oddCycle_maxDeg_graphThreshold_eq` (`∀ k ≥ 1, ∀ m ≥ 1`)
* `Roommates.exists_connected_even_oddCycle_maxDeg_graphThreshold_eq` (`∀ k ≥ 2, ∀ m ≥ 1`)
* `Roommates.exists_connected_three_maxDeg_graphThreshold_eq` (`∀ k ≥ 1`)
* `Roommates.exists_connected_even_three_maxDeg_graphThreshold_eq` (`∀ k ≥ 2`)
* `Roommates.exists_connected_triangleFree_maxDegSubgraph_graphThreshold_eq` (`∀ k ≥ 1`)
-/

namespace Roommates

namespace HighDegSharp

/-- Vertices of the `2k`-vertex blocker gadget `H_k` (`k ≥ 2`). -/
inductive GadgetV (k : ℕ) where
  | root
  | x (i : Fin (k - 1))
  | y (j : Fin (k - 1))
  | yLast
  deriving DecidableEq

/-- Equivalence between `GadgetV k` and a sum of `Unit` and `Fin (k - 1)`. -/
def gadgetVEquiv (k : ℕ) : GadgetV k ≃ Unit ⊕ Fin (k - 1) ⊕ Fin (k - 1) ⊕ Unit where
  toFun := fun
    | .root => .inl ()
    | .x i => .inr (.inl i)
    | .y j => .inr (.inr (.inl j))
    | .yLast => .inr (.inr (.inr ()))
  invFun := fun
    | .inl () => .root
    | .inr (.inl i) => .x i
    | .inr (.inr (.inl j)) => .y j
    | .inr (.inr (.inr ())) => .yLast
  left_inv := by rintro (_ | i | j | _) <;> rfl
  right_inv := by rintro (⟨⟩ | i | j | ⟨⟩) <;> rfl

instance (k : ℕ) : Fintype (GadgetV k) :=
  Fintype.ofEquiv _ (gadgetVEquiv k).symm

theorem card_gadgetV {k : ℕ} (hk : 1 ≤ k) : Fintype.card (GadgetV k) = 2 * k := by
  have h := Fintype.card_congr (gadgetVEquiv k)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h
  omega

/-- Core vertices: an odd cycle `C_{2m+1}` plus `2k - 2` copies of `H_k` per cycle vertex. -/
inductive SharpCoreV (k m : ℕ) where
  | core (s : Fin (2 * m + 1))
  | gad (s : Fin (2 * m + 1)) (c : Fin (2 * k - 2)) (u : GadgetV k)
  deriving DecidableEq

/-- Equivalence between `SharpCoreV k m` and a sum of `Fin` and products. -/
def sharpCoreVEquiv (k m : ℕ) :
    SharpCoreV k m ≃ Fin (2 * m + 1) ⊕ (Fin (2 * m + 1) × Fin (2 * k - 2) × GadgetV k) where
  toFun := fun
    | .core s => .inl s
    | .gad s c u => .inr (s, c, u)
  invFun := fun
    | .inl s => .core s
    | .inr (s, c, u) => .gad s c u
  left_inv := by rintro (s | ⟨s, c, u⟩) <;> rfl
  right_inv := by rintro (s | ⟨s, c, u⟩) <;> rfl

instance (k m : ℕ) : Fintype (SharpCoreV k m) :=
  Fintype.ofEquiv _ (sharpCoreVEquiv k m).symm

/-- Vertex set of `sharpGraph k m withLeaf`: core vertices plus an optional parity leaf. -/
abbrev SharpV (k m : ℕ) (withLeaf : Bool) :=
  SharpCoreV k m ⊕ Fin (if withLeaf then 1 else 0)

theorem card_sharpCoreV {k m : ℕ} (hk : 1 ≤ k) :
    Fintype.card (SharpCoreV k m) = (2 * m + 1) * (1 + (2 * k - 2) * (2 * k)) := by
  have h := Fintype.card_congr (sharpCoreVEquiv k m)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_gadgetV hk] at h
  rw [h, Nat.mul_add, Nat.mul_one]

theorem card_sharpV_true_even {k m : ℕ} (hk : 1 ≤ k) :
    2 ∣ Fintype.card (SharpV k m true) := by
  simp only [SharpV, ↓reduceIte, Fintype.card_sum, Fintype.card_fin, card_sharpCoreV hk]
  refine ⟨m * (1 + (2 * k - 2) * (2 * k)) + (2 * k - 2) * k + 1, ?_⟩
  have h1 : (2 * m + 1) * (1 + (2 * k - 2) * (2 * k)) + 1 =
      2 * (m * (1 + (2 * k - 2) * (2 * k))) + (2 * k - 2) * (2 * k) + 2 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
  have h2 : (2 * k - 2) * (2 * k) = 2 * ((2 * k - 2) * k) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * k - 2) 2, Nat.mul_assoc]
  rw [h1, h2]
  omega

/-- Next vertex on `C_{2m+1}`. -/
def sNext {m : ℕ} (s : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  ⟨(s.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩

/-- Previous vertex on `C_{2m+1}`. -/
def sPrev {m : ℕ} (s : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  ⟨(s.val + 2 * m) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩

theorem sPrev_sNext {m : ℕ} (s : Fin (2 * m + 1)) : sPrev (sNext s) = s := by
  ext
  simp only [sPrev, sNext]
  have hs := s.isLt
  by_cases h : s.val + 1 < 2 * m + 1
  · rw [Nat.mod_eq_of_lt h]
    have h2 : s.val + 1 + 2 * m = s.val + (2 * m + 1) := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · have hval : s.val = 2 * m := by omega
    rw [hval, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]

theorem sNext_sPrev {m : ℕ} (s : Fin (2 * m + 1)) : sNext (sPrev s) = s := by
  ext
  simp only [sPrev, sNext]
  have hs := s.isLt
  by_cases h : s.val = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : 2 * m < 2 * m + 1), Nat.mod_self]
  · have h2 : s.val + 2 * m = (s.val - 1) + (2 * m + 1) := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s.val - 1 < 2 * m + 1)]
    have h3 : s.val - 1 + 1 = s.val := by omega
    rw [h3, Nat.mod_eq_of_lt hs]

theorem sNext_ne {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m + 1)) : sNext s ≠ s := by
  intro h
  have hv := congrArg Fin.val h
  simp only [sNext] at hv
  have hs := s.isLt
  by_cases h1 : s.val + 1 < 2 * m + 1
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have : s.val = 2 * m := by omega
    rw [this, Nat.mod_self] at hv; omega

theorem sPrev_ne {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m + 1)) : sPrev s ≠ s := by
  intro h
  have := congrArg sNext h
  rw [sNext_sPrev] at this
  exact sNext_ne hm s this.symm

theorem sNext_ne_sPrev {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m + 1)) : sNext s ≠ sPrev s := by
  intro h
  have hv := congrArg Fin.val h
  simp only [sNext, sPrev] at hv
  have hs := s.isLt
  by_cases h0 : s.val = 0
  · rw [h0] at hv
    simp only [zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · by_cases h1 : s.val + 1 < 2 * m + 1
    · rw [Nat.mod_eq_of_lt h1] at hv
      have h2 : s.val + 2 * m = (s.val - 1) + (2 * m + 1) := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have hval : s.val = 2 * m := by omega
      rw [hval, Nat.mod_self] at hv
      have h2 : 2 * m + 2 * m = (2 * m - 1) + (2 * m + 1) := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega

theorem sNext_eq_iff {m : ℕ} (s t : Fin (2 * m + 1)) : sNext s = t ↔ s = sPrev t :=
  ⟨fun h ↦ by rw [← h, sPrev_sNext], fun h ↦ by rw [h, sNext_sPrev]⟩

theorem sPrev_eq_iff {m : ℕ} (s t : Fin (2 * m + 1)) : sPrev s = t ↔ s = sNext t :=
  ⟨fun h ↦ by rw [← h, sNext_sPrev], fun h ↦ by rw [h, sPrev_sNext]⟩

/-- Internal adjacency inside one copy of the gadget `H_k`. -/
def gadgetAdj {k : ℕ} : GadgetV k → GadgetV k → Prop
  | .root, .x _ => True
  | .x _, .root => True
  | .root, .y _ => True
  | .y _, .root => True
  | .x _, .y _ => True
  | .y _, .x _ => True
  | .x _, .yLast => True
  | .yLast, .x _ => True
  | .y j₁, .y j₂ => j₁ ≠ j₂
  | .y _, .yLast => True
  | .yLast, .y _ => True
  | _, _ => False

instance (k : ℕ) : DecidableRel (@gadgetAdj k) := by
  intro a b
  cases a <;> cases b <;> simp only [gadgetAdj] <;> infer_instance

theorem gadgetAdj_symm {k : ℕ} {a b : GadgetV k} (h : gadgetAdj a b) : gadgetAdj b a := by
  cases a <;> cases b <;> simp only [gadgetAdj] at h ⊢
  exact h.symm

theorem gadgetAdj_irrefl {k : ℕ} (a : GadgetV k) : ¬ gadgetAdj a a := by
  cases a <;> simp [gadgetAdj]

/-- Adjacency relation of `sharpGraph k m withLeaf`. -/
def sharpAdj (k m : ℕ) (withLeaf : Bool) :
    SharpV k m withLeaf → SharpV k m withLeaf → Prop
  | .inl (.core s), .inl (.core t) => t = sNext s ∨ t = sPrev s
  | .inl (.core s), .inl (.gad t _ .root) => s = t
  | .inl (.gad t _ .root), .inl (.core s) => s = t
  | .inl (.gad s₁ c₁ u₁), .inl (.gad s₂ c₂ u₂) => s₁ = s₂ ∧ c₁ = c₂ ∧ gadgetAdj u₁ u₂
  | .inl (.gad s c .yLast), .inr _ => withLeaf = true ∧ s.val = 0 ∧ c.val = 0
  | .inr _, .inl (.gad s c .yLast) => withLeaf = true ∧ s.val = 0 ∧ c.val = 0
  | _, _ => False

instance (k m : ℕ) (withLeaf : Bool) : DecidableRel (sharpAdj k m withLeaf) := by
  intro a b
  rcases a with (s | ⟨s, c, u⟩) | l <;> rcases b with (t | ⟨t, d, v⟩) | r
  · exact inferInstanceAs (Decidable (t = sNext s ∨ t = sPrev s))
  · cases v <;> simp only [sharpAdj] <;> infer_instance
  · simp only [sharpAdj]; infer_instance
  · cases u <;> simp only [sharpAdj] <;> infer_instance
  · simp only [sharpAdj]; infer_instance
  · cases u <;> simp only [sharpAdj] <;> infer_instance
  · simp only [sharpAdj]; infer_instance
  · cases v <;> simp only [sharpAdj] <;> infer_instance
  · simp only [sharpAdj]; infer_instance

/-- The sharpness graph `sharpGraph k m withLeaf`. -/
def sharpGraph (k m : ℕ) (hm : 1 ≤ m) (withLeaf : Bool) : SimpleGraph (SharpV k m withLeaf) where
  Adj := sharpAdj k m withLeaf
  symm := by
    intro a b h
    rcases a with (s | ⟨s, c, u⟩) | l <;> rcases b with (t | ⟨t, d, v⟩) | r <;>
      simp only [sharpAdj] at h ⊢
    · rcases h with rfl | rfl
      · exact Or.inr (sPrev_sNext s).symm
      · exact Or.inl (sNext_sPrev s).symm
    · cases v <;> simp_all
    · cases u <;> simp_all
    · exact ⟨h.1.symm, h.2.1.symm, gadgetAdj_symm h.2.2⟩
    · cases u <;> simp_all
    · cases v <;> simp_all
  loopless := by
    intro a h
    rcases a with (s | ⟨s, c, u⟩) | l <;> simp only [sharpAdj] at h
    · rcases h with h1 | h2
      · exact sNext_ne hm s h1.symm
      · exact sPrev_ne hm s h2.symm
    · exact gadgetAdj_irrefl u h.2.2

instance (k m : ℕ) (hm : 1 ≤ m) (withLeaf : Bool) :
    DecidableRel (sharpGraph k m hm withLeaf).Adj :=
  inferInstanceAs (DecidableRel (sharpAdj k m withLeaf))

/-- Strict preference rank function on `sharpGraph k m withLeaf`. -/
def sharpRank (k m : ℕ) (withLeaf : Bool) :
    SharpV k m withLeaf → SharpV k m withLeaf → ℕ
  | .inl (.core s), .inl (.core t) =>
      if t = s then 2 * k + 1
      else if t = sNext s then 1
      else if t = sPrev s then k + 1
      else 0
  | .inl (.core s), .inl (.gad t c .root) =>
      if s = t then (if c.val < k - 1 then c.val + 2 else c.val + 3) else 0
  | .inl (.gad s _ .root), .inl (.core t) =>
      if s = t then 2 * k - 1 else 0
  | .inl (.gad s c .root), .inl (.gad t d u) =>
      if s = t ∧ c = d then
        match u with
        | .root => 2 * k
        | .x i => i.val + 1
        | .y j => k + j.val
        | .yLast => 0
      else 0
  | .inl (.gad s c (.x i)), .inl (.gad t d u) =>
      if s = t ∧ c = d then
        match u with
        | .root => 1
        | .x i' => if i' = i then k + 2 else 0
        | .y j => j.val + 2
        | .yLast => k + 1
      else 0
  | .inl (.gad s c (.y j)), .inl (.gad t d u) =>
      if s = t ∧ c = d then
        match u with
        | .root => k
        | .x i => k + 1 + i.val
        | .y j' => if j' = j then 2 * k else if j'.val < j.val then j'.val + 2 else j'.val + 1
        | .yLast => 1
      else 0
  | .inl (.gad s c .yLast), .inl (.gad t d u) =>
      if s = t ∧ c = d then
        match u with
        | .root => 0
        | .x i => k + i.val
        | .y j => j.val + 1
        | .yLast => if withLeaf = true ∧ s.val = 0 ∧ c.val = 0 then 2 * k else 2 * k - 1
      else 0
  | .inl (.gad s c .yLast), .inr _ =>
      if withLeaf = true ∧ s.val = 0 ∧ c.val = 0 then 2 * k - 1 else 0
  | .inr _, .inl (.gad s c .yLast) =>
      if withLeaf = true ∧ s.val = 0 ∧ c.val = 0 then 1 else 0
  | .inr l, .inr r => if l = r then 2 else 0
  | _, _ => 0

private theorem sharpRank_self_pos {k m : ℕ} (hk : 1 ≤ k) (withLeaf : Bool)
    (v : SharpV k m withLeaf) : 1 ≤ sharpRank k m withLeaf v v := by
  rcases v with (s | ⟨s, c, u⟩) | l
  · simp only [sharpRank, ↓reduceIte]; omega
  · cases u
    · simp only [sharpRank, and_self, ↓reduceIte]; omega
    · simp only [sharpRank, and_self, ↓reduceIte]; omega
    · simp only [sharpRank, and_self, ↓reduceIte]; omega
    · simp only [sharpRank, and_self, ↓reduceIte]; split_ifs <;> omega
  · simp only [sharpRank, ↓reduceIte]; omega

private theorem sharpRank_pos_of_adj {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    {u v : SharpV k m withLeaf} (h : (sharpGraph k m hm withLeaf).Adj u v) :
    1 ≤ sharpRank k m withLeaf u v := by
  rcases u with (s | ⟨s, c, u⟩) | l <;> rcases v with (t | ⟨t, d, v⟩) | r
  · simp only [sharpGraph, sharpAdj] at h
    simp only [sharpRank]
    rcases h with rfl | rfl
    · simp only [sNext_ne hm s, ↓reduceIte]; omega
    · simp only [sPrev_ne hm s, (sNext_ne_sPrev hm s).symm, ↓reduceIte]; omega
  · cases v <;> simp only [sharpGraph, sharpAdj] at h
    subst h
    simp only [sharpRank, ↓reduceIte]; split_ifs <;> omega
  · cases h
  · cases u <;> simp only [sharpGraph, sharpAdj] at h
    subst h
    simp only [sharpRank, ↓reduceIte]; omega
  · simp only [sharpGraph, sharpAdj] at h
    rcases h with ⟨rfl, rfl, hgad⟩
    have hc : 2 ≤ k := by have := c.isLt; omega
    cases u <;> cases v <;> simp only [gadgetAdj] at hgad
    all_goals simp only [sharpRank, and_self, ↓reduceIte]
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · split_ifs <;> omega
    · omega
    · omega
    · omega
  · cases u <;> simp only [sharpGraph, sharpAdj] at h
    simp only [sharpRank, if_pos h]; omega
  · cases h
  · cases v <;> simp only [sharpGraph, sharpAdj] at h
    simp only [sharpRank, if_pos h]; omega
  · cases h

private theorem sharpRank_lt_self_of_adj {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    {u v : SharpV k m withLeaf} (h : (sharpGraph k m hm withLeaf).Adj u v) :
    sharpRank k m withLeaf u v < sharpRank k m withLeaf u u := by
  rcases u with (s | ⟨s, c, u⟩) | l <;> rcases v with (t | ⟨t, d, v⟩) | r
  · simp only [sharpGraph, sharpAdj] at h
    simp only [sharpRank, ↓reduceIte]
    rcases h with rfl | rfl
    · simp only [sNext_ne hm s, ↓reduceIte]; omega
    · simp only [sPrev_ne hm s, (sNext_ne_sPrev hm s).symm, ↓reduceIte]; omega
  · cases v <;> simp only [sharpGraph, sharpAdj] at h
    subst h
    have hd := d.isLt
    simp only [sharpRank, ↓reduceIte]; split_ifs <;> omega
  · cases h
  · cases u <;> simp only [sharpGraph, sharpAdj] at h
    subst h
    simp only [sharpRank, and_self, ↓reduceIte]; omega
  · simp only [sharpGraph, sharpAdj] at h
    rcases h with ⟨rfl, rfl, hgad⟩
    have hc : 2 ≤ k := by have := c.isLt; omega
    cases u <;> cases v <;> simp only [gadgetAdj] at hgad
    all_goals simp only [sharpRank, and_self, ↓reduceIte]
    · rename_i i; have := i.isLt; omega
    · rename_i j; have := j.isLt; omega
    · omega
    · rename_i j; have := j.isLt; omega
    · omega
    · omega
    · rename_i i; have := i.isLt; omega
    · rename_i j₁ j₂
      have h1 := j₁.isLt; have h2 := j₂.isLt
      simp only [hgad.symm, ↓reduceIte]
      split_ifs <;> omega
    · omega
    · rename_i i; have := i.isLt; split_ifs <;> omega
    · rename_i j; have := j.isLt; split_ifs <;> omega
  · cases u <;> simp only [sharpGraph, sharpAdj] at h
    simp only [sharpRank, and_self, ↓reduceIte, if_pos h]; omega
  · cases h
  · cases v <;> simp only [sharpGraph, sharpAdj] at h
    simp only [sharpRank, ↓reduceIte, if_pos h]; omega
  · cases h

private theorem sharpRank_inj {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (u v₁ v₂ : SharpV k m withLeaf)
    (h₁ : (sharpGraph k m hm withLeaf).Adj u v₁) (h₂ : (sharpGraph k m hm withLeaf).Adj u v₂)
    (heq : sharpRank k m withLeaf u v₁ = sharpRank k m withLeaf u v₂) : v₁ = v₂ := by
  rcases u with (s | ⟨s, c, u⟩) | l
  · -- u = core s
    rcases v₁ with (t₁ | ⟨t₁, c₁, g₁⟩) | r₁ <;> rcases v₂ with (t₂ | ⟨t₂, c₂, g₂⟩) | r₂
    · simp only [sharpGraph, sharpAdj] at h₁ h₂
      simp only [sharpRank] at heq
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · rfl
      · simp only [sNext_ne hm s, sPrev_ne hm s, (sNext_ne_sPrev hm s).symm, ↓reduceIte] at heq
        omega
      · simp only [sNext_ne hm s, sPrev_ne hm s, (sNext_ne_sPrev hm s).symm, ↓reduceIte] at heq
        omega
      · rfl
    · cases g₂ <;> simp only [sharpGraph, sharpAdj] at h₁ h₂
      subst h₂
      simp only [sharpRank, ↓reduceIte] at heq
      rcases h₁ with rfl | rfl
      · simp only [sNext_ne hm s, ↓reduceIte] at heq; split_ifs at heq <;> omega
      · simp only [sPrev_ne hm s, (sNext_ne_sPrev hm s).symm, ↓reduceIte] at heq
        split_ifs at heq <;> omega
    · cases h₂
    · cases g₁ <;> simp only [sharpGraph, sharpAdj] at h₁ h₂
      subst h₁
      simp only [sharpRank, ↓reduceIte] at heq
      rcases h₂ with rfl | rfl
      · simp only [sNext_ne hm s, ↓reduceIte] at heq; split_ifs at heq <;> omega
      · simp only [sPrev_ne hm s, (sNext_ne_sPrev hm s).symm, ↓reduceIte] at heq
        split_ifs at heq <;> omega
    · cases g₁ <;> cases g₂ <;> simp only [sharpGraph, sharpAdj] at h₁ h₂
      subst h₁; subst h₂
      simp only [sharpRank, ↓reduceIte] at heq
      have hc : c₁ = c₂ := Fin.ext (by split_ifs at heq <;> omega)
      rw [hc]
    · cases h₂
    · cases h₁
    · cases h₁
    · cases h₁
  · -- u = gad s c u
    have hc2 : 2 ≤ k := by have := c.isLt; omega
    cases u with
    | root =>
      rcases v₁ with (t₁ | ⟨t₁, c₁, g₁⟩) | r₁ <;> rcases v₂ with (t₂ | ⟨t₂, c₂, g₂⟩) | r₂
      · simp only [sharpGraph, sharpAdj] at h₁ h₂; subst h₁; subst h₂; rfl
      · simp only [sharpGraph, sharpAdj] at h₁ h₂
        rcases h₂ with ⟨rfl, rfl, hgad⟩
        subst h₁
        cases g₂ <;> simp only [gadgetAdj] at hgad
        · rename_i i; have := i.isLt
          simp only [sharpRank, and_self, ↓reduceIte] at heq; omega
        · rename_i j; have := j.isLt
          simp only [sharpRank, and_self, ↓reduceIte] at heq; omega
      · cases h₂
      · simp only [sharpGraph, sharpAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl, hgad⟩
        subst h₂
        cases g₁ <;> simp only [gadgetAdj] at hgad
        · rename_i i; have := i.isLt
          simp only [sharpRank, and_self, ↓reduceIte] at heq; omega
        · rename_i j; have := j.isLt
          simp only [sharpRank, and_self, ↓reduceIte] at heq; omega
      · simp only [sharpGraph, sharpAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl, hgad₁⟩
        rcases h₂ with ⟨rfl, rfl, hgad₂⟩
        cases g₁ <;> cases g₂ <;> simp only [gadgetAdj] at hgad₁ hgad₂
        all_goals simp only [sharpRank, and_self, ↓reduceIte] at heq
        · rename_i i₁ i₂; rw [Fin.ext (by omega : i₁.val = i₂.val)]
        · rename_i i j; have := i.isLt; omega
        · rename_i j i; have := i.isLt; omega
        · rename_i j₁ j₂; rw [Fin.ext (by omega : j₁.val = j₂.val)]
      · cases h₂
      · cases h₁
      · cases h₁
      · cases h₁
    | x i =>
      rcases v₁ with (t₁ | ⟨t₁, c₁, g₁⟩) | r₁ <;> rcases v₂ with (t₂ | ⟨t₂, c₂, g₂⟩) | r₂
      · cases h₁
      · cases h₁
      · cases h₁
      · cases h₂
      · simp only [sharpGraph, sharpAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl, hgad₁⟩
        rcases h₂ with ⟨rfl, rfl, hgad₂⟩
        cases g₁ <;> cases g₂ <;> simp only [gadgetAdj] at hgad₁ hgad₂
        all_goals simp only [sharpRank, and_self, ↓reduceIte] at heq
        · rfl
        · omega
        · omega
        · omega
        · rename_i j₁ j₂; rw [Fin.ext (by omega : j₁.val = j₂.val)]
        · rename_i j; have := j.isLt; omega
        · omega
        · rename_i j; have := j.isLt; omega
        · rfl
      · cases h₂
      · cases h₁
      · cases h₁
      · cases h₁
    | y j =>
      rcases v₁ with (t₁ | ⟨t₁, c₁, g₁⟩) | r₁ <;> rcases v₂ with (t₂ | ⟨t₂, c₂, g₂⟩) | r₂
      · cases h₁
      · cases h₁
      · cases h₁
      · cases h₂
      · simp only [sharpGraph, sharpAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl, hgad₁⟩
        rcases h₂ with ⟨rfl, rfl, hgad₂⟩
        cases g₁ <;> cases g₂ <;> simp only [gadgetAdj] at hgad₁ hgad₂
        all_goals simp only [sharpRank, and_self, ↓reduceIte] at heq
        · rfl
        · omega
        · rename_i j₂; have := j₂.isLt; simp only [hgad₂.symm, ↓reduceIte] at heq
          split_ifs at heq <;> omega
        · omega
        · omega
        · rename_i i₁ i₂; rw [Fin.ext (by omega : i₁.val = i₂.val)]
        · rename_i i₁ j₂; have := j₂.isLt; simp only [hgad₂.symm, ↓reduceIte] at heq
          split_ifs at heq <;> omega
        · omega
        · rename_i j₁; have := j₁.isLt; simp only [hgad₁.symm, ↓reduceIte] at heq
          split_ifs at heq <;> omega
        · rename_i j₁ i₂; have := j₁.isLt; simp only [hgad₁.symm, ↓reduceIte] at heq
          split_ifs at heq <;> omega
        · rename_i j₁ j₂
          simp only [hgad₁.symm, hgad₂.symm, ↓reduceIte] at heq
          have hj : j₁.val = j₂.val := by split_ifs at heq <;> omega
          rw [Fin.ext hj]
        · rename_i j₁; simp only [hgad₁.symm, ↓reduceIte] at heq
          split_ifs at heq <;> omega
        · omega
        · omega
        · rename_i j₂; simp only [hgad₂.symm, ↓reduceIte] at heq
          split_ifs at heq <;> omega
        · rfl
      · cases h₂
      · cases h₁
      · cases h₁
      · cases h₁
    | yLast =>
      rcases v₁ with (t₁ | ⟨t₁, c₁, g₁⟩) | r₁ <;> rcases v₂ with (t₂ | ⟨t₂, c₂, g₂⟩) | r₂
      · cases h₁
      · cases h₁
      · cases h₁
      · cases h₂
      · simp only [sharpGraph, sharpAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl, hgad₁⟩
        rcases h₂ with ⟨rfl, rfl, hgad₂⟩
        cases g₁ <;> cases g₂ <;> simp only [gadgetAdj] at hgad₁ hgad₂
        all_goals simp only [sharpRank, and_self, ↓reduceIte] at heq
        · rename_i i₁ i₂; rw [Fin.ext (by omega : i₁.val = i₂.val)]
        · rename_i i j; have := j.isLt; omega
        · rename_i j i; have := j.isLt; omega
        · rename_i j₁ j₂; rw [Fin.ext (by omega : j₁.val = j₂.val)]
      · simp only [sharpGraph, sharpAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, rfl, hgad₁⟩
        cases g₁ <;> simp only [gadgetAdj] at hgad₁
        · rename_i i; have := i.isLt
          simp only [sharpRank, and_self, h₂, ↓reduceIte] at heq; omega
        · rename_i j; have := j.isLt
          simp only [sharpRank, and_self, h₂, ↓reduceIte] at heq; omega
      · cases h₂
      · simp only [sharpGraph, sharpAdj] at h₁ h₂
        rcases h₂ with ⟨rfl, rfl, hgad₂⟩
        cases g₂ <;> simp only [gadgetAdj] at hgad₂
        · rename_i i; have := i.isLt
          simp only [sharpRank, and_self, h₁, ↓reduceIte] at heq; omega
        · rename_i j; have := j.isLt
          simp only [sharpRank, and_self, h₁, ↓reduceIte] at heq; omega
      · cases withLeaf
        · exact r₁.elim0
        · congr 1
          exact Fin.ext (by have h1 := r₁.isLt; have h2 := r₂.isLt; simp only [↓reduceIte] at h1 h2; omega)
  · -- u = leaf l
    rcases v₁ with (t₁ | ⟨t₁, c₁, g₁⟩) | r₁ <;> rcases v₂ with (t₂ | ⟨t₂, c₂, g₂⟩) | r₂
    all_goals try cases h₁
    all_goals try cases h₂
    cases g₁ <;> cases g₂ <;> simp only [sharpGraph, sharpAdj] at h₁ h₂
    have ht : t₁ = t₂ := Fin.ext (by omega)
    have hc : c₁ = c₂ := Fin.ext (by omega)
    rw [ht, hc]

private theorem sharpRank_surj {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k)
    (u : SharpV k m withLeaf) {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r < sharpRank k m withLeaf u u) :
    ∃ v, (sharpGraph k m hm withLeaf).Adj u v ∧ sharpRank k m withLeaf u v = r := by
  rcases u with (s | ⟨s, c, u⟩) | l
  · -- u = core s
    simp only [sharpRank, ↓reduceIte] at hr2
    by_cases h1 : r = 1
    · refine ⟨.inl (.core (sNext s)), Or.inl rfl, ?_⟩
      simp only [sharpRank, sNext_ne hm s, ↓reduceIte, h1]
    · by_cases h2 : r ≤ k
      · refine ⟨.inl (.gad s ⟨r - 2, by omega⟩ .root), rfl, ?_⟩
        simp only [sharpRank, ↓reduceIte]
        have : r - 2 < k - 1 := by omega
        simp only [this, ↓reduceIte]; omega
      · by_cases h3 : r = k + 1
        · refine ⟨.inl (.core (sPrev s)), Or.inr rfl, ?_⟩
          simp only [sharpRank, sPrev_ne hm s, (sNext_ne_sPrev hm s).symm, ↓reduceIte, h3]
        · refine ⟨.inl (.gad s ⟨r - 3, by omega⟩ .root), rfl, ?_⟩
          simp only [sharpRank, ↓reduceIte]
          have : ¬ (r - 3 < k - 1) := by omega
          simp only [this, ↓reduceIte]; omega
  · -- u = gad s c u
    have hc2 : 2 ≤ k := by have := c.isLt; omega
    cases u with
    | root =>
      simp only [sharpRank, and_self, ↓reduceIte] at hr2
      by_cases h1 : r ≤ k - 1
      · refine ⟨.inl (.gad s c (.x ⟨r - 1, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [sharpRank, and_self, ↓reduceIte]; omega
      · by_cases h2 : r ≤ 2 * k - 2
        · refine ⟨.inl (.gad s c (.y ⟨r - k, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [sharpRank, and_self, ↓reduceIte]; omega
        · refine ⟨.inl (.core s), rfl, ?_⟩
          simp only [sharpRank, ↓reduceIte]; omega
    | x i =>
      simp only [sharpRank, and_self, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · refine ⟨.inl (.gad s c .root), ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [sharpRank, and_self, ↓reduceIte, h1]
      · by_cases h2 : r ≤ k
        · refine ⟨.inl (.gad s c (.y ⟨r - 2, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [sharpRank, and_self, ↓reduceIte]; omega
        · refine ⟨.inl (.gad s c .yLast), ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [sharpRank, and_self, ↓reduceIte]; omega
    | y j =>
      simp only [sharpRank, and_self, ↓reduceIte] at hr2
      have hj := j.isLt
      by_cases h1 : r = 1
      · refine ⟨.inl (.gad s c .yLast), ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [sharpRank, and_self, ↓reduceIte, h1]
      · by_cases h2 : r ≤ j.val + 1
        · let j' : Fin (k - 1) := ⟨r - 2, by omega⟩
          have hne : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; simp [j'] at this; omega
          refine ⟨.inl (.gad s c (.y j')), ⟨rfl, rfl, hne⟩, ?_⟩
          simp only [sharpRank, and_self, ↓reduceIte, hne.symm]
          have hlt : j'.val < j.val := by simp [j']; omega
          simp only [hlt, ↓reduceIte]; simp [j']; omega
        · by_cases h3 : r ≤ k - 1
          · let j' : Fin (k - 1) := ⟨r - 1, by omega⟩
            have hne : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; simp [j'] at this; omega
            refine ⟨.inl (.gad s c (.y j')), ⟨rfl, rfl, hne⟩, ?_⟩
            simp only [sharpRank, and_self, ↓reduceIte, hne.symm]
            have hnotlt : ¬ (j'.val < j.val) := by simp [j']; omega
            simp only [hnotlt, ↓reduceIte]; simp [j']; omega
          · by_cases h4 : r = k
            · refine ⟨.inl (.gad s c .root), ⟨rfl, rfl, trivial⟩, ?_⟩
              simp only [sharpRank, and_self, ↓reduceIte, h4]
            · refine ⟨.inl (.gad s c (.x ⟨r - k - 1, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
              simp only [sharpRank, and_self, ↓reduceIte]; omega
    | yLast =>
      simp only [sharpRank, and_self, ↓reduceIte] at hr2
      by_cases h1 : r ≤ k - 1
      · refine ⟨.inl (.gad s c (.y ⟨r - 1, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [sharpRank, and_self, ↓reduceIte]; omega
      · by_cases h2 : r ≤ 2 * k - 2
        · refine ⟨.inl (.gad s c (.x ⟨r - k, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [sharpRank, and_self, ↓reduceIte]; omega
        · have hcond : withLeaf = true ∧ s.val = 0 ∧ c.val = 0 := by
            by_contra hnc
            rw [if_neg hnc] at hr2
            omega
          cases withLeaf
          · exact absurd hcond.1 (by decide)
          · refine ⟨.inr ⟨0, by decide⟩, hcond, ?_⟩
            rw [if_pos hcond] at hr2
            simp only [sharpRank, hcond.2.1, hcond.2.2, and_self, ↓reduceIte]
            omega
  · -- u = leaf l
    simp only [sharpRank, ↓reduceIte] at hr2
    have hwl : withLeaf = true := by
      cases withLeaf
      · exact l.elim0
      · rfl
    have hk2 : 2 ≤ k := hleaf hwl
    refine ⟨.inl (.gad ⟨0, by omega⟩ ⟨0, by omega⟩ .yLast), ⟨hwl, rfl, rfl⟩, ?_⟩
    simp only [sharpRank, hwl, true_and, ↓reduceIte]
    omega

/-- The `k`-trap preference profile on `sharpGraph k m hm withLeaf`. -/
def sharpProfile (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k) : GraphProfile (sharpGraph k m hm withLeaf) :=
  GraphProfile.ofSurj (sharpRank k m withLeaf)
    (sharpRank_self_pos hk withLeaf)
    (fun _ _ h ↦ sharpRank_pos_of_adj hk hm withLeaf h)
    (fun _ _ h ↦ sharpRank_lt_self_of_adj hk hm withLeaf h)
    (fun u v₁ v₂ h₁ h₂ heq ↦ sharpRank_inj hk hm withLeaf u v₁ v₂ h₁ h₂ heq)
    (fun u _ hr1 hr2 ↦ sharpRank_surj hk hm withLeaf hleaf u hr1 hr2)

theorem degree_sharpGraph_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k) (v : SharpV k m withLeaf) :
    (sharpGraph k m hm withLeaf).degree v + 1 = sharpRank k m withLeaf v v :=
  (sharpProfile k m hk hm withLeaf hleaf).rank_self v |>.symm

theorem degree_core {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k) (s : Fin (2 * m + 1)) :
    (sharpGraph k m hm withLeaf).degree (.inl (.core s)) = 2 * k := by
  have h := degree_sharpGraph_eq hk hm withLeaf hleaf (.inl (.core s))
  simp only [sharpRank, ↓reduceIte] at h
  omega

theorem degree_nonCore_lt {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k) {v : SharpV k m withLeaf}
    (hv : ∀ s, v ≠ .inl (.core s)) :
    (sharpGraph k m hm withLeaf).degree v < 2 * k := by
  have h := degree_sharpGraph_eq hk hm withLeaf hleaf v
  rcases v with (s | ⟨s, c, u⟩) | l
  · exact absurd rfl (hv s)
  · have hc2 : 2 ≤ k := by have := c.isLt; omega
    cases u
    · simp only [sharpRank, and_self, ↓reduceIte] at h; omega
    · simp only [sharpRank, and_self, ↓reduceIte] at h; omega
    · simp only [sharpRank, and_self, ↓reduceIte] at h; omega
    · simp only [sharpRank, and_self, ↓reduceIte] at h
      by_cases hcond : withLeaf = true ∧ s.val = 0 ∧ c.val = 0
      · rw [if_pos hcond] at h; omega
      · rw [if_neg hcond] at h; omega
  · have hwl : withLeaf = true := by cases withLeaf <;> [exact l.elim0; rfl]
    have hk2 := hleaf hwl
    simp only [sharpRank, ↓reduceIte] at h
    omega

theorem degree_le_two_mul {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k) (v : SharpV k m withLeaf) :
    (sharpGraph k m hm withLeaf).degree v ≤ 2 * k := by
  rcases v with (s | ⟨s, c, u⟩) | l
  · rw [degree_core hk hm withLeaf hleaf s]
  · exact (degree_nonCore_lt hk hm withLeaf hleaf (by intro t h; cases h)).le
  · exact (degree_nonCore_lt hk hm withLeaf hleaf (by intro t h; cases h)).le

theorem degree_eq_two_mul_iff {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k) (v : SharpV k m withLeaf) :
    (sharpGraph k m hm withLeaf).degree v = 2 * k ↔ ∃ s, v = .inl (.core s) := by
  constructor
  · intro hdeg
    by_contra h
    push_neg at h
    have := degree_nonCore_lt hk hm withLeaf hleaf h
    omega
  · rintro ⟨s, rfl⟩
    exact degree_core hk hm withLeaf hleaf s

theorem card_maxDeg {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k) :
    (Finset.univ.filter fun v : SharpV k m withLeaf ↦
      (sharpGraph k m hm withLeaf).degree v = 2 * k).card = 2 * m + 1 := by
  have heq : (Finset.univ.filter fun v : SharpV k m withLeaf ↦
      (sharpGraph k m hm withLeaf).degree v = 2 * k) =
      Finset.univ.image (fun s : Fin (2 * m + 1) ↦ (.inl (.core s) : SharpV k m withLeaf)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      degree_eq_two_mul_iff hk hm withLeaf hleaf]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by cases h; rfl), Finset.card_fin]

/-- Reachability along the odd cycle from `core 0` to `core s`. -/
private theorem reachable_core_zero (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (withLeaf : Bool) :
    ∀ n : ℕ, ∀ hn : n < 2 * m + 1,
      (sharpGraph k m hm withLeaf).Reachable (.inl (.core ⟨0, by omega⟩)) (.inl (.core ⟨n, hn⟩))
  | 0, _ => SimpleGraph.Reachable.refl _
  | n + 1, hn => by
    have ih := reachable_core_zero k hm withLeaf n (by omega)
    have hadj : (sharpGraph k m hm withLeaf).Adj
        (.inl (.core ⟨n, by omega⟩)) (.inl (.core ⟨n + 1, hn⟩)) := by
      left
      ext
      simp only [sNext, Nat.mod_eq_of_lt hn]
    exact ih.trans hadj.reachable

/-- `sharpGraph k m hm withLeaf` is connected. -/
theorem connected_sharpGraph {k m : ℕ} (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k) :
    (sharpGraph k m hm withLeaf).Connected := by
  haveI : Nonempty (SharpV k m withLeaf) := ⟨.inl (.core ⟨0, by omega⟩)⟩
  have hbase : ∀ v : SharpV k m withLeaf,
      (sharpGraph k m hm withLeaf).Reachable (.inl (.core ⟨0, by omega⟩)) v := by
    intro v
    rcases v with (s | ⟨s, c, u⟩) | l
    · exact reachable_core_zero k hm withLeaf s.val s.isLt
    · have hc2 : 2 ≤ k := by have := c.isLt; omega
      have hcore := reachable_core_zero k hm withLeaf s.val s.isLt
      have hroot : (sharpGraph k m hm withLeaf).Reachable
          (.inl (.core s)) (.inl (.gad s c .root)) :=
        SimpleGraph.Adj.reachable (show (sharpGraph k m hm withLeaf).Adj
          (.inl (.core s)) (.inl (.gad s c .root)) from rfl)
      have hgad : (sharpGraph k m hm withLeaf).Reachable
          (.inl (.gad s c .root)) (.inl (.gad s c u)) := by
        cases u with
        | root => exact SimpleGraph.Reachable.refl _
        | x i => exact SimpleGraph.Adj.reachable ⟨rfl, rfl, trivial⟩
        | y j => exact SimpleGraph.Adj.reachable ⟨rfl, rfl, trivial⟩
        | yLast =>
          have h1 : (sharpGraph k m hm withLeaf).Adj
              (.inl (.gad s c .root)) (.inl (.gad s c (.x ⟨0, by omega⟩))) :=
            ⟨rfl, rfl, trivial⟩
          have h2 : (sharpGraph k m hm withLeaf).Adj
              (.inl (.gad s c (.x ⟨0, by omega⟩))) (.inl (.gad s c .yLast)) :=
            ⟨rfl, rfl, trivial⟩
          exact h1.reachable.trans h2.reachable
      exact (hcore.trans hroot).trans hgad
    · have hwl : withLeaf = true := by cases withLeaf <;> [exact l.elim0; rfl]
      have hk2 := hleaf hwl
      have hroot : (sharpGraph k m hm withLeaf).Adj
          (.inl (.core ⟨0, by omega⟩)) (.inl (.gad ⟨0, by omega⟩ ⟨0, by omega⟩ .root)) := rfl
      have hx : (sharpGraph k m hm withLeaf).Adj
          (.inl (.gad ⟨0, by omega⟩ ⟨0, by omega⟩ .root))
          (.inl (.gad ⟨0, by omega⟩ ⟨0, by omega⟩ (.x ⟨0, by omega⟩))) := ⟨rfl, rfl, trivial⟩
      have hyl : (sharpGraph k m hm withLeaf).Adj
          (.inl (.gad ⟨0, by omega⟩ ⟨0, by omega⟩ (.x ⟨0, by omega⟩)))
          (.inl (.gad ⟨0, by omega⟩ ⟨0, by omega⟩ .yLast)) := ⟨rfl, rfl, trivial⟩
      have hl : (sharpGraph k m hm withLeaf).Adj
          (.inl (.gad ⟨0, by omega⟩ ⟨0, by omega⟩ .yLast)) (.inr l) := ⟨hwl, rfl, rfl⟩
      exact ((hroot.reachable.trans hx.reachable).trans hyl.reachable).trans hl.reachable
  refine ⟨fun u v ↦ (hbase u).symm.trans (hbase v)⟩

/-- Any involution on `Fin (2 * m + 1)` has a fixed point. -/
private theorem exists_fixed_of_involutive_odd {m : ℕ} {f : Fin (2 * m + 1) → Fin (2 * m + 1)}
    (hf : Function.Involutive f) : ∃ s, f s = s := by
  by_contra hno
  push_neg at hno
  have hcard : 2 ∣ (Finset.univ : Finset (Fin (2 * m + 1))).card := by
    let P : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun s ↦ s.val < (f s).val
    let Q : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun s ↦ (f s).val < s.val
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; omega
    have hunion : P ∪ Q = Finset.univ := by
      ext s
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hne : f s ≠ s := hno s
      have hval : (f s).val ≠ s.val := fun hv ↦ hne (Fin.ext hv)
      omega
    have hbij : P.card = Q.card := by
      refine Finset.card_bij (fun s _ ↦ f s) ?_ ?_ ?_
      · intro s hs
        simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rw [hf s]; exact hs
      · intro s₁ _ s₂ _ h
        have := congrArg f h
        rwa [hf s₁, hf s₂] at this
      · intro t ht
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨f t, ?_, hf t⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hf t]
        exact ht
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
    exact ⟨Q.card, by omega⟩
  rw [Finset.card_fin] at hcard
  rcases hcard with ⟨r, hr⟩
  omega

/-- Key gadget lemma: in any `k`-stable matching `μ` on `sharpGraph`, no gadget root can be
matched to its cycle neighbor `core s`. -/
private theorem gadget_root_ne_core {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    {μ : Matching (SharpV k m withLeaf)}
    (hμ : IsKStable (sharpGraph k m hm withLeaf) (sharpRank k m withLeaf) k μ)
    (s : Fin (2 * m + 1)) (c : Fin (2 * k - 2)) :
    μ.val (.inl (.gad s c .root)) ≠ .inl (.core s) := by
  intro hmatch
  have hc2 : 2 ≤ k := by have := c.isLt; omega
  let G := sharpGraph k m hm withLeaf
  let rk := sharpRank k m withLeaf
  let u₀ : SharpV k m withLeaf := .inl (.gad s c .root)
  let xv (i : Fin (k - 1)) : SharpV k m withLeaf := .inl (.gad s c (.x i))
  let yv (j : Fin (k - 1)) : SharpV k m withLeaf := .inl (.gad s c (.y j))
  let yL : SharpV k m withLeaf := .inl (.gad s c .yLast)
  -- Step 1: every `xv i` must match some `yv j`.
  have hx_match : ∀ i : Fin (k - 1), ∃ j : Fin (k - 1), μ.val (xv i) = yv j := by
    intro i
    have hi := i.isLt
    have hadj : G.Adj u₀ (xv i) := ⟨rfl, rfl, trivial⟩
    have hne : μ.val u₀ ≠ xv i := by rw [hmatch]; intro h; cases h
    have hrk_u₀ : rk u₀ (xv i) + k ≤ rk u₀ (μ.val u₀) := by
      rw [hmatch]
      simp only [rk, u₀, xv, sharpRank, and_self, ↓reduceIte]
      omega
    have hnotblock := hμ.2 u₀ (xv i)
    have hrk_x_lt : rk (xv i) (μ.val (xv i)) < k + 1 := by
      by_contra hge
      push_neg at hge
      refine hnotblock ⟨hadj, hne, hrk_u₀, ?_⟩
      have h1 : rk (xv i) u₀ = 1 := by simp [rk, xv, u₀, sharpRank]
      change rk (xv i) u₀ + k ≤ rk (xv i) (μ.val (xv i))
      omega
    rcases hμ.1 (xv i) with hfix | hadjx
    · rw [hfix] at hrk_x_lt
      simp only [rk, xv, sharpRank, and_self, ↓reduceIte] at hrk_x_lt
      omega
    · rcases hmx : μ.val (xv i) with (t | ⟨t, d, w⟩) | r
      · rw [hmx] at hadjx; cases hadjx
      · rw [hmx] at hadjx
        rcases hadjx with ⟨rfl, rfl, hgad⟩
        cases w with
        | root =>
          have := congrArg μ.val hmx
          rw [μ.prop (xv i), hmatch] at this
          cases this
        | x i' => cases hgad
        | y j => exact ⟨j, rfl⟩
        | yLast =>
          rw [hmx] at hrk_x_lt
          simp only [rk, xv, sharpRank, and_self, ↓reduceIte] at hrk_x_lt
          omega
      · rw [hmx] at hadjx; cases hadjx
  -- Step 2: this induces a bijection `Fin (k - 1) → Fin (k - 1)`, so every `yv j` matches some `xv i`.
  choose f hf using hx_match
  have hfinj : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 : μ.val (xv i₁) = μ.val (xv i₂) := by rw [hf i₁, hf i₂, heq]
    have h2 := congrArg μ.val h1
    rw [μ.prop (xv i₁), μ.prop (xv i₂)] at h2
    cases h2; rfl
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  have hy_match : ∀ j : Fin (k - 1), ∃ i : Fin (k - 1), μ.val (yv j) = xv i := by
    intro j
    obtain ⟨i, rfl⟩ := hfsurj j
    exact ⟨i, by rw [← hf i, μ.prop (xv i)]⟩
  -- Step 3: `{yv 0, yL}` `k`-blocks `μ`.
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  obtain ⟨i₀, hi₀⟩ := hy_match j₀
  have hadj_y : G.Adj (yv j₀) yL := ⟨rfl, rfl, trivial⟩
  have hne_y : μ.val (yv j₀) ≠ yL := by
    rw [hi₀]; intro h
    have h' := (SharpCoreV.gad.inj (Sum.inl.inj h)).2.2
    cases h'
  have hrk_y : rk (yv j₀) yL + k ≤ rk (yv j₀) (μ.val (yv j₀)) := by
    rw [hi₀]
    simp only [rk, yv, yL, xv, sharpRank, and_self, ↓reduceIte]
    omega
  have hrk_yL : rk yL (yv j₀) + k ≤ rk yL (μ.val yL) := by
    have h1 : rk yL (yv j₀) = 1 := by simp [rk, yL, yv, j₀, sharpRank]
    rw [h1]
    rcases hμ.1 yL with hfix | hadjyL
    · rw [hfix]
      simp only [rk, yL, sharpRank, and_self, ↓reduceIte]
      split_ifs <;> omega
    · rcases hmyL : μ.val yL with (t | ⟨t, d, w⟩) | r
      · rw [hmyL] at hadjyL; cases hadjyL
      · rw [hmyL] at hadjyL
        rcases hadjyL with ⟨rfl, rfl, hgad⟩
        cases w with
        | root => cases hgad
        | x i =>
          have hcontra := congrArg μ.val hmyL
          rw [μ.prop yL, hf i] at hcontra
          exact absurd (SharpCoreV.gad.inj (Sum.inl.inj hcontra)).2.2 (by intro h; cases h)
        | y j =>
          obtain ⟨i, hi⟩ := hy_match j
          have hcontra := congrArg μ.val hmyL
          rw [μ.prop yL, hi] at hcontra
          exact absurd (SharpCoreV.gad.inj (Sum.inl.inj hcontra)).2.2 (by intro h; cases h)
        | yLast => cases hgad
      · rw [hmyL] at hadjyL
        have hadj' : withLeaf = true ∧ s.val = 0 ∧ c.val = 0 := hadjyL
        simp only [rk, yL, sharpRank, if_pos hadj']
        omega
  exact hμ.2 (yv j₀) yL ⟨hadj_y, hne_y, hrk_y, hrk_yL⟩

/-- **No `k`-stable matching exists for `sharpProfile` on `sharpGraph k m hm withLeaf`.** -/
theorem no_stable {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (μ : Matching (SharpV k m withLeaf)) :
    ¬ IsKStable (sharpGraph k m hm withLeaf) (sharpRank k m withLeaf) k μ := by
  intro hμ
  -- Every `core s` is mapped by `μ` to some `core t` (cannot match any gadget root).
  have hcore_closed : ∀ s : Fin (2 * m + 1), ∃ t : Fin (2 * m + 1),
      μ.val (.inl (.core s)) = .inl (.core t) := by
    intro s
    rcases hμ.1 (.inl (.core s)) with hfix | hadj
    · exact ⟨s, hfix⟩
    · rcases hms : μ.val (.inl (.core s)) with (t | ⟨t, c, u⟩) | r
      · exact ⟨t, rfl⟩
      · rw [hms] at hadj
        cases u <;> simp only [sharpGraph, sharpAdj] at hadj
        subst hadj
        exfalso
        have hback := congrArg μ.val hms
        rw [μ.prop (.inl (.core s))] at hback
        exact gadget_root_ne_core hk hm withLeaf hμ s c hback.symm
      · rw [hms] at hadj; cases hadj
  choose f hf using hcore_closed
  have hfinv : Function.Involutive f := by
    intro s
    have h1 := congrArg μ.val (hf s)
    rw [μ.prop (.inl (.core s)), hf (f s)] at h1
    exact (SharpCoreV.core.inj (Sum.inl.inj h1)).symm
  -- By odd cardinality `2m + 1`, some `s₀` is fixed (unmatched in `μ`).
  obtain ⟨s₀, hs₀⟩ := exists_fixed_of_involutive_odd hfinv
  have hs₀_fix : μ.val (.inl (.core s₀)) = .inl (.core s₀) := by rw [hf s₀, hs₀]
  let s₁ := sPrev s₀
  have hnext : sNext s₁ = s₀ := sNext_sPrev s₀
  -- `{core s₀, core s₁}` `k`-blocks `μ`.
  have hadj : (sharpGraph k m hm withLeaf).Adj (.inl (.core s₀)) (.inl (.core s₁)) :=
    Or.inr rfl
  have hne : μ.val (.inl (.core s₀)) ≠ .inl (.core s₁) := by
    rw [hs₀_fix]; intro h
    exact sPrev_ne hm s₀ (SharpCoreV.core.inj (Sum.inl.inj h)).symm
  have hrk0 : sharpRank k m withLeaf (.inl (.core s₀)) (.inl (.core s₁)) + k ≤
      sharpRank k m withLeaf (.inl (.core s₀)) (μ.val (.inl (.core s₀))) := by
    rw [hs₀_fix]
    simp only [sharpRank, s₁, sPrev_ne hm s₀, (sNext_ne_sPrev hm s₀).symm, ↓reduceIte]
    omega
  have hrk1 : sharpRank k m withLeaf (.inl (.core s₁)) (.inl (.core s₀)) + k ≤
      sharpRank k m withLeaf (.inl (.core s₁)) (μ.val (.inl (.core s₁))) := by
    have h1 : sharpRank k m withLeaf (.inl (.core s₁)) (.inl (.core s₀)) = 1 := by
      rw [← hnext]
      simp only [sharpRank, sNext_ne hm s₁, ↓reduceIte]
    rw [h1]
    rcases hμ.1 (.inl (.core s₁)) with hfix | hadj1
    · rw [hfix]
      simp only [sharpRank, ↓reduceIte]
      omega
    · rw [hf s₁] at hadj1 ⊢
      rcases hadj1 with hft | hft
      · exfalso
        rw [hnext] at hft
        have hback := congrArg μ.val (hf s₁)
        rw [μ.prop (.inl (.core s₁)), hft, hs₀_fix] at hback
        exact sPrev_ne hm s₀ (SharpCoreV.core.inj (Sum.inl.inj hback))
      · rw [hft]
        simp only [sharpRank, sPrev_ne hm s₁, (sNext_ne_sPrev hm s₁).symm, ↓reduceIte]
        omega
  exact hμ.2 (.inl (.core s₀)) (.inl (.core s₁)) ⟨hadj, hne, hrk0, hrk1⟩

/-- Exact stability threshold `graphThreshold (sharpGraph k m hm withLeaf) = k + 1`. -/
theorem graphThreshold_sharpGraph {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (withLeaf : Bool)
    (hleaf : withLeaf = true → 2 ≤ k) :
    graphThreshold (sharpGraph k m hm withLeaf) = k + 1 := by
  apply le_antisymm
  · refine graphThreshold_le (by omega) fun p ↦ ?_
    refine exists_isKStable_of_rank_self_le _ p.rank (k + 1) p.rank_pos fun v ↦ ?_
    have h1 := p.rank_self v
    have h2 := degree_le_two_mul hk hm withLeaf hleaf v
    omega
  · by_contra hlt
    obtain ⟨_, hbound⟩ := graphThreshold_spec (sharpGraph k m hm withLeaf)
    obtain ⟨μ, hμ⟩ := hbound.of_le (k' := k) (by omega) (sharpProfile k m hk hm withLeaf hleaf)
    exact no_stable hk hm withLeaf μ hμ

end HighDegSharp

/-- **Theorem 29(1) (Odd-cycle sharpness of Theorem 27 for all `k ≥ 1`, `m ≥ 1`):**
For every `k ≥ 1` and every `m ≥ 1`, there exists a connected finite simple graph `G` with
`Δ(G) ≤ 2k`, `|{v : d(v) = 2k}| = 2m + 1`, induced maximum-degree subgraph isomorphic to the odd
cycle `C_{2m+1}`, and `graphThreshold G = k + 1`. -/
theorem exists_connected_oddCycle_maxDeg_graphThreshold_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      (Finset.univ.filter fun v ↦ G.degree v = 2 * k).card = 2 * m + 1 ∧
      (∃ f : Fin (2 * m + 1) ↪ α,
        (∀ v, G.degree v = 2 * k ↔ v ∈ Set.range f) ∧
        (∀ s t : Fin (2 * m + 1), G.Adj (f s) (f t) ↔
          t = HighDegSharp.sNext s ∨ t = HighDegSharp.sPrev s)) ∧
      graphThreshold G = k + 1 := by
  have hleaf : false = true → 2 ≤ k := fun h ↦ absurd h (by decide)
  refine ⟨HighDegSharp.SharpV k m false, inferInstance, HighDegSharp.sharpGraph k m hm false,
    inferInstance, HighDegSharp.connected_sharpGraph hm false hleaf,
    HighDegSharp.degree_le_two_mul hk hm false hleaf,
    HighDegSharp.card_maxDeg hk hm false hleaf, ?_,
    HighDegSharp.graphThreshold_sharpGraph hk hm false hleaf⟩
  refine ⟨⟨fun s ↦ .inl (.core s), fun a b h ↦ by cases h; rfl⟩, ?_, fun s t ↦ Iff.rfl⟩
  intro v
  rw [HighDegSharp.degree_eq_two_mul_iff hk hm false hleaf]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩⟩

/-- **Theorem 29(2) (Even-order odd-cycle sharpness of Theorem 27 for all `k ≥ 2`, `m ≥ 1`):**
For every `k ≥ 2` and every `m ≥ 1`, there exists a connected **even-order** finite simple graph `G`
with `Δ(G) ≤ 2k`, `|{v : d(v) = 2k}| = 2m + 1`, induced maximum-degree subgraph isomorphic to the
odd cycle `C_{2m+1}`, and `graphThreshold G = k + 1`. -/
theorem exists_connected_even_oddCycle_maxDeg_graphThreshold_eq {k m : ℕ}
    (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      2 ∣ Fintype.card α ∧
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      (Finset.univ.filter fun v ↦ G.degree v = 2 * k).card = 2 * m + 1 ∧
      (∃ f : Fin (2 * m + 1) ↪ α,
        (∀ v, G.degree v = 2 * k ↔ v ∈ Set.range f) ∧
        (∀ s t : Fin (2 * m + 1), G.Adj (f s) (f t) ↔
          t = HighDegSharp.sNext s ∨ t = HighDegSharp.sPrev s)) ∧
      graphThreshold G = k + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hleaf : true = true → 2 ≤ k := fun _ ↦ hk
  refine ⟨HighDegSharp.SharpV k m true, inferInstance, HighDegSharp.sharpGraph k m hm true,
    inferInstance, HighDegSharp.card_sharpV_true_even hk1,
    HighDegSharp.connected_sharpGraph hm true hleaf,
    HighDegSharp.degree_le_two_mul hk1 hm true hleaf,
    HighDegSharp.card_maxDeg hk1 hm true hleaf, ?_,
    HighDegSharp.graphThreshold_sharpGraph hk1 hm true hleaf⟩
  refine ⟨⟨fun s ↦ .inl (.core s), fun a b h ↦ by cases h; rfl⟩, ?_, fun s t ↦ Iff.rfl⟩
  intro v
  rw [HighDegSharp.degree_eq_two_mul_iff hk1 hm true hleaf]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩⟩

/-- **Theorem 29(3) (Exact sharpness of Theorem 11 `TwoHighDeg` for every `k ≥ 1`):**
Theorem 11 shows `Δ(G) ≤ 2k` and `|{v : d(v) = 2k}| ≤ 2` imply `K(G) ≤ k`. For every `k ≥ 1`,
three vertices of degree `2k` suffice for a connected graph with `Δ(G) ≤ 2k` and `K(G) = k + 1`. -/
theorem exists_connected_three_maxDeg_graphThreshold_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      (Finset.univ.filter fun v ↦ G.degree v = 2 * k).card = 3 ∧
      graphThreshold G = k + 1 := by
  obtain ⟨α, hfin, G, hdec, hconn, hdeg, hcard, _, hthr⟩ :=
    exists_connected_oddCycle_maxDeg_graphThreshold_eq hk (m := 1) (by omega)
  exact ⟨α, hfin, G, hdec, hconn, hdeg, hcard, hthr⟩

/-- **Theorem 29(4) (Even-order sharpness of Theorem 11 for every `k ≥ 2`):**
For every `k ≥ 2`, there exists a connected **even-order** graph with `Δ(G) ≤ 2k`, exactly three
vertices of degree `2k`, and `graphThreshold G = k + 1`. -/
theorem exists_connected_even_three_maxDeg_graphThreshold_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      2 ∣ Fintype.card α ∧
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      (Finset.univ.filter fun v ↦ G.degree v = 2 * k).card = 3 ∧
      graphThreshold G = k + 1 := by
  obtain ⟨α, hfin, G, hdec, heven, hconn, hdeg, hcard, _, hthr⟩ :=
    exists_connected_even_oddCycle_maxDeg_graphThreshold_eq hk (m := 1) (by omega)
  exact ⟨α, hfin, G, hdec, heven, hconn, hdeg, hcard, hthr⟩

/-- **Theorem 29(5) (Bipartiteness of `G[R]` cannot be relaxed to triangle-freeness):**
For every `k ≥ 1`, there exists a connected graph `G` with `Δ(G) ≤ 2k`, no triangle of degree-`2k`
vertices (here `G[R] ≅ C_5`), and `graphThreshold G = k + 1`. -/
theorem exists_connected_triangleFree_maxDegSubgraph_graphThreshold_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      (∀ a b c : α, G.degree a = 2 * k → G.degree b = 2 * k → G.degree c = 2 * k →
        ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) ∧
      graphThreshold G = k + 1 := by
  obtain ⟨α, hfin, G, hdec, hconn, hdeg, _, ⟨f, hrange, hadj⟩, hthr⟩ :=
    exists_connected_oddCycle_maxDeg_graphThreshold_eq hk (m := 2) (by omega)
  refine ⟨α, hfin, G, hdec, hconn, hdeg, ?_, hthr⟩
  intro a b c ha hb hc ⟨hab, hbc, hac⟩
  obtain ⟨sa, rfl⟩ := (hrange a).mp ha
  obtain ⟨sb, rfl⟩ := (hrange b).mp hb
  obtain ⟨sc, rfl⟩ := (hrange c).mp hc
  rw [hadj] at hab hbc hac
  have hno : ∀ x y z : Fin (2 * 2 + 1),
      (y = HighDegSharp.sNext x ∨ y = HighDegSharp.sPrev x) →
      (z = HighDegSharp.sNext y ∨ z = HighDegSharp.sPrev y) →
      (z = HighDegSharp.sNext x ∨ z = HighDegSharp.sPrev x) → False := by
    decide
  exact hno sa sb sc hab hbc hac

end Roommates

