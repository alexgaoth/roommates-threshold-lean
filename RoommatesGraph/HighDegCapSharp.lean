import RoommatesGraph.Bipartite
import RoommatesGraph.TwoHighDeg
import RoommatesGraph.HighDegSharp

/-!
# Sharpness of the one-sided degree cap in Theorem 27 (Theorem 35)

Theorem 27 (`HighDegBipartite.lean`) proves that for every `k ≥ 1`, if the high-degree vertex set
`H = {v : 2 * k ≤ G.degree v}` induces a bipartite subgraph `G[H]` (`H = A ⊔ B` with `A, B`
independent) AND every vertex of one side `B` satisfies `G.degree v ≤ 2 * k` (with no degree cap on
`A`), then `K(G) ≤ k`.

This file settles the necessity of that one-sided degree cap for every `k ≥ 1`:

* **At `k = 1` (`graphThreshold_eq_one_of_highDeg_bipartite`)**: no degree cap is needed at all.
  Whenever `G[{v : 2 ≤ G.degree v}]` is bipartite, `G` itself is bipartite and `K(G) = 1`.
* **For every `k ≥ 2` (`exists_connected_bipartite_highDeg_graphThreshold_eq`,
  `exists_connected_even_bipartite_highDeg_graphThreshold_eq`)**: dropping the one-sided degree cap
  fails, even on a connected graph (of either odd or even order) whose high-degree set
  `H = {v : 2 * k ≤ G.degree v}` has size `4` and induces `C_4 = K_{2,2}`, with `Δ(G) = 3 * k`
  (one vertex of degree `3 * k` and one of degree `2 * k` on each side of `C_4`, every vertex
  outside `H` of degree `≤ 2 * k - 1`), and exact threshold `K(G) = k + 1`.
-/

namespace Roommates

section HighDegBipartiteOne

variable {α : Type*} [Fintype α]

/-- **Sharpness at `k = 1`**: if the subgraph induced by `{v : 2 ≤ G.degree v}` is bipartite,
then `G` itself is bipartite, so `graphThreshold G = 1` with no degree cap on either side. -/
theorem graphThreshold_eq_one_of_highDeg_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → 2 ≤ G.degree u → 2 ≤ G.degree v → col u ≠ col v) :
    graphThreshold G = 1 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let col' : α → Bool := fun v ↦
    if 2 ≤ G.degree v then col v
    else if h : ∃ w, G.Adj v w then
      let w := Classical.choose h
      if 2 ≤ G.degree w then !col w
      else decide (e v < e w)
    else false
  have huniq : ∀ {v w₁ w₂ : α}, G.degree v < 2 → G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂ := by
    intro v w₁ w₂ hdeg h1 h2
    by_contra hne
    have hsub : ({w₁, w₂} : Finset α) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G v x).mpr h1
      · exact (SimpleGraph.mem_neighborFinset G v x).mpr h2
    have hcard : 2 ≤ (G.neighborFinset v).card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at this
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    omega
  have hcol_low : ∀ {v w : α}, ¬(2 ≤ G.degree v) → G.Adj v w →
      col' v = if 2 ≤ G.degree w then !col w else decide (e v < e w) := by
    intro v w hv hadj
    have hex : ∃ x, G.Adj v x := ⟨w, hadj⟩
    have hcw : Classical.choose hex = w := huniq (Nat.lt_of_not_ge hv) (Classical.choose_spec hex) hadj
    dsimp only [col']
    rw [if_neg hv, dif_pos hex, hcw]
  refine graphThreshold_eq_one_of_bipartite col' fun u v hadj ↦ ?_
  by_cases hu : 2 ≤ G.degree u
  · by_cases hv : 2 ≤ G.degree v
    · simp only [col', hu, hv, ↓reduceIte]
      exact hbip u v hadj hu hv
    · have hcu : col' u = col u := by simp only [col', hu, ↓reduceIte]
      have hcv := hcol_low hv hadj.symm
      rw [hcu, hcv, if_pos hu]
      cases col u <;> decide
  · by_cases hv : 2 ≤ G.degree v
    · have hcv : col' v = col v := by simp only [col', hv, ↓reduceIte]
      have hcu := hcol_low hu hadj
      rw [hcu, hcv, if_pos hv]
      cases col v <;> decide
    · rw [hcol_low hu hadj, hcol_low hv hadj.symm, if_neg hv, if_neg hu]
      have hne : e u ≠ e v := fun h ↦ G.ne_of_adj hadj (e.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt.mpr (le_of_lt hlt)]
      · simp [hgt, not_lt.mpr (le_of_lt hgt)]

end HighDegBipartiteOne

namespace HighDegCapSharp

open HighDegSharp (GadgetV gadgetAdj gadgetAdj_symm gadgetAdj_irrefl card_gadgetV)

/-- Number of `GadgetV k` blocker gadgets attached to each of the 5 house core vertices. -/
def numGad (k : ℕ) : Fin 5 → ℕ
  | ⟨0, _⟩ => 2 * k - 2
  | ⟨1, _⟩ => 3 * k - 3
  | ⟨2, _⟩ => 2 * k - 2
  | ⟨3, _⟩ => 3 * k - 3
  | ⟨4, _⟩ => k - 1

/-- Core vertices: the 5-vertex house plus `numGad k i` copies of `GadgetV k` per vertex `i`. -/
inductive CapCoreV (k : ℕ) where
  | core (i : Fin 5)
  | gad (i : Fin 5) (c : Fin (numGad k i)) (u : GadgetV k)
  deriving DecidableEq

/-- Plain sum type indexing all gadget copies across the 5 core vertices. -/
abbrev GadCopy (k : ℕ) :=
  Fin (2 * k - 2) ⊕ Fin (3 * k - 3) ⊕ Fin (2 * k - 2) ⊕ Fin (3 * k - 3) ⊕ Fin (k - 1)

/-- Equivalence between `CapCoreV k` and a plain sum/product type. -/
def capCoreVEquiv (k : ℕ) : CapCoreV k ≃ Fin 5 ⊕ (GadCopy k × GadgetV k) where
  toFun := fun
    | .core i => .inl i
    | .gad ⟨0, _⟩ c u => .inr (.inl c, u)
    | .gad ⟨1, _⟩ c u => .inr (.inr (.inl c), u)
    | .gad ⟨2, _⟩ c u => .inr (.inr (.inr (.inl c)), u)
    | .gad ⟨3, _⟩ c u => .inr (.inr (.inr (.inr (.inl c))), u)
    | .gad ⟨4, _⟩ c u => .inr (.inr (.inr (.inr (.inr c))), u)
  invFun := fun
    | .inl i => .core i
    | .inr (.inl c, u) => .gad ⟨0, by decide⟩ c u
    | .inr (.inr (.inl c), u) => .gad ⟨1, by decide⟩ c u
    | .inr (.inr (.inr (.inl c)), u) => .gad ⟨2, by decide⟩ c u
    | .inr (.inr (.inr (.inr (.inl c))), u) => .gad ⟨3, by decide⟩ c u
    | .inr (.inr (.inr (.inr (.inr c))), u) => .gad ⟨4, by decide⟩ c u
  left_inv := by
    rintro (i | ⟨⟨i, hi⟩, c, u⟩)
    · rfl
    · match i, hi, c with
      | 0, _, _ => rfl
      | 1, _, _ => rfl
      | 2, _, _ => rfl
      | 3, _, _ => rfl
      | 4, _, _ => rfl
  right_inv := by
    rintro (i | ⟨c | c | c | c | c, u⟩) <;> rfl

instance (k : ℕ) : Fintype (CapCoreV k) :=
  Fintype.ofEquiv _ (capCoreVEquiv k).symm

/-- Full vertex type: optionally adds a single pendant leaf for even vertex count. -/
abbrev CapV (k : ℕ) (withLeaf : Bool) := CapCoreV k ⊕ Fin (if withLeaf then 1 else 0)

theorem card_capCoreV {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (CapCoreV k) = 5 + (11 * k - 11) * (2 * k) := by
  have h := Fintype.card_congr (capCoreVEquiv k)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_gadgetV (show 1 ≤ k by omega)] at h
  have hsum : (2 * k - 2) + ((3 * k - 3) + ((2 * k - 2) + ((3 * k - 3) + (k - 1)))) =
      11 * k - 11 := by omega
  rw [hsum] at h
  exact h

theorem card_capV_true_even {k : ℕ} (hk : 2 ≤ k) :
    2 ∣ Fintype.card (CapV k true) := by
  have h : Fintype.card (CapV k true) = Fintype.card (CapCoreV k) + 1 := by
    simp [CapV]
  rw [h, card_capCoreV hk]
  refine ⟨3 + (11 * k - 11) * k, ?_⟩
  have hmul : (11 * k - 11) * (2 * k) = 2 * ((11 * k - 11) * k) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (11 * k - 11) 2, Nat.mul_assoc]
  omega

/-- Adjacency on the 5-vertex house graph: `C_4` on `{0, 1, 2, 3}` (`0-2, 0-3, 1-2, 1-3`)
plus triangle `{1, 3, 4}` (`1-4, 3-4`). -/
def houseAdj (i j : Fin 5) : Bool :=
  (i.val == 0 && (j.val == 2 || j.val == 3)) ||
  (i.val == 1 && (j.val == 2 || j.val == 3 || j.val == 4)) ||
  (i.val == 2 && (j.val == 0 || j.val == 1)) ||
  (i.val == 3 && (j.val == 0 || j.val == 1 || j.val == 4)) ||
  (i.val == 4 && (j.val == 1 || j.val == 3))

theorem houseAdj_symm : ∀ i j : Fin 5, houseAdj i j = true → houseAdj j i = true := by decide
theorem houseAdj_irrefl : ∀ i : Fin 5, houseAdj i i = false := by decide

/-- Adjacency relation of `capGraph k withLeaf`. -/
def capAdj (k : ℕ) (withLeaf : Bool) : CapV k withLeaf → CapV k withLeaf → Prop
  | .inl (.core i), .inl (.core j) => houseAdj i j = true
  | .inl (.core i), .inl (.gad j _ .root) => i = j
  | .inl (.gad j _ .root), .inl (.core i) => i = j
  | .inl (.gad i₁ c₁ u₁), .inl (.gad i₂ c₂ u₂) => i₁ = i₂ ∧ c₁.val = c₂.val ∧ gadgetAdj u₁ u₂
  | .inl (.gad i c .yLast), .inr _ => withLeaf = true ∧ i.val = 0 ∧ c.val = 0
  | .inr _, .inl (.gad i c .yLast) => withLeaf = true ∧ i.val = 0 ∧ c.val = 0
  | _, _ => False

instance (k : ℕ) (withLeaf : Bool) : DecidableRel (capAdj k withLeaf) := by
  intro a b
  rcases a with (i | ⟨i, c, u⟩) | l <;> rcases b with (j | ⟨j, d, v⟩) | r
  · exact inferInstanceAs (Decidable (houseAdj i j = true))
  · cases v <;> simp only [capAdj] <;> infer_instance
  · simp only [capAdj]; infer_instance
  · cases u <;> simp only [capAdj] <;> infer_instance
  · simp only [capAdj]; infer_instance
  · cases u <;> simp only [capAdj] <;> infer_instance
  · simp only [capAdj]; infer_instance
  · cases v <;> simp only [capAdj] <;> infer_instance
  · simp only [capAdj]; infer_instance

/-- The sharpness graph `capGraph k withLeaf` (`k ≥ 2`). -/
def capGraph (k : ℕ) (withLeaf : Bool) : SimpleGraph (CapV k withLeaf) where
  Adj := capAdj k withLeaf
  symm := by
    intro a b h
    rcases a with (i | ⟨i, c, u⟩) | l <;> rcases b with (j | ⟨j, d, v⟩) | r <;>
      simp only [capAdj] at h ⊢
    · exact houseAdj_symm i j h
    · cases v <;> simp_all
    · cases u <;> simp_all
    · exact ⟨h.1.symm, h.2.1.symm, gadgetAdj_symm h.2.2⟩
    · cases u <;> simp_all
    · cases v <;> simp_all
  loopless := by
    intro a h
    rcases a with (i | ⟨i, c, u⟩) | l <;> simp only [capAdj] at h
    · exact absurd h (by rw [houseAdj_irrefl i]; decide)
    · exact gadgetAdj_irrefl u h.2.2

instance (k : ℕ) (withLeaf : Bool) : DecidableRel (capGraph k withLeaf).Adj :=
  inferInstanceAs (DecidableRel (capAdj k withLeaf))

/-- Core-to-core rank helper (returns `0` for non-adjacent distinct pairs). -/
def coreCoreRank (k : ℕ) (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 2 * k + 1
  | 0, 2 => 1
  | 0, 3 => k + 1
  | 1, 1 => 3 * k + 1
  | 1, 3 => 1
  | 1, 4 => k + 1
  | 1, 2 => 2 * k + 1
  | 2, 2 => 2 * k + 1
  | 2, 1 => 1
  | 2, 0 => k + 1
  | 3, 3 => 3 * k + 1
  | 3, 0 => 1
  | 3, 4 => k + 1
  | 3, 1 => 2 * k + 1
  | 4, 4 => k + 2
  | 4, 1 => 1
  | 4, 3 => 2
  | _, _ => 0

/-- Core-to-gadget-root rank helper for `c : Fin (numGad k i)`. -/
def coreGadRank (k : ℕ) (i : Fin 5) (c : ℕ) : ℕ :=
  match i.val with
  | 0 => if c < k - 1 then c + 2 else c + 3
  | 1 => if c < k - 1 then c + 2 else if c < 2 * k - 2 then c + 3 else c + 4
  | 2 => if c < k - 1 then c + 2 else c + 3
  | 3 => if c < k - 1 then c + 2 else if c < 2 * k - 2 then c + 3 else c + 4
  | 4 => c + 3
  | _ => 0

/-- Strict preference rank function on `capGraph k withLeaf`. -/
def capRank (k : ℕ) (withLeaf : Bool) : CapV k withLeaf → CapV k withLeaf → ℕ
  | .inl (.core i), .inl (.core j) => coreCoreRank k i j
  | .inl (.core i), .inl (.gad j c .root) => if i = j then coreGadRank k i c.val else 0
  | .inl (.gad j _ .root), .inl (.core i) => if i = j then 2 * k - 1 else 0
  | .inl (.gad i c .root), .inl (.gad j d u) =>
      if i = j ∧ c.val = d.val then
        match u with
        | .root => 2 * k
        | .x a => a.val + 1
        | .y b => k + b.val
        | .yLast => 0
      else 0
  | .inl (.gad i c (.x a)), .inl (.gad j d u) =>
      if i = j ∧ c.val = d.val then
        match u with
        | .root => 1
        | .x a' => if a' = a then k + 2 else 0
        | .y b => b.val + 2
        | .yLast => k + 1
      else 0
  | .inl (.gad i c (.y b)), .inl (.gad j d u) =>
      if i = j ∧ c.val = d.val then
        match u with
        | .root => k
        | .x a => k + 1 + a.val
        | .y b' => if b' = b then 2 * k else if b'.val < b.val then b'.val + 2 else b'.val + 1
        | .yLast => 1
      else 0
  | .inl (.gad i c .yLast), .inl (.gad j d u) =>
      if i = j ∧ c.val = d.val then
        match u with
        | .root => 0
        | .x a => k + a.val
        | .y b => b.val + 1
        | .yLast => if withLeaf = true ∧ i.val = 0 ∧ c.val = 0 then 2 * k else 2 * k - 1
      else 0
  | .inl (.gad i c .yLast), .inr _ =>
      if withLeaf = true ∧ i.val = 0 ∧ c.val = 0 then 2 * k - 1 else 0
  | .inr _, .inl (.gad i c .yLast) =>
      if withLeaf = true ∧ i.val = 0 ∧ c.val = 0 then 1 else 0
  | .inr l, .inr r => if l = r then 2 else 0
  | _, _ => 0
private theorem capRank_self_pos {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool)
    (v : CapV k withLeaf) : 1 ≤ capRank k withLeaf v v := by
  rcases v with (⟨i, hi⟩ | ⟨i, c, u⟩) | l
  · match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [capRank, coreCoreRank]; omega
  · cases u <;> simp only [capRank, and_self, ↓reduceIte] <;> (try split_ifs) <;> omega
  · simp [capRank]

private theorem coreCoreRank_pos_of_adj {k : ℕ} (hk : 2 ≤ k) {i j : Fin 5}
    (h : houseAdj i j = true) : 1 ≤ coreCoreRank k i j := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 2, _ | 0, _, 3, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 4, _
  | 4, _, 1, _ | 4, _, 3, _ => simp only [coreCoreRank]; omega
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _
  | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 2, _ | 3, _, 3, _
  | 4, _, 0, _ | 4, _, 2, _ | 4, _, 4, _ => simp [houseAdj] at h

private theorem coreCoreRank_lt_self_of_adj {k : ℕ} (hk : 2 ≤ k) {i j : Fin 5}
    (h : houseAdj i j = true) : coreCoreRank k i j < coreCoreRank k i i := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 2, _ | 0, _, 3, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 4, _
  | 4, _, 1, _ | 4, _, 3, _ => simp only [coreCoreRank]; omega
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _
  | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 2, _ | 3, _, 3, _
  | 4, _, 0, _ | 4, _, 2, _ | 4, _, 4, _ => simp [houseAdj] at h

private theorem coreCoreRank_inj {k : ℕ} (hk : 2 ≤ k) {i j₁ j₂ : Fin 5}
    (h₁ : houseAdj i j₁ = true) (h₂ : houseAdj i j₂ = true)
    (heq : coreCoreRank k i j₁ = coreCoreRank k i j₂) : j₁ = j₂ := by
  by_contra hne
  have h1 : ∀ a b : Fin 5, houseAdj a b = true →
      (a = ⟨0, by decide⟩ ∧ (b = ⟨2, by decide⟩ ∨ b = ⟨3, by decide⟩)) ∨
      (a = ⟨1, by decide⟩ ∧ (b = ⟨2, by decide⟩ ∨ b = ⟨3, by decide⟩ ∨ b = ⟨4, by decide⟩)) ∨
      (a = ⟨2, by decide⟩ ∧ (b = ⟨0, by decide⟩ ∨ b = ⟨1, by decide⟩)) ∨
      (a = ⟨3, by decide⟩ ∧ (b = ⟨0, by decide⟩ ∨ b = ⟨1, by decide⟩ ∨ b = ⟨4, by decide⟩)) ∨
      (a = ⟨4, by decide⟩ ∧ (b = ⟨1, by decide⟩ ∨ b = ⟨3, by decide⟩)) := by decide
  have hc₁ := h1 i j₁ h₁
  have hc₂ := h1 i j₂ h₂
  rcases hc₁ with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases hc₂ with ⟨ha, rfl | rfl⟩ | ⟨ha, rfl | rfl | rfl⟩ | ⟨ha, rfl | rfl⟩ |
      ⟨ha, rfl | rfl | rfl⟩ | ⟨ha, rfl | rfl⟩
  all_goals first
    | exact hne rfl
    | exact absurd ha (by decide)
    | (simp only [coreCoreRank] at heq; omega)

private theorem coreCoreRank_ne_coreGadRank {k : ℕ} (hk : 2 ≤ k) {i j : Fin 5}
    (h : houseAdj i j = true) (c : Fin (numGad k i)) :
    coreCoreRank k i j ≠ coreGadRank k i c.val := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  have hc := c.isLt
  match i, hi, j, hj with
  | 0, _, 2, _ | 0, _, 3, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 4, _
  | 4, _, 1, _ | 4, _, 3, _ =>
    simp only [numGad] at hc
    simp only [coreCoreRank, coreGadRank]
    (try split_ifs) <;> omega
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _
  | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 2, _ | 3, _, 3, _
  | 4, _, 0, _ | 4, _, 2, _ | 4, _, 4, _ => simp [houseAdj] at h

private theorem capRank_pos_of_adj {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool)
    {u v : CapV k withLeaf} (h : (capGraph k withLeaf).Adj u v) :
    1 ≤ capRank k withLeaf u v := by
  rcases u with (⟨i, hi⟩ | ⟨i, c, u⟩) | l <;> rcases v with (⟨j, hj⟩ | ⟨j, d, v⟩) | r
  · exact coreCoreRank_pos_of_adj hk h
  · cases v <;> simp only [capGraph, capAdj] at h
    subst h
    simp only [capRank, ↓reduceIte]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [coreGadRank]; (try split_ifs) <;> omega
  · cases h
  · cases u <;> simp only [capGraph, capAdj] at h
    subst h
    simp only [capRank, ↓reduceIte]; omega
  · simp only [capGraph, capAdj] at h
    rcases h with ⟨rfl, hc, hgad⟩
    cases u <;> cases v <;> simp only [gadgetAdj] at hgad <;>
      simp only [capRank, hc, and_self, ↓reduceIte]
    all_goals try (simp only [hgad.symm, ↓reduceIte]; (try split_ifs) <;> omega)
    all_goals omega
  · cases u <;> simp only [capGraph, capAdj] at h
    simp only [capRank, h.1, h.2.1, h.2.2, and_self, ↓reduceIte]; omega
  · cases h
  · cases v <;> simp only [capGraph, capAdj] at h
    simp only [capRank, h.1, h.2.1, h.2.2, and_self, ↓reduceIte]; omega
  · cases h

private theorem capRank_lt_self_of_adj {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool)
    {u v : CapV k withLeaf} (h : (capGraph k withLeaf).Adj u v) :
    capRank k withLeaf u v < capRank k withLeaf u u := by
  rcases u with (⟨i, hi⟩ | ⟨i, c, u⟩) | l <;> rcases v with (⟨j, hj⟩ | ⟨j, d, v⟩) | r
  · exact coreCoreRank_lt_self_of_adj hk h
  · cases v <;> simp only [capGraph, capAdj] at h
    subst h
    have hc := d.isLt
    simp only [capRank, ↓reduceIte]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      simp only [numGad] at hc
      simp only [coreCoreRank, coreGadRank]; (try split_ifs) <;> omega
  · cases h
  · cases u <;> simp only [capGraph, capAdj] at h
    subst h
    simp only [capRank, and_self, ↓reduceIte]; omega
  · simp only [capGraph, capAdj] at h
    rcases h with ⟨rfl, hc, hgad⟩
    cases u <;> cases v <;> simp only [gadgetAdj] at hgad <;>
      simp only [capRank, hc, and_self, ↓reduceIte]
    all_goals try (have := ‹Fin (k - 1)›.isLt; omega)
    · simp only [hgad.symm, ↓reduceIte]
      rename_i b₁ b₂
      have := b₁.isLt; have := b₂.isLt
      split_ifs <;> omega
    · rename_i a; have := a.isLt; (try split_ifs) <;> omega
    · rename_i b; have := b.isLt; (try split_ifs) <;> omega
  · cases u <;> simp only [capGraph, capAdj] at h
    simp only [capRank, h.1, h.2.1, h.2.2, and_self, ↓reduceIte]; omega
  · cases h
  · cases v <;> simp only [capGraph, capAdj] at h
    simp only [capRank, h.1, h.2.1, h.2.2, and_self, ↓reduceIte]; omega
  · cases h

private theorem capRank_inj {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool)
    (u v₁ v₂ : CapV k withLeaf)
    (h₁ : (capGraph k withLeaf).Adj u v₁) (h₂ : (capGraph k withLeaf).Adj u v₂)
    (heq : capRank k withLeaf u v₁ = capRank k withLeaf u v₂) : v₁ = v₂ := by
  rcases u with (⟨i, hi⟩ | ⟨i, c, u⟩) | l
  · rcases v₁ with (j₁ | ⟨j₁, c₁, u₁⟩) | r₁ <;>
    rcases v₂ with (j₂ | ⟨j₂, c₂, u₂⟩) | r₂
    · simp only [capGraph, capAdj] at h₁ h₂
      simp only [capRank] at heq
      rw [coreCoreRank_inj hk h₁ h₂ heq]
    · cases u₂ <;> simp only [capGraph, capAdj] at h₁ h₂
      subst h₂
      simp only [capRank, ↓reduceIte] at heq
      exact absurd heq (coreCoreRank_ne_coreGadRank hk h₁ c₂)
    · cases h₂
    · cases u₁ <;> simp only [capGraph, capAdj] at h₁ h₂
      subst h₁
      simp only [capRank, ↓reduceIte] at heq
      exact absurd heq.symm (coreCoreRank_ne_coreGadRank hk h₂ c₁)
    · cases u₁ <;> cases u₂ <;> simp only [capGraph, capAdj] at h₁ h₂
      subst h₁; subst h₂
      simp only [capRank, ↓reduceIte] at heq
      have hval : c₁.val = c₂.val := by
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
          simp only [coreGadRank] at heq; (try split_ifs at heq) <;> omega
      rw [Fin.ext hval]
    · cases h₂
    · cases h₁
    · cases h₁
    · cases h₁
  · -- u = gad i c u
    cases u with
    | root =>
      rcases v₁ with (j₁ | ⟨j₁, c₁, u₁⟩) | r₁ <;> rcases v₂ with (j₂ | ⟨j₂, c₂, u₂⟩) | r₂
      · simp only [capGraph, capAdj] at h₁ h₂; subst h₁; subst h₂; rfl
      · simp only [capGraph, capAdj] at h₁ h₂
        subst h₁; rcases h₂ with ⟨rfl, hc₂, hgad⟩
        cases u₂ <;> simp only [gadgetAdj] at hgad <;>
          simp only [capRank, hc₂, and_self, ↓reduceIte] at heq
        · rename_i a; have := a.isLt; omega
        · rename_i b; have := b.isLt; omega
      · cases h₂
      · simp only [capGraph, capAdj] at h₁ h₂
        subst h₂; rcases h₁ with ⟨rfl, hc₁, hgad⟩
        cases u₁ <;> simp only [gadgetAdj] at hgad <;>
          simp only [capRank, hc₁, and_self, ↓reduceIte] at heq
        · rename_i a; have := a.isLt; omega
        · rename_i b; have := b.isLt; omega
      · simp only [capGraph, capAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, hc₁, hgad₁⟩; rcases h₂ with ⟨rfl, hc₂, hgad₂⟩
        have hc12 : c₁ = c₂ := Fin.ext (hc₁.symm.trans hc₂)
        subst hc12
        cases u₁ <;> cases u₂ <;> simp only [gadgetAdj] at hgad₁ hgad₂ <;>
          simp only [capRank, hc₁, and_self, ↓reduceIte] at heq
        · congr 3; exact Fin.ext (by omega)
        · rename_i a b; have := a.isLt; omega
        · rename_i b a; have := a.isLt; omega
        · congr 3; exact Fin.ext (by omega)
      · cases h₂
      · cases h₁
      · cases h₁
      · cases h₁
    | x a =>
      rcases v₁ with (j₁ | ⟨j₁, c₁, u₁⟩) | r₁ <;> rcases v₂ with (j₂ | ⟨j₂, c₂, u₂⟩) | r₂
      · cases h₁
      · cases h₁
      · cases h₁
      · cases h₂
      · simp only [capGraph, capAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, hc₁, hgad₁⟩; rcases h₂ with ⟨rfl, hc₂, hgad₂⟩
        have hc12 : c₁ = c₂ := Fin.ext (hc₁.symm.trans hc₂)
        subst hc12
        cases u₁ <;> cases u₂ <;> simp only [gadgetAdj] at hgad₁ hgad₂ <;>
          simp only [capRank, hc₁, and_self, ↓reduceIte] at heq
        · rfl
        · omega
        · omega
        · omega
        · congr 3; exact Fin.ext (by omega)
        · rename_i b; have := b.isLt; omega
        · omega
        · rename_i b; have := b.isLt; omega
        · rfl
      · cases h₂
      · cases h₁
      · cases h₁
      · cases h₁
    | y b =>
      rcases v₁ with (j₁ | ⟨j₁, c₁, u₁⟩) | r₁ <;> rcases v₂ with (j₂ | ⟨j₂, c₂, u₂⟩) | r₂
      · cases h₁
      · cases h₁
      · cases h₁
      · cases h₂
      · simp only [capGraph, capAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, hc₁, hgad₁⟩; rcases h₂ with ⟨rfl, hc₂, hgad₂⟩
        have hc12 : c₁ = c₂ := Fin.ext (hc₁.symm.trans hc₂)
        subst hc12
        cases u₁ <;> cases u₂ <;> simp only [gadgetAdj] at hgad₁ hgad₂ <;>
          simp only [capRank, hc₁, and_self, ↓reduceIte] at heq
        · rfl
        · omega
        · simp only [hgad₂.symm, ↓reduceIte] at heq; rename_i b₂; have := b₂.isLt; split_ifs at heq <;> omega
        · omega
        · omega
        · congr 3; exact Fin.ext (by omega)
        · simp only [hgad₂.symm, ↓reduceIte] at heq; rename_i a b₂; have := b₂.isLt; split_ifs at heq <;> omega
        · omega
        · simp only [hgad₁.symm, ↓reduceIte] at heq; rename_i b₁; have := b₁.isLt; split_ifs at heq <;> omega
        · simp only [hgad₁.symm, ↓reduceIte] at heq; rename_i b₁ a; have := b₁.isLt; split_ifs at heq <;> omega
        · simp only [hgad₁.symm, hgad₂.symm, ↓reduceIte] at heq
          congr 3; apply Fin.ext; split_ifs at heq <;> omega
        · simp only [hgad₁.symm, ↓reduceIte] at heq; split_ifs at heq <;> omega
        · omega
        · omega
        · simp only [hgad₂.symm, ↓reduceIte] at heq; split_ifs at heq <;> omega
        · rfl
      · cases h₂
      · cases h₁
      · cases h₁
      · cases h₁
    | yLast =>
      rcases v₁ with (j₁ | ⟨j₁, c₁, u₁⟩) | r₁ <;> rcases v₂ with (j₂ | ⟨j₂, c₂, u₂⟩) | r₂
      · cases h₁
      · cases h₁
      · cases h₁
      · cases h₂
      · simp only [capGraph, capAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, hc₁, hgad₁⟩; rcases h₂ with ⟨rfl, hc₂, hgad₂⟩
        have hc12 : c₁ = c₂ := Fin.ext (hc₁.symm.trans hc₂)
        subst hc12
        cases u₁ <;> cases u₂ <;> simp only [gadgetAdj] at hgad₁ hgad₂ <;>
          simp only [capRank, hc₁, and_self, ↓reduceIte] at heq
        · congr 3; exact Fin.ext (by omega)
        · rename_i a b; have := b.isLt; omega
        · rename_i b a; have := b.isLt; omega
        · congr 3; exact Fin.ext (by omega)
      · simp only [capGraph, capAdj] at h₁ h₂
        rcases h₁ with ⟨rfl, hc₁, hgad₁⟩
        have hce : c = c₁ := Fin.ext hc₁
        subst hce
        cases u₁ <;> simp only [gadgetAdj] at hgad₁ <;>
          simp only [capRank, h₂.1, h₂.2.1, h₂.2.2, and_self, ↓reduceIte] at heq
        · rename_i a; have := a.isLt; omega
        · rename_i b; have := b.isLt; omega
      · cases h₂
      · simp only [capGraph, capAdj] at h₁ h₂
        rcases h₂ with ⟨rfl, hc₂, hgad₂⟩
        have hce : c = c₂ := Fin.ext hc₂
        subst hce
        cases u₂ <;> simp only [gadgetAdj] at hgad₂ <;>
          simp only [capRank, h₁.1, h₁.2.1, h₁.2.2, and_self, ↓reduceIte] at heq
        · rename_i a; have := a.isLt; omega
        · rename_i b; have := b.isLt; omega
      · cases withLeaf
        · exact r₁.elim0
        · congr 1
          have hr₁ := r₁.isLt; have hr₂ := r₂.isLt
          simp only [↓reduceIte] at hr₁ hr₂
          exact Fin.ext (by omega)
  · -- u = leaf l
    rcases v₁ with (j₁ | ⟨j₁, c₁, u₁⟩) | r₁ <;> rcases v₂ with (j₂ | ⟨j₂, c₂, u₂⟩) | r₂
    · cases h₁
    · cases h₁
    · cases h₁
    · cases h₂
    · cases u₁ <;> cases u₂ <;> simp only [capGraph, capAdj] at h₁ h₂
      have hij : j₁ = j₂ := Fin.ext (h₁.2.1.trans h₂.2.1.symm)
      subst hij
      have hcc : c₁ = c₂ := Fin.ext (h₁.2.2.trans h₂.2.2.symm)
      subst hcc
      rfl
    · cases h₂
    · cases h₁
    · cases h₁
    · cases h₁

private theorem capRank_surj {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool)
    (u : CapV k withLeaf) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < capRank k withLeaf u u) :
    ∃ v : CapV k withLeaf, (capGraph k withLeaf).Adj u v ∧ capRank k withLeaf u v = r := by
  rcases u with (⟨i, hi⟩ | ⟨i, c, u⟩) | l
  · match i, hi with
    | 0, _ =>
      simp only [capRank, coreCoreRank] at hr2
      by_cases h1 : r = 1
      · exact ⟨.inl (.core ⟨2, by decide⟩), rfl, by simp [capRank, coreCoreRank, h1]⟩
      by_cases h2 : r = k + 1
      · exact ⟨.inl (.core ⟨3, by decide⟩), rfl, by simp [capRank, coreCoreRank, h2]⟩
      by_cases h3 : r ≤ k
      · refine ⟨.inl (.gad ⟨0, by decide⟩ ⟨r - 2, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
      · refine ⟨.inl (.gad ⟨0, by decide⟩ ⟨r - 3, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
    | 1, _ =>
      simp only [capRank, coreCoreRank] at hr2
      by_cases h1 : r = 1
      · exact ⟨.inl (.core ⟨3, by decide⟩), rfl, by simp [capRank, coreCoreRank, h1]⟩
      by_cases h2 : r = k + 1
      · exact ⟨.inl (.core ⟨4, by decide⟩), rfl, by simp [capRank, coreCoreRank, h2]⟩
      by_cases h3 : r = 2 * k + 1
      · exact ⟨.inl (.core ⟨2, by decide⟩), rfl, by simp [capRank, coreCoreRank, h3]⟩
      by_cases h4 : r ≤ k
      · refine ⟨.inl (.gad ⟨1, by decide⟩ ⟨r - 2, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
      by_cases h5 : r ≤ 2 * k
      · refine ⟨.inl (.gad ⟨1, by decide⟩ ⟨r - 3, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
      · refine ⟨.inl (.gad ⟨1, by decide⟩ ⟨r - 4, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
    | 2, _ =>
      simp only [capRank, coreCoreRank] at hr2
      by_cases h1 : r = 1
      · exact ⟨.inl (.core ⟨1, by decide⟩), rfl, by simp [capRank, coreCoreRank, h1]⟩
      by_cases h2 : r = k + 1
      · exact ⟨.inl (.core ⟨0, by decide⟩), rfl, by simp [capRank, coreCoreRank, h2]⟩
      by_cases h3 : r ≤ k
      · refine ⟨.inl (.gad ⟨2, by decide⟩ ⟨r - 2, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
      · refine ⟨.inl (.gad ⟨2, by decide⟩ ⟨r - 3, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
    | 3, _ =>
      simp only [capRank, coreCoreRank] at hr2
      by_cases h1 : r = 1
      · exact ⟨.inl (.core ⟨0, by decide⟩), rfl, by simp [capRank, coreCoreRank, h1]⟩
      by_cases h2 : r = k + 1
      · exact ⟨.inl (.core ⟨4, by decide⟩), rfl, by simp [capRank, coreCoreRank, h2]⟩
      by_cases h3 : r = 2 * k + 1
      · exact ⟨.inl (.core ⟨1, by decide⟩), rfl, by simp [capRank, coreCoreRank, h3]⟩
      by_cases h4 : r ≤ k
      · refine ⟨.inl (.gad ⟨3, by decide⟩ ⟨r - 2, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
      by_cases h5 : r ≤ 2 * k
      · refine ⟨.inl (.gad ⟨3, by decide⟩ ⟨r - 3, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
      · refine ⟨.inl (.gad ⟨3, by decide⟩ ⟨r - 4, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; split_ifs <;> omega
    | 4, _ =>
      simp only [capRank, coreCoreRank] at hr2
      by_cases h1 : r = 1
      · exact ⟨.inl (.core ⟨1, by decide⟩), rfl, by simp [capRank, coreCoreRank, h1]⟩
      by_cases h2 : r = 2
      · exact ⟨.inl (.core ⟨3, by decide⟩), rfl, by simp [capRank, coreCoreRank, h2]⟩
      · refine ⟨.inl (.gad ⟨4, by decide⟩ ⟨r - 3, by simp [numGad]; omega⟩ .root), rfl, ?_⟩
        simp only [capRank, ↓reduceIte, coreGadRank]; omega
  · cases u with
    | root =>
      simp only [capRank, and_self, ↓reduceIte] at hr2
      by_cases h1 : r ≤ k - 1
      · refine ⟨.inl (.gad i c (.x ⟨r - 1, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [capRank, and_self, ↓reduceIte]; omega
      · by_cases h2 : r ≤ 2 * k - 2
        · refine ⟨.inl (.gad i c (.y ⟨r - k, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [capRank, and_self, ↓reduceIte]; omega
        · refine ⟨.inl (.core i), rfl, ?_⟩
          simp only [capRank, ↓reduceIte]; omega
    | x a =>
      simp only [capRank, and_self, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · exact ⟨.inl (.gad i c .root), ⟨rfl, rfl, trivial⟩, by simp [capRank, h1]⟩
      · by_cases h2 : r ≤ k
        · refine ⟨.inl (.gad i c (.y ⟨r - 2, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [capRank, and_self, ↓reduceIte]; omega
        · refine ⟨.inl (.gad i c .yLast), ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [capRank, and_self, ↓reduceIte]; omega
    | y b =>
      simp only [capRank, and_self, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · exact ⟨.inl (.gad i c .yLast), ⟨rfl, rfl, trivial⟩, by simp [capRank, h1]⟩
      · by_cases h2 : r ≤ b.val + 1
        · let b' : Fin (k - 1) := ⟨r - 2, by have := b.isLt; omega⟩
          have hne : b ≠ b' := fun h ↦ by have := congrArg Fin.val h; simp [b'] at this; omega
          refine ⟨.inl (.gad i c (.y b')), ⟨rfl, rfl, hne⟩, ?_⟩
          simp only [capRank, and_self, ↓reduceIte, hne.symm]
          have hlt : b'.val < b.val := by simp [b']; omega
          simp only [hlt, ↓reduceIte]; simp [b']; omega
        · by_cases h3 : r ≤ k - 1
          · let b' : Fin (k - 1) := ⟨r - 1, by omega⟩
            have hne : b ≠ b' := fun h ↦ by have := congrArg Fin.val h; simp [b'] at this; omega
            refine ⟨.inl (.gad i c (.y b')), ⟨rfl, rfl, hne⟩, ?_⟩
            simp only [capRank, and_self, ↓reduceIte, hne.symm]
            have hnotlt : ¬ (b'.val < b.val) := by simp [b']; omega
            simp only [hnotlt, ↓reduceIte]; simp [b']; omega
          · by_cases h4 : r = k
            · refine ⟨.inl (.gad i c .root), ⟨rfl, rfl, trivial⟩, ?_⟩
              simp only [capRank, and_self, ↓reduceIte, h4]
            · refine ⟨.inl (.gad i c (.x ⟨r - k - 1, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
              simp only [capRank, and_self, ↓reduceIte]; omega
    | yLast =>
      simp only [capRank, and_self, ↓reduceIte] at hr2
      by_cases h1 : r ≤ k - 1
      · refine ⟨.inl (.gad i c (.y ⟨r - 1, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [capRank, and_self, ↓reduceIte]; omega
      · by_cases h2 : r ≤ 2 * k - 2
        · refine ⟨.inl (.gad i c (.x ⟨r - k, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [capRank, and_self, ↓reduceIte]; omega
        · have hcond : withLeaf = true ∧ i.val = 0 ∧ c.val = 0 := by
            by_contra hnc; rw [if_neg hnc] at hr2; omega
          cases withLeaf
          · exact absurd hcond.1 (by decide)
          · refine ⟨.inr ⟨0, by decide⟩, hcond, ?_⟩
            rw [if_pos hcond] at hr2
            simp only [capRank, hcond.2.1, hcond.2.2, and_self, ↓reduceIte]; omega
  · simp only [capRank, ↓reduceIte] at hr2
    cases withLeaf
    · exact l.elim0
    · refine ⟨.inl (.gad ⟨0, by decide⟩ ⟨0, by simp [numGad]; omega⟩ .yLast), ⟨rfl, rfl, rfl⟩, ?_⟩
      simp only [capRank, and_self, ↓reduceIte]; omega

/-- The `k`-trap strict preference profile on `capGraph k withLeaf` (`k ≥ 2`). -/
def capProfile (k : ℕ) (hk : 2 ≤ k) (withLeaf : Bool) : GraphProfile (capGraph k withLeaf) :=
  GraphProfile.ofSurj (capRank k withLeaf)
    (capRank_self_pos hk withLeaf)
    (fun _ _ h ↦ capRank_pos_of_adj hk withLeaf h)
    (fun _ _ h ↦ capRank_lt_self_of_adj hk withLeaf h)
    (fun u v₁ v₂ h₁ h₂ heq ↦ capRank_inj hk withLeaf u v₁ v₂ h₁ h₂ heq)
    (fun u _ hr1 hr2 ↦ capRank_surj hk withLeaf u hr1 hr2)

theorem degree_capGraph_eq {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool) (v : CapV k withLeaf) :
    (capGraph k withLeaf).degree v + 1 = capRank k withLeaf v v :=
  (capProfile k hk withLeaf).rank_self v |>.symm

theorem degree_core {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool) (i : Fin 5) :
    (capGraph k withLeaf).degree (.inl (.core i)) =
      match i.val with
      | 0 => 2 * k
      | 1 => 3 * k
      | 2 => 2 * k
      | 3 => 3 * k
      | 4 => k + 1
      | _ => 0 := by
  have h := degree_capGraph_eq hk withLeaf (.inl (.core i))
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only [capRank, coreCoreRank] at h ⊢; omega

theorem degree_nonCore_lt {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool) {v : CapV k withLeaf}
    (hv : ∀ i : Fin 5, v ≠ .inl (.core i)) :
    (capGraph k withLeaf).degree v < 2 * k := by
  have h := degree_capGraph_eq hk withLeaf v
  rcases v with (i | ⟨i, c, u⟩) | l
  · exact absurd rfl (hv i)
  · cases u
    · simp only [capRank, and_self, ↓reduceIte] at h; omega
    · simp only [capRank, and_self, ↓reduceIte] at h; omega
    · simp only [capRank, and_self, ↓reduceIte] at h; omega
    · simp only [capRank, and_self, ↓reduceIte] at h
      by_cases hc : withLeaf = true ∧ i.val = 0 ∧ c.val = 0
      · rw [if_pos hc] at h; omega
      · rw [if_neg hc] at h; omega
  · simp only [capRank, ↓reduceIte] at h; omega

theorem degree_le_three_mul {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool) (v : CapV k withLeaf) :
    (capGraph k withLeaf).degree v ≤ 3 * k := by
  rcases v with (i | ⟨i, c, u⟩) | l
  · have hd := degree_core hk withLeaf i
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp only at hd; omega
  · have := degree_nonCore_lt hk withLeaf (v := .inl (.gad i c u)) (by intro j h; cases h)
    omega
  · have := degree_nonCore_lt hk withLeaf (v := .inr l) (by intro j h; cases h)
    omega

theorem highDeg_iff {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool) (v : CapV k withLeaf) :
    2 * k ≤ (capGraph k withLeaf).degree v ↔
      v = .inl (.core ⟨0, by decide⟩) ∨ v = .inl (.core ⟨1, by decide⟩) ∨
      v = .inl (.core ⟨2, by decide⟩) ∨ v = .inl (.core ⟨3, by decide⟩) := by
  constructor
  · intro hv
    rcases v with (⟨i, hi⟩ | ⟨i, c, u⟩) | l
    · have hd := degree_core hk withLeaf ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
      | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
      | 4, _ => simp only at hd; omega
    · have := degree_nonCore_lt hk withLeaf (v := .inl (.gad i c u)) (by intro j h; cases h)
      omega
    · have := degree_nonCore_lt hk withLeaf (v := .inr l) (by intro j h; cases h)
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · have hd := degree_core hk withLeaf ⟨0, by decide⟩; simp only at hd; omega
    · have hd := degree_core hk withLeaf ⟨1, by decide⟩; simp only at hd; omega
    · have hd := degree_core hk withLeaf ⟨2, by decide⟩; simp only at hd; omega
    · have hd := degree_core hk withLeaf ⟨3, by decide⟩; simp only at hd; omega
theorem card_highDeg {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool) :
    (Finset.univ.filter fun v : CapV k withLeaf ↦ 2 * k ≤ (capGraph k withLeaf).degree v).card = 4 := by
  have heq : (Finset.univ.filter fun v : CapV k withLeaf ↦ 2 * k ≤ (capGraph k withLeaf).degree v) =
      ({.inl (.core ⟨0, by decide⟩), .inl (.core ⟨1, by decide⟩),
        .inl (.core ⟨2, by decide⟩), .inl (.core ⟨3, by decide⟩)} : Finset (CapV k withLeaf)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, highDeg_iff hk withLeaf]
  rw [heq]
  have hne : ∀ a b : Fin 5, a ≠ b →
      (Sum.inl (CapCoreV.core a) : CapV k withLeaf) ≠ Sum.inl (CapCoreV.core b) := by
    intro a b hab h; exact hab (CapCoreV.core.inj (Sum.inl.inj h))
  rw [Finset.card_insert_of_notMem (by simp [hne]),
      Finset.card_insert_of_notMem (by simp [hne]),
      Finset.card_insert_of_notMem (by simp [hne]),
      Finset.card_singleton]

/-- Connectivity of `capGraph k withLeaf` (`k ≥ 2`). -/
theorem connected_capGraph {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool) :
    (capGraph k withLeaf).Connected := by
  let G := capGraph k withLeaf
  let c0 : CapV k withLeaf := .inl (.core ⟨0, by decide⟩)
  have hreach_core : ∀ i : Fin 5, G.Reachable c0 (.inl (.core i)) := by
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact SimpleGraph.Reachable.refl c0
    | 2, _ => exact SimpleGraph.Adj.reachable (show G.Adj c0 (.inl (.core ⟨2, by decide⟩)) from rfl)
    | 3, _ => exact SimpleGraph.Adj.reachable (show G.Adj c0 (.inl (.core ⟨3, by decide⟩)) from rfl)
    | 1, _ =>
      exact (SimpleGraph.Adj.reachable (show G.Adj c0 (.inl (.core ⟨2, by decide⟩)) from rfl)).trans
        (SimpleGraph.Adj.reachable (show G.Adj (.inl (.core ⟨2, by decide⟩)) (.inl (.core ⟨1, by decide⟩)) from rfl))
    | 4, _ =>
      exact (SimpleGraph.Adj.reachable (show G.Adj c0 (.inl (.core ⟨3, by decide⟩)) from rfl)).trans
        (SimpleGraph.Adj.reachable (show G.Adj (.inl (.core ⟨3, by decide⟩)) (.inl (.core ⟨4, by decide⟩)) from rfl))
  have hreach_gad : ∀ (i : Fin 5) (c : Fin (numGad k i)) (u : GadgetV k),
      G.Reachable c0 (.inl (.gad i c u)) := by
    intro i c u
    have hroot : G.Reachable c0 (.inl (.gad i c .root)) :=
      (hreach_core i).trans (SimpleGraph.Adj.reachable (show G.Adj (.inl (.core i)) (.inl (.gad i c .root)) from rfl))
    cases u with
    | root => exact hroot
    | x a => exact hroot.trans (SimpleGraph.Adj.reachable ⟨rfl, rfl, trivial⟩)
    | y b => exact hroot.trans (SimpleGraph.Adj.reachable ⟨rfl, rfl, trivial⟩)
    | yLast =>
      have hx : G.Reachable c0 (.inl (.gad i c (.x ⟨0, by omega⟩))) :=
        hroot.trans (SimpleGraph.Adj.reachable ⟨rfl, rfl, trivial⟩)
      exact hx.trans (SimpleGraph.Adj.reachable ⟨rfl, rfl, trivial⟩)
  have hreach_all : ∀ v : CapV k withLeaf, G.Reachable c0 v := by
    intro v
    rcases v with (i | ⟨i, c, u⟩) | l
    · exact hreach_core i
    · exact hreach_gad i c u
    · have hwl : withLeaf = true := by
        by_cases hw : withLeaf = true
        · exact hw
        · exfalso; have hl := l.isLt; simp [hw] at hl
      exact (hreach_gad ⟨0, by decide⟩ ⟨0, by simp [numGad]; omega⟩ .yLast).trans
        (SimpleGraph.Adj.reachable ⟨hwl, rfl, rfl⟩)
  haveI : Nonempty (CapV k withLeaf) := ⟨c0⟩
  exact ⟨fun u v ↦ (hreach_all u).symm.trans (hreach_all v)⟩

/-- In any `k`-stable matching on `capGraph k withLeaf`, no gadget `root` can match its `core i`. -/
private theorem gadget_root_ne_core {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool)
    {μ : Matching (CapV k withLeaf)}
    (hμ : IsKStable (capGraph k withLeaf) (capRank k withLeaf) k μ)
    (i : Fin 5) (c : Fin (numGad k i)) :
    μ.val (.inl (.gad i c .root)) ≠ .inl (.core i) := by
  intro hroot
  let G := capGraph k withLeaf
  let rk := capRank k withLeaf
  let rt : CapV k withLeaf := .inl (.gad i c .root)
  let xv : Fin (k - 1) → CapV k withLeaf := fun a ↦ .inl (.gad i c (.x a))
  let yv : Fin (k - 1) → CapV k withLeaf := fun b ↦ .inl (.gad i c (.y b))
  let yL : CapV k withLeaf := .inl (.gad i c .yLast)
  have hx_to_y : ∀ a : Fin (k - 1), ∃ b : Fin (k - 1), μ.val (xv a) = yv b := by
    intro a
    have hadj : G.Adj rt (xv a) := ⟨rfl, rfl, trivial⟩
    have hne : μ.val rt ≠ xv a := by rw [hroot]; intro h; cases h
    have hrk_rt : rk rt (xv a) + k ≤ rk rt (μ.val rt) := by
      rw [hroot]
      have ha := a.isLt
      simp only [rk, rt, xv, capRank, and_self, ↓reduceIte]
      omega
    have hnot_x : ¬ (rk (xv a) rt + k ≤ rk (xv a) (μ.val (xv a))) := fun hx_gain ↦
      hμ.2 rt (xv a) ⟨hadj, hne, hrk_rt, hx_gain⟩
    have hrx_lt : rk (xv a) (μ.val (xv a)) < k + 1 := by
      have h1 : rk (xv a) rt = 1 := by simp [rk, xv, rt, capRank]
      omega
    rcases hμ.1 (xv a) with hfix | hadjx
    · rw [hfix] at hrx_lt
      simp only [rk, xv, capRank, and_self, ↓reduceIte] at hrx_lt
      omega
    · rcases hmx : μ.val (xv a) with (j | ⟨j, d, w⟩) | r
      · rw [hmx] at hadjx; cases hadjx
      · rw [hmx] at hadjx hrx_lt
        rcases hadjx with ⟨rfl, hd, hgad⟩
        have hcd : c = d := Fin.ext hd
        subst hcd
        cases w with
        | root =>
          exfalso
          have hback := congrArg μ.val hmx
          rw [μ.prop (xv a), hroot] at hback
          cases hback
        | x a' => cases hgad
        | y b => exact ⟨b, rfl⟩
        | yLast =>
          simp only [rk, xv, capRank, and_self, ↓reduceIte] at hrx_lt
          omega
      · rw [hmx] at hadjx; cases hadjx
  choose f hf using hx_to_y
  have hfinj : Function.Injective f := by
    intro a₁ a₂ heq
    have h1 : μ.val (xv a₁) = μ.val (xv a₂) := by rw [hf a₁, hf a₂, heq]
    have h2 := congrArg μ.val h1
    rw [μ.prop (xv a₁), μ.prop (xv a₂)] at h2
    have h3 : GadgetV.x a₁ = GadgetV.x a₂ := by
      cases h2; rfl
    exact GadgetV.x.inj h3
  have hfsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩ |>.2
  have hy_match : ∀ b : Fin (k - 1), ∃ a : Fin (k - 1), μ.val (yv b) = xv a := by
    intro b
    obtain ⟨a, ha⟩ := hfsurj b
    refine ⟨a, ?_⟩
    have h1 := congrArg μ.val (hf a)
    rw [μ.prop (xv a), ha] at h1
    exact h1.symm
  let b₀ : Fin (k - 1) := ⟨0, by omega⟩
  have hadj_y : G.Adj (yv b₀) yL := ⟨rfl, rfl, trivial⟩
  obtain ⟨a₀, ha₀⟩ := hy_match b₀
  have hne_y : μ.val (yv b₀) ≠ yL := by
    rw [ha₀]; intro h; simp only [xv, yL] at h; cases h
  have hrk_y : rk (yv b₀) yL + k ≤ rk (yv b₀) (μ.val (yv b₀)) := by
    rw [ha₀]
    simp only [rk, yv, yL, xv, capRank, and_self, ↓reduceIte]
    omega
  have hrk_yL : rk yL (yv b₀) + k ≤ rk yL (μ.val yL) := by
    have h1 : rk yL (yv b₀) = 1 := by simp [rk, yL, yv, b₀, capRank]
    rw [h1]
    rcases hμ.1 yL with hfix | hadjyL
    · rw [hfix]
      simp only [rk, yL, capRank, and_self, ↓reduceIte]
      split_ifs <;> omega
    · rcases hmyL : μ.val yL with (j | ⟨j, d, w⟩) | r
      · rw [hmyL] at hadjyL; cases hadjyL
      · rw [hmyL] at hadjyL
        rcases hadjyL with ⟨rfl, hd, hgad⟩
        have hcd : c = d := Fin.ext hd
        subst hcd
        cases w with
        | root => cases hgad
        | x a =>
          have hcontra := congrArg μ.val hmyL
          rw [μ.prop yL, hf a] at hcontra
          simp only [yv, yL] at hcontra; cases hcontra
        | y b =>
          obtain ⟨a, ha⟩ := hy_match b
          have hcontra := congrArg μ.val hmyL
          rw [μ.prop yL, ha] at hcontra
          simp only [xv, yL] at hcontra; cases hcontra
        | yLast => cases hgad
      · rw [hmyL] at hadjyL
        have hadj' : withLeaf = true ∧ i.val = 0 ∧ c.val = 0 := hadjyL
        simp only [rk, yL, capRank, if_pos hadj']
        omega
  exact hμ.2 (yv b₀) yL ⟨hadj_y, hne_y, hrk_y, hrk_yL⟩

/-- **No `k`-stable matching exists for `capProfile k hk withLeaf` on `capGraph k withLeaf`.** -/
theorem no_stable {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool)
    (μ : Matching (CapV k withLeaf)) :
    ¬ IsKStable (capGraph k withLeaf) (capRank k withLeaf) k μ := by
  intro hμ
  let rk := capRank k withLeaf
  let C : Fin 5 → CapV k withLeaf := fun i ↦ .inl (.core i)
  have hCne : ∀ a b : Fin 5, a ≠ b → C a ≠ C b := fun a b hab h ↦
    hab (CapCoreV.core.inj (Sum.inl.inj h))
  let c0 := C ⟨0, by decide⟩
  let c1 := C ⟨1, by decide⟩
  let c2 := C ⟨2, by decide⟩
  let c3 := C ⟨3, by decide⟩
  let c4 := C ⟨4, by decide⟩
  have hcore : ∀ i : Fin 5, μ.val (C i) = C i ∨ ∃ j : Fin 5, houseAdj i j = true ∧ μ.val (C i) = C j := by
    intro i
    rcases hμ.1 (C i) with hfix | hadj
    · exact Or.inl hfix
    · rcases hmi : μ.val (C i) with (j | ⟨j, d, u⟩) | r
      · rw [hmi] at hadj; exact Or.inr ⟨j, hadj, rfl⟩
      · rw [hmi] at hadj
        cases u <;> simp only [capGraph, capAdj] at hadj
        have hij : i = j := hadj
        subst hij
        exfalso
        have hback := congrArg μ.val hmi
        rw [μ.prop (C i)] at hback
        exact gadget_root_ne_core hk withLeaf hμ i d hback.symm
      · rw [hmi] at hadj; cases hadj
  have hnb : ∀ i j : Fin 5, houseAdj i j = true → μ.val (C i) ≠ C j →
      rk (C i) (C j) + k ≤ rk (C i) (μ.val (C i)) →
      rk (C j) (C i) + k ≤ rk (C j) (μ.val (C j)) → False :=
    fun i j hadj hne hri hrj ↦ hμ.2 (C i) (C j) ⟨hadj, hne, hri, hrj⟩
  have hc4_cases : μ.val c4 = c4 ∨ μ.val c4 = c1 ∨ μ.val c4 = c3 := by
    rcases hcore ⟨4, by decide⟩ with hfix | ⟨⟨j, hj⟩, hadj, heq⟩
    · exact Or.inl hfix
    · match j, hj with
      | 1, _ => exact Or.inr (Or.inl heq)
      | 3, _ => exact Or.inr (Or.inr heq)
      | 0, _ | 2, _ | 4, _ => simp [houseAdj] at hadj
  have hc1_cases : μ.val c1 = c1 ∨ μ.val c1 = c2 ∨ μ.val c1 = c3 ∨ μ.val c1 = c4 := by
    rcases hcore ⟨1, by decide⟩ with hfix | ⟨⟨j, hj⟩, hadj, heq⟩
    · exact Or.inl hfix
    · match j, hj with
      | 2, _ => exact Or.inr (Or.inl heq)
      | 3, _ => exact Or.inr (Or.inr (Or.inl heq))
      | 4, _ => exact Or.inr (Or.inr (Or.inr heq))
      | 0, _ | 1, _ => simp [houseAdj] at hadj
  have hc0_cases : μ.val c0 = c0 ∨ μ.val c0 = c2 ∨ μ.val c0 = c3 := by
    rcases hcore ⟨0, by decide⟩ with hfix | ⟨⟨j, hj⟩, hadj, heq⟩
    · exact Or.inl hfix
    · match j, hj with
      | 2, _ => exact Or.inr (Or.inl heq)
      | 3, _ => exact Or.inr (Or.inr heq)
      | 0, _ | 1, _ | 4, _ => simp [houseAdj] at hadj
  have hc2_cases : μ.val c2 = c2 ∨ μ.val c2 = c0 ∨ μ.val c2 = c1 := by
    rcases hcore ⟨2, by decide⟩ with hfix | ⟨⟨j, hj⟩, hadj, heq⟩
    · exact Or.inl hfix
    · match j, hj with
      | 0, _ => exact Or.inr (Or.inl heq)
      | 1, _ => exact Or.inr (Or.inr heq)
      | 2, _ | 3, _ | 4, _ => simp [houseAdj] at hadj
  have hsym : ∀ {x y : CapV k withLeaf}, μ.val x = y → μ.val y = x := fun h ↦ by
    have := congrArg μ.val h; rw [μ.prop] at this; exact this.symm
  rcases hc4_cases with h4 | h4 | h4
  · -- Case 1: `c4` is single.
    rcases hc1_cases with h1 | h1 | h1 | h1
    · exact hnb ⟨1, by decide⟩ ⟨4, by decide⟩ rfl (by rw [h1]; exact hCne _ _ (by decide))
        (by rw [h1]; simp [rk, C, c1, capRank, coreCoreRank]; omega)
        (by rw [h4]; simp [rk, C, c4, capRank, coreCoreRank]; omega)
    · exact hnb ⟨1, by decide⟩ ⟨4, by decide⟩ rfl (by rw [h1]; exact hCne _ _ (by decide))
        (by rw [h1]; simp [rk, C, c2, capRank, coreCoreRank]; omega)
        (by rw [h4]; simp [rk, C, c4, capRank, coreCoreRank]; omega)
    · have h3 : μ.val c3 = c1 := hsym h1
      exact hnb ⟨3, by decide⟩ ⟨4, by decide⟩ rfl (by rw [h3]; exact hCne _ _ (by decide))
        (by rw [h3]; simp [rk, C, c1, capRank, coreCoreRank]; omega)
        (by rw [h4]; simp [rk, C, c4, capRank, coreCoreRank]; omega)
    · have := hsym h1; rw [h4] at this; exact absurd this (hCne _ _ (by decide))
  · -- Case 2: `μ(c4) = c1`, hence `μ(c1) = c4`.
    have h1 : μ.val c1 = c4 := hsym h4
    rcases hc0_cases with h0 | h0 | h0
    · rcases hc2_cases with h2 | h2 | h2
      · exact hnb ⟨0, by decide⟩ ⟨2, by decide⟩ rfl (by rw [h0]; exact hCne _ _ (by decide))
          (by rw [h0]; simp [rk, C, c0, capRank, coreCoreRank]; omega)
          (by rw [h2]; simp [rk, C, c2, capRank, coreCoreRank]; omega)
      · have := hsym h2; rw [h0] at this; exact absurd this (hCne _ _ (by decide))
      · have := hsym h2; rw [h1] at this; exact absurd this (hCne _ _ (by decide))
    · have h3 : μ.val c3 = c3 := by
        rcases hcore ⟨3, by decide⟩ with hfix | ⟨⟨j, hj⟩, hadj, heq⟩
        · exact hfix
        · match j, hj with
          | 0, _ => have := hsym heq; rw [h0] at this; exact absurd this (hCne _ _ (by decide))
          | 1, _ => have := hsym heq; rw [h1] at this; exact absurd this (hCne _ _ (by decide))
          | 4, _ => have := hsym heq; rw [h4] at this; exact absurd this (hCne _ _ (by decide))
          | 2, _ | 3, _ => simp [houseAdj] at hadj
      exact hnb ⟨1, by decide⟩ ⟨3, by decide⟩ rfl (by rw [h1]; exact hCne _ _ (by decide))
        (by rw [h1]; simp [rk, C, c4, capRank, coreCoreRank]; omega)
        (by rw [h3]; simp [rk, C, c3, capRank, coreCoreRank]; omega)
    · have h2 : μ.val c2 = c2 := by
        rcases hc2_cases with h2 | h2 | h2
        · exact h2
        · have := hsym h2; rw [h0] at this; exact absurd this (hCne _ _ (by decide))
        · have := hsym h2; rw [h1] at this; exact absurd this (hCne _ _ (by decide))
      exact hnb ⟨0, by decide⟩ ⟨2, by decide⟩ rfl (by rw [h0]; exact hCne _ _ (by decide))
        (by rw [h0]; simp [rk, C, c3, capRank, coreCoreRank]; omega)
        (by rw [h2]; simp [rk, C, c2, capRank, coreCoreRank]; omega)
  · -- Case 3: `μ(c4) = c3`, hence `μ(c3) = c4`.
    have h3 : μ.val c3 = c4 := hsym h4
    rcases hc2_cases with h2 | h2 | h2
    · have h0 : μ.val c0 = c0 := by
        rcases hc0_cases with h0 | h0 | h0
        · exact h0
        · have := hsym h0; rw [h2] at this; exact absurd this (hCne _ _ (by decide))
        · have := hsym h0; rw [h3] at this; exact absurd this (hCne _ _ (by decide))
      exact hnb ⟨0, by decide⟩ ⟨3, by decide⟩ rfl (by rw [h0]; exact hCne _ _ (by decide))
        (by rw [h0]; simp [rk, C, c0, capRank, coreCoreRank]; omega)
        (by rw [h3]; simp [rk, C, c4, capRank, coreCoreRank]; omega)
    · have h1 : μ.val c1 = c1 := by
        rcases hc1_cases with h1 | h1 | h1 | h1
        · exact h1
        · have := hsym h1; rw [h2] at this; exact absurd this (hCne _ _ (by decide))
        · have := hsym h1; rw [h3] at this; exact absurd this (hCne _ _ (by decide))
        · have := hsym h1; rw [h4] at this; exact absurd this (hCne _ _ (by decide))
      exact hnb ⟨1, by decide⟩ ⟨2, by decide⟩ rfl (by rw [h1]; exact hCne _ _ (by decide))
        (by rw [h1]; simp [rk, C, c1, capRank, coreCoreRank]; omega)
        (by rw [h2]; simp [rk, C, c0, capRank, coreCoreRank]; omega)
    · have h0 : μ.val c0 = c0 := by
        rcases hc0_cases with h0 | h0 | h0
        · exact h0
        · have := hsym h0; rw [h2] at this; exact absurd this (hCne _ _ (by decide))
        · have := hsym h0; rw [h3] at this; exact absurd this (hCne _ _ (by decide))
      exact hnb ⟨0, by decide⟩ ⟨3, by decide⟩ rfl (by rw [h0]; exact hCne _ _ (by decide))
        (by rw [h0]; simp [rk, C, c0, capRank, coreCoreRank]; omega)
        (by rw [h3]; simp [rk, C, c4, capRank, coreCoreRank]; omega)

/-- Exact stability threshold `graphThreshold (capGraph k withLeaf) = k + 1` (`k ≥ 2`).
Upper bound follows immediately from Theorem 8 (`TwoHighDeg.lean`) since only `core 1` and
`core 3` have degree `≥ 2(k + 1)`. -/
theorem graphThreshold_capGraph {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool) :
    graphThreshold (capGraph k withLeaf) = k + 1 := by
  apply le_antisymm
  · let S : Finset (CapV k withLeaf) :=
      {.inl (.core ⟨1, by decide⟩), .inl (.core ⟨3, by decide⟩)}
    have hScard : S.card ≤ 2 := Finset.card_le_two
    refine graphThreshold_le_of_two_high_degree (by omega) S hScard fun v hv ↦ ?_
    rcases v with (⟨i, hi⟩ | ⟨i, c, u⟩) | l
    · have hd := degree_core hk withLeaf ⟨i, hi⟩
      match i, hi with
      | 0, _ | 2, _ | 4, _ => simp only at hd; omega
      | 1, _ => exact absurd (by simp [S]) hv
      | 3, _ => exact absurd (by simp [S]) hv
    · have := degree_nonCore_lt hk withLeaf (v := .inl (.gad i c u)) (by intro j h; cases h)
      omega
    · have := degree_nonCore_lt hk withLeaf (v := .inr l) (by intro j h; cases h)
      omega
  · by_contra hlt
    obtain ⟨_, hbound⟩ := graphThreshold_spec (capGraph k withLeaf)
    obtain ⟨μ, hμ⟩ := hbound.of_le (k' := k) (by omega) (capProfile k hk withLeaf)
    exact no_stable hk withLeaf μ hμ

/-- Proper `2`-coloring of the high-degree set `H = {core 0, core 1, core 2, core 3}`:
`{core 0, core 1} ↦ false` and `{core 2, core 3} ↦ true`. -/
def capHighColor {k : ℕ} {withLeaf : Bool} : CapV k withLeaf → Bool
  | .inl (.core ⟨0, _⟩) => false
  | .inl (.core ⟨1, _⟩) => false
  | .inl (.core ⟨2, _⟩) => true
  | .inl (.core ⟨3, _⟩) => true
  | _ => false

theorem capHighColor_bipartite {k : ℕ} (hk : 2 ≤ k) (withLeaf : Bool) :
    ∀ u v : CapV k withLeaf, (capGraph k withLeaf).Adj u v →
      2 * k ≤ (capGraph k withLeaf).degree u →
      2 * k ≤ (capGraph k withLeaf).degree v →
      capHighColor u ≠ capHighColor v := by
  intro u v hadj hu hv
  rw [highDeg_iff hk withLeaf] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals first | (simp [capGraph, capAdj, houseAdj] at hadj; done) | (simp [capHighColor])

end HighDegCapSharp

/-- **Theorem 35(1) (Sharpness of the one-sided degree cap in Theorem 27 for all `k ≥ 2`):**
For every `k ≥ 2`, there exists a connected finite simple graph `G` with `Δ(G) ≤ 3 * k`,
high-degree set `H = {v : 2 * k ≤ G.degree v}` of size `4` inducing a bipartite graph (`C_4`),
and exact stability threshold `graphThreshold G = k + 1`. Thus the one-sided degree cap `hcap`
in Theorem 27 (`graphThreshold_le_of_highDeg_bipartite_asym`) cannot be dropped for any `k ≥ 2`. -/
theorem exists_connected_bipartite_highDeg_graphThreshold_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ 3 * k) ∧
      (Finset.univ.filter fun v ↦ 2 * k ≤ G.degree v).card = 4 ∧
      (∃ col : α → Bool,
        ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → col u ≠ col v) ∧
      graphThreshold G = k + 1 :=
  ⟨HighDegCapSharp.CapV k false, inferInstance, HighDegCapSharp.capGraph k false, inferInstance,
    HighDegCapSharp.connected_capGraph hk false,
    HighDegCapSharp.degree_le_three_mul hk false,
    HighDegCapSharp.card_highDeg hk false,
    ⟨HighDegCapSharp.capHighColor, HighDegCapSharp.capHighColor_bipartite hk false⟩,
    HighDegCapSharp.graphThreshold_capGraph hk false⟩

/-- **Theorem 35(2) (Even-order sharpness of the one-sided degree cap in Theorem 27, `k ≥ 2`):**
For every `k ≥ 2`, there exists a connected **even-order** finite simple graph `G` with
`Δ(G) ≤ 3 * k`, high-degree set `H = {v : 2 * k ≤ G.degree v}` of size `4` inducing a bipartite
graph (`C_4`), and exact stability threshold `graphThreshold G = k + 1`. -/
theorem exists_connected_even_bipartite_highDeg_graphThreshold_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      2 ∣ Fintype.card α ∧
      G.Connected ∧
      (∀ v, G.degree v ≤ 3 * k) ∧
      (Finset.univ.filter fun v ↦ 2 * k ≤ G.degree v).card = 4 ∧
      (∃ col : α → Bool,
        ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → col u ≠ col v) ∧
      graphThreshold G = k + 1 :=
  ⟨HighDegCapSharp.CapV k true, inferInstance, HighDegCapSharp.capGraph k true, inferInstance,
    HighDegCapSharp.card_capV_true_even hk,
    HighDegCapSharp.connected_capGraph hk true,
    HighDegCapSharp.degree_le_three_mul hk true,
    HighDegCapSharp.card_highDeg hk true,
    ⟨HighDegCapSharp.capHighColor, HighDegCapSharp.capHighColor_bipartite hk true⟩,
    HighDegCapSharp.graphThreshold_capGraph hk true⟩

end Roommates
