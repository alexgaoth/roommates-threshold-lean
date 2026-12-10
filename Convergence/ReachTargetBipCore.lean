import Convergence.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Bipartite `k`-Stability Target Reachability: Pad-Chain Core-to-Lift Framework

Defines the bipartite core structure `BipCore`, the `(4k - 3)`-copy lifted vertex set
`BipLiftV C k`, the lifted graph `liftGraph C k` and preference profile `liftProfile C k`,
and the core-to-lift matching map `mkCoreMatching`. Generalizes the pad-chain lifting pattern
of `Convergence.ShortestPathExpBipCore` to arbitrary bipartite cores with `|H|, |L| ≤ 2`,
proving bipartiteness (`liftGraph_bipartite`), maximum degree at most `2k + 1`
(`liftGraph_degree_le`), reachability equivalence (`kReachable_mkCoreMatching_iff`), and
stability equivalence (`isKStable_mkCoreMatching_iff`) for every `k ≥ 2`.
-/

namespace Roommates.Convergence.ReachTargetBip

open Roommates
open Roommates.Convergence

/-- A finite bipartite oriented core graph with `|H u| ≤ 2` and `|L u| ≤ 2` at every vertex. -/
structure BipCore (C : Type*) [Fintype C] [DecidableEq C] where
  side : C → Bool
  H : C → List C
  L : C → List C
  mem_L_iff_H : ∀ u v, v ∈ L u ↔ u ∈ H v
  L_side_ne : ∀ u v, v ∈ L u → side u ≠ side v
  H_nodup : ∀ u, (H u).Nodup
  L_nodup : ∀ u, (L u).Nodup
  H_disj_L : ∀ u v, v ∈ H u → v ∉ L u
  H_len_le : ∀ u, (H u).length ≤ 2
  L_len_le : ∀ u, (L u).length ≤ 2

/-- Vertex type lifted with bipartite 2-edge pad chains (`|C| * (4 * k - 3)` vertices). -/
abbrev BipLiftV (C : Type*) (k : ℕ) := C ⊕ (C × Fin (k - 1) × Bool × Bool)

theorem card_bipLiftV (C : Type*) [Fintype C] (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (BipLiftV C k) = Fintype.card C * (4 * k - 3) := by
  have hk' : 4 * k - 3 = 1 + (k - 1) * 4 := by omega
  rw [hk']
  simp [BipLiftV, Fintype.card_sum, Fintype.card_prod]
  ring

section PadHelpers

variable {C : Type*}

/-- Ordered list of `pA(c, j, b)` for `j < n`. -/
def padAList (k : ℕ) (c : C) (b : Bool) (n : ℕ) : List (BipLiftV C k) :=
  ((List.finRange (k - 1)).filter (fun j => decide (j.1 < n))).map
    (fun j => Sum.inr (c, j, b, false))

theorem mem_padAList (k : ℕ) (c : C) (b : Bool) (n : ℕ) (x : BipLiftV C k) :
    x ∈ padAList k c b n ↔ ∃ j : Fin (k - 1), j.1 < n ∧ x = Sum.inr (c, j, b, false) := by
  simp [padAList, eq_comm]

theorem padAList_nodup (k : ℕ) (c : C) (b : Bool) (n : ℕ) : (padAList k c b n).Nodup := by
  unfold padAList
  refine ((List.nodup_finRange (k - 1)).filter _).map ?_
  intro j₁ j₂ h; simpa using h

theorem padAList_length (k : ℕ) (c : C) (b : Bool) {n : ℕ} (hn : n ≤ k - 1) :
    (padAList k c b n).length = n := by
  unfold padAList
  rw [List.length_map]
  have hsub : ((List.finRange (k - 1)).filter (fun j : Fin (k - 1) => decide (j.1 < n))).length =
      (Finset.univ.filter (fun j : Fin (k - 1) => j.1 < n)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (k - 1)).filter _)]
    congr 1; ext j; simp
  rw [hsub]
  have hbij : (Finset.univ.filter (fun j : Fin (k - 1) => j.1 < n)).card = (Finset.range n).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj; simp at hj ⊢; exact hj
    · intro a _ b _ h; exact Fin.ext h
    · intro a ha; simp at ha; exact ⟨⟨a, by omega⟩, by simp [ha], rfl⟩
  rw [hbij, Finset.card_range]

end PadHelpers

/-- Computable 0-based index in a list using `DecidableEq` (no `BEq` instances needed). -/
def idxOfDec {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = a then 0 else idxOfDec a xs + 1

theorem idxOfDec_lt_length_of_mem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → idxOfDec a l < l.length
  | [], h => by cases h
  | x :: xs, h => by
      simp only [idxOfDec, List.length_cons]
      split_ifs with hx
      · omega
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact False.elim (hx rfl)
        · have := idxOfDec_lt_length_of_mem hxs; omega

theorem getElem_idxOfDec {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α} (h : a ∈ l), l[idxOfDec a l]'(idxOfDec_lt_length_of_mem h) = a
  | [], h => by cases h
  | x :: xs, h => by
      by_cases hx : x = a
      · subst hx; simp [idxOfDec]
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact False.elim (hx rfl)
        · simp [idxOfDec, hx, getElem_idxOfDec hxs]

theorem idxOfDec_append_of_mem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∈ l₁ → idxOfDec a (l₁ ++ l₂) = idxOfDec a l₁
  | [], _, h => by cases h
  | x :: xs, l₂, h => by
      by_cases hx : x = a
      · subst hx; simp [idxOfDec]
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact False.elim (hx rfl)
        · simp [idxOfDec, hx, idxOfDec_append_of_mem hxs]

theorem idxOfDec_append_of_notMem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∉ l₁ → idxOfDec a (l₁ ++ l₂) = l₁.length + idxOfDec a l₂
  | [], l₂, _ => by simp
  | x :: xs, l₂, h => by
      have hx : x ≠ a := fun he => h (by simp [he])
      have hxs : a ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
      simp [idxOfDec, hx, idxOfDec_append_of_notMem hxs]; omega

theorem idxOfDec_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (a : α) :
    ∀ l : List α, idxOfDec (f a) (l.map f) = idxOfDec a l
  | [] => rfl
  | x :: xs => by
      by_cases hx : x = a
      · subst hx; simp [idxOfDec]
      · have hfx : f x ≠ f a := fun h => hx (hf h)
        simp [idxOfDec, hx, hfx, idxOfDec_map hf a xs]

section Lift

variable {C : Type*} [Fintype C] [DecidableEq C] (G : BipCore C)

theorem H_side_ne {u v : C} (h : v ∈ G.H u) : G.side u ≠ G.side v :=
  (G.L_side_ne v u ((G.mem_L_iff_H v u).2 h)).symm

/-- Bipartition coloring of every lifted vertex in `BipLiftV C k`. -/
def liftSide {k : ℕ} : BipLiftV C k → Bool
  | .inl c => G.side c
  | .inr (c, _, _, false) => !G.side c
  | .inr (c, _, _, true) => G.side c

/-- Gap-0 pad count between `H c` and `L c`: `k - 2` on `2×2` vertices, else `k - 1`. -/
def gap0 (k : ℕ) (c : C) : ℕ :=
  if (G.H c).length = 2 ∧ (G.L c).length = 2 then k - 2 else k - 1

theorem gap0_le (k : ℕ) (c : C) : gap0 G k c ≤ k - 1 := by
  unfold gap0; split_ifs <;> omega

/-- Whether `pA(c, j, b)` appears in `c`'s preference list. -/
def padInList (k : ℕ) (c : C) (j : Fin (k - 1)) (b : Bool) : Bool :=
  if (G.L c).isEmpty then !b else if b then true else decide (j.1 < gap0 G k c)

/-- Strict preference list of every vertex in `BipLiftV C k`. -/
def liftList (k : ℕ) : BipLiftV C k → List (BipLiftV C k)
  | .inl c =>
      if (G.L c).isEmpty then
        (G.H c).map Sum.inl ++ padAList k c false (k - 1)
      else
        (G.H c).map Sum.inl ++ padAList k c false (gap0 G k c) ++
        (G.L c).map Sum.inl ++ padAList k c true (k - 1)
  | .inr (c, j, b, false) =>
      if padInList G k c j b then [Sum.inr (c, j, b, true), Sum.inl c]
      else [Sum.inr (c, j, b, true)]
  | .inr (c, j, b, true) =>
      [Sum.inr (c, j, b, false)]

theorem liftList_nodup (k : ℕ) (v : BipLiftV C k) : (liftList G k v).Nodup := by
  rcases v with c | ⟨c, j, b, f⟩
  · simp only [liftList]
    split_ifs with hL
    · rw [List.nodup_append]
      refine ⟨(G.H_nodup c).map Sum.inl_injective, padAList_nodup k c false (k - 1), ?_⟩
      intro x hx y hy; simp only [List.mem_map, mem_padAList] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; exact Sum.inl_ne_inr
    · simp only [List.nodup_append]
      refine ⟨⟨⟨(G.H_nodup c).map Sum.inl_injective, padAList_nodup k c false _, ?_⟩,
        (G.L_nodup c).map Sum.inl_injective, ?_⟩, padAList_nodup k c true _, ?_⟩
      · intro x hx y hy; simp only [List.mem_map, mem_padAList] at hx hy
        rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; exact Sum.inl_ne_inr
      · intro x hx y hy; simp only [List.mem_append, List.mem_map, mem_padAList] at hx hy
        rcases hy with ⟨d, hd, rfl⟩
        rcases hx with ⟨e, he, rfl⟩ | ⟨_, _, rfl⟩
        · intro hEq; cases hEq; exact G.H_disj_L c d he hd
        · exact Sum.inr_ne_inl
      · intro x hx y hy; simp only [List.mem_append, List.mem_map, mem_padAList] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
  · cases f
    · simp only [liftList]; split_ifs <;> simp
    · simp [liftList]

private theorem mem_liftList_core_padA (k : ℕ) (c d : C) (j : Fin (k - 1)) (b : Bool) :
    Sum.inr (d, j, b, false) ∈ liftList G k (Sum.inl c) ↔
      d = c ∧ padInList G k c j b = true := by
  simp only [liftList, padInList]
  by_cases hL : (G.L c).isEmpty
  · cases b <;> simp [hL, mem_padAList]
  · cases b <;> simp [hL, mem_padAList, and_comm]

private theorem mem_liftList_padA_core (k : ℕ) (c d : C) (j : Fin (k - 1)) (b : Bool) :
    Sum.inl c ∈ liftList G k (Sum.inr (d, j, b, false)) ↔
      c = d ∧ padInList G k d j b = true := by
  simp only [liftList]; split_ifs with hp <;> simp [hp]

theorem liftList_symm (k : ℕ) (u v : BipLiftV C k) :
    v ∈ liftList G k u ↔ u ∈ liftList G k v := by
  rcases u with c | ⟨c, j, b, f⟩ <;> rcases v with d | ⟨d, j', b', f'⟩
  · simp only [liftList]
    by_cases hc : (G.L c).isEmpty <;> by_cases hd : (G.L d).isEmpty
    · simp only [hc, hd, ↓reduceIte, List.mem_append, List.mem_map, Sum.inl.injEq,
        exists_eq_right, mem_padAList, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · intro h; exfalso; have hL := (G.mem_L_iff_H d c).2 h
        rw [List.isEmpty_iff] at hd; rw [hd] at hL; cases hL
      · intro h; exfalso; have hL := (G.mem_L_iff_H c d).2 h
        rw [List.isEmpty_iff] at hc; rw [hc] at hL; cases hL
    · simp only [hc, hd, ↓reduceIte, List.mem_append, List.mem_map, Sum.inl.injEq,
        exists_eq_right, mem_padAList, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · intro h; right; exact (G.mem_L_iff_H d c).2 h
      · rintro (h | h)
        · exfalso; have hL := (G.mem_L_iff_H c d).2 h
          rw [List.isEmpty_iff] at hc; rw [hc] at hL; cases hL
        · exact (G.mem_L_iff_H d c).1 h
    · simp only [hc, hd, ↓reduceIte, List.mem_append, List.mem_map, Sum.inl.injEq,
        exists_eq_right, mem_padAList, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro (h | h)
        · exfalso; have hL := (G.mem_L_iff_H d c).2 h
          rw [List.isEmpty_iff] at hd; rw [hd] at hL; cases hL
        · exact (G.mem_L_iff_H c d).1 h
      · intro h; right; exact (G.mem_L_iff_H c d).2 h
    · simp only [hc, hd, ↓reduceIte, List.mem_append, List.mem_map, Sum.inl.injEq,
        exists_eq_right, mem_padAList, reduceCtorEq, and_false, exists_false, or_false]
      rw [G.mem_L_iff_H d c, G.mem_L_iff_H c d, or_comm]
  · cases f'
    · rw [mem_liftList_core_padA, mem_liftList_padA_core]
      constructor <;> (rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩)
    · simp only [liftList]; split_ifs <;> simp [mem_padAList]
  · cases f
    · rw [mem_liftList_padA_core, mem_liftList_core_padA]
      constructor <;> (rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩)
    · simp only [liftList]; split_ifs <;> simp [mem_padAList]
  · cases f <;> cases f' <;> simp only [liftList] <;> (try split_ifs) <;> simp [eq_comm]

theorem liftList_side_ne (k : ℕ) {u v : BipLiftV C k} (h : v ∈ liftList G k u) :
    liftSide G u ≠ liftSide G v := by
  rcases u with c | ⟨c, j, b, f⟩
  · simp only [liftList] at h
    split_ifs at h <;> simp only [List.mem_append, List.mem_map, mem_padAList] at h
    · rcases h with ⟨d, hd, rfl⟩ | ⟨_, _, rfl⟩
      · exact H_side_ne G hd
      · simp [liftSide]
    · rcases h with ((⟨d, hd, rfl⟩ | ⟨_, _, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨_, _, rfl⟩
      · exact H_side_ne G hd
      · simp [liftSide]
      · exact G.L_side_ne c d hd
      · simp [liftSide]
  · cases f
    · simp only [liftList] at h; split_ifs at h <;> simp at h <;>
        rcases h with rfl | rfl <;> simp [liftSide]
    · simp only [liftList, List.mem_singleton] at h; subst h; simp [liftSide]

theorem liftList_length_le {k : ℕ} (hk : 2 ≤ k) (v : BipLiftV C k) :
    (liftList G k v).length ≤ 2 * k + 1 := by
  rcases v with c | ⟨c, j, b, f⟩
  · simp only [liftList]
    have hH := G.H_len_le c
    have hL := G.L_len_le c
    split_ifs with he
    · simp only [List.length_append, List.length_map, padAList_length k c false le_rfl]; omega
    · simp only [List.length_append, List.length_map, padAList_length k c false (gap0_le G k c),
        padAList_length k c true le_rfl]
      unfold gap0; split_ifs <;> omega
  · cases f
    · simp only [liftList]; split_ifs <;> (simp; try omega)
    · simp only [liftList, List.length_singleton]; omega

/-- Computable list membership decision. -/
def decListMem {α : Type*} [DecidableEq α] (a : α) : (l : List α) → Decidable (a ∈ l)
  | [] => isFalse (by simp)
  | x :: xs =>
      if h : a = x then isTrue (by simp [h])
      else match decListMem a xs with
        | isTrue hxs => isTrue (List.mem_cons_of_mem x hxs)
        | isFalse hxs => isFalse (by simp [h, hxs])

/-- The bipartite simple graph on `BipLiftV C k`. -/
def liftGraph (k : ℕ) : SimpleGraph (BipLiftV C k) where
  Adj u v := v ∈ liftList G k u
  symm u v h := (liftList_symm G k u v).1 h
  loopless _ h := liftList_side_ne G k h rfl

instance liftGraph_decidableRel (k : ℕ) : DecidableRel (liftGraph G k).Adj :=
  fun u v => decListMem v (liftList G k u)

theorem liftGraph_bipartite (k : ℕ) (u v : BipLiftV C k) (h : (liftGraph G k).Adj u v) :
    liftSide G u ≠ liftSide G v :=
  liftList_side_ne G k h

theorem liftGraph_degree_eq (k : ℕ) (v : BipLiftV C k) :
    (liftGraph G k).degree v = (liftList G k v).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← List.toFinset_card_of_nodup (liftList_nodup G k v)]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, liftGraph]

theorem liftGraph_degree_le {k : ℕ} (hk : 2 ≤ k) (v : BipLiftV C k) :
    (liftGraph G k).degree v ≤ 2 * k + 1 := by
  rw [liftGraph_degree_eq]; exact liftList_length_le G hk v

/-- Strict preference profile on `liftGraph G k`. -/
def liftProfile (k : ℕ) : GraphProfile (liftGraph G k) where
  rank u v :=
    haveI : Decidable (v ∈ liftList G k u) := decListMem v (liftList G k u)
    if v ∈ liftList G k u then idxOfDec v (liftList G k u) + 1
    else (liftList G k u).length + 1
  rank_pos u v _ := by split_ifs <;> omega
  rank_le u v h := by
    have h' : v ∈ liftList G k u := h
    rw [liftGraph_degree_eq, if_pos h']
    exact idxOfDec_lt_length_of_mem h'
  rank_inj u v v' hv hv' heq := by
    have hv1 : v ∈ liftList G k u := hv
    have hv2 : v' ∈ liftList G k u := hv'
    rw [if_pos hv1, if_pos hv2] at heq
    have hidx : idxOfDec v (liftList G k u) = idxOfDec v' (liftList G k u) := by omega
    rw [← getElem_idxOfDec hv1, ← getElem_idxOfDec hv2]
    congr 1
  rank_self u := by
    have hnot : u ∉ liftList G k u := (liftGraph G k).loopless u
    rw [liftGraph_degree_eq, if_neg hnot]

/-- Every pad pair `pA(c, j, b) ↔ pB(c, j, b)` is matched to itself. -/
def PadsMatched {k : ℕ} (μ : Matching (BipLiftV C k)) : Prop :=
  ∀ (c : C) (j : Fin (k - 1)) (b : Bool),
    μ.val (Sum.inr (c, j, b, false)) = Sum.inr (c, j, b, true)

omit [Fintype C] [DecidableEq C] in
theorem PadsMatched.apply_padB {k : ℕ} {μ : Matching (BipLiftV C k)} (hp : PadsMatched μ)
    (c : C) (j : Fin (k - 1)) (b : Bool) :
    μ.val (Sum.inr (c, j, b, true)) = Sum.inr (c, j, b, false) := by
  rw [← hp c j b, μ.2]

omit [Fintype C] [DecidableEq C] in
theorem PadsMatched.core_maps_core {k : ℕ} {μ : Matching (BipLiftV C k)} (hp : PadsMatched μ)
    (c : C) : ∃ d : C, μ.val (Sum.inl c) = Sum.inl d := by
  cases h : μ.val (Sum.inl c) with
  | inl d => exact ⟨d, rfl⟩
  | inr p =>
      rcases p with ⟨d, j, b, f⟩
      exfalso
      have hback : μ.val (Sum.inr (d, j, b, f)) = Sum.inl c := by rw [← h, μ.2]
      cases f
      · rw [hp d j b] at hback; cases hback
      · rw [hp.apply_padB d j b] at hback; cases hback

theorem rank_padA_padB (k : ℕ) (c : C) (j : Fin (k - 1)) (b : Bool) :
    (liftProfile G k).rank (Sum.inr (c, j, b, false)) (Sum.inr (c, j, b, true)) = 1 := by
  by_cases hp : padInList G k c j b = true <;> simp [liftProfile, liftList, idxOfDec, hp]

theorem rank_padB_padA (k : ℕ) (c : C) (j : Fin (k - 1)) (b : Bool) :
    (liftProfile G k).rank (Sum.inr (c, j, b, true)) (Sum.inr (c, j, b, false)) = 1 := by
  simp [liftProfile, liftList, idxOfDec]

theorem padsMatched_not_blocking_pad {k : ℕ} (hk : 2 ≤ k) {μ : Matching (BipLiftV C k)}
    (hp : PadsMatched μ) {u v : BipLiftV C k}
    (hb : IsKBlockingPair (liftGraph G k) (liftProfile G k).rank k μ u v) :
    (∃ c : C, u = Sum.inl c) ∧ (∃ d : C, v = Sum.inl d) := by
  have no_pad : ∀ (c : C) (j : Fin (k - 1)) (b f : Bool) (w : BipLiftV C k),
      ¬ IsKBlockingPair (liftGraph G k) (liftProfile G k).rank k μ (Sum.inr (c, j, b, f)) w := by
    intro c j b f w hbw
    have hpos := (liftProfile G k).rank_pos (Sum.inr (c, j, b, f)) w hbw.1
    have hle := hbw.2.2.1
    cases f
    · rw [hp c j b, rank_padA_padB] at hle; omega
    · rw [hp.apply_padB c j b, rank_padB_padA] at hle; omega
  constructor
  · rcases u with c | ⟨c, j, b, f⟩
    · exact ⟨c, rfl⟩
    · exact False.elim (no_pad c j b f v hb)
  · rcases v with d | ⟨d, j, b, f⟩
    · exact ⟨d, rfl⟩
    · exact False.elim (no_pad d j b f u ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]),
        hb.2.2.2, hb.2.2.1⟩)

theorem padsMatched_preserved {k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (BipLiftV C k)}
    (hp : PadsMatched μ) (hstep : KBlockingStep (liftGraph G k) (liftProfile G k).rank k μ μ') :
    PadsMatched μ' := by
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  rcases padsMatched_not_blocking_pad G hk hp hb with ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
  rcases hp.core_maps_core c with ⟨c', hc'⟩
  rcases hp.core_maps_core d with ⟨d', hd'⟩
  intro e j b
  rw [blockingMove_apply_other μ _ _ (by simp) (by simp) (by rw [hc']; simp) (by rw [hd']; simp)]
  exact hp e j b

theorem rank_core_H (k : ℕ) {u w : C} (hw : w ∈ G.H u) :
    (liftProfile G k).rank (Sum.inl u) (Sum.inl w) = idxOfDec w (G.H u) + 1 := by
  have hmem : Sum.inl w ∈ liftList G k (Sum.inl u) := by
    simp only [liftList]; split_ifs <;> simp [hw]
  simp only [liftProfile, if_pos hmem]
  congr 1; simp only [liftList]
  have hmap : Sum.inl w ∈ (G.H u).map (Sum.inl : C → BipLiftV C k) := List.mem_map_of_mem hw
  split_ifs
  · rw [idxOfDec_append_of_mem hmap, idxOfDec_map Sum.inl_injective]
  · rw [List.append_assoc, List.append_assoc, idxOfDec_append_of_mem hmap, idxOfDec_map Sum.inl_injective]

theorem rank_core_L (k : ℕ) {u w : C} (hw : w ∈ G.L u) :
    (liftProfile G k).rank (Sum.inl u) (Sum.inl w) =
      (G.H u).length + gap0 G k u + idxOfDec w (G.L u) + 1 := by
  have hne : (G.L u).isEmpty = false := by
    cases h : G.L u with | nil => rw [h] at hw; cases hw | cons _ _ => rfl
  have hmem : Sum.inl w ∈ liftList G k (Sum.inl u) := by simp [liftList, hne, hw]
  simp only [liftProfile, if_pos hmem]; congr 1
  simp only [liftList, hne, Bool.false_eq_true, ↓reduceIte]
  have hnotH : Sum.inl w ∉ (G.H u).map (Sum.inl : C → BipLiftV C k) := by
    simp only [List.mem_map, Sum.inl.injEq, exists_eq_right]
    intro hH; exact G.H_disj_L u w hH hw
  have hnotP : Sum.inl w ∉ padAList k u false (gap0 G k u) := by simp [mem_padAList]
  have hnotHP : Sum.inl w ∉ (G.H u).map Sum.inl ++ padAList k u false (gap0 G k u) := by
    simp [hnotH, hnotP]
  have hmapL : Sum.inl w ∈ (G.L u).map (Sum.inl : C → BipLiftV C k) := List.mem_map_of_mem hw
  rw [List.append_assoc ((G.H u).map Sum.inl ++ padAList k u false (gap0 G k u)),
      idxOfDec_append_of_notMem hnotHP, idxOfDec_append_of_mem hmapL,
      idxOfDec_map Sum.inl_injective, List.length_append, List.length_map,
      padAList_length k u false (gap0_le G k u)]

theorem rank_core_self (k : ℕ) (u : C) :
    (liftProfile G k).rank (Sum.inl u) (Sum.inl u) = (liftList G k (Sum.inl u)).length + 1 := by
  rw [(liftProfile G k).rank_self, liftGraph_degree_eq]

/-- Directed core firing condition on a raw core involution `f : C → C`. -/
def CoreCanFire (f : C → C) (u v : C) : Prop :=
  v ∈ G.L u ∧ f u = u ∧
  (f v = v ∨
    ∃ w ∈ G.L v, f v = w ∧
      ¬ ((G.H v).length = 2 ∧ (G.L v).length = 2 ∧
         idxOfDec u (G.H v) = 1 ∧ idxOfDec w (G.L v) = 0))

/-- Core acceptability of a core function `f : C → C`. -/
def CoreAcceptable (f : C → C) : Prop :=
  ∀ c, f c = c ∨ f c ∈ G.H c ∨ f c ∈ G.L c

/-- Build a full matching on `BipLiftV C k` from a core involution `f : C → C`, pairing all pads. -/
def mkCoreMatching {k : ℕ} (f : C → C) (hinv : Function.Involutive f) : Matching (BipLiftV C k) :=
  let g : BipLiftV C k → BipLiftV C k := fun
    | .inl c => .inl (f c)
    | .inr (c, j, b, fl) => .inr (c, j, b, !fl)
  have hg : Function.Involutive g := by
    intro x; rcases x with c | ⟨c, j, b, fl⟩
    · exact congrArg Sum.inl (hinv c)
    · simp [g]
  ⟨hg.toPerm _, hg⟩

omit [Fintype C] [DecidableEq C] in
@[simp] theorem mkCoreMatching_inl {k : ℕ} (f : C → C) (hinv : Function.Involutive f) (c : C) :
    (mkCoreMatching (k := k) f hinv).val (Sum.inl c) = Sum.inl (f c) := rfl

omit [Fintype C] [DecidableEq C] in
theorem mkCoreMatching_padsMatched {k : ℕ} (f : C → C) (hinv : Function.Involutive f) :
    PadsMatched (mkCoreMatching (k := k) f hinv) := fun _ _ _ => rfl

theorem mkCoreMatching_isAcceptable (k : ℕ) {f : C → C} (hinv : Function.Involutive f)
    (hacc : CoreAcceptable G f) :
    IsAcceptable (liftGraph G k) (mkCoreMatching (k := k) f hinv) := by
  intro x
  rcases x with c | ⟨c, j, b, fl⟩
  · rcases hacc c with h | h | h
    · left; simp [h]
    · right; change Sum.inl (f c) ∈ liftList G k (Sum.inl c)
      simp only [liftList]; split_ifs <;> simp [h]
    · right; change Sum.inl (f c) ∈ liftList G k (Sum.inl c)
      have hne : (G.L c).isEmpty = false := by
        cases hl : G.L c with | nil => rw [hl] at h; cases h | cons _ _ => rfl
      simp [liftList, hne, h]
  · cases fl
    · right; change Sum.inr (c, j, b, true) ∈ liftList G k (Sum.inr (c, j, b, false))
      simp only [liftList]; split_ifs <;> simp
    · right; change Sum.inr (c, j, b, false) ∈ liftList G k (Sum.inr (c, j, b, true))
      simp [liftList]

/-- Extract the core involution from a `PadsMatched` matching. -/
def coreOf {k : ℕ} (μ : Matching (BipLiftV C k)) (c : C) : C :=
  match μ.val (Sum.inl c) with
  | .inl d => d
  | .inr _ => c

omit [Fintype C] [DecidableEq C] in
theorem coreOf_eq {k : ℕ} {μ : Matching (BipLiftV C k)} (hp : PadsMatched μ) (c : C) :
    μ.val (Sum.inl c) = Sum.inl (coreOf μ c) := by
  rcases hp.core_maps_core c with ⟨d, hd⟩
  simp [coreOf, hd]

omit [Fintype C] [DecidableEq C] in
theorem coreOf_involutive {k : ℕ} {μ : Matching (BipLiftV C k)} (hp : PadsMatched μ) :
    Function.Involutive (coreOf μ) := by
  intro c
  have h1 := coreOf_eq hp c
  have h2 := coreOf_eq hp (coreOf μ c)
  have h3 : μ.val (μ.val (Sum.inl c)) = Sum.inl c := μ.2 _
  rw [h1, h2] at h3; exact Sum.inl.inj h3

omit [Fintype C] [DecidableEq C] in
theorem mkCoreMatching_coreOf {k : ℕ} {μ : Matching (BipLiftV C k)} (hp : PadsMatched μ) :
    mkCoreMatching (k := k) (coreOf μ) (coreOf_involutive hp) = μ := by
  ext x; rcases x with c | ⟨c, j, b, fl⟩
  · exact (coreOf_eq hp c).symm
  · cases fl
    · exact (hp c j b).symm
    · exact (hp.apply_padB c j b).symm

/-- Raw core blocking move on an involution `f : C → C`. -/
def coreMoveFun (f : C → C) (u v x : C) : C :=
  if x = u then v
  else if x = v then u
  else if x = f u ∨ x = f v then x
  else f x

omit [Fintype C] in
theorem coreMoveFun_involutive {f : C → C} (hinv : Function.Involutive f)
    {u v : C} (huv : u ≠ v) (hneq : f u ≠ v) :
    Function.Involutive (coreMoveFun f u v) := by
  intro x
  have hneq' : f v ≠ u := fun h => hneq (by rw [← h, hinv])
  unfold coreMoveFun
  by_cases hxu : x = u
  · subst hxu; simp [huv.symm]
  by_cases hxv : x = v
  · subst hxv; simp [huv.symm]
  by_cases hxp : x = f u ∨ x = f v
  · simp [hxu, hxv, hxp]
  · push_neg at hxp
    have h1 : f x ≠ u := fun h => hxp.1 (by rw [← h, hinv])
    have h2 : f x ≠ v := fun h => hxp.2 (by rw [← h, hinv])
    have h3 : f x ≠ f u := fun h => hxu (hinv.injective h)
    have h4 : f x ≠ f v := fun h => hxv (hinv.injective h)
    simp [hxu, hxv, hxp.1, hxp.2, h1, h2, h3, h4, hinv x]

/-- One directed `k`-independent step on core involutions. -/
def CoreStep (f f' : C → C) : Prop :=
  ∃ u v : C, CoreCanFire G f u v ∧ f' = coreMoveFun f u v

/-- Reflexive-transitive closure of `CoreStep G`. -/
def CoreReachable (f₀ f₁ : C → C) : Prop :=
  Relation.ReflTransGen (CoreStep G) f₀ f₁

theorem coreCanFire_imp_blocking {k : ℕ} (hk : 2 ≤ k) {μ : Matching (BipLiftV C k)}
    (hp : PadsMatched μ) {u v : C} (hf : CoreCanFire G (coreOf μ) u v) :
    IsKBlockingPair (liftGraph G k) (liftProfile G k).rank k μ (Sum.inl u) (Sum.inl v) := by
  rcases hf with ⟨hvL, huS, hvCond⟩
  have huH : u ∈ G.H v := (G.mem_L_iff_H u v).1 hvL
  have hneL : (G.L u).isEmpty = false := by
    cases h : G.L u with | nil => rw [h] at hvL; cases hvL | cons _ _ => rfl
  have hadj : (liftGraph G k).Adj (Sum.inl u) (Sum.inl v) := by
    change Sum.inl v ∈ liftList G k (Sum.inl u); simp [liftList, hneL, hvL]
  have hμu : μ.val (Sum.inl u) = Sum.inl u := by rw [coreOf_eq hp, huS]
  have hneq : μ.val (Sum.inl u) ≠ Sum.inl v := by
    rw [hμu]; intro h; cases h; exact (liftGraph G k).loopless _ hadj
  refine ⟨hadj, hneq, ?_, ?_⟩
  · rw [hμu, rank_core_L G k hvL, rank_core_self G k u]
    simp only [liftList, hneL, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_map,
      padAList_length k u false (gap0_le G k u), padAList_length k u true le_rfl]
    have hlt := idxOfDec_lt_length_of_mem hvL; omega
  · rw [rank_core_H G k huH]
    have hltH := idxOfDec_lt_length_of_mem huH
    rcases hvCond with hvS | ⟨w, hwL, hvw, hnotbad⟩
    · have hμv : μ.val (Sum.inl v) = Sum.inl v := by rw [coreOf_eq hp, hvS]
      rw [hμv, rank_core_self G k v]
      simp only [liftList]; split_ifs
      · simp only [List.length_append, List.length_map, padAList_length k v false le_rfl]; omega
      · simp only [List.length_append, List.length_map, padAList_length k v false (gap0_le G k v),
          padAList_length k v true le_rfl]; omega
    · have hμv : μ.val (Sum.inl v) = Sum.inl w := by rw [coreOf_eq hp, hvw]
      rw [hμv, rank_core_L G k hwL]
      have hltL := idxOfDec_lt_length_of_mem hwL
      have hH2 := G.H_len_le v; have hL2 := G.L_len_le v
      unfold gap0; split_ifs with h22
      · rcases h22 with ⟨hh, hl⟩; omega
      · omega

theorem isKBlockingPair_iff_coreCanFire {k : ℕ} (hk : 2 ≤ k) {μ : Matching (BipLiftV C k)}
    (hacc : IsAcceptable (liftGraph G k) μ) (hp : PadsMatched μ) (x y : BipLiftV C k) :
    IsKBlockingPair (liftGraph G k) (liftProfile G k).rank k μ x y ↔
      ∃ u v : C, x = Sum.inl u ∧ y = Sum.inl v ∧
        (CoreCanFire G (coreOf μ) u v ∨ CoreCanFire G (coreOf μ) v u) := by
  constructor
  · intro hb
    rcases padsMatched_not_blocking_pad G hk hp hb with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    refine ⟨u, v, rfl, rfl, ?_⟩
    have hadj : Sum.inl v ∈ liftList G k (Sum.inl u) := hb.1
    have hcore : v ∈ G.H u ∨ v ∈ G.L u := by
      simp only [liftList] at hadj; split_ifs at hadj <;> simp [mem_padAList] at hadj
      · exact Or.inl hadj
      · exact hadj
    have check_dir : ∀ {a b : C}, b ∈ G.L a →
        IsKBlockingPair (liftGraph G k) (liftProfile G k).rank k μ (Sum.inl a) (Sum.inl b) →
        CoreCanFire G (coreOf μ) a b := by
      intro a b hbL hba
      have haH : a ∈ G.H b := (G.mem_L_iff_H a b).1 hbL
      have hga := hba.2.2.1; have hgb := hba.2.2.2
      rw [rank_core_L G k hbL] at hga; rw [rank_core_H G k haH] at hgb
      have haS : coreOf μ a = a := by
        rcases hacc (Sum.inl a) with h | h
        · rw [coreOf_eq hp] at h; exact Sum.inl.inj h
        · exfalso; rw [coreOf_eq hp] at h hga
          have hzHL : coreOf μ a ∈ G.H a ∨ coreOf μ a ∈ G.L a := by
            change Sum.inl (coreOf μ a) ∈ liftList G k (Sum.inl a) at h
            simp only [liftList] at h; split_ifs at h <;> simp [mem_padAList] at h
            · exact Or.inl h
            · exact h
          rcases hzHL with hzH | hzL
          · rw [rank_core_H G k hzH] at hga
            have := idxOfDec_lt_length_of_mem hzH; omega
          · rw [rank_core_L G k hzL] at hga
            have := idxOfDec_lt_length_of_mem hzL; have := G.L_len_le a; omega
      refine ⟨hbL, haS, ?_⟩
      rcases hacc (Sum.inl b) with hbS | hbAdj
      · left; rw [coreOf_eq hp] at hbS; exact Sum.inl.inj hbS
      · rw [coreOf_eq hp] at hbAdj hgb
        have hwHL : coreOf μ b ∈ G.H b ∨ coreOf μ b ∈ G.L b := by
          change Sum.inl (coreOf μ b) ∈ liftList G k (Sum.inl b) at hbAdj
          simp only [liftList] at hbAdj; split_ifs at hbAdj <;> simp [mem_padAList] at hbAdj
          · exact Or.inl hbAdj
          · exact hbAdj
        rcases hwHL with hwH | hwL
        · exfalso; rw [rank_core_H G k hwH] at hgb
          have := idxOfDec_lt_length_of_mem hwH; have := G.H_len_le b; omega
        · right; refine ⟨coreOf μ b, hwL, rfl, ?_⟩
          rw [rank_core_L G k hwL] at hgb
          rintro ⟨hh, hl, h1, h0⟩
          unfold gap0 at hgb; simp only [hh, hl, and_self, ↓reduceIte] at hgb; omega
    rcases hcore with hvH | hvL
    · right
      exact check_dir ((G.mem_L_iff_H v u).2 hvH)
        ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩
    · left; exact check_dir hvL hb
  · rintro ⟨u, v, rfl, rfl, hf | hf⟩
    · exact coreCanFire_imp_blocking G hk hp hf
    · have hb := coreCanFire_imp_blocking G hk hp hf
      exact ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩

omit [Fintype C] in
private theorem blockingMove_symm_lift {k : ℕ} (μ : Matching (BipLiftV C k))
    {i j : BipLiftV C k} (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2])) := by
  ext x; change blockingMoveFun μ i j x = blockingMoveFun μ j i x
  unfold blockingMoveFun
  by_cases hxi : x = i
  · subst hxi; simp [hij]
  by_cases hxj : x = j
  · subst hxj; simp [hij.symm]
  simp [hxi, hxj, or_comm]

omit [Fintype C] in
theorem coreOf_blockingMove {k : ℕ} {μ : Matching (BipLiftV C k)} (hp : PadsMatched μ)
    {u v : C} (huv : (Sum.inl u : BipLiftV C k) ≠ Sum.inl v) (hneq : μ.val (Sum.inl u) ≠ Sum.inl v) :
    coreOf (blockingMove μ huv hneq) = coreMoveFun (coreOf μ) u v := by
  ext x
  have hp' : PadsMatched (blockingMove μ huv hneq) := by
    intro e j b
    rw [blockingMove_apply_other μ huv hneq (by simp) (by simp)
      (by rw [coreOf_eq hp]; simp) (by rw [coreOf_eq hp]; simp)]
    exact hp e j b
  have h1 := coreOf_eq hp' x
  change blockingMoveFun μ (Sum.inl u) (Sum.inl v) (Sum.inl x) = _ at h1
  unfold blockingMoveFun at h1
  rw [coreOf_eq hp u, coreOf_eq hp v, coreOf_eq hp x] at h1
  unfold coreMoveFun
  by_cases hxu : x = u
  · subst hxu; simp at h1 ⊢; exact h1.symm
  by_cases hxv : x = v
  · subst hxv; simp [hxu] at h1 ⊢; exact h1.symm
  by_cases hxp : x = coreOf μ u ∨ x = coreOf μ v
  · simp [hxu, hxv, hxp] at h1 ⊢; exact h1.symm
  · push_neg at hxp
    simp [hxu, hxv, hxp.1, hxp.2] at h1 ⊢; exact h1.symm

theorem kBlockingStep_iff_coreStep {k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (BipLiftV C k)}
    (hacc : IsAcceptable (liftGraph G k) μ) (hp : PadsMatched μ) :
    KBlockingStep (liftGraph G k) (liftProfile G k).rank k μ μ' ↔
      PadsMatched μ' ∧ CoreStep G (coreOf μ) (coreOf μ') := by
  constructor
  · intro hst
    have hp' := padsMatched_preserved G hk hp hst
    rcases hst with ⟨_, x, y, hb, rfl⟩
    rw [isKBlockingPair_iff_coreCanFire G hk hacc hp] at hb
    rcases hb with ⟨u, v, rfl, rfl, hf | hf⟩
    · exact ⟨hp', u, v, hf, coreOf_blockingMove hp _ _⟩
    · refine ⟨hp', v, u, hf, ?_⟩
      rw [blockingMove_symm_lift]
      exact coreOf_blockingMove hp _ _
  · rintro ⟨hp', u, v, hf, hEq⟩
    have hb := coreCanFire_imp_blocking G hk hp hf
    refine ⟨hacc, Sum.inl u, Sum.inl v, hb, ?_⟩
    have hpB := padsMatched_preserved G hk hp ⟨hacc, Sum.inl u, Sum.inl v, hb, rfl⟩
    rw [← mkCoreMatching_coreOf hp', ← mkCoreMatching_coreOf hpB]
    have hcore : coreOf (blockingMove μ ((liftGraph G k).ne_of_adj hb.1) hb.2.1) = coreOf μ' := by
      rw [coreOf_blockingMove hp, hEq]
    ext z; rcases z with c | ⟨c, j, b, fl⟩
    · simp [mkCoreMatching, hcore]
    · simp [mkCoreMatching]

omit [Fintype C] [DecidableEq C] in
theorem coreOf_mkCoreMatching {k : ℕ} (f : C → C) (hinv : Function.Involutive f) :
    coreOf (mkCoreMatching (k := k) f hinv) = f := by
  ext c; simp [coreOf, mkCoreMatching]

theorem kReachable_mkCoreMatching_iff {k : ℕ} (hk : 2 ≤ k)
    {f₀ f₁ : C → C} (hf₀ : Function.Involutive f₀) (hf₁ : Function.Involutive f₁)
    (hacc₀ : CoreAcceptable G f₀) :
    KReachable (liftGraph G k) (liftProfile G k).rank k
      (mkCoreMatching (k := k) f₀ hf₀) (mkCoreMatching (k := k) f₁ hf₁) ↔
      CoreReachable G f₀ f₁ := by
  constructor
  · intro hr
    have haux : ∀ {μ : Matching (BipLiftV C k)},
        KReachable (liftGraph G k) (liftProfile G k).rank k (mkCoreMatching (k := k) f₀ hf₀) μ →
        IsAcceptable (liftGraph G k) μ ∧ PadsMatched μ ∧ CoreReachable G f₀ (coreOf μ) := by
      intro μ h
      induction h with
      | refl =>
          exact ⟨mkCoreMatching_isAcceptable G k hf₀ hacc₀, mkCoreMatching_padsMatched f₀ hf₀,
            by rw [coreOf_mkCoreMatching]; exact Relation.ReflTransGen.refl⟩
      | tail _ hst ih =>
          have hst' := (kBlockingStep_iff_coreStep G hk ih.1 ih.2.1).1 hst
          exact ⟨hst.isAcceptable_right, hst'.1, Relation.ReflTransGen.tail ih.2.2 hst'.2⟩
    have hres := (haux hr).2.2
    rwa [coreOf_mkCoreMatching] at hres
  · intro hr
    have haux : ∀ {f : C → C}, CoreReachable G f₀ f →
        ∃ (hf : Function.Involutive f),
          IsAcceptable (liftGraph G k) (mkCoreMatching (k := k) f hf) ∧
          KReachable (liftGraph G k) (liftProfile G k).rank k
            (mkCoreMatching (k := k) f₀ hf₀) (mkCoreMatching (k := k) f hf) := by
      intro f h
      induction h with
      | refl => exact ⟨hf₀, mkCoreMatching_isAcceptable G k hf₀ hacc₀, Relation.ReflTransGen.refl⟩
      | @tail g _ _ hst ih =>
          rcases ih with ⟨hfa, haccA, hreachA⟩
          rcases hst with ⟨u, v, hf, rfl⟩
          have hf' : CoreCanFire G (coreOf (mkCoreMatching (k := k) g hfa)) u v := by
            rwa [coreOf_mkCoreMatching]
          have hb := coreCanFire_imp_blocking G hk (mkCoreMatching_padsMatched g hfa) hf'
          have hstep : KBlockingStep (liftGraph G k) (liftProfile G k).rank k
              (mkCoreMatching (k := k) g hfa)
              (blockingMove (mkCoreMatching (k := k) g hfa) ((liftGraph G k).ne_of_adj hb.1) hb.2.1) :=
            ⟨haccA, Sum.inl u, Sum.inl v, hb, rfl⟩
          have hpB := padsMatched_preserved G hk (mkCoreMatching_padsMatched g hfa) hstep
          have hcoreB : coreOf (blockingMove (mkCoreMatching (k := k) g hfa)
              ((liftGraph G k).ne_of_adj hb.1) hb.2.1) = coreMoveFun g u v := by
            rw [coreOf_blockingMove (mkCoreMatching_padsMatched g hfa), coreOf_mkCoreMatching]
          have hfb : Function.Involutive (coreMoveFun g u v) := by
            rw [← hcoreB]; exact coreOf_involutive hpB
          have hEqM : mkCoreMatching (k := k) (coreMoveFun g u v) hfb =
              blockingMove (mkCoreMatching (k := k) g hfa) ((liftGraph G k).ne_of_adj hb.1) hb.2.1 := by
            rw [← mkCoreMatching_coreOf hpB]
            ext z; rcases z with c | ⟨c, j, b, fl⟩
            · simp only [mkCoreMatching_inl, hcoreB]
            · rfl
          refine ⟨hfb, ?_, ?_⟩
          · rw [hEqM]; exact hstep.isAcceptable_right
          · rw [hEqM]; exact Relation.ReflTransGen.tail hreachA hstep
    rcases haux hr with ⟨hf1', _, hr'⟩
    have : mkCoreMatching (k := k) f₁ hf1' = mkCoreMatching (k := k) f₁ hf₁ := by
      ext z; rcases z with c | ⟨c, j, b, fl⟩ <;> simp
    rwa [← this]

theorem isKStable_mkCoreMatching_iff {k : ℕ} (hk : 2 ≤ k)
    {f : C → C} (hf : Function.Involutive f) (hacc : CoreAcceptable G f) :
    IsKStable (liftGraph G k) (liftProfile G k).rank k (mkCoreMatching (k := k) f hf) ↔
      ∀ u v : C, ¬ CoreCanFire G f u v := by
  have hA := mkCoreMatching_isAcceptable G k hf hacc
  have hP := mkCoreMatching_padsMatched (k := k) f hf
  constructor
  · intro hst u v hcf
    have hcf' : CoreCanFire G (coreOf (mkCoreMatching (k := k) f hf)) u v := by
      rwa [coreOf_mkCoreMatching]
    exact hst.2 (Sum.inl u) (Sum.inl v) (coreCanFire_imp_blocking G hk hP hcf')
  · intro hno
    refine ⟨hA, fun x y hb => ?_⟩
    rw [isKBlockingPair_iff_coreCanFire G hk hA hP] at hb
    rcases hb with ⟨u, v, _, _, hcf | hcf⟩
    · rw [coreOf_mkCoreMatching] at hcf; exact hno u v hcf
    · rw [coreOf_mkCoreMatching] at hcf; exact hno v u hcf

end Lift

end Roommates.Convergence.ReachTargetBip
