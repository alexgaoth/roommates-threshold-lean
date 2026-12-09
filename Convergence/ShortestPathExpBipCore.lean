import Convergence.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-
Core bipartite graph, preference profile, and step characterization for
`Convergence.ShortestPathExpBip`. Defines `BitV`, `TopV`, `Core m`, `BipV m k`,
the proper 2-coloring `bipSide`, the maximum-degree `2 * k + 1` bound `bipGraph_degree_le`,
`PadsMatched` preservation, and the `CanFire` characterization of `KBlockingStep` for `k ≥ 2`.
-/

namespace Roommates.Convergence.BipExp

/-- Local vertices of one counter bit (`9` on side `A = true`, `9` on side `B = false`). -/
inductive BitV where
  | goA | retA | a0 | a1 | e0 | e1 | am | ao0 | ao1
  | goB | retB | bsw | b0 | b1 | bm0 | bm1 | bo0 | bo1
  deriving DecidableEq, Repr

instance : Fintype BitV where
  elems := {.goA, .retA, .a0, .a1, .e0, .e1, .am, .ao0, .ao1,
            .goB, .retB, .bsw, .b0, .b1, .bm0, .bm1, .bo0, .bo1}
  complete x := by cases x <;> decide

/-- Top termination gadget (`3` on side `A = true`, `3` on side `B = false`). -/
inductive TopV where
  | goA | midA | finA
  | goB | midB | finB
  deriving DecidableEq, Repr

instance : Fintype TopV where
  elems := {.goA, .midA, .finA, .goB, .midB, .finB}
  complete x := by cases x <;> decide

instance : BEq BitV := instBEqOfDecidableEq
instance : LawfulBEq BitV where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

instance : BEq TopV := instBEqOfDecidableEq
instance : LawfulBEq TopV where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- Core vertices of the `m`-bit bipartite counter (`18 * m + 6` vertices). -/
abbrev Core (m : ℕ) := (Fin m × BitV) ⊕ TopV

/-- Full vertex type with bipartite path-padding (`(18 * m + 6) * (4 * k - 3)` vertices).
`inl c` is a core vertex; `inr (c, j, b, false)` is `pA(c, j, b)`;
`inr (c, j, b, true)` is `pB(c, j, b)`. -/
abbrev BipV (m k : ℕ) := Core m ⊕ (Core m × Fin (k - 1) × Bool × Bool)

instance (m : ℕ) : BEq (Core m) := instBEqOfDecidableEq
instance (m : ℕ) : LawfulBEq (Core m) where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

instance (m k : ℕ) : BEq (BipV m k) := instBEqOfDecidableEq
instance (m k : ℕ) : LawfulBEq (BipV m k) where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

theorem card_bitV : Fintype.card BitV = 18 := by decide
theorem card_topV : Fintype.card TopV = 6 := by decide

theorem card_core (m : ℕ) : Fintype.card (Core m) = 18 * m + 6 := by
  simp [Core, Fintype.card_sum, Fintype.card_prod, card_bitV, card_topV]
  ring

theorem card_bipV (m k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (BipV m k) = (18 * m + 6) * (4 * k - 3) := by
  have hk' : 4 * k - 3 = 1 + (k - 1) * 4 := by omega
  rw [hk']
  simp [BipV, Fintype.card_sum, Fintype.card_prod, card_bitV, card_topV]
  ring

/-- Bipartition color of a bit vertex (`true` = `A`, `false` = `B`). -/
def bitSide : BitV → Bool
  | .goA | .retA | .a0 | .a1 | .e0 | .e1 | .am | .ao0 | .ao1 => true
  | .goB | .retB | .bsw | .b0 | .b1 | .bm0 | .bm1 | .bo0 | .bo1 => false

/-- Bipartition color of a top vertex (`true` = `A`, `false` = `B`). -/
def topSide : TopV → Bool
  | .goA | .midA | .finA => true
  | .goB | .midB | .finB => false

/-- Bipartition color of a core vertex. -/
def coreSide {m : ℕ} : Core m → Bool
  | .inl (_, x) => bitSide x
  | .inr t => topSide t

/-- Bipartition color of every vertex in `BipV m k`. -/
def bipSide {m k : ℕ} : BipV m k → Bool
  | .inl c => coreSide c
  | .inr (c, _, _, false) => !coreSide c
  | .inr (c, _, _, true) => coreSide c

/-- Symmetric `0 ↔ 1` involution on bit vertices. -/
def BitV.swap : BitV → BitV
  | .goA => .goA | .retA => .retA | .a0 => .a1 | .a1 => .a0 | .e0 => .e1 | .e1 => .e0
  | .am => .am | .ao0 => .ao1 | .ao1 => .ao0
  | .goB => .goB | .retB => .retB | .bsw => .bsw | .b0 => .b1 | .b1 => .b0
  | .bm0 => .bm1 | .bm1 => .bm0 | .bo0 => .bo1 | .bo1 => .bo0

@[simp] theorem BitV.swap_swap (x : BitV) : x.swap.swap = x := by cases x <;> rfl
@[simp] theorem BitV.side_swap (x : BitV) : bitSide x.swap = bitSide x := by cases x <;> rfl

/-- Apply `swap` when `b = true`, identity when `b = false`. -/
def BitV.sym (b : Bool) (x : BitV) : BitV := if b then x.swap else x

@[simp] theorem BitV.sym_false (x : BitV) : BitV.sym false x = x := rfl
@[simp] theorem BitV.sym_true (x : BitV) : BitV.sym true x = x.swap := rfl
@[simp] theorem BitV.sym_sym (b : Bool) (x : BitV) : BitV.sym b (BitV.sym b x) = x := by
  cases b <;> simp

/-- Helper: bit vertex `(i, x)` as a `Core m`. -/
abbrev bitC {m : ℕ} (i : Fin m) (x : BitV) : Core m := Sum.inl (i, x)

/-- Helper: top vertex `t` as a `Core m`. -/
abbrev topC {m : ℕ} (t : TopV) : Core m := Sum.inr t

/-- Carry target of `(i, ao1)`: `(i + 1, goB)` if `i + 1 < m`, else `(top, goB)`. -/
def nextGoB {m : ℕ} (i : Fin m) : Core m :=
  if h : i.1 + 1 < m then bitC ⟨i.1 + 1, h⟩ .goB else topC .goB

/-- High (`H`) preference list of a core vertex. -/
def coreH (m : ℕ) (hm : 1 ≤ m) : Core m → List (Core m)
  | .inl (i, .goA)  => [bitC i .goB]
  | .inl (i, .goB)  =>
      if h : i.1 = 0 then [bitC ⟨0, hm⟩ .retA] else [bitC ⟨i.1 - 1, by omega⟩ .ao1]
  | .inl (i, .retA) => [bitC i .retB]
  | .inl (i, .retB) =>
      if h : i.1 + 1 < m then [bitC i .ao0, bitC ⟨i.1 + 1, h⟩ .retA] else [bitC i .ao0]
  | .inl (i, .bsw)  => [bitC i .goA]
  | .inl (i, .a0)   => [bitC i .bsw]
  | .inl (i, .a1)   => [bitC i .bsw]
  | .inl (i, .b0)   => [bitC i .a0]
  | .inl (i, .b1)   => [bitC i .a1]
  | .inl (i, .e0)   => [bitC i .b0]
  | .inl (i, .e1)   => [bitC i .b1]
  | .inl (i, .am)   => [bitC i .bm1, bitC i .bm0]
  | .inl (i, .ao0)  => [bitC i .bm0, bitC i .bo0]
  | .inl (i, .ao1)  => [bitC i .bm1, bitC i .bo1]
  | .inl (i, .bm0)  => [bitC i .e1, bitC i .ao1]
  | .inl (i, .bm1)  => [bitC i .e0, bitC i .ao0]
  | .inl (i, .bo0)  => [bitC i .am]
  | .inl (i, .bo1)  => [bitC i .am]
  | .inr .goA       => [topC .goB]
  | .inr .goB       => [bitC ⟨m - 1, by omega⟩ .ao1]
  | .inr .midA      => [topC .goB]
  | .inr .midB      => [topC .goA]
  | .inr .finA      => [topC .midB]
  | .inr .finB      => [topC .midA]

/-- Low (`L`) preference list of a core vertex. -/
def coreL (m : ℕ) (hm : 1 ≤ m) : Core m → List (Core m)
  | .inl (i, .goA)  => [bitC i .bsw]
  | .inl (i, .goB)  => [bitC i .goA]
  | .inl (i, .retA) =>
      if h : i.1 = 0 then [bitC ⟨0, hm⟩ .goB] else [bitC ⟨i.1 - 1, by omega⟩ .retB]
  | .inl (i, .retB) => [bitC i .retA]
  | .inl (i, .bsw)  => [bitC i .a0, bitC i .a1]
  | .inl (i, .a0)   => [bitC i .b0]
  | .inl (i, .a1)   => [bitC i .b1]
  | .inl (i, .b0)   => [bitC i .e0]
  | .inl (i, .b1)   => [bitC i .e1]
  | .inl (i, .e0)   => [bitC i .bm1]
  | .inl (i, .e1)   => [bitC i .bm0]
  | .inl (i, .am)   => [bitC i .bo0, bitC i .bo1]
  | .inl (i, .ao0)  => [bitC i .bm1, bitC i .retB]
  | .inl (i, .ao1)  => [bitC i .bm0, nextGoB i]
  | .inl (i, .bm0)  => [bitC i .am, bitC i .ao0]
  | .inl (i, .bm1)  => [bitC i .am, bitC i .ao1]
  | .inl (i, .bo0)  => [bitC i .ao0]
  | .inl (i, .bo1)  => [bitC i .ao1]
  | .inr .goA       => [topC .midB]
  | .inr .goB       => [topC .goA, topC .midA]
  | .inr .midA      => [topC .finB]
  | .inr .midB      => [topC .finA]
  | .inr .finA      => []
  | .inr .finB      => []

theorem mem_coreL_iff_mem_coreH {m : ℕ} (hm : 1 ≤ m) (u v : Core m) :
    v ∈ coreL m hm u ↔ u ∈ coreH m hm v := by
  rcases u with ⟨i, x⟩ | t <;> rcases v with ⟨j, y⟩ | s
  · cases x <;> cases y <;> simp [coreL, coreH, nextGoB, Fin.ext_iff] <;>
      (try split_ifs) <;> (try simp_all [Fin.ext_iff]) <;> try exact eq_comm
    all_goals omega
  · cases x <;> cases s <;> simp [coreL, coreH, nextGoB, Fin.ext_iff] <;>
      (try split_ifs) <;> ((try simp_all); try omega)
  · cases t <;> cases y <;> simp [coreL, coreH] <;>
      (try split_ifs) <;> (try simp_all)
  · cases t <;> cases s <;> simp [coreL, coreH]

theorem coreL_side_ne {m : ℕ} (hm : 1 ≤ m) {u v : Core m} (h : v ∈ coreL m hm u) :
    coreSide u ≠ coreSide v := by
  rcases u with ⟨i, x⟩ | t
  · cases x <;> simp only [coreL, nextGoB] at h <;> (try split_ifs at h) <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
       rcases h with rfl | rfl <;> simp [coreSide, bitSide, topSide])
  · cases t <;> simp only [coreL, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl <;> simp [coreSide, topSide]

theorem coreH_side_ne {m : ℕ} (hm : 1 ≤ m) {u v : Core m} (h : v ∈ coreH m hm u) :
    coreSide u ≠ coreSide v :=
  (coreL_side_ne hm ((mem_coreL_iff_mem_coreH hm v u).2 h)).symm

theorem coreH_nodup {m : ℕ} (hm : 1 ≤ m) (u : Core m) : (coreH m hm u).Nodup := by
  rcases u with ⟨i, x⟩ | t
  · cases x <;> simp [coreH] <;> try split_ifs <;> simp [Fin.ext_iff]
  · cases t <;> simp [coreH]

theorem coreL_nodup {m : ℕ} (hm : 1 ≤ m) (u : Core m) : (coreL m hm u).Nodup := by
  rcases u with ⟨i, x⟩ | t
  · cases x <;> simp [coreL, nextGoB] <;> try split_ifs <;> simp
  · cases t <;> simp [coreL]

theorem coreH_disjoint_coreL {m : ℕ} (hm : 1 ≤ m) (u v : Core m) :
    v ∈ coreH m hm u → v ∉ coreL m hm u := by
  rcases u with ⟨i, x⟩ | t
  · cases x <;> simp only [coreH, coreL, nextGoB] <;> (try split_ifs) <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false];
       rintro (rfl | rfl) <;> simp [Fin.ext_iff] <;> try omega)
  · cases t <;> simp only [coreH, coreL, List.mem_cons, List.not_mem_nil, or_false] <;>
      rintro (rfl | rfl) <;> simp

theorem coreH_len_le {m : ℕ} (hm : 1 ≤ m) (u : Core m) : (coreH m hm u).length ≤ 2 := by
  rcases u with ⟨i, x⟩ | t
  · cases x <;> simp [coreH] <;> try split_ifs <;> simp
  · cases t <;> simp [coreH]

theorem coreL_len_le {m : ℕ} (hm : 1 ≤ m) (u : Core m) : (coreL m hm u).length ≤ 2 := by
  rcases u with ⟨i, x⟩ | t
  · cases x <;> (simp [coreL]; try (split_ifs <;> simp))
  · cases t <;> simp [coreL]

theorem coreH_ne_nil {m : ℕ} (hm : 1 ≤ m) (u : Core m) : coreH m hm u ≠ [] := by
  rcases u with ⟨i, x⟩ | t
  · cases x <;> simp [coreH] <;> try split_ifs <;> simp
  · cases t <;> simp [coreH]

/-- Gap-0 pad count between `H(c)` and `L(c)`: `k - 2` on the five `2×2` vertices, else `k - 1`. -/
def gap0 (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (c : Core m) : ℕ :=
  if (coreH m hm c).length = 2 ∧ (coreL m hm c).length = 2 then k - 2 else k - 1

theorem gap0_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (c : Core m) : gap0 m hm k c ≤ k - 1 := by
  unfold gap0; split_ifs <;> omega

/-- Whether `pA(c, j, b)` appears in `c`'s preference list. -/
def padInList (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (c : Core m) (j : Fin (k - 1)) (b : Bool) : Bool :=
  if (coreL m hm c).isEmpty then !b else if b then true else decide (j.1 < gap0 m hm k c)

/-- Ordered list of `pA(c, j, b)` for `j < n`. -/
def padAList {m : ℕ} (k : ℕ) (c : Core m) (b : Bool) (n : ℕ) : List (BipV m k) :=
  ((List.finRange (k - 1)).filter (fun j => decide (j.1 < n))).map
    (fun j => Sum.inr (c, j, b, false))

theorem mem_padAList {m : ℕ} (k : ℕ) (c : Core m) (b : Bool) (n : ℕ) (x : BipV m k) :
    x ∈ padAList k c b n ↔ ∃ j : Fin (k - 1), j.1 < n ∧ x = Sum.inr (c, j, b, false) := by
  simp [padAList, eq_comm]

theorem padAList_nodup {m : ℕ} (k : ℕ) (c : Core m) (b : Bool) (n : ℕ) :
    (padAList k c b n).Nodup := by
  unfold padAList
  refine ((List.nodup_finRange (k - 1)).filter _).map ?_
  intro j₁ j₂ h; simpa using h

theorem padAList_length {m : ℕ} (k : ℕ) (c : Core m) (b : Bool) {n : ℕ} (hn : n ≤ k - 1) :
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

/-- Exact strict preference list of every vertex in `BipV m k`. -/
def bipList (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : BipV m k → List (BipV m k)
  | .inl c =>
      if (coreL m hm c).isEmpty then
        (coreH m hm c).map Sum.inl ++ padAList k c false (k - 1)
      else
        (coreH m hm c).map Sum.inl ++
        padAList k c false (gap0 m hm k c) ++
        (coreL m hm c).map Sum.inl ++
        padAList k c true (k - 1)
  | .inr (c, j, b, false) =>
      if padInList m hm k c j b then [Sum.inr (c, j, b, true), Sum.inl c]
      else [Sum.inr (c, j, b, true)]
  | .inr (c, j, b, true) =>
      [Sum.inr (c, j, b, false)]

theorem bipList_nodup {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (v : BipV m k) :
    (bipList m hm k v).Nodup := by
  rcases v with c | ⟨c, j, b, f⟩
  · simp only [bipList]
    split_ifs with hL
    · rw [List.nodup_append]
      refine ⟨(coreH_nodup hm c).map Sum.inl_injective, padAList_nodup k c false (k - 1), ?_⟩
      intro x hx y hy; simp only [List.mem_map, mem_padAList] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; exact Sum.inl_ne_inr
    · simp only [List.nodup_append]
      refine ⟨⟨⟨(coreH_nodup hm c).map Sum.inl_injective, padAList_nodup k c false _, ?_⟩,
        (coreL_nodup hm c).map Sum.inl_injective, ?_⟩, padAList_nodup k c true _, ?_⟩
      · intro x hx y hy; simp only [List.mem_map, mem_padAList] at hx hy
        rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; exact Sum.inl_ne_inr
      · intro x hx y hy; simp only [List.mem_append, List.mem_map, mem_padAList] at hx hy
        rcases hy with ⟨d, hd, rfl⟩
        rcases hx with ⟨e, he, rfl⟩ | ⟨_, _, rfl⟩
        · intro hEq; cases hEq; exact coreH_disjoint_coreL hm c d he hd
        · exact Sum.inr_ne_inl
      · intro x hx y hy; simp only [List.mem_append, List.mem_map, mem_padAList] at hx hy
        rcases hy with ⟨_, _, rfl⟩
        rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
  · cases f
    · simp only [bipList]; split_ifs <;> simp
    · simp [bipList]

private theorem mem_bipList_core_padA {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (c d : Core m)
    (j : Fin (k - 1)) (b : Bool) :
    Sum.inr (d, j, b, false) ∈ bipList m hm k (Sum.inl c) ↔
      d = c ∧ padInList m hm k c j b = true := by
  simp only [bipList, padInList]
  by_cases hL : (coreL m hm c).isEmpty
  · cases b <;> simp [hL, mem_padAList]
  · cases b <;> simp [hL, mem_padAList, and_comm]

private theorem mem_bipList_padA_core {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (c d : Core m)
    (j : Fin (k - 1)) (b : Bool) :
    Sum.inl c ∈ bipList m hm k (Sum.inr (d, j, b, false)) ↔
      c = d ∧ padInList m hm k d j b = true := by
  simp only [bipList]
  split_ifs with hp <;> simp [hp]

theorem bipList_symm {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (u v : BipV m k) :
    v ∈ bipList m hm k u ↔ u ∈ bipList m hm k v := by
  rcases u with c | ⟨c, j, b, f⟩ <;> rcases v with d | ⟨d, j', b', f'⟩
  · simp only [bipList]
    by_cases hc : (coreL m hm c).isEmpty <;> by_cases hd : (coreL m hm d).isEmpty
    · simp only [hc, hd, ↓reduceIte, List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right,
        mem_padAList, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · intro h; exfalso; have hL := (mem_coreL_iff_mem_coreH hm d c).2 h
        rw [List.isEmpty_iff] at hd; rw [hd] at hL; cases hL
      · intro h; exfalso; have hL := (mem_coreL_iff_mem_coreH hm c d).2 h
        rw [List.isEmpty_iff] at hc; rw [hc] at hL; cases hL
    · simp only [hc, hd, ↓reduceIte, List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right,
        mem_padAList, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · intro h; right; exact (mem_coreL_iff_mem_coreH hm d c).2 h
      · rintro (h | h)
        · exfalso; have hL := (mem_coreL_iff_mem_coreH hm c d).2 h
          rw [List.isEmpty_iff] at hc; rw [hc] at hL; cases hL
        · exact (mem_coreL_iff_mem_coreH hm d c).1 h
    · simp only [hc, hd, ↓reduceIte, List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right,
        mem_padAList, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro (h | h)
        · exfalso; have hL := (mem_coreL_iff_mem_coreH hm d c).2 h
          rw [List.isEmpty_iff] at hd; rw [hd] at hL; cases hL
        · exact (mem_coreL_iff_mem_coreH hm c d).1 h
      · intro h; right; exact (mem_coreL_iff_mem_coreH hm c d).2 h
    · simp only [hc, hd, ↓reduceIte, List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right,
        mem_padAList, reduceCtorEq, and_false, exists_false, or_false]
      rw [mem_coreL_iff_mem_coreH hm d c, mem_coreL_iff_mem_coreH hm c d, or_comm]
  · cases f'
    · rw [mem_bipList_core_padA, mem_bipList_padA_core]
      constructor <;> (rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩)
    · simp only [bipList]; split_ifs <;> simp [mem_padAList]
  · cases f
    · rw [mem_bipList_padA_core, mem_bipList_core_padA]
      constructor <;> (rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩)
    · simp only [bipList]; split_ifs <;> simp [mem_padAList]
  · cases f <;> cases f' <;> simp only [bipList] <;> (try split_ifs) <;> simp [eq_comm]

theorem bipList_side_ne {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {u v : BipV m k}
    (h : v ∈ bipList m hm k u) : bipSide u ≠ bipSide v := by
  rcases u with c | ⟨c, j, b, f⟩
  · simp only [bipList] at h
    split_ifs at h <;> simp only [List.mem_append, List.mem_map, mem_padAList] at h
    · rcases h with ⟨d, hd, rfl⟩ | ⟨j', _, rfl⟩
      · exact coreH_side_ne hm hd
      · simp [bipSide]
    · rcases h with ((⟨d, hd, rfl⟩ | ⟨j', _, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨j', _, rfl⟩
      · exact coreH_side_ne hm hd
      · simp [bipSide]
      · exact coreL_side_ne hm hd
      · simp [bipSide]
  · cases f
    · simp only [bipList] at h; split_ifs at h <;> simp at h <;>
        rcases h with rfl | rfl <;> simp [bipSide]
    · simp [bipList] at h; subst h; simp [bipSide]

theorem bipList_length_le {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) (v : BipV m k) :
    (bipList m hm k v).length ≤ 2 * k + 1 := by
  rcases v with c | ⟨c, j, b, f⟩
  · simp only [bipList]
    have hH := coreH_len_le hm c
    have hL := coreL_len_le hm c
    split_ifs with he
    · simp only [List.length_append, List.length_map, padAList_length k c false le_rfl]; omega
    · simp only [List.length_append, List.length_map, padAList_length k c false (gap0_le m hm k c),
        padAList_length k c true le_rfl]
      unfold gap0; split_ifs <;> omega
  · cases f
    · simp only [bipList]; split_ifs <;> (simp; try omega)
    · simp only [bipList, List.length_singleton]; omega

/-- Computable decidability of list membership for any `DecidableEq` type. -/
def decListMem {α : Type*} [DecidableEq α] (a : α) : (l : List α) → Decidable (a ∈ l)
  | [] => isFalse (by simp)
  | x :: xs =>
      if h : a = x then isTrue (by simp [h])
      else match decListMem a xs with
        | isTrue hxs => isTrue (List.mem_cons_of_mem x hxs)
        | isFalse hxs => isFalse (by simp [h, hxs])

/-- The bipartite simple graph on `BipV m k`. -/
def bipGraph (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : SimpleGraph (BipV m k) where
  Adj u v := v ∈ bipList m hm k u
  symm u v h := (bipList_symm hm k u v).1 h
  loopless _ h := bipList_side_ne hm k h rfl

instance bipGraph_decidableRel (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    DecidableRel (bipGraph m hm k).Adj := fun u v =>
  decListMem v (bipList m hm k u)

theorem bipGraph_bipartite {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (u v : BipV m k)
    (h : (bipGraph m hm k).Adj u v) : bipSide u ≠ bipSide v :=
  bipList_side_ne hm k h

theorem bipGraph_degree_eq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (v : BipV m k) :
    (bipGraph m hm k).degree v = (bipList m hm k v).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup (bipList_nodup hm k v)]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, bipGraph]

theorem bipGraph_degree_le {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) (v : BipV m k) :
    (bipGraph m hm k).degree v ≤ 2 * k + 1 := by
  rw [bipGraph_degree_eq]; exact bipList_length_le hm hk v

/-- Strict preference profile on `bipGraph m hm k` derived from `bipList`. -/
def bipProfile (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : GraphProfile (bipGraph m hm k) where
  rank u v :=
    haveI : Decidable (v ∈ bipList m hm k u) := decListMem v (bipList m hm k u)
    if v ∈ bipList m hm k u then (bipList m hm k u).idxOf v + 1
    else (bipList m hm k u).length + 1
  rank_pos u v _ := by split_ifs <;> omega
  rank_le u v h := by
    have h' : v ∈ bipList m hm k u := h
    rw [bipGraph_degree_eq, if_pos h']
    exact List.idxOf_lt_length_of_mem h'
  rank_inj u v v' hv hv' heq := by
    have hv1 : v ∈ bipList m hm k u := hv
    have hv2 : v' ∈ bipList m hm k u := hv'
    rw [if_pos hv1, if_pos hv2] at heq
    have hidx : (bipList m hm k u).idxOf v = (bipList m hm k u).idxOf v' := by omega
    have hvlt := List.idxOf_lt_length_of_mem hv1
    have hvlt' := List.idxOf_lt_length_of_mem hv2
    rw [← List.getElem_idxOf hvlt, ← List.getElem_idxOf hvlt']
    congr 1
  rank_self u := by
    have hnot : u ∉ bipList m hm k u := (bipGraph m hm k).loopless u
    rw [bipGraph_degree_eq, if_neg hnot]

/-- Every pad pair `pA(c, j, b) ↔ pB(c, j, b)` is matched to itself. -/
def PadsMatched {m k : ℕ} (μ : Matching (BipV m k)) : Prop :=
  ∀ (c : Core m) (j : Fin (k - 1)) (b : Bool),
    μ.val (Sum.inr (c, j, b, false)) = Sum.inr (c, j, b, true)

theorem PadsMatched.apply_padB {m k : ℕ} {μ : Matching (BipV m k)} (hp : PadsMatched μ)
    (c : Core m) (j : Fin (k - 1)) (b : Bool) :
    μ.val (Sum.inr (c, j, b, true)) = Sum.inr (c, j, b, false) := by
  rw [← hp c j b, μ.2]

theorem PadsMatched.core_maps_core {m k : ℕ} {μ : Matching (BipV m k)} (hp : PadsMatched μ)
    (c : Core m) : ∃ d : Core m, μ.val (Sum.inl c) = Sum.inl d := by
  cases h : μ.val (Sum.inl c) with
  | inl d => exact ⟨d, rfl⟩
  | inr p =>
      rcases p with ⟨d, j, b, f⟩
      exfalso
      have hback : μ.val (Sum.inr (d, j, b, f)) = Sum.inl c := by rw [← h, μ.2]
      cases f
      · rw [hp d j b] at hback; cases hback
      · rw [hp.apply_padB d j b] at hback; cases hback

theorem rank_padA_padB {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (c : Core m) (j : Fin (k - 1)) (b : Bool) :
    (bipProfile m hm k).rank (Sum.inr (c, j, b, false)) (Sum.inr (c, j, b, true)) = 1 := by
  by_cases hp : padInList m hm k c j b = true <;> simp [bipProfile, bipList, hp]

theorem rank_padB_padA {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (c : Core m) (j : Fin (k - 1)) (b : Bool) :
    (bipProfile m hm k).rank (Sum.inr (c, j, b, true)) (Sum.inr (c, j, b, false)) = 1 := by
  simp [bipProfile, bipList]

theorem padsMatched_not_blocking_pad {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hp : PadsMatched μ) {u v : BipV m k}
    (hb : IsKBlockingPair (bipGraph m hm k) (bipProfile m hm k).rank k μ u v) :
    (∃ c : Core m, u = Sum.inl c) ∧ (∃ d : Core m, v = Sum.inl d) := by
  have no_pad : ∀ (c : Core m) (j : Fin (k - 1)) (b f : Bool) (w : BipV m k),
      ¬ IsKBlockingPair (bipGraph m hm k) (bipProfile m hm k).rank k μ (Sum.inr (c, j, b, f)) w := by
    intro c j b f w hbw
    have hpos := (bipProfile m hm k).rank_pos (Sum.inr (c, j, b, f)) w hbw.1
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

theorem padsMatched_preserved {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ μ' : Matching (BipV m k)} (hp : PadsMatched μ)
    (hstep : KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k μ μ') :
    PadsMatched μ' := by
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  rcases padsMatched_not_blocking_pad hm hk hp hb with ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
  rcases hp.core_maps_core c with ⟨c', hc'⟩
  rcases hp.core_maps_core d with ⟨d', hd'⟩
  intro e j b
  rw [blockingMove_apply_other μ _ _ (by simp) (by simp) (by rw [hc']; simp) (by rw [hd']; simp)]
  exact hp e j b

private theorem idxOf_map_inl {m k : ℕ} (w : Core m) :
    ∀ l : List (Core m), (l.map (Sum.inl : Core m → BipV m k)).idxOf (Sum.inl w) = l.idxOf w
  | [] => rfl
  | x :: xs => by
      by_cases h : x = w
      · subst h; simp
      · have h1 : (Sum.inl x == (Sum.inl w : BipV m k)) = false := by
          simp [BEq.beq, h]
        have h2 : (x == w) = false := by
          simp [BEq.beq, h]
        simp [List.idxOf_cons, h1, h2, idxOf_map_inl w xs]

/-- Exact rank of a high core neighbor `w ∈ coreH u`. -/
theorem rank_core_coreH {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {u w : Core m} (hw : w ∈ coreH m hm u) :
    (bipProfile m hm k).rank (Sum.inl u) (Sum.inl w) = (coreH m hm u).idxOf w + 1 := by
  have hmem : Sum.inl w ∈ bipList m hm k (Sum.inl u) := by
    simp only [bipList]; split_ifs <;> simp [hw]
  simp only [bipProfile, if_pos hmem]
  congr 1
  simp only [bipList]
  have hmap : Sum.inl w ∈ (coreH m hm u).map (Sum.inl : Core m → BipV m k) :=
    List.mem_map_of_mem hw
  split_ifs
  · rw [List.idxOf_append_of_mem hmap, idxOf_map_inl]
  · rw [List.append_assoc, List.append_assoc, List.idxOf_append_of_mem hmap, idxOf_map_inl]

/-- Exact rank of a low core neighbor `w ∈ coreL u`. -/
theorem rank_core_coreL {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {u w : Core m} (hw : w ∈ coreL m hm u) :
    (bipProfile m hm k).rank (Sum.inl u) (Sum.inl w) =
      (coreH m hm u).length + gap0 m hm k u + (coreL m hm u).idxOf w + 1 := by
  have hne : (coreL m hm u).isEmpty = false := by
    cases h : coreL m hm u with
    | nil => rw [h] at hw; cases hw
    | cons _ _ => rfl
  have hmem : Sum.inl w ∈ bipList m hm k (Sum.inl u) := by
    simp [bipList, hne, hw]
  simp only [bipProfile, if_pos hmem]
  congr 1
  simp only [bipList, hne, Bool.false_eq_true, ↓reduceIte]
  have hnotH : Sum.inl w ∉ (coreH m hm u).map (Sum.inl : Core m → BipV m k) := by
    simp only [List.mem_map, Sum.inl.injEq, exists_eq_right]
    intro hH; exact coreH_disjoint_coreL hm u w hH hw
  have hnotP : Sum.inl w ∉ padAList (m := m) k u false (gap0 m hm k u) := by
    simp [mem_padAList]
  have hnotHP : Sum.inl w ∉ (coreH m hm u).map Sum.inl ++ padAList k u false (gap0 m hm k u) := by
    simp [hnotH, hnotP]
  have hmapL : Sum.inl w ∈ (coreL m hm u).map (Sum.inl : Core m → BipV m k) :=
    List.mem_map_of_mem hw
  rw [List.append_assoc ((coreH m hm u).map Sum.inl ++ padAList k u false (gap0 m hm k u)),
      List.idxOf_append_of_notMem hnotHP, List.idxOf_append_of_mem hmapL,
      idxOf_map_inl, List.length_append, List.length_map,
      padAList_length k u false (gap0_le m hm k u)]

/-- Exact rank of being single for a core vertex `u`. -/
theorem rank_core_self {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (u : Core m) :
    (bipProfile m hm k).rank (Sum.inl u) (Sum.inl u) = (bipList m hm k (Sum.inl u)).length + 1 := by
  rw [(bipProfile m hm k).rank_self, bipGraph_degree_eq]

/-- Directed core firing condition: `u` is single, `v ∈ coreL u`, and `v` gains `≥ k` by taking `u`. -/
def CanFire (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (μ : Matching (BipV m k)) (u v : Core m) : Prop :=
  v ∈ coreL m hm u ∧
  μ.val (Sum.inl u) = Sum.inl u ∧
  (μ.val (Sum.inl v) = Sum.inl v ∨
    ∃ w ∈ coreL m hm v, μ.val (Sum.inl v) = Sum.inl w ∧
      ¬ ((coreH m hm v).length = 2 ∧ (coreL m hm v).length = 2 ∧
         (coreH m hm v).idxOf u = 1 ∧ (coreL m hm v).idxOf w = 0))

theorem canFire_imp_blocking {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} {u v : Core m} (hf : CanFire m hm μ u v) :
    IsKBlockingPair (bipGraph m hm k) (bipProfile m hm k).rank k μ (Sum.inl u) (Sum.inl v) := by
  rcases hf with ⟨hvL, huS, hvCond⟩
  have huH : u ∈ coreH m hm v := (mem_coreL_iff_mem_coreH hm u v).1 hvL
  have hneL : (coreL m hm u).isEmpty = false := by
    cases h : coreL m hm u with | nil => rw [h] at hvL; cases hvL | cons _ _ => rfl
  have hadj : (bipGraph m hm k).Adj (Sum.inl u) (Sum.inl v) := by
    change Sum.inl v ∈ bipList m hm k (Sum.inl u); simp [bipList, hneL, hvL]
  have hneq : μ.val (Sum.inl u) ≠ Sum.inl v := by
    rw [huS]; intro h; cases h; exact (bipGraph m hm k).loopless _ hadj
  refine ⟨hadj, hneq, ?_, ?_⟩
  · rw [huS, rank_core_coreL hm k hvL, rank_core_self hm k u]
    simp only [bipList, hneL, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_map,
      padAList_length k u false (gap0_le m hm k u), padAList_length k u true le_rfl]
    have hlt := List.idxOf_lt_length_of_mem hvL
    omega
  · rw [rank_core_coreH hm k huH]
    have hltH := List.idxOf_lt_length_of_mem huH
    rcases hvCond with hvS | ⟨w, hwL, hvw, hnotbad⟩
    · rw [hvS, rank_core_self hm k v]
      simp only [bipList]
      split_ifs
      · simp only [List.length_append, List.length_map, padAList_length k v false le_rfl]; omega
      · simp only [List.length_append, List.length_map, padAList_length k v false (gap0_le m hm k v),
          padAList_length k v true le_rfl]; omega
    · rw [hvw, rank_core_coreL hm k hwL]
      have hltL := List.idxOf_lt_length_of_mem hwL
      have hH2 := coreH_len_le hm v
      have hL2 := coreL_len_le hm v
      unfold gap0
      split_ifs with h22
      · rcases h22 with ⟨hh, hl⟩; omega
      · omega

theorem isKBlockingPair_iff_canFire {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (x y : BipV m k) :
    IsKBlockingPair (bipGraph m hm k) (bipProfile m hm k).rank k μ x y ↔
      ∃ u v : Core m, x = Sum.inl u ∧ y = Sum.inl v ∧
        (CanFire m hm μ u v ∨ CanFire m hm μ v u) := by
  constructor
  · intro hb
    rcases padsMatched_not_blocking_pad hm hk hp hb with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    refine ⟨u, v, rfl, rfl, ?_⟩
    have hadj : Sum.inl v ∈ bipList m hm k (Sum.inl u) := hb.1
    have hcore : v ∈ coreH m hm u ∨ v ∈ coreL m hm u := by
      simp only [bipList] at hadj
      split_ifs at hadj <;> simp [mem_padAList] at hadj
      · exact Or.inl hadj
      · exact hadj
    have check_dir : ∀ {a b : Core m}, b ∈ coreL m hm a →
        IsKBlockingPair (bipGraph m hm k) (bipProfile m hm k).rank k μ (Sum.inl a) (Sum.inl b) →
        CanFire m hm μ a b := by
      intro a b hbL hba
      have haH : a ∈ coreH m hm b := (mem_coreL_iff_mem_coreH hm a b).1 hbL
      have hga := hba.2.2.1; have hgb := hba.2.2.2
      rw [rank_core_coreL hm k hbL] at hga
      rw [rank_core_coreH hm k haH] at hgb
      have haS : μ.val (Sum.inl a) = Sum.inl a := by
        rcases hacc (Sum.inl a) with h | h
        · exact h
        · exfalso
          rcases hp.core_maps_core a with ⟨z, hz⟩
          rw [hz] at h hga
          have hzHL : z ∈ coreH m hm a ∨ z ∈ coreL m hm a := by
            change Sum.inl z ∈ bipList m hm k (Sum.inl a) at h
            simp only [bipList] at h; split_ifs at h <;> simp [mem_padAList] at h
            · exact Or.inl h
            · exact h
          rcases hzHL with hzH | hzL
          · rw [rank_core_coreH hm k hzH] at hga
            have := List.idxOf_lt_length_of_mem hzH; omega
          · rw [rank_core_coreL hm k hzL] at hga
            have := List.idxOf_lt_length_of_mem hzL
            have := coreL_len_le hm a; omega
      refine ⟨hbL, haS, ?_⟩
      rcases hacc (Sum.inl b) with hbS | hbAdj
      · exact Or.inl hbS
      · rcases hp.core_maps_core b with ⟨w, hw⟩
        rw [hw] at hbAdj hgb
        have hwHL : w ∈ coreH m hm b ∨ w ∈ coreL m hm b := by
          change Sum.inl w ∈ bipList m hm k (Sum.inl b) at hbAdj
          simp only [bipList] at hbAdj; split_ifs at hbAdj <;> simp [mem_padAList] at hbAdj
          · exact Or.inl hbAdj
          · exact hbAdj
        rcases hwHL with hwH | hwL
        · exfalso; rw [rank_core_coreH hm k hwH] at hgb
          have := List.idxOf_lt_length_of_mem hwH
          have := coreH_len_le hm b; omega
        · right; refine ⟨w, hwL, hw, ?_⟩
          rw [rank_core_coreL hm k hwL] at hgb
          rintro ⟨hh, hl, h1, h0⟩
          unfold gap0 at hgb; simp only [hh, hl, and_self, ↓reduceIte] at hgb
          omega
    rcases hcore with hvH | hvL
    · right
      exact check_dir ((mem_coreL_iff_mem_coreH hm v u).2 hvH)
        ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩
    · left; exact check_dir hvL hb
  · rintro ⟨u, v, rfl, rfl, hf | hf⟩
    · exact canFire_imp_blocking hm hk hf
    · have hb := canFire_imp_blocking hm hk hf
      exact ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩

theorem blockingMove_symm {α : Type*} [DecidableEq α] (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2])) := by
  ext x
  change blockingMoveFun μ i j x = blockingMoveFun μ j i x
  unfold blockingMoveFun
  by_cases hxi : x = i
  · subst hxi; simp [hij]
  by_cases hxj : x = j
  · subst hxj; simp [hij.symm]
  simp [hxi, hxj, or_comm]

/-- Build a full matching on `BipV m k` from an involution on `Core m`, pairing all pads. -/
def mkCoreMatching {m k : ℕ} (f : Core m → Core m) (hinv : Function.Involutive f) :
    Matching (BipV m k) :=
  let g : BipV m k → BipV m k := fun
    | .inl c => .inl (f c)
    | .inr (c, j, b, fl) => .inr (c, j, b, !fl)
  have hg : Function.Involutive g := by
    intro x; rcases x with c | ⟨c, j, b, fl⟩
    · simp [g, hinv c]
    · simp [g]
  ⟨hg.toPerm _, hg⟩

@[simp] theorem mkCoreMatching_inl {m k : ℕ} (f : Core m → Core m) (hinv : Function.Involutive f)
    (c : Core m) : (mkCoreMatching (k := k) f hinv).val (Sum.inl c) = Sum.inl (f c) := rfl

theorem mkCoreMatching_padsMatched {m k : ℕ} (f : Core m → Core m) (hinv : Function.Involutive f) :
    PadsMatched (mkCoreMatching (k := k) f hinv) := fun _ _ _ => rfl

theorem mkCoreMatching_isAcceptable {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (f : Core m → Core m) (hinv : Function.Involutive f)
    (hcore : ∀ c, f c = c ∨ f c ∈ coreH m hm c ∨ f c ∈ coreL m hm c) :
    IsAcceptable (bipGraph m hm k) (mkCoreMatching (k := k) f hinv) := by
  intro x
  rcases x with c | ⟨c, j, b, fl⟩
  · simp only [mkCoreMatching_inl]
    rcases hcore c with h | h | h
    · left; rw [h]
    · right; change Sum.inl (f c) ∈ bipList m hm k (Sum.inl c)
      simp only [bipList]; split_ifs <;> simp [h]
    · right; change Sum.inl (f c) ∈ bipList m hm k (Sum.inl c)
      have hne : (coreL m hm c).isEmpty = false := by
        cases hl : coreL m hm c with | nil => rw [hl] at h; cases h | cons _ _ => rfl
      simp [bipList, hne, h]
  · right
    cases fl
    · change Sum.inr (c, j, b, true) ∈ bipList m hm k (Sum.inr (c, j, b, false))
      simp only [bipList]; split_ifs <;> simp
    · change Sum.inr (c, j, b, false) ∈ bipList m hm k (Sum.inr (c, j, b, true))
      simp [bipList]

/-- Helper: every `KBlockingStep` from a `PadsMatched` matching arises from a directed `CanFire u v`. -/
theorem kBlockingStep_iff_canFire {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ μ' : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ) :
    KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k μ μ' ↔
      ∃ (u v : Core m) (hf : CanFire m hm μ u v),
        μ' = blockingMove μ
          ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
          (canFire_imp_blocking hm hk hf).2.1 := by
  constructor
  · rintro ⟨_, x, y, hb, rfl⟩
    rw [isKBlockingPair_iff_canFire hm hk hacc hp] at hb
    rcases hb with ⟨u, v, rfl, rfl, hf | hf⟩
    · exact ⟨u, v, hf, rfl⟩
    · refine ⟨v, u, hf, ?_⟩
      exact blockingMove_symm μ _ _
  · rintro ⟨u, v, hf, rfl⟩
    exact ⟨hacc, Sum.inl u, Sum.inl v, canFire_imp_blocking hm hk hf, rfl⟩

/-- Helper: `IsKStable` under `PadsMatched` and `IsAcceptable` iff no `CanFire u v` holds. -/
theorem isKStable_iff_no_canFire {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ) :
    IsKStable (bipGraph m hm k) (bipProfile m hm k).rank k μ ↔
      ∀ u v : Core m, ¬ CanFire m hm μ u v := by
  constructor
  · intro hs u v hf
    exact hs.2 (Sum.inl u) (Sum.inl v) (canFire_imp_blocking hm hk hf)
  · intro hno
    refine ⟨hacc, fun x y hb => ?_⟩
    rw [isKBlockingPair_iff_canFire hm hk hacc hp] at hb
    rcases hb with ⟨u, v, _, _, hf | hf⟩
    · exact hno u v hf
    · exact hno v u hf

end Roommates.Convergence.BipExp
