import RoommatesGraph.TreewidthCodegree

/-!
# Connected `C_4`-free outerplanar graph with `K(G) = 4` (Theorem 49)

Explicit `207`-vertex connected `C_4`-free outerplanar graph `OuterC4FreeK4.G` (`Δ(G) = 7`,
`243` edges), narrowing `max_{C_4-free outerplanar} K(G)` and `max_{tw ≤ 2, C_4-free} K(G)` from
`[3, 5]` (Theorem 48) to `{4, 5}` and strictly separating `C_4`-free outerplanar (`≥ 4`) from
`C_4`-free chordal (`= 3`).
-/

namespace Roommates

namespace OuterC4FreeK4

/-- Ordered list of the `19` internal edges `(a, b)` (`a < b`) of the `17`-vertex `C_4`-free
outerplanar `3`-blocker gadget `gad17_r0`, numbered in exact outerplanar circular order `0..16`:
- `0`: root (`v3`), with leaves `1, 2`;
- `3`: `v4`, with leaves `4, 5`;
- `6`: `v5`;
- `7`: `v6`, with leaves `8, 9`;
- `10`: `v0`, with leaves `11, 12`;
- `13`: `v1`;
- `14`: `v2`, with leaves `15, 16`. -/
def gadAdjList : List (Fin 17 × Fin 17) :=
  [ (0, 1), (0, 2), (0, 3), (0, 6), (0, 13), (0, 14),
    (3, 4), (3, 5), (3, 6),
    (6, 7),
    (7, 8), (7, 9), (7, 10),
    (10, 11), (10, 12), (10, 13),
    (13, 14),
    (14, 15), (14, 16) ]

/-- Internal adjacency predicate on `Fin 17`. -/
def gadAdj (u v : Fin 17) : Bool :=
  gadAdjList.contains (u, v) || gadAdjList.contains (v, u)

/-- Internal preference list of each gadget vertex `u : Fin 17` (ordered from rank `1` upward;
for the root `0`, the external neighbor `core c` comes after the `6` internal neighbors at rank
`7`). -/
def gadPrefs (u : Fin 17) : List (Fin 17) :=
  match u.val with
  | 0  => [6, 3, 13, 14, 1, 2]
  | 1  => [0]
  | 2  => [0]
  | 3  => [0, 4, 5, 6]
  | 4  => [3]
  | 5  => [3]
  | 6  => [0, 3, 7]
  | 7  => [10, 8, 9, 6]
  | 8  => [7]
  | 9  => [7]
  | 10 => [7, 11, 12, 13]
  | 11 => [10]
  | 12 => [10]
  | 13 => [0, 10, 14]
  | 14 => [0, 15, 16, 13]
  | 15 => [14]
  | 16 => [14]
  | _  => []

private lemma gadAdjList_lt : ∀ p ∈ gadAdjList, p.1 < p.2 := by
  have h : gadAdjList.all (fun p ↦ decide (p.1 < p.2)) = true := rfl
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private lemma gadAdjList_noncrossing :
    ∀ p ∈ gadAdjList, ∀ q ∈ gadAdjList,
      ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) := by
  have h : gadAdjList.all (fun p ↦ gadAdjList.all (fun q ↦
      decide (¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)))) = true := rfl
  intro p hp q hq
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq)

private lemma gadAdj_symm (u v : Fin 17) : gadAdj u v = gadAdj v u := by
  simp only [gadAdj, Bool.or_comm]

private lemma gadAdj_irrefl : ∀ u : Fin 17, gadAdj u u = false := by decide

private lemma gadAdj_of_lt {u v : Fin 17} (huv : u < v) (h : gadAdj u v = true) :
    (u, v) ∈ gadAdjList := by
  simp only [gadAdj, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h1 | h2
  · exact h1
  · exfalso
    have hlt := gadAdjList_lt (v, u) h2
    exact lt_asymm huv hlt

private lemma gadAdj_noncrossing {a b c d : Fin 17}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ¬ (gadAdj a c = true ∧ gadAdj b d = true) := by
  rintro ⟨hac, hbd⟩
  have h1 := gadAdj_of_lt (lt_trans hab hbc) hac
  have h2 := gadAdj_of_lt (lt_trans hbc hcd) hbd
  exact gadAdjList_noncrossing (a, c) h1 (b, d) h2 ⟨hab, hbc, hcd⟩

private lemma gadPrefs_nodup : ∀ u : Fin 17, (gadPrefs u).Nodup := by decide

private lemma mem_gadPrefs_iff : ∀ u v : Fin 17, v ∈ gadPrefs u ↔ gadAdj u v = true := by decide

private lemma gadAdj_common_le_one_bool :
    ((List.finRange 17).all fun u ↦ (List.finRange 17).all fun v ↦
      if u = v then true else ((gadPrefs u).filter fun w ↦ gadAdj v w).length ≤ 1) = true := rfl

private lemma gadAdj_c4free {u v w₁ w₂ : Fin 17} (huv : u ≠ v)
    (hu₁ : gadAdj u w₁ = true) (hv₁ : gadAdj v w₁ = true)
    (hu₂ : gadAdj u w₂ = true) (hv₂ : gadAdj v w₂ = true) : w₁ = w₂ := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp gadAdj_common_le_one_bool u
    (List.mem_finRange u)) v (List.mem_finRange v)
  simp only [huv, ↓reduceIte, decide_eq_true_eq] at h1
  let L := (gadPrefs u).filter fun w ↦ gadAdj v w
  have hmem₁ : w₁ ∈ L := List.mem_filter.mpr ⟨(mem_gadPrefs_iff u w₁).mpr hu₁, hv₁⟩
  have hmem₂ : w₂ ∈ L := List.mem_filter.mpr ⟨(mem_gadPrefs_iff u w₂).mpr hu₂, hv₂⟩
  have hlen : L.length ≤ 1 := h1
  cases hL : L with
  | nil => rw [hL] at hmem₁; exact absurd hmem₁ (List.not_mem_nil)
  | cons a t =>
    rw [hL] at hlen hmem₁ hmem₂
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hmem₁ hmem₂
      exact hmem₁.trans hmem₂.symm
    | cons b t' => simp at hlen

private lemma gadPrefs_len_le : ∀ u : Fin 17, (gadPrefs u).length ≤ 6 := by decide

/-- Vertex type of the `207`-vertex connected `C_4`-free outerplanar graph `OuterC4FreeK4.G`
with `Δ(G) = 7` and `K(G) = 4`: a `3`-cycle `core c` (`c : Fin 3`) with `4` disjoint copies of
the `17`-vertex gadget `gad17_r0` attached to each core vertex. -/
inductive V where
  | core (c : Fin 3)
  | gad (c : Fin 3) (g : Fin 4) (u : Fin 17)
  deriving DecidableEq

/-- Exact outerplanar circular-order bijection `V ≃ Fin 207` (`69 = 1 + 4 * 17`, `3 * 69 = 207`). -/
def posEquiv : V ≃ Fin 207 where
  toFun
    | .core c => ⟨69 * c.val, by omega⟩
    | .gad c g u => ⟨69 * c.val + 1 + 17 * g.val + u.val, by omega⟩
  invFun x :=
    let c : Fin 3 := ⟨x.val / 69, by omega⟩
    let r : ℕ := x.val % 69
    if hr : r = 0 then
      .core c
    else
      .gad c ⟨(r - 1) / 17, by omega⟩ ⟨(r - 1) % 17, by omega⟩
  left_inv v := by
    cases v with
    | core c =>
      have hdiv : 69 * c.val / 69 = c.val := by omega
      have hmod : 69 * c.val % 69 = 0 := by omega
      simp only [hmod, ↓reduceDIte]
      congr 1; exact Fin.ext hdiv
    | gad c g u =>
      have hdiv : (69 * c.val + 1 + 17 * g.val + u.val) / 69 = c.val := by omega
      have hmod : (69 * c.val + 1 + 17 * g.val + u.val) % 69 = 1 + 17 * g.val + u.val := by omega
      have hne : (69 * c.val + 1 + 17 * g.val + u.val) % 69 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      have hg : ((69 * c.val + 1 + 17 * g.val + u.val) % 69 - 1) / 17 = g.val := by omega
      have hu : ((69 * c.val + 1 + 17 * g.val + u.val) % 69 - 1) % 17 = u.val := by omega
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hg
      · exact Fin.ext hu
  right_inv x := by
    dsimp only
    by_cases hr : x.val % 69 = 0
    · simp only [hr, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
    · simp only [hr, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)

instance : Nonempty V := ⟨.core 0⟩

instance : Fintype V := Fintype.ofEquiv (Fin 207) posEquiv.symm

theorem card_V : Fintype.card V = 207 := by
  rw [Fintype.card_congr posEquiv, Fintype.card_fin]

/-- Adjacency of `OuterC4FreeK4.G`. -/
def adj : V → V → Prop
  | .core c₁, .core c₂ => c₁ ≠ c₂
  | .core c₁, .gad c₂ _ u => c₁ = c₂ ∧ u = 0
  | .gad c₁ _ u, .core c₂ => c₁ = c₂ ∧ u = 0
  | .gad c₁ g₁ u, .gad c₂ g₂ v => c₁ = c₂ ∧ g₁ = g₂ ∧ gadAdj u v = true

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance

/-- The `207`-vertex `C_4`-free outerplanar graph `OuterC4FreeK4.G`. -/
def G : SimpleGraph V where
  Adj := adj
  symm := by
    intro x y h
    cases x <;> cases y <;> simp only [adj] at h ⊢
    · exact h.symm
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · rcases h with ⟨rfl, rfl, hadj⟩
      exact ⟨rfl, rfl, by rw [gadAdj_symm]; exact hadj⟩
  loopless := by
    intro x h
    cases x <;> simp only [adj] at h
    · exact h rfl
    · rcases h with ⟨_, _, hadj⟩
      rw [gadAdj_irrefl] at hadj
      exact Bool.false_ne_true hadj

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel adj)

private lemma fin_cast_val {n m : ℕ} (h : n = m) (x : Fin n) :
    ((Equiv.cast (congrArg Fin h)) x).val = x.val := by
  cases h; rfl

private lemma cast_posEquiv_lt {x y : V}
    (h : (posEquiv.trans (Equiv.cast (congrArg Fin card_V.symm))) x <
         (posEquiv.trans (Equiv.cast (congrArg Fin card_V.symm))) y) :
    (posEquiv x).val < (posEquiv y).val := by
  rw [Equiv.trans_apply, Equiv.trans_apply, Fin.lt_def,
      fin_cast_val card_V.symm, fin_cast_val card_V.symm] at h
  exact h

/-- `OuterC4FreeK4.G` is outerplanar, witnessed by `posEquiv : V ≃ Fin 207`. -/
theorem isOuterplanar_G : IsOuterplanar G := by
  refine ⟨posEquiv.trans (Equiv.cast (congrArg Fin card_V.symm)), ?_⟩
  intro a b c d hab0 hbc0 hcd0 ⟨hac, hbd⟩
  have hab := cast_posEquiv_lt hab0
  have hbc := cast_posEquiv_lt hbc0
  have hcd := cast_posEquiv_lt hcd0
  clear hab0 hbc0 hcd0
  cases a with
  | core c₁ =>
    cases c with
    | core c₂ =>
      simp only [G, adj] at hac
      cases b with
      | core cb =>
        cases d with
        | core cd => dsimp [posEquiv] at hab hbc hcd; omega
        | gad cd gd ud =>
          simp only [G, adj] at hbd; rcases hbd with ⟨rfl, rfl⟩
          dsimp [posEquiv] at hab hbc hcd; omega
      | gad cb gb ub =>
        cases d with
        | core cd =>
          simp only [G, adj] at hbd; rcases hbd with ⟨rfl, rfl⟩
          dsimp [posEquiv] at hab hbc hcd; omega
        | gad cd gd ud =>
          simp only [G, adj] at hbd; rcases hbd with ⟨rfl, rfl, _⟩
          dsimp [posEquiv] at hab hbc hcd
          rcases lt_or_ge cb.val c₂.val with h | h <;> omega
    | gad c₂ g₂ u₂ =>
      simp only [G, adj] at hac; rcases hac with ⟨rfl, rfl⟩
      cases b with
      | core cb => dsimp [posEquiv] at hab hbc; omega
      | gad cb gb ub =>
        cases d with
        | core cd =>
          simp only [G, adj] at hbd; rcases hbd with ⟨rfl, rfl⟩
          dsimp [posEquiv] at hab hbc hcd; omega
        | gad cd gd ud =>
          simp only [G, adj] at hbd; rcases hbd with ⟨rfl, rfl, _⟩
          dsimp [posEquiv] at hab hbc hcd
          rcases lt_or_ge cb.val c₁.val with h | h
          · omega
          · rcases lt_or_ge c₁.val cb.val with h2 | h2
            · omega
            · rcases lt_or_ge gb.val g₂.val with h3 | h3 <;> omega
  | gad c₁ g₁ u₁ =>
    cases c with
    | core c₂ =>
      simp only [G, adj] at hac; rcases hac with ⟨rfl, rfl⟩
      dsimp [posEquiv] at hab hbc; omega
    | gad c₂ g₂ u₂ =>
      simp only [G, adj] at hac; rcases hac with ⟨rfl, rfl, hadj₁⟩
      cases b with
      | core cb =>
        dsimp [posEquiv] at hab hbc
        rcases lt_or_ge cb.val c₁.val with h | h <;> omega
      | gad cb gb ub =>
        cases d with
        | core cd =>
          simp only [G, adj] at hbd; rcases hbd with ⟨rfl, rfl⟩
          dsimp [posEquiv] at hab hbc hcd; omega
        | gad cd gd ud =>
          simp only [G, adj] at hbd; rcases hbd with ⟨rfl, rfl, hadj₂⟩
          dsimp [posEquiv] at hab hbc hcd
          have hcb : cb = c₁ := Fin.ext (by omega)
          have hgb : gb = g₁ := Fin.ext (by omega)
          subst hcb; subst hgb
          exact gadAdj_noncrossing (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
            (Fin.mk_lt_mk.mpr (by omega)) ⟨hadj₁, hadj₂⟩

/-- `OuterC4FreeK4.G` is `C_4`-free (`CodegreeLe G 1`). -/
theorem codegreeLe_one_G : CodegreeLe G 1 := by
  intro x y hxy
  rw [Finset.card_le_one]
  intro w₁ hw₁ w₂ hw₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
  rcases hw₁ with ⟨hx₁, hy₁⟩
  rcases hw₂ with ⟨hx₂, hy₂⟩
  cases x with
  | core c₁ =>
    cases y with
    | core c₂ =>
      have hcne : c₁ ≠ c₂ := fun h ↦ hxy (congrArg V.core h)
      cases w₁ with
      | core cw₁ =>
        cases w₂ with
        | core cw₂ =>
          simp only [G, adj] at hx₁ hy₁ hx₂ hy₂
          congr 1; fin_cases c₁ <;> fin_cases c₂ <;> fin_cases cw₁ <;> fin_cases cw₂ <;> simp_all
        | gad cw₂ gw₂ uw₂ =>
          simp only [G, adj] at hx₂ hy₂; exact absurd (hx₂.1.trans hy₂.1.symm) hcne
      | gad cw₁ gw₁ uw₁ =>
        simp only [G, adj] at hx₁ hy₁; exact absurd (hx₁.1.trans hy₁.1.symm) hcne
    | gad c₂ g₂ u₂ =>
      cases w₁ with
      | core cw₁ =>
        simp only [G, adj] at hx₁ hy₁
        rcases hy₁ with ⟨rfl, rfl⟩
        cases w₂ with
        | core cw₂ =>
          simp only [G, adj] at hy₂; rw [hy₂.1]
        | gad cw₂ gw₂ uw₂ =>
          simp only [G, adj] at hx₂ hy₂
          rcases hx₂ with ⟨rfl, rfl⟩
          exact absurd hy₂.1.symm hx₁
      | gad cw₁ gw₁ uw₁ =>
        simp only [G, adj] at hx₁ hy₁
        rcases hx₁ with ⟨rfl, rfl⟩; rcases hy₁ with ⟨rfl, rfl, _⟩
        cases w₂ with
        | core cw₂ =>
          simp only [G, adj] at hx₂ hy₂
          exact absurd hy₂.1 hx₂
        | gad cw₂ gw₂ uw₂ =>
          simp only [G, adj] at hx₂ hy₂
          rcases hx₂ with ⟨rfl, rfl⟩; rcases hy₂ with ⟨_, rfl, _⟩; rfl
  | gad c₁ g₁ u₁ =>
    cases y with
    | core c₂ =>
      cases w₁ with
      | core cw₁ =>
        simp only [G, adj] at hx₁ hy₁
        rcases hx₁ with ⟨rfl, rfl⟩
        cases w₂ with
        | core cw₂ =>
          simp only [G, adj] at hx₂; rw [hx₂.1]
        | gad cw₂ gw₂ uw₂ =>
          simp only [G, adj] at hx₂ hy₂
          rcases hy₂ with ⟨rfl, rfl⟩
          exact absurd hx₂.1 hy₁.symm
      | gad cw₁ gw₁ uw₁ =>
        simp only [G, adj] at hx₁ hy₁
        rcases hy₁ with ⟨rfl, rfl⟩; rcases hx₁ with ⟨rfl, rfl, _⟩
        cases w₂ with
        | core cw₂ =>
          simp only [G, adj] at hx₂ hy₂
          exact absurd hx₂.1 hy₂
        | gad cw₂ gw₂ uw₂ =>
          simp only [G, adj] at hx₂ hy₂
          rcases hy₂ with ⟨rfl, rfl⟩; rcases hx₂ with ⟨_, rfl, _⟩; rfl
    | gad c₂ g₂ u₂ =>
      cases w₁ with
      | core cw₁ =>
        simp only [G, adj] at hx₁ hy₁
        rcases hx₁ with ⟨rfl, rfl⟩; rcases hy₁ with ⟨rfl, rfl⟩
        cases w₂ with
        | core cw₂ =>
          simp only [G, adj] at hx₂; rw [hx₂.1]
        | gad cw₂ gw₂ uw₂ =>
          simp only [G, adj] at hx₂ hy₂
          rcases hx₂ with ⟨rfl, rfl, _⟩; rcases hy₂ with ⟨_, rfl, _⟩
          exact absurd rfl hxy
      | gad cw₁ gw₁ uw₁ =>
        simp only [G, adj] at hx₁ hy₁
        rcases hx₁ with ⟨rfl, rfl, hadj₁⟩; rcases hy₁ with ⟨rfl, rfl, hadj₂⟩
        have hune : u₁ ≠ u₂ := fun h ↦ hxy (by rw [h])
        cases w₂ with
        | core cw₂ =>
          simp only [G, adj] at hx₂ hy₂
          exact absurd (hx₂.2.trans hy₂.2.symm) hune
        | gad cw₂ gw₂ uw₂ =>
          simp only [G, adj] at hx₂ hy₂
          rcases hx₂ with ⟨rfl, rfl, hadj₃⟩; rcases hy₂ with ⟨_, _, hadj₄⟩
          congr 1
          exact gadAdj_c4free hune hadj₁ hadj₂ hadj₃ hadj₄

/-- Every vertex in a gadget reaches the gadget root `0`. -/
private lemma gad_reachable_zero (c : Fin 3) (g : Fin 4) (u : Fin 17) :
    G.Reachable (.gad c g u) (.gad c g 0) := by
  have hstep : ∀ a b : Fin 17, gadAdj a b = true → G.Reachable (.gad c g a) (.gad c g b) :=
    fun a b hab ↦ SimpleGraph.Adj.reachable ⟨rfl, rfl, hab⟩
  fin_cases u
  · exact SimpleGraph.Reachable.refl _
  · exact hstep 1 0 (by decide)
  · exact hstep 2 0 (by decide)
  · exact hstep 3 0 (by decide)
  · exact (hstep 4 3 (by decide)).trans (hstep 3 0 (by decide))
  · exact (hstep 5 3 (by decide)).trans (hstep 3 0 (by decide))
  · exact hstep 6 0 (by decide)
  · exact (hstep 7 6 (by decide)).trans (hstep 6 0 (by decide))
  · exact (hstep 8 7 (by decide)).trans ((hstep 7 6 (by decide)).trans (hstep 6 0 (by decide)))
  · exact (hstep 9 7 (by decide)).trans ((hstep 7 6 (by decide)).trans (hstep 6 0 (by decide)))
  · exact (hstep 10 13 (by decide)).trans (hstep 13 0 (by decide))
  · exact (hstep 11 10 (by decide)).trans ((hstep 10 13 (by decide)).trans (hstep 13 0 (by decide)))
  · exact (hstep 12 10 (by decide)).trans ((hstep 10 13 (by decide)).trans (hstep 13 0 (by decide)))
  · exact hstep 13 0 (by decide)
  · exact hstep 14 0 (by decide)
  · exact (hstep 15 14 (by decide)).trans (hstep 14 0 (by decide))
  · exact (hstep 16 14 (by decide)).trans (hstep 14 0 (by decide))

theorem connected_G : G.Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have hto0 : ∀ v : V, G.Reachable v (.core 0) := by
    intro v
    cases v with
    | core c =>
      by_cases hc : c = 0
      · subst hc; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable hc
    | gad c g u =>
      have h1 : G.Reachable (.gad c g u) (.core c) :=
        (gad_reachable_zero c g u).trans (SimpleGraph.Adj.reachable ⟨rfl, rfl⟩)
      by_cases hc : c = 0
      · subst hc; exact h1
      · exact h1.trans (SimpleGraph.Adj.reachable hc)
  exact (hto0 x).trans (hto0 y).symm

/-- Strict ranking function on `OuterC4FreeK4.G`. -/
def rank : V → V → ℕ
  | .core c, .core c' =>
      if c' = c then 7
      else if c' = c + 1 then 1
      else 4
  | .core c, .gad c' g u =>
      if c = c' ∧ u = 0 then
        if g.val < 2 then g.val + 2 else g.val + 3
      else 0
  | .gad c _ u, .core c' =>
      if c = c' ∧ u = 0 then 7 else 0
  | .gad c g u, .gad c' g' v =>
      if c = c' ∧ g = g' then
        if u = v then
          if u = 0 then 8 else (gadPrefs u).length + 1
        else
          (gadPrefs u).idxOf v + 1
      else 0

private lemma idxOf_lt_length {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∈ l) : l.idxOf x < l.length :=
  List.idxOf_lt_length_iff.mpr hx

private lemma idxOf_inj {α : Type*} [DecidableEq α] {l : List α}
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (h : l.idxOf x = l.idxOf y) : x = y := by
  have hx' := List.getElem_idxOf (l := l) (a := x) (idxOf_lt_length hx)
  have hy' := List.getElem_idxOf (l := l) (a := y) (idxOf_lt_length hy)
  rw [← hx', ← hy']
  congr 1

private lemma idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {i : ℕ} (hi : i < l.length), l.idxOf l[i] = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: t, hnd, 0, _ => by simp
  | a :: t, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hlt : i < t.length := Nat.lt_of_succ_lt_succ hi
    have hmem : t[i] ∈ t := List.getElem_mem hlt
    have hne : a ≠ t[i] := fun h ↦ hnd.1 (h ▸ hmem)
    simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne]
    exact congrArg Nat.succ (idxOf_getElem_of_nodup hnd.2 hlt)

private lemma exists_idxOf_eq {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {i : ℕ} (hi : i < l.length) : ∃ x ∈ l, l.idxOf x = i :=
  ⟨l[i], List.getElem_mem hi, idxOf_getElem_of_nodup hnd hi⟩

/-- Strict preference profile on `OuterC4FreeK4.G` with no `3`-stable matching. -/
def profile : GraphProfile G :=
  GraphProfile.ofSurj rank
    (fun i ↦ by
      cases i with
      | core c => simp [rank]
      | gad c g u => simp only [rank, and_self, ↓reduceIte]; split_ifs <;> omega)
    (fun i j hij ↦ by
      cases i with
      | core c =>
        cases j with
        | core c' =>
          simp only [G, adj] at hij
          simp only [rank, Ne.symm hij, ↓reduceIte]; split_ifs <;> omega
        | gad c' g u =>
          simp only [G, adj] at hij
          rcases hij with ⟨rfl, rfl⟩
          simp only [rank, and_self, ↓reduceIte]; split_ifs <;> omega
      | gad c g u =>
        cases j with
        | core c' =>
          simp only [G, adj] at hij
          rcases hij with ⟨rfl, rfl⟩
          simp [rank]
        | gad c' g' v =>
          simp only [G, adj] at hij
          rcases hij with ⟨rfl, rfl, hadj⟩
          have hne : u ≠ v := by rintro rfl; rw [gadAdj_irrefl] at hadj; exact Bool.false_ne_true hadj
          simp only [rank, and_self, ↓reduceIte, hne]; omega)
    (fun i j hij ↦ by
      cases i with
      | core c =>
        cases j with
        | core c' =>
          simp only [G, adj] at hij
          simp only [rank, ↓reduceIte, Ne.symm hij]; split_ifs <;> omega
        | gad c' g u =>
          simp only [G, adj] at hij
          rcases hij with ⟨rfl, rfl⟩
          simp only [rank, and_self, ↓reduceIte]; split_ifs <;> omega
      | gad c g u =>
        cases j with
        | core c' =>
          simp only [G, adj] at hij
          rcases hij with ⟨rfl, rfl⟩
          simp [rank]
        | gad c' g' v =>
          simp only [G, adj] at hij
          rcases hij with ⟨rfl, rfl, hadj⟩
          have hne : u ≠ v := by rintro rfl; rw [gadAdj_irrefl] at hadj; exact Bool.false_ne_true hadj
          have hmem : v ∈ gadPrefs u := (mem_gadPrefs_iff u v).mpr hadj
          have hlt : (gadPrefs u).idxOf v < (gadPrefs u).length := idxOf_lt_length hmem
          simp only [rank, and_self, ↓reduceIte, hne]
          split_ifs with hu0
          · subst hu0; have hlen0 : (gadPrefs 0).length = 6 := rfl; omega
          · omega)
    (fun i j j' hij hij' heq ↦ by
      cases i with
      | core c =>
        cases j with
        | core c₁ =>
          cases j' with
          | core c₂ =>
            simp only [G, adj] at hij hij'
            simp only [rank, Ne.symm hij, Ne.symm hij', ↓reduceIte] at heq
            fin_cases c <;> fin_cases c₁ <;> fin_cases c₂ <;> simp_all
          | gad c₂ g₂ u₂ =>
            simp only [G, adj] at hij hij'
            rcases hij' with ⟨rfl, rfl⟩
            simp only [rank, Ne.symm hij, and_self, ↓reduceIte] at heq
            split_ifs at heq <;> omega
        | gad c₁ g₁ u₁ =>
          cases j' with
          | core c₂ =>
            simp only [G, adj] at hij hij'
            rcases hij with ⟨rfl, rfl⟩
            simp only [rank, Ne.symm hij', and_self, ↓reduceIte] at heq
            split_ifs at heq <;> omega
          | gad c₂ g₂ u₂ =>
            simp only [G, adj] at hij hij'
            rcases hij with ⟨rfl, rfl⟩; rcases hij' with ⟨rfl, rfl⟩
            simp only [rank, and_self, ↓reduceIte] at heq
            congr 1; exact Fin.ext (by split_ifs at heq <;> omega)
      | gad c g u =>
        cases j with
        | core c₁ =>
          cases j' with
          | core c₂ =>
            simp only [G, adj] at hij hij'
            rcases hij with ⟨rfl, rfl⟩; rcases hij' with ⟨rfl, _⟩; rfl
          | gad c₂ g₂ v₂ =>
            simp only [G, adj] at hij hij'
            rcases hij with ⟨rfl, rfl⟩; rcases hij' with ⟨rfl, rfl, hadj₂⟩
            have hne : (0 : Fin 17) ≠ v₂ := by rintro rfl; rw [gadAdj_irrefl] at hadj₂; exact Bool.false_ne_true hadj₂
            have hlt : (gadPrefs 0).idxOf v₂ < (gadPrefs 0).length :=
              idxOf_lt_length ((mem_gadPrefs_iff 0 v₂).mpr hadj₂)
            have hlen0 : (gadPrefs 0).length = 6 := rfl
            simp only [rank, and_self, ↓reduceIte, hne] at heq
            omega
        | gad c₁ g₁ v₁ =>
          cases j' with
          | core c₂ =>
            simp only [G, adj] at hij hij'
            rcases hij with ⟨rfl, rfl, hadj₁⟩; rcases hij' with ⟨rfl, rfl⟩
            have hne : (0 : Fin 17) ≠ v₁ := by rintro rfl; rw [gadAdj_irrefl] at hadj₁; exact Bool.false_ne_true hadj₁
            have hlt : (gadPrefs 0).idxOf v₁ < (gadPrefs 0).length :=
              idxOf_lt_length ((mem_gadPrefs_iff 0 v₁).mpr hadj₁)
            have hlen0 : (gadPrefs 0).length = 6 := rfl
            simp only [rank, and_self, ↓reduceIte, hne] at heq
            omega
          | gad c₂ g₂ v₂ =>
            simp only [G, adj] at hij hij'
            rcases hij with ⟨rfl, rfl, hadj₁⟩; rcases hij' with ⟨rfl, rfl, hadj₂⟩
            have hne₁ : u ≠ v₁ := by rintro rfl; rw [gadAdj_irrefl] at hadj₁; exact Bool.false_ne_true hadj₁
            have hne₂ : u ≠ v₂ := by rintro rfl; rw [gadAdj_irrefl] at hadj₂; exact Bool.false_ne_true hadj₂
            simp only [rank, and_self, ↓reduceIte, hne₁, hne₂] at heq
            have hidx : (gadPrefs u).idxOf v₁ = (gadPrefs u).idxOf v₂ := by omega
            congr 1
            exact idxOf_inj ((mem_gadPrefs_iff u v₁).mpr hadj₁)
              ((mem_gadPrefs_iff u v₂).mpr hadj₂) hidx)
    (fun i r hr1 hrlt ↦ by
      cases i with
      | core c =>
        simp only [rank, ↓reduceIte] at hrlt
        have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨.core (c + 1), by fin_cases c <;> decide, ?_⟩
          have hne : c + 1 ≠ c := by fin_cases c <;> decide
          simp [rank, hne]
        · exact ⟨.gad c 0 0, ⟨rfl, rfl⟩, by simp [rank]⟩
        · exact ⟨.gad c 1 0, ⟨rfl, rfl⟩, by simp [rank]⟩
        · refine ⟨.core (c + 2), by fin_cases c <;> decide, ?_⟩
          have hne1 : c + 2 ≠ c := by fin_cases c <;> decide
          have hne2 : c + 2 ≠ c + 1 := by fin_cases c <;> decide
          simp [rank, hne1, hne2]
        · exact ⟨.gad c 2 0, ⟨rfl, rfl⟩, by simp [rank]⟩
        · exact ⟨.gad c 3 0, ⟨rfl, rfl⟩, by simp [rank]⟩
      | gad c g u =>
        simp only [rank, and_self, ↓reduceIte] at hrlt
        by_cases hu0 : u = 0
        · subst hu0
          simp only [↓reduceIte] at hrlt
          by_cases hr7 : r = 7
          · subst hr7
            exact ⟨.core c, ⟨rfl, rfl⟩, by simp [rank]⟩
          · have hlt6 : r - 1 < (gadPrefs 0).length := by
              simp only [gadPrefs, List.length_cons, List.length_nil]; omega
            obtain ⟨v, hv_mem, hv_idx⟩ := exists_idxOf_eq (gadPrefs_nodup 0) hlt6
            have hadj : gadAdj 0 v = true := (mem_gadPrefs_iff 0 v).mp hv_mem
            have hne : (0 : Fin 17) ≠ v := by rintro rfl; rw [gadAdj_irrefl] at hadj; exact Bool.false_ne_true hadj
            refine ⟨.gad c g v, ⟨rfl, rfl, hadj⟩, ?_⟩
            simp only [rank, and_self, ↓reduceIte, hne, hv_idx]; omega
        · simp only [hu0, ↓reduceIte] at hrlt
          have hlt : r - 1 < (gadPrefs u).length := by omega
          obtain ⟨v, hv_mem, hv_idx⟩ := exists_idxOf_eq (gadPrefs_nodup u) hlt
          have hadj : gadAdj u v = true := (mem_gadPrefs_iff u v).mp hv_mem
          have hne : u ≠ v := by rintro rfl; rw [gadAdj_irrefl] at hadj; exact Bool.false_ne_true hadj
          refine ⟨.gad c g v, ⟨rfl, rfl, hadj⟩, ?_⟩
          simp only [rank, and_self, ↓reduceIte, hne, hv_idx]; omega)

theorem degree_le_seven (v : V) : G.degree v ≤ 7 := by
  have hself := profile.rank_self v
  cases v with
  | core c =>
    change rank (.core c) (.core c) = G.degree (.core c) + 1 at hself
    simp only [rank, ↓reduceIte] at hself; omega
  | gad c g u =>
    change rank (.gad c g u) (.gad c g u) = G.degree (.gad c g u) + 1 at hself
    simp only [rank, and_self, ↓reduceIte] at hself
    have hlen := gadPrefs_len_le u
    split_ifs at hself <;> omega

/-- Key gadget obstruction: in any `3`-stable matching `μ` on `OuterC4FreeK4.G`, no gadget root
`gad c g 0` can be matched to `core c`. -/
private lemma not_matched_gad_root_core (μ : Matching V)
    (hstab : IsKStable G profile.rank 3 μ)
    (c : Fin 3) (g : Fin 4) : μ.val (.gad c g 0) ≠ .core c := by
  intro h0
  have hnotBlock : ∀ x y : V, G.Adj x y →
      rank x y + 3 ≤ rank x (μ.val x) → rank y x + 3 ≤ rank y (μ.val y) → False := by
    intro x y hxy hx hy
    have hne : μ.val x ≠ y := by intro h; rw [h] at hx; omega
    exact hstab.2 x y ⟨hxy, hne, hx, hy⟩
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.2
  have hnbr_nonzero : ∀ (u : Fin 17), u ≠ 0 → ∀ w : V, G.Adj (.gad c g u) w →
      ∃ v : Fin 17, w = .gad c g v ∧ gadAdj u v = true := by
    intro u hu0 w hw
    cases w with
    | core c' => simp only [G, adj] at hw; exact absurd hw.2 hu0
    | gad c' g' v =>
      simp only [G, adj] at hw
      rcases hw with ⟨rfl, rfl, hadj⟩
      exact ⟨v, rfl, hadj⟩
  -- Step 1: `μ (gad c g 3) ≠ gad c g 6`.
  have h3_ne_6 : μ.val (.gad c g 3) ≠ .gad c g 6 := by
    intro h36
    apply hnotBlock (.gad c g 0) (.gad c g 3) ⟨rfl, rfl, by decide⟩
    · rw [h0]; simp only [rank, and_self, ↓reduceIte]; decide
    · rw [h36]; simp only [rank, and_self, ↓reduceIte]; decide
  -- Step 2: `μ (gad c g 14) ≠ gad c g 13`.
  have h14_ne_13 : μ.val (.gad c g 14) ≠ .gad c g 13 := by
    intro h1413
    apply hnotBlock (.gad c g 0) (.gad c g 14) ⟨rfl, rfl, by decide⟩
    · rw [h0]; simp only [rank, and_self, ↓reduceIte]; decide
    · rw [h1413]; simp only [rank, and_self, ↓reduceIte]; decide
  -- Step 3: `μ (gad c g 6) = gad c g 7`.
  have h6_eq_7 : μ.val (.gad c g 6) = .gad c g 7 := by
    rcases hstab.1 (.gad c g 6) with hfix | hadj6
    · exfalso
      apply hnotBlock (.gad c g 0) (.gad c g 6) ⟨rfl, rfl, by decide⟩
      · rw [h0]; simp only [rank, and_self, ↓reduceIte]; decide
      · rw [hfix]; simp only [rank, and_self, ↓reduceIte]; decide
    · obtain ⟨v, hv_eq, hv_adj⟩ := hnbr_nonzero 6 (by decide) (μ.val (.gad c g 6)) hadj6
      have hv_mem : v ∈ gadPrefs 6 := (mem_gadPrefs_iff 6 v).mpr hv_adj
      simp only [gadPrefs, List.mem_cons, List.not_mem_nil, or_false] at hv_mem
      rcases hv_mem with rfl | rfl | rfl
      · exfalso
        have hback := hinv (.gad c g 6)
        rw [hv_eq, h0] at hback
        exact V.noConfusion hback
      · exfalso
        have hback := hinv (.gad c g 6)
        rw [hv_eq] at hback
        exact h3_ne_6 hback
      · exact hv_eq
  -- Step 4: `μ (gad c g 13) = gad c g 10`.
  have h13_eq_10 : μ.val (.gad c g 13) = .gad c g 10 := by
    rcases hstab.1 (.gad c g 13) with hfix | hadj13
    · exfalso
      apply hnotBlock (.gad c g 0) (.gad c g 13) ⟨rfl, rfl, by decide⟩
      · rw [h0]; simp only [rank, and_self, ↓reduceIte]; decide
      · rw [hfix]; simp only [rank, and_self, ↓reduceIte]; decide
    · obtain ⟨v, hv_eq, hv_adj⟩ := hnbr_nonzero 13 (by decide) (μ.val (.gad c g 13)) hadj13
      have hv_mem : v ∈ gadPrefs 13 := (mem_gadPrefs_iff 13 v).mpr hv_adj
      simp only [gadPrefs, List.mem_cons, List.not_mem_nil, or_false] at hv_mem
      rcases hv_mem with rfl | rfl | rfl
      · exfalso
        have hback := hinv (.gad c g 13)
        rw [hv_eq, h0] at hback
        exact V.noConfusion hback
      · exact hv_eq
      · exfalso
        have hback := hinv (.gad c g 13)
        rw [hv_eq] at hback
        exact h14_ne_13 hback
  -- Step 5: `{gad c g 7, gad c g 10}` `3`-blocks `μ`.
  have h7_eq_6 : μ.val (.gad c g 7) = .gad c g 6 := by
    have hback := hinv (.gad c g 6); rw [h6_eq_7] at hback; exact hback
  have h10_eq_13 : μ.val (.gad c g 10) = .gad c g 13 := by
    have hback := hinv (.gad c g 13); rw [h13_eq_10] at hback; exact hback
  apply hnotBlock (.gad c g 7) (.gad c g 10) ⟨rfl, rfl, by decide⟩
  · rw [h7_eq_6]; simp only [rank, and_self, ↓reduceIte]; decide
  · rw [h10_eq_13]; simp only [rank, and_self, ↓reduceIte]; decide

/-- `OuterC4FreeK4.G` admits no `3`-stable matching under `OuterC4FreeK4.profile`. -/
theorem not_graphBound_three_G : ¬ GraphBound G 3 := by
  intro hbound
  obtain ⟨μ, hstab⟩ := hbound profile
  have hnotBlock : ∀ x y : V, G.Adj x y →
      rank x y + 3 ≤ rank x (μ.val x) → rank y x + 3 ≤ rank y (μ.val y) → False := by
    intro x y hxy hx hy
    have hne : μ.val x ≠ y := by intro h; rw [h] at hx; omega
    exact hstab.2 x y ⟨hxy, hne, hx, hy⟩
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.2
  have hcore_img : ∀ c : Fin 3, ∃ c' : Fin 3, μ.val (.core c) = .core c' := by
    intro c
    rcases hstab.1 (.core c) with hfix | hadj
    · exact ⟨c, hfix⟩
    · cases hμ : μ.val (.core c) with
      | core c' => exact ⟨c', rfl⟩
      | gad c' g u =>
        rw [hμ] at hadj
        simp only [G, adj] at hadj
        rcases hadj with ⟨rfl, rfl⟩
        exfalso
        have hback := hinv (.core c)
        rw [hμ] at hback
        exact not_matched_gad_root_core μ hstab c g hback
  have hcore_no_fix : ∀ c : Fin 3, μ.val (.core c) ≠ .core c := by
    intro c hfix
    obtain ⟨c', hc'⟩ := hcore_img (c + 2)
    have hc'_ne : c' ≠ c := by
      intro hceq
      have hback := hinv (.core (c + 2))
      rw [hc', hceq, hfix] at hback
      have hne : c + 2 ≠ c := by fin_cases c <;> decide
      exact hne (V.core.inj hback).symm
    have hadj : G.Adj (.core c) (.core (c + 2)) := by fin_cases c <;> decide
    apply hnotBlock (.core c) (.core (c + 2)) hadj
    · rw [hfix]; fin_cases c <;> decide
    · rw [hc']; fin_cases c <;> fin_cases c' <;> simp_all [rank]
  obtain ⟨c0, hc0⟩ := hcore_img 0
  obtain ⟨c1, hc1⟩ := hcore_img 1
  obtain ⟨c2, hc2⟩ := hcore_img 2
  have h01 : μ.val (.core 0) = .core 1 → False := by
    intro h01
    have h10 : μ.val (.core 1) = .core 0 := by
      have := hinv (.core 0); rw [h01] at this; exact this
    have hc2_cases : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 := by fin_cases c2 <;> decide
    rcases hc2_cases with rfl | rfl | rfl
    · have := hinv (.core 2); rw [hc2, h01] at this; exact absurd (V.core.inj this) (by decide)
    · have := hinv (.core 2); rw [hc2, h10] at this; exact absurd (V.core.inj this) (by decide)
    · exact hcore_no_fix 2 hc2
  have h02 : μ.val (.core 0) = .core 2 → False := by
    intro h02
    have h20 : μ.val (.core 2) = .core 0 := by
      have := hinv (.core 0); rw [h02] at this; exact this
    have hc1_cases : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by fin_cases c1 <;> decide
    rcases hc1_cases with rfl | rfl | rfl
    · have := hinv (.core 1); rw [hc1, h02] at this; exact absurd (V.core.inj this) (by decide)
    · exact hcore_no_fix 1 hc1
    · have := hinv (.core 1); rw [hc1, h20] at this; exact absurd (V.core.inj this) (by decide)
  have hc0_cases : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by fin_cases c0 <;> decide
  rcases hc0_cases with rfl | rfl | rfl
  · exact hcore_no_fix 0 hc0
  · exact h01 hc0
  · exact h02 hc0

/-- `OuterC4FreeK4.G` has maximum degree `≤ 7`, hence `GraphBound OuterC4FreeK4.G 4`. -/
theorem graphBound_four_G : GraphBound G 4 := by
  intro p
  refine exists_isKStable_of_rank_self_le G p.rank 4 (fun i j hij ↦ p.rank_pos i j hij) (fun i ↦ ?_)
  rw [p.rank_self i]
  have hd := degree_le_seven i
  omega

/-- `graphThreshold OuterC4FreeK4.G = 4`. -/
theorem graphThreshold_G : graphThreshold G = 4 := by
  have hle : graphThreshold G ≤ 4 := graphThreshold_le (by omega) graphBound_four_G
  have hgt : 3 < graphThreshold G := by
    by_contra h
    push_neg at h
    exact not_graphBound_three_G ((graphThreshold_spec G).2.of_le h)
  omega

end OuterC4FreeK4

/-- **`C_4`-Free Outerplanar Lower Bound (`4 ≤ max_{C_4-free outerplanar} K(G) ≤ 5`).**
There exists a connected `C_4`-free outerplanar graph (the `207`-vertex graph `OuterC4FreeK4.G`
with `Δ(G) ≤ 7`) with `graphThreshold G = 4`, narrowing `max_{C_4-free outerplanar} K(G)` from
`[3, 5]` (Theorem 48) to `{4, 5}` and strictly separating `C_4`-free outerplanar graphs (`≥ 4`)
from `C_4`-free chordal graphs (`= 3`). -/
theorem exists_outerplanar_c4Free_graphThreshold_eq_four :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsOuterplanar G ∧ CodegreeLe G 1 ∧ (∀ v, G.degree v ≤ 7) ∧
      graphThreshold G = 4 :=
  ⟨OuterC4FreeK4.V, inferInstance, inferInstance, OuterC4FreeK4.G, inferInstance,
    OuterC4FreeK4.connected_G, OuterC4FreeK4.isOuterplanar_G, OuterC4FreeK4.codegreeLe_one_G,
    OuterC4FreeK4.degree_le_seven, OuterC4FreeK4.graphThreshold_G⟩

/-- **`C_4`-Free Treewidth-`≤ 2` Lower Bound (`4 ≤ max_{tw ≤ 2, C_4-free} K(G) ≤ 5`).**
Immediate corollary of `exists_outerplanar_c4Free_graphThreshold_eq_four` via
`treewidthLe_two_of_isOuterplanar`. -/
theorem exists_treewidthLe_two_c4Free_graphThreshold_eq_four :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ TreewidthLe G 2 ∧ CodegreeLe G 1 ∧ (∀ v, G.degree v ≤ 7) ∧
      graphThreshold G = 4 :=
  ⟨OuterC4FreeK4.V, inferInstance, inferInstance, OuterC4FreeK4.G, inferInstance,
    OuterC4FreeK4.connected_G, treewidthLe_two_of_isOuterplanar OuterC4FreeK4.G OuterC4FreeK4.isOuterplanar_G,
    OuterC4FreeK4.codegreeLe_one_G, OuterC4FreeK4.degree_le_seven, OuterC4FreeK4.graphThreshold_G⟩

end Roommates
