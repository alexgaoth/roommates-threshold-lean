import RoommatesGraph.Defs
import RoommatesGraph.Upper
import RoommatesGraph.CompleteLower
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Unbounded stability threshold on 2-degenerate, treewidth-2, 3-colorable graphs (Theorem 37)

Refutes Conjecture A (`2`-degenerate / treewidth-`2` / planar graphs satisfy `K(G) ≤ 2`) in the
strongest possible sense: for every `k ≥ 1`, there exists a connected, `2`-degenerate,
treewidth-`≤ 2` (hence series-parallel, `K_4`-minor-free, and planar), `3`-colorable graph `G`
with `Δ(G) ≤ 2 * k` and exact stability threshold `K(G) = k + 1` (and for every `k ≥ 2`, also a
connected even-order witness). In particular, for every `Δ ≥ 0`, the degree threshold
`degreeThreshold Δ = ⌈(Δ + 1) / 2⌉` is already attained within this sparse graph class.
-/

namespace Roommates

namespace TwoDeg

/-- Vertices of a single `2`-degenerate `k`-blocker gadget `B_k` (`k ≥ 2`). -/
inductive GadgetV (k : ℕ) where
  | root
  | center
  | spine (i : Fin (k - 1))
  | rleaf (j : Fin (k - 1))
  | sleaf (i j : Fin (k - 1))
  deriving DecidableEq

/-- Plain sum equivalence giving a canonical `Fintype` instance on `GadgetV k`. -/
def gadgetEquiv (k : ℕ) :
    GadgetV k ≃ Unit ⊕ Unit ⊕ Fin (k - 1) ⊕ Fin (k - 1) ⊕ (Fin (k - 1) × Fin (k - 1)) where
  toFun
    | .root => Sum.inl ()
    | .center => Sum.inr (Sum.inl ())
    | .spine i => Sum.inr (Sum.inr (Sum.inl i))
    | .rleaf j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .sleaf i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl ()) => .center
    | Sum.inr (Sum.inr (Sum.inl i)) => .spine i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .rleaf j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) => .sleaf i j
  left_inv u := by cases u <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | i | j | ⟨i, j⟩ <;> rfl

instance (k : ℕ) : Fintype (GadgetV k) := Fintype.ofEquiv _ (gadgetEquiv k).symm

/-- Core vertices: the `3`-cycle `core c` (`c : Fin 3`) plus `2 * (k - 1)` disjoint copies of
`GadgetV k` attached to each core vertex. -/
inductive CoreV (k : ℕ) where
  | core (c : Fin 3)
  | gad (c : Fin 3) (g : Fin (2 * (k - 1))) (u : GadgetV k)
  deriving DecidableEq

/-- Plain sum equivalence giving a canonical `Fintype` instance on `CoreV k`. -/
def coreEquiv (k : ℕ) :
    CoreV k ≃ Fin 3 ⊕ (Fin 3 × Fin (2 * (k - 1)) × GadgetV k) where
  toFun
    | .core c => Sum.inl c
    | .gad c g u => Sum.inr (c, g, u)
  invFun
    | Sum.inl c => .core c
    | Sum.inr (c, g, u) => .gad c g u
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with c | ⟨c, g, u⟩ <;> rfl

instance (k : ℕ) : Fintype (CoreV k) := Fintype.ofEquiv _ (coreEquiv k).symm

/-- Vertex type of `TwoDeg.G k withExtra`: `CoreV k` (odd order) when `withExtra = false`,
or `CoreV k` plus one pendant leaf attached to `(0, 0, rleaf 0)` (even order) when
`withExtra = true`. -/
abbrev V (k : ℕ) (withExtra : Bool) := CoreV k ⊕ Fin (if withExtra then 1 else 0)

theorem card_gadgetV (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (GadgetV k) = k * k + 1 := by
  rw [Fintype.card_congr (gadgetEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
  have h1 : k = (k - 1) + 1 := by omega
  nlinarith

theorem card_coreV (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (CoreV k) = 3 + 6 * (k - 1) * (k * k + 1) := by
  rw [Fintype.card_congr (coreEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, card_gadgetV k hk]
  ring

theorem card_V (k : ℕ) (hk : 2 ≤ k) (withExtra : Bool) :
    Fintype.card (V k withExtra) =
      3 + 6 * (k - 1) * (k * k + 1) + (if withExtra then 1 else 0) := by
  simp only [V, Fintype.card_sum, Fintype.card_fin, card_coreV k hk]

theorem even_card_V_true (k : ℕ) (hk : 2 ≤ k) :
    2 ∣ Fintype.card (V k true) := by
  rw [card_V k hk true]
  simp only [↓reduceIte]
  refine ⟨2 + 3 * (k - 1) * (k * k + 1), ?_⟩
  ring

/-- Internal adjacency of a single gadget `B_k`. -/
def gadAdj {k : ℕ} : GadgetV k → GadgetV k → Prop
  | .root, .center => True
  | .center, .root => True
  | .root, .spine _ => True
  | .spine _, .root => True
  | .center, .spine _ => True
  | .spine _, .center => True
  | .root, .rleaf _ => True
  | .rleaf _, .root => True
  | .spine i, .sleaf i' _ => i = i'
  | .sleaf i' _, .spine i => i' = i
  | _, _ => False

instance {k : ℕ} : DecidableRel (@gadAdj k) := by
  intro u v
  cases u <;> cases v <;> simp [gadAdj] <;> infer_instance

lemma gadAdj_symm {k : ℕ} {u v : GadgetV k} (h : gadAdj u v) : gadAdj v u := by
  cases u <;> cases v <;> simp [gadAdj] at h ⊢ <;> exact h.symm

lemma gadAdj_irrefl {k : ℕ} (u : GadgetV k) : ¬ gadAdj u u := by
  cases u <;> simp [gadAdj]

/-- Core adjacency on `CoreV k` (non-overlapping cases so pattern matching reduces cleanly). -/
def coreAdj {k : ℕ} : CoreV k → CoreV k → Prop
  | .core c₁, .core c₂ => c₁ ≠ c₂
  | .core c, .gad c' _ u => c = c' ∧ u = .root
  | .gad c' _ u, .core c => c' = c ∧ u = .root
  | .gad c₁ g₁ u, .gad c₂ g₂ v => c₁ = c₂ ∧ g₁ = g₂ ∧ gadAdj u v

instance {k : ℕ} : DecidableRel (@coreAdj k) := by
  intro x y
  cases x <;> cases y <;> dsimp [coreAdj] <;> infer_instance

lemma coreAdj_symm {k : ℕ} {x y : CoreV k} (h : coreAdj x y) : coreAdj y x := by
  cases x <;> cases y
  · exact h.symm
  · exact ⟨h.1.symm, h.2⟩
  · exact ⟨h.1.symm, h.2⟩
  · exact ⟨h.1.symm, h.2.1.symm, gadAdj_symm h.2.2⟩

lemma coreAdj_irrefl {k : ℕ} (x : CoreV k) : ¬ coreAdj x x := by
  cases x
  · simp [coreAdj]
  · simp [coreAdj, gadAdj_irrefl]

/-- The anchor vertex to which the optional even-order extra leaf attaches. -/
def isAnchor {k : ℕ} : CoreV k → Prop
  | .gad c g (.rleaf j) => c.val = 0 ∧ g.val = 0 ∧ j.val = 0
  | _ => False

instance {k : ℕ} : DecidablePred (@isAnchor k) := by
  intro x
  cases x with
  | core _ => dsimp [isAnchor]; infer_instance
  | gad c g u => cases u <;> dsimp [isAnchor] <;> infer_instance

/-- Adjacency of `TwoDeg.G k withExtra`. -/
def adj {k : ℕ} {withExtra : Bool} : V k withExtra → V k withExtra → Prop
  | Sum.inl x, Sum.inl y => coreAdj x y
  | Sum.inl x, Sum.inr _ => isAnchor x
  | Sum.inr _, Sum.inl y => isAnchor y
  | Sum.inr _, Sum.inr _ => False

instance {k : ℕ} {withExtra : Bool} : DecidableRel (@adj k withExtra) := by
  intro x y
  cases x <;> cases y <;> dsimp [adj] <;> infer_instance

/-- The `2`-degenerate, treewidth-`≤ 2`, `3`-colorable graph `G_k` (`k ≥ 2`). -/
def G (k : ℕ) (withExtra : Bool) : SimpleGraph (V k withExtra) where
  Adj := adj
  symm x y h := by
    cases x <;> cases y <;> simp [adj] at h ⊢
    · exact coreAdj_symm h
    · exact h
    · exact h
  loopless x h := by
    cases x <;> simp [adj] at h
    exact coreAdj_irrefl _ h

instance (k : ℕ) (withExtra : Bool) : DecidableRel (G k withExtra).Adj :=
  inferInstanceAs (DecidableRel (@adj k withExtra))

/-! ### Explicit `2`-degeneracy ordering -/

/-- Degeneracy ordering: every vertex has at most `2` neighbors of strictly larger `ord`,
and no two adjacent vertices have equal `ord`. -/
def ord {k : ℕ} {withExtra : Bool} : V k withExtra → ℕ
  | Sum.inr _ => 0
  | Sum.inl (.gad _ _ (.sleaf _ _)) => 1
  | Sum.inl (.gad _ _ (.rleaf _)) => 2
  | Sum.inl (.gad _ _ (.spine _)) => 3
  | Sum.inl (.gad _ _ .center) => 4
  | Sum.inl (.gad _ _ .root) => 5
  | Sum.inl (.core c) => 6 + c.val

lemma ord_ne_of_adj {k : ℕ} {withExtra : Bool} {x y : V k withExtra}
    (h : (G k withExtra).Adj x y) : ord x ≠ ord y := by
  cases x with
  | inr e =>
    cases y with
    | inr _ => exact False.elim h
    | inl y =>
      cases y with
      | core _ => exact False.elim h
      | gad c g u => cases u <;> simp [G, adj, isAnchor] at h; simp [ord]
  | inl x =>
    cases y with
    | inr e =>
      cases x with
      | core _ => exact False.elim h
      | gad c g u => cases u <;> simp [G, adj, isAnchor] at h; simp [ord]
    | inl y =>
      cases x with
      | core c₁ =>
        cases y with
        | core c₂ =>
          have hne : c₁ ≠ c₂ := h
          simp only [ord]
          intro heq
          exact hne (Fin.ext (by omega))
        | gad c₂ g₂ u =>
          rcases h with ⟨_, rfl⟩
          simp [ord]; omega
      | gad c₁ g₁ u =>
        cases y with
        | core c₂ =>
          rcases h with ⟨_, rfl⟩
          simp [ord]; omega
        | gad c₂ g₂ v =>
          have huv : gadAdj u v := h.2.2
          cases u <;> cases v <;> simp [gadAdj] at huv <;> simp [ord]

theorem higher_neighbors_card_le_two (k : ℕ) (withExtra : Bool) (v : V k withExtra) :
    (Finset.univ.filter (fun u : V k withExtra ↦ (G k withExtra).Adj v u ∧ ord v < ord u)).card ≤ 2 := by
  classical
  cases v with
  | inr e =>
    have hle1 : (Finset.univ.filter (fun u : V k withExtra ↦
        (G k withExtra).Adj (Sum.inr e) u ∧ ord (Sum.inr e : V k withExtra) < ord u)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases a with ax | _ <;> [skip; exact False.elim ha.1]
      rcases b with bx | _ <;> [skip; exact False.elim hb.1]
      cases ax with
      | core _ => exact False.elim ha.1
      | gad c₁ g₁ w₁ =>
        cases w₁ with
        | rleaf j₁ =>
          cases bx with
          | core _ => exact False.elim hb.1
          | gad c₂ g₂ w₂ =>
            cases w₂ with
            | rleaf j₂ =>
              rcases ha.1 with ⟨hc1, hg1, hj1⟩
              rcases hb.1 with ⟨hc2, hg2, hj2⟩
              have hc : c₁ = c₂ := Fin.ext (by omega)
              have hg : g₁ = g₂ := Fin.ext (by omega)
              have hj : j₁ = j₂ := Fin.ext (by omega)
              subst hc; subst hg; subst hj; rfl
            | _ => exact False.elim hb.1
        | _ => exact False.elim ha.1
    omega
  | inl x =>
    cases x with
    | core c =>
      have hsub : Finset.univ.filter (fun u : V k withExtra ↦ (G k withExtra).Adj (Sum.inl (.core c)) u ∧ ord (Sum.inl (.core c) : V k withExtra) < ord u) ⊆
          ({Sum.inl (.core 1), Sum.inl (.core 2)} : Finset (V k withExtra)) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases u with ux | _
        · cases ux with
          | core c' =>
            have hlt : c.val < c'.val := by simp [ord] at hu; omega
            have hc' : c' = 1 ∨ c' = 2 := by fin_cases c' <;> simp at hlt ⊢
            rcases hc' with rfl | rfl <;> simp
          | gad c' g' w =>
            rcases hu.1 with ⟨_, rfl⟩
            simp [ord] at hu; omega
        · exact False.elim hu.1
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    | gad c g w =>
      cases w with
      | root =>
        have hsub : Finset.univ.filter (fun u : V k withExtra ↦ (G k withExtra).Adj (Sum.inl (.gad c g .root)) u ∧ ord (Sum.inl (.gad c g .root) : V k withExtra) < ord u) ⊆
            ({Sum.inl (.core c)} : Finset (V k withExtra)) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases u with ux | _
          · cases ux with
            | core c' =>
              rcases hu.1 with ⟨rfl, _⟩; simp
            | gad c' g' w' =>
              have huv := hu.1.2.2
              cases w' <;> simp [gadAdj] at huv <;> simp [ord] at hu
          · exact False.elim hu.1
        exact le_trans (Finset.card_le_card hsub) (by simp)
      | center =>
        have hsub : Finset.univ.filter (fun u : V k withExtra ↦ (G k withExtra).Adj (Sum.inl (.gad c g .center)) u ∧ ord (Sum.inl (.gad c g .center) : V k withExtra) < ord u) ⊆
            ({Sum.inl (.gad c g .root)} : Finset (V k withExtra)) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases u with ux | _
          · cases ux with
            | core c' => exact False.elim (by cases hu.1.2)
            | gad c' g' w' =>
              rcases hu.1 with ⟨rfl, rfl, huv⟩
              cases w' <;> simp [gadAdj] at huv <;> simp [ord] at hu ⊢
          · exact False.elim hu.1
        exact le_trans (Finset.card_le_card hsub) (by simp)
      | spine i =>
        have hsub : Finset.univ.filter (fun u : V k withExtra ↦ (G k withExtra).Adj (Sum.inl (.gad c g (.spine i))) u ∧ ord (Sum.inl (.gad c g (.spine i)) : V k withExtra) < ord u) ⊆
            ({Sum.inl (.gad c g .root), Sum.inl (.gad c g .center)} : Finset (V k withExtra)) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases u with ux | _
          · cases ux with
            | core c' => exact False.elim (by cases hu.1.2)
            | gad c' g' w' =>
              rcases hu.1 with ⟨rfl, rfl, huv⟩
              cases w' <;> simp [gadAdj] at huv <;> simp [ord] at hu ⊢
          · exact False.elim hu.1
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      | rleaf j =>
        have hsub : Finset.univ.filter (fun u : V k withExtra ↦ (G k withExtra).Adj (Sum.inl (.gad c g (.rleaf j))) u ∧ ord (Sum.inl (.gad c g (.rleaf j)) : V k withExtra) < ord u) ⊆
            ({Sum.inl (.gad c g .root)} : Finset (V k withExtra)) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases u with ux | _
          · cases ux with
            | core c' => exact False.elim (by cases hu.1.2)
            | gad c' g' w' =>
              rcases hu.1 with ⟨rfl, rfl, huv⟩
              cases w' <;> simp [gadAdj] at huv
              simp
          · simp [ord] at hu
        exact le_trans (Finset.card_le_card hsub) (by simp)
      | sleaf i j =>
        have hsub : Finset.univ.filter (fun u : V k withExtra ↦ (G k withExtra).Adj (Sum.inl (.gad c g (.sleaf i j))) u ∧ ord (Sum.inl (.gad c g (.sleaf i j)) : V k withExtra) < ord u) ⊆
            ({Sum.inl (.gad c g (.spine i))} : Finset (V k withExtra)) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases u with ux | _
          · cases ux with
            | core c' => exact False.elim (by cases hu.1.2)
            | gad c' g' w' =>
              rcases hu.1 with ⟨rfl, rfl, huv⟩
              cases w' <;> simp [gadAdj] at huv
              subst huv; simp
          · exact False.elim hu.1
        exact le_trans (Finset.card_le_card hsub) (by simp)

/-- `TwoDeg.G k withExtra` is `2`-degenerate: every nonempty vertex subset contains a vertex
with at most `2` neighbors inside the subset. -/
theorem isTwoDegenerate (k : ℕ) (withExtra : Bool) :
    ∀ S : Finset (V k withExtra), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u ↦ (G k withExtra).Adj v u)).card ≤ 2 := by
  intro S hS
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S ord hS
  refine ⟨v, hvS, ?_⟩
  have hsub : S.filter (fun u ↦ (G k withExtra).Adj v u) ⊆
      Finset.univ.filter (fun u ↦ (G k withExtra).Adj v u ∧ ord v < ord u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨hu.2, ?_⟩
    have hle := hvmin u hu.1
    have hne := ord_ne_of_adj hu.2
    omega
  exact le_trans (Finset.card_le_card hsub) (higher_neighbors_card_le_two k withExtra v)

/-! ### Explicit `3`-coloring -/

/-- Proper `3`-coloring of `TwoDeg.G k withExtra`. -/
def color3 {k : ℕ} {withExtra : Bool} : V k withExtra → Fin 3
  | Sum.inl (.core c) => c
  | Sum.inl (.gad c _ .root) => c + 1
  | Sum.inl (.gad c _ .center) => c + 2
  | Sum.inl (.gad c _ (.spine _)) => c
  | Sum.inl (.gad c _ (.rleaf _)) => c
  | Sum.inl (.gad c _ (.sleaf _ _)) => c + 1
  | Sum.inr _ => 1

theorem color3_proper (k : ℕ) (withExtra : Bool) :
    ∀ u v : V k withExtra, (G k withExtra).Adj u v → color3 u ≠ color3 v := by
  intro u v h
  cases u with
  | inr e =>
    cases v with
    | inr _ => exact False.elim h
    | inl y =>
      cases y with
      | core _ => exact False.elim h
      | gad c g w =>
        cases w <;> try exact False.elim h
        have hc : c = 0 := Fin.ext h.1
        subst hc; simp [color3]
  | inl x =>
    cases v with
    | inr e =>
      cases x with
      | core _ => exact False.elim h
      | gad c g w =>
        cases w <;> try exact False.elim h
        have hc : c = 0 := Fin.ext h.1
        subst hc; simp [color3]
    | inl y =>
      cases x with
      | core c₁ =>
        cases y with
        | core c₂ => exact h
        | gad c₂ g₂ w =>
          rcases h with ⟨rfl, rfl⟩
          simp only [color3]; fin_cases c₁ <;> decide
      | gad c₁ g₁ w₁ =>
        cases y with
        | core c₂ =>
          rcases h with ⟨rfl, rfl⟩
          simp only [color3]; fin_cases c₁ <;> decide
        | gad c₂ g₂ w₂ =>
          rcases h with ⟨rfl, rfl, huv⟩
          cases w₁ <;> cases w₂ <;> simp [gadAdj] at huv <;> simp only [color3] <;>
            (fin_cases c₁ <;> decide)

/-! ### Connectivity -/

theorem connected (k : ℕ) (hk : 2 ≤ k) (withExtra : Bool) :
    (G k withExtra).Connected := by
  have hne : Nonempty (V k withExtra) := ⟨Sum.inl (.core 0)⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hreach_zero : ∀ v : V k withExtra, (G k withExtra).Reachable v (Sum.inl (.core 0)) := by
    intro v
    have hcore : ∀ c : Fin 3, (G k withExtra).Reachable (Sum.inl (.core c) : V k withExtra) (Sum.inl (.core 0)) := by
      intro c
      by_cases hc : c = 0
      · subst hc; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable hc
    have hroot : ∀ c g, (G k withExtra).Reachable (Sum.inl (.gad c g .root) : V k withExtra) (Sum.inl (.core 0)) := by
      intro c g
      exact (SimpleGraph.Adj.reachable (show (G k withExtra).Adj (Sum.inl (.gad c g .root)) (Sum.inl (.core c)) from ⟨rfl, rfl⟩)).trans (hcore c)
    cases v with
    | inl x =>
      cases x with
      | core c => exact hcore c
      | gad c g w =>
        cases w with
        | root => exact hroot c g
        | center =>
          exact (SimpleGraph.Adj.reachable (show (G k withExtra).Adj (Sum.inl (.gad c g .center)) (Sum.inl (.gad c g .root)) from ⟨rfl, rfl, trivial⟩)).trans (hroot c g)
        | spine i =>
          exact (SimpleGraph.Adj.reachable (show (G k withExtra).Adj (Sum.inl (.gad c g (.spine i))) (Sum.inl (.gad c g .root)) from ⟨rfl, rfl, trivial⟩)).trans (hroot c g)
        | rleaf j =>
          exact (SimpleGraph.Adj.reachable (show (G k withExtra).Adj (Sum.inl (.gad c g (.rleaf j))) (Sum.inl (.gad c g .root)) from ⟨rfl, rfl, trivial⟩)).trans (hroot c g)
        | sleaf i j =>
          have h1 : (G k withExtra).Adj (Sum.inl (.gad c g (.sleaf i j))) (Sum.inl (.gad c g (.spine i))) := ⟨rfl, rfl, rfl⟩
          have h2 : (G k withExtra).Adj (Sum.inl (.gad c g (.spine i))) (Sum.inl (.gad c g .root)) := ⟨rfl, rfl, trivial⟩
          exact (h1.reachable.trans h2.reachable).trans (hroot c g)
    | inr e =>
      have hk1 : 0 < k - 1 := by omega
      have h2k : 0 < 2 * (k - 1) := by omega
      let anc : V k withExtra := Sum.inl (.gad 0 ⟨0, h2k⟩ (.rleaf ⟨0, hk1⟩))
      have h1 : (G k withExtra).Adj (Sum.inr e) anc := ⟨rfl, rfl, rfl⟩
      have h2 : (G k withExtra).Adj anc (Sum.inl (.gad 0 ⟨0, h2k⟩ .root)) := ⟨rfl, rfl, trivial⟩
      exact (h1.reachable.trans h2.reachable).trans (hroot 0 ⟨0, h2k⟩)
  exact (hreach_zero x).trans (hreach_zero y).symm

/-! ### Strict preference profile and exact threshold `K(G_k) = k + 1` -/

/-- Explicit preference rank function on `TwoDeg.G k withExtra`. -/
def rank (k : ℕ) (withExtra : Bool) : V k withExtra → V k withExtra → ℕ
  | Sum.inl (.core c), Sum.inl (.core c') =>
      if c' = c then 2 * k + 1
      else if c' = c + 1 then 1
      else k + 1
  | Sum.inl (.core _), Sum.inl (.gad _ g .root) =>
      if g.val < k - 1 then 2 + g.val else 3 + g.val
  | Sum.inl (.gad _ _ .root), Sum.inl (.gad _ _ .root) => 2 * k + 1
  | Sum.inl (.gad _ _ .root), Sum.inl (.gad _ _ .center) => 1
  | Sum.inl (.gad _ _ .root), Sum.inl (.gad _ _ (.spine i)) => 2 + i.val
  | Sum.inl (.gad _ _ .root), Sum.inl (.gad _ _ (.rleaf j)) => k + 1 + j.val
  | Sum.inl (.gad _ _ .root), Sum.inl (.core _) => 2 * k
  | Sum.inl (.gad _ _ .center), Sum.inl (.gad _ _ .center) => k + 1
  | Sum.inl (.gad _ _ .center), Sum.inl (.gad _ _ .root) => 1
  | Sum.inl (.gad _ _ .center), Sum.inl (.gad _ _ (.spine i)) => 2 + i.val
  | Sum.inl (.gad _ _ (.spine _)), Sum.inl (.gad _ _ (.spine _)) => k + 2
  | Sum.inl (.gad _ _ (.spine _)), Sum.inl (.gad _ _ .root) => 1
  | Sum.inl (.gad _ _ (.spine _)), Sum.inl (.gad _ _ (.sleaf _ j)) => 2 + j.val
  | Sum.inl (.gad _ _ (.spine _)), Sum.inl (.gad _ _ .center) => k + 1
  | Sum.inl (.gad c g (.rleaf j)), Sum.inl (.gad _ _ (.rleaf _)) =>
      if withExtra = true ∧ c.val = 0 ∧ g.val = 0 ∧ j.val = 0 then 3 else 2
  | Sum.inl (.gad _ _ (.rleaf _)), Sum.inl (.gad _ _ .root) => 1
  | Sum.inl (.gad _ _ (.rleaf _)), Sum.inr _ => 2
  | Sum.inl (.gad _ _ (.sleaf _ _)), Sum.inl (.gad _ _ (.sleaf _ _)) => 2
  | Sum.inl (.gad _ _ (.sleaf _ _)), Sum.inl (.gad _ _ (.spine _)) => 1
  | Sum.inr _, Sum.inr _ => 2
  | Sum.inr _, Sum.inl (.gad _ _ (.rleaf _)) => 1
  | _, _ => 0

lemma rank_self_val (k : ℕ) (withExtra : Bool) (u : V k withExtra) :
    rank k withExtra u u =
      match u with
      | Sum.inl (.core _) => 2 * k + 1
      | Sum.inl (.gad _ _ .root) => 2 * k + 1
      | Sum.inl (.gad _ _ .center) => k + 1
      | Sum.inl (.gad _ _ (.spine _)) => k + 2
      | Sum.inl (.gad c g (.rleaf j)) =>
          if withExtra = true ∧ c.val = 0 ∧ g.val = 0 ∧ j.val = 0 then 3 else 2
      | Sum.inl (.gad _ _ (.sleaf _ _)) => 2
      | Sum.inr _ => 2 := by
  cases u with
  | inr _ => rfl
  | inl x =>
    cases x with
    | core c => simp [rank]
    | gad c g w => cases w <;> rfl

lemma rank_self_pos {k : ℕ} (withExtra : Bool) (u : V k withExtra) :
    1 ≤ rank k withExtra u u := by
  rw [rank_self_val]
  cases u with
  | inr _ => dsimp only; omega
  | inl x =>
    cases x with
    | core _ => dsimp only; omega
    | gad c g w =>
      cases w <;> dsimp only
      all_goals try omega
      split_ifs <;> omega

lemma rank_pos_of_adj {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool)
    {u v : V k withExtra} (h : (G k withExtra).Adj u v) :
    1 ≤ rank k withExtra u v := by
  cases u with
  | inr e =>
    cases v with
    | inr _ => exact False.elim h
    | inl y =>
      cases y with
      | core _ => exact False.elim h
      | gad c g w =>
        cases w with
        | rleaf _ => simp [rank]
        | _ => exact False.elim h
  | inl x =>
    cases v with
    | inr e =>
      cases x with
      | core _ => exact False.elim h
      | gad c g w =>
        cases w with
        | rleaf _ => simp [rank]
        | _ => exact False.elim h
    | inl y =>
      cases x with
      | core c₁ =>
        cases y with
        | core c₂ =>
          simp only [rank]
          split_ifs <;> omega
        | gad c₂ g₂ w =>
          rcases h with ⟨_, rfl⟩
          simp only [rank]
          split_ifs <;> omega
      | gad c₁ g₁ w₁ =>
        cases y with
        | core c₂ =>
          rcases h with ⟨_, rfl⟩
          simp only [rank]; omega
        | gad c₂ g₂ w₂ =>
          rcases h with ⟨_, _, huv⟩
          cases w₁ <;> cases w₂ <;> simp [gadAdj] at huv <;> simp [rank] <;> omega

lemma rank_lt_self_of_adj {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool)
    {u v : V k withExtra} (h : (G k withExtra).Adj u v) :
    rank k withExtra u v < rank k withExtra u u := by
  rw [rank_self_val]
  cases u with
  | inr e =>
    cases v with
    | inr _ => exact False.elim h
    | inl y =>
      cases y with
      | core _ => exact False.elim h
      | gad c g w =>
        cases w with
        | rleaf _ => dsimp only; simp [rank]
        | _ => exact False.elim h
  | inl x =>
    cases v with
    | inr e =>
      cases x with
      | core _ => exact False.elim h
      | gad c g w =>
        cases w with
        | rleaf _ =>
          dsimp only
          have hwe : withExtra = true := by
            cases withExtra
            · exact Fin.elim0 e
            · rfl
          rcases h with ⟨hc, hg, hj⟩
          simp [rank, hwe, hc, hg, hj]
        | _ => exact False.elim h
    | inl y =>
      cases x with
      | core c₁ =>
        cases y with
        | core c₂ =>
          have hne : c₁ ≠ c₂ := h
          simp only [rank, hne.symm, ↓reduceIte]
          split_ifs <;> omega
        | gad c₂ g₂ w =>
          rcases h with ⟨_, rfl⟩
          simp only [rank]
          have hg := g₂.isLt
          split_ifs <;> omega
      | gad c₁ g₁ w₁ =>
        cases y with
        | core c₂ =>
          rcases h with ⟨_, rfl⟩
          simp only [rank]; omega
        | gad c₂ g₂ w₂ =>
          rcases h with ⟨_, _, huv⟩
          cases w₁ <;> cases w₂ <;> dsimp only <;> simp [gadAdj] at huv <;> simp only [rank]
          all_goals try omega
          split_ifs <;> omega

lemma rank_inj {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool)
    (u v₁ v₂ : V k withExtra)
    (h₁ : (G k withExtra).Adj u v₁) (h₂ : (G k withExtra).Adj u v₂)
    (heq : rank k withExtra u v₁ = rank k withExtra u v₂) : v₁ = v₂ := by
  cases u with
  | inr e =>
    cases v₁ with
    | inr _ => exact False.elim h₁
    | inl y₁ =>
      cases v₂ with
      | inr _ => exact False.elim h₂
      | inl y₂ =>
        cases y₁ with
        | core _ => exact False.elim h₁
        | gad c₁ g₁ w₁ =>
          cases w₁ with
          | rleaf j₁ =>
            cases y₂ with
            | core _ => exact False.elim h₂
            | gad c₂ g₂ w₂ =>
              cases w₂ with
              | rleaf j₂ =>
                rcases h₁ with ⟨hc1, hg1, hj1⟩
                rcases h₂ with ⟨hc2, hg2, hj2⟩
                have hc : c₁ = c₂ := Fin.ext (by omega)
                have hg : g₁ = g₂ := Fin.ext (by omega)
                have hj : j₁ = j₂ := Fin.ext (by omega)
                subst hc; subst hg; subst hj; rfl
              | _ => exact False.elim h₂
          | _ => exact False.elim h₁
  | inl x =>
    cases x with
    | core c =>
      cases v₁ with
      | inr _ => exact False.elim h₁
      | inl y₁ =>
        cases v₂ with
        | inr _ => exact False.elim h₂
        | inl y₂ =>
          cases y₁ with
          | core c₁ =>
            have hne1 : c ≠ c₁ := h₁
            cases y₂ with
            | core c₂ =>
              have hne2 : c ≠ c₂ := h₂
              simp only [rank, hne1.symm, hne2.symm, ↓reduceIte] at heq
              by_cases h1p : c₁ = c + 1 <;> by_cases h2p : c₂ = c + 1
              · rw [h1p, h2p]
              · simp [h1p, h2p] at heq; omega
              · simp [h1p, h2p] at heq; omega
              · have hc1 : c₁ = c + 2 := by fin_cases c <;> fin_cases c₁ <;> simp_all
                have hc2 : c₂ = c + 2 := by fin_cases c <;> fin_cases c₂ <;> simp_all
                rw [hc1, hc2]
            | gad c₂ g₂ w₂ =>
              rcases h₂ with ⟨rfl, rfl⟩
              simp only [rank, hne1.symm, ↓reduceIte] at heq
              split_ifs at heq <;> omega
          | gad c₁ g₁ w₁ =>
            rcases h₁ with ⟨rfl, rfl⟩
            cases y₂ with
            | core c₂ =>
              have hne2 : c ≠ c₂ := h₂
              simp only [rank, hne2.symm, ↓reduceIte] at heq
              split_ifs at heq <;> omega
            | gad c₂ g₂ w₂ =>
              rcases h₂ with ⟨rfl, rfl⟩
              simp only [rank] at heq
              have hg : g₁.val = g₂.val := by split_ifs at heq <;> omega
              rw [Fin.ext hg]
    | gad c g w =>
      cases w with
      | root =>
        cases v₁ with
        | inr _ => exact False.elim h₁
        | inl y₁ =>
          cases v₂ with
          | inr _ => exact False.elim h₂
          | inl y₂ =>
            cases y₁ with
            | core c₁ =>
              rcases h₁ with ⟨rfl, _⟩
              cases y₂ with
              | core c₂ => rcases h₂ with ⟨rfl, _⟩; rfl
              | gad c₂ g₂ w₂ =>
                rcases h₂ with ⟨rfl, rfl, huv2⟩
                cases w₂ <;> simp [gadAdj] at huv2 <;> simp [rank] at heq
                all_goals omega
            | gad c₁ g₁ w₁ =>
              rcases h₁ with ⟨rfl, rfl, huv1⟩
              cases y₂ with
              | core c₂ =>
                rcases h₂ with ⟨rfl, _⟩
                cases w₁ <;> simp [gadAdj] at huv1 <;> simp [rank] at heq
                all_goals omega
              | gad c₂ g₂ w₂ =>
                rcases h₂ with ⟨rfl, rfl, huv2⟩
                cases w₁ <;> cases w₂ <;> simp [gadAdj] at huv1 huv2 <;> simp [rank] at heq
                all_goals try rfl
                all_goals try omega
                · rename_i i₁ i₂
                  exact congrArg (fun i ↦ (Sum.inl (CoreV.gad c g (.spine i)) : V k withExtra)) (Fin.ext (by omega))
                · rename_i j₁ j₂
                  exact congrArg (fun j ↦ (Sum.inl (CoreV.gad c g (.rleaf j)) : V k withExtra)) (Fin.ext (by omega))
      | center =>
        cases v₁ with
        | inr _ => exact False.elim h₁
        | inl y₁ =>
          cases v₂ with
          | inr _ => exact False.elim h₂
          | inl y₂ =>
            cases y₁ with
            | core _ => exact False.elim (by cases h₁.2)
            | gad c₁ g₁ w₁ =>
              rcases h₁ with ⟨rfl, rfl, huv1⟩
              cases y₂ with
              | core _ => exact False.elim (by cases h₂.2)
              | gad c₂ g₂ w₂ =>
                rcases h₂ with ⟨rfl, rfl, huv2⟩
                cases w₁ <;> cases w₂ <;> simp [gadAdj] at huv1 huv2 <;> simp [rank] at heq
                all_goals try rfl
                all_goals try omega
                rename_i i₁ i₂
                exact congrArg (fun i ↦ (Sum.inl (CoreV.gad c g (.spine i)) : V k withExtra)) (Fin.ext (by omega))
      | spine i =>
        cases v₁ with
        | inr _ => exact False.elim h₁
        | inl y₁ =>
          cases v₂ with
          | inr _ => exact False.elim h₂
          | inl y₂ =>
            cases y₁ with
            | core _ => exact False.elim (by cases h₁.2)
            | gad c₁ g₁ w₁ =>
              rcases h₁ with ⟨rfl, rfl, huv1⟩
              cases y₂ with
              | core _ => exact False.elim (by cases h₂.2)
              | gad c₂ g₂ w₂ =>
                rcases h₂ with ⟨rfl, rfl, huv2⟩
                cases w₁ <;> cases w₂ <;> simp [gadAdj] at huv1 huv2 <;> simp [rank] at heq
                all_goals try rfl
                all_goals try omega
                rename_i i₁ j₁ i₂ j₂
                subst huv1; subst huv2
                exact congrArg (fun j ↦ (Sum.inl (CoreV.gad c g (.sleaf i j)) : V k withExtra)) (Fin.ext (by omega))
      | rleaf j =>
        cases v₁ with
        | inr e₁ =>
          cases v₂ with
          | inr e₂ =>
            have : e₁ = e₂ := by
              cases withExtra
              · exact Fin.elim0 e₁
              · exact Fin.ext (by have h1 : e₁.val < 1 := e₁.isLt; have h2 : e₂.val < 1 := e₂.isLt; omega)
            rw [this]
          | inl y₂ =>
            cases y₂ with
            | core _ => exact False.elim (by cases h₂.2)
            | gad c₂ g₂ w₂ =>
              rcases h₂ with ⟨rfl, rfl, huv2⟩
              cases w₂ <;> simp [gadAdj] at huv2
              simp [rank] at heq
        | inl y₁ =>
          cases v₂ with
          | inr e₂ =>
            cases y₁ with
            | core _ => exact False.elim (by cases h₁.2)
            | gad c₁ g₁ w₁ =>
              rcases h₁ with ⟨rfl, rfl, huv1⟩
              cases w₁ <;> simp [gadAdj] at huv1
              simp [rank] at heq
          | inl y₂ =>
            cases y₁ with
            | core _ => exact False.elim (by cases h₁.2)
            | gad c₁ g₁ w₁ =>
              rcases h₁ with ⟨rfl, rfl, huv1⟩
              cases y₂ with
              | core _ => exact False.elim (by cases h₂.2)
              | gad c₂ g₂ w₂ =>
                rcases h₂ with ⟨rfl, rfl, huv2⟩
                cases w₁ <;> cases w₂ <;> simp [gadAdj] at huv1 huv2
                rfl
      | sleaf i j =>
        cases v₁ with
        | inr _ => exact False.elim h₁
        | inl y₁ =>
          cases v₂ with
          | inr _ => exact False.elim h₂
          | inl y₂ =>
            cases y₁ with
            | core _ => exact False.elim (by cases h₁.2)
            | gad c₁ g₁ w₁ =>
              rcases h₁ with ⟨rfl, rfl, huv1⟩
              cases y₂ with
              | core _ => exact False.elim (by cases h₂.2)
              | gad c₂ g₂ w₂ =>
                rcases h₂ with ⟨rfl, rfl, huv2⟩
                cases w₁ <;> cases w₂ <;> simp [gadAdj] at huv1 huv2
                subst huv1; subst huv2; rfl

lemma rank_surj {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool)
    (u : V k withExtra) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < rank k withExtra u u) :
    ∃ v, (G k withExtra).Adj u v ∧ rank k withExtra u v = r := by
  rw [rank_self_val] at hr2
  cases u with
  | inr e =>
    dsimp only at hr2
    have hr : r = 1 := by omega
    subst hr
    have hk1 : 0 < k - 1 := by omega
    have h2k : 0 < 2 * (k - 1) := by omega
    exact ⟨Sum.inl (.gad 0 ⟨0, h2k⟩ (.rleaf ⟨0, hk1⟩)), ⟨rfl, rfl, rfl⟩, rfl⟩
  | inl x =>
    cases x with
    | core c =>
      dsimp only at hr2
      by_cases h1 : r = 1
      · subst h1
        refine ⟨Sum.inl (.core (c + 1)), ?_, ?_⟩
        · change c ≠ c + 1; fin_cases c <;> decide
        · have hne : c + 1 ≠ c := by fin_cases c <;> decide
          simp [rank, hne]
      · by_cases h2 : r ≤ k
        · refine ⟨Sum.inl (.gad c ⟨r - 2, by omega⟩ .root), ⟨rfl, rfl⟩, ?_⟩
          simp only [rank]
          rw [if_pos (by omega)]; omega
        · by_cases h3 : r = k + 1
          · subst h3
            refine ⟨Sum.inl (.core (c + 2)), ?_, ?_⟩
            · change c ≠ c + 2; fin_cases c <;> decide
            · have hne1 : c + 2 ≠ c := by fin_cases c <;> decide
              have hne2 : c + 2 ≠ c + 1 := by fin_cases c <;> decide
              simp [rank, hne1, hne2]
          · refine ⟨Sum.inl (.gad c ⟨r - 3, by omega⟩ .root), ⟨rfl, rfl⟩, ?_⟩
            simp only [rank]
            rw [if_neg (by omega)]; omega
    | gad c g w =>
      cases w with
      | root =>
        dsimp only at hr2
        by_cases h1 : r = 1
        · subst h1; exact ⟨Sum.inl (.gad c g .center), ⟨rfl, rfl, trivial⟩, rfl⟩
        · by_cases h2 : r ≤ k
          · refine ⟨Sum.inl (.gad c g (.spine ⟨r - 2, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
            simp [rank]; omega
          · by_cases h3 : r ≤ 2 * k - 1
            · refine ⟨Sum.inl (.gad c g (.rleaf ⟨r - (k + 1), by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
              simp [rank]; omega
            · exact ⟨Sum.inl (.core c), ⟨rfl, rfl⟩, by simp [rank]; omega⟩
      | center =>
        dsimp only at hr2
        by_cases h1 : r = 1
        · subst h1; exact ⟨Sum.inl (.gad c g .root), ⟨rfl, rfl, trivial⟩, rfl⟩
        · refine ⟨Sum.inl (.gad c g (.spine ⟨r - 2, by omega⟩)), ⟨rfl, rfl, trivial⟩, ?_⟩
          simp [rank]; omega
      | spine i =>
        dsimp only at hr2
        by_cases h1 : r = 1
        · subst h1; exact ⟨Sum.inl (.gad c g .root), ⟨rfl, rfl, trivial⟩, rfl⟩
        · by_cases h2 : r ≤ k
          · refine ⟨Sum.inl (.gad c g (.sleaf i ⟨r - 2, by omega⟩)), ⟨rfl, rfl, rfl⟩, ?_⟩
            simp [rank]; omega
          · exact ⟨Sum.inl (.gad c g .center), ⟨rfl, rfl, trivial⟩, by simp [rank]; omega⟩
      | rleaf j =>
        dsimp only at hr2
        by_cases h1 : r = 1
        · subst h1; exact ⟨Sum.inl (.gad c g .root), ⟨rfl, rfl, trivial⟩, rfl⟩
        · have hcond : withExtra = true ∧ c.val = 0 ∧ g.val = 0 ∧ j.val = 0 := by
            by_contra hc; rw [if_neg hc] at hr2; omega
          rcases hcond with ⟨hwe, hc, hg, hj⟩
          have hr : r = 2 := by simp [hwe, hc, hg, hj] at hr2; omega
          subst hr
          refine ⟨Sum.inr ⟨0, by simp [hwe]⟩, ⟨hc, hg, hj⟩, rfl⟩
      | sleaf i j =>
        dsimp only at hr2
        have hr : r = 1 := by omega
        subst hr
        exact ⟨Sum.inl (.gad c g (.spine i)), ⟨rfl, rfl, rfl⟩, rfl⟩

/-- The strict preference profile on `TwoDeg.G k withExtra` (`k ≥ 2`). -/
def profile (k : ℕ) (hk : 2 ≤ k) (withExtra : Bool) : GraphProfile (G k withExtra) :=
  GraphProfile.ofSurj (rank k withExtra)
    (rank_self_pos withExtra)
    (fun _ _ h ↦ rank_pos_of_adj hk withExtra h)
    (fun _ _ h ↦ rank_lt_self_of_adj hk withExtra h)
    (fun u v₁ v₂ h₁ h₂ heq ↦ rank_inj hk withExtra u v₁ v₂ h₁ h₂ heq)
    (fun u _ hr1 hr2 ↦ rank_surj hk withExtra u hr1 hr2)

theorem degree_le_two_mul {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) (u : V k withExtra) :
    (G k withExtra).degree u ≤ 2 * k := by
  have hself := (profile k hk withExtra).rank_self u
  change rank k withExtra u u = (G k withExtra).degree u + 1 at hself
  rw [rank_self_val] at hself
  cases u with
  | inr _ => dsimp only at hself; omega
  | inl x =>
    cases x with
    | core _ => dsimp only at hself; omega
    | gad c g w =>
      cases w <;> dsimp only at hself
      all_goals try omega
      split_ifs at hself <;> omega

/-- Core lemma: in any `k`-stable matching `μ` for `profile k hk withExtra`, no gadget root
can match its core vertex. -/
lemma gadget_root_ne_core {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool)
    {μ : Matching (V k withExtra)}
    (hstab : IsKStable (G k withExtra) (profile k hk withExtra).rank k μ)
    (c : Fin 3) (g : Fin (2 * (k - 1))) :
    μ.val (Sum.inl (.gad c g .root)) ≠ Sum.inl (.core c) := by
  intro hrc
  let vr : V k withExtra := Sum.inl (.gad c g .root)
  let vw : V k withExtra := Sum.inl (.gad c g .center)
  have hrr : (profile k hk withExtra).rank vr (μ.val vr) = 2 * k := by
    change rank k withExtra vr (μ.val vr) = 2 * k
    rw [hrc]; rfl
  have hacc_w := hstab.1 vw
  rcases hacc_w with hww | hadj_w
  · -- `center` is unmatched: `(root, center)` `k`-blocks `μ`.
    apply hstab.2 vr vw
    refine ⟨⟨rfl, rfl, trivial⟩, ?_, ?_, ?_⟩
    · intro h; rw [hrc] at h; dsimp [vw] at h; cases h
    · rw [hrr]; change 1 + k ≤ 2 * k; omega
    · rw [hww]; change 1 + k ≤ k + 1; omega
  · -- `center` is matched to an adjacent vertex, which must be `root` (impossible) or `spine i`.
    cases hμw : μ.val vw with
    | inr _ => rw [hμw] at hadj_w; exact False.elim hadj_w
    | inl y =>
      rw [hμw] at hadj_w
      cases y with
      | core _ => exact False.elim (by cases hadj_w.2)
      | gad c' g' u' =>
        rcases hadj_w with ⟨rfl, rfl, huv⟩
        cases u' with
        | root =>
          have h1 : μ.val vr = vw := by
            have := μ.2 vw; rwa [hμw] at this
          rw [hrc] at h1; dsimp [vw] at h1; cases h1
        | center => exact False.elim huv
        | rleaf _ => exact False.elim huv
        | sleaf _ _ => exact False.elim huv
        | spine i =>
          -- `center` matched `spine i`, so `spine i` matched `center` at rank `k + 1`:
          -- `(root, spine i)` `k`-blocks `μ`!
          let vi : V k withExtra := Sum.inl (.gad c g (.spine i))
          have hμi : μ.val vi = vw := by
            have := μ.2 vw; rwa [hμw] at this
          apply hstab.2 vr vi
          refine ⟨⟨rfl, rfl, trivial⟩, ?_, ?_, ?_⟩
          · intro h; rw [hrc] at h; dsimp [vi] at h; cases h
          · rw [hrr]; change (2 + i.val) + k ≤ 2 * k; have := i.isLt; omega
          · rw [hμi]; change 1 + k ≤ k + 1; omega

/-- No `k`-stable matching exists for `profile k hk withExtra`. -/
theorem no_kStable {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool)
    (μ : Matching (V k withExtra)) :
    ¬ IsKStable (G k withExtra) (profile k hk withExtra).rank k μ := by
  intro hstab
  -- Every core vertex can only match itself or another core vertex.
  have hcore_closed : ∀ c : Fin 3,
      ∃ c' : Fin 3, μ.val (Sum.inl (.core c)) = Sum.inl (.core c') := by
    intro c
    rcases hstab.1 (Sum.inl (.core c)) with hfix | hadj
    · exact ⟨c, hfix⟩
    · cases hμ : μ.val (Sum.inl (.core c)) with
      | inr _ => rw [hμ] at hadj; exact False.elim hadj
      | inl y =>
        rw [hμ] at hadj
        cases y with
        | core c' => exact ⟨c', rfl⟩
        | gad c' g u =>
          rcases hadj with ⟨rfl, rfl⟩
          have hinv : μ.val (Sum.inl (.gad c g .root)) = Sum.inl (.core c) := by
            have := μ.2 (Sum.inl (.core c)); rwa [hμ] at this
          exact absurd hinv (gadget_root_ne_core hk withExtra hstab c g)
  -- Helper: if core `c` is unmatched, then `(c, c + 1)` or `(c + 2, c)` `k`-blocks `μ`.
  have hno_unmatched : ∀ c : Fin 3, μ.val (Sum.inl (.core c)) ≠ Sum.inl (.core c) := by
    intro c hfix
    obtain ⟨c1, hc1⟩ := hcore_closed (c + 1)
    have hc1_ne : c1 ≠ c := by
      intro h; subst h
      have := μ.2 (Sum.inl (.core (c1 + 1)))
      rw [hc1, hfix] at this
      have hcc : c1 = c1 + 1 := by injection this with h'; injection h'
      fin_cases c1 <;> simp at hcc
    by_cases hc1_self : c1 = c + 1
    · -- `c` and `c + 1` are both unmatched: `(c, c + 1)` `k`-blocks `μ`.
      apply hstab.2 (Sum.inl (.core c)) (Sum.inl (.core (c + 1)))
      refine ⟨by change c ≠ c + 1; fin_cases c <;> decide,
        by rw [hfix]; intro h; injection h with h'; injection h'; fin_cases c <;> simp at *,
        ?_, ?_⟩
      · rw [hfix]
        have hne : c + 1 ≠ c := by fin_cases c <;> decide
        change rank k withExtra (Sum.inl (.core c)) (Sum.inl (.core (c + 1))) + k ≤
          rank k withExtra (Sum.inl (.core c)) (Sum.inl (.core c))
        simp [rank, hne]; omega
      · rw [hc1, hc1_self]
        have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
        have hne2 : c ≠ (c + 1) + 1 := by fin_cases c <;> decide
        change rank k withExtra (Sum.inl (.core (c + 1))) (Sum.inl (.core c)) + k ≤
          rank k withExtra (Sum.inl (.core (c + 1))) (Sum.inl (.core (c + 1)))
        simp [rank, hne1, hne2]; omega
    · -- `c + 1` must match `c + 2`, so `c + 2` matches `c + 1` (rank `k + 1` on `c + 2`):
      -- `(c + 2, c)` `k`-blocks `μ`!
      have hc1_2 : c1 = c + 2 := by fin_cases c <;> fin_cases c1 <;> simp_all
      have hμ2 : μ.val (Sum.inl (.core (c + 2))) = Sum.inl (.core (c + 1)) := by
        have := μ.2 (Sum.inl (.core (c + 1)))
        rw [hc1, hc1_2] at this
        exact this
      apply hstab.2 (Sum.inl (.core (c + 2))) (Sum.inl (.core c))
      refine ⟨by change c + 2 ≠ c; fin_cases c <;> decide,
        by rw [hμ2]; intro h; injection h with h'; injection h'; fin_cases c <;> simp at *,
        ?_, ?_⟩
      · rw [hμ2]
        have h1 : c ≠ c + 2 := by fin_cases c <;> decide
        have h2 : c = (c + 2) + 1 := by fin_cases c <;> decide
        have h3 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
        have h4 : c + 1 ≠ (c + 2) + 1 := by fin_cases c <;> decide
        change rank k withExtra (Sum.inl (.core (c + 2))) (Sum.inl (.core c)) + k ≤
          rank k withExtra (Sum.inl (.core (c + 2))) (Sum.inl (.core (c + 1)))
        dsimp only [rank]
        rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]
        omega
      · rw [hfix]
        have h1 : c + 2 ≠ c := by fin_cases c <;> decide
        have h2 : c + 2 ≠ c + 1 := by fin_cases c <;> decide
        change rank k withExtra (Sum.inl (.core c)) (Sum.inl (.core (c + 2))) + k ≤
          rank k withExtra (Sum.inl (.core c)) (Sum.inl (.core c))
        simp only [rank, h1, h2, ↓reduceIte]; omega
  -- Three core vertices cannot form a fixed-point-free involution!
  obtain ⟨c0, hc0⟩ := hcore_closed 0
  obtain ⟨c1, hc1⟩ := hcore_closed 1
  obtain ⟨c2, hc2⟩ := hcore_closed 2
  have h00 : c0 ≠ 0 := fun h ↦ hno_unmatched 0 (by rw [hc0, h])
  have h11 : c1 ≠ 1 := fun h ↦ hno_unmatched 1 (by rw [hc1, h])
  have h22 : c2 ≠ 2 := fun h ↦ hno_unmatched 2 (by rw [hc2, h])
  have hinv0 : μ.val (Sum.inl (.core c0)) = Sum.inl (.core 0) := by
    have := μ.2 (Sum.inl (.core 0)); rwa [hc0] at this
  have hinv1 : μ.val (Sum.inl (.core c1)) = Sum.inl (.core 1) := by
    have := μ.2 (Sum.inl (.core 1)); rwa [hc1] at this
  have hinv2 : μ.val (Sum.inl (.core c2)) = Sum.inl (.core 2) := by
    have := μ.2 (Sum.inl (.core 2)); rwa [hc2] at this
  have hc0_cases : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by fin_cases c0 <;> simp
  have hc1_cases : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by fin_cases c1 <;> simp
  have hc2_cases : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 := by fin_cases c2 <;> simp
  rcases hc0_cases with rfl | rfl | rfl
  · exact h00 rfl
  · rcases hc2_cases with rfl | rfl | rfl
    · rw [hc0] at hinv2; cases hinv2
    · rw [hinv0] at hinv2; cases hinv2
    · exact h22 rfl
  · rcases hc1_cases with rfl | rfl | rfl
    · rw [hc0] at hinv1; cases hinv1
    · exact h11 rfl
    · rw [hinv0] at hinv1; cases hinv1

/-- Exact stability threshold `K(TwoDeg.G k withExtra) = k + 1` for every `k ≥ 2`. -/
theorem graphThreshold_G {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) :
    graphThreshold (G k withExtra) = k + 1 := by
  have hle : graphThreshold (G k withExtra) ≤ k + 1 := by
    refine graphThreshold_le (by omega) fun p ↦ ?_
    refine exists_isKStable_of_rank_self_le (G k withExtra) p.rank (k + 1)
      (fun _ _ h ↦ p.rank_pos _ _ h) (fun v ↦ ?_)
    have hdeg := degree_le_two_mul hk withExtra v
    have hself := p.rank_self v
    omega
  have hgt : k < graphThreshold (G k withExtra) := by
    by_contra h
    push_neg at h
    have hb : GraphBound (G k withExtra) k :=
      (graphThreshold_spec (G k withExtra)).2.of_le h
    obtain ⟨μ, hμ⟩ := hb (profile k hk withExtra)
    exact no_kStable hk withExtra μ hμ
  omega

/-! ### Explicit treewidth-`≤ 2` tree decomposition -/

/-- Any graph defined by a parent map with strictly decreasing depth is acyclic. -/
lemma isAcyclic_of_parent {ι : Type*} [DecidableEq ι] (parent : ι → Option ι) (depth : ι → ℕ)
    (hdec : ∀ a b, parent a = some b → depth b < depth a) :
    (SimpleGraph.mk (Adj := fun a b ↦ parent a = some b ∨ parent b = some a)
      (by intro a b h; exact h.symm)
      (by intro a h; rcases h with h | h <;> exact Nat.lt_irrefl _ (hdec a a h))).IsAcyclic := by
  set T : SimpleGraph ι := SimpleGraph.mk (Adj := fun a b ↦ parent a = some b ∨ parent b = some a)
    (by intro a b h; exact h.symm)
    (by intro a h; rcases h with h | h <;> exact Nat.lt_irrefl _ (hdec a a h))
  intro u c hc
  let S : Finset ι := c.support.toFinset
  have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S depth hSne
  have hv : v ∈ c.support := List.mem_toFinset.mp hvS
  let c' : T.Walk v v := c.rotate hv
  have hc' : c'.IsCycle := hc.rotate hv
  have hmax' : ∀ x, x ∈ c'.support → depth x ≤ depth v := by
    intro x hx
    rw [c'.support_eq_cons, List.mem_cons] at hx
    rcases hx with rfl | hxtail
    · exact le_rfl
    · have hctail : x ∈ c.support.tail :=
        ((SimpleGraph.Walk.support_rotate c hv).perm.mem_iff).mp hxtail
      have hcs : x ∈ c.support := by
        rw [c.support_eq_cons]; exact List.mem_cons_of_mem _ hctail
      exact hvmax x (List.mem_toFinset.mpr hcs)
  have hpar : ∀ w, T.Adj v w → w ∈ c'.support → parent v = some w := by
    intro w hadj hw
    rcases hadj with h | h
    · exact h
    · exfalso; have := hdec w v h; have := hmax' w hw; omega
  cases hc'eq : c' with
  | nil => exact hc'.ne_nil hc'eq
  | cons hadj1 rest =>
    rename_i w₁
    have hnodup : c'.edges.Nodup := hc'.edges_nodup
    rw [hc'eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    rw [hc'eq, SimpleGraph.Walk.length_cons] at hlen
    cases hrev : rest.reverse with
    | nil =>
      have hrl : rest.length = 0 := by
        have := congr_arg SimpleGraph.Walk.length hrev
        simpa using this
      omega
    | cons hadj2 rest2 =>
      rename_i w₂
      have hw1 : w₁ ∈ c'.support := by rw [hc'eq]; simp
      have hw2 : w₂ ∈ c'.support := by
        have hmem : w₂ ∈ rest.reverse.support := by rw [hrev]; simp
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
        rw [hc'eq, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hmem
      have heq : w₁ = w₂ := Option.some.inj ((hpar w₁ hadj1 hw1).symm.trans (hpar w₂ hadj2 hw2))
      have hmem_e : s(v, w₂) ∈ rest.edges := by
        have h1 : s(v, w₂) ∈ rest.reverse.edges := by rw [hrev]; simp
        rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
      rw [← heq] at hmem_e
      exact hnodup.1 hmem_e

/-- Bag indices inside a single blocker gadget `B_k`. -/
inductive GadgetBag (k : ℕ) where
  | gRoot
  | gCenter
  | gSpine (i : Fin (k - 1))
  | gRleaf (j : Fin (k - 1))
  | gSleaf (i j : Fin (k - 1))
  deriving DecidableEq

/-- Sum equivalence giving a canonical `Fintype` instance on `GadgetBag k`. -/
def gadgetBagEquiv (k : ℕ) :
    GadgetBag k ≃ Unit ⊕ Unit ⊕ Fin (k - 1) ⊕ Fin (k - 1) ⊕ (Fin (k - 1) × Fin (k - 1)) where
  toFun
    | .gRoot => Sum.inl ()
    | .gCenter => Sum.inr (Sum.inl ())
    | .gSpine i => Sum.inr (Sum.inr (Sum.inl i))
    | .gRleaf j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .gSleaf i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))
  invFun
    | Sum.inl () => .gRoot
    | Sum.inr (Sum.inl ()) => .gCenter
    | Sum.inr (Sum.inr (Sum.inl i)) => .gSpine i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .gRleaf j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) => .gSleaf i j
  left_inv b := by cases b <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | i | j | ⟨i, j⟩ <;> rfl

instance (k : ℕ) : Fintype (GadgetBag k) := Fintype.ofEquiv _ (gadgetBagEquiv k).symm

/-- Bag index type for the width-`2` tree decomposition of `TwoDeg.G k withExtra`. -/
inductive BagIdx (k : ℕ) (withExtra : Bool) where
  | core
  | gad (c : Fin 3) (g : Fin (2 * (k - 1))) (b : GadgetBag k)
  | extra (e : Fin (if withExtra then 1 else 0))
  deriving DecidableEq

/-- Sum equivalence giving a canonical `Fintype` instance on `BagIdx k withExtra`. -/
def bagIdxEquiv (k : ℕ) (withExtra : Bool) :
    BagIdx k withExtra ≃
      Unit ⊕ (Fin 3 × Fin (2 * (k - 1)) × GadgetBag k) ⊕ Fin (if withExtra then 1 else 0) where
  toFun
    | .core => Sum.inl ()
    | .gad c g b => Sum.inr (Sum.inl (c, g, b))
    | .extra e => Sum.inr (Sum.inr e)
  invFun
    | Sum.inl () => .core
    | Sum.inr (Sum.inl (c, g, b)) => .gad c g b
    | Sum.inr (Sum.inr e) => .extra e
  left_inv b := by cases b <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨c, g, b⟩ | e <;> rfl

instance (k : ℕ) (withExtra : Bool) : Fintype (BagIdx k withExtra) :=
  Fintype.ofEquiv _ (bagIdxEquiv k withExtra).symm

/-- Parent pointer defining the rooted decomposition tree of `TwoDeg.G k withExtra` (`k ≥ 2`). -/
def bagParent {k : ℕ} (hk : 2 ≤ k) {withExtra : Bool} :
    BagIdx k withExtra → Option (BagIdx k withExtra)
  | .core => none
  | .gad _ _ .gRoot => some .core
  | .gad c g .gCenter => some (.gad c g .gRoot)
  | .gad c g (.gSpine _) => some (.gad c g .gCenter)
  | .gad c g (.gRleaf _) => some (.gad c g .gRoot)
  | .gad c g (.gSleaf i _) => some (.gad c g (.gSpine i))
  | .extra _ => some (.gad 0 ⟨0, by omega⟩ (.gRleaf ⟨0, by omega⟩))

/-- Depth of each bag in the rooted decomposition tree. -/
def bagDepth {k : ℕ} {withExtra : Bool} : BagIdx k withExtra → ℕ
  | .core => 0
  | .gad _ _ .gRoot => 1
  | .gad _ _ .gCenter => 2
  | .gad _ _ (.gRleaf _) => 2
  | .gad _ _ (.gSpine _) => 3
  | .extra _ => 3
  | .gad _ _ (.gSleaf _ _) => 4

lemma bagDepth_parent_lt {k : ℕ} (hk : 2 ≤ k) {withExtra : Bool}
    (a b : BagIdx k withExtra) (h : bagParent hk a = some b) :
    bagDepth b < bagDepth a := by
  cases a with
  | core => simp [bagParent] at h
  | extra _ => simp [bagParent] at h; subst h; simp [bagDepth]
  | gad c g gb =>
    cases gb <;> simp [bagParent] at h <;> subst h <;> simp [bagDepth]

/-- The decomposition tree `T` for `TwoDeg.G k withExtra` (`k ≥ 2`). -/
def bagTree {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) : SimpleGraph (BagIdx k withExtra) where
  Adj a b := bagParent hk a = some b ∨ bagParent hk b = some a
  symm _ _ h := h.symm
  loopless a h := by rcases h with h | h <;> exact Nat.lt_irrefl _ (bagDepth_parent_lt hk a a h)

lemma bagTree_isTree {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) :
    (bagTree hk withExtra).IsTree := by
  refine ⟨?_, isAcyclic_of_parent (bagParent hk) bagDepth (bagDepth_parent_lt hk)⟩
  have hreach : ∀ b : BagIdx k withExtra, (bagTree hk withExtra).Reachable b .core := by
    intro b
    cases b with
    | core => exact SimpleGraph.Reachable.refl _
    | extra e =>
      have h1 : (bagTree hk withExtra).Adj (.extra e) (.gad 0 ⟨0, by omega⟩ (.gRleaf ⟨0, by omega⟩)) :=
        Or.inl rfl
      have h2 : (bagTree hk withExtra).Adj (.gad 0 ⟨0, by omega⟩ (.gRleaf ⟨0, by omega⟩))
          (.gad 0 ⟨0, by omega⟩ .gRoot) := Or.inl rfl
      have h3 : (bagTree hk withExtra).Adj (.gad 0 ⟨0, by omega⟩ .gRoot) .core := Or.inl rfl
      exact h1.reachable.trans (h2.reachable.trans h3.reachable)
    | gad c g gb =>
      cases gb with
      | gRoot => exact SimpleGraph.Adj.reachable (Or.inl rfl)
      | gCenter =>
        exact (SimpleGraph.Adj.reachable (Or.inl rfl)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
      | gRleaf j =>
        exact (SimpleGraph.Adj.reachable (Or.inl rfl)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
      | gSpine i =>
        exact (SimpleGraph.Adj.reachable (Or.inl rfl)).trans
          ((SimpleGraph.Adj.reachable (Or.inl rfl)).trans (SimpleGraph.Adj.reachable (Or.inl rfl)))
      | gSleaf i j =>
        exact (SimpleGraph.Adj.reachable (Or.inl rfl)).trans
          ((SimpleGraph.Adj.reachable (Or.inl rfl)).trans
            ((SimpleGraph.Adj.reachable (Or.inl rfl)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))))
  haveI : Nonempty (BagIdx k withExtra) := ⟨.core⟩
  refine ⟨fun a b ↦ (hreach a).trans (hreach b).symm⟩

/-- Bags of the width-`2` tree decomposition of `TwoDeg.G k withExtra` (every bag has size `≤ 3`). -/
def bag {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) : BagIdx k withExtra → Finset (V k withExtra)
  | .core => {Sum.inl (.core 0), Sum.inl (.core 1), Sum.inl (.core 2)}
  | .gad c g .gRoot => {Sum.inl (.core c), Sum.inl (.gad c g .root)}
  | .gad c g .gCenter => {Sum.inl (.gad c g .root), Sum.inl (.gad c g .center)}
  | .gad c g (.gSpine i) =>
      {Sum.inl (.gad c g .root), Sum.inl (.gad c g .center), Sum.inl (.gad c g (.spine i))}
  | .gad c g (.gRleaf j) => {Sum.inl (.gad c g .root), Sum.inl (.gad c g (.rleaf j))}
  | .gad c g (.gSleaf i j) => {Sum.inl (.gad c g (.spine i)), Sum.inl (.gad c g (.sleaf i j))}
  | .extra e => {Sum.inl (.gad 0 ⟨0, by omega⟩ (.rleaf ⟨0, by omega⟩)), Sum.inr e}

lemma bag_card_le_three {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) (b : BagIdx k withExtra) :
    (bag hk withExtra b).card ≤ 3 := by
  cases b with
  | core =>
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
  | extra e =>
    exact le_trans Finset.card_le_two (by omega)
  | gad c g gb =>
    cases gb with
    | gSpine i =>
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
    | gRoot => exact le_trans Finset.card_le_two (by omega)
    | gCenter => exact le_trans Finset.card_le_two (by omega)
    | gRleaf j => exact le_trans Finset.card_le_two (by omega)
    | gSleaf i j => exact le_trans Finset.card_le_two (by omega)

lemma bag_edge_cover {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool)
    {u v : V k withExtra} (h : (G k withExtra).Adj u v) :
    ∃ b : BagIdx k withExtra, u ∈ bag hk withExtra b ∧ v ∈ bag hk withExtra b := by
  cases u with
  | inr e =>
    cases v with
    | inr _ => exact False.elim h
    | inl y =>
      cases y with
      | core _ => exact False.elim h
      | gad c g w =>
        cases w with
        | rleaf j =>
          rcases h with ⟨hc, hg, hj⟩
          have hc0 : c = 0 := Fin.ext hc
          have hg0 : g = ⟨0, by omega⟩ := Fin.ext hg
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [hc0, hg0, hj0]
          exact ⟨.extra e, by simp [bag], by simp [bag]⟩
        | _ => exact False.elim h
  | inl x =>
    cases v with
    | inr e =>
      cases x with
      | core _ => exact False.elim h
      | gad c g w =>
        cases w with
        | rleaf j =>
          rcases h with ⟨hc, hg, hj⟩
          have hc0 : c = 0 := Fin.ext hc
          have hg0 : g = ⟨0, by omega⟩ := Fin.ext hg
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [hc0, hg0, hj0]
          exact ⟨.extra e, by simp [bag], by simp [bag]⟩
        | _ => exact False.elim h
    | inl y =>
      cases x with
      | core c₁ =>
        cases y with
        | core c₂ =>
          refine ⟨.core, ?_, ?_⟩
          · fin_cases c₁ <;> simp [bag]
          · fin_cases c₂ <;> simp [bag]
        | gad c₂ g₂ w₂ =>
          rcases h with ⟨rfl, rfl⟩
          exact ⟨.gad c₁ g₂ .gRoot, by simp [bag], by simp [bag]⟩
      | gad c₁ g₁ w₁ =>
        cases y with
        | core c₂ =>
          rcases h with ⟨rfl, rfl⟩
          exact ⟨.gad c₁ g₁ .gRoot, by simp [bag], by simp [bag]⟩
        | gad c₂ g₂ w₂ =>
          rcases h with ⟨rfl, rfl, huv⟩
          cases w₁ <;> cases w₂ <;> simp [gadAdj] at huv
          · exact ⟨.gad c₁ g₁ .gCenter, by simp [bag], by simp [bag]⟩
          · rename_i i; exact ⟨.gad c₁ g₁ (.gSpine i), by simp [bag], by simp [bag]⟩
          · rename_i j; exact ⟨.gad c₁ g₁ (.gRleaf j), by simp [bag], by simp [bag]⟩
          · exact ⟨.gad c₁ g₁ .gCenter, by simp [bag], by simp [bag]⟩
          · rename_i i; exact ⟨.gad c₁ g₁ (.gSpine i), by simp [bag], by simp [bag]⟩
          · rename_i i; exact ⟨.gad c₁ g₁ (.gSpine i), by simp [bag], by simp [bag]⟩
          · rename_i i; exact ⟨.gad c₁ g₁ (.gSpine i), by simp [bag], by simp [bag]⟩
          · rename_i i i' j; subst huv
            exact ⟨.gad c₁ g₁ (.gSleaf i j), by simp [bag], by simp [bag]⟩
          · rename_i j; exact ⟨.gad c₁ g₁ (.gRleaf j), by simp [bag], by simp [bag]⟩
          · rename_i i' j i; subst huv
            exact ⟨.gad c₁ g₁ (.gSleaf i' j), by simp [bag], by simp [bag]⟩

/-- The canonical root bag containing a vertex `v : V k withExtra`. -/
def rootBag {k : ℕ} (withExtra : Bool) : V k withExtra → BagIdx k withExtra
  | Sum.inl (.core _) => .core
  | Sum.inl (.gad c g .root) => .gad c g .gRoot
  | Sum.inl (.gad c g .center) => .gad c g .gCenter
  | Sum.inl (.gad c g (.spine i)) => .gad c g (.gSpine i)
  | Sum.inl (.gad c g (.rleaf j)) => .gad c g (.gRleaf j)
  | Sum.inl (.gad c g (.sleaf i j)) => .gad c g (.gSleaf i j)
  | Sum.inr e => .extra e

lemma mem_bag_rootBag {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) (v : V k withExtra) :
    v ∈ bag hk withExtra (rootBag withExtra v) := by
  cases v with
  | inr e => simp [rootBag, bag]
  | inl x =>
    cases x with
    | core c => fin_cases c <;> simp [rootBag, bag]
    | gad c g w => cases w <;> simp [rootBag, bag]

lemma bag_connected {k : ℕ} (hk : 2 ≤ k) (withExtra : Bool) (v : V k withExtra) :
    ((bagTree hk withExtra).induce {b : BagIdx k withExtra | v ∈ bag hk withExtra b}).Connected := by
  let S : Set (BagIdx k withExtra) := {b | v ∈ bag hk withExtra b}
  let r : S := ⟨rootBag withExtra v, mem_bag_rootBag hk withExtra v⟩
  have hreach : ∀ b : S, ((bagTree hk withExtra).induce S).Reachable b r := by
    rintro ⟨b, hb⟩
    cases v with
    | inr e =>
      cases b with
      | core => simp [S, bag] at hb
      | extra e' =>
        simp [S, bag] at hb; subst hb; exact SimpleGraph.Reachable.refl _
      | gad c g gb => cases gb <;> simp [S, bag] at hb
    | inl x =>
      cases x with
      | core c =>
        cases b with
        | core => exact SimpleGraph.Reachable.refl _
        | extra e => simp [S, bag] at hb
        | gad c' g' gb =>
          cases gb <;> simp [S, bag] at hb
          subst hb
          exact SimpleGraph.Adj.reachable (show (bagTree hk withExtra).Adj (.gad c g' .gRoot) .core from Or.inl rfl)
      | gad c g w =>
        cases w with
        | root =>
          cases b with
          | core => simp [S, bag] at hb
          | extra e => simp [S, bag] at hb
          | gad c' g' gb =>
            cases gb with
            | gRoot =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl⟩; exact SimpleGraph.Reachable.refl _
            | gCenter =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl⟩
              exact SimpleGraph.Adj.reachable (show (bagTree hk withExtra).Adj (.gad c g .gCenter) (.gad c g .gRoot) from Or.inl rfl)
            | gRleaf j =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl⟩
              exact SimpleGraph.Adj.reachable (show (bagTree hk withExtra).Adj (.gad c g (.gRleaf j)) (.gad c g .gRoot) from Or.inl rfl)
            | gSpine i =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl⟩
              let mid : S := ⟨.gad c g .gCenter, by simp [S, bag]⟩
              have h1 : ((bagTree hk withExtra).induce S).Adj ⟨.gad c g (.gSpine i), hb⟩ mid := Or.inl rfl
              have h2 : ((bagTree hk withExtra).induce S).Adj mid r := Or.inl rfl
              exact h1.reachable.trans h2.reachable
            | gSleaf i j => simp [S, bag] at hb
        | center =>
          cases b with
          | core => simp [S, bag] at hb
          | extra e => simp [S, bag] at hb
          | gad c' g' gb =>
            cases gb with
            | gCenter =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl⟩; exact SimpleGraph.Reachable.refl _
            | gSpine i =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl⟩
              exact SimpleGraph.Adj.reachable (show (bagTree hk withExtra).Adj (.gad c g (.gSpine i)) (.gad c g .gCenter) from Or.inl rfl)
            | gRoot => simp [S, bag] at hb
            | gRleaf j => simp [S, bag] at hb
            | gSleaf i j => simp [S, bag] at hb
        | spine i =>
          cases b with
          | core => simp [S, bag] at hb
          | extra e => simp [S, bag] at hb
          | gad c' g' gb =>
            cases gb with
            | gSpine i' =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl, rfl⟩; exact SimpleGraph.Reachable.refl _
            | gSleaf i' j =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl, rfl⟩
              exact SimpleGraph.Adj.reachable (show (bagTree hk withExtra).Adj (.gad c g (.gSleaf i j)) (.gad c g (.gSpine i)) from Or.inl rfl)
            | gRoot => simp [S, bag] at hb
            | gCenter => simp [S, bag] at hb
            | gRleaf j => simp [S, bag] at hb
        | rleaf j =>
          cases b with
          | core => simp [S, bag] at hb
          | extra e =>
            simp [S, bag] at hb; rcases hb with ⟨rfl, rfl, rfl⟩
            exact SimpleGraph.Adj.reachable
              (show (bagTree hk withExtra).Adj (.extra e) (.gad 0 ⟨0, by omega⟩ (.gRleaf ⟨0, by omega⟩)) from Or.inl rfl)
          | gad c' g' gb =>
            cases gb with
            | gRleaf j' =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl, rfl⟩; exact SimpleGraph.Reachable.refl _
            | gRoot => simp [S, bag] at hb
            | gCenter => simp [S, bag] at hb
            | gSpine i => simp [S, bag] at hb
            | gSleaf i j' => simp [S, bag] at hb
        | sleaf i j =>
          cases b with
          | core => simp [S, bag] at hb
          | extra e => simp [S, bag] at hb
          | gad c' g' gb =>
            cases gb with
            | gSleaf i' j' =>
              simp [S, bag] at hb; rcases hb with ⟨rfl, rfl, rfl, rfl⟩; exact SimpleGraph.Reachable.refl _
            | gRoot => simp [S, bag] at hb
            | gCenter => simp [S, bag] at hb
            | gSpine i' => simp [S, bag] at hb
            | gRleaf j' => simp [S, bag] at hb
  haveI : Nonempty S := ⟨r⟩
  exact ⟨fun a b ↦ (hreach a).trans (hreach b).symm⟩

end TwoDeg

/-! ### Pure top-level statements (Theorem 37) -/

/-- **Theorem 37a (unbounded threshold on `2`-degenerate, treewidth-`≤ 2`, `3`-colorable graphs).**
For every `k ≥ 1`, there exists a finite connected, `2`-degenerate, `3`-colorable graph `G` of
treewidth `≤ 2` (witnessed by an explicit tree decomposition of bag size `≤ 3`) and maximum degree
`≤ 2 * k` whose exact stability threshold is `graphThreshold G = k + 1`. -/
theorem exists_twoDegenerate_treewidth_two_graphThreshold_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      (∀ S : Finset α, S.Nonempty → ∃ v ∈ S, (S.filter (fun u ↦ G.Adj v u)).card ≤ 2) ∧
      (∃ c : α → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) ∧
      (∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (bag : ι → Finset α),
        T.IsTree ∧
        (∀ b, (bag b).card ≤ 3) ∧
        (∀ u v, G.Adj u v → ∃ b, u ∈ bag b ∧ v ∈ bag b) ∧
        (∀ v, (T.induce {b : ι | v ∈ bag b}).Connected)) ∧
      graphThreshold G = k + 1 := by
  by_cases hk2 : 2 ≤ k
  · refine ⟨TwoDeg.V k false, inferInstance, inferInstance, TwoDeg.G k false, inferInstance,
      TwoDeg.connected k hk2 false,
      TwoDeg.degree_le_two_mul hk2 false,
      TwoDeg.isTwoDegenerate k false,
      ⟨TwoDeg.color3, TwoDeg.color3_proper k false⟩,
      ⟨TwoDeg.BagIdx k false, inferInstance, TwoDeg.bagTree hk2 false, TwoDeg.bag hk2 false,
        TwoDeg.bagTree_isTree hk2 false,
        TwoDeg.bag_card_le_three hk2 false,
        fun _ _ h ↦ TwoDeg.bag_edge_cover hk2 false h,
        TwoDeg.bag_connected hk2 false⟩,
      TwoDeg.graphThreshold_G hk2 false⟩
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨Fin 3, inferInstance, inferInstance, (⊤ : SimpleGraph (Fin 3)), inferInstance,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun a b ↦ ?_⟩
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable hab
    · intro v; simp
    · intro S hS
      obtain ⟨v, hv⟩ := hS
      refine ⟨v, hv, ?_⟩
      have hsub : S.filter (fun u ↦ (⊤ : SimpleGraph (Fin 3)).Adj v u) ⊆ Finset.univ.erase v := by
        intro u hu
        simp only [Finset.mem_filter, SimpleGraph.top_adj] at hu
        exact Finset.mem_erase.mpr ⟨hu.2.symm, Finset.mem_univ u⟩
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · exact ⟨id, fun _ _ h ↦ h⟩
    · refine ⟨Unit, inferInstance, (⊥ : SimpleGraph Unit), fun _ ↦ Finset.univ,
        ⟨⟨fun a b ↦ by cases a; cases b; exact SimpleGraph.Reachable.refl _⟩,
          SimpleGraph.isAcyclic_bot⟩,
        fun _ ↦ by simp,
        fun _ _ _ ↦ ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩,
        fun v ↦ ?_⟩
      haveI : Nonempty {b : Unit | v ∈ (Finset.univ : Finset (Fin 3))} := ⟨⟨(), Finset.mem_univ _⟩⟩
      exact ⟨fun a b ↦ by
        rcases a with ⟨⟨⟩, ha⟩; rcases b with ⟨⟨⟩, hb⟩; exact SimpleGraph.Reachable.refl _⟩
    · have hle : graphThreshold (⊤ : SimpleGraph (Fin 3)) ≤ 2 := by
        refine graphThreshold_le (by omega) fun p ↦
          exists_isKStable_of_rank_self_le _ p.rank 2 (fun _ _ h ↦ p.rank_pos _ _ h) (fun v ↦ ?_)
        have hself := p.rank_self v
        simp at hself
        omega
      have hgt : 1 < graphThreshold (⊤ : SimpleGraph (Fin 3)) := by
        by_contra h
        push_neg at h
        exact not_graphBound_top_three ((graphThreshold_spec (⊤ : SimpleGraph (Fin 3))).2.of_le h)
      omega

/-- **Theorem 37b (even-order unbounded threshold on `2`-degenerate, treewidth-`≤ 2`,
`3`-colorable graphs).** For every `k ≥ 2`, there exists an even-order finite connected,
`2`-degenerate, `3`-colorable graph `G` of treewidth `≤ 2` and maximum degree `≤ 2 * k` with
`graphThreshold G = k + 1`. (For `k = 1`, every connected even-order graph with `Δ ≤ 2` is a
path or even cycle and hence bipartite with `K(G) = 1`, so `k ≥ 2` is sharp.) -/
theorem exists_even_twoDegenerate_treewidth_two_graphThreshold_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      2 ∣ Fintype.card α ∧
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      (∀ S : Finset α, S.Nonempty → ∃ v ∈ S, (S.filter (fun u ↦ G.Adj v u)).card ≤ 2) ∧
      (∃ c : α → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) ∧
      (∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (bag : ι → Finset α),
        T.IsTree ∧
        (∀ b, (bag b).card ≤ 3) ∧
        (∀ u v, G.Adj u v → ∃ b, u ∈ bag b ∧ v ∈ bag b) ∧
        (∀ v, (T.induce {b : ι | v ∈ bag b}).Connected)) ∧
      graphThreshold G = k + 1 :=
  ⟨TwoDeg.V k true, inferInstance, inferInstance, TwoDeg.G k true, inferInstance,
    TwoDeg.even_card_V_true k hk,
    TwoDeg.connected k hk true,
    TwoDeg.degree_le_two_mul hk true,
    TwoDeg.isTwoDegenerate k true,
    ⟨TwoDeg.color3, TwoDeg.color3_proper k true⟩,
    ⟨TwoDeg.BagIdx k true, inferInstance, TwoDeg.bagTree hk true, TwoDeg.bag hk true,
      TwoDeg.bagTree_isTree hk true,
      TwoDeg.bag_card_le_three hk true,
      fun _ _ h ↦ TwoDeg.bag_edge_cover hk true h,
      TwoDeg.bag_connected hk true⟩,
    TwoDeg.graphThreshold_G hk true⟩

/-- **Theorem 37c (`2`-degenerate, treewidth-`≤ 2`, `3`-colorable graphs attain the full degree
threshold).** For every `Δ : ℕ`, there exists a finite connected, `2`-degenerate, `3`-colorable
graph `G` of treewidth `≤ 2` and maximum degree `≤ Δ` such that
`graphThreshold G = degreeThreshold Δ`. -/
theorem exists_twoDegenerate_treewidth_two_attains_degreeThreshold (Δ : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ Δ) ∧
      (∀ S : Finset α, S.Nonempty → ∃ v ∈ S, (S.filter (fun u ↦ G.Adj v u)).card ≤ 2) ∧
      (∃ c : α → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) ∧
      (∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (bag : ι → Finset α),
        T.IsTree ∧
        (∀ b, (bag b).card ≤ 3) ∧
        (∀ u v, G.Adj u v → ∃ b, u ∈ bag b ∧ v ∈ bag b) ∧
        (∀ v, (T.induce {b : ι | v ∈ bag b}).Connected)) ∧
      graphThreshold G = degreeThreshold Δ := by
  have hdt_le : degreeThreshold Δ ≤ (Δ + 2) / 2 := by
    refine degreeThreshold_le (by omega) fun α _ G _ p hΔ ↦
      exists_isKStable_of_rank_self_le G p.rank ((Δ + 2) / 2)
        (fun _ _ h ↦ p.rank_pos _ _ h) (fun v ↦ ?_)
    have h1 := p.rank_self v
    have h2 := hΔ v
    omega
  by_cases hΔ2 : 2 ≤ Δ
  · obtain ⟨α, hfin, hdec, G, hdecAdj, hconn, hdeg, h2deg, h3col, htw, hK⟩ :=
      exists_twoDegenerate_treewidth_two_graphThreshold_eq (k := Δ / 2) (by omega)
    refine ⟨α, hfin, hdec, G, hdecAdj, hconn, fun v ↦ le_trans (hdeg v) (by omega),
      h2deg, h3col, htw, ?_⟩
    have hspec := degreeThreshold_spec Δ
    have hle : graphThreshold G ≤ degreeThreshold Δ :=
      graphThreshold_le hspec.1 (fun p ↦ hspec.2 α G p (fun v ↦ le_trans (hdeg v) (by omega)))
    omega
  · refine ⟨Fin 1, inferInstance, inferInstance, (⊥ : SimpleGraph (Fin 1)), inferInstance,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun a b ↦ by fin_cases a; fin_cases b; exact SimpleGraph.Reachable.refl _⟩
    · intro v; simp
    · intro S hS
      obtain ⟨v, hv⟩ := hS
      refine ⟨v, hv, ?_⟩
      simp
    · exact ⟨fun _ ↦ 0, fun _ _ h ↦ False.elim h⟩
    · refine ⟨Unit, inferInstance, (⊥ : SimpleGraph Unit), fun _ ↦ Finset.univ,
        ⟨⟨fun a b ↦ by cases a; cases b; exact SimpleGraph.Reachable.refl _⟩,
          SimpleGraph.isAcyclic_bot⟩,
        fun _ ↦ by simp,
        fun _ _ h ↦ False.elim h,
        fun v ↦ ?_⟩
      haveI : Nonempty {b : Unit | v ∈ (Finset.univ : Finset (Fin 1))} := ⟨⟨(), Finset.mem_univ _⟩⟩
      exact ⟨fun a b ↦ by
        rcases a with ⟨⟨⟩, ha⟩; rcases b with ⟨⟨⟩, hb⟩; exact SimpleGraph.Reachable.refl _⟩
    · have hspecG := graphThreshold_spec (⊥ : SimpleGraph (Fin 1))
      have hspecD := degreeThreshold_spec Δ
      have hle : graphThreshold (⊥ : SimpleGraph (Fin 1)) ≤ degreeThreshold Δ :=
        graphThreshold_le hspecD.1 (fun p ↦ hspecD.2 (Fin 1) (⊥ : SimpleGraph (Fin 1)) p (fun v ↦ by simp))
      omega

end Roommates

