import RoommatesGraph.Defs
import RoommatesGraph.Upper
import RoommatesGraph.Bipartite
import RoommatesGraph.Transport
import RoommatesGraph.BlockBound
import RoommatesGraph.TwoDegenerateUnbounded
import RoommatesGraph.HighGirthThreshold
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Strong-3-Coloring / Bounded-Treewidth + `K_{2,t}`-Free Stability Bounds, Chordal `K_{2,t}`-Free Bounds, and Outerplanar Thresholds (Theorem 48)
-/

namespace Roommates

/-! ### Section 1: Standard definitions -/

/-- Every two distinct vertices of `G` share at most `c` common neighbors (`G` is `K_{2, c+1}`-free;
`c = 1` is `C_4`-free, `c = 2` is `K_{2,3}`-free). -/
def CodegreeLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card ≤ c

/-- Relative to a linear ordering `e : V ≃ Fin n`, `x` is strongly `2`-reachable from `v`
(`e x < e v`) if there is a walk of length `1` or `2` from `v` to `x` whose internal vertex
(if any) exceeds `v` in `e`. -/
def StrongReach2 {V : Type*} {n : ℕ} (G : SimpleGraph V) (e : V ≃ Fin n) (v x : V) : Prop :=
  e x < e v ∧ (G.Adj v x ∨ ∃ y : V, e v < e y ∧ G.Adj v y ∧ G.Adj y x)

/-- Relative to a linear ordering `e : V ≃ Fin n`, `x` is strongly `3`-reachable from `v`
(`e x < e v`) if there is a walk of length `1`, `2`, or `3` from `v` to `x` whose internal
vertices all exceed `v` in `e`. -/
def StrongReach3 {V : Type*} {n : ℕ} (G : SimpleGraph V) (e : V ≃ Fin n) (v x : V) : Prop :=
  e x < e v ∧
    (G.Adj v x ∨
     (∃ y : V, e v < e y ∧ G.Adj v y ∧ G.Adj y x) ∨
     (∃ y z : V, e v < e y ∧ e v < e z ∧ G.Adj v y ∧ G.Adj y z ∧ G.Adj z x))

open Classical in
/-- `G` has strong `3`-coloring number at most `s + 1` (Kierstead–Yang 2003): there is a linear
ordering `e` of `V` in which every vertex has at most `s` earlier strongly `3`-reachable
vertices. -/
def StrongColoring3Le {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V),
    ∀ v : V, (Finset.univ.filter fun x ↦ StrongReach3 G e v x).card ≤ s

/-- `G` is chordal (Dirac 1961 / Fulkerson–Gross 1965 reversed-PEO characterization): there is a
linear ordering `e` of `V` in which the earlier neighbors of every vertex form a clique. -/
def IsChordal {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V),
    ∀ a b c : V, e a < e b → e b < e c → G.Adj a c → G.Adj b c → G.Adj a b

open Classical in
/-- `G` has treewidth at most `w` (partial `w`-tree / chordal-completion characterization):
there is a chordal supergraph `H ≥ G` with a reversed PEO `e` in which every vertex has at most
`w` earlier `H`-neighbors. -/
def TreewidthLe {V : Type*} [Fintype V] (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (H : SimpleGraph V) (e : V ≃ Fin (Fintype.card V)),
    (∀ u v : V, G.Adj u v → H.Adj u v) ∧
    (∀ a b c : V, e a < e b → e b < e c → H.Adj a c → H.Adj b c → H.Adj a b) ∧
    ∀ v : V, (Finset.univ.filter fun u ↦ e u < e v ∧ H.Adj u v).card ≤ w

/-- `G` is outerplanar (Bernhart–Kainen 1979 1-page book-embedding characterization): there is a
linear/circular ordering `e` of `V` with no crossing edges `a < b < c < d`, `a ~ c`, `b ~ d`. -/
def IsOuterplanar {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V),
    ∀ a b c d : V, e a < e b → e b < e c → e c < e d → ¬ (G.Adj a c ∧ G.Adj b d)

/-! ### Section 2: Master Strong-3-Coloring + Codegree Top-Down Matching -/

section MasterAlgorithm

private lemma card_lt_rank_eq' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : GraphProfile G)
    (v w : V) (hvw : G.Adj v w) :
    (Finset.univ.filter fun u ↦ G.Adj v u ∧ p.rank v u < p.rank v w).card = p.rank v w - 1 := by
  have h1 : 1 ≤ p.rank v w := p.rank_pos v w hvw
  have hle : p.rank v w ≤ G.degree v := p.rank_le v w hvw
  have hmaps : Set.MapsTo (p.rank v) (G.neighborFinset v : Set V)
      (Finset.Icc 1 (G.degree v) : Set ℕ) := by
    intro u hu
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨p.rank_pos v u hu, p.rank_le v u hu⟩
  have hinj : Set.InjOn (p.rank v) (G.neighborFinset v : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    exact p.rank_inj v u₁ u₂ hu₁ hu₂ heq
  have hImg : (G.neighborFinset v).image (p.rank v) = Finset.Icc 1 (G.degree v) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
      exact hmaps hu
    · rw [Finset.card_image_of_injOn hinj, SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]
      omega
  have hbij : (Finset.univ.filter fun u ↦ G.Adj v u ∧ p.rank v u < p.rank v w).card =
      (Finset.Ico 1 (p.rank v w)).card := by
    refine Finset.card_bij (fun u _ ↦ p.rank v u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_Ico.mpr ⟨p.rank_pos v u hu.1, hu.2⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      exact p.rank_inj v u₁ u₂ hu₁.1 hu₂.1 heq
    · intro r hr
      rw [Finset.mem_Ico] at hr
      have hrIcc : r ∈ Finset.Icc 1 (G.degree v) := Finset.mem_Icc.mpr ⟨hr.1, by omega⟩
      rw [← hImg, Finset.mem_image] at hrIcc
      obtain ⟨u, hu, hru⟩ := hrIcc
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, by omega⟩, hru⟩
  rw [hbij, Nat.card_Ico]

private structure GrabState (n : ℕ) where
  used : Finset (Fin n)
  grab : Fin n → Option (Fin n)

private def availSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (used : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y ↦ G.Adj v y ∧ v < y ∧ y ∉ used ∧ ∀ z ∈ used, ¬ G.Adj y z

private noncomputable def grabStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProfile G) (m : ℕ) (st : GrabState n) : GrabState n :=
  if hm : m < n then
    let v : Fin n := ⟨m, hm⟩
    if v ∈ st.used then
      st
    else
      let av := availSet G st.used v
      if hne : av.Nonempty then
        let y := (Finset.exists_min_image av (p.rank v) hne).choose
        ⟨insert y st.used, Function.update st.grab v (some y)⟩
      else
        st
  else
    st

private noncomputable def grabRun {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProfile G) : ℕ → GrabState n
  | 0 => ⟨∅, fun _ ↦ none⟩
  | m + 1 => grabStep G p m (grabRun G p m)

private structure GrabInv {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (st : GrabState n) : Prop where
  grab_lt : ∀ x y, st.grab x = some y → x.val < m ∧ x < y ∧ G.Adj x y ∧ y ∈ st.used
  used_iff : ∀ y, y ∈ st.used ↔ ∃ x, st.grab x = some y
  grab_inj : ∀ x₁ x₂ y, st.grab x₁ = some y → st.grab x₂ = some y → x₁ = x₂
  grab_not_used : ∀ x y, st.grab x = some y → x ∉ st.used
  used_indep : ∀ u ∈ st.used, ∀ w ∈ st.used, ¬ G.Adj u w

private lemma grabRun_inv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProfile G) : ∀ m, GrabInv G m (grabRun G p m)
  | 0 =>
    { grab_lt := fun _ _ h ↦ by simp [grabRun] at h
      used_iff := fun y ↦ by simp [grabRun]
      grab_inj := fun _ _ _ h ↦ by simp [grabRun] at h
      grab_not_used := fun _ _ h ↦ by simp [grabRun] at h
      used_indep := fun u hu ↦ by simp [grabRun] at hu }
  | m + 1 => by
    have ih := grabRun_inv G p m
    set st := grabRun G p m
    have hstep_id : ∀ h : grabStep G p m st = st, GrabInv G (m + 1) (grabStep G p m st) := by
      intro h; rw [h]
      exact
        { grab_lt := fun x y hx ↦ let ⟨h1, h2⟩ := ih.grab_lt x y hx; ⟨by omega, h2⟩
          used_iff := ih.used_iff
          grab_inj := ih.grab_inj
          grab_not_used := ih.grab_not_used
          used_indep := ih.used_indep }
    by_cases hm : m < n
    · set v : Fin n := ⟨m, hm⟩
      have hv_val : v.val = m := rfl
      by_cases hv : v ∈ st.used
      · exact hstep_id (by simp [grabStep, hm, v, hv])
      · set av := availSet G st.used v
        by_cases hne : av.Nonempty
        · set y := (Finset.exists_min_image av (p.rank v) hne).choose
          have hstep : grabStep G p m st = ⟨insert y st.used, Function.update st.grab v (some y)⟩ := by
            simp [grabStep, hm, v, hv, av, hne, y]
          show GrabInv G (m + 1) (grabStep G p m st)
          rw [hstep]
          have hy_mem : y ∈ av := (Finset.exists_min_image av (p.rank v) hne).choose_spec.1
          simp only [av, availSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy_mem
          obtain ⟨hvy, hv_lt_y, hy_not_used, hy_no_adj⟩ := hy_mem
          have hgrab_v_none : st.grab v = none := by
            cases h : st.grab v with
            | none => rfl
            | some w => exfalso; have h1 := (ih.grab_lt v w h).1; omega
          refine
            { grab_lt := ?_
              used_iff := ?_
              grab_inj := ?_
              grab_not_used := ?_
              used_indep := ?_ }
          · intro x w hxw
            dsimp only at hxw ⊢
            by_cases hxv : x = v
            · subst hxv
              simp only [Function.update_self, Option.some.injEq] at hxw
              subst hxw
              exact ⟨by omega, hv_lt_y, hvy, Finset.mem_insert_self y st.used⟩
            · simp only [Function.update_of_ne hxv] at hxw
              obtain ⟨h1, h2, h3, h4⟩ := ih.grab_lt x w hxw
              exact ⟨by omega, h2, h3, Finset.mem_insert_of_mem h4⟩
          · intro w
            dsimp only
            rw [Finset.mem_insert]
            constructor
            · rintro (rfl | hw)
              · exact ⟨v, by simp⟩
              · obtain ⟨x, hx⟩ := (ih.used_iff w).mp hw
                have hxv : x ≠ v := fun h ↦ by subst h; rw [hgrab_v_none] at hx; cases hx
                exact ⟨x, by simp [Function.update_of_ne hxv, hx]⟩
            · rintro ⟨x, hx⟩
              by_cases hxv : x = v
              · subst hxv
                simp only [Function.update_self, Option.some.injEq] at hx
                exact Or.inl hx.symm
              · simp only [Function.update_of_ne hxv] at hx
                exact Or.inr ((ih.used_iff w).mpr ⟨x, hx⟩)
          · intro x₁ x₂ w h1 h2
            dsimp only at h1 h2
            by_cases hx1 : x₁ = v <;> by_cases hx2 : x₂ = v
            · exact hx1.trans hx2.symm
            · subst hx1
              simp only [Function.update_self, Option.some.injEq] at h1
              simp only [Function.update_of_ne hx2] at h2
              subst h1
              exact absurd ((ih.used_iff y).mpr ⟨x₂, h2⟩) hy_not_used
            · subst hx2
              simp only [Function.update_of_ne hx1] at h1
              simp only [Function.update_self, Option.some.injEq] at h2
              subst h2
              exact absurd ((ih.used_iff y).mpr ⟨x₁, h1⟩) hy_not_used
            · simp only [Function.update_of_ne hx1] at h1
              simp only [Function.update_of_ne hx2] at h2
              exact ih.grab_inj x₁ x₂ w h1 h2
          · intro x w hxw
            dsimp only at hxw ⊢
            rw [Finset.mem_insert]
            by_cases hxv : x = v
            · subst hxv
              rintro (hvy_eq | hmem)
              · exact ne_of_lt hv_lt_y hvy_eq
              · exact hv hmem
            · simp only [Function.update_of_ne hxv] at hxw
              have hx_lt : x.val < m := (ih.grab_lt x w hxw).1
              rintro (hxy | hmem)
              · rw [hxy] at hx_lt
                have : v.val < y.val := hv_lt_y
                omega
              · exact ih.grab_not_used x w hxw hmem
          · intro u hu w hw
            dsimp only at hu hw
            rw [Finset.mem_insert] at hu hw
            rcases hu with rfl | hu <;> rcases hw with rfl | hw
            · exact G.loopless y
            · exact hy_no_adj w hw
            · exact fun h ↦ hy_no_adj u hu h.symm
            · exact ih.used_indep u hu w hw
        · exact hstep_id (by simp [grabStep, hm, v, hv, av, hne])
    · exact hstep_id (by simp [grabStep, hm])

private lemma grabStep_used_lt_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProfile G) (m : ℕ) (st : GrabState n) (x : Fin n) (hx : x.val ≤ m) :
    x ∈ (grabStep G p m st).used ↔ x ∈ st.used := by
  by_cases hm : m < n
  · set v : Fin n := ⟨m, hm⟩
    have hv_val : v.val = m := rfl
    by_cases hv : v ∈ st.used
    · simp [grabStep, hm, v, hv]
    · set av := availSet G st.used v
      by_cases hne : av.Nonempty
      · set y := (Finset.exists_min_image av (p.rank v) hne).choose
        have hy_mem : y ∈ av := (Finset.exists_min_image av (p.rank v) hne).choose_spec.1
        simp only [av, availSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy_mem
        have hstep : grabStep G p m st = ⟨insert y st.used, Function.update st.grab v (some y)⟩ := by
          simp [grabStep, hm, v, hv, av, hne, y]
        rw [hstep]
        dsimp only
        rw [Finset.mem_insert]
        have hne_xy : x ≠ y := by
          intro h
          have hlt : v.val < y.val := hy_mem.2.1
          rw [← h] at hlt
          omega
        simp [hne_xy]
      · simp [grabStep, hm, v, hv, av, hne]
  · simp [grabStep, hm]

private lemma grabRun_used_iff_at {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProfile G) (v : Fin n) {m : ℕ} (hm : v.val ≤ m) :
    v ∈ (grabRun G p m).used ↔ v ∈ (grabRun G p v.val).used := by
  induction hm with
  | refl => rfl
  | @step k hk ih =>
    rw [grabRun, grabStep_used_lt_iff G p k _ v hk, ih]

private lemma grabStep_grab_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProfile G) (m : ℕ) (st : GrabState n) (x : Fin n) (hx : x.val < m) :
    (grabStep G p m st).grab x = st.grab x := by
  by_cases hm : m < n
  · set v : Fin n := ⟨m, hm⟩
    have hv_val : v.val = m := rfl
    have hxv : x ≠ v := fun h ↦ by subst h; omega
    by_cases hv : v ∈ st.used
    · simp [grabStep, hm, v, hv]
    · set av := availSet G st.used v
      by_cases hne : av.Nonempty
      · set y := (Finset.exists_min_image av (p.rank v) hne).choose
        have hstep : grabStep G p m st = ⟨insert y st.used, Function.update st.grab v (some y)⟩ := by
          simp [grabStep, hm, v, hv, av, hne, y]
        rw [hstep]
        exact Function.update_of_ne hxv _ _
      · simp [grabStep, hm, v, hv, av, hne]
  · simp [grabStep, hm]

private lemma grabRun_grab_eq_at {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProfile G) (v : Fin n) {m : ℕ} (hm : v.val + 1 ≤ m) :
    (grabRun G p m).grab v = (grabRun G p (v.val + 1)).grab v := by
  induction hm with
  | refl => rfl
  | @step k hk ih =>
    rw [grabRun, grabStep_grab_lt G p k _ v (Nat.lt_of_succ_le hk), ih]

private lemma card_forbidden_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProfile G) {s₂ s₃ c : ℕ}
    (hs₂ : ∀ v : Fin n,
      (by classical exact (Finset.univ.filter fun x ↦ StrongReach2 G (Equiv.refl (Fin n)) v x).card) ≤ s₂)
    (hs₃ : ∀ v : Fin n,
      (by classical exact (Finset.univ.filter fun x ↦ StrongReach3 G (Equiv.refl (Fin n)) v x).card) ≤ s₃)
    (hc : CodegreeLe G c)
    (v : Fin n) (hv_not : v ∉ (grabRun G p v.val).used) :
    (Finset.univ.filter fun y ↦ G.Adj v y ∧ y ∉ availSet G (grabRun G p v.val).used v).card ≤
      s₂ + c * s₃ := by
  classical
  set st := grabRun G p v.val
  have hinv : GrabInv G v.val st := grabRun_inv G p v.val
  let S2 : Finset (Fin n) := Finset.univ.filter fun x ↦ StrongReach2 G (Equiv.refl (Fin n)) v x
  let S3 : Finset (Fin n) := Finset.univ.filter fun x ↦ StrongReach3 G (Equiv.refl (Fin n)) v x
  let B1' : Finset (Fin n) :=
    S2.biUnion fun x ↦
      match st.grab x with
      | some z => {z}
      | none => {x}
  let B2 : Finset (Fin n) :=
    S3.biUnion fun x ↦
      match st.grab x with
      | some z => Finset.univ.filter fun w ↦ G.Adj v w ∧ G.Adj z w
      | none =>
        if x ∈ st.used then Finset.univ.filter fun w ↦ G.Adj v w ∧ G.Adj x w
        else ∅
  have hsub : (Finset.univ.filter fun y ↦ G.Adj v y ∧ y ∉ availSet G st.used v) ⊆ B1' ∪ B2 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, availSet, not_and, not_forall,
      Classical.not_not] at hy
    obtain ⟨hvy, hnot⟩ := hy
    by_cases hyv : y < v
    · have hyS2 : y ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv, Or.inl hvy⟩
      have hyS3 : y ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv, Or.inl hvy⟩
      cases hgy : st.grab y with
      | none =>
        apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨y, hyS2, by simp [hgy]⟩
      | some z =>
        have hyz : G.Adj y z := (hinv.grab_lt y z hgy).2.2.1
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨y, hyS3, ?_⟩
        simp only [hgy, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hvy, hyz.symm⟩
    · have hvy_lt : v < y := by
        have hne : v ≠ y := G.ne_of_adj hvy
        omega
      by_cases hyu : y ∈ st.used
      · obtain ⟨x, hgx⟩ := (hinv.used_iff y).mp hyu
        have hlt := hinv.grab_lt x y hgx
        have hxv : x < v := hlt.1
        have hxy : G.Adj x y := hlt.2.2.1
        have hxS2 : x ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv,
          Or.inr ⟨y, hvy_lt, hvy, hxy.symm⟩⟩
        apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨x, hxS2, by simp [hgx]⟩
      · obtain ⟨z, hzu, hyz⟩ := hnot hvy hvy_lt hyu
        by_cases hzv : z < v
        · have hgz : st.grab z = none := by
            cases h : st.grab z with
            | none => rfl
            | some w => exact absurd hzu (hinv.grab_not_used z w h)
          have hzS3 : z ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzv,
            Or.inr (Or.inl ⟨y, hvy_lt, hvy, hyz⟩)⟩
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨z, hzS3, ?_⟩
          simp only [hgz, hzu, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hvy, hyz.symm⟩
        · have hvz : v < z := by
            have hne : z ≠ v := fun h ↦ by subst h; exact hv_not hzu
            omega
          obtain ⟨x, hgx⟩ := (hinv.used_iff z).mp hzu
          have hlt := hinv.grab_lt x z hgx
          have hxv : x < v := hlt.1
          have hxz : G.Adj x z := hlt.2.2.1
          have hxS3 : x ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv,
            Or.inr (Or.inr ⟨y, z, hvy_lt, hvz, hvy, hyz, hxz.symm⟩)⟩
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨x, hxS3, ?_⟩
          simp only [hgx, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hvy, hyz.symm⟩
  have hB1 : B1'.card ≤ S2.card := by
    calc B1'.card
        ≤ ∑ x ∈ S2, (match st.grab x with | some z => ({z} : Finset (Fin n)) | none => {x}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S2, 1 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          cases st.grab x <;> simp
      _ = S2.card := by simp
  have hB2 : B2.card ≤ c * S3.card := by
    calc B2.card
        ≤ ∑ x ∈ S3, (match st.grab x with
            | some z => Finset.univ.filter fun w ↦ G.Adj v w ∧ G.Adj z w
            | none => if x ∈ st.used then Finset.univ.filter fun w ↦ G.Adj v w ∧ G.Adj x w
                      else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S3, c := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hx_lt : x < v := (Finset.mem_filter.mp hx).2.1
          cases hgx : st.grab x with
          | some z =>
            have hzu : z ∈ st.used := (hinv.grab_lt x z hgx).2.2.2
            have hvz : v ≠ z := fun h ↦ by subst h; exact hv_not hzu
            exact hc v z hvz
          | none =>
            split_ifs
            · exact hc v x (ne_of_gt hx_lt)
            · exact Nat.zero_le c
      _ = S3.card * c := by simp
      _ = c * S3.card := Nat.mul_comm _ _
  have hS2_le : S2.card ≤ s₂ := by convert hs₂ v
  have hS3_le : S3.card ≤ s₃ := by convert hs₃ v
  calc (Finset.univ.filter fun y ↦ G.Adj v y ∧ y ∉ availSet G st.used v).card
      ≤ (B1' ∪ B2).card := Finset.card_le_card hsub
    _ ≤ B1'.card + B2.card := Finset.card_union_le _ _
    _ ≤ S2.card + c * S3.card := Nat.add_le_add hB1 hB2
    _ ≤ s₂ + c * s₃ := Nat.add_le_add hS2_le (Nat.mul_le_mul_left c hS3_le)

private theorem fin_graphBound_of_strongReach3_codegree {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {s₂ s₃ c : ℕ}
    (hs₂ : ∀ v : Fin n,
      (by classical exact (Finset.univ.filter fun x ↦ StrongReach2 G (Equiv.refl (Fin n)) v x).card) ≤ s₂)
    (hs₃ : ∀ v : Fin n,
      (by classical exact (Finset.univ.filter fun x ↦ StrongReach3 G (Equiv.refl (Fin n)) v x).card) ≤ s₃)
    (hc : CodegreeLe G c) :
    GraphBound G (s₂ + c * s₃ + 1) := by
  intro p
  classical
  set st := grabRun G p n
  have hinv : GrabInv G n st := grabRun_inv G p n
  set k := s₂ + c * s₃ + 1
  let f : Fin n → Fin n := fun v ↦
    match st.grab v with
    | some y => y
    | none =>
      if h : ∃ x, st.grab x = some v then h.choose else v
  have hf_inv : ∀ v, f (f v) = v := by
    intro v
    dsimp only [f]
    cases hgv : st.grab v with
    | some y =>
      have hyu : y ∈ st.used := (hinv.grab_lt v y hgv).2.2.2
      have hgy : st.grab y = none := by
        cases h : st.grab y with
        | none => rfl
        | some w => exact absurd hyu (hinv.grab_not_used y w h)
      have hex : ∃ x, st.grab x = some y := ⟨v, hgv⟩
      simp only [hgy, hex, ↓reduceDIte]
      exact hinv.grab_inj hex.choose v y hex.choose_spec hgv
    | none =>
      by_cases hex : ∃ x, st.grab x = some v
      · simp only [hex, ↓reduceDIte]
        rw [hex.choose_spec]
      · simp only [hex, ↓reduceDIte, hgv]
  let μ : Matching (Fin n) := ⟨⟨f, f, hf_inv, hf_inv⟩, hf_inv⟩
  refine ⟨μ, ?_, ?_⟩
  · intro v
    show f v = v ∨ G.Adj v (f v)
    dsimp only [f]
    cases hgv : st.grab v with
    | some y => exact Or.inr (hinv.grab_lt v y hgv).2.2.1
    | none =>
      by_cases hex : ∃ x, st.grab x = some v
      · simp only [hex, ↓reduceDIte]
        exact Or.inr (hinv.grab_lt hex.choose v hex.choose_spec).2.2.1.symm
      · left
        simp [hex]
  · have himmune : ∀ v : Fin n, v ∉ st.used → p.rank v (f v) ≤ k := by
      intro v hv_not
      have hv_not_at : v ∉ (grabRun G p v.val).used := by
        rwa [← grabRun_used_iff_at G p v (Nat.le_of_lt v.isLt)]
      have hforb := card_forbidden_le G p hs₂ hs₃ hc v hv_not_at
      have hgrab_eq : st.grab v = (grabRun G p (v.val + 1)).grab v :=
        grabRun_grab_eq_at G p v v.isLt
      set av := availSet G (grabRun G p v.val).used v
      by_cases hne : av.Nonempty
      · set y := (Finset.exists_min_image av (p.rank v) hne).choose
        have hy_mem : y ∈ av := (Finset.exists_min_image av (p.rank v) hne).choose_spec.1
        have hy_min : ∀ u ∈ av, p.rank v y ≤ p.rank v u :=
          (Finset.exists_min_image av (p.rank v) hne).choose_spec.2
        have hvy : G.Adj v y := (Finset.mem_filter.mp hy_mem).2.1
        have hgv_at : (grabRun G p (v.val + 1)).grab v = some y := by
          have hstep : grabStep G p v.val (grabRun G p v.val) =
              ⟨insert y (grabRun G p v.val).used,
               Function.update (grabRun G p v.val).grab v (some y)⟩ := by
            simp [grabStep, v.isLt, hv_not_at, av, hne, y]
          change (grabStep G p v.val (grabRun G p v.val)).grab v = some y
          rw [hstep]
          simp
        have hfv : f v = y := by
          dsimp only [f]
          rw [hgrab_eq, hgv_at]
        rw [hfv]
        have hsub : (Finset.univ.filter fun u ↦ G.Adj v u ∧ p.rank v u < p.rank v y) ⊆
            (Finset.univ.filter fun u ↦ G.Adj v u ∧ u ∉ av) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          refine ⟨hu.1, fun hu_av ↦ ?_⟩
          have := hy_min u hu_av
          omega
        have hcard := Finset.card_le_card hsub
        rw [card_lt_rank_eq' G p v y hvy] at hcard
        have := p.rank_pos v y hvy
        omega
      · have hgv_none : (grabRun G p v.val).grab v = none := by
          cases h : (grabRun G p v.val).grab v with
          | none => rfl
          | some w =>
            exfalso
            have := ((grabRun_inv G p v.val).grab_lt v w h).1
            omega
        have hgv_at : (grabRun G p (v.val + 1)).grab v = none := by
          have hstep : grabStep G p v.val (grabRun G p v.val) = grabRun G p v.val := by
            simp [grabStep, v.isLt, hv_not_at, av, hne]
          change (grabStep G p v.val (grabRun G p v.val)).grab v = none
          rw [hstep, hgv_none]
        have hno_ex : ¬ ∃ x, st.grab x = some v := fun hex ↦ hv_not ((hinv.used_iff v).mpr hex)
        have hfv : f v = v := by
          dsimp only [f]
          rw [hgrab_eq, hgv_at]
          simp [hno_ex]
        rw [hfv, p.rank_self v]
        have hsub : G.neighborFinset v ⊆
            (Finset.univ.filter fun u ↦ G.Adj v u ∧ u ∉ av) := by
          intro u hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, fun hu_av ↦ hne ⟨u, hu_av⟩⟩
        have hcard := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
        omega
    rintro u w ⟨huw, _, hgu, hgw⟩
    by_cases hu : u ∈ st.used
    · have hw : w ∉ st.used := fun hw ↦ hinv.used_indep u hu w hw huw
      have hrw : p.rank w (f w) ≤ k := himmune w hw
      have hpos : 1 ≤ p.rank w u := p.rank_pos w u huw.symm
      change p.rank w u + k ≤ p.rank w (f w) at hgw
      omega
    · have hru : p.rank u (f u) ≤ k := himmune u hu
      have hpos : 1 ≤ p.rank u w := p.rank_pos u w huw
      change p.rank u w + k ≤ p.rank u (f u) at hgu
      omega


/-- **Master Strong-`3`-Coloring + Codegree Bound.** If `G` admits a linear ordering `e` in which
every vertex has at most `s₂` strongly `2`-reachable earlier vertices and at most `s₃` strongly
`3`-reachable earlier vertices, and every two distinct vertices share at most `c` common neighbors,
then `G` admits a `(s₂ + c * s₃ + 1)`-stable matching for every strict preference profile. -/
theorem graphBound_of_strongReach3_codegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s₂ s₃ c : ℕ}
    (e : V ≃ Fin (Fintype.card V))
    (hs₂ : ∀ v : V, (by classical exact (Finset.univ.filter fun x ↦ StrongReach2 G e v x).card) ≤ s₂)
    (hs₃ : ∀ v : V, (by classical exact (Finset.univ.filter fun x ↦ StrongReach3 G e v x).card) ≤ s₃)
    (hc : CodegreeLe G c) :
    GraphBound G (s₂ + c * s₃ + 1) := by
  classical
  let n := Fintype.card V
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ G.Adj (e.symm i) (e.symm j)
      symm := fun _ _ h ↦ h.symm
      loopless := fun i h ↦ G.loopless (e.symm i) h }
  have he : ∀ u v : V, G.Adj u v ↔ G'.Adj (e u) (e v) := by
    intro u v
    show G.Adj u v ↔ G.Adj (e.symm (e u)) (e.symm (e v))
    simp
  have hs₂' : ∀ i : Fin n,
      (Finset.univ.filter fun j ↦ StrongReach2 G' (Equiv.refl (Fin n)) i j).card ≤ s₂ := by
    intro i
    have hbij : (Finset.univ.filter fun j ↦ StrongReach2 G' (Equiv.refl (Fin n)) i j).card =
        (Finset.univ.filter fun x ↦ StrongReach2 G e (e.symm i) x).card := by
      refine Finset.card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, StrongReach2,
          Equiv.refl_apply] at hj ⊢
        refine ⟨by simpa using hj.1, ?_⟩
        rcases hj.2 with h1 | ⟨y, hlt, h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨e.symm y, by simpa using hlt, h1, h2⟩
      · intro j₁ _ j₂ _ h; exact e.symm.injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, StrongReach2] at hx
        refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.symm_apply_apply x⟩
        · simpa using hx.1
        · rcases hx.2 with h1 | ⟨y, hlt, h1, h2⟩
          · exact Or.inl (by simpa [G'] using h1)
          · exact Or.inr ⟨e y, by simpa using hlt, by simpa [G'] using h1, by simpa [G'] using h2⟩
    rw [hbij]
    convert hs₂ (e.symm i)
  have hs₃' : ∀ i : Fin n,
      (Finset.univ.filter fun j ↦ StrongReach3 G' (Equiv.refl (Fin n)) i j).card ≤ s₃ := by
    intro i
    have hbij : (Finset.univ.filter fun j ↦ StrongReach3 G' (Equiv.refl (Fin n)) i j).card =
        (Finset.univ.filter fun x ↦ StrongReach3 G e (e.symm i) x).card := by
      refine Finset.card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, StrongReach3,
          Equiv.refl_apply] at hj ⊢
        refine ⟨by simpa using hj.1, ?_⟩
        rcases hj.2 with h1 | ⟨y, hlt, h1, h2⟩ | ⟨y, z, hlt1, hlt2, h1, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨e.symm y, by simpa using hlt, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨e.symm y, e.symm z, by simpa using hlt1, by simpa using hlt2,
            h1, h2, h3⟩)
      · intro j₁ _ j₂ _ h; exact e.symm.injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, StrongReach3] at hx
        refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.symm_apply_apply x⟩
        · simpa using hx.1
        · rcases hx.2 with h1 | ⟨y, hlt, h1, h2⟩ | ⟨y, z, hlt1, hlt2, h1, h2, h3⟩
          · exact Or.inl (by simpa [G'] using h1)
          · exact Or.inr (Or.inl ⟨e y, by simpa using hlt, by simpa [G'] using h1,
              by simpa [G'] using h2⟩)
          · exact Or.inr (Or.inr ⟨e y, e z, by simpa using hlt1, by simpa using hlt2,
              by simpa [G'] using h1, by simpa [G'] using h2, by simpa [G'] using h3⟩)
    rw [hbij]
    convert hs₃ (e.symm i)
  have hc' : CodegreeLe G' c := by
    intro i j hij
    have hbij : (Finset.univ.filter fun w ↦ G'.Adj i w ∧ G'.Adj j w).card =
        (Finset.univ.filter fun x ↦ G.Adj (e.symm i) x ∧ G.Adj (e.symm j) x).card := by
      refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw
      · intro w₁ _ w₂ _ h; exact e.symm.injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G'] using hx.1,
          by simpa [G'] using hx.2⟩, e.symm_apply_apply x⟩
    rw [hbij]
    exact hc (e.symm i) (e.symm j) (fun h ↦ hij (e.symm.injective h))
  exact GraphBound.of_equiv e he (fin_graphBound_of_strongReach3_codegree G' hs₂' hs₃' hc')

/-- Every finite graph with `CodegreeLe G 0` has maximum degree at most `1`, hence `GraphBound G 1`
and `graphThreshold G = 1`. -/
theorem graphBound_one_of_codegreeLe_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : CodegreeLe G 0) :
    GraphBound G 1 := by
  intro p
  refine exists_isKStable_of_rank_self_le G p.rank 1
    (fun i j hij ↦ p.rank_pos i j hij) (fun i ↦ ?_)
  rw [p.rank_self i]
  have hdeg : G.degree i ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    by_contra huv
    rw [SimpleGraph.mem_neighborFinset] at hu hv
    have hle := hc u v huv
    have hi : i ∈ Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu.symm, hv.symm⟩
    have hpos : 0 < (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card :=
      Finset.card_pos.mpr ⟨i, hi⟩
    omega
  omega

/-- Every finite graph with `CodegreeLe G 0` has `graphThreshold G = 1`. -/
theorem graphThreshold_eq_one_of_codegreeLe_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : CodegreeLe G 0) :
    graphThreshold G = 1 := by
  have hle : graphThreshold G ≤ 1 := graphThreshold_le (by omega) (graphBound_one_of_codegreeLe_zero G hc)
  have hge : 1 ≤ graphThreshold G := (graphThreshold_spec G).1
  omega

/-- **Strong-`3`-Coloring + Codegree Threshold Bound.** If `G` has strong `3`-coloring number at
most `s + 1` and codegree at most `c` (`K_{2,c+1}`-free), then
`graphThreshold G ≤ if c = 0 then 1 else s * (c + 1) + 1`. -/
theorem graphThreshold_le_of_strongColoring3Le_codegreeLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s c : ℕ}
    (hs : StrongColoring3Le G s) (hc : CodegreeLe G c) :
    graphThreshold G ≤ if c = 0 then 1 else s * (c + 1) + 1 := by
  classical
  split_ifs with hc0
  · subst hc0
    rw [graphThreshold_eq_one_of_codegreeLe_zero G hc]
  · obtain ⟨e, he⟩ := hs
    have hs₂ : ∀ v : V,
        (by classical exact (Finset.univ.filter fun x ↦ StrongReach2 G e v x).card) ≤ s := by
      intro v
      calc (Finset.univ.filter fun x ↦ StrongReach2 G e v x).card
          ≤ (Finset.univ.filter fun x ↦ StrongReach3 G e v x).card := by
            refine Finset.card_le_card fun x hx ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, StrongReach2, StrongReach3] at hx ⊢
            exact ⟨hx.1, hx.2.imp id Or.inl⟩
        _ ≤ s := by convert he v
    have hgb : GraphBound G (s + c * s + 1) :=
      graphBound_of_strongReach3_codegree G e hs₂ he hc
    have hEq : s + c * s + 1 = s * (c + 1) + 1 := by ring
    rw [hEq] at hgb
    exact graphThreshold_le (by omega) hgb

end MasterAlgorithm

/-! ### Section 3: Bounded-Treewidth + `K_{2,t}`-Free Bounds -/

section TreewidthBounds

/-- In any chordal supergraph `H ≥ G` with reversed PEO `e`, every strongly `3`-reachable earlier
vertex in `G` is an earlier `H`-neighbor. -/
private lemma strongReach3_imp_earlier_adj {V : Type*} {n : ℕ} {G H : SimpleGraph V}
    (e : V ≃ Fin n) (hGH : ∀ u v, G.Adj u v → H.Adj u v)
    (hPEO : ∀ a b c : V, e a < e b → e b < e c → H.Adj a c → H.Adj b c → H.Adj a b)
    {v x : V} (hx : StrongReach3 G e v x) :
    e x < e v ∧ H.Adj x v := by
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with h1 | ⟨y, hvy, h1, h2⟩ | ⟨y, z, hvy, hvz, h1, h2, h3⟩
  · exact (hGH v x h1).symm
  · exact hPEO x v y hx.1 hvy (hGH y x h2).symm (hGH v y h1)
  · have hyz : y ≠ z := G.ne_of_adj h2
    have hne : e y ≠ e z := fun h ↦ hyz (e.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hxy : H.Adj x y := hPEO x y z (lt_trans hx.1 hvy) hlt (hGH z x h3).symm (hGH y z h2)
      exact hPEO x v y hx.1 hvy hxy (hGH v y h1)
    · have hvz' : H.Adj v z := hPEO v z y hvz hgt (hGH v y h1) (hGH y z h2).symm
      exact hPEO x v z hx.1 hvz (hGH z x h3).symm hvz'

/-- Every finite graph of treewidth at most `w` has strong `3`-coloring number at most `w + 1`. -/
theorem strongColoring3Le_of_treewidthLe {V : Type*} [Fintype V] {G : SimpleGraph V} {w : ℕ}
    (htw : TreewidthLe G w) : StrongColoring3Le G w := by
  classical
  obtain ⟨H, e, hGH, hPEO, hdeg⟩ := htw
  refine ⟨e, fun v ↦ ?_⟩
  calc (Finset.univ.filter fun x ↦ StrongReach3 G e v x).card
      ≤ (Finset.univ.filter fun x ↦ e x < e v ∧ H.Adj x v).card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact strongReach3_imp_earlier_adj e hGH hPEO hx
    _ ≤ w := by convert hdeg v

/-- Every finite graph of treewidth at most `1` is bipartite (2-colorable by greedy coloring along
the reversed PEO), hence satisfies `GraphBound G 1` and `graphThreshold G = 1`. -/
theorem graphBound_one_of_treewidthLe_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htw : TreewidthLe G 1) :
    GraphBound G 1 := by
  classical
  obtain ⟨H, e, hGH, _, hdeg⟩ := htw
  let n := Fintype.card V
  have hcol_fin : ∀ m : ℕ, m ≤ n →
      ∃ col : Fin n → Bool,
        ∀ i j : Fin n, i.val < m → j.val < m → G.Adj (e.symm i) (e.symm j) → col i ≠ col j := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ ↦ false, fun i _ hi ↦ by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨col', hcol'⟩ := ih (by omega)
      let vFin : Fin n := ⟨m, hm⟩
      let v : V := e.symm vFin
      have hcard : (Finset.univ.filter fun u ↦ e u < e v ∧ H.Adj u v).card ≤ 1 := by
        convert hdeg v
      let col : Fin n → Bool := fun x ↦
        if x = vFin then
          !(if h : ∃ u : V, e u < e v ∧ H.Adj u v then col' (e h.choose) else false)
        else col' x
      refine ⟨col, fun i j hi hj hij ↦ ?_⟩
      have hsub : ∀ x y : Fin n, x = vFin → y.val < m → G.Adj (e.symm x) (e.symm y) →
          col x ≠ col y := by
        intro x y hx hy hxy
        subst hx
        have hyv : e (e.symm y) < e v := by
          rw [e.apply_symm_apply, e.apply_symm_apply]
          exact hy
        have hadjH : H.Adj (e.symm y) v := hGH (e.symm y) v hxy.symm
        have hex : ∃ u : V, e u < e v ∧ H.Adj u v := ⟨e.symm y, hyv, hadjH⟩
        have huniq : hex.choose = e.symm y := by
          refine Finset.card_le_one.mp hcard hex.choose ?_ (e.symm y) ?_
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv, hadjH⟩
        have hy_ne : y ≠ vFin := fun h ↦ by subst h; exact Nat.lt_irrefl m hy
        simp [col, hy_ne, hex, huniq]
      by_cases hi_eq : i = vFin
      · by_cases hj_eq : j = vFin
        · subst hi_eq; subst hj_eq; exact absurd hij (G.loopless _)
        · have hj_lt : j.val < m := by
            have : j.val ≠ m := fun h ↦ hj_eq (Fin.ext h)
            omega
          exact hsub i j hi_eq hj_lt hij
      · by_cases hj_eq : j = vFin
        · have hi_lt : i.val < m := by
            have : i.val ≠ m := fun h ↦ hi_eq (Fin.ext h)
            omega
          exact (hsub j i hj_eq hi_lt hij.symm).symm
        · have hi_lt : i.val < m := by
            have : i.val ≠ m := fun h ↦ hi_eq (Fin.ext h)
            omega
          have hj_lt : j.val < m := by
            have : j.val ≠ m := fun h ↦ hj_eq (Fin.ext h)
            omega
          simp only [col, if_neg hi_eq, if_neg hj_eq]
          exact hcol' i j hi_lt hj_lt hij
  obtain ⟨col, hcol⟩ := hcol_fin n le_rfl
  refine graphBound_one_of_bipartite (fun u ↦ col (e u)) fun u v huv ↦ ?_
  have := hcol (e u) (e v) (e u).isLt (e v).isLt (by simpa using huv)
  exact this

/-- Every finite graph of treewidth at most `1` (forest) has `graphThreshold G = 1`. -/
theorem graphThreshold_eq_one_of_treewidthLe_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htw : TreewidthLe G 1) :
    graphThreshold G = 1 := by
  have hle : graphThreshold G ≤ 1 := graphThreshold_le (by omega) (graphBound_one_of_treewidthLe_one G htw)
  have hge : 1 ≤ graphThreshold G := (graphThreshold_spec G).1
  omega

/-- **Bounded-Treewidth + `K_{2,c+1}`-Free Stability Bound.** Every finite graph of treewidth at
most `w` and maximum codegree at most `c` admits a `(if w ≤ 1 ∨ c = 0 then 1 else w * (c + 1) + 1)`-
stable matching for every strict preference profile, with no cap on `Δ(G)` or `|V(G)|`. -/
theorem graphBound_of_treewidthLe_codegreeLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w c : ℕ}
    (htw : TreewidthLe G w) (hc : CodegreeLe G c) :
    GraphBound G (if w ≤ 1 ∨ c = 0 then 1 else w * (c + 1) + 1) := by
  classical
  split_ifs with h
  · rcases h with hw | hc0
    · obtain ⟨H, e, hGH, hPEO, hdeg⟩ := htw
      exact graphBound_one_of_treewidthLe_one G ⟨H, e, hGH, hPEO, fun v ↦ le_trans (hdeg v) hw⟩
    · subst hc0
      exact graphBound_one_of_codegreeLe_zero G hc
  · push_neg at h
    obtain ⟨e, he⟩ := strongColoring3Le_of_treewidthLe htw
    have hs₂ : ∀ v : V,
        (by classical exact (Finset.univ.filter fun x ↦ StrongReach2 G e v x).card) ≤ w := by
      intro v
      calc (Finset.univ.filter fun x ↦ StrongReach2 G e v x).card
          ≤ (Finset.univ.filter fun x ↦ StrongReach3 G e v x).card := by
            refine Finset.card_le_card fun x hx ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, StrongReach2, StrongReach3] at hx ⊢
            exact ⟨hx.1, hx.2.imp id Or.inl⟩
        _ ≤ w := by convert he v
    have hgb := graphBound_of_strongReach3_codegree G e hs₂ he hc
    have hEq : w + c * w + 1 = w * (c + 1) + 1 := by ring
    rwa [hEq] at hgb

/-- **Bounded-Treewidth + `K_{2,c+1}`-Free Threshold Bound.** -/
theorem graphThreshold_le_of_treewidthLe_codegreeLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w c : ℕ}
    (htw : TreewidthLe G w) (hc : CodegreeLe G c) :
    graphThreshold G ≤ if w ≤ 1 ∨ c = 0 then 1 else w * (c + 1) + 1 := by
  have hpos : 0 < if w ≤ 1 ∨ c = 0 then 1 else w * (c + 1) + 1 := by
    split_ifs <;> omega
  exact graphThreshold_le hpos (graphBound_of_treewidthLe_codegreeLe G htw hc)

/-- Every finite `C_4`-free graph of treewidth at most `2` (series-parallel `C_4`-free) satisfies
`graphThreshold G ≤ 5`. -/
theorem graphThreshold_le_five_of_treewidthLe_two_c4Free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htw : TreewidthLe G 2) (hc : CodegreeLe G 1) :
    graphThreshold G ≤ 5 := by
  have h := graphThreshold_le_of_treewidthLe_codegreeLe G htw hc
  simpa using h

end TreewidthBounds

/-! ### Section 4: Chordal `K_{2,c+1}`-Free Bounds -/

section ChordalBounds

/-- Every chordal graph with codegree at most `c` (`K_{2,c+1}`-free) has treewidth at most `c + 1`
(with no cap on `Δ(G)` or `|V(G)|`). -/
theorem treewidthLe_of_isChordal_codegreeLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (hch : IsChordal G) (hc : CodegreeLe G c) :
    TreewidthLe G (c + 1) := by
  classical
  obtain ⟨e, hPEO⟩ := hch
  refine ⟨G, e, fun _ _ h ↦ h, hPEO, fun v ↦ ?_⟩
  set S : Finset V := Finset.univ.filter fun u ↦ e u < e v ∧ G.Adj u v
  suffices hS : S.card ≤ c + 1 by convert hS
  by_cases hne : S.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hu₀' := (Finset.mem_filter.mp hu₀).2
    have hne_u₀v : u₀ ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hu₀'.1
    have hsub : S.erase u₀ ⊆ Finset.univ.filter fun w ↦ G.Adj u₀ w ∧ G.Adj v w := by
      intro w hw
      rw [Finset.mem_erase] at hw
      have hw' := (Finset.mem_filter.mp hw.2).2
      have hne_wu₀ : e w ≠ e u₀ := fun h ↦ hw.1 (e.injective h)
      have hadj_u₀w : G.Adj u₀ w := by
        rcases lt_or_gt_of_ne hne_wu₀ with hlt | hgt
        · exact (hPEO w u₀ v hlt hu₀'.1 hw'.2 hu₀'.2).symm
        · exact hPEO u₀ w v hgt hw'.1 hu₀'.2 hw'.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj_u₀w, hw'.2.symm⟩
    have hcard : (S.erase u₀).card ≤ c := le_trans (Finset.card_le_card hsub) (hc u₀ v hne_u₀v)
    rw [Finset.card_erase_of_mem hu₀] at hcard
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨u₀, hu₀⟩
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Every chordal graph with codegree at most `c` satisfies
`graphThreshold G ≤ if c = 0 then 1 else (c + 1) ^ 2 + 1`. -/
theorem graphThreshold_le_of_isChordal_codegreeLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (hch : IsChordal G) (hc : CodegreeLe G c) :
    graphThreshold G ≤ if c = 0 then 1 else (c + 1) ^ 2 + 1 := by
  have htw : TreewidthLe G (c + 1) := treewidthLe_of_isChordal_codegreeLe G hch hc
  have h := graphThreshold_le_of_treewidthLe_codegreeLe G htw hc
  split_ifs with hc0
  · subst hc0
    rw [graphThreshold_eq_one_of_codegreeLe_zero G hc]
  · have hcond : ¬ (c + 1 ≤ 1 ∨ c = 0) := by omega
    rw [if_neg hcond] at h
    have hEq : (c + 1) * (c + 1) + 1 = (c + 1) ^ 2 + 1 := by ring
    rwa [hEq] at h

/-- Splitting a simple path at a strictly internal vertex `m` produces disjoint prefix and suffix
paths meeting `m` at distinct neighbors `a ≠ b`. -/
private lemma path_split_internal {V : Type*} {G : SimpleGraph V} {u v m : V}
    (r : G.Walk u v) (hr : r.IsPath) (hm : m ∈ r.support) (hmu : m ≠ u) (hmv : m ≠ v) :
    ∃ (a b : V) (p₁ : G.Walk u a) (p₂ : G.Walk b v),
      G.Adj a m ∧ G.Adj m b ∧ a ≠ b ∧
      a ∈ r.support ∧ b ∈ r.support ∧
      p₁.IsPath ∧ p₂.IsPath ∧
      p₁.length + p₂.length + 2 = r.length ∧
      (∀ t ∈ p₁.support, t ∈ r.support) ∧
      (∀ t ∈ p₂.support, t ∈ r.support) ∧
      (∀ x ∈ p₁.support, ∀ y ∈ p₂.support, x ≠ y) := by
  classical
  have hspec : (r.takeUntil m hm).append (r.dropUntil m hm) = r := r.take_spec hm
  have hnd : r.support.Nodup := hr.support_nodup
  set w₁ : G.Walk u m := r.takeUntil m hm
  set w₂ : G.Walk m v := r.dropUntil m hm
  have hw₁_rev_ne : w₁.reverse.length ≠ 0 := by
    rw [SimpleGraph.Walk.length_reverse]
    intro h0
    have := SimpleGraph.Walk.eq_of_length_eq_zero h0
    exact hmu this.symm
  have hw₂_ne : w₂.length ≠ 0 := by
    intro h0
    exact hmv (SimpleGraph.Walk.eq_of_length_eq_zero h0)
  cases hrev : w₁.reverse with
  | nil => exact absurd (by simp [hrev]) hw₁_rev_ne
  | @cons _ a _ hma t₁ =>
    cases hw₂_eq : w₂ with
    | nil => exact absurd (by simp [hw₂_eq]) hw₂_ne
    | @cons _ b _ hmb t₂ =>
      let p₁ : G.Walk u a := t₁.reverse
      have hw₁_eq : w₁ = p₁.append (.cons hma.symm .nil) := by
        have h1 : w₁ = w₁.reverse.reverse := (SimpleGraph.Walk.reverse_reverse w₁).symm
        rw [h1, hrev, SimpleGraph.Walk.reverse_cons]
      have hlen_eq : p₁.length + t₂.length + 2 = r.length := by
        have hlen := congrArg SimpleGraph.Walk.length hspec
        rw [SimpleGraph.Walk.length_append, hw₁_eq, hw₂_eq,
          SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
        omega
      have hsupp_eq : r.support = p₁.support ++ (m :: t₂.support) := by
        have hsp := congrArg SimpleGraph.Walk.support hspec
        rw [SimpleGraph.Walk.support_append, hw₁_eq, hw₂_eq] at hsp
        simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.tail_cons, List.append_assoc,
          List.singleton_append] at hsp
        exact hsp.symm
      rw [hsupp_eq] at hnd
      have hnd_p₁ : p₁.support.Nodup := (List.nodup_append.mp hnd).1
      have hnd_mt₂ : (m :: t₂.support).Nodup := (List.nodup_append.mp hnd).2.1
      have hdisj : ∀ x ∈ p₁.support, ∀ y ∈ (m :: t₂.support), x ≠ y :=
        (List.nodup_append.mp hnd).2.2
      have hnd_t₂ : t₂.support.Nodup := (List.nodup_cons.mp hnd_mt₂).2
      have ha_p₁ : a ∈ p₁.support := p₁.end_mem_support
      have hb_t₂ : b ∈ t₂.support := t₂.start_mem_support
      have hab_ne : a ≠ b := hdisj a ha_p₁ b (List.mem_cons_of_mem m hb_t₂)
      refine ⟨a, b, p₁, t₂, hma.symm, hmb, hab_ne, ?_, ?_,
        (SimpleGraph.Walk.isPath_def p₁).mpr hnd_p₁,
        (SimpleGraph.Walk.isPath_def t₂).mpr hnd_t₂,
        hlen_eq, ?_, ?_, ?_⟩
      · rw [hsupp_eq]; exact List.mem_append_left _ ha_p₁
      · rw [hsupp_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem m hb_t₂)
      · intro t ht; rw [hsupp_eq]; exact List.mem_append_left _ ht
      · intro t ht; rw [hsupp_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem m ht)
      · intro x hx y hy; exact hdisj x hx y (List.mem_cons_of_mem m hy)

/-- Every `C_4`-free chordal graph (`IsChordal G ∧ CodegreeLe G 1`) has every `2`-connected induced
subgraph of order at most `3` (i.e. every block is a single edge or a triangle). -/
theorem blockMaxOrderLe_three_of_isChordal_c4Free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hch : IsChordal G) (hc : CodegreeLe G 1) :
    BlockMaxOrderLe G 3 := by
  classical
  refine ⟨fun h ↦ by omega, fun S hS ↦ ?_⟩
  by_contra hgt
  push_neg at hgt
  obtain ⟨e, hPEO⟩ := hch
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z, hzS, hz_max⟩ := Finset.exists_max_image S e hSne
  have hz_lt : ∀ x ∈ S, x ≠ z → e x < e z := fun x hx hne ↦
    lt_of_le_of_ne (hz_max x hx) (fun h ↦ hne (e.injective h))
  have hconn_del : ∀ a x y : V, a ∈ S → x ∈ S → y ∈ S → x ≠ a → y ≠ a →
      ∃ p : G.Walk x y, p.IsPath ∧ ∀ t ∈ p.support, t ∈ S ∧ t ≠ a := by
    intro a x y ha hx hy hxa hya
    have hconn := hS.2.2 ⟨a, ha⟩
    let x' : {u : (S : Set V) | u ≠ ⟨a, ha⟩} := ⟨⟨x, hx⟩, fun h ↦ hxa (congrArg Subtype.val h)⟩
    let y' : {u : (S : Set V) | u ≠ ⟨a, ha⟩} := ⟨⟨y, hy⟩, fun h ↦ hya (congrArg Subtype.val h)⟩
    obtain ⟨w'⟩ := hconn x' y'
    let p0 : G.Walk x y :=
      (w'.map (SimpleGraph.Embedding.induce _).toHom).map (SimpleGraph.Embedding.induce _).toHom
    refine ⟨p0.toPath.val, p0.toPath.property, fun t ht ↦ ?_⟩
    have ht0 : t ∈ p0.support := p0.support_toPath_subset ht
    simp only [p0, SimpleGraph.Walk.support_map, List.mem_map] at ht0
    obtain ⟨u₁, ⟨u₂, _, rfl⟩, rfl⟩ := ht0
    exact ⟨u₂.1.2, fun h ↦ u₂.2 (Subtype.ext h)⟩
  have hex_nbr : ∀ a ∈ S, a ≠ z → ∃ b ∈ S, b ≠ a ∧ G.Adj z b := by
    intro a ha haz
    have hcard_er : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    have hne2 : ((S.erase a).erase z).Nonempty := by
      have hz_in : z ∈ S.erase a := Finset.mem_erase.mpr ⟨haz.symm, hzS⟩
      rw [← Finset.card_pos, Finset.card_erase_of_mem hz_in]
      omega
    obtain ⟨w, hw⟩ := hne2
    have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
    have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    obtain ⟨p, _, hp_supp⟩ := hconn_del a z w ha hzS hwS haz.symm hwa
    cases p with
    | nil => exact absurd rfl hwz
    | @cons _ b _ hzb tail =>
      have hb := hp_supp b (by simp)
      exact ⟨b, hb.1, hb.2, hzb⟩
  obtain ⟨w₁, hw₁S, hw₁z⟩ : ∃ w₁ ∈ S, w₁ ≠ z := by
    have : (S.erase z).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hzS]; omega
    obtain ⟨w₁, hw₁⟩ := this
    exact ⟨w₁, (Finset.mem_erase.mp hw₁).2, (Finset.mem_erase.mp hw₁).1⟩
  obtain ⟨u, huS, _, hzu⟩ := hex_nbr w₁ hw₁S hw₁z
  have huz : u ≠ z := (G.ne_of_adj hzu).symm
  obtain ⟨v, hvS, hvu, hzv⟩ := hex_nbr u huS huz
  have hvz : v ≠ z := (G.ne_of_adj hzv).symm
  have huv : G.Adj u v := by
    have hne : e u ≠ e v := fun h ↦ hvu.symm (e.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hPEO u v z hlt (hz_lt v hvS hvz) hzu.symm hzv.symm
    · exact (hPEO v u z hgt (hz_lt u huS huz) hzv.symm hzu.symm).symm
  have hz_only : ∀ x ∈ S, G.Adj z x → x = u ∨ x = v := by
    intro x hxS hzx
    by_contra hnot
    push_neg at hnot
    obtain ⟨hxu, hxv⟩ := hnot
    have hxz : x ≠ z := (G.ne_of_adj hzx).symm
    have hux : G.Adj u x := by
      have hne : e u ≠ e x := fun h ↦ hxu.symm (e.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hPEO u x z hlt (hz_lt x hxS hxz) hzu.symm hzx.symm
      · exact (hPEO x u z hgt (hz_lt u huS huz) hzx.symm hzu.symm).symm
    have hvx : G.Adj v x := by
      have hne : e v ≠ e x := fun h ↦ hxv.symm (e.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hPEO v x z hlt (hz_lt x hxS hxz) hzv.symm hzx.symm
      · exact (hPEO x v z hgt (hz_lt v hvS hvz) hzx.symm hzv.symm).symm
    have hsub : ({z, x} : Finset V) ⊆ Finset.univ.filter fun t ↦ G.Adj u t ∧ G.Adj v t := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu.symm, hzv.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hvx⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hxz.symm] at hcard
    have hle := hc u v hvu.symm
    omega
  have hex_w0 : ∃ w₀ ∈ S, w₀ ≠ u ∧ w₀ ≠ v ∧ w₀ ≠ z := by
    have hcard_sub : ({u, v, z} : Finset V).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_insert_le _ _))
    have hdiff : (S \ {u, v, z}).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_sdiff_add_card_inter S {u, v, z}
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := {u, v, z}))
      omega
    obtain ⟨w₀, hw₀⟩ := hdiff
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw₀
    push_neg at hw₀
    exact ⟨w₀, hw₀.1, hw₀.2.1, hw₀.2.2.1, hw₀.2.2.2⟩
  obtain ⟨w₀, hw₀S, hw₀u, hw₀v, hw₀z⟩ := hex_w0
  have hno_z : ∀ {a b : V} (p : G.Walk a b), p.IsPath → a ≠ z → b ≠ z →
      (∀ t ∈ p.support, t ∈ S) →
      (∀ t ∈ p.support, t ≠ u) ∨ (∀ t ∈ p.support, t ≠ v) →
      ∀ t ∈ p.support, t ≠ z := by
    intro a b p hp haz hbz hpS huv_av t ht htz
    subst htz
    obtain ⟨x₁, x₂, _, _, hx₁z, hzx₂, hx₁₂, hx₁_mem, hx₂_mem, _⟩ :=
      path_split_internal p hp ht haz.symm hbz.symm
    have h1 := hz_only x₁ (hpS x₁ hx₁_mem) hx₁z.symm
    have h2 := hz_only x₂ (hpS x₂ hx₂_mem) hzx₂
    rcases huv_av with hnu | hnv
    · rcases h1 with rfl | rfl
      · exact hnu x₁ hx₁_mem rfl
      · rcases h2 with rfl | rfl
        · exact hnu x₂ hx₂_mem rfl
        · exact hx₁₂ rfl
    · rcases h1 with rfl | rfl
      · rcases h2 with rfl | rfl
        · exact hx₁₂ rfl
        · exact hnv x₂ hx₂_mem rfl
      · exact hnv x₁ hx₁_mem rfl
  obtain ⟨p₁, hp₁, hp₁_supp⟩ := hconn_del u w₀ v huS hw₀S hvS hw₀u hvu
  obtain ⟨p₂, hp₂, hp₂_supp⟩ := hconn_del v w₀ u hvS hw₀S huS hw₀v hvu.symm
  have hp₁_noz : ∀ t ∈ p₁.support, t ≠ z :=
    hno_z p₁ hp₁ hw₀z hvz (fun t ht ↦ (hp₁_supp t ht).1) (Or.inl fun t ht ↦ (hp₁_supp t ht).2)
  have hp₂_noz : ∀ t ∈ p₂.support, t ≠ z :=
    hno_z p₂ hp₂ hw₀z huz (fun t ht ↦ (hp₂_supp t ht).1) (Or.inr fun t ht ↦ (hp₂_supp t ht).2)
  let q : G.Walk u v := p₂.reverse.append p₁
  let r₀ : G.Walk u v := q.toPath.val
  have hr₀_supp : ∀ t ∈ r₀.support, t ∈ S ∧ t ≠ z := by
    intro t ht
    have htq : t ∈ q.support := q.support_toPath_subset ht
    rw [SimpleGraph.Walk.support_append, List.mem_append] at htq
    rcases htq with h | h
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
      exact ⟨(hp₂_supp t h).1, hp₂_noz t h⟩
    · have h' : t ∈ p₁.support := List.mem_of_mem_tail h
      exact ⟨(hp₁_supp t h').1, hp₁_noz t h'⟩
  have hr₀_no_uv : s(u, v) ∉ r₀.edges := by
    intro hmem
    have hq_edge : s(u, v) ∈ q.edges := q.edges_toPath_subset hmem
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse,
      List.mem_reverse] at hq_edge
    rcases hq_edge with h | h
    · have hv_mem : v ∈ p₂.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p₂
        (by rwa [Sym2.eq_swap])
      exact (hp₂_supp v hv_mem).2 rfl
    · have hu_mem : u ∈ p₁.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p₁ h
      exact (hp₁_supp u hu_mem).2 rfl
  have hr₀_len : 2 ≤ r₀.length := by
    cases h : r₀ with
    | nil => exact absurd rfl hvu.symm
    | @cons _ b _ hub tail =>
      cases tail with
      | nil =>
        exfalso
        apply hr₀_no_uv
        rw [h]
        simp
      | cons _ _ => simp
  let P : ℕ → Prop := fun L ↦
    2 ≤ L ∧ ∃ r : G.Walk u v, r.IsPath ∧ r.length = L ∧ ∀ t ∈ r.support, t ∈ S ∧ t ≠ z
  have hexP : ∃ L, P L := ⟨r₀.length, hr₀_len, r₀, q.toPath.property, rfl, hr₀_supp⟩
  let L := Nat.find hexP
  have hL : P L := Nat.find_spec hexP
  have hL_min : ∀ L' < L, ¬ P L' := fun L' hlt ↦ Nat.find_min hexP hlt
  obtain ⟨hL2, r, hr_path, hr_len, hr_supp⟩ := hL
  by_cases hL_eq2 : L = 2
  · cases r with
    | nil => simp at hr_len; omega
    | @cons _ w _ huw tail =>
      cases tail with
      | nil => simp at hr_len; omega
      | @cons _ w' _ hwv tail2 =>
        cases tail2 with
        | nil =>
          have hw_noz : w ≠ z := (hr_supp w (by simp)).2
          have hsub : ({z, w} : Finset V) ⊆
              Finset.univ.filter fun t ↦ G.Adj u t ∧ G.Adj v t := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu.symm, hzv.symm⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, hwv.symm⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hw_noz.symm] at hcard
          have hle := hc u v hvu.symm
          omega
        | cons _ _ => simp at hr_len; omega
  · have hL3 : 3 ≤ L := by omega
    have hsup_ne : r.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr r.start_mem_support⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image r.support.toFinset e hsup_ne
    rw [List.mem_toFinset] at hm_mem
    have hm_lt : ∀ x ∈ r.support, x ≠ m → e x < e m := fun x hx hne ↦
      lt_of_le_of_ne (hm_max x (List.mem_toFinset.mpr hx)) (fun h ↦ hne (e.injective h))
    by_cases hmu : m = u
    · subst hmu
      cases hrc : r with
      | nil => simp [hrc] at hr_len; omega
      | @cons _ a _ hua tail =>
        have ha_supp : a ∈ r.support := by rw [hrc]; simp
        have ha_ne_v : a ≠ v := by
          intro hEq
          subst hEq
          cases tail with
          | nil => simp [hrc] at hr_len; omega
          | cons _ _ =>
            have hnd := hr_path.support_nodup
            rw [hrc] at hnd
            simp at hnd
        have hav : G.Adj a v := by
          have hne : e a ≠ e v := fun h ↦ ha_ne_v (e.injective h)
          have ham : e a < e m := hm_lt a ha_supp (G.ne_of_adj hua).symm
          have hvm : e v < e m := hm_lt v r.end_mem_support hvu
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hPEO a v m hlt hvm hua.symm huv.symm
          · exact (hPEO v a m hgt ham huv.symm hua.symm).symm
        let r' : G.Walk m v := .cons hua (.cons hav .nil)
        have hr'_path : r'.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          simp [r', G.ne_of_adj hua, hvu.symm, ha_ne_v]
        refine hL_min 2 (by omega) ⟨le_rfl, r', hr'_path, rfl, fun t ht ↦ ?_⟩
        simp only [r', SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hr_supp t r.start_mem_support
        · exact hr_supp t ha_supp
        · exact hr_supp t r.end_mem_support
    · by_cases hmv : m = v
      · subst hmv
        have hrev_path : r.reverse.IsPath := hr_path.reverse
        cases hrc : r.reverse with
        | nil =>
          have hlen := congrArg SimpleGraph.Walk.length hrc
          rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at hlen
          omega
        | @cons _ b _ hmb tail =>
          have hb_supp : b ∈ r.support := by
            have : b ∈ r.reverse.support := by rw [hrc]; simp
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          have hb_ne_u : b ≠ u := by
            intro hEq
            subst hEq
            cases tail with
            | nil =>
              have hlen := congrArg SimpleGraph.Walk.length hrc
              rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons,
                SimpleGraph.Walk.length_nil] at hlen
              omega
            | cons _ _ =>
              have hnd := hrev_path.support_nodup
              rw [hrc] at hnd
              simp at hnd
          have hub : G.Adj u b := by
            have hne : e u ≠ e b := fun h ↦ hb_ne_u.symm (e.injective h)
            have hum : e u < e m := hm_lt u r.start_mem_support hvu.symm
            have hbm_lt : e b < e m := hm_lt b hb_supp (G.ne_of_adj hmb).symm
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hPEO u b m hlt hbm_lt huv hmb.symm
            · exact (hPEO b u m hgt hum hmb.symm huv).symm
          let r' : G.Walk u m := .cons hub (.cons hmb.symm .nil)
          have hr'_path : r'.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            simp [r', hb_ne_u.symm, hvu.symm, (G.ne_of_adj hmb).symm]
          refine hL_min 2 (by omega) ⟨le_rfl, r', hr'_path, rfl, fun t ht ↦ ?_⟩
          simp only [r', SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact hr_supp t r.start_mem_support
          · exact hr_supp t hb_supp
          · exact hr_supp t r.end_mem_support
      · obtain ⟨a, b, q₁, q₂, ham, hmb, hab_ne, ha_supp, hb_supp, hq₁_path, hq₂_path,
            hlen_eq, hq₁_sub, hq₂_sub, hq_disj⟩ :=
          path_split_internal r hr_path hm_mem hmu hmv
        have hab : G.Adj a b := by
          have hne : e a ≠ e b := fun h ↦ hab_ne (e.injective h)
          have ha_lt : e a < e m := hm_lt a ha_supp (G.ne_of_adj ham)
          have hb_lt : e b < e m := hm_lt b hb_supp (G.ne_of_adj hmb).symm
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hPEO a b m hlt hb_lt ham hmb.symm
          · exact (hPEO b a m hgt ha_lt hmb.symm ham).symm
        let r' : G.Walk u v := q₁.append (.cons hab q₂)
        have hr'_len : r'.length = L - 1 := by
          simp only [r', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
          omega
        have hr'_supp_eq : r'.support = q₁.support ++ q₂.support := by
          simp [r', SimpleGraph.Walk.support_append]
        have hr'_path : r'.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, hr'_supp_eq]
          exact List.nodup_append.mpr ⟨hq₁_path.support_nodup, hq₂_path.support_nodup, hq_disj⟩
        refine hL_min (L - 1) (by omega) ⟨by omega, r', hr'_path, hr'_len, fun t ht ↦ ?_⟩
        rw [hr'_supp_eq, List.mem_append] at ht
        rcases ht with ht | ht
        · exact hr_supp t (hq₁_sub t ht)
        · exact hr_supp t (hq₂_sub t ht)

/-- Every `C_4`-free chordal graph (`IsChordal G ∧ CodegreeLe G 1`) satisfies
`graphThreshold G ≤ 3`. -/
theorem graphThreshold_le_three_of_isChordal_c4Free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hch : IsChordal G) (hc : CodegreeLe G 1) :
    graphThreshold G ≤ 3 := by
  have h := graphThreshold_le_of_blockMaxOrderLe G (blockMaxOrderLe_three_of_isChordal_c4Free G hch hc)
  simpa using h

end ChordalBounds

/-! ### Section 5: Outerplanar Upper Bounds (`K(G) ≤ 7`; `C_4`-free `K(G) ≤ 5`) -/

section OuterplanarBounds

/-- Every outerplanar graph has maximum codegree at most `2` (`K_{2,3}`-free). -/
theorem codegreeLe_two_of_isOuterplanar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hop : IsOuterplanar G) :
    CodegreeLe G 2 := by
  obtain ⟨e, hnc⟩ := hop
  have hordered : ∀ u v : V, e u < e v →
      (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card ≤ 2 := by
    intro u v huv
    let C : Finset V := Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w
    let Cin : Finset V := C.filter fun w ↦ e u < e w ∧ e w < e v
    let Cout : Finset V := C.filter fun w ↦ ¬ (e u < e w ∧ e w < e v)
    have hsplit : C.card = Cin.card + Cout.card :=
      (Finset.filter_card_add_filter_neg_card_eq_card (s := C) (p := fun w ↦ e u < e w ∧ e w < e v)).symm
    have hCin : Cin.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
      by_contra hne
      simp only [Cin, C, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have hene : e w₁ ≠ e w₂ := fun h ↦ hne (e.injective h)
      rcases lt_or_gt_of_ne hene with hlt | hgt
      · exact hnc u w₁ w₂ v hw₁.2.1 hlt hw₂.2.2 ⟨hw₂.1.1, hw₁.1.2.symm⟩
      · exact hnc u w₂ w₁ v hw₂.2.1 hgt hw₁.2.2 ⟨hw₁.1.1, hw₂.1.2.symm⟩
    have hCout : Cout.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
      by_contra hne
      simp only [Cout, C, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have hw_cases : ∀ w : V, G.Adj u w ∧ G.Adj v w → ¬ (e u < e w ∧ e w < e v) →
          e w < e u ∨ e v < e w := by
        intro w hadj hnot
        have hwu : e w ≠ e u := fun h ↦ (G.ne_of_adj hadj.1).symm (e.injective h)
        have hwv : e w ≠ e v := fun h ↦ (G.ne_of_adj hadj.2).symm (e.injective h)
        by_contra hneither
        push_neg at hneither
        exact hnot ⟨lt_of_le_of_ne hneither.1 hwu.symm, lt_of_le_of_ne hneither.2 hwv⟩
      have hcase_lt : ∀ a b : V, (G.Adj u a ∧ G.Adj v a) → (G.Adj u b ∧ G.Adj v b) →
          (e a < e u ∨ e v < e a) → (e b < e u ∨ e v < e b) → e a < e b → False := by
        intro a b ha hb hca hcb hab
        rcases hca with hau | hva <;> rcases hcb with hbu | hvb
        · exact hnc a b u v hab hbu huv ⟨ha.1.symm, hb.2.symm⟩
        · exact hnc a u v b hau huv hvb ⟨ha.2.symm, hb.1⟩
        · exact absurd (lt_trans hva (lt_trans hab hbu)) (lt_asymm huv)
        · exact hnc u v a b huv hva hab ⟨ha.1, hb.2⟩
      have hene : e w₁ ≠ e w₂ := fun h ↦ hne (e.injective h)
      rcases lt_or_gt_of_ne hene with hlt | hgt
      · exact hcase_lt w₁ w₂ hw₁.1 hw₂.1 (hw_cases w₁ hw₁.1 hw₁.2) (hw_cases w₂ hw₂.1 hw₂.2) hlt
      · exact hcase_lt w₂ w₁ hw₂.1 hw₁.1 (hw_cases w₂ hw₂.1 hw₂.2) (hw_cases w₁ hw₁.1 hw₁.2) hgt
    change C.card ≤ 2
    omega
  intro u v huv
  have hene : e u ≠ e v := fun h ↦ huv (e.injective h)
  rcases lt_or_gt_of_ne hene with hlt | hgt
  · exact hordered u v hlt
  · have hEq : (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w) =
        (Finset.univ.filter fun w ↦ G.Adj v w ∧ G.Adj u w) := by
      ext w; simp [and_comm]
    rw [hEq]
    exact hordered v u hgt

/-- Non-crossing predicate on `Fin n`. -/
private def IsNonCrossing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → ¬ (G.Adj a c ∧ G.Adj b d)

/-- Every non-crossing simple graph on `Fin n` has a chordal supergraph with reversed PEO of
earlier-degree at most `2`. -/
private lemma fin_treewidthLe_two_of_noncrossing :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsNonCrossing G →
      ∃ (H : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n),
        (∀ u v : Fin n, G.Adj u v → H.Adj u v) ∧
        (∀ a b c : Fin n, e a < e b → e b < e c → H.Adj a c → H.Adj b c → H.Adj a b) ∧
        ∀ v : Fin n, (by classical exact (Finset.univ.filter fun u ↦ e u < e v ∧ H.Adj u v).card) ≤ 2 := by
  intro n
  induction n with
  | zero =>
    intro G _
    exact ⟨⊤, Equiv.refl _, fun u ↦ Fin.elim0 u, fun a ↦ Fin.elim0 a, fun v ↦ Fin.elim0 v⟩
  | succ n ih =>
    intro G hG
    classical
    by_cases hn2 : n ≤ 1
    · refine ⟨⊤, Equiv.refl _, fun u v h ↦ G.ne_of_adj h,
        fun a b c hab _ _ _ ↦ ne_of_lt hab, fun v ↦ ?_⟩
      suffices h : (Finset.univ.filter fun u : Fin (n + 1) ↦
          u < v ∧ (⊤ : SimpleGraph (Fin (n + 1))).Adj u v).card ≤ 2 by convert h
      calc (Finset.univ.filter fun u : Fin (n + 1) ↦ u < v ∧ (⊤ : SimpleGraph (Fin (n + 1))).Adj u v).card
          ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n + 1 := Finset.card_fin (n + 1)
        _ ≤ 2 := by omega
    · have hn_ge2 : 2 ≤ n := by omega
      let Super : Finset (SimpleGraph (Fin (n + 1))) :=
        Finset.univ.filter fun T ↦ (∀ u v, G.Adj u v → T.Adj u v) ∧ IsNonCrossing T
      have hG_mem : G ∈ Super := Finset.mem_filter.mpr ⟨Finset.mem_univ G, fun _ _ h ↦ h, hG⟩
      obtain ⟨T, hT_mem, hT_max⟩ :=
        Finset.exists_max_image Super (fun T ↦ T.edgeFinset.card) ⟨G, hG_mem⟩
      obtain ⟨hGT, hTnc⟩ := (Finset.mem_filter.mp hT_mem).2
      have hmax_cross : ∀ x y : Fin (n + 1), x < y → ¬ T.Adj x y →
          ∃ p q : Fin (n + 1), T.Adj p q ∧
            ((p < x ∧ x < q ∧ q < y) ∨ (x < p ∧ p < y ∧ y < q)) := by
        intro x y hxy hnot
        let T' : SimpleGraph (Fin (n + 1)) := T ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        have hT_le_T' : ∀ u v, T.Adj u v → T'.Adj u v := fun u v h ↦ Or.inl h
        have hxy_T' : T'.Adj x y := Or.inr ⟨Set.mem_singleton _, ne_of_lt hxy⟩
        have hlt_card : T.edgeFinset.card < T'.edgeFinset.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro e he
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact SimpleGraph.edgeSet_mono (le_sup_left : T ≤ T') he
          · intro hEq
            have hmem : s(x, y) ∈ T'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy_T'
            rw [← hEq, SimpleGraph.mem_edgeFinset] at hmem
            exact hnot hmem
        have hnot_nc : ¬ IsNonCrossing T' := by
          intro hnc'
          have hT'_mem : T' ∈ Super :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ T', fun u v h ↦ hT_le_T' u v (hGT u v h), hnc'⟩
          have hle : T'.edgeFinset.card ≤ T.edgeFinset.card := by convert hT_max T' hT'_mem
          omega
        unfold IsNonCrossing at hnot_nc
        push_neg at hnot_nc
        obtain ⟨a, b, c, d, hab, hbc, hcd, hac', hbd'⟩ := hnot_nc
        have hfrom : ∀ u v : Fin (n + 1), u < v → T'.Adj u v →
            T.Adj u v ∨ (u = x ∧ v = y) := by
          intro u v huv hadj
          rcases hadj with h | ⟨hmem, _⟩
          · exact Or.inl h
          · change s(u, v) ∈ ({s(x, y)} : Set (Sym2 (Fin (n + 1)))) at hmem
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd (lt_trans huv hxy) (lt_irrefl _)
        rcases hfrom a c (lt_trans hab hbc) hac' with hac | ⟨rfl, rfl⟩
        · rcases hfrom b d (lt_trans hbc hcd) hbd' with hbd | ⟨rfl, rfl⟩
          · exact absurd ⟨hac, hbd⟩ (hTnc a b c d hab hbc hcd)
          · exact ⟨a, c, hac, Or.inl ⟨hab, hbc, hcd⟩⟩
        · rcases hfrom b d (lt_trans hbc hcd) hbd' with hbd | ⟨h1, _⟩
          · exact ⟨b, d, hbd, Or.inr ⟨hab, hbc, hcd⟩⟩
          · subst h1; exact absurd hab (lt_irrefl _)
      have h0_last : T.Adj ⟨0, by omega⟩ (Fin.last n) := by
        by_contra hnot
        obtain ⟨p, q, _, ⟨hp, _, _⟩ | ⟨_, _, hq⟩⟩ :=
          hmax_cross ⟨0, by omega⟩ (Fin.last n) (by change 0 < n; omega) hnot
        · have : p.val < 0 := hp; omega
        · have : n < q.val := hq; have := q.isLt; omega
      let Chords : Finset (Fin (n + 1) × Fin (n + 1)) :=
        Finset.univ.filter fun p ↦ p.1.val + 2 ≤ p.2.val ∧ T.Adj p.1 p.2
      have hChords_ne : Chords.Nonempty :=
        ⟨(⟨0, by omega⟩, Fin.last n),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 + 2 ≤ n; omega, h0_last⟩⟩
      obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
        Finset.exists_min_image Chords (fun p ↦ p.2.val - p.1.val) hChords_ne
      obtain ⟨hab_gap, hab_adj⟩ := (Finset.mem_filter.mp hab_mem).2
      dsimp only at hab_gap hab_adj hab_min
      have hspan2 : b.val - a.val = 2 := by
        by_contra hne2
        have hgap3 : a.val + 3 ≤ b.val := by omega
        let c : Fin (n + 1) := ⟨a.val + 2, by have := b.isLt; omega⟩
        have hac_lt : a < c := by change a.val < a.val + 2; omega
        have hcb_lt : c < b := by change a.val + 2 < b.val; omega
        have hnot_ac : ¬ T.Adj a c := by
          intro hac
          have hmem : (a, c) ∈ Chords :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change a.val + 2 ≤ a.val + 2; omega, hac⟩
          have hle := hab_min (a, c) hmem
          dsimp only at hle
          have hc_val : c.val = a.val + 2 := rfl
          omega
        obtain ⟨p, q, hpq, ⟨hpa, haq, hqc⟩ | ⟨hap, hpc, hcq⟩⟩ := hmax_cross a c hac_lt hnot_ac
        · exact hTnc p a q b hpa haq (lt_trans hqc hcb_lt) ⟨hpq, hab_adj⟩
        · by_cases hqb : b < q
          · exact hTnc a p b q hap (lt_trans hpc hcb_lt) hqb ⟨hab_adj, hpq⟩
          · have hq_le_b : q.val ≤ b.val := by
              change ¬ b.val < q.val at hqb; omega
            have hp_val : p.val = a.val + 1 := by
              have h1 : a.val < p.val := hap
              have h2 : p.val < a.val + 2 := hpc
              omega
            have hq_gt : a.val + 2 < q.val := hcq
            have hmem : (p, q) ∈ Chords :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change p.val + 2 ≤ q.val; omega, hpq⟩
            have hle := hab_min (p, q) hmem
            dsimp only at hle
            omega
      let v : Fin (n + 1) := ⟨a.val + 1, by have := b.isLt; omega⟩
      have hav_lt : a < v := by change a.val < a.val + 1; omega
      have hvb_lt : v < b := by change a.val + 1 < b.val; omega
      have hav_ne : a ≠ v := ne_of_lt hav_lt
      have hbv_ne : b ≠ v := ne_of_gt hvb_lt
      have hv_nbrs : ∀ w : Fin (n + 1), T.Adj v w → w = a ∨ w = b := by
        intro w hvw
        by_cases hwa : w < a
        · exact absurd ⟨hvw.symm, hab_adj⟩ (hTnc w a v b hwa hav_lt hvb_lt)
        · by_cases hbw : b < w
          · exact absurd ⟨hab_adj, hvw⟩ (hTnc a v b w hav_lt hvb_lt hbw)
          · have h1 : a.val ≤ w.val := by change ¬ w.val < a.val at hwa; omega
            have h2 : w.val ≤ b.val := by change ¬ b.val < w.val at hbw; omega
            have hne : w.val ≠ a.val + 1 := fun h ↦
              T.loopless v (by convert hvw; exact Fin.ext h.symm)
            have hcases : w.val = a.val ∨ w.val = b.val := by omega
            rcases hcases with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
      let T' : SimpleGraph (Fin n) := T.comap v.succAbove
      have hT'nc : IsNonCrossing T' := by
        intro p q r s hpq hqr hrs ⟨hpr, hqs⟩
        exact hTnc (v.succAbove p) (v.succAbove q) (v.succAbove r) (v.succAbove s)
          (Fin.succAbove_lt_succAbove_iff.mpr hpq)
          (Fin.succAbove_lt_succAbove_iff.mpr hqr)
          (Fin.succAbove_lt_succAbove_iff.mpr hrs) ⟨hpr, hqs⟩
      obtain ⟨H', e', hT'H', hH'PEO, hH'deg⟩ := ih T' hT'nc
      let toF : Fin (n + 1) → Fin (n + 1) := fun x ↦
        if h : x = v then Fin.last n
        else (e' (Fin.exists_succAbove_eq h).choose).castSucc
      let invF : Fin (n + 1) → Fin (n + 1) := fun k ↦
        if h : k = Fin.last n then v
        else v.succAbove (e'.symm (k.castPred h))
      have hto_v : toF v = Fin.last n := by simp [toF]
      have hto_sa : ∀ i : Fin n, toF (v.succAbove i) = (e' i).castSucc := by
        intro i
        have hne : v.succAbove i ≠ v := Fin.succAbove_ne v i
        simp only [toF, hne, ↓reduceDIte]
        have hch : (Fin.exists_succAbove_eq hne).choose = i :=
          Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
        rw [hch]
      have hleft : Function.LeftInverse invF toF := by
        intro x
        by_cases hx : x = v
        · rw [hx, hto_v]; simp [invF]
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx
          rw [← hi, hto_sa]
          have hne : (e' i).castSucc ≠ Fin.last n := Fin.castSucc_ne_last (e' i)
          simp only [invF, hne, ↓reduceDIte, Fin.castPred_castSucc, Equiv.symm_apply_apply]
      have hright : Function.RightInverse invF toF := by
        intro k
        by_cases hk : k = Fin.last n
        · rw [hk]; simp [invF, hto_v]
        · simp only [invF, hk, ↓reduceDIte, hto_sa, Equiv.apply_symm_apply, Fin.castSucc_castPred]
      let e : Fin (n + 1) ≃ Fin (n + 1) := ⟨toF, invF, hleft, hright⟩
      let H : SimpleGraph (Fin (n + 1)) :=
        { Adj := fun x y ↦
            (x = v ∧ (y = a ∨ y = b)) ∨
            (y = v ∧ (x = a ∨ x = b)) ∨
            ∃ i j : Fin n, x = v.succAbove i ∧ y = v.succAbove j ∧ H'.Adj i j
          symm := by
            rintro x y (h1 | h2 | ⟨i, j, hx, hy, hij⟩)
            · exact Or.inr (Or.inl h1)
            · exact Or.inl h2
            · exact Or.inr (Or.inr ⟨j, i, hy, hx, hij.symm⟩)
          loopless := by
            rintro x (⟨hx, h⟩ | ⟨hx, h⟩ | ⟨i, j, hx1, hx2, hij⟩)
            · rcases h with h1 | h1
              · exact hav_ne (h1.symm.trans hx)
              · exact hbv_ne (h1.symm.trans hx)
            · rcases h with h1 | h1
              · exact hav_ne (h1.symm.trans hx)
              · exact hbv_ne (h1.symm.trans hx)
            · have : i = j := Fin.succAbove_right_injective (hx1.symm.trans hx2)
              subst this
              exact H'.loopless i hij }
      have hH_ab : H.Adj a b := by
        obtain ⟨ia, hia⟩ := Fin.exists_succAbove_eq hav_ne
        obtain ⟨ib, hib⟩ := Fin.exists_succAbove_eq hbv_ne
        have hT'ab : T'.Adj ia ib := by
          change T.Adj (v.succAbove ia) (v.succAbove ib)
          rw [hia, hib]; exact hab_adj
        exact Or.inr (Or.inr ⟨ia, ib, hia.symm, hib.symm, hT'H' ia ib hT'ab⟩)
      refine ⟨H, e, ?_, ?_, ?_⟩
      · intro x y hxy
        have hTxy : T.Adj x y := hGT x y hxy
        by_cases hx : x = v
        · rw [hx] at hTxy ⊢
          exact Or.inl ⟨rfl, hv_nbrs y hTxy⟩
        · by_cases hy : y = v
          · rw [hy] at hTxy ⊢
            exact Or.inr (Or.inl ⟨rfl, hv_nbrs x hTxy.symm⟩)
          · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx
            obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hy
            rw [← hi, ← hj] at hTxy ⊢
            exact Or.inr (Or.inr ⟨i, j, rfl, rfl, hT'H' i j hTxy⟩)
      · intro x y z hxy hyz hxz hyz_adj
        have hne_xy : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hxy
        by_cases hz : z = v
        · rw [hz] at hyz hxz hyz_adj
          have hx_ab : x = a ∨ x = b := by
            rcases hxz with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, j, _, hvj, _⟩
            · exact absurd (lt_trans hxy hyz) (lt_irrefl _)
            · exact h
            · exact absurd hvj.symm (Fin.succAbove_ne v j)
          have hy_ab : y = a ∨ y = b := by
            rcases hyz_adj with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, j, _, hvj, _⟩
            · exact absurd hyz (lt_irrefl _)
            · exact h
            · exact absurd hvj.symm (Fin.succAbove_ne v j)
          rcases hx_ab with rfl | rfl <;> rcases hy_ab with rfl | rfl
          · exact absurd rfl hne_xy
          · exact hH_ab
          · exact hH_ab.symm
          · exact absurd rfl hne_xy
        · have hx_ne : x ≠ v := by
            intro h
            have h1 : e x < e z := lt_trans hxy hyz
            have h2 : e x = Fin.last n := by rw [h]; exact hto_v
            rw [h2] at h1
            exact not_lt.mpr (Fin.le_last (e z)) h1
          have hy_ne : y ≠ v := by
            intro h
            have h2 : e y = Fin.last n := by rw [h]; exact hto_v
            rw [h2] at hyz
            exact not_lt.mpr (Fin.le_last (e z)) hyz
          obtain ⟨ix, hix⟩ := Fin.exists_succAbove_eq hx_ne
          obtain ⟨iy, hiy⟩ := Fin.exists_succAbove_eq hy_ne
          obtain ⟨iz, hiz⟩ := Fin.exists_succAbove_eq hz
          rw [← hix] at hxy hxz ⊢
          rw [← hiy] at hxy hyz hyz_adj ⊢
          rw [← hiz] at hyz hxz hyz_adj
          have hxy' : e' ix < e' iy := by
            change toF (v.succAbove ix) < toF (v.succAbove iy) at hxy
            rw [hto_sa, hto_sa] at hxy
            exact Fin.castSucc_lt_castSucc_iff.mp hxy
          have hyz' : e' iy < e' iz := by
            change toF (v.succAbove iy) < toF (v.succAbove iz) at hyz
            rw [hto_sa, hto_sa] at hyz
            exact Fin.castSucc_lt_castSucc_iff.mp hyz
          have hH'_xz : H'.Adj ix iz := by
            rcases hxz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨i, j, hi, hj, hij⟩
            · exact absurd h (Fin.succAbove_ne v ix)
            · exact absurd h (Fin.succAbove_ne v iz)
            · rw [Fin.succAbove_right_injective hi, Fin.succAbove_right_injective hj]
              exact hij
          have hH'_yz : H'.Adj iy iz := by
            rcases hyz_adj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨i, j, hi, hj, hij⟩
            · exact absurd h (Fin.succAbove_ne v iy)
            · exact absurd h (Fin.succAbove_ne v iz)
            · rw [Fin.succAbove_right_injective hi, Fin.succAbove_right_injective hj]
              exact hij
          exact Or.inr (Or.inr ⟨ix, iy, rfl, rfl, hH'PEO ix iy iz hxy' hyz' hH'_xz hH'_yz⟩)
      · intro w
        suffices hw_le : (Finset.univ.filter fun u ↦ e u < e w ∧ H.Adj u w).card ≤ 2 by
          convert hw_le
        by_cases hw : w = v
        · rw [hw]
          have hsub : (Finset.univ.filter fun u ↦ e u < e v ∧ H.Adj u v) ⊆
              ({a, b} : Finset (Fin (n + 1))) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            rcases hu.2 with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, j, _, hvj, _⟩
            · exact absurd hu.1 (lt_irrefl _)
            · rcases h with rfl | rfl <;> simp
            · exact absurd hvj.symm (Fin.succAbove_ne v j)
          calc (Finset.univ.filter fun u ↦ e u < e v ∧ H.Adj u v).card
              ≤ ({a, b} : Finset (Fin (n + 1))).card := Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        · obtain ⟨iw, hiw⟩ := Fin.exists_succAbove_eq hw
          rw [← hiw]
          have hbij : (Finset.univ.filter fun u ↦ e u < e (v.succAbove iw) ∧ H.Adj u (v.succAbove iw)).card =
              (Finset.univ.filter fun j : Fin n ↦ e' j < e' iw ∧ H'.Adj j iw).card := by
            refine Finset.card_bij (fun u hu ↦
              have hu_ne : u ≠ v := by
                intro h
                have hlt : e u < e (v.succAbove iw) := (Finset.mem_filter.mp hu).2.1
                have hlast : e u = Fin.last n := by rw [h]; exact hto_v
                rw [hlast] at hlt
                exact not_lt.mpr (Fin.le_last _) hlt
              (Fin.exists_succAbove_eq hu_ne).choose) ?_ ?_ ?_
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              have hu_ne : u ≠ v := by
                intro h
                have hlast : e u = Fin.last n := by rw [h]; exact hto_v
                rw [hlast] at hu
                exact not_lt.mpr (Fin.le_last _) hu.1
              set j := (Fin.exists_succAbove_eq hu_ne).choose
              have hj : v.succAbove j = u := (Fin.exists_succAbove_eq hu_ne).choose_spec
              have hlt : e' j < e' iw := by
                have h1 : toF (v.succAbove j) < toF (v.succAbove iw) := by rw [hj]; exact hu.1
                rw [hto_sa, hto_sa] at h1
                exact Fin.castSucc_lt_castSucc_iff.mp h1
              have hadj : H'.Adj j iw := by
                have h2 : H.Adj (v.succAbove j) (v.succAbove iw) := by rw [hj]; exact hu.2
                rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨i₁, i₂, hi₁, hi₂, hij⟩
                · exact absurd h (Fin.succAbove_ne v j)
                · exact absurd h (Fin.succAbove_ne v iw)
                · rw [Fin.succAbove_right_injective hi₁, Fin.succAbove_right_injective hi₂]
                  exact hij
              exact ⟨hlt, hadj⟩
            · intro u₁ hu₁ u₂ hu₂ hEq
              have hu₁_ne : u₁ ≠ v := by
                intro h
                have hlt := (Finset.mem_filter.mp hu₁).2.1
                have hlast : e u₁ = Fin.last n := by rw [h]; exact hto_v
                rw [hlast] at hlt
                exact not_lt.mpr (Fin.le_last _) hlt
              have hu₂_ne : u₂ ≠ v := by
                intro h
                have hlt := (Finset.mem_filter.mp hu₂).2.1
                have hlast : e u₂ = Fin.last n := by rw [h]; exact hto_v
                rw [hlast] at hlt
                exact not_lt.mpr (Fin.le_last _) hlt
              have h1 := (Fin.exists_succAbove_eq hu₁_ne).choose_spec
              have h2 := (Fin.exists_succAbove_eq hu₂_ne).choose_spec
              dsimp only at hEq
              rw [← h1, ← h2, hEq]
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨v.succAbove j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
              · show toF (v.succAbove j) < toF (v.succAbove iw)
                rw [hto_sa, hto_sa]
                exact Fin.castSucc_lt_castSucc_iff.mpr hj.1
              · exact Or.inr (Or.inr ⟨j, iw, rfl, rfl, hj.2⟩)
              · exact Fin.succAbove_right_injective
                  (Fin.exists_succAbove_eq (Fin.succAbove_ne v j)).choose_spec
          rw [hbij]
          convert hH'deg iw
/-- Every outerplanar graph has treewidth at most `2` (standard maximal-outerplanar triangulation
ear-elimination proof). -/
theorem treewidthLe_two_of_isOuterplanar {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hop : IsOuterplanar G) :
    TreewidthLe G 2 := by
  classical
  obtain ⟨e₀, hnc⟩ := hop
  let n := Fintype.card V
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ G.Adj (e₀.symm i) (e₀.symm j)
      symm := fun _ _ h ↦ h.symm
      loopless := fun i h ↦ G.loopless (e₀.symm i) h }
  have hG'nc : IsNonCrossing G' := by
    intro a b c d hab hbc hcd ⟨hac, hbd⟩
    exact hnc (e₀.symm a) (e₀.symm b) (e₀.symm c) (e₀.symm d)
      (by simpa using hab) (by simpa using hbc) (by simpa using hcd) ⟨hac, hbd⟩
  obtain ⟨H', e', hGH', hH'PEO, hH'deg⟩ := fin_treewidthLe_two_of_noncrossing n G' hG'nc
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ H'.Adj (e₀ u) (e₀ v)
      symm := fun _ _ h ↦ h.symm
      loopless := fun u h ↦ H'.loopless (e₀ u) h }
  let e : V ≃ Fin n := e₀.trans e'
  refine ⟨H, e, ?_, ?_, ?_⟩
  · intro u v huv
    exact hGH' (e₀ u) (e₀ v) (by simpa [G'] using huv)
  · intro a b c hab hbc hac hbc_adj
    exact hH'PEO (e₀ a) (e₀ b) (e₀ c) hab hbc hac hbc_adj
  · intro v
    have hbij : (Finset.univ.filter fun u : V ↦ e u < e v ∧ H.Adj u v).card =
        (Finset.univ.filter fun i : Fin n ↦ e' i < e' (e₀ v) ∧ H'.Adj i (e₀ v)).card := by
      refine Finset.card_bij (fun u _ ↦ e₀ u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu
      · intro u₁ _ u₂ _ h; exact e₀.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨e₀.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e, H] using hi⟩,
          e₀.apply_symm_apply i⟩
    rw [hbij]
    convert hH'deg (e₀ v)

/-- **Outerplanar Stability Upper Bound.** Every finite outerplanar graph admits a `7`-stable
matching for every strict preference profile (`K(G) ≤ 7`), with no cap on `Δ(G)` or `|V(G)|`. -/
theorem graphBound_seven_of_isOuterplanar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hop : IsOuterplanar G) :
    GraphBound G 7 := by
  have h := graphBound_of_treewidthLe_codegreeLe G
    (treewidthLe_two_of_isOuterplanar G hop)
    (codegreeLe_two_of_isOuterplanar G hop)
  simpa using h

/-- Every finite outerplanar graph satisfies `graphThreshold G ≤ 7`. -/
theorem graphThreshold_le_seven_of_isOuterplanar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hop : IsOuterplanar G) :
    graphThreshold G ≤ 7 :=
  graphThreshold_le (by omega) (graphBound_seven_of_isOuterplanar G hop)

/-- Every finite `C_4`-free outerplanar graph satisfies `graphThreshold G ≤ 5`. -/
theorem graphThreshold_le_five_of_isOuterplanar_c4Free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hop : IsOuterplanar G) (hc : CodegreeLe G 1) :
    graphThreshold G ≤ 5 :=
  graphThreshold_le_five_of_treewidthLe_two_c4Free G (treewidthLe_two_of_isOuterplanar G hop) hc

end OuterplanarBounds

/-! ### Section 6: Sharpness, Exact `C_4`-Free Chordal Maximum, and Double-Necessity Dichotomy -/

section SharpnessDichotomy

/-- Any two distinct higher-`ord` neighbors of a vertex in `TwoDeg.G k withExtra` are adjacent. -/
private lemma twoDeg_higher_neighbors_adj {k : ℕ} {withExtra : Bool}
    {a b c : TwoDeg.V k withExtra} (hab : a ≠ b)
    (hac : (TwoDeg.G k withExtra).Adj c a) (hbc : (TwoDeg.G k withExtra).Adj c b)
    (hoa : TwoDeg.ord c < TwoDeg.ord a) (hob : TwoDeg.ord c < TwoDeg.ord b) :
    (TwoDeg.G k withExtra).Adj a b := by
  cases c with
  | inr e =>
    exfalso
    cases a with
    | inr _ => exact hac
    | inl ax =>
      cases b with
      | inr _ => exact hbc
      | inl bx =>
        cases ax with
        | core _ => exact hac
        | gad c1 g1 u1 =>
          cases u1 <;> simp [TwoDeg.G, TwoDeg.adj, TwoDeg.isAnchor] at hac
          cases bx with
          | core _ => exact hbc
          | gad c2 g2 u2 =>
            cases u2 <;> simp [TwoDeg.G, TwoDeg.adj, TwoDeg.isAnchor] at hbc
            apply hab
            congr 1; congr 1
            · exact Fin.ext (by omega)
            · exact Fin.ext (by omega)
            · congr 1; exact Fin.ext (by omega)
  | inl cx =>
    cases cx with
    | core cc =>
      cases a with
      | inr _ => exact False.elim hac
      | inl ax =>
        cases b with
        | inr _ => exact False.elim hbc
        | inl bx =>
          cases ax with
          | core ca =>
            cases bx with
            | core cb =>
              show ca ≠ cb
              intro hEq; apply hab; subst hEq; rfl
            | gad _ _ u =>
              rcases hbc with ⟨_, rfl⟩
              simp [TwoDeg.ord] at hob; omega
          | gad _ _ u =>
            rcases hac with ⟨_, rfl⟩
            simp [TwoDeg.ord] at hoa; omega
    | gad cc gg cu =>
      cases cu with
      | root =>
        exfalso
        cases a with
        | inr _ => exact hac
        | inl ax =>
          cases b with
          | inr _ => exact hbc
          | inl bx =>
            cases ax with
            | core ca =>
              cases bx with
              | core cb =>
                rcases hac with ⟨h1, _⟩; rcases hbc with ⟨h2, _⟩
                apply hab; rw [← h1, ← h2]
              | gad _ _ u =>
                have huv : TwoDeg.gadAdj .root u := hbc.2.2
                cases u <;> simp [TwoDeg.gadAdj] at huv <;> simp [TwoDeg.ord] at hob
            | gad _ _ u =>
              have huv : TwoDeg.gadAdj .root u := hac.2.2
              cases u <;> simp [TwoDeg.gadAdj] at huv <;> simp [TwoDeg.ord] at hoa
      | center =>
        exfalso
        cases a with
        | inr _ => exact hac
        | inl ax =>
          cases b with
          | inr _ => exact hbc
          | inl bx =>
            cases ax with
            | core _ => cases hac.2
            | gad c1 g1 u1 =>
              rcases hac with ⟨hc1, hg1, hu1⟩
              cases u1 <;> simp [TwoDeg.gadAdj] at hu1 <;> simp [TwoDeg.ord] at hoa
              cases bx with
              | core _ => cases hbc.2
              | gad c2 g2 u2 =>
                rcases hbc with ⟨hc2, hg2, hu2⟩
                cases u2 <;> simp [TwoDeg.gadAdj] at hu2 <;> simp [TwoDeg.ord] at hob
                apply hab; subst hc1; subst hg1; subst hc2; subst hg2; rfl
      | spine i =>
        cases a with
        | inr _ => exact False.elim hac
        | inl ax =>
          cases b with
          | inr _ => exact False.elim hbc
          | inl bx =>
            cases ax with
            | core _ => cases hac.2
            | gad c1 g1 u1 =>
              rcases hac with ⟨hc1, hg1, hu1⟩
              cases bx with
              | core _ => cases hbc.2
              | gad c2 g2 u2 =>
                rcases hbc with ⟨hc2, hg2, hu2⟩
                subst hc1; subst hg1; subst hc2; subst hg2
                cases u1 <;> simp [TwoDeg.gadAdj] at hu1 <;> simp [TwoDeg.ord] at hoa
                · cases u2 <;> simp [TwoDeg.gadAdj] at hu2 <;> simp [TwoDeg.ord] at hob
                  · exact absurd rfl hab
                  · exact ⟨rfl, rfl, trivial⟩
                · cases u2 <;> simp [TwoDeg.gadAdj] at hu2 <;> simp [TwoDeg.ord] at hob
                  · exact ⟨rfl, rfl, trivial⟩
                  · exact absurd rfl hab
      | rleaf j =>
        exfalso
        cases a with
        | inr _ => simp [TwoDeg.ord] at hoa
        | inl ax =>
          cases b with
          | inr _ => simp [TwoDeg.ord] at hob
          | inl bx =>
            cases ax with
            | core _ => cases hac.2
            | gad c1 g1 u1 =>
              rcases hac with ⟨hc1, hg1, hu1⟩
              cases u1 <;> simp [TwoDeg.gadAdj] at hu1
              cases bx with
              | core _ => cases hbc.2
              | gad c2 g2 u2 =>
                rcases hbc with ⟨hc2, hg2, hu2⟩
                cases u2 <;> simp [TwoDeg.gadAdj] at hu2
                apply hab; subst hc1; subst hg1; subst hc2; subst hg2; rfl
      | sleaf i j =>
        exfalso
        cases a with
        | inr _ => exact hac
        | inl ax =>
          cases b with
          | inr _ => exact hbc
          | inl bx =>
            cases ax with
            | core _ => cases hac.2
            | gad c1 g1 u1 =>
              rcases hac with ⟨hc1, hg1, hu1⟩
              cases u1 <;> simp [TwoDeg.gadAdj] at hu1
              cases bx with
              | core _ => cases hbc.2
              | gad c2 g2 u2 =>
                rcases hbc with ⟨hc2, hg2, hu2⟩
                cases u2 <;> simp [TwoDeg.gadAdj] at hu2
                apply hab; subst hc1; subst hg1; subst hc2; subst hg2; subst hu1; subst hu2; rfl

/-- Build a reversed-`ord` bijection `e : V ≃ Fin |V|` on `TwoDeg.G k withExtra` so that
adjacent vertices satisfy `e u < e v ↔ ord v < ord u`. -/
private lemma twoDeg_exists_revPEO (k : ℕ) (withExtra : Bool) :
    ∃ e : TwoDeg.V k withExtra ≃ Fin (Fintype.card (TwoDeg.V k withExtra)),
      (∀ u v, (TwoDeg.G k withExtra).Adj u v → (e u < e v ↔ TwoDeg.ord v < TwoDeg.ord u)) := by
  classical
  let V := TwoDeg.V k withExtra
  let N := Fintype.card V
  let e₀ : V ≃ Fin N := Fintype.equivFin V
  have hord_le : ∀ x : V, TwoDeg.ord x ≤ 9 := by
    intro x
    rcases x with cx | _
    · rcases cx with c | ⟨_, _, u⟩
      · simp [TwoDeg.ord]; have := c.isLt; omega
      · cases u <;> simp [TwoDeg.ord]
    · simp [TwoDeg.ord]
  let key : V → ℕ := fun x ↦ (N + 1) * (9 - TwoDeg.ord x) + (e₀ x).val
  have hkey_inj : Function.Injective key := by
    intro x y hxy
    have hx := (e₀ x).isLt
    have hy := (e₀ y).isLt
    have hdiv : 9 - TwoDeg.ord x = 9 - TwoDeg.ord y := by
      have h1 : key x / (N + 1) = 9 - TwoDeg.ord x := by
        dsimp only [key]
        rw [Nat.mul_add_div (Nat.succ_pos N), Nat.div_eq_of_lt (Nat.lt_succ_of_lt hx), add_zero]
      have h2 : key y / (N + 1) = 9 - TwoDeg.ord y := by
        dsimp only [key]
        rw [Nat.mul_add_div (Nat.succ_pos N), Nat.div_eq_of_lt (Nat.lt_succ_of_lt hy), add_zero]
      rw [← h1, ← h2, hxy]
    have hmod : (e₀ x).val = (e₀ y).val := by
      dsimp only [key] at hxy
      rw [hdiv] at hxy
      omega
    exact e₀.injective (Fin.ext hmod)
  let S : Finset ℕ := Finset.univ.image key
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let emb : Fin N ↪o ℕ := S.orderEmbOfFin hScard
  have hmem_S : ∀ x : V, key x ∈ S := fun x ↦ Finset.mem_image_of_mem key (Finset.mem_univ x)
  have hsurj_emb : ∀ m ∈ S, ∃ i : Fin N, emb i = m := by
    intro m hm
    have hrg : Set.range emb = (S : Set ℕ) := Finset.range_orderEmbOfFin S hScard
    have : m ∈ Set.range emb := by rw [hrg]; exact hm
    exact this
  let toF : V → Fin N := fun x ↦ (hsurj_emb (key x) (hmem_S x)).choose
  have htoF_spec : ∀ x : V, emb (toF x) = key x := fun x ↦
    (hsurj_emb (key x) (hmem_S x)).choose_spec
  have htoF_inj : Function.Injective toF := by
    intro x y hxy
    apply hkey_inj
    rw [← htoF_spec x, ← htoF_spec y, hxy]
  let e : V ≃ Fin N := Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
    ⟨htoF_inj, by simp [N]⟩)
  refine ⟨e, fun u v huv ↦ ?_⟩
  have hne_ord : TwoDeg.ord u ≠ TwoDeg.ord v := TwoDeg.ord_ne_of_adj huv
  have hlt_iff : e u < e v ↔ key u < key v := by
    change toF u < toF v ↔ key u < key v
    rw [← emb.lt_iff_lt, htoF_spec u, htoF_spec v]
  rw [hlt_iff]
  have hu9 := hord_le u
  have hv9 := hord_le v
  have heu := (e₀ u).isLt
  have hev := (e₀ v).isLt
  dsimp only [key]
  constructor <;> intro h
  · by_contra hle
    have hlt : TwoDeg.ord u < TwoDeg.ord v := by omega
    have h1 : 9 - TwoDeg.ord v + 1 ≤ 9 - TwoDeg.ord u := by omega
    have h2 : (N + 1) * (9 - TwoDeg.ord v) + (N + 1) ≤ (N + 1) * (9 - TwoDeg.ord u) := by
      have := Nat.mul_le_mul_left (N + 1) h1
      linarith
    omega
  · have h1 : 9 - TwoDeg.ord u + 1 ≤ 9 - TwoDeg.ord v := by omega
    have h2 : (N + 1) * (9 - TwoDeg.ord u) + (N + 1) ≤ (N + 1) * (9 - TwoDeg.ord v) := by
      have := Nat.mul_le_mul_left (N + 1) h1
      linarith
    omega

/-- `TwoDeg.G k withExtra` is chordal for every `k : ℕ`. -/
theorem twoDeg_isChordal (k : ℕ) (withExtra : Bool) :
    IsChordal (TwoDeg.G k withExtra) := by
  obtain ⟨e, he⟩ := twoDeg_exists_revPEO k withExtra
  refine ⟨e, fun a b c hab hbc hac hbc_adj ↦ ?_⟩
  have hab_ne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab
  have hoa : TwoDeg.ord c < TwoDeg.ord a := (he a c hac).mp (lt_trans hab hbc)
  have hob : TwoDeg.ord c < TwoDeg.ord b := (he b c hbc_adj).mp hbc
  exact twoDeg_higher_neighbors_adj hab_ne hac.symm hbc_adj.symm hoa hob

/-- `TwoDeg.G k withExtra` has treewidth at most `2` (in the chordal-completion definition
`TreewidthLe`) for every `k : ℕ`. -/
theorem twoDeg_treewidthLe_two (k : ℕ) (withExtra : Bool) :
    TreewidthLe (TwoDeg.G k withExtra) 2 := by
  classical
  obtain ⟨e, he⟩ := twoDeg_exists_revPEO k withExtra
  refine ⟨TwoDeg.G k withExtra, e, fun _ _ h ↦ h, ?_, fun v ↦ ?_⟩
  · intro a b c hab hbc hac hbc_adj
    have hab_ne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab
    have hoa : TwoDeg.ord c < TwoDeg.ord a := (he a c hac).mp (lt_trans hab hbc)
    have hob : TwoDeg.ord c < TwoDeg.ord b := (he b c hbc_adj).mp hbc
    exact twoDeg_higher_neighbors_adj hab_ne hac.symm hbc_adj.symm hoa hob
  · have hEq : (Finset.univ.filter fun u ↦ e u < e v ∧ (TwoDeg.G k withExtra).Adj u v) =
        (Finset.univ.filter fun u ↦ (TwoDeg.G k withExtra).Adj v u ∧ TwoDeg.ord v < TwoDeg.ord u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hadj⟩
        exact ⟨hadj.symm, (he u v hadj).mp hlt⟩
      · rintro ⟨hadj, hord⟩
        exact ⟨(he u v hadj.symm).mpr hord, hadj.symm⟩
    have hle : (Finset.univ.filter fun u ↦ e u < e v ∧ (TwoDeg.G k withExtra).Adj u v).card ≤ 2 := by
      rw [hEq]
      convert TwoDeg.higher_neighbors_card_le_two k withExtra v
    convert hle

/-- Helper: codegree bound inside a single `TwoDeg.GadgetV (c + 1)`. -/
private lemma twoDeg_gadAdj_codegreeLe {c : ℕ} (hc : 1 ≤ c) (u v : TwoDeg.GadgetV (c + 1))
    (huv : u ≠ v) :
    (Finset.univ.filter fun w : TwoDeg.GadgetV (c + 1) ↦
      TwoDeg.gadAdj u w ∧ TwoDeg.gadAdj v w).card ≤ c := by
  classical
  have hle1 : (∀ w₁ w₂, (TwoDeg.gadAdj u w₁ ∧ TwoDeg.gadAdj v w₁) →
      (TwoDeg.gadAdj u w₂ ∧ TwoDeg.gadAdj v w₂) → w₁ = w₂) →
      (Finset.univ.filter fun w : TwoDeg.GadgetV (c + 1) ↦
        TwoDeg.gadAdj u w ∧ TwoDeg.gadAdj v w).card ≤ c := fun huniq ↦
    le_trans (Finset.card_le_one.mpr fun x hx y hy ↦
      huniq x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2) hc
  cases u with
  | root =>
    cases v with
    | root => exact absurd rfl huv
    | center =>
      have hsub : (Finset.univ.filter fun w : TwoDeg.GadgetV (c + 1) ↦
          TwoDeg.gadAdj .root w ∧ TwoDeg.gadAdj .center w) ⊆
          (Finset.univ : Finset (Fin ((c + 1) - 1))).image TwoDeg.GadgetV.spine := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        cases w with
        | spine i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        | _ => simp [TwoDeg.gadAdj] at hw
      calc (Finset.univ.filter fun w : TwoDeg.GadgetV (c + 1) ↦
            TwoDeg.gadAdj .root w ∧ TwoDeg.gadAdj .center w).card
          ≤ ((Finset.univ : Finset (Fin ((c + 1) - 1))).image TwoDeg.GadgetV.spine).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin ((c + 1) - 1))).card := Finset.card_image_le
        _ = c := by simp
    | spine i =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
    | rleaf j =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> simp [TwoDeg.gadAdj] at h1
    | sleaf i j =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
      exact h1.symm.trans h2
  | center =>
    cases v with
    | root =>
      have hsub : (Finset.univ.filter fun w : TwoDeg.GadgetV (c + 1) ↦
          TwoDeg.gadAdj .center w ∧ TwoDeg.gadAdj .root w) ⊆
          (Finset.univ : Finset (Fin ((c + 1) - 1))).image TwoDeg.GadgetV.spine := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        cases w with
        | spine i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        | _ => simp [TwoDeg.gadAdj] at hw
      calc (Finset.univ.filter fun w : TwoDeg.GadgetV (c + 1) ↦
            TwoDeg.gadAdj .center w ∧ TwoDeg.gadAdj .root w).card
          ≤ ((Finset.univ : Finset (Fin ((c + 1) - 1))).image TwoDeg.GadgetV.spine).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin ((c + 1) - 1))).card := Finset.card_image_le
        _ = c := by simp
    | center => exact absurd rfl huv
    | spine i =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
    | rleaf j =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
    | sleaf i j =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
      exact h1.symm.trans h2
  | spine i =>
    cases v with
    | root =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
    | center =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
    | spine i' =>
      have hii' : i ≠ i' := fun h ↦ huv (congrArg TwoDeg.GadgetV.spine h)
      have hc2 : 2 ≤ c := by
        have h1 := i.isLt
        have h2 := i'.isLt
        have hne : i.val ≠ i'.val := fun h ↦ hii' (Fin.ext h)
        omega
      have hsub : (Finset.univ.filter fun w : TwoDeg.GadgetV (c + 1) ↦
          TwoDeg.gadAdj (.spine i) w ∧ TwoDeg.gadAdj (.spine i') w) ⊆
          ({TwoDeg.GadgetV.root, TwoDeg.GadgetV.center} : Finset (TwoDeg.GadgetV (c + 1))) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        cases w with
        | root => simp
        | center => simp
        | spine _ => simp [TwoDeg.gadAdj] at hw
        | rleaf _ => simp [TwoDeg.gadAdj] at hw
        | sleaf j _ =>
          simp [TwoDeg.gadAdj] at hw
          exact absurd (hw.1.trans hw.2.symm) hii'
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two hc2)
    | rleaf j =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
    | sleaf i' j =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> simp [TwoDeg.gadAdj] at h1
  | rleaf j =>
    cases v with
    | root =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> simp [TwoDeg.gadAdj] at h1
    | center =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
    | spine i =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
    | rleaf j' =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
    | sleaf i j' =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> simp [TwoDeg.gadAdj] at h1
  | sleaf i j =>
    cases v with
    | root =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
      exact h1.symm.trans h2
    | center =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
      exact h1.symm.trans h2
    | spine i' =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> simp [TwoDeg.gadAdj] at h1
    | rleaf j' =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> simp [TwoDeg.gadAdj] at h1
    | sleaf i' j' =>
      apply hle1; intro w₁ w₂ h1 h2
      cases w₁ <;> cases w₂ <;> simp [TwoDeg.gadAdj] at h1 h2 ⊢
      rw [← h1.1, ← h2.1]

/-- `TwoDeg.G (c + 1) false` has maximum codegree at most `c` for every `c ≥ 1` (and in
particular `TwoDeg.G 2 false` is `C_4`-free). -/
theorem twoDeg_codegreeLe {c : ℕ} (hc : 1 ≤ c) :
    CodegreeLe (TwoDeg.G (c + 1) false) c := by
  classical
  intro u v huv
  rcases u with ux | ex
  swap; · exact absurd ex.isLt (by simp)
  rcases v with vx | ex
  swap; · exact absurd ex.isLt (by simp)
  have hne : ux ≠ vx := fun h ↦ huv (congrArg Sum.inl h)
  have hcore_le1 : ∀ a b : TwoDeg.CoreV (c + 1),
      (∀ w₁ w₂ : TwoDeg.CoreV (c + 1),
        (TwoDeg.coreAdj a w₁ ∧ TwoDeg.coreAdj b w₁) →
        (TwoDeg.coreAdj a w₂ ∧ TwoDeg.coreAdj b w₂) → w₁ = w₂) →
      (Finset.univ.filter fun w : TwoDeg.V (c + 1) false ↦
        (TwoDeg.G (c + 1) false).Adj (Sum.inl a) w ∧
        (TwoDeg.G (c + 1) false).Adj (Sum.inl b) w).card ≤ c := by
    intro a b huniq
    refine le_trans (Finset.card_le_one.mpr fun x hx y hy ↦ ?_) hc
    rcases x with x' | ex
    · rcases y with y' | ey
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact congrArg Sum.inl (huniq x' y' hx hy)
      · exact absurd ey.isLt (by simp)
    · exact absurd ex.isLt (by simp)
  have hcore_gad : ∀ (c1 c2 : Fin 3) (g2 : Fin (2 * ((c + 1) - 1))) (v2 : TwoDeg.GadgetV (c + 1))
      (w₁ w₂ : TwoDeg.CoreV (c + 1)),
      (TwoDeg.coreAdj (.core c1) w₁ ∧ TwoDeg.coreAdj (.gad c2 g2 v2) w₁) →
      (TwoDeg.coreAdj (.core c1) w₂ ∧ TwoDeg.coreAdj (.gad c2 g2 v2) w₂) → w₁ = w₂ := by
    intro c1 c2 g2 v2 w₁ w₂ h1 h2
    cases w₁ with
    | core cw1 =>
      rcases h1.2 with ⟨hcw1, hv2⟩
      cases w₂ with
      | core cw2 =>
        rcases h2.2 with ⟨hcw2, _⟩
        rw [hcw1.symm.trans hcw2]
      | gad cg2 gg2 wg2 =>
        rcases h2.1 with ⟨_, rfl⟩
        rcases h2.2 with ⟨_, _, hgad⟩
        rw [hv2] at hgad
        exact False.elim (TwoDeg.gadAdj_irrefl .root hgad)
    | gad cg1 gg1 wg1 =>
      rcases h1.1 with ⟨_, rfl⟩
      rcases h1.2 with ⟨hc12, hg12, hgad1⟩
      cases w₂ with
      | core cw2 =>
        rcases h2.2 with ⟨_, hv2⟩
        rw [hv2] at hgad1
        exact False.elim (TwoDeg.gadAdj_irrefl .root hgad1)
      | gad cg2 gg2 wg2 =>
        rcases h2.1 with ⟨_, rfl⟩
        rcases h2.2 with ⟨hc22, hg22, _⟩
        rw [hc12.symm.trans hc22, hg12.symm.trans hg22]
  cases ux with
  | core c1 =>
    cases vx with
    | core c2 =>
      apply hcore_le1
      intro w1 w2 hw1 hw2
      have h12 : c1 ≠ c2 := fun h ↦ hne (congrArg TwoDeg.CoreV.core h)
      cases w1 with
      | gad _ _ _ => exact absurd (hw1.1.1.trans hw1.2.1.symm) h12
      | core cw1 =>
        cases w2 with
        | gad _ _ _ => exact absurd (hw2.1.1.trans hw2.2.1.symm) h12
        | core cw2 =>
          have h1 : c1.val ≠ cw1.val := fun h ↦ hw1.1 (Fin.ext h)
          have h2 : c2.val ≠ cw1.val := fun h ↦ hw1.2 (Fin.ext h)
          have h3 : c1.val ≠ cw2.val := fun h ↦ hw2.1 (Fin.ext h)
          have h4 : c2.val ≠ cw2.val := fun h ↦ hw2.2 (Fin.ext h)
          have h5 : c1.val ≠ c2.val := fun h ↦ h12 (Fin.ext h)
          have := c1.isLt; have := c2.isLt; have := cw1.isLt; have := cw2.isLt
          exact congrArg TwoDeg.CoreV.core (Fin.ext (by omega))
    | gad c2 g2 v2 =>
      exact hcore_le1 _ _ (hcore_gad c1 c2 g2 v2)
  | gad c1 g1 u1 =>
    cases vx with
    | core c2 =>
      exact hcore_le1 _ _ fun w1 w2 h1 h2 ↦ hcore_gad c2 c1 g1 u1 w1 w2 ⟨h1.2, h1.1⟩ ⟨h2.2, h2.1⟩
    | gad c2 g2 u2 =>
      by_cases hsame : c1 = c2 ∧ g1 = g2
      · obtain ⟨rfl, rfl⟩ := hsame
        have hu12 : u1 ≠ u2 := fun h ↦ hne (by rw [h])
        have hcard_eq : (Finset.univ.filter fun w : TwoDeg.V (c + 1) false ↦
            (TwoDeg.G (c + 1) false).Adj (Sum.inl (.gad c1 g1 u1)) w ∧
            (TwoDeg.G (c + 1) false).Adj (Sum.inl (.gad c1 g1 u2)) w).card =
            (Finset.univ.filter fun w : TwoDeg.GadgetV (c + 1) ↦
              TwoDeg.gadAdj u1 w ∧ TwoDeg.gadAdj u2 w).card := by
          refine Finset.card_bij
            (fun w _ ↦
              match w with
              | Sum.inl (.gad _ _ wg) => wg
              | Sum.inl (.core _) => .root
              | Sum.inr _ => .root) ?_ ?_ ?_
          · intro w hw
            rcases w with wx | ex
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              cases wx with
              | core _ => exact absurd (hw.1.2.trans hw.2.2.symm) hu12
              | gad _ _ wg => exact ⟨hw.1.2.2, hw.2.2.2⟩
            · exact absurd ex.isLt (by simp)
          · intro w₁ hw₁ w₂ hw₂ hEq
            rcases w₁ with wx₁ | ex₁
            · rcases w₂ with wx₂ | ex₂
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
                cases wx₁ with
                | core _ => exact absurd (hw₁.1.2.trans hw₁.2.2.symm) hu12
                | gad cx1 gx1 wg1 =>
                  cases wx₂ with
                  | core _ => exact absurd (hw₂.1.2.trans hw₂.2.2.symm) hu12
                  | gad cx2 gx2 wg2 =>
                    dsimp only at hEq
                    rcases hw₁.1 with ⟨hcx1, hgx1, _⟩
                    rcases hw₂.1 with ⟨hcx2, hgx2, _⟩
                    rw [hcx1.symm.trans hcx2, hgx1.symm.trans hgx2, hEq]
              · exact absurd ex₂.isLt (by simp)
            · exact absurd ex₁.isLt (by simp)
          · intro wg hwg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwg
            refine ⟨Sum.inl (.gad c1 g1 wg), ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl, hwg.1⟩, ⟨rfl, rfl, hwg.2⟩⟩
        rw [hcard_eq]
        exact twoDeg_gadAdj_codegreeLe hc u1 u2 hu12
      · apply hcore_le1
        intro w1 w2 hw1 hw2
        cases w1 with
        | gad cw1 gw1 wg1 =>
          exfalso
          exact hsame ⟨hw1.1.1.trans hw1.2.1.symm, hw1.1.2.1.trans hw1.2.2.1.symm⟩
        | core cw1 =>
          cases w2 with
          | gad cw2 gw2 wg2 =>
            exfalso
            exact hsame ⟨hw2.1.1.trans hw2.2.1.symm, hw2.1.2.1.trans hw2.2.2.1.symm⟩
          | core cw2 =>
            rw [hw1.1.1.symm.trans hw2.1.1]

/-- **Exact `C_4`-Free Chordal Maximum (`K = 3`).** There exists a connected `C_4`-free chordal
graph (on `33` vertices) with `graphThreshold G = 3`, matching
`graphThreshold_le_three_of_isChordal_c4Free`. -/
theorem exists_chordal_c4Free_graphThreshold_eq_three :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsChordal G ∧ CodegreeLe G 1 ∧ graphThreshold G = 3 :=
  ⟨TwoDeg.V 2 false, inferInstance, inferInstance, TwoDeg.G 2 false, inferInstance,
    TwoDeg.connected 2 le_rfl false, twoDeg_isChordal 2 false, twoDeg_codegreeLe le_rfl,
    TwoDeg.graphThreshold_G le_rfl false⟩

/-- **Linear Lower Bound for Treewidth-`2` + `K_{2,c+1}`-Free (and Chordal + `K_{2,c+1}`-Free).**
For every `c ≥ 1`, there exists a connected chordal graph of treewidth at most `2` and codegree at
most `c` with `graphThreshold G = c + 2`, showing the upper bounds `2 * c + 3` (`tw ≤ 2`) and
`(c + 1)^2 + 1` (chordal) are sharp up to a constant / polynomial factor in `c`. -/
theorem exists_chordal_treewidthLe_two_codegreeLe_graphThreshold_eq {c : ℕ} (hc : 1 ≤ c) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsChordal G ∧ TreewidthLe G 2 ∧ CodegreeLe G c ∧
      graphThreshold G = c + 2 :=
  ⟨TwoDeg.V (c + 1) false, inferInstance, inferInstance, TwoDeg.G (c + 1) false, inferInstance,
    TwoDeg.connected (c + 1) (by omega) false, twoDeg_isChordal (c + 1) false,
    twoDeg_treewidthLe_two (c + 1) false, twoDeg_codegreeLe hc,
    TwoDeg.graphThreshold_G (by omega) false⟩

/-- **Double-Necessity Dichotomy (Side 1 — Dropping `CodegreeLe`).** For every `k ≥ 2`, there
exists a connected chordal graph of treewidth at most `2` (hence strong `3`-coloring number at
most `3`) with `graphThreshold G = k + 1` (unbounded). -/
theorem exists_chordal_treewidthLe_two_graphThreshold_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsChordal G ∧ TreewidthLe G 2 ∧ StrongColoring3Le G 2 ∧
      graphThreshold G = k + 1 :=
  ⟨TwoDeg.V k false, inferInstance, inferInstance, TwoDeg.G k false, inferInstance,
    TwoDeg.connected k hk false, twoDeg_isChordal k false, twoDeg_treewidthLe_two k false,
    strongColoring3Le_of_treewidthLe (twoDeg_treewidthLe_two k false),
    TwoDeg.graphThreshold_G hk false⟩

/-- Any graph of girth at least `5` (`(5 : ℕ∞) ≤ G.egirth`) is `C_4`-free (`CodegreeLe G 1`). -/
theorem codegreeLe_one_of_five_le_egirth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : (5 : ℕ∞) ≤ G.egirth) :
    CodegreeLe G 1 := by
  intro u v huv
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  by_contra hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
  let c4 : G.Walk u u := .cons hw₁.1 (.cons hw₁.2.symm (.cons hw₂.2 (.cons hw₂.1.symm .nil)))
  have hc4_edges : c4.edges.Nodup := by
    simp only [c4, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      not_or, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.ne_of_adj hw₁.1 h1
      · exact huv h1
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact G.ne_of_adj hw₂.1 h1
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact G.ne_of_adj hw₂.1 h1
      · exact hne h2
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.ne_of_adj hw₁.2 h1.symm
      · exact hne h1
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne h1
      · exact G.ne_of_adj hw₂.2 h2
    · intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.ne_of_adj hw₂.2 h1
      · exact huv h1.symm
  have hc4_cyc : c4.IsCycle :=
    { edges_nodup := hc4_edges
      ne_nil := by simp [c4]
      support_nodup := by
        simp only [c4, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, not_or, not_false_eq_true]
        exact ⟨⟨(G.ne_of_adj hw₁.2).symm, hne, (G.ne_of_adj hw₁.1).symm⟩,
          ⟨G.ne_of_adj hw₂.2, huv.symm⟩, (G.ne_of_adj hw₂.1).symm⟩ }
  have hle : (5 : ℕ∞) ≤ (c4.length : ℕ∞) := SimpleGraph.le_egirth.mp hg u c4 hc4_cyc
  have hle_nat : 5 ≤ c4.length := Nat.cast_le.mp hle
  have hlen : c4.length = 4 := rfl
  omega

/-- **Double-Necessity Dichotomy (Side 2 — Dropping `TreewidthLe` / `StrongColoring3Le`).** For
every `k ≥ 1`, there exists a connected `C_4`-free (`CodegreeLe G 1`) graph with
`graphThreshold G = k + 1` (unbounded). -/
theorem exists_c4Free_graphThreshold_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ CodegreeLe G 1 ∧ graphThreshold G = k + 1 := by
  obtain ⟨n, G, inst, hconn, _, heg, _, _, hK⟩ :=
    exists_connected_regular_highGirth_threeColorable_threshold_eq (k := k) (g := 5) hk (by omega)
  exact ⟨n, G, inst, hconn, codegreeLe_one_of_five_le_egirth G heg, hK⟩

/-- Helper position of a vertex in `TwoDeg.GadgetV 2` in non-crossing circular order `0..4`. -/
private def twoDeg2GadPos : TwoDeg.GadgetV 2 → Fin 5
  | .root => ⟨0, by omega⟩
  | .rleaf _ => ⟨1, by omega⟩
  | .spine _ => ⟨2, by omega⟩
  | .sleaf _ _ => ⟨3, by omega⟩
  | .center => ⟨4, by omega⟩

private def twoDeg2PosEquiv : TwoDeg.V 2 false ≃ Fin 33 where
  toFun
    | Sum.inl (.core c) => ⟨11 * c.val, by omega⟩
    | Sum.inl (.gad c g u) => ⟨11 * c.val + 1 + 5 * g.val + (twoDeg2GadPos u).val, by
        have hc := c.isLt; have hg := g.isLt; have hu := (twoDeg2GadPos u).isLt; omega⟩
    | Sum.inr i => Fin.elim0 i
  invFun x :=
    let c : Fin 3 := ⟨x.val / 11, by omega⟩
    let r : ℕ := x.val % 11
    if hr : r = 0 then
      Sum.inl (.core c)
    else
      let g : Fin (2 * (2 - 1)) := ⟨(r - 1) / 5, by omega⟩
      let u : TwoDeg.GadgetV 2 :=
        match (r - 1) % 5 with
        | 0 => .root
        | 1 => .rleaf ⟨0, by omega⟩
        | 2 => .spine ⟨0, by omega⟩
        | 3 => .sleaf ⟨0, by omega⟩ ⟨0, by omega⟩
        | _ => .center
      Sum.inl (.gad c g u)
  left_inv v := by
    rcases v with vc | i
    · cases vc with
      | core c =>
        have hmod : 11 * c.val % 11 = 0 := by omega
        have hdiv : 11 * c.val / 11 = c.val := by omega
        simp only [hmod, ↓reduceDIte]
        congr 2; exact Fin.ext hdiv
      | gad c g u =>
        have hc := c.isLt; have hg := g.isLt; have hu := (twoDeg2GadPos u).isLt
        have hlt11 : 1 + 5 * g.val + (twoDeg2GadPos u).val < 11 := by omega
        have hmod : (11 * c.val + 1 + 5 * g.val + (twoDeg2GadPos u).val) % 11 =
            1 + 5 * g.val + (twoDeg2GadPos u).val := by
          have : 11 * c.val + 1 + 5 * g.val + (twoDeg2GadPos u).val =
              11 * c.val + (1 + 5 * g.val + (twoDeg2GadPos u).val) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt11]
        have hne : (11 * c.val + 1 + 5 * g.val + (twoDeg2GadPos u).val) % 11 ≠ 0 := by
          rw [hmod]; omega
        simp only [hne, ↓reduceDIte]
        have hdiv : (11 * c.val + 1 + 5 * g.val + (twoDeg2GadPos u).val) / 11 = c.val := by
          have : 11 * c.val + 1 + 5 * g.val + (twoDeg2GadPos u).val =
              11 * c.val + (1 + 5 * g.val + (twoDeg2GadPos u).val) := by omega
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt11, Nat.add_zero]
        have hgd : ((11 * c.val + 1 + 5 * g.val + (twoDeg2GadPos u).val) % 11 - 1) / 5 = g.val := by
          rw [hmod]; omega
        have hum : ((11 * c.val + 1 + 5 * g.val + (twoDeg2GadPos u).val) % 11 - 1) % 5 =
            (twoDeg2GadPos u).val := by rw [hmod]; omega
        congr 1
        rw [hum]
        congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext hgd
        · cases u with
          | root => rfl
          | rleaf j =>
            dsimp only [twoDeg2GadPos]
            congr 1; exact Fin.ext (by omega)
          | spine i =>
            dsimp only [twoDeg2GadPos]
            congr 1; exact Fin.ext (by omega)
          | sleaf i j =>
            dsimp only [twoDeg2GadPos]
            congr 1 <;> exact Fin.ext (by omega)
          | center => rfl
    · exact Fin.elim0 i
  right_inv x := by
    dsimp only
    by_cases hr : x.val % 11 = 0
    · simp only [hr, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
    · simp only [hr, ↓reduceDIte]
      have hrem : (x.val % 11 - 1) % 5 = 0 ∨ (x.val % 11 - 1) % 5 = 1 ∨
          (x.val % 11 - 1) % 5 = 2 ∨ (x.val % 11 - 1) % 5 = 3 ∨
          (x.val % 11 - 1) % 5 = 4 := by omega
      rcases hrem with h0 | h1 | h2 | h3 | h4
      · simp only [h0, twoDeg2GadPos]; exact Fin.ext (by dsimp only; omega)
      · simp only [h1, twoDeg2GadPos]; exact Fin.ext (by dsimp only; omega)
      · simp only [h2, twoDeg2GadPos]; exact Fin.ext (by dsimp only; omega)
      · simp only [h3, twoDeg2GadPos]; exact Fin.ext (by dsimp only; omega)
      · simp only [h4, twoDeg2GadPos]; exact Fin.ext (by dsimp only; omega)

private lemma twoDeg2_card_eq : Fintype.card (TwoDeg.V 2 false) = 33 := by
  rw [TwoDeg.card_V 2 le_rfl false]; decide

private lemma twoDeg2_gadAdj_noncrossing {u₁ u₂ u₃ u₄ : TwoDeg.GadgetV 2}
    (h12 : (twoDeg2GadPos u₁).val < (twoDeg2GadPos u₂).val)
    (h23 : (twoDeg2GadPos u₂).val < (twoDeg2GadPos u₃).val)
    (h34 : (twoDeg2GadPos u₃).val < (twoDeg2GadPos u₄).val) :
    ¬ (TwoDeg.gadAdj u₁ u₃ ∧ TwoDeg.gadAdj u₂ u₄) := by
  rintro ⟨h13, h24⟩
  have h13_lt : (twoDeg2GadPos u₁).val + 2 ≤ (twoDeg2GadPos u₃).val := by omega
  have h3_lt4 : (twoDeg2GadPos u₃).val < 4 := by have := (twoDeg2GadPos u₄).isLt; omega
  -- Hence `pos u₁ = 0` (`root`), `pos u₂ = 1` (`rleaf`), `pos u₃ = 2` (`spine`), `pos u₄ ≥ 3`.
  cases u₁ <;> cases u₃ <;> dsimp only [twoDeg2GadPos, TwoDeg.gadAdj] at h13_lt h3_lt4 h13 <;>
    first | contradiction | omega | skip
  -- Only `(u₁, u₃) = (root, spine)` survives, forcing `u₂ = rleaf` (`pos = 1`) and `pos u₄ ≥ 3`.
  cases u₂ with
  | root => dsimp only [twoDeg2GadPos] at h12; omega
  | center => dsimp only [twoDeg2GadPos] at h23; omega
  | spine _ => dsimp only [twoDeg2GadPos] at h23; omega
  | sleaf _ _ => dsimp only [twoDeg2GadPos] at h23; omega
  | rleaf _ =>
    cases u₄ with
    | root => dsimp only [twoDeg2GadPos] at h34; omega
    | rleaf _ => dsimp only [twoDeg2GadPos] at h34; omega
    | spine _ => dsimp only [twoDeg2GadPos] at h34; omega
    | center => exact h24
    | sleaf _ _ => exact h24

private lemma fin_cast_val_aux {n m : ℕ} (h : n = m) (x : Fin n) :
    ((Equiv.cast (congrArg Fin h)) x).val = x.val := by
  cases h; rfl

/-- `TwoDeg.G 2 false` (the `33`-vertex connected `C_4`-free chordal witness with `K = 3`) is
outerplanar. -/
theorem twoDeg_two_isOuterplanar : IsOuterplanar (TwoDeg.G 2 false) := by
  let e : TwoDeg.V 2 false ≃ Fin (Fintype.card (TwoDeg.V 2 false)) :=
    twoDeg2PosEquiv.trans (Equiv.cast (congrArg Fin twoDeg2_card_eq.symm))
  refine ⟨e, ?_⟩
  have he_lt : ∀ x y : TwoDeg.V 2 false, e x < e y →
      (twoDeg2PosEquiv x).val < (twoDeg2PosEquiv y).val := by
    intro x y h
    rw [Equiv.trans_apply, Equiv.trans_apply, Fin.lt_def,
        fin_cast_val_aux twoDeg2_card_eq.symm, fin_cast_val_aux twoDeg2_card_eq.symm] at h
    exact h
  intro a b c d hab0 hbc0 hcd0 ⟨hac, hbd⟩
  have hab := he_lt a b hab0
  have hbc := he_lt b c hbc0
  have hcd := he_lt c d hcd0
  clear hab0 hbc0 hcd0
  rcases a with va | i; swap; exact Fin.elim0 i
  rcases b with vb | i; swap; exact Fin.elim0 i
  rcases c with vc | i; swap; exact Fin.elim0 i
  rcases d with vd | i; swap; exact Fin.elim0 i
  change TwoDeg.coreAdj va vc at hac
  change TwoDeg.coreAdj vb vd at hbd
  cases va with
  | core c₁ =>
    cases vc with
    | core c₂ =>
      simp only [TwoDeg.coreAdj] at hac
      cases vb with
      | core cb =>
        cases vd with
        | core cd => dsimp [twoDeg2PosEquiv] at hab hbc hcd; omega
        | gad cd gd ud =>
          simp only [TwoDeg.coreAdj] at hbd; rcases hbd with ⟨rfl, rfl⟩
          dsimp [twoDeg2PosEquiv, twoDeg2GadPos] at hab hbc hcd; omega
      | gad cb gb ub =>
        have hub := (twoDeg2GadPos ub).isLt
        cases vd with
        | core cd =>
          simp only [TwoDeg.coreAdj] at hbd; rcases hbd with ⟨rfl, rfl⟩
          dsimp [twoDeg2PosEquiv, twoDeg2GadPos] at hab hbc hcd; omega
        | gad cd gd ud =>
          have hud := (twoDeg2GadPos ud).isLt
          simp only [TwoDeg.coreAdj] at hbd; rcases hbd with ⟨rfl, rfl, _⟩
          dsimp [twoDeg2PosEquiv] at hab hbc hcd
          rcases lt_or_ge cb.val c₂.val with h | h <;> omega
    | gad c₂ g₂ u₂ =>
      simp only [TwoDeg.coreAdj] at hac; rcases hac with ⟨rfl, rfl⟩
      cases vb with
      | core cb => dsimp [twoDeg2PosEquiv, twoDeg2GadPos] at hab hbc; omega
      | gad cb gb ub =>
        have hub := (twoDeg2GadPos ub).isLt
        cases vd with
        | core cd =>
          simp only [TwoDeg.coreAdj] at hbd; rcases hbd with ⟨rfl, rfl⟩
          dsimp [twoDeg2PosEquiv, twoDeg2GadPos] at hab hbc hcd; omega
        | gad cd gd ud =>
          have hud := (twoDeg2GadPos ud).isLt
          simp only [TwoDeg.coreAdj] at hbd; rcases hbd with ⟨rfl, rfl, _⟩
          dsimp [twoDeg2PosEquiv, twoDeg2GadPos] at hab hbc hcd
          rcases lt_or_ge cb.val c₁.val with h | h
          · omega
          · rcases lt_or_ge c₁.val cb.val with h2 | h2
            · omega
            · rcases lt_or_ge gb.val g₂.val with h3 | h3 <;> omega
  | gad c₁ g₁ u₁ =>
    have hu₁ := (twoDeg2GadPos u₁).isLt
    cases vc with
    | core c₂ =>
      simp only [TwoDeg.coreAdj] at hac; rcases hac with ⟨rfl, rfl⟩
      dsimp [twoDeg2PosEquiv, twoDeg2GadPos] at hab hbc; omega
    | gad c₂ g₂ u₂ =>
      have hu₂ := (twoDeg2GadPos u₂).isLt
      simp only [TwoDeg.coreAdj] at hac; rcases hac with ⟨rfl, rfl, hadj₁⟩
      cases vb with
      | core cb =>
        dsimp [twoDeg2PosEquiv] at hab hbc
        rcases lt_or_ge cb.val c₁.val with h | h <;> omega
      | gad cb gb ub =>
        have hub := (twoDeg2GadPos ub).isLt
        cases vd with
        | core cd =>
          simp only [TwoDeg.coreAdj] at hbd; rcases hbd with ⟨rfl, rfl⟩
          dsimp [twoDeg2PosEquiv, twoDeg2GadPos] at hab hbc hcd; omega
        | gad cd gd ud =>
          have hud := (twoDeg2GadPos ud).isLt
          simp only [TwoDeg.coreAdj] at hbd; rcases hbd with ⟨rfl, rfl, hadj₂⟩
          dsimp [twoDeg2PosEquiv] at hab hbc hcd
          have hcb : cb.val = c₁.val := by
            rcases lt_or_ge cb.val c₁.val with h | h
            · omega
            · rcases lt_or_ge c₁.val cb.val with h2 | h2 <;> omega
          have hgb : gb.val = g₁.val := by
            rcases lt_or_ge gb.val g₁.val with h | h
            · omega
            · rcases lt_or_ge g₁.val gb.val with h2 | h2 <;> omega
          exact twoDeg2_gadAdj_noncrossing (by omega) (by omega) (by omega) ⟨hadj₁, hadj₂⟩

/-- **Lower Bound for `C_4`-Free Outerplanar Graphs (`3 ≤ max_{C_4-free outerplanar} K(G) ≤ 5`).**
There exists a connected `C_4`-free chordal outerplanar graph (on `33` vertices) with
`graphThreshold G = 3`. -/
theorem exists_outerplanar_c4Free_graphThreshold_eq_three :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsOuterplanar G ∧ IsChordal G ∧ CodegreeLe G 1 ∧ graphThreshold G = 3 :=
  ⟨TwoDeg.V 2 false, inferInstance, inferInstance, TwoDeg.G 2 false, inferInstance,
    TwoDeg.connected 2 le_rfl false, twoDeg_two_isOuterplanar, twoDeg_isChordal 2 false,
    twoDeg_codegreeLe le_rfl, TwoDeg.graphThreshold_G le_rfl false⟩

end SharpnessDichotomy
/-! ### Section 6: Explicit Connected Outerplanar Graph with `K(G) = 5` -/

namespace OuterK5

/-- Ordered list of the `27` internal edges `(a, b)` (`a < b`) of the `23`-vertex outerplanar
`4`-blocker gadget `Zigzag7_k4`, with vertices already numbered in exact outerplanar circular
order `0..22`:
- `0`: root `v0`; `1..4`: four pendant leaves on `v0`;
- `5`: `v1`; `6..8`: three pendant leaves on `v1`;
- `9`: `v2`;
- `10`: `v3`; `11..13`: three pendant leaves on `v3`;
- `14`: `v4`; `15..17`: three pendant leaves on `v4`;
- `18`: `v5`;
- `19`: `v6`; `20..22`: three pendant leaves on `v6`. -/
def gadAdjList : List (Fin 23 × Fin 23) :=
  [ (0, 1), (0, 2), (0, 3), (0, 4),
    (0, 5), (0, 9), (0, 19),
    (5, 6), (5, 7), (5, 8), (5, 9),
    (9, 10), (9, 18), (9, 19),
    (10, 11), (10, 12), (10, 13), (10, 14), (10, 18),
    (14, 15), (14, 16), (14, 17), (14, 18),
    (18, 19),
    (19, 20), (19, 21), (19, 22) ]

/-- Internal adjacency predicate on `Fin 23`. -/
def gadAdj (u v : Fin 23) : Bool :=
  gadAdjList.contains (u, v) || gadAdjList.contains (v, u)

/-- Internal preference list of each gadget vertex `u : Fin 23` (ordered from rank `1` upward;
for the root `0`, the external neighbor `core c` comes after the `7` internal neighbors at rank
`8`). -/
def gadPrefs (u : Fin 23) : List (Fin 23) :=
  match u.val with
  | 0  => [19, 9, 5, 1, 2, 3, 4]
  | 1  => [0]
  | 2  => [0]
  | 3  => [0]
  | 4  => [0]
  | 5  => [0, 6, 7, 8, 9]
  | 6  => [5]
  | 7  => [5]
  | 8  => [5]
  | 9  => [0, 10, 19, 5, 18]
  | 10 => [14, 18, 11, 12, 13, 9]
  | 11 => [10]
  | 12 => [10]
  | 13 => [10]
  | 14 => [10, 15, 16, 17, 18]
  | 15 => [14]
  | 16 => [14]
  | 17 => [14]
  | 18 => [10, 9, 14, 19]
  | 19 => [0, 20, 21, 22, 18, 9]
  | 20 => [19]
  | 21 => [19]
  | 22 => [19]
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

private lemma gadAdj_symm (u v : Fin 23) : gadAdj u v = gadAdj v u := by
  simp only [gadAdj, Bool.or_comm]

private lemma gadAdj_irrefl : ∀ u : Fin 23, gadAdj u u = false := by decide

private lemma gadAdj_of_lt {u v : Fin 23} (huv : u < v) (h : gadAdj u v = true) :
    (u, v) ∈ gadAdjList := by
  simp only [gadAdj, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h1 | h2
  · exact h1
  · exfalso
    have hlt := gadAdjList_lt (v, u) h2
    exact lt_asymm huv hlt

private lemma gadAdj_noncrossing {a b c d : Fin 23}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ¬ (gadAdj a c = true ∧ gadAdj b d = true) := by
  rintro ⟨hac, hbd⟩
  have h1 := gadAdj_of_lt (lt_trans hab hbc) hac
  have h2 := gadAdj_of_lt (lt_trans hbc hcd) hbd
  exact gadAdjList_noncrossing (a, c) h1 (b, d) h2 ⟨hab, hbc, hcd⟩

private lemma gadPrefs_nodup : ∀ u : Fin 23, (gadPrefs u).Nodup := by decide

private lemma mem_gadPrefs_iff : ∀ u v : Fin 23, v ∈ gadPrefs u ↔ gadAdj u v = true := by decide

private lemma gadPrefs_len_le : ∀ u : Fin 23, (gadPrefs u).length ≤ 7 := by decide

/-- Vertex type of the `417`-vertex connected outerplanar graph `OuterK5.G` with `Δ(G) = 8` and
`K(G) = 5`: a `3`-cycle `core c` (`c : Fin 3`) with `6` disjoint copies of the `23`-vertex
gadget `Zigzag7_k4` attached to each core vertex. -/
inductive V where
  | core (c : Fin 3)
  | gad (c : Fin 3) (g : Fin 6) (u : Fin 23)
  deriving DecidableEq

/-- Exact outerplanar circular-order bijection `V ≃ Fin 417` (`139 = 1 + 6 * 23`, `3 * 139 = 417`). -/
def posEquiv : V ≃ Fin 417 where
  toFun
    | .core c => ⟨139 * c.val, by omega⟩
    | .gad c g u => ⟨139 * c.val + 1 + 23 * g.val + u.val, by omega⟩
  invFun x :=
    let c : Fin 3 := ⟨x.val / 139, by omega⟩
    let r : ℕ := x.val % 139
    if hr : r = 0 then
      .core c
    else
      .gad c ⟨(r - 1) / 23, by omega⟩ ⟨(r - 1) % 23, by omega⟩
  left_inv v := by
    cases v with
    | core c =>
      have hdiv : 139 * c.val / 139 = c.val := by omega
      have hmod : 139 * c.val % 139 = 0 := by omega
      simp only [hmod, ↓reduceDIte]
      congr 1; exact Fin.ext hdiv
    | gad c g u =>
      have hdiv : (139 * c.val + 1 + 23 * g.val + u.val) / 139 = c.val := by omega
      have hmod : (139 * c.val + 1 + 23 * g.val + u.val) % 139 = 1 + 23 * g.val + u.val := by
        omega
      have hne : (139 * c.val + 1 + 23 * g.val + u.val) % 139 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      have hg : ((139 * c.val + 1 + 23 * g.val + u.val) % 139 - 1) / 23 = g.val := by omega
      have hu : ((139 * c.val + 1 + 23 * g.val + u.val) % 139 - 1) % 23 = u.val := by omega
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hg
      · exact Fin.ext hu
  right_inv x := by
    dsimp only
    by_cases hr : x.val % 139 = 0
    · simp only [hr, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
    · simp only [hr, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)

instance : Nonempty V := ⟨.core 0⟩

instance : Fintype V := Fintype.ofEquiv (Fin 417) posEquiv.symm

theorem card_V : Fintype.card V = 417 := by
  rw [Fintype.card_congr posEquiv, Fintype.card_fin]

/-- Adjacency of `OuterK5.G`. -/
def adj : V → V → Prop
  | .core c₁, .core c₂ => c₁ ≠ c₂
  | .core c₁, .gad c₂ _ u => c₁ = c₂ ∧ u = 0
  | .gad c₁ _ u, .core c₂ => c₁ = c₂ ∧ u = 0
  | .gad c₁ g₁ u, .gad c₂ g₂ v => c₁ = c₂ ∧ g₁ = g₂ ∧ gadAdj u v = true

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance

/-- The `417`-vertex outerplanar graph `OuterK5.G`. -/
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

/-- `OuterK5.G` is outerplanar, directly witnessed by `posEquiv : V ≃ Fin 417`. -/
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

/-- Every vertex in a gadget reaches the gadget root `0`. -/
private lemma gad_reachable_zero (c : Fin 3) (g : Fin 6) (u : Fin 23) :
    G.Reachable (.gad c g u) (.gad c g 0) := by
  have hstep : ∀ a b : Fin 23, gadAdj a b = true → G.Reachable (.gad c g a) (.gad c g b) :=
    fun a b hab ↦ SimpleGraph.Adj.reachable ⟨rfl, rfl, hab⟩
  fin_cases u
  · exact SimpleGraph.Reachable.refl _
  · exact hstep 1 0 (by decide)
  · exact hstep 2 0 (by decide)
  · exact hstep 3 0 (by decide)
  · exact hstep 4 0 (by decide)
  · exact hstep 5 0 (by decide)
  · exact (hstep 6 5 (by decide)).trans (hstep 5 0 (by decide))
  · exact (hstep 7 5 (by decide)).trans (hstep 5 0 (by decide))
  · exact (hstep 8 5 (by decide)).trans (hstep 5 0 (by decide))
  · exact hstep 9 0 (by decide)
  · exact (hstep 10 9 (by decide)).trans (hstep 9 0 (by decide))
  · exact (hstep 11 10 (by decide)).trans ((hstep 10 9 (by decide)).trans (hstep 9 0 (by decide)))
  · exact (hstep 12 10 (by decide)).trans ((hstep 10 9 (by decide)).trans (hstep 9 0 (by decide)))
  · exact (hstep 13 10 (by decide)).trans ((hstep 10 9 (by decide)).trans (hstep 9 0 (by decide)))
  · exact (hstep 14 10 (by decide)).trans ((hstep 10 9 (by decide)).trans (hstep 9 0 (by decide)))
  · exact (hstep 15 14 (by decide)).trans ((hstep 14 10 (by decide)).trans ((hstep 10 9 (by decide)).trans (hstep 9 0 (by decide))))
  · exact (hstep 16 14 (by decide)).trans ((hstep 14 10 (by decide)).trans ((hstep 10 9 (by decide)).trans (hstep 9 0 (by decide))))
  · exact (hstep 17 14 (by decide)).trans ((hstep 14 10 (by decide)).trans ((hstep 10 9 (by decide)).trans (hstep 9 0 (by decide))))
  · exact (hstep 18 9 (by decide)).trans (hstep 9 0 (by decide))
  · exact hstep 19 0 (by decide)
  · exact (hstep 20 19 (by decide)).trans (hstep 19 0 (by decide))
  · exact (hstep 21 19 (by decide)).trans (hstep 19 0 (by decide))
  · exact (hstep 22 19 (by decide)).trans (hstep 19 0 (by decide))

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

/-- Strict ranking function on `OuterK5.G`. -/
def rank : V → V → ℕ
  | .core c, .core c' =>
      if c' = c then 9
      else if c' = c + 1 then 1
      else 5
  | .core c, .gad c' g u =>
      if c = c' ∧ u = 0 then
        if g.val < 3 then g.val + 2 else g.val + 3
      else 0
  | .gad c _ u, .core c' =>
      if c = c' ∧ u = 0 then 8 else 0
  | .gad c g u, .gad c' g' v =>
      if c = c' ∧ g = g' then
        if u = v then
          if u = 0 then 9 else (gadPrefs u).length + 1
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

/-- Strict preference profile on `OuterK5.G` with no `4`-stable matching. -/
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
          · subst hu0; have hlen0 : (gadPrefs 0).length = 7 := rfl; omega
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
            have hne : (0 : Fin 23) ≠ v₂ := by rintro rfl; rw [gadAdj_irrefl] at hadj₂; exact Bool.false_ne_true hadj₂
            have hlt : (gadPrefs 0).idxOf v₂ < (gadPrefs 0).length :=
              idxOf_lt_length ((mem_gadPrefs_iff 0 v₂).mpr hadj₂)
            have hlen0 : (gadPrefs 0).length = 7 := rfl
            simp only [rank, and_self, ↓reduceIte, hne] at heq
            omega
        | gad c₁ g₁ v₁ =>
          cases j' with
          | core c₂ =>
            simp only [G, adj] at hij hij'
            rcases hij with ⟨rfl, rfl, hadj₁⟩; rcases hij' with ⟨rfl, rfl⟩
            have hne : (0 : Fin 23) ≠ v₁ := by rintro rfl; rw [gadAdj_irrefl] at hadj₁; exact Bool.false_ne_true hadj₁
            have hlt : (gadPrefs 0).idxOf v₁ < (gadPrefs 0).length :=
              idxOf_lt_length ((mem_gadPrefs_iff 0 v₁).mpr hadj₁)
            have hlen0 : (gadPrefs 0).length = 7 := rfl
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
        have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨.core (c + 1), by fin_cases c <;> decide, ?_⟩
          have hne : c + 1 ≠ c := by fin_cases c <;> decide
          simp [rank, hne]
        · exact ⟨.gad c 0 0, ⟨rfl, rfl⟩, by simp [rank]⟩
        · exact ⟨.gad c 1 0, ⟨rfl, rfl⟩, by simp [rank]⟩
        · exact ⟨.gad c 2 0, ⟨rfl, rfl⟩, by simp [rank]⟩
        · refine ⟨.core (c + 2), by fin_cases c <;> decide, ?_⟩
          have hne1 : c + 2 ≠ c := by fin_cases c <;> decide
          have hne2 : c + 2 ≠ c + 1 := by fin_cases c <;> decide
          simp [rank, hne1, hne2]
        · exact ⟨.gad c 3 0, ⟨rfl, rfl⟩, by simp [rank]⟩
        · exact ⟨.gad c 4 0, ⟨rfl, rfl⟩, by simp [rank]⟩
        · exact ⟨.gad c 5 0, ⟨rfl, rfl⟩, by simp [rank]⟩
      | gad c g u =>
        simp only [rank, and_self, ↓reduceIte] at hrlt
        by_cases hu0 : u = 0
        · subst hu0
          simp only [↓reduceIte] at hrlt
          by_cases hr8 : r = 8
          · subst hr8
            exact ⟨.core c, ⟨rfl, rfl⟩, by simp [rank]⟩
          · have hlt7 : r - 1 < (gadPrefs 0).length := by
              simp only [gadPrefs, List.length_cons, List.length_nil]; omega
            obtain ⟨v, hv_mem, hv_idx⟩ := exists_idxOf_eq (gadPrefs_nodup 0) hlt7
            have hadj : gadAdj 0 v = true := (mem_gadPrefs_iff 0 v).mp hv_mem
            have hne : (0 : Fin 23) ≠ v := by rintro rfl; rw [gadAdj_irrefl] at hadj; exact Bool.false_ne_true hadj
            refine ⟨.gad c g v, ⟨rfl, rfl, hadj⟩, ?_⟩
            simp only [rank, and_self, ↓reduceIte, hne, hv_idx]; omega
        · simp only [hu0, ↓reduceIte] at hrlt
          have hlt : r - 1 < (gadPrefs u).length := by omega
          obtain ⟨v, hv_mem, hv_idx⟩ := exists_idxOf_eq (gadPrefs_nodup u) hlt
          have hadj : gadAdj u v = true := (mem_gadPrefs_iff u v).mp hv_mem
          have hne : u ≠ v := by rintro rfl; rw [gadAdj_irrefl] at hadj; exact Bool.false_ne_true hadj
          refine ⟨.gad c g v, ⟨rfl, rfl, hadj⟩, ?_⟩
          simp only [rank, and_self, ↓reduceIte, hne, hv_idx]; omega)

theorem degree_le_eight (v : V) : G.degree v ≤ 8 := by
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

/-- Key gadget obstruction: in any `4`-stable matching `μ` on `OuterK5.G`, no gadget root
`gad c g 0` can be matched to `core c`. -/
private lemma not_matched_gad_root_core (μ : Matching V)
    (hstab : IsKStable G profile.rank 4 μ)
    (c : Fin 3) (g : Fin 6) : μ.val (.gad c g 0) ≠ .core c := by
  intro h0
  have hnotBlock : ∀ x y : V, G.Adj x y →
      rank x y + 4 ≤ rank x (μ.val x) → rank y x + 4 ≤ rank y (μ.val y) → False := by
    intro x y hxy hx hy
    have hne : μ.val x ≠ y := by intro h; rw [h] at hx; omega
    exact hstab.2 x y ⟨hxy, hne, hx, hy⟩
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.2
  have hnbr_nonzero : ∀ (u : Fin 23), u ≠ 0 → ∀ w : V, G.Adj (.gad c g u) w →
      ∃ v : Fin 23, w = .gad c g v ∧ gadAdj u v = true := by
    intro u hu0 w hw
    cases w with
    | core c' => simp only [G, adj] at hw; exact absurd hw.2 hu0
    | gad c' g' v =>
      simp only [G, adj] at hw
      rcases hw with ⟨rfl, rfl, hadj⟩
      exact ⟨v, rfl, hadj⟩
  -- Step 1: `μ (gad c g 5) ≠ gad c g 9` (root `0` prefers `5` at rank 3 over `core c` at rank 8).
  have h5_ne_9 : μ.val (.gad c g 5) ≠ .gad c g 9 := by
    intro h59
    apply hnotBlock (.gad c g 0) (.gad c g 5) ⟨rfl, rfl, by decide⟩
    · rw [h0]; simp only [rank, and_self, ↓reduceIte]; decide
    · rw [h59]; simp only [rank, and_self, ↓reduceIte]; decide
  -- Step 2: `μ (gad c g 19) ≠ gad c g 9` and `μ (gad c g 19) ≠ gad c g 18`
  -- (root `0` prefers `19` at rank 1 over `core c` at rank 8).
  have h19_ne_9 : μ.val (.gad c g 19) ≠ .gad c g 9 := by
    intro h199
    apply hnotBlock (.gad c g 0) (.gad c g 19) ⟨rfl, rfl, by decide⟩
    · rw [h0]; simp only [rank, and_self, ↓reduceIte]; decide
    · rw [h199]; simp only [rank, and_self, ↓reduceIte]; decide
  have h19_ne_18 : μ.val (.gad c g 19) ≠ .gad c g 18 := by
    intro h1918
    apply hnotBlock (.gad c g 0) (.gad c g 19) ⟨rfl, rfl, by decide⟩
    · rw [h0]; simp only [rank, and_self, ↓reduceIte]; decide
    · rw [h1918]; simp only [rank, and_self, ↓reduceIte]; decide
  -- Step 3: `μ (gad c g 9) = gad c g 10`.
  have h9_eq_10 : μ.val (.gad c g 9) = .gad c g 10 := by
    rcases hstab.1 (.gad c g 9) with hfix | hadj9
    · exfalso
      apply hnotBlock (.gad c g 0) (.gad c g 9) ⟨rfl, rfl, by decide⟩
      · rw [h0]; simp only [rank, and_self, ↓reduceIte]; decide
      · rw [hfix]; simp only [rank, and_self, ↓reduceIte]; decide
    · obtain ⟨v, hv_eq, hv_adj⟩ := hnbr_nonzero 9 (by decide) (μ.val (.gad c g 9)) hadj9
      have hv_mem : v ∈ gadPrefs 9 := (mem_gadPrefs_iff 9 v).mpr hv_adj
      simp only [gadPrefs, List.mem_cons, List.not_mem_nil, or_false] at hv_mem
      rcases hv_mem with rfl | rfl | rfl | rfl | rfl
      · exfalso
        have hback := hinv (.gad c g 9)
        rw [hv_eq, h0] at hback
        exact V.noConfusion hback
      · exact hv_eq
      · exfalso
        have hback := hinv (.gad c g 9)
        rw [hv_eq] at hback
        exact h19_ne_9 hback
      · exfalso
        have hback := hinv (.gad c g 9)
        rw [hv_eq] at hback
        exact h5_ne_9 hback
      · exfalso
        apply hnotBlock (.gad c g 0) (.gad c g 9) ⟨rfl, rfl, by decide⟩
        · rw [h0]; simp only [rank, and_self, ↓reduceIte]; decide
        · rw [hv_eq]; simp only [rank, and_self, ↓reduceIte]; decide
  -- Step 4: `μ (gad c g 10) = gad c g 9`, which forces `μ (gad c g 14) ≠ gad c g 18`
  -- and leaves no valid assignment for `gad c g 18`.
  have h10_eq_9 : μ.val (.gad c g 10) = .gad c g 9 := by
    have hback := hinv (.gad c g 9)
    rw [h9_eq_10] at hback
    exact hback
  have h14_ne_18 : μ.val (.gad c g 14) ≠ .gad c g 18 := by
    intro h1418
    apply hnotBlock (.gad c g 10) (.gad c g 14) ⟨rfl, rfl, by decide⟩
    · rw [h10_eq_9]; simp only [rank, and_self, ↓reduceIte]; decide
    · rw [h1418]; simp only [rank, and_self, ↓reduceIte]; decide
  rcases hstab.1 (.gad c g 18) with hfix18 | hadj18
  · apply hnotBlock (.gad c g 10) (.gad c g 18) ⟨rfl, rfl, by decide⟩
    · rw [h10_eq_9]; simp only [rank, and_self, ↓reduceIte]; decide
    · rw [hfix18]; simp only [rank, and_self, ↓reduceIte]; decide
  · obtain ⟨v, hv_eq, hv_adj⟩ := hnbr_nonzero 18 (by decide) (μ.val (.gad c g 18)) hadj18
    have hv_mem : v ∈ gadPrefs 18 := (mem_gadPrefs_iff 18 v).mpr hv_adj
    simp only [gadPrefs, List.mem_cons, List.not_mem_nil, or_false] at hv_mem
    rcases hv_mem with rfl | rfl | rfl | rfl
    · have hback := hinv (.gad c g 18)
      rw [hv_eq, h10_eq_9] at hback
      exact absurd (V.gad.inj hback).2.2 (by decide)
    · have hback := hinv (.gad c g 18)
      rw [hv_eq, h9_eq_10] at hback
      exact absurd (V.gad.inj hback).2.2 (by decide)
    · have hback := hinv (.gad c g 18)
      rw [hv_eq] at hback
      exact h14_ne_18 hback
    · have hback := hinv (.gad c g 18)
      rw [hv_eq] at hback
      exact h19_ne_18 hback

/-- `OuterK5.G` admits no `4`-stable matching under `OuterK5.profile`. -/
theorem not_graphBound_four_G : ¬ GraphBound G 4 := by
  intro hbound
  obtain ⟨μ, hstab⟩ := hbound profile
  have hnotBlock : ∀ x y : V, G.Adj x y →
      rank x y + 4 ≤ rank x (μ.val x) → rank y x + 4 ≤ rank y (μ.val y) → False := by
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

/-- `OuterK5.G` has maximum degree `≤ 8`, hence `GraphBound OuterK5.G 5`. -/
theorem graphBound_five_G : GraphBound G 5 := by
  intro p
  refine exists_isKStable_of_rank_self_le G p.rank 5 (fun i j hij ↦ p.rank_pos i j hij) (fun i ↦ ?_)
  rw [p.rank_self i]
  have hd := degree_le_eight i
  omega

/-- `graphThreshold OuterK5.G = 5`. -/
theorem graphThreshold_G : graphThreshold G = 5 := by
  have hle : graphThreshold G ≤ 5 := graphThreshold_le (by omega) graphBound_five_G
  have hgt : 4 < graphThreshold G := by
    by_contra h
    push_neg at h
    exact not_graphBound_four_G ((graphThreshold_spec G).2.of_le h)
  omega

end OuterK5

/-- **Outerplanar Stability Lower Bound (`5 ≤ max_{outerplanar} K(G) ≤ 7`).**
There exists a connected outerplanar graph (the `417`-vertex graph `OuterK5.G` with `Δ(G) ≤ 8`)
with `graphThreshold G = 5`, separating outerplanar stability thresholds from both cactus graphs
(`max K = 3`, Theorem 47) and `C_4`-free chordal graphs (`max K = 3`), and matching the upper
bound `graphThreshold_le_seven_of_isOuterplanar` (`K ≤ 7`) within `2`. -/
theorem exists_outerplanar_graphThreshold_eq_five :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsOuterplanar G ∧ (∀ v, G.degree v ≤ 8) ∧ graphThreshold G = 5 :=
  ⟨OuterK5.V, inferInstance, inferInstance, OuterK5.G, inferInstance,
    OuterK5.connected_G, OuterK5.isOuterplanar_G, OuterK5.degree_le_eight, OuterK5.graphThreshold_G⟩

end Roommates

