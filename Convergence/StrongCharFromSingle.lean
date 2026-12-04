import Convergence.Defs
import Convergence.SingleInstance
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Theorem 1 as a Short Corollary of Theorem 5 (`SingleInstance`)

This module derives the graph-level strong `k`-convergence characterization (Theorem 1)
directly from the single-instance active-jump-acyclicity characterization (Theorem 5,
`Convergence.SingleInstance`), without importing `Convergence.StrongChar` or repeating its
matching-dynamics potential proof.

* **Hard direction (`activeJumpAcyclic_of_highDeg_acyclic`)**: any cycle in `activeJumpRel`
  yields a simple active ring of length `m ≥ 3` (`exists_simple_active_ring_of_cycle`), every
  vertex of which satisfies `2 * k v ≤ G.degree v`; lifting that ring to
  `G.induce {v | 2 * k v ≤ G.degree v}` contradicts acyclicity. One line then applies
  `SingleInstance.vecStrongConverges_of_activeJumpAcyclic`.
* **Easy direction (`exists_not_activeJumpAcyclic_of_not_highDeg_acyclic`)**: any simple cycle in
  `G.induce {v | 2 * k v ≤ G.degree v}` admits a strict profile whose cycle edges form a
  directed cycle in `activeJumpRel`; one line then applies
  `SingleInstance.vecStrongConvergesFromEmpty_iff_activeJumpAcyclic`.
-/

namespace Roommates.Convergence.StrongCharFromSingle

open Roommates
open Roommates.Convergence
open Roommates.Convergence.SingleInstance

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Helper: converting between `SimpleGraph.Walk.IsCycle` and `Fin m`-indexed simple cycles -/

private def walkOfFinCycle {γ : Type*} {H : SimpleGraph γ} {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → γ)
    (hadj : ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    ∀ t, t ≤ m → H.Walk (v ⟨t % m, Nat.mod_lt _ (by omega)⟩) (v ⟨0, by omega⟩)
  | t, _ =>
    if htm : t = m then
      SimpleGraph.Walk.nil.copy (by congr 1; ext; simp [htm]) rfl
    else
      have hlt : t < m := by omega
      have hmod : t % m = t := Nat.mod_eq_of_lt hlt
      have hadj' : H.Adj (v ⟨t % m, Nat.mod_lt _ (by omega)⟩)
          (v ⟨(t + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
        simpa [hmod] using hadj ⟨t, hlt⟩
      SimpleGraph.Walk.cons hadj' (walkOfFinCycle hm v hadj (t + 1) (by omega))
termination_by t _ => m - t

private theorem walkOfFinCycle_length {γ : Type*} {H : SimpleGraph γ} {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → γ)
    (hadj : ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t ≤ m) :
    (walkOfFinCycle hm v hadj t ht).length = m - t := by
  induction hrem : m - t generalizing t with
  | zero =>
    have htm : t = m := by omega
    subst htm
    unfold walkOfFinCycle
    simp
  | succ r ih =>
    have htm : t ≠ m := by omega
    unfold walkOfFinCycle
    simp only [htm, ↓reduceDIte, SimpleGraph.Walk.length_cons]
    rw [ih (t + 1) (by omega) (by omega)]

private theorem walkOfFinCycle_support {γ : Type*} {H : SimpleGraph γ} {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → γ)
    (hadj : ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (t : ℕ) (ht : t ≤ m) :
    (walkOfFinCycle hm v hadj t ht).support =
      (List.range (m - t)).map (fun j => v ⟨(t + j) % m, Nat.mod_lt _ (by omega)⟩) ++
        [v ⟨0, by omega⟩] := by
  induction hrem : m - t generalizing t with
  | zero =>
    have htm : t = m := by omega
    subst htm
    unfold walkOfFinCycle
    simp
  | succ r ih =>
    have htm : t ≠ m := by omega
    unfold walkOfFinCycle
    simp only [htm, ↓reduceDIte, SimpleGraph.Walk.support_cons]
    rw [ih (t + 1) (by omega) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons_append]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro j _
      congr 1
      ext; dsimp; congr 1; omega

private theorem not_isAcyclic_of_fin_cycle {γ : Type*} {H : SimpleGraph γ} {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → γ) (hinj : Function.Injective v)
    (hadj : ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    ¬ H.IsAcyclic := by
  intro hacyc
  let w : H.Walk (v ⟨0, by omega⟩) (v ⟨0, by omega⟩) :=
    (show (⟨0 % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ by ext; simp) ▸
      walkOfFinCycle hm v hadj 0 (by omega)
  have hlen : w.length = m := by
    have h := walkOfFinCycle_length hm v hadj 0 (by omega)
    simpa [w] using h
  have hsup : w.support =
      (List.range m).map (fun j => v ⟨j % m, Nat.mod_lt _ (by omega)⟩) ++ [v ⟨0, by omega⟩] := by
    have h := walkOfFinCycle_support hm v hadj 0 (by omega)
    simpa [w] using h
  have htail_nodup : w.support.tail.Nodup := by
    rw [hsup]
    have hm1 : m = (m - 1) + 1 := by omega
    have hrange : List.range m = 0 :: (List.range (m - 1)).map Nat.succ := by
      conv_lhs => rw [hm1]
      exact List.range_succ_eq_map
    rw [hrange, List.map_cons, List.cons_append, List.tail_cons, List.map_map]
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · apply List.Nodup.map_on _ List.nodup_range
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have hfin := hinj hab
      have hval := congrArg Fin.val hfin
      dsimp at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [List.mem_range] at hj
      intro heq
      have hval := congrArg Fin.val (hinj heq)
      dsimp at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega
  have htrail : w.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def]
    have hedges : ∀ (t : ℕ) (ht : t ≤ m),
        (walkOfFinCycle hm v hadj t ht).edges =
          (List.range (m - t)).map (fun j =>
            s(v ⟨(t + j) % m, Nat.mod_lt _ (by omega)⟩,
              v ⟨(t + j + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
      intro t ht
      induction hrem : m - t generalizing t with
      | zero =>
        have htm : t = m := by omega
        subst htm
        unfold walkOfFinCycle
        simp
      | succ r ih =>
        have htm : t ≠ m := by omega
        unfold walkOfFinCycle
        simp only [htm, ↓reduceDIte, SimpleGraph.Walk.edges_cons]
        rw [ih (t + 1) (by omega) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        · apply List.map_congr_left
          intro j _
          have h1 : (⟨(t + 1 + j) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              ⟨(t + (j + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by ext; dsimp; congr 1; omega
          have h2 : (⟨(t + 1 + j + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              ⟨(t + (j + 1) + 1) % m, Nat.mod_lt _ (by omega)⟩ := by ext; dsimp; congr 1; omega
          simp only [Function.comp_apply, Nat.succ_eq_add_one, h1, h2]
    have hw_edges : w.edges =
        (List.range m).map (fun j =>
          s(v ⟨j % m, Nat.mod_lt _ (by omega)⟩,
            v ⟨(j + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
      have h := hedges 0 (by omega)
      simpa [w] using h
    rw [hw_edges]
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val (hinj h1); dsimp at hv
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; exact hv
    · have hv1 := congrArg Fin.val (hinj h1); dsimp at hv1
      have hv2 := congrArg Fin.val (hinj h2); dsimp at hv2
      rw [Nat.mod_eq_of_lt ha] at hv1
      rw [Nat.mod_eq_of_lt hb] at hv2
      by_cases ha1 : a + 1 = m
      · rw [ha1, Nat.mod_self] at hv2
        by_cases hb1 : b + 1 = m
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv2
        by_cases hb1 : b + 1 = m
        · rw [hb1, Nat.mod_self] at hv1; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
  have hne : w ≠ SimpleGraph.Walk.nil := by
    intro hnil; rw [hnil, SimpleGraph.Walk.length_nil] at hlen; omega
  have hcyc : w.IsCycle := ⟨⟨htrail, hne⟩, htail_nodup⟩
  exact hacyc w hcyc

/-! ### Hard direction of Theorem 1 directly from Theorem 5 (`SingleInstance`) -/

omit [DecidableEq α] in
/-- If `G.induce {v | 2 * k v ≤ G.degree v}` is acyclic, then every strict profile `p` on `G`
is `ActiveJumpAcyclic`. -/
theorem activeJumpAcyclic_of_highDeg_acyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hacyc : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) :
    ActiveJumpAcyclic G p.rank k := by
  by_contra hnot
  obtain ⟨m, hm, x, hinj, hadj, hcond⟩ := exists_simple_active_ring_of_cycle p hk hnot
  have hdeg : ∀ i : Fin m, 2 * k (x i) ≤ G.degree (x i) := by
    intro i
    have hci := hcond i
    have hpos : 1 ≤ p.rank (x i) (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) :=
      p.rank_pos (x i) (x ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (hadj i)
    omega
  refine not_isAcyclic_of_fin_cycle hm
    (H := G.induce {v : α | 2 * k v ≤ G.degree v})
    (fun i => ⟨x i, hdeg i⟩) ?_ ?_ hacyc
  · intro i j hij
    exact hinj (congrArg Subtype.val hij)
  · intro i
    exact hadj i

/-- Hard direction of Theorem 1 (vector form) as a one-line corollary of Theorem 5. -/
theorem vecStrongConverges_of_highDeg_acyclic_of_singleInstance
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hacyc : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) :
    VecStrongConverges G p.rank k :=
  vecStrongConverges_of_activeJumpAcyclic p
    (activeJumpAcyclic_of_highDeg_acyclic G p hk hacyc)

/-! ### Easy direction of Theorem 1 directly from Theorem 5 (`SingleInstance`) -/

private def placeTwo {d k : ℕ} (_ : 1 ≤ k) (hkd : k < d) {a b : Fin d} (_ : a ≠ b) :
    Equiv.Perm (Fin d) :=
  let s1 : Equiv.Perm (Fin d) := Equiv.swap a ⟨0, by omega⟩
  let s2 : Equiv.Perm (Fin d) := Equiv.swap (s1 b) ⟨k, hkd⟩
  s2 * s1

private theorem placeTwo_fst {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) {a b : Fin d} (hab : a ≠ b) :
    (placeTwo hk hkd hab a).val = 0 := by
  unfold placeTwo
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have h1 : Equiv.swap a ⟨0, by omega⟩ b ≠ ⟨0, by omega⟩ := by
    intro h
    have : Equiv.swap a ⟨0, by omega⟩ b = Equiv.swap a ⟨0, by omega⟩ a := by
      rw [h, Equiv.swap_apply_left]
    exact hab (Equiv.injective _ this).symm
  have h2 : (⟨0, by omega⟩ : Fin d) ≠ ⟨k, hkd⟩ := by
    intro h; have hv : (0 : ℕ) = k := congrArg Fin.val h; omega
  rw [Equiv.swap_apply_of_ne_of_ne h1.symm h2]

private theorem placeTwo_snd {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) {a b : Fin d} (hab : a ≠ b) :
    (placeTwo hk hkd hab b).val = k := by
  unfold placeTwo
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private theorem exists_fin_cycle_of_not_isAcyclic {γ : Type*} {H : SimpleGraph γ}
    (hnot : ¬ H.IsAcyclic) :
    ∃ (m : ℕ) (hm : 3 ≤ m) (v : Fin m → γ), Function.Injective v ∧
      ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  unfold SimpleGraph.IsAcyclic at hnot
  push_neg at hnot
  obtain ⟨u, w, hw⟩ := hnot
  refine ⟨w.length, hw.three_le_length, fun i => w.getVert i.val, ?_, ?_⟩
  · have hnodup : w.support.tail.Nodup := hw.support_nodup
    have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
    have hlen_tail : w.support.tail.length = w.length := by rw [List.length_tail, hlen]; omega
    have hget : ∀ j (hj : j < w.length),
        w.support.tail[j]'(by omega) = w.getVert (j + 1) := by
      intro j hj
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
    have hlast : w.getVert w.length = w.getVert 0 := by
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    intro a b hab
    by_contra hne
    have hpos_inj : ∀ i j : Fin w.length, 0 < i.val → 0 < j.val →
        w.getVert i.val = w.getVert j.val → i = j := by
      intro i j hi hj heq
      have h1 : w.support.tail[i.val - 1]'(by omega) = w.support.tail[j.val - 1]'(by omega) := by
        rw [hget (i.val - 1) (by omega), hget (j.val - 1) (by omega)]
        have hi' : i.val - 1 + 1 = i.val := by omega
        have hj' : j.val - 1 + 1 = j.val := by omega
        rwa [hi', hj']
      have hidx : (⟨i.val - 1, by omega⟩ : Fin w.support.tail.length) =
          ⟨j.val - 1, by omega⟩ :=
        List.nodup_iff_injective_getElem.1 hnodup h1
      exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; omega)
    have hzero_ne : ∀ i : Fin w.length, 0 < i.val → w.getVert i.val ≠ w.getVert 0 := by
      intro i hi heq
      rw [← hlast] at heq
      have h1 : w.support.tail[i.val - 1]'(by omega) =
          w.support.tail[w.length - 1]'(by omega) := by
        rw [hget (i.val - 1) (by omega), hget (w.length - 1) (by omega)]
        have hi' : i.val - 1 + 1 = i.val := by omega
        have hl' : w.length - 1 + 1 = w.length := by have := hw.three_le_length; omega
        rwa [hi', hl']
      have hidx : (⟨i.val - 1, by omega⟩ : Fin w.support.tail.length) =
          ⟨w.length - 1, by omega⟩ :=
        List.nodup_iff_injective_getElem.1 hnodup h1
      have hv := congrArg Fin.val hidx; dsimp at hv; have := i.isLt; omega
    by_cases ha0 : a.val = 0
    · exact hzero_ne b (by by_contra h; exact hne (Fin.ext (by omega)))
        (hab.symm.trans (congrArg w.getVert ha0))
    · by_cases hb0 : b.val = 0
      · exact hzero_ne a (by omega) (hab.trans (congrArg w.getVert hb0))
      · exact hne (hpos_inj a b (by omega) (by omega) hab)
  · intro i
    have hi := i.isLt
    have hadj := SimpleGraph.Walk.adj_getVert_succ w hi
    by_cases hlast : i.val + 1 = w.length
    · have hmod : (i.val + 1) % w.length = 0 := by rw [hlast, Nat.mod_self]
      have h0 : w.getVert (i.val + 1) = w.getVert 0 := by
        rw [hlast, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      simpa [hmod, h0] using hadj
    · simpa [Nat.mod_eq_of_lt (by omega : i.val + 1 < w.length)] using hadj

/-- If `G.induce {v | 2 * k v ≤ G.degree v}` has a cycle, there exists a strict profile `p` on `G`
that fails `ActiveJumpAcyclic`. -/
theorem exists_not_activeJumpAcyclic_of_not_highDeg_acyclic
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hnot : ¬ (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) :
    ∃ p : GraphProfile G, ¬ ActiveJumpAcyclic G p.rank k := by
  classical
  obtain ⟨m, hm, vc, hvc_inj, hvc_adj⟩ := exists_fin_cycle_of_not_isAcyclic hnot
  let v : Fin m → α := fun i => (vc i).1
  have hv_inj : Function.Injective v := fun i j hij => hvc_inj (Subtype.ext hij)
  have hv_deg : ∀ i : Fin m, 2 * k (v i) ≤ G.degree (v i) := fun i => (vc i).2
  let nextIdx : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin m → Fin m := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hv_adj : ∀ i : Fin m, G.Adj (v i) (v (nextIdx i)) := fun i => hvc_adj i
  have hprev_next : ∀ i : Fin m, nextIdx (prevIdx i) = i := by
    intro i; ext; dsimp [nextIdx, prevIdx]; have := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      have : m - 1 + 1 = m := by omega
      rw [this, Nat.mod_self]
    · have : (i.val + m - 1) % m = i.val - 1 := by
        have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]; have : i.val - 1 + 1 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have hnext_prev : ∀ i : Fin m, prevIdx (nextIdx i) = i := by
    intro i; ext; dsimp [nextIdx, prevIdx]; have hi := i.isLt
    by_cases h1 : i.val + 1 = m
    · rw [h1, Nat.mod_self]
      have : (0 + m - 1) % m = m - 1 := by simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      rw [this]; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)]
      have h2 : i.val + 1 + m - 1 = i.val + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hnext_ne_prev : ∀ i : Fin m, nextIdx i ≠ prevIdx i := by
    intro i h
    have hv := congrArg Fin.val h; dsimp [nextIdx, prevIdx] at hv
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0] at hv; simp at hv
      have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have hp : (i.val + m - 1) % m = i.val - 1 := by
        have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp] at hv
      by_cases hm1 : i.val + 1 = m
      · rw [hm1, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hv_adj_prev : ∀ i : Fin m, G.Adj (v i) (v (prevIdx i)) := fun i => by
    have h : G.Adj (v (prevIdx i)) (v (nextIdx (prevIdx i))) := hv_adj (prevIdx i)
    rw [hprev_next i] at h
    exact h.symm
  have hnb_equiv : ∀ x : α, Nonempty ((G.neighborFinset x) ≃ Fin (G.degree x)) := fun x =>
    Fintype.card_eq.mp (by rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, Fintype.card_fin])
  let baseEquiv : ∀ x : α, (G.neighborFinset x) ≃ Fin (G.degree x) :=
    fun x => Classical.choice (hnb_equiv x)
  let permAt : ∀ i : Fin m, (G.neighborFinset (v i)) ≃ Fin (G.degree (v i)) := fun i =>
    let e0 := baseEquiv (v i)
    let a : Fin (G.degree (v i)) :=
      e0 ⟨v (nextIdx i), (G.mem_neighborFinset (v i) _).mpr (hv_adj i)⟩
    let b : Fin (G.degree (v i)) :=
      e0 ⟨v (prevIdx i), (G.mem_neighborFinset (v i) _).mpr (hv_adj_prev i)⟩
    have hab : a ≠ b := fun h => by
      have hsub := e0.injective h
      exact hnext_ne_prev i (hv_inj (congrArg (fun z : G.neighborFinset (v i) => z.1) hsub))
    have hkd : k (v i) < G.degree (v i) := by
      have h1 := hv_deg i; have h2 := hk (v i); omega
    e0.trans (placeTwo (hk (v i)) hkd hab)
  let permOf : ∀ x : α, (G.neighborFinset x) ≃ Fin (G.degree x) := fun x =>
    if hx : ∃ i : Fin m, v i = x then
      let i := Classical.choose hx
      have hi : v i = x := Classical.choose_spec hx
      hi ▸ permAt i
    else
      baseEquiv x
  have hpermOf_v : ∀ i : Fin m, permOf (v i) = permAt i := by
    intro i
    have hex : ∃ j : Fin m, v j = v i := ⟨i, rfl⟩
    show (if hx : ∃ j : Fin m, v j = v i then (Classical.choose_spec hx) ▸ permAt (Classical.choose hx)
      else baseEquiv (v i)) = permAt i
    rw [dif_pos hex]
    have haux : ∀ (j : Fin m) (hj : v j = v i), hj ▸ permAt j = permAt i := by
      intro j hj; cases hv_inj hj; rfl
    exact haux (Classical.choose hex) (Classical.choose_spec hex)
  let rankFn : α → α → ℕ := fun x y =>
    if hxy : G.Adj x y then (permOf x ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩).val + 1
    else if x = y then G.degree x + 1
    else G.degree x + 2
  let p : GraphProfile G :=
    { rank := rankFn
      rank_pos := fun x y hxy => by
        simp only [rankFn, hxy, ↓reduceDIte]; exact Nat.succ_pos _
      rank_le := fun x y hxy => by
        simp only [rankFn, hxy, ↓reduceDIte]
        exact (permOf x ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩).isLt
      rank_self := fun x => by simp [rankFn]
      rank_inj := fun x y₁ y₂ hy₁ hy₂ heq => by
        simp only [rankFn, hy₁, hy₂, ↓reduceDIte] at heq
        have hfin : permOf x ⟨y₁, (G.mem_neighborFinset x y₁).mpr hy₁⟩ =
            permOf x ⟨y₂, (G.mem_neighborFinset x y₂).mpr hy₂⟩ :=
          Fin.ext (Nat.succ.inj heq)
        exact congrArg Subtype.val ((permOf x).injective hfin) }
  have hrank_next : ∀ i : Fin m, p.rank (v i) (v (nextIdx i)) = 1 := by
    intro i
    show rankFn (v i) (v (nextIdx i)) = 1
    simp only [rankFn, hv_adj i, ↓reduceDIte, hpermOf_v i, permAt, Equiv.trans_apply]
    rw [placeTwo_fst]
  have hrank_prev : ∀ i : Fin m, p.rank (v i) (v (prevIdx i)) = k (v i) + 1 := by
    intro i
    show rankFn (v i) (v (prevIdx i)) = k (v i) + 1
    simp only [rankFn, hv_adj_prev i, ↓reduceDIte, hpermOf_v i, permAt, Equiv.trans_apply]
    rw [placeTwo_snd]
  refine ⟨p, fun hacyc => hacyc m (by omega) (fun i => s(v i, v (nextIdx i))) ?_⟩
  intro i
  let j := nextIdx i
  have hpj : prevIdx j = i := hnext_prev i
  refine ⟨?_, ?_, v j, v i, v (nextIdx j), Sym2.eq_swap, rfl, ?_⟩
  · refine ⟨v i, v j, rfl, hv_adj i, ?_, ?_⟩
    · rw [hrank_next i]; have := hv_deg i; have := hk (v i); omega
    · rw [← hpj, hrank_prev j]; have := hv_deg j; omega
  · refine ⟨v j, v (nextIdx j), rfl, hv_adj j, ?_, ?_⟩
    · rw [hrank_next j]; have := hv_deg j; have := hk (v j); omega
    · have hp : prevIdx (nextIdx j) = j := hnext_prev j
      have h := hrank_prev (nextIdx j)
      rw [hp] at h
      rw [h]; have := hv_deg (nextIdx j); omega
  · rw [hrank_next j, ← hpj, hrank_prev j]; omega

/-! ### Theorem 1 derived from Theorem 5 (`SingleInstance`) -/

/-- **Theorem 1 (vector form), derived as a corollary of Theorem 5 (`SingleInstance`)**:
for every finite simple graph `G` and every per-agent threshold vector `k : α → ℕ` (`∀ v, 1 ≤ k v`),
every strict profile on `G` strongly vector-`k`-converges if and only if
`G.induce {v | 2 * k v ≤ G.degree v}` is acyclic. -/
theorem vecStrongConvBound_iff_highDeg_acyclic_of_singleInstance
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    (∀ p : GraphProfile G, VecStrongConverges G p.rank k) ↔
      (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic := by
  constructor
  · intro hbound
    by_contra hnot
    obtain ⟨p, hp⟩ := exists_not_activeJumpAcyclic_of_not_highDeg_acyclic G hk hnot
    exact hp ((vecStrongConverges_iff_activeJumpAcyclic p hk).mp (hbound p))
  · intro hacyc p
    exact vecStrongConverges_of_highDeg_acyclic_of_singleInstance G p hk hacyc

/-- **Theorem 1 (empty-start vector form), derived as a corollary of Theorem 5 (`SingleInstance`)**. -/
theorem vecStrongEmptyConvBound_iff_highDeg_acyclic_of_singleInstance
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    (∀ p : GraphProfile G, VecStrongConvergesFromEmpty G p.rank k) ↔
      (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic := by
  constructor
  · intro hbound
    by_contra hnot
    obtain ⟨p, hp⟩ := exists_not_activeJumpAcyclic_of_not_highDeg_acyclic G hk hnot
    exact hp ((vecStrongConvergesFromEmpty_iff_activeJumpAcyclic p hk).mp (hbound p))
  · intro hacyc p
    exact (vecStrongConverges_of_highDeg_acyclic_of_singleInstance G p hk hacyc).toFromEmpty

/-- **Theorem 1 (scalar form), derived as a corollary of Theorem 5 (`SingleInstance`)**. -/
theorem strongConvBound_iff_highDeg_acyclic_of_singleInstance
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (∀ p : GraphProfile G, StrongConverges G p.rank k) ↔
      (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic :=
  vecStrongConvBound_iff_highDeg_acyclic_of_singleInstance G (k := fun _ => k) (fun _ => hk)

end Roommates.Convergence.StrongCharFromSingle
