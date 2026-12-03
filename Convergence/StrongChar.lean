import Convergence.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Characterization of strong `k`-convergence (Theorem 1)

For every finite simple graph `G` and every integer `k ≥ 1`:
`StrongConvBound G k ↔ StrongEmptyConvBound G k ↔ (G.induce {v | 2 * k ≤ G.degree v}).IsAcyclic`.

Imports all core convergence definitions directly from `Convergence.Defs`.
-/

namespace Roommates.Convergence.StrongChar

section Core

variable {α : Type*} [DecidableEq α]

/-- A matching consisting of a single matched edge `{a, b}` (`a ≠ b`), all other agents single. -/
def singleEdgeMatching {a b : α} (_ : a ≠ b) : Matching α :=
  ⟨Equiv.swap a b, fun x => by simp [Equiv.swap_apply_def]; split_ifs <;> simp_all⟩

theorem isAcceptable_singleEdgeMatching {G : SimpleGraph α} {a b : α} (hab : G.Adj a b) :
    IsAcceptable G (singleEdgeMatching (G.ne_of_adj hab)) := by
  intro x
  by_cases hxa : x = a
  · subst hxa; right; simp [singleEdgeMatching, hab]
  by_cases hxb : x = b
  · subst hxb; right; simp [singleEdgeMatching, hab.symm]
  · left; simp [singleEdgeMatching, Equiv.swap_apply_of_ne_of_ne hxa hxb]

theorem blockingMove_emptyMatching {a b : α} (hab : a ≠ b) :
    blockingMove (emptyMatching α) hab (by simpa [emptyMatching] using hab) =
      singleEdgeMatching hab := by
  apply Subtype.ext
  ext x
  simp only [blockingMove, singleEdgeMatching, Function.Involutive.coe_toPerm, blockingMoveFun,
    emptyMatching, Equiv.refl_apply]
  by_cases hxa : x = a
  · subst hxa; simp
  by_cases hxb : x = b
  · subst hxb; simp [hab.symm]
  · simp [hxa, hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]

theorem blockingMove_singleEdgeMatching {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    blockingMove (singleEdgeMatching hab) hbc
      (by simp [singleEdgeMatching, hac]) = singleEdgeMatching hbc := by
  apply Subtype.ext
  ext x
  simp only [blockingMove, singleEdgeMatching, Function.Involutive.coe_toPerm, blockingMoveFun,
    Equiv.swap_apply_right]
  have hcb : c ≠ b := hbc.symm
  have hca : c ≠ a := hac.symm
  rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
  by_cases hxb : x = b
  · subst hxb; simp
  by_cases hxc : x = c
  · subst hxc; simp [hcb]
  by_cases hxa : x = a
  · subst hxa; simp [hab, hac, Equiv.swap_apply_of_ne_of_ne hab hac]
  · simp [hxb, hxc, hxa, Equiv.swap_apply_of_ne_of_ne hxa hxb,
      Equiv.swap_apply_of_ne_of_ne hxb hxc]

/-- No element on a periodic cycle `f : Fin m → β` (`m ≥ 1`) with `r (f (i + 1)) (f i)` can be
accessible for `r`. -/
theorem not_acc_of_cycle {β : Type*} {r : β → β → Prop} {m : ℕ} (hm : 0 < m)
    (f : Fin m → β) (hstep : ∀ i : Fin m, r (f ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) (f i)) :
    ∀ i : Fin m, ¬ Acc r (f i) := by
  suffices h : ∀ x, Acc r x → ∀ i : Fin m, x = f i → False by
    intro i hacc
    exact h (f i) hacc i rfl
  intro x hacc
  induction hacc with
  | intro y _ ih =>
    intro i hy
    subst hy
    exact ih _ (hstep i) ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ rfl

end Core

section EasyDirection

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Permutation of `Fin d` sending `a ↦ 0` and `b ↦ k` when `a ≠ b` and `1 ≤ k < d`. -/
private def placeTwo {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) {a b : Fin d} (_ : a ≠ b) :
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
    intro h
    have hv : (0 : ℕ) = k := congrArg Fin.val h
    omega
  rw [Equiv.swap_apply_of_ne_of_ne h1.symm h2]

private theorem placeTwo_snd {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) {a b : Fin d} (hab : a ≠ b) :
    (placeTwo hk hkd hab b).val = k := by
  unfold placeTwo
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Easy direction of Theorem 1 (vector form): if `G` has a simple cycle `v : Fin m → α` (`m ≥ 3`)
all of whose vertices satisfy `G.degree (v i) ≥ 2 * k (v i)` (`k x ≥ 1`), then there exists
`p : GraphProfile G` failing `VecStrongConvergesFromEmpty` (and hence `VecStrongConverges`). -/
theorem exists_not_vecStrongConvergesFromEmpty_of_highDeg_cycle
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : α → ℕ} {m : ℕ}
    (hk : ∀ x, 1 ≤ k x) (hm : 3 ≤ m)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_deg : ∀ i : Fin m, 2 * k (v i) ≤ G.degree (v i)) :
    ∃ p : GraphProfile G, ¬ VecStrongConvergesFromEmpty G p.rank k := by
  classical
  let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prv : Fin m → Fin m := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have h_nxt_prv : ∀ i : Fin m, nxt (prv i) = i := by
    intro i; apply Fin.ext; dsimp [nxt, prv]
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      have : m - 1 + 1 = m := by omega
      rw [this, Nat.mod_self]
    · have h1 : (i.val + m - 1) % m = i.val - 1 := by
        have : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : i.val - 1 + 1 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt hi]
  have h_prv_adj : ∀ i : Fin m, G.Adj (v i) (v (prv i)) := fun i => by
    have h : G.Adj (v (prv i)) (v (nxt (prv i))) := hv_adj (prv i)
    rw [h_nxt_prv i] at h
    exact h.symm
  have h_nxt_ne_prv : ∀ i : Fin m, nxt i ≠ prv i := by
    intro i heq
    have hv : (i.val + 1) % m = (i.val + m - 1) % m := congrArg Fin.val heq
    have hi := i.isLt
    have h1 : (i.val + 1) % m = if i.val + 1 < m then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : i.val + 1 = m := by omega
        rw [this, Nat.mod_self]
    have h2 : (i.val + m - 1) % m = if i.val = 0 then m - 1 else i.val - 1 := by
      split_ifs with h0
      · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      · have : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hv
    split_ifs at hv <;> omega
  -- Choose a bijection from each vertex's neighbor set to `Fin (G.degree x)`
  let nbrEquiv : ∀ x : α, {y : α // G.Adj x y} ≃ Fin (G.degree x) := fun x =>
    (Equiv.subtypeEquivRight (fun y => (SimpleGraph.mem_neighborFinset G x y).symm)).trans
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]))
  -- Permute neighbor indices at cycle vertices so `v (nxt i)` gets 0 and `v (prv i)` gets `k x`
  let permAt : ∀ x : α, Equiv.Perm (Fin (G.degree x)) := fun x =>
    if h : ∃ i : Fin m, v i = x then
      let i := Classical.choose h
      have hi : v i = x := Classical.choose_spec h
      have hkd : k x < G.degree x := by rw [← hi]; have := hv_deg i; have := hk (v i); omega
      let a : Fin (G.degree x) := nbrEquiv x ⟨v (nxt i), hi ▸ hv_adj i⟩
      let b : Fin (G.degree x) := nbrEquiv x ⟨v (prv i), hi ▸ h_prv_adj i⟩
      have hab : a ≠ b := fun heq => by
        have hsub := (nbrEquiv x).injective heq
        exact h_nxt_ne_prv i (hv_inj (congrArg Subtype.val hsub))
      placeTwo (hk x) hkd hab
    else Equiv.refl _
  let rk : α → α → ℕ := fun x y =>
    if h : G.Adj x y then (permAt x (nbrEquiv x ⟨y, h⟩)).val + 1
    else G.degree x + 1
  let hp : GraphProfile G := {
    rank := rk
    rank_pos := fun x y h => by simp [rk, h]
    rank_le := fun x y h => by
      simp only [rk, dif_pos h]
      exact (permAt x (nbrEquiv x ⟨y, h⟩)).isLt
    rank_inj := fun x y y' hy hy' heq => by
      simp only [rk, dif_pos hy, dif_pos hy'] at heq
      have hfin : permAt x (nbrEquiv x ⟨y, hy⟩) = permAt x (nbrEquiv x ⟨y', hy'⟩) :=
        Fin.ext (by omega)
      have hsub := (nbrEquiv x).injective ((permAt x).injective hfin)
      exact congrArg Subtype.val hsub
    rank_self := fun x => by simp [rk, SimpleGraph.irrefl]
  }
  have hrk_nxt : ∀ i : Fin m, hp.rank (v i) (v (nxt i)) = 1 := by
    intro i
    have hadj : G.Adj (v i) (v (nxt i)) := hv_adj i
    change (if h : G.Adj (v i) (v (nxt i)) then
      (permAt (v i) (nbrEquiv (v i) ⟨v (nxt i), h⟩)).val + 1 else G.degree (v i) + 1) = 1
    rw [dif_pos hadj]
    have hex : ∃ j : Fin m, v j = v i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := hv_inj (Classical.choose_spec hex)
    dsimp only [permAt]
    rw [dif_pos hex]
    set j := Classical.choose hex
    have hfst : (placeTwo (hk (v i)) (show k (v i) < G.degree (v i) by have := hv_deg i; have := hk (v i); omega)
      (a := nbrEquiv (v i) ⟨v (nxt j), (Classical.choose_spec hex) ▸ (hv_adj j : G.Adj (v j) (v (nxt j)))⟩)
      (b := nbrEquiv (v i) ⟨v (prv j), (Classical.choose_spec hex) ▸ h_prv_adj j⟩)
      (fun heq => h_nxt_ne_prv j (hv_inj (congrArg Subtype.val ((nbrEquiv (v i)).injective heq))))
      (nbrEquiv (v i) ⟨v (nxt j), (Classical.choose_spec hex) ▸ (hv_adj j : G.Adj (v j) (v (nxt j)))⟩)).val = 0 :=
      placeTwo_fst _ _ _
    have haeq : (⟨v (nxt i), hadj⟩ : {y // G.Adj (v i) y}) =
        ⟨v (nxt j), (Classical.choose_spec hex) ▸ (hv_adj j : G.Adj (v j) (v (nxt j)))⟩ :=
      Subtype.ext (congrArg (fun t => v (nxt t)) hch.symm)
    rw [haeq, hfst]
  have hrk_prv : ∀ i : Fin m, hp.rank (v i) (v (prv i)) = k (v i) + 1 := by
    intro i
    have hadj : G.Adj (v i) (v (prv i)) := h_prv_adj i
    change (if h : G.Adj (v i) (v (prv i)) then
      (permAt (v i) (nbrEquiv (v i) ⟨v (prv i), h⟩)).val + 1 else G.degree (v i) + 1) = k (v i) + 1
    rw [dif_pos hadj]
    have hex : ∃ j : Fin m, v j = v i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := hv_inj (Classical.choose_spec hex)
    dsimp only [permAt]
    rw [dif_pos hex]
    set j := Classical.choose hex
    have hsnd : (placeTwo (hk (v i)) (show k (v i) < G.degree (v i) by have := hv_deg i; have := hk (v i); omega)
      (a := nbrEquiv (v i) ⟨v (nxt j), (Classical.choose_spec hex) ▸ (hv_adj j : G.Adj (v j) (v (nxt j)))⟩)
      (b := nbrEquiv (v i) ⟨v (prv j), (Classical.choose_spec hex) ▸ h_prv_adj j⟩)
      (fun heq => h_nxt_ne_prv j (hv_inj (congrArg Subtype.val ((nbrEquiv (v i)).injective heq))))
      (nbrEquiv (v i) ⟨v (prv j), (Classical.choose_spec hex) ▸ h_prv_adj j⟩)).val = k (v i) :=
      placeTwo_snd _ _ _
    have hbeq : (⟨v (prv i), hadj⟩ : {y // G.Adj (v i) y}) =
        ⟨v (prv j), (Classical.choose_spec hex) ▸ h_prv_adj j⟩ :=
      Subtype.ext (congrArg (fun t => v (prv t)) hch.symm)
    rw [hbeq, hsnd]
  have h_prv_nxt : ∀ i : Fin m, prv (nxt i) = i := by
    intro i; apply Fin.ext; dsimp [nxt, prv]
    have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self]
      have hsub : 0 + m - 1 = m - 1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]; omega
    · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hadd : i.val + 1 + m - 1 = i.val + m := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  refine ⟨hp, fun hconv => ?_⟩
  let μ : Fin m → Matching α := fun i => singleEdgeMatching (G.ne_of_adj (hv_adj i))
  -- Step 0: `emptyMatching` reaches `μ ⟨0, _⟩` in one vector-`k`-blocking step via `{v 0, v 1}`
  let i0 : Fin m := ⟨0, by omega⟩
  have hstep0 : VecKBlockingStep G hp.rank k (emptyMatching α) (μ i0) := by
    refine ⟨isAcceptable_emptyMatching G, v i0, v (nxt i0), ?_, ?_⟩
    · refine ⟨hv_adj i0, by simpa [emptyMatching] using G.ne_of_adj (hv_adj i0), ?_, ?_⟩
      · have h1 := hrk_nxt i0
        have h2 : hp.rank (v i0) ((emptyMatching α).val (v i0)) = G.degree (v i0) + 1 := hp.rank_self _
        have h3 := hv_deg i0
        have h4 := hk (v i0)
        omega
      · have h1 : hp.rank (v (nxt i0)) (v i0) = k (v (nxt i0)) + 1 := by
          have := hrk_prv (nxt i0); rwa [h_prv_nxt i0] at this
        have h2 : hp.rank (v (nxt i0)) ((emptyMatching α).val (v (nxt i0))) =
            G.degree (v (nxt i0)) + 1 := hp.rank_self _
        have h3 := hv_deg (nxt i0)
        omega
    · exact (blockingMove_emptyMatching (G.ne_of_adj (hv_adj i0))).symm
  have hacc0 : Acc (fun m' m => VecKBlockingStep G hp.rank k m m') (μ i0) :=
    hconv (μ i0) (Relation.ReflTransGen.single hstep0)
  -- Cycle: `μ i → μ (nxt i)` for every `i : Fin m`
  have hcyc : ∀ i : Fin m, VecKBlockingStep G hp.rank k (μ i) (μ (nxt i)) := by
    intro i
    have h_ne02 : v i ≠ v (nxt (nxt i)) := by
      intro heq
      have hfin : i = nxt (nxt i) := hv_inj heq
      have hprv : prv i = nxt i := by
        have := congrArg prv hfin
        rwa [h_prv_nxt] at this
      exact h_nxt_ne_prv i hprv.symm
    have h_ne01 : v i ≠ v (nxt i) := G.ne_of_adj (hv_adj i)
    have h_ne12 : v (nxt i) ≠ v (nxt (nxt i)) := G.ne_of_adj (hv_adj (nxt i))
    refine ⟨isAcceptable_singleEdgeMatching (hv_adj i), v (nxt i), v (nxt (nxt i)), ?_, ?_⟩
    · refine ⟨hv_adj (nxt i), ?_, ?_, ?_⟩
      · show (singleEdgeMatching h_ne01).val (v (nxt i)) ≠ v (nxt (nxt i))
        simp [singleEdgeMatching, h_ne02]
      · have hcur : (singleEdgeMatching h_ne01).val (v (nxt i)) = v i := by
          simp [singleEdgeMatching]
        rw [hcur]
        have h1 := hrk_nxt (nxt i)
        have h2 : hp.rank (v (nxt i)) (v i) = k (v (nxt i)) + 1 := by
          have := hrk_prv (nxt i); rwa [h_prv_nxt i] at this
        omega
      · have hcur : (singleEdgeMatching h_ne01).val (v (nxt (nxt i))) = v (nxt (nxt i)) := by
          simp [singleEdgeMatching, Equiv.swap_apply_of_ne_of_ne h_ne02.symm h_ne12.symm]
        rw [hcur]
        have h1 : hp.rank (v (nxt (nxt i))) (v (nxt i)) = k (v (nxt (nxt i))) + 1 := by
          have := hrk_prv (nxt (nxt i)); rwa [h_prv_nxt (nxt i)] at this
        have h2 := hp.rank_self (v (nxt (nxt i)))
        have h3 := hv_deg (nxt (nxt i))
        omega
    · exact (blockingMove_singleEdgeMatching h_ne01 h_ne12 h_ne02).symm
  exact not_acc_of_cycle (by omega) μ hcyc i0 hacc0

/-- Scalar specialization of `exists_not_vecStrongConvergesFromEmpty_of_highDeg_cycle`. -/
theorem exists_not_strongConvergesFromEmpty_of_highDeg_cycle
    (G : SimpleGraph α) [DecidableRel G.Adj] {k m : ℕ} (hk : 1 ≤ k) (hm : 3 ≤ m)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_deg : ∀ i : Fin m, 2 * k ≤ G.degree (v i)) :
    ∃ p : GraphProfile G, ¬ StrongConvergesFromEmpty G p.rank k :=
  exists_not_vecStrongConvergesFromEmpty_of_highDeg_cycle G (k := fun _ => k)
    (fun _ => hk) hm v hv_inj hv_adj hv_deg

end EasyDirection

section HardDirection

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On a finite type, a relation with no finite cycle is well-founded. -/
theorem wellFounded_of_no_cycle {β : Type*} [Fintype β] {r : β → β → Prop}
    (hno : ∀ (m : ℕ) (hm : 0 < m) (c : Fin m → β),
      (∀ i : Fin m, r (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) (c i)) → False) :
    WellFounded r := by
  classical
  refine WellFounded.intro fun x0 => ?_
  by_contra hnot
  have hstep : ∀ y, ¬ Acc r y → ∃ z, r z y ∧ ¬ Acc r z := by
    intro y hy
    by_contra hall
    push_neg at hall
    exact hy (Acc.intro y hall)
  let stepFn : {y : β // ¬ Acc r y} → {y : β // ¬ Acc r y} := fun prev =>
    ⟨Classical.choose (hstep prev.1 prev.2), (Classical.choose_spec (hstep prev.1 prev.2)).2⟩
  let chain : ℕ → {y : β // ¬ Acc r y} := fun n => Nat.iterate stepFn n ⟨x0, hnot⟩
  have hchain : ∀ n, r (chain (n + 1)).1 (chain n).1 := fun n => by
    have hspec := Classical.choose_spec (hstep (chain n).1 (chain n).2)
    simpa [chain, Function.iterate_succ_apply', stepFn] using hspec.1
  obtain ⟨a', b', hab', heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card β + 1) => (chain i.val).1)
    (by simp)
  let a := a'.val
  let b := b'.val
  have hab : a ≠ b := fun h => hab' (Fin.ext h)
  have hlt : a < b ∨ b < a := Nat.lt_or_gt_of_ne hab
  rcases hlt with h | h
  · let m := b - a
    have hm : 0 < m := by omega
    refine hno m hm (fun i => (chain (a + i.val)).1) fun i => ?_
    have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · have hmod : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      have hr := hchain (a + i.val)
      have h2 : (chain (a + i.val + 1)).1 = (chain a).1 := by
        have : a + i.val + 1 = b := by omega
        rw [this, ← heq]
      simpa [hmod, h2] using hr
    · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hr := hchain (a + i.val)
      simpa [hmod, Nat.add_assoc] using hr
  · let m := a - b
    have hm : 0 < m := by omega
    refine hno m hm (fun i => (chain (b + i.val)).1) fun i => ?_
    have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · have hmod : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      have hr := hchain (b + i.val)
      have h2 : (chain (b + i.val + 1)).1 = (chain b).1 := by
        have : b + i.val + 1 = a := by omega
        rw [this, heq]
      simpa [hmod, h2] using hr
    · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hr := hchain (b + i.val)
      simpa [hmod, Nat.add_assoc] using hr

/-- Auxiliary walk along a cyclic sequence `v : Fin m → γ` from `v (m - 1 - d)` to `v 0`. -/
private def cycleTailWalk {γ : Type*} {H : SimpleGraph γ} {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → γ)
    (hv_adj : ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    (d : ℕ) → (hd : d < m) → H.Walk (v ⟨m - 1 - d, by omega⟩) (v ⟨0, by omega⟩)
  | 0, _ =>
    have hadj : H.Adj (v ⟨m - 1 - 0, by omega⟩) (v ⟨0, by omega⟩) := by
      have h := hv_adj ⟨m - 1, by omega⟩
      have hmod : (m - 1 + 1) % m = 0 := by
        have : m - 1 + 1 = m := by omega
        rw [this, Nat.mod_self]
      simpa [hmod] using h
    SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
  | d + 1, hd =>
    have hadj : H.Adj (v ⟨m - 1 - (d + 1), by omega⟩) (v ⟨m - 1 - d, by omega⟩) := by
      have h := hv_adj ⟨m - 1 - (d + 1), by omega⟩
      have hmod : (m - 1 - (d + 1) + 1) % m = m - 1 - d := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simpa [hmod] using h
    SimpleGraph.Walk.cons hadj (cycleTailWalk hm v hv_adj d (by omega))

private theorem cycleTailWalk_support {γ : Type*} {H : SimpleGraph γ} {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → γ)
    (hv_adj : ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    ∀ (d : ℕ) (hd : d < m),
      (cycleTailWalk hm v hv_adj d hd).support =
        (List.ofFn (fun j : Fin (d + 1) => v ⟨m - 1 - d + j.val, by omega⟩)) ++
          [v ⟨0, by omega⟩]
  | 0, _ => by simp [cycleTailWalk, List.ofFn_succ]
  | d + 1, hd => by
    have ih := cycleTailWalk_support hm v hv_adj d (by omega)
    simp only [cycleTailWalk, SimpleGraph.Walk.support_cons, ih]
    symm
    rw [List.ofFn_succ, List.cons_append]
    refine congrArg₂ List.cons ?_ ?_
    · rfl
    · refine congrArg (· ++ _) (congrArg List.ofFn ?_)
      funext j
      congr 1; apply Fin.ext; dsimp; omega

private theorem cycleTailWalk_edges_not_mem {γ : Type*} {H : SimpleGraph γ} {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → γ) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    ∀ (d : ℕ) (hd : d + 1 < m),
      s(v ⟨0, by omega⟩, v ⟨1, by omega⟩) ∉ (cycleTailWalk hm v hv_adj d (by omega)).edges
  | 0, _ => by
    simp only [cycleTailWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_singleton, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · have hf := congrArg Fin.val (hv_inj h1); dsimp at hf; omega
    · have hf := congrArg Fin.val (hv_inj h2); dsimp at hf; omega
  | d + 1, hd => by
    simp only [cycleTailWalk, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, cycleTailWalk_edges_not_mem hm v hv_inj hv_adj d (by omega)⟩
    rw [Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · have hf := congrArg Fin.val (hv_inj h1); dsimp at hf; omega
    · have hf := congrArg Fin.val (hv_inj h1); dsimp at hf; omega

/-- An injective cyclic map `v : Fin m → γ` (`m ≥ 3`) with adjacent consecutive vertices
witnesses `¬ H.IsAcyclic`. -/
theorem not_isAcyclic_of_fin_cycle {γ : Type*} {H : SimpleGraph γ} {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → γ) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    ¬ H.IsAcyclic := by
  let p0 : H.Walk (v ⟨m - 1 - (m - 2), by omega⟩) (v ⟨0, by omega⟩) :=
    cycleTailWalk hm v hv_adj (m - 2) (by omega)
  have h1eq : (⟨m - 1 - (m - 2), by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  let p : H.Walk (v ⟨1, by omega⟩) (v ⟨0, by omega⟩) := p0.copy (congrArg v h1eq) rfl
  have hp_path : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [p, SimpleGraph.Walk.support_copy]
    rw [cycleTailWalk_support hm v hv_adj (m - 2) (by omega), List.nodup_append]
    refine ⟨(List.nodup_ofFn).2 ?_, List.nodup_singleton _, ?_⟩
    · intro j1 j2 heq
      have hf := congrArg Fin.val (hv_inj heq); dsimp at hf
      exact Fin.ext (by omega)
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      intro heq
      have hf := congrArg Fin.val (hv_inj heq); dsimp at hf
      omega
  have hp_not_edge : s(v ⟨0, by omega⟩, v ⟨1, by omega⟩) ∉ p.edges := by
    simp only [p, SimpleGraph.Walk.edges_copy]
    exact cycleTailWalk_edges_not_mem hm v hv_inj hv_adj (m - 2) (by omega)
  have hadj01 : H.Adj (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) := by
    have h := hv_adj ⟨0, by omega⟩
    have hmod : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h
  let w : H.Walk (v ⟨0, by omega⟩) (v ⟨0, by omega⟩) := SimpleGraph.Walk.cons hadj01 p
  intro hacyc
  exact hacyc w ((SimpleGraph.Walk.cons_isCycle_iff p hadj01).2 ⟨hp_path, hp_not_edge⟩)


/-- High-degree edge-preference relation (vector form): `e₁ ≺_hi e₂` when `e₁` and `e₂` share a
vertex `x` with `G.degree x ≥ 2 * k x` that strictly prefers the other endpoint of `e₂` over `e₁`. -/
def HiEdgeRel (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (k : α → ℕ)
    (e₁ e₂ : Sym2 α) : Prop :=
  ∃ x y₁ y₂ : α, 2 * k x ≤ G.degree x ∧ G.Adj x y₁ ∧ G.Adj x y₂ ∧
    e₁ = s(x, y₁) ∧ e₂ = s(x, y₂) ∧ p.rank x y₂ < p.rank x y₁

omit [DecidableEq α] in
/-- If `{v | 2 * k v ≤ G.degree v}` induces an acyclic subgraph, then `HiEdgeRel G p k` is
well-founded on `Sym2 α`. -/
theorem wf_hiEdgeRel (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (k : α → ℕ)
    (hacyc : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) :
    WellFounded (HiEdgeRel G p k) := by
  classical
  let HasCyc : ℕ → Prop := fun m =>
    ∃ hm : 0 < m, ∃ c : Fin m → Sym2 α,
      ∀ i : Fin m, HiEdgeRel G p k (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)
  refine wellFounded_of_no_cycle fun m0 hm0 c0 hc0 => ?_
  have hex : ∃ m, HasCyc m := by
    refine ⟨m0, hm0, fun i => c0 ⟨m0 - 1 - i.val, by omega⟩, fun i => ?_⟩
    have hi := i.isLt
    by_cases hlast : i.val + 1 = m0
    · have hmod : (i.val + 1) % m0 = 0 := by rw [hlast, Nat.mod_self]
      have h0 := hc0 ⟨m0 - 1, by omega⟩
      have hmod0 : (m0 - 1 + 1) % m0 = 0 := by
        have : m0 - 1 + 1 = m0 := by omega
        rw [this, Nat.mod_self]
      have heq1 : (⟨m0 - 1 - i.val, by omega⟩ : Fin m0) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have heq2 : (⟨m0 - 1 - (i.val + 1) % m0, by omega⟩ : Fin m0) = ⟨m0 - 1, by omega⟩ := by
        apply Fin.ext; dsimp; rw [hmod]; omega
      dsimp only
      rw [heq1, heq2]
      simpa [hmod0] using h0
    · have hmod : (i.val + 1) % m0 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hstep := hc0 ⟨m0 - 1 - (i.val + 1), by omega⟩
      have hmod1 : (m0 - 1 - (i.val + 1) + 1) % m0 = m0 - 1 - i.val := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have heq2 : (⟨m0 - 1 - (i.val + 1) % m0, by omega⟩ : Fin m0) =
          ⟨m0 - 1 - (i.val + 1), by omega⟩ := by
        apply Fin.ext; dsimp; rw [hmod]
      dsimp only
      rw [heq2]
      simpa [hmod1] using hstep
  let m := Nat.find hex
  have hm_spec : HasCyc m := Nat.find_spec hex
  have hm_min : ∀ m', m' < m → ¬ HasCyc m' := fun m' hlt => Nat.find_min hex hlt
  rcases hm_spec with ⟨hm_pos, c, hc⟩
  let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  let x : Fin m → α := fun i => Classical.choose (hc i)
  let u : Fin m → α := fun i => Classical.choose (Classical.choose_spec (hc i))
  let w : Fin m → α := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hc i)))
  have hspec : ∀ i : Fin m, 2 * k (x i) ≤ G.degree (x i) ∧ G.Adj (x i) (u i) ∧ G.Adj (x i) (w i) ∧
      c i = s(x i, u i) ∧ c (nxt i) = s(x i, w i) ∧ p.rank (x i) (w i) < p.rank (x i) (u i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc i)))
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with hm1 | hm2
    · let i0 : Fin m := ⟨0, hm_pos⟩
      have hnxt0 : nxt i0 = i0 := by apply Fin.ext; dsimp [nxt, i0]; rw [hm1]
      have hs0 := hspec i0
      have heq : s(x i0, u i0) = s(x i0, w i0) := by
        rw [← hs0.2.2.2.1, ← hs0.2.2.2.2.1, hnxt0]
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, huw⟩ | ⟨hxu, _⟩
      · rw [huw] at hs0; omega
      · exact G.ne_of_adj hs0.2.2.1 hxu
    · let i0 : Fin m := ⟨0, hm_pos⟩
      let i1 : Fin m := ⟨1, by omega⟩
      have hnxt0 : nxt i0 = i1 := by apply Fin.ext; dsimp [nxt, i0, i1]; rw [hm2]
      have hnxt1 : nxt i1 = i0 := by apply Fin.ext; dsimp [nxt, i0, i1]; rw [hm2]
      have hs0 := hspec i0
      have hs1 := hspec i1
      have heq1 : s(x i0, w i0) = s(x i1, u i1) := by
        rw [← hs0.2.2.2.2.1, hnxt0, ← hs1.2.2.2.1]
      have heq0 : s(x i1, w i1) = s(x i0, u i0) := by
        rw [← hs1.2.2.2.2.1, hnxt1, ← hs0.2.2.2.1]
      rw [Sym2.eq_iff] at heq1 heq0
      rcases heq1 with ⟨hx, hwu⟩ | ⟨hxu1, hwx1⟩
      · rcases heq0 with ⟨_, hwu0⟩ | ⟨hx1u0, _⟩
        · have h1 : p.rank (x i0) (w i0) < p.rank (x i0) (u i0) := hs0.2.2.2.2.2
          have h2 : p.rank (x i1) (w i1) < p.rank (x i1) (u i1) := hs1.2.2.2.2.2
          rw [← hx, hwu0, ← hwu] at h2
          omega
        · rw [← hx] at hx1u0
          exact G.ne_of_adj hs0.2.1 hx1u0
      · rcases heq0 with ⟨hx1x0, _⟩ | ⟨hx1u0, _⟩
        · rw [← hx1x0] at hxu1
          exact G.ne_of_adj hs1.2.1 hxu1
        · rw [← hwx1] at hx1u0
          rw [← hx1u0] at hs0
          omega
  have hcut : ∀ a b : Fin m, a.val < b.val → x a ≠ x b := by
    intro a b hab hxeq
    have hsa := hspec a
    have hsb := hspec b
    by_cases hcmp : p.rank (x a) (w b) < p.rank (x a) (u a)
    · have hshort : HiEdgeRel G p k (c a) (c (nxt b)) :=
        ⟨x a, u a, w b, hsa.1, hsa.2.1, hxeq ▸ hsb.2.2.1,
          hsa.2.2.2.1, hxeq ▸ hsb.2.2.2.2.1, hcmp⟩
      let m' := m - (b.val - a.val)
      have hm'_pos : 0 < m' := by have := b.isLt; omega
      have hm'_lt : m' < m := by omega
      refine hm_min m' hm'_lt ⟨hm'_pos,
        fun j => if hja : j.val ≤ a.val then c ⟨j.val, by omega⟩
                 else c ⟨j.val + (b.val - a.val), by have := j.isLt; omega⟩, ?_⟩
      intro j
      have hj := j.isLt
      have hb := b.isLt
      by_cases hja : j.val < a.val
      · have hle1 : j.val ≤ a.val := by omega
        have hmod : (j.val + 1) % m' = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hle2 : j.val + 1 ≤ a.val := by omega
        simp only [dif_pos hle1, hmod, dif_pos hle2]
        have hstep := hc ⟨j.val, by omega⟩
        have hmodm : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hmodm] using hstep
      by_cases hjeq : j.val = a.val
      · have hle1 : j.val ≤ a.val := by omega
        simp only [dif_pos hle1]
        have hca : c ⟨j.val, by omega⟩ = c a := congrArg c (Fin.ext hjeq)
        rw [hca]
        by_cases hblast : b.val + 1 = m
        · have hmod : (j.val + 1) % m' = 0 := by
            have : j.val + 1 = m' := by omega
            rw [this, Nat.mod_self]
          have hle2 : (j.val + 1) % m' ≤ a.val := by omega
          simp only [dif_pos hle2]
          have hcnxt : c (nxt b) = c ⟨(j.val + 1) % m', by omega⟩ := by
            apply congrArg c; apply Fin.ext; dsimp [nxt]
            rw [hblast, Nat.mod_self, hmod]
          rwa [← hcnxt]
        · have hmod : (j.val + 1) % m' = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hnot2 : ¬ (j.val + 1) % m' ≤ a.val := by omega
          simp only [dif_neg hnot2]
          have hcnxt : c (nxt b) = c ⟨(j.val + 1) % m' + (b.val - a.val), by omega⟩ := by
            apply congrArg c; apply Fin.ext; dsimp [nxt]
            rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
          rwa [← hcnxt]
      · have hnot1 : ¬ j.val ≤ a.val := by omega
        simp only [dif_neg hnot1]
        by_cases hjlast : j.val + 1 = m'
        · have hmod : (j.val + 1) % m' = 0 := by rw [hjlast, Nat.mod_self]
          have hle2 : (j.val + 1) % m' ≤ a.val := by omega
          simp only [dif_pos hle2]
          have hstep := hc ⟨m - 1, by omega⟩
          have hmodm : (m - 1 + 1) % m = 0 := by
            have : m - 1 + 1 = m := by omega
            rw [this, Nat.mod_self]
          have heq1 : (⟨j.val + (b.val - a.val), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          have heq2 : (⟨(j.val + 1) % m', by omega⟩ : Fin m) = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [heq1, heq2]
          simpa [hmodm] using hstep
        · have hmod : (j.val + 1) % m' = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hnot2 : ¬ (j.val + 1) % m' ≤ a.val := by omega
          simp only [dif_neg hnot2]
          have hstep := hc ⟨j.val + (b.val - a.val), by omega⟩
          have hmodm : (j.val + (b.val - a.val) + 1) % m =
              (j.val + 1) % m' + (b.val - a.val) := by
            rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
          simpa [hmodm] using hstep
    · have hcmp' : p.rank (x b) (w a) < p.rank (x b) (u b) := by
        have h1 := hsa.2.2.2.2.2
        have h2 := hsb.2.2.2.2.2
        rw [← hxeq] at h2 ⊢
        omega
      have hshort : HiEdgeRel G p k (c b) (c (nxt a)) :=
        ⟨x b, u b, w a, hsb.1, hsb.2.1, hxeq.symm ▸ hsa.2.2.1,
          hsb.2.2.2.1, hxeq.symm ▸ hsa.2.2.2.2.1, hcmp'⟩
      let m' := b.val - a.val
      have hm'_pos : 0 < m' := by omega
      have hm'_lt : m' < m := by have := b.isLt; omega
      refine hm_min m' hm'_lt ⟨hm'_pos,
        fun j => c ⟨a.val + 1 + j.val, by have := j.isLt; have := b.isLt; omega⟩, ?_⟩
      intro j
      have hj := j.isLt
      have hb := b.isLt
      by_cases hjlast : j.val + 1 = m'
      · have hmod : (j.val + 1) % m' = 0 := by rw [hjlast, Nat.mod_self]
        have heq1 : (⟨a.val + 1 + j.val, by omega⟩ : Fin m) = b := by
          apply Fin.ext; dsimp; omega
        have heq2 : (⟨a.val + 1 + (j.val + 1) % m', by omega⟩ : Fin m) = nxt a := by
          apply Fin.ext; dsimp [nxt]; rw [hmod, Nat.mod_eq_of_lt (by omega)]
        dsimp only
        rw [heq1, heq2]
        exact hshort
      · have hmod : (j.val + 1) % m' = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hc ⟨a.val + 1 + j.val, by omega⟩
        have hmodm : (a.val + 1 + j.val + 1) % m = a.val + 1 + (j.val + 1) % m' := by
          rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
        simpa [hmodm] using hstep
  have hx_inj : Function.Injective x := by
    intro a b heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hcut a b h heq
    · exact hcut b a h heq.symm
  let v : Fin m → {z : α // 2 * k z ≤ G.degree z} := fun i => ⟨x i, (hspec i).1⟩
  have hv_inj : Function.Injective v := fun a b h => hx_inj (congrArg Subtype.val h)
  have hv_adj : ∀ i : Fin m,
      (G.induce {z : α | 2 * k z ≤ G.degree z}).Adj (v i)
        (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    show G.Adj (x i) (x (nxt i))
    have hs1 := hspec i
    have hs2 := hspec (nxt i)
    have heq : s(x i, w i) = s(x (nxt i), u (nxt i)) := by
      rw [← hs1.2.2.2.2.1, ← hs2.2.2.2.1]
    have hne : x i ≠ x (nxt i) := by
      intro h
      have hfin := congrArg Fin.val (hx_inj h)
      dsimp [nxt] at hfin
      have hi := i.isLt
      by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self] at hfin; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hfin; omega
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hx, _⟩ | ⟨_, hwx⟩
    · exact absurd hx hne
    · rw [← hwx]; exact hs1.2.2.1
  exact not_isAcyclic_of_fin_cycle hm_ge3 v hv_inj hv_adj hacyc

/-- An edge `{u, v}` is active for `(G, p, k)` (vector form) if both endpoints can gain at least
their own threshold (`k u`, `k v`) by moving from being single to matching each other. -/
def IsActiveEdge (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (k : α → ℕ)
    (e : Sym2 α) : Prop :=
  ∃ u v : α, G.Adj u v ∧ e = s(u, v) ∧
    p.rank u v + k u ≤ G.degree u + 1 ∧ p.rank v u + k v ≤ G.degree v + 1

/-- Recursive edge weight defined on the well-founded relation `HiEdgeRel G p k`:
`0` for non-active edges, and `1 + max_{e₁ ≺_u e} W(e₁) + max_{e₂ ≺_v e} W(e₂)` for active edges. -/
noncomputable def edgeWeight (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : α → ℕ) (hacyc : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) : Sym2 α → ℕ :=
  WellFounded.fix (wf_hiEdgeRel G p k hacyc) fun e rec =>
    open Classical in
    if h : IsActiveEdge G p k e then
      let u := Classical.choose h
      let v := Classical.choose (Classical.choose_spec h)
      let maxSide : α → ℕ := fun x =>
        (Finset.univ : Finset (Sym2 α)).sup fun e' =>
          if hrel : HiEdgeRel G p k e' e ∧ x ∈ e' then rec e' hrel.1 else 0
      1 + maxSide u + maxSide v
    else 0

theorem edgeWeight_nonactive (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : α → ℕ) (hacyc : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) {e : Sym2 α}
    (hnot : ¬ IsActiveEdge G p k e) : edgeWeight G p k hacyc e = 0 := by
  unfold edgeWeight
  rw [WellFounded.fix_eq]
  simp [hnot]

/-- Key recursion inequality for `edgeWeight`: for an active edge `e = s(u, v)`, `edgeWeight e`
strictly dominates `w₁ + w₂` for any pair of `HiEdgeRel`-predecessors (one containing `u`, one
containing `v`), with non-active edges contributing `0`. -/
theorem edgeWeight_step_gt (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : α → ℕ) (hacyc : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) {u v : α}
    (hact : IsActiveEdge G p k s(u, v))
    {w1 w2 : ℕ}
    (hw1 : w1 = 0 ∨ ∃ e1, HiEdgeRel G p k e1 s(u, v) ∧ u ∈ e1 ∧ w1 = edgeWeight G p k hacyc e1)
    (hw2 : w2 = 0 ∨ ∃ e2, HiEdgeRel G p k e2 s(u, v) ∧ v ∈ e2 ∧ w2 = edgeWeight G p k hacyc e2) :
    w1 + w2 < edgeWeight G p k hacyc s(u, v) := by
  classical
  have hfix : edgeWeight G p k hacyc s(u, v) =
      (let a := Classical.choose hact
       let b := Classical.choose (Classical.choose_spec hact)
       let maxSide : α → ℕ := fun x =>
         (Finset.univ : Finset (Sym2 α)).sup fun e' =>
           if hrel : HiEdgeRel G p k e' s(u, v) ∧ x ∈ e' then edgeWeight G p k hacyc e' else 0
       1 + maxSide a + maxSide b) := by
    conv_lhs => unfold edgeWeight; rw [WellFounded.fix_eq]
    simp only [dif_pos hact]
    rfl
  rw [hfix]
  dsimp only
  set a := Classical.choose hact
  set b := Classical.choose (Classical.choose_spec hact)
  have hab : s(u, v) = s(a, b) := (Classical.choose_spec (Classical.choose_spec hact)).2.1
  let maxSide : α → ℕ := fun x =>
    (Finset.univ : Finset (Sym2 α)).sup fun e' =>
      if hrel : HiEdgeRel G p k e' s(u, v) ∧ x ∈ e' then edgeWeight G p k hacyc e' else 0
  have hle_side : ∀ (x : α) (w : ℕ),
      (w = 0 ∨ ∃ e', HiEdgeRel G p k e' s(u, v) ∧ x ∈ e' ∧ w = edgeWeight G p k hacyc e') →
      w ≤ maxSide x := by
    intro x w hw
    rcases hw with rfl | ⟨e', hrel, hx, rfl⟩
    · exact Nat.zero_le _
    · have hmem : e' ∈ (Finset.univ : Finset (Sym2 α)) := Finset.mem_univ e'
      have hsup := Finset.le_sup (f := fun e' =>
        if hrel : HiEdgeRel G p k e' s(u, v) ∧ x ∈ e' then edgeWeight G p k hacyc e' else 0) hmem
      simpa [dif_pos (And.intro hrel hx)] using hsup
  have hw1_le : w1 ≤ maxSide u := hle_side u w1 hw1
  have hw2_le : w2 ≤ maxSide v := hle_side v w2 hw2
  change w1 + w2 < 1 + maxSide a + maxSide b
  rw [Sym2.eq_iff] at hab
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hw1_le; rw [h2] at hw2_le; omega
  · rw [h1] at hw1_le; rw [h2] at hw2_le; omega

/-- Twice the matching potential: sum over all agents of the weight of their matched edge
(or `0` if single). -/
noncomputable def potential2 (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : α → ℕ) (hacyc : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) (μ : Matching α) : ℕ :=
  ∑ x : α, if μ.val x = x then 0 else edgeWeight G p k hacyc s(x, μ.val x)

/-- Every vector-`k`-blocking step strictly increases `potential2`. -/
theorem potential2_lt_of_step (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) (hacyc : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic)
    {μ μ' : Matching α} (hstep : VecKBlockingStep G p.rank k μ μ') :
    potential2 G p k hacyc μ < potential2 G p k hacyc μ' := by
  classical
  rcases hstep with ⟨hacc, i, j, hb, rfl⟩
  rcases hb with ⟨hadj, hneq, hri, hrj⟩
  have hij : i ≠ j := G.ne_of_adj hadj
  let μ1 := blockingMove μ hij hneq
  let f : Matching α → α → ℕ := fun m x =>
    if m.val x = x then 0 else edgeWeight G p k hacyc s(x, m.val x)
  have hrank_le_self : ∀ x, p.rank x (μ.val x) ≤ G.degree x + 1 := fun x => by
    rcases hacc x with hfix | hadjx
    · rw [hfix, p.rank_self]
    · have := p.rank_le x (μ.val x) hadjx; omega
  have hact_ij : IsActiveEdge G p k s(i, j) :=
    ⟨i, j, hadj, rfl, le_trans hri (hrank_le_self i), le_trans hrj (hrank_le_self j)⟩
  have hold_side : ∀ (x y : α), G.Adj x y → p.rank x y + k x ≤ p.rank x (μ.val x) →
      f μ x = 0 ∨ ∃ e1, HiEdgeRel G p k e1 s(x, y) ∧ x ∈ e1 ∧ f μ x = edgeWeight G p k hacyc e1 := by
    intro x y hxy hrx
    by_cases hfix : μ.val x = x
    · left; simp [f, hfix]
    · by_cases hact1 : IsActiveEdge G p k s(x, μ.val x)
      · right
        refine ⟨s(x, μ.val x), ?_, Sym2.mem_mk_left x _, by simp [f, hfix]⟩
        have hadj_x : G.Adj x (μ.val x) := (hacc x).resolve_left hfix
        -- Extract `rank x (μ x) + k x ≤ degree x + 1` from `hact1`
        rcases hact1 with ⟨a, b, _, hsab, hra, hrb⟩
        have hrx_act : p.rank x (μ.val x) + k x ≤ G.degree x + 1 := by
          rw [Sym2.eq_iff] at hsab
          rcases hsab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h2, h1]; exact hra
          · rw [h2, h1]; exact hrb
        have hpos_xy : 1 ≤ p.rank x y := p.rank_pos x y hxy
        have hkx : 1 ≤ k x := hk x
        exact ⟨x, μ.val x, y, by omega, hadj_x, hxy, rfl, rfl, by omega⟩
      · left
        simp only [f, if_neg hfix]
        exact edgeWeight_nonactive G p k hacyc hact1
  have hside_i := hold_side i j hadj hri
  have hside_j : f μ j = 0 ∨
      ∃ e2, HiEdgeRel G p k e2 s(i, j) ∧ j ∈ e2 ∧ f μ j = edgeWeight G p k hacyc e2 := by
    rcases hold_side j i hadj.symm hrj with h0 | ⟨e2, hrel, hmem, heq⟩
    · exact Or.inl h0
    · right; refine ⟨e2, ?_, hmem, heq⟩; rwa [Sym2.eq_swap]
  have hlt_w : f μ i + f μ j < edgeWeight G p k hacyc s(i, j) :=
    edgeWeight_step_gt G p k hacyc hact_ij hside_i hside_j
  -- Compare `∑ x, f μ x` and `∑ x, f μ1 x` by splitting off the affected set `S = {i, j, μ i, μ j}`
  let S : Finset α := {i, j, μ.val i, μ.val j}
  have hout : ∀ x ∈ Finset.univ \ S, f μ x = f μ1 x := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hns := hx.2
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hns
    have hμ1x : μ1.val x = μ.val x := by
      simp [μ1, blockingMove, blockingMoveFun, hns.1, hns.2.1, hns.2.2.1, hns.2.2.2]
    simp [f, hμ1x]
  have hsum_split : ∀ m : Matching α,
      potential2 G p k hacyc m = (∑ x ∈ S, f m x) + (∑ x ∈ Finset.univ \ S, f m x) := fun m => by
    change ∑ x : α, f m x = _
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hrest : ∑ x ∈ Finset.univ \ S, f μ x = ∑ x ∈ Finset.univ \ S, f μ1 x :=
    Finset.sum_congr rfl hout
  rw [hsum_split μ, hsum_split μ1, hrest]
  suffices hS : ∑ x ∈ S, f μ x < ∑ x ∈ S, f μ1 x by omega
  have hinv := μ.2
  have hne_mimj : μ.val i ≠ μ.val j := fun h => hij (μ.val.injective h)
  have hf_new_i : f μ1 i = edgeWeight G p k hacyc s(i, j) := by
    simp [f, μ1, hij.symm]
  have hf_new_j : f μ1 j = edgeWeight G p k hacyc s(i, j) := by
    simp [f, μ1, hij, Sym2.eq_swap]
  have hf_new_rest : ∀ x ∈ S, x ≠ i → x ≠ j → f μ1 x = 0 := by
    intro x hx hxi hxj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    have hor : x = μ.val i ∨ x = μ.val j := by tauto
    have hfix : μ1.val x = x := by
      simp [μ1, blockingMove, blockingMoveFun, hxi, hxj, hor]
    simp [f, hfix]
  have hsum_new : ∑ x ∈ S, f μ1 x = 2 * edgeWeight G p k hacyc s(i, j) := by
    have hij_sub : ({i, j} : Finset α) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [S]
    rw [← Finset.sum_sdiff hij_sub]
    have hzero : ∑ x ∈ S \ {i, j}, f μ1 x = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have h1 := (Finset.mem_sdiff.1 hx).1
        have h2 := (Finset.mem_sdiff.1 hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
        exact hf_new_rest x h1 h2.1 h2.2
    rw [hzero, zero_add, Finset.sum_pair hij, hf_new_i, hf_new_j]
    omega
  have hsum_old : ∑ x ∈ S, f μ x ≤ 2 * (f μ i + f μ j) := by
    have hmi_eq : f μ (μ.val i) = f μ i := by
      by_cases h : μ.val i = i
      · simp [h]
      · have hne : μ.val (μ.val i) ≠ μ.val i := by rw [hinv]; exact Ne.symm h
        simp only [f, if_neg h, if_neg hne]
        rw [hinv i, Sym2.eq_swap]
    have hmj_eq : f μ (μ.val j) = f μ j := by
      by_cases h : μ.val j = j
      · simp [h]
      · have hne : μ.val (μ.val j) ≠ μ.val j := by rw [hinv]; exact Ne.symm h
        simp only [f, if_neg h, if_neg hne]
        rw [hinv j, Sym2.eq_swap]
    have hsum_ins : ∀ (a : α) (T : Finset α),
        ∑ x ∈ insert a T, f μ x ≤ f μ a + ∑ x ∈ T, f μ x := fun a T => by
      by_cases ha : a ∈ T
      · rw [Finset.insert_eq_of_mem ha]; omega
      · rw [Finset.sum_insert ha]
    calc ∑ x ∈ S, f μ x
        ≤ f μ i + ∑ x ∈ ({j, μ.val i, μ.val j} : Finset α), f μ x := hsum_ins _ _
      _ ≤ f μ i + (f μ j + ∑ x ∈ ({μ.val i, μ.val j} : Finset α), f μ x) :=
          Nat.add_le_add_left (hsum_ins _ _) _
      _ ≤ f μ i + (f μ j + (f μ (μ.val i) + f μ (μ.val j))) := by
          gcongr
          rw [Finset.sum_pair hne_mimj]
      _ = 2 * (f μ i + f μ j) := by rw [hmi_eq, hmj_eq]; omega
  omega

/-- Hard direction of Theorem 1 (vector form): if `G[{v | 2 * k v ≤ G.degree v}]` is acyclic
(`k v ≥ 1`), then every strict profile `p` on `G` satisfies `VecStrongConverges G p.rank k`. -/
theorem vecStrongConverges_of_highDeg_acyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hacyc : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) :
    VecStrongConverges G p.rank k := by
  classical
  let B : ℕ := Fintype.card α * (Finset.univ : Finset (Sym2 α)).sup (edgeWeight G p k hacyc)
  have hbound : ∀ μ : Matching α, potential2 G p k hacyc μ ≤ B := fun μ => by
    unfold potential2 B
    calc ∑ x : α, (if μ.val x = x then 0 else edgeWeight G p k hacyc s(x, μ.val x))
        ≤ ∑ _x : α, (Finset.univ : Finset (Sym2 α)).sup (edgeWeight G p k hacyc) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · exact Nat.zero_le _
          · exact Finset.le_sup (Finset.mem_univ _)
      _ = Fintype.card α * (Finset.univ : Finset (Sym2 α)).sup (edgeWeight G p k hacyc) := by
          simp
  refine Subrelation.wf (r := InvImage (· < ·) (fun μ => B - potential2 G p k hacyc μ)) ?_
    (InvImage.wf _ wellFounded_lt)
  intro μ' μ hstep
  show B - potential2 G p k hacyc μ' < B - potential2 G p k hacyc μ
  have hlt := potential2_lt_of_step G p hk hacyc hstep
  have hb' := hbound μ'
  omega

/-- Scalar specialization of `vecStrongConverges_of_highDeg_acyclic`. -/
theorem strongConverges_of_highDeg_acyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hacyc : (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic) :
    StrongConverges G p.rank k :=
  vecStrongConverges_of_highDeg_acyclic G p (k := fun _ => k) (fun _ => hk) hacyc

end HardDirection

section MainCharacterization

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Extract a simple `Fin m`-indexed cycle (`m ≥ 3`) from `¬ H.IsAcyclic`. -/
theorem exists_fin_cycle_of_not_isAcyclic {γ : Type*} {H : SimpleGraph γ}
    (hnot : ¬ H.IsAcyclic) :
    ∃ (m : ℕ) (hm : 3 ≤ m) (v : Fin m → γ), Function.Injective v ∧
      ∀ i : Fin m, H.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  unfold SimpleGraph.IsAcyclic at hnot
  push_neg at hnot
  obtain ⟨u, w, hw⟩ := hnot
  refine ⟨w.length, hw.three_le_length, fun i => w.getVert i.val, ?_, ?_⟩
  · -- Injectivity of `i ↦ w.getVert i.val` on `Fin w.length` from `hw.support_nodup`
    have hnodup : w.support.tail.Nodup := hw.support_nodup
    have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
    have hlen_tail : w.support.tail.length = w.length := by
      rw [List.length_tail, hlen]; omega
    have hget : ∀ k (hk : k < w.length),
        w.support.tail[k]'(by omega) = w.getVert (k + 1) := by
      intro k hk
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
      have hv := congrArg Fin.val hidx; dsimp at hv
      have := i.isLt
      omega
    by_cases ha0 : a.val = 0
    · have hb0 : 0 < b.val := by
        by_contra h; exact hne (Fin.ext (by omega))
      exact hzero_ne b hb0 (hab.symm.trans (congrArg w.getVert ha0))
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
    · have hmod : (i.val + 1) % w.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using hadj

/-- **Theorem 1 (Per-Agent Vector Characterization of Strong `k`-Convergence):**
For every finite simple graph `G` and every per-agent threshold vector `k : α → ℕ` (`k v ≥ 1`),
every strict profile on `G` strongly `k`-converges if and only if the vertices satisfying
`G.degree v ≥ 2 * k v` span an acyclic induced subgraph. -/
theorem vecStrongConvBound_iff_highDeg_acyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    (∀ p : GraphProfile G, VecStrongConverges G p.rank k) ↔
      (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic := by
  constructor
  · intro hbound
    by_contra hnot
    obtain ⟨m, hm, v, hv_inj, hv_adj⟩ := exists_fin_cycle_of_not_isAcyclic hnot
    obtain ⟨p, hp⟩ := exists_not_vecStrongConvergesFromEmpty_of_highDeg_cycle G hk hm
      (fun i => (v i).1)
      (fun a b h => hv_inj (Subtype.ext h))
      (fun i => hv_adj i)
      (fun i => (v i).2)
    exact hp (hbound p).toFromEmpty
  · intro hacyc p
    exact vecStrongConverges_of_highDeg_acyclic G p hk hacyc

/-- **Theorem 1b (Per-Agent Vector From-Empty Equivalence):**
For every finite simple graph `G` and every per-agent threshold vector `k : α → ℕ` (`k v ≥ 1`),
universal strong `k`-convergence from `emptyMatching` holds iff `G[{v | 2 * k v ≤ G.degree v}]`
is acyclic. -/
theorem vecStrongEmptyConvBound_iff_highDeg_acyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    (∀ p : GraphProfile G, VecStrongConvergesFromEmpty G p.rank k) ↔
      (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic := by
  constructor
  · intro hbound
    by_contra hnot
    obtain ⟨m, hm, v, hv_inj, hv_adj⟩ := exists_fin_cycle_of_not_isAcyclic hnot
    obtain ⟨p, hp⟩ := exists_not_vecStrongConvergesFromEmpty_of_highDeg_cycle G hk hm
      (fun i => (v i).1)
      (fun a b h => hv_inj (Subtype.ext h))
      (fun i => hv_adj i)
      (fun i => (v i).2)
    exact hp (hbound p)
  · intro hacyc p
    exact (vecStrongConverges_of_highDeg_acyclic G p hk hacyc).toFromEmpty

theorem vecStrongConvBound_iff_vecStrongEmptyConvBound (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    (∀ p : GraphProfile G, VecStrongConverges G p.rank k) ↔
      (∀ p : GraphProfile G, VecStrongConvergesFromEmpty G p.rank k) :=
  (vecStrongConvBound_iff_highDeg_acyclic G hk).trans
    (vecStrongEmptyConvBound_iff_highDeg_acyclic G hk).symm

/-- **Theorem 1 (Scalar Universal Characterization of Strong `k`-Convergence):**
For every finite simple graph `G` and every `k ≥ 1`, every strict profile on `G` strongly
`k`-converges if and only if the vertices of degree `≥ 2 * k` span an acyclic subgraph. -/
theorem strongConvBound_iff_highDeg_acyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ p : GraphProfile G, StrongConverges G p.rank k) ↔
      (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic :=
  vecStrongConvBound_iff_highDeg_acyclic G (k := fun _ => k) (fun _ => hk)

/-- **Theorem 1b (Scalar From-Empty Equivalence):**
For every finite simple graph `G` and every `k ≥ 1`, universal strong `k`-convergence from
`emptyMatching` is equivalent to universal strong `k`-convergence from all initial matchings
(and both hold iff `G[{v | 2 * k ≤ G.degree v}]` is acyclic). -/
theorem strongEmptyConvBound_iff_highDeg_acyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ p : GraphProfile G, StrongConvergesFromEmpty G p.rank k) ↔
      (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic :=
  vecStrongEmptyConvBound_iff_highDeg_acyclic G (k := fun _ => k) (fun _ => hk)

theorem strongConvBound_iff_strongEmptyConvBound (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ p : GraphProfile G, StrongConverges G p.rank k) ↔
      (∀ p : GraphProfile G, StrongConvergesFromEmpty G p.rank k) :=
  (strongConvBound_iff_highDeg_acyclic G hk).trans
    (strongEmptyConvBound_iff_highDeg_acyclic G hk).symm

/-- **Corollary 1 (Acyclicity Characterization for `k = 1`):**
Every profile on `G` strongly `1`-converges if and only if `G` is acyclic. -/
theorem strongConvBound_one_iff_isAcyclic (G : SimpleGraph α) [DecidableRel G.Adj] :
    (∀ p : GraphProfile G, StrongConverges G p.rank 1) ↔ G.IsAcyclic := by
  rw [strongConvBound_iff_highDeg_acyclic G le_rfl]
  constructor
  · intro hacyc
    by_contra hnot
    obtain ⟨m, hm, v, hv_inj, hv_adj⟩ := exists_fin_cycle_of_not_isAcyclic hnot
    have hdeg2 : ∀ i : Fin m, 2 * 1 ≤ G.degree (v i) := fun i => by
      let nxt : Fin m → Fin m := fun j => ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let prv : Fin m → Fin m := fun j => ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hn_adj : G.Adj (v i) (v (nxt i)) := hv_adj i
      have hp_adj : G.Adj (v i) (v (prv i)) := by
        have h := hv_adj (prv i)
        have hnp : nxt (prv i) = i := by
          apply Fin.ext; dsimp [nxt, prv]; have hi := i.isLt
          by_cases h0 : i.val = 0
          · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
            have : m - 1 + 1 = m := by omega
            rw [this, Nat.mod_self]
          · have : (i.val + m - 1) % m = i.val - 1 := by
              have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this]; have h2 : i.val - 1 + 1 = i.val := by omega
            rw [h2, Nat.mod_eq_of_lt hi]
        have h' : G.Adj (v (prv i)) (v (nxt (prv i))) := h
        rw [hnp] at h'; exact h'.symm
      have hne : v (nxt i) ≠ v (prv i) := by
        intro heq
        have hv := congrArg Fin.val (hv_inj heq); dsimp [nxt, prv] at hv
        have hi := i.isLt
        have h1 : (i.val + 1) % m = if i.val + 1 < m then i.val + 1 else 0 := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have : i.val + 1 = m := by omega
            rw [this, Nat.mod_self]
        have h2 : (i.val + m - 1) % m = if i.val = 0 then m - 1 else i.val - 1 := by
          split_ifs with h0
          · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
          · have : i.val + m - 1 = (i.val - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hv; split_ifs at hv <;> omega
      have hsub : ({v (nxt i), v (prv i)} : Finset α) ⊆ G.neighborFinset (v i) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hn_adj
        · exact hp_adj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hcard
      omega
    exact not_isAcyclic_of_fin_cycle hm (fun i => ⟨v i, hdeg2 i⟩)
      (fun a b h => hv_inj (congrArg Subtype.val h)) (fun i => hv_adj i) hacyc
  · intro hacyc
    by_contra hnot
    obtain ⟨m, hm, v, hv_inj, hv_adj⟩ := exists_fin_cycle_of_not_isAcyclic hnot
    exact not_isAcyclic_of_fin_cycle hm (fun i => (v i).1)
      (fun a b h => hv_inj (Subtype.ext h)) (fun i => hv_adj i) hacyc

/-- **Corollary 2 (Strong Convergence Threshold Definitions & Exact Complete-Graph / Degree
Thresholds):** `C_strong(G) = C_{strong,∅}(G)` for every finite graph `G`. -/
def StrongConvBound (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ p : GraphProfile G, StrongConverges G p.rank k

def StrongEmptyConvBound (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ p : GraphProfile G, StrongConvergesFromEmpty G p.rank k

theorem exists_strongConvBound (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ k : ℕ, 0 < k ∧ StrongConvBound G k := by
  refine ⟨Fintype.card α + 1, Nat.zero_lt_succ _, ?_⟩
  rw [show StrongConvBound G (Fintype.card α + 1) ↔
      (G.induce {v : α | 2 * (Fintype.card α + 1) ≤ G.degree v}).IsAcyclic from
    strongConvBound_iff_highDeg_acyclic G (by omega)]
  intro u _ _
  have hdeg := G.degree_lt_card_verts u.1
  have hu : 2 * (Fintype.card α + 1) ≤ G.degree u.1 := u.2
  omega

theorem exists_strongEmptyConvBound (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ k : ℕ, 0 < k ∧ StrongEmptyConvBound G k := by
  obtain ⟨k, hk, hb⟩ := exists_strongConvBound G
  exact ⟨k, hk, fun p => (hb p).toFromEmpty⟩

open scoped Classical in
noncomputable def strongConvergenceThreshold (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Nat.find (exists_strongConvBound G)

open scoped Classical in
noncomputable def strongEmptyConvergenceThreshold (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Nat.find (exists_strongEmptyConvBound G)

theorem strongEmptyConvergenceThreshold_eq_strongConvergenceThreshold
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    strongEmptyConvergenceThreshold G = strongConvergenceThreshold G := by
  classical
  unfold strongEmptyConvergenceThreshold strongConvergenceThreshold
  refine Nat.find_congr' ?_
  intro k
  constructor
  · rintro ⟨hk, h⟩; exact ⟨hk, (strongConvBound_iff_strongEmptyConvBound G hk).2 h⟩
  · rintro ⟨hk, h⟩; exact ⟨hk, (strongConvBound_iff_strongEmptyConvBound G hk).1 h⟩

theorem strongConvergenceThreshold_eq_one_iff_isAcyclic (G : SimpleGraph α) [DecidableRel G.Adj] :
    strongConvergenceThreshold G = 1 ↔ G.IsAcyclic := by
  classical
  constructor
  · intro h
    have hspec : 0 < strongConvergenceThreshold G ∧
        StrongConvBound G (strongConvergenceThreshold G) :=
      Nat.find_spec (exists_strongConvBound G)
    rw [h] at hspec
    exact (strongConvBound_one_iff_isAcyclic G).1 hspec.2
  · intro hacyc
    have hle : strongConvergenceThreshold G ≤ 1 :=
      Nat.find_min' (exists_strongConvBound G) ⟨Nat.zero_lt_one,
        (strongConvBound_one_iff_isAcyclic G).2 hacyc⟩
    have hpos : 0 < strongConvergenceThreshold G :=
      (Nat.find_spec (exists_strongConvBound G)).1
    omega

/-- **Exact strong convergence threshold of complete graphs (`K_N`, `N ≥ 1`):**
`strongConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2` (`= ⌈N / 2⌉`).
(For `N ≥ 5` this matches Fanelli–Moscardelli Theorems 1–2; for `N = 1..4` it completes all `N ≥ 1`.) -/
theorem strongConvergenceThreshold_top {N : ℕ} (hN : 1 ≤ N) :
    strongConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2 := by
  classical
  have hdeg : ∀ v : Fin N, (⊤ : SimpleGraph (Fin N)).degree v = N - 1 := fun v => by simp
  apply le_antisymm
  · refine Nat.find_min' (exists_strongConvBound _) ⟨by omega, ?_⟩
    rw [show StrongConvBound (⊤ : SimpleGraph (Fin N)) ((N + 1) / 2) ↔ _ from
      strongConvBound_iff_highDeg_acyclic _ (by omega)]
    intro u _ _
    have hu : 2 * ((N + 1) / 2) ≤ (⊤ : SimpleGraph (Fin N)).degree u.1 := u.2
    rw [hdeg u.1] at hu
    omega
  · by_contra hlt
    have hspec : 0 < strongConvergenceThreshold (⊤ : SimpleGraph (Fin N)) ∧
        StrongConvBound (⊤ : SimpleGraph (Fin N))
          (strongConvergenceThreshold (⊤ : SimpleGraph (Fin N))) :=
      Nat.find_spec (exists_strongConvBound (⊤ : SimpleGraph (Fin N)))
    set k := strongConvergenceThreshold (⊤ : SimpleGraph (Fin N))
    have hk_pos : 1 ≤ k := hspec.1
    have hN_ge3 : 3 ≤ N := by omega
    have hacyc := (strongConvBound_iff_highDeg_acyclic (⊤ : SimpleGraph (Fin N)) hk_pos).1 hspec.2
    have h2k : 2 * k ≤ N - 1 := by omega
    let v : Fin 3 → {x : Fin N // 2 * k ≤ (⊤ : SimpleGraph (Fin N)).degree x} :=
      fun i => ⟨⟨i.val, by omega⟩, by rw [hdeg]; exact h2k⟩
    have hv_inj : Function.Injective v := fun a b h => by
      have hv1 : (v a).1.val = (v b).1.val := congrArg (fun z => z.1.val) h
      exact Fin.ext hv1
    have hv_adj : ∀ i : Fin 3,
        ((⊤ : SimpleGraph (Fin N)).induce {x : Fin N | 2 * k ≤ (⊤ : SimpleGraph (Fin N)).degree x}).Adj
          (v i) (v ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      show (⟨i.val, by omega⟩ : Fin N) ≠ ⟨(i.val + 1) % 3, by omega⟩
      intro heq
      have := congrArg Fin.val heq; dsimp at this
      fin_cases i <;> omega
    exact not_isAcyclic_of_fin_cycle (by omega) v hv_inj hv_adj hacyc

end MainCharacterization
end Roommates.Convergence.StrongChar
