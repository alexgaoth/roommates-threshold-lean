import Convergence.TargetUpperDecomp
import Convergence.TargetUpperMoves

/-!
# Matched-vertex tree execution bound for target 1-stable reachability

## What is known
- `Convergence.TargetUpper` (`Roommates.Convergence.TargetUpper.kReachable_three_halves_minus_four_of_submatching_kStable`):
  upper bound `2 * h' + 8 ≤ 3 * Fintype.card α` for `4 ≤ Fintype.card α`, proved via component
  trees from `Convergence.TargetUpperDecomp` and local move sequences from
  `Convergence.TargetUpperMoves`.

## What is in Lean
- `matchedVerts`: the finset of vertices matched in a given matching `μ₁`.
- `compEntry1`, `compEntry2`: the entry pair of a component of `Convergence.TargetUpperDecomp`.
- `proc_root_matched`: executes a single valid root component tree `T` in `h` moves touching
  only `T.verts`, with `h + 4 ≤ 3 * T.totalLen`, and `h + 5 ≤ 3 * T.totalLen` whenever
  `3 ≤ T.totalLen ≤ 5`.
- Internal tree-execution helpers (`1,148` of `1,306` nonblank lines) are copied and adapted
  from `Convergence/TargetUpper.lean` lines 78 to 1236, because those tree lemmas are `private`
  there and `proc_subtree` needed two extra `≤ 5` conjuncts (`3 ≤ T.totalLen ≤ 5 → h + 5 ≤ 3 * T.totalLen`
  and `T.totalLen ≤ 5 → T.IsNbB → h + 6 ≤ 3 * T.totalLen`).

## What is not in Lean
- Arbitrary starting matchings that are not submatchings of a `1`-stable matching, lower bounds
  for complete preference lists, weak preferences (ties), and thresholds `k ≥ 2` (not in Lean).

## Limits
- Applies to finite simple graphs with strict acceptable preference lists (`GraphProfile G`,
  which includes complete preference lists as the case `G = ⊤`) and `1`-blocking dynamics
  (`k = 1`), from a submatching `μ₀` of a `1`-stable matching `μ₁` to a reachable `1`-stable
  matching `μ`.
-/

namespace Roommates.Convergence.TargetExactAll

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target
open Roommates.Convergence.TargetUpper

/-- The finset of vertices matched (not fixed) in a matching `μ₁`. -/
def matchedVerts {α : Type*} [Fintype α] [DecidableEq α] (μ₁ : Matching α) : Finset α :=
  Finset.univ.filter (fun x => μ₁.val x ≠ x)

end Roommates.Convergence.TargetExactAll

namespace Roommates.Convergence.TargetUpper

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

section TreeExecution

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α}

private def Comp.entry1 : Comp p μ₁ μ → α
  | .static x _ _ => x
  | .cycle C => C.m ⟨0, by have := C.hL; omega⟩

private def Comp.entry2 : Comp p μ₁ μ → α
  | .static x _ _ => μ₁.val x
  | .cycle C => C.w ⟨0, by have := C.hL; omega⟩

omit [DecidableEq α] in
private theorem Comp.mu1_entry1 (c : Comp p μ₁ μ) : μ₁.val c.entry1 = c.entry2 := by
  cases c <;> rfl

omit [DecidableEq α] in
private theorem Comp.mu1_entry2 (c : Comp p μ₁ μ) : μ₁.val c.entry2 = c.entry1 := by
  cases c with
  | static x _ _ => exact μ₁.2 x
  | cycle C => exact C.mu1_w _

private theorem Comp.entry1_mem (c : Comp p μ₁ μ) : c.entry1 ∈ c.verts := by
  cases c with
  | static x _ _ => simp [Comp.entry1, Comp.verts]
  | cycle C => exact C.m_mem_verts _

private theorem Comp.entry2_mem (c : Comp p μ₁ μ) : c.entry2 ∈ c.verts := by
  cases c with
  | static x _ _ => simp [Comp.entry2, Comp.verts]
  | cycle C => exact C.w_mem_verts _

omit [DecidableEq α] in
private theorem Comp.isEntry_iff (c : Comp p μ₁ μ) (v : α) :
    CompTree.IsEntry c v ↔ v = c.entry1 ∨ v = c.entry2 := by
  cases c <;> rfl

private theorem Comp.isEntry_mem {c : Comp p μ₁ μ} {v : α} (hv : CompTree.IsEntry c v) :
    v ∈ c.verts ∧ μ₁.val v ∈ c.verts := by
  rcases (c.isEntry_iff v).mp hv with rfl | rfl
  · exact ⟨c.entry1_mem, c.mu1_entry1 ▸ c.entry2_mem⟩
  · exact ⟨c.entry2_mem, c.mu1_entry2 ▸ c.entry1_mem⟩

omit [DecidableEq α] in
private theorem Comp.entry_single_of_pair {c : Comp p μ₁ μ} {M : Matching α} {v : α}
    (hv : CompTree.IsEntry c v) (h1 : M.val v = v) (h2 : M.val (μ₁.val v) = μ₁.val v) :
    M.val c.entry1 = c.entry1 ∧ M.val c.entry2 = c.entry2 := by
  rcases (c.isEntry_iff v).mp hv with rfl | rfl
  · exact ⟨h1, c.mu1_entry1 ▸ h2⟩
  · exact ⟨c.mu1_entry2 ▸ h2, h1⟩

private theorem Comp.mu1_ne_self_of_mem {c : Comp p μ₁ μ}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {x : α} (hx : x ∈ c.verts) : μ₁.val x ≠ x := by
  cases c with
  | static y hy _ =>
    simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hy
    · rw [μ₁.2 y]; exact hy.symm
  | cycle C =>
    rcases (C.mem_verts_iff x).mp hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (matched_of_wSet p hstab₁ hstab (C.hm_W i)).1
    · exact (matched_of_bSet p hstab₁ hstab (C.hw_B hstab₁ hstab i)).1

/-- Non-branching Type-B node: a cycle `C` with a single child attached at `C.w (L - 1)` by a
Type-II edge. -/
private def CompTree.IsNbB : CompTree p μ₁ μ → Prop
  | .node (.cycle C) [(u, v, _)] =>
    u = C.w ⟨C.L - 1, by have := C.hL; omega⟩ ∧
    p.rank u v < p.rank u (C.m ⟨0, by have := C.hL; omega⟩)
  | _ => False

private theorem CompTree.root_verts_sub (T : CompTree p μ₁ μ) : T.root.verts ⊆ T.verts := by
  cases T with | node c cs => exact Finset.subset_union_left

private theorem CompTree.verts_sub_vertsList {u v : α} {t : CompTree p μ₁ μ}
    {cs : List (α × α × CompTree p μ₁ μ)} (h : (u, v, t) ∈ cs) :
    t.verts ⊆ CompTree.verts.vertsList cs := by
  induction cs with
  | nil => cases h
  | cons a rest ih =>
    rcases a with ⟨u', v', t'⟩
    rcases List.mem_cons.mp h with heq | hmem
    · rcases Prod.mk.inj heq with ⟨_, h2⟩
      rcases Prod.mk.inj h2 with ⟨_, rfl⟩
      exact Finset.subset_union_left
    · exact (ih hmem).trans Finset.subset_union_right

private theorem CompTree.validList_mem {c : Comp p μ₁ μ}
    {cs : List (α × α × CompTree p μ₁ μ)} (hvl : CompTree.Valid.ValidList c cs)
    {u v : α} {t : CompTree p μ₁ μ} (hmem : (u, v, t) ∈ cs) :
    u ∈ c.verts ∧ CompTree.IsEntry t.root v ∧ G.Adj u v ∧
    p.rank v u < p.rank v (μ₁.val v) ∧ t.Valid := by
  induction cs with
  | nil => cases hmem
  | cons a rest ih =>
    rcases a with ⟨u', v', t'⟩
    simp only [CompTree.Valid.ValidList] at hvl
    rcases hvl with ⟨hu', hv', hadj', hr', hvt', _, hvr⟩
    rcases List.mem_cons.mp hmem with heq | hr
    · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨hu', hv', hadj', hr', hvt'⟩
    · exact ih hvr hr

private theorem CompTree.validList_disj_of_ne {c : Comp p μ₁ μ}
    {cs : List (α × α × CompTree p μ₁ μ)} (hvl : CompTree.Valid.ValidList c cs)
    {a b : α × α × CompTree p μ₁ μ} (ha : a ∈ cs) (hb : b ∈ cs) (hne : a.2.1 ≠ b.2.1) :
    Disjoint a.2.2.verts b.2.2.verts := by
  induction cs with
  | nil => cases ha
  | cons x rest ih =>
    rcases x with ⟨u, v, t⟩
    simp only [CompTree.Valid.ValidList] at hvl
    rcases hvl with ⟨_, _, _, _, _, hdt, hvr⟩
    rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
    · exact False.elim (hne rfl)
    · exact Finset.disjoint_of_subset_right (CompTree.verts_sub_vertsList hbr) hdt
    · exact (Finset.disjoint_of_subset_right (CompTree.verts_sub_vertsList har) hdt).symm
    · exact ih hvr har hbr

private theorem CompTree.validList_targets_nodup {c : Comp p μ₁ μ}
    {cs : List (α × α × CompTree p μ₁ μ)} (hvl : CompTree.Valid.ValidList c cs) :
    (cs.map (fun e => e.2.1)).Nodup := by
  induction cs with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨u, v, t⟩
    simp only [CompTree.Valid.ValidList] at hvl
    rcases hvl with ⟨_, hv, _, _, _, hdt, hvr⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hvr⟩
    rcases List.mem_map.mp hmem with ⟨⟨u', v', t'⟩, hmem', heq⟩
    dsimp only at heq; subst heq
    exact Finset.disjoint_left.mp hdt (t.root_verts_sub (Comp.isEntry_mem hv).1)
      (CompTree.verts_sub_vertsList hmem' (t'.root_verts_sub (Comp.isEntry_mem (CompTree.validList_mem hvr hmem').2.1).1))

private theorem CompTree.validList_mem_unique {c : Comp p μ₁ μ}
    {cs : List (α × α × CompTree p μ₁ μ)} (hvl : CompTree.Valid.ValidList c cs)
    {u₁ u₂ v : α} {t₁ t₂ : CompTree p μ₁ μ}
    (h1 : (u₁, v, t₁) ∈ cs) (h2 : (u₂, v, t₂) ∈ cs) : u₁ = u₂ ∧ t₁ = t₂ := by
  induction cs with
  | nil => cases h1
  | cons a rest ih =>
    rcases a with ⟨u, v', t⟩
    simp only [CompTree.Valid.ValidList] at hvl
    rcases hvl with ⟨_, hv', _, _, _, hdt, hvr⟩
    rcases List.mem_cons.mp h1 with h1' | h1r <;> rcases List.mem_cons.mp h2 with h2' | h2r
    · rcases Prod.mk.inj h1' with ⟨rfl, h1''⟩; rcases Prod.mk.inj h1'' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2' with ⟨rfl, h2''⟩; rcases Prod.mk.inj h2'' with ⟨_, rfl⟩
      exact ⟨rfl, rfl⟩
    · rcases Prod.mk.inj h1' with ⟨rfl, h1''⟩; rcases Prod.mk.inj h1'' with ⟨rfl, rfl⟩
      exfalso
      exact Finset.disjoint_left.mp hdt (t₁.root_verts_sub (Comp.isEntry_mem hv').1)
        (CompTree.verts_sub_vertsList h2r (t₂.root_verts_sub (Comp.isEntry_mem (CompTree.validList_mem hvr h2r).2.1).1))
    · rcases Prod.mk.inj h2' with ⟨rfl, h2''⟩; rcases Prod.mk.inj h2'' with ⟨rfl, rfl⟩
      exfalso
      exact Finset.disjoint_left.mp hdt (t₂.root_verts_sub (Comp.isEntry_mem hv').1)
        (CompTree.verts_sub_vertsList h1r (t₁.root_verts_sub (Comp.isEntry_mem (CompTree.validList_mem hvr h1r).2.1).1))
    · exact ih hvr h1r h2r

private theorem CompTree.validList_pair_disj {c : Comp p μ₁ μ}
    {cs : List (α × α × CompTree p μ₁ μ)} (hvl : CompTree.Valid.ValidList c cs)
    {u₁ v₁ u₂ v₂ : α} {t₁ t₂ : CompTree p μ₁ μ}
    (h1 : (u₁, v₁, t₁) ∈ cs) (h2 : (u₂, v₂, t₂) ∈ cs) (hne : v₁ ≠ v₂) :
    v₁ ≠ μ₁.val v₂ := by
  have hd := CompTree.validList_disj_of_ne hvl h1 h2 hne
  intro heq
  exact Finset.disjoint_left.mp hd
    (t₁.root_verts_sub (Comp.isEntry_mem (CompTree.validList_mem hvl h1).2.1).1)
    (heq ▸ t₂.root_verts_sub (Comp.isEntry_mem (CompTree.validList_mem hvl h2).2.1).2)

private def targetsOf (u : α) (cs : List (α × α × CompTree p μ₁ μ)) : Finset α :=
  ((cs.filter (fun e => decide (e.1 = u))).map (fun e => e.2.1)).toFinset

private theorem mem_targetsOf {u v : α} {cs : List (α × α × CompTree p μ₁ μ)} :
    v ∈ targetsOf u cs ↔ ∃ t, (u, v, t) ∈ cs := by
  simp only [targetsOf, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u', v', t⟩, ⟨hmem, rfl⟩, rfl⟩; exact ⟨t, hmem⟩
  · rintro ⟨t, hmem⟩; exact ⟨(u, v, t), ⟨hmem, rfl⟩, rfl⟩

/-- A Type-II edge `(u, v)` into a valid `CompTree` forces the child root to be a cycle `C'`
with `v = C'.m 0` and `p.rank (C'.m 0) (C'.w (L' - 1)) < p.rank (C'.m 0) u`. -/
private theorem typeII_target_cycle
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {c : Comp p μ₁ μ} {u v : α} {T' : CompTree p μ₁ μ}
    (hdisj : Disjoint c.verts T'.verts)
    (hu : u ∈ c.verts) (hv_ent : CompTree.IsEntry T'.root v) (hadj : G.Adj u v)
    (hvu : p.rank v u < p.rank v (μ₁.val v)) (huv_mu : p.rank u v < p.rank u (μ.val u)) :
    ∃ C' : CycleData p μ₁ μ, T'.root = .cycle C' ∧
      v = C'.m ⟨0, by have := C'.hL; omega⟩ ∧
      p.rank (C'.m ⟨0, by have := C'.hL; omega⟩) (C'.w ⟨C'.L - 1, by have := C'.hL; omega⟩) <
        p.rank (C'.m ⟨0, by have := C'.hL; omega⟩) u := by
  have hdisj' : Disjoint c.verts T'.root.verts :=
    Finset.disjoint_of_subset_right T'.root_verts_sub hdisj
  have ⟨_, htypeII⟩ := CompTree.edge_props hstab₁ hstab hdisj' hu (Comp.isEntry_mem hv_ent).1 hadj hvu
  have ⟨_, hvW, hv_mu_lt⟩ := htypeII huv_mu
  cases hrt : T'.root with
  | static x _ heq =>
    rw [hrt] at hv_ent
    simp only [CompTree.IsEntry] at hv_ent
    exfalso; unfold WSet at hvW
    rcases hv_ent with rfl | rfl
    · rw [heq] at hvW; omega
    · have : μ.val (μ₁.val x) = x := by rw [heq, μ.2 x]
      rw [μ₁.2 x, this] at hvW; omega
  | cycle C' =>
    rw [hrt] at hv_ent
    simp only [CompTree.IsEntry] at hv_ent
    rcases hv_ent with rfl | rfl
    · refine ⟨C', rfl, rfl, ?_⟩
      have hprev : C'.prev ⟨0, by have := C'.hL; omega⟩ = ⟨C'.L - 1, by have := C'.hL; omega⟩ := by
        ext; simp [CycleData.prev]
      rw [C'.mu_m, hprev] at hv_mu_lt
      exact hv_mu_lt
    · exfalso
      have hB := C'.hw_B hstab₁ hstab ⟨0, by have := C'.hL; omega⟩
      unfold WSet at hvW; unfold BSet at hB; omega

/-- Sequential execution of a list of disjoint open child subtrees. -/
private theorem run_children
    {c : Comp p μ₁ μ} {cs : List (α × α × CompTree p μ₁ μ)}
    (hvl : CompTree.Valid.ValidList c cs)
    {M : Matching α} (hM : IsAcceptable G M)
    (hopen : ∀ e ∈ cs,
      M.val e.2.2.root.entry1 = e.2.2.root.entry1 ∧
      M.val e.2.2.root.entry2 = e.2.2.root.entry2 ∧
      ∀ x ∈ e.2.2.verts, x ≠ e.2.2.root.entry1 → x ≠ e.2.2.root.entry2 → M.val x = μ₁.val x)
    (hchild : ∀ e ∈ cs, ∀ Mc : Matching α, IsAcceptable G Mc →
      Mc.val e.2.2.root.entry1 = e.2.2.root.entry1 →
      Mc.val e.2.2.root.entry2 = e.2.2.root.entry2 →
      (∀ x ∈ e.2.2.verts, x ≠ e.2.2.root.entry1 → x ≠ e.2.2.root.entry2 → Mc.val x = μ₁.val x) →
      ∃ hc Mc', KReachableIn G p.rank 1 hc Mc Mc' ∧ IsAcceptable G Mc' ∧
        hc + 4 ≤ 3 * e.2.2.totalLen ∧
        (∀ x ∈ e.2.2.verts, Mc'.val x = μ.val x) ∧
        (∀ x, x ∉ e.2.2.verts → Mc'.val x = Mc.val x)) :
    ∃ H M', KReachableIn G p.rank 1 H M M' ∧ IsAcceptable G M' ∧
      H + 4 * cs.length ≤ 3 * CompTree.totalLen.lenList cs ∧
      (∀ x ∈ CompTree.verts.vertsList cs, M'.val x = μ.val x) ∧
      (∀ x, x ∉ CompTree.verts.vertsList cs → M'.val x = M.val x) := by
  induction cs generalizing M with
  | nil =>
    exact ⟨0, M, kReachableIn_refl hM, hM, by simp [CompTree.totalLen.lenList], by simp [CompTree.verts.vertsList], fun _ _ => rfl⟩
  | cons a rest ih =>
    rcases a with ⟨u, v, t⟩
    simp only [CompTree.Valid.ValidList] at hvl
    rcases hvl with ⟨_, _, _, _, _, hdt, hvr⟩
    have ho_t := hopen (u, v, t) (List.mem_cons_self ..)
    obtain ⟨ht, M₁, hkr₁, hM₁_acc, hbt, hM₁_t, hM₁_fr⟩ :=
      hchild (u, v, t) (List.mem_cons_self ..) M hM ho_t.1 ho_t.2.1 ho_t.2.2
    have hM₁_rest : ∀ x ∈ CompTree.verts.vertsList rest, M₁.val x = M.val x := fun x hx =>
      hM₁_fr x (Finset.disjoint_right.mp hdt hx)
    have hopen_rest : ∀ e ∈ rest,
        M₁.val e.2.2.root.entry1 = e.2.2.root.entry1 ∧
        M₁.val e.2.2.root.entry2 = e.2.2.root.entry2 ∧
        ∀ x ∈ e.2.2.verts, x ≠ e.2.2.root.entry1 → x ≠ e.2.2.root.entry2 → M₁.val x = μ₁.val x := by
      intro e he
      have hsub : e.2.2.verts ⊆ CompTree.verts.vertsList rest := by
        rcases e with ⟨u', v', t'⟩; exact CompTree.verts_sub_vertsList he
      have ho := hopen e (List.mem_cons_of_mem _ he)
      exact ⟨by rw [hM₁_rest _ (hsub (e.2.2.root_verts_sub e.2.2.root.entry1_mem)), ho.1],
        by rw [hM₁_rest _ (hsub (e.2.2.root_verts_sub e.2.2.root.entry2_mem)), ho.2.1],
        fun x hx h1 h2 => by rw [hM₁_rest x (hsub hx), ho.2.2 x hx h1 h2]⟩
    obtain ⟨Hr, M₂, hkr₂, hM₂_acc, hbr, hM₂_r, hM₂_fr⟩ :=
      ih hvr hM₁_acc hopen_rest (fun e he => hchild e (List.mem_cons_of_mem _ he))
    refine ⟨ht + Hr, M₂, kReachableIn_trans hkr₁ hkr₂, hM₂_acc, ?_, ?_, ?_⟩
    · dsimp only at hbt; simp only [List.length_cons, CompTree.totalLen.lenList]; omega
    · intro x hx
      simp only [CompTree.verts.vertsList, Finset.mem_union] at hx
      rcases hx with hxt | hxr
      · rw [hM₂_fr x (Finset.disjoint_left.mp hdt hxt), hM₁_t x hxt]
      · exact hM₂_r x hxr
    · intro x hx
      simp only [CompTree.verts.vertsList, Finset.mem_union, not_or] at hx
      rw [hM₂_fr x hx.2, hM₁_fr x hx.1]

/-- Tail handler for a non-branching Type-B subtree `T` whose entry vertex `m 0` is held by an
external parent `u_prev`: puts all of `T.verts` into `μ`, dumps `u_prev` to single, touches no
vertex outside `T.verts ∪ {u_prev}`, and uses `h` moves with `h + 3 ≤ 3 * T.totalLen`. -/
private theorem proc_nbB_tail
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (T : CompTree p μ₁ μ) (hvalid : T.Valid) (hnb : T.IsNbB)
    (hsub : ∀ Tx : CompTree p μ₁ μ, Tx.Valid → Tx.totalLen < T.totalLen →
      Tx.ch ≠ [] → ¬Tx.IsNbB →
      ∀ Mx : Matching α, IsAcceptable G Mx →
        Mx.val Tx.root.entry1 = Tx.root.entry1 →
        Mx.val Tx.root.entry2 = Tx.root.entry2 →
        (∀ x ∈ Tx.verts, x ≠ Tx.root.entry1 → x ≠ Tx.root.entry2 → Mx.val x = μ₁.val x) →
        ∃ hx Mx', KReachableIn G p.rank 1 hx Mx Mx' ∧ IsAcceptable G Mx' ∧
          hx + 5 ≤ 3 * Tx.totalLen ∧
          (∀ x ∈ Tx.verts, Mx'.val x = μ.val x) ∧
          (∀ x, x ∉ Tx.verts → Mx'.val x = Mx.val x))
    {u_prev : α} (hu_out : u_prev ∉ T.verts)
    {M : Matching α} (hM : IsAcceptable G M)
    (hM_e1 : M.val T.root.entry1 = u_prev)
    (hM_e2 : M.val T.root.entry2 = T.root.entry2)
    (hM_rest : ∀ x ∈ T.verts, x ≠ T.root.entry1 → x ≠ T.root.entry2 → M.val x = μ₁.val x)
    (hadj_in : G.Adj u_prev T.root.entry1)
    (hlt_mu : p.rank T.root.entry1 (μ.val T.root.entry1) < p.rank T.root.entry1 u_prev)
    (hlt_mu1 : p.rank T.root.entry1 u_prev < p.rank T.root.entry1 T.root.entry2) :
    ∃ h M', KReachableIn G p.rank 1 h M M' ∧ IsAcceptable G M' ∧
      h + 3 ≤ 3 * T.totalLen ∧
      (∀ x ∈ T.verts, M'.val x = μ.val x) ∧
      M'.val u_prev = u_prev ∧
      (∀ x, x ∉ T.verts → x ≠ u_prev → M'.val x = M.val x) := by
  cases T with
  | node c cs =>
    cases c with
    | static _ _ _ => simp [CompTree.IsNbB] at hnb
    | cycle B =>
      cases cs with
      | nil => simp [CompTree.IsNbB] at hnb
      | cons e rest =>
        cases rest with
        | cons _ _ => simp [CompTree.IsNbB] at hnb
        | nil =>
          rcases e with ⟨u, v, T_next⟩
          simp only [CompTree.IsNbB] at hnb
          rcases hnb with ⟨rfl, huv_mu⟩
          have hL := B.hL
          let j0 : Fin B.L := ⟨0, by omega⟩
          let jlast : Fin B.L := ⟨B.L - 1, by omega⟩
          simp only [CompTree.Valid, CompTree.Valid.ValidList, CompTree.verts.vertsList,
            Finset.union_empty] at hvalid
          rcases hvalid with ⟨_, hdisj_BN, _, hv_ent, hadj_out, hvu_out, hval_N, _, _⟩
          dsimp only [CompTree.root, Comp.entry1, Comp.entry2] at hM_e1 hM_e2 hadj_in hlt_mu hlt_mu1
          have hTverts : (CompTree.node (.cycle B) [(B.w jlast, v, T_next)]).verts = B.verts ∪ T_next.verts := by
            simp [CompTree.verts, CompTree.verts.vertsList, Comp.verts]
          have hTlen : (CompTree.node (.cycle B) [(B.w jlast, v, T_next)]).totalLen = B.L + T_next.totalLen := by
            simp [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len]
          have hnext_last : B.next jlast = j0 := by ext; simp [CycleData.next, jlast, j0]; omega
          have hprev0 : B.prev j0 = jlast := by ext; simp [CycleData.prev, j0, jlast]
          have huv_mu' : p.rank (B.w jlast) v < p.rank (B.w jlast) (μ.val (B.w jlast)) := by
            rw [B.mu_w, hnext_last]; exact huv_mu
          have hwl_lt_out : p.rank (B.w jlast) (B.m jlast) < p.rank (B.w jlast) v := by
            have hdisj_r : Disjoint (Comp.cycle B).verts T_next.root.verts :=
              Finset.disjoint_of_subset_right T_next.root_verts_sub hdisj_BN
            have h1 := (CompTree.edge_props hstab₁ hstab hdisj_r (B.w_mem_verts jlast)
              (Comp.isEntry_mem hv_ent).1 hadj_out hvu_out).1
            rw [B.mu1_w] at h1; exact h1
          obtain ⟨C_next, hrt_N, hv_m0, hm0_lt_N⟩ :=
            typeII_target_cycle hstab₁ hstab hdisj_BN (B.w_mem_verts jlast) hv_ent hadj_out hvu_out huv_mu'
          have hLN := C_next.hL
          have hu_notB : u_prev ∉ B.verts := fun h => hu_out (hTverts ▸ Finset.mem_union_left _ h)
          have hu_notN : u_prev ∉ T_next.verts := fun h => hu_out (hTverts ▸ Finset.mem_union_right _ h)
          have hB_mu1 : ∀ j : Fin B.L, 1 ≤ j.val → M.val (B.m j) = B.w j := by
            intro j hj
            exact hM_rest (B.m j) (hTverts ▸ Finset.mem_union_left _ (B.m_mem_verts j))
              (fun h => by have := congrArg Fin.val (B.hm_inj h); dsimp [j0] at this; omega)
              (B.m_ne_w hstab₁ hstab j j0)
          have hN_mu1 : ∀ x ∈ T_next.verts, M.val x = μ₁.val x := by
            intro x hx
            have hx_notB : x ∉ B.verts := Finset.disjoint_right.mp hdisj_BN hx
            exact hM_rest x (hTverts ▸ Finset.mem_union_right _ hx)
              (fun h => hx_notB (h ▸ B.m_mem_verts j0))
              (fun h => hx_notB (h ▸ B.w_mem_verts j0))
          have hv_inN : v ∈ T_next.verts := T_next.root_verts_sub (Comp.isEntry_mem hv_ent).1
          have hmv_inN : μ₁.val v ∈ T_next.verts := T_next.root_verts_sub (Comp.isEntry_mem hv_ent).2
          have hv_ne : μ₁.val v ≠ v := Comp.mu1_ne_self_of_mem hstab₁ hstab (Comp.isEntry_mem hv_ent).1
          have hlt_mu' : p.rank (B.m j0) (B.w jlast) < p.rank (B.m j0) u_prev := by
            have h1 := hlt_mu
            rw [B.mu_m, hprev0] at h1; exact h1
          have hlen_lt : T_next.totalLen < (CompTree.node (.cycle B) [(B.w jlast, v, T_next)]).totalLen := by
            rw [hTlen]; omega
          -- Case split on T_next: leaf / IsNbB / non-leaf non-IsNbB
          by_cases hN_leaf : T_next.ch = []
          · -- Base 1: T_next is a leaf cycle
            have hN_verts_eq : T_next.verts = C_next.verts := by
              cases T_next with
              | node c' cs' =>
                dsimp [CompTree.ch] at hN_leaf; subst hN_leaf
                dsimp [CompTree.root] at hrt_N; subst hrt_N
                simp [CompTree.verts, CompTree.verts.vertsList, Comp.verts]
            have hN_len_eq : T_next.totalLen = C_next.L := by
              cases T_next with
              | node c' cs' =>
                dsimp [CompTree.ch] at hN_leaf; subst hN_leaf
                dsimp [CompTree.root] at hrt_N; subst hrt_N
                simp [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len]
            obtain ⟨k, M', hkP, hkr, hM'_acc, hM'_BV, hM'_old, hM'_fr⟩ :=
              chain_wrap B hstab₁ hstab hM hdisj_BN hv_inN hmv_inN hM_e2 hB_mu1
                (by rw [hM_e1]; exact hlt_mu') (Or.inr ⟨by rw [hM_e1]; exact hu_notB, by rw [hM_e1]; exact hu_notN⟩)
                hadj_out hv_ne (hN_mu1 v hv_inN) hvu_out (P := fun k => k = C_next.L)
                (fun M_mid hMid_acc _ hMid_v hMid_mv hMid_in => by
                  have hMid_w0 : M_mid.val (C_next.w ⟨0, by omega⟩) = C_next.w ⟨0, by omega⟩ := by
                    simpa [hv_m0, C_next.mu1_m] using hMid_mv
                  have hMid_mu1 : ∀ j : Fin C_next.L, 1 ≤ j.val → M_mid.val (C_next.m j) = C_next.w j := by
                    intro j hj
                    have hmj_in : C_next.m j ∈ T_next.verts := hN_verts_eq ▸ C_next.m_mem_verts j
                    rw [hMid_in (C_next.m j) hmj_in
                      (by rw [hv_m0]; intro h; have := congrArg Fin.val (C_next.hm_inj h); dsimp at this; omega)
                      (by rw [hv_m0, C_next.mu1_m]; exact C_next.m_ne_w hstab₁ hstab j ⟨0, by omega⟩),
                      hN_mu1 _ hmj_in, C_next.mu1_m]
                  have hMid_m0_out : M_mid.val (C_next.m ⟨0, by omega⟩) = C_next.m ⟨0, by omega⟩ ∨
                      M_mid.val (C_next.m ⟨0, by omega⟩) ∉ C_next.verts := by
                    right; rw [← hv_m0, hMid_v, ← hN_verts_eq]
                    exact Finset.disjoint_left.mp hdisj_BN (B.w_mem_verts jlast)
                  have hMid_m0 : M_mid.val (C_next.m ⟨0, by omega⟩) = B.w jlast := hv_m0 ▸ hMid_v
                  obtain ⟨Mo, hkro, hMo_acc, hMo_C, hMo_old, hMo_fr⟩ :=
                    cycle_unravel_full C_next hstab₁ hstab hMid_acc hMid_w0 hMid_mu1
                      (by rw [hMid_m0]; exact hm0_lt_N) hMid_m0_out
                  refine ⟨C_next.L, Mo, rfl, hkro, hMo_acc, fun z hz => hMo_C z (hN_verts_eq ▸ hz), ?_, fun z hzN hzw => ?_⟩
                  · rw [← hMid_v, hv_m0]
                    exact hMo_old (by rw [← hv_m0, hMid_v]; exact fun h =>
                      Finset.disjoint_left.mp hdisj_BN (B.w_mem_verts jlast) (h ▸ hv_inN))
                  · exact hMo_fr z (hN_verts_eq ▸ hzN) (by rw [← hv_m0, hMid_v]; exact hzw))
            refine ⟨B.L + k + 1, M', hkr, hM'_acc, ?_, ?_, ?_, ?_⟩
            · rw [hTlen, hN_len_eq, hkP]; omega
            · intro x hx; rw [hTverts] at hx; exact hM'_BV x hx
            · rw [← hM_e1]; exact hM'_old (by rw [hM_e1]; exact fun h => hu_notB (h ▸ B.m_mem_verts j0))
            · intro x hx hxu; rw [hTverts, Finset.mem_union, not_or] at hx
              exact hM'_fr x hx.1 hx.2 (by rw [hM_e1]; exact hxu)
          · by_cases hN_nb : T_next.IsNbB
            · -- Inductive step: T_next is also IsNbB
              have he1_N : T_next.root.entry1 = v := by rw [hrt_N, Comp.entry1, hv_m0]
              have he2_N : T_next.root.entry2 = μ₁.val v := by rw [← Comp.mu1_entry1, he1_N]
              have hlt_mu_N : p.rank T_next.root.entry1 (μ.val T_next.root.entry1) <
                  p.rank T_next.root.entry1 (B.w jlast) := by
                rw [he1_N, hv_m0]
                have hprevN : C_next.prev ⟨0, by omega⟩ = ⟨C_next.L - 1, by omega⟩ := by
                  ext; simp [CycleData.prev]
                rw [C_next.mu_m, hprevN]; exact hm0_lt_N
              have hlt_mu1_N : p.rank T_next.root.entry1 (B.w jlast) <
                  p.rank T_next.root.entry1 T_next.root.entry2 := by
                rw [he1_N, he2_N]; exact hvu_out
              obtain ⟨k, M', hkP, hkr, hM'_acc, hM'_BV, hM'_old, hM'_fr⟩ :=
                chain_wrap B hstab₁ hstab hM hdisj_BN hv_inN hmv_inN hM_e2 hB_mu1
                  (by rw [hM_e1]; exact hlt_mu') (Or.inr ⟨by rw [hM_e1]; exact hu_notB, by rw [hM_e1]; exact hu_notN⟩)
                  hadj_out hv_ne (hN_mu1 v hv_inN) hvu_out (P := fun k => k + 3 ≤ 3 * T_next.totalLen)
                  (fun M_mid hMid_acc _ hMid_v hMid_mv hMid_in => by
                    obtain ⟨k', Mo, hkro, hMo_acc, hbk', hMo_N, hMo_wl, hMo_fr⟩ :=
                      proc_nbB_tail hstab₁ hstab T_next hval_N hN_nb
                        (fun Tx hTx hlt => hsub Tx hTx (lt_trans hlt hlen_lt))
                        (Finset.disjoint_left.mp hdisj_BN (B.w_mem_verts jlast))
                        hMid_acc (he1_N.symm ▸ hMid_v) (he2_N.symm ▸ hMid_mv)
                        (fun x hx h1 h2 => by
                          rw [hMid_in x hx (he1_N ▸ h1) (he2_N ▸ h2), hN_mu1 x hx])
                        (he1_N.symm ▸ hadj_out) hlt_mu_N hlt_mu1_N
                    exact ⟨k', Mo, hbk', hkro, hMo_acc, hMo_N, hMo_wl, hMo_fr⟩)
              refine ⟨B.L + k + 1, M', hkr, hM'_acc, ?_, ?_, ?_, ?_⟩
              · rw [hTlen]; omega
              · intro x hx; rw [hTverts] at hx; exact hM'_BV x hx
              · rw [← hM_e1]; exact hM'_old (by rw [hM_e1]; exact fun h => hu_notB (h ▸ B.m_mem_verts j0))
              · intro x hx hxu; rw [hTverts, Finset.mem_union, not_or] at hx
                exact hM'_fr x hx.1 hx.2 (by rw [hM_e1]; exact hxu)
            · -- Base 2: T_next is non-leaf and ¬T_next.IsNbB → proc_chain_pivot + hsub T_next
              obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_B, hM₁_u, hM₁_v, hM₁_mv, hM₁_fr⟩ :=
                proc_chain_pivot B hstab₁ hstab hM hu_notB
                  (Finset.disjoint_right.mp hdisj_BN hv_inN) (Finset.disjoint_right.mp hdisj_BN hmv_inN)
                  (fun h => hu_notN (h ▸ hv_inN)) (fun h => hu_notN (h ▸ hmv_inN))
                  hM_e2 hM_e1 hB_mu1 hadj_in hlt_mu' hlt_mu1 hadj_out hv_ne (hN_mu1 v hv_inN)
                  hwl_lt_out huv_mu hvu_out
              have ⟨hM₁_e1, hM₁_e2⟩ := Comp.entry_single_of_pair hv_ent hM₁_v hM₁_mv
              have hM₁_Nrest : ∀ x ∈ T_next.verts, x ≠ T_next.root.entry1 → x ≠ T_next.root.entry2 → M₁.val x = μ₁.val x := by
                intro x hx h1 h2
                have hxne : x ≠ v ∧ x ≠ μ₁.val v := by
                  rcases (T_next.root.isEntry_iff v).mp hv_ent with rfl | rfl
                  · exact ⟨h1, T_next.root.mu1_entry1 ▸ h2⟩
                  · exact ⟨h2, T_next.root.mu1_entry2 ▸ h1⟩
                rw [hM₁_fr x (Finset.disjoint_right.mp hdisj_BN hx) (fun h => hu_notN (h ▸ hx)) hxne.1 hxne.2,
                  hN_mu1 x hx]
              obtain ⟨hx, M₂, hkr₂, hM₂_acc, hbx, hM₂_N, hM₂_fr⟩ :=
                hsub T_next hval_N hlen_lt hN_leaf hN_nb M₁ hM₁_acc hM₁_e1 hM₁_e2 hM₁_Nrest
              refine ⟨3 * B.L + 2 + hx, M₂, kReachableIn_trans hkr₁ hkr₂, hM₂_acc, ?_, ?_, ?_, ?_⟩
              · rw [hTlen]; omega
              · intro x hx'; rw [hTverts, Finset.mem_union] at hx'
                rcases hx' with hxB | hxN
                · rw [hM₂_fr x (Finset.disjoint_left.mp hdisj_BN hxB), hM₁_B x hxB]
                · exact hM₂_N x hxN
              · rw [hM₂_fr u_prev hu_notN, hM₁_u]
              · intro x hx' hxu; rw [hTverts, Finset.mem_union, not_or] at hx'
                rw [hM₂_fr x hx'.2,
                  hM₁_fr x hx'.1 hxu (fun h => hx'.2 (h ▸ hv_inN)) (fun h => hx'.2 (h ▸ hmv_inN))]

omit [DecidableEq α] in
private theorem lenList_ge_of_mem {u v : α} {t : CompTree p μ₁ μ}
    {cs : List (α × α × CompTree p μ₁ μ)} (h : (u, v, t) ∈ cs) :
    t.totalLen ≤ CompTree.totalLen.lenList cs := by
  induction cs with
  | nil => cases h
  | cons a rest ih =>
    rcases a with ⟨u', v', t'⟩
    simp only [CompTree.totalLen.lenList]
    rcases List.mem_cons.mp h with heq | hr
    · rcases Prod.mk.inj heq with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨_, rfl⟩; omega
    · have := ih hr; omega

omit [DecidableEq α] in
private theorem CompTree.totalLen_pos (T : CompTree p μ₁ μ) : 1 ≤ T.totalLen := by
  cases T with
  | node c cs =>
    simp only [CompTree.totalLen]
    cases c with
    | static _ _ _ => simp [Comp.len]
    | cycle C => simp [Comp.len]; have := C.hL; omega

private theorem targetsOf_disj_of_ne {c : Comp p μ₁ μ}
    {cs : List (α × α × CompTree p μ₁ μ)} (hvl : CompTree.Valid.ValidList c cs)
    {u₁ u₂ : α} (hne : u₁ ≠ u₂) :
    Disjoint (targetsOf u₁ cs) (targetsOf u₂ cs) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  rcases mem_targetsOf.mp h1 with ⟨t₁, ht₁⟩
  rcases mem_targetsOf.mp h2 with ⟨t₂, ht₂⟩
  exact hne (CompTree.validList_mem_unique hvl ht₁ ht₂).1

private theorem targetsOf_static_union {x : α} {hx : μ₁.val x ≠ x} {heq : μ₁.val x = μ.val x}
    {cs : List (α × α × CompTree p μ₁ μ)} (hvl : CompTree.Valid.ValidList (.static x hx heq) cs) :
    targetsOf x cs ∪ targetsOf (μ₁.val x) cs = (cs.map (fun e => e.2.1)).toFinset ∧
    (targetsOf x cs).card + (targetsOf (μ₁.val x) cs).card = cs.length := by
  have hunion : targetsOf x cs ∪ targetsOf (μ₁.val x) cs = (cs.map (fun e => e.2.1)).toFinset := by
    ext v; simp only [Finset.mem_union, mem_targetsOf, List.mem_toFinset, List.mem_map]
    constructor
    · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · exact ⟨(x, v, t), ht, rfl⟩
      · exact ⟨(μ₁.val x, v, t), ht, rfl⟩
    · rintro ⟨⟨u, v', t⟩, hmem, rfl⟩
      have hu := (CompTree.validList_mem hvl hmem).1
      simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Or.inl ⟨t, hmem⟩
      · exact Or.inr ⟨t, hmem⟩
  refine ⟨hunion, ?_⟩
  have hdisj := targetsOf_disj_of_ne hvl hx.symm
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    List.toFinset_card_of_nodup (CompTree.validList_targets_nodup hvl), List.length_map]

private theorem targetsOf_cycle_union {C : CycleData p μ₁ μ}
    {cs : List (α × α × CompTree p μ₁ μ)} (hvl : CompTree.Valid.ValidList (.cycle C) cs) :
    (Finset.univ.biUnion (fun i => targetsOf (C.m i) cs) ∪
      Finset.univ.biUnion (fun i => targetsOf (C.w i) cs)) = (cs.map (fun e => e.2.1)).toFinset ∧
    (Finset.univ.biUnion (fun i => targetsOf (C.m i) cs) ∪
      Finset.univ.biUnion (fun i => targetsOf (C.w i) cs)).card = cs.length := by
  have hunion : (Finset.univ.biUnion (fun i => targetsOf (C.m i) cs) ∪
      Finset.univ.biUnion (fun i => targetsOf (C.w i) cs)) = (cs.map (fun e => e.2.1)).toFinset := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_targetsOf, List.mem_toFinset, List.mem_map]
    constructor
    · rintro (⟨i, t, ht⟩ | ⟨i, t, ht⟩)
      · exact ⟨(C.m i, v, t), ht, rfl⟩
      · exact ⟨(C.w i, v, t), ht, rfl⟩
    · rintro ⟨⟨u, v', t⟩, hmem, rfl⟩
      have hu := (CompTree.validList_mem hvl hmem).1
      rcases (C.mem_verts_iff u).mp hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i, t, hmem⟩
      · exact Or.inr ⟨i, t, hmem⟩
  refine ⟨hunion, ?_⟩
  rw [hunion, List.toFinset_card_of_nodup (CompTree.validList_targets_nodup hvl), List.length_map]

/-- Helper for executing a non-leaf cycle node `C` with holes `holes` (containing `0`) and
children `cs`, given a child executor `hchild`. -/
private theorem run_cycle_with_children
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (C : CycleData p μ₁ μ) (cs : List (α × α × CompTree p μ₁ μ))
    (hdisj : Disjoint (Comp.cycle C).verts (CompTree.verts.vertsList cs))
    (hvl : CompTree.Valid.ValidList (.cycle C) cs)
    {M : Matching α} (hM : IsAcceptable G M)
    (holes : Finset (Fin C.L)) (h0_hole : (⟨0, by have := C.hL; omega⟩ : Fin C.L) ∈ holes)
    (hholes : ∀ j ∈ holes, M.val (C.m j) = C.m j ∧ M.val (C.w j) = C.w j)
    (hnonholes : ∀ j : Fin C.L, j ∉ holes → M.val (C.m j) = C.w j)
    (hdesc : ∀ x ∈ CompTree.verts.vertsList cs, M.val x = μ₁.val x)
    (hchild : ∀ e ∈ cs, ∀ Mc : Matching α, IsAcceptable G Mc →
      Mc.val e.2.2.root.entry1 = e.2.2.root.entry1 →
      Mc.val e.2.2.root.entry2 = e.2.2.root.entry2 →
      (∀ x ∈ e.2.2.verts, x ≠ e.2.2.root.entry1 → x ≠ e.2.2.root.entry2 → Mc.val x = μ₁.val x) →
      ∃ hc Mc', KReachableIn G p.rank 1 hc Mc Mc' ∧ IsAcceptable G Mc' ∧
        hc + 4 ≤ 3 * e.2.2.totalLen ∧
        (∀ x ∈ e.2.2.verts, Mc'.val x = μ.val x) ∧
        (∀ x, x ∉ e.2.2.verts → Mc'.val x = Mc.val x)) :
    let jlast : Fin C.L := ⟨C.L - 1, by have := C.hL; omega⟩
    let j0 : Fin C.L := ⟨0, by have := C.hL; omega⟩
    let wt2_last := (targetsOf (C.w jlast) cs).filter (fun v => p.rank (C.w jlast) v < p.rank (C.w jlast) (C.m j0))
    ∃ (H : ℕ) (M' : Matching α),
      KReachableIn G p.rank 1
        (cs.length + 3 * C.L - holes.card - 1 + (if wt2_last.Nonempty then 2 else 0) + H) M M' ∧
      IsAcceptable G M' ∧
      H + 4 * cs.length ≤ 3 * CompTree.totalLen.lenList cs ∧
      (∀ x ∈ (CompTree.node (.cycle C) cs).verts, M'.val x = μ.val x) ∧
      (∀ x, x ∉ (CompTree.node (.cycle C) cs).verts → M'.val x = M.val x) := by
  let ch_m : Fin C.L → Finset α := fun i => targetsOf (C.m i) cs
  let ch_w : Fin C.L → Finset α := fun i => targetsOf (C.w i) cs
  have ⟨hall_eq, hall_card⟩ := targetsOf_cycle_union hvl
  have hmem_all : ∀ v ∈ Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w,
      ∃ u t, (u, v, t) ∈ cs := by
    intro v hv; rw [hall_eq, List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨⟨u, v', t⟩, hmem, rfl⟩; exact ⟨u, t, hmem⟩
  have hmem_v_desc : ∀ {u v : α} {t : CompTree p μ₁ μ}, (u, v, t) ∈ cs →
      v ∈ CompTree.verts.vertsList cs ∧ μ₁.val v ∈ CompTree.verts.vertsList cs := by
    intro u v t hmem
    have h1 := Comp.isEntry_mem (CompTree.validList_mem hvl hmem).2.1
    exact ⟨CompTree.verts_sub_vertsList hmem (t.root_verts_sub h1.1),
      CompTree.verts_sub_vertsList hmem (t.root_verts_sub h1.2)⟩
  obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_C, hM₁_ch, hM₁_fr⟩ :=
    proc_cycle_general C hstab₁ hstab hM holes h0_hole hholes hnonholes ch_m ch_w
      (fun i j hij => targetsOf_disj_of_ne hvl (fun h => hij (C.hm_inj h)))
      (fun i j hij => targetsOf_disj_of_ne hvl (fun h => hij (C.hw_inj h)))
      (fun i j => targetsOf_disj_of_ne hvl (C.m_ne_w hstab₁ hstab i j))
      (fun v hv => by
        obtain ⟨u, t, hmem⟩ := hmem_all v hv
        have hvd := hmem_v_desc hmem
        exact ⟨Finset.disjoint_right.mp hdisj hvd.1, Finset.disjoint_right.mp hdisj hvd.2⟩)
      (fun v₁ hv₁ v₂ hv₂ hne => by
        obtain ⟨u₁, t₁, h1⟩ := hmem_all v₁ hv₁; obtain ⟨u₂, t₂, h2⟩ := hmem_all v₂ hv₂
        exact CompTree.validList_pair_disj hvl h1 h2 hne)
      (fun i v hv => by
        rcases mem_targetsOf.mp hv with ⟨t, hmem⟩
        obtain ⟨_, hv_ent, hadj, hvu, _⟩ := CompTree.validList_mem hvl hmem
        have hdisj_t : Disjoint (Comp.cycle C).verts t.root.verts :=
          Finset.disjoint_of_subset_right ((t.root_verts_sub).trans (CompTree.verts_sub_vertsList hmem)) hdisj
        have hu_lt := (CompTree.edge_props hstab₁ hstab hdisj_t (C.m_mem_verts i)
          (Comp.isEntry_mem hv_ent).1 hadj hvu).1
        rw [C.mu1_m] at hu_lt
        exact ⟨hadj, Comp.mu1_ne_self_of_mem hstab₁ hstab (Comp.isEntry_mem hv_ent).1,
          hdesc v (hmem_v_desc hmem).1, hu_lt, hvu⟩)
      (fun i v hv => by
        rcases mem_targetsOf.mp hv with ⟨t, hmem⟩
        obtain ⟨_, hv_ent, hadj, hvu, _⟩ := CompTree.validList_mem hvl hmem
        have hdisj_t : Disjoint (Comp.cycle C).verts t.root.verts :=
          Finset.disjoint_of_subset_right ((t.root_verts_sub).trans (CompTree.verts_sub_vertsList hmem)) hdisj
        have hu_lt := (CompTree.edge_props hstab₁ hstab hdisj_t (C.w_mem_verts i)
          (Comp.isEntry_mem hv_ent).1 hadj hvu).1
        rw [C.mu1_w] at hu_lt
        exact ⟨hadj, Comp.mu1_ne_self_of_mem hstab₁ hstab (Comp.isEntry_mem hv_ent).1,
          hdesc v (hmem_v_desc hmem).1, hu_lt, hvu⟩)
  have hopen : ∀ e ∈ cs,
      M₁.val e.2.2.root.entry1 = e.2.2.root.entry1 ∧
      M₁.val e.2.2.root.entry2 = e.2.2.root.entry2 ∧
      ∀ x ∈ e.2.2.verts, x ≠ e.2.2.root.entry1 → x ≠ e.2.2.root.entry2 → M₁.val x = μ₁.val x := by
    rintro ⟨u, v, t⟩ hmem
    have hv_ent := (CompTree.validList_mem hvl hmem).2.1
    have hv_in : v ∈ Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w := by
      rw [hall_eq, List.mem_toFinset]; exact List.mem_map.mpr ⟨(u, v, t), hmem, rfl⟩
    have ⟨he1, he2⟩ := Comp.entry_single_of_pair hv_ent (hM₁_ch v hv_in).1 (hM₁_ch v hv_in).2
    refine ⟨he1, he2, fun x hx h1 h2 => ?_⟩
    have hx_notC : x ∉ C.verts := Finset.disjoint_right.mp hdisj (CompTree.verts_sub_vertsList hmem hx)
    have hx_notCh : ∀ w ∈ Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w, x ≠ w ∧ x ≠ μ₁.val w := by
      intro w hw; obtain ⟨u', t', hmem'⟩ := hmem_all w hw
      by_cases hvw : v = w
      · subst hvw
        rcases (t.root.isEntry_iff v).mp hv_ent with rfl | rfl
        · exact ⟨h1, t.root.mu1_entry1 ▸ h2⟩
        · exact ⟨h2, t.root.mu1_entry2 ▸ h1⟩
      · have hd := CompTree.validList_disj_of_ne hvl hmem hmem' hvw
        have hw_ent := (CompTree.validList_mem hvl hmem').2.1
        exact ⟨fun h => Finset.disjoint_left.mp hd hx (t'.root_verts_sub (h ▸ (Comp.isEntry_mem hw_ent).1)),
          fun h => Finset.disjoint_left.mp hd hx (t'.root_verts_sub (h ▸ (Comp.isEntry_mem hw_ent).2))⟩
    rw [hM₁_fr x hx_notC hx_notCh, hdesc x (CompTree.verts_sub_vertsList hmem hx)]
  obtain ⟨H, M₂, hkr₂, hM₂_acc, hbH, hM₂_cs, hM₂_fr⟩ := run_children hvl hM₁_acc hopen hchild
  dsimp only
  refine ⟨H, M₂, hall_card ▸ kReachableIn_trans hkr₁ hkr₂, hM₂_acc, hbH, ?_, ?_⟩
  · intro x hx
    simp only [CompTree.verts, Comp.verts, Finset.mem_union] at hx
    rcases hx with hxC | hxcs
    · rw [hM₂_fr x (Finset.disjoint_left.mp hdisj hxC), hM₁_C x hxC]
    · exact hM₂_cs x hxcs
  · intro x hx
    simp only [CompTree.verts, Comp.verts, Finset.mem_union, not_or] at hx
    rw [hM₂_fr x hx.2, hM₁_fr x hx.1 (fun v hv => by
      obtain ⟨u, t, hmem⟩ := hmem_all v hv
      have hvd := hmem_v_desc hmem
      exact ⟨fun h => hx.2 (h ▸ hvd.1), fun h => hx.2 (h ▸ hvd.2)⟩)]

/-- Every valid `CompTree` has `totalLen ≥ 2` (each leaf is a cycle of half-length `≥ 2`). -/
private theorem CompTree.totalLen_ge_two :
    ∀ (T : CompTree p μ₁ μ), T.Valid → 2 ≤ T.totalLen
  | .node c cs, hval => by
    simp only [CompTree.Valid] at hval
    cases cs with
    | nil =>
      rcases hval.1 rfl with ⟨C, rfl⟩
      simp only [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len]
      have := C.hL; omega
    | cons e rest =>
      rcases e with ⟨u, v, t⟩
      simp only [CompTree.Valid.ValidList] at hval
      have ht := totalLen_ge_two t hval.2.2.2.2.2.2.1
      simp only [CompTree.totalLen, CompTree.totalLen.lenList]; omega

/-- Main subtree induction: every valid single-hole `CompTree` finishes in `h` moves touching
only `T.verts` with `h + 4 ≤ 3 * T.totalLen`, `h + 5 ≤ 3 * T.totalLen` whenever `T` is
neither a leaf nor `IsNbB` or `3 ≤ T.totalLen ≤ 5`, and `h + 6 ≤ 3 * T.totalLen` whenever
`T.totalLen ≤ 5` and `T.IsNbB`. -/
private theorem proc_subtree
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ) :
    ∀ (N : ℕ) (T : CompTree p μ₁ μ), T.totalLen ≤ N → T.Valid →
    ∀ {M : Matching α}, IsAcceptable G M →
      M.val T.root.entry1 = T.root.entry1 →
      M.val T.root.entry2 = T.root.entry2 →
      (∀ x ∈ T.verts, x ≠ T.root.entry1 → x ≠ T.root.entry2 → M.val x = μ₁.val x) →
      ∃ h M', KReachableIn G p.rank 1 h M M' ∧ IsAcceptable G M' ∧
        h + 4 ≤ 3 * T.totalLen ∧
        (T.ch ≠ [] → ¬T.IsNbB → h + 5 ≤ 3 * T.totalLen) ∧
        (3 ≤ T.totalLen → T.totalLen ≤ 5 → h + 5 ≤ 3 * T.totalLen) ∧
        (T.totalLen ≤ 5 → T.IsNbB → h + 6 ≤ 3 * T.totalLen) ∧
        (∀ x ∈ T.verts, M'.val x = μ.val x) ∧
        (∀ x, x ∉ T.verts → M'.val x = M.val x) := by
  intro N; induction N with
  | zero =>
    intro T hlen; exfalso; have := T.totalLen_pos; omega
  | succ N ih =>
    intro T hlen hvalid M hM hM_e1 hM_e2 hM_rest
    cases T with
    | node c cs =>
      have hchild_ih : ∀ e ∈ cs, ∀ Mc : Matching α, IsAcceptable G Mc →
          Mc.val e.2.2.root.entry1 = e.2.2.root.entry1 →
          Mc.val e.2.2.root.entry2 = e.2.2.root.entry2 →
          (∀ x ∈ e.2.2.verts, x ≠ e.2.2.root.entry1 → x ≠ e.2.2.root.entry2 → Mc.val x = μ₁.val x) →
          ∃ hc Mc', KReachableIn G p.rank 1 hc Mc Mc' ∧ IsAcceptable G Mc' ∧
            hc + 4 ≤ 3 * e.2.2.totalLen ∧
            (∀ x ∈ e.2.2.verts, Mc'.val x = μ.val x) ∧
            (∀ x, x ∉ e.2.2.verts → Mc'.val x = Mc.val x) := by
        rintro ⟨u, v, t⟩ hmem Mc hMc h1 h2 h3
        have ht_val := (CompTree.validList_mem (by simp only [CompTree.Valid] at hvalid; exact hvalid.2.2) hmem).2.2.2.2
        have ht_len : t.totalLen ≤ N := by
          have h1 := lenList_ge_of_mem hmem
          have hcl : 1 ≤ c.len := by cases c with | static _ _ _ => simp [Comp.len] | cycle C => simp [Comp.len]; have := C.hL; omega
          simp only [CompTree.totalLen] at hlen; omega
        obtain ⟨hc, Mc', hkr, hacc, hb4, _, _, _, hmu, hfr⟩ := ih t ht_len ht_val hMc h1 h2 h3
        exact ⟨hc, Mc', hkr, hacc, hb4, hmu, hfr⟩
      cases c with
      | static x hx heq =>
        simp only [CompTree.Valid] at hvalid
        rcases hvalid with ⟨hleaf, hdisj, hvl⟩
        have hcs_ne : cs ≠ [] := fun h => by rcases hleaf h with ⟨C, hC⟩; cases hC
        have hcs_pos : 1 ≤ cs.length := List.length_pos_of_ne_nil hcs_ne
        dsimp only [CompTree.root, Comp.entry1, Comp.entry2] at hM_e1 hM_e2 hM_rest
        let Sx := targetsOf x cs
        let Sy := targetsOf (μ₁.val x) cs
        have ⟨hS_eq, hS_card⟩ := targetsOf_static_union hvl
        have hmem_S : ∀ v ∈ Sx ∪ Sy, ∃ u t, (u, v, t) ∈ cs := by
          intro v hv; rw [hS_eq, List.mem_toFinset, List.mem_map] at hv
          rcases hv with ⟨⟨u, v', t⟩, hmem, rfl⟩; exact ⟨u, t, hmem⟩
        have hdesc : ∀ z ∈ CompTree.verts.vertsList cs, M.val z = μ₁.val z := fun z hz => by
          have hz_not : z ∉ (Comp.static x hx heq).verts := Finset.disjoint_right.mp hdisj hz
          simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
          exact hM_rest z (Finset.mem_union_right _ hz) hz_not.1 hz_not.2
        obtain ⟨M₁, hkr₁, hM₁_acc, hM₁x, hM₁y, hM₁_ch, hM₁_fr⟩ :=
          proc_static p hstab₁ hM (x := x) (y := μ₁.val x) rfl hx.symm hM_e1 hM_e2
            (targetsOf_disj_of_ne hvl hx.symm)
            (fun v hv => by
              obtain ⟨u, t, hmem⟩ := hmem_S v hv
              have hv_ent := (CompTree.validList_mem hvl hmem).2.1
              have h1 : v ∉ (Comp.static x hx heq).verts :=
                Finset.disjoint_right.mp hdisj (CompTree.verts_sub_vertsList hmem (t.root_verts_sub (Comp.isEntry_mem hv_ent).1))
              have h2 : μ₁.val v ∉ (Comp.static x hx heq).verts :=
                Finset.disjoint_right.mp hdisj (CompTree.verts_sub_vertsList hmem (t.root_verts_sub (Comp.isEntry_mem hv_ent).2))
              simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
              exact ⟨Ne.symm h1.1, Ne.symm h2.1, Ne.symm h1.2, Ne.symm h2.2⟩)
            (fun v₁ hv₁ v₂ hv₂ hne => by
              obtain ⟨u₁, t₁, h1⟩ := hmem_S v₁ hv₁; obtain ⟨u₂, t₂, h2⟩ := hmem_S v₂ hv₂
              exact CompTree.validList_pair_disj hvl h1 h2 hne)
            (fun v hv => by
              rcases mem_targetsOf.mp hv with ⟨t, hmem⟩
              obtain ⟨_, hv_ent, hadj, hvu, _⟩ := CompTree.validList_mem hvl hmem
              have hdisj_t : Disjoint (Comp.static x hx heq).verts t.root.verts :=
                Finset.disjoint_of_subset_right ((t.root_verts_sub).trans (CompTree.verts_sub_vertsList hmem)) hdisj
              have hu_lt := (CompTree.edge_props hstab₁ hstab hdisj_t (by simp [Comp.verts])
                (Comp.isEntry_mem hv_ent).1 hadj hvu).1
              exact ⟨hadj, Comp.mu1_ne_self_of_mem hstab₁ hstab (Comp.isEntry_mem hv_ent).1,
                hdesc v (CompTree.verts_sub_vertsList hmem (t.root_verts_sub (Comp.isEntry_mem hv_ent).1)), hu_lt, hvu⟩)
            (fun v hv => by
              rcases mem_targetsOf.mp hv with ⟨t, hmem⟩
              obtain ⟨_, hv_ent, hadj, hvu, _⟩ := CompTree.validList_mem hvl hmem
              have hdisj_t : Disjoint (Comp.static x hx heq).verts t.root.verts :=
                Finset.disjoint_of_subset_right ((t.root_verts_sub).trans (CompTree.verts_sub_vertsList hmem)) hdisj
              have hu_lt := (CompTree.edge_props hstab₁ hstab hdisj_t (by simp [Comp.verts])
                (Comp.isEntry_mem hv_ent).1 hadj hvu).1
              exact ⟨hadj, Comp.mu1_ne_self_of_mem hstab₁ hstab (Comp.isEntry_mem hv_ent).1,
                hdesc v (CompTree.verts_sub_vertsList hmem (t.root_verts_sub (Comp.isEntry_mem hv_ent).1)), hu_lt, hvu⟩)
        have hopen : ∀ e ∈ cs,
            M₁.val e.2.2.root.entry1 = e.2.2.root.entry1 ∧
            M₁.val e.2.2.root.entry2 = e.2.2.root.entry2 ∧
            ∀ z ∈ e.2.2.verts, z ≠ e.2.2.root.entry1 → z ≠ e.2.2.root.entry2 → M₁.val z = μ₁.val z := by
          rintro ⟨u, v, t⟩ hmem
          have hv_ent := (CompTree.validList_mem hvl hmem).2.1
          have hvS : v ∈ Sx ∪ Sy := by rw [hS_eq, List.mem_toFinset]; exact List.mem_map.mpr ⟨(u, v, t), hmem, rfl⟩
          have ⟨he1, he2⟩ := Comp.entry_single_of_pair hv_ent (hM₁_ch v hvS).1 (hM₁_ch v hvS).2
          refine ⟨he1, he2, fun z hz h1 h2 => ?_⟩
          have hz_not : z ∉ (Comp.static x hx heq).verts := Finset.disjoint_right.mp hdisj (CompTree.verts_sub_vertsList hmem hz)
          simp only [Comp.verts, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
          have hz_notS : ∀ w ∈ Sx ∪ Sy, z ≠ w ∧ z ≠ μ₁.val w := by
            intro w hw; obtain ⟨u', t', hmem'⟩ := hmem_S w hw
            by_cases hvw : v = w
            · subst hvw
              rcases (t.root.isEntry_iff v).mp hv_ent with rfl | rfl
              · exact ⟨h1, t.root.mu1_entry1 ▸ h2⟩
              · exact ⟨h2, t.root.mu1_entry2 ▸ h1⟩
            · have hd := CompTree.validList_disj_of_ne hvl hmem hmem' hvw
              have hw_ent := (CompTree.validList_mem hvl hmem').2.1
              exact ⟨fun h => Finset.disjoint_left.mp hd hz (t'.root_verts_sub (h ▸ (Comp.isEntry_mem hw_ent).1)),
                fun h => Finset.disjoint_left.mp hd hz (t'.root_verts_sub (h ▸ (Comp.isEntry_mem hw_ent).2))⟩
          rw [hM₁_fr z hz_not.1 hz_not.2 hz_notS, hdesc z (CompTree.verts_sub_vertsList hmem hz)]
        obtain ⟨H, M₂, hkr₂, hM₂_acc, hbH, hM₂_cs, hM₂_fr⟩ := run_children hvl hM₁_acc hopen hchild_ih
        refine ⟨cs.length + 1 + H, M₂, hS_card ▸ kReachableIn_trans hkr₁ hkr₂, hM₂_acc, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [CompTree.totalLen, Comp.len]; omega
        · intro _ _; simp only [CompTree.totalLen, Comp.len]; omega
        · intro _ _; simp only [CompTree.totalLen, Comp.len]; omega
        · intro _ h; exact False.elim h
        · intro z hz
          simp only [CompTree.verts, Comp.verts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with (hzx | hzy) | hzcs
          · rw [hzx, hM₂_fr x (Finset.disjoint_left.mp hdisj (by simp [Comp.verts])), hM₁x, heq]
          · rw [hzy, hM₂_fr (μ₁.val x) (Finset.disjoint_left.mp hdisj (by simp [Comp.verts])), hM₁y, heq, μ.2 x]
          · exact hM₂_cs z hzcs
        · intro z hz
          simp only [CompTree.verts, Comp.verts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          rw [hM₂_fr z hz.2, hM₁_fr z hz.1.1 hz.1.2 (fun v hv => by
            obtain ⟨u, t, hmem⟩ := hmem_S v hv
            have hv_ent := (CompTree.validList_mem hvl hmem).2.1
            exact ⟨fun h => hz.2 (CompTree.verts_sub_vertsList hmem (t.root_verts_sub (h ▸ (Comp.isEntry_mem hv_ent).1))),
              fun h => hz.2 (CompTree.verts_sub_vertsList hmem (t.root_verts_sub (h ▸ (Comp.isEntry_mem hv_ent).2)))⟩)]
      | cycle C =>
        have hL := C.hL
        let j0 : Fin C.L := ⟨0, by omega⟩
        let jlast : Fin C.L := ⟨C.L - 1, by omega⟩
        dsimp only [CompTree.root, Comp.entry1, Comp.entry2] at hM_e1 hM_e2 hM_rest
        by_cases hcs_nil : cs = []
        · -- Case 2: Leaf cycle
          subst hcs_nil
          have hverts_eq : (CompTree.node (.cycle C) []).verts = C.verts := by
            simp [CompTree.verts, CompTree.verts.vertsList, Comp.verts]
          have hC_mu1 : ∀ j : Fin C.L, 1 ≤ j.val → M.val (C.m j) = C.w j := fun j hj =>
            hM_rest (C.m j) (hverts_eq ▸ C.m_mem_verts j)
              (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0] at this; omega)
              (C.m_ne_w hstab₁ hstab j j0)
          have hm0_lt : p.rank (C.m j0) (C.w jlast) < p.rank (C.m j0) (M.val (C.m j0)) := by
            rw [hM_e1]
            have hprev0 : C.prev j0 = jlast := by ext; simp [CycleData.prev, j0, jlast]
            have hmu : μ.val (C.m j0) = C.w jlast := by rw [C.mu_m, hprev0]
            rw [← hmu]; exact p.rank_lt_self ((hstab.1 (C.m j0)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W j0)).2)
          obtain ⟨M', hkr, hM'_acc, hM'_C, _, hM'_fr⟩ :=
            cycle_unravel_full C hstab₁ hstab hM hM_e2 hC_mu1 hm0_lt (Or.inl hM_e1)
          refine ⟨C.L, M', hkr, hM'_acc, ?_, fun h _ => False.elim (h rfl), ?_, fun _ h => False.elim h, ?_, ?_⟩
          · simp [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len]; omega
          · intro h3 _; simp [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len] at h3 ⊢; omega
          · intro x hx; exact hM'_C x (hverts_eq ▸ hx)
          · intro x hx; rw [hverts_eq] at hx
            exact hM'_fr x hx (by rw [hM_e1]; exact fun h => hx (h ▸ C.m_mem_verts j0))
        · by_cases hnb : (CompTree.node (.cycle C) cs).IsNbB
          · -- Case 4: IsNbB
            cases cs with
            | nil => exact False.elim (hcs_nil rfl)
            | cons e rest =>
              cases rest with
              | cons _ _ => simp [CompTree.IsNbB] at hnb
              | nil =>
                rcases e with ⟨u, v, T_next⟩
                simp only [CompTree.IsNbB] at hnb
                rcases hnb with ⟨rfl, huv_mu⟩
                simp only [CompTree.Valid, CompTree.Valid.ValidList, CompTree.verts.vertsList,
                  Finset.union_empty] at hvalid
                rcases hvalid with ⟨_, hdisj_CN, _, hv_ent, hadj_out, hvu_out, hval_N, _, _⟩
                have hTverts : (CompTree.node (.cycle C) [(C.w jlast, v, T_next)]).verts = C.verts ∪ T_next.verts := by
                  simp [CompTree.verts, CompTree.verts.vertsList, Comp.verts]
                have hTlen : (CompTree.node (.cycle C) [(C.w jlast, v, T_next)]).totalLen = C.L + T_next.totalLen := by
                  simp [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len]
                have hnext_last : C.next jlast = j0 := by ext; simp [CycleData.next, jlast, j0]; omega
                have hprev0 : C.prev j0 = jlast := by ext; simp [CycleData.prev, j0, jlast]
                have huv_mu' : p.rank (C.w jlast) v < p.rank (C.w jlast) (μ.val (C.w jlast)) := by
                  rw [C.mu_w, hnext_last]; exact huv_mu
                obtain ⟨C_next, hrt_N, hv_m0, hm0_lt_N⟩ :=
                  typeII_target_cycle hstab₁ hstab hdisj_CN (C.w_mem_verts jlast) hv_ent hadj_out hvu_out huv_mu'
                have hLN := C_next.hL
                have hC_mu1 : ∀ j : Fin C.L, 1 ≤ j.val → M.val (C.m j) = C.w j := fun j hj =>
                  hM_rest (C.m j) (hTverts ▸ Finset.mem_union_left _ (C.m_mem_verts j))
                    (fun h => by have := congrArg Fin.val (C.hm_inj h); dsimp [j0] at this; omega)
                    (C.m_ne_w hstab₁ hstab j j0)
                have hN_mu1 : ∀ x ∈ T_next.verts, M.val x = μ₁.val x := fun x hx =>
                  hM_rest x (hTverts ▸ Finset.mem_union_right _ hx)
                    (fun h => Finset.disjoint_right.mp hdisj_CN hx (h ▸ C.m_mem_verts j0))
                    (fun h => Finset.disjoint_right.mp hdisj_CN hx (h ▸ C.w_mem_verts j0))
                have hv_inN : v ∈ T_next.verts := T_next.root_verts_sub (Comp.isEntry_mem hv_ent).1
                have hmv_inN : μ₁.val v ∈ T_next.verts := T_next.root_verts_sub (Comp.isEntry_mem hv_ent).2
                have hv_ne : μ₁.val v ≠ v := Comp.mu1_ne_self_of_mem hstab₁ hstab (Comp.isEntry_mem hv_ent).1
                have hm0_lt : p.rank (C.m j0) (C.w jlast) < p.rank (C.m j0) (M.val (C.m j0)) := by
                  rw [hM_e1]; have hmu : μ.val (C.m j0) = C.w jlast := by rw [C.mu_m, hprev0]
                  rw [← hmu]; exact p.rank_lt_self ((hstab.1 (C.m j0)).resolve_left (matched_of_wSet p hstab₁ hstab (C.hm_W j0)).2)
                have hN_len_le : T_next.totalLen ≤ N := by rw [hTlen] at hlen; omega
                by_cases hN_leaf : T_next.ch = []
                · -- Subcase 4a: T_next is a leaf cycle
                  have hN_verts_eq : T_next.verts = C_next.verts := by
                    cases T_next with
                    | node c' cs' =>
                      dsimp [CompTree.ch] at hN_leaf; subst hN_leaf
                      dsimp [CompTree.root] at hrt_N; subst hrt_N
                      simp [CompTree.verts, CompTree.verts.vertsList, Comp.verts]
                  have hN_len_eq : T_next.totalLen = C_next.L := by
                    cases T_next with
                    | node c' cs' =>
                      dsimp [CompTree.ch] at hN_leaf; subst hN_leaf
                      dsimp [CompTree.root] at hrt_N; subst hrt_N
                      simp [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len]
                  obtain ⟨k, M', hkP, hkr, hM'_acc, hM'_CV, _, hM'_fr⟩ :=
                    chain_wrap C hstab₁ hstab hM hdisj_CN hv_inN hmv_inN hM_e2 hC_mu1 hm0_lt (Or.inl hM_e1)
                      hadj_out hv_ne (hN_mu1 v hv_inN) hvu_out (P := fun k => k = C_next.L)
                      (fun M_mid hMid_acc _ hMid_v hMid_mv hMid_in => by
                        have hMid_w0 : M_mid.val (C_next.w ⟨0, by omega⟩) = C_next.w ⟨0, by omega⟩ := by
                          simpa [hv_m0, C_next.mu1_m] using hMid_mv
                        have hMid_m0 : M_mid.val (C_next.m ⟨0, by omega⟩) = C.w jlast := hv_m0 ▸ hMid_v
                        have hMid_mu1 : ∀ j : Fin C_next.L, 1 ≤ j.val → M_mid.val (C_next.m j) = C_next.w j := by
                          intro j hj
                          have hmj_in : C_next.m j ∈ T_next.verts := hN_verts_eq ▸ C_next.m_mem_verts j
                          rw [hMid_in (C_next.m j) hmj_in
                            (by rw [hv_m0]; intro h; have := congrArg Fin.val (C_next.hm_inj h); dsimp at this; omega)
                            (by rw [hv_m0, C_next.mu1_m]; exact C_next.m_ne_w hstab₁ hstab j ⟨0, by omega⟩),
                            hN_mu1 _ hmj_in, C_next.mu1_m]
                        obtain ⟨Mo, hkro, hMo_acc, hMo_C, hMo_old, hMo_fr⟩ :=
                          cycle_unravel_full C_next hstab₁ hstab hMid_acc hMid_w0 hMid_mu1
                            (by rw [hMid_m0]; exact hm0_lt_N)
                            (Or.inr (by rw [hMid_m0, ← hN_verts_eq]; exact Finset.disjoint_left.mp hdisj_CN (C.w_mem_verts jlast)))
                        refine ⟨C_next.L, Mo, rfl, hkro, hMo_acc, fun z hz => hMo_C z (hN_verts_eq ▸ hz), ?_, fun z hzN hzw => ?_⟩
                        · rw [← hMid_m0]
                          exact hMo_old (by rw [hMid_m0]; exact fun h =>
                            Finset.disjoint_left.mp hdisj_CN (C.w_mem_verts jlast) (h ▸ (hN_verts_eq ▸ C_next.m_mem_verts ⟨0, by omega⟩)))
                        · exact hMo_fr z (hN_verts_eq ▸ hzN) (by rw [hMid_m0]; exact hzw))
                  refine ⟨C.L + k + 1, M', hkr, hM'_acc, ?_, fun _ hnot => False.elim (hnot ⟨rfl, huv_mu⟩), ?_, ?_, ?_, ?_⟩
                  · rw [hTlen, hN_len_eq, hkP]; omega
                  · intro _ _; rw [hTlen, hN_len_eq, hkP]; omega
                  · intro _ _; rw [hTlen, hN_len_eq, hkP]; omega
                  · intro x hx; rw [hTverts] at hx; exact hM'_CV x hx
                  · intro x hx; rw [hTverts, Finset.mem_union, not_or] at hx
                    exact hM'_fr x hx.1 hx.2 (by rw [hM_e1]; exact fun h => hx.1 (h ▸ C.m_mem_verts j0))
                · by_cases hN_nb : T_next.IsNbB
                  · -- Subcase 4b: T_next is also IsNbB → chain_wrap around proc_nbB_tail
                    have he1_N : T_next.root.entry1 = v := by rw [hrt_N, Comp.entry1, hv_m0]
                    have he2_N : T_next.root.entry2 = μ₁.val v := by rw [← Comp.mu1_entry1, he1_N]
                    have hlt_mu_N : p.rank T_next.root.entry1 (μ.val T_next.root.entry1) <
                        p.rank T_next.root.entry1 (C.w jlast) := by
                      rw [he1_N, hv_m0]
                      have hprevN : C_next.prev ⟨0, by omega⟩ = ⟨C_next.L - 1, by omega⟩ := by
                        ext; simp [CycleData.prev]
                      rw [C_next.mu_m, hprevN]; exact hm0_lt_N
                    have hlt_mu1_N : p.rank T_next.root.entry1 (C.w jlast) <
                        p.rank T_next.root.entry1 T_next.root.entry2 := by
                      rw [he1_N, he2_N]; exact hvu_out
                    obtain ⟨k, M', hkP, hkr, hM'_acc, hM'_CV, _, hM'_fr⟩ :=
                      chain_wrap C hstab₁ hstab hM hdisj_CN hv_inN hmv_inN hM_e2 hC_mu1 hm0_lt (Or.inl hM_e1)
                        hadj_out hv_ne (hN_mu1 v hv_inN) hvu_out (P := fun k => k + 3 ≤ 3 * T_next.totalLen)
                        (fun M_mid hMid_acc _ hMid_v hMid_mv hMid_in => by
                          obtain ⟨k', Mo, hkro, hMo_acc, hbk', hMo_N, hMo_wl, hMo_fr⟩ :=
                            proc_nbB_tail hstab₁ hstab T_next hval_N hN_nb
                              (fun Tx hTx hlt hne hnot Mx hMx h1 h2 h3 => by
                                obtain ⟨hx, Mx', hkrx, haccx, _, hb5, _, _, hmux, hfrx⟩ :=
                                  ih Tx (by omega) hTx hMx h1 h2 h3
                                exact ⟨hx, Mx', hkrx, haccx, hb5 hne hnot, hmux, hfrx⟩)
                              (Finset.disjoint_left.mp hdisj_CN (C.w_mem_verts jlast))
                              hMid_acc (he1_N.symm ▸ hMid_v) (he2_N.symm ▸ hMid_mv)
                              (fun x hx h1 h2 => by
                                rw [hMid_in x hx (he1_N ▸ h1) (he2_N ▸ h2), hN_mu1 x hx])
                              (he1_N.symm ▸ hadj_out) hlt_mu_N hlt_mu1_N
                          exact ⟨k', Mo, hbk', hkro, hMo_acc, hMo_N, hMo_wl, hMo_fr⟩)
                    refine ⟨C.L + k + 1, M', hkr, hM'_acc, ?_, fun _ hnot => False.elim (hnot ⟨rfl, huv_mu⟩), ?_, ?_, ?_, ?_⟩
                    · rw [hTlen]; omega
                    · intro _ _; rw [hTlen]; omega
                    · intro _ _; rw [hTlen]; omega
                    · intro x hx; rw [hTverts] at hx; exact hM'_CV x hx
                    · intro x hx; rw [hTverts, Finset.mem_union, not_or] at hx
                      exact hM'_fr x hx.1 hx.2 (by rw [hM_e1]; exact fun h => hx.1 (h ▸ C.m_mem_verts j0))
                  · -- Subcase 4c: T_next is non-leaf and ¬IsNbB → proc_cycle_general on C + ih T_next (with +5)
                    let holes : Finset (Fin C.L) := {j0}
                    have hholes_c : holes.card = 1 := Finset.card_singleton j0
                    let ch_m : Fin C.L → Finset α := fun _ => ∅
                    let ch_w : Fin C.L → Finset α := fun i => if i = jlast then {v} else ∅
                    have hall_eq : Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w = {v} := by
                      ext z
                      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
                        Finset.mem_singleton, ch_m, ch_w, Finset.notMem_empty, exists_false, false_or]
                      constructor
                      · rintro ⟨a, ha⟩
                        split_ifs at ha with h
                        · exact Finset.mem_singleton.mp ha
                        · exact False.elim (Finset.notMem_empty z ha)
                      · rintro rfl
                        exact ⟨jlast, by simp⟩
                    have hwt2_ne : ((ch_w jlast).filter (fun w => p.rank (C.w jlast) w < p.rank (C.w jlast) (C.m j0))).Nonempty :=
                      ⟨v, Finset.mem_filter.mpr ⟨by simp [ch_w], huv_mu⟩⟩
                    have hdisj_r : Disjoint (Comp.cycle C).verts T_next.root.verts :=
                      Finset.disjoint_of_subset_right T_next.root_verts_sub hdisj_CN
                    have hwl_lt : p.rank (C.w jlast) (C.m jlast) < p.rank (C.w jlast) v := by
                      have h1 := (CompTree.edge_props hstab₁ hstab hdisj_r (C.w_mem_verts jlast)
                        (Comp.isEntry_mem hv_ent).1 hadj_out hvu_out).1
                      rw [C.mu1_w] at h1; exact h1
                    obtain ⟨M₁, hkr₁, hM₁_acc, hM₁_C, hM₁_ch, hM₁_fr⟩ :=
                      proc_cycle_general C hstab₁ hstab hM holes (Finset.mem_singleton_self j0)
                        (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact ⟨hM_e1, hM_e2⟩)
                        (fun j hj => hC_mu1 j (by
                          have hne : j ≠ j0 := fun h => hj (h ▸ Finset.mem_singleton_self j0)
                          have : j.val ≠ 0 := fun h => hne (Fin.ext h); omega))
                        ch_m ch_w (fun _ _ _ => Finset.disjoint_empty_left _)
                        (fun i j hij => by
                          dsimp only [ch_w]
                          split_ifs with h1 h2
                          · exact False.elim (hij (h1.trans h2.symm))
                          · exact Finset.disjoint_empty_right _
                          · exact Finset.disjoint_empty_left _
                          · exact Finset.disjoint_empty_left _)
                        (fun _ _ => Finset.disjoint_empty_left _)
                        (fun z hz => by
                          rw [hall_eq, Finset.mem_singleton] at hz; subst hz
                          exact ⟨Finset.disjoint_right.mp hdisj_CN hv_inN, Finset.disjoint_right.mp hdisj_CN hmv_inN⟩)
                        (fun a ha b hb hne => by
                          rw [hall_eq, Finset.mem_singleton] at ha hb; subst ha; subst hb; exact False.elim (hne rfl))
                        (fun _ _ hv => by simp [ch_m] at hv)
                        (fun i z hz => by
                          dsimp only [ch_w] at hz; split_ifs at hz with hi
                          · subst hi; rw [Finset.mem_singleton.mp hz]
                            exact ⟨hadj_out, hv_ne, hN_mu1 v hv_inN, hwl_lt, hvu_out⟩
                          · simp at hz)
                    have hM₁_v : M₁.val v = v ∧ M₁.val (μ₁.val v) = μ₁.val v :=
                      hM₁_ch v (hall_eq ▸ Finset.mem_singleton_self v)
                    have ⟨hM₁_e1, hM₁_e2⟩ := Comp.entry_single_of_pair hv_ent hM₁_v.1 hM₁_v.2
                    have hM₁_Nrest : ∀ x ∈ T_next.verts, x ≠ T_next.root.entry1 → x ≠ T_next.root.entry2 → M₁.val x = μ₁.val x := by
                      intro x hx h1 h2
                      have hxne : x ≠ v ∧ x ≠ μ₁.val v := by
                        rcases (T_next.root.isEntry_iff v).mp hv_ent with rfl | rfl
                        · exact ⟨h1, T_next.root.mu1_entry1 ▸ h2⟩
                        · exact ⟨h2, T_next.root.mu1_entry2 ▸ h1⟩
                      rw [hM₁_fr x (Finset.disjoint_right.mp hdisj_CN hx) (fun z hz => by
                        rw [hall_eq, Finset.mem_singleton] at hz; subst hz; exact hxne), hN_mu1 x hx]
                    obtain ⟨hx, M₂, hkr₂, hM₂_acc, _, hb5, _, _, hM₂_N, hM₂_fr⟩ :=
                      ih T_next hN_len_le hval_N hM₁_acc hM₁_e1 hM₁_e2 hM₁_Nrest
                    have hbx := hb5 hN_leaf hN_nb
                    have hkr₁' : KReachableIn G p.rank 1 (3 * C.L + 1) M M₁ := by
                      have hc : (Finset.univ.biUnion ch_m ∪ Finset.univ.biUnion ch_w).card + 3 * C.L - holes.card - 1 +
                          (if ((ch_w jlast).filter (fun w => p.rank (C.w jlast) w < p.rank (C.w jlast) (C.m j0))).Nonempty then 2 else 0) =
                          3 * C.L + 1 := by
                        rw [hall_eq, Finset.card_singleton, hholes_c, if_pos hwt2_ne]; omega
                      exact hc ▸ hkr₁
                    have hTlen_ge6 : 6 ≤ C.L + T_next.totalLen := by
                      cases hTn : T_next with
                      | node cN csN =>
                        rw [hTn] at hrt_N hN_leaf hval_N
                        dsimp only [CompTree.root, CompTree.ch] at hrt_N hN_leaf
                        subst hrt_N
                        cases csN with
                        | nil => exact False.elim (hN_leaf rfl)
                        | cons eN restN =>
                          rcases eN with ⟨uN, vN, tN⟩
                          simp only [CompTree.Valid, CompTree.Valid.ValidList] at hval_N
                          have htN := CompTree.totalLen_ge_two tN hval_N.2.2.2.2.2.2.1
                          simp only [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len]; omega
                    refine ⟨3 * C.L + 1 + hx, M₂, kReachableIn_trans hkr₁' hkr₂, hM₂_acc, ?_,
                      fun _ hnot => False.elim (hnot ⟨rfl, huv_mu⟩), ?_, ?_, ?_, ?_⟩
                    · rw [hTlen]; omega
                    · intro _ hle5; rw [hTlen] at hle5; omega
                    · intro hle5 _; rw [hTlen] at hle5; omega
                    · intro x hx'; rw [hTverts, Finset.mem_union] at hx'
                      rcases hx' with hxC | hxN
                      · rw [hM₂_fr x (Finset.disjoint_left.mp hdisj_CN hxC), hM₁_C x hxC]
                      · exact hM₂_N x hxN
                    · intro x hx'; rw [hTverts, Finset.mem_union, not_or] at hx'
                      rw [hM₂_fr x hx'.2, hM₁_fr x hx'.1 (fun z hz => by
                        rw [hall_eq, Finset.mem_singleton] at hz; subst hz
                        exact ⟨fun h => hx'.2 (h ▸ hv_inN), fun h => hx'.2 (h ▸ hmv_inN)⟩)]
          · -- Case 3: Non-leaf cycle, ¬IsNbB → run_cycle_with_children with holes = {0}
            simp only [CompTree.Valid] at hvalid
            rcases hvalid with ⟨_, hdisj, hvl⟩
            have hcs_pos : 1 ≤ cs.length := List.length_pos_of_ne_nil hcs_nil
            have hdesc : ∀ x ∈ CompTree.verts.vertsList cs, M.val x = μ₁.val x := fun x hx =>
              hM_rest x (Finset.mem_union_right _ hx)
                (fun h => Finset.disjoint_right.mp hdisj hx (h ▸ C.m_mem_verts j0))
                (fun h => Finset.disjoint_right.mp hdisj hx (h ▸ C.w_mem_verts j0))
            let holes : Finset (Fin C.L) := {j0}
            have hholes_c : holes.card = 1 := Finset.card_singleton j0
            obtain ⟨H, M', hkr, hM'_acc, hbH, hM'_V, hM'_fr⟩ :=
              run_cycle_with_children hstab₁ hstab C cs hdisj hvl hM holes (Finset.mem_singleton_self j0)
                (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact ⟨hM_e1, hM_e2⟩)
                (fun j hj => hM_rest (C.m j) (Finset.mem_union_left _ (C.m_mem_verts j))
                  (fun h => hj (Finset.mem_singleton.mpr (C.hm_inj h))) (C.m_ne_w hstab₁ hstab j j0))
                hdesc hchild_ih
            have hbound5 : cs.length + 3 * C.L - holes.card - 1 +
                (if ((targetsOf (C.w jlast) cs).filter (fun v => p.rank (C.w jlast) v < p.rank (C.w jlast) (C.m j0))).Nonempty then 2 else 0) +
                H + 5 ≤ 3 * (CompTree.node (.cycle C) cs).totalLen := by
              simp only [CompTree.totalLen, Comp.len]
              by_cases hw : ((targetsOf (C.w jlast) cs).filter (fun v => p.rank (C.w jlast) v < p.rank (C.w jlast) (C.m j0))).Nonempty
              · simp only [hw, ↓reduceIte]
                have hcs2 : 2 ≤ cs.length := by
                  by_contra hlt; push_neg at hlt
                  have hlen1 : cs.length = 1 := by omega
                  rcases List.length_eq_one_iff.mp hlen1 with ⟨⟨u, v, t⟩, rfl⟩
                  rcases hw with ⟨v', hv'⟩
                  rcases Finset.mem_filter.mp hv' with ⟨hvt, hrank⟩
                  rcases mem_targetsOf.mp hvt with ⟨t', hmem'⟩
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
                  rcases hmem' with ⟨hu, hv, _⟩
                  exact hnb ⟨hu.symm, hu ▸ hv ▸ hrank⟩
                omega
              · simp only [hw, ↓reduceIte]; omega
            dsimp only [jlast, j0] at hbound5
            refine ⟨_, M', hkr, hM'_acc, by omega, fun _ _ => hbound5, fun _ _ => hbound5, fun _ h => False.elim (hnb h), hM'_V, hM'_fr⟩

/-- Root tree handler: handles any valid root tree `T` whose root component is a submatching of
`μ₁` with entry pair single and all descendant vertices in `μ₁`, achieving `h + 4 ≤ 3 * T.totalLen`
(equivalently `2 * h + 8 ≤ 3 * T.verts.card`), and `h + 5 ≤ 3 * T.totalLen` whenever
`3 ≤ T.totalLen ≤ 5`. -/
private theorem proc_root
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (T : CompTree p μ₁ μ) (hvalid : T.Valid)
    {M : Matching α} (hM : IsAcceptable G M)
    (hsub_root : ∀ x ∈ T.root.verts, M.val x = x ∨ M.val x = μ₁.val x)
    (hM_e1 : M.val T.root.entry1 = T.root.entry1)
    (hM_e2 : M.val T.root.entry2 = T.root.entry2)
    (hdesc : ∀ x ∈ CompTree.verts.vertsList T.ch, M.val x = μ₁.val x) :
    ∃ h M', KReachableIn G p.rank 1 h M M' ∧ IsAcceptable G M' ∧
      h + 4 ≤ 3 * T.totalLen ∧
      (3 ≤ T.totalLen → T.totalLen ≤ 5 → h + 5 ≤ 3 * T.totalLen) ∧
      (∀ x ∈ T.verts, M'.val x = μ.val x) ∧
      (∀ x, x ∉ T.verts → M'.val x = M.val x) := by
  cases T with
  | node c cs =>
    cases c with
    | static x hx heq =>
      have hrest : ∀ z ∈ (CompTree.node (.static x hx heq) cs).verts,
          z ≠ (CompTree.node (.static x hx heq) cs).root.entry1 →
          z ≠ (CompTree.node (.static x hx heq) cs).root.entry2 → M.val z = μ₁.val z := by
        intro z hz h1 h2
        simp only [CompTree.verts, Comp.verts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl) | hzcs
        · exact False.elim (h1 rfl)
        · exact False.elim (h2 rfl)
        · exact hdesc z hzcs
      obtain ⟨h, M', hkr, hacc, hb4, _, hb5s, _, hmu, hfr⟩ :=
        proc_subtree hstab₁ hstab (CompTree.node (.static x hx heq) cs).totalLen (CompTree.node (.static x hx heq) cs)
          (le_refl _) hvalid hM hM_e1 hM_e2 hrest
      exact ⟨h, M', hkr, hacc, hb4, hb5s, hmu, hfr⟩
    | cycle C =>
      have hL := C.hL
      let j0 : Fin C.L := ⟨0, by omega⟩
      dsimp only [CompTree.root, Comp.entry1, Comp.entry2, CompTree.ch] at hsub_root hM_e1 hM_e2 hdesc
      let holes : Finset (Fin C.L) := Finset.univ.filter (fun j => M.val (C.m j) = C.m j)
      have h0_hole : j0 ∈ holes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_e1⟩
      have hholes : ∀ j ∈ holes, M.val (C.m j) = C.m j ∧ M.val (C.w j) = C.w j := by
        intro j hj
        have hmj : M.val (C.m j) = C.m j := (Finset.mem_filter.mp hj).2
        refine ⟨hmj, ?_⟩
        rcases hsub_root (C.w j) (C.w_mem_verts j) with hw | hw
        · exact hw
        · exfalso; rw [C.mu1_w] at hw
          have h1 : M.val (C.m j) = C.w j := by rw [← hw, M.2]
          exact C.m_ne_w hstab₁ hstab j j (hmj.symm.trans h1)
      have hnonholes : ∀ j : Fin C.L, j ∉ holes → M.val (C.m j) = C.w j := by
        intro j hj
        have hne : M.val (C.m j) ≠ C.m j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact (hsub_root (C.m j) (C.m_mem_verts j)).resolve_left hne
      by_cases hholes1 : holes.card = 1
      · -- Single hole {0}: use proc_subtree directly
        have hholes_eq : holes = {j0} :=
          (Finset.eq_singleton_iff_unique_mem.mpr ⟨h0_hole, fun j hj => by
            have := Finset.card_le_one.mp (le_of_eq hholes1) j hj j0 h0_hole; exact this⟩)
        have hrest : ∀ z ∈ (CompTree.node (.cycle C) cs).verts,
            z ≠ C.m j0 → z ≠ C.w j0 → M.val z = μ₁.val z := by
          intro z hz h1 h2
          simp only [CompTree.verts, Comp.verts, Finset.mem_union] at hz
          rcases hz with hzC | hzcs
          · rcases (C.mem_verts_iff z).mp hzC with ⟨j, rfl⟩ | ⟨j, rfl⟩
            · have hjnot : j ∉ holes := by rw [hholes_eq, Finset.mem_singleton]; exact fun h => h1 (h ▸ rfl)
              exact hnonholes j hjnot
            · have hjnot : j ∉ holes := by rw [hholes_eq, Finset.mem_singleton]; exact fun h => h2 (h ▸ rfl)
              have hm := hnonholes j hjnot
              rw [C.mu1_w, ← hm, M.2]
          · exact hdesc z hzcs
        obtain ⟨h, M', hkr, hacc, hb4, _, hb5s, _, hmu, hfr⟩ :=
          proc_subtree hstab₁ hstab (CompTree.node (.cycle C) cs).totalLen (CompTree.node (.cycle C) cs)
            (le_refl _) hvalid hM hM_e1 hM_e2 hrest
        exact ⟨h, M', hkr, hacc, hb4, hb5s, hmu, hfr⟩
      · have hholes_ge2 : 2 ≤ holes.card := by
          have hpos : 1 ≤ holes.card := Finset.card_pos.mpr ⟨j0, h0_hole⟩; omega
        by_cases hcs_nil : cs = []
        · -- Multi-hole leaf root cycle: cycle_unravel_leaf_multi
          subst hcs_nil
          have hverts_eq : (CompTree.node (.cycle C) []).verts = C.verts := by
            simp [CompTree.verts, CompTree.verts.vertsList, Comp.verts]
          obtain ⟨M', hkr, hacc, hmu, hfr⟩ :=
            cycle_unravel_leaf_multi C hstab₁ hstab hM hM_e1 hM_e2 (fun j _ => by
              by_cases hj : j ∈ holes
              · exact Or.inr (hholes j hj)
              · exact Or.inl (hnonholes j hj))
          refine ⟨C.L, M', hkr, hacc, ?_, ?_, fun x hx => hmu x (hverts_eq ▸ hx), fun x hx => hfr x (hverts_eq ▸ hx)⟩
          · simp [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len]; omega
          · intro h3 _; simp [CompTree.totalLen, CompTree.totalLen.lenList, Comp.len] at h3 ⊢; omega
        · -- Multi-hole non-leaf root cycle
          let jlast : Fin C.L := ⟨C.L - 1, by omega⟩
          let wt2 := (targetsOf (C.w jlast) cs).filter (fun v => p.rank (C.w jlast) v < p.rank (C.w jlast) (C.m j0))
          by_cases hsp : holes.card = 2 ∧ cs.length = 1 ∧ wt2.Nonempty ∧
              (CompTree.node (.cycle C) cs).totalLen ≤ 5
          · rcases hsp with ⟨hh2, hcs1, hwt2, hle5⟩
            have hnb : (CompTree.node (.cycle C) cs).IsNbB := by
              rcases List.length_eq_one_iff.mp hcs1 with ⟨⟨u, v, t⟩, rfl⟩
              rcases hwt2 with ⟨v', hv'⟩
              rcases Finset.mem_filter.mp hv' with ⟨hvt, hrank⟩
              rcases mem_targetsOf.mp hvt with ⟨t', hmem'⟩
              simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
              rcases hmem' with ⟨hu, hv, _⟩
              exact ⟨hu.symm, hu ▸ hv ▸ hrank⟩
            obtain ⟨j1, hj1_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0_hole, hh2]; omega : 0 < (holes.erase j0).card)
            have hj1_ne : j1 ≠ j0 := (Finset.mem_erase.mp hj1_er).1
            have hj1_mem : j1 ∈ holes := (Finset.mem_erase.mp hj1_er).2
            have hholes_pair : ∀ j ∈ holes, j = j0 ∨ j = j1 := fun j hj => by
              by_cases h0j : j = j0
              · exact Or.inl h0j
              · right
                have h1c : (holes.erase j0).card ≤ 1 := by rw [Finset.card_erase_of_mem h0_hole, hh2]
                exact Finset.card_le_one.mp h1c j (Finset.mem_erase.mpr ⟨h0j, hj⟩) j1 hj1_er
            have ⟨hMm1, hMw1⟩ := hholes j1 hj1_mem
            have hadj1 : G.Adj (C.m j1) (C.w j1) := by
              rw [← C.mu1_m j1]
              exact (hstab₁.1 (C.m j1)).resolve_left (C.mu1_m j1 ▸ C.m_ne_w hstab₁ hstab j1 j1).symm
            obtain ⟨M₁, hkr1, hM₁_acc, hM₁m1, hM₁w1, _, _, hM₁_fr⟩ :=
              step_frame p hM hadj1 (by rw [hMm1]; exact C.m_ne_w hstab₁ hstab j1 j1)
                (by rw [hMm1]; exact p.rank_lt_self hadj1)
                (by rw [hMw1]; exact p.rank_lt_self hadj1.symm)
            have hM₁_e1 : M₁.val (C.m j0) = C.m j0 := by
              rw [hM₁_fr (C.m j0) (fun h => hj1_ne (C.hm_inj h).symm) (C.m_ne_w hstab₁ hstab j0 j1)
                (by rw [hMm1]; exact fun h => hj1_ne (C.hm_inj h).symm) (by rw [hMw1]; exact C.m_ne_w hstab₁ hstab j0 j1), hM_e1]
            have hM₁_e2 : M₁.val (C.w j0) = C.w j0 := by
              rw [hM₁_fr (C.w j0) (C.m_ne_w hstab₁ hstab j1 j0).symm (fun h => hj1_ne (C.hw_inj h).symm)
                (by rw [hMm1]; exact (C.m_ne_w hstab₁ hstab j1 j0).symm) (by rw [hMw1]; exact fun h => hj1_ne (C.hw_inj h).symm), hM_e2]
            have hM₁_rest : ∀ z ∈ (CompTree.node (.cycle C) cs).verts,
                z ≠ C.m j0 → z ≠ C.w j0 → M₁.val z = μ₁.val z := by
              intro z hz h1 h2
              by_cases hzm : z = C.m j1
              · rw [hzm, hM₁m1, C.mu1_m]
              · by_cases hzw : z = C.w j1
                · rw [hzw, hM₁w1, C.mu1_w]
                · rw [hM₁_fr z hzm hzw (by rw [hMm1]; exact hzm) (by rw [hMw1]; exact hzw)]
                  simp only [CompTree.verts, Comp.verts, Finset.mem_union] at hz
                  rcases hz with hzC | hzcs
                  · rcases (C.mem_verts_iff z).mp hzC with ⟨j, rfl⟩ | ⟨j, rfl⟩
                    · have hjnot : j ∉ holes := fun hj => (hholes_pair j hj).elim (fun h => h1 (h ▸ rfl)) (fun h => hzm (h ▸ rfl))
                      exact hnonholes j hjnot
                    · have hjnot : j ∉ holes := fun hj => (hholes_pair j hj).elim (fun h => h2 (h ▸ rfl)) (fun h => hzw (h ▸ rfl))
                      have hm := hnonholes j hjnot
                      rw [C.mu1_w, ← hm, M.2]
                  · exact hdesc z hzcs
            obtain ⟨hs, M', hkrs, hacc', _, _, _, hb6, hmu', hfr'⟩ :=
              proc_subtree hstab₁ hstab (CompTree.node (.cycle C) cs).totalLen (CompTree.node (.cycle C) cs)
                (le_refl _) hvalid hM₁_acc hM₁_e1 hM₁_e2 hM₁_rest
            have h6 := hb6 hle5 hnb
            refine ⟨1 + hs, M', kReachableIn_trans hkr1 hkrs, hacc', by omega, fun _ _ => by omega, hmu', fun x hx => ?_⟩
            rw [hfr' x hx]
            have hxC : x ∉ C.verts := fun h => hx (Finset.mem_union_left _ h)
            exact hM₁_fr x (fun h => hxC (h ▸ C.m_mem_verts j1)) (fun h => hxC (h ▸ C.w_mem_verts j1))
              (by rw [hMm1]; exact fun h => hxC (h ▸ C.m_mem_verts j1))
              (by rw [hMw1]; exact fun h => hxC (h ▸ C.w_mem_verts j1))
          · simp only [CompTree.Valid] at hvalid
            rcases hvalid with ⟨_, hdisj, hvl⟩
            have hcs_pos : 1 ≤ cs.length := List.length_pos_of_ne_nil hcs_nil
            obtain ⟨H, M', hkr, hacc, hbH, hmu, hfr⟩ :=
              run_cycle_with_children hstab₁ hstab C cs hdisj hvl hM holes h0_hole hholes hnonholes hdesc
                (fun e he Mc hMc h1 h2 h3 => by
                  rcases e with ⟨u, v, t⟩
                  have ht_val := (CompTree.validList_mem hvl he).2.2.2.2
                  obtain ⟨hc, Mc', hkrc, haccc, hb4, _, _, _, hmuc, hfrc⟩ :=
                    proc_subtree hstab₁ hstab t.totalLen t (le_refl _) ht_val hMc h1 h2 h3
                  exact ⟨hc, Mc', hkrc, haccc, hb4, hmuc, hfrc⟩)
            refine ⟨_, M', hkr, hacc, ?_, ?_, hmu, hfr⟩
            · simp only [CompTree.totalLen, Comp.len]; split_ifs <;> omega
            · intro _ hle5
              by_cases hwt2 : wt2.Nonempty
              · have hgt : 3 ≤ holes.card ∨ 2 ≤ cs.length := by
                  by_contra hlt; push_neg at hlt
                  exact hsp ⟨by omega, by omega, hwt2, hle5⟩
                dsimp only [wt2, jlast, j0] at hwt2 ⊢
                simp only [CompTree.totalLen, Comp.len, hwt2, ↓reduceIte]
                rcases hgt with h3 | h2 <;> omega
              · dsimp only [wt2, jlast, j0] at hwt2 ⊢
                simp only [CompTree.totalLen, Comp.len, hwt2, ↓reduceIte]; omega

end TreeExecution

end Roommates.Convergence.TargetUpper

namespace Roommates.Convergence.TargetExactAll

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target
open Roommates.Convergence.TargetUpper

/-- Primary entry vertex of a component (vertex `x` for a static pair, `C.m 0` for a cycle). -/
def compEntry1 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α} :
    Comp p μ₁ μ → α
  | .static x _ _ => x
  | .cycle C => C.m ⟨0, by have := C.hL; omega⟩

/-- Second entry vertex of a component (`μ₁ x` for a static pair, `C.w 0` for a cycle). -/
def compEntry2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α} :
    Comp p μ₁ μ → α
  | .static x _ _ => μ₁.val x
  | .cycle C => C.w ⟨0, by have := C.hL; omega⟩

/-- Root tree execution: every valid root tree `T` whose root component is a submatching of `μ₁`
with entry pair single and all descendant vertices in `μ₁` finishes in `h` moves touching only
`T.verts`, with `h + 4 ≤ 3 * T.totalLen`, and `h + 5 ≤ 3 * T.totalLen` whenever
`3 ≤ T.totalLen ≤ 5`. -/
theorem proc_root_matched
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G} {μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (T : CompTree p μ₁ μ) (hvalid : T.Valid)
    {M : Matching α} (hM : IsAcceptable G M)
    (hsub_root : ∀ x ∈ T.root.verts, M.val x = x ∨ M.val x = μ₁.val x)
    (hM_e1 : M.val (compEntry1 T.root) = compEntry1 T.root)
    (hM_e2 : M.val (compEntry2 T.root) = compEntry2 T.root)
    (hdesc : ∀ x ∈ CompTree.verts.vertsList T.ch, M.val x = μ₁.val x) :
    ∃ h M', KReachableIn G p.rank 1 h M M' ∧ IsAcceptable G M' ∧
      h + 4 ≤ 3 * T.totalLen ∧
      (3 ≤ T.totalLen → T.totalLen ≤ 5 → h + 5 ≤ 3 * T.totalLen) ∧
      (∀ x ∈ T.verts, M'.val x = μ.val x) ∧
      (∀ x, x ∉ T.verts → M'.val x = M.val x) :=
  proc_root hstab₁ hstab T hvalid hM hsub_root hM_e1 hM_e2 hdesc

end Roommates.Convergence.TargetExactAll
