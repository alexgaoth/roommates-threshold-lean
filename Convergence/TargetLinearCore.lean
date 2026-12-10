import Convergence.BipartiteK1TargetCore
import Convergence.BipartiteK1TargetFire
import Convergence.BipartiteK1Target

/-!
# Linear Phase 1 BFS-fire traversal for target 1-stable reachability

## What is known
- From each acceptable matching on a graph with a stable matching SOME `1`-stable matching is
  reached: the theorem of Diamantoudi, Miyagawa and Xue; in this library with a count of at
  most `Fintype.card α` moves: `Convergence.NearestStable`, whose header lists the known bounds
  to some stable matching.
- Earlier modules of this library (`Convergence.BipartiteK1TargetCore`,
  `Convergence.BipartiteK1TargetFire`, `Convergence.BipartiteK1Target`): from a submatching of a
  `1`-stable matching `μ₁`, a `1`-stable target `μ` is reached exactly when a reachability condition
  in the directed graph `dEdgeStep` holds (after the jealousy graph of M. Hoffman, D. Moeller and
  R. Paturi, "Jealousy graphs: structure and complexity of decentralized stable matching",
  Definition 10 and Lemma 16), with the upper bounds `Fintype.card α ^ 2 / 4 + Fintype.card α / 2`
  for phase 1 and `Fintype.card α ^ 2 / 4 + Fintype.card α` in total. The square came from one
  pass over the directed graph for each backward cycle.
- M. Hoefer and L. Wagner, "Matching dynamics with constraints" (`arXiv:1409.4304`; Theorems 2
  and 3 in the numbers of its PDF): a polynomial bound on the number of moves to each state
  that is reached, for correlated preferences; for strict preferences in general the
  question "is this stable matching reached" is hard there, and no bound on the number of
  moves is given.
- No earlier linear upper bound on the number of moves to a GIVEN stable matching that is
  reached was found in a search made for this file (not in Lean).

## What is in Lean
- `phase1_linear_of_diff`: single-pass BFS-fire traversal in `D(μ₁)` with cycle-endangerment
  handling on any finite simple graph `G` with strict preference profile `p : GraphProfile G`.
  From any submatching `subMatching μ₁ hA` of a `1`-stable matching `μ₁` whose missing vertices `A`
  `dReach`-cover every matched vertex differing between `μ₁` and a `1`-stable target `μ`, reaches
  a submatching `subMatching μ₁ hA_fin` with `NoBWCycle p (subMatching μ₁ hA_fin) μ` in at most
  `3 * Fintype.card α / 2` `1`-blocking moves (an upper bound).
- `kReachable_linear_of_submatching_kStable`: combines `phase1_linear_of_diff` (at most
  `3 * n / 2` moves) with `acyclic_unraveling` from `Convergence.BipartiteK1TargetCore` (at most
  `n / 2` moves) to prove that from any submatching `μ₀` of a `1`-stable matching `μ₁`, any
  reachable `1`-stable target `μ` is reached in at most `2 * Fintype.card α` `1`-blocking moves
  (an upper bound), on any finite simple graph (complete or incomplete, bipartite or non-bipartite).

## What is not in Lean
- Lower bounds on the worst-case shortest `1`-blocking path length from a submatching of a
  `1`-stable matching to a reachable `1`-stable target (an explicit computed family reaches
  `(3 / 2) * n - 5` moves; computed, not in Lean).
- Weak preferences (ties), higher thresholds `k ≥ 2`, and best-blocking-pair dynamics.

## Limits
- Applies to finite simple graphs with strict acceptable rankings (`GraphProfile G`, no ties)
  and ordinary blocking-pair stability (`k = 1`).
- Requires the starting matching `μ₀` to be a submatching of some `1`-stable matching `μ₁`.
  General acceptable starts under universal reachability are treated in `Convergence.TargetLinear`.
-/

namespace Roommates.Convergence.TargetLinear

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

section Phase1Linear

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem bwStep_det {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {M μ : Matching α} {x y₁ y₂ : α}
    (h₁ : bwStep p M μ x y₁) (h₂ : bwStep p M μ x y₂) : y₁ = y₂ := by
  rw [← h₁.2.2, ← h₂.2.2]

omit [DecidableEq α] in
private theorem bwCycle_orbit_back {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {M μ : Matching α} {u z : α}
    (hu : Relation.TransGen (bwStep p M μ) u u)
    (huz : Relation.TransGen (bwStep p M μ) u z) :
    Relation.TransGen (bwStep p M μ) z u := by
  have hstep : ∀ {a b : α}, Relation.TransGen (bwStep p M μ) a a → bwStep p M μ a b →
      Relation.TransGen (bwStep p M μ) b a ∧ Relation.TransGen (bwStep p M μ) b b := by
    intro a b haa hab
    have hba : Relation.TransGen (bwStep p M μ) b a := by
      cases haa using Relation.TransGen.head_induction_on with
      | single h => rw [bwStep_det p hab h]; exact Relation.TransGen.single h
      | head h hca _ => rwa [bwStep_det p hab h]
    exact ⟨hba, Relation.TransGen.tail hba hab⟩
  induction huz using Relation.TransGen.head_induction_on with
  | single h => exact (hstep hu h).1
  | head h _ ih =>
    obtain ⟨hba, hbb⟩ := hstep hu h
    exact Relation.TransGen.trans (ih hbb) hba

omit [DecidableEq α] in
private theorem bwCycle_partner_not_cycle {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₁ μ : Matching α} {u : α}
    (hu : Relation.TransGen (bwStep p μ₁ μ) u u) :
    ¬ Relation.TransGen (bwStep p μ₁ μ) (μ₁.val u) (μ₁.val u) := by
  have hB : BSet p μ₁ μ (μ₁.val u) := by
    have hpred : ∃ c, bwStep p μ₁ μ c u := by
      cases hu with
      | single h => exact ⟨u, h⟩
      | tail _ h => exact ⟨_, h⟩
    rcases hpred with ⟨c, hc⟩
    have hmu : μ₁.val u = μ.val c := by rw [← hc.2.2, μ₁.2 (μ.val c)]
    rw [hmu]; exact hc.2.1
  intro hmu_cyc
  have hW : WSet p μ₁ μ (μ₁.val u) := by
    cases hmu_cyc using Relation.TransGen.head_induction_on with
    | single h => exact h.1
    | head h _ _ => exact h.1
  unfold WSet at hW; unfold BSet at hB; omega

omit [DecidableEq α] in
private theorem bwCycle_matched_local {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {M μ : Matching α} (hstab : IsKStable G p.rank 1 μ) {u : α}
    (hu : Relation.TransGen (bwStep p M μ) u u) :
    M.val u ≠ u ∧ M.val u ≠ μ.val u ∧ WSet p M μ u := by
  have hW : WSet p M μ u := by
    cases hu using Relation.TransGen.head_induction_on with
    | single h => exact h.1
    | head h _ _ => exact h.1
  have hne : M.val u ≠ μ.val u := by intro h; unfold WSet at hW; rw [h] at hW; omega
  have hfrom : ∀ {c : α}, bwStep p M μ c u → M.val u ≠ u := by
    intro c hc h
    have hr := rank_le_self_of_acc p hstab.1 (μ.val c)
    have h1 := hc.2.1; unfold BSet at h1
    have hmc : M.val (μ.val c) = μ.val c := by
      rw [← hc.2.2, M.2 (μ.val c)] at h
      exact h.symm
    rw [hmc] at h1; omega
  have hns : M.val u ≠ u := by
    cases hu with
    | single hc => exact hfrom hc
    | tail _ hc => exact hfrom hc
  exact ⟨hns, hne, hW⟩

omit [DecidableEq α] in
private theorem bwCycle_has_pred_dEdgeStep {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₁ μ : Matching α} (hacc₁ : IsAcceptable G μ₁)
    (hstab : IsKStable G p.rank 1 μ) {u : α}
    (hu : Relation.TransGen (bwStep p μ₁ μ) u u) :
    ∃ c : α, dEdgeStep G p μ₁ u c ∧ Relation.TransGen (bwStep p μ₁ μ) u c ∧
      bwStep p μ₁ μ c u := by
  have hrev : ∀ {a b : α}, bwStep p μ₁ μ a b → μ₁.val a ≠ a → dEdgeStep G p μ₁ b a := by
    intro a b hab ha_ns
    have hb_ns : μ₁.val (μ.val a) ≠ μ.val a := by
      intro h; have hr := rank_le_self_of_acc p hstab.1 (μ.val a)
      have h1 := hab.2.1; unfold BSet at h1; rw [h] at h1; omega
    have hb_self : μ₁.val b ≠ b := by rw [← hab.2.2, μ₁.2 (μ.val a)]; exact hb_ns.symm
    have hmb : μ₁.val b = μ.val a := by rw [← hab.2.2, μ₁.2 (μ.val a)]
    have ha_ne_b : a ≠ b := by
      intro h; subst h; have h1 := hab.1; unfold WSet at h1; rw [hmb] at h1; omega
    have ha_ne_mb : a ≠ μ₁.val b := by
      rw [hmb]; intro h; have hr := rank_le_self_of_acc p hacc₁ a
      have h1 := hab.1; unfold WSet at h1; rw [← h] at h1; omega
    have hadj : G.Adj (μ.val a) a :=
      ((hstab.1 a).resolve_left (by rw [← hmb]; exact ha_ne_mb.symm)).symm
    exact ⟨hb_self, ha_ns, ha_ne_b, ha_ne_mb, μ.val a, Or.inr hmb.symm, a, Or.inl rfl, hadj, hab.1⟩
  cases hu with
  | single h =>
    exact False.elim ((hrev h (bwCycle_matched_local p hstab (Relation.TransGen.single h)).1).2.2.1 rfl)
  | tail huc hcu =>
    have hc_cyc := Relation.TransGen.head hcu huc
    exact ⟨_, hrev hcu (bwCycle_matched_local p hstab hc_cyc).1, huc, hcu⟩

private theorem bwCycle_subMatching_lift_local {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₁ μ : Matching α} {A : Finset α}
    (hA : IsMatchInv μ₁ A) (hstab : IsKStable G p.rank 1 μ) {u : α}
    (hu : Relation.TransGen (bwStep p (subMatching μ₁ hA) μ) u u) :
    u ∉ A ∧ μ₁.val u ∉ A ∧ Relation.TransGen (bwStep p μ₁ μ) u u := by
  let M := subMatching μ₁ hA
  have hnotA : ∀ {x : α}, Relation.TransGen (bwStep p M μ) x x → x ∉ A := by
    intro x hx hxA
    exact (bwCycle_matched_local p hstab hx).1 (subMatching_apply_mem hA hxA)
  have hstep : ∀ {x y : α}, Relation.TransGen (bwStep p M μ) x x →
      bwStep p M μ x y → bwStep p μ₁ μ x y := by
    intro x y hxx hxy
    have hxA : x ∉ A := hnotA hxx
    have hμxA : μ.val x ∉ A := by
      intro hmem
      have h1 := hxy.2.1; have hr := rank_le_self_of_acc p hstab.1 (μ.val x)
      unfold BSet at h1; rw [subMatching_apply_mem hA hmem] at h1; omega
    refine ⟨?_, ?_, ?_⟩
    · have := hxy.1; unfold WSet at this ⊢; rwa [subMatching_apply_not_mem hA hxA] at this
    · have := hxy.2.1; unfold BSet at this ⊢; rwa [subMatching_apply_not_mem hA hμxA] at this
    · rw [← subMatching_apply_not_mem hA hμxA]; exact hxy.2.2
  have hlift : ∀ {y : α}, Relation.TransGen (bwStep p M μ) u y →
      Relation.TransGen (bwStep p M μ) y u → Relation.TransGen (bwStep p μ₁ μ) u y := by
    intro y huy hyu
    induction huy with
    | single h => exact Relation.TransGen.single (hstep (Relation.TransGen.trans (Relation.TransGen.single h) hyu) h)
    | tail huz hzy ih =>
      have hzu := Relation.TransGen.head hzy hyu
      exact Relation.TransGen.tail (ih hzu) (hstep (Relation.TransGen.trans hzu huz) hzy)
  have huA := hnotA hu
  exact ⟨huA, fun h => huA (by simpa [μ₁.2 u] using (hA _ h).2), hlift hu hu⟩

omit [Fintype α] in
private theorem isMatchInv_union {μ₁ : Matching α} {S T : Finset α}
    (hS : IsMatchInv μ₁ S) (hT : IsMatchInv μ₁ T) : IsMatchInv μ₁ (S ∪ T) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact ⟨(hS x h).1, Finset.mem_union_left T (hS x h).2⟩
  · exact ⟨(hT x h).1, Finset.mem_union_right S (hT x h).2⟩

omit [Fintype α] in
private theorem isMatchInv_erase_pair {μ₁ : Matching α} {S : Finset α} {a : α}
    (hS : IsMatchInv μ₁ S) : IsMatchInv μ₁ ((S.erase a).erase (μ₁.val a)) := by
  intro x hx
  simp only [Finset.mem_erase] at hx ⊢
  refine ⟨(hS x hx.2.2).1, fun h => hx.2.1 (by rw [← μ₁.2 x, h, μ₁.2 a]),
    fun h => hx.1 (by rw [← μ₁.2 x, h]), (hS x hx.2.2).2⟩

omit [Fintype α] in
private theorem isMatchInv_pair {μ₁ : Matching α} {a : α} (ha : μ₁.val a ≠ a) :
    IsMatchInv μ₁ {a, μ₁.val a} := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact ⟨ha, Or.inr rfl⟩
  · refine ⟨fun h => ha ?_, Or.inl (μ₁.2 a)⟩
    rw [μ₁.2 a] at h; exact h.symm

omit [Fintype α] in
private theorem erase_pair_card {μ₁ : Matching α} {S : Finset α} {a : α}
    (hS : IsMatchInv μ₁ S) (ha : a ∈ S) :
    ((S.erase a).erase (μ₁.val a)).card + 2 = S.card := by
  have hne : μ₁.val a ≠ a := (hS a ha).1
  have hba : μ₁.val a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, (hS a ha).2⟩
  have h1 := Finset.card_erase_add_one hba
  have h2 := Finset.card_erase_add_one ha
  omega

private structure BfsInv {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ μ : Matching α) (A₀ V Q K : Finset α) : Prop where
  hV : IsMatchInv μ₁ V
  hQ : IsMatchInv μ₁ Q
  hK : IsMatchInv μ₁ K
  hdisj : Disjoint Q K
  hsubV : Q ∪ K ⊆ V
  hA0V : A₀ ⊆ V
  hclosed : ∀ u ∈ V, u ∉ Q → ∀ x, dEdgeStep G p μ₁ u x → x ∈ V
  hcyc : ∀ u : α, Relation.TransGen (bwStep p μ₁ μ) u u →
    (∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∉ V) ∨
    (∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∈ Q ∪ K)

private theorem bfs_step_case1 {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} {A₀ V Q K : Finset α} {a : α}
    (hinv : BfsInv p μ₁ μ A₀ V Q K) (ha : a ∈ Q)
    (hno : ∀ x, x ∉ V → ¬ dEdgeStep G p μ₁ a x) :
    let Q' := (Q.erase a).erase (μ₁.val a)
    let K' := K ∪ {a, μ₁.val a}
    BfsInv p μ₁ μ A₀ V Q' K' ∧ Q' ∪ K' = Q ∪ K ∧
    Q'.card + 2 = Q.card ∧ K'.card = K.card + 2 := by
  intro Q' K'
  have hne : μ₁.val a ≠ a := (hinv.hQ a ha).1
  have hbQ : μ₁.val a ∈ Q := (hinv.hQ a ha).2
  have haK : a ∉ K := Finset.disjoint_left.mp hinv.hdisj ha
  have hbK : μ₁.val a ∉ K := Finset.disjoint_left.mp hinv.hdisj hbQ
  have hunion : Q' ∪ K' = Q ∪ K := by
    ext x; simp only [Q', K', Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h1 : x = a <;> by_cases h2 : x = μ₁.val a <;> simp_all
  have hdisj' : Disjoint Q' K' := by
    rw [Finset.disjoint_left]
    intro x hxQ hxK
    simp only [Q', K', Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hxQ hxK
    rcases hxK with hxK | rfl | rfl
    · exact Finset.disjoint_left.mp hinv.hdisj hxQ.2.2 hxK
    · exact hxQ.2.1 rfl
    · exact hxQ.1 rfl
  have hclosed' : ∀ u ∈ V, u ∉ Q' → ∀ x, dEdgeStep G p μ₁ u x → x ∈ V := by
    intro u huV huQ' x hstep
    by_cases huQ : u ∈ Q
    · have hu_ab : u = a ∨ u = μ₁.val a := by
        by_contra h; push_neg at h
        exact huQ' (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, huQ⟩⟩)
      have hstep_a : dEdgeStep G p μ₁ a x := by
        rcases hu_ab with rfl | rfl
        · exact hstep
        · simpa [μ₁.2 a] using dEdgeStep_partner_left hstep
      by_contra hxV; exact hno x hxV hstep_a
    · exact hinv.hclosed u huV huQ x hstep
  have hKcard : K'.card = K.card + 2 := by
    have hdisj_p : Disjoint K {a, μ₁.val a} := by
      rw [Finset.disjoint_right]; intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_union_of_disjoint hdisj_p, Finset.card_pair hne.symm]
  refine ⟨⟨hinv.hV, isMatchInv_erase_pair hinv.hQ, isMatchInv_union hinv.hK (isMatchInv_pair hne),
    hdisj', by rw [hunion]; exact hinv.hsubV, hinv.hA0V, hclosed', ?_⟩,
    hunion, erase_pair_card hinv.hQ ha, hKcard⟩
  intro u hu; rw [hunion]; exact hinv.hcyc u hu

omit [DecidableEq α] in
private theorem new_neighbors_props {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ : Matching α} {V N : Finset α} {a : α}
    (hV : IsMatchInv μ₁ V) (hN : ∀ x, x ∈ N ↔ x ∉ V ∧ dEdgeStep G p μ₁ a x) :
    IsMatchInv μ₁ N ∧ Disjoint V N := by
  refine ⟨fun x hx => ?_, Finset.disjoint_right.mpr (fun x hx => ((hN x).mp hx).1)⟩
  have ⟨hxV, hstep⟩ := (hN x).mp hx
  refine ⟨hstep.2.1, (hN _).mpr ⟨fun h => hxV (by simpa [μ₁.2 x] using (hV _ h).2),
    dEdgeStep_partner_right hstep⟩⟩

private theorem bfs_step_case2a {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} {A₀ V Q K N : Finset α} {a : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁)
    (hinv : BfsInv p μ₁ μ A₀ V Q K) (ha : a ∈ Q)
    (hN : ∀ x, x ∈ N ↔ x ∉ V ∧ dEdgeStep G p μ₁ a x)
    (hno_end : ¬ ∃ w, (w = a ∨ w = μ₁.val a) ∧ Relation.TransGen (bwStep p μ₁ μ) w w ∧
      ∀ z, Relation.TransGen (bwStep p μ₁ μ) w z →
        z ∈ V ∧ z ∉ (Q.erase a).erase (μ₁.val a) ∧ z ∉ K) :
    let Q' := ((Q.erase a).erase (μ₁.val a)) ∪ N
    let V' := V ∪ N
    ∃ (hA : IsMatchInv μ₁ (Q ∪ K)) (hA' : IsMatchInv μ₁ (Q' ∪ K)),
      BfsInv p μ₁ μ A₀ V' Q' K ∧
      KReachableIn G p.rank 1 (N.card / 2 + 1) (subMatching μ₁ hA) (subMatching μ₁ hA') ∧
      V'.card = V.card + N.card ∧ Q'.card + 2 = Q.card + N.card ∧ 2 * (N.card / 2) = N.card := by
  intro Q' V'
  have ⟨hN_inv, hVN⟩ := new_neighbors_props p hinv.hV hN
  have hQKN : Disjoint (Q ∪ K) N := Disjoint.mono_left hinv.hsubV hVN
  have hA : IsMatchInv μ₁ (Q ∪ K) := isMatchInv_union hinv.hQ hinv.hK
  have hQ_rest_inv : IsMatchInv μ₁ ((Q.erase a).erase (μ₁.val a)) := isMatchInv_erase_pair hinv.hQ
  have hQ'_inv : IsMatchInv μ₁ Q' := isMatchInv_union hQ_rest_inv hN_inv
  have hA' : IsMatchInv μ₁ (Q' ∪ K) := isMatchInv_union hQ'_inv hinv.hK
  have haK : a ∉ K := Finset.disjoint_left.mp hinv.hdisj ha
  have hbK : μ₁.val a ∉ K := Finset.disjoint_left.mp hinv.hdisj (hinv.hQ a ha).2
  have hunion : (((Q ∪ K).erase a).erase (μ₁.val a)) ∪ N = Q' ∪ K := by
    ext x; simp only [Q', Finset.mem_union, Finset.mem_erase]
    by_cases h1 : x = a <;> by_cases h2 : x = μ₁.val a <;> simp_all; tauto
  obtain ⟨hA_fire, hkr⟩ := fire_step p hstab₁ hA (Finset.mem_union_left K ha) hN_inv hQKN
    (fun x hx => ((hN x).mp hx).2)
  have hkr' : KReachableIn G p.rank 1 (N.card / 2 + 1) (subMatching μ₁ hA) (subMatching μ₁ hA') := by
    have heq : subMatching μ₁ hA_fire = subMatching μ₁ hA' := by
      apply Subtype.ext; ext x
      by_cases hx : x ∈ Q' ∪ K
      · have hx' : x ∈ (((Q ∪ K).erase a).erase (μ₁.val a)) ∪ N := by rwa [hunion]
        rw [subMatching_apply_mem hA_fire hx', subMatching_apply_mem hA' hx]
      · have hx' : x ∉ (((Q ∪ K).erase a).erase (μ₁.val a)) ∪ N := by rwa [hunion]
        rw [subMatching_apply_not_mem hA_fire hx', subMatching_apply_not_mem hA' hx]
    rwa [← heq]
  have hdisj' : Disjoint Q' K := by
    rw [Finset.disjoint_left]; intro x hxQ' hxK
    rcases Finset.mem_union.mp hxQ' with h | h
    · exact Finset.disjoint_left.mp hinv.hdisj (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) hxK
    · exact Finset.disjoint_left.mp hQKN (Finset.mem_union_right Q hxK) h
  have hsubV' : Q' ∪ K ⊆ V' := by
    intro x hx
    rcases Finset.mem_union.mp hx with hQ' | hK
    · rcases Finset.mem_union.mp hQ' with hQr | hNx
      · exact Finset.mem_union_left N (hinv.hsubV (Finset.mem_union_left K
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQr))))
      · exact Finset.mem_union_right V hNx
    · exact Finset.mem_union_left N (hinv.hsubV (Finset.mem_union_right Q hK))
  have hclosed' : ∀ u ∈ V', u ∉ Q' → ∀ x, dEdgeStep G p μ₁ u x → x ∈ V' := by
    intro u huV' huQ' x hstep
    have huV : u ∈ V := by
      rcases Finset.mem_union.mp huV' with h | h
      · exact h
      · exact False.elim (huQ' (Finset.mem_union_right _ h))
    by_cases huQ : u ∈ Q
    · have hu_ab : u = a ∨ u = μ₁.val a := by
        by_contra h; push_neg at h
        exact huQ' (Finset.mem_union_left N (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, huQ⟩⟩))
      have hstep_a : dEdgeStep G p μ₁ a x := by
        rcases hu_ab with rfl | rfl
        · exact hstep
        · simpa [μ₁.2 a] using dEdgeStep_partner_left hstep
      by_cases hxV : x ∈ V
      · exact Finset.mem_union_left N hxV
      · exact Finset.mem_union_right V ((hN x).mpr ⟨hxV, hstep_a⟩)
    · exact Finset.mem_union_left N (hinv.hclosed u huV huQ x hstep)
  have hcyc' : ∀ u : α, Relation.TransGen (bwStep p μ₁ μ) u u →
      (∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∉ V') ∨
      (∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∈ Q' ∪ K) := by
    intro u hu
    by_cases h1 : ∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∉ V'
    · exact Or.inl h1
    · right; push_neg at h1
      by_cases h2 : ∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∈ N
      · rcases h2 with ⟨z, huz, hzN⟩
        exact ⟨z, huz, Finset.mem_union_left K (Finset.mem_union_right _ hzN)⟩
      · push_neg at h2
        have hallV : ∀ z, Relation.TransGen (bwStep p μ₁ μ) u z → z ∈ V := by
          intro z huz
          rcases Finset.mem_union.mp (h1 z huz) with h | h
          · exact h
          · exact False.elim (h2 z huz h)
        have hcov := (hinv.hcyc u hu).resolve_left (by push_neg; exact hallV)
        by_cases h3 : ∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧
            (z ∈ (Q.erase a).erase (μ₁.val a) ∨ z ∈ K)
        · rcases h3 with ⟨z, huz, hz | hz⟩
          · exact ⟨z, huz, Finset.mem_union_left K (Finset.mem_union_left N hz)⟩
          · exact ⟨z, huz, Finset.mem_union_right Q' hz⟩
        · exfalso; push_neg at h3
          rcases hcov with ⟨z₀, huz₀, hz₀QK⟩
          have hz₀_ab : z₀ = a ∨ z₀ = μ₁.val a := by
            rcases Finset.mem_union.mp hz₀QK with hz₀Q | hz₀K
            · by_contra h; push_neg at h
              exact (h3 z₀ huz₀).1 (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hz₀Q⟩⟩)
            · exact False.elim ((h3 z₀ huz₀).2 hz₀K)
          have hz₀u := bwCycle_orbit_back p hu huz₀
          exact hno_end ⟨z₀, hz₀_ab, Relation.TransGen.trans hz₀u huz₀, fun z hz₀z =>
            ⟨hallV z (Relation.TransGen.trans huz₀ hz₀z),
             (h3 z (Relation.TransGen.trans huz₀ hz₀z)).1,
             (h3 z (Relation.TransGen.trans huz₀ hz₀z)).2⟩⟩
  have hdisj_QrN : Disjoint ((Q.erase a).erase (μ₁.val a)) N := by
    rw [Finset.disjoint_left]; intro x hxQ hxN
    exact Finset.disjoint_left.mp hQKN
      (Finset.mem_union_left K (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxQ))) hxN
  have hQ'card : Q'.card + 2 = Q.card + N.card := by
    have h1 : Q'.card = ((Q.erase a).erase (μ₁.val a)).card + N.card :=
      Finset.card_union_of_disjoint hdisj_QrN
    have h2 := erase_pair_card hinv.hQ ha
    omega
  have hNeven : 2 * (N.card / 2) = N.card := by
    rcases isMatchInv_even hN_inv with ⟨k, hk⟩; omega
  exact ⟨hA, hA', ⟨isMatchInv_union hinv.hV hN_inv, hQ'_inv, hinv.hK, hdisj', hsubV',
    Finset.Subset.trans hinv.hA0V Finset.subset_union_left, hclosed', hcyc'⟩,
    hkr', Finset.card_union_of_disjoint hVN, hQ'card, hNeven⟩

private theorem bfs_step_case2b {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} {A₀ V Q K N : Finset α} {a w : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hinv : BfsInv p μ₁ μ A₀ V Q K) (ha : a ∈ Q)
    (hN : ∀ x, x ∈ N ↔ x ∉ V ∧ dEdgeStep G p μ₁ a x)
    (hw_ab : w = a ∨ w = μ₁.val a) (hw_cyc : Relation.TransGen (bwStep p μ₁ μ) w w)
    (hw_all : ∀ z, Relation.TransGen (bwStep p μ₁ μ) w z →
      z ∈ V ∧ z ∉ (Q.erase a).erase (μ₁.val a) ∧ z ∉ K) :
    let Q' := ((Q.erase a).erase (μ₁.val a)) ∪ N
    let V' := V ∪ N
    ∃ (K' : Finset α) (hA : IsMatchInv μ₁ (Q ∪ K)) (hA' : IsMatchInv μ₁ (Q' ∪ K')),
      BfsInv p μ₁ μ A₀ V' Q' K' ∧
      KReachableIn G p.rank 1 (N.card / 2 + 2) (subMatching μ₁ hA) (subMatching μ₁ hA') ∧
      V'.card = V.card + N.card ∧ Q'.card + 2 = Q.card + N.card ∧
      K'.card = K.card + 2 ∧ 2 * (N.card / 2) = N.card := by
  intro Q' V'
  have ⟨hN_inv, hVN⟩ := new_neighbors_props p hinv.hV hN
  have hQKN : Disjoint (Q ∪ K) N := Disjoint.mono_left hinv.hsubV hVN
  obtain ⟨c, hdc_w, hwc, _⟩ := bwCycle_has_pred_dEdgeStep p hstab₁.1 hstab hw_cyc
  have hdc : dEdgeStep G p μ₁ a c := by
    rcases hw_ab with rfl | rfl
    · exact hdc_w
    · simpa [μ₁.2 a] using dEdgeStep_partner_left hdc_w
  have hc_ne : μ₁.val c ≠ c := hdc.2.1
  have ⟨hcV, hcQr, hcK⟩ := hw_all c hwc
  have hcQ : c ∉ Q := by
    intro h; exact hcQr (Finset.mem_erase.mpr ⟨hdc.2.2.2.1, Finset.mem_erase.mpr ⟨hdc.2.2.1, h⟩⟩)
  have hmcV : μ₁.val c ∈ V := (hinv.hV c hcV).2
  have hmcQ : μ₁.val c ∉ Q := fun h => hcQ (by simpa [μ₁.2 c] using (hinv.hQ _ h).2)
  have hmcK : μ₁.val c ∉ K := fun h => hcK (by simpa [μ₁.2 c] using (hinv.hK _ h).2)
  let P : Finset α := {c, μ₁.val c}
  let T : Finset α := N ∪ P
  let K' : Finset α := K ∪ P
  have hP_inv : IsMatchInv μ₁ P := isMatchInv_pair hc_ne
  have hT_inv : IsMatchInv μ₁ T := isMatchInv_union hN_inv hP_inv
  have hA : IsMatchInv μ₁ (Q ∪ K) := isMatchInv_union hinv.hQ hinv.hK
  have hQ'_inv : IsMatchInv μ₁ Q' := isMatchInv_union (isMatchInv_erase_pair hinv.hQ) hN_inv
  have hK'_inv : IsMatchInv μ₁ K' := isMatchInv_union hinv.hK hP_inv
  have hA' : IsMatchInv μ₁ (Q' ∪ K') := isMatchInv_union hQ'_inv hK'_inv
  have hdisj_QKP : Disjoint (Q ∪ K) P := by
    rw [Finset.disjoint_right]; intro x hx hxQK
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rcases Finset.mem_union.mp hxQK with h | h <;> contradiction
  have hdisj_NP : Disjoint N P := by
    rw [Finset.disjoint_right]; intro x hx hxN
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    have hxV : x ∈ V := by rcases hx with rfl | rfl <;> assumption
    exact Finset.disjoint_left.mp hVN hxV hxN
  have hdisj_QKT : Disjoint (Q ∪ K) T := Finset.disjoint_union_right.mpr ⟨hQKN, hdisj_QKP⟩
  have hT_d : ∀ x ∈ T, dEdgeStep G p μ₁ a x := by
    intro x hx; rcases Finset.mem_union.mp hx with h | h
    · exact ((hN x).mp h).2
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hdc
      · exact dEdgeStep_partner_right hdc
  have hTcard : T.card = N.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_NP, Finset.card_pair hc_ne.symm]
  have haK : a ∉ K := Finset.disjoint_left.mp hinv.hdisj ha
  have hbK : μ₁.val a ∉ K := Finset.disjoint_left.mp hinv.hdisj (hinv.hQ a ha).2
  have hunion : (((Q ∪ K).erase a).erase (μ₁.val a)) ∪ T = Q' ∪ K' := by
    ext x; simp only [Q', K', T, Finset.mem_union, Finset.mem_erase]
    by_cases h1 : x = a <;> by_cases h2 : x = μ₁.val a <;> simp_all; tauto
  obtain ⟨hA_fire, hkr⟩ := fire_step p hstab₁ hA (Finset.mem_union_left K ha) hT_inv hdisj_QKT hT_d
  have hkr' : KReachableIn G p.rank 1 (N.card / 2 + 2) (subMatching μ₁ hA) (subMatching μ₁ hA') := by
    have hlen : T.card / 2 + 1 = N.card / 2 + 2 := by rw [hTcard]; omega
    rw [hlen] at hkr
    have heq : subMatching μ₁ hA_fire = subMatching μ₁ hA' := by
      apply Subtype.ext; ext x
      by_cases hx : x ∈ Q' ∪ K'
      · have hx' : x ∈ (((Q ∪ K).erase a).erase (μ₁.val a)) ∪ T := by rwa [hunion]
        rw [subMatching_apply_mem hA_fire hx', subMatching_apply_mem hA' hx]
      · have hx' : x ∉ (((Q ∪ K).erase a).erase (μ₁.val a)) ∪ T := by rwa [hunion]
        rw [subMatching_apply_not_mem hA_fire hx', subMatching_apply_not_mem hA' hx]
    rwa [← heq]
  have hdisj' : Disjoint Q' K' := by
    rw [Finset.disjoint_left]; intro x hxQ' hxK'
    rcases Finset.mem_union.mp hxQ' with hQr | hNx <;> rcases Finset.mem_union.mp hxK' with hKx | hPx
    · exact Finset.disjoint_left.mp hinv.hdisj (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQr)) hKx
    · exact Finset.disjoint_left.mp hdisj_QKP
        (Finset.mem_union_left K (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQr))) hPx
    · exact Finset.disjoint_left.mp hQKN (Finset.mem_union_right Q hKx) hNx
    · exact Finset.disjoint_left.mp hdisj_NP hNx hPx
  have hsubV' : Q' ∪ K' ⊆ V' := by
    intro x hx
    rcases Finset.mem_union.mp hx with hQ' | hK'
    · rcases Finset.mem_union.mp hQ' with hQr | hNx
      · exact Finset.mem_union_left N (hinv.hsubV (Finset.mem_union_left K
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQr))))
      · exact Finset.mem_union_right V hNx
    · rcases Finset.mem_union.mp hK' with hKx | hPx
      · exact Finset.mem_union_left N (hinv.hsubV (Finset.mem_union_right Q hKx))
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hPx
        exact Finset.mem_union_left N (by rcases hPx with rfl | rfl <;> assumption)
  have hclosed' : ∀ u ∈ V', u ∉ Q' → ∀ x, dEdgeStep G p μ₁ u x → x ∈ V' := by
    intro u huV' huQ' x hstep
    have huV : u ∈ V := by
      rcases Finset.mem_union.mp huV' with h | h
      · exact h
      · exact False.elim (huQ' (Finset.mem_union_right _ h))
    by_cases huQ : u ∈ Q
    · have hu_ab : u = a ∨ u = μ₁.val a := by
        by_contra h; push_neg at h
        exact huQ' (Finset.mem_union_left N (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, huQ⟩⟩))
      have hstep_a : dEdgeStep G p μ₁ a x := by
        rcases hu_ab with rfl | rfl
        · exact hstep
        · simpa [μ₁.2 a] using dEdgeStep_partner_left hstep
      by_cases hxV : x ∈ V
      · exact Finset.mem_union_left N hxV
      · exact Finset.mem_union_right V ((hN x).mpr ⟨hxV, hstep_a⟩)
    · exact Finset.mem_union_left N (hinv.hclosed u huV huQ x hstep)
  have hcyc' : ∀ u : α, Relation.TransGen (bwStep p μ₁ μ) u u →
      (∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∉ V') ∨
      (∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∈ Q' ∪ K') := by
    intro u hu
    by_cases h1 : ∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∉ V'
    · exact Or.inl h1
    · right; push_neg at h1
      by_cases h2 : ∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧ z ∈ N
      · rcases h2 with ⟨z, huz, hzN⟩
        exact ⟨z, huz, Finset.mem_union_left K' (Finset.mem_union_right _ hzN)⟩
      · push_neg at h2
        have hallV : ∀ z, Relation.TransGen (bwStep p μ₁ μ) u z → z ∈ V := by
          intro z huz
          rcases Finset.mem_union.mp (h1 z huz) with h | h
          · exact h
          · exact False.elim (h2 z huz h)
        have hcov := (hinv.hcyc u hu).resolve_left (by push_neg; exact hallV)
        by_cases h3 : ∃ z, Relation.TransGen (bwStep p μ₁ μ) u z ∧
            (z ∈ (Q.erase a).erase (μ₁.val a) ∨ z ∈ K)
        · rcases h3 with ⟨z, huz, hz | hz⟩
          · exact ⟨z, huz, Finset.mem_union_left K' (Finset.mem_union_left N hz)⟩
          · exact ⟨z, huz, Finset.mem_union_right Q' (Finset.mem_union_left P hz)⟩
        · push_neg at h3
          rcases hcov with ⟨z₀, huz₀, hz₀QK⟩
          have hz₀_ab : z₀ = a ∨ z₀ = μ₁.val a := by
            rcases Finset.mem_union.mp hz₀QK with hz₀Q | hz₀K
            · by_contra h; push_neg at h
              exact (h3 z₀ huz₀).1 (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hz₀Q⟩⟩)
            · exact False.elim ((h3 z₀ huz₀).2 hz₀K)
          have hz₀_cyc : Relation.TransGen (bwStep p μ₁ μ) z₀ z₀ :=
            Relation.TransGen.trans (bwCycle_orbit_back p hu huz₀) huz₀
          have hz₀_eq_w : z₀ = w := by
            rcases hz₀_ab with rfl | rfl <;> rcases hw_ab with rfl | rfl
            · rfl
            · exact False.elim (bwCycle_partner_not_cycle p hz₀_cyc hw_cyc)
            · exact False.elim (bwCycle_partner_not_cycle p hw_cyc hz₀_cyc)
            · rfl
          subst hz₀_eq_w
          exact ⟨c, Relation.TransGen.trans huz₀ hwc,
            Finset.mem_union_right Q' (Finset.mem_union_right K (by simp [P]))⟩
  have hdisj_QrN : Disjoint ((Q.erase a).erase (μ₁.val a)) N := by
    rw [Finset.disjoint_left]; intro x hxQ hxN
    exact Finset.disjoint_left.mp hQKN
      (Finset.mem_union_left K (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxQ))) hxN
  have hQ'card : Q'.card + 2 = Q.card + N.card := by
    have h1 : Q'.card = ((Q.erase a).erase (μ₁.val a)).card + N.card :=
      Finset.card_union_of_disjoint hdisj_QrN
    have h2 := erase_pair_card hinv.hQ ha
    omega
  have hK'card : K'.card = K.card + 2 := by
    have hdisj_KP : Disjoint K P := Disjoint.mono_left Finset.subset_union_right hdisj_QKP
    rw [Finset.card_union_of_disjoint hdisj_KP, Finset.card_pair hc_ne.symm]
  have hNeven : 2 * (N.card / 2) = N.card := by
    rcases isMatchInv_even hN_inv with ⟨k, hk⟩; omega
  exact ⟨K', hA, hA', ⟨isMatchInv_union hinv.hV hN_inv, hQ'_inv, hK'_inv, hdisj', hsubV',
    Finset.Subset.trans hinv.hA0V Finset.subset_union_left, hclosed', hcyc'⟩,
    hkr', Finset.card_union_of_disjoint hVN, hQ'card, hK'card, hNeven⟩

private theorem bwCycle_subMatching_step_eq {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₁ μ : Matching α} {A : Finset α}
    (hA : IsMatchInv μ₁ A) (hstab : IsKStable G p.rank 1 μ) {u z : α}
    (hu : Relation.TransGen (bwStep p (subMatching μ₁ hA) μ) u u)
    (huz : Relation.TransGen (bwStep p μ₁ μ) u z) :
    Relation.TransGen (bwStep p (subMatching μ₁ hA) μ) z z := by
  let M := subMatching μ₁ hA
  have h1 : ∀ {x y : α}, Relation.TransGen (bwStep p M μ) x x → bwStep p μ₁ μ x y →
      Relation.TransGen (bwStep p M μ) y y := by
    intro x y hxx hxy
    have hex : ∃ y', bwStep p M μ x y' ∧ Relation.TransGen (bwStep p M μ) y' y' := by
      cases hxx using Relation.TransGen.head_induction_on with
      | single h => exact ⟨x, h, Relation.TransGen.single h⟩
      | head h hrest _ => exact ⟨_, h, Relation.TransGen.tail hrest h⟩
    rcases hex with ⟨y', hxy', hy'y'⟩
    have hxA : x ∉ A := (bwCycle_subMatching_lift_local p hA hstab hxx).1
    have hμxA : μ.val x ∉ A := by
      intro hmem
      have hb := hxy'.2.1; have hr := rank_le_self_of_acc p hstab.1 (μ.val x)
      unfold BSet at hb; rw [subMatching_apply_mem hA hmem] at hb; omega
    have hxy'_1 : bwStep p μ₁ μ x y' := by
      refine ⟨?_, ?_, ?_⟩
      · have := hxy'.1; unfold WSet at this ⊢; rwa [subMatching_apply_not_mem hA hxA] at this
      · have := hxy'.2.1; unfold BSet at this ⊢; rwa [subMatching_apply_not_mem hA hμxA] at this
      · rw [← subMatching_apply_not_mem hA hμxA]; exact hxy'.2.2
    rwa [bwStep_det p hxy hxy'_1]
  induction huz using Relation.TransGen.head_induction_on with
  | single h => exact h1 hu h
  | head h _ ih => exact ih (h1 hu h)

/-- Linear Phase 1 (Cycle Covering): given a `μ₁`-invariant hole set `A` reaching all `μ₁ \ μ`
vertices in `D(μ₁)`, `subMatching μ₁ A` reaches a `B-W`-acyclic submatching `subMatching μ₁ A_fin`
in at most `3 * Fintype.card α / 2` `1`-blocking moves. -/
theorem phase1_linear_of_diff {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    {A : Finset α} (hA : IsMatchInv μ₁ A)
    (hreach : ∀ x, μ₁.val x ≠ x → μ₁.val x ≠ μ.val x → dReach G p μ₁ A x) :
    ∃ (A_fin : Finset α) (hA_fin : IsMatchInv μ₁ A_fin) (h : ℕ),
      h ≤ 3 * Fintype.card α / 2 ∧
      KReachableIn G p.rank 1 h (subMatching μ₁ hA) (subMatching μ₁ hA_fin) ∧
      NoBWCycle p (subMatching μ₁ hA_fin) μ := by
  classical
  have hsub_eq : ∀ {S T : Finset α} (hS : IsMatchInv μ₁ S) (hT : IsMatchInv μ₁ T),
      S = T → subMatching μ₁ hS = subMatching μ₁ hT := by
    intro S T hS hT heq; subst heq; rfl
  have hrec : ∀ (m : ℕ) (V Q K : Finset α),
      2 * (Fintype.card α - V.card) + Q.card = m →
      BfsInv p μ₁ μ A V Q K →
      ∃ (V_f K_f : Finset α) (hA_i : IsMatchInv μ₁ (Q ∪ K)) (hK_f : IsMatchInv μ₁ K_f) (h : ℕ),
        BfsInv p μ₁ μ A V_f ∅ K_f ∧
        2 * h + (2 * V.card + K.card) ≤ 2 * V_f.card + K_f.card + Q.card ∧
        KReachableIn G p.rank 1 h (subMatching μ₁ hA_i) (subMatching μ₁ hK_f) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro V Q K hm hinv
      by_cases hQne : Q.Nonempty
      · rcases hQne with ⟨a, ha⟩
        let N : Finset α := Finset.univ.filter (fun x => x ∉ V ∧ dEdgeStep G p μ₁ a x)
        have hN : ∀ x, x ∈ N ↔ x ∉ V ∧ dEdgeStep G p μ₁ a x := by
          intro x; simp [N]
        by_cases hNne : N.Nonempty
        · have hNpos : 1 ≤ N.card := Finset.card_pos.mpr hNne
          by_cases hend : ∃ w, (w = a ∨ w = μ₁.val a) ∧ Relation.TransGen (bwStep p μ₁ μ) w w ∧
              ∀ z, Relation.TransGen (bwStep p μ₁ μ) w z →
                z ∈ V ∧ z ∉ (Q.erase a).erase (μ₁.val a) ∧ z ∉ K
          · rcases hend with ⟨w, hw_ab, hw_cyc, hw_all⟩
            obtain ⟨K', hA_i, hA', hinv', hkr1, hV', hQ', hK', hNev⟩ :=
              bfs_step_case2b p hstab₁ hstab hinv ha hN hw_ab hw_cyc hw_all
            have hVle : (V ∪ N).card ≤ Fintype.card α := Finset.card_le_univ _
            have hlt : 2 * (Fintype.card α - (V ∪ N).card) +
                (((Q.erase a).erase (μ₁.val a)) ∪ N).card < m := by omega
            obtain ⟨V_f, K_f, hA'2, hK_f, h₂, hinv_f, hpot₂, hkr₂⟩ :=
              ih _ hlt (V ∪ N) (((Q.erase a).erase (μ₁.val a)) ∪ N) K' rfl hinv'
            have hkr₂' : KReachableIn G p.rank 1 h₂ (subMatching μ₁ hA') (subMatching μ₁ hK_f) := hkr₂
            exact ⟨V_f, K_f, hA_i, hK_f, N.card / 2 + 2 + h₂, hinv_f, by omega,
              kReachableIn_trans hkr1 hkr₂'⟩
          · obtain ⟨hA_i, hA', hinv', hkr1, hV', hQ', hNev⟩ :=
              bfs_step_case2a p hstab₁ hinv ha hN hend
            have hVle : (V ∪ N).card ≤ Fintype.card α := Finset.card_le_univ _
            have hlt : 2 * (Fintype.card α - (V ∪ N).card) +
                (((Q.erase a).erase (μ₁.val a)) ∪ N).card < m := by omega
            obtain ⟨V_f, K_f, hA'2, hK_f, h₂, hinv_f, hpot₂, hkr₂⟩ :=
              ih _ hlt (V ∪ N) (((Q.erase a).erase (μ₁.val a)) ∪ N) K rfl hinv'
            have hkr₂' : KReachableIn G p.rank 1 h₂ (subMatching μ₁ hA') (subMatching μ₁ hK_f) := hkr₂
            exact ⟨V_f, K_f, hA_i, hK_f, N.card / 2 + 1 + h₂, hinv_f, by omega,
              kReachableIn_trans hkr1 hkr₂'⟩
        · have hno : ∀ x, x ∉ V → ¬ dEdgeStep G p μ₁ a x := by
            intro x hxV hstep
            exact hNne ⟨x, (hN x).mpr ⟨hxV, hstep⟩⟩
          obtain ⟨hinv', hunion, hQ', hK'⟩ := bfs_step_case1 p hinv ha hno
          have hlt : 2 * (Fintype.card α - V.card) + ((Q.erase a).erase (μ₁.val a)).card < m := by omega
          obtain ⟨V_f, K_f, hA'2, hK_f, h₂, hinv_f, hpot₂, hkr₂⟩ :=
            ih _ hlt V ((Q.erase a).erase (μ₁.val a)) (K ∪ {a, μ₁.val a}) rfl hinv'
          have hA_i : IsMatchInv μ₁ (Q ∪ K) := isMatchInv_union hinv.hQ hinv.hK
          have heq : subMatching μ₁ hA_i = subMatching μ₁ hA'2 := hsub_eq hA_i hA'2 hunion.symm
          exact ⟨V_f, K_f, hA_i, hK_f, h₂, hinv_f, by omega, by rwa [heq]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hQne
        subst hQne
        have hA_i : IsMatchInv μ₁ (∅ ∪ K) := isMatchInv_union hinv.hQ hinv.hK
        have heq : subMatching μ₁ hA_i = subMatching μ₁ hinv.hK := hsub_eq hA_i hinv.hK (Finset.empty_union K)
        refine ⟨V, K, hA_i, hinv.hK, 0, hinv, by simp, ?_⟩
        rw [heq]; exact kReachableIn_refl (subMatching_isAcceptable hstab₁.1 hinv.hK)
  have hinv0 : BfsInv p μ₁ μ A A A ∅ := by
    refine ⟨hA, hA, fun x hx => False.elim (Finset.notMem_empty x hx), Finset.disjoint_empty_right A,
      by simp, Finset.Subset.rfl, fun u hu hnu => False.elim (hnu hu), fun u hu => ?_⟩
    by_cases huA : u ∈ A
    · exact Or.inr ⟨u, hu, Finset.mem_union_left ∅ huA⟩
    · exact Or.inl ⟨u, hu, huA⟩
  obtain ⟨V_f, K_f, hA_i, hK_f, h, hinv_f, hpot, hkr⟩ := hrec _ A A ∅ rfl hinv0
  have hVf_le : V_f.card ≤ Fintype.card α := Finset.card_le_univ _
  have hKf_le : K_f.card ≤ Fintype.card α := Finset.card_le_univ _
  have heq0 : subMatching μ₁ hA = subMatching μ₁ hA_i := hsub_eq hA hA_i (Finset.union_empty A).symm
  have hd_sub : ∀ x, dReach G p μ₁ A x → x ∈ V_f := by
    rintro x ⟨a, ha, hrt⟩
    induction hrt with
    | refl => exact hinv_f.hA0V ha
    | tail _ hstep ih => exact hinv_f.hclosed _ ih (Finset.notMem_empty _) _ hstep
  have hno : NoBWCycle p (subMatching μ₁ hK_f) μ := by
    intro u hu
    have hu₁ := (bwCycle_subMatching_lift_local p hK_f hstab hu).2.2
    have hallV : ∀ z, Relation.TransGen (bwStep p μ₁ μ) u z → z ∈ V_f := by
      intro z huz
      have hzz := Relation.TransGen.trans (bwCycle_orbit_back p hu₁ huz) huz
      have hm := bwCycle_matched_local p hstab hzz
      exact hd_sub z (hreach z hm.1 hm.2.1)
    rcases (hinv_f.hcyc u hu₁).resolve_left (by push_neg; exact hallV) with ⟨z, huz, hzK⟩
    rw [Finset.empty_union] at hzK
    have hzz_M := bwCycle_subMatching_step_eq p hK_f hstab hu huz
    exact (bwCycle_subMatching_lift_local p hK_f hstab hzz_M).1 hzK
  exact ⟨K_f, hK_f, h, by simp at hpot; omega, by rwa [heq0], hno⟩

/-- Linear shortest-path bound (`≤ 2 * Fintype.card α`) for `1`-blocking reachability from any
submatching `μ₀` of a `1`-stable matching `μ₁` to a `1`-stable target `μ`, on any finite graph. -/
theorem kReachable_linear_of_submatching_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 2 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  have hA := missingVerts_isMatchInv hsub
  have heq : subMatching μ₁ hA = μ₀ := subMatching_missingVerts hsub
  have hd := (kReachable_iff_dReach_of_submatching_kStable G p hstab₁ hstab hsub).mp hreach
  obtain ⟨A_fin, hA_fin, h₁, hh₁, hkr₁, hno⟩ := phase1_linear_of_diff p hstab₁ hstab hA hd
  obtain ⟨h₂, hh₂, hkr₂⟩ :=
    acyclic_unraveling p (subMatching_isAcceptable hstab₁.1 hA_fin) hstab hno
  rcases kReachableIn_trans hkr₁ hkr₂ with ⟨σ, hdyn, h0, hlast⟩
  rw [heq] at h0
  exact ⟨h₁ + h₂, σ, by omega, hdyn, h0, hlast⟩

end Phase1Linear

end Roommates.Convergence.TargetLinear
