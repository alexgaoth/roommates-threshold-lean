import RoommatesGraph.Defs
import RoommatesGraph.Upper
import RoommatesGraph.Bipartite
import RoommatesGraph.BlockBound
import RoommatesGraph.Mono
import RoommatesGraph.Transport

/-!
# Exact Threshold-1 Characterization, Edge-Bipartization, Odd-Cycle Transversal, Unique-Odd-Cycle, and Block-Threshold Dichotomy (Theorem 55)

This module establishes sharp structural dichotomies for the graph stability threshold `K(G)`:

1. **Induced-subgraph monotonicity (`GraphBound.induce`, `graphThreshold_induce_le`)**:
   for any finite simple graph `G` and any vertex subset `S`, `GraphBound G k → GraphBound (G.induce S) k`
   and `graphThreshold (G.induce S) ≤ graphThreshold G`.
2. **Exact threshold-`1` characterization (`graphThreshold_eq_one_iff_bipartite`,
   `graphThreshold_eq_one_iff_no_odd_cycle`)**:
   `K(G) = 1 ↔ G` is bipartite (`2`-colorable) `↔ G` has no simple odd cycle
   (formalizing both directions of Gale–Shapley 1962 / Abeledo–Isaak 1991).
3. **Zero-parameter characterizations (`edgeBipartizationLe_zero_iff_graphThreshold_eq_one`,
   `oddCycleTransversalLe_zero_iff_graphThreshold_eq_one`, `blockThresholdLe_one_iff_graphThreshold_eq_one`)**:
   `eb(G) = 0 ↔ oct(G) = 0 ↔ max_{B block} K(B) ≤ 1 ↔ K(G) = 1`.
4. **Sharp phase transition at `eb(G) = 1`, `oct(G) = 1`, unique odd cycle, and `BlockThresholdLe G 2`
   (`EdgeBip.G k s`, `EdgeBipEven.G k s`)**:
   for every `k ≥ 1` and `s ≥ 1`, there exists an explicit connected finite graph `EdgeBip.G k s`
   with `Δ(G) ≤ 2k`, exact threshold `K(G) = k + 1`, edge-bipartization number `eb(G) = 1`,
   odd-cycle transversal `oct(G) = 1`, a unique simple odd cycle of arbitrary odd length `2s + 1`
   (hence odd girth `2s + 1` and triangle-free for `s ≥ 2`), and every `2`-connected induced
   subgraph `B` satisfying `K(B) ≤ 2` (`BlockThresholdLe G 2`). For every `k ≥ 2` and `s ≥ 1`,
   attaching one pendant leaf produces a connected even-order witness (`EdgeBipEven.G k s`) with
   the same properties, and `eb(G) ≤ 1` attains `degreeThreshold Δ` for every `Δ : ℕ`.
-/

namespace Roommates

private lemma eb_graphThreshold_le_of_degree {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {Δ : ℕ}
    (h : ∀ v, G.degree v ≤ Δ) : graphThreshold G ≤ (Δ + 2) / 2 := by
  refine graphThreshold_le (by omega) fun p ↦ ?_
  refine exists_isKStable_of_rank_self_le G p.rank _ p.rank_pos fun i ↦ ?_
  have h1 := p.rank_self i
  have h2 := h i
  omega

/-! ### Section 1: Induced-subgraph monotonicity and exact `K(G) = 1` characterization -/

/-- **Induced-subgraph monotonicity of `GraphBound`.**
Deleting vertices (passing to `G.induce S`) preserves `GraphBound · k`. -/
theorem GraphBound.induce {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Set α) [DecidablePred (· ∈ S)] [Fintype S]
    {k : ℕ} (hG : GraphBound G k) :
    GraphBound (G.induce S) k := by
  classical
  let GS : SimpleGraph α := {
    Adj := fun u v ↦ u ∈ S ∧ v ∈ S ∧ G.Adj u v
    symm := fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩
    loopless := fun _ ⟨_, _, hadj⟩ ↦ G.loopless _ hadj
  }
  have hGS_le : GS ≤ G := fun _ _ h ↦ h.2.2
  have hGS : GraphBound GS k := GraphBound.mono hGS_le hG
  intro p
  have hdeg_in : ∀ (a : S), GS.degree a.1 = (G.induce S).degree a := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x hx ↦ ⟨x, ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).2.1⟩)
      ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact hx.2.2
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · rintro ⟨y, hy⟩ hy_nb
      rw [SimpleGraph.mem_neighborFinset] at hy_nb
      exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨a.2, hy, hy_nb⟩, rfl⟩
  have hdeg_out : ∀ a : α, a ∉ S → GS.degree a = 0 := by
    intro a ha
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    exact ha hb.1
  let pGS : GraphProfile GS := {
    rank := fun u v ↦
      if hu : u ∈ S then
        if hv : v ∈ S then p.rank ⟨u, hu⟩ ⟨v, hv⟩ else GS.degree u + 1
      else 1
    rank_pos := fun u v huv ↦ by
      simp only [dif_pos huv.1, dif_pos huv.2.1]
      exact p.rank_pos ⟨u, huv.1⟩ ⟨v, huv.2.1⟩ huv.2.2
    rank_le := fun u v huv ↦ by
      simp only [dif_pos huv.1, dif_pos huv.2.1]
      rw [hdeg_in ⟨u, huv.1⟩]
      exact p.rank_le ⟨u, huv.1⟩ ⟨v, huv.2.1⟩ huv.2.2
    rank_inj := fun u v₁ v₂ h1 h2 heq ↦ by
      simp only [dif_pos h1.1, dif_pos h1.2.1, dif_pos h2.2.1] at heq
      exact congrArg Subtype.val (p.rank_inj ⟨u, h1.1⟩ ⟨v₁, h1.2.1⟩ ⟨v₂, h2.2.1⟩ h1.2.2 h2.2.2 heq)
    rank_self := fun u ↦ by
      by_cases hu : u ∈ S
      · simp only [dif_pos hu, hdeg_in ⟨u, hu⟩]
        exact p.rank_self ⟨u, hu⟩
      · simp only [dif_neg hu, hdeg_out u hu]
  }
  obtain ⟨μ, hacc, hstab⟩ := hGS pGS
  have hmaps : ∀ a : S, μ.val a.1 ∈ S := by
    intro a
    rcases hacc a.1 with heq | hadj
    · rw [heq]; exact a.2
    · exact hadj.2.1
  let f : S → S := fun a ↦ ⟨μ.val a.1, hmaps a⟩
  have hfinv : Function.Involutive f := by
    intro a
    ext
    exact μ.2 a.1
  let μS : Matching S := ⟨hfinv.toPerm f, hfinv⟩
  refine ⟨μS, ?_, ?_⟩
  · intro a
    rcases hacc a.1 with heq | hadj
    · left; exact Subtype.ext heq
    · right; exact hadj.2.2
  · rintro a b ⟨hadj, hne, ha, hb⟩
    refine hstab a.1 b.1 ⟨⟨a.2, b.2, hadj⟩, fun h ↦ hne (Subtype.ext h), ?_, ?_⟩
    · change pGS.rank a.1 b.1 + k ≤ pGS.rank a.1 (μ.val a.1)
      have ha' : p.rank a b + k ≤ p.rank a ⟨μ.val a.1, hmaps a⟩ := ha
      simpa [pGS, a.2, b.2, hmaps a] using ha'
    · change pGS.rank b.1 a.1 + k ≤ pGS.rank b.1 (μ.val b.1)
      have hb' : p.rank b a + k ≤ p.rank b ⟨μ.val b.1, hmaps b⟩ := hb
      simpa [pGS, a.2, b.2, hmaps b] using hb'

/-- **Induced-subgraph monotonicity of `graphThreshold`.** -/
theorem graphThreshold_induce_le {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Set α) [DecidablePred (· ∈ S)] [Fintype S] :
    graphThreshold (G.induce S) ≤ graphThreshold G :=
  graphThreshold_le (graphThreshold_spec G).1 ((graphThreshold_spec G).2.induce S)

section OddCycleBase

/-- Every involution on a finite type of odd cardinality has a fixed point. -/
private lemma exists_fixed_of_involutive_odd {α : Type*} [Fintype α]
    (hodd : Odd (Fintype.card α)) (f : α → α) (hf : Function.Involutive f) :
    ∃ x : α, f x = x := by
  classical
  by_contra hno
  push_neg at hno
  have hsum : ∀ (S : Finset α), (∀ x ∈ S, f x ∈ S) → Even S.card := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hcl
      by_cases hne : S.Nonempty
      · obtain ⟨a, ha⟩ := hne
        have hfa : f a ∈ S := hcl a ha
        have hne_a : f a ≠ a := hno a
        let S' := (S.erase a).erase (f a)
        have hsub : S' ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          · intro heq
            have : a ∈ S' := heq ▸ ha
            exact Finset.notMem_erase a S (Finset.mem_of_mem_erase this)
        have hcl' : ∀ x ∈ S', f x ∈ S' := by
          intro x hx
          have hx1 : x ≠ f a := Finset.ne_of_mem_erase hx
          have hx2 : x ∈ S.erase a := Finset.mem_of_mem_erase hx
          have hx3 : x ≠ a := Finset.ne_of_mem_erase hx2
          have hxS : x ∈ S := Finset.mem_of_mem_erase hx2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hcl x hxS⟩⟩
          · intro hfx; exact hx3 (hf.injective hfx)
          · intro hfx
            apply hx1
            calc x = f (f x) := (hf x).symm
                 _ = f a := congrArg f hfx
        have hev' : Even S'.card := ih S' hsub hcl'
        have hcard : S.card = S'.card + 2 := by
          have h1 : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
          have h2 := Finset.card_erase_add_one h1
          have h3 := Finset.card_erase_add_one ha
          change S'.card + 1 = (S.erase a).card at h2
          omega
        rw [hcard]
        obtain ⟨m, hm⟩ := hev'
        exact ⟨m + 1, by omega⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact ⟨0, rfl⟩
  have hev : Even (Fintype.card α) := by
    simpa using hsum Finset.univ (fun x _ ↦ Finset.mem_univ (f x))
  obtain ⟨a, ha⟩ := hev
  obtain ⟨b, hb⟩ := hodd
  omega

/-- Arithmetic helpers for `Fin (2 * s + 1)` with `s ≥ 1`. -/
private lemma fin_odd_val_one {s : ℕ} (hs : 1 ≤ s) :
    ((1 : Fin (2 * s + 1)) : ℕ) = 1 :=
  Nat.mod_eq_of_lt (show (1 : ℕ) < 2 * s + 1 by omega)

private lemma fin_odd_ne_add_one {s : ℕ} (hs : 1 ≤ s) (a : Fin (2 * s + 1)) :
    a ≠ a + 1 := by
  intro h
  have h1 : (1 : Fin (2 * s + 1)) = 0 := by
    have := congrArg (· - a) h
    simpa [add_sub_cancel_left] using this.symm
  have hv : ((1 : Fin (2 * s + 1)) : ℕ) = ((0 : Fin (2 * s + 1)) : ℕ) := congrArg Fin.val h1
  rw [fin_odd_val_one hs] at hv
  exact absurd hv (by simp)

private lemma fin_odd_ne_sub_one {s : ℕ} (hs : 1 ≤ s) (a : Fin (2 * s + 1)) :
    a ≠ a - 1 := by
  intro h
  exact fin_odd_ne_add_one hs (a - 1) (by simpa [sub_add_cancel] using h.symm)

private lemma fin_odd_add_one_ne_sub_one {s : ℕ} (hs : 1 ≤ s) (a : Fin (2 * s + 1)) :
    a + 1 ≠ a - 1 := by
  intro h
  have h2 : (1 : Fin (2 * s + 1)) + 1 = 0 := by
    have hstep : (a + 1) - (a - 1) = (a - 1) - (a - 1) := congrArg (· - (a - 1)) h
    have hlhs : (a + 1) - (a - 1) = (1 : Fin (2 * s + 1)) + 1 := by abel
    rw [hlhs, sub_self] at hstep
    exact hstep
  have hv : (((1 : Fin (2 * s + 1)) + 1 : Fin (2 * s + 1)) : ℕ) = 0 := by
    have := congrArg Fin.val h2
    simpa using this
  have haddv : (((1 : Fin (2 * s + 1)) + 1 : Fin (2 * s + 1)) : ℕ) = 2 := by
    change (((1 : Fin (2 * s + 1)) : ℕ) + ((1 : Fin (2 * s + 1)) : ℕ)) % (2 * s + 1) = 2
    rw [fin_odd_val_one hs]
    exact Nat.mod_eq_of_lt (by omega)
  omega

private lemma fin_odd_add_one_val {s : ℕ} (hs : 1 ≤ s) {i : Fin (2 * s + 1)}
    (hi : i.val < 2 * s) : (i + 1).val = i.val + 1 := by
  change (i.val + ((1 : Fin (2 * s + 1)) : ℕ)) % (2 * s + 1) = i.val + 1
  rw [fin_odd_val_one hs]
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_odd_last_add_one {s : ℕ} (hs : 1 ≤ s) {i : Fin (2 * s + 1)}
    (hi : i.val = 2 * s) : i + 1 = 0 := by
  ext
  change (i.val + ((1 : Fin (2 * s + 1)) : ℕ)) % (2 * s + 1) = 0
  rw [hi, fin_odd_val_one hs, Nat.mod_self]

/-- The odd cycle `C_{2s+1}` on `Fin (2 * s + 1)` (`s ≥ 1`). -/
private def oddCycleGraph (s : ℕ) (hs : 1 ≤ s) : SimpleGraph (Fin (2 * s + 1)) where
  Adj a b := b = a + 1 ∨ b = a - 1
  symm a b h := by
    rcases h with rfl | rfl
    · right; abel
    · left; abel
  loopless a h := by
    rcases h with h1 | h1
    · exact fin_odd_ne_add_one hs a h1
    · exact fin_odd_ne_sub_one hs a h1

private instance oddCycleGraph_decRel (s : ℕ) (hs : 1 ≤ s) :
    DecidableRel (oddCycleGraph s hs).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma oddCycleGraph_not_graphBound_one {s : ℕ} (hs : 1 ≤ s) :
    ¬ GraphBound (oddCycleGraph s hs) 1 := by
  have hne_pm := fin_odd_add_one_ne_sub_one hs
  have hne_p := fin_odd_ne_add_one hs
  have hne_m := fin_odd_ne_sub_one hs
  let rankFn : Fin (2 * s + 1) → Fin (2 * s + 1) → ℕ := fun a b ↦
    if b = a + 1 then 1 else if b = a - 1 then 2 else 3
  have hself : ∀ a : Fin (2 * s + 1), rankFn a a = 3 := fun a ↦ by
    simp [rankFn, hne_p a, hne_m a]
  have hdeg : ∀ a : Fin (2 * s + 1), (oddCycleGraph s hs).degree a + 1 = 3 := by
    intro a
    rw [← hself a]
    refine GraphProfile.degree_add_one_eq_of_surj (G := oddCycleGraph s hs) rankFn a
      (by rw [hself a]; omega) ?_ ?_ ?_ ?_
    · intro b hb; rcases hb with rfl | rfl <;> simp [rankFn, (hne_pm a).symm]
    · intro b hb; rw [hself a]; rcases hb with rfl | rfl <;> simp [rankFn, (hne_pm a).symm]
    · intro b₁ b₂ h1 h2 heq
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · simp [rankFn, (hne_pm a).symm] at heq
      · simp [rankFn, (hne_pm a).symm] at heq
      · rfl
    · intro r hr1 hr2
      rw [hself a] at hr2
      have hr : r = 1 ∨ r = 2 := by omega
      rcases hr with rfl | rfl
      · exact ⟨a + 1, Or.inl rfl, by simp [rankFn]⟩
      · exact ⟨a - 1, Or.inr rfl, by simp [rankFn, (hne_pm a).symm]⟩
  let prof : GraphProfile (oddCycleGraph s hs) := {
    rank := rankFn
    rank_pos := fun a b hb ↦ by
      rcases hb with rfl | rfl <;> simp [rankFn, (hne_pm a).symm]
    rank_le := fun a b hb ↦ by
      have hd := hdeg a
      rcases hb with rfl | rfl <;> simp [rankFn, (hne_pm a).symm] <;> omega
    rank_inj := fun a b₁ b₂ h1 h2 heq ↦ by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · simp [rankFn, (hne_pm a).symm] at heq
      · simp [rankFn, (hne_pm a).symm] at heq
      · rfl
    rank_self := fun a ↦ by rw [hself a, hdeg a]
  }
  intro hgb
  obtain ⟨μ, hacc, hstab⟩ := hgb prof
  have hodd : Odd (Fintype.card (Fin (2 * s + 1))) := by
    rw [Fintype.card_fin]; exact ⟨s, rfl⟩
  obtain ⟨a₀, ha₀⟩ := exists_fixed_of_involutive_odd hodd μ.val μ.2
  have hadj : (oddCycleGraph s hs).Adj a₀ (a₀ - 1) := Or.inr rfl
  have hne : μ.val a₀ ≠ a₀ - 1 := by
    rw [ha₀]; exact hne_m a₀
  have hr1 : prof.rank a₀ (a₀ - 1) + 1 ≤ prof.rank a₀ (μ.val a₀) := by
    rw [ha₀]
    change rankFn a₀ (a₀ - 1) + 1 ≤ rankFn a₀ a₀
    rw [hself a₀]
    simp [rankFn, (hne_pm a₀).symm]
  have hr2 : prof.rank (a₀ - 1) a₀ + 1 ≤ prof.rank (a₀ - 1) (μ.val (a₀ - 1)) := by
    have htop : prof.rank (a₀ - 1) a₀ = 1 := by
      change rankFn (a₀ - 1) a₀ = 1
      have hsubadd : a₀ = (a₀ - 1) + 1 := by abel
      dsimp [rankFn]
      rw [if_pos hsubadd]
    have hnot : μ.val (a₀ - 1) ≠ a₀ := by
      intro h
      have := congrArg μ.val h
      rw [μ.2, ha₀] at this
      exact hne_m a₀ this.symm
    have hge2 : 2 ≤ rankFn (a₀ - 1) (μ.val (a₀ - 1)) := by
      have hne1 : μ.val (a₀ - 1) ≠ (a₀ - 1) + 1 := by
        intro h; apply hnot; rw [h]; abel
      dsimp [rankFn]
      rw [if_neg hne1]
      split_ifs <;> omega
    rw [htop]
    exact hge2
  exact hstab a₀ (a₀ - 1) ⟨hadj, hne, hr1, hr2⟩

/-- From an odd closed walk in `G`, extract a simple odd cycle (`p.IsCycle ∧ Odd p.length`). -/
private lemma exists_odd_cycle_of_odd_closed_walk {V : Type*} {G : SimpleGraph V}
    {u : V} (w : G.Walk u u) (hodd : Odd w.length) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ Odd p.length := by
  classical
  suffices h : ∀ n : ℕ, ∀ (v : V) (q : G.Walk v v), q.length = n → Odd q.length →
      ∃ (z : V) (p : G.Walk z z), p.IsCycle ∧ Odd p.length by
    exact h w.length u w rfl hodd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v q hqlen hqodd
    have hne_nil : q ≠ SimpleGraph.Walk.nil := by
      rintro rfl
      simp at hqodd
    have hlen_ge_3 : 3 ≤ q.length := by
      cases q with
      | nil => exact absurd rfl hne_nil
      | @cons _ x _ hvx q1 =>
        cases q1 with
        | nil => exact absurd hvx (G.loopless _)
        | @cons _ y _ hxy q2 =>
          cases q2 with
          | nil =>
            simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hqodd
            obtain ⟨m, hm⟩ := hqodd; omega
          | cons _ _ =>
            simp only [SimpleGraph.Walk.length_cons]
            omega
    by_cases hnd : q.support.tail.Nodup
    · have htrail : q.IsTrail := by
        cases hq_eq : q with
        | nil => exact absurd hq_eq hne_nil
        | @cons _ x _ hvx q1 =>
          have hnd1 : q1.support.Nodup := by
            rw [hq_eq, SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
            exact hnd
          have hq1_path : q1.IsPath := SimpleGraph.Walk.IsPath.mk' hnd1
          have hq1_len : 2 ≤ q1.length := by
            rw [hq_eq, SimpleGraph.Walk.length_cons] at hlen_ge_3; omega
          refine ⟨?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
          refine ⟨?_, hq1_path.isTrail.edges_nodup⟩
          intro hmem
          cases hq1_eq : q1 with
          | nil =>
            rw [hq1_eq] at hq1_len; simp at hq1_len
          | @cons _ y _ hxy q2 =>
            rw [hq1_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem2
            · have hyv : y = v := by
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1 (G.ne_of_adj hvx)
                · exact h1.symm
              rw [hq1_eq, SimpleGraph.Walk.support_cons] at hnd1
              cases hq2_eq : q2 with
              | nil =>
                rw [hq1_eq, hq2_eq] at hq1_len; simp at hq1_len
              | @cons _ z _ hyz q3 =>
                rw [hq2_eq, SimpleGraph.Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd1
                have hy_in : y ∈ q3.support := hyv ▸ q3.end_mem_support
                exact hnd1.2.1 hy_in
            · have hx_in : x ∈ q2.support :=
                SimpleGraph.Walk.fst_mem_support_of_mem_edges q2 (Sym2.eq_swap ▸ hmem2)
              rw [hq1_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd1
              exact hnd1.1 hx_in
      exact ⟨v, q, { edges_nodup := htrail.edges_nodup, ne_nil := hne_nil, support_nodup := hnd }, hqodd⟩
    · cases hq_eq : q with
      | nil => exact absurd hq_eq hne_nil
      | @cons _ x _ hvx q1 =>
        have hnot_nd1 : ¬ q1.support.Nodup := by
          rw [hq_eq, SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
          exact hnd
        have hsplit : ∀ {a b : V} (r : G.Walk a b), ¬ r.support.Nodup →
            ∃ (z : V) (r₁ : G.Walk a z) (r₂ : G.Walk z z) (r₃ : G.Walk z b),
              0 < r₂.length ∧ r.length = r₁.length + r₂.length + r₃.length := by
          intro a b r
          induction r with
          | nil => intro h; exact absurd (by simp) h
          | @cons a c b hac r' ihr =>
            intro hnot
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnot
            by_cases ha_in : a ∈ r'.support
            · let r₂ := SimpleGraph.Walk.cons hac (r'.takeUntil a ha_in)
              let r₃ := r'.dropUntil a ha_in
              have hlen : r'.length = (r'.takeUntil a ha_in).length + r₃.length := by
                have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec r' ha_in)
                rw [SimpleGraph.Walk.length_append] at this
                exact this.symm
              refine ⟨a, SimpleGraph.Walk.nil, r₂, r₃, ?_, ?_⟩
              · simp [r₂]
              · simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, r₂]
                omega
            · have hnot' : ¬ r'.support.Nodup := fun hnd' ↦ hnot ⟨ha_in, hnd'⟩
              obtain ⟨z, r₁, r₂, r₃, hpos, hlen⟩ := ihr hnot'
              refine ⟨z, SimpleGraph.Walk.cons hac r₁, r₂, r₃, hpos, ?_⟩
              simp only [SimpleGraph.Walk.length_cons]
              omega
        obtain ⟨z, r₁, r₂, r₃, hpos2, hlen1⟩ := hsplit q1 hnot_nd1
        let q_short : G.Walk v v := (SimpleGraph.Walk.cons hvx r₁).append r₃
        have hlen_sum : q.length = q_short.length + r₂.length := by
          rw [hq_eq]
          simp only [q_short, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
          omega
        have hpos_short : 0 < q_short.length := by
          simp [q_short]
        rcases Nat.even_or_odd r₂.length with hev2 | hodd2
        · have hodd_short : Odd q_short.length := by
            obtain ⟨a, ha⟩ := hev2
            obtain ⟨b, hb⟩ := hqodd
            exact ⟨b - a, by omega⟩
          exact ih q_short.length (by omega) v q_short rfl hodd_short
        · exact ih r₂.length (by omega) z r₂ rfl hodd2

/-- If `G` contains no simple odd cycle, then `G` is bipartite (`2`-colorable). -/
theorem exists_bipartite_of_no_odd_cycle {V : Type*} {G : SimpleGraph V}
    (hno : ∀ (u : V) (p : G.Walk u u), p.IsCycle → Even p.length) :
    ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v := by
  classical
  have hno_walk : ∀ (u : V) (w : G.Walk u u), Even w.length := by
    intro u w
    rcases Nat.even_or_odd w.length with hev | hodd
    · exact hev
    · obtain ⟨z, p, hp, hpodd⟩ := exists_odd_cycle_of_odd_closed_walk w hodd
      have hpev := hno z p hp
      obtain ⟨a, ha⟩ := hpev
      obtain ⟨b, hb⟩ := hpodd
      omega
  let rep : G.ConnectedComponent → V := fun c ↦ Classical.choose c.exists_rep
  have hrep : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
    fun c ↦ Classical.choose_spec c.exists_rep
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := by
    intro v
    rw [← SimpleGraph.ConnectedComponent.eq]
    exact hrep (G.connectedComponentMk v)
  let walkTo : ∀ v : V, G.Walk (rep (G.connectedComponentMk v)) v :=
    fun v ↦ Classical.choice (hreach v)
  refine ⟨fun v ↦ decide (Odd (walkTo v).length), ?_⟩
  intro u v huv
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
  let wv : G.Walk (rep (G.connectedComponentMk u)) v :=
    SimpleGraph.Walk.copy (walkTo v) (congrArg rep hcomp.symm) rfl
  have hwv_len : wv.length = (walkTo v).length := by simp [wv]
  let closed : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
    (walkTo u).append (SimpleGraph.Walk.cons huv wv.reverse)
  have hev := hno_walk _ closed
  have hcl_len : closed.length = (walkTo u).length + 1 + (walkTo v).length := by
    simp only [closed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse, hwv_len]
    omega
  rw [hcl_len] at hev
  intro heq
  have hiff : Odd (walkTo u).length ↔ Odd (walkTo v).length := by
    have := congrArg (· = true) heq
    simpa using this
  obtain ⟨m, hm⟩ := hev
  rcases Nat.even_or_odd (walkTo u).length with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hnotv : ¬ Odd (walkTo v).length := fun hv ↦ by
      obtain ⟨b, hb⟩ := hiff.mpr hv; omega
    rcases Nat.even_or_odd (walkTo v).length with ⟨b, hb⟩ | hv
    · omega
    · exact hnotv hv
  · obtain ⟨b, hb⟩ := hiff.mp ⟨a, ha⟩
    omega

/-- Any simple odd cycle `p` in `G` induces a `2`-connected subgraph `G[p.support]` with
`graphThreshold ≥ 2` (and hence `graphThreshold G ≥ 2`). -/
theorem odd_cycle_induce_isTwoConnected_and_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (p : G.Walk u u)
    (hp : p.IsCycle) (hodd : Odd p.length) :
    IsTwoConnected (G.induce (p.support.toFinset : Set V)) ∧
      2 ≤ graphThreshold (G.induce (p.support.toFinset : Set V)) ∧
      2 ≤ graphThreshold G := by
  classical
  let S : Finset V := p.support.toFinset
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  obtain ⟨s, hs_eq⟩ := hodd
  have hs1 : 1 ≤ s := by omega
  have htaillen : p.support.tail.length = 2 * s + 1 := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  have hgetVert_mem : ∀ i : Fin (2 * s + 1), p.getVert (i.val + 1) ∈ S := by
    intro i
    exact List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p (i.val + 1))
  have hgetVert_eq_tail : ∀ i : Fin (2 * s + 1),
      p.getVert (i.val + 1) = p.support.tail[i.val]'(by omega) := by
    intro i
    have hlt : i.val + 1 < p.support.length := by
      rw [SimpleGraph.Walk.length_support]; omega
    rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
  let f : Fin (2 * s + 1) → ↥(S : Set V) := fun i ↦ ⟨p.getVert (i.val + 1), hgetVert_mem i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : p.getVert (i.val + 1) = p.getVert (j.val + 1) := congrArg Subtype.val hij
    rw [hgetVert_eq_tail i, hgetVert_eq_tail j] at hval
    have hnd := hp.support_nodup
    have hidx := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hval
    exact Fin.ext (by simpa using congrArg Fin.val hidx)
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    have hv_supp : v ∈ p.support := List.mem_toFinset.mp hv
    have hv_tail : v ∈ p.support.tail := by
      cases hp_eq : p with
      | nil => exact absurd hp_eq hp.ne_nil
      | @cons _ w _ huw rest =>
        rw [hp_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hv_supp
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        rcases hv_supp with rfl | hv_rest
        · exact rest.end_mem_support
        · exact hv_rest
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_tail
    refine ⟨⟨idx, by omega⟩, Subtype.ext ?_⟩
    show p.getVert (idx + 1) = v
    rw [hgetVert_eq_tail ⟨idx, by omega⟩]
    exact hget
  let e : Fin (2 * s + 1) ≃ ↥(S : Set V) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hadj_succ : ∀ i : Fin (2 * s + 1), (G.induce (S : Set V)).Adj (e i) (e (i + 1)) := by
    intro i
    change G.Adj (p.getVert (i.val + 1)) (p.getVert ((i + 1).val + 1))
    by_cases hlast : i.val < 2 * s
    · rw [fin_odd_add_one_val hs1 hlast]
      exact p.adj_getVert_succ (by omega)
    · have hi : i.val = 2 * s := by omega
      have h0 : i + 1 = 0 := fin_odd_last_add_one hs1 hi
      rw [h0, hi]
      have hend : p.getVert (2 * s + 1) = p.getVert 0 := by
        rw [← hs_eq, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      rw [hend]
      exact p.adj_getVert_succ (by omega)
  have hadj_map : ∀ a b : Fin (2 * s + 1), (oddCycleGraph s hs1).Adj a b →
      (G.induce (S : Set V)).Adj (e a) (e b) := by
    intro a b hab
    rcases hab with rfl | rfl
    · exact hadj_succ a
    · have h := hadj_succ (a - 1)
      have ha : (a - 1) + 1 = a := by abel
      rw [ha] at h
      exact h.symm
  have h2c : IsTwoConnected (G.induce (S : Set V)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Fintype.card_congr e, Fintype.card_fin]; omega
    · haveI : Nonempty ↥(S : Set V) := ⟨e 0⟩
      have hreach0 : ∀ k : ℕ, (hk : k < 2 * s + 1) →
          (G.induce (S : Set V)).Reachable (e 0) (e ⟨k, hk⟩) := by
        intro k
        induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          intro hm
          have hstep := hadj_succ ⟨m, by omega⟩
          have hadd : (⟨m, by omega⟩ : Fin (2 * s + 1)) + 1 = ⟨m + 1, hm⟩ := by
            ext
            exact fin_odd_add_one_val hs1 (i := ⟨m, by omega⟩) (show m < 2 * s by omega)
          rw [hadd] at hstep
          exact (ih (by omega)).trans hstep.reachable
      have hreach_all : ∀ a : ↥(S : Set V), (G.induce (S : Set V)).Reachable (e 0) a := by
        intro a
        have h := hreach0 (e.symm a).val (e.symm a).isLt
        have hfin : (⟨(e.symm a).val, (e.symm a).isLt⟩ : Fin (2 * s + 1)) = e.symm a := Fin.eta _ _
        rw [hfin, e.apply_symm_apply] at h
        exact h
      exact ⟨fun a b ↦ (hreach_all a).symm.trans (hreach_all b)⟩
    · intro v
      let i₀ := e.symm v
      have hv_eq : e i₀ = v := e.apply_symm_apply v
      let H := (G.induce (S : Set V)).induce {x : ↥(S : Set V) | x ≠ v}
      have hne_del : ∀ k : ℕ, 1 ≤ k → (hklt : k < 2 * s + 1) →
          e (i₀ + ⟨k, hklt⟩) ≠ v := by
        intro k hk1 hklt heq
        rw [← hv_eq] at heq
        have hfin : i₀ + ⟨k, hklt⟩ = i₀ := e.injective heq
        have hz : (⟨k, hklt⟩ : Fin (2 * s + 1)) = 0 := by
          have := congrArg (· - i₀) hfin; simpa [add_sub_cancel_left] using this
        have := congrArg Fin.val hz
        simp at this; omega
      let base : {x : ↥(S : Set V) | x ≠ v} :=
        ⟨e (i₀ + ⟨1, by omega⟩), hne_del 1 le_rfl (by omega)⟩
      haveI : Nonempty {x : ↥(S : Set V) | x ≠ v} := ⟨base⟩
      have hpath : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hklt : k < 2 * s + 1) →
          H.Reachable base ⟨e (i₀ + ⟨k, hklt⟩), hne_del k hk1 hklt⟩ := by
        intro k
        induction k with
        | zero => intro hk1; omega
        | succ m ih =>
          intro _ hm
          by_cases hm0 : m = 0
          · subst hm0; exact SimpleGraph.Reachable.refl _
          · have hm1 : 1 ≤ m := by omega
            have hprev := ih hm1 (by omega)
            have hstep : H.Adj ⟨e (i₀ + ⟨m, by omega⟩), hne_del m hm1 (by omega)⟩
                ⟨e (i₀ + ⟨m + 1, hm⟩), hne_del (m + 1) (by omega) hm⟩ := by
              change (G.induce (S : Set V)).Adj (e (i₀ + ⟨m, by omega⟩)) (e (i₀ + ⟨m + 1, hm⟩))
              have hadd : (i₀ + ⟨m, by omega⟩) + 1 = i₀ + ⟨m + 1, hm⟩ := by
                have h1 : (⟨m, by omega⟩ : Fin (2 * s + 1)) + 1 = ⟨m + 1, hm⟩ := by
                  ext
                  exact fin_odd_add_one_val hs1 (i := ⟨m, by omega⟩) (show m < 2 * s by omega)
                rw [add_assoc, h1]
              rw [← hadd]
              exact hadj_succ _
            exact hprev.trans hstep.reachable
      have hreach_all : ∀ x : {x : ↥(S : Set V) | x ≠ v}, H.Reachable base x := by
        rintro ⟨x, hx⟩
        let d : Fin (2 * s + 1) := e.symm x - i₀
        have hd_pos : 1 ≤ d.val := by
          by_contra h0
          have hd0 : d = 0 := Fin.ext (by show d.val = 0; omega)
          have : e.symm x = i₀ := sub_eq_zero.mp hd0
          exact hx (by rw [← hv_eq, ← this, e.apply_symm_apply])
        have heq_x : e (i₀ + ⟨d.val, d.isLt⟩) = x := by
          have : i₀ + d = e.symm x := by simp [d]
          simpa [this] using e.apply_symm_apply x
        have hr := hpath d.val hd_pos d.isLt
        convert hr using 1
        exact Subtype.ext heq_x.symm
      exact ⟨fun a b ↦ (hreach_all a).symm.trans (hreach_all b)⟩
  let Gpull : SimpleGraph (Fin (2 * s + 1)) := {
    Adj := fun a b ↦ (G.induce (S : Set V)).Adj (e a) (e b)
    symm := fun _ _ h ↦ h.symm
    loopless := fun _ h ↦ (G.induce (S : Set V)).loopless _ h
  }
  have hle : oddCycleGraph s hs1 ≤ Gpull := hadj_map
  have hnot1 : ¬ GraphBound (G.induce (S : Set V)) 1 := by
    intro hgb
    have hpull : GraphBound Gpull 1 :=
      GraphBound.of_equiv e (fun _ _ ↦ Iff.rfl) hgb
    exact oddCycleGraph_not_graphBound_one hs1 (GraphBound.mono hle hpull)
  have hge2_S : 2 ≤ graphThreshold (G.induce (S : Set V)) := by
    have h1 := (graphThreshold_spec (G.induce (S : Set V))).1
    by_contra hlt
    have heq1 : graphThreshold (G.induce (S : Set V)) = 1 := by omega
    have hgb1 := (graphThreshold_spec (G.induce (S : Set V))).2
    rw [heq1] at hgb1
    exact hnot1 hgb1
  have hge2_G : 2 ≤ graphThreshold G := le_trans hge2_S (graphThreshold_induce_le (S : Set V))
  exact ⟨h2c, hge2_S, hge2_G⟩

end OddCycleBase

/-- **Exact characterization of threshold-`1` graphs (Gale–Shapley 1962; Abeledo–Isaak 1991).**
A finite simple graph `G` has `graphThreshold G = 1` if and only if `G` is bipartite (`2`-colorable). -/
theorem graphThreshold_eq_one_iff_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphThreshold G = 1 ↔ ∃ col : V → Bool, ∀ u v, G.Adj u v → col u ≠ col v := by
  constructor
  · intro h1
    refine exists_bipartite_of_no_odd_cycle (G := G) ?_
    intro u p hp
    rcases Nat.even_or_odd p.length with hev | hodd
    · exact hev
    · have hge2 := (odd_cycle_induce_isTwoConnected_and_ge_two p hp hodd).2.2
      omega
  · rintro ⟨col, hcol⟩
    exact graphThreshold_eq_one_of_bipartite col hcol

/-- Mathlib `SimpleGraph.Colorable 2` form of `graphThreshold_eq_one_iff_bipartite`. -/
theorem graphThreshold_eq_one_iff_colorable_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphThreshold G = 1 ↔ G.Colorable 2 := by
  rw [graphThreshold_eq_one_iff_bipartite]
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if col v then (1 : Fin 2) else 0) ?_⟩
    intro u v huv
    have hne := hcol u v huv
    cases hu : col u <;> cases hv : col v <;> simp_all
  · rintro ⟨c⟩
    refine ⟨fun v ↦ decide (c v = 1), fun u v huv ↦ ?_⟩
    have hne : c u ≠ c v := c.valid huv
    have hcu : c u = 0 ∨ c u = 1 := by
      have := (c u).isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp this with h0 | h1
      · left; exact Fin.ext (by omega)
      · right; exact Fin.ext h1
    have hcv : c v = 0 ∨ c v = 1 := by
      have := (c v).isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp this with h0 | h1
      · left; exact Fin.ext (by omega)
      · right; exact Fin.ext h1
    rcases hcu with hu | hu <;> rcases hcv with hv | hv <;> simp_all

/-- A finite simple graph `G` has `graphThreshold G = 1` if and only if it has no simple odd cycle. -/
theorem graphThreshold_eq_one_iff_no_odd_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphThreshold G = 1 ↔ ∀ (u : V) (p : G.Walk u u), p.IsCycle → Even p.length := by
  rw [graphThreshold_eq_one_iff_bipartite]
  constructor
  · rintro ⟨col, hcol⟩ u p _
    have hpar : ∀ {a b : V} (q : G.Walk a b),
        (col a = col b ↔ Even q.length) := by
      intro a b q
      induction q with
      | nil => simp
      | @cons x y z hxy q' ih =>
        have hne : col x ≠ col y := hcol x y hxy
        simp only [SimpleGraph.Walk.length_cons]
        cases hx : col x <;> cases hy : col y <;> cases hz : col z <;> simp_all [Nat.even_add_one]
    exact (hpar p).mp rfl
  · exact exists_bipartite_of_no_odd_cycle

/-! ### Section 2: Edge-bipartization, odd-cycle transversal, and block-threshold definitions -/

/-- `G` has **edge-bipartization number** (Harary frustration index) at most `r` (`eb(G) ≤ r`):
deleting at most `r` edges leaves a bipartite (`2`-colorable) graph. -/
def EdgeBipartizationLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ E' : Finset (Sym2 V), E'.card ≤ r ∧
    ∃ col : V → Bool, ∀ u v, G.Adj u v → s(u, v) ∉ E' → col u ≠ col v

/-- `G` has **odd-cycle transversal number** (vertex bipartization number) at most `r` (`oct(G) ≤ r`):
deleting at most `r` vertices leaves a bipartite (`2`-colorable) graph. -/
def OddCycleTransversalLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ r ∧
    ∃ col : V → Bool, ∀ u v, G.Adj u v → u ∉ S → v ∉ S → col u ≠ col v

/-- Every `2`-connected induced subgraph (block) of `G` has stability threshold at most `b`. -/
def BlockThresholdLe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) : Prop :=
  ∀ S : Finset V, IsTwoConnected (G.induce (S : Set V)) →
    graphThreshold (G.induce (S : Set V)) ≤ b

/-- Always `oct(G) ≤ eb(G)`: picking one endpoint per deleted edge gives an odd-cycle transversal. -/
theorem oddCycleTransversalLe_of_edgeBipartizationLe {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (h : EdgeBipartizationLe G r) :
    OddCycleTransversalLe G r := by
  classical
  rcases h with ⟨E', hcard, col, hcol⟩
  let pick : Sym2 V → V := fun e ↦ (Quot.out e).1
  refine ⟨E'.image pick, le_trans Finset.card_image_le hcard, col, ?_⟩
  intro u v huv hu hv
  refine hcol u v huv ?_
  intro hmem
  have hpk : pick s(u, v) ∈ E'.image pick := Finset.mem_image_of_mem pick hmem
  have hpair : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
  have hmem_sym2 : pick s(u, v) ∈ s(u, v) := by
    have h1 : (Quot.out s(u, v)).1 ∈ s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) :=
      Sym2.mem_mk_left _ _
    rwa [hpair] at h1
  rcases Sym2.mem_iff.mp hmem_sym2 with h1 | h2
  · exact hu (h1 ▸ hpk)
  · exact hv (h2 ▸ hpk)

/-- `eb(G) = 0 ↔ K(G) = 1`. -/
theorem edgeBipartizationLe_zero_iff_graphThreshold_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    EdgeBipartizationLe G 0 ↔ graphThreshold G = 1 := by
  rw [graphThreshold_eq_one_iff_bipartite]
  constructor
  · rintro ⟨E', hcard, col, hcol⟩
    have hE0 : E' = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨col, fun u v huv ↦ hcol u v huv (by simp [hE0])⟩
  · rintro ⟨col, hcol⟩
    exact ⟨∅, by simp, col, fun u v huv _ ↦ hcol u v huv⟩

/-- `oct(G) = 0 ↔ K(G) = 1`. -/
theorem oddCycleTransversalLe_zero_iff_graphThreshold_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    OddCycleTransversalLe G 0 ↔ graphThreshold G = 1 := by
  rw [graphThreshold_eq_one_iff_bipartite]
  constructor
  · rintro ⟨S, hcard, col, hcol⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨col, fun u v huv ↦ hcol u v huv (by simp [hS0]) (by simp [hS0])⟩
  · rintro ⟨col, hcol⟩
    exact ⟨∅, by simp, col, fun u v huv _ _ ↦ hcol u v huv⟩

/-- **Exact block-threshold base case:** every `2`-connected block has `K(B) ≤ 1` if and only if
`G` itself has `K(G) = 1` (equivalently, `G` is bipartite). -/
theorem blockThresholdLe_one_iff_graphThreshold_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    BlockThresholdLe G 1 ↔ graphThreshold G = 1 := by
  constructor
  · intro hblk
    rw [graphThreshold_eq_one_iff_no_odd_cycle]
    intro u p hp
    rcases Nat.even_or_odd p.length with hev | hodd
    · exact hev
    · obtain ⟨h2c, hge2, _⟩ := odd_cycle_induce_isTwoConnected_and_ge_two p hp hodd
      have hle1 := hblk p.support.toFinset h2c
      omega
  · intro h1 S _
    have hle := graphThreshold_induce_le (G := G) (S : Set V)
    omega

/-! ### Section 3: General bridge & odd-cycle helper lemmas -/

/-- A closed trail cannot traverse a cut-edge `s(a, b)` that is the unique edge crossing a `Bool`
cut `f : V → Bool`. -/
private lemma not_mem_edges_of_unique_cut_edge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (f : V → Bool) {a b : V} (hfab : f a ≠ f b)
    (huniq : ∀ u v, G.Adj u v → f u ≠ f v → s(u, v) = s(a, b))
    {u : V} (p : G.Walk u u) (hp : p.IsTrail) :
    s(a, b) ∉ p.edges := by
  have hpar : ∀ {x y : V} (q : G.Walk x y),
      Even (q.edges.count s(a, b)) ↔ f x = f y := by
    intro x y q
    induction q with
    | nil => simp
    | @cons x y z hxy q' ih =>
      rw [SimpleGraph.Walk.edges_cons, List.count_cons]
      by_cases he : s(x, y) = s(a, b)
      · have hne : f x ≠ f y := by
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hfab
          · exact hfab.symm
        simp only [he, beq_self_eq_true, ↓reduceIte, Nat.even_add_one]
        rw [ih]
        cases hx : f x <;> cases hy : f y <;> cases hz : f z <;> simp_all
      · have heq : f x = f y := by
          by_contra hne
          exact he (huniq x y hxy hne)
        have hbeq : (s(x, y) == s(a, b)) = false := beq_false_of_ne he
        simp only [hbeq]
        rw [heq]
        exact ih
  have hev : Even (p.edges.count s(a, b)) := (hpar p).mpr rfl
  intro hmem
  have hcnt : p.edges.count s(a, b) = 1 := List.count_eq_one_of_mem hp.edges_nodup hmem
  rw [hcnt] at hev
  exact absurd hev (by decide)

/-- If deleting a single edge `e*` leaves a bipartite coloring `col`, then every odd closed walk
must contain `e*` in its edge list. -/
private lemma mem_edges_of_odd_walk_single_bad_edge {V : Type*}
    {G : SimpleGraph V} {e : Sym2 V} (col : V → Bool)
    (hcol : ∀ u v, G.Adj u v → s(u, v) ≠ e → col u ≠ col v)
    {u : V} (p : G.Walk u u) (hodd : Odd p.length) :
    e ∈ p.edges := by
  by_contra hnot
  have hpar : ∀ {x y : V} (q : G.Walk x y), e ∉ q.edges → (col x = col y ↔ Even q.length) := by
    intro x y q
    induction q with
    | nil => intro _; simp
    | @cons x y z hxy q' ih =>
      intro hnq
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnq
      have hne : col x ≠ col y := hcol x y hxy (Ne.symm hnq.1)
      have ih' := ih hnq.2
      simp only [SimpleGraph.Walk.length_cons]
      cases hx : col x <;> cases hy : col y <;> cases hz : col z <;> simp_all [Nat.even_add_one]
  have hev : Even p.length := (hpar p hnot).mp rfl
  obtain ⟨a, ha⟩ := hev
  obtain ⟨b, hb⟩ := hodd
  omega

/-- If a walk starts at `x` with `f x = b` and never crosses any edge with `f u ≠ f v`, then
every vertex in its support has `f v = b`. -/
private lemma walk_const_of_no_crossing {V : Type*} {G : SimpleGraph V}
    (f : V → Bool) {x y : V} (q : G.Walk x y)
    (hno : ∀ u v, s(u, v) ∈ q.edges → f u = f v) :
    ∀ v ∈ q.support, f v = f x := by
  induction q with
  | nil =>
    intro v hv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    rw [hv]
  | @cons a c d hac q' ih =>
    intro v hv
    have hfac : f a = f c := hno a c (by simp)
    have hno' : ∀ u w, s(u, w) ∈ q'.edges → f u = f w :=
      fun u w hmem ↦ hno u w (by simp [hmem])
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · rfl
    · rw [ih hno' v hv', hfac]

/-! ### Section 4: The bipartite-gadget odd-cycle family `EdgeBip.G k s` -/

namespace EdgeBip

/-- Vertex type of `EdgeBip.G k s`: a core odd cycle `C_{2s+1}` with `2k - 2` bipartite
`K_{k, k}` + `(k - 1)`-leaf gadgets attached to each core vertex by a single bridge. -/
inductive V (k s : ℕ) where
  | core  (c : Fin (2 * s + 1))
  | root  (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2))
  | left  (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2)) (i : Fin k)
  | right (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2)) (r : Fin (k - 1))
  | leaf  (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2)) (l : Fin (k - 1))
  deriving DecidableEq

/-- Explicit equivalence for `Fintype (V k s)` and exact cardinality. -/
def vEquiv (k s : ℕ) :
    V k s ≃
      Fin (2 * s + 1) ⊕
      (Fin (2 * s + 1) × Fin (2 * k - 2)) ⊕
      (Fin (2 * s + 1) × Fin (2 * k - 2) × Fin k) ⊕
      (Fin (2 * s + 1) × Fin (2 * k - 2) × Fin (k - 1)) ⊕
      (Fin (2 * s + 1) × Fin (2 * k - 2) × Fin (k - 1)) where
  toFun
    | .core c => Sum.inl c
    | .root c j => Sum.inr (Sum.inl (c, j))
    | .left c j i => Sum.inr (Sum.inr (Sum.inl (c, j, i)))
    | .right c j r => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, j, r))))
    | .leaf c j l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, j, l))))
  invFun
    | Sum.inl c => .core c
    | Sum.inr (Sum.inl (c, j)) => .root c j
    | Sum.inr (Sum.inr (Sum.inl (c, j, i))) => .left c j i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, j, r)))) => .right c j r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, j, l)))) => .leaf c j l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with c | ⟨c, j⟩ | ⟨c, j, i⟩ | ⟨c, j, r⟩ | ⟨c, j, l⟩ <;> rfl

instance instFintype (k s : ℕ) : Fintype (V k s) :=
  Fintype.ofEquiv _ (vEquiv k s).symm

lemma card_odd (k s : ℕ) : Odd (Fintype.card (V k s)) := by
  have hc : Fintype.card (V k s) =
      (2 * s + 1) +
      (2 * s + 1) * (2 * k - 2) +
      (2 * s + 1) * ((2 * k - 2) * k) +
      (2 * s + 1) * ((2 * k - 2) * (k - 1)) +
      (2 * s + 1) * ((2 * k - 2) * (k - 1)) := by
    rw [Fintype.card_congr (vEquiv k s)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  rw [hc]
  have hev : Even (2 * k - 2) := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ := hev
  rw [hm]
  refine ⟨s + (2 * s + 1) * m + (2 * s + 1) * (m * k) +
    (2 * s + 1) * (m * (k - 1)) + (2 * s + 1) * (m * (k - 1)), ?_⟩
  ring

/-- Adjacency relation of `EdgeBip.G k s`. -/
def adjRel (k s : ℕ) : V k s → V k s → Prop
  | .core c₁, .core c₂ => c₂ = c₁ + 1 ∨ c₂ = c₁ - 1
  | .core c₁, .root c₂ _ => c₁ = c₂
  | .root c₁ _, .core c₂ => c₁ = c₂
  | .root c₁ j₁, .left c₂ j₂ _ => c₁ = c₂ ∧ j₁ = j₂
  | .left c₁ j₁ _, .root c₂ j₂ => c₁ = c₂ ∧ j₁ = j₂
  | .root c₁ j₁, .leaf c₂ j₂ _ => c₁ = c₂ ∧ j₁ = j₂
  | .leaf c₁ j₁ _, .root c₂ j₂ => c₁ = c₂ ∧ j₁ = j₂
  | .left c₁ j₁ _, .right c₂ j₂ _ => c₁ = c₂ ∧ j₁ = j₂
  | .right c₁ j₁ _, .left c₂ j₂ _ => c₁ = c₂ ∧ j₁ = j₂
  | _, _ => False

instance adjRel_dec (k s : ℕ) : DecidableRel (adjRel k s) := fun x y ↦ by
  cases x <;> cases y <;> dsimp [adjRel] <;> infer_instance

/-- The graph `EdgeBip.G k s` (`k ≥ 1`, `s ≥ 1`). -/
def G (k s : ℕ) (hs : 1 ≤ s) : SimpleGraph (V k s) where
  Adj := adjRel k s
  symm x y h := by
    cases x <;> cases y <;> simp only [adjRel] at h ⊢
    · rcases h with rfl | rfl
      · right; abel
      · left; abel
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless x h := by
    cases x <;> simp only [adjRel] at h
    rcases h with h1 | h1
    · exact fin_odd_ne_add_one hs _ h1
    · exact fin_odd_ne_sub_one hs _ h1

instance G_decRel (k s : ℕ) (hs : 1 ≤ s) : DecidableRel (G k s hs).Adj :=
  adjRel_dec k s

lemma G_connected {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) : (G k s hs).Connected := by
  haveI : Nonempty (V k s) := ⟨.core 0⟩
  have hcore : ∀ n : ℕ, (hn : n < 2 * s + 1) →
      (G k s hs).Reachable (.core 0) (.core ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hadj : (G k s hs).Adj (.core ⟨m, by omega⟩) (.core ⟨m + 1, hm⟩) := by
        left
        ext
        exact (fin_odd_add_one_val hs (i := ⟨m, by omega⟩) (show m < 2 * s by omega)).symm
      exact (ih (by omega)).trans hadj.reachable
  have hreach_all : ∀ x : V k s, (G k s hs).Reachable (.core 0) x := by
    intro x
    cases x with
    | core c =>
      have h := hcore c.val c.isLt
      simpa using h
    | root c j =>
      have h1 : (G k s hs).Reachable (.core 0) (.core c) := by simpa using hcore c.val c.isLt
      have h2 : (G k s hs).Adj (.core c) (.root c j) := rfl
      exact h1.trans h2.reachable
    | left c j i =>
      have h1 : (G k s hs).Reachable (.core 0) (.core c) := by simpa using hcore c.val c.isLt
      have h2 : (G k s hs).Adj (.core c) (.root c j) := rfl
      have h3 : (G k s hs).Adj (.root c j) (.left c j i) := ⟨rfl, rfl⟩
      exact (h1.trans h2.reachable).trans h3.reachable
    | right c j r =>
      have h1 : (G k s hs).Reachable (.core 0) (.core c) := by simpa using hcore c.val c.isLt
      have h2 : (G k s hs).Adj (.core c) (.root c j) := rfl
      have h3 : (G k s hs).Adj (.root c j) (.left c j ⟨0, by omega⟩) := ⟨rfl, rfl⟩
      have h4 : (G k s hs).Adj (.left c j ⟨0, by omega⟩) (.right c j r) := ⟨rfl, rfl⟩
      exact ((h1.trans h2.reachable).trans h3.reachable).trans h4.reachable
    | leaf c j l =>
      have h1 : (G k s hs).Reachable (.core 0) (.core c) := by simpa using hcore c.val c.isLt
      have h2 : (G k s hs).Adj (.core c) (.root c j) := rfl
      have h3 : (G k s hs).Adj (.root c j) (.leaf c j l) := ⟨rfl, rfl⟩
      exact (h1.trans h2.reachable).trans h3.reachable
  exact ⟨fun a b ↦ (hreach_all a).symm.trans (hreach_all b)⟩

/-- Explicit `2`-coloring of `EdgeBip.G k s` minus the single edge `{core 0, core lastS}`. -/
def lastS (s : ℕ) : Fin (2 * s + 1) := ⟨2 * s, by omega⟩

def coreColor (s : ℕ) (c : Fin (2 * s + 1)) : Bool := decide (c.val % 2 = 1)

def color (k s : ℕ) : V k s → Bool
  | .core c => coreColor s c
  | .root c _ => !(coreColor s c)
  | .left c _ _ => coreColor s c
  | .right c _ _ => !(coreColor s c)
  | .leaf c _ _ => coreColor s c

lemma color_proper_except_bad {k s : ℕ} (hs : 1 ≤ s) :
    ∀ u v : V k s, (G k s hs).Adj u v →
      s(u, v) ≠ s(.core 0, .core (lastS s)) → color k s u ≠ color k s v := by
  have hstep : ∀ c : Fin (2 * s + 1), c.val < 2 * s → coreColor s c ≠ coreColor s (c + 1) := by
    intro c hc
    unfold coreColor
    rw [fin_odd_add_one_val hs hc]
    intro h
    have hiff : c.val % 2 = 1 ↔ (c.val + 1) % 2 = 1 := by
      have := congrArg (· = true) h; simpa using this
    omega
  intro u v huv hne
  cases u <;> cases v <;> simp only [G, adjRel] at huv
  · rcases huv with rfl | rfl
    · rename_i c
      by_cases hlt : c.val < 2 * s
      · exact hstep c hlt
      · have hc : c = lastS s := Fin.ext (by show c.val = 2 * s; omega)
        have hc1 : c + 1 = 0 := fin_odd_last_add_one hs (by omega)
        exfalso; apply hne
        rw [hc1, hc, Sym2.eq_swap]
    · rename_i c
      let c' := c - 1
      have hc : c = c' + 1 := by simp [c']
      by_cases hlt : c'.val < 2 * s
      · change coreColor s c ≠ coreColor s c'
        rw [hc]
        exact (hstep c' hlt).symm
      · have hc' : c - 1 = lastS s := Fin.ext (by show c'.val = 2 * s; omega)
        have hc0 : c = 0 := by rw [hc]; exact fin_odd_last_add_one hs (by omega)
        exfalso; apply hne
        rw [hc', hc0]
  · subst huv; simp [color]
  · subst huv; simp [color]
  · rcases huv with ⟨rfl, rfl⟩; simp [color]
  · rcases huv with ⟨rfl, rfl⟩; simp [color]
  · rcases huv with ⟨rfl, rfl⟩; simp [color]
  · rcases huv with ⟨rfl, rfl⟩; simp [color]
  · rcases huv with ⟨rfl, rfl⟩; simp [color]
  · rcases huv with ⟨rfl, rfl⟩; simp [color]

lemma G_edgeBipartizationLe_one {k s : ℕ} (hs : 1 ≤ s) :
    EdgeBipartizationLe (G k s hs) 1 := by
  refine ⟨{s(.core 0, .core (lastS s))}, by simp, color k s, ?_⟩
  intro u v huv hnot
  rw [Finset.mem_singleton] at hnot
  exact color_proper_except_bad hs u v huv hnot

lemma G_oddCycleTransversalLe_one {k s : ℕ} (hs : 1 ≤ s) :
    OddCycleTransversalLe (G k s hs) 1 :=
  oddCycleTransversalLe_of_edgeBipartizationLe (G_edgeBipartizationLe_one hs)

/-- Indicator for gadget `(c, j)` (everything hanging off `core c` through `root c j`). -/
def inGadget (k s : ℕ) (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2)) : V k s → Bool
  | .core _ => false
  | .root c' j' => decide (c' = c ∧ j' = j)
  | .left c' j' _ => decide (c' = c ∧ j' = j)
  | .right c' j' _ => decide (c' = c ∧ j' = j)
  | .leaf c' j' _ => decide (c' = c ∧ j' = j)

lemma inGadget_unique_cut_edge {k s : ℕ} (hs : 1 ≤ s)
    (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2)) :
    ∀ u v : V k s, (G k s hs).Adj u v →
      inGadget k s c j u ≠ inGadget k s c j v →
      s(u, v) = s(.core c, .root c j) := by
  intro u v huv hne
  cases u <;> cases v <;> simp only [G, adjRel] at huv
  · simp [inGadget] at hne
  · subst huv
    rename_i c1 j1
    have hcj : c1 = c ∧ j1 = j := by
      by_contra hnot
      exact hne (by simp [inGadget, hnot])
    rw [hcj.1, hcj.2]
  · subst huv
    rename_i c1 j1
    have hcj : c1 = c ∧ j1 = j := by
      by_contra hnot
      exact hne (by simp [inGadget, hnot])
    rw [hcj.1, hcj.2, Sym2.eq_swap]
  · rcases huv with ⟨rfl, rfl⟩; simp [inGadget] at hne
  · rcases huv with ⟨rfl, rfl⟩; simp [inGadget] at hne
  · rcases huv with ⟨rfl, rfl⟩; simp [inGadget] at hne
  · rcases huv with ⟨rfl, rfl⟩; simp [inGadget] at hne
  · rcases huv with ⟨rfl, rfl⟩; simp [inGadget] at hne
  · rcases huv with ⟨rfl, rfl⟩; simp [inGadget] at hne

/-- Every simple odd cycle in `EdgeBip.G k s` stays entirely in the core cycle `{core c}`, has
vertex set equal to `{core c : c : Fin (2s + 1)}`, and has exact length `2s + 1`. -/
lemma G_unique_odd_cycle {k s : ℕ} (hs : 1 ≤ s) {u : V k s}
    (p : (G k s hs).Walk u u) (hp : p.IsCycle) (hodd : Odd p.length) :
    (∀ v ∈ p.support, ∃ c, v = .core c) ∧
      p.support.toFinset = Finset.univ.image V.core ∧
      p.length = 2 * s + 1 := by
  classical
  -- Step 1: p must contain the unique bad edge s(core 0, core (lastS s)), hence core 0 ∈ p.support.
  have hbad_mem : s(.core 0, .core (lastS s)) ∈ p.edges :=
    mem_edges_of_odd_walk_single_bad_edge (color k s) (color_proper_except_bad hs) p hodd
  have hcore0_mem : V.core 0 ∈ p.support :=
    SimpleGraph.Walk.fst_mem_support_of_mem_edges p hbad_mem
  -- Step 2: rotate p to start at core 0; the rotated cycle never crosses any gadget bridge.
  let p' : (G k s hs).Walk (.core 0) (.core 0) := p.rotate hcore0_mem
  have hp' : p'.IsCycle := hp.rotate hcore0_mem
  have hsupp_iff : ∀ v : V k s, v ∈ p'.support ↔ v ∈ p.support := by
    intro v
    have hperm := (SimpleGraph.Walk.support_rotate p hcore0_mem).perm
    have hu_tail : u ∈ p.support.tail := by
      cases hp_eq : p with
      | nil => exact absurd hp_eq hp.ne_nil
      | cons _ rest =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact rest.end_mem_support
    have h1 : v ∈ p'.support ↔ v = .core 0 ∨ v ∈ p'.support.tail := by
      conv_lhs => rw [p'.support_eq_cons]
      exact List.mem_cons
    have h2 : v ∈ p.support ↔ v = u ∨ v ∈ p.support.tail := by
      conv_lhs => rw [p.support_eq_cons]
      exact List.mem_cons
    rw [h1, h2]
    constructor
    · rintro (rfl | hv)
      · exact h2.mp hcore0_mem
      · exact Or.inr (hperm.mem_iff.mp hv)
    · rintro (rfl | hv)
      · exact Or.inr (hperm.mem_iff.mpr hu_tail)
      · exact Or.inr (hperm.mem_iff.mpr hv)
  have hcore_only : ∀ v ∈ p.support, ∃ c, v = .core c := by
    intro v hv
    have hv' : v ∈ p'.support := (hsupp_iff v).mpr hv
    have hnot_gad : ∀ (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2)),
        inGadget k s c j v = false := by
      intro c j
      have hno_bridge : s(.core c, .root c j) ∉ p'.edges :=
        not_mem_edges_of_unique_cut_edge (inGadget k s c j)
          (by simp [inGadget]) (inGadget_unique_cut_edge hs c j) p' hp'.isTrail
      have hconst := walk_const_of_no_crossing (inGadget k s c j) p' (fun x y hxy ↦ by
        by_contra hne
        have hadj : (G k s hs).Adj x y := p'.adj_of_mem_edges hxy
        exact hno_bridge (inGadget_unique_cut_edge hs c j x y hadj hne ▸ hxy))
      simpa [inGadget] using hconst v hv'
    cases v with
    | core c => exact ⟨c, rfl⟩
    | root c j => exact absurd (hnot_gad c j) (by simp [inGadget])
    | left c j i => exact absurd (hnot_gad c j) (by simp [inGadget])
    | right c j r => exact absurd (hnot_gad c j) (by simp [inGadget])
    | leaf c j l => exact absurd (hnot_gad c j) (by simp [inGadget])
  -- Step 3: every core c in p.support has both core (c+1) and core (c-1) in p.support,
  -- because in p' every vertex has degree ≥ 2 in p.support, and core c has only 2 core neighbors.
  have hclosed : ∀ c : Fin (2 * s + 1), V.core c ∈ p.support → V.core (c + 1) ∈ p.support := by
    intro c hc
    let pc := p.rotate hc
    have hpc : pc.IsCycle := hp.rotate hc
    -- Extract the first and last neighbors of core c on the cycle pc.
    cases hpc_eq : pc with
    | nil => exact absurd hpc_eq hpc.ne_nil
    | @cons _ w₁ _ hcw₁ q =>
      cases hqrev : q.reverse with
      | nil =>
        have hlen3 := hpc.three_le_length
        have : q.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hqrev; simpa using this
        rw [hpc_eq, SimpleGraph.Walk.length_cons] at hlen3; omega
      | @cons _ w₂ _ hcw₂ q' =>
        have hsupp_pc : ∀ x, x ∈ pc.support ↔ x ∈ p.support := by
          intro x
          have hperm := (SimpleGraph.Walk.support_rotate p hc).perm
          have hu_tail : u ∈ p.support.tail := by
            cases hp_eq : p with
            | nil => exact absurd hp_eq hp.ne_nil
            | cons _ rest =>
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
              exact rest.end_mem_support
          have h1 : x ∈ pc.support ↔ x = .core c ∨ x ∈ pc.support.tail := by
            conv_lhs => rw [pc.support_eq_cons]
            exact List.mem_cons
          have h2 : x ∈ p.support ↔ x = u ∨ x ∈ p.support.tail := by
            conv_lhs => rw [p.support_eq_cons]
            exact List.mem_cons
          rw [h1, h2]
          constructor
          · rintro (rfl | hx)
            · exact h2.mp hc
            · exact Or.inr (hperm.mem_iff.mp hx)
          · rintro (rfl | hx)
            · exact Or.inr (hperm.mem_iff.mpr hu_tail)
            · exact Or.inr (hperm.mem_iff.mpr hx)
        have hw1_mem : w₁ ∈ p.support := (hsupp_pc w₁).mp (by
          rw [hpc_eq, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ q.start_mem_support)
        have hw2_mem : w₂ ∈ p.support := (hsupp_pc w₂).mp (by
          rw [hpc_eq, SimpleGraph.Walk.support_cons]
          refine List.mem_cons_of_mem _ ?_
          have hrev_mem : w₂ ∈ q.reverse.support := by
            rw [hqrev, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ q'.start_mem_support
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hrev_mem
          exact hrev_mem)
        have hw1_ne_w2 : w₁ ≠ w₂ := by
          intro heq
          have hed : pc.edges.Nodup := hpc.edges_nodup
          rw [hpc_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hed
          have hmem_rev : s(.core c, w₁) ∈ q.reverse.edges := by
            rw [hqrev, SimpleGraph.Walk.edges_cons]
            simp [heq]
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev
          exact hed.1 hmem_rev
        obtain ⟨c₁, rfl⟩ := hcore_only w₁ hw1_mem
        obtain ⟨c₂, rfl⟩ := hcore_only w₂ hw2_mem
        rcases hcw₁ with rfl | rfl
        · exact hw1_mem
        · rcases hcw₂ with rfl | rfl
          · exact hw2_mem
          · exact absurd rfl hw1_ne_w2
  have hall_core : ∀ c : Fin (2 * s + 1), V.core c ∈ p.support := by
    have hind : ∀ n : ℕ, (hn : n < 2 * s + 1) → V.core ⟨n, hn⟩ ∈ p.support := by
      intro n
      induction n with
      | zero => intro _; exact hcore0_mem
      | succ m ih =>
        intro hm
        have hstep := hclosed ⟨m, by omega⟩ (ih (by omega))
        have hadd : (⟨m, by omega⟩ : Fin (2 * s + 1)) + 1 = ⟨m + 1, hm⟩ := by
          ext; exact fin_odd_add_one_val hs (i := ⟨m, by omega⟩) (show m < 2 * s by omega)
        rwa [hadd] at hstep
    intro c
    simpa using hind c.val c.isLt
  have hfinset : p.support.toFinset = Finset.univ.image V.core := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨c, rfl⟩ := hcore_only v hv
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact hall_core c
  have hlen_eq : p.length = 2 * s + 1 := by
    have htail_eq : p.support.tail.toFinset = p.support.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      cases hp_eq : p with
      | nil => exact absurd hp_eq hp.ne_nil
      | cons _ rest =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | hx)
          · exact rest.end_mem_support
          · exact hx
    have hcard_tail : p.support.tail.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail,
        SimpleGraph.Walk.length_support]
      omega
    have hcard_img : (Finset.univ.image (V.core (k := k) (s := s))).card = 2 * s + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ V.core.inj h), Finset.card_fin]
    rw [← hcard_tail, htail_eq, hfinset, hcard_img]
  exact ⟨hcore_only, hfinset, hlen_eq⟩

/-- Every `2`-connected induced subgraph of `EdgeBip.G k s` has stability threshold at most `2`
(either it is bipartite with `K = 1`, or it lies inside the core cycle `C_{2s+1}` with `Δ ≤ 2`). -/
lemma G_blockThresholdLe_two {k s : ℕ} (hs : 1 ≤ s) :
    BlockThresholdLe (G k s hs) 2 := by
  classical
  intro S h2c
  by_cases hboth : V.core 0 ∈ S ∧ V.core (lastS s) ∈ S
  · -- Any vertex in S must be a core vertex; otherwise its core attachment is a cut vertex!
    have hsub_core : ∀ v ∈ S, ∃ c, v = .core c := by
      intro v hv
      have hnot_gad : ∀ (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2)),
          inGadget k s c j v = false := by
        intro c j
        by_contra htrue
        have hvt : inGadget k s c j v = true := by
          cases h : inGadget k s c j v <;> simp_all
        have hv_ne_core : v ≠ .core c := by
          rintro rfl; simp [inGadget] at hvt
        -- Pick w ∈ S outside gadget (c, j) and ≠ core c.
        obtain ⟨w, hwS, hw_ne_core, hwf⟩ :
            ∃ w ∈ S, w ≠ .core c ∧ inGadget k s c j w = false := by
          by_cases hc0 : c = 0
          · refine ⟨.core (lastS s), hboth.2, ?_, by simp [inGadget]⟩
            intro heq
            have hval := congrArg Fin.val (V.core.inj heq)
            rw [hc0] at hval
            simp [lastS] at hval
            omega
          · refine ⟨.core 0, hboth.1, ?_, by simp [inGadget]⟩
            intro heq
            exact hc0 (V.core.inj heq).symm
        -- Obtain a walk in G[S] from v to w avoiding core c!
        have hex_walk : ∃ q : (G k s hs).Walk v w, ∀ z ∈ q.support, z ≠ .core c := by
          by_cases hcS : V.core c ∈ S
          · have hconn_del := h2c.2.2 ⟨.core c, hcS⟩
            have hreach := hconn_del
              ⟨⟨v, hv⟩, fun h ↦ hv_ne_core (congrArg Subtype.val h)⟩
              ⟨⟨w, hwS⟩, fun h ↦ hw_ne_core (congrArg Subtype.val h)⟩
            obtain ⟨q_sub⟩ := hreach
            let f_emb : (((G k s hs).induce (S : Set (V k s))).induce
                {x : ↥(S : Set (V k s)) | x ≠ ⟨.core c, hcS⟩}) →g G k s hs := {
              toFun := fun x ↦ x.1.1
              map_rel' := fun h ↦ h
            }
            refine ⟨q_sub.map f_emb, ?_⟩
            intro z hz
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
            obtain ⟨x, _, rfl⟩ := hz
            intro heq
            exact x.2 (Subtype.ext heq)
          · obtain ⟨q_sub⟩ := h2c.2.1 ⟨v, hv⟩ ⟨w, hwS⟩
            let f_emb : ((G k s hs).induce (S : Set (V k s))) →g G k s hs := {
              toFun := fun x ↦ x.1
              map_rel' := fun h ↦ h
            }
            refine ⟨q_sub.map f_emb, ?_⟩
            intro z hz
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
            obtain ⟨x, _, rfl⟩ := hz
            intro heq
            exact hcS (heq ▸ x.2)
        obtain ⟨q, hq_avoid⟩ := hex_walk
        -- Walk q starts with inGadget = true and ends with inGadget = false, so it crosses the bridge.
        have hcross : ∃ x y, s(x, y) ∈ q.edges ∧ inGadget k s c j x ≠ inGadget k s c j y := by
          by_contra hno
          push_neg at hno
          have hconst := walk_const_of_no_crossing (inGadget k s c j) q hno w q.end_mem_support
          rw [hvt, hwf] at hconst
          exact absurd hconst (by decide)
        obtain ⟨x, y, hxy_mem, hxy_ne⟩ := hcross
        have hadj : (G k s hs).Adj x y := q.adj_of_mem_edges hxy_mem
        have heq_edge := inGadget_unique_cut_edge hs c j x y hadj hxy_ne
        have hmem_core : V.core c ∈ s(x, y) := by rw [heq_edge]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem_core with rfl | rfl
        · exact hq_avoid _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges q hxy_mem) rfl
        · exact hq_avoid _ (SimpleGraph.Walk.snd_mem_support_of_mem_edges q hxy_mem) rfl
      cases v with
      | core c => exact ⟨c, rfl⟩
      | root c j => exact absurd (hnot_gad c j) (by simp [inGadget])
      | left c j i => exact absurd (hnot_gad c j) (by simp [inGadget])
      | right c j r => exact absurd (hnot_gad c j) (by simp [inGadget])
      | leaf c j l => exact absurd (hnot_gad c j) (by simp [inGadget])
    -- Every vertex of (G k s hs).induce S has degree ≤ 2!
    have hdeg_le : ∀ x : ↥(S : Set (V k s)), ((G k s hs).induce (S : Set (V k s))).degree x ≤ 2 := by
      rintro ⟨v, hv⟩
      obtain ⟨c, rfl⟩ := hsub_core v hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub_img : (((G k s hs).induce (S : Set (V k s))).neighborFinset ⟨.core c, hv⟩).image
          Subtype.val ⊆ {V.core (c + 1), V.core (c - 1)} := by
        intro w hw
        obtain ⟨⟨w', hw'S⟩, hw'_nb, rfl⟩ := Finset.mem_image.mp hw
        rw [SimpleGraph.mem_neighborFinset] at hw'_nb
        obtain ⟨c', rfl⟩ := hsub_core w' hw'S
        rcases hw'_nb with rfl | rfl <;> simp
      have hcard := Finset.card_le_card hsub_img
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard
      exact le_trans hcard (by exact le_trans (Finset.card_insert_le _ _) (by simp))
    have hle := eb_graphThreshold_le_of_degree ((G k s hs).induce (S : Set (V k s))) (Δ := 2) hdeg_le
    simpa using hle
  · -- At least one endpoint of s(core 0, core (lastS s)) is absent from S ⇒ G[S] is bipartite!
    have hcol : ∀ u v : ↥(S : Set (V k s)),
        ((G k s hs).induce (S : Set (V k s))).Adj u v → color k s u.1 ≠ color k s v.1 := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      refine color_proper_except_bad hs u v huv ?_
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hboth ⟨hu, hv⟩
      · exact hboth ⟨hv, hu⟩
    have h1 := graphThreshold_eq_one_of_bipartite (G := (G k s hs).induce (S : Set (V k s)))
      (fun x ↦ color k s x.1) hcol
    omega

/-- Explicit rank function for `EdgeBip.G k s` establishing both exact degrees (`Δ = 2k`) and
`¬ GraphBound (EdgeBip.G k s) k`. -/
def rankFn (k s : ℕ) : V k s → V k s → ℕ
  | .core c, .core c' =>
      if c' = c + 1 then 1
      else if c' = c - 1 then k + 1
      else 2 * k + 1
  | .core c, .root c' j =>
      if c' = c then
        if j.val < k - 1 then j.val + 2 else j.val + 3
      else 2 * k + 1
  | .core _, _ => 2 * k + 1
  | .root c j, .left c' j' i =>
      if c' = c ∧ j' = j then i.val + 1 else 2 * k + 1
  | .root c j, .leaf c' j' l =>
      if c' = c ∧ j' = j then k + l.val + 1 else 2 * k + 1
  | .root c _, .core c' =>
      if c' = c then 2 * k else 2 * k + 1
  | .root _ _, _ => 2 * k + 1
  | .left c j _, .root c' j' =>
      if c' = c ∧ j' = j then 1 else k + 1
  | .left c j _, .right c' j' r =>
      if c' = c ∧ j' = j then r.val + 2 else k + 1
  | .left _ _ _, _ => k + 1
  | .right c j _, .left c' j' i =>
      if c' = c ∧ j' = j then i.val + 1 else k + 1
  | .right _ _ _, _ => k + 1
  | .leaf c j _, .root c' j' =>
      if c' = c ∧ j' = j then 1 else 2
  | .leaf _ _ _, _ => 2

lemma rankFn_self {k s : ℕ} (hs : 1 ≤ s) (v : V k s) :
    rankFn k s v v =
      match v with
      | .core _ => 2 * k + 1
      | .root _ _ => 2 * k + 1
      | .left _ _ _ => k + 1
      | .right _ _ _ => k + 1
      | .leaf _ _ _ => 2 := by
  cases v with
  | core c => simp [rankFn, fin_odd_ne_add_one hs c, fin_odd_ne_sub_one hs c]
  | root c j => rfl
  | left c j i => rfl
  | right c j r => rfl
  | leaf c j l => rfl

lemma degree_add_one_eq {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (v : V k s) :
    (G k s hs).degree v + 1 = rankFn k s v v := by
  have hne_pm := fin_odd_add_one_ne_sub_one hs
  refine GraphProfile.degree_add_one_eq_of_surj (G := G k s hs) (rankFn k s) v ?_ ?_ ?_ ?_ ?_
  · rw [rankFn_self hs]; cases v <;> dsimp <;> omega
  · intro w hvw
    cases v <;> cases w <;> simp only [G, adjRel] at hvw
    · rcases hvw with rfl | rfl <;> simp [rankFn, (hne_pm _).symm]
    · subst hvw; simp only [rankFn, ↓reduceIte]; split_ifs <;> omega
    · subst hvw; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
  · intro w hvw
    rw [rankFn_self hs]
    cases v <;> cases w <;> simp only [G, adjRel] at hvw <;> dsimp
    · rcases hvw with rfl | rfl <;> simp [rankFn, (hne_pm _).symm] <;> omega
    · subst hvw; simp only [rankFn, ↓reduceIte]; split_ifs <;> omega
    · subst hvw; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
  · intro w₁ w₂ h1 h2 heq
    cases v with
    | core c =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · rfl
        · simp [rankFn, (hne_pm c).symm] at heq; omega
        · simp [rankFn, (hne_pm c).symm] at heq; omega
        · rfl
      · subst h2
        rcases h1 with rfl | rfl <;> simp only [rankFn, ↓reduceIte, (hne_pm c).symm] at heq <;>
          split_ifs at heq <;> omega
      · subst h1
        rcases h2 with rfl | rfl <;> simp only [rankFn, ↓reduceIte, (hne_pm c).symm] at heq <;>
          split_ifs at heq <;> omega
      · subst h1; subst h2
        simp only [rankFn, ↓reduceIte] at heq
        rename_i j₁ j₂
        have hj : j₁.val = j₂.val := by split_ifs at heq <;> omega
        rw [Fin.ext hj]
    | root c j =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      · subst h1; subst h2; rfl
      · subst h1; rcases h2 with ⟨rfl, rfl⟩; simp [rankFn] at heq; omega
      · subst h1; rcases h2 with ⟨rfl, rfl⟩; simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; subst h2; simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; rw [Fin.ext heq]
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; subst h2; simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; rw [Fin.ext heq]
    | left c j i =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; simp [rankFn] at heq
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; simp [rankFn] at heq
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; rw [Fin.ext heq]
    | right c j r =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      simp [rankFn] at heq; rw [Fin.ext heq]
    | leaf c j l =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
  · intro r hr1 hr2
    rw [rankFn_self hs] at hr2
    cases v with
    | core c =>
      dsimp at hr2
      by_cases h1 : r = 1
      · exact ⟨.core (c + 1), Or.inl rfl, by simp [rankFn, h1]⟩
      · by_cases hlt : r ≤ k
        · refine ⟨.root c ⟨r - 2, by omega⟩, rfl, ?_⟩
          simp only [rankFn, ↓reduceIte]
          rw [if_pos (show r - 2 < k - 1 by omega)]
          omega
        · by_cases heq : r = k + 1
          · exact ⟨.core (c - 1), Or.inr rfl, by simp [rankFn, (hne_pm c).symm, heq]⟩
          · refine ⟨.root c ⟨r - 3, by omega⟩, rfl, ?_⟩
            simp only [rankFn, ↓reduceIte]
            rw [if_neg (show ¬ (r - 3 < k - 1) by omega)]
            omega
    | root c j =>
      dsimp at hr2
      by_cases hlt : r ≤ k
      · exact ⟨.left c j ⟨r - 1, by omega⟩, ⟨rfl, rfl⟩, by simp [rankFn]; omega⟩
      · by_cases hlt2 : r < 2 * k
        · exact ⟨.leaf c j ⟨r - k - 1, by omega⟩, ⟨rfl, rfl⟩, by simp [rankFn]; omega⟩
        · exact ⟨.core c, rfl, by simp [rankFn]; omega⟩
    | left c j i =>
      dsimp at hr2
      by_cases h1 : r = 1
      · exact ⟨.root c j, ⟨rfl, rfl⟩, by simp [rankFn, h1]⟩
      · exact ⟨.right c j ⟨r - 2, by omega⟩, ⟨rfl, rfl⟩, by simp [rankFn]; omega⟩
    | right c j r₀ =>
      dsimp at hr2
      exact ⟨.left c j ⟨r - 1, by omega⟩, ⟨rfl, rfl⟩, by simp [rankFn]; omega⟩
    | leaf c j l =>
      dsimp at hr2
      exact ⟨.root c j, ⟨rfl, rfl⟩, by simp [rankFn]; omega⟩

lemma G_degree_le {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (v : V k s) :
    (G k s hs).degree v ≤ 2 * k := by
  have hd := degree_add_one_eq hk hs v
  rw [rankFn_self hs] at hd
  cases v <;> dsimp at hd <;> omega

lemma G_degree_right {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2)) (r : Fin (k - 1)) :
    (G k s hs).degree (.right c j r) = k := by
  have hd := degree_add_one_eq hk hs (.right c j r)
  rw [rankFn_self hs] at hd
  dsimp at hd
  omega

/-- Strict preference profile witnessing `¬ GraphBound (EdgeBip.G k s) k`. -/
def profile (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) : GraphProfile (G k s hs) where
  rank := rankFn k s
  rank_pos v w hvw := by
    have hne_pm := fin_odd_add_one_ne_sub_one hs
    cases v <;> cases w <;> simp only [G, adjRel] at hvw
    · rcases hvw with rfl | rfl <;> simp [rankFn, (hne_pm _).symm]
    · subst hvw; simp only [rankFn, ↓reduceIte]; split_ifs <;> omega
    · subst hvw; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]
  rank_le v w hvw := by
    have hd := degree_add_one_eq hk hs v
    rw [rankFn_self hs] at hd
    have hne_pm := fin_odd_add_one_ne_sub_one hs
    cases v <;> cases w <;> simp only [G, adjRel] at hvw <;> dsimp at hd
    · rcases hvw with rfl | rfl <;> simp [rankFn, (hne_pm _).symm] <;> omega
    · subst hvw; simp only [rankFn, ↓reduceIte]; split_ifs <;> omega
    · subst hvw; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
    · rcases hvw with ⟨rfl, rfl⟩; simp [rankFn]; omega
  rank_inj v w₁ w₂ h1 h2 heq := by
    have hne_pm := fin_odd_add_one_ne_sub_one hs
    cases v with
    | core c =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · rfl
        · simp [rankFn, (hne_pm c).symm] at heq; omega
        · simp [rankFn, (hne_pm c).symm] at heq; omega
        · rfl
      · subst h2
        rcases h1 with rfl | rfl <;> simp only [rankFn, ↓reduceIte, (hne_pm c).symm] at heq <;>
          split_ifs at heq <;> omega
      · subst h1
        rcases h2 with rfl | rfl <;> simp only [rankFn, ↓reduceIte, (hne_pm c).symm] at heq <;>
          split_ifs at heq <;> omega
      · subst h1; subst h2
        simp only [rankFn, ↓reduceIte] at heq
        rename_i j₁ j₂
        have hj : j₁.val = j₂.val := by split_ifs at heq <;> omega
        rw [Fin.ext hj]
    | root c j =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      · subst h1; subst h2; rfl
      · subst h1; rcases h2 with ⟨rfl, rfl⟩; simp [rankFn] at heq; omega
      · subst h1; rcases h2 with ⟨rfl, rfl⟩; simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; subst h2; simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; rw [Fin.ext heq]
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; subst h2; simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; omega
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; rw [Fin.ext heq]
    | left c j i =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; simp [rankFn] at heq
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; simp [rankFn] at heq
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
        simp [rankFn] at heq; rw [Fin.ext heq]
    | right c j r =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
      simp [rankFn] at heq; rw [Fin.ext heq]
    | leaf c j l =>
      cases w₁ <;> cases w₂ <;> simp only [G, adjRel] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
  rank_self v := (degree_add_one_eq hk hs v).symm

/-- Core lower bound: `EdgeBip.G k s` has no `k`-stable matching for `profile k s`. -/
lemma G_not_graphBound {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ¬ GraphBound (G k s hs) k := by
  intro hgb
  obtain ⟨μ, hacc, hstab⟩ := hgb (profile k s hk hs)
  -- Step 1: No gadget root can be matched to its core vertex (by pigeonhole inside K_{k, k-1}).
  have hno_root : ∀ (c : Fin (2 * s + 1)) (j : Fin (2 * k - 2)),
      μ.val (.root c j) ≠ .core c := by
    intro c j hrc
    -- Show some left c j i must be unmatched; otherwise μ injects Fin k into Fin (k - 1).
    have hex_unm : ∃ i : Fin k, μ.val (.left c j i) = .left c j i := by
      by_contra hall
      push_neg at hall
      have hmap : ∀ i : Fin k, ∃ r : Fin (k - 1), μ.val (.left c j i) = .right c j r := by
        intro i
        rcases hacc (.left c j i) with hself | hadj
        · exact absurd hself (hall i)
        · cases hμ : μ.val (.left c j i) with
          | core _ => rw [hμ] at hadj; simp [G, adjRel] at hadj
          | root c' j' =>
            rw [hμ] at hadj
            rcases hadj with ⟨rfl, rfl⟩
            have := congrArg μ.val hμ
            rw [μ.2, hrc] at this
            cases this
          | left _ _ _ => rw [hμ] at hadj; simp [G, adjRel] at hadj
          | right c' j' r =>
            rw [hμ] at hadj
            rcases hadj with ⟨rfl, rfl⟩
            exact ⟨r, rfl⟩
          | leaf _ _ _ => rw [hμ] at hadj; simp [G, adjRel] at hadj
      let φ : Fin k → Fin (k - 1) := fun i ↦ Classical.choose (hmap i)
      have hφ_spec : ∀ i, μ.val (.left c j i) = .right c j (φ i) :=
        fun i ↦ Classical.choose_spec (hmap i)
      have hφ_inj : Function.Injective φ := by
        intro i₁ i₂ heq
        have h1 : μ.val (.left c j i₁) = μ.val (.left c j i₂) := by
          rw [hφ_spec i₁, hφ_spec i₂, heq]
        have h2 := μ.val.injective h1
        exact (V.left.inj h2).2.2
      have hle := Fintype.card_le_of_injective φ hφ_inj
      simp only [Fintype.card_fin] at hle
      omega
    obtain ⟨i0, hi0⟩ := hex_unm
    refine hstab (.root c j) (.left c j i0) ⟨⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · rw [hrc]; intro h; cases h
    · change rankFn k s (.root c j) (.left c j i0) + k ≤ rankFn k s (.root c j) (μ.val (.root c j))
      rw [hrc]; simp only [rankFn, and_self, ↓reduceIte]; omega
    · change rankFn k s (.left c j i0) (.root c j) + k ≤ rankFn k s (.left c j i0) (μ.val (.left c j i0))
      rw [hi0]; simp only [rankFn, and_self, ↓reduceIte]; omega
  -- Step 2: Therefore μ maps {core c} into itself as an involution; odd parity gives a fixed core c₀.
  have hcore_maps : ∀ c : Fin (2 * s + 1), ∃ c' : Fin (2 * s + 1), μ.val (.core c) = .core c' := by
    intro c
    rcases hacc (.core c) with hself | hadj
    · exact ⟨c, hself⟩
    · cases hμ : μ.val (.core c) with
      | core c' => exact ⟨c', rfl⟩
      | root c' j' =>
        rw [hμ] at hadj
        have hcc : c = c' := hadj
        subst hcc
        have hrc : μ.val (.root c j') = .core c := by
          rw [← hμ, μ.2]
        exact absurd hrc (hno_root c j')
      | left _ _ _ => rw [hμ] at hadj; simp [G, adjRel] at hadj
      | right _ _ _ => rw [hμ] at hadj; simp [G, adjRel] at hadj
      | leaf _ _ _ => rw [hμ] at hadj; simp [G, adjRel] at hadj
  let f : Fin (2 * s + 1) → Fin (2 * s + 1) := fun c ↦ Classical.choose (hcore_maps c)
  have hf_spec : ∀ c, μ.val (.core c) = .core (f c) := fun c ↦ Classical.choose_spec (hcore_maps c)
  have hf_inv : Function.Involutive f := by
    intro c
    have h1 : V.core (k := k) (f (f c)) = V.core c := by
      rw [← hf_spec (f c), ← hf_spec c, μ.2]
    exact V.core.inj h1
  have hodd : Odd (Fintype.card (Fin (2 * s + 1))) := by
    rw [Fintype.card_fin]; exact ⟨s, rfl⟩
  obtain ⟨c₀, hc₀⟩ := exists_fixed_of_involutive_odd hodd f hf_inv
  have hfix : μ.val (.core c₀) = .core c₀ := by rw [hf_spec c₀, hc₀]
  -- Pair {core c₀, core (c₀ - 1)} k-blocks μ!
  have hne_pm := fin_odd_add_one_ne_sub_one hs
  have hne_m := fin_odd_ne_sub_one hs
  refine hstab (.core c₀) (.core (c₀ - 1)) ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · rw [hfix]; intro h; exact hne_m c₀ (V.core.inj h)
  · change rankFn k s (.core c₀) (.core (c₀ - 1)) + k ≤ rankFn k s (.core c₀) (μ.val (.core c₀))
    rw [hfix, rankFn_self hs]
    simp [rankFn, (hne_pm c₀).symm]
    omega
  · change rankFn k s (.core (c₀ - 1)) (.core c₀) + k ≤
      rankFn k s (.core (c₀ - 1)) (μ.val (.core (c₀ - 1)))
    have htop : rankFn k s (.core (c₀ - 1)) (.core c₀) = 1 := by
      have hadd : c₀ = (c₀ - 1) + 1 := by abel
      dsimp [rankFn]
      rw [if_pos hadd]
    rw [htop, hf_spec (c₀ - 1)]
    have hne1 : f (c₀ - 1) ≠ (c₀ - 1) + 1 := by
      intro heq
      have hfc : f (c₀ - 1) = c₀ := by rw [heq]; abel
      have := congrArg f hfc
      rw [hf_inv, hc₀] at this
      exact hne_m c₀ this.symm
    dsimp [rankFn]
    rw [if_neg hne1]
    split_ifs <;> omega

lemma G_threshold_eq {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    graphThreshold (G k s hs) = k + 1 := by
  have hle : graphThreshold (G k s hs) ≤ k + 1 := by
    have h := eb_graphThreshold_le_of_degree (G k s hs) (Δ := 2 * k) (G_degree_le hk hs)
    omega
  have hge : k + 1 ≤ graphThreshold (G k s hs) := by
    by_contra hlt
    have hle_k : graphThreshold (G k s hs) ≤ k := by omega
    exact G_not_graphBound hk hs ((graphThreshold_spec (G k s hs)).2.of_le hle_k)
  omega

end EdgeBip

/-! ### Section 5: Even-order connected variant `EdgeBipEven.G k s` (`k ≥ 2`, `s ≥ 1`) -/

namespace EdgeBipEven

/-- Anchor vertex in `EdgeBip.V k s` (`k ≥ 2`) to which we attach a single pendant leaf `none`. -/
def anchor (k s : ℕ) (hk : 2 ≤ k) : EdgeBip.V k s :=
  .right 0 ⟨0, by omega⟩ ⟨0, by omega⟩

/-- Even-order graph `EdgeBipEven.G k s`: `EdgeBip.G k s` plus one pendant leaf `none` on `anchor`. -/
def adjRel (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    Option (EdgeBip.V k s) → Option (EdgeBip.V k s) → Prop
  | some u, some v => (EdgeBip.G k s hs).Adj u v
  | none, some v => v = anchor k s hk
  | some u, none => u = anchor k s hk
  | none, none => False

instance adjRel_dec (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    DecidableRel (adjRel k s hk hs) := fun x y ↦ by
  cases x <;> cases y <;> dsimp [adjRel] <;> infer_instance

def G (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) : SimpleGraph (Option (EdgeBip.V k s)) where
  Adj := adjRel k s hk hs
  symm x y h := by
    cases x <;> cases y <;> simp only [adjRel] at h ⊢
    · exact h
    · exact h
    · exact h.symm
  loopless x h := by
    cases x <;> simp only [adjRel] at h
    exact (EdgeBip.G k s hs).loopless _ h

instance G_decRel (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    DecidableRel (G k s hk hs).Adj :=
  adjRel_dec k s hk hs

lemma G_card_even (k s : ℕ) : Even (Fintype.card (Option (EdgeBip.V k s))) := by
  rw [Fintype.card_option]
  obtain ⟨m, hm⟩ := EdgeBip.card_odd k s
  exact ⟨m + 1, by omega⟩

lemma G_connected {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    (G k s hk hs).Connected := by
  haveI : Nonempty (Option (EdgeBip.V k s)) := ⟨none⟩
  have hsome_reach : ∀ u v : EdgeBip.V k s, (G k s hk hs).Reachable (some u) (some v) := by
    intro u v
    obtain ⟨w⟩ := (EdgeBip.G_connected (by omega) hs) u v
    let emb : EdgeBip.G k s hs →g G k s hk hs := ⟨some, fun h ↦ h⟩
    exact ⟨w.map emb⟩
  have hnone_reach : ∀ x : Option (EdgeBip.V k s), (G k s hk hs).Reachable none x := by
    intro x
    cases x with
    | none => exact SimpleGraph.Reachable.refl none
    | some v =>
      have hstep : (G k s hk hs).Adj none (some (anchor k s hk)) := rfl
      exact hstep.reachable.trans (hsome_reach (anchor k s hk) v)
  exact ⟨fun a b ↦ (hnone_reach a).symm.trans (hnone_reach b)⟩

lemma G_degree_le {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (v : Option (EdgeBip.V k s)) :
    (G k s hk hs).degree v ≤ 2 * k := by
  classical
  cases v with
  | none =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G k s hk hs).neighborFinset none ⊆ {some (anchor k s hk)} := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      cases x with
      | none => exact absurd hx (by simp [G])
      | some u => simp only [G, adjRel] at hx; simp [hx]
    exact le_trans (Finset.card_le_card hsub) (by simp; omega)
  | some u =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G k s hk hs).neighborFinset (some u) ⊆
        if u = anchor k s hk then
          insert none (((EdgeBip.G k s hs).neighborFinset u).image some)
        else
          ((EdgeBip.G k s hs).neighborFinset u).image some := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      split_ifs with hu
      · cases x with
        | none => exact Finset.mem_insert_self _ _
        | some w =>
          exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem some ((SimpleGraph.mem_neighborFinset _ _ _).mpr hx))
      · cases x with
        | none => exact absurd hx hu
        | some w =>
          exact Finset.mem_image_of_mem some ((SimpleGraph.mem_neighborFinset _ _ _).mpr hx)
    have hcard := Finset.card_le_card hsub
    split_ifs at hcard with hu
    · subst hu
      have h1 := le_trans hcard (Finset.card_insert_le _ _)
      rw [Finset.card_image_of_injective _ (Option.some_injective _),
        SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at h1
      have hdeg_anc : (EdgeBip.G k s hs).degree (anchor k s hk) = k :=
        EdgeBip.G_degree_right (by omega) hs _ _ _
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      omega
    · rw [Finset.card_image_of_injective _ (Option.some_injective _),
        SimpleGraph.card_neighborFinset_eq_degree] at hcard
      exact le_trans hcard (EdgeBip.G_degree_le (by omega) hs u)

def color (k s : ℕ) (hk : 2 ≤ k) : Option (EdgeBip.V k s) → Bool
  | some u => EdgeBip.color k s u
  | none => !(EdgeBip.color k s (anchor k s hk))

lemma G_edgeBipartizationLe_one {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    EdgeBipartizationLe (G k s hk hs) 1 := by
  refine ⟨{s(some (.core 0), some (.core (EdgeBip.lastS s)))}, by simp, color k s hk, ?_⟩
  intro u v huv hnot
  rw [Finset.mem_singleton] at hnot
  cases u <;> cases v <;> simp only [G, adjRel] at huv
  · subst huv; simp [color]
  · subst huv; simp [color]
  · refine EdgeBip.color_proper_except_bad hs _ _ huv ?_
    intro heq
    apply hnot
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

lemma G_oddCycleTransversalLe_one {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    OddCycleTransversalLe (G k s hk hs) 1 :=
  oddCycleTransversalLe_of_edgeBipartizationLe (G_edgeBipartizationLe_one hk hs)

lemma G_unique_odd_cycle {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    {u : Option (EdgeBip.V k s)} (p : (G k s hk hs).Walk u u)
    (hp : p.IsCycle) (hodd : Odd p.length) :
    p.support.toFinset = (Finset.univ.image (fun c ↦ some (EdgeBip.V.core c))) ∧
      p.length = 2 * s + 1 := by
  classical
  -- none is a pendant leaf, so no simple cycle can contain none (unique cut-edge at none).
  have hno_none_edge : s(none, some (anchor k s hk)) ∉ p.edges :=
    not_mem_edges_of_unique_cut_edge (fun x ↦ x.isNone) (by simp)
      (fun x y hxy hne ↦ by
        cases x <;> cases y <;> simp only [G, adjRel] at hxy
        · subst hxy; rfl
        · subst hxy; exact Sym2.eq_swap
        · simp at hne)
      p hp.isTrail
  have hmem_edge_of_mem_none : ∀ {x y : Option (EdgeBip.V k s)} (q : (G k s hk hs).Walk x y),
      0 < q.length → none ∈ q.support → s(none, some (anchor k s hk)) ∈ q.edges := by
    intro x y q
    induction q with
    | nil => intro hpos; simp at hpos
    | @cons x y z hxy q' ih =>
      intro _ hmem
      cases x with
      | none =>
        cases y with
        | none => exact absurd hxy (by simp [G])
        | some v =>
          have hv : v = anchor k s hk := hxy
          subst hv
          exact List.mem_cons_self
      | some u₁ =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
        rcases hmem with hno | hmem'
        · cases hno
        · cases q' with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem'
            subst hmem'
            have hu : u₁ = anchor k s hk := hxy
            subst hu
            rw [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
            exact List.mem_cons_self
          | cons hyw q'' =>
            exact List.mem_cons_of_mem _ (ih (by simp) hmem')
  have hno_none : none ∉ p.support := by
    intro hmem
    have hpos : 0 < p.length := by have := hp.three_le_length; omega
    exact hno_none_edge (hmem_edge_of_mem_none p hpos hmem)
  cases u with
  | none => exact absurd p.start_mem_support hno_none
  | some u₀ =>
    have hlift : ∀ {x y : Option (EdgeBip.V k s)} (q : (G k s hk hs).Walk x y),
        none ∉ q.support → ∀ {a b : EdgeBip.V k s}, x = some a → y = some b →
        ∃ q' : (EdgeBip.G k s hs).Walk a b,
          q'.length = q.length ∧ q.support = q'.support.map some ∧
          q.edges = q'.edges.map (Sym2.map some) := by
      intro x y q
      induction q with
      | nil =>
        intro _ a b hx hy
        have hab : a = b := Option.some.inj (hx.symm.trans hy)
        subst hab; subst hx
        exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
      | @cons x y z hxy q' ih =>
        intro hno a b hx hy
        subst hx
        cases y with
        | none =>
          exfalso; apply hno
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ q'.start_mem_support
        | some y₀ =>
          have hno' : none ∉ q'.support := fun h ↦
            hno (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h)
          obtain ⟨q0, hlen0, hsupp0, hedg0⟩ := ih hno' rfl hy
          refine ⟨SimpleGraph.Walk.cons hxy q0, ?_, ?_, ?_⟩
          · simp [hlen0]
          · simp [hsupp0]
          · simp [hedg0]
    obtain ⟨q, hqlen, hqsupp, hqedg⟩ := hlift p hno_none rfl rfl
    have hqcyc : q.IsCycle := by
      refine { edges_nodup := ?_, ne_nil := ?_, support_nodup := ?_ }
      · have hnd := hp.edges_nodup
        rw [hqedg] at hnd
        exact List.Nodup.of_map _ hnd
      · rintro rfl
        have := hp.ne_nil
        have h0 : p.length = 0 := by rw [← hqlen]; rfl
        cases p with
        | nil => exact this rfl
        | cons _ _ => simp at h0
      · have hnd := hp.support_nodup
        rw [hqsupp, ← List.map_tail] at hnd
        exact List.Nodup.of_map _ hnd
    have hqodd : Odd q.length := hqlen ▸ hodd
    obtain ⟨_, hqfin, hqlen_eq⟩ := EdgeBip.G_unique_odd_cycle hs q hqcyc hqodd
    refine ⟨?_, by omega⟩
    ext x
    simp only [List.mem_toFinset, hqsupp, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : v ∈ q.support.toFinset := List.mem_toFinset.mpr hv
      rw [hqfin] at hv'
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv'
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      have hc : EdgeBip.V.core c ∈ q.support.toFinset := by
        rw [hqfin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
      exact ⟨EdgeBip.V.core c, List.mem_toFinset.mp hc, rfl⟩

lemma G_blockThresholdLe_two {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    BlockThresholdLe (G k s hk hs) 2 := by
  classical
  intro S h2c
  -- A 2-connected induced subgraph S (|S| ≥ 3) cannot contain the degree-1 leaf `none`.
  have hno_none : none ∉ S := by
    intro hnone
    -- Pick a vertex w ∈ S distinct from none and some (anchor k s hk) (possible since |S| ≥ 3).
    have hcard3 : 3 ≤ S.card := by
      have h := h2c.1
      simpa using h
    have hex_w : ∃ w ∈ S, w ≠ none ∧ w ≠ some (anchor k s hk) := by
      by_contra hall
      push_neg at hall
      have hsub : S ⊆ {none, some (anchor k s hk)} := by
        intro x hx
        by_cases h1 : x = none
        · simp [h1]
        · simp [hall x hx h1]
      have hle2 : S.card ≤ 2 := le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_insert_le _ _) (by simp))
      omega
    obtain ⟨w, hwS, hw_ne_none, hw_ne_anc⟩ := hex_w
    -- Walk in G[S] from none to w avoiding some (anchor k s hk).
    have hex_walk : ∃ q : (G k s hk hs).Walk none w,
        ∀ z ∈ q.support, z ≠ some (anchor k s hk) := by
      by_cases hanc : some (anchor k s hk) ∈ S
      · obtain ⟨q_sub⟩ := h2c.2.2 ⟨some (anchor k s hk), hanc⟩
          ⟨⟨none, hnone⟩, fun h ↦ by cases congrArg Subtype.val h⟩
          ⟨⟨w, hwS⟩, fun h ↦ hw_ne_anc (congrArg Subtype.val h)⟩
        let emb : (((G k s hk hs).induce (S : Set (Option (EdgeBip.V k s)))).induce
            {x : ↥(S : Set (Option (EdgeBip.V k s))) | x ≠ ⟨some (anchor k s hk), hanc⟩}) →g
            G k s hk hs := ⟨fun x ↦ x.1.1, fun h ↦ h⟩
        refine ⟨q_sub.map emb, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨x, _, rfl⟩ := hz
        intro heq; exact x.2 (Subtype.ext heq)
      · obtain ⟨q_sub⟩ := h2c.2.1 ⟨none, hnone⟩ ⟨w, hwS⟩
        let emb : ((G k s hk hs).induce (S : Set (Option (EdgeBip.V k s)))) →g
            G k s hk hs := ⟨fun x ↦ x.1, fun h ↦ h⟩
        refine ⟨q_sub.map emb, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨x, _, rfl⟩ := hz
        intro heq; exact hanc (heq ▸ x.2)
    obtain ⟨q, hq_avoid⟩ := hex_walk
    cases q with
    | nil => exact hw_ne_none rfl
    | @cons _ y _ hny rest =>
      cases y with
      | none => exact absurd hny (by simp [G])
      | some v =>
        have hv : v = anchor k s hk := hny
        subst hv
        exact hq_avoid (some (anchor k s hk))
          (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support)
          rfl
  -- Transport S to a finset S₀ of EdgeBip.V k s and apply EdgeBip.G_blockThresholdLe_two!
  let S₀ : Finset (EdgeBip.V k s) := Finset.univ.filter fun u ↦ some u ∈ S
  have hmem_S₀ : ∀ u, u ∈ S₀ ↔ some u ∈ S := fun u ↦ by simp [S₀]
  let e : ↥(S₀ : Set (EdgeBip.V k s)) ≃ ↥(S : Set (Option (EdgeBip.V k s))) := {
    toFun := fun ⟨u, hu⟩ ↦ ⟨some u, (hmem_S₀ u).mp hu⟩
    invFun := fun ⟨x, hx⟩ ↦
      match x, hx with
      | none, hx => False.elim (hno_none hx)
      | some u, hx => ⟨u, (hmem_S₀ u).mpr hx⟩
    left_inv := fun ⟨u, _⟩ ↦ rfl
    right_inv := fun ⟨x, hx⟩ ↦ by cases x with
      | none => exact False.elim (hno_none hx)
      | some u => rfl
  }
  have hiso : ((EdgeBip.G k s hs).induce (S₀ : Set (EdgeBip.V k s))) ≃g
      ((G k s hk hs).induce (S : Set (Option (EdgeBip.V k s)))) := {
    toEquiv := e
    map_rel_iff' := fun {a b} ↦ Iff.rfl
  }
  have h2c₀ : IsTwoConnected ((EdgeBip.G k s hs).induce (S₀ : Set (EdgeBip.V k s))) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fintype.card_congr e]; exact h2c.1
    · exact hiso.symm.connected_iff.mp h2c.2.1
    · intro v
      have hconn_v := h2c.2.2 (e v)
      let e_del : {u : ↥(S₀ : Set (EdgeBip.V k s)) | u ≠ v} ≃
          {x : ↥(S : Set (Option (EdgeBip.V k s))) | x ≠ e v} := {
        toFun := fun ⟨u, hu⟩ ↦ ⟨e u, fun h ↦ hu (e.injective h)⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨e.symm x, fun h ↦ hx (by rw [← h, e.apply_symm_apply])⟩
        left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.symm_apply_apply u)
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.apply_symm_apply x)
      }
      let iso_del :
          (((EdgeBip.G k s hs).induce (S₀ : Set (EdgeBip.V k s))).induce
            {u : ↥(S₀ : Set (EdgeBip.V k s)) | u ≠ v}) ≃g
          (((G k s hk hs).induce (S : Set (Option (EdgeBip.V k s)))).induce
            {x : ↥(S : Set (Option (EdgeBip.V k s))) | x ≠ e v}) := {
        toEquiv := e_del
        map_rel_iff' := fun {a b} ↦ Iff.rfl
      }
      exact iso_del.symm.connected_iff.mp hconn_v
  have hle2 := EdgeBip.G_blockThresholdLe_two hs S₀ h2c₀
  have hgb2 : GraphBound ((G k s hk hs).induce (S : Set (Option (EdgeBip.V k s)))) 2 := by
    have hgb₀ : GraphBound ((EdgeBip.G k s hs).induce (S₀ : Set (EdgeBip.V k s))) 2 :=
      (graphThreshold_spec _).2.of_le hle2
    exact GraphBound.of_equiv e.symm (fun a b ↦ by
      cases a with | mk ax hax => cases b with | mk bx hbx =>
      cases ax with
      | none => exact False.elim (hno_none hax)
      | some au => cases bx with
        | none => exact False.elim (hno_none hbx)
        | some bu => rfl) hgb₀
  exact graphThreshold_le (by omega) hgb2

lemma G_threshold_eq {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    graphThreshold (G k s hk hs) = k + 1 := by
  classical
  have hle : graphThreshold (G k s hk hs) ≤ k + 1 := by
    have h := eb_graphThreshold_le_of_degree (G k s hk hs) (Δ := 2 * k) (G_degree_le hk hs)
    omega
  have hge : k + 1 ≤ graphThreshold (G k s hk hs) := by
    by_contra hlt
    have hle_k : graphThreshold (G k s hk hs) ≤ k := by omega
    have hgb_k : GraphBound (G k s hk hs) k := (graphThreshold_spec _).2.of_le hle_k
    let S : Set (Option (EdgeBip.V k s)) := {x | x.isSome}
    have hgb_S : GraphBound ((G k s hk hs).induce S) k := hgb_k.induce S
    let e : EdgeBip.V k s ≃ S := {
      toFun := fun u ↦ ⟨some u, rfl⟩
      invFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | some u, _ => u
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | none => cases hx
        | some u => rfl
    }
    have hgb_base : GraphBound (EdgeBip.G k s hs) k :=
      GraphBound.of_equiv e (fun _ _ ↦ Iff.rfl) hgb_S
    exact EdgeBip.G_not_graphBound (by omega) hs hgb_base
  omega

end EdgeBipEven

/-! ### Section 6: Main sharp phase-transition theorems (Theorem 55) -/

/-- **Theorem 55(a): Sharp phase transition at `eb(G) = 1`, `oct(G) = 1`, unique odd cycle of
arbitrary odd length `2s + 1`, and `BlockThresholdLe G 2`.**
For every `k ≥ 1` and `s ≥ 1`, there exists a finite connected graph `G` with `Δ(G) ≤ 2k`,
`EdgeBipartizationLe G 1`, `OddCycleTransversalLe G 1`, `BlockThresholdLe G 2`, a unique simple
odd cycle (every simple odd cycle has the same `(2s + 1)`-element vertex set and length `2s + 1`),
and exact stability threshold `graphThreshold G = k + 1`. -/
theorem exists_connected_edgeBipartization_one_uniqueOddCycle_blockThreshold_two_eq
    {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      EdgeBipartizationLe G 1 ∧
      OddCycleTransversalLe G 1 ∧
      BlockThresholdLe G 2 ∧
      (∃ S₀ : Finset V, S₀.card = 2 * s + 1 ∧
        ∀ (u : V) (p : G.Walk u u), p.IsCycle → Odd p.length →
          p.support.toFinset = S₀ ∧ p.length = 2 * s + 1) ∧
      graphThreshold G = k + 1 := by
  refine ⟨EdgeBip.V k s, inferInstance, inferInstance, EdgeBip.G k s hs, inferInstance,
    EdgeBip.G_connected hk hs,
    EdgeBip.G_degree_le hk hs,
    EdgeBip.G_edgeBipartizationLe_one hs,
    EdgeBip.G_oddCycleTransversalLe_one hs,
    EdgeBip.G_blockThresholdLe_two hs,
    ⟨Finset.univ.image EdgeBip.V.core, ?_, fun u p hp hodd ↦ ?_⟩,
    EdgeBip.G_threshold_eq hk hs⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ EdgeBip.V.core.inj h), Finset.card_fin]
  · obtain ⟨_, hfin, hlen⟩ := EdgeBip.G_unique_odd_cycle hs p hp hodd
    exact ⟨hfin, hlen⟩

/-- **Theorem 55(b): `eb(G) ≤ 1`, `oct(G) ≤ 1`, and `BlockThresholdLe G 2` attain
`degreeThreshold Δ` for every `Δ : ℕ` (`EdgeBip.G (Δ / 2) s` for `Δ ≥ 2`; `K_1` for `Δ ≤ 1`).** -/
theorem exists_edgeBipartization_one_attains_degreeThreshold (Δ : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧
      (∀ v, G.degree v ≤ Δ) ∧
      EdgeBipartizationLe G 1 ∧
      OddCycleTransversalLe G 1 ∧
      BlockThresholdLe G 2 ∧
      graphThreshold G = degreeThreshold Δ := by
  have hdt_le : degreeThreshold Δ ≤ (Δ + 2) / 2 := by
    refine degreeThreshold_le (by omega) fun α _ G _ p hΔ ↦
      exists_isKStable_of_rank_self_le G p.rank ((Δ + 2) / 2)
        (fun _ _ h ↦ p.rank_pos _ _ h) (fun v ↦ ?_)
    have h1 := p.rank_self v
    have h2 := hΔ v
    omega
  by_cases hΔ : Δ ≤ 1
  · refine ⟨Unit, inferInstance, inferInstance, ⊥, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun a b ↦ by cases a; cases b; exact SimpleGraph.Reachable.refl ()⟩
    · intro v; simp
    · exact ⟨∅, by simp, fun _ ↦ false, fun _ _ h _ ↦ False.elim h⟩
    · exact ⟨∅, by simp, fun _ ↦ false, fun _ _ h _ _ ↦ False.elim h⟩
    · intro S h2c
      have h3 : 3 ≤ S.card := by simpa using h2c.1
      have hle1 : S.card ≤ 1 := le_trans (Finset.card_le_univ S) (by simp)
      omega
    · have h1 := graphThreshold_eq_one_of_bipartite (G := (⊥ : SimpleGraph Unit))
        (fun _ ↦ false) (fun _ _ h ↦ False.elim h)
      have hge1 : 1 ≤ degreeThreshold Δ := (degreeThreshold_spec Δ).1
      omega
  · have hk : 1 ≤ Δ / 2 := by omega
    refine ⟨EdgeBip.V (Δ / 2) s, inferInstance, inferInstance,
      EdgeBip.G (Δ / 2) s hs, inferInstance,
      EdgeBip.G_connected hk hs,
      fun v ↦ le_trans (EdgeBip.G_degree_le hk hs v) (by omega),
      EdgeBip.G_edgeBipartizationLe_one hs,
      EdgeBip.G_oddCycleTransversalLe_one hs,
      EdgeBip.G_blockThresholdLe_two hs, ?_⟩
    have hK := EdgeBip.G_threshold_eq (s := s) hk hs
    have hspec := degreeThreshold_spec Δ
    have hle : graphThreshold (EdgeBip.G (Δ / 2) s hs) ≤ degreeThreshold Δ :=
      graphThreshold_le hspec.1 (fun p ↦
        hspec.2 _ _ p (fun v ↦ le_trans (EdgeBip.G_degree_le hk hs v) (by omega)))
    omega

/-- **Theorem 55(c): Connected even-order version (`k ≥ 2`, `s ≥ 1`).**
For every `k ≥ 2` and `s ≥ 1`, there exists a finite connected **even-order** graph `G` with
`Δ(G) ≤ 2k`, `EdgeBipartizationLe G 1`, `OddCycleTransversalLe G 1`, `BlockThresholdLe G 2`,
a unique simple odd cycle of length `2s + 1`, and exact stability threshold `graphThreshold G = k + 1`.
(For `k = 1`, every connected even-order graph with `Δ ≤ 2` is a path or even cycle and hence
bipartite with `K(G) = 1`, so `k ≥ 2` is sharp.) -/
theorem exists_connected_even_edgeBipartization_one_blockThreshold_two_eq
    {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Even (Fintype.card V) ∧
      G.Connected ∧
      (∀ v, G.degree v ≤ 2 * k) ∧
      EdgeBipartizationLe G 1 ∧
      OddCycleTransversalLe G 1 ∧
      BlockThresholdLe G 2 ∧
      (∃ S₀ : Finset V, S₀.card = 2 * s + 1 ∧
        ∀ (u : V) (p : G.Walk u u), p.IsCycle → Odd p.length →
          p.support.toFinset = S₀ ∧ p.length = 2 * s + 1) ∧
      graphThreshold G = k + 1 := by
  refine ⟨Option (EdgeBip.V k s), inferInstance, inferInstance,
    EdgeBipEven.G k s hk hs, inferInstance,
    EdgeBipEven.G_card_even k s,
    EdgeBipEven.G_connected hk hs,
    EdgeBipEven.G_degree_le hk hs,
    EdgeBipEven.G_edgeBipartizationLe_one hk hs,
    EdgeBipEven.G_oddCycleTransversalLe_one hk hs,
    EdgeBipEven.G_blockThresholdLe_two hk hs,
    ⟨Finset.univ.image (fun c ↦ some (EdgeBip.V.core c)), ?_,
      fun u p hp hodd ↦ EdgeBipEven.G_unique_odd_cycle hk hs p hp hodd⟩,
    EdgeBipEven.G_threshold_eq hk hs⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ EdgeBip.V.core.inj (Option.some.inj h)),
      Finset.card_fin]

end Roommates
