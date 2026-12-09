import Convergence.ShortestPathExpAnyStep

/-
# Exponential shortest `k`-blocking paths to any `k`-stable matching at maximum degree `2k + 1`

The public bound `kReachable_short_of_degree_le_two_mul` (`Convergence.ReachDeg2kShort`) proves
that at maximum degree at most `2 * k` (`k ≥ 1`), every matching reached from an acceptable start
matching `μ₀` is reached by a `k`-dynamics of length at most `n ^ 3`. For every `m ≥ 1` and
`k ≥ 2`, these five files construct on `N = (52 * m + 7) * (2 * k - 1)` vertices one
acceptability graph of maximum degree at most `2 * k + 1`, one strict incomplete-list preference
profile, and one acceptable start matching `μ₀` (`anyStart`) such that:

1. `anyTarget m k` is `k`-stable (`anyTarget_isKStable`) and reachable from `anyStart m hm k`
   (`anyTarget_kReachable`, hence `exists_any_kStable_reachable`).
2. Every `k`-blocking dynamics `σ` starting at `anyStart m hm k` and ending in any `k`-stable
   matching has length at least `2 ^ m` (`exp_le_length_of_dynamics_to_kStable`).
3. Transporting to `Fin ((52 * m + 7) * (2 * k - 1))` yields
   `exists_deg_two_mul_add_one_exp_shortest_path_any` (degree at most `2 * k + 1`) and
   `exists_deg5_exp_shortest_path_any` (`k = 2`, degree at most `5`, `(52 * m + 7) * 3`
   vertices).

## Supporting modules

- `Convergence.ShortestPathExpAnyDefs`: graph, profile, degree bound `2 * k + 1`, start and
  target matchings, single-token step elimination, and `kStable_single_eq_fin0`.
- `Convergence.ShortestPathExpAnyDead`: closed dead invariants (`DeadTrap`, `Dead2`, `Dead1A`,
  `Dead1B`, `Dead1C`) proving `NoKStableReachable`.
- `Convergence.ShortestPathExpAnyCfg`: canonical configuration family `Cfg m`, potential
  `cfgPhi`, and `anyTarget_kReachable`.
- `Convergence.ShortestPathExpAnyStep`: exhaustive step classification `stepOrDead_all`.

## Relation to other files and scope

- Compared to `Convergence.ShortestPathExpDeg` (maximum degree at most `4 * k`, length bound
  `4 * 2 ^ m`, `(14 * m + 3) * (4 * k + 3)` vertices): reduces the maximum degree from `4 * k`
  to `2 * k + 1`, while `ShortestPathExpDeg` has a factor `4` larger length bound (`4 * 2 ^ m`).
- Compared to `Convergence.ShortestPathExpLow` (same maximum degree `2 * k + 1`, fewer vertices
  `(12 * m + 7) * (2 * k - 1)`, one fixed target matching only, with another `k`-stable
  matching reached in 7 moves): extends the exponential lower bound from one fixed target to
  every `k`-stable matching by adding edge splitters and 3-cycle traps.
- Compared to `Convergence.ShortestPathExp` (complete preference lists, length bound
  `4 * 2 ^ m`, `14 * m + 4 * k + 5` vertices): uses incomplete lists of bounded degree instead
  of complete lists.
- Gives one strict incomplete-list profile and one acceptable start matching `μ₀` per `(m, k)`;
  it gives no bound for every start matching and makes no claim about `WeakConverges`.
- Does not cover `k = 1` (maximum degree `3`; the core graph here already has vertices of
  degree `4`) or `m = 0`.
- Makes no statement about the complexity of any decision problem.
- Closest earlier work: M. Hoefer and L. Wagner, "Locally stable marriage with strict
  preferences", ICALP 2013, arXiv:1207.1265 (exponentially long sequences in a matching
  dynamics model with a visibility rule).
-/

namespace Roommates.Convergence.ShortestPathExpAny

open Roommates Roommates.Convergence

/-- Any suffix of a `k`-dynamics yields `KReachable` from position `t` to `Fin.last h`. -/
private theorem kReachable_suffix {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ}
    {σ : Fin (h + 1) → Matching α} (hdyn : IsKDynamics G rank k σ)
    (t : ℕ) (ht : t ≤ h) :
    KReachable G rank k (σ ⟨t, by omega⟩) (σ (Fin.last h)) := by
  have haux : ∀ d : ℕ, ∀ (hd : d ≤ h),
      KReachable G rank k (σ ⟨h - d, by omega⟩) (σ (Fin.last h)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨h - 0, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext (by simp)
      rw [heq]
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro hd
      have hstep := hdyn.2 ⟨h - (d + 1), by omega⟩
      have h1 : (⟨h - (d + 1), by omega⟩ : Fin h).castSucc = ⟨h - (d + 1), by omega⟩ := rfl
      have h2 : (⟨h - (d + 1), by omega⟩ : Fin h).succ = ⟨h - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2] at hstep
      exact Relation.ReflTransGen.head hstep (ih (by omega))
  have hsub : h - (h - t) = t := by omega
  have hfin : (⟨h - (h - t), by omega⟩ : Fin (h + 1)) = ⟨t, by omega⟩ := Fin.ext hsub
  simpa [hfin] using haux (h - t) (by omega)

/-- Some `k`-stable matching is reachable from `anyStart m hm k`. -/
theorem exists_any_kStable_reachable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    ∃ μ', KReachable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k (anyStart m hm k) μ' ∧
      IsKStable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k μ' :=
  ⟨anyTarget m k, anyTarget_kReachable hm hk, anyTarget_isKStable m hm k hk⟩

/-- Every `k`-dynamics from `anyStart` ending in any `k`-stable matching stays in `Cfg m` with
potential increasing by at most `1` per step, hence has length at least `2 ^ m`. -/
theorem exp_le_length_of_dynamics_to_kStable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (AnyV m k))
    (hdyn : IsKDynamics (anyGraph m hm k hk) (anyProfile m hm k hk).rank k σ)
    (h0 : σ 0 = anyStart m hm k)
    (hstab : IsKStable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k (σ (Fin.last h))) :
    2 ^ m ≤ h := by
  have hinv : ∀ t : ℕ, (ht : t ≤ h) →
      ∃ c : Cfg m, Matches hm hk (σ ⟨t, by omega⟩) c ∧ cfgPhi c ≤ t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨.up0 ⟨0, hm⟩ (fun _ => false) .enter0, ?_, by simp [cfgPhi_start hm]⟩
      have h0' : σ ⟨0, by omega⟩ = anyStart m hm k := h0
      rw [h0']
      exact matches_anyStart m hm k hk
    | succ t ih =>
      intro ht1
      obtain ⟨c, hM, hphi⟩ := ih (by omega)
      have hstep : KBlockingStep (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
          (σ ⟨t, by omega⟩) (σ ⟨t + 1, by omega⟩) := by
        simpa [Fin.castSucc, Fin.succ] using hdyn.2 ⟨t, by omega⟩
      rcases stepOrDead_all hm hk c (σ ⟨t, by omega⟩) (σ ⟨t + 1, by omega⟩) hM hstep with
        ⟨c', hM', hdphi⟩ | hdead
      · exact ⟨c', hM', by omega⟩
      · exact absurd hstab (hdead (σ (Fin.last h)) (kReachable_suffix hdyn (t + 1) ht1))
  obtain ⟨c, hM, hphi⟩ := hinv h le_rfl
  have hlast : (⟨h, by omega⟩ : Fin (h + 1)) = Fin.last h := Fin.ext rfl
  rw [hlast] at hM
  have htok : cfgTok m hm c = .top .fin0 :=
    kStable_single_eq_fin0 hM.1 hM.2.1 hM.coreSingle hstab
  have hc : c = .topFin := cfg_eq_topFin_of_tok_fin0 htok
  subst hc
  simpa [cfgPhi_topFin] using hphi

private def mapMatching {α β : Type*} (e : α ≃ β) (μ : Matching α) : Matching β :=
  ⟨(e.symm.trans μ.val).trans e, fun y => by
    change e (μ.val (e.symm (e (μ.val (e.symm y))))) = y
    rw [Equiv.symm_apply_apply, μ.2, Equiv.apply_symm_apply]⟩

@[simp] private theorem mapMatching_apply {α β : Type*} (e : α ≃ β) (μ : Matching α) (y : β) :
    (mapMatching e μ).val y = e (μ.val (e.symm y)) := rfl

private theorem mapMatching_symm_apply {α β : Type*} (e : α ≃ β) (μ : Matching α) :
    mapMatching e.symm (mapMatching e μ) = μ := by
  apply Subtype.ext; ext x; simp

/-- Type-free existential form on `Fin ((52 * m + 7) * (2 * k - 1))`: for every `m ≥ 1` and
`k ≥ 2`, there exist an acceptability graph of maximum degree at most `2 * k + 1`, a strict
incomplete-list preference profile `p`, and an acceptable start matching `μ₀` such that some
`k`-stable matching is reachable from `μ₀` and every `k`-dynamics from `μ₀` ending in any
`k`-stable matching has length at least `2 ^ m`. -/
theorem exists_deg_two_mul_add_one_exp_shortest_path_any (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin ((52 * m + 7) * (2 * k - 1)))) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching (Fin ((52 * m + 7) * (2 * k - 1)))),
      (∀ v, G.degree v ≤ 2 * k + 1) ∧
      IsAcceptable G μ₀ ∧
      (∃ μ', KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((52 * m + 7) * (2 * k - 1)))),
        IsKDynamics G p.rank k σ → σ 0 = μ₀ →
          IsKStable G p.rank k (σ (Fin.last h)) → 2 ^ m ≤ h) := by
  let N := (52 * m + 7) * (2 * k - 1)
  let e : AnyV m k ≃ Fin N := Fintype.equivFinOfCardEq (card_anyV m k hk)
  let G0 := anyGraph m hm k hk
  let p0 := anyProfile m hm k hk
  let G : SimpleGraph (Fin N) := G0.comap e.symm
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (G0.Adj (e.symm u) (e.symm v)))
  have hdeg : ∀ v : Fin N, G.degree v = G0.degree (e.symm v) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx
    · intro x _ y _ h; exact e.symm.injective h
    · intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      refine ⟨e b, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset]; simpa [G] using hb
  let p : GraphProfile G :=
    { rank := fun u v => p0.rank (e.symm u) (e.symm v)
      rank_pos := fun u v h => p0.rank_pos _ _ h
      rank_le := fun u v h => by rw [hdeg]; exact p0.rank_le _ _ h
      rank_inj := fun u v v' hv hv' h => e.symm.injective (p0.rank_inj _ _ _ hv hv' h)
      rank_self := fun u => by rw [hdeg]; exact p0.rank_self _ }
  have hacc_map : ∀ {ν : Matching (AnyV m k)},
      IsAcceptable G0 ν → IsAcceptable G (mapMatching e ν) := fun hν y => by
    rcases hν (e.symm y) with h | h
    · left; simp [h]
    · right; simpa [G] using h
  have hacc_unmap : ∀ {ν : Matching (Fin N)},
      IsAcceptable G ν → IsAcceptable G0 (mapMatching e.symm ν) := fun hν x => by
    rcases hν (e x) with h | h
    · left; simp [h]
    · right; simpa [G] using h
  have hbp_map : ∀ {ν : Matching (AnyV m k)} {a b : AnyV m k},
      IsKBlockingPair G0 p0.rank k ν a b →
        IsKBlockingPair G p.rank k (mapMatching e ν) (e a) (e b) := by
    intro ν a b hb
    refine ⟨by simpa [G] using hb.1, fun h => hb.2.1 (e.injective (by simpa using h)), ?_, ?_⟩
    · simpa [p] using hb.2.2.1
    · simpa [p] using hb.2.2.2
  have hbp_unmap : ∀ {ν : Matching (Fin N)} {u v : Fin N},
      IsKBlockingPair G p.rank k ν u v →
        IsKBlockingPair G0 p0.rank k (mapMatching e.symm ν) (e.symm u) (e.symm v) := by
    intro ν u v hb
    refine ⟨hb.1, fun h => hb.2.1 (by have := congrArg e h; simpa using this), ?_, ?_⟩
    · simpa [p] using hb.2.2.1
    · simpa [p] using hb.2.2.2
  have hbm_map : ∀ (ν : Matching (AnyV m k)) {a b : AnyV m k} (hab : a ≠ b) (hneq : ν.val a ≠ b),
      mapMatching e (blockingMove ν hab hneq) =
        blockingMove (mapMatching e ν) (e.injective.ne hab)
          (fun h => hneq (e.injective (by simpa using h))) := by
    intro ν a b hab hneq
    apply Subtype.ext; apply Equiv.ext; intro y
    change e (blockingMoveFun ν a b (e.symm y)) =
      blockingMoveFun (mapMatching e ν) (e a) (e b) y
    unfold blockingMoveFun
    by_cases h1 : y = e a
    · subst h1; simp
    · by_cases h2 : y = e b
      · subst h2; simp [hab.symm]
      · have h1' : e.symm y ≠ a := fun h => h1 (by rw [← h]; simp)
        have h2' : e.symm y ≠ b := fun h => h2 (by rw [← h]; simp)
        simp only [h1, h2, h1', h2', ↓reduceIte, mapMatching_apply, Equiv.symm_apply_apply]
        by_cases h3 : e.symm y = ν.val a ∨ e.symm y = ν.val b
        · have h3' : y = e (ν.val a) ∨ y = e (ν.val b) :=
            h3.imp (fun h => by rw [← h]; simp) (fun h => by rw [← h]; simp)
          simp [h3, h3']
        · have h3' : ¬(y = e (ν.val a) ∨ y = e (ν.val b)) := fun h =>
            h3 (h.imp (fun he => by rw [he]; simp) (fun he => by rw [he]; simp))
          simp [h3, h3']
  have hstep_map : ∀ {ν₁ ν₂ : Matching (AnyV m k)},
      KBlockingStep G0 p0.rank k ν₁ ν₂ →
        KBlockingStep G p.rank k (mapMatching e ν₁) (mapMatching e ν₂) := by
    rintro ν₁ ν₂ ⟨hacc, a, b, hb, rfl⟩
    refine ⟨hacc_map hacc, e a, e b, hbp_map hb, ?_⟩
    exact hbm_map ν₁ (G0.ne_of_adj hb.1) hb.2.1
  have hstep_unmap : ∀ {ν₁ ν₂ : Matching (Fin N)},
      KBlockingStep G p.rank k ν₁ ν₂ →
        KBlockingStep G0 p0.rank k (mapMatching e.symm ν₁) (mapMatching e.symm ν₂) := by
    rintro ν₁ ν₂ ⟨hacc, u, v, hb, rfl⟩
    refine ⟨hacc_unmap hacc, e.symm u, e.symm v, hbp_unmap hb, ?_⟩
    apply Subtype.ext; ext x
    change e.symm (blockingMoveFun ν₁ u v (e x)) =
      blockingMoveFun (mapMatching e.symm ν₁) (e.symm u) (e.symm v) x
    unfold blockingMoveFun
    by_cases h1 : e x = u
    · have h1' : x = e.symm u := by rw [← h1]; simp
      rw [if_pos h1, if_pos h1']
    · have h1' : x ≠ e.symm u := fun h => h1 (by rw [h]; simp)
      by_cases h2 : e x = v
      · have h2' : x = e.symm v := by rw [← h2]; simp
        rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
      · have h2' : x ≠ e.symm v := fun h => h2 (by rw [h]; simp)
        simp only [h1, h2, h1', h2', ↓reduceIte, mapMatching_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply]
        by_cases h3 : e x = ν₁.val u ∨ e x = ν₁.val v
        · have h3' : x = e.symm (ν₁.val u) ∨ x = e.symm (ν₁.val v) :=
            h3.imp (fun h => by rw [← h]; simp) (fun h => by rw [← h]; simp)
          simp [h3, h3']
        · have h3' : ¬(x = e.symm (ν₁.val u) ∨ x = e.symm (ν₁.val v)) := fun h =>
            h3 (h.imp (fun he => by rw [he]; simp) (fun he => by rw [he]; simp))
          simp [h3, h3']
  refine ⟨G, inferInstance, p, mapMatching e (anyStart m hm k), ?_, ?_, ?_, ?_⟩
  · intro v; rw [hdeg]; exact anyGraph_degree_le m hm k hk (e.symm v)
  · exact hacc_map (anyStart_isAcceptable m hm k hk)
  · refine ⟨mapMatching e (anyTarget m k),
      (anyTarget_kReachable hm hk).lift (mapMatching e) (fun _ _ h => hstep_map h),
      ⟨hacc_map (anyTarget_isAcceptable m hm k hk), fun u v hb => ?_⟩⟩
    have hb0 := hbp_unmap hb
    rw [mapMatching_symm_apply] at hb0
    exact (anyTarget_isKStable m hm k hk).2 _ _ hb0
  · intro h σ hdyn h0 hstab
    let σ0 : Fin (h + 1) → Matching (AnyV m k) := fun t => mapMatching e.symm (σ t)
    have hdyn0 : IsKDynamics G0 p0.rank k σ0 :=
      ⟨hacc_unmap hdyn.1, fun t => hstep_unmap (hdyn.2 t)⟩
    have h0' : σ0 0 = anyStart m hm k := by
      dsimp only [σ0]; rw [h0, mapMatching_symm_apply]
    have hstab0 : IsKStable G0 p0.rank k (σ0 (Fin.last h)) := by
      refine ⟨hacc_unmap hstab.1, fun a b hb => ?_⟩
      have hb' := hbp_map hb
      dsimp only [σ0] at hb'
      have hrm : mapMatching e (mapMatching e.symm (σ (Fin.last h))) = σ (Fin.last h) := by
        apply Subtype.ext; ext y; simp
      rw [hrm] at hb'
      exact hstab.2 _ _ hb'
    exact exp_le_length_of_dynamics_to_kStable m hm k hk h σ0 hdyn0 h0' hstab0

/-- Specialization at `k = 2`: maximum degree at most `5` on `(52 * m + 7) * 3` vertices. -/
theorem exists_deg5_exp_shortest_path_any (m : ℕ) (hm : 1 ≤ m) :
    ∃ (G : SimpleGraph (Fin ((52 * m + 7) * 3))) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching (Fin ((52 * m + 7) * 3))),
      (∀ v, G.degree v ≤ 5) ∧
      IsAcceptable G μ₀ ∧
      (∃ μ', KReachable G p.rank 2 μ₀ μ' ∧ IsKStable G p.rank 2 μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((52 * m + 7) * 3))),
        IsKDynamics G p.rank 2 σ → σ 0 = μ₀ →
          IsKStable G p.rank 2 (σ (Fin.last h)) → 2 ^ m ≤ h) :=
  exists_deg_two_mul_add_one_exp_shortest_path_any m 2 hm (by decide)

end Roommates.Convergence.ShortestPathExpAny
