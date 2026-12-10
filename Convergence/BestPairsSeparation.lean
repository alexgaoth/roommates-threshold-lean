import Convergence.FragmentBestCore

/-!
# Pointwise separation between blocking pairs and best blocking pairs

## What is known
- H. Ackermann and others, "Uncoordinated two-sided matching markets" (and public
  `Convergence.FragmentBestWeak`): on a finite 2-colored graph, every acceptable matching
  reaches some `1`-stable matching by best-blocking-pair moves.
- K. Rudov, "Fragile Stable Matchings" (`arXiv:2403.12183`), Theorem 1 (and public
  `Convergence.FragmentBest`): for complete lists with as many firms as workers (and on any
  finite 2-colored graph in `Convergence.FragmentBest`), universal reachability ("each
  acceptable unstable matching reaches each `1`-stable matching") holds for best blocking
  pairs exactly when it holds for all `1`-blocking pairs.
- `Convergence.FragmentBestCore`: defines `IsBestBlockingFor`, `IsBestBlockingPair`,
  `BestBlockingStep`, and `BestReachable`, and proves `BestReachable.kReachable`.

## What is in Lean
- `k44Color`, `k44Graph`, `k44Prof`, `k44Lam`, `k44Mu`, `k44Graph_complete_bipartite_4_4`,
  `k44_separation`, `k44_bestStep_no_kReach_mu`, `exists_complete_bipartite_4_4_separation`:
  on `Fin 8`, the complete bipartite graph with `4` agents of each color (complete lists),
  giving a counterexample to the statement that pointwise reachability to a `1`-stable
  matching transfers from `KReachable 1` to `BestReachable`; moreover, after each
  `BestBlockingStep` from `k44Lam`, `k44Mu` is not reachable even by `KReachable 1`.
- `ex8Graph`, `ex8Prof`, `ex8Lam`, `ex8Mu`, `ex8Graph_not_bipartite`, `ex8_separation`,
  `ex8_bestStep_no_kReach_mu`, `exists_nonbipartite_fin8_separation`: an `8`-agent
  non-bipartite graph (containing triangle `0 - 3 - 5`) with the same separation and
  one-step loss property.

## What is not in Lean
- For one set of agents (non-bipartite graphs), it is open whether `BestBlockingStep` moves
  always reach some `1`-stable matching when one exists, and whether universal reachability
  to all `1`-stable matchings coincides for `BestBlockingStep` and `KBlockingStep 1`.
- Exhaustive searches (COMPUTED, not in Lean) found no counterexample on two-sided graphs
  with at most `7` agents (all `71` connected non-isomorphic bipartite graphs, `20,582,213`
  profiles; `74` graphs and `20,583,197` profiles up to color-preserving isomorphism, with
  `S_4` symmetry reduction checking `2,827,928` profiles on `3 + 4`, plus independent checks
  covering all `9` complete bipartite graphs `K_{a,b}` with `a + b ≤ 6`, `56,329` represented
  profiles) and none on general graphs with at most `5` agents (all `30` connected
  non-isomorphic graphs, `8,552,513` profiles); hence `8` agents is the smallest vertex count
  for two-sided counterexamples (COMPUTED, not in Lean).
- No necessary and sufficient condition is proved for pointwise `BestReachable` on general
  pairs `(lam, mu)`.

## Limits
- Concrete witnesses on `Fin 8` with strict `GraphProfile` rankings under `k = 1` two-sided
  agent-best blocking steps (`BestBlockingStep`). Ties, `k ≥ 2`, one-sided active-only best
  responses, and mutual-best blocking steps are outside this file.
-/

namespace Roommates.Convergence.BestPairsSeparation

open Roommates
open Roommates.Convergence
open Roommates.Convergence.FragmentBest

private def mkM {n : ℕ} (f : Fin n → Fin n) (hinv : ∀ i : Fin n, f (f i) = i) : Matching (Fin n) :=
  ⟨⟨f, f, hinv, hinv⟩, hinv⟩

/-! ### Complete bipartite `4 + 4` witness (`Fin 8`, complete lists) -/

/-- Two-coloring of `Fin 8` splitting agents into `{0, 1, 2, 3}` (`true`) and `{4, 5, 6, 7}` (`false`). -/
def k44Color (i : Fin 8) : Bool := decide (i.val < 4)

/-- Complete bipartite graph `K_{4,4}` on `Fin 8`: two agents are adjacent iff their colors differ. -/
def k44Graph : SimpleGraph (Fin 8) where
  Adj u v := k44Color u ≠ k44Color v
  symm := fun _ _ h => h.symm
  loopless := fun _ h => h rfl

/-- Decidability of adjacency on `k44Graph`. -/
instance : DecidableRel k44Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (k44Color u ≠ k44Color v))

private def k44Rank (u v : Fin 8) : ℕ :=
  match u.val, v.val with
  | 0, 6 => 1 | 0, 5 => 2 | 0, 7 => 3 | 0, 4 => 4 | 0, 0 => 5
  | 1, 7 => 1 | 1, 5 => 2 | 1, 6 => 3 | 1, 4 => 4 | 1, 1 => 5
  | 2, 5 => 1 | 2, 6 => 2 | 2, 4 => 3 | 2, 7 => 4 | 2, 2 => 5
  | 3, 4 => 1 | 3, 5 => 2 | 3, 6 => 3 | 3, 7 => 4 | 3, 3 => 5
  | 4, 0 => 1 | 4, 2 => 2 | 4, 1 => 3 | 4, 3 => 4 | 4, 4 => 5
  | 5, 0 => 1 | 5, 3 => 2 | 5, 1 => 3 | 5, 2 => 4 | 5, 5 => 5
  | 6, 2 => 1 | 6, 1 => 2 | 6, 0 => 3 | 6, 3 => 4 | 6, 6 => 5
  | 7, 0 => 1 | 7, 3 => 2 | 7, 2 => 3 | 7, 1 => 4 | 7, 7 => 5
  | _, _ => 0

/-- Strict complete preference profile on `k44Graph`. -/
def k44Prof : GraphProfile k44Graph where
  rank := k44Rank
  rank_pos := by decide
  rank_le := by decide
  rank_inj := by decide
  rank_self := by decide

/-- Starting acceptable matching `(7, 5, 6, 3, 4, 1, 2, 0)` on `k44Graph`. -/
def k44Lam : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 7 | 1 => 5 | 2 => 6 | 3 => 3 | 4 => 4 | 5 => 1 | 6 => 2 | _ => 0) (by decide)

/-- Target `1`-stable matching `(6, 7, 5, 4, 3, 2, 0, 1)` on `k44Graph`. -/
def k44Mu : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 6 | 1 => 7 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 0 | _ => 1) (by decide)

private theorem mkKStep {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p : GraphProfile G} {M M' : Matching (Fin n)} (a b : Fin n)
    (hacc : IsAcceptable G M) (hbp : IsKBlockingPair G p.rank 1 M a b)
    (heq : ∀ i : Fin n, M'.val i = blockingMoveFun M a b i) :
    KBlockingStep G p.rank 1 M M' :=
  ⟨hacc, a, b, hbp, Subtype.ext (Equiv.ext heq)⟩

/-- `k44Graph` is the complete bipartite graph between two sides of `4` agents each. -/
theorem k44Graph_complete_bipartite_4_4 :
    (Finset.univ.filter (fun u : Fin 8 => k44Color u = true)).card = 4 ∧
    (Finset.univ.filter (fun u : Fin 8 => k44Color u = false)).card = 4 ∧
    ∀ u v : Fin 8, k44Graph.Adj u v ↔ k44Color u ≠ k44Color v :=
  ⟨by decide, by decide, fun _ _ => Iff.rfl⟩

private theorem k44Lam_acceptable : IsAcceptable k44Graph k44Lam := by
  intro i; revert i; decide

private theorem k44Mu_stable : IsKStable k44Graph k44Prof.rank 1 k44Mu := by
  refine ⟨by intro i; revert i; decide, fun u v hbp => ?_⟩
  revert u v hbp; simp only [IsKBlockingPair]; decide

private def k44P1 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 7 | 1 => 1 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | 6 => 2 | _ => 0) (by decide)
private def k44P2 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 7 | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 2 | _ => 0) (by decide)
private def k44P3 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 7 | 1 => 1 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 6 | _ => 0) (by decide)
private def k44P4 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 6 | 1 => 1 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 0 | _ => 7) (by decide)

private theorem k44_kReachable : KReachable k44Graph k44Prof.rank 1 k44Lam k44Mu := by
  have hs1 : KBlockingStep k44Graph k44Prof.rank 1 k44Lam k44P1 :=
    mkKStep 3 5 k44Lam_acceptable (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  have hs2 : KBlockingStep k44Graph k44Prof.rank 1 k44P1 k44P2 :=
    mkKStep 3 4 hs1.isAcceptable_right (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  have hs3 : KBlockingStep k44Graph k44Prof.rank 1 k44P2 k44P3 :=
    mkKStep 2 5 hs2.isAcceptable_right (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  have hs4 : KBlockingStep k44Graph k44Prof.rank 1 k44P3 k44P4 :=
    mkKStep 0 6 hs3.isAcceptable_right (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  have hs5 : KBlockingStep k44Graph k44Prof.rank 1 k44P4 k44Mu :=
    mkKStep 1 7 hs4.isAcceptable_right (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  exact Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.head hs2
    (Relation.ReflTransGen.head hs3 (Relation.ReflTransGen.head hs4 (Relation.ReflTransGen.single hs5))))

private def k44T0 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 7 | 1 => 5 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 1 | 6 => 2 | _ => 0) (by decide)

private def k44Trap (μ : Matching (Fin 8)) : Prop :=
  (μ.val 0 = 5 ∧ μ.val 2 = 6) ∨ μ = k44T0

private theorem k44Lock_not_left {μ : Matching (Fin 8)} (h0 : μ.val 0 = 5) (h2 : μ.val 2 = 6)
    {a b : Fin 8} (hbp : IsKBlockingPair k44Graph k44Prof.rank 1 μ a b) :
    a ≠ 0 ∧ a ≠ 2 ∧ a ≠ 5 ∧ a ≠ 6 := by
  have h5 : μ.val 5 = 0 := by simpa [h0] using μ.2 0
  have h6 : μ.val 6 = 2 := by simpa [h2] using μ.2 2
  rcases hbp with ⟨hadj, _, ha, hb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; subst heq; rw [h0] at ha
    have hb6 : b = 6 := (by decide : ∀ x : Fin 8, k44Graph.Adj 0 x → k44Prof.rank 0 x + 1 ≤ k44Prof.rank 0 5 → x = 6) b hadj ha
    subst hb6; rw [h6] at hb; exact absurd hb (by decide)
  · intro heq; subst heq; rw [h2] at ha
    have hb5 : b = 5 := (by decide : ∀ x : Fin 8, k44Graph.Adj 2 x → k44Prof.rank 2 x + 1 ≤ k44Prof.rank 2 6 → x = 5) b hadj ha
    subst hb5; rw [h5] at hb; exact absurd hb (by decide)
  · intro heq; subst heq; rw [h5] at ha
    exact (by decide : ∀ x : Fin 8, k44Graph.Adj 5 x → ¬ (k44Prof.rank 5 x + 1 ≤ k44Prof.rank 5 0)) b hadj ha
  · intro heq; subst heq; rw [h6] at ha
    exact (by decide : ∀ x : Fin 8, k44Graph.Adj 6 x → ¬ (k44Prof.rank 6 x + 1 ≤ k44Prof.rank 6 2)) b hadj ha

private theorem k44Trap_kStep {μ μ' : Matching (Fin 8)}
    (h : k44Trap μ) (hs : KBlockingStep k44Graph k44Prof.rank 1 μ μ') : k44Trap μ' := by
  rcases hs with ⟨_, a, b, hbp, rfl⟩
  rcases h with ⟨h0, h2⟩ | rfl
  · have hbp' : IsKBlockingPair k44Graph k44Prof.rank 1 μ b a :=
      ⟨hbp.1.symm, fun heq => hbp.2.1 (by rw [← heq, μ.2 b]), hbp.2.2.2, hbp.2.2.1⟩
    obtain ⟨ha0, ha2, ha5, ha6⟩ := k44Lock_not_left h0 h2 hbp
    obtain ⟨hb0, hb2, hb5, hb6⟩ := k44Lock_not_left h0 h2 hbp'
    left
    refine ⟨?_, ?_⟩
    · rw [blockingMove_apply_other μ _ _ ha0.symm hb0.symm
        (fun h => ha5 (by rw [← μ.2 a, ← h, h0])) (fun h => hb5 (by rw [← μ.2 b, ← h, h0])), h0]
    · rw [blockingMove_apply_other μ _ _ ha2.symm hb2.symm
        (fun h => ha6 (by rw [← μ.2 a, ← h, h2])) (fun h => hb6 (by rw [← μ.2 b, ← h, h2])), h2]
  · left
    change blockingMoveFun k44T0 a b 0 = 5 ∧ blockingMoveFun k44T0 a b 2 = 6
    revert a b hbp; simp only [IsKBlockingPair]; decide

private theorem k44Trap_kReach {μ μ' : Matching (Fin 8)}
    (h : k44Trap μ) (hr : KReachable k44Graph k44Prof.rank 1 μ μ') : k44Trap μ' := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact k44Trap_kStep ih hs

private theorem k44Lam_bestStep_trap {μ' : Matching (Fin 8)}
    (hs : BestBlockingStep k44Graph k44Prof.rank k44Lam μ') : k44Trap μ' := by
  rcases hs with ⟨_, a, b, hbp, rfl⟩
  have hchk : (blockingMoveFun k44Lam a b 0 = 5 ∧ blockingMoveFun k44Lam a b 2 = 6) ∨
      (∀ i : Fin 8, blockingMoveFun k44Lam a b i = k44T0.val i) := by
    revert a b hbp; simp only [IsBestBlockingPair, IsBestBlockingFor, IsKBlockingPair]; decide
  rcases hchk with hlock | ht0
  · exact Or.inl hlock
  · exact Or.inr (Subtype.ext (Equiv.ext ht0))

/-- After any best-blocking step from `k44Lam`, `k44Mu` is not reachable even by `KReachable 1`. -/
theorem k44_bestStep_no_kReach_mu {μ' : Matching (Fin 8)}
    (hs : BestBlockingStep k44Graph k44Prof.rank k44Lam μ') :
    ¬ KReachable k44Graph k44Prof.rank 1 μ' k44Mu := by
  intro hr
  rcases k44Trap_kReach (k44Lam_bestStep_trap hs) hr with ⟨h0, _⟩ | ht0
  · exact absurd h0 (by decide)
  · exact absurd (congrArg (fun m : Matching (Fin 8) => m.val 0) ht0) (by decide)

/-- On `k44Graph`, `k44Lam` reaches `1`-stable `k44Mu` via `KReachable 1`, but not via `BestReachable`. -/
theorem k44_separation :
    IsAcceptable k44Graph k44Lam ∧ IsKStable k44Graph k44Prof.rank 1 k44Mu ∧
    KReachable k44Graph k44Prof.rank 1 k44Lam k44Mu ∧
    ¬ BestReachable k44Graph k44Prof.rank k44Lam k44Mu := by
  refine ⟨k44Lam_acceptable, k44Mu_stable, k44_kReachable, fun hr => ?_⟩
  rcases Relation.ReflTransGen.cases_head hr with heq | ⟨μ', hs, hr'⟩
  · exact absurd (congrArg (fun m : Matching (Fin 8) => m.val 0) heq) (by decide)
  · exact k44_bestStep_no_kReach_mu hs (BestReachable.kReachable hr')

/-- Existential witness of pointwise separation and one-step loss on complete bipartite `4 + 4` lists. -/
theorem exists_complete_bipartite_4_4_separation :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj) (c : Fin 8 → Bool) (p : GraphProfile G)
      (lam mu : Matching (Fin 8)),
      (Finset.univ.filter (fun u : Fin 8 => c u = true)).card = 4 ∧
      (Finset.univ.filter (fun u : Fin 8 => c u = false)).card = 4 ∧
      (∀ u v : Fin 8, G.Adj u v ↔ c u ≠ c v) ∧
      IsAcceptable G lam ∧ IsKStable G p.rank 1 mu ∧
      KReachable G p.rank 1 lam mu ∧ ¬ BestReachable G p.rank lam mu ∧
      ∀ μ', BestBlockingStep G p.rank lam μ' → ¬ KReachable G p.rank 1 μ' mu :=
  ⟨k44Graph, inferInstance, k44Color, k44Prof, k44Lam, k44Mu,
    k44Graph_complete_bipartite_4_4.1, k44Graph_complete_bipartite_4_4.2.1,
    k44Graph_complete_bipartite_4_4.2.2, k44_separation.1, k44_separation.2.1,
    k44_separation.2.2.1, k44_separation.2.2.2, fun _ hs => k44_bestStep_no_kReach_mu hs⟩

/-! ### Non-bipartite `8`-agent witness (`Fin 8`, `9` edges) -/

private def ex8Rank (u v : Fin 8) : ℕ :=
  match u.val, v.val with
  | 0, 3 => 1 | 0, 5 => 2 | 0, 6 => 3 | 0, 7 => 4 | 0, 0 => 5
  | 1, 7 => 1 | 1, 2 => 2 | 1, 1 => 3
  | 2, 1 => 1 | 2, 4 => 2 | 2, 2 => 3
  | 3, 0 => 1 | 3, 5 => 2 | 3, 3 => 3
  | 4, 2 => 1 | 4, 7 => 2 | 4, 4 => 3
  | 5, 3 => 1 | 5, 0 => 2 | 5, 5 => 3
  | 6, 0 => 1 | 6, 6 => 2
  | 7, 0 => 1 | 7, 4 => 2 | 7, 1 => 3 | 7, 7 => 4
  | _, _ => 0

private def ex8Adj (u v : Fin 8) : Bool := u != v && ex8Rank u v != 0

/-- `8`-agent, `9`-edge non-bipartite acceptability graph (contains triangle `0 - 3 - 5`). -/
def ex8Graph : SimpleGraph (Fin 8) where
  Adj u v := ex8Adj u v = true
  symm := by intro u v; revert u v; decide
  loopless := by intro u; revert u; decide

/-- Decidability of adjacency on `ex8Graph`. -/
instance : DecidableRel ex8Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (ex8Adj u v = true))

/-- Strict preference profile on `ex8Graph`. -/
def ex8Prof : GraphProfile ex8Graph where
  rank := ex8Rank
  rank_pos := by decide
  rank_le := by decide
  rank_inj := by decide
  rank_self := by decide

/-- Starting acceptable matching `(6, 2, 1, 3, 7, 5, 0, 4)` on `ex8Graph`. -/
def ex8Lam : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 6 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 7 | 5 => 5 | 6 => 0 | _ => 4) (by decide)

/-- Target `1`-stable matching `(3, 7, 4, 0, 2, 5, 6, 1)` on `ex8Graph`. -/
def ex8Mu : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 3 | 1 => 7 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 5 | 6 => 6 | _ => 1) (by decide)

/-- `ex8Graph` is not 2-colorable (contains the odd cycle `0 - 3 - 5`). -/
theorem ex8Graph_not_bipartite :
    ¬ ∃ c : Fin 8 → Bool, ∀ u v : Fin 8, ex8Graph.Adj u v → c u ≠ c v := by
  rintro ⟨c, hc⟩
  have h03 : c 0 ≠ c 3 := hc 0 3 (by decide)
  have h35 : c 3 ≠ c 5 := hc 3 5 (by decide)
  have h50 : c 5 ≠ c 0 := hc 5 0 (by decide)
  cases hc0 : c 0 <;> cases hc3 : c 3 <;> cases hc5 : c 5 <;> simp_all

private theorem ex8Lam_acceptable : IsAcceptable ex8Graph ex8Lam := by
  intro i; revert i; decide

private theorem ex8Mu_stable : IsKStable ex8Graph ex8Prof.rank 1 ex8Mu := by
  refine ⟨by intro i; revert i; decide, fun u v hbp => ?_⟩
  revert u v hbp; simp only [IsKBlockingPair]; decide

private def ex8P1 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 7 | 5 => 0 | 6 => 6 | _ => 4) (by decide)
private def ex8P2 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 7 | 5 => 3 | 6 => 6 | _ => 4) (by decide)
private def ex8P3 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 7 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 4 | 5 => 3 | 6 => 6 | _ => 0) (by decide)
private def ex8P4 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 7) (by decide)
private def ex8P5 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 3 | 1 => 7 | 2 => 2 | 3 => 0 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 1) (by decide)

private theorem ex8_kReachable : KReachable ex8Graph ex8Prof.rank 1 ex8Lam ex8Mu := by
  have hs1 : KBlockingStep ex8Graph ex8Prof.rank 1 ex8Lam ex8P1 :=
    mkKStep 0 5 ex8Lam_acceptable (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  have hs2 : KBlockingStep ex8Graph ex8Prof.rank 1 ex8P1 ex8P2 :=
    mkKStep 3 5 hs1.isAcceptable_right (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  have hs3 : KBlockingStep ex8Graph ex8Prof.rank 1 ex8P2 ex8P3 :=
    mkKStep 0 7 hs2.isAcceptable_right (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  have hs4 : KBlockingStep ex8Graph ex8Prof.rank 1 ex8P3 ex8P4 :=
    mkKStep 0 3 hs3.isAcceptable_right (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  have hs5 : KBlockingStep ex8Graph ex8Prof.rank 1 ex8P4 ex8P5 :=
    mkKStep 1 7 hs4.isAcceptable_right (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  have hs6 : KBlockingStep ex8Graph ex8Prof.rank 1 ex8P5 ex8Mu :=
    mkKStep 2 4 hs5.isAcceptable_right (by simp only [IsKBlockingPair]; decide) (by intro i; revert i; decide)
  exact Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.head hs2
    (Relation.ReflTransGen.head hs3 (Relation.ReflTransGen.head hs4
      (Relation.ReflTransGen.head hs5 (Relation.ReflTransGen.single hs6)))))

private def ex8S1 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 7 | 5 => 5 | 6 => 6 | _ => 4) (by decide)
private def ex8S2 : Matching (Fin 8) :=
  mkM (fun i => match i.val with
    | 0 => 6 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 7 | 5 => 3 | 6 => 0 | _ => 4) (by decide)

private def ex8Trap (μ : Matching (Fin 8)) : Prop := μ = ex8S1 ∨ μ = ex8S2

private theorem ex8Trap_kStep {μ μ' : Matching (Fin 8)}
    (h : ex8Trap μ) (hs : KBlockingStep ex8Graph ex8Prof.rank 1 μ μ') : ex8Trap μ' := by
  rcases hs with ⟨_, a, b, hbp, rfl⟩
  have hchk : (∀ i : Fin 8, blockingMoveFun μ a b i = ex8S1.val i) ∨
      (∀ i : Fin 8, blockingMoveFun μ a b i = ex8S2.val i) := by
    rcases h with rfl | rfl <;> (revert a b hbp; simp only [IsKBlockingPair]; decide)
  rcases hchk with h1 | h2
  · exact Or.inl (Subtype.ext (Equiv.ext h1))
  · exact Or.inr (Subtype.ext (Equiv.ext h2))

private theorem ex8Trap_kReach {μ μ' : Matching (Fin 8)}
    (h : ex8Trap μ) (hr : KReachable ex8Graph ex8Prof.rank 1 μ μ') : ex8Trap μ' := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact ex8Trap_kStep ih hs

private theorem ex8Lam_bestStep_trap {μ' : Matching (Fin 8)}
    (hs : BestBlockingStep ex8Graph ex8Prof.rank ex8Lam μ') : ex8Trap μ' := by
  rcases hs with ⟨_, a, b, hbp, rfl⟩
  have hchk : (∀ i : Fin 8, blockingMoveFun ex8Lam a b i = ex8S1.val i) ∨
      (∀ i : Fin 8, blockingMoveFun ex8Lam a b i = ex8S2.val i) := by
    revert a b hbp; simp only [IsBestBlockingPair, IsBestBlockingFor, IsKBlockingPair]; decide
  rcases hchk with h1 | h2
  · exact Or.inl (Subtype.ext (Equiv.ext h1))
  · exact Or.inr (Subtype.ext (Equiv.ext h2))

/-- After any best-blocking step from `ex8Lam`, `ex8Mu` is not reachable even by `KReachable 1`. -/
theorem ex8_bestStep_no_kReach_mu {μ' : Matching (Fin 8)}
    (hs : BestBlockingStep ex8Graph ex8Prof.rank ex8Lam μ') :
    ¬ KReachable ex8Graph ex8Prof.rank 1 μ' ex8Mu := by
  intro hr
  rcases ex8Trap_kReach (ex8Lam_bestStep_trap hs) hr with h1 | h2
  · exact absurd (congrArg (fun m : Matching (Fin 8) => m.val 1) h1) (by decide)
  · exact absurd (congrArg (fun m : Matching (Fin 8) => m.val 1) h2) (by decide)

/-- On `ex8Graph`, `ex8Lam` reaches `1`-stable `ex8Mu` via `KReachable 1`, but not via `BestReachable`. -/
theorem ex8_separation :
    IsAcceptable ex8Graph ex8Lam ∧ IsKStable ex8Graph ex8Prof.rank 1 ex8Mu ∧
    KReachable ex8Graph ex8Prof.rank 1 ex8Lam ex8Mu ∧
    ¬ BestReachable ex8Graph ex8Prof.rank ex8Lam ex8Mu := by
  refine ⟨ex8Lam_acceptable, ex8Mu_stable, ex8_kReachable, fun hr => ?_⟩
  rcases Relation.ReflTransGen.cases_head hr with heq | ⟨μ', hs, hr'⟩
  · exact absurd (congrArg (fun m : Matching (Fin 8) => m.val 1) heq) (by decide)
  · exact ex8_bestStep_no_kReach_mu hs (BestReachable.kReachable hr')

/-- Existential witness of pointwise separation and one-step loss on a non-bipartite `8`-agent graph. -/
theorem exists_nonbipartite_fin8_separation :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj) (p : GraphProfile G)
      (lam mu : Matching (Fin 8)),
      (¬ ∃ c : Fin 8 → Bool, ∀ u v : Fin 8, G.Adj u v → c u ≠ c v) ∧
      IsAcceptable G lam ∧ IsKStable G p.rank 1 mu ∧
      KReachable G p.rank 1 lam mu ∧ ¬ BestReachable G p.rank lam mu ∧
      ∀ μ', BestBlockingStep G p.rank lam μ' → ¬ KReachable G p.rank 1 μ' mu :=
  ⟨ex8Graph, inferInstance, ex8Prof, ex8Lam, ex8Mu,
    ex8Graph_not_bipartite, ex8_separation.1, ex8_separation.2.1,
    ex8_separation.2.2.1, ex8_separation.2.2.2, fun _ hs => ex8_bestStep_no_kReach_mu hs⟩

end Roommates.Convergence.BestPairsSeparation
