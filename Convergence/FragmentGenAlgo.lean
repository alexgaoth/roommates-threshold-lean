import Convergence.FragmentGenEx

/-!
# Computable Test for Generalized Fragments

Defines the computable test `hasGeneralizedFragmentBool` for arbitrary
2-colored graphs `(G, c, p)` (arbitrary side sizes, complete or incomplete lists), with NO
search over all stable matchings and NO search over all subsets:
* `hasStrictFragmentGenBool`: iterated outsider-pruning `fragIterGen` on the matched core
  `(F_M, W_M)` computed from firm-optimal and worker-optimal Gale-Shapley matchings.
* `hasGuardedFragmentBool`: one Gale-Shapley run per acceptable matched edge `(f*, w*)` on the
  guard-truncated submarket `(F_M \ {f*}, W_M \ {w*})`.
* Evaluates the Boolean tests on the `4×3` example (`ex43`). Soundness is proved in
  `FragmentGenAlgoSound` and `FragmentGenStrictSound`; completeness and runtime bounds are not in
  Lean.
-/

namespace Roommates.Convergence.FragmentGen

open Roommates Roommates.Convergence

section GenAlgo

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Firm-optimal `1`-stable matching on any 2-colored graph `(G, c, p)`. -/
def firmOptimalGen {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) : Matching α :=
  gsBipartite c p (fun u v => decide (G.Adj u v))
    (fun u v => by simp [SimpleGraph.adj_comm])
    (fun _ _ h => of_decide_eq_true h)
    (fun u v h => hc u v (of_decide_eq_true h))

/-- Worker-optimal `1`-stable matching on any 2-colored graph `(G, c, p)`. -/
def workerOptimalGen {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) : Matching α :=
  gsBipartite (fun u => !c u) p (fun u v => decide (G.Adj u v))
    (fun u v => by simp [SimpleGraph.adj_comm])
    (fun _ _ h => of_decide_eq_true h)
    (fun u v h => by have := hc u v (of_decide_eq_true h); simp [this])

theorem firmOptimalGen_isKStable {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    IsKStable G p.rank 1 (firmOptimalGen hc p) :=
  (isKStable_subGraph_full_iff p _).mp (gsBipartite_isKStable _ _ _ _ _ _)

theorem workerOptimalGen_isKStable {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    IsKStable G p.rank 1 (workerOptimalGen hc p) :=
  (isKStable_subGraph_full_iff p _).mp (gsBipartite_isKStable _ _ _ _ _ _)

/-- Matched firms, matched workers, unmatched firms, and unmatched workers in `μF`. -/
def matchedFirms (c : α → Bool) (μ : Matching α) : Finset α :=
  (firms c).filter fun f => μ.val f ≠ f

def matchedWorkers (c : α → Bool) (μ : Matching α) : Finset α :=
  (workers c).filter fun w => μ.val w ≠ w

def unmatchedFirms (c : α → Bool) (μ : Matching α) : Finset α :=
  (firms c).filter fun f => μ.val f = f

def unmatchedWorkers (c : α → Bool) (μ : Matching α) : Finset α :=
  (workers c).filter fun w => μ.val w = w

/-- Outsider-pruned edge predicate inside `(F_in, W_in)` against all outsiders in `firms c` / `workers c`. -/
def prunedAccGen {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (F_in W_in : Finset α) (u v : α) : Bool :=
  decide (G.Adj u v ∧
    ((u ∈ F_in ∧ v ∈ W_in ∧
      (∀ w' ∈ workers c, (G.Adj u w' ∧ w' ∉ W_in) → p.rank u v < p.rank u w') ∧
      (∀ f' ∈ firms c, (G.Adj v f' ∧ f' ∉ F_in) → p.rank v u < p.rank v f')) ∨
     (v ∈ F_in ∧ u ∈ W_in ∧
      (∀ w' ∈ workers c, (G.Adj v w' ∧ w' ∉ W_in) → p.rank v u < p.rank v w') ∧
      (∀ f' ∈ firms c, (G.Adj u f' ∧ f' ∉ F_in) → p.rank u v < p.rank u f'))))

theorem prunedAccGen_symm {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (F_in W_in : Finset α) (u v : α) :
    prunedAccGen c p F_in W_in u v = prunedAccGen c p F_in W_in v u := by
  simp only [prunedAccGen, SimpleGraph.adj_comm, or_comm]

theorem prunedAccGen_sub {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (F_in W_in : Finset α) (u v : α)
    (h : prunedAccGen c p F_in W_in u v = true) : G.Adj u v :=
  (of_decide_eq_true h).1

/-- One pruning step on `(F_in, W_in)`. -/
def fragStepGen {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (st : Finset α × Finset α) : Finset α × Finset α :=
  let τ := gsBipartite c p (prunedAccGen c p st.1 st.2)
    (prunedAccGen_symm c p st.1 st.2) (prunedAccGen_sub c p st.1 st.2)
    (fun u v h => hc u v (prunedAccGen_sub c p st.1 st.2 u v h))
  (st.1.filter fun f => τ.val f ≠ f, st.2.filter fun w => τ.val w ≠ w)

def fragIterGen {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    ℕ → Finset α × Finset α → Finset α × Finset α
  | 0, st => st
  | k + 1, st =>
    let st' := fragStepGen hc p st
    if st' = st then st else fragIterGen hc p k st'

/-- Computable Clause (1) test: strict non-trivial fragment of `(F_M, W_M)`. -/
def hasStrictFragmentGenBool {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) : Bool :=
  let μF := firmOptimalGen hc p
  let μW := workerOptimalGen hc p
  let FM := matchedFirms c μF
  let WM := matchedWorkers c μF
  decide (∃ fStar ∈ FM,
    let st := fragIterGen hc p (Fintype.card α) (FM.erase fStar, WM)
    ∃ f ∈ st.1, μF.val f ≠ μW.val f)

/-- Guard-truncated edge predicate on `(FM \ {fStar}, WM \ {wStar})` for Clause (2). -/
def guardAccDir {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (FM WM UF UW : Finset α) (fStar wStar f w : α) : Prop :=
  G.Adj f w ∧ f ∈ FM.erase fStar ∧ w ∈ WM.erase wStar ∧
  (∀ u ∈ UW, G.Adj f u → p.rank f w < p.rank f u) ∧
  (∀ u ∈ UF, G.Adj u w → p.rank w f < p.rank w u) ∧
  ((G.Adj f wStar ∧ (∀ u ∈ UF, G.Adj u wStar → p.rank wStar f < p.rank wStar u)) →
    p.rank f w < p.rank f wStar) ∧
  ((G.Adj fStar w ∧ (∀ u ∈ UW, G.Adj fStar u → p.rank fStar w < p.rank fStar u)) →
    p.rank w f < p.rank w fStar)

instance instDecidableGuardAccDir {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (FM WM UF UW : Finset α) (fStar wStar f w : α) :
    Decidable (guardAccDir p FM WM UF UW fStar wStar f w) := by
  unfold guardAccDir
  exact inferInstance

def guardAccGen {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (FM WM UF UW : Finset α) (fStar wStar u v : α) : Bool :=
  decide (guardAccDir p FM WM UF UW fStar wStar u v ∨
          guardAccDir p FM WM UF UW fStar wStar v u)

theorem guardAccGen_symm {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (FM WM UF UW : Finset α) (fStar wStar u v : α) :
    guardAccGen p FM WM UF UW fStar wStar u v = guardAccGen p FM WM UF UW fStar wStar v u := by
  simp only [guardAccGen, or_comm]

theorem guardAccGen_sub {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (FM WM UF UW : Finset α) (fStar wStar u v : α)
    (h : guardAccGen p FM WM UF UW fStar wStar u v = true) : G.Adj u v := by
  rcases of_decide_eq_true h with h1 | h2
  · exact h1.1
  · exact h2.1.symm

/-- Gale-Shapley matching on the guard-truncated submarket for `(fStar, wStar)`. -/
def guardGSGen {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (FM WM UF UW : Finset α) (fStar wStar : α) : Matching α :=
  gsBipartite c p (guardAccGen p FM WM UF UW fStar wStar)
    (guardAccGen_symm p FM WM UF UW fStar wStar)
    (guardAccGen_sub p FM WM UF UW fStar wStar)
    (fun u v h => hc u v (guardAccGen_sub p FM WM UF UW fStar wStar u v h))

/-- Computable Clause (2) test: guarded co-singleton fragment via one GS call per `(f*, w*)`. -/
def hasGuardedFragmentBool {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) : Bool :=
  let μF := firmOptimalGen hc p
  let μW := workerOptimalGen hc p
  let FM := matchedFirms c μF
  let WM := matchedWorkers c μF
  let UF := unmatchedFirms c μF
  let UW := unmatchedWorkers c μF
  decide (∃ fStar ∈ FM, ∃ wStar ∈ WM,
    G.Adj fStar wStar ∧
    (∃ f₀ ∈ FM.erase fStar, μF.val f₀ ≠ μW.val f₀) ∧
    (∀ u ∈ UF, G.Adj u wStar → p.rank wStar fStar < p.rank wStar u) ∧
    (∀ u ∈ UW, G.Adj fStar u → p.rank fStar wStar < p.rank fStar u) ∧
    ∀ f ∈ FM.erase fStar, (guardGSGen hc p FM WM UF UW fStar wStar).val f ≠ f)

/-- Computable test for `HasGeneralizedFragment` (proved sound; completeness and runtime bounds are not in Lean). -/
def hasGeneralizedFragmentBool {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) : Bool :=
  hasStrictFragmentGenBool hc p || hasGuardedFragmentBool hc p

end GenAlgo

section Ex43AlgoCheck

theorem ex43_strict_algo_false : hasStrictFragmentGenBool G43_bipartite p43 = false := by
  decide

theorem ex43_guarded_algo_true : hasGuardedFragmentBool G43_bipartite p43 = true := by
  decide

theorem ex43_gen_algo_true : hasGeneralizedFragmentBool G43_bipartite p43 = true := by
  decide

end Ex43AlgoCheck

end Roommates.Convergence.FragmentGen
