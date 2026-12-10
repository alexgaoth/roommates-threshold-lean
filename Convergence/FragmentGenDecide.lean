import Convergence.FragmentGenTest
import Convergence.FragmentGenConv

/-!
# Decidability of universal 1-blocking reachability on 2-colored graphs

## What is known
- `Convergence.FragmentGenTest` (`hasGeneralizedFragment_iff_algo`): on a finite 2-colored graph
  with a strict profile, `HasGeneralizedFragment G c p` holds iff
  `hasGeneralizedFragmentBool hc p = true`.
- `Convergence.FragmentGenConv` (`all_stable_reached_iff_not_hasGeneralizedFragment`): on a finite
  2-colored graph with a strict profile, every acceptable unstable matching reaches every
  `1`-stable matching by `1`-blocking steps iff `¬ HasGeneralizedFragment G c p`.
- `Convergence.FragmentGenEx` (`G43`, `c43`, `p43`, `G43_bipartite`) and
  `Convergence.FragmentGenAlgo` (`ex43_gen_algo_true`): concrete 4-by-3 bipartite profile where
  `hasGeneralizedFragmentBool G43_bipartite p43 = true`.

## What is in Lean
- `all_stable_reached_iff_algo_false`: universal `1`-blocking reachability from acceptable
  unstable matchings to `1`-stable matchings holds iff `hasGeneralizedFragmentBool hc p = false`.
- `decidableAllStableReached`: computable `Decidable` decision procedure for universal `1`-blocking
  reachability on a finite 2-colored graph, derived from `hasGeneralizedFragmentBool`.
- `ex43_not_all_stable_reached`: kernel `decide` proof that universal `1`-blocking reachability
  fails on the 4-by-3 instance `p43` of `Convergence.FragmentGenEx`.

## What is not in Lean
- Running-time bounds for evaluating `hasGeneralizedFragmentBool` and explicit path-length bounds
  for `KReachable` are not proved in Lean.

## Limits
- Finite 2-colored simple graphs with strict acceptable preference lists (`GraphProfile G`, no
  ties) and `k = 1` blocking steps. Non-bipartite graphs, ties, and `k ≥ 2` are outside scope.
-/

namespace Roommates.Convergence.FragmentGenDecide

open Roommates
open Roommates.Convergence
open Roommates.Convergence.FragmentGen
open Roommates.Convergence.FragmentGenTest
open Roommates.Convergence.FragmentGenConv

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Universal `1`-blocking reachability from acceptable unstable matchings to `1`-stable matchings
holds on a finite 2-colored graph iff the computable Boolean test `hasGeneralizedFragmentBool`
returns `false`. -/
theorem all_stable_reached_iff_algo_false
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      hasGeneralizedFragmentBool hc p = false := by
  rw [all_stable_reached_iff_not_hasGeneralizedFragment hc p,
    hasGeneralizedFragment_iff_algo hc p, Bool.not_eq_true]

/-- Computable `Decidable` instance for universal `1`-blocking reachability on a finite 2-colored
graph, backed by `hasGeneralizedFragmentBool`. -/
def decidableAllStableReached
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    Decidable (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) :=
  decidable_of_iff (hasGeneralizedFragmentBool hc p = false)
    (all_stable_reached_iff_algo_false hc p).symm

local instance : Decidable (∀ lam mu : Matching (Fin 7), IsAcceptable G43 lam →
    ¬ IsKStable G43 p43.rank 1 lam → IsKStable G43 p43.rank 1 mu →
    KReachable G43 p43.rank 1 lam mu) :=
  decidableAllStableReached G43_bipartite p43

/-- On the 4-by-3 example `p43` of `FragmentGenEx`, universal `1`-blocking reachability fails,
certified by kernel `decide` through `decidableAllStableReached`. -/
theorem ex43_not_all_stable_reached :
    ¬ (∀ lam mu : Matching (Fin 7), IsAcceptable G43 lam →
      ¬ IsKStable G43 p43.rank 1 lam → IsKStable G43 p43.rank 1 mu →
      KReachable G43 p43.rank 1 lam mu) := by
  decide

end Roommates.Convergence.FragmentGenDecide
