import RoommatesEven.FullStar

/-!
# Lemma E2
-/

namespace Roommates.Even

variable {m : ℕ}

/-- **Lemma E2.** If the profile has no `m`-stable perfect matching, then for each maximal
matching `ν` of `G` the set of agents that `ν` does not cover has structure F+. -/
theorem lemma_E2 (hm : 1 ≤ m) {p : CompleteProfile (2 * m + 2)} (hbad : Bad p)
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (hν : Maximal p ν) :
    ∃ v, v ∈ uncov ν ∧ FPlus p v ((uncov ν).erase v) := by
  rcases pairing_dichotomy (uncov ν) hν.1.even_uncov (l p) (fun i _ => l_ne p i) with
    ⟨P, hP, hfree⟩ | ⟨v, hv, hstar⟩ | ⟨v, hv, u0, hu0, hne, h1, h2, h3⟩ |
    ⟨a, b, c, d, hW, hab, hac, had, hbc, hbd, hcd, h1, h2, h3⟩
  · -- a pairing with no forbidden pair
    exact (hbad (stable_of_free hν hP hfree)).elim
  · -- full star at `v`
    exact ⟨v, hv, fplus_of_full_star hm hbad hν hv hstar⟩
  · -- near star
    exact (hbad (stable_of_near_star hm hν hv hu0 hne h1 h2 h3)).elim
  · -- 4 agents with a directed triangle
    exact (hbad (stable_of_triangle hm hν hW hab hac had hbc hbd hcd h1 h2 h3)).elim

end Roommates.Even
