import Convergence.Defs
import Convergence.SingleInstance
import Mathlib.Data.Finset.Card

/-!
# Exponential Convergence Length for Single-Instance Strongly Convergent Dynamics

We construct an explicit family of strongly convergent (`ActiveJumpAcyclic`) instances
admitting a `k`-dynamics from `emptyMatching` with `2 ^ (m + 2) - 3` moves (a lower bound on
the longest `k`-dynamics, matching the exponential behavior of `dynW` in `SingleInstance.lean`):

1. **Bipartite max-degree-4 ladder (`k = 1`)**: For every `m : ℕ`, `ladderGraph m` is a
   bipartite graph on `2 * m + 2` vertices (maximum degree `≤ 4` is proved separately in
   `ladderGraph_degree_le_four`) with globally ranked strict preferences (`profileOfPrio`),
   hence `ActiveJumpAcyclic` and `StrongConverges` hold, yet `exists_exp_dynamics_bipartite_ladder`
   exhibits a `1`-dynamics starting from `emptyMatching` with `2 ^ (m + 2) - 3` moves (a lower
   bound on the longest dynamics; for `m ≥ 1` the final matching is not `1`-stable).
2. **Leaf-padding functor (`k ≥ 1`)**: For every `k ≥ 1`, padding every vertex of `ladderGraph m`
   with `(k - 1)` degree-1 leaves per original neighbor produces a bipartite graph on
   `N ≤ (2 * m + 2) * (1 + 4 * (k - 1))` vertices (`card_padVert_le`) that is strongly
   `k`-convergent (`ActiveJumpAcyclic` and `StrongConverges`), yet `exists_exp_dynamics_for_any_k`
   exhibits a `k`-dynamics starting from `emptyMatching` with `2 ^ (m + 2) - 3` moves (a lower
   bound on the longest dynamics, exponential in `N / k` for every fixed `k ≥ 1`).

## Prior work note
* **`k = 1`, general globally-ranked instances (KNOWN)**: Fabien Mathieu (SSS 2007, LNCS 4838,
  pp. 372–382, `hal-00668356`, Theorem 4; also HDR thesis 2009, `tel-00667414`, Ch. 4) proved an
  `Ω(μ^N)` lower bound (`μ ≈ 1.6826 > √2`) on the worst-case `1`-dynamics from `emptyMatching`
  on globally-ranked `K_{2n}` (cited in Ackermann et al., EC 2008 / *SIAM J. Comput.* 2011, §5).
* **`k = 1`, bipartite max-degree-4 globally-ranked instances (SHORT COROLLARY)**: Martin Hoefer
  (ICALP 2011 / *Inf. Comput.* 222:20–35, 2013, Theorem 2, Fig. 2) constructed a bipartite,
  max-degree-4, strictly globally-ranked chain on `3b + 2` vertices with a `2^Ω(b)` sequence of
  blocking moves from `emptyMatching` (base `2^(1/3) ≈ 1.2599`), already noted in non-local form
  by Xavier Zeitoun (PhD thesis, Univ. Paris-Sud, 2013, `tel-00870614`, §5.2, p. 62).
* **Contribution of this file**: `2m + 2` vertices in place of `3b + 2` for the bipartite
  max-degree-4 case (raising that subclass's base from `2^(1/3)` to `√2`), the Lean 4
  formalization, and the extension to every fixed `k ≥ 2` via elementary leaf padding
  (no earlier result found for `k ≥ 2`).
-/

namespace Roommates.Convergence.ExponentialLength

open SimpleGraph
open Roommates.Convergence
open Roommates.Convergence.SingleInstance

/-! ### 1. Generic global-edge-priority profile constructor -/

section GlobalPrio

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Rank derived from a global edge priority `prio` (strictly larger `prio` = strictly better,
i.e. smaller rank number). -/
def rankOfPrio (G : SimpleGraph α) [DecidableRel G.Adj] (prio : α → α → ℕ) (a b : α) : ℕ :=
  if G.Adj a b then
    1 + ((G.neighborFinset a).filter (fun c => prio a b < prio a c)).card
  else
    G.degree a + 1

omit [DecidableEq α] in
private theorem rankOfPrio_lt_of_prio_lt {G : SimpleGraph α} [DecidableRel G.Adj]
    {prio : α → α → ℕ}
    {a b c : α} (hab : G.Adj a b) (hac : G.Adj a c) (hlt : prio a b < prio a c) :
    rankOfPrio G prio a c < rankOfPrio G prio a b := by
  simp only [rankOfPrio, if_pos hab, if_pos hac]
  have hsub : (G.neighborFinset a).filter (fun d => prio a c < prio a d) ⊂
      (G.neighborFinset a).filter (fun d => prio a b < prio a d) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro d hd
      simp only [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, lt_trans hlt hd.2⟩
    · intro heq
      have hmem : c ∈ (G.neighborFinset a).filter (fun d => prio a b < prio a d) := by
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hac, hlt⟩
      rw [← heq] at hmem
      simp only [Finset.mem_filter] at hmem
      exact lt_irrefl _ hmem.2
  have hcard := Finset.card_lt_card hsub
  omega

/-- Any edge priority `prio` injective on neighbors of each vertex defines a valid
`GraphProfile G`. -/
def profileOfPrio (G : SimpleGraph α) [DecidableRel G.Adj] (prio : α → α → ℕ)
    (hinj : ∀ a b c, G.Adj a b → G.Adj a c → prio a b = prio a c → b = c) :
    GraphProfile G where
  rank := rankOfPrio G prio
  rank_pos a b _ := by
    unfold rankOfPrio
    split_ifs
    omega
  rank_le a b hab := by
    simp only [rankOfPrio, if_pos hab]
    have hss : (G.neighborFinset a).filter (fun c => prio a b < prio a c) ⊂
        G.neighborFinset a := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hb : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b).mpr hab
      rw [← heq] at hb
      simp only [Finset.mem_filter] at hb
      exact lt_irrefl _ hb.2
    have hlt := Finset.card_lt_card hss
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hlt
    omega
  rank_inj a b c hab hac hreq := by
    by_contra hne
    have hpe : prio a b ≠ prio a c := fun h => hne (hinj a b c hab hac h)
    rcases lt_or_gt_of_ne hpe with hlt | hgt
    · have := rankOfPrio_lt_of_prio_lt hab hac hlt; omega
    · have := rankOfPrio_lt_of_prio_lt hac hab hgt; omega
  rank_self a := by
    simp [rankOfPrio]

theorem rankOfPrio_le_degree {G : SimpleGraph α} [DecidableRel G.Adj]
    {prio : α → α → ℕ}
    (hinj : ∀ a b c, G.Adj a b → G.Adj a c → prio a b = prio a c → b = c)
    {a b : α} (hab : G.Adj a b) :
    (profileOfPrio G prio hinj).rank a b + 1 ≤ (profileOfPrio G prio hinj).rank a a := by
  have h1 := (profileOfPrio G prio hinj).rank_le a b hab
  have h2 := (profileOfPrio G prio hinj).rank_self a
  omega

/-- If `prio` is symmetric and injective on incident edges, then `profileOfPrio G prio` has
an acyclic active-jump graph at `k = 1` (hence `StrongConverges G p.rank 1`). -/
theorem activeJumpAcyclic_of_prio (G : SimpleGraph α) [DecidableRel G.Adj]
    (prio : α → α → ℕ)
    (hsym : ∀ a b, prio a b = prio b a)
    (hinj : ∀ a b c, G.Adj a b → G.Adj a c → prio a b = prio a c → b = c) :
    ActiveJumpAcyclic G (profileOfPrio G prio hinj).rank (fun _ => 1) := by
  let p := profileOfPrio G prio hinj
  let ePrio : Sym2 α → ℕ := Sym2.lift ⟨prio, hsym⟩
  have hinc : ∀ e₁ e₂, activeJumpRel G p.rank (fun _ => 1) e₁ e₂ → ePrio e₁ < ePrio e₂ := by
    rintro e₁ e₂ ⟨hact1, hact2, x, y₁, y₂, rfl, rfl, hjump⟩
    have hadj1 : G.Adj x y₁ := (isActiveEdge_symm hact1).1
    have hadj2 : G.Adj x y₂ := (isActiveEdge_symm hact2).1
    change prio x y₁ < prio x y₂
    by_contra hge
    have hle : prio x y₂ ≤ prio x y₁ := Nat.le_of_not_lt hge
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := rankOfPrio_lt_of_prio_lt hadj2 hadj1 hlt
      change rankOfPrio G prio x y₂ + 1 ≤ rankOfPrio G prio x y₁ at hjump
      omega
    · have hy : y₂ = y₁ := hinj x y₂ y₁ hadj2 hadj1 heq
      subst hy
      change p.rank x y₂ + 1 ≤ p.rank x y₂ at hjump
      omega
  intro m hm c hc
  have hchain : ∀ t : ℕ, ePrio (c ⟨0, hm⟩) + t ≤ ePrio (c ⟨t % m, Nat.mod_lt _ hm⟩) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := hinc _ _ (hc ⟨t % m, Nat.mod_lt _ hm⟩)
      have hmod : (t % m + 1) % m = (t + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hfin : (⟨(t % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨(t + 1) % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
      rw [hfin] at hstep
      omega
  have hfull := hchain m
  simp only [Nat.mod_self] at hfull
  omega

theorem strongConverges_of_prio (G : SimpleGraph α) [DecidableRel G.Adj]
    (prio : α → α → ℕ)
    (hsym : ∀ a b, prio a b = prio b a)
    (hinj : ∀ a b c, G.Adj a b → G.Adj a c → prio a b = prio a c → b = c) :
    StrongConverges G (profileOfPrio G prio hinj).rank 1 := by
  rw [strongConverges_iff_activeJumpAcyclic _ (by omega)]
  exact activeJumpAcyclic_of_prio G prio hsym hinj

end GlobalPrio

/-! ### 2. The Bipartite Max-Degree-4 Ladder `ladderGraph m` -/

/-- The left endpoint of the active edge after level `i`: `x_0 = 0`, `x_i = 2*i - 1` for `i ≥ 1`. -/
def activeX : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * i + 1

/-- The right endpoint of the active edge after level `i`: `y_i = 2*i + 1`. -/
def activeY (i : ℕ) : ℕ := 2 * i + 1

/-- Raw symmetric edge priority on `ℕ × ℕ` for the infinite bipartite ladder (`0` = non-edge;
positive values = distinct priorities, larger = strictly better).
* Level 0: `(0, 1)` gets priority `1`.
* Level `i ≥ 1`:
  - `(activeX (i - 1), 2 * i)` gets priority `3 * i - 1`
  - `(2 * i, 2 * i + 1)` gets priority `3 * i`
  - `(2 * i + 1, 2 * i - 1)` gets priority `3 * i + 1` -/
def rawLadderPrio (a b : ℕ) : ℕ :=
  let lo := min a b
  let hi := max a b
  if lo = 0 ∧ hi = 1 then 1
  else if hi % 2 = 0 ∧ hi ≥ 2 ∧ lo = activeX (hi / 2 - 1) then 3 * (hi / 2) - 1
  else if hi % 2 = 1 ∧ hi ≥ 3 ∧ lo = hi - 1 then 3 * (hi / 2)
  else if hi % 2 = 1 ∧ hi ≥ 3 ∧ lo = hi - 2 then 3 * (hi / 2) + 1
  else 0

theorem rawLadderPrio_symm (a b : ℕ) : rawLadderPrio a b = rawLadderPrio b a := by
  simp only [rawLadderPrio, min_comm, max_comm]

theorem rawLadderPrio_self (a : ℕ) : rawLadderPrio a a = 0 := by
  unfold rawLadderPrio
  simp only [min_self, max_self]
  split_ifs with h1 h2 h3 h4
  · omega
  · rcases h2 with ⟨heven, hge, hlo⟩
    cases hk : a / 2 - 1 with
    | zero => simp [activeX, hk] at hlo; omega
    | succ r => simp [activeX, hk] at hlo; omega
  · omega
  · omega
  · rfl

/-- The bipartite ladder graph on `Fin (2 * m + 2)`: two vertices are adjacent iff `rawLadderPrio > 0`. -/
def ladderGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 2)) where
  Adj u v := 0 < rawLadderPrio u.val v.val
  symm u v h := by dsimp only at h ⊢; rwa [rawLadderPrio_symm]
  loopless u h := by dsimp only at h; rw [rawLadderPrio_self] at h; omega

instance (m : ℕ) : DecidableRel (ladderGraph m).Adj :=
  fun u v => inferInstanceAs (Decidable (0 < rawLadderPrio u.val v.val))

/-- Proper 2-coloring of `ladderGraph m`: `ladderGraph m` is bipartite for every `m`. -/
def ladderColor (a : ℕ) : Bool := ((a / 2 + a % 2) % 2 == 1)

theorem ladderGraph_bipartite (m : ℕ) :
    ∀ u v : Fin (2 * m + 2), (ladderGraph m).Adj u v →
      ladderColor u.val ≠ ladderColor v.val := by
  intro u v hadj
  change 0 < rawLadderPrio u.val v.val at hadj
  suffices h : ∀ a b : ℕ, a ≤ b → 0 < rawLadderPrio a b → ladderColor a ≠ ladderColor b by
    rcases le_total u.val v.val with hle | hle
    · exact h u.val v.val hle hadj
    · rw [rawLadderPrio_symm] at hadj
      exact (h v.val u.val hle hadj).symm
  intro a b hab hp
  dsimp only [rawLadderPrio] at hp
  rw [min_eq_left hab, max_eq_right hab] at hp
  unfold ladderColor
  split_ifs at hp with h1 h2 h3 h4
  · rcases h1 with ⟨rfl, rfl⟩; decide
  · rcases h2 with ⟨heven, hge, hlo⟩
    cases hk : b / 2 - 1 with
    | zero =>
      simp only [activeX, hk] at hlo
      have : b = 2 := by omega
      subst hlo this; decide
    | succ r =>
      simp only [activeX, hk] at hlo
      have hb : b = 2 * (r + 2) := by omega
      have ha : a = 2 * r + 1 := hlo
      rw [ha, hb]; simp; omega
  · rcases h3 with ⟨hodd, hge, hlo⟩
    have hb : b = 2 * (b / 2) + 1 := by omega
    have ha : a = 2 * (b / 2) := by omega
    rw [ha, hb]; simp; omega
  · rcases h4 with ⟨hodd, hge, hlo⟩
    have hb : b = 2 * (b / 2) + 1 := by omega
    have ha : a = 2 * (b / 2 - 1) + 1 := by omega
    rw [ha, hb]; simp; omega
  · omega

/-- Uniqueness of edges by priority: if `0 < rawLadderPrio a b = rawLadderPrio a c`, then `b = c`. -/
theorem rawLadderPrio_inj_right {a b c : ℕ}
    (hb : 0 < rawLadderPrio a b) (heq : rawLadderPrio a b = rawLadderPrio a c) :
    b = c := by
  -- Stronger: `rawLadderPrio` uniquely determines the unordered pair `{min, max}`!
  have hpair : ∀ x y : ℕ, x ≤ y → 0 < rawLadderPrio x y →
      (rawLadderPrio x y = 1 ∧ x = 0 ∧ y = 1) ∨
      (∃ i ≥ 1, rawLadderPrio x y = 3 * i - 1 ∧ x = activeX (i - 1) ∧ y = 2 * i) ∨
      (∃ i ≥ 1, rawLadderPrio x y = 3 * i ∧ x = 2 * i ∧ y = 2 * i + 1) ∨
      (∃ i ≥ 1, rawLadderPrio x y = 3 * i + 1 ∧ x = 2 * i - 1 ∧ y = 2 * i + 1) := by
    intro x y hxy hp
    dsimp only [rawLadderPrio] at hp ⊢
    rw [min_eq_left hxy, max_eq_right hxy] at hp ⊢
    split_ifs at hp ⊢ with h1 h2 h3 h4
    · left; exact ⟨rfl, h1.1, h1.2⟩
    · right; left; exact ⟨y / 2, by omega, rfl, h2.2.2, by omega⟩
    · right; right; left; exact ⟨y / 2, by omega, rfl, by omega, by omega⟩
    · right; right; right; exact ⟨y / 2, by omega, rfl, by omega, by omega⟩
    · omega
  have ha1 : rawLadderPrio (min a b) (max a b) = rawLadderPrio a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, rawLadderPrio_symm]
  have ha2 : rawLadderPrio (min a c) (max a c) = rawLadderPrio a c := by
    rcases le_total a c with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, rawLadderPrio_symm]
  have h1 := hpair (min a b) (max a b) min_le_max (by rw [ha1]; exact hb)
  have h2 := hpair (min a c) (max a c) min_le_max (by rw [ha2]; omega)
  have hpeq : rawLadderPrio (min a b) (max a b) = rawLadderPrio (min a c) (max a c) := by omega
  have hminmax : min a b = min a c ∧ max a b = max a c := by
    rcases h1 with ⟨p1, x1, y1⟩ | ⟨i, hi, p1, x1, y1⟩ | ⟨i, hi, p1, x1, y1⟩ | ⟨i, hi, p1, x1, y1⟩ <;>
    rcases h2 with ⟨p2, x2, y2⟩ | ⟨j, hj, p2, x2, y2⟩ | ⟨j, hj, p2, x2, y2⟩ | ⟨j, hj, p2, x2, y2⟩ <;>
    first
    | (constructor <;> omega)
    | (have hij : i = j := by omega
       subst hij; exact ⟨by rw [x1, x2], by rw [y1, y2]⟩)
  omega

/-- Strict preference profile on `ladderGraph m` induced by `rawLadderPrio`. -/
def ladderProfile (m : ℕ) : GraphProfile (ladderGraph m) :=
  profileOfPrio (ladderGraph m) (fun u v => rawLadderPrio u.val v.val) (fun _ _ _ hab _ heq =>
    Fin.ext (rawLadderPrio_inj_right hab heq))

theorem ladderProfile_activeJumpAcyclic (m : ℕ) :
    ActiveJumpAcyclic (ladderGraph m) (ladderProfile m).rank (fun _ => 1) :=
  activeJumpAcyclic_of_prio (ladderGraph m) (fun u v => rawLadderPrio u.val v.val)
    (fun a b => rawLadderPrio_symm a.val b.val)
    (fun _ _ _ hab _ heq => Fin.ext (rawLadderPrio_inj_right hab heq))

theorem ladderProfile_strongConverges (m : ℕ) :
    StrongConverges (ladderGraph m) (ladderProfile m).rank 1 :=
  strongConverges_of_prio (ladderGraph m) (fun u v => rawLadderPrio u.val v.val)
    (fun a b => rawLadderPrio_symm a.val b.val)
    (fun _ _ _ hab _ heq => Fin.ext (rawLadderPrio_inj_right hab heq))


/-! ### 3. Exponential-length `1`-dynamics on `ladderGraph m` -/

/-- Dynamics length recurrence: `L 0 = 1`, `L (j + 1) = 2 * L j + 3`, i.e., `2 ^ (j + 2) - 3`. -/
def expLen : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * expLen j + 3

theorem expLen_eq (j : ℕ) : expLen j = 2 ^ (j + 2) - 3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [expLen, ih]
    have hge : 4 ≤ 2 ^ (j + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ, mul_comm]
    omega

/-- Concatenate two finite `k`-dynamics that agree at the join matching. -/
theorem dynamics_append {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k h₁ h₂ : ℕ}
    {σ₁ : Fin (h₁ + 1) → Matching α} {σ₂ : Fin (h₂ + 1) → Matching α}
    (hd₁ : IsKDynamics G rank k σ₁) (hd₂ : IsKDynamics G rank k σ₂)
    (hjoin : σ₁ ⟨h₁, Nat.lt_succ_self h₁⟩ = σ₂ 0) :
    ∃ σ : Fin (h₁ + h₂ + 1) → Matching α,
      IsKDynamics G rank k σ ∧
      σ 0 = σ₁ 0 ∧
      σ ⟨h₁ + h₂, Nat.lt_succ_self _⟩ = σ₂ ⟨h₂, Nat.lt_succ_self h₂⟩ := by
  let σ : Fin (h₁ + h₂ + 1) → Matching α := fun t =>
    if ht : t.val ≤ h₁ then σ₁ ⟨t.val, by omega⟩
    else σ₂ ⟨t.val - h₁, by omega⟩
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [σ, hd₁.1]
  · intro t
    have hcs : (t.castSucc : Fin (h₁ + h₂ + 1)).val = t.val := rfl
    have hsc : (t.succ : Fin (h₁ + h₂ + 1)).val = t.val + 1 := rfl
    by_cases ht1 : t.val < h₁
    · have h1 : (t.castSucc : Fin (h₁ + h₂ + 1)).val ≤ h₁ := by omega
      have h2 : (t.succ : Fin (h₁ + h₂ + 1)).val ≤ h₁ := by omega
      dsimp only [σ]
      rw [dif_pos h1, dif_pos h2]
      exact hd₁.2 ⟨t.val, ht1⟩
    · by_cases ht2 : t.val = h₁
      · have h1 : (t.castSucc : Fin (h₁ + h₂ + 1)).val ≤ h₁ := by omega
        have h2 : ¬ (t.succ : Fin (h₁ + h₂ + 1)).val ≤ h₁ := by omega
        dsimp only [σ]
        rw [dif_pos h1, dif_neg h2]
        have hL : (⟨(t.castSucc : Fin (h₁ + h₂ + 1)).val, by omega⟩ : Fin (h₁ + 1)) =
            ⟨h₁, Nat.lt_succ_self h₁⟩ := Fin.ext (by simp [ht2])
        have hR : (⟨(t.succ : Fin (h₁ + h₂ + 1)).val - h₁, by omega⟩ : Fin (h₂ + 1)) =
            (⟨0, by omega⟩ : Fin h₂).succ := Fin.ext (by simp [Fin.succ, ht2])
        rw [hL, hjoin, hR]
        exact hd₂.2 ⟨0, by omega⟩
      · have h1 : ¬ (t.castSucc : Fin (h₁ + h₂ + 1)).val ≤ h₁ := by omega
        have h2 : ¬ (t.succ : Fin (h₁ + h₂ + 1)).val ≤ h₁ := by omega
        dsimp only [σ]
        rw [dif_neg h1, dif_neg h2]
        have hL : (⟨(t.castSucc : Fin (h₁ + h₂ + 1)).val - h₁, by omega⟩ : Fin (h₂ + 1)) =
            (⟨t.val - h₁, by omega⟩ : Fin h₂).castSucc := Fin.ext (by simp)
        have hR : (⟨(t.succ : Fin (h₁ + h₂ + 1)).val - h₁, by omega⟩ : Fin (h₂ + 1)) =
            (⟨t.val - h₁, by omega⟩ : Fin h₂).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [hL, hR]
        exact hd₂.2 ⟨t.val - h₁, by omega⟩
  · simp [σ]
  · by_cases hh₂ : h₂ = 0
    · subst hh₂; simp [σ, hjoin]
    · have hnot : ¬ (h₁ + h₂ ≤ h₁) := by omega
      dsimp only [σ]
      rw [dif_neg hnot]
      congr 1; apply Fin.ext; simp

/-- A single `k`-blocking step gives a length-1 dynamics. -/
theorem dynamics_single {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ μ' : Matching α}
    (hstep : KBlockingStep G rank k μ μ') :
    ∃ σ : Fin 2 → Matching α,
      IsKDynamics G rank k σ ∧ σ 0 = μ ∧ σ 1 = μ' := by
  refine ⟨fun t => if t.val = 0 then μ else μ', ⟨hstep.1, ?_⟩, rfl, rfl⟩
  intro t
  have : t.val = 0 := by omega
  simpa [Fin.castSucc, Fin.succ, this] using hstep

/-- Exact priority values of the key ladder edges. -/
private theorem prio_base : rawLadderPrio 0 1 = 1 := by decide

private theorem prio_step1 (j : ℕ) :
    rawLadderPrio (activeX j) (2 * j + 2) = 3 * (j + 1) - 1 := by
  have hle : activeX j ≤ 2 * j + 2 := by cases j with | zero => simp [activeX] | succ r => simp [activeX]; omega
  dsimp only [rawLadderPrio]
  rw [min_eq_left hle, max_eq_right hle]
  have hdiv : (2 * j + 2) / 2 = j + 1 := by omega
  have hmod : (2 * j + 2) % 2 = 0 := by omega
  have hne1 : ¬ (activeX j = 0 ∧ 2 * j + 2 = 1) := by omega
  rw [if_neg hne1, if_pos ⟨hmod, by omega, by rw [hdiv]; simp⟩, hdiv]

private theorem prio_step2 (j : ℕ) :
    rawLadderPrio (2 * j + 2) (2 * j + 3) = 3 * (j + 1) := by
  have hle : 2 * j + 2 ≤ 2 * j + 3 := by omega
  dsimp only [rawLadderPrio]
  rw [min_eq_left hle, max_eq_right hle]
  have hdiv : (2 * j + 3) / 2 = j + 1 := by omega
  have hmod : (2 * j + 3) % 2 = 1 := by omega
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hmod, by omega, by omega⟩, hdiv]

private theorem prio_step3 (j : ℕ) :
    rawLadderPrio (2 * j + 1) (2 * j + 3) = 3 * (j + 1) + 1 := by
  have hle : 2 * j + 1 ≤ 2 * j + 3 := by omega
  dsimp only [rawLadderPrio]
  rw [min_eq_left hle, max_eq_right hle]
  have hdiv : (2 * j + 3) / 2 = j + 1 := by omega
  have hmod : (2 * j + 3) % 2 = 1 := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨hmod, by omega, by omega⟩, hdiv]

private theorem prio_active_le (j : ℕ) :
    rawLadderPrio (activeX j) (activeY j) = 3 * j + 1 := by
  cases j with
  | zero => exact prio_base
  | succ r =>
    simp only [activeX, activeY]
    simpa [Nat.mul_add, Nat.add_assoc] using prio_step3 r

/-- Helper: a `1`-blocking step in `profileOfPrio` when each endpoint is either single or
moves to a strictly higher-priority neighbor. -/
private theorem kBlockingStep_of_prio_gt {m : ℕ} {μ : Matching (Fin (2 * m + 2))}
    (hacc : IsAcceptable (ladderGraph m) μ)
    {u v : Fin (2 * m + 2)} (hadj : (ladderGraph m).Adj u v) (hneq : μ.val u ≠ v)
    (hu : μ.val u = u ∨ rawLadderPrio u.val (μ.val u).val < rawLadderPrio u.val v.val)
    (hv : μ.val v = v ∨ rawLadderPrio v.val (μ.val v).val < rawLadderPrio v.val u.val) :
    KBlockingStep (ladderGraph m) (ladderProfile m).rank 1 μ
      (blockingMove μ ((ladderGraph m).ne_of_adj hadj) hneq) := by
  refine ⟨hacc, u, v, ⟨hadj, hneq, ?_, ?_⟩, rfl⟩
  · rcases hu with hfix | hlt
    · rw [hfix]; exact rankOfPrio_le_degree _ hadj
    · rcases hacc u with hf | hmu_adj
      · rw [hf]; exact rankOfPrio_le_degree _ hadj
      · have := rankOfPrio_lt_of_prio_lt (G := ladderGraph m)
          (prio := fun a b => rawLadderPrio a.val b.val) hmu_adj hadj hlt
        change rankOfPrio (ladderGraph m) (fun a b => rawLadderPrio a.val b.val) u v + 1 ≤
          rankOfPrio (ladderGraph m) (fun a b => rawLadderPrio a.val b.val) u (μ.val u)
        omega
  · rcases hv with hfix | hlt
    · rw [hfix]; exact rankOfPrio_le_degree _ hadj.symm
    · rcases hacc v with hf | hmv_adj
      · rw [hf]; exact rankOfPrio_le_degree _ hadj.symm
      · have := rankOfPrio_lt_of_prio_lt (G := ladderGraph m)
          (prio := fun a b => rawLadderPrio a.val b.val) hmv_adj hadj.symm hlt
        change rankOfPrio (ladderGraph m) (fun a b => rawLadderPrio a.val b.val) v u + 1 ≤
          rankOfPrio (ladderGraph m) (fun a b => rawLadderPrio a.val b.val) v (μ.val v)
        omega

/-- Update a matching `μ` by adding a disjoint edge `(a, b)` where both `a` and `b` are fixed by `μ`. -/
private def addPair {α : Type*} [DecidableEq α] (μ : Matching α) {a b : α} (hab : a ≠ b)
    (ha : μ.val a = a) : Matching α :=
  blockingMove μ hab (by rw [ha]; exact hab)

private theorem addPair_apply_left {α : Type*} [DecidableEq α] (μ : Matching α) {a b : α}
    (hab : a ≠ b) (ha : μ.val a = a) : (addPair μ hab ha).val a = b := by
  simp [addPair, blockingMove, blockingMoveFun]

private theorem addPair_apply_right {α : Type*} [DecidableEq α] (μ : Matching α) {a b : α}
    (hab : a ≠ b) (ha : μ.val a = a) : (addPair μ hab ha).val b = a := by
  simp [addPair, blockingMove, blockingMoveFun, hab.symm]

private theorem addPair_apply_other {α : Type*} [DecidableEq α] (μ : Matching α) {a b x : α}
    (hab : a ≠ b) (ha : μ.val a = a) (hb : μ.val b = b) (hxa : x ≠ a) (hxb : x ≠ b) :
    (addPair μ hab ha).val x = μ.val x := by
  simp [addPair, blockingMove, blockingMoveFun, ha, hb, hxa, hxb]

/-- Core recursive construction: for any `j ≤ m` and any acceptable matching `μ0` on `ladderGraph m`
that fixes all vertices `< 2 * j + 2`, there is a `1`-dynamics of length `expLen j = 2^(j+2) - 3`
from `μ0` to `addPair μ0 (activeX j) (activeY j)`. -/
private theorem ladder_dynamics_ind (m : ℕ) :
    ∀ (j : ℕ), j ≤ m → ∀ (μ0 : Matching (Fin (2 * m + 2))),
      IsAcceptable (ladderGraph m) μ0 →
      (∀ z : Fin (2 * m + 2), z.val < 2 * j + 2 → μ0.val z = z) →
      ∃ (hx : activeX j < 2 * m + 2) (hy : activeY j < 2 * m + 2)
        (hne : (⟨activeX j, hx⟩ : Fin (2 * m + 2)) ≠ ⟨activeY j, hy⟩)
        (hfix : μ0.val ⟨activeX j, hx⟩ = ⟨activeX j, hx⟩)
        (σ : Fin (expLen j + 1) → Matching (Fin (2 * m + 2))),
        IsKDynamics (ladderGraph m) (ladderProfile m).rank 1 σ ∧
        σ 0 = μ0 ∧
        σ ⟨expLen j, Nat.lt_succ_self _⟩ = addPair μ0 hne hfix := by
  intro j
  induction j with
  | zero =>
    intro _ μ0 hacc hfree
    have hx : activeX 0 < 2 * m + 2 := by simp [activeX]
    have hy : activeY 0 < 2 * m + 2 := by simp [activeY]
    let x0 : Fin (2 * m + 2) := ⟨activeX 0, hx⟩
    let y0 : Fin (2 * m + 2) := ⟨activeY 0, hy⟩
    have hne : x0 ≠ y0 := by simp [x0, y0, activeX, activeY]
    have hfx : μ0.val x0 = x0 := hfree x0 (by simp [x0, activeX])
    have hfy : μ0.val y0 = y0 := hfree y0 (by simp [y0, activeY])
    have hadj : (ladderGraph m).Adj x0 y0 := by
      change 0 < rawLadderPrio 0 1; rw [prio_base]; omega
    have hst := kBlockingStep_of_prio_gt hacc hadj (by rw [hfx]; exact hne) (Or.inl hfx) (Or.inl hfy)
    obtain ⟨σ, hd, h0, h1⟩ := dynamics_single hst
    exact ⟨hx, hy, hne, hfx, σ, hd, h0, h1⟩
  | succ j ih =>
    intro hj μ0 hacc hfree
    have hfree_j : ∀ z : Fin (2 * m + 2), z.val < 2 * j + 2 → μ0.val z = z :=
      fun z hz => hfree z (by omega)
    -- Phase 1: run level j from μ0 to μ1 = addPair μ0 xj yj
    obtain ⟨hxj, hyj, hnej, hfixj, σ1, hd1, hσ1_0, hσ1_end⟩ := ih (by omega) μ0 hacc hfree_j
    let xj : Fin (2 * m + 2) := ⟨activeX j, hxj⟩
    let yj : Fin (2 * m + 2) := ⟨activeY j, hyj⟩
    let u : Fin (2 * m + 2) := ⟨2 * j + 2, by omega⟩
    let v : Fin (2 * m + 2) := ⟨2 * j + 3, by omega⟩
    have hxj_lt : xj.val < 2 * j + 2 := by cases j with | zero => simp [xj, activeX] | succ r => simp [xj, activeX]; omega
    have hyj_lt : yj.val < 2 * j + 2 := by simp [yj, activeY]
    have hfyj : μ0.val yj = yj := hfree yj (by omega)
    have hfu : μ0.val u = u := hfree u (by simp [u])
    have hfv : μ0.val v = v := hfree v (by dsimp [v]; omega)
    have hxu_ne : xj ≠ u := fun h => by have := congrArg Fin.val h; simp [u] at this; omega
    have hyu_ne : yj ≠ u := fun h => by have := congrArg Fin.val h; simp [yj, activeY, u] at this
    have hxv_ne : xj ≠ v := fun h => by have := congrArg Fin.val h; simp [v] at this; omega
    have hyv_ne : yj ≠ v := fun h => by have := congrArg Fin.val h; simp [yj, activeY, v] at this
    have huv_ne : u ≠ v := fun h => by have := congrArg Fin.val h; simp [u, v] at this
    -- Step A: from μ1, move (xj, u) -> μ2 = addPair μ0 xj u
    let μ1 := addPair μ0 hnej hfixj
    have hacc1 : IsAcceptable (ladderGraph m) μ1 := by
      have hadj_xy : (ladderGraph m).Adj xj yj := by
        change 0 < rawLadderPrio (activeX j) (activeY j); rw [prio_active_le]; omega
      exact blockingMove_isAcceptable hacc hadj_xy _
    have hμ1_xj : μ1.val xj = yj := addPair_apply_left μ0 hnej hfixj
    have hμ1_u : μ1.val u = u := by
      rw [addPair_apply_other μ0 hnej hfixj hfyj hxu_ne.symm hyu_ne.symm, hfu]
    have hadjA : (ladderGraph m).Adj xj u := by
      change 0 < rawLadderPrio (activeX j) (2 * j + 2); rw [prio_step1]; omega
    have hstepA := kBlockingStep_of_prio_gt hacc1 hadjA (by rw [hμ1_xj]; exact hyu_ne)
      (Or.inr (by rw [hμ1_xj]; change rawLadderPrio (activeX j) (activeY j) < rawLadderPrio (activeX j) (2 * j + 2)
                  rw [prio_active_le, prio_step1]; omega))
      (Or.inl hμ1_u)
    let μ2 := addPair μ0 hxu_ne hfixj
    have hμ2_eq : blockingMove μ1 ((ladderGraph m).ne_of_adj hadjA) (by rw [hμ1_xj]; exact hyu_ne) = μ2 := by
      apply Subtype.ext; apply Equiv.ext; intro z
      change blockingMoveFun μ1 xj u z = (addPair μ0 hxu_ne hfixj).val z
      unfold blockingMoveFun
      by_cases hzx : z = xj
      · subst hzx; rw [if_pos rfl, addPair_apply_left]
      · by_cases hzu : z = u
        · subst hzu; rw [if_neg hzx, if_pos rfl, addPair_apply_right]
        · rw [if_neg hzx, if_neg hzu, hμ1_xj, hμ1_u]
          by_cases hzy : z = yj
          · subst hzy
            rw [if_pos (Or.inl rfl), addPair_apply_other μ0 hxu_ne hfixj hfu hnej.symm hyu_ne, hfyj]
          · rw [if_neg (by rintro (rfl | rfl); exact hzy rfl; exact hzu rfl),
                addPair_apply_other μ0 hnej hfixj hfyj hzx hzy,
                addPair_apply_other μ0 hxu_ne hfixj hfu hzx hzu]
    rw [hμ2_eq] at hstepA
    -- Step B: from μ2, move (u, v) -> μ3 = addPair μ0 u v
    have hacc2 : IsAcceptable (ladderGraph m) μ2 := hstepA.isAcceptable_right
    have hμ2_u : μ2.val u = xj := addPair_apply_right μ0 hxu_ne hfixj
    have hμ2_v : μ2.val v = v := by
      rw [addPair_apply_other μ0 hxu_ne hfixj hfu hxv_ne.symm huv_ne.symm, hfv]
    have hadjB : (ladderGraph m).Adj u v := by
      change 0 < rawLadderPrio (2 * j + 2) (2 * j + 3); rw [prio_step2]; omega
    have hstepB := kBlockingStep_of_prio_gt hacc2 hadjB (by rw [hμ2_u]; exact hxv_ne)
      (Or.inr (by rw [hμ2_u]
                  change rawLadderPrio (2 * j + 2) (activeX j) < rawLadderPrio (2 * j + 2) (2 * j + 3)
                  rw [rawLadderPrio_symm (2 * j + 2) (activeX j), prio_step1, prio_step2]; omega))
      (Or.inl hμ2_v)
    let μ3 := addPair μ0 huv_ne hfu
    have hμ3_eq : blockingMove μ2 ((ladderGraph m).ne_of_adj hadjB) (by rw [hμ2_u]; exact hxv_ne) = μ3 := by
      apply Subtype.ext; apply Equiv.ext; intro z
      change blockingMoveFun μ2 u v z = (addPair μ0 huv_ne hfu).val z
      unfold blockingMoveFun
      by_cases hzu : z = u
      · subst hzu; rw [if_pos rfl, addPair_apply_left]
      · by_cases hzv : z = v
        · subst hzv; rw [if_neg hzu, if_pos rfl, addPair_apply_right]
        · rw [if_neg hzu, if_neg hzv, hμ2_u, hμ2_v]
          by_cases hzx : z = xj
          · subst hzx
            rw [if_pos (Or.inl rfl), addPair_apply_other μ0 huv_ne hfu hfv hxu_ne hxv_ne, hfixj]
          · rw [if_neg (by rintro (rfl | rfl); exact hzx rfl; exact hzv rfl),
                addPair_apply_other μ0 hxu_ne hfixj hfu hzx hzu,
                addPair_apply_other μ0 huv_ne hfu hfv hzu hzv]
    rw [hμ3_eq] at hstepB
    -- Phase 2: run level j from μ3 (which fixes all z < 2*j + 2!) to μ4 = addPair μ3 xj yj
    have hacc3 : IsAcceptable (ladderGraph m) μ3 := hstepB.isAcceptable_right
    have hfree3 : ∀ z : Fin (2 * m + 2), z.val < 2 * j + 2 → μ3.val z = z := fun z hz => by
      have hzu : z ≠ u := fun h => by subst h; simp [u] at hz
      have hzv : z ≠ v := fun h => by subst h; simp [v] at hz
      rw [addPair_apply_other μ0 huv_ne hfu hfv hzu hzv, hfree z (by omega)]
    obtain ⟨_, _, _, hfix3, σ2, hd2, hσ2_0, hσ2_end⟩ := ih (by omega) μ3 hacc3 hfree3
    -- Step C: from μ4, move (yj, v) -> μ5 = addPair μ0 yj v
    let μ4 := addPair μ3 hnej hfix3
    have hacc4 : IsAcceptable (ladderGraph m) μ4 := by
      have hadj_xy : (ladderGraph m).Adj xj yj := by
        change 0 < rawLadderPrio (activeX j) (activeY j); rw [prio_active_le]; omega
      exact blockingMove_isAcceptable hacc3 hadj_xy _
    have hμ3_yj : μ3.val yj = yj := hfree3 yj hyj_lt
    have hμ4_yj : μ4.val yj = xj := addPair_apply_right μ3 hnej hfix3
    have hμ4_v : μ4.val v = u := by
      rw [addPair_apply_other μ3 hnej hfix3 hμ3_yj hxv_ne.symm hyv_ne.symm,
          addPair_apply_right μ0 huv_ne hfu]
    have hadjC : (ladderGraph m).Adj yj v := by
      change 0 < rawLadderPrio (2 * j + 1) (2 * j + 3); rw [prio_step3]; omega
    have hstepC := kBlockingStep_of_prio_gt hacc4 hadjC (by rw [hμ4_yj]; exact hxv_ne)
      (Or.inr (by rw [hμ4_yj]
                  change rawLadderPrio (activeY j) (activeX j) < rawLadderPrio (activeY j) (2 * j + 3)
                  rw [rawLadderPrio_symm, prio_active_le]
                  change 3 * j + 1 < rawLadderPrio (2 * j + 1) (2 * j + 3)
                  rw [prio_step3]; omega))
      (Or.inr (by rw [hμ4_v]
                  change rawLadderPrio (2 * j + 3) (2 * j + 2) < rawLadderPrio (2 * j + 3) (2 * j + 1)
                  rw [rawLadderPrio_symm (2 * j + 3) (2 * j + 2), rawLadderPrio_symm (2 * j + 3) (2 * j + 1),
                      prio_step2, prio_step3]; omega))
    have hx_next : activeX (j + 1) < 2 * m + 2 := by simp [activeX]; omega
    have hy_next : activeY (j + 1) < 2 * m + 2 := by simp [activeY]; omega
    have hne_next : (⟨activeX (j + 1), hx_next⟩ : Fin (2 * m + 2)) ≠ ⟨activeY (j + 1), hy_next⟩ :=
      hyv_ne
    have hfix_next : μ0.val ⟨activeX (j + 1), hx_next⟩ = ⟨activeX (j + 1), hx_next⟩ := hfyj
    let μ5 := addPair μ0 hne_next hfix_next
    have hμ5_eq : blockingMove μ4 ((ladderGraph m).ne_of_adj hadjC) (by rw [hμ4_yj]; exact hxv_ne) = μ5 := by
      apply Subtype.ext; apply Equiv.ext; intro z
      change blockingMoveFun μ4 yj v z = (addPair μ0 hne_next hfix_next).val z
      have hyj_eq : (⟨activeX (j + 1), hx_next⟩ : Fin (2 * m + 2)) = yj := Fin.ext rfl
      have hv_eq : (⟨activeY (j + 1), hy_next⟩ : Fin (2 * m + 2)) = v := Fin.ext rfl
      unfold blockingMoveFun
      by_cases hzy : z = yj
      · subst hzy; rw [if_pos rfl]; simpa [hyj_eq, hv_eq] using (addPair_apply_left μ0 hne_next hfix_next).symm
      · by_cases hzv : z = v
        · subst hzv; rw [if_neg hzy, if_pos rfl]
          simpa [hyj_eq, hv_eq] using (addPair_apply_right μ0 hne_next hfix_next).symm
        · rw [if_neg hzy, if_neg hzv, hμ4_yj, hμ4_v]
          by_cases hzx : z = xj
          · subst hzx
            rw [if_pos (Or.inl rfl)]
            have h1 := addPair_apply_other μ0 hne_next hfix_next hfv (by rw [hyj_eq]; exact hnej) (by rw [hv_eq]; exact hxv_ne)
            rw [h1, hfixj]
          · by_cases hzu : z = u
            · subst hzu
              rw [if_pos (Or.inr rfl)]
              have h1 := addPair_apply_other μ0 hne_next hfix_next hfv (by simpa [hyj_eq] using hyu_ne.symm) (by simpa [hv_eq] using huv_ne)
              rw [h1, hfu]
            · rw [if_neg (by rintro (rfl | rfl); exact hzx rfl; exact hzu rfl),
                  addPair_apply_other μ3 hnej hfix3 hμ3_yj hzx hzy,
                  addPair_apply_other μ0 huv_ne hfu hfv hzu hzv]
              have h1 := addPair_apply_other μ0 hne_next hfix_next hfv (by simpa [hyj_eq] using hzy) (by simpa [hv_eq] using hzv)
              exact h1.symm
    rw [hμ5_eq] at hstepC
    -- Stitch σ1 ++ [stepA] ++ [stepB] ++ σ2 ++ [stepC] of total length 2 * expLen j + 3 = expLen (j + 1)!
    obtain ⟨σA, hdA, hσA_0, hσA_1⟩ := dynamics_single hstepA
    obtain ⟨σB, hdB, hσB_0, hσB_1⟩ := dynamics_single hstepB
    obtain ⟨σC, hdC, hσC_0, hσC_1⟩ := dynamics_single hstepC
    obtain ⟨τ1, hτ1, hτ1_0, hτ1_e⟩ := dynamics_append hd1 hdA (by rw [hσ1_end, hσA_0])
    obtain ⟨τ2, hτ2, hτ2_0, hτ2_e⟩ := dynamics_append hτ1 hdB (by rw [hτ1_e]; exact hσA_1.trans hσB_0.symm)
    obtain ⟨τ3, hτ3, hτ3_0, hτ3_e⟩ := dynamics_append hτ2 hd2 (by rw [hτ2_e]; exact hσB_1.trans hσ2_0.symm)
    obtain ⟨τ4, hτ4, hτ4_0, hτ4_e⟩ := dynamics_append hτ3 hdC (by rw [hτ3_e, hσ2_end, hσC_0])
    have hlen : expLen j + 1 + 1 + expLen j + 1 = expLen (j + 1) := by
      simp only [expLen]; omega
    refine ⟨hx_next, hy_next, hne_next, hfix_next,
      fun t => τ4 ⟨t.val, by omega⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact hτ4.1
    · intro t
      exact hτ4.2 ⟨t.val, by omega⟩
    · simp only [Fin.val_zero]
      exact hτ4_0.trans (hτ3_0.trans (hτ2_0.trans (hτ1_0.trans hσ1_0)))
    · change τ4 ⟨expLen (j + 1), by omega⟩ = μ5
      have hfin : (⟨expLen (j + 1), by omega⟩ : Fin (expLen j + 1 + 1 + expLen j + 1 + 1)) =
          ⟨expLen j + 1 + 1 + expLen j + 1, Nat.lt_succ_self _⟩ := Fin.ext hlen.symm
      rw [hfin, hτ4_e]
      exact hσC_1

/-- **Theorem 7a (Exponential convergence length at `k = 1` on bipartite ladders)**:
For every `m : ℕ`, `ladderGraph m` is a bipartite graph on `2 * m + 2` vertices (with maximum
degree `≤ 4` proved in `ladderGraph_degree_le_four`) with a strict profile `ladderProfile m`
that is strongly `1`-convergent (`ActiveJumpAcyclic` and `StrongConverges`), yet admits a
`1`-dynamics starting from `emptyMatching` with `2 ^ (m + 2) - 3` moves (a lower bound on
the longest dynamics; for `m ≥ 1` its final matching is not `1`-stable). -/
theorem exists_exp_dynamics_bipartite_ladder (m : ℕ) :
    (∀ u v, (ladderGraph m).Adj u v → ladderColor u.val ≠ ladderColor v.val) ∧
    ActiveJumpAcyclic (ladderGraph m) (ladderProfile m).rank (fun _ => 1) ∧
    StrongConverges (ladderGraph m) (ladderProfile m).rank 1 ∧
    ∃ σ : Fin (2 ^ (m + 2) - 3 + 1) → Matching (Fin (2 * m + 2)),
      IsKDynamics (ladderGraph m) (ladderProfile m).rank 1 σ ∧
      σ 0 = emptyMatching (Fin (2 * m + 2)) := by
  refine ⟨ladderGraph_bipartite m, ladderProfile_activeJumpAcyclic m,
    ladderProfile_strongConverges m, ?_⟩
  obtain ⟨_, _, _, _, σ, hd, h0, _⟩ :=
    ladder_dynamics_ind m m le_rfl (emptyMatching (Fin (2 * m + 2)))
      (fun _ => Or.inl rfl) (fun _ _ => rfl)
  have heq : expLen m = 2 ^ (m + 2) - 3 := expLen_eq m
  refine ⟨fun t => σ ⟨t.val, by omega⟩, ⟨hd.1, fun t => hd.2 ⟨t.val, by omega⟩⟩, h0⟩


/-! ### 4. Leaf-padding functor: lifting `k = 1` exponential length to EVERY fixed `k ≥ 1` -/

section LeafPadding

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Vertex set of the `k`-leaf-padded graph: original vertices `α` plus `(k - 1)` pendant leaves
for each directed edge `(a, b)` of `G`. -/
abbrev PadVert (G : SimpleGraph α) (k : ℕ) :=
  α ⊕ { t : α × α × Fin (k - 1) // G.Adj t.1 t.2.1 }

/-- `padGraph G k`: original edges between `Sum.inl` vertices, plus each leaf `(a, b, r)`
attached exclusively to `Sum.inl a`. -/
def padGraph (G : SimpleGraph α) (k : ℕ) : SimpleGraph (PadVert G k) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl a, Sum.inr ⟨⟨a', _, _⟩, _⟩ => a = a'
    | Sum.inr ⟨⟨a', _, _⟩, _⟩, Sum.inl a => a' = a
    | Sum.inr _, Sum.inr _ => False
  symm := by
    rintro (u | ⟨⟨a, b, r⟩, h⟩) (v | ⟨⟨a', b', r'⟩, h'⟩) hadj
    · exact hadj.symm
    · exact hadj.symm
    · exact hadj.symm
    · exact hadj
  loopless := by
    rintro (u | ⟨⟨a, b, r⟩, h⟩) hadj
    · exact G.loopless u hadj
    · exact hadj

instance padGraph_decidableRel (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (padGraph G k).Adj := by
  intro x y
  cases x with
  | inl u =>
    cases y with
    | inl v => exact inferInstanceAs (Decidable (G.Adj u v))
    | inr l => exact inferInstanceAs (Decidable (u = l.1.1))
  | inr l =>
    cases y with
    | inl v => exact inferInstanceAs (Decidable (l.1.1 = v))
    | inr l' => exact Decidable.isFalse id

omit [Fintype α] [DecidableEq α] in
/-- Bipartiteness is preserved by leaf-padding: every leaf attached to `a` gets `!col a`. -/
theorem padGraph_bipartite {G : SimpleGraph α} {col : α → Bool}
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (k : ℕ) :
    ∀ x y : PadVert G k, (padGraph G k).Adj x y →
      (Sum.elim col (fun l => !col l.1.1) x) ≠ (Sum.elim col (fun l => !col l.1.1) y) := by
  rintro (u | ⟨⟨a, b, r⟩, h⟩) (v | ⟨⟨a', b', r'⟩, h'⟩) hadj
  · exact hcol u v hadj
  · change u = a' at hadj; subst hadj; simp
  · change a = v at hadj; subst hadj; simp
  · exact absurd hadj id

/-- Degree of a leaf in `padGraph G k` is `1`. -/
theorem padGraph_degree_leaf (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ)
    (l : { t : α × α × Fin (k - 1) // G.Adj t.1 t.2.1 }) :
    (padGraph G k).degree (Sum.inr l) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (padGraph G k).neighborFinset (Sum.inr l) = {Sum.inl l.1.1} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases x with
    | inl u => change l.1.1 = u ↔ Sum.inl u = Sum.inl l.1.1; simp [eq_comm]
    | inr l' => change False ↔ Sum.inr l' = Sum.inl l.1.1; simp
  rw [hset, Finset.card_singleton]

/-- Degree of an original vertex `Sum.inl a` in `padGraph G k` is `k * G.degree a` (for `1 ≤ k`). -/
theorem padGraph_degree_orig (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (a : α) :
    (padGraph G k).degree (Sum.inl a) = k * G.degree a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S1 : Finset (PadVert G k) := (G.neighborFinset a).map ⟨Sum.inl, Sum.inl_injective⟩
  let S2 : Finset (PadVert G k) :=
    (Finset.univ.filter (fun l : { t : α × α × Fin (k - 1) // G.Adj t.1 t.2.1 } => l.1.1 = a)).map
      ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S1, S2, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hunion : (padGraph G k).neighborFinset (Sum.inl a) = S1 ∪ S2 := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2,
      Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    cases x with
    | inl v =>
      constructor
      · intro h; left; exact ⟨v, h, rfl⟩
      · rintro (⟨v', hv', heq⟩ | ⟨l, _, h⟩)
        · cases heq; exact hv'
        · exact absurd h Sum.inr_ne_inl
    | inr l =>
      constructor
      · intro h; right; exact ⟨l, h.symm, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨l', hl', heq⟩)
        · exact absurd h Sum.inl_ne_inr
        · cases heq; exact hl'.symm
  have hcard2 : S2.card = (k - 1) * (G.neighborFinset a).card := by
    rw [Finset.card_map]
    let e : { l : { t : α × α × Fin (k - 1) // G.Adj t.1 t.2.1 } // l.1.1 = a } ≃
        { b : α // G.Adj a b } × Fin (k - 1) :=
      { toFun := fun ⟨⟨⟨a', b, r⟩, hab⟩, ha⟩ => (⟨b, ha ▸ hab⟩, r)
        invFun := fun ⟨⟨b, hab⟩, r⟩ => ⟨⟨⟨a, b, r⟩, hab⟩, rfl⟩
        left_inv := fun ⟨⟨⟨a', b, r⟩, hab⟩, ha⟩ => by subst ha; rfl
        right_inv := fun ⟨⟨b, hab⟩, r⟩ => rfl }
    have hc1 : (Finset.univ.filter (fun l : { t : α × α × Fin (k - 1) // G.Adj t.1 t.2.1 } => l.1.1 = a)).card =
        Fintype.card { l : { t : α × α × Fin (k - 1) // G.Adj t.1 t.2.1 } // l.1.1 = a } := by
      rw [Fintype.card_subtype]
    rw [hc1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, mul_comm]
    congr 1
    rw [Fintype.card_subtype]
    congr 1
    ext b; simp [SimpleGraph.mem_neighborFinset]
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, hcard2]
  have : k = 1 + (k - 1) := by omega
  conv_rhs => rw [this, add_mul, one_mul]

/-- Padded rank function on `padGraph G k`. -/
def padRank {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (k : ℕ) :
    PadVert G k → PadVert G k → ℕ
  | Sum.inl a, Sum.inl b =>
    if G.Adj a b then k * (p.rank a b - 1) + 1 else k * G.degree a + 1
  | Sum.inl a, Sum.inr ⟨⟨a', b, r⟩, _⟩ =>
    if a = a' then k * (p.rank a b - 1) + 2 + r.val else k * G.degree a + 1
  | Sum.inr ⟨⟨a', _, _⟩, _⟩, Sum.inl a =>
    if a' = a then 1 else 2
  | Sum.inr _, Sum.inr _ => 2

/-- Strict preference profile on `padGraph G k` (for `1 ≤ k`). -/
def padProfile {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (padGraph G k) where
  rank := padRank p k
  rank_pos x y _ := by
    cases x with
    | inl a =>
      cases y with
      | inl b => simp only [padRank]; split_ifs <;> omega
      | inr l => rcases l with ⟨⟨a', b, r⟩, h⟩; simp only [padRank]; split_ifs <;> omega
    | inr l =>
      rcases l with ⟨⟨a', b, r⟩, h⟩
      cases y with
      | inl a => simp only [padRank]; split_ifs <;> omega
      | inr _ => simp only [padRank]; omega
  rank_le x y hadj := by
    cases x with
    | inl a =>
      rw [padGraph_degree_orig G hk a]
      cases y with
      | inl b =>
        have hadj' : G.Adj a b := hadj
        dsimp only [padRank]
        rw [if_pos hadj']
        have h1 := p.rank_pos a b hadj
        have h2 := p.rank_le a b hadj
        have hmul : k * (p.rank a b - 1) + k = k * p.rank a b := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
        have hle : k * p.rank a b ≤ k * G.degree a := Nat.mul_le_mul_left k h2
        omega
      | inr l =>
        rcases l with ⟨⟨a', b, r⟩, hab⟩
        have ha : a = a' := hadj
        subst ha
        dsimp only [padRank]
        rw [if_pos rfl]
        have h1 := p.rank_pos a b hab
        have h2 := p.rank_le a b hab
        have hr := r.isLt
        have hmul : k * (p.rank a b - 1) + k = k * p.rank a b := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
        have hle : k * p.rank a b ≤ k * G.degree a := Nat.mul_le_mul_left k h2
        omega
    | inr l =>
      rw [padGraph_degree_leaf G k l]
      cases y with
      | inl a =>
        rcases l with ⟨⟨a', b, r⟩, hab⟩
        have ha : a' = a := hadj
        dsimp only [padRank]
        rw [if_pos ha]
      | inr _ => exact absurd hadj id
  rank_inj x y₁ y₂ h1 h2 heq := by
    cases x with
    | inl a =>
      cases y₁ with
      | inl b₁ =>
        cases y₂ with
        | inl b₂ =>
          have h1' : G.Adj a b₁ := h1; have h2' : G.Adj a b₂ := h2
          dsimp only [padRank] at heq
          rw [if_pos h1', if_pos h2'] at heq
          have hr1 := p.rank_pos a b₁ h1
          have hr2 := p.rank_pos a b₂ h2
          have hsub : p.rank a b₁ - 1 = p.rank a b₂ - 1 := by
            have : k * (p.rank a b₁ - 1) = k * (p.rank a b₂ - 1) := by omega
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
          have hreq : p.rank a b₁ = p.rank a b₂ := by omega
          exact congrArg Sum.inl (p.rank_inj a b₁ b₂ h1 h2 hreq)
        | inr l₂ =>
          rcases l₂ with ⟨⟨a₂, b₂, r₂⟩, hab₂⟩
          have ha2 : a = a₂ := h2
          subst ha2
          have h1' : G.Adj a b₁ := h1
          dsimp only [padRank] at heq
          rw [if_pos h1', if_pos rfl] at heq
          have hr2 := r₂.isLt
          have hmod := congrArg (· % k) heq
          dsimp only at hmod
          have hL : (k * (p.rank a b₁ - 1) + 1) % k = 1 % k := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_left]
          have hR : (k * (p.rank a b₂ - 1) + 2 + r₂.val) % k = (r₂.val + 2) % k := by
            rw [Nat.add_assoc, Nat.add_comm (k * _), Nat.add_mul_mod_self_left, Nat.add_comm]
          rw [hL, hR] at hmod
          by_cases hk1 : k = 1
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
            by_cases hlt : r₂.val + 2 < k
            · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
            · have : r₂.val + 2 = k := by omega
              rw [this, Nat.mod_self] at hmod; omega
      | inr l₁ =>
        rcases l₁ with ⟨⟨a₁, b₁, r₁⟩, hab₁⟩
        have ha1 : a = a₁ := h1
        subst ha1
        cases y₂ with
        | inl b₂ =>
          have h2' : G.Adj a b₂ := h2
          dsimp only [padRank] at heq
          rw [if_pos rfl, if_pos h2'] at heq
          have hr1 := r₁.isLt
          have hmod := congrArg (· % k) heq
          dsimp only at hmod
          have hR : (k * (p.rank a b₂ - 1) + 1) % k = 1 % k := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_left]
          have hL : (k * (p.rank a b₁ - 1) + 2 + r₁.val) % k = (r₁.val + 2) % k := by
            rw [Nat.add_assoc, Nat.add_comm (k * _), Nat.add_mul_mod_self_left, Nat.add_comm]
          rw [hL, hR] at hmod
          by_cases hk1 : k = 1
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
            by_cases hlt : r₁.val + 2 < k
            · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
            · have : r₁.val + 2 = k := by omega
              rw [this, Nat.mod_self] at hmod; omega
        | inr l₂ =>
          rcases l₂ with ⟨⟨a₂, b₂, r₂⟩, hab₂⟩
          have ha2 : a = a₂ := h2
          subst ha2
          dsimp only [padRank] at heq
          rw [if_pos rfl, if_pos rfl] at heq
          have hr1 := r₁.isLt; have hr2 := r₂.isLt
          have hdiv := congrArg (fun n => (n - 2) / k) heq
          dsimp only at hdiv
          have h1e : (k * (p.rank a b₁ - 1) + 2 + r₁.val - 2) / k = p.rank a b₁ - 1 := by
            rw [show k * (p.rank a b₁ - 1) + 2 + r₁.val - 2 = r₁.val + k * (p.rank a b₁ - 1) by omega,
                Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have h2e : (k * (p.rank a b₂ - 1) + 2 + r₂.val - 2) / k = p.rank a b₂ - 1 := by
            rw [show k * (p.rank a b₂ - 1) + 2 + r₂.val - 2 = r₂.val + k * (p.rank a b₂ - 1) by omega,
                Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          rw [h1e, h2e] at hdiv
          have hp1 := p.rank_pos a b₁ hab₁; have hp2 := p.rank_pos a b₂ hab₂
          have hb : b₁ = b₂ := p.rank_inj a b₁ b₂ hab₁ hab₂ (by omega)
          subst hb
          have hr : r₁ = r₂ := Fin.ext (by omega)
          subst hr; rfl
    | inr l =>
      rcases l with ⟨⟨a', b, r⟩, hab⟩
      cases y₁ with
      | inl a₁ =>
        cases y₂ with
        | inl a₂ =>
          have h1' : a' = a₁ := h1; have h2' : a' = a₂ := h2
          subst h1'; subst h2'; rfl
        | inr _ => exact absurd h2 id
      | inr _ => exact absurd h1 id
  rank_self x := by
    cases x with
    | inl a => rw [padGraph_degree_orig G hk a]; simp [padRank]
    | inr l => rw [padGraph_degree_leaf G k l]; simp [padRank]


/-- Lifting `ActiveJumpAcyclic` from `(G, p, 1)` to `(padGraph G k, padProfile p hk, k)`.
Every active edge in `padGraph G k` at threshold `k` has both endpoints in `Sum.inl` (since a leaf
has degree `1`, so `rank leaf a + k = 1 + k ≤ 1 + 1` fails for `k ≥ 2`; and at `k = 1`, `Fin 0` is
empty so there are no leaves at all!). Moreover, `padRank` scales `p.rank` by `k`, so any
`k`-active-jump between `Sum.inl` edges projects to a `1`-active-jump in `(G, p)`. -/
theorem padProfile_activeJumpAcyclic {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hacyc : ActiveJumpAcyclic G p.rank (fun _ => 1)) :
    ActiveJumpAcyclic (padGraph G k) (padProfile p hk).rank (fun _ => k) := by
  intro m hm c hc
  -- First show every edge `c i` is of the form `s(Sum.inl u, Sum.inl v)` for some `u, v : α`.
  have hno_leaf : ∀ x y : PadVert G k,
      IsActiveEdge (padGraph G k) (padProfile p hk).rank (fun _ => k) s(x, y) →
      ∃ u v : α, x = Sum.inl u ∧ y = Sum.inl v := by
    intro x y hact
    rcases hact with ⟨a, b, heq, hadj, ha, hb⟩
    have hcase : ∀ z w : PadVert G k, (padGraph G k).Adj z w →
        (padProfile p hk).rank z w + k ≤ (padGraph G k).degree z + 1 →
        ∃ u : α, z = Sum.inl u := by
      intro z w hzw hrz
      cases z with
      | inl u => exact ⟨u, rfl⟩
      | inr l =>
        rcases l with ⟨⟨a', b', r⟩, hp⟩
        have hr := r.isLt
        rw [padGraph_degree_leaf G k ⟨(a', b', r), hp⟩] at hrz
        cases w with
        | inl v =>
          have hv : a' = v := hzw
          change padRank p k (Sum.inr ⟨(a', b', r), hp⟩) (Sum.inl v) + k ≤ 1 + 1 at hrz
          dsimp only [padRank] at hrz
          rw [if_pos hv] at hrz
          omega
        | inr _ => exact absurd hzw id
    obtain ⟨ua, hua⟩ := hcase a b hadj ha
    obtain ⟨ub, hub⟩ := hcase b a hadj.symm hb
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ua, ub, hua, hub⟩
    · exact ⟨ub, ua, hub, hua⟩
  -- Project any `Sym2 (PadVert G k)` back to `Sym2 α` via an arbitrary default vertex.
  -- Since `m > 0`, `c 0` is active so `α` is nonempty.
  have h0_act := (hc ⟨0, hm⟩).1
  rcases h0_act with ⟨a0, b0, _, hadj0, ha0, _⟩
  have ⟨u0, _⟩ : ∃ u : α, a0 = Sum.inl u := by
    cases a0 with
    | inl u => exact ⟨u, rfl⟩
    | inr l =>
      rcases l with ⟨⟨a', b', r⟩, hp⟩
      have hr := r.isLt
      rw [padGraph_degree_leaf G k ⟨(a', b', r), hp⟩] at ha0
      cases b0 with
      | inl v =>
        have hv : a' = v := hadj0
        change padRank p k (Sum.inr ⟨(a', b', r), hp⟩) (Sum.inl v) + k ≤ 1 + 1 at ha0
        dsimp only [padRank] at ha0; rw [if_pos hv] at ha0; omega
      | inr _ => exact absurd hadj0 id
  let projV : PadVert G k → α := Sum.elim id (fun _ => u0)
  let c' : Fin m → Sym2 α := fun i => Sym2.map projV (c i)
  apply hacyc m hm c'
  intro i
  obtain ⟨hact1, hact2, x, y₁, y₂, he1, he2, hjump⟩ := hc i
  obtain ⟨ux, uy1, hux, huy1⟩ := hno_leaf x y₁ (he1 ▸ hact1)
  obtain ⟨ux', uy2, hux', huy2⟩ := hno_leaf x y₂ (he2 ▸ hact2)
  subst hux; subst huy1; subst huy2
  have h1_act : IsActiveEdge G p.rank (fun _ => 1) s(ux, uy1) := by
    rcases hact1 with ⟨a, b, hab, hadj, ha, hb⟩
    rw [he1, Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hadj' : G.Adj ux uy1 := hadj
      refine ⟨ux, uy1, rfl, hadj', ?_, ?_⟩
      · have hle := p.rank_le ux uy1 hadj'; dsimp only; omega
      · have hle := p.rank_le uy1 ux hadj'.symm; dsimp only; omega
    · have hadj' : G.Adj uy1 ux := hadj
      refine ⟨ux, uy1, rfl, hadj'.symm, ?_, ?_⟩
      · have hle := p.rank_le ux uy1 hadj'.symm; dsimp only; omega
      · have hle := p.rank_le uy1 ux hadj'; dsimp only; omega
  have h2_act : IsActiveEdge G p.rank (fun _ => 1) s(ux, uy2) := by
    rcases hact2 with ⟨a, b, hab, hadj, ha, hb⟩
    rw [he2, Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hadj' : G.Adj ux uy2 := hadj
      refine ⟨ux, uy2, rfl, hadj', ?_, ?_⟩
      · have hle := p.rank_le ux uy2 hadj'; dsimp only; omega
      · have hle := p.rank_le uy2 ux hadj'.symm; dsimp only; omega
    · have hadj' : G.Adj uy2 ux := hadj
      refine ⟨ux, uy2, rfl, hadj'.symm, ?_, ?_⟩
      · have hle := p.rank_le ux uy2 hadj'.symm; dsimp only; omega
      · have hle := p.rank_le uy2 ux hadj'; dsimp only; omega
  have hc1 : c' i = s(ux, uy1) := by simp [c', he1, projV]
  have hc2 : c' ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = s(ux, uy2) := by simp [c', he2, projV]
  rw [hc1, hc2]
  refine ⟨h1_act, h2_act, ux, uy1, uy2, rfl, rfl, ?_⟩
  rcases h1_act with ⟨a1, b1, h1eq, hadj1, _, _⟩
  rcases h2_act with ⟨a2, b2, h2eq, hadj2, _, _⟩
  have hxy1 : G.Adj ux uy1 := by
    rw [Sym2.eq_iff] at h1eq; rcases h1eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj1
    · exact hadj1.symm
  have hxy2 : G.Adj ux uy2 := by
    rw [Sym2.eq_iff] at h2eq; rcases h2eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj2
    · exact hadj2.symm
  change padRank p k (Sum.inl ux) (Sum.inl uy2) + k ≤
    padRank p k (Sum.inl ux) (Sum.inl uy1) at hjump
  dsimp only [padRank] at hjump
  rw [if_pos hxy1, if_pos hxy2] at hjump
  have hp1 := p.rank_pos ux uy1 hxy1
  have hp2 := p.rank_pos ux uy2 hxy2
  have hmul : k * (p.rank ux uy2) ≤ k * (p.rank ux uy1 - 1) := by
    have : k * (p.rank ux uy2 - 1) + k = k * p.rank ux uy2 := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hp2]
    omega
  have hle : p.rank ux uy2 ≤ p.rank ux uy1 - 1 := Nat.le_of_mul_le_mul_left hmul (by omega)
  dsimp only; omega

/-- Embed a matching `μ` on `α` into `PadVert G k`, fixing all leaves. -/
def liftMatching (G : SimpleGraph α) (k : ℕ) (μ : Matching α) : Matching (PadVert G k) :=
  ⟨Equiv.sumCongr μ.val (Equiv.refl _), by
    rintro (a | l)
    · exact congrArg Sum.inl (μ.property a)
    · rfl⟩

omit [Fintype α] [DecidableEq α] in
theorem liftMatching_empty (G : SimpleGraph α) (k : ℕ) :
    liftMatching G k (emptyMatching α) = emptyMatching (PadVert G k) := by
  apply Subtype.ext; apply Equiv.ext
  rintro (a | l) <;> rfl

omit [Fintype α] [DecidableEq α] in
theorem liftMatching_acceptable {G : SimpleGraph α} (k : ℕ) {μ : Matching α}
    (hacc : IsAcceptable G μ) : IsAcceptable (padGraph G k) (liftMatching G k μ) := by
  rintro (a | l)
  · rcases hacc a with hf | ha
    · left; exact congrArg Sum.inl hf
    · right; exact ha
  · left; rfl

/-- Every `1`-blocking step on `(G, p)` lifts to a `k`-blocking step on `(padGraph G k, padProfile p hk)`! -/
theorem liftMatching_kBlockingStep {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) {μ μ' : Matching α}
    (hstep : KBlockingStep G p.rank 1 μ μ') :
    KBlockingStep (padGraph G k) (padProfile p hk).rank k
      (liftMatching G k μ) (liftMatching G k μ') := by
  rcases hstep with ⟨hacc, u, v, ⟨hadj, hneq, hu, hv⟩, hμ'⟩
  refine ⟨liftMatching_acceptable k hacc, Sum.inl u, Sum.inl v, ⟨hadj, ?_, ?_, ?_⟩, ?_⟩
  · intro h; exact hneq (Sum.inl.inj h)
  · change padRank p k (Sum.inl u) (Sum.inl v) + k ≤
      padRank p k (Sum.inl u) (Sum.inl (μ.val u))
    dsimp only [padRank]
    rw [if_pos hadj]
    have hpuv := p.rank_pos u v hadj
    have hmul : k * (p.rank u v - 1) + k = k * p.rank u v := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hpuv]
    rcases hacc u with hfu | hau
    · rw [hfu, if_neg (G.loopless u)]
      have hle : k * p.rank u v ≤ k * G.degree u := Nat.mul_le_mul_left k (p.rank_le u v hadj)
      omega
    · rw [if_pos hau]
      have hle : k * p.rank u v ≤ k * (p.rank u (μ.val u) - 1) :=
        Nat.mul_le_mul_left k (by omega)
      omega
  · change padRank p k (Sum.inl v) (Sum.inl u) + k ≤
      padRank p k (Sum.inl v) (Sum.inl (μ.val v))
    dsimp only [padRank]
    rw [if_pos hadj.symm]
    have hpvu := p.rank_pos v u hadj.symm
    have hmul : k * (p.rank v u - 1) + k = k * p.rank v u := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hpvu]
    rcases hacc v with hfv | hav
    · rw [hfv, if_neg (G.loopless v)]
      have hle : k * p.rank v u ≤ k * G.degree v := Nat.mul_le_mul_left k (p.rank_le v u hadj.symm)
      omega
    · rw [if_pos hav]
      have hle : k * p.rank v u ≤ k * (p.rank v (μ.val v) - 1) :=
        Nat.mul_le_mul_left k (by omega)
      omega
  · subst hμ'
    apply Subtype.ext; apply Equiv.ext
    rintro (z | l)
    · change Sum.inl (blockingMoveFun μ u v z) =
        blockingMoveFun (liftMatching G k μ) (Sum.inl u) (Sum.inl v) (Sum.inl z)
      simp only [blockingMoveFun]
      by_cases hzu : z = u
      · subst hzu; simp
      · by_cases hzv : z = v
        · subst hzv; simp [hzu]
        · by_cases hzmu : z = μ.val u
          · subst hzmu
            have h1 : (Sum.inl (μ.val u) : PadVert G k) ≠ Sum.inl u := fun h => hzu (Sum.inl.inj h)
            have h2 : (Sum.inl (μ.val u) : PadVert G k) ≠ Sum.inl v := fun h => hzv (Sum.inl.inj h)
            simp [hzu, hzv, h1, h2, liftMatching]
          · by_cases hzmv : z = μ.val v
            · subst hzmv
              have h1 : (Sum.inl (μ.val v) : PadVert G k) ≠ Sum.inl u := fun h => hzu (Sum.inl.inj h)
              have h2 : (Sum.inl (μ.val v) : PadVert G k) ≠ Sum.inl v := fun h => hzv (Sum.inl.inj h)
              have h3 : (Sum.inl (μ.val v) : PadVert G k) ≠ (liftMatching G k μ).val (Sum.inl u) :=
                fun h => hzmu (Sum.inl.inj h)
              simp [hzu, hzv, hzmu, h1, h2, liftMatching]
            · have h1 : (Sum.inl z : PadVert G k) ≠ Sum.inl u := fun h => hzu (Sum.inl.inj h)
              have h2 : (Sum.inl z : PadVert G k) ≠ Sum.inl v := fun h => hzv (Sum.inl.inj h)
              have h3 : (Sum.inl z : PadVert G k) ≠ (liftMatching G k μ).val (Sum.inl u) :=
                fun h => hzmu (Sum.inl.inj h)
              have h4 : (Sum.inl z : PadVert G k) ≠ (liftMatching G k μ).val (Sum.inl v) :=
                fun h => hzmv (Sum.inl.inj h)
              simp [hzu, hzv, hzmu, hzmv, h1, h2, liftMatching]
    · change Sum.inr l = blockingMoveFun (liftMatching G k μ) (Sum.inl u) (Sum.inl v) (Sum.inr l)
      simp [blockingMoveFun, liftMatching]

omit [DecidableEq α] in
/-- Vertex count bound for `PadVert (ladderGraph m) k`:
`Fintype.card (PadVert (ladderGraph m) k) ≤ (2 * m + 2) * (1 + 4 * (k - 1)) ≤ 4 * k * (2 * m + 2)`. -/
theorem card_padVert_le {G : SimpleGraph α} [DecidableRel G.Adj] (k : ℕ) (Δ : ℕ)
    (hΔ : ∀ v : α, G.degree v ≤ Δ) :
    Fintype.card (PadVert G k) ≤ Fintype.card α * (1 + Δ * (k - 1)) := by
  rw [Fintype.card_sum]
  have hleaf : Fintype.card { t : α × α × Fin (k - 1) // G.Adj t.1 t.2.1 } ≤
      Fintype.card α * (Δ * (k - 1)) := by
    let e : { t : α × α × Fin (k - 1) // G.Adj t.1 t.2.1 } ≃
        (Σ a : α, { b : α // G.Adj a b } × Fin (k - 1)) :=
      { toFun := fun ⟨⟨a, b, r⟩, hab⟩ => ⟨a, ⟨b, hab⟩, r⟩
        invFun := fun ⟨a, ⟨b, hab⟩, r⟩ => ⟨⟨a, b, r⟩, hab⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    calc ∑ a : α, Fintype.card ({ b : α // G.Adj a b } × Fin (k - 1))
        = ∑ a : α, G.degree a * (k - 1) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.card_prod, Fintype.card_fin, ← SimpleGraph.card_neighborFinset_eq_degree,
            Fintype.card_subtype]
          congr 2; ext b; simp [SimpleGraph.mem_neighborFinset]
      _ ≤ ∑ _a : α, Δ * (k - 1) :=
          Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right (k - 1) (hΔ a)
      _ = Fintype.card α * (Δ * (k - 1)) := by simp
  rw [mul_add, mul_one]
  omega

/-- Every vertex in `ladderGraph m` has degree at most `4`. -/
theorem ladderGraph_degree_le_four (m : ℕ) (v : Fin (2 * m + 2)) :
    (ladderGraph m).degree v ≤ 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  -- Every neighbor `u` of `v` satisfies `u.val ∈ S_v` where `|S_v| ≤ 4`:
  -- for `v` even: `{v - 3, v - 2, v - 1, v + 1, v + 2}` with `v - 3 / v - 2 / v - 1` collapsed to
  -- the unique `activeX (v / 2 - 1)`, so `{activeX (v / 2 - 1), v + 1, v + 2}` (≤ 3 + 1 for v=0);
  -- for `v` odd: `{v - 2, v - 1, v + 1, v + 2}` (≤ 4)!
  let cand : Fin 4 → ℕ :=
    if v.val % 2 = 0 then
      fun i => match i.val with
        | 0 => activeX (v.val / 2 - 1)
        | 1 => v.val + 1
        | 2 => v.val + 2
        | _ => v.val + 3
    else
      fun i => match i.val with
        | 0 => v.val - 2
        | 1 => v.val - 1
        | 2 => v.val + 3
        | _ => v.val + 2
  have hmem : ∀ u ∈ (ladderGraph m).neighborFinset v, ∃ i : Fin 4, u.val = cand i := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    change rawLadderPrio v.val u.val > 0 at hu
    unfold rawLadderPrio at hu
    dsimp only at hu
    split_ifs at hu with h01 h1 h2 h3
    · rcases h01 with ⟨hmin, hmax⟩
      by_cases hve : v.val % 2 = 0
      · have : v.val = 0 ∧ u.val = 1 := by omega
        exact ⟨⟨1, by omega⟩, by simp [cand, this.1, this.2]⟩
      · have : v.val = 1 ∧ u.val = 0 := by omega
        exact ⟨⟨1, by omega⟩, by simp [cand, this.1, this.2]⟩
    · rcases h1 with ⟨heven, hge2, hmin⟩
      by_cases hlt : u.val < v.val
      · have hmax : max v.val u.val = v.val := by omega
        have hmin' : min v.val u.val = u.val := by omega
        rw [hmax] at heven hge2 hmin; rw [hmin'] at hmin
        exact ⟨⟨0, by omega⟩, by simp [cand, heven, hmin]⟩
      · have hne : u.val ≠ v.val := by
          intro heq; rw [heq, max_self] at hge2 hmin; rw [min_self] at hmin
          unfold activeX at hmin; cases h : v.val / 2 - 1 <;> (rw [h] at hmin; dsimp only at hmin; omega)
        have hmax : max v.val u.val = u.val := by omega
        have hmin' : min v.val u.val = v.val := by omega
        rw [hmax] at heven hge2 hmin; rw [hmin'] at hmin
        unfold activeX at hmin
        cases h : u.val / 2 - 1 with
        | zero =>
          rw [h] at hmin; dsimp only at hmin
          have hve : v.val % 2 = 0 := by omega
          exact ⟨⟨2, by omega⟩, by simp [cand, hve]; omega⟩
        | succ k0 =>
          rw [h] at hmin; dsimp only at hmin
          have hve : ¬ v.val % 2 = 0 := by omega
          exact ⟨⟨2, by omega⟩, by simp [cand, hve]; omega⟩
    · rcases h2 with ⟨hodd, hge3, hmin⟩
      by_cases hlt : u.val < v.val
      · have hmax : max v.val u.val = v.val := by omega
        have hmin' : min v.val u.val = u.val := by omega
        rw [hmax] at hodd hge3 hmin; rw [hmin'] at hmin
        have hve : ¬ v.val % 2 = 0 := by omega
        exact ⟨⟨1, by omega⟩, by simp [cand, hve, hmin]⟩
      · have hne : u.val ≠ v.val := by
          intro heq; rw [heq, max_self] at hge3 hmin; rw [min_self] at hmin; omega
        have hmax : max v.val u.val = u.val := by omega
        have hmin' : min v.val u.val = v.val := by omega
        rw [hmax] at hodd hge3 hmin; rw [hmin'] at hmin
        have hve : v.val % 2 = 0 := by omega
        exact ⟨⟨1, by omega⟩, by simp [cand, hve]; omega⟩
    · rcases h3 with ⟨hodd, hge3, hmin⟩
      by_cases hlt : u.val < v.val
      · have hmax : max v.val u.val = v.val := by omega
        have hmin' : min v.val u.val = u.val := by omega
        rw [hmax] at hodd hge3 hmin; rw [hmin'] at hmin
        have hve : ¬ v.val % 2 = 0 := by omega
        exact ⟨⟨0, by omega⟩, by simp [cand, hve, hmin]⟩
      · have hne : u.val ≠ v.val := by
          intro heq; rw [heq, max_self] at hge3 hmin; rw [min_self] at hmin; omega
        have hmax : max v.val u.val = u.val := by omega
        have hmin' : min v.val u.val = v.val := by omega
        rw [hmax] at hodd hge3 hmin; rw [hmin'] at hmin
        have hve : ¬ v.val % 2 = 0 := by omega
        exact ⟨⟨3, by omega⟩, by simp [cand, hve]; omega⟩
    · omega
  have hsub : ((ladderGraph m).neighborFinset v).image Fin.val ⊆
      (Finset.univ : Finset (Fin 4)).image cand := by
    intro n hn
    rw [Finset.mem_image] at hn ⊢
    rcases hn with ⟨u, hu, rfl⟩
    obtain ⟨i, hi⟩ := hmem u hu
    exact ⟨i, Finset.mem_univ i, hi.symm⟩
  calc ((ladderGraph m).neighborFinset v).card
      = (((ladderGraph m).neighborFinset v).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ((Finset.univ : Finset (Fin 4)).image cand).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
    _ = 4 := by simp

/-- **Theorem 7b (Exponential convergence length for EVERY fixed `k ≥ 1` on bipartite graphs)**:
For every `k ≥ 1` and every `m : ℕ`, the leaf-padded ladder `G = padGraph (ladderGraph m) k` on
`N ≤ (2 * m + 2) * (1 + 4 * (k - 1))` vertices is bipartite, its profile
`p = padProfile (ladderProfile m) hk` is `ActiveJumpAcyclic` and `StrongConverges` at
threshold `k`, yet there exists a `k`-dynamics from `emptyMatching` with `2 ^ (m + 2) - 3`
moves (a lower bound on the longest dynamics). -/
theorem exists_exp_dynamics_for_any_k (k m : ℕ) (hk : 1 ≤ k) :
    let G := padGraph (ladderGraph m) k
    let p := padProfile (ladderProfile m) hk
    Fintype.card (PadVert (ladderGraph m) k) ≤ (2 * m + 2) * (1 + 4 * (k - 1)) ∧
    (∃ col : PadVert (ladderGraph m) k → Bool, ∀ x y, G.Adj x y → col x ≠ col y) ∧
    ActiveJumpAcyclic G p.rank (fun _ => k) ∧
    StrongConverges G p.rank k ∧
    ∃ σ : Fin (2 ^ (m + 2) - 3 + 1) → Matching (PadVert (ladderGraph m) k),
      IsKDynamics G p.rank k σ ∧
      σ 0 = emptyMatching (PadVert (ladderGraph m) k) := by
  dsimp only
  have hcard : Fintype.card (PadVert (ladderGraph m) k) ≤ (2 * m + 2) * (1 + 4 * (k - 1)) := by
    simpa [Fintype.card_fin] using
      card_padVert_le (G := ladderGraph m) k 4 (ladderGraph_degree_le_four m)
  have hbip : ∃ col : PadVert (ladderGraph m) k → Bool,
      ∀ x y, (padGraph (ladderGraph m) k).Adj x y → col x ≠ col y :=
    ⟨Sum.elim (fun v : Fin (2 * m + 2) => ladderColor v.val)
        (fun l => !ladderColor l.1.1.val),
      padGraph_bipartite (ladderGraph_bipartite m) k⟩
  have hacyc : ActiveJumpAcyclic (padGraph (ladderGraph m) k)
      (padProfile (ladderProfile m) hk).rank (fun _ => k) :=
    padProfile_activeJumpAcyclic (ladderProfile m) hk (ladderProfile_activeJumpAcyclic m)
  have hstrong : StrongConverges (padGraph (ladderGraph m) k)
      (padProfile (ladderProfile m) hk).rank k :=
    (strongConverges_iff_activeJumpAcyclic (padProfile (ladderProfile m) hk) hk).2 hacyc
  obtain ⟨_, _, _, σ0, hdyn0, hstart0⟩ := exists_exp_dynamics_bipartite_ladder m
  refine ⟨hcard, hbip, hacyc, hstrong, fun i => liftMatching (ladderGraph m) k (σ0 i), ?_, ?_⟩
  · refine ⟨liftMatching_acceptable k hdyn0.1, fun t => ?_⟩
    exact liftMatching_kBlockingStep (ladderProfile m) hk (hdyn0.2 t)
  · dsimp only; rw [hstart0, liftMatching_empty]

end LeafPadding

end Roommates.Convergence.ExponentialLength
