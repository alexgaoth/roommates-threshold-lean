import Convergence.ShortestPathExp

/-
Bounded-Degree Exponential Shortest Path to a `k`-Stable Matching (`k ≥ 2`)

For every `m ≥ 1` and `k ≥ 2`, this module constructs an incomplete-list strict preference
profile on `N = (14 * m + 3) * (4 * k + 3)` vertices with maximum acceptability-graph degree
at most `4 * k` (`8` for `k = 2`) and an acceptable start matching `expDegStart` such that:

1. Some `k`-stable matching is reachable from `expDegStart` by `k`-blocking moves
   (`exists_expDeg_kStable_reachable_succ`).
2. Every `k`-blocking dynamics starting at `expDegStart` and ending in a `k`-stable matching
   has length at least `4 * 2 ^ m` (`expDeg_le_length_of_dynamics_to_kStable_succ`, with `m = r + 1`).

Both properties, together with the degree bound `≤ 4 * k`, are packaged on `Fin N` in
`exists_bounded_degree_exp_shortest_path` (and for `k = 2`, degree `≤ 8`, in
`exists_deg8_exp_shortest_path`).

Construction: proved as a corollary of `Convergence.ShortestPathExp`
(`exists_kStable_reachable_succ` and `exp_le_length_of_dynamics_to_kStable_succ`). Starting from
the complete-list family `(ExpV r k, expProfile r k hk, expStart r k)`, each core vertex keeps
only its active preference prefix `corePrefix r k u` (length `coreSu r k u - 1 ≤ 4 * k`), and
each shared padding vertex is replaced by private per-core padding pairs of degree at most `2`.
Under the reachable invariant (`CoreInv`), private padding pairs remain frozen and `k`-blocking
moves correspond one-for-one with `k`-blocking moves of `expProfile r k hk`.

Scope and limits:
- Proves the degree bound `4 * k` for every `k ≥ 2` and `m ≥ 1`; at maximum degree at most
  `2 * k` a polynomial bound `n ^ 3` holds (`Convergence.ReachDeg2kShort`), and degree bounds
  strictly between `2 * k` and `4 * k` are not established here.
- Only the lower bound `4 * 2 ^ m` on the length of sequences ending in a `k`-stable matching
  is proved here (not the exact shortest-path length), and no statement is made on the
  complexity of any decision problem.
- One profile and one given acceptable start matching `expDegStart`; this module makes no
  statement about `WeakConverges` or arbitrary initial matchings.
- No statement is made for `k = 1`, where a polynomial-length path to a `1`-stable matching
  always exists whenever one exists (Diamantoudi, Miyagawa and Xue 2004), or for `m = 0`.
- Closest earlier work: M. Hoefer and L. Wagner, "Locally stable marriage with strict
  preferences", ICALP 2013, arXiv:1207.1265 (exponential shortest sequences to a locally stable
  matching under a visibility restriction).
-/

namespace Roommates.Convergence.ShortestPathExpDeg

open Roommates
open Roommates.Convergence
open Roommates.Complexity
open Roommates.Convergence.ShortestPathExp

/-- Core (non-padding) vertex type of `ExpV r k`. -/
abbrev ExpCore (r : ℕ) : Type := Bit0Node ⊕ (Fin r × UpperNode) ⊕ TopNode

/-- Shared padding label type of `ExpV r k`. -/
abbrev ExpPad (k : ℕ) : Type := Fin (2 * k + 1) × Bool

/-- Vertex type of the bounded-degree instance: each core vertex owns private padding copies. -/
abbrev ExpDegV (r k : ℕ) : Type := ExpCore r ⊕ (ExpCore r × ExpPad k)

instance instDecidableEqExpCore (r : ℕ) : DecidableEq (ExpCore r) :=
  inferInstanceAs (DecidableEq (Bit0Node ⊕ (Fin r × UpperNode) ⊕ TopNode))

instance instDecidableEqExpDegV (r k : ℕ) : DecidableEq (ExpDegV r k) :=
  inferInstanceAs (DecidableEq (ExpCore r ⊕ (ExpCore r × ExpPad k)))

/-- Mate involution on padding labels. -/
def expPadMate {k : ℕ} (p : ExpPad k) : ExpPad k := (p.1, !p.2)

theorem expPadMate_involutive {k : ℕ} : Function.Involutive (@expPadMate k) := by
  intro ⟨j, b⟩; simp [expPadMate]

theorem expPadMate_ne {k : ℕ} (p : ExpPad k) : expPadMate p ≠ p := by
  rcases p with ⟨j, b⟩
  intro h
  have hb := congrArg Prod.snd h
  cases b <;> simp [expPadMate] at hb

/-- Embed a core vertex into `ExpV r k`. -/
def expCoreToExpV {r k : ℕ} : ExpCore r → ExpV r k
  | .inl n => .b0 n
  | .inr (.inl (i, n)) => .up i n
  | .inr (.inr n) => .top n

/-- Embed a padding label into `ExpV r k`. -/
def expPadToExpV {r k : ℕ} (p : ExpPad k) : ExpV r k := .pad p.1 p.2

/-- Equivalence between `ExpV r k` and `ExpCore r ⊕ ExpPad k`. -/
def expVEquivSum (r k : ℕ) : ExpV r k ≃ ExpCore r ⊕ ExpPad k where
  toFun
    | .b0 n => .inl (.inl n)
    | .up i n => .inl (.inr (.inl (i, n)))
    | .top n => .inl (.inr (.inr n))
    | .pad j b => .inr (j, b)
  invFun
    | .inl c => expCoreToExpV c
    | .inr p => expPadToExpV p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (n | ⟨i, n⟩ | n) | ⟨j, b⟩ <;> rfl

theorem isPad_expCoreToExpV {r k : ℕ} (c : ExpCore r) :
    isPad (expCoreToExpV (k := k) c) = false := by
  rcases c with n | ⟨i, n⟩ | n <;> rfl

theorem expCoreToExpV_injective {r k : ℕ} :
    Function.Injective (expCoreToExpV (r := r) (k := k)) := by
  intro a b h
  have := congrArg (expVEquivSum r k) h
  rcases a with n | ⟨i, n⟩ | n <;> rcases b with m | ⟨j, m⟩ | m <;>
    simp [expCoreToExpV, expVEquivSum] at this ⊢ <;> exact this

theorem card_ExpCore (r : ℕ) : Fintype.card (ExpCore r) = 14 * (r + 1) + 3 := by
  have h1 : Fintype.card Bit0Node = 10 := by decide
  have h2 : Fintype.card UpperNode = 14 := by decide
  have h3 : Fintype.card TopNode = 7 := by decide
  simp [ExpCore, Fintype.card_sum, Fintype.card_prod, h1, h2, h3]
  omega

theorem card_ExpPad (k : ℕ) : Fintype.card (ExpPad k) = 4 * k + 2 := by
  simp [ExpPad, Fintype.card_prod]
  omega

theorem card_ExpDegV_succ (r k : ℕ) :
    Fintype.card (ExpDegV r k) = (14 * (r + 1) + 3) * (4 * k + 3) := by
  rw [Fintype.card_sum, Fintype.card_prod, card_ExpCore, card_ExpPad]
  have h1 : ∀ a b : ℕ, a + a * b = a * (b + 1) := fun a b => by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [h1]

theorem card_ExpDegV (m k : ℕ) (hm : 1 ≤ m) :
    Fintype.card (ExpDegV (m - 1) k) = (14 * m + 3) * (4 * k + 3) := by
  have h := card_ExpDegV_succ (m - 1) k
  have hrm : (m - 1) + 1 = m := by omega
  rwa [hrm] at h

/-- Map an entry of core vertex `c`'s prefix to its private-padding counterpart. -/
def expPrivMap {r k : ℕ} (c : ExpCore r) (x : ExpV r k) : ExpDegV r k :=
  match expVEquivSum r k x with
  | .inl d => .inl d
  | .inr p => .inr (c, p)

theorem expPrivMap_injective {r k : ℕ} (c : ExpCore r) :
    Function.Injective (expPrivMap (r := r) (k := k) c) := by
  intro x y h
  apply (expVEquivSum r k).injective
  unfold expPrivMap at h
  cases hx : expVEquivSum r k x with
  | inl dx =>
    cases hy : expVEquivSum r k y with
    | inl dy => rw [hx, hy] at h; simp at h; rw [h]
    | inr py => rw [hx, hy] at h; simp at h
  | inr px =>
    cases hy : expVEquivSum r k y with
    | inl dy => rw [hx, hy] at h; simp at h
    | inr py => rw [hx, hy] at h; simp at h; rw [h]

theorem expPrivMap_core {r k : ℕ} (c d : ExpCore r) :
    expPrivMap (k := k) c (expCoreToExpV d) = .inl d := by
  unfold expPrivMap
  have h : expVEquivSum r k (expCoreToExpV d) = .inl d :=
    (expVEquivSum r k).apply_symm_apply (.inl d)
  rw [h]

theorem expPrivMap_pad {r k : ℕ} (c : ExpCore r) (p : ExpPad k) :
    expPrivMap (r := r) c (expPadToExpV p) = .inr (c, p) := by
  unfold expPrivMap
  have h : expVEquivSum r k (expPadToExpV p) = .inr p :=
    (expVEquivSum r k).apply_symm_apply (.inr p)
  rw [h]

/-- Preference lists of the bounded-degree instance on `ExpDegV r k`. -/
def expDegPref (r k : ℕ) : ExpDegV r k → List (ExpDegV r k)
  | .inl c => (corePrefix r k (expCoreToExpV c)).map (expPrivMap c)
  | .inr (c, p) =>
      if (corePrefix r k (expCoreToExpV c)).any (fun x => decide (x = expPadToExpV p)) then
        [.inr (c, expPadMate p), .inl c]
      else
        [.inr (c, expPadMate p)]

private theorem mem_corePrefix_iff_coreAdj {r k : ℕ} (hk : 2 ≤ k) (c d : ExpCore r) :
    expCoreToExpV (k := k) d ∈ corePrefix r k (expCoreToExpV c) ↔
      CoreAdj r k (expCoreToExpV c) (expCoreToExpV d) := by
  have hc : isPad (expCoreToExpV (k := k) c) = false := isPad_expCoreToExpV c
  have hd : isPad (expCoreToExpV (k := k) d) = false := isPad_expCoreToExpV d
  constructor
  · intro hmem
    unfold corePrefix at hmem
    rcases List.mem_map.mp hmem with ⟨pos, _, heq⟩
    cases hf : (coreSpec r k (expCoreToExpV c)).find? (fun p => p.2 == pos + 1) with
    | some p =>
      rw [hf] at heq; dsimp only at heq
      exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hf, heq⟩
    | none =>
      rw [hf] at heq; dsimp only at heq
      rw [← heq] at hd; simp [padOfNat, isPad] at hd
  · intro hadj
    by_contra hnot
    rcases List.mem_map.mp hadj with ⟨⟨w, rnk⟩, hmw, hw⟩
    dsimp only at hw; subst hw
    have hr1 := expRank_of_mem_coreSpec hk hc hmw
    have hr2 : coreSu r k (expCoreToExpV c) ≤ listRank (expPref r k) (expCoreToExpV c) (expCoreToExpV d) := by
      have hnd := expPref_nodup r k hk (expCoreToExpV c)
      have hir := expPref_irrefl r k hk (expCoreToExpV c)
      have hne : expCoreToExpV (k := k) d ≠ expCoreToExpV c :=
        ((validSpec_core r k hk _ hc).mem_core (_, rnk) hmw).2.1
      rw [listRank_of_mem _ (expPref_irrefl r k hk) (expPref_complete r k _ _ hne)]
      rw [expPref_eq_of_not_pad hc]
      have hlen : (corePrefix r k (expCoreToExpV c)).length = coreSu r k (expCoreToExpV c) - 1 := by
        simp [corePrefix]
      rw [List.idxOf_append_of_notMem hnot, hlen]
      have hsu : 1 ≤ coreSu r k (expCoreToExpV c) := by
        have := ((validSpec_core r k hk _ hc).mem_core (_, rnk) hmw).2.2
        omega
      omega
    have hlt := ((validSpec_core r k hk _ hc).mem_core (_, rnk) hmw).2.2.2
    omega

theorem expDegPref_nodup (r k : ℕ) (hk : 2 ≤ k) (u : ExpDegV r k) :
    (expDegPref r k u).Nodup := by
  cases u with
  | inl c =>
    exact (corePrefix_nodup (validSpec_core r k hk _ (isPad_expCoreToExpV c))).map
      (expPrivMap_injective c)
  | inr cp =>
    rcases cp with ⟨c, p⟩
    dsimp [expDegPref]
    split_ifs <;> simp

theorem expDegPref_irrefl (r k : ℕ) (hk : 2 ≤ k) (u : ExpDegV r k) :
    u ∉ expDegPref r k u := by
  cases u with
  | inl c =>
    simp only [expDegPref, List.mem_map]
    rintro ⟨x, hx, hEq⟩
    have hxEq : x = expCoreToExpV c := expPrivMap_injective c (hEq.trans (expPrivMap_core c c).symm)
    subst hxEq
    exact not_mem_corePrefix_self (validSpec_core r k hk _ (isPad_expCoreToExpV c)) hx
  | inr cp =>
    rcases cp with ⟨c, p⟩
    dsimp [expDegPref]
    split_ifs <;> simp [(expPadMate_ne p).symm]

theorem expDegPref_symm (r k : ℕ) (hk : 2 ≤ k) (u v : ExpDegV r k)
    (h : v ∈ expDegPref r k u) : u ∈ expDegPref r k v := by
  cases u with
  | inl c =>
    simp only [expDegPref, List.mem_map] at h
    rcases h with ⟨x, hx, hEq⟩
    cases hxsum : expVEquivSum r k x with
    | inl d =>
      have hxd : x = expCoreToExpV d := by
        rw [← (expVEquivSum r k).symm_apply_apply x, hxsum]; rfl
      subst hxd
      rw [expPrivMap_core] at hEq; subst hEq
      have hadj := (mem_corePrefix_iff_coreAdj hk c d).mp hx
      rcases List.mem_map.mp hadj with ⟨⟨w, rc⟩, hmc, hw⟩
      dsimp only at hw; subst hw
      rcases coreSpec_symm_and_no_dd hk hmc with ⟨rd, hmd, _⟩
      have hmem : expCoreToExpV (k := k) c ∈ corePrefix r k (expCoreToExpV d) :=
        (mem_corePrefix_iff_coreAdj hk d c).mpr (List.mem_map.mpr ⟨(_, rd), hmd, rfl⟩)
      exact List.mem_map.mpr ⟨_, hmem, expPrivMap_core d c⟩
    | inr p =>
      have hxp : x = expPadToExpV p := by
        rw [← (expVEquivSum r k).symm_apply_apply x, hxsum]; rfl
      subst hxp
      rw [expPrivMap_pad] at hEq; subst hEq
      have hany : ((corePrefix r k (expCoreToExpV c)).any fun y => decide (y = expPadToExpV p)) = true :=
        List.any_eq_true.mpr ⟨_, hx, by simp⟩
      simp [expDegPref, hany]
  | inr cp =>
    rcases cp with ⟨c, p⟩
    dsimp [expDegPref] at h
    split_ifs at h with hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · dsimp [expDegPref]; split_ifs <;> simp [expPadMate_involutive p]
      · rcases List.any_eq_true.mp hm with ⟨x, hx, hxe⟩
        have hxeq : x = expPadToExpV p := of_decide_eq_true hxe
        subst hxeq
        exact List.mem_map.mpr ⟨_, hx, expPrivMap_pad c p⟩
    · simp only [List.mem_singleton] at h; subst h
      dsimp [expDegPref]; split_ifs <;> simp [expPadMate_involutive p]

/-- Acceptability graph of the bounded-degree instance. -/
def expDegGraph (r k : ℕ) (hk : 2 ≤ k) : SimpleGraph (ExpDegV r k) :=
  listGraph (expDegPref r k) (expDegPref_irrefl r k hk) (expDegPref_symm r k hk)

instance expDegGraphDecidable (r k : ℕ) (hk : 2 ≤ k) :
    DecidableRel (expDegGraph r k hk).Adj :=
  listGraphDecidable (expDegPref r k) (expDegPref_irrefl r k hk) (expDegPref_symm r k hk)

/-- Strict preference profile of the bounded-degree instance. -/
def expDegProfile (r k : ℕ) (hk : 2 ≤ k) : GraphProfile (expDegGraph r k hk) :=
  listProfile (expDegPref r k) (expDegPref_nodup r k hk)
    (expDegPref_irrefl r k hk) (expDegPref_symm r k hk)

private theorem coreSu_le_four_mul_succ (r k : ℕ) (hk : 2 ≤ k) (c : ExpCore r) :
    coreSu r k (expCoreToExpV c) ≤ 4 * k + 1 := by
  rcases c with n | ⟨i, n⟩ | n
  · cases n <;> simp [expCoreToExpV, coreSu] <;> (try split_ifs) <;> omega
  · cases n <;> simp [expCoreToExpV, coreSu] <;> (try split_ifs) <;> omega
  · cases n <;> simp [expCoreToExpV, coreSu] <;> omega

/-- Every vertex of `expDegGraph r k hk` has degree at most `4 * k`. -/
theorem expDegGraph_degree_le (r k : ℕ) (hk : 2 ≤ k) (u : ExpDegV r k) :
    (expDegGraph r k hk).degree u ≤ 4 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (expDegGraph r k hk).neighborFinset u = (expDegPref r k u).toFinset := by
    ext y; simp [SimpleGraph.mem_neighborFinset, expDegGraph, listGraph]
  rw [hnb, List.toFinset_card_of_nodup (expDegPref_nodup r k hk u)]
  cases u with
  | inl c =>
    simp only [expDegPref, List.length_map, corePrefix, List.length_range]
    have := coreSu_le_four_mul_succ r k hk c
    omega
  | inr cp =>
    rcases cp with ⟨c, p⟩
    dsimp [expDegPref]
    split_ifs <;> simp <;> omega

/-- Reachable structural invariant on `ExpV r k`: padding pairs stay matched to their mates,
every matched core vertex is matched to a `CoreAdj` neighbor, and there is a unique single
core vertex. -/
structure CoreInv (r k : ℕ) (μ : Matching (ExpV r k)) : Prop where
  pad : ∀ (j : Fin (2 * k + 1)) (b : Bool), μ.val (.pad j b) = .pad j (!b)
  core : ∀ u, isPad u = false → μ.val u ≠ u → CoreAdj r k u (μ.val u)
  sing : ∃ τ : ExpV r k, isPad τ = false ∧ μ.val τ = τ ∧ ∀ u, μ.val u = u → u = τ

private theorem coreAdj_not_pad {r k : ℕ} (hk : 2 ≤ k) {u v : ExpV r k}
    (hu : isPad u = false) (h : CoreAdj r k u v) : isPad v = false := by
  rcases List.mem_map.mp h with ⟨⟨w, rw_⟩, hmw, hw⟩
  dsimp only at hw; subst hw
  exact ((validSpec_core r k hk u hu).mem_core (w, rw_) hmw).1

private theorem coreAdj_symm {r k : ℕ} (hk : 2 ≤ k) {u v : ExpV r k}
    (h : CoreAdj r k u v) : CoreAdj r k v u := by
  rcases List.mem_map.mp h with ⟨⟨w, rw_⟩, hmw, hw⟩
  dsimp only at hw; subst hw
  rcases coreSpec_symm_and_no_dd hk hmw with ⟨rv, hmv, _⟩
  exact List.mem_map.mpr ⟨(u, rv), hmv, rfl⟩

private theorem coreInv_expStart (r k : ℕ) : CoreInv r k (expStart r k) := by
  refine ⟨fun j b => rfl, ?_, ⟨.b0 .t0, rfl, rfl, ?_⟩⟩
  · intro u hu hne
    change CoreAdj r k u (expStartFun r k u)
    cases u with
    | b0 n =>
      cases n <;> try (exfalso; exact hne rfl)
      all_goals simp only [expStartFun, CoreAdj, coreSpec, List.mem_map, Prod.exists]
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, 2 * k + 1, by simp, rfl⟩
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, 2 * k + 1, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · split_ifs <;> [exact ⟨_, k + 2, by simp, rfl⟩; exact ⟨_, k + 1, by simp, rfl⟩]
      · exact ⟨_, 1, by simp, rfl⟩
    | up i n =>
      cases n
      all_goals simp only [expStartFun, CoreAdj, coreSpec, List.mem_map, Prod.exists]
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · exact ⟨_, 2 * k + 2, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, 2 * k + 1, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · split_ifs <;> [exact ⟨_, k + 2, by simp, rfl⟩; exact ⟨_, k + 1, by simp, rfl⟩]
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · exact ⟨_, 1, by simp, rfl⟩
    | top n =>
      cases n
      all_goals simp only [expStartFun, CoreAdj, coreSpec, List.mem_map, Prod.exists]
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · exact ⟨_, 1, by simp, rfl⟩
      · exact ⟨_, k + 1, by simp, rfl⟩
      · exact ⟨_, 1, by simp, rfl⟩
    | pad _ _ => simp [isPad] at hu
  · intro u hu
    change expStartFun r k u = u at hu
    cases u with
    | b0 n =>
      cases n
      · rfl
      all_goals simp [expStartFun, nextL] at hu
      split_ifs at hu
    | up i n =>
      cases n <;> simp [expStartFun, prevU, nextL] at hu
      all_goals (split_ifs at hu; simp at hu)
    | top n =>
      cases n <;> simp [expStartFun, lastU] at hu
      split_ifs at hu
    | pad j b =>
      simp [expStartFun] at hu

private theorem coreInv_blockingMove {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) {a b : ExpV r k}
    (hbp : IsKBlockingPair ⊤ (expProfile r k hk).rank k μ a b) :
    CoreInv r k (blockingMove μ hbp.1 hbp.2.1) := by
  rcases hInv.sing with ⟨τ, hτ_core, hτ_s, hτ_uniq⟩
  have hact := single_active_blocking hk hInv.pad hInv.core hτ_uniq hbp
  have hstep_one : ∀ {y : ExpV r k} (hτy : τ ≠ y) (hne : μ.val τ ≠ y),
      CoreAdj r k τ y → CoreInv r k (blockingMove μ hτy hne) := by
    intro y hτy hne hadj
    have hy_core : isPad y = false := coreAdj_not_pad hk hτ_core hadj
    have hy_ns : μ.val y ≠ y := fun hs => hτy (hτ_uniq y hs).symm
    have hzy_core : isPad (μ.val y) = false := coreAdj_not_pad hk hy_core (hInv.core y hy_core hy_ns)
    have hzy_ne_τ : μ.val y ≠ τ := fun h => by
      have := congrArg μ.val h; rw [μ.prop y, hτ_s] at this; exact hτy this.symm
    have hzy_ne_y : μ.val y ≠ y := hy_ns
    have hbm_apply : ∀ u, (blockingMove μ hτy hne).val u =
        if u = τ then y else if u = y then τ else if u = μ.val y then μ.val y else μ.val u := by
      intro u
      change blockingMoveFun μ τ y u = _
      unfold blockingMoveFun
      rw [hτ_s]
      by_cases huτ : u = τ
      · simp [huτ]
      · by_cases huy : u = y
        · simp [huy, hτy.symm]
        · by_cases huz : u = μ.val y
          · simp [huz]
          · simp [huτ, huy, huz]
    refine ⟨?_, ?_, ⟨μ.val y, hzy_core, ?_, ?_⟩⟩
    · intro j c
      rw [hbm_apply]
      have h1 : ExpV.pad j c ≠ τ := fun h => by rw [← h] at hτ_core; simp [isPad] at hτ_core
      have h2 : ExpV.pad j c ≠ y := fun h => by rw [← h] at hy_core; simp [isPad] at hy_core
      have h3 : ExpV.pad j c ≠ μ.val y := fun h => by rw [← h] at hzy_core; simp [isPad] at hzy_core
      simp [h1, h2, h3, hInv.pad j c]
    · intro u hu hmu
      rw [hbm_apply] at hmu ⊢
      by_cases huτ : u = τ
      · subst huτ; simp only [↓reduceIte]; exact hadj
      · by_cases huy : u = y
        · subst huy; simp only [huτ, ↓reduceIte]; exact coreAdj_symm hk hadj
        · by_cases huz : u = μ.val y
          · subst huz; simp [huτ, huy] at hmu
          · simp only [huτ, huy, huz, ↓reduceIte] at hmu ⊢
            exact hInv.core u hu hmu
    · rw [hbm_apply]; simp [hzy_ne_τ, hzy_ne_y]
    · intro u hu
      rw [hbm_apply] at hu
      by_cases huτ : u = τ
      · subst huτ; simp only [↓reduceIte] at hu; exact absurd hu.symm hτy
      · by_cases huy : u = y
        · subst huy; simp only [huτ, ↓reduceIte] at hu; exact absurd hu hτy
        · by_cases huz : u = μ.val y
          · exact huz
          · simp only [huτ, huy, huz, ↓reduceIte] at hu
            exact absurd (hτ_uniq u hu) huτ
  rcases hact with ⟨rfl, hadj, _⟩ | ⟨rfl, hadj, _⟩
  · exact hstep_one hbp.1 hbp.2.1 hadj
  · have hsymm : blockingMove μ hbp.1 hbp.2.1 =
        blockingMove μ hbp.1.symm (fun h => hbp.2.1 (by rw [← h, μ.prop])) := by
      apply Subtype.ext; apply Equiv.ext; intro u
      change blockingMoveFun μ a b u = blockingMoveFun μ b a u
      unfold blockingMoveFun
      have hab : a ≠ b := hbp.1
      split_ifs <;> simp_all
    rw [hsymm]
    exact hstep_one hbp.1.symm _ hadj

private theorem coreInv_step {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) (hs : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    CoreInv r k μ' := by
  rcases hs with ⟨_, a, b, hbp, rfl⟩
  exact coreInv_blockingMove hk hInv hbp

/-- Lift a matching on `ExpV r k` to `ExpDegV r k` by pairing every private pad with its mate. -/
def liftExpFun {r k : ℕ} (μ : Matching (ExpV r k)) : ExpDegV r k → ExpDegV r k
  | .inl c =>
      match expVEquivSum r k (μ.val (expCoreToExpV c)) with
      | .inl d => .inl d
      | .inr _ => .inl c
  | .inr (c, p) => .inr (c, expPadMate p)

private theorem liftExpFun_involutive {r k : ℕ} (μ : Matching (ExpV r k)) :
    Function.Involutive (liftExpFun μ) := by
  intro x
  cases x with
  | inl c =>
    dsimp [liftExpFun]
    cases h : expVEquivSum r k (μ.val (expCoreToExpV c)) with
    | inl d =>
      dsimp [liftExpFun]
      have hμ : μ.val (expCoreToExpV c) = expCoreToExpV d := by
        rw [← (expVEquivSum r k).symm_apply_apply (μ.val _), h]; rfl
      have hμ' : μ.val (expCoreToExpV d) = expCoreToExpV c := by rw [← hμ, μ.prop]
      have hc : expVEquivSum r k (expCoreToExpV c) = .inl c :=
        (expVEquivSum r k).apply_symm_apply (.inl c)
      rw [hμ', hc]
    | inr p =>
      dsimp [liftExpFun]
      rw [h]
  | inr cp =>
    rcases cp with ⟨c, p⟩
    change Sum.inr (c, expPadMate (expPadMate p)) = Sum.inr (c, p)
    rw [expPadMate_involutive p]

/-- Lift a matching on `ExpV r k` to `Matching (ExpDegV r k)`. -/
def liftExpMatching {r k : ℕ} (μ : Matching (ExpV r k)) : Matching (ExpDegV r k) :=
  ⟨⟨liftExpFun μ, liftExpFun μ, liftExpFun_involutive μ, liftExpFun_involutive μ⟩,
    liftExpFun_involutive μ⟩

/-- Start matching of the bounded-degree instance. -/
def expDegStart (r k : ℕ) : Matching (ExpDegV r k) :=
  liftExpMatching (expStart r k)

/-- Project a matching on `ExpDegV r k` back to `ExpV r k`, pairing shared pads with mates. -/
def projExpFun {r k : ℕ} (ν : Matching (ExpDegV r k)) : ExpV r k → ExpV r k := fun x =>
  match expVEquivSum r k x with
  | .inl c =>
      match ν.val (.inl c) with
      | .inl d => expCoreToExpV d
      | .inr _ => expCoreToExpV c
  | .inr p => expPadToExpV (expPadMate p)

private theorem projExpFun_involutive {r k : ℕ} (ν : Matching (ExpDegV r k)) :
    Function.Involutive (projExpFun ν) := by
  intro x
  cases hx : expVEquivSum r k x with
  | inl c =>
    have hx' : x = expCoreToExpV c := by rw [← (expVEquivSum r k).symm_apply_apply x, hx]; rfl
    have h1 : projExpFun ν x = match ν.val (.inl c) with | .inl d => expCoreToExpV d | .inr _ => expCoreToExpV c := by
      unfold projExpFun; rw [hx]
    rw [h1]
    cases hν : ν.val (.inl c) with
    | inl d =>
      dsimp only
      unfold projExpFun
      have hd : expVEquivSum r k (expCoreToExpV d) = .inl d :=
        (expVEquivSum r k).apply_symm_apply (.inl d)
      have hν' : ν.val (.inl d) = .inl c := by rw [← hν, ν.prop]
      rw [hd]; dsimp only; rw [hν']; exact hx'.symm
    | inr cp =>
      dsimp only
      unfold projExpFun
      have hc : expVEquivSum r k (expCoreToExpV c) = .inl c :=
        (expVEquivSum r k).apply_symm_apply (.inl c)
      rw [hc]; dsimp only; rw [hν]; exact hx'.symm
  | inr p =>
    have hx' : x = expPadToExpV p := by rw [← (expVEquivSum r k).symm_apply_apply x, hx]; rfl
    have h1 : projExpFun ν x = expPadToExpV (expPadMate p) := by unfold projExpFun; rw [hx]
    rw [h1]
    unfold projExpFun
    have hp : expVEquivSum r k (expPadToExpV (expPadMate p)) = .inr (expPadMate p) :=
      (expVEquivSum r k).apply_symm_apply (.inr (expPadMate p))
    rw [hp]; dsimp only; rw [expPadMate_involutive, ← hx']

/-- Project a matching on `ExpDegV r k` to `Matching (ExpV r k)`. -/
def projExpMatching {r k : ℕ} (ν : Matching (ExpDegV r k)) : Matching (ExpV r k) :=
  ⟨⟨projExpFun ν, projExpFun ν, projExpFun_involutive ν, projExpFun_involutive ν⟩,
    projExpFun_involutive ν⟩

private theorem liftExpMatching_inl_of_core {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) (c : ExpCore r) :
    ∃ d : ExpCore r, μ.val (expCoreToExpV c) = expCoreToExpV d ∧
      (liftExpMatching μ).val (.inl c) = .inl d := by
  have hc := isPad_expCoreToExpV (k := k) c
  have hmp : isPad (μ.val (expCoreToExpV c)) = false := by
    by_cases heq : μ.val (expCoreToExpV c) = expCoreToExpV c
    · rw [heq]; exact hc
    · exact coreAdj_not_pad hk hc (hInv.core _ hc heq)
  cases hs : expVEquivSum r k (μ.val (expCoreToExpV c)) with
  | inl d =>
    have hμ : μ.val (expCoreToExpV c) = expCoreToExpV d := by
      rw [← (expVEquivSum r k).symm_apply_apply (μ.val _), hs]; rfl
    refine ⟨d, hμ, ?_⟩
    change liftExpFun μ (.inl c) = .inl d
    simp [liftExpFun, hs]
  | inr p =>
    have hμ : μ.val (expCoreToExpV c) = expPadToExpV p := by
      rw [← (expVEquivSum r k).symm_apply_apply (μ.val _), hs]; rfl
    rw [hμ] at hmp; simp [expPadToExpV, isPad] at hmp

private theorem isAcceptable_liftExpMatching {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) :
    IsAcceptable (expDegGraph r k hk) (liftExpMatching μ) := by
  intro u
  cases u with
  | inl c =>
    rcases liftExpMatching_inl_of_core hk hInv c with ⟨d, hμd, hld⟩
    rw [hld]
    by_cases hcd : d = c
    · exact Or.inl (by rw [hcd])
    · right
      have hcd' : expCoreToExpV (k := k) d ≠ expCoreToExpV c := fun h => hcd (expCoreToExpV_injective h)
      have hadj := hInv.core (expCoreToExpV c) (isPad_expCoreToExpV c) (by rw [hμd]; exact hcd')
      rw [hμd] at hadj
      exact List.mem_map.mpr ⟨_, (mem_corePrefix_iff_coreAdj hk c d).mpr hadj, expPrivMap_core c d⟩
  | inr cp =>
    rcases cp with ⟨c, p⟩
    right
    change (.inr (c, expPadMate p) : ExpDegV r k) ∈ expDegPref r k (.inr (c, p))
    dsimp [expDegPref]
    split_ifs <;> simp

/-- `expDegStart r k` is an acceptable matching of `expDegGraph r k hk`. -/
theorem expDegStart_isAcceptable (r k : ℕ) (hk : 2 ≤ k) :
    IsAcceptable (expDegGraph r k hk) (expDegStart r k) :=
  isAcceptable_liftExpMatching hk (coreInv_expStart r k)
private theorem idxOf_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · have hne : f x ≠ f a := fun hEq => h (hf hEq)
      simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne, ih]

private theorem coreSu_pos (r k : ℕ) (c : ExpCore r) : 1 ≤ coreSu r k (expCoreToExpV c) := by
  rcases c with n | ⟨i, n⟩ | n
  · cases n <;> simp [expCoreToExpV, coreSu]; split_ifs <;> omega
  · cases n <;> simp [expCoreToExpV, coreSu]; split_ifs <;> omega
  · cases n <;> simp [expCoreToExpV, coreSu]

private theorem listRank_expDegPref_inl_coreAdj {r k : ℕ} (hk : 2 ≤ k) {c d : ExpCore r}
    (hadj : CoreAdj r k (expCoreToExpV c) (expCoreToExpV d)) :
    listRank (expDegPref r k) (.inl c) (.inl d) =
      listRank (expPref r k) (expCoreToExpV c) (expCoreToExpV d) := by
  have hc : isPad (expCoreToExpV (k := k) c) = false := isPad_expCoreToExpV c
  have hpre : expCoreToExpV (k := k) d ∈ corePrefix r k (expCoreToExpV c) :=
    (mem_corePrefix_iff_coreAdj hk c d).mpr hadj
  have hdeg : (.inl d : ExpDegV r k) ∈ expDegPref r k (.inl c) :=
    List.mem_map.mpr ⟨_, hpre, expPrivMap_core c d⟩
  have hfull : expCoreToExpV (k := k) d ∈ expPref r k (expCoreToExpV c) := by
    rw [expPref_eq_of_not_pad hc]; exact List.mem_append_left _ hpre
  rw [listRank_of_mem _ (expDegPref_irrefl r k hk) hdeg,
    listRank_of_mem _ (expPref_irrefl r k hk) hfull]
  rw [show expDegPref r k (.inl c) = (corePrefix r k (expCoreToExpV c)).map (expPrivMap c) from rfl,
    ← expPrivMap_core c d, idxOf_map_of_injective (expPrivMap_injective c),
    expPref_eq_of_not_pad hc, List.idxOf_append_of_mem hpre]

private theorem listRank_expDegPref_inl_self (r k : ℕ) (c : ExpCore r) :
    listRank (expDegPref r k) (.inl c) (.inl c) = coreSu r k (expCoreToExpV c) := by
  rw [listRank_self]
  have hlen : (expDegPref r k (.inl c)).length = coreSu r k (expCoreToExpV c) - 1 := by
    simp [expDegPref, corePrefix]
  have hpos := coreSu_pos r k c
  omega

private theorem rank_gain_core_iff {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) {c d : ExpCore r}
    (hadj : CoreAdj r k (expCoreToExpV c) (expCoreToExpV d)) :
    listRank (expDegPref r k) (.inl c) (.inl d) + k ≤
      listRank (expDegPref r k) (.inl c) ((liftExpMatching μ).val (.inl c)) ↔
    listRank (expPref r k) (expCoreToExpV c) (expCoreToExpV d) + k ≤
      listRank (expPref r k) (expCoreToExpV c) (μ.val (expCoreToExpV c)) := by
  rw [listRank_expDegPref_inl_coreAdj hk hadj]
  rcases liftExpMatching_inl_of_core hk hInv c with ⟨e, hμe, hle⟩
  rw [hμe, hle]
  by_cases hce : e = c
  · rw [hce, listRank_expDegPref_inl_self, listRank_self]
    rcases List.mem_map.mp hadj with ⟨⟨w, rnk⟩, hmw, hw⟩
    dsimp only at hw; subst hw
    have hr := expRank_of_mem_coreSpec hk (isPad_expCoreToExpV c) hmw
    have hle1 : rnk + k ≤ coreSu r k (expCoreToExpV c) :=
      ((validSpec_core r k hk _ (isPad_expCoreToExpV c)).mem_core (_, rnk) hmw).2.2.2
    have hle2 : coreSu r k (expCoreToExpV c) ≤ (expPref r k (expCoreToExpV c)).length + 1 := by
      rw [expPref_eq_of_not_pad (isPad_expCoreToExpV c), List.length_append]
      have hlen : (corePrefix r k (expCoreToExpV c)).length = coreSu r k (expCoreToExpV c) - 1 := by
        simp [corePrefix]
      have hpos := coreSu_pos r k c
      omega
    rw [hr]; constructor <;> intro _ <;> omega
  · have hne : expCoreToExpV (k := k) e ≠ expCoreToExpV c := fun h => hce (expCoreToExpV_injective h)
    have hadje : CoreAdj r k (expCoreToExpV c) (expCoreToExpV e) := by
      have := hInv.core (expCoreToExpV c) (isPad_expCoreToExpV c) (by rw [hμe]; exact hne)
      rwa [hμe] at this
    rw [listRank_expDegPref_inl_coreAdj hk hadje]

private theorem no_blocking_privPad_left {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (c : ExpCore r) (p : ExpPad k) (v : ExpDegV r k) :
    ¬ IsKBlockingPair (expDegGraph r k hk) (expDegProfile r k hk).rank k
      (liftExpMatching μ) (.inr (c, p)) v := by
  rintro ⟨hadj, _, hr1, _⟩
  have hmv : v ∈ expDegPref r k (.inr (c, p)) := hadj
  have hmate_rank :
      listRank (expDegPref r k) (.inr (c, p)) ((liftExpMatching μ).val (.inr (c, p))) = 1 := by
    change listRank (expDegPref r k) (.inr (c, p)) (.inr (c, expPadMate p)) = 1
    have hmem : (.inr (c, expPadMate p) : ExpDegV r k) ∈ expDegPref r k (.inr (c, p)) := by
      dsimp [expDegPref]; split_ifs <;> simp
    rw [listRank_of_mem _ (expDegPref_irrefl r k hk) hmem]
    dsimp [expDegPref]; split_ifs <;> simp
  have hv_pos : 1 ≤ listRank (expDegPref r k) (.inr (c, p)) v := by
    rw [listRank_of_mem _ (expDegPref_irrefl r k hk) hmv]; omega
  change listRank (expDegPref r k) (.inr (c, p)) v + k ≤
    listRank (expDegPref r k) (.inr (c, p)) ((liftExpMatching μ).val (.inr (c, p))) at hr1
  omega

private theorem isKBlockingPair_liftExp_core_iff {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) (c d : ExpCore r) :
    IsKBlockingPair (expDegGraph r k hk) (expDegProfile r k hk).rank k
      (liftExpMatching μ) (.inl c) (.inl d) ↔
    IsKBlockingPair ⊤ (expProfile r k hk).rank k μ (expCoreToExpV c) (expCoreToExpV d) := by
  constructor
  · rintro ⟨hadj, hne, hr1, hr2⟩
    have hcadj : CoreAdj r k (expCoreToExpV c) (expCoreToExpV d) := by
      rcases List.mem_map.mp hadj with ⟨x, hx, hEq⟩
      have hxEq : x = expCoreToExpV d := expPrivMap_injective c (hEq.trans (expPrivMap_core c d).symm)
      subst hxEq
      exact (mem_corePrefix_iff_coreAdj hk c d).mp hx
    have hcadj' := coreAdj_symm hk hcadj
    have hcd : expCoreToExpV (k := k) c ≠ expCoreToExpV d := by
      intro h; have := (expDegGraph r k hk).ne_of_adj hadj
      exact this (congrArg Sum.inl (expCoreToExpV_injective h))
    rcases liftExpMatching_inl_of_core hk hInv c with ⟨e, hμe, hle⟩
    have hμne : μ.val (expCoreToExpV c) ≠ expCoreToExpV d := by
      rw [hμe]; intro h; exact hne (by rw [hle, expCoreToExpV_injective h])
    exact ⟨hcd, hμne, (rank_gain_core_iff hk hInv hcadj).mp hr1,
      (rank_gain_core_iff hk hInv hcadj').mp hr2⟩
  · intro hbp
    rcases hInv.sing with ⟨τ, _, _, hτ_uniq⟩
    have hcadj : CoreAdj r k (expCoreToExpV c) (expCoreToExpV d) := by
      rcases single_active_blocking hk hInv.pad hInv.core hτ_uniq hbp with ⟨hτ, hc, _⟩ | ⟨hτ, hc, _⟩
      · rw [hτ]; exact hc
      · rw [hτ]; exact coreAdj_symm hk hc
    have hadj : (expDegGraph r k hk).Adj (.inl c) (.inl d) :=
      List.mem_map.mpr ⟨_, (mem_corePrefix_iff_coreAdj hk c d).mpr hcadj, expPrivMap_core c d⟩
    rcases liftExpMatching_inl_of_core hk hInv c with ⟨e, hμe, hle⟩
    have hne : (liftExpMatching μ).val (.inl c) ≠ .inl d := by
      rw [hle]; intro h; exact hbp.2.1 (by rw [hμe]; exact congrArg expCoreToExpV (Sum.inl.inj h))
    exact ⟨hadj, hne, (rank_gain_core_iff hk hInv hcadj).mpr hbp.2.2.1,
      (rank_gain_core_iff hk hInv (coreAdj_symm hk hcadj)).mpr hbp.2.2.2⟩

private theorem isKStable_liftExp_iff {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) :
    IsKStable (expDegGraph r k hk) (expDegProfile r k hk).rank k (liftExpMatching μ) ↔
    IsKStable ⊤ (expProfile r k hk).rank k μ := by
  constructor
  · rintro ⟨_, hnb⟩
    refine ⟨fun u => by by_cases h : μ.val u = u; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
    intro a b hbp
    rcases hInv.sing with ⟨τ, hτ_core, _, hτ_uniq⟩
    have hcore_ab : isPad a = false ∧ isPad b = false := by
      rcases single_active_blocking hk hInv.pad hInv.core hτ_uniq hbp with ⟨rfl, hc, _⟩ | ⟨rfl, hc, _⟩
      · exact ⟨hτ_core, coreAdj_not_pad hk hτ_core hc⟩
      · exact ⟨coreAdj_not_pad hk hτ_core hc, hτ_core⟩
    cases ha : expVEquivSum r k a with
    | inr p =>
      have : a = expPadToExpV p := by rw [← (expVEquivSum r k).symm_apply_apply a, ha]; rfl
      rw [this] at hcore_ab; simp [expPadToExpV, isPad] at hcore_ab
    | inl c =>
      have ha' : a = expCoreToExpV c := by rw [← (expVEquivSum r k).symm_apply_apply a, ha]; rfl
      cases hb : expVEquivSum r k b with
      | inr p =>
        have : b = expPadToExpV p := by rw [← (expVEquivSum r k).symm_apply_apply b, hb]; rfl
        rw [this] at hcore_ab; simp [expPadToExpV, isPad] at hcore_ab
      | inl d =>
        have hb' : b = expCoreToExpV d := by rw [← (expVEquivSum r k).symm_apply_apply b, hb]; rfl
        subst ha'; subst hb'
        exact hnb (.inl c) (.inl d) ((isKBlockingPair_liftExp_core_iff hk hInv c d).mpr hbp)
  · rintro ⟨_, hnb⟩
    refine ⟨isAcceptable_liftExpMatching hk hInv, ?_⟩
    intro u v hbp
    cases u with
    | inr cp => exact no_blocking_privPad_left hk cp.1 cp.2 v hbp
    | inl c =>
      cases v with
      | inr cp =>
        exact no_blocking_privPad_left hk cp.1 cp.2 (.inl c)
          ⟨(expDegGraph r k hk).symm hbp.1,
            fun h => hbp.2.1 (by rw [← h, (liftExpMatching μ).prop]), hbp.2.2.2, hbp.2.2.1⟩
      | inl d =>
        exact hnb _ _ ((isKBlockingPair_liftExp_core_iff hk hInv c d).mp hbp)

private theorem blockingMove_liftExp {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) {c d : ExpCore r}
    (hne : (.inl c : ExpDegV r k) ≠ .inl d)
    (hμ : (liftExpMatching μ).val (.inl c) ≠ .inl d)
    (hne' : expCoreToExpV (k := k) c ≠ expCoreToExpV d)
    (hμ' : μ.val (expCoreToExpV c) ≠ expCoreToExpV d) :
    blockingMove (liftExpMatching μ) hne hμ = liftExpMatching (blockingMove μ hne' hμ') := by
  apply Subtype.ext; apply Equiv.ext; intro u
  rcases liftExpMatching_inl_of_core hk hInv c with ⟨ec, hμc, hlc⟩
  rcases liftExpMatching_inl_of_core hk hInv d with ⟨ed, hμd, hld⟩
  cases u with
  | inr cp =>
    rcases cp with ⟨x, p⟩
    change blockingMoveFun (liftExpMatching μ) (.inl c) (.inl d) (.inr (x, p)) = .inr (x, expPadMate p)
    unfold blockingMoveFun
    simp [hlc, hld]; rfl
  | inl x =>
    rcases liftExpMatching_inl_of_core hk hInv x with ⟨ex, hμx, hlx⟩
    change blockingMoveFun (liftExpMatching μ) (.inl c) (.inl d) (.inl x) =
      liftExpFun (blockingMove μ hne' hμ') (.inl x)
    unfold blockingMoveFun liftExpFun
    change _ = match expVEquivSum r k (blockingMoveFun μ (expCoreToExpV c) (expCoreToExpV d) (expCoreToExpV x)) with
      | .inl y => (Sum.inl y : ExpDegV r k) | .inr _ => Sum.inl x
    unfold blockingMoveFun
    rw [hlc, hld, hlx, hμc, hμd, hμx]
    have hES : ∀ y : ExpCore r, expVEquivSum r k (expCoreToExpV y) = .inl y :=
      fun y => (expVEquivSum r k).apply_symm_apply (.inl y)
    by_cases hxc : x = c
    · subst hxc; simp [hES]
    · have hxc' : expCoreToExpV (k := k) x ≠ expCoreToExpV c := fun h => hxc (expCoreToExpV_injective h)
      by_cases hxd : x = d
      · subst hxd; simp [hxc, hxc', hES]
      · have hxd' : expCoreToExpV (k := k) x ≠ expCoreToExpV d := fun h => hxd (expCoreToExpV_injective h)
        by_cases hxec : x = ec
        · subst hxec; simp [hxc, hxd, hxc', hxd', hES]
        · have hxec' : expCoreToExpV (k := k) x ≠ expCoreToExpV ec := fun h => hxec (expCoreToExpV_injective h)
          by_cases hxed : x = ed
          · subst hxed; simp [hxc, hxd, hxec, hxc', hxd', hxec', hES]
          · have hxed' : expCoreToExpV (k := k) x ≠ expCoreToExpV ed := fun h => hxed (expCoreToExpV_injective h)
            simp [hxc, hxd, hxec, hxed, hxc', hxd', hxec', hxed', hES]
private theorem proj_liftExp {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) :
    projExpMatching (liftExpMatching μ) = μ := by
  apply Subtype.ext; apply Equiv.ext; intro x
  change projExpFun (liftExpMatching μ) x = μ.val x
  unfold projExpFun
  cases hx : expVEquivSum r k x with
  | inl c =>
    have hx' : x = expCoreToExpV c := by rw [← (expVEquivSum r k).symm_apply_apply x, hx]; rfl
    rcases liftExpMatching_inl_of_core hk hInv c with ⟨d, hμd, hld⟩
    dsimp only; rw [hld, hx', hμd]
  | inr p =>
    have hx' : x = expPadToExpV p := by rw [← (expVEquivSum r k).symm_apply_apply x, hx]; rfl
    rcases p with ⟨j, b⟩
    dsimp only; rw [hx']; exact (hInv.pad j b).symm

private theorem kBlockingStep_liftExp {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) (hs : KBlockingStep ⊤ (expProfile r k hk).rank k μ μ') :
    CoreInv r k μ' ∧
      KBlockingStep (expDegGraph r k hk) (expDegProfile r k hk).rank k
        (liftExpMatching μ) (liftExpMatching μ') := by
  rcases hs with ⟨_, a, b, hbp, rfl⟩
  refine ⟨coreInv_blockingMove hk hInv hbp, isAcceptable_liftExpMatching hk hInv, ?_⟩
  rcases hInv.sing with ⟨τ, hτ_core, _, hτ_uniq⟩
  have hcore_ab : isPad a = false ∧ isPad b = false := by
    rcases single_active_blocking hk hInv.pad hInv.core hτ_uniq hbp with ⟨rfl, hc, _⟩ | ⟨rfl, hc, _⟩
    · exact ⟨hτ_core, coreAdj_not_pad hk hτ_core hc⟩
    · exact ⟨coreAdj_not_pad hk hτ_core hc, hτ_core⟩
  cases ha : expVEquivSum r k a with
  | inr p =>
    have : a = expPadToExpV p := by rw [← (expVEquivSum r k).symm_apply_apply a, ha]; rfl
    rw [this] at hcore_ab; simp [expPadToExpV, isPad] at hcore_ab
  | inl c =>
    have ha' : a = expCoreToExpV c := by rw [← (expVEquivSum r k).symm_apply_apply a, ha]; rfl
    cases hb : expVEquivSum r k b with
    | inr p =>
      have : b = expPadToExpV p := by rw [← (expVEquivSum r k).symm_apply_apply b, hb]; rfl
      rw [this] at hcore_ab; simp [expPadToExpV, isPad] at hcore_ab
    | inl d =>
      have hb' : b = expCoreToExpV d := by rw [← (expVEquivSum r k).symm_apply_apply b, hb]; rfl
      subst ha'; subst hb'
      have hbp' := (isKBlockingPair_liftExp_core_iff hk hInv c d).mpr hbp
      exact ⟨.inl c, .inl d, hbp', (blockingMove_liftExp hk hInv _ _ _ _).symm⟩

private theorem kReachable_liftExp {r k : ℕ} (hk : 2 ≤ k) {μ μ' : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) (hr : KReachable ⊤ (expProfile r k hk).rank k μ μ') :
    CoreInv r k μ' ∧
      KReachable (expDegGraph r k hk) (expDegProfile r k hk).rank k
        (liftExpMatching μ) (liftExpMatching μ') := by
  induction hr with
  | refl => exact ⟨hInv, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    rcases kBlockingStep_liftExp hk ih.1 hstep with ⟨hInv', hstep'⟩
    exact ⟨hInv', Relation.ReflTransGen.tail ih.2 hstep'⟩

/-- Some `k`-stable matching is reachable from `expDegStart r k`. -/
theorem exists_expDeg_kStable_reachable_succ (r k : ℕ) (hk : 2 ≤ k) :
    ∃ ν', KReachable (expDegGraph r k hk) (expDegProfile r k hk).rank k (expDegStart r k) ν' ∧
      IsKStable (expDegGraph r k hk) (expDegProfile r k hk).rank k ν' := by
  rcases exists_kStable_reachable_succ r k hk with ⟨μ', hreach, hstab⟩
  rcases kReachable_liftExp hk (coreInv_expStart r k) hreach with ⟨hInv', hreach'⟩
  exact ⟨liftExpMatching μ', hreach', (isKStable_liftExp_iff hk hInv').mpr hstab⟩

private theorem kBlockingStep_of_liftExp {r k : ℕ} (hk : 2 ≤ k) {μ : Matching (ExpV r k)}
    (hInv : CoreInv r k μ) {ν' : Matching (ExpDegV r k)}
    (hs : KBlockingStep (expDegGraph r k hk) (expDegProfile r k hk).rank k
      (liftExpMatching μ) ν') :
    ∃ μ', CoreInv r k μ' ∧ ν' = liftExpMatching μ' ∧
      KBlockingStep ⊤ (expProfile r k hk).rank k μ μ' := by
  rcases hs with ⟨_, u, v, hbp, rfl⟩
  cases u with
  | inr cp => exact absurd hbp (no_blocking_privPad_left hk cp.1 cp.2 v)
  | inl c =>
    cases v with
    | inr cp =>
      exact absurd ⟨(expDegGraph r k hk).symm hbp.1,
        fun h => hbp.2.1 (by rw [← h, (liftExpMatching μ).prop]), hbp.2.2.2, hbp.2.2.1⟩
        (no_blocking_privPad_left hk cp.1 cp.2 (.inl c))
    | inl d =>
      have hbp' := (isKBlockingPair_liftExp_core_iff hk hInv c d).mp hbp
      refine ⟨blockingMove μ hbp'.1 hbp'.2.1, coreInv_blockingMove hk hInv hbp',
        blockingMove_liftExp hk hInv _ _ _ _,
        ⟨fun x => by by_cases h : μ.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h),
          expCoreToExpV c, expCoreToExpV d, hbp', rfl⟩⟩

/-- Every `k`-dynamics from `expDegStart r k` to a `k`-stable matching has length at least
`4 * 2 ^ (r + 1)`. -/
theorem expDeg_le_length_of_dynamics_to_kStable_succ (r k : ℕ) (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (ExpDegV r k)) :
    IsKDynamics (expDegGraph r k hk) (expDegProfile r k hk).rank k σ →
      σ 0 = expDegStart r k →
      IsKStable (expDegGraph r k hk) (expDegProfile r k hk).rank k (σ (Fin.last h)) →
      4 * 2 ^ (r + 1) ≤ h := by
  intro hdyn h0 hstab
  let τ : Fin (h + 1) → Matching (ExpV r k) := fun t => projExpMatching (σ t)
  have hinv_lift : ∀ t : Fin (h + 1), CoreInv r k (τ t) ∧ σ t = liftExpMatching (τ t) := by
    intro ⟨t, ht⟩
    induction t with
    | zero =>
      have hσ0 : σ ⟨0, ht⟩ = liftExpMatching (expStart r k) := h0
      have hτ0 : τ ⟨0, ht⟩ = expStart r k := by
        dsimp [τ]; rw [h0]; exact proj_liftExp hk (coreInv_expStart r k)
      rw [hτ0]; exact ⟨coreInv_expStart r k, hσ0⟩
    | succ t ih =>
      have hprev := ih (by omega)
      have hstep := hdyn.2 ⟨t, by omega⟩
      have hcast : (⟨t, by omega⟩ : Fin h).castSucc = ⟨t, by omega⟩ := rfl
      have hsucc : (⟨t, by omega⟩ : Fin h).succ = ⟨t + 1, ht⟩ := rfl
      rw [hcast, hsucc, hprev.2] at hstep
      rcases kBlockingStep_of_liftExp hk hprev.1 hstep with ⟨μ', hInv', hν', _⟩
      have hτ' : τ ⟨t + 1, ht⟩ = μ' := by dsimp [τ]; rw [hν', proj_liftExp hk hInv']
      rw [hτ']; exact ⟨hInv', hν'⟩
  have hτ0 : τ 0 = expStart r k := by
    dsimp [τ]; rw [h0]; exact proj_liftExp hk (coreInv_expStart r k)
  have hτdyn : IsKDynamics ⊤ (expProfile r k hk).rank k τ := by
    refine ⟨fun x => by by_cases h : (τ 0).val x = x; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
    intro t
    have hprev := hinv_lift t.castSucc
    have hstep := hdyn.2 t
    rw [hprev.2] at hstep
    rcases kBlockingStep_of_liftExp hk hprev.1 hstep with ⟨μ', hInv', hν', hstep'⟩
    have hτ' : τ t.succ = μ' := by dsimp [τ]; rw [hν', proj_liftExp hk hInv']
    rwa [hτ']
  have hτstab : IsKStable ⊤ (expProfile r k hk).rank k (τ (Fin.last h)) := by
    have hlast := hinv_lift (Fin.last h)
    rw [hlast.2] at hstab
    exact (isKStable_liftExp_iff hk hlast.1).mp hstab
  exact exp_le_length_of_dynamics_to_kStable_succ r k hk h τ hτdyn hτ0 hτstab
private def mapMatching {α β : Type*} (e : α ≃ β) (μ : Matching α) : Matching β :=
  ⟨e.symm.trans (μ.val.trans e), fun y => by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [μ.prop (e.symm y), e.apply_symm_apply]⟩

private theorem mapMatching_apply {α β : Type*} (e : α ≃ β) (μ : Matching α) (x : α) :
    (mapMatching e μ).val (e x) = e (μ.val x) := by
  simp [mapMatching]

private theorem mapMatching_symm_apply {α β : Type*} (e : α ≃ β) (μ : Matching α) :
    mapMatching e.symm (mapMatching e μ) = μ := by
  apply Subtype.ext; apply Equiv.ext; intro x
  simp [mapMatching]

private theorem mapMatching_apply_symm {α β : Type*} (e : α ≃ β) (μ : Matching β) :
    mapMatching e (mapMatching e.symm μ) = μ := by
  apply Subtype.ext; apply Equiv.ext; intro y
  simp [mapMatching]

private theorem comapGraph_degree_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} [DecidableRel G.Adj] (e : β ≃ α)
    [DecidableRel (SimpleGraph.comap e G).Adj] (i : β) :
    (SimpleGraph.comap e G).degree i = G.degree (e i) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
  · intro j hj
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact e.injective h
  · intro y hy
    simp only [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, e.apply_symm_apply]
    exact hy

private def comapProfile {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (e : β ≃ α)
    [DecidableRel (SimpleGraph.comap e G).Adj] :
    GraphProfile (SimpleGraph.comap e G) where
  rank i j := p.rank (e i) (e j)
  rank_pos i j h := p.rank_pos (e i) (e j) h
  rank_le i j h := by rw [comapGraph_degree_eq e i]; exact p.rank_le (e i) (e j) h
  rank_inj i j j' h h' heq := e.injective (p.rank_inj (e i) (e j) (e j') h h' heq)
  rank_self i := by rw [comapGraph_degree_eq e i]; exact p.rank_self (e i)

private theorem mapMatching_isAcceptable_iff {α β : Type*}
    {G : SimpleGraph α} (e : β ≃ α) (μ : Matching β) :
    IsAcceptable (SimpleGraph.comap e G) μ ↔ IsAcceptable G (mapMatching e μ) := by
  constructor
  · intro h y
    rcases h (e.symm y) with hs | hadj
    · left; change e (μ.val (e.symm y)) = y; rw [hs, e.apply_symm_apply]
    · right
      have h1 : (mapMatching e μ).val y = e (μ.val (e.symm y)) := rfl
      rw [h1]; simpa [SimpleGraph.comap_adj] using hadj
  · intro h x
    rcases h (e x) with hs | hadj
    · left; rw [mapMatching_apply] at hs; exact e.injective hs
    · right; rw [mapMatching_apply] at hadj; exact hadj

private theorem mapMatching_isKBlockingPair_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (e : β ≃ α)
    [DecidableRel (SimpleGraph.comap e G).Adj] (k : ℕ) (μ : Matching β) (i j : β) :
    IsKBlockingPair (SimpleGraph.comap e G) (comapProfile p e).rank k μ i j ↔
      IsKBlockingPair G p.rank k (mapMatching e μ) (e i) (e j) := by
  simp only [IsKBlockingPair, SimpleGraph.comap_adj, comapProfile, mapMatching_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun h => h2 (e.injective h), h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun h => h2 (congrArg e h), h3, h4⟩

private theorem mapMatching_isKStable_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (e : β ≃ α)
    [DecidableRel (SimpleGraph.comap e G).Adj] (k : ℕ) (μ : Matching β) :
    IsKStable (SimpleGraph.comap e G) (comapProfile p e).rank k μ ↔
      IsKStable G p.rank k (mapMatching e μ) := by
  constructor
  · rintro ⟨hacc, hnb⟩
    refine ⟨(mapMatching_isAcceptable_iff e μ).mp hacc, fun a b hbp => ?_⟩
    have hbp' : IsKBlockingPair G p.rank k (mapMatching e μ) (e (e.symm a)) (e (e.symm b)) := by
      simpa using hbp
    exact hnb (e.symm a) (e.symm b) ((mapMatching_isKBlockingPair_iff p e k μ _ _).mpr hbp')
  · rintro ⟨hacc, hnb⟩
    exact ⟨(mapMatching_isAcceptable_iff e μ).mpr hacc, fun i j hbp =>
      hnb (e i) (e j) ((mapMatching_isKBlockingPair_iff p e k μ i j).mp hbp)⟩

private theorem mapMatching_blockingMove {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (μ : Matching β) {i j : β}
    (hij : i ≠ j) (hμ : μ.val i ≠ j)
    (hij' : e i ≠ e j) (hμ' : (mapMatching e μ).val (e i) ≠ e j) :
    mapMatching e (blockingMove μ hij hμ) = blockingMove (mapMatching e μ) hij' hμ' := by
  apply Subtype.ext; apply Equiv.ext; intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [mapMatching_apply]
  change e (blockingMoveFun μ i j x) = blockingMoveFun (mapMatching e μ) (e i) (e j) (e x)
  unfold blockingMoveFun
  rw [mapMatching_apply, mapMatching_apply, mapMatching_apply]
  by_cases h1 : x = i
  · subst h1; simp
  · by_cases h2 : x = j
    · subst h2; simp [h1, e.injective.ne h1]
    · by_cases h3 : x = μ.val i
      · subst h3; simp [h1, h2, e.injective.ne h1, e.injective.ne h2]
      · by_cases h4 : x = μ.val j
        · subst h4; simp [h1, h2, h3, e.injective.ne h1, e.injective.ne h2, e.injective.ne h3]
        · simp [h1, h2, h3, h4, e.injective.ne h1, e.injective.ne h2, e.injective.ne h3,
            e.injective.ne h4]

private theorem mapMatching_kStep_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (e : β ≃ α)
    [DecidableRel (SimpleGraph.comap e G).Adj] (k : ℕ) (μ μ' : Matching β) :
    KBlockingStep (SimpleGraph.comap e G) (comapProfile p e).rank k μ μ' ↔
      KBlockingStep G p.rank k (mapMatching e μ) (mapMatching e μ') := by
  constructor
  · rintro ⟨hacc, i, j, hbp, rfl⟩
    have hbp' := (mapMatching_isKBlockingPair_iff p e k μ i j).mp hbp
    exact ⟨(mapMatching_isAcceptable_iff e μ).mp hacc, e i, e j, hbp',
      mapMatching_blockingMove e μ _ _ _ _⟩
  · rintro ⟨hacc, a, b, hbp, hEq⟩
    have hbp' : IsKBlockingPair (SimpleGraph.comap e G) (comapProfile p e).rank k μ
        (e.symm a) (e.symm b) := by
      rw [mapMatching_isKBlockingPair_iff p e k μ]
      simpa using hbp
    refine ⟨(mapMatching_isAcceptable_iff e μ).mpr hacc, e.symm a, e.symm b, hbp', ?_⟩
    have hbm := mapMatching_blockingMove e μ
      ((SimpleGraph.comap e G).ne_of_adj hbp'.1) hbp'.2.1
      (by simpa using G.ne_of_adj hbp.1) (by simpa [mapMatching_apply] using hbp.2.1)
    have hbm' : mapMatching e μ' = mapMatching e (blockingMove μ ((SimpleGraph.comap e G).ne_of_adj hbp'.1) hbp'.2.1) := by
      rw [hEq, hbm]; apply Subtype.ext; apply Equiv.ext; intro y
      change blockingMoveFun (mapMatching e μ) a b y =
        blockingMoveFun (mapMatching e μ) (e (e.symm a)) (e (e.symm b)) y
      simp
    have hinv := congrArg (mapMatching e.symm) hbm'
    rwa [mapMatching_symm_apply, mapMatching_symm_apply] at hinv

private theorem mapMatching_kReachable {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (e : β ≃ α)
    [DecidableRel (SimpleGraph.comap e G).Adj] (k : ℕ) {μ₁ μ₂ : Matching α}
    (hr : KReachable G p.rank k μ₁ μ₂) :
    KReachable (SimpleGraph.comap e G) (comapProfile p e).rank k
      (mapMatching e.symm μ₁) (mapMatching e.symm μ₂) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail μa μb _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ((mapMatching_kStep_iff p e k _ _).mpr ?_)
    rwa [mapMatching_apply_symm e μa, mapMatching_apply_symm e μb]

private theorem exists_bounded_degree_exp_of_card (r k N : ℕ) (hk : 2 ≤ k)
    (hN : Fintype.card (ExpDegV r k) = N) :
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching (Fin N)),
      (∀ v, G.degree v ≤ 4 * k) ∧
      IsAcceptable G μ₀ ∧
      (∃ μ', KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin N)),
        IsKDynamics G p.rank k σ → σ 0 = μ₀ →
          IsKStable G p.rank k (σ (Fin.last h)) → 4 * 2 ^ (r + 1) ≤ h) := by
  subst hN
  let e : Fin (Fintype.card (ExpDegV r k)) ≃ ExpDegV r k := (Fintype.equivFin (ExpDegV r k)).symm
  let G : SimpleGraph (Fin (Fintype.card (ExpDegV r k))) := SimpleGraph.comap e (expDegGraph r k hk)
  letI : DecidableRel G.Adj := fun i j =>
    inferInstanceAs (Decidable ((expDegGraph r k hk).Adj (e i) (e j)))
  let p : GraphProfile G := comapProfile (expDegProfile r k hk) e
  let μ₀ : Matching (Fin (Fintype.card (ExpDegV r k))) := mapMatching e.symm (expDegStart r k)
  refine ⟨G, inferInstance, p, μ₀, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [comapGraph_degree_eq e v]
    exact expDegGraph_degree_le r k hk (e v)
  · rw [mapMatching_isAcceptable_iff e μ₀, mapMatching_apply_symm e (expDegStart r k)]
    exact expDegStart_isAcceptable r k hk
  · rcases exists_expDeg_kStable_reachable_succ r k hk with ⟨ν', hreach, hstab⟩
    refine ⟨mapMatching e.symm ν', mapMatching_kReachable (expDegProfile r k hk) e k hreach,
      (mapMatching_isKStable_iff (expDegProfile r k hk) e k _).mpr ?_⟩
    rwa [mapMatching_apply_symm e ν']
  · intro h σ hdyn h0 hstab
    let σ' : Fin (h + 1) → Matching (ExpDegV r k) := fun t => mapMatching e (σ t)
    have hdyn' : IsKDynamics (expDegGraph r k hk) (expDegProfile r k hk).rank k σ' :=
      ⟨(mapMatching_isAcceptable_iff e (σ 0)).mp hdyn.1, fun t =>
        (mapMatching_kStep_iff (expDegProfile r k hk) e k (σ t.castSucc) (σ t.succ)).mp (hdyn.2 t)⟩
    have h0' : σ' 0 = expDegStart r k := by
      dsimp only [σ']; rw [h0]; exact mapMatching_apply_symm e (expDegStart r k)
    have hstab' : IsKStable (expDegGraph r k hk) (expDegProfile r k hk).rank k (σ' (Fin.last h)) :=
      (mapMatching_isKStable_iff (expDegProfile r k hk) e k _).mp hstab
    exact expDeg_le_length_of_dynamics_to_kStable_succ r k hk h σ' hdyn' h0' hstab'

/-- For every `m ≥ 1` and `k ≥ 2`, there exist an acceptability graph `G` on
`(14 * m + 3) * (4 * k + 3)` vertices of maximum degree at most `4 * k`, a strict preference
profile `p : GraphProfile G`, and an acceptable start matching `μ₀` such that some `k`-stable
matching is reachable from `μ₀` and every `k`-dynamics from `μ₀` to a `k`-stable matching has
length at least `4 * 2 ^ m`. -/
theorem exists_bounded_degree_exp_shortest_path (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin ((14 * m + 3) * (4 * k + 3)))) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching (Fin ((14 * m + 3) * (4 * k + 3)))),
      (∀ v, G.degree v ≤ 4 * k) ∧
      IsAcceptable G μ₀ ∧
      (∃ μ', KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((14 * m + 3) * (4 * k + 3)))),
        IsKDynamics G p.rank k σ → σ 0 = μ₀ →
          IsKStable G p.rank k (σ (Fin.last h)) → 4 * 2 ^ m ≤ h) := by
  have hrm : (m - 1) + 1 = m := by omega
  have hres := exists_bounded_degree_exp_of_card (m - 1) k ((14 * m + 3) * (4 * k + 3)) hk
    (card_ExpDegV m k hm)
  rwa [hrm] at hres

/-- Specialization at `k = 2`: bounded maximum degree at most `8` on `(14 * m + 3) * 11` vertices,
with some `2`-stable matching reachable from `μ₀` and every `2`-dynamics from `μ₀` to a `2`-stable
matching having length at least `4 * 2 ^ m`. -/
theorem exists_deg8_exp_shortest_path (m : ℕ) (hm : 1 ≤ m) :
    ∃ (G : SimpleGraph (Fin ((14 * m + 3) * 11))) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching (Fin ((14 * m + 3) * 11))),
      (∀ v, G.degree v ≤ 8) ∧
      IsAcceptable G μ₀ ∧
      (∃ μ', KReachable G p.rank 2 μ₀ μ' ∧ IsKStable G p.rank 2 μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((14 * m + 3) * 11))),
        IsKDynamics G p.rank 2 σ → σ 0 = μ₀ →
          IsKStable G p.rank 2 (σ (Fin.last h)) → 4 * 2 ^ m ≤ h) :=
  exists_bounded_degree_exp_shortest_path m 2 hm (by decide)

end Roommates.Convergence.ShortestPathExpDeg
