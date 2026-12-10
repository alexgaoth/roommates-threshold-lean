import Convergence.TargetLinearCore
import Convergence.NearestStable
import Convergence.FragmentDyn
import Convergence.FragmentGenConv
import Convergence.RoommatesAnyConv

/-!
# Linear upper bounds on 1-blocking moves to a prescribed 1-stable matching

## What is known
- From each acceptable matching on a graph with a stable matching SOME `1`-stable matching is
  reached: the theorem of Diamantoudi, Miyagawa and Xue; in this library with a count of at
  most `Fintype.card α` moves: `Convergence.NearestStable`, whose header lists the known bounds
  to some stable matching.
- K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`), Theorem 1 (complete lists, the same
  number of firms and workers): each unstable matching reaches each stable matching exactly
  when no non-trivial fragment exists; its Theorem 1 states no bound on the number of moves.
- Earlier modules of this library have quadratic upper bounds for a given `1`-stable target `μ`:
  - `Convergence.BipartiteK1Target`: `n ^ 2 / 4 + n` from a submatching of a `1`-stable matching;
    `3 * n ^ 2 / 4 + n` from arbitrary acceptable starts on bipartite graphs whose `1`-stable
    matchings are perfect and satisfy `NoLockedFragment`.
  - `Convergence.FragmentDyn`: `n ^ 2 / 4 + 2 * n` on balanced complete marriage markets with
    `¬ HasNontrivialFragment`.
  - `Convergence.FragmentGenConv`: `n ^ 2 / 4 + 2 * n + 1` on finite 2-colored graphs with
    `¬ HasGeneralizedFragment`.
  - `Convergence.RoommatesAnyConv`: `n ^ 2 / 4 + 2 * n + 2` on arbitrary finite simple graphs with
    `¬ HasRoommatesFragment`.
- M. Hoefer and L. Wagner, "Matching dynamics with constraints" (`arXiv:1409.4304`; Theorems 2
  and 3 in the numbers of its PDF): a polynomial bound on the number of moves to each state
  that is reached, for correlated preferences; for strict preferences in general the
  question "is this stable matching reached" is hard there, and no bound on the number of
  moves is given.
- No earlier linear upper bound on the number of moves to a GIVEN stable matching that is
  reached was found in a search made for this file (not in Lean).

## What is in Lean
- Via `Convergence.TargetLinearCore` (same namespace `Roommates.Convergence.TargetLinear`):
  - `phase1_linear_of_diff`: at most `3 * Fintype.card α / 2` moves to reach `NoBWCycle` (upper
    bound).
  - `kReachable_linear_of_submatching_kStable`: at most `2 * Fintype.card α` moves from any
    submatching of a `1`-stable matching to any reachable `1`-stable target, on any finite simple
    graph (upper bound).
- In this file (arbitrary acceptable unstable starts; all bounds are upper bounds):
  - `kReachable_linear_of_universal_kStable`: on any finite simple graph, if every acceptable
    unstable matching reaches a `1`-stable target `μ`, then every acceptable unstable matching
    reaches `μ` in at most `3 * Fintype.card α + 5` moves.
  - `kReachable_linear_of_universal_kStable_of_two_coloring`: the same on any finite 2-colored
    graph, in at most `3 * Fintype.card α + 1` moves.
  - `kReachable_linear_of_not_hasGeneralizedFragment`: at most `3 * Fintype.card α + 1` moves on
    any finite 2-colored graph with `¬ HasGeneralizedFragment G c p`.
  - `kReachable_linear_of_not_hasRoommatesFragment`: at most `3 * Fintype.card α + 5` moves on
    any finite simple graph with `¬ HasRoommatesFragment G p` (the only theorem in this file
    resting on `Convergence.RoommatesAnyConv`).
  - `kReachable_linear_of_not_hasNontrivialFragment`: at most `3 * Fintype.card α` moves on a
    balanced complete marriage market with `¬ HasNontrivialFragment G c p`.
  - `exists_linear_of_unstable_bipartite_perfect_no_fragment`,
    `kReachable_linear_of_bipartite_perfect_no_fragment`, and
    `kReachable_linear_of_complete_bipartite_no_fragment`: at most `3 * Fintype.card α` moves on
    bipartite graphs with perfect `1`-stable matchings and `NoLockedFragment`.

## What is not in Lean
- Arbitrary acceptable starts (not submatchings of a `1`-stable matching) on fragment-bearing
  instances where universal reachability fails, for a specific reachable pair `(μ₀, μ)`, are not
  proved to have linear shortest paths in Lean.
- Lower bounds and exact worst-case linear constants are not proved in Lean (computed explicit
  families reach `(3 / 2) * n - 5` moves for both submatching starts and universally reachable
  targets, exceeding `n` at `n = 10` for arbitrary starts and `n = 12` for submatching starts;
  computed, not in Lean).
- Weak preferences (ties), higher thresholds `k ≥ 2`, and best-blocking-pair dynamics are not
  formalized here.

## Limits
- Finite simple graphs with strict acceptable rankings (`GraphProfile G`, no ties) and ordinary
  `1`-blocking moves (`KBlockingStep G p.rank 1`).
- `Convergence.RoommatesAnyConv` is imported solely for
  `kReachable_linear_of_not_hasRoommatesFragment`; the other seven theorems in this file depend
  only on `Convergence.TargetLinearCore`, `Convergence.NearestStable`, `Convergence.FragmentDyn`,
  and `Convergence.FragmentGenConv`.
-/

namespace Roommates.Convergence.TargetLinear

open Roommates Roommates.Convergence
open Roommates.Convergence.BipartiteK1Target
open Roommates.Convergence.FragmentGen

section Corollaries

variable {α : Type*} [Fintype α] [DecidableEq α]

private def PredInv (μ₁ : Matching α) (a b : α) (M : Matching α) : Prop :=
  (∀ x, x ≠ a → x ≠ b → μ₁.val x ≠ x → M.val x = μ₁.val x) ∧
  (∀ x, x ≠ a → x ≠ b → μ₁.val x = x → M.val x = x ∨ M.val x = a ∨ M.val x = b) ∧
  M.val a ≠ b

omit [Fintype α] in
private theorem predInv_partner_single {μ₁ M : Matching α} {a b : α}
    (hP : PredInv μ₁ a b M) (hμa : μ₁.val a = b) (hMa : M.val a ≠ a) :
    μ₁.val (M.val a) = M.val a := by
  by_contra h
  have hne_b : M.val a ≠ b := hP.2.2
  have h1 := hP.1 (M.val a) hMa hne_b h
  have h2 : M.val (M.val a) = a := M.2 a
  rw [h1] at h2
  have : M.val a = μ₁.val a := (μ₁.2 (M.val a)).symm.trans (congrArg μ₁.val h2)
  exact hne_b (this.trans hμa)

omit [Fintype α] [DecidableEq α] in
private theorem predInv_symm {μ₁ M : Matching α} {a b : α} (hP : PredInv μ₁ a b M) :
    PredInv μ₁ b a M :=
  ⟨fun x h1 h2 => hP.1 x h2 h1,
   fun x h1 h2 h3 => by rcases hP.2.1 x h2 h1 h3 with h | h | h <;> simp [h],
   fun h => hP.2.2 (by rw [← h, M.2 b])⟩

private theorem predInv_rank_lt {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {μ₁ M : Matching α} {a b : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hacc : IsAcceptable G M)
    (hP : PredInv μ₁ a b M) (hμa : μ₁.val a = b) (hab : a ≠ b) :
    p.rank a b < p.rank a (M.val a) := by
  have hadj_ab : G.Adj a b := by rw [← hμa]; exact (hstab₁.1 a).resolve_left (by rw [hμa]; exact hab.symm)
  by_cases hMa : M.val a = a
  · rw [hMa]; exact p.rank_lt_self hadj_ab
  · have hsing := predInv_partner_single hP hμa hMa
    have hadj_au : G.Adj a (M.val a) := (hacc a).resolve_left hMa
    have hne : p.rank a b ≠ p.rank a (M.val a) :=
      fun h => hP.2.2 (p.rank_inj a b (M.val a) hadj_ab hadj_au h).symm
    by_contra hge; push_neg at hge
    have hlt : p.rank a (M.val a) < p.rank a b := by omega
    have hlt_u : p.rank (M.val a) a < p.rank (M.val a) (M.val a) := p.rank_lt_self hadj_au.symm
    exact hstab₁.2 a (M.val a) ⟨hadj_au, by rw [hμa]; exact hP.2.2.symm,
      by rw [hμa]; omega, by rw [hsing]; omega⟩

private theorem two_step_from_edge_block {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ M : Matching α} {a b v : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hacc : IsAcceptable G M)
    (hP : PredInv μ₁ a b M) (hμa : μ₁.val a = b) (hab : a ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) (hvm : μ₁.val v ≠ v)
    (hbv : IsKBlockingPair G p.rank 1 M b v) :
    ∃ M₂ : Matching α,
      KReachableIn G p.rank 1 2 M M₂ ∧
      IsSubmatching M₂ μ₁ ∧ IsAcceptable G M₂ ∧ ¬ IsKStable G p.rank 1 M₂ := by
  have hμb : μ₁.val b = a := by rw [← hμa, μ₁.2 a]
  have hMv : M.val v = μ₁.val v := hP.1 v hva hvb hvm
  have hbv_ne : b ≠ v := hvb.symm
  let M' := blockingMove M hbv_ne hbv.2.1
  have hstep1 : KBlockingStep G p.rank 1 M M' := ⟨hacc, b, v, hbv, rfl⟩
  have hacc' : IsAcceptable G M' := hstep1.isAcceptable_right
  have hadj_ab : G.Adj a b := by rw [← hμa]; exact (hstab₁.1 a).resolve_left (by rw [hμa]; exact hab.symm)
  have hMa_ne_v : M.val a ≠ v := by
    intro h; have h1 := predInv_partner_single hP hμa (fun h0 => hva (by rw [← h, h0]))
    rw [h] at h1; exact hvm h1
  have hMa_eq : M'.val a = M.val a := by
    apply blockingMove_apply_other M hbv_ne hbv.2.1 hab hva.symm
    · intro h; exact hP.2.2 (by rw [h, M.2 b])
    · intro h; rw [hMv] at h; exact hvb (by rw [← μ₁.2 v, ← h, hμa])
  have hMb_eq : M'.val b = v := blockingMove_apply_left M hbv_ne hbv.2.1
  have hra : p.rank a b < p.rank a (M'.val a) := by
    rw [hMa_eq]; exact predInv_rank_lt hstab₁ hacc hP hμa hab
  have hrb : p.rank b a < p.rank b (M'.val b) := by
    rw [hMb_eq]
    have hne : p.rank b a ≠ p.rank b v :=
      fun h => hva (p.rank_inj b a v hadj_ab.symm hbv.1 h).symm
    by_contra hge; push_neg at hge
    have hlt_v : p.rank v b < p.rank v (μ₁.val v) := by rw [← hMv]; exact hbv.2.2.2
    exact hstab₁.2 b v ⟨hbv.1, by rw [hμb]; exact hva.symm, by rw [hμb]; omega, by omega⟩
  have hab_blk : IsKBlockingPair G p.rank 1 M' a b :=
    ⟨hadj_ab, by rw [hMa_eq]; exact hP.2.2, by omega, by omega⟩
  let M₂ := blockingMove M' hab hab_blk.2.1
  have hstep2 : KBlockingStep G p.rank 1 M' M₂ := ⟨hacc', a, b, hab_blk, rfl⟩
  have hM₂v : M₂.val v = v := by
    change blockingMoveFun M' a b v = v
    simp [blockingMoveFun, hva, hvb, hMb_eq]
  have hM₂mv : M₂.val (μ₁.val v) = μ₁.val v := by
    have h1 : μ₁.val v ≠ a := fun h => hvb (by rw [← μ₁.2 v, h, hμa])
    have h2 : μ₁.val v ≠ b := fun h => hva (by rw [← μ₁.2 v, h, hμb])
    have hM'mv : M'.val (μ₁.val v) = μ₁.val v := by
      change blockingMoveFun M b v (μ₁.val v) = μ₁.val v
      simp [blockingMoveFun, h2, hvm, hMv]
    have h3 : μ₁.val v ≠ M'.val a := fun h => hvm (by
      rw [hMa_eq] at h
      have hne_a : M.val a ≠ a := fun h0 => h1 (by rw [h, h0])
      have hs := predInv_partner_single hP hμa hne_a
      rw [← h] at hs; simpa [μ₁.2 v] using hs.symm)
    have h4 : μ₁.val v ≠ M'.val b := by rw [hMb_eq]; exact hvm
    rw [blockingMove_apply_other M' hab hab_blk.2.1 h1 h2 h3 h4, hM'mv]
  have hsub : IsSubmatching M₂ μ₁ := by
    intro u hu
    by_cases hua : u = a
    · subst hua; rw [blockingMove_apply_left, hμa]
    by_cases hub : u = b
    · subst hub; rw [blockingMove_apply_right, hμb]
    have hu_na : u ≠ M'.val a := fun h => hu (by
      change blockingMoveFun M' a b u = u; unfold blockingMoveFun
      rw [if_neg hua, if_neg hub, if_pos (Or.inl h)])
    have hu_nb : u ≠ M'.val b := fun h => hu (by
      change blockingMoveFun M' a b u = u; unfold blockingMoveFun
      rw [if_neg hua, if_neg hub, if_pos (Or.inr h)])
    rw [blockingMove_apply_other M' hab hab_blk.2.1 hua hub hu_na hu_nb] at hu ⊢
    have huv : u ≠ v := fun h => hu_nb (by rw [h, hMb_eq])
    have hu_Mnb : u ≠ M.val b := fun h => hu (by
      change blockingMoveFun M b v u = u; unfold blockingMoveFun
      rw [if_neg hub, if_neg huv, if_pos (Or.inl h)])
    have hu_Mnv : u ≠ M.val v := fun h => hu (by
      change blockingMoveFun M b v u = u; unfold blockingMoveFun
      rw [if_neg hub, if_neg huv, if_pos (Or.inr h)])
    rw [blockingMove_apply_other M hbv_ne hbv.2.1 hub huv hu_Mnb hu_Mnv] at hu ⊢
    by_cases hmu : μ₁.val u ≠ u
    · exact hP.1 u hua hub hmu
    · push_neg at hmu
      rcases hP.2.1 u hua hub hmu with h | h | h
      · exact False.elim (hu h)
      · exact False.elim (hu_na (by rw [hMa_eq, ← h, M.2 u]))
      · exact False.elim (hu_Mnb (by rw [← h, M.2 u]))
  have hunstab : ¬ IsKStable G p.rank 1 M₂ := by
    intro hs
    have hadj_v : G.Adj v (μ₁.val v) := (hstab₁.1 v).resolve_left hvm
    have hr1 : p.rank v (μ₁.val v) < p.rank v v := p.rank_lt_self hadj_v
    have hr2 : p.rank (μ₁.val v) v < p.rank (μ₁.val v) (μ₁.val v) := p.rank_lt_self hadj_v.symm
    exact hs.2 v (μ₁.val v) ⟨hadj_v, by rw [hM₂v]; exact hvm.symm,
      by rw [hM₂v]; omega, by rw [hM₂mv]; omega⟩
  exact ⟨M₂, kReachableIn_head hstep1 (kReachableIn_single hstep2), hsub, hstep2.isAcceptable_right, hunstab⟩

private theorem exists_exit_step_of_pred {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ M₀ : Matching α} {a b : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ) (hne : μ₁ ≠ μ)
    (hμa : μ₁.val a = b) (hab : a ≠ b)
    (hP₀ : PredInv μ₁ a b M₀) (hreach : KReachable G p.rank 1 M₀ μ) :
    ∃ (t : ℕ) (τ : Fin (t + 1) → Matching α) (c v : α),
      IsKDynamics G p.rank 1 τ ∧ τ 0 = M₀ ∧
      (∀ s : Fin (t + 1), PredInv μ₁ a b (τ s)) ∧
      (c = a ∨ c = b) ∧ v ≠ a ∧ v ≠ b ∧ μ₁.val v ≠ v ∧
      IsKBlockingPair G p.rank 1 (τ (Fin.last t)) c v := by
  have hμb : μ₁.val b = a := by rw [← hμa, μ₁.2 a]
  have hnotP_mu : ¬ PredInv μ₁ a b μ := by
    intro hP
    have hsame := FragmentGenConv.stable_matched_iff hstab₁ hstab
    have hma : μ.val a ≠ a := (hsame a).mp (by rw [hμa]; exact hab.symm)
    have hmb : μ.val a ≠ b := hP.2.2
    have hmu_ma : μ₁.val (μ.val a) ≠ μ.val a := (hsame (μ.val a)).mpr (by rw [μ.2 a]; exact hma.symm)
    have heq := hP.1 (μ.val a) hma hmb hmu_ma
    rw [μ.2 a] at heq
    have : μ.val a = μ₁.val a := (μ₁.2 (μ.val a)).symm.trans (congrArg μ₁.val heq.symm)
    exact hmb (this.trans hμa)
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hnotP_mu hP₀)
  | @head M M' hst hrest ih =>
    rcases hst with ⟨haccM, x, y, hxy, rfl⟩
    have htouch : x = a ∨ x = b ∨ y = a ∨ y = b := by
      by_contra h; push_neg at h
      have hle : ∀ z, z ≠ a → z ≠ b → p.rank z (M.val z) ≤ p.rank z (μ₁.val z) := by
        intro z hza hzb
        by_cases hm : μ₁.val z ≠ z
        · rw [hP₀.1 z hza hzb hm]
        · push_neg at hm; rw [hm]; exact rank_le_self_of_acc p haccM z
      have hne_μ₁ : μ₁.val x ≠ y := by
        intro heq
        have hxm : μ₁.val x ≠ x := by rw [heq]; exact (G.ne_of_adj hxy.1).symm
        exact hxy.2.1 ((hP₀.1 x h.1 h.2.1 hxm).trans heq)
      have hx := hle x h.1 h.2.1; have hy := hle y h.2.2.1 h.2.2.2
      have hxy1 := hxy.2.2.1; have hxy2 := hxy.2.2.2
      exact hstab₁.2 x y ⟨hxy.1, hne_μ₁, by omega, by omega⟩
    have horient : ∃ (c v : α) (hb : IsKBlockingPair G p.rank 1 M c v),
        (c = a ∨ c = b) ∧
        blockingMove M (G.ne_of_adj hxy.1) hxy.2.1 = blockingMove M (G.ne_of_adj hb.1) hb.2.1 := by
      rcases htouch with rfl | rfl | rfl | rfl
      · exact ⟨x, y, hxy, Or.inl rfl, rfl⟩
      · exact ⟨x, y, hxy, Or.inr rfl, rfl⟩
      · refine ⟨y, x, ⟨hxy.1.symm, fun h => hxy.2.1 (by rw [← h, M.2 y]), hxy.2.2.2, hxy.2.2.1⟩,
          Or.inl rfl, ?_⟩
        apply Subtype.ext; ext z; change blockingMoveFun M x y z = blockingMoveFun M y x z
        unfold blockingMoveFun; by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp [h1, h2, G.ne_of_adj hxy.1, (G.ne_of_adj hxy.1).symm, or_comm]
      · refine ⟨y, x, ⟨hxy.1.symm, fun h => hxy.2.1 (by rw [← h, M.2 y]), hxy.2.2.2, hxy.2.2.1⟩,
          Or.inr rfl, ?_⟩
        apply Subtype.ext; ext z; change blockingMoveFun M x y z = blockingMoveFun M y x z
        unfold blockingMoveFun; by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp [h1, h2, G.ne_of_adj hxy.1, (G.ne_of_adj hxy.1).symm, or_comm]
    rcases horient with ⟨c, v, hb, hc_ab, hbm_eq⟩
    by_cases hv_ab : v = a ∨ v = b
    · exfalso
      have heq_μ₁ : blockingMove M (G.ne_of_adj hb.1) hb.2.1 = μ₁ := by
        apply Subtype.ext; ext z
        have hcv_set : (c = a ∧ v = b) ∨ (c = b ∧ v = a) := by
          rcases hc_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl
          · exact False.elim (G.ne_of_adj hb.1 rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact False.elim (G.ne_of_adj hb.1 rfl)
        by_cases hza : z = a
        · subst hza; rcases hcv_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [blockingMove_apply_left, hμa]
          · rw [blockingMove_apply_right, hμa]
        by_cases hzb : z = b
        · subst hzb; rcases hcv_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [blockingMove_apply_right, hμb]
          · rw [blockingMove_apply_left, hμb]
        by_cases hzm : μ₁.val z ≠ z
        · have hz_nc : z ≠ M.val c := by
            intro h; have h1 : M.val z = c := by rw [h, M.2 c]
            rw [hP₀.1 z hza hzb hzm] at h1
            rcases hc_ab with rfl | rfl
            · exact hzb (by rw [← hμa, ← h1, μ₁.2 z])
            · exact hza (by rw [← hμb, ← h1, μ₁.2 z])
          have hz_nv : z ≠ M.val v := by
            intro h; have h1 : M.val z = v := by rw [h, M.2 v]
            rw [hP₀.1 z hza hzb hzm] at h1
            rcases hv_ab with rfl | rfl
            · exact hzb (by rw [← hμa, ← h1, μ₁.2 z])
            · exact hza (by rw [← hμb, ← h1, μ₁.2 z])
          have hzc : z ≠ c := by rcases hc_ab with rfl | rfl <;> assumption
          have hzv : z ≠ v := by rcases hv_ab with rfl | rfl <;> assumption
          rw [blockingMove_apply_other M (G.ne_of_adj hb.1) hb.2.1 hzc hzv hz_nc hz_nv,
            hP₀.1 z hza hzb hzm]
        · push_neg at hzm; rw [hzm]
          have hzc : z ≠ c := by rcases hc_ab with rfl | rfl <;> assumption
          have hzv : z ≠ v := by rcases hv_ab with rfl | rfl <;> assumption
          change blockingMoveFun M c v z = z; unfold blockingMoveFun
          simp only [hzc, hzv, ite_false]
          rcases hP₀.2.1 z hza hzb hzm with h | h | h
          · split_ifs <;> [rfl; exact h]
          · have : z = M.val a := by rw [← h, M.2 z]
            rcases hcv_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [this]
          · have : z = M.val b := by rw [← h, M.2 z]
            rcases hcv_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [this]
      rw [hbm_eq, heq_μ₁] at hrest
      cases hrest using Relation.ReflTransGen.head_induction_on with
      | refl => exact hne rfl
      | head h _ _ => rcases h with ⟨_, i, j, hb0, _⟩; exact hstab₁.2 i j hb0
    · push_neg at hv_ab
      by_cases hvm : μ₁.val v ≠ v
      · exact ⟨0, fun _ => M, c, v, ⟨haccM, fun t => Fin.elim0 t⟩, rfl, fun _ => hP₀,
          hc_ab, hv_ab.1, hv_ab.2, hvm, hb⟩
      · push_neg at hvm
        have hP' : PredInv μ₁ a b (blockingMove M (G.ne_of_adj hxy.1) hxy.2.1) := by
          rw [hbm_eq]
          refine ⟨fun z hza hzb hzm => ?_, fun z hza hzb hzm => ?_, ?_⟩
          · have hzc : z ≠ c := by rcases hc_ab with rfl | rfl <;> assumption
            have hzv : z ≠ v := fun h => hzm (h ▸ hvm)
            have hz_nc : z ≠ M.val c := by
              intro h; have h1 : M.val z = c := by rw [h, M.2 c]
              rw [hP₀.1 z hza hzb hzm] at h1
              rcases hc_ab with rfl | rfl
              · exact hzb (by rw [← hμa, ← h1, μ₁.2 z])
              · exact hza (by rw [← hμb, ← h1, μ₁.2 z])
            have hz_nv : z ≠ M.val v := by
              intro h; rcases hP₀.2.1 v hv_ab.1 hv_ab.2 hvm with hv | hv | hv
              · exact hzv (h.trans hv)
              · exact hza (h.trans hv)
              · exact hzb (h.trans hv)
            rw [blockingMove_apply_other M (G.ne_of_adj hb.1) hb.2.1 hzc hzv hz_nc hz_nv,
              hP₀.1 z hza hzb hzm]
          · by_cases hzv : z = v
            · subst hzv; rw [blockingMove_apply_right]; rcases hc_ab with rfl | rfl <;> simp
            · have hzc : z ≠ c := by rcases hc_ab with rfl | rfl <;> assumption
              change blockingMoveFun M c v z = z ∨ blockingMoveFun M c v z = a ∨
                blockingMoveFun M c v z = b
              unfold blockingMoveFun; simp only [hzc, hzv, ite_false]
              split_ifs
              · exact Or.inl rfl
              · exact hP₀.2.1 z hza hzb hzm
          · change blockingMoveFun M c v a ≠ b; unfold blockingMoveFun
            rcases hc_ab with rfl | rfl
            · simp [hv_ab.2]
            · simp only [hab, hv_ab.1.symm, ite_false]
              split_ifs
              · exact hab
              · exact hP₀.2.2
        obtain ⟨t, τ, c', v', hdyn, h0, hPt, hc', hv1, hv2, hvm', hb'⟩ := ih hP'
        refine ⟨t + 1, Fin.cons M τ, c', v', ⟨haccM, fun s => ?_⟩, rfl, fun s => ?_,
          hc', hv1, hv2, hvm', ?_⟩
        · refine Fin.cases ?_ (fun i => hdyn.2 i) s
          simpa [h0] using (⟨haccM, x, y, hxy, rfl⟩ : KBlockingStep G p.rank 1 M _)
        · exact Fin.cases hP₀ hPt s
        · simpa [Fin.last] using hb'

omit [Fintype α] in
private theorem predInv_blockingMove_single
    {μ₁ M : Matching α} {a b c w : α}
    (hP : PredInv μ₁ a b M) (hμa : μ₁.val a = b) (hab : a ≠ b)
    (hc : c = a ∨ c = b) (hwa : w ≠ a) (hwb : w ≠ b) (hws : μ₁.val w = w)
    (hcw : c ≠ w) (hneq : M.val c ≠ w) :
    PredInv μ₁ a b (blockingMove M hcw hneq) := by
  have hμb : μ₁.val b = a := by rw [← hμa, μ₁.2 a]
  refine ⟨fun z hza hzb hzm => ?_, fun z hza hzb hzm => ?_, ?_⟩
  · have hzc : z ≠ c := by rcases hc with rfl | rfl <;> assumption
    have hzw : z ≠ w := fun h => hzm (h ▸ hws)
    have hz_nc : z ≠ M.val c := by
      intro h; have h1 : M.val z = c := by rw [h, M.2 c]
      rw [hP.1 z hza hzb hzm] at h1
      rcases hc with rfl | rfl
      · exact hzb (by rw [← hμa, ← h1, μ₁.2 z])
      · exact hza (by rw [← hμb, ← h1, μ₁.2 z])
    have hz_nw : z ≠ M.val w := by
      intro h; rcases hP.2.1 w hwa hwb hws with hw | hw | hw
      · exact hzw (h.trans hw)
      · exact hza (h.trans hw)
      · exact hzb (h.trans hw)
    rw [blockingMove_apply_other M hcw hneq hzc hzw hz_nc hz_nw, hP.1 z hza hzb hzm]
  · by_cases hzw : z = w
    · subst hzw; rw [blockingMove_apply_right]; rcases hc with rfl | rfl <;> simp
    · have hzc : z ≠ c := by rcases hc with rfl | rfl <;> assumption
      change blockingMoveFun M c w z = z ∨ blockingMoveFun M c w z = a ∨ blockingMoveFun M c w z = b
      unfold blockingMoveFun; simp only [hzc, hzw, ite_false]
      split_ifs
      · exact Or.inl rfl
      · exact hP.2.1 z hza hzb hzm
  · change blockingMoveFun M c w a ≠ b; unfold blockingMoveFun
    rcases hc with rfl | rfl
    · simp [hwb]
    · simp only [hab, hwa.symm, ite_false]
      split_ifs
      · exact hab
      · exact hP.2.2

private theorem pred_step_monotone_or_steal {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ M M' : Matching α} {a b : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁)
    (hP : PredInv μ₁ a b M) (hμa : μ₁.val a = b) (_hab : a ≠ b)
    (hstep : KBlockingStep G p.rank 1 M M') :
    p.rank b (M'.val b) ≤ p.rank b (M.val b) ∨
    (M.val b ≠ b ∧ M'.val b = b ∧ M'.val a = M.val b ∧
      M.val b ≠ a ∧ μ₁.val (M.val b) = M.val b ∧ G.Adj a (M.val b) ∧ G.Adj b (M.val b) ∧
      p.rank a (M.val b) < p.rank a (M.val a) ∧ p.rank (M.val b) a < p.rank (M.val b) b) := by
  rcases hstep with ⟨hacc, x, y, hb, rfl⟩
  have hxy_ne : x ≠ y := G.ne_of_adj hb.1
  by_cases hbx : b = x
  · left; subst hbx; rw [blockingMove_apply_left]; have := hb.2.2.1; omega
  by_cases hby : b = y
  · left; subst hby; rw [blockingMove_apply_right]; have := hb.2.2.2; omega
  by_cases hmbx : b = M.val x
  · right
    have hx_eq : x = M.val b := by rw [hmbx, M.2 x]
    have hmb_ne_b : M.val b ≠ b := by rw [← hx_eq]; exact Ne.symm hbx
    have hmb_ne_a : M.val b ≠ a := fun h => hP.2.2 (by rw [← h, M.2 b])
    have hy_eq : y = a := by
      by_contra hya
      have hle : ∀ z, z ≠ a → z ≠ b → p.rank z (M.val z) ≤ p.rank z (μ₁.val z) := by
        intro z hza hzb
        by_cases hm : μ₁.val z ≠ z
        · rw [hP.1 z hza hzb hm]
        · push_neg at hm; rw [hm]; exact rank_le_self_of_acc p hacc z
      have hne_μ₁ : μ₁.val x ≠ y := by
        intro heq
        have hxm : μ₁.val x ≠ x := by rw [heq]; exact hxy_ne.symm
        exact hb.2.1 ((hP.1 x (hx_eq ▸ hmb_ne_a) (Ne.symm hbx) hxm).trans heq)
      have hx := hle x (hx_eq ▸ hmb_ne_a) (Ne.symm hbx)
      have hy := hle y hya (Ne.symm hby)
      have h1 := hb.2.2.1; have h2 := hb.2.2.2
      exact hstab₁.2 x y ⟨hb.1, hne_μ₁, by omega, by omega⟩
    subst y
    have hsing : μ₁.val (M.val b) = M.val b :=
      predInv_partner_single (predInv_symm hP) (by rw [← hμa, μ₁.2 a]) hmb_ne_b
    refine ⟨hmb_ne_b, ?_, ?_, hmb_ne_a, hsing, ?_, (hacc b).resolve_left hmb_ne_b, ?_, ?_⟩
    · change blockingMoveFun M x a b = b; unfold blockingMoveFun
      rw [if_neg hbx, if_neg hby, if_pos (Or.inl hmbx)]
    · rw [← hx_eq, blockingMove_apply_right]
    · rw [← hx_eq]; exact hb.1.symm
    · rw [← hx_eq]; have := hb.2.2.2; omega
    · rw [← hx_eq]; have := hb.2.2.1; rw [← hmbx] at this; omega
  by_cases hmby : b = M.val y
  · right
    have hy_eq : y = M.val b := by rw [hmby, M.2 y]
    have hmb_ne_b : M.val b ≠ b := by rw [← hy_eq]; exact Ne.symm hby
    have hmb_ne_a : M.val b ≠ a := fun h => hP.2.2 (by rw [← h, M.2 b])
    have hx_eq : x = a := by
      by_contra hxa
      have hle : ∀ z, z ≠ a → z ≠ b → p.rank z (M.val z) ≤ p.rank z (μ₁.val z) := by
        intro z hza hzb
        by_cases hm : μ₁.val z ≠ z
        · rw [hP.1 z hza hzb hm]
        · push_neg at hm; rw [hm]; exact rank_le_self_of_acc p hacc z
      have hne_μ₁ : μ₁.val x ≠ y := by
        intro heq
        have hxm : μ₁.val x ≠ x := by rw [heq]; exact hxy_ne.symm
        exact hb.2.1 ((hP.1 x hxa (Ne.symm hbx) hxm).trans heq)
      have hx := hle x hxa (Ne.symm hbx)
      have hy := hle y (hy_eq ▸ hmb_ne_a) (Ne.symm hby)
      have h1 := hb.2.2.1; have h2 := hb.2.2.2
      exact hstab₁.2 x y ⟨hb.1, hne_μ₁, by omega, by omega⟩
    subst x
    have hsing : μ₁.val (M.val b) = M.val b :=
      predInv_partner_single (predInv_symm hP) (by rw [← hμa, μ₁.2 a]) hmb_ne_b
    refine ⟨hmb_ne_b, ?_, ?_, hmb_ne_a, hsing, ?_, (hacc b).resolve_left hmb_ne_b, ?_, ?_⟩
    · change blockingMoveFun M a y b = b; unfold blockingMoveFun
      rw [if_neg hbx, if_neg hby, if_pos (Or.inr hmby)]
    · rw [← hy_eq, blockingMove_apply_left]
    · rw [← hy_eq]; exact hb.1
    · rw [← hy_eq]; have := hb.2.2.1; omega
    · rw [← hy_eq]; have := hb.2.2.2; rw [← hmby] at this; omega
  · left
    rw [blockingMove_apply_other M hxy_ne hb.2.1 hbx hby hmbx hmby]

private theorem make_b_single_le_2 {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ M : Matching α} {a b w : α}
    (hacc : IsAcceptable G M) (hP : PredInv μ₁ a b M) (hμa : μ₁.val a = b) (hab : a ≠ b)
    (hwa : w ≠ a) (hwb : w ≠ b) (hws : μ₁.val w = w)
    (hadj_aw : G.Adj a w) (hadj_bw : G.Adj b w)
    (hraw : p.rank a w < p.rank a (M.val a))
    (hrbw : p.rank b w ≤ p.rank b (M.val b))
    (hrw : p.rank w a < p.rank w b) :
    ∃ (d : ℕ) (M' : Matching α),
      d ≤ 2 ∧ KReachableIn G p.rank 1 d M M' ∧
      PredInv μ₁ a b M' ∧ M'.val b = b ∧ M'.val a = w := by
  have hMa_ne_w : M.val a ≠ w := fun h => by rw [h] at hraw; omega
  by_cases hMb : M.val b = w
  · have hMw : M.val w = b := by rw [← hMb, M.2 b]
    have hblk : IsKBlockingPair G p.rank 1 M a w :=
      ⟨hadj_aw, hMa_ne_w, by omega, by rw [hMw]; omega⟩
    let M' := blockingMove M hwa.symm hMa_ne_w
    refine ⟨1, M', by omega, kReachableIn_single ⟨hacc, a, w, hblk, rfl⟩,
      predInv_blockingMove_single hP hμa hab (Or.inl rfl) hwa hwb hws hwa.symm hMa_ne_w,
      ?_, blockingMove_apply_left M hwa.symm hMa_ne_w⟩
    change blockingMoveFun M a w b = b; unfold blockingMoveFun
    rw [if_neg hab.symm, if_neg hwb.symm, if_pos (Or.inr hMw.symm)]
  · have hMw : M.val w = w := by
      rcases hP.2.1 w hwa hwb hws with h | h | h
      · exact h
      · exact False.elim (hMa_ne_w (by rw [← h, M.2 w]))
      · exact False.elim (hMb (by rw [← h, M.2 w]))
    have hrbw_lt : p.rank b w < p.rank b (M.val b) := by
      by_cases hbb : M.val b = b
      · rw [hbb]; exact p.rank_lt_self hadj_bw
      · have hadj_bM : G.Adj b (M.val b) := (hacc b).resolve_left hbb
        have hne : p.rank b w ≠ p.rank b (M.val b) :=
          fun h => hMb (p.rank_inj b w (M.val b) hadj_bw hadj_bM h).symm
        omega
    have hrw_self : p.rank w b < p.rank w w := p.rank_lt_self hadj_bw.symm
    have hblk1 : IsKBlockingPair G p.rank 1 M b w :=
      ⟨hadj_bw, hMb, by omega, by rw [hMw]; omega⟩
    let M₁ := blockingMove M hwb.symm hMb
    have hst1 : KBlockingStep G p.rank 1 M M₁ := ⟨hacc, b, w, hblk1, rfl⟩
    have hP₁ : PredInv μ₁ a b M₁ :=
      predInv_blockingMove_single hP hμa hab (Or.inr rfl) hwa hwb hws hwb.symm hMb
    have hM₁a : M₁.val a = M.val a := by
      apply blockingMove_apply_other M hwb.symm hMb hab hwa.symm
      · intro h; exact hP.2.2 (by rw [h, M.2 b])
      · rw [hMw]; exact hwa.symm
    have hM₁w : M₁.val w = b := blockingMove_apply_right M hwb.symm hMb
    have hblk2 : IsKBlockingPair G p.rank 1 M₁ a w :=
      ⟨hadj_aw, by rw [hM₁a]; exact hMa_ne_w, by rw [hM₁a]; omega, by rw [hM₁w]; omega⟩
    let M₂ := blockingMove M₁ hwa.symm hblk2.2.1
    have hst2 : KBlockingStep G p.rank 1 M₁ M₂ := ⟨hst1.isAcceptable_right, a, w, hblk2, rfl⟩
    refine ⟨2, M₂, le_refl 2, kReachableIn_head hst1 (kReachableIn_single hst2),
      predInv_blockingMove_single hP₁ hμa hab (Or.inl rfl) hwa hwb hws hwa.symm hblk2.2.1,
      ?_, blockingMove_apply_left M₁ hwa.symm hblk2.2.1⟩
    change blockingMoveFun M₁ a w b = b; unfold blockingMoveFun
    rw [if_neg hab.symm, if_neg hwb.symm, if_pos (Or.inr hM₁w.symm)]

private theorem rank_le_of_step_le {t : ℕ} (f : Fin (t + 1) → ℕ)
    {i j : Fin (t + 1)} (hij : i.val ≤ j.val)
    (hstep : ∀ r : Fin t, i.val ≤ r.val → r.val < j.val → f r.succ ≤ f r.castSucc) :
    f j ≤ f i := by
  suffices ∀ (k : ℕ) (hk : k ≤ t), i.val ≤ k → k ≤ j.val → f ⟨k, by omega⟩ ≤ f i by
    exact this j.val (by omega) hij (le_refl _)
  intro k hk hik hkj
  induction k with
  | zero =>
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi0]
  | succ k ih =>
    by_cases hlt : i.val ≤ k
    · have h1 := ih (by omega) hlt (by omega)
      have h2 := hstep ⟨k, by omega⟩ (by dsimp; exact hlt) (by dsimp; omega)
      exact le_trans h2 h1
    · have hik' : i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hik']

private theorem shortcut_pred_walk {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ : Matching α} {a b v : α} {t : ℕ} {τ : Fin (t + 1) → Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hμa : μ₁.val a = b) (hab : a ≠ b)
    (hdyn : IsKDynamics G p.rank 1 τ) (hP : ∀ s : Fin (t + 1), PredInv μ₁ a b (τ s))
    (hva : v ≠ a) (hvb : v ≠ b) (hvm : μ₁.val v ≠ v)
    (hbv : IsKBlockingPair G p.rank 1 (τ (Fin.last t)) b v) :
    ∃ (d : ℕ) (M₂ : Matching α),
      d ≤ 6 ∧
      (∀ (c : α → Bool), (∀ u w, G.Adj u w → c u ≠ c w) → d ≤ 2) ∧
      KReachableIn G p.rank 1 d (τ 0) M₂ ∧
      IsSubmatching M₂ μ₁ ∧ IsAcceptable G M₂ ∧ ¬ IsKStable G p.rank 1 M₂ := by
  have hμb : μ₁.val b = a := by rw [← hμa, μ₁.2 a]
  have hadj_ab : G.Adj a b := by rw [← hμa]; exact (hstab₁.1 a).resolve_left (by rw [hμa]; exact hab.symm)
  have hacc_all : ∀ s : Fin (t + 1), IsAcceptable G (τ s) := by
    intro s; rcases s with ⟨k, hk⟩
    cases k with
    | zero => exact hdyn.1
    | succ k' => exact (hdyn.2 ⟨k', by omega⟩).isAcceptable_right
  have hrv_lt : p.rank v b < p.rank v (μ₁.val v) := by
    have := hbv.2.2.2; rw [(hP (Fin.last t)).1 v hva hvb hvm] at this; omega
  have hfinish_single : ∀ {M : Matching α} {d₀ : ℕ},
      d₀ ≤ 4 → KReachableIn G p.rank 1 d₀ (τ 0) M →
      IsAcceptable G M → PredInv μ₁ a b M → M.val b = b →
      ∃ (d : ℕ) (M₂ : Matching α), d ≤ 6 ∧
        KReachableIn G p.rank 1 d (τ 0) M₂ ∧
        IsSubmatching M₂ μ₁ ∧ IsAcceptable G M₂ ∧ ¬ IsKStable G p.rank 1 M₂ := by
    intro M d₀ hd₀ hkr₀ haccM hPM hMb
    have hbvM : IsKBlockingPair G p.rank 1 M b v :=
      ⟨hbv.1, by rw [hMb]; exact hvb.symm,
       by rw [hMb]; have := p.rank_lt_self hbv.1; omega,
       by rw [hPM.1 v hva hvb hvm]; omega⟩
    obtain ⟨M₂, hkr₂, hsub, hacc₂, hu₂⟩ :=
      two_step_from_edge_block hstab₁ haccM hPM hμa hab hva hvb hvm hbvM
    exact ⟨d₀ + 2, M₂, by omega, kReachableIn_trans hkr₀ hkr₂, hsub, hacc₂, hu₂⟩
  let Sb : Finset (Fin t) :=
    Finset.univ.filter (fun s : Fin t => p.rank b ((τ s.castSucc).val b) < p.rank b ((τ s.succ).val b))
  by_cases hSb : Sb.Nonempty
  · let sb : Fin t := Sb.min' hSb
    have hsb_mem : sb ∈ Sb := Finset.min'_mem Sb hSb
    have hsb_lt : p.rank b ((τ sb.castSucc).val b) < p.rank b ((τ sb.succ).val b) :=
      (Finset.mem_filter.mp hsb_mem).2
    have hsb_min : ∀ r : Fin t, r.val < sb.val →
        p.rank b ((τ r.succ).val b) ≤ p.rank b ((τ r.castSucc).val b) := by
      intro r hr
      by_contra hgt; push_neg at hgt
      have hrm : r ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hle : sb ≤ r := Finset.min'_le Sb r hrm
      exact Nat.not_lt_of_ge hle hr
    have hsteal_b := (pred_step_monotone_or_steal hstab₁ (hP sb.castSucc) hμa hab (hdyn.2 sb)).resolve_left
      (Nat.not_le_of_lt hsb_lt)
    rcases hsteal_b with ⟨hwb_nb, _, _, hwb_na, hwb_s, hadj_awb, hadj_bwb, hrawb, hrwb⟩
    have hnobip : ∀ (c : α → Bool), (∀ u w, G.Adj u w → c u ≠ c w) → False := by
      intro c hc
      have h1 := hc a b hadj_ab; have h2 := hc a _ hadj_awb; have h3 := hc b _ hadj_bwb
      revert h1 h2 h3
      cases c a <;> cases c b <;> cases c ((τ sb.castSucc).val b) <;> decide
    let wb := (τ sb.castSucc).val b
    let Sa : Finset (Fin t) := Finset.univ.filter (fun r : Fin t =>
      r.val < sb.val ∧ p.rank a ((τ r.castSucc).val a) < p.rank a ((τ r.succ).val a))
    by_cases hSa : Sa.Nonempty
    · let sa : Fin t := Sa.min' hSa
      have hsa_mem := Finset.mem_filter.mp (Finset.min'_mem Sa hSa)
      have hsa_lt_sb : sa.val < sb.val := hsa_mem.2.1
      have hsa_lt : p.rank a ((τ sa.castSucc).val a) < p.rank a ((τ sa.succ).val a) := hsa_mem.2.2
      have hsa_min : ∀ r : Fin t, r.val < sa.val →
          p.rank a ((τ r.succ).val a) ≤ p.rank a ((τ r.castSucc).val a) := by
        intro r hr
        by_contra hgt; push_neg at hgt
        have hrm : r ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hr hsa_lt_sb, hgt⟩
        exact Nat.not_lt_of_ge (Finset.min'_le Sa r hrm) hr
      have hsteal_a := (pred_step_monotone_or_steal hstab₁ (predInv_symm (hP sa.castSucc))
        hμb hab.symm (hdyn.2 sa)).resolve_left (Nat.not_le_of_lt hsa_lt)
      rcases hsteal_a with ⟨hwa_na, _, hsb_wa, hwa_nb, hwa_s, hadj_bwa, hadj_awa, hrbwa, hrwa⟩
      let wa := (τ sa.castSucc).val a
      have ha0 : p.rank a wa ≤ p.rank a ((τ 0).val a) :=
        rank_le_of_step_le (fun s => p.rank a ((τ s).val a)) (Nat.zero_le _) (fun r _ hr => hsa_min r hr)
      have hb0 : p.rank b ((τ sa.castSucc).val b) ≤ p.rank b ((τ 0).val b) :=
        rank_le_of_step_le (fun s => p.rank b ((τ s).val b)) (Nat.zero_le _)
          (fun r _ hr => hsb_min r (lt_trans hr hsa_lt_sb))
      obtain ⟨d₁, Ma, hd₁, hkr₁, hPMa_sym, hMa_a, hMa_b⟩ := make_b_single_le_2 (hacc_all 0)
        (predInv_symm (hP 0)) hμb hab.symm hwa_nb hwa_na hwa_s hadj_bwa hadj_awa
        (lt_of_lt_of_le hrbwa hb0) ha0 hrwa
      have hPMa : PredInv μ₁ a b Ma := predInv_symm hPMa_sym
      have haccMa : IsAcceptable G Ma := by
        rcases hkr₁ with ⟨σ, hdynσ, _, hlast⟩
        rw [← hlast]; cases d₁ with
        | zero => exact hdynσ.1
        | succ d' => exact (hdynσ.2 (Fin.last d')).isAcceptable_right
      have hbw_le : p.rank b wb ≤ p.rank b wa := by
        have hle := rank_le_of_step_le (fun s => p.rank b ((τ s).val b))
          (show sa.succ.val ≤ sb.castSucc.val by simp; omega)
          (fun r _ hr => hsb_min r (by simpa using hr))
        dsimp only at hle
        rwa [hsb_wa] at hle
      obtain ⟨d₂, Mc, hd₂, hkr₂, hPMc, hMc_b, _⟩ := make_b_single_le_2 haccMa hPMa hμa hab
        hwb_na hwb_nb hwb_s hadj_awb hadj_bwb
        (by rw [hMa_a]; exact p.rank_lt_self hadj_awb) (by rw [hMa_b]; exact hbw_le) hrwb
      have haccMc : IsAcceptable G Mc := by
        rcases hkr₂ with ⟨σ, hdynσ, _, hlast⟩
        rw [← hlast]; cases d₂ with
        | zero => exact hdynσ.1
        | succ d' => exact (hdynσ.2 (Fin.last d')).isAcceptable_right
      obtain ⟨d, M₂, hd, hkr, hsub, hacc₂, hu₂⟩ :=
        hfinish_single (d₀ := d₁ + d₂) (by omega) (kReachableIn_trans hkr₁ hkr₂) haccMc hPMc hMc_b
      exact ⟨d, M₂, hd, fun c hc => False.elim (hnobip c hc), hkr, hsub, hacc₂, hu₂⟩
    · have ha_no : ∀ r : Fin t, r.val < sb.val →
          p.rank a ((τ r.succ).val a) ≤ p.rank a ((τ r.castSucc).val a) := by
        intro r hr; by_contra hgt; push_neg at hgt
        exact hSa ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hgt⟩⟩
      have ha0 : p.rank a ((τ sb.castSucc).val a) ≤ p.rank a ((τ 0).val a) :=
        rank_le_of_step_le (fun s => p.rank a ((τ s).val a)) (Nat.zero_le _) (fun r _ hr => ha_no r hr)
      have hb0 : p.rank b wb ≤ p.rank b ((τ 0).val b) :=
        rank_le_of_step_le (fun s => p.rank b ((τ s).val b)) (Nat.zero_le _) (fun r _ hr => hsb_min r hr)
      obtain ⟨d₁, Mc, hd₁, hkr₁, hPMc, hMc_b, _⟩ := make_b_single_le_2 (hacc_all 0) (hP 0) hμa hab
        hwb_na hwb_nb hwb_s hadj_awb hadj_bwb (lt_of_lt_of_le hrawb ha0) hb0 hrwb
      have haccMc : IsAcceptable G Mc := by
        rcases hkr₁ with ⟨σ, hdynσ, _, hlast⟩
        rw [← hlast]; cases d₁ with
        | zero => exact hdynσ.1
        | succ d' => exact (hdynσ.2 (Fin.last d')).isAcceptable_right
      obtain ⟨d, M₂, hd, hkr, hsub, hacc₂, hu₂⟩ :=
        hfinish_single (d₀ := d₁) (by omega) hkr₁ haccMc hPMc hMc_b
      exact ⟨d, M₂, hd, fun c hc => False.elim (hnobip c hc), hkr, hsub, hacc₂, hu₂⟩
  · have hb_no : ∀ r : Fin t, p.rank b ((τ r.succ).val b) ≤ p.rank b ((τ r.castSucc).val b) := by
      intro r; by_contra hgt; push_neg at hgt
      exact hSb ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
    have hb0 : p.rank b ((τ (Fin.last t)).val b) ≤ p.rank b ((τ 0).val b) :=
      rank_le_of_step_le (fun s => p.rank b ((τ s).val b)) (Nat.zero_le _) (fun r _ _ => hb_no r)
    have hbv0 : IsKBlockingPair G p.rank 1 (τ 0) b v :=
      ⟨hbv.1, fun h => by have := hbv.2.2.1; rw [h] at hb0; omega,
       by have := hbv.2.2.1; omega, by rw [(hP 0).1 v hva hvb hvm]; omega⟩
    obtain ⟨M₂, hkr₂, hsub, hacc₂, hu₂⟩ :=
      two_step_from_edge_block hstab₁ (hacc_all 0) (hP 0) hμa hab hva hvb hvm hbv0
    exact ⟨2, M₂, by omega, fun _ _ => le_refl 2, hkr₂, hsub, hacc₂, hu₂⟩

omit [Fintype α] in
private theorem not_kStable_of_step {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {M M' : Matching α} (h : KBlockingStep G rank k M M') : ¬ IsKStable G rank k M := by
  rcases h with ⟨_, i, j, hb, _⟩
  exact fun hs => hs.2 i j hb

private theorem predInv_of_kBlockingStep {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {M_prev μ₁ : Matching α}
    (hstep : KBlockingStep G p.rank 1 M_prev μ₁) :
    ∃ a b : α, a ≠ b ∧ μ₁.val a = b ∧ PredInv μ₁ a b M_prev := by
  rcases hstep with ⟨_, a, b, hb, hμ₁⟩
  have hab : a ≠ b := G.ne_of_adj hb.1
  refine ⟨a, b, hab, by rw [hμ₁]; exact blockingMove_apply_left M_prev hab hb.2.1,
    fun x hxa hxb hxm => ?_, fun x hxa hxb hxs => ?_, hb.2.1⟩
  · have hμx : μ₁.val x = blockingMoveFun M_prev a b x := by rw [hμ₁]; rfl
    rw [hμx] at hxm ⊢
    unfold blockingMoveFun at hxm ⊢
    simp only [hxa, hxb, ite_false] at hxm ⊢
    split_ifs at hxm ⊢
    · exact False.elim (hxm rfl)
    · rfl
  · have hμx : blockingMoveFun M_prev a b x = x := by
      change (blockingMove M_prev hab hb.2.1).val x = x
      rw [← hμ₁]; exact hxs
    unfold blockingMoveFun at hμx
    simp only [hxa, hxb, ite_false] at hμx
    by_cases h1 : x = M_prev.val a
    · exact Or.inr (Or.inl (by rw [h1, M_prev.2 a]))
    · by_cases h2 : x = M_prev.val b
      · exact Or.inr (Or.inr (by rw [h2, M_prev.2 b]))
      · simp only [h1, h2, or_self, ite_false] at hμx
        exact Or.inl hμx

private theorem kReachable_linear_of_universal_kStable_aux
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu)
    (huniv : ∀ M : Matching α, IsAcceptable G M → ¬ IsKStable G p.rank 1 M →
      KReachable G p.rank 1 M mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α + 5 ∧
      (∀ (col : α → Bool), (∀ u w, G.Adj u w → col u ≠ col w) → h ≤ 3 * Fintype.card α + 1) ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu := by
  obtain ⟨h₁, σ₁, hh₁, hdyn₁, h0₁, hstab₁⟩ :=
    NearestStable.k1Stable_reached_linear G p hstab hacc
  by_cases heq : σ₁ (Fin.last h₁) = mu
  · exact ⟨h₁, σ₁, by omega, fun _ _ => by omega, hdyn₁, h0₁, heq⟩
  · cases h₁ with
    | zero =>
      have h0eq : σ₁ (Fin.last 0) = lam := by simpa [Fin.last] using h0₁
      rw [h0eq] at hstab₁
      exact False.elim (hunstab hstab₁)
    | succ h₁' =>
      let M_prev := σ₁ (Fin.last h₁').castSucc
      let μ₁ := σ₁ (Fin.last (h₁' + 1))
      have hstep_last : KBlockingStep G p.rank 1 M_prev μ₁ := by
        have := hdyn₁.2 (Fin.last h₁')
        simpa [M_prev, μ₁, Fin.succ_last] using this
      have hpref : KReachableIn G p.rank 1 h₁' lam M_prev :=
        ⟨fun i => σ₁ i.castSucc, ⟨hdyn₁.1, fun t => hdyn₁.2 t.castSucc⟩, h0₁, rfl⟩
      have hreach_prev : KReachable G p.rank 1 M_prev mu :=
        huniv M_prev hstep_last.1 (not_kStable_of_step hstep_last)
      obtain ⟨a, b, hab, hμa, hP_prev⟩ := predInv_of_kBlockingStep hstep_last
      obtain ⟨t, τ, c, v, hdynτ, hτ0, hPt, hc_ab, hva, hvb, hvm, hbcv⟩ :=
        exists_exit_step_of_pred hstab₁ hstab heq hμa hab hP_prev hreach_prev
      have hμb : μ₁.val b = a := by rw [← hμa, μ₁.2 a]
      obtain ⟨d, M₂, hd6, hd2, hkr_d, hsub₂, hacc₂, hu₂⟩ :
          ∃ (d : ℕ) (M₂ : Matching α),
            d ≤ 6 ∧
            (∀ (col : α → Bool), (∀ u w, G.Adj u w → col u ≠ col w) → d ≤ 2) ∧
            KReachableIn G p.rank 1 d M_prev M₂ ∧
            IsSubmatching M₂ μ₁ ∧ IsAcceptable G M₂ ∧ ¬ IsKStable G p.rank 1 M₂ := by
        rcases hc_ab with rfl | rfl
        · rw [← hτ0]
          exact shortcut_pred_walk hstab₁ hμb hab.symm hdynτ
            (fun s => predInv_symm (hPt s)) hvb hva hvm hbcv
        · rw [← hτ0]
          exact shortcut_pred_walk hstab₁ hμa hab hdynτ hPt hva hvb hvm hbcv
      have hreach₂ : KReachable G p.rank 1 M₂ mu := huniv M₂ hacc₂ hu₂
      obtain ⟨h₂, σ₂, hh₂, hdyn₂, h0₂, hlast₂⟩ :=
        kReachable_linear_of_submatching_kStable G p hstab₁ hstab hsub₂ hreach₂
      have hkr_to_M₂ : KReachableIn G p.rank 1 (h₁' + d) lam M₂ :=
        kReachableIn_trans hpref hkr_d
      rcases kReachableIn_trans hkr_to_M₂ ⟨σ₂, hdyn₂, h0₂, hlast₂⟩ with ⟨σ, hdyn, h0, hlast⟩
      exact ⟨h₁' + d + h₂, σ, by omega,
        fun col hcol => by have := hd2 col hcol; omega, hdyn, h0, hlast⟩

/-- On any finite simple graph, if every acceptable unstable matching reaches a `1`-stable target
`mu`, then every acceptable unstable matching reaches `mu` in at most `3 * Fintype.card α + 5`
`1`-blocking moves. -/
theorem kReachable_linear_of_universal_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu)
    (huniv : ∀ M : Matching α, IsAcceptable G M → ¬ IsKStable G p.rank 1 M →
      KReachable G p.rank 1 M mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α + 5 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu := by
  obtain ⟨h, σ, hh, _, hdyn, h0, hlast⟩ :=
    kReachable_linear_of_universal_kStable_aux G p hacc hunstab hstab huniv
  exact ⟨h, σ, hh, hdyn, h0, hlast⟩

/-- On any finite 2-colored graph, if every acceptable unstable matching reaches a `1`-stable
target `mu`, then every acceptable unstable matching reaches `mu` in at most
`3 * Fintype.card α + 1` `1`-blocking moves. -/
theorem kReachable_linear_of_universal_kStable_of_two_coloring
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu)
    (huniv : ∀ M : Matching α, IsAcceptable G M → ¬ IsKStable G p.rank 1 M →
      KReachable G p.rank 1 M mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α + 1 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu := by
  obtain ⟨h, σ, _, hhc, hdyn, h0, hlast⟩ :=
    kReachable_linear_of_universal_kStable_aux G p hacc hunstab hstab huniv
  exact ⟨h, σ, hhc c hc, hdyn, h0, hlast⟩

/-- On any finite 2-colored graph with no generalized non-trivial fragment, every acceptable
unstable matching reaches every `1`-stable matching in at most `3 * Fintype.card α + 1`
`1`-blocking moves. -/
theorem kReachable_linear_of_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (hno : ¬ HasGeneralizedFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α + 1 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu :=
  kReachable_linear_of_universal_kStable_of_two_coloring hc p hacc hunstab hstab (fun _ hM hU =>
    FragmentGenConv.kReachable_of_not_hasGeneralizedFragment hc p hno hM hU hstab)

/-- On any finite simple graph with strict profile and no roommates fragment, every acceptable
unstable matching reaches every `1`-stable matching in at most `3 * Fintype.card α + 5`
`1`-blocking moves. -/
theorem kReachable_linear_of_not_hasRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (hno : ¬ RoommatesAny.HasRoommatesFragment G p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α + 5 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu :=
  kReachable_linear_of_universal_kStable G p hacc hunstab hstab (fun _ hM hU =>
    RoommatesAny.kReachable_of_not_hasRoommatesFragment p hno hM hU hstab)

private theorem pred_isSubmatching_of_perfect_local
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {M_prev μ₁ : Matching α}
    (hstep : KBlockingStep G p.rank 1 M_prev μ₁) (hperf : ∀ u : α, μ₁.val u ≠ u) :
    IsSubmatching M_prev μ₁ ∧ (missingVerts μ₁ M_prev).Nonempty := by
  rcases hstep with ⟨_, i, j, hb, hμ₁⟩
  have hij : i ≠ j := G.ne_of_adj hb.1
  have hmi : M_prev.val i = i := by
    by_contra h
    have h1 : μ₁.val (M_prev.val i) = M_prev.val i := by
      rw [hμ₁]; simp [blockingMove, blockingMoveFun, h, hb.2.1]
    exact hperf (M_prev.val i) h1
  have hmj : M_prev.val j = j := by
    by_contra h
    have hneq' : M_prev.val j ≠ i := fun heq => hb.2.1 (by rw [← heq, M_prev.2 j])
    have h1 : μ₁.val (M_prev.val j) = M_prev.val j := by
      rw [hμ₁]; simp [blockingMove, blockingMoveFun, h, hneq']
    exact hperf (M_prev.val j) h1
  refine ⟨fun u hu => ?_, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperf i, hmi⟩⟩⟩
  have hui : u ≠ i := fun h => hu (by rw [h, hmi])
  have huj : u ≠ j := fun h => hu (by rw [h, hmj])
  rw [hμ₁, blockingMove_apply_other M_prev hij hb.2.1 hui huj (by rw [hmi]; exact hui) (by rw [hmj]; exact huj)]

omit [Fintype α] in
private theorem eq_of_kReachable_of_kStable_local {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ μ' : Matching α} (hs : IsKStable G rank k μ) (hr : KReachable G rank k μ μ') : μ = μ' := by
  cases hr using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head h _ _ => exact False.elim (not_kStable_of_step h hs)

/-- On a balanced complete marriage market with no non-trivial fragment, every acceptable unstable
matching reaches every `1`-stable matching in at most `3 * Fintype.card α` `1`-blocking moves. -/
theorem kReachable_linear_of_not_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (hno : ¬ HasNontrivialFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu := by
  obtain ⟨h₁, σ₁, hh₁, hdyn₁, h0₁, hstab₁⟩ :=
    NearestStable.k1Stable_reached_linear_of_two_coloring G p c (fun u v h => (hM.complete u v).mp h) hacc
  cases h₁ with
  | zero =>
    have heq : σ₁ (Fin.last 0) = lam := by simpa [Fin.last] using h0₁
    rw [heq] at hstab₁
    exact False.elim (hunstab hstab₁)
  | succ h₁' =>
    let M_prev := σ₁ (Fin.last h₁').castSucc
    let μ₁ := σ₁ (Fin.last (h₁' + 1))
    have hstep_last : KBlockingStep G p.rank 1 M_prev μ₁ := by
      have := hdyn₁.2 (Fin.last h₁')
      simpa [M_prev, μ₁, Fin.succ_last] using this
    have hpref : KReachableIn G p.rank 1 h₁' lam M_prev :=
      ⟨fun i => σ₁ i.castSucc, ⟨hdyn₁.1, fun t => hdyn₁.2 t.castSucc⟩, h0₁, rfl⟩
    obtain ⟨hsub, _⟩ := pred_isSubmatching_of_perfect_local hstep_last (hM.stable_isPerfect hstab₁)
    have hreach_prev : KReachable G p.rank 1 M_prev mu :=
      FragmentDyn.kReachable_of_not_hasNontrivialFragment hM p hno hstep_last.1
        (not_kStable_of_step hstep_last) hstab
    obtain ⟨h₂, σ₂, hh₂, hdyn₂, h0₂, hlast₂⟩ :=
      kReachable_linear_of_submatching_kStable G p hstab₁ hstab hsub hreach_prev
    rcases kReachableIn_trans hpref ⟨σ₂, hdyn₂, h0₂, hlast₂⟩ with ⟨σ, hdyn, h0, hlast⟩
    exact ⟨h₁' + h₂, σ, by omega, hdyn, h0, hlast⟩

/-- Every unstable acceptable matching on a bipartite graph whose `1`-stable matchings are perfect
and have no locked fragment separating `μ` reaches `μ` in at most `3 * Fintype.card α` moves. -/
theorem exists_linear_of_unstable_bipartite_perfect_no_fragment
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (c : α → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {μ₀ μ : Matching α} (hacc : IsAcceptable G μ₀) (hunstab : ¬ IsKStable G p.rank 1 μ₀)
    (hstab : IsKStable G p.rank 1 μ)
    (hperf : ∀ μ₁, IsKStable G p.rank 1 μ₁ → ∀ u, μ₁.val u ≠ u)
    (hnofrag : ∀ μ₁, IsKStable G p.rank 1 μ₁ → NoLockedFragment G p μ₁ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  obtain ⟨h₁, σ₁, hh₁, hdyn₁, h0₁, hstab₁⟩ :=
    NearestStable.k1Stable_reached_linear_of_two_coloring G p c hc hacc
  cases h₁ with
  | zero =>
    have heq : σ₁ (Fin.last 0) = μ₀ := by simpa [Fin.last] using h0₁
    rw [heq] at hstab₁
    exact False.elim (hunstab hstab₁)
  | succ h₁' =>
    let M_prev := σ₁ (Fin.last h₁').castSucc
    let μ₁ := σ₁ (Fin.last (h₁' + 1))
    have hstep_last : KBlockingStep G p.rank 1 M_prev μ₁ := by
      have := hdyn₁.2 (Fin.last h₁')
      simpa [M_prev, μ₁, Fin.succ_last] using this
    have hpref : KReachableIn G p.rank 1 h₁' μ₀ M_prev :=
      ⟨fun i => σ₁ i.castSucc, ⟨hdyn₁.1, fun t => hdyn₁.2 t.castSucc⟩, h0₁, rfl⟩
    obtain ⟨hsub, ⟨a, ha⟩⟩ := pred_isSubmatching_of_perfect_local hstep_last (hperf μ₁ hstab₁)
    have ha_ns : μ₁.val a ≠ a := (Finset.mem_filter.mp ha).2.1
    have hd : ∀ x, μ₁.val x ≠ x → μ₁.val x ≠ μ.val x →
        dReach G p μ₁ (missingVerts μ₁ M_prev) x :=
      fun x hx hdiff => ⟨a, ha, hnofrag μ₁ hstab₁ a x ha_ns hx hdiff⟩
    have hreach_prev : KReachable G p.rank 1 M_prev μ :=
      (kReachable_iff_dReach_of_submatching_kStable G p hstab₁ hstab hsub).mpr hd
    obtain ⟨h₂, σ₂, hh₂, hdyn₂, h0₂, hlast₂⟩ :=
      kReachable_linear_of_submatching_kStable G p hstab₁ hstab hsub hreach_prev
    rcases kReachableIn_trans hpref ⟨σ₂, hdyn₂, h0₂, hlast₂⟩ with ⟨σ, hdyn, h0, hlast⟩
    exact ⟨h₁' + h₂, σ, by omega, hdyn, h0, hlast⟩

/-- Linear shortest-path bound (`≤ 3 * Fintype.card α`) for arbitrary acceptable starts on
bipartite graphs whose `1`-stable matchings are perfect and free of locked fragments. -/
theorem kReachable_linear_of_bipartite_perfect_no_fragment
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (c : α → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {μ₀ μ : Matching α} (hacc : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hperf : ∀ μ₁, IsKStable G p.rank 1 μ₁ → ∀ u, μ₁.val u ≠ u)
    (hnofrag : ∀ μ₁, IsKStable G p.rank 1 μ₁ → NoLockedFragment G p μ₁ μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  by_cases hs : IsKStable G p.rank 1 μ₀
  · have heq := eq_of_kReachable_of_kStable_local hs hreach
    subst heq
    rcases kReachableIn_refl (rank := p.rank) (k := 1) hacc with ⟨σ, hdyn, h0, hlast⟩
    exact ⟨0, σ, Nat.zero_le _, hdyn, h0, hlast⟩
  · exact exists_linear_of_unstable_bipartite_perfect_no_fragment G p c hc hacc hs hstab hperf hnofrag

/-- Linear shortest-path bound (`≤ 3 * Fintype.card α`) for arbitrary acceptable starts on
balanced complete bipartite graphs whose `1`-stable matchings have no locked fragments. -/
theorem kReachable_linear_of_complete_bipartite_no_fragment
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (c : α → Bool) (hcomp : ∀ u v, G.Adj u v ↔ c u ≠ c v)
    (hbal : (Finset.univ.filter (fun u => c u = false)).card =
            (Finset.univ.filter (fun u => c u = true)).card)
    {μ₀ μ : Matching α} (hacc : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hnofrag : ∀ μ₁, IsKStable G p.rank 1 μ₁ → NoLockedFragment G p μ₁ μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ :=
  kReachable_linear_of_bipartite_perfect_no_fragment G p c (fun u v h => (hcomp u v).mp h)
    hacc hstab
    (fun _ hs => (IsMarriageMarket.mk hcomp hbal.symm).stable_isPerfect hs)
    hnofrag hreach

end Corollaries

end Roommates.Convergence.TargetLinear
